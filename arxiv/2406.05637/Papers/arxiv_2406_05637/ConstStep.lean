module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Jiang, Xiao Li, Andre Milzarek, Junwen
   Qiu, "A Generalized Version of Chung's Lemma and its Applications", arXiv:2406.05637,
   https://arxiv.org/abs/2406.05637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05637.DescentBase
public import Papers.arxiv_2406_05637.DescentRR
public import Papers.arxiv_2406_05637.GeneralizedChung
public import Papers.arxiv_2406_05637.PLRelaxation

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constant Step Sizes, SGD/RR Constant-Step Rates, and Erratum Counterexample

This module formalizes the constant step-size convergence analysis under the domain-restricted
$(\theta, \mu)$-PL condition (`SatisfiesThetaPLOn`), including the generic PL constant-step
recursion lemma, the non-asymptotic and horizon-tuned convergence theorems for Stochastic Gradient
Descent (`SGD`, under `SGDAssumptionsOn`) and Random Reshuffling (`RR`, under `RRAssumptionsOn`),
a concrete quadratic counterexample demonstrating the typographical slip $2\xi_s \beta^{\omega_s}$
(repaired to $2\zeta_s \beta^{\omega_s}$) in the tuned constant-step SGD theorem, and a
non-vacuous $\theta = 3/4 > 1/2$ stochastic SGD witness, in Lean 4 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05637.pl_const_recursion_rate`:
  non-asymptotic bound
  $y_K \le 2\zeta \alpha^{\omega/\varrho} + y_0 \exp(-\xi \alpha^{1/\varrho} K)$ for nonlinear
  $(\theta, \mu)$-PL recursions with constant step sizes.
* `Papers.arxiv_2406_05637.sgd_const_rate`,
  `Papers.arxiv_2406_05637.sgd_const_tuned_rate`:
  non-asymptotic and horizon-tuned convergence rates for SGD with constant step size under
  `SGDAssumptionsOn D` and `SatisfiesThetaPLOn D`
  (with the sharp factor $2\zeta_s \beta^{\omega_s}$).
* `Papers.arxiv_2406_05637.sgd_const_source_typo_counterexample`:
  concrete probability-space and scalar-quadratic counterexample satisfying all standing SGD and
  $(\theta, \mu)$-PL assumptions (`θ = 1/2`, `μ = L = 1`, `A = 0`, `σ = 4`, `K = 3`, `x^0 = 0`,
  Rademacher gradient noise) on which the printed factor $2\xi_s \beta^{\omega_s}$ fails.
* `Papers.arxiv_2406_05637.exists_nontrivial_sgd_thetaPLOn_witness`:
  non-vacuous $\theta = 3 / 4 > 1 / 2$ stochastic quartic witness on `D = Set.Icc (-1 : ℝ) 1`
  with `0 < optGap P f (x 0)` instantiating `sgd_const_rate`.
* `Papers.arxiv_2406_05637.rr_const_rate`,
  `Papers.arxiv_2406_05637.rr_const_tuned_rate`:
  non-asymptotic and horizon-tuned convergence rates for Random Reshuffling with constant step size
  under `RRAssumptionsOn D` and `SatisfiesThetaPLOn D`.
* `Papers.arxiv_2406_05637.sgdAlphaBar_pos_and_relaxation`,
  `Papers.arxiv_2406_05637.rrAlphaBar_pos_and_relaxation`:
  bridge lemmas connecting `sgdAlphaBar` and `rrAlphaBar` to `SatisfiesPLRelaxationBound` and the
  smoothness step-size thresholds `1 / L` and `1 / (2 * L)`.

## Source correspondence

From `main.tex`:

* `\label{eq:stepsize-ub}`: `sgdAlphaBar_pos_and_relaxation`, `rrAlphaBar_pos_and_relaxation`.
* `\label{lem:constant}`: `pl_const_recursion_rate`.
* `\label{thm:sgd_const}`:
  `sgd_const_rate`, `sgd_const_tuned_rate`, `sgd_const_source_typo_counterexample`,
  `exists_nontrivial_sgd_thetaPLOn_witness`.
* `\label{thm:rr_const}`:
  `rr_const_rate`, `rr_const_tuned_rate`.

## Formalization Notes

* In `\label{thm:sgd_const}`, equation `\label{eq:sgd_const2}` (`main.tex` line 1731), substituting
  $\alpha = (\beta \log(K) / K)^{\varrho_s}$ into $2\zeta_s \alpha^{1/(2\theta)}$ yields the
  leading coefficient $2\zeta_s \beta^{\omega_s}$ (using $\varrho_s / (2\theta) = \omega_s$),
  whereas equation `\label{eq:sgd_const2}` prints $2\xi_s \beta^{\omega_s}$ (compare the
  corresponding RR theorem `\label{thm:rr_const}`, equation `\label{eq:rr_const2}`, which prints
  $2\bar{\zeta}_r$). Formalized in `sgd_const_source_typo_counterexample` and repaired in
  `sgd_const_tuned_rate`.
* Because global `HasLipschitzGrad` (`0 < L`) and global `SatisfiesThetaPL` (`1/2 < θ`) force
  `f = fStar f` (`eq_fStar_of_hasLipschitzGrad_of_thetaPL_gt_half`), all SGD and RR theorems here
  are formulated on convex invariant domains `D : Set E` via `SGDAssumptionsOn D`,
  `RRAssumptionsOn D`, and `SatisfiesThetaPLOn D`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_05637

/-! ### Admissibility Bridge Lemmas for `sgdAlphaBar` and `rrAlphaBar` -/

/-- Positivity and relaxation properties of `plVarro`, `plOmega`, `plZeta`, `plXi` on the canonical
domain `θ ∈ [1 / 2, 1]`, `1 < τ`, `0 < δ`, `0 < l₂`, `0 ≤ l₃`. -/
theorem pl_params_pos {θ τ δ l₂ l₃ : ℝ} (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1) (hτ : 1 < τ)
    (hδ : 0 < δ) (hl₂ : 0 < l₂) (hl₃ : 0 ≤ l₃) :
    0 < plVarro θ τ ∧ 0 < plOmega θ τ ∧ 0 ≤ plZeta θ δ l₂ l₃ ∧ 0 < plXi θ δ l₂ l₃ := by
  have hden : 0 < (2 * θ - 1) * τ + 1 := by nlinarith [hθ.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [plVarro_def]; exact div_pos (by linarith [hθ.1]) hden
  · rw [plOmega_def]; exact div_pos (by linarith) hden
  · rw [plZeta_def]; exact le_trans (by positivity) (le_max_right _ _)
  · rw [plXi_eq_max hθ hδ hl₂ hl₃]
    exact lt_of_lt_of_le (mul_pos (mul_pos (mul_pos (by linarith [hθ.1]) (plAuxFactor_pos θ)) hl₂)
      (Real.rpow_pos_of_pos hδ _)) (le_max_left _ _)

/-- Bridge lemma for `sgdAlphaBar`: when `θ ∈ [1 / 2, 1]`, `0 < L`, `0 ≤ A`, `0 < μ`,
we have `0 < sgdAlphaBar θ L A μ σ`, `sgdAlphaBar θ L A μ σ ≤ 1 / L`, and
`SatisfiesPLRelaxationBound θ 2 1 (A * L / 2) μ (L * σ ^ 2 / 2) (sgdAlphaBar θ L A μ σ)`. -/
theorem sgdAlphaBar_pos_and_relaxation {θ L A μ σ : ℝ} (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hL : 0 < L) (hA : 0 ≤ A) (hμ : 0 < μ) :
    0 < sgdAlphaBar θ L A μ σ ∧
      sgdAlphaBar θ L A μ σ ≤ 1 / L ∧
      SatisfiesPLRelaxationBound θ 2 1 (A * L / 2) μ (L * σ ^ 2 / 2)
        (sgdAlphaBar θ L A μ σ) := by
  have hmatch := sgd_params_eq_generic θ L μ σ
  have hp := pl_params_pos hθ one_lt_two zero_lt_one hμ (show 0 ≤ L * σ ^ 2 / 2 by positivity)
  have hxi_pos : 0 < sgdXi θ L μ σ := by rw [hmatch.2.2.2]; exact hp.2.2.2
  have hvarro_pos : 0 < sgdVarro θ := by rw [hmatch.1]; exact hp.1
  have hmin_r_pos : 0 < min ((sgdXi θ L μ σ) ^ (-sgdVarro θ)) (1 / L) :=
    lt_min (Real.rpow_pos_of_pos hxi_pos _) (one_div_pos.mpr hL)
  have hbar_pos : 0 < sgdAlphaBar θ L A μ σ := by
    rw [sgdAlphaBar_def]
    split_ifs with hApos
    · exact lt_min (Real.rpow_pos_of_pos (div_pos (mul_pos (mul_pos (by linarith [hθ.1])
        (plAuxFactor_pos θ)) hμ) (mul_pos hApos hL)) _) hmin_r_pos
    · exact hmin_r_pos
  have hbar_le_L : sgdAlphaBar θ L A μ σ ≤ 1 / L := by
    rw [sgdAlphaBar_def]
    split_ifs
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  have hbar_le_xi : sgdAlphaBar θ L A μ σ ≤ (sgdXi θ L μ σ) ^ (-sgdVarro θ) := by
    rw [sgdAlphaBar_def]
    split_ifs
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact min_le_left _ _
  refine ⟨hbar_pos, hbar_le_L, ?_, ?_⟩
  · rcases eq_or_lt_of_le hA with rfl | hApos
    · simp only [zero_mul, zero_div]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith [hθ.1]) (plAuxFactor_pos θ).le) hμ.le)
        (by simp)
    · have hbar_le1 : sgdAlphaBar θ L A μ σ ≤
          (2 * θ * plAuxFactor θ * μ / (A * L)) ^ (2 * θ) := by
        rw [sgdAlphaBar_def, ite_eq_left_iff.mpr fun h ↦ (h hApos).elim]
        exact min_le_left _ _
      have h2θ_pos : 0 < 2 * θ := by linarith [hθ.1]
      have hθ_ne : θ ≠ 0 := by linarith [hθ.1]
      have hbase_nn : 0 ≤ 2 * θ * plAuxFactor θ * μ / (A * L) :=
        div_nonneg (mul_nonneg (mul_nonneg h2θ_pos.le (plAuxFactor_pos θ).le) hμ.le)
          (mul_nonneg hApos.le hL.le)
      have hpow := Real.rpow_le_rpow hbar_pos.le hbar_le1 (show 0 ≤ (2 - 1) / (2 * θ) by positivity)
      rw [← Real.rpow_mul hbase_nn,
        show (2 * θ) * ((2 - 1) / (2 * θ)) = 1 by field_simp [hθ_ne]; ring,
        Real.rpow_one] at hpow
      have hm := mul_le_mul_of_nonneg_left hpow (show 0 ≤ A * L / 2 by positivity)
      have hrhs : (A * L / 2) * (2 * θ * plAuxFactor θ * μ / (A * L)) =
          θ * plAuxFactor θ * μ * (1 : ℝ) ^ (2 * θ - 1) := by
        rw [Real.one_rpow]
        field_simp [hApos.ne', hL.ne']
      linarith
  · rw [← hmatch.2.2.2, ← hmatch.1]
    have hpow := Real.rpow_le_rpow hbar_pos.le hbar_le_xi (one_div_nonneg.mpr hvarro_pos.le)
    rw [← Real.rpow_mul hxi_pos.le,
      show -sgdVarro θ * (1 / sgdVarro θ) = -1 by field_simp [hvarro_pos.ne'],
      Real.rpow_neg_one] at hpow
    have hm := mul_le_mul_of_nonneg_left hpow hxi_pos.le
    rwa [mul_inv_cancel₀ hxi_pos.ne'] at hm

/-- Bridge lemma for `rrAlphaBar`: when `1 ≤ N`, `θ ∈ [1 / 2, 1]`, `0 < L`, `0 ≤ A`, `0 < μ`,
we have `0 < rrAlphaBar N θ L A μ σ`, `rrAlphaBar N θ L A μ σ ≤ 1 / (2 * L)`, and
`SatisfiesPLRelaxationBound θ 3 (N ^ (-1 / (2 * θ))) (A * L ^ 2 / (2 * N)) (μ / 2)`
`(L ^ 2 * σ ^ 2 / (2 * N)) (rrAlphaBar N θ L A μ σ)`. -/
theorem rrAlphaBar_pos_and_relaxation {N : ℕ} (hN : 1 ≤ N) {θ L A μ σ : ℝ}
    (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1) (hL : 0 < L) (hA : 0 ≤ A) (hμ : 0 < μ) :
    0 < rrAlphaBar N θ L A μ σ ∧
      rrAlphaBar N θ L A μ σ ≤ 1 / (2 * L) ∧
      SatisfiesPLRelaxationBound θ 3 ((N : ℝ) ^ (-1 / (2 * θ))) (A * L ^ 2 / (2 * (N : ℝ)))
        (μ / 2) (L ^ 2 * σ ^ 2 / (2 * (N : ℝ))) (rrAlphaBar N θ L A μ σ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ_pos : 0 < (N : ℝ) ^ (-1 / (2 * θ)) := Real.rpow_pos_of_pos hNpos _
  have hmatch := rr_params_eq_generic (L := L) (σ := σ) hN hθ hμ
  have hp := pl_params_pos hθ (by norm_num : (1 : ℝ) < 3) hδ_pos (half_pos hμ)
    (show 0 ≤ L ^ 2 * σ ^ 2 / (2 * (N : ℝ)) by positivity)
  have hxi_pos : 0 < rrXi N θ L μ σ := by rw [hmatch.2.2.2]; exact hp.2.2.2
  have hxibar_pos : 0 < rrXiBar θ L μ σ := by
    have hden_pos : 0 < (N : ℝ) ^ (1 - 1 / (2 * θ)) := Real.rpow_pos_of_pos hNpos _
    rw [rrXi_def, div_pos_iff_of_pos_right hden_pos] at hxi_pos
    exact hxi_pos
  have hvarro_pos : 0 < rrVarro θ := by rw [hmatch.1]; exact hp.1
  have hinv_xi : (N : ℝ) ^ (1 - 1 / (2 * θ)) / rrXiBar θ L μ σ = (rrXi N θ L μ σ)⁻¹ := by
    rw [rrXi_def, inv_div]
  have hmin_r_pos : 0 <
      min (((N : ℝ) ^ (1 - 1 / (2 * θ)) / rrXiBar θ L μ σ) ^ (rrVarro θ)) (1 / (2 * L)) :=
    lt_min (Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hNpos _) hxibar_pos) _)
      (by positivity)
  have hbar_pos : 0 < rrAlphaBar N θ L A μ σ := by
    rw [rrAlphaBar_def]
    split_ifs with hApos
    · exact lt_min (Real.rpow_pos_of_pos (div_pos
        (mul_pos (mul_pos (mul_pos (by linarith [hθ.1]) (plAuxFactor_pos θ)) hμ)
          (Real.rpow_pos_of_pos hNpos _))
        (mul_pos hApos (sq_pos_of_pos hL))) _) hmin_r_pos
    · exact hmin_r_pos
  have hbar_le_2L : rrAlphaBar N θ L A μ σ ≤ 1 / (2 * L) := by
    rw [rrAlphaBar_def]
    split_ifs
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  have hbar_le_xi : rrAlphaBar N θ L A μ σ ≤
      ((N : ℝ) ^ (1 - 1 / (2 * θ)) / rrXiBar θ L μ σ) ^ (rrVarro θ) := by
    rw [rrAlphaBar_def]
    split_ifs
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact min_le_left _ _
  refine ⟨hbar_pos, hbar_le_2L, ?_, ?_⟩
  · rcases eq_or_lt_of_le hA with rfl | hApos
    · simp only [zero_mul, zero_div]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith [hθ.1]) (plAuxFactor_pos θ).le)
        (by positivity)) (Real.rpow_nonneg hδ_pos.le _)
    · have hbar_le1 : rrAlphaBar N θ L A μ σ ≤
          (((θ * plAuxFactor θ * μ * (N : ℝ) ^ (1 / (2 * θ))) / (A * L ^ 2)) ^ θ) := by
        rw [rrAlphaBar_def, ite_eq_left_iff.mpr fun h ↦ (h hApos).elim]
        exact min_le_left _ _
      have hθ_pos : 0 < θ := by linarith [hθ.1]
      have hexp_eq : (3 - 1) / (2 * θ) = 1 / θ := by field_simp [hθ_pos.ne']; ring
      rw [hexp_eq]
      have hbase_nn : 0 ≤ (θ * plAuxFactor θ * μ * (N : ℝ) ^ (1 / (2 * θ))) / (A * L ^ 2) :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hθ_pos.le (plAuxFactor_pos θ).le) hμ.le)
          (Real.rpow_nonneg hNpos.le _)) (mul_nonneg hApos.le (sq_nonneg L))
      have hpow := Real.rpow_le_rpow hbar_pos.le hbar_le1 (one_div_nonneg.mpr hθ_pos.le)
      rw [← Real.rpow_mul hbase_nn,
        show θ * (1 / θ) = 1 by field_simp [hθ_pos.ne'], Real.rpow_one] at hpow
      have hm := mul_le_mul_of_nonneg_left hpow
        (show 0 ≤ A * L ^ 2 / (2 * (N : ℝ)) by positivity)
      have hNpow : ((N : ℝ) ^ (-1 / (2 * θ))) ^ (2 * θ - 1) =
          (N : ℝ) ^ (1 / (2 * θ) - 1) := by
        rw [← Real.rpow_mul hNpos.le]
        congr 1; field_simp [hθ_pos.ne']; ring
      have hNprod : (N : ℝ)⁻¹ * (N : ℝ) ^ (1 / (2 * θ)) = (N : ℝ) ^ (1 / (2 * θ) - 1) := by
        rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNpos]
        congr 1; ring
      have hrhs : (A * L ^ 2 / (2 * (N : ℝ))) *
          ((θ * plAuxFactor θ * μ * (N : ℝ) ^ (1 / (2 * θ))) / (A * L ^ 2)) =
          θ * plAuxFactor θ * (μ / 2) * ((N : ℝ) ^ (-1 / (2 * θ))) ^ (2 * θ - 1) := by
        rw [hNpow, ← hNprod]
        field_simp [hApos.ne', hL.ne', hNpos.ne']
      linarith
  · rw [← hmatch.2.2.2, ← hmatch.1]
    rw [hinv_xi, Real.inv_rpow hxi_pos.le, ← Real.rpow_neg hxi_pos.le] at hbar_le_xi
    have hpow := Real.rpow_le_rpow hbar_pos.le hbar_le_xi (one_div_nonneg.mpr hvarro_pos.le)
    rw [← Real.rpow_mul hxi_pos.le,
      show -rrVarro θ * (1 / rrVarro θ) = -1 by field_simp [hvarro_pos.ne'],
      Real.rpow_neg_one] at hpow
    have hm := mul_le_mul_of_nonneg_left hpow hxi_pos.le
    rwa [mul_inv_cancel₀ hxi_pos.ne'] at hm

/-! ### Constant Step-Size PL Recursion Lemma and SGD / RR Rates -/

/-- Constant step-size bound for nonlinear `(θ, μ)`-PL recursions:
`y_K ≤ 2 * plZeta θ δ l₂ l₃ * α ^ (plOmega θ τ / plVarro θ τ)`
`  + y 0 * exp (-plXi θ δ l₂ l₃ * α ^ (1 / plVarro θ τ) * K)`. -/
theorem pl_const_recursion_rate {y : ℕ → ℝ} {θ τ δ l₁ l₂ l₃ α : ℝ} {K : ℕ}
    (hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1) (hτ : 1 < τ) (hδ : 0 < δ)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 < l₂) (hl₃ : 0 ≤ l₃)
    (hα_pos : 0 < α) (hBar : SatisfiesPLRelaxationBound θ τ δ l₁ l₂ l₃ α)
    (hy_nn : ∀ k ≤ K, 0 ≤ y k)
    (hrec : ∀ k < K,
      y (k + 1) ≤ (1 + l₁ * α ^ τ) * y k - l₂ * α * (y k) ^ (2 * θ) + l₃ * α ^ τ) :
    y K ≤ 2 * plZeta θ δ l₂ l₃ * α ^ (plOmega θ τ / plVarro θ τ) +
      y 0 * Real.exp (-plXi θ δ l₂ l₃ * α ^ (1 / plVarro θ τ) * (K : ℝ)) := by
  let ξ := plXi θ δ l₂ l₃
  let ζ := plZeta θ δ l₂ l₃
  let q := plOmega θ τ / plVarro θ τ
  have hp := pl_params_pos hθ hτ hδ hl₂ hl₃
  have hξ_pos : 0 < ξ := hp.2.2.2
  have hvarro_pos : 0 < plVarro θ τ := hp.1
  have hq_eq : τ - 1 / plVarro θ τ = q := by
    dsimp [q]
    rw [plOmega_def, plVarro_def]
    have h2θ_ne : (2 * θ) ≠ 0 := by linarith [hθ.1]
    have hden_ne : ((2 * θ - 1) * τ + 1) ≠ 0 := by nlinarith [hθ.1]
    have hdiv2 : ((τ - 1) / ((2 * θ - 1) * τ + 1)) / ((2 * θ) / ((2 * θ - 1) * τ + 1)) =
        (τ - 1) / (2 * θ) := div_div_div_cancel_right₀ hden_ne (τ - 1) (2 * θ)
    rw [hdiv2, one_div_div, sub_eq_iff_eq_add, ← add_div, eq_div_iff h2θ_ne]
    ring
  let a : ℝ := ξ * α ^ (1 / plVarro θ τ)
  let b : ℝ := 2 * ζ * ξ * α ^ τ
  have ha_pos : 0 < a := mul_pos hξ_pos (Real.rpow_pos_of_pos hα_pos _)
  have ha_le1 : a ≤ 1 := hBar.2
  have hb_over_a : b / a = 2 * ζ * α ^ q := by
    dsimp [a, b]
    have hα_div : α ^ τ / α ^ (1 / plVarro θ τ) = α ^ q := by
      rw [← Real.rpow_sub hα_pos, hq_eq]
    calc (2 * ζ * ξ * α ^ τ) / (ξ * α ^ (1 / plVarro θ τ))
        = 2 * ζ * (α ^ τ / α ^ (1 / plVarro θ τ)) := by field_simp [hξ_pos.ne']
      _ = 2 * ζ * α ^ q := by rw [hα_div]
  have hstep : ∀ k < K, y (k + 1) ≤ (1 - a) * y k + b := fun k hk ↦
    pl_nonlinear_to_linear_step hθ hτ hδ hl₁ hl₂ hl₃ hBar hα_pos le_rfl
      (hy_nn k hk.le) (hrec k hk)
  have hind : ∀ n ≤ K, y n ≤ (b / a) + (1 - a) ^ n * y 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      have hb_nn : 0 ≤ b / a := by
        rw [hb_over_a]
        exact mul_nonneg (mul_nonneg zero_le_two hp.2.2.1) (Real.rpow_nonneg hα_pos.le _)
      simp only [pow_zero, one_mul]
      linarith
    | succ j ih =>
      intro hjK
      have hj_lt : j < K := Nat.lt_of_succ_le hjK
      have hs := hstep j hj_lt
      have h1a_nn : 0 ≤ 1 - a := sub_nonneg.mpr ha_le1
      calc y (j + 1) ≤ (1 - a) * y j + b := hs
        _ ≤ (1 - a) * ((b / a) + (1 - a) ^ j * y 0) + b :=
            add_le_add_left (mul_le_mul_of_nonneg_left (ih hj_lt.le) h1a_nn) b
        _ = (b / a) + (1 - a) ^ (j + 1) * y 0 := by
            rw [pow_succ']
            field_simp [ha_pos.ne']
            ring
  have hK_bound := hind K le_rfl
  rw [hb_over_a] at hK_bound
  have hexp_bound : (1 - a) ^ K ≤ Real.exp (-a * (K : ℝ)) := by
    have h1a_le : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr ha_le1) h1a_le K
    rwa [← Real.exp_nat_mul, mul_comm (K : ℝ) (-a)] at hpow
  have hm := mul_le_mul_of_nonneg_right hexp_bound (hy_nn 0 (Nat.zero_le K))
  have heq_exp : -a * (K : ℝ) = -ξ * α ^ (1 / plVarro θ τ) * (K : ℝ) := by dsimp [a]; ring
  rw [heq_exp] at hm
  exact hK_bound.trans (add_le_add le_rfl (hm.trans_eq (mul_comm _ _)))

/-- Non-asymptotic convergence rate for SGD with constant step size `0 < α ≤ sgdAlphaBar`. -/
theorem sgd_const_rate {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) {D : Set E} {K : ℕ} {L A σ θ μ α : ℝ} {f : E → ℝ} {gradF : E → E}
    {x g : ℕ → Ω → E} (htraj : IsSGDTrajectory K (fun _ ↦ α) x g)
    (hassm : SGDAssumptionsOn D P ℱ K L A σ f gradF x g)
    (hPL : SatisfiesThetaPLOn D θ μ f gradF)
    (hα_pos : 0 < α) (hα_le : α ≤ sgdAlphaBar θ L A μ σ) :
    optGap P f (x K) ≤
      2 * sgdZeta θ L μ σ * α ^ (1 / (2 * θ)) +
        optGap P f (x 0) * Real.exp (-sgdXi θ L μ σ * α ^ (1 / sgdVarro θ) * (K : ℝ)) := by
  have hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1 := hPL.1
  have hμ : 0 < μ := hPL.2.1
  have hbdd : BddBelow (Set.range f) := hPL.2.2.1
  have hL : 0 < L := hassm.1
  have hA : 0 ≤ A := hassm.2.2.1
  obtain ⟨hbar_pos, hbar_le_L, hbar_rel⟩ := sgdAlphaBar_pos_and_relaxation hθ hL hA hμ
  have hα_rel : SatisfiesPLRelaxationBound θ 2 1 (A * L / 2) μ (L * σ ^ 2 / 2) α := by
    refine ⟨?_, ?_⟩
    · have hp := Real.rpow_le_rpow hα_pos.le hα_le (show 0 ≤ (2 - 1) / (2 * θ) by
        have : 0 < 2 * θ := by linarith [hθ.1]
        positivity)
      exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans hbar_rel.1
    · have hp_varro : 0 < plVarro θ 2 :=
        (pl_params_pos hθ one_lt_two zero_lt_one hμ (by positivity)).1
      have hp_xi : 0 < plXi θ 1 μ (L * σ ^ 2 / 2) :=
        (pl_params_pos hθ one_lt_two zero_lt_one hμ (by positivity)).2.2.2
      have hp := Real.rpow_le_rpow hα_pos.le hα_le (one_div_nonneg.mpr hp_varro.le)
      exact (mul_le_mul_of_nonneg_left hp hp_xi.le).trans hbar_rel.2
  have hmatch := sgd_params_eq_generic θ L μ σ
  have hrec : ∀ k < K,
      optGap P f (x (k + 1)) ≤
        (1 + (A * L / 2) * α ^ (2 : ℝ)) * optGap P f (x k) -
          μ * α * (optGap P f (x k)) ^ (2 * θ) + (L * σ ^ 2 / 2) * α ^ (2 : ℝ) := by
    intro k hk
    have hd := sgd_descent_step P ℱ htraj hassm hPL hk hα_pos (hα_le.trans hbar_le_L)
    rw [Real.rpow_two]
    linarith
  have hconst := pl_const_recursion_rate (y := fun k ↦ optGap P f (x k))
    hθ one_lt_two zero_lt_one (show 0 ≤ A * L / 2 by positivity) hμ
    (show 0 ≤ L * σ ^ 2 / 2 by positivity) hα_pos hα_rel
    (fun k _ ↦ optGap_nonneg P hbdd (x k)) hrec
  rw [← hmatch.1, ← hmatch.2.1, ← hmatch.2.2.1, ← hmatch.2.2.2] at hconst
  have hquot : sgdOmega θ / sgdVarro θ = 1 / (2 * θ) := by
    rw [sgdOmega_def, sgdVarro_def]
    have h4θ : 4 * θ - 1 ≠ 0 := by linarith [hθ.1]
    have h2θ : 2 * θ ≠ 0 := by linarith [hθ.1]
    field_simp [h4θ, h2θ]
  rwa [hquot] at hconst

/-- Horizon-tuned convergence rate for SGD with constant step size
`α = (β * log K / K) ^ (sgdVarro θ)` (`2 ≤ K`), establishing the sharp leading factor
`2 * sgdZeta θ L μ σ * β ^ (sgdOmega θ)` (fixing the printed `2 * ξ_s` slip). -/
theorem sgd_const_tuned_rate {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m) {D : Set E} {K : ℕ} (hK : 2 ≤ K) {L A σ θ μ β : ℝ} {f : E → ℝ}
    {gradF : E → E} {x g : ℕ → Ω → E}
    (htraj : IsSGDTrajectory K
      (fun _ ↦ (β * Real.log (K : ℝ) / (K : ℝ)) ^ (sgdVarro θ)) x g)
    (hassm : SGDAssumptionsOn D P ℱ K L A σ f gradF x g)
    (hPL : SatisfiesThetaPLOn D θ μ f gradF)
    (hβ : sgdOmega θ / sgdXi θ L μ σ ≤ β)
    (hK_large : β * Real.log (K : ℝ) / (sgdAlphaBar θ L A μ σ) ^ (1 / sgdVarro θ) ≤ (K : ℝ)) :
    optGap P f (x K) ≤
      2 * sgdZeta θ L μ σ * β ^ (sgdOmega θ) * (Real.log (K : ℝ) / (K : ℝ)) ^ (sgdOmega θ) +
        optGap P f (x 0) * (K : ℝ) ^ (-β * sgdXi θ L μ σ) ∧
      optGap P f (x K) ≤
        (2 * sgdZeta θ L μ σ * β ^ (sgdOmega θ) +
          optGap P f (x 0) * (Real.log 2) ^ (-sgdOmega θ)) *
          (Real.log (K : ℝ) / (K : ℝ)) ^ (sgdOmega θ) := by
  have hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1 := hPL.1
  have hμ : 0 < μ := hPL.2.1
  have hbdd : BddBelow (Set.range f) := hPL.2.2.1
  have hL : 0 < L := hassm.1
  have hA : 0 ≤ A := hassm.2.2.1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_gt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos hK_gt1
  have hmatch := sgd_params_eq_generic θ L μ σ
  have hp := pl_params_pos hθ one_lt_two zero_lt_one hμ (show 0 ≤ L * σ ^ 2 / 2 by positivity)
  have hvarro_pos : 0 < sgdVarro θ := by rw [hmatch.1]; exact hp.1
  have homega_pos : 0 < sgdOmega θ := by rw [hmatch.2.1]; exact hp.2.1
  have hxi_pos : 0 < sgdXi θ L μ σ := by rw [hmatch.2.2.2]; exact hp.2.2.2
  have hβ_pos : 0 < β := lt_of_lt_of_le (div_pos homega_pos hxi_pos) hβ
  obtain ⟨hbar_pos, _, _⟩ := sgdAlphaBar_pos_and_relaxation hθ hL hA hμ
  let α : ℝ := (β * Real.log (K : ℝ) / (K : ℝ)) ^ (sgdVarro θ)
  have hbase_pos : 0 < β * Real.log (K : ℝ) / (K : ℝ) := by positivity
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hbase_pos _
  have hα_le : α ≤ sgdAlphaBar θ L A μ σ := by
    have hdiv_le : β * Real.log (K : ℝ) / (K : ℝ) ≤ (sgdAlphaBar θ L A μ σ) ^ (1 / sgdVarro θ) := by
      rw [div_le_iff₀ hKpos]
      have hm := (div_le_iff₀ (Real.rpow_pos_of_pos hbar_pos _)).mp hK_large
      linarith [show (K : ℝ) * (sgdAlphaBar θ L A μ σ) ^ (1 / sgdVarro θ) =
        (sgdAlphaBar θ L A μ σ) ^ (1 / sgdVarro θ) * (K : ℝ) by ring]
    have hp1 := Real.rpow_le_rpow hbase_pos.le hdiv_le hvarro_pos.le
    rwa [← Real.rpow_mul hbar_pos.le,
      show (1 / sgdVarro θ) * sgdVarro θ = 1 by field_simp [hvarro_pos.ne'],
      Real.rpow_one] at hp1
  have hmain := sgd_const_rate P ℱ htraj hassm hPL hα_pos hα_le
  have hα_pow1 : α ^ (1 / (2 * θ)) =
      β ^ (sgdOmega θ) * (Real.log (K : ℝ) / (K : ℝ)) ^ (sgdOmega θ) := by
    dsimp [α]
    rw [← Real.rpow_mul hbase_pos.le]
    have hexp : sgdVarro θ * (1 / (2 * θ)) = sgdOmega θ := by
      rw [sgdVarro_def, sgdOmega_def]
      have hθ_ne : θ ≠ 0 := by linarith [hθ.1]
      have h4θ : 4 * θ - 1 ≠ 0 := by linarith [hθ.1]
      field_simp [hθ_ne, h4θ]
    have hsplit : β * Real.log (K : ℝ) / (K : ℝ) = β * (Real.log (K : ℝ) / (K : ℝ)) :=
      mul_div_assoc _ _ _
    rw [hexp, hsplit, Real.mul_rpow hβ_pos.le (by positivity)]
  have hα_pow2 : α ^ (1 / sgdVarro θ) = β * Real.log (K : ℝ) / (K : ℝ) := by
    dsimp [α]
    rw [← Real.rpow_mul hbase_pos.le,
      show sgdVarro θ * (1 / sgdVarro θ) = 1 by field_simp [hvarro_pos.ne'],
      Real.rpow_one]
  have hexp_eq : Real.exp (-sgdXi θ L μ σ * α ^ (1 / sgdVarro θ) * (K : ℝ)) =
      (K : ℝ) ^ (-β * sgdXi θ L μ σ) := by
    rw [hα_pow2, Real.rpow_def_of_pos hKpos]
    congr 1
    field_simp [hKpos.ne']
  rw [hα_pow1, hexp_eq] at hmain
  have hmain' : optGap P f (x K) ≤
      2 * sgdZeta θ L μ σ * β ^ (sgdOmega θ) * (Real.log (K : ℝ) / (K : ℝ)) ^ (sgdOmega θ) +
        optGap P f (x 0) * (K : ℝ) ^ (-β * sgdXi θ L μ σ) := by linarith
  refine ⟨hmain', ?_⟩
  have hβxi : sgdOmega θ ≤ β * sgdXi θ L μ σ := (div_le_iff₀ hxi_pos).mp hβ
  have hK_rpow_le : (K : ℝ) ^ (-β * sgdXi θ L μ σ) ≤ (K : ℝ) ^ (-sgdOmega θ) :=
    Real.rpow_le_rpow_of_exponent_le hK_gt1.le (by linarith)
  have hlogK_ge : Real.log 2 ≤ Real.log (K : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hK)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK_le_log : (K : ℝ) ^ (-sgdOmega θ) ≤
      (Real.log 2) ^ (-sgdOmega θ) * (Real.log (K : ℝ) / (K : ℝ)) ^ (sgdOmega θ) := by
    have hlog_pow : (Real.log 2) ^ (sgdOmega θ) ≤ (Real.log (K : ℝ)) ^ (sgdOmega θ) :=
      Real.rpow_le_rpow hlog2_pos.le hlogK_ge homega_pos.le
    have hdiv_pow : (Real.log (K : ℝ) / (K : ℝ)) ^ (sgdOmega θ) =
        (Real.log (K : ℝ)) ^ (sgdOmega θ) * (K : ℝ) ^ (-sgdOmega θ) := by
      rw [div_eq_mul_inv, Real.mul_rpow hlogK_pos.le (inv_nonneg.mpr hKpos.le),
        Real.inv_rpow hKpos.le, ← Real.rpow_neg hKpos.le]
    rw [hdiv_pow, ← mul_assoc]
    have hprod_ge1 : 1 ≤ (Real.log 2) ^ (-sgdOmega θ) * (Real.log (K : ℝ)) ^ (sgdOmega θ) := by
      have h1 : (Real.log 2) ^ (-sgdOmega θ) * (Real.log 2) ^ (sgdOmega θ) = 1 := by
        rw [← Real.rpow_add hlog2_pos, neg_add_cancel, Real.rpow_zero]
      calc (1 : ℝ) = (Real.log 2) ^ (-sgdOmega θ) * (Real.log 2) ^ (sgdOmega θ) := h1.symm
        _ ≤ (Real.log 2) ^ (-sgdOmega θ) * (Real.log (K : ℝ)) ^ (sgdOmega θ) :=
            mul_le_mul_of_nonneg_left hlog_pow (by positivity)
    calc (K : ℝ) ^ (-sgdOmega θ) = 1 * (K : ℝ) ^ (-sgdOmega θ) := (one_mul _).symm
      _ ≤ ((Real.log 2) ^ (-sgdOmega θ) * (Real.log (K : ℝ)) ^ (sgdOmega θ)) *
            (K : ℝ) ^ (-sgdOmega θ) :=
          mul_le_mul_of_nonneg_right hprod_ge1 (by positivity)
  have hy0_nn : 0 ≤ optGap P f (x 0) := optGap_nonneg P hbdd (x 0)
  have h2 := mul_le_mul_of_nonneg_left (hK_rpow_le.trans hK_le_log) hy0_nn
  linarith [show (2 * sgdZeta θ L μ σ * β ^ (sgdOmega θ) +
      optGap P f (x 0) * (Real.log 2) ^ (-sgdOmega θ)) *
      (Real.log (K : ℝ) / (K : ℝ)) ^ (sgdOmega θ) =
    2 * sgdZeta θ L μ σ * β ^ (sgdOmega θ) * (Real.log (K : ℝ) / (K : ℝ)) ^ (sgdOmega θ) +
      optGap P f (x 0) * ((Real.log 2) ^ (-sgdOmega θ) *
        (Real.log (K : ℝ) / (K : ℝ)) ^ (sgdOmega θ)) by ring]

/-- Concrete counterexample on genuine probability-space and scalar-quadratic carriers showing
that the printed coefficient `2 * sgdXi θ L μ σ * β ^ (sgdOmega θ)` in the tuned constant-step
SGD bound cannot hold as stated (it is a typographical slip for
`2 * sgdZeta θ L μ σ * β ^ (sgdOmega θ)`): on `Ω = Bool` with uniform probability measure,
canonical filtration, `f(z) = z^2 / 2`, `θ = 1 / 2`, `μ = L = 1`, `A = 0`, `σ = 4`, `K = 3`,
`β = 2`, and `x^0 = 0`, every standing and local assumption holds, yet the printed formula falls
strictly below `optGap P f (x K)`. -/
theorem sgd_const_source_typo_counterexample :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ m) (K : ℕ) (L A σ θ μ β : ℝ) (f gradF : ℝ → ℝ)
      (x g : ℕ → Ω → ℝ),
      2 ≤ K ∧
        IsSGDTrajectory K
          (fun _ ↦ (β * Real.log (K : ℝ) / (K : ℝ)) ^ (sgdVarro θ)) x g ∧
        SGDAssumptionsOn Set.univ P ℱ K L A σ f gradF x g ∧
        SatisfiesThetaPL θ μ f gradF ∧
        sgdOmega θ / sgdXi θ L μ σ ≤ β ∧
        β * Real.log (K : ℝ) / (sgdAlphaBar θ L A μ σ) ^ (1 / sgdVarro θ) ≤ (K : ℝ) ∧
        2 * sgdXi θ L μ σ * β ^ (sgdOmega θ) * (Real.log (K : ℝ) / (K : ℝ)) ^ (sgdOmega θ) +
            optGap P f (x 0) * (K : ℝ) ^ (-β * sgdXi θ L μ σ) <
          optGap P f (x K) := by
  let P : Measure Bool :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have hP_univ : P Set.univ = 1 := by
    simp only [P, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun k ↦ if k < 3 then ⊥ else ⊤
      mono' := fun i j hij ↦ by
        change (if i < 3 then ⊥ else ⊤) ≤ (if j < 3 then ⊥ else ⊤)
        split_ifs with hi hj hj
        · exact le_rfl
        · exact bot_le
        · omega
        · exact le_rfl
      le' := fun k ↦ by
        change (if k < 3 then ⊥ else ⊤) ≤ ⊤
        split_ifs
        · exact bot_le
        · exact le_rfl }
  let K : ℕ := 3
  let L : ℝ := 1
  let A : ℝ := 0
  let σ : ℝ := 4
  let θ : ℝ := 1 / 2
  let μ : ℝ := 1
  let β : ℝ := 2
  let α : ℝ := (β * Real.log (K : ℝ) / (K : ℝ)) ^ (sgdVarro θ)
  have hvarro_eq : sgdVarro θ = 1 := by dsimp [θ]; rw [sgdVarro_def]; norm_num
  have homega_eq : sgdOmega θ = 1 := by dsimp [θ]; rw [sgdOmega_def]; norm_num
  have hxi_eq : sgdXi θ L μ σ = 1 / 2 := by dsimp [θ, L, μ, σ]; rw [sgdXi_def]; norm_num
  have habar_eq : sgdAlphaBar θ L A μ σ = 1 := by
    dsimp [θ, L, A, μ, σ]
    rw [sgdAlphaBar_def, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim]
    rw [show sgdXi (1 / 2) 1 1 4 = 1 / 2 by rw [sgdXi_def]; norm_num,
      show sgdVarro (1 / 2) = 1 by rw [sgdVarro_def]; norm_num]
    norm_num
  have hα_eq : α = 2 * Real.log 3 / 3 := by
    dsimp [α, β, K]; rw [hvarro_eq, Real.rpow_one]
  let f : ℝ → ℝ := fun z ↦ z ^ 2 / 2
  let gradF : ℝ → ℝ := fun z ↦ z
  let g : ℕ → Bool → ℝ := fun k ω ↦ if k = 2 then (if ω then 4 else -4) else 0
  let x : ℕ → Bool → ℝ := fun k ω ↦ if k < 3 then 0 else -α * (if ω then 4 else -4)
  have hf_smooth : HasLipschitzGradOn Set.univ L f gradF := by
    refine HasLipschitzGradOn.of_hasLipschitzGrad convex_univ ?_
    refine ⟨by dsimp [L]; norm_num, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
    · have hd : HasDerivAt f z z := by
        dsimp [f]
        simpa using ((hasDerivAt_pow 2 z).div_const 2)
      rw [hasFDerivAt_iff_hasDerivAt]
      simpa [gradF, innerSL_apply_apply] using hd
    · dsimp [gradF, L]; rw [one_mul]
  have hfStar : fStar f = 0 := by
    rw [fStar_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, by rintro _ ⟨z, rfl⟩; dsimp [f]; positivity⟩ ⟨0, by dsimp [f]; norm_num⟩
    · exact le_csInf ⟨f 0, 0, rfl⟩ (by rintro _ ⟨z, rfl⟩; dsimp [f]; positivity)
  have hPL : SatisfiesThetaPL θ μ f gradF := by
    rw [satisfiesThetaPL_iff_sq]
    refine ⟨by dsimp [θ]; constructor <;> norm_num, by dsimp [μ]; norm_num,
      ⟨0, by rintro _ ⟨z, rfl⟩; dsimp [f]; positivity⟩, fun z ↦ ?_⟩
    rw [hfStar, sub_zero, Real.norm_eq_abs, sq_abs]
    dsimp [θ, μ, f, gradF]
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    linarith
  have htraj : IsSGDTrajectory K (fun _ ↦ α) x g := by
    intro k hk ω
    rw [sgdStep_def]
    dsimp [x, g, K] at hk ⊢
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · simp
    · simp
    · cases ω <;> simp
  have hlog3_bounds : (1 : ℝ) < Real.log 3 ∧ Real.log 3 < 3 / 2 := by
    constructor
    · rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      have hm6 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
      have hp6 : (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6 : ℝ)) ^ 6 :=
        pow_le_pow_left₀ (by norm_num) hm6 6
      rw [← Real.exp_nat_mul, show ((6 : ℕ) : ℝ) * (-1 / 6 : ℝ) = -1 by norm_num] at hp6
      have hprod1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
      have hm := mul_le_mul_of_nonneg_left hp6 (Real.exp_pos 1).le
      rw [hprod1] at hm
      have hnum : (5 / 6 : ℝ) ^ 6 * 3 > 1 := by norm_num
      nlinarith
    · rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      have h34 : (7 / 4 : ℝ) ≤ Real.exp (3 / 4 : ℝ) := by
        linarith [Real.add_one_le_exp (3 / 4 : ℝ)]
      have hsq : (49 / 16 : ℝ) ≤ Real.exp (3 / 4 : ℝ) * Real.exp (3 / 4 : ℝ) := by nlinarith
      rw [← Real.exp_add, show (3 / 4 : ℝ) + 3 / 4 = 3 / 2 by ring] at hsq
      linarith
  have hadapt : ∀ k < K, StronglyMeasurable[ℱ k] (x k) := by
    intro k hk
    have hk3 : k < 3 := hk
    have hx_eq : x k = fun _ ↦ (0 : ℝ) := by ext ω; simp [x, hk3]
    have hℱ_eq : ℱ k = ⊥ := ite_eq_left_iff.mpr fun h ↦ (h hk3).elim
    rw [hx_eq, hℱ_eq]
    exact stronglyMeasurable_const
  have hmem_x0 : MemLp (x 0) 2 P := by
    have : x 0 = fun _ ↦ (0 : ℝ) := rfl
    rw [this]; exact memLp_const 0
  have hmem_gk : ∀ k < K, MemLp (g k) 2 P := by
    intro k _
    refine MemLp.of_bound (StronglyMeasurable.of_discrete.aestronglyMeasurable) 4
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp [g]
    split_ifs <;> norm_num
  have hint_P : ∀ h : Bool → ℝ, ∫ ω, h ω ∂P = (h false + h true) / 2 := by
    intro h
    have hi1 : Integrable h ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    have hi2 : Integrable h ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    dsimp [P]
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp
    ring
  have hassm : SGDAssumptionsOn Set.univ P ℱ K L A σ f gradF x g := by
    refine ⟨by dsimp [L]; norm_num, hf_smooth, le_rfl, by dsimp [σ]; norm_num,
      hmem_x0, fun _ _ _ ↦ trivial, hadapt, hmem_gk, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hk3 : k < 3 := hk
      have hℱ_bot : ℱ k = ⊥ := ite_eq_left_iff.mpr fun h ↦ (h hk3).elim
      have hxk_zero : (fun ω ↦ gradF (x k ω)) = fun _ ↦ (0 : ℝ) := by
        ext ω; simp [gradF, x, hk3]
      rw [hℱ_bot, hxk_zero, condExp_bot]
      have hg_int : ∫ ω, g k ω ∂P = 0 := by
        rw [hint_P]
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> norm_num [g]
      exact Eventually.of_forall fun _ ↦ by simp [hg_int]
    · have hk3 : k < 3 := hk
      have hℱ_bot : ℱ k = ⊥ := ite_eq_left_iff.mpr fun h ↦ (h hk3).elim
      rw [hℱ_bot, condExp_bot]
      refine Eventually.of_forall fun ω ↦ ?_
      change ∫ z, ‖g k z - gradF (x k z)‖ ^ 2 ∂P ≤ A * (f (x k ω) - fStar f) + σ ^ 2
      rw [hint_P]
      dsimp [A, σ]
      simp only [zero_mul, zero_add]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
        norm_num [g, gradF, x]
  have hgap0 : optGap P f (x 0) = 0 := by
    rw [optGap_def, hfStar, hint_P]
    norm_num [x, f]
  have hgapK : optGap P f (x K) = 8 * α ^ 2 := by
    rw [optGap_def, hfStar, hint_P]
    dsimp [x, K, f]
    norm_num
    ring
  refine ⟨Bool, inferInstance, P, hP_prob, ℱ, K, L, A, σ, θ, μ, β, f, gradF, x, g,
    by dsimp [K]; omega, htraj, hassm, hPL, ?_, ?_, ?_⟩
  · rw [homega_eq, hxi_eq]; dsimp [β]; norm_num
  · rw [habar_eq, hvarro_eq]; dsimp [β, K]
    norm_num
    linarith [hlog3_bounds.2]
  · rw [hxi_eq, homega_eq, hgap0, hgapK]
    dsimp [β, K]
    rw [Real.rpow_one, Real.rpow_one, zero_mul, add_zero]
    have h1 : 2 * (1 / 2 : ℝ) * 2 * (Real.log 3 / 3) = α := by rw [hα_eq]; ring
    rw [h1]
    have hα_gt : 2 / 3 < α := by rw [hα_eq]; linarith [hlog3_bounds.1]
    calc α = α * 1 := (mul_one α).symm
      _ < α * (8 * α) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
      _ = 8 * α ^ 2 := by ring

/-- Non-vacuous stochastic witness for `θ = 3 / 4 > 1 / 2`, `SGDAssumptionsOn`, and
`sgd_const_rate` on `Ω = Bool`, `D = Set.Icc (-1 : ℝ) 1`, `f(z) = z^4 / 4`, `L = 3`, `μ = 4`,
`A = 0`, `σ = 1 / 2`, `K = 1`, with strictly positive initial expected optimality gap
`0 < optGap P f (x 0) = 1 / 4`. -/
theorem exists_nontrivial_sgd_thetaPLOn_witness :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ m) (D : Set ℝ) (K : ℕ) (L A σ θ μ α : ℝ)
      (f gradF : ℝ → ℝ) (x g : ℕ → Ω → ℝ),
      IsSGDTrajectory K (fun _ ↦ α) x g ∧
        SGDAssumptionsOn D P ℱ K L A σ f gradF x g ∧
        SatisfiesThetaPLOn D θ μ f gradF ∧
        1 / 2 < θ ∧ 0 < α ∧ α ≤ sgdAlphaBar θ L A μ σ ∧
        0 < optGap P f (x 0) ∧
        optGap P f (x K) ≤
          2 * sgdZeta θ L μ σ * α ^ (1 / (2 * θ)) +
            optGap P f (x 0) * Real.exp (-sgdXi θ L μ σ * α ^ (1 / sgdVarro θ) * (K : ℝ)) := by
  let P : Measure Bool :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have hP_univ : P Set.univ = 1 := by
    simp only [P, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun _ ↦ ⊥
      mono' := fun _ _ _ ↦ le_rfl
      le' := fun _ ↦ bot_le }
  let D : Set ℝ := Set.Icc (-1 : ℝ) 1
  let K : ℕ := 1
  let L : ℝ := 3
  let A : ℝ := 0
  let σ : ℝ := 1 / 2
  let θ : ℝ := 3 / 4
  let μ : ℝ := 4
  have hbar_pos : 0 < sgdAlphaBar θ L A μ σ :=
    (sgdAlphaBar_pos_and_relaxation (by dsimp [θ]; constructor <;> norm_num)
      (by dsimp [L]; norm_num) le_rfl (by dsimp [μ]; norm_num)).1
  let α : ℝ := min (1 / 3 : ℝ) (sgdAlphaBar θ L A μ σ)
  have hα_pos : 0 < α := lt_min (by norm_num) hbar_pos
  have hα_le_third : α ≤ 1 / 3 := min_le_left _ _
  have hα_le : α ≤ sgdAlphaBar θ L A μ σ := min_le_right _ _
  let f : ℝ → ℝ := fun z ↦ z ^ 4 / 4
  let gradF : ℝ → ℝ := fun z ↦ z ^ 3
  let g : ℕ → Bool → ℝ := fun _ ω ↦ 1 + if ω then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
  let x : ℕ → Bool → ℝ := fun k ω ↦ if k = 0 then 1 else 1 - α * g 0 ω
  have hf_smooth : HasLipschitzGradOn D L f gradF := by
    refine ⟨by dsimp [L]; norm_num, convex_Icc (-1) 1, fun z ↦ ?_, continuous_pow 3, ?_⟩
    · have hd : HasDerivAt f (z ^ 3) z := by
        dsimp [f]
        simpa [show ((4 : ℕ) : ℝ) * z ^ (4 - 1) / 4 = z ^ 3 by ring] using
          (hasDerivAt_pow 4 z).div_const 4
      rw [hasFDerivAt_iff_hasDerivAt]
      simpa [gradF, innerSL_apply_apply] using hd
    · intro a ha b hb
      have hid : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
      dsimp [gradF, L]
      rw [hid, abs_mul, mul_comm 3 |a - b|]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hnn : 0 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg (a + b)]
      have ha2 : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
      have hb2 : b ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
      have hub : a ^ 2 + a * b + b ^ 2 ≤ 3 := by nlinarith [sq_nonneg (a - b)]
      rwa [abs_of_nonneg hnn]
  have hbdd : BddBelow (Set.range f) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; dsimp [f]; positivity⟩
  have hfStar : fStar f = 0 := by
    rw [fStar_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le hbdd ⟨0, by simp [f]⟩
    · exact le_csInf ⟨0, 0, by simp [f]⟩ (by rintro _ ⟨z, rfl⟩; dsimp [f]; positivity)
  have hPL : SatisfiesThetaPLOn D θ μ f gradF := by
    rw [satisfiesThetaPLOn_iff_sq]
    refine ⟨by dsimp [θ]; constructor <;> norm_num, by dsimp [μ]; norm_num, hbdd, fun z _ ↦ ?_⟩
    rw [hfStar, sub_zero]
    dsimp [θ, μ, f, gradF]
    have hexp : (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 := by norm_num
    have hsq : z ^ 4 / 4 = (z ^ 2 / 2) ^ (2 : ℕ) := by ring
    rw [hexp, hsq, ← Real.rpow_natCast (z ^ 2 / 2) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      sq_abs]
    linarith [show 2 * 4 * (z ^ 2 / 2) ^ 3 = (z ^ 3) ^ 2 by ring]
  have htraj : IsSGDTrajectory K (fun _ ↦ α) x g := by
    intro k hk ω
    have hk0 : k = 0 := by dsimp [K] at hk; omega
    subst hk0
    rw [sgdStep_def]
    simp [x, g, smul_eq_mul]
  have hxD : ∀ k ≤ K, ∀ ω : Bool, x k ω ∈ D := by
    intro k _ ω
    by_cases hk0 : k = 0
    · simp only [x, hk0, ↓reduceIte, D]
      exact ⟨by norm_num, by norm_num⟩
    · have hg_bds : (1 / 2 : ℝ) ≤ g 0 ω ∧ g 0 ω ≤ 3 / 2 := by
        cases ω <;> dsimp [g] <;> norm_num
      have hx_eq : x k ω = 1 - α * g 0 ω := by simp [x, hk0]
      rw [hx_eq]
      exact ⟨by nlinarith, by nlinarith⟩
  have hadapt : ∀ k < K, StronglyMeasurable[ℱ k] (x k) := by
    intro k hk
    have hk0 : k = 0 := by dsimp [K] at hk; omega
    subst hk0
    change StronglyMeasurable[⊥] (fun _ : Bool ↦ (1 : ℝ))
    exact stronglyMeasurable_const
  have hmem_x0 : MemLp (x 0) 2 P := by
    change MemLp (fun _ : Bool ↦ (1 : ℝ)) 2 P
    exact memLp_const 1
  have hmem_gk : ∀ k < K, MemLp (g k) 2 P := by
    intro _ _
    refine MemLp.of_bound (StronglyMeasurable.of_discrete.aestronglyMeasurable) (3 / 2)
      (Eventually.of_forall fun ω ↦ ?_)
    cases ω <;> dsimp [g] <;> norm_num
  have hint_P : ∀ h : Bool → ℝ, ∫ ω, h ω ∂P = (h false + h true) / 2 := by
    intro h
    have hi1 : Integrable h ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    have hi2 : Integrable h ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
      (integrable_dirac (by simp)).smul_measure (by norm_num)
    dsimp [P]
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp
    ring
  have hassm : SGDAssumptionsOn D P ℱ K L A σ f gradF x g := by
    refine ⟨by dsimp [L]; norm_num, hf_smooth, le_rfl, by dsimp [σ]; norm_num,
      hmem_x0, hxD, hadapt, hmem_gk, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hk0 : k = 0 := by dsimp [K] at hk; omega
      subst hk0
      change P[g 0 | ⊥] =ᵐ[P] fun ω ↦ gradF (x 0 ω)
      have hxk_one : (fun ω : Bool ↦ gradF (x 0 ω)) = fun _ ↦ (1 : ℝ) := by
        ext ω; simp [gradF, x]
      rw [hxk_one, condExp_bot]
      have hg_int : ∫ ω, g 0 ω ∂P = 1 := by rw [hint_P]; norm_num [g]
      exact Eventually.of_forall fun _ ↦ by simp [hg_int]
    · have hk0 : k = 0 := by dsimp [K] at hk; omega
      subst hk0
      change P[fun ω ↦ ‖g 0 ω - gradF (x 0 ω)‖ ^ 2 | ⊥] ≤ᵐ[P]
        fun ω ↦ A * (f (x 0 ω) - fStar f) + σ ^ 2
      rw [condExp_bot]
      refine Eventually.of_forall fun _ ↦ ?_
      change ∫ z, ‖g 0 z - gradF (x 0 z)‖ ^ 2 ∂P ≤ _
      rw [hint_P]
      dsimp [A, σ, g, gradF, x]
      norm_num
  have hgap0 : 0 < optGap P f (x 0) := by
    rw [optGap_def, hfStar, hint_P]
    dsimp [x, f]
    norm_num
  have hrate := sgd_const_rate P ℱ htraj hassm hPL hα_pos hα_le
  exact ⟨Bool, inferInstance, P, hP_prob, ℱ, D, K, L, A, σ, θ, μ, α, f, gradF, x, g,
    htraj, hassm, hPL, by dsimp [θ]; norm_num, hα_pos, hα_le, hgap0, hrate⟩

/-- Non-asymptotic convergence rate for Random Reshuffling with constant step size
`0 < α ≤ rrAlphaBar`. -/
theorem rr_const_rate {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : Set E} {N K : ℕ} {L A σ θ μ α : ℝ}
    {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E}
    (htraj : IsRRTrajectory K gradF (fun _ ↦ α) π x)
    (hassm : RRAssumptionsOn D P K L A σ f gradF π x)
    (hPL : SatisfiesThetaPLOn D θ μ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF))
    (hD_inner : ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
      rrInnerIter gradF α σ₀ (x k ω) i ∈ D)
    (hα_pos : 0 < α) (hα_le : α ≤ rrAlphaBar N θ L A μ σ) :
    optGap P (TauCeti.finiteSumObj f) (x K) ≤
      2 * rrZetaBar θ L μ σ * α ^ (1 / θ) / (N : ℝ) ^ (1 / (2 * θ)) +
        optGap P (TauCeti.finiteSumObj f) (x 0) *
          Real.exp (-rrXiBar θ L μ σ * α ^ (1 / rrVarro θ) * (K : ℝ) /
            (N : ℝ) ^ (1 - 1 / (2 * θ))) := by
  have hN : 1 ≤ N := hassm.1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hL : 0 < L := hassm.2.1
  have hA : 0 ≤ A := hassm.2.2.2.1
  have hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1 := hPL.1
  have hμ : 0 < μ := hPL.2.1
  have hbdd : BddBelow (Set.range (TauCeti.finiteSumObj f)) := hPL.2.2.1
  obtain ⟨hbar_pos, hbar_le_2L, hbar_rel⟩ := rrAlphaBar_pos_and_relaxation hN hθ hL hA hμ
  have hδ_pos : 0 < (N : ℝ) ^ (-1 / (2 * θ)) := Real.rpow_pos_of_pos hNpos _
  have hα_rel : SatisfiesPLRelaxationBound θ 3 ((N : ℝ) ^ (-1 / (2 * θ)))
      (A * L ^ 2 / (2 * (N : ℝ))) (μ / 2) (L ^ 2 * σ ^ 2 / (2 * (N : ℝ))) α := by
    refine ⟨?_, ?_⟩
    · have hp := Real.rpow_le_rpow hα_pos.le hα_le (show 0 ≤ (3 - 1) / (2 * θ) by
        have : 0 < 2 * θ := by linarith [hθ.1]
        positivity)
      exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans hbar_rel.1
    · have hp_all := pl_params_pos hθ (by norm_num : (1 : ℝ) < 3) hδ_pos (half_pos hμ)
        (show 0 ≤ L ^ 2 * σ ^ 2 / (2 * (N : ℝ)) by positivity)
      have hp := Real.rpow_le_rpow hα_pos.le hα_le (one_div_nonneg.mpr hp_all.1.le)
      exact (mul_le_mul_of_nonneg_left hp hp_all.2.2.2.le).trans hbar_rel.2
  have hmatch := rr_params_eq_generic (L := L) (σ := σ) hN hθ hμ
  have hrec : ∀ k < K,
      optGap P (TauCeti.finiteSumObj f) (x (k + 1)) ≤
        (1 + (A * L ^ 2 / (2 * (N : ℝ))) * α ^ (3 : ℝ)) *
            optGap P (TauCeti.finiteSumObj f) (x k) -
          (μ / 2) * α * (optGap P (TauCeti.finiteSumObj f) (x k)) ^ (2 * θ) +
            (L ^ 2 * σ ^ 2 / (2 * (N : ℝ))) * α ^ (3 : ℝ) := by
    intro k hk
    have hd := rr_descent_step P htraj hassm hPL hD_inner hk hα_pos
      (hα_le.trans hbar_le_2L)
    have hrpow3 : α ^ (3 : ℝ) = α ^ 3 := by exact_mod_cast Real.rpow_natCast α 3
    rw [hrpow3]
    have heq : (1 + (A * L ^ 2 / (2 * (N : ℝ))) * α ^ 3) *
          optGap P (TauCeti.finiteSumObj f) (x k) -
        (μ / 2) * α * (optGap P (TauCeti.finiteSumObj f) (x k)) ^ (2 * θ) +
          (L ^ 2 * σ ^ 2 / (2 * (N : ℝ))) * α ^ 3 =
        (1 + A * L ^ 2 * α ^ 3 / (2 * (N : ℝ))) *
          optGap P (TauCeti.finiteSumObj f) (x k) -
          (μ * α / 2) * (optGap P (TauCeti.finiteSumObj f) (x k)) ^ (2 * θ) +
            L ^ 2 * σ ^ 2 * α ^ 3 / (2 * (N : ℝ)) := by ring
    linarith
  have hconst := pl_const_recursion_rate (y := fun k ↦ optGap P (TauCeti.finiteSumObj f) (x k))
    hθ (by norm_num : (1 : ℝ) < 3) hδ_pos
    (show 0 ≤ A * L ^ 2 / (2 * (N : ℝ)) by positivity) (half_pos hμ)
    (show 0 ≤ L ^ 2 * σ ^ 2 / (2 * (N : ℝ)) by positivity) hα_pos hα_rel
    (fun k _ ↦ optGap_nonneg P hbdd (x k)) hrec
  rw [← hmatch.1, ← hmatch.2.1, ← hmatch.2.2.1, ← hmatch.2.2.2] at hconst
  have hquot : rrOmega θ / rrVarro θ = 1 / θ := by
    rw [rrOmega_def, rrVarro_def]
    have h3θ : 3 * θ - 1 ≠ 0 := by linarith [hθ.1]
    have hθ_ne : θ ≠ 0 := by linarith [hθ.1]
    field_simp [h3θ, hθ_ne]
  have hzeta_rew : 2 * rrZeta N θ L μ σ * α ^ (1 / θ) =
      2 * rrZetaBar θ L μ σ * α ^ (1 / θ) / (N : ℝ) ^ (1 / (2 * θ)) := by
    rw [rrZeta_def, show (-1 : ℝ) / (2 * θ) = -(1 / (2 * θ)) by ring, Real.rpow_neg hNpos.le]
    ring
  have hxi_rew : -rrXi N θ L μ σ * α ^ (1 / rrVarro θ) * (K : ℝ) =
      -rrXiBar θ L μ σ * α ^ (1 / rrVarro θ) * (K : ℝ) / (N : ℝ) ^ (1 - 1 / (2 * θ)) := by
    rw [rrXi_def]; ring
  rw [hquot, hzeta_rew, hxi_rew] at hconst
  exact hconst

/-- Horizon-tuned convergence rate for Random Reshuffling with constant step size
`α = ((β * log(√N * K) / K) * N ^ (1 - 1 / (2 * θ))) ^ (rrVarro θ)` (`2 ≤ K`). -/
theorem rr_const_tuned_rate {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : Set E} {N K : ℕ} (hK : 2 ≤ K)
    {L A σ θ μ β : ℝ} {f : Fin N → E → ℝ} {gradF : Fin N → E → E}
    {π : ℕ → Ω → Equiv.Perm (Fin N)} {x : ℕ → Ω → E}
    (htraj : IsRRTrajectory K gradF
      (fun _ ↦ ((β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) / (K : ℝ)) *
        (N : ℝ) ^ (1 - 1 / (2 * θ))) ^ (rrVarro θ)) π x)
    (hassm : RRAssumptionsOn D P K L A σ f gradF π x)
    (hPL : SatisfiesThetaPLOn D θ μ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad gradF))
    (hD_inner : ∀ k < K, ∀ (σ₀ : Equiv.Perm (Fin N)) (i : ℕ), i ≤ N → ∀ ω : Ω,
      rrInnerIter gradF
        (((β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) / (K : ℝ)) *
          (N : ℝ) ^ (1 - 1 / (2 * θ))) ^ (rrVarro θ))
        σ₀ (x k ω) i ∈ D)
    (hβ : rrOmega θ / rrXiBar θ L μ σ ≤ β)
    (hK_large : β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) * (N : ℝ) ^ (1 - 1 / (2 * θ)) /
      (rrAlphaBar N θ L A μ σ) ^ (1 / rrVarro θ) ≤ (K : ℝ)) :
    optGap P (TauCeti.finiteSumObj f) (x K) ≤
      2 * rrZetaBar θ L μ σ *
          (β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) /
            (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ) +
        optGap P (TauCeti.finiteSumObj f) (x 0) *
          (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-β * rrXiBar θ L μ σ) ∧
      optGap P (TauCeti.finiteSumObj f) (x K) ≤
        (2 * rrZetaBar θ L μ σ * β ^ (rrOmega θ) +
          optGap P (TauCeti.finiteSumObj f) (x 0) * (Real.log 2) ^ (-rrOmega θ)) *
          (Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) /
            (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ) := by
  have hN : 1 ≤ N := hassm.1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_ge1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := by positivity
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hNK_ge2 : (2 : ℝ) ≤ Real.sqrt (N : ℝ) * (K : ℝ) := by nlinarith
  have hNK_pos : 0 < Real.sqrt (N : ℝ) * (K : ℝ) := by positivity
  have hlogNK_pos : 0 < Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) :=
    Real.log_pos (by linarith)
  have hL : 0 < L := hassm.2.1
  have hA : 0 ≤ A := hassm.2.2.2.1
  have hθ : θ ∈ Set.Icc (1 / 2 : ℝ) 1 := hPL.1
  have hμ : 0 < μ := hPL.2.1
  have hbdd : BddBelow (Set.range (TauCeti.finiteSumObj f)) := hPL.2.2.1
  have hmatch := rr_params_eq_generic (L := L) (σ := σ) hN hθ hμ
  have hδ_pos : 0 < (N : ℝ) ^ (-1 / (2 * θ)) := Real.rpow_pos_of_pos hNpos _
  have hp := pl_params_pos hθ (by norm_num : (1 : ℝ) < 3) hδ_pos (half_pos hμ)
    (show 0 ≤ L ^ 2 * σ ^ 2 / (2 * (N : ℝ)) by positivity)
  have hvarro_pos : 0 < rrVarro θ := by rw [hmatch.1]; exact hp.1
  have homega_pos : 0 < rrOmega θ := by rw [hmatch.2.1]; exact hp.2.1
  have hxibar_pos : 0 < rrXiBar θ L μ σ := by
    have hxi_pos : 0 < rrXi N θ L μ σ := by rw [hmatch.2.2.2]; exact hp.2.2.2
    rw [rrXi_def, div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hNpos _)] at hxi_pos
    exact hxi_pos
  have hβ_pos : 0 < β := lt_of_lt_of_le (div_pos homega_pos hxibar_pos) hβ
  obtain ⟨hbar_pos, _, _⟩ := rrAlphaBar_pos_and_relaxation hN hθ hL hA hμ
  let base : ℝ := (β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) / (K : ℝ)) *
    (N : ℝ) ^ (1 - 1 / (2 * θ))
  let α : ℝ := base ^ (rrVarro θ)
  have hbase_pos : 0 < base := by dsimp [base]; positivity
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hbase_pos _
  have hα_le : α ≤ rrAlphaBar N θ L A μ σ := by
    have hdiv_le : base ≤ (rrAlphaBar N θ L A μ σ) ^ (1 / rrVarro θ) := by
      dsimp [base]
      rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
      have hm := (div_le_iff₀ (Real.rpow_pos_of_pos hbar_pos _)).mp hK_large
      linarith [show (K : ℝ) * (rrAlphaBar N θ L A μ σ) ^ (1 / rrVarro θ) =
        (rrAlphaBar N θ L A μ σ) ^ (1 / rrVarro θ) * (K : ℝ) by ring]
    have hp1 := Real.rpow_le_rpow hbase_pos.le hdiv_le hvarro_pos.le
    rwa [← Real.rpow_mul hbar_pos.le,
      show (1 / rrVarro θ) * rrVarro θ = 1 by field_simp [hvarro_pos.ne'],
      Real.rpow_one] at hp1
  have hmain := rr_const_rate P htraj hassm hPL hD_inner hα_pos hα_le
  have hα_pow2 : α ^ (1 / rrVarro θ) = base := by
    dsimp [α]
    rw [← Real.rpow_mul hbase_pos.le,
      show rrVarro θ * (1 / rrVarro θ) = 1 by field_simp [hvarro_pos.ne'],
      Real.rpow_one]
  have hexp_eq : Real.exp (-rrXiBar θ L μ σ * α ^ (1 / rrVarro θ) * (K : ℝ) /
      (N : ℝ) ^ (1 - 1 / (2 * θ))) =
      (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-β * rrXiBar θ L μ σ) := by
    rw [hα_pow2, Real.rpow_def_of_pos hNK_pos]
    congr 1
    dsimp [base]
    have hNpow_ne : (N : ℝ) ^ (1 - 1 / (2 * θ)) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
    field_simp [hKpos.ne', hNpow_ne]
  have hα_pow1 : α ^ (1 / θ) / (N : ℝ) ^ (1 / (2 * θ)) =
      (β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) /
        (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ) := by
    dsimp [α, base]
    have hθ_ne : θ ≠ 0 := by linarith [hθ.1]
    have h3θ_ne : 3 * θ - 1 ≠ 0 := by linarith [hθ.1]
    have hexp_om : rrVarro θ * (1 / θ) = rrOmega θ := by
      rw [rrVarro_def, rrOmega_def]; field_simp [hθ_ne, h3θ_ne]
    rw [← Real.rpow_mul hbase_pos.le, hexp_om,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hNpos.le _),
      ← Real.rpow_mul hNpos.le]
    have hN_exp : (1 - 1 / (2 * θ)) * rrOmega θ - 1 / (2 * θ) = -(rrOmega θ / 2) := by
      rw [rrOmega_def]
      have h2θ_ne : (2 * θ) ≠ 0 := by linarith [hθ.1]
      apply mul_left_cancel₀ h2θ_ne
      apply mul_left_cancel₀ h3θ_ne
      field_simp [h2θ_ne, h3θ_ne, hθ_ne]
      ring
    have hN_div : (N : ℝ) ^ ((1 - 1 / (2 * θ)) * rrOmega θ) / (N : ℝ) ^ (1 / (2 * θ)) =
        (Real.sqrt (N : ℝ)) ^ (-rrOmega θ) := by
      rw [← Real.rpow_sub hNpos, hN_exp, Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
      congr 1; ring
    have hrhs_split : (β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) /
        (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ) =
        (β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) / (K : ℝ)) ^ (rrOmega θ) *
          (Real.sqrt (N : ℝ)) ^ (-rrOmega θ) := by
      have hdiv_eq : β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) /
          (Real.sqrt (N : ℝ) * (K : ℝ)) =
          (β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) / (K : ℝ)) * (Real.sqrt (N : ℝ))⁻¹ := by
        field_simp [hsqrtN_pos.ne', hKpos.ne']
      rw [hdiv_eq, Real.mul_rpow (by positivity) (inv_nonneg.mpr hsqrtN_pos.le),
        Real.inv_rpow hsqrtN_pos.le, ← Real.rpow_neg hsqrtN_pos.le]
    rw [mul_div_assoc, hN_div, hrhs_split]
  have hlead_eq : 2 * rrZetaBar θ L μ σ * α ^ (1 / θ) / (N : ℝ) ^ (1 / (2 * θ)) =
      2 * rrZetaBar θ L μ σ * (α ^ (1 / θ) / (N : ℝ) ^ (1 / (2 * θ))) := by ring
  rw [hlead_eq, hα_pow1, hexp_eq] at hmain
  refine ⟨hmain, ?_⟩
  have hβxi : rrOmega θ ≤ β * rrXiBar θ L μ σ := (div_le_iff₀ hxibar_pos).mp hβ
  have hNK_rpow_le : (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-β * rrXiBar θ L μ σ) ≤
      (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-rrOmega θ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogNK_ge : Real.log 2 ≤ Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) :=
    Real.log_le_log zero_lt_two hNK_ge2
  have hNK_le_log : (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-rrOmega θ) ≤
      (Real.log 2) ^ (-rrOmega θ) *
        (Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) /
          (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ) := by
    have hlog_pow : (Real.log 2) ^ (rrOmega θ) ≤
        (Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ) :=
      Real.rpow_le_rpow hlog2_pos.le hlogNK_ge homega_pos.le
    have hdiv_pow : (Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) /
        (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ) =
        (Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ) *
          (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-rrOmega θ) := by
      rw [div_eq_mul_inv, Real.mul_rpow hlogNK_pos.le (inv_nonneg.mpr hNK_pos.le),
        Real.inv_rpow hNK_pos.le, ← Real.rpow_neg hNK_pos.le]
    rw [hdiv_pow, ← mul_assoc]
    have hprod_ge1 : 1 ≤ (Real.log 2) ^ (-rrOmega θ) *
        (Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ) := by
      have h1 : (Real.log 2) ^ (-rrOmega θ) * (Real.log 2) ^ (rrOmega θ) = 1 := by
        rw [← Real.rpow_add hlog2_pos, neg_add_cancel, Real.rpow_zero]
      calc (1 : ℝ) = (Real.log 2) ^ (-rrOmega θ) * (Real.log 2) ^ (rrOmega θ) := h1.symm
        _ ≤ (Real.log 2) ^ (-rrOmega θ) *
              (Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ) :=
            mul_le_mul_of_nonneg_left hlog_pow (by positivity)
    calc (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-rrOmega θ)
        = 1 * (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-rrOmega θ) := (one_mul _).symm
      _ ≤ ((Real.log 2) ^ (-rrOmega θ) *
            (Real.log (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ)) *
            (Real.sqrt (N : ℝ) * (K : ℝ)) ^ (-rrOmega θ) :=
          mul_le_mul_of_nonneg_right hprod_ge1 (by positivity)
  have hβ_split : (β * Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) /
      (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ) =
      β ^ (rrOmega θ) * (Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) /
        (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ) := by
    rw [mul_div_assoc, Real.mul_rpow hβ_pos.le (by positivity)]
  have hy0_nn : 0 ≤ optGap P (TauCeti.finiteSumObj f) (x 0) := optGap_nonneg P hbdd (x 0)
  have h2 := mul_le_mul_of_nonneg_left (hNK_rpow_le.trans hNK_le_log) hy0_nn
  rw [hβ_split] at hmain
  linarith [show (2 * rrZetaBar θ L μ σ * β ^ (rrOmega θ) +
      optGap P (TauCeti.finiteSumObj f) (x 0) * (Real.log 2) ^ (-rrOmega θ)) *
      (Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) /
        (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ) =
    2 * rrZetaBar θ L μ σ * (β ^ (rrOmega θ) *
      (Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) /
        (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ)) +
      optGap P (TauCeti.finiteSumObj f) (x 0) * ((Real.log 2) ^ (-rrOmega θ) *
        (Real.log (Real.sqrt (N : ℝ) * (K : ℝ)) /
          (Real.sqrt (N : ℝ) * (K : ℝ))) ^ (rrOmega θ)) by ring]

end Papers.arxiv_2406_05637

end
