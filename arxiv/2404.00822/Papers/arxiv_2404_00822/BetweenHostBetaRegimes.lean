module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Perez-Reche, "Impact of
   heterogeneity on infection probability: Insights from single-hit dose-response models",
   arXiv:2404.00822 (v1), https://arxiv.org/abs/2404.00822. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Beta.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Beta.Reflection

/-!
# Moment Parameterization and Shape Regimes of the Beta Infectivity Model

This module formalizes the moment-parameterization geometry and the four probability density
shape regimes of the Beta between-host infectivity model (Example `C₁` in Section 4.4) from
Francisco J. Perez-Reche, *Impact of heterogeneity on infection probability: Insights from
single-hit dose-response models* (`arXiv:2404.00822v1`), proved entirely under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2404.00822».betaMaxVar`,
  `Papers.«arxiv-2404.00822».betaAlphaOfMoments`,
  `Papers.«arxiv-2404.00822».betaBetaOfMoments`,
  `Papers.«arxiv-2404.00822».betaMeanLower`,
  `Papers.«arxiv-2404.00822».betaMeanUpper`: upper variance bound `v_max(μ_x) = μ_x * (1 - μ_x)`,
  inversion formulas `(α, β)` in terms of `(μ_x, v_x)`, admissible mean endpoints `μ_x^±(v_x)`,
  and round-trip identities with `TauCeti.Probability.integral_id_betaMeasure` and
  `TauCeti.Probability.variance_id_betaMeasure`.
* `Papers.«arxiv-2404.00822».betaBoundary1`,
  `Papers.«arxiv-2404.00822».betaBoundary2`,
  `Papers.«arxiv-2404.00822».isBetaRegimeI`,
  `Papers.«arxiv-2404.00822».isBetaRegimeII`,
  `Papers.«arxiv-2404.00822».isBetaRegimeIII`,
  `Papers.«arxiv-2404.00822».isBetaRegimeIV`: regime boundary curves `b_1(μ_x)` and `b_2(μ_x)`,
  mean-variance predicates for Regimes (i)–(iv), equivalences with `α ≶ 1` and `β ≶ 1`, mutual
  disjointness, and partition away from the boundary curves.
* `Papers.«arxiv-2404.00822».betaMode`,
  `Papers.«arxiv-2404.00822».tendsto_betaPDFReal_zero_of_lt_one`,
  `Papers.«arxiv-2404.00822».tendsto_betaPDFReal_one_of_lt_one`,
  `Papers.«arxiv-2404.00822».strictMonoOn_betaPDFReal_of_one_lt_of_lt_one`,
  `Papers.«arxiv-2404.00822».strictAntiOn_betaPDFReal_of_lt_one_of_one_lt`,
  `Papers.«arxiv-2404.00822».betaPDFReal_lt_mode`,
  `Papers.«arxiv-2404.00822».mode_lt_betaPDFReal`: endpoint asymptotics at `0⁺` and `1⁻`,
  monotonicity, unimodality (Regime (iv)), U-shaped bimodality (Regime (i)), and tail-dominance
  asymmetry for `ProbabilityTheory.betaPDFReal`.
* `Papers.«arxiv-2404.00822».fig3_regimeI_witness`,
  `Papers.«arxiv-2404.00822».fig3_regimeII_witness`,
  `Papers.«arxiv-2404.00822».fig3_regimeIII_witness`,
  `Papers.«arxiv-2404.00822».fig3_regimeIV_witness`: concrete rational witnesses matching the
  four panels of Figure 3.

## Source correspondence

* Section 4.4 (`\label{sec:C1}`), Eqs. `eq:rho_beta`, `eq:alpha_beta_vs_mux_vx`, and `eq:vmax`,
  Regimes (i)–(iv), Figure 3 (`\label{fig_rhox_4regimes}`), and Figure 4
  (`\label{fig_4Regimes_mux_vx}`) of `arXiv:2404.00822v1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter

open scoped Topology

namespace Papers.arxiv_2404_00822

/-! ### Moment parameterization `(α, β)` vs. `(μ_x, v_x)` and variance bounds -/

/-- Upper variance bound `v_max(μ_x) = μ_x * (1 - μ_x)` for a Beta distribution with mean
`μ_x ∈ (0, 1)`. -/
def betaMaxVar (μx : ℝ) : ℝ :=
  μx * (1 - μx)

/-- Unfolding lemma for `betaMaxVar`. -/
theorem betaMaxVar_def (μx : ℝ) :
    betaMaxVar μx = μx * (1 - μx) := by
  rfl

/-- Symmetry of `betaMaxVar` under `μ_x ↦ 1 - μ_x`. -/
theorem betaMaxVar_symm (μx : ℝ) :
    betaMaxVar (1 - μx) = betaMaxVar μx := by
  simp only [betaMaxVar_def]
  ring

/-- Absolute upper bound `v_max(μ_x) ≤ 1 / 4` on `ℝ`. -/
theorem betaMaxVar_le_quarter (μx : ℝ) :
    betaMaxVar μx ≤ 1 / 4 := by
  rw [betaMaxVar_def]
  nlinarith [sq_nonneg (μx - 1 / 2)]

/-- Strict absolute upper bound `v_max(μ_x) < 1 / 4` away from `μ_x = 1 / 2`. -/
theorem betaMaxVar_lt_quarter {μx : ℝ} (h : μx ≠ 1 / 2) :
    betaMaxVar μx < 1 / 4 := by
  rw [betaMaxVar_def]
  have hsq : 0 < (μx - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  linarith

/-- `betaMaxVar μx` is strictly positive if and only if `μx ∈ (0, 1)`. -/
theorem betaMaxVar_pos_iff {μx : ℝ} :
    0 < betaMaxVar μx ↔ μx ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [betaMaxVar_def, Set.mem_Ioo]
  constructor
  · intro h
    by_contra hnot
    rw [not_and_or, not_lt, not_lt] at hnot
    rcases hnot with h0 | h1
    · have : μx * (1 - μx) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (by linarith)
      linarith
    · have : μx * (1 - μx) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
  · intro ⟨h0, h1⟩
    exact mul_pos h0 (sub_pos.mpr h1)

/-- First Beta shape parameter `α = μ_x * (μ_x * (1 - μ_x) / v_x - 1)` determined by mean `μ_x`
and variance `v_x`. -/
def betaAlphaOfMoments (μx vx : ℝ) : ℝ :=
  μx * (μx * (1 - μx) / vx - 1)

/-- Unfolding lemma for `betaAlphaOfMoments`. -/
theorem betaAlphaOfMoments_def (μx vx : ℝ) :
    betaAlphaOfMoments μx vx = μx * (μx * (1 - μx) / vx - 1) := by
  rfl

/-- Second Beta shape parameter `β = (1 - μ_x) * (μ_x * (1 - μ_x) / v_x - 1)` determined by mean
`μ_x` and variance `v_x`. -/
def betaBetaOfMoments (μx vx : ℝ) : ℝ :=
  (1 - μx) * (μx * (1 - μx) / vx - 1)

/-- Unfolding lemma for `betaBetaOfMoments`. -/
theorem betaBetaOfMoments_def (μx vx : ℝ) :
    betaBetaOfMoments μx vx = (1 - μx) * (μx * (1 - μx) / vx - 1) := by
  rfl

/-- Reflecting `μ_x ↦ 1 - μ_x` swaps `betaAlphaOfMoments` and `betaBetaOfMoments`. -/
theorem betaAlphaOfMoments_symm (μx vx : ℝ) :
    betaAlphaOfMoments (1 - μx) vx = betaBetaOfMoments μx vx := by
  simp only [betaAlphaOfMoments_def, betaBetaOfMoments_def]
  ring_nf

/-- Reflecting `μ_x ↦ 1 - μ_x` swaps `betaBetaOfMoments` and `betaAlphaOfMoments`. -/
theorem betaBetaOfMoments_symm (μx vx : ℝ) :
    betaBetaOfMoments (1 - μx) vx = betaAlphaOfMoments μx vx := by
  simp only [betaAlphaOfMoments_def, betaBetaOfMoments_def]
  ring_nf

/-- Total concentration `α + β = μ_x * (1 - μ_x) / v_x - 1`. -/
theorem betaAlphaOfMoments_add_betaBetaOfMoments (μx vx : ℝ) :
    betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx = μx * (1 - μx) / vx - 1 := by
  simp only [betaAlphaOfMoments_def, betaBetaOfMoments_def]
  ring

/-- For `0 < μ_x` and `0 < v_x < v_max(μ_x)`, `betaAlphaOfMoments μx vx` is strictly
positive. -/
theorem betaAlphaOfMoments_pos {μx vx : ℝ} (hμ0 : 0 < μx)
    (hvx0 : 0 < vx) (hvx : vx < betaMaxVar μx) :
    0 < betaAlphaOfMoments μx vx := by
  rw [betaAlphaOfMoments_def]
  rw [betaMaxVar_def] at hvx
  have hc : 0 < μx * (1 - μx) / vx - 1 := sub_pos.mpr ((one_lt_div hvx0).mpr hvx)
  exact mul_pos hμ0 hc

/-- For `μ_x < 1` and `0 < v_x < v_max(μ_x)`, `betaBetaOfMoments μx vx` is strictly
positive. -/
theorem betaBetaOfMoments_pos {μx vx : ℝ} (hμ1 : μx < 1)
    (hvx0 : 0 < vx) (hvx : vx < betaMaxVar μx) :
    0 < betaBetaOfMoments μx vx := by
  rw [betaBetaOfMoments_def]
  rw [betaMaxVar_def] at hvx
  have hc : 0 < μx * (1 - μx) / vx - 1 := sub_pos.mpr ((one_lt_div hvx0).mpr hvx)
  exact mul_pos (sub_pos.mpr hμ1) hc

/-- For `μ_x ∈ (0, 1)` and `0 < v_x`, positivity of both `α` and `β` is equivalent to
`v_x < v_max(μ_x)`. -/
theorem betaAlpha_betaBeta_pos_iff {μx vx : ℝ} (hμ0 : 0 < μx) (hμ1 : μx < 1) (hvx0 : 0 < vx) :
    0 < betaAlphaOfMoments μx vx ∧ 0 < betaBetaOfMoments μx vx ↔ vx < betaMaxVar μx := by
  constructor
  · intro ⟨hα, _⟩
    rw [betaAlphaOfMoments_def] at hα
    have hc : 0 < μx * (1 - μx) / vx - 1 := (mul_pos_iff_of_pos_left hμ0).mp hα
    rw [betaMaxVar_def]
    exact (one_lt_div hvx0).mp (sub_pos.mp hc)
  · intro hvx
    exact ⟨betaAlphaOfMoments_pos hμ0 hvx0 hvx, betaBetaOfMoments_pos hμ1 hvx0 hvx⟩

/-- Ratio `α / (α + β)` recovers `μ_x`. -/
theorem betaAlphaOfMoments_div_add {μx vx : ℝ} (hvx0 : 0 < vx) (hvx : vx < betaMaxVar μx) :
    betaAlphaOfMoments μx vx / (betaAlphaOfMoments μx vx + betaBetaOfMoments μx vx) = μx := by
  rw [betaAlphaOfMoments_add_betaBetaOfMoments, betaAlphaOfMoments_def]
  rw [betaMaxVar_def] at hvx
  have hc : μx * (1 - μx) / vx - 1 ≠ 0 := (sub_pos.mpr ((one_lt_div hvx0).mpr hvx)).ne'
  field_simp [hc]

/-- Ratio `α / β` equals `μ_x / (1 - μ_x)` whenever `0 < v_x < v_max(μ_x)`. -/
theorem betaAlphaOfMoments_div_betaBetaOfMoments {μx vx : ℝ}
    (hvx0 : 0 < vx) (hvx : vx < betaMaxVar μx) :
    betaAlphaOfMoments μx vx / betaBetaOfMoments μx vx = μx / (1 - μx) := by
  rw [betaAlphaOfMoments_def, betaBetaOfMoments_def]
  rw [betaMaxVar_def] at hvx
  have hc : μx * (1 - μx) / vx - 1 ≠ 0 := (sub_pos.mpr ((one_lt_div hvx0).mpr hvx)).ne'
  exact mul_div_mul_right μx (1 - μx) hc

/-- Ordering between the moment-inverted shape parameters is determined by `μ_x ≶ 1 / 2`. -/
theorem betaBetaOfMoments_lt_betaAlphaOfMoments_iff {μx vx : ℝ}
    (hvx0 : 0 < vx) (hvx : vx < betaMaxVar μx) :
    betaBetaOfMoments μx vx < betaAlphaOfMoments μx vx ↔ 1 / 2 < μx := by
  rw [betaBetaOfMoments_def, betaAlphaOfMoments_def]
  rw [betaMaxVar_def] at hvx
  have hc : 0 < μx * (1 - μx) / vx - 1 := sub_pos.mpr ((one_lt_div hvx0).mpr hvx)
  rw [mul_lt_mul_iff_left₀ hc]
  constructor <;> intro h <;> linarith

/-- Round-trip mean identity: `betaMeasure (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx)`
has expectation `μ_x`. -/
theorem integral_id_betaMeasure_of_moments {μx vx : ℝ} (hμ0 : 0 < μx) (hμ1 : μx < 1)
    (hvx0 : 0 < vx) (hvx : vx < betaMaxVar μx) :
    ∫ x, x ∂betaMeasure (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx) = μx := by
  have hα := betaAlphaOfMoments_pos hμ0 hvx0 hvx
  have hβ := betaBetaOfMoments_pos hμ1 hvx0 hvx
  rw [TauCeti.Probability.integral_id_betaMeasure hα hβ]
  exact betaAlphaOfMoments_div_add hvx0 hvx

/-- Round-trip variance identity: `betaMeasure (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx)`
has variance `v_x`. -/
theorem variance_id_betaMeasure_of_moments {μx vx : ℝ} (hμ0 : 0 < μx) (hμ1 : μx < 1)
    (hvx0 : 0 < vx) (hvx : vx < betaMaxVar μx) :
    variance id (betaMeasure (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx)) = vx := by
  have hα := betaAlphaOfMoments_pos hμ0 hvx0 hvx
  have hβ := betaBetaOfMoments_pos hμ1 hvx0 hvx
  rw [TauCeti.Probability.variance_id_betaMeasure hα hβ]
  simp only [betaAlphaOfMoments_def, betaBetaOfMoments_def]
  rw [betaMaxVar_def] at hvx
  have hμ1' : 1 - μx ≠ 0 := (sub_pos.mpr hμ1).ne'
  have hc_pos : 0 < μx * (1 - μx) / vx - 1 := sub_pos.mpr ((one_lt_div hvx0).mpr hvx)
  have hc : μx * (1 - μx) / vx - 1 ≠ 0 := hc_pos.ne'
  have hadd : μx * (μx * (1 - μx) / vx - 1) + (1 - μx) * (μx * (1 - μx) / vx - 1) =
      μx * (1 - μx) / vx - 1 := by ring
  rw [hadd]
  have hadd1 : μx * (1 - μx) / vx - 1 + 1 = μx * (1 - μx) / vx := by ring
  rw [hadd1]
  have hμprod : μx * (1 - μx) ≠ 0 := (mul_pos hμ0 (sub_pos.mpr hμ1)).ne'
  field_simp [hvx0.ne', hc, hμprod]

/-- Inverse round-trip: recovering `α` from the mean and variance of `betaMeasure α β`. -/
theorem betaAlphaOfMoments_of_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaAlphaOfMoments (∫ x, x ∂betaMeasure α β) (variance id (betaMeasure α β)) = α := by
  rw [TauCeti.Probability.integral_id_betaMeasure hα hβ,
    TauCeti.Probability.variance_id_betaMeasure hα hβ, betaAlphaOfMoments_def]
  have hαβ : α + β ≠ 0 := (add_pos hα hβ).ne'
  have hαβ1 : α + β + 1 ≠ 0 := (by positivity : 0 < α + β + 1).ne'
  field_simp [hα.ne', hβ.ne', hαβ, hαβ1]
  ring

/-- Inverse round-trip: recovering `β` from the mean and variance of `betaMeasure α β`. -/
theorem betaBetaOfMoments_of_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaBetaOfMoments (∫ x, x ∂betaMeasure α β) (variance id (betaMeasure α β)) = β := by
  rw [TauCeti.Probability.integral_id_betaMeasure hα hβ,
    TauCeti.Probability.variance_id_betaMeasure hα hβ, betaBetaOfMoments_def]
  have hαβ : α + β ≠ 0 := (add_pos hα hβ).ne'
  have hαβ1 : α + β + 1 ≠ 0 := (by positivity : 0 < α + β + 1).ne'
  field_simp [hα.ne', hβ.ne', hαβ, hαβ1]
  ring

/-- For any positive `α, β`, the variance of `betaMeasure α β` is strictly bounded by
`betaMaxVar (∫ x, x ∂betaMeasure α β)` and hence strictly below `1 / 4`. -/
theorem variance_id_betaMeasure_lt_betaMaxVar {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    variance id (betaMeasure α β) < betaMaxVar (∫ x, x ∂betaMeasure α β) := by
  rw [TauCeti.Probability.integral_id_betaMeasure hα hβ,
    TauCeti.Probability.variance_id_betaMeasure hα hβ, betaMaxVar_def]
  have hαβ : 0 < α + β := add_pos hα hβ
  have hdiff : α / (α + β) * (1 - α / (α + β)) -
      α * β / ((α + β) ^ 2 * (α + β + 1)) =
      α * β * (α + β) / ((α + β) ^ 2 * (α + β + 1)) := by
    field_simp [hαβ.ne']
    ring
  have hpos : 0 < α * β * (α + β) / ((α + β) ^ 2 * (α + β + 1)) := by positivity
  linarith

/-- Strict absolute upper bound `variance id (betaMeasure α β) < 1 / 4` for all `α, β > 0`. -/
theorem variance_id_betaMeasure_lt_quarter {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    variance id (betaMeasure α β) < 1 / 4 :=
  (variance_id_betaMeasure_lt_betaMaxVar hα hβ).trans_le (betaMaxVar_le_quarter _)

/-- Lower admissible mean endpoint `μ_x^-(v_x) = (1 - √(1 - 4 * v_x)) / 2` for fixed variance
`v_x`. -/
def betaMeanLower (vx : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * vx)) / 2

/-- Unfolding lemma for `betaMeanLower`. -/
theorem betaMeanLower_def (vx : ℝ) :
    betaMeanLower vx = (1 - Real.sqrt (1 - 4 * vx)) / 2 := by
  rfl

/-- Upper admissible mean endpoint `μ_x^+(v_x) = (1 + √(1 - 4 * v_x)) / 2` for fixed variance
`v_x`. -/
def betaMeanUpper (vx : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - 4 * vx)) / 2

/-- Unfolding lemma for `betaMeanUpper`. -/
theorem betaMeanUpper_def (vx : ℝ) :
    betaMeanUpper vx = (1 + Real.sqrt (1 - 4 * vx)) / 2 := by
  rfl

/-- Symmetry `μ_x^-(v_x) + μ_x^+(v_x) = 1`. -/
theorem betaMeanLower_add_betaMeanUpper (vx : ℝ) :
    betaMeanLower vx + betaMeanUpper vx = 1 := by
  simp only [betaMeanLower_def, betaMeanUpper_def]
  ring

/-- `betaMeanLower vx = 1 - betaMeanUpper vx`. -/
theorem betaMeanLower_eq_one_sub_betaMeanUpper (vx : ℝ) :
    betaMeanLower vx = 1 - betaMeanUpper vx := by
  linarith [betaMeanLower_add_betaMeanUpper vx]

/-- For `0 < v_x < 1 / 4`, `betaMeanLower vx ∈ (0, 1 / 2)`. -/
theorem betaMeanLower_mem_Ioo_half {vx : ℝ} (hvx0 : 0 < vx) (hvx1 : vx < 1 / 4) :
    betaMeanLower vx ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  rw [betaMeanLower_def, Set.mem_Ioo]
  have h1 : 0 < 1 - 4 * vx := by linarith
  have h2 : 1 - 4 * vx < 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - 4 * vx) := Real.sqrt_pos.mpr h1
  have hsqrt_lt : Real.sqrt (1 - 4 * vx) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using h2
  constructor <;> linarith

/-- For `0 < v_x < 1 / 4`, `betaMeanUpper vx ∈ (1 / 2, 1)`. -/
theorem betaMeanUpper_mem_Ioo_half {vx : ℝ} (hvx0 : 0 < vx) (hvx1 : vx < 1 / 4) :
    betaMeanUpper vx ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  have hm := betaMeanLower_mem_Ioo_half hvx0 hvx1
  have hsum := betaMeanLower_add_betaMeanUpper vx
  constructor <;> linarith [hm.1, hm.2]

/-- For `0 < v_x < 1 / 4`, both `betaMeanLower vx` and `betaMeanUpper vx` lie in `(0, 1)`. -/
theorem betaMeanLower_mem_Ioo {vx : ℝ} (hvx0 : 0 < vx) (hvx1 : vx < 1 / 4) :
    betaMeanLower vx ∈ Set.Ioo (0 : ℝ) 1 :=
  let h := betaMeanLower_mem_Ioo_half hvx0 hvx1
  ⟨h.1, by linarith [h.2]⟩

/-- For `0 < v_x < 1 / 4`, `betaMeanUpper vx ∈ (0, 1)`. -/
theorem betaMeanUpper_mem_Ioo {vx : ℝ} (hvx0 : 0 < vx) (hvx1 : vx < 1 / 4) :
    betaMeanUpper vx ∈ Set.Ioo (0 : ℝ) 1 :=
  let h := betaMeanUpper_mem_Ioo_half hvx0 hvx1
  ⟨by linarith [h.1], h.2⟩

/-- At `μ_x = μ_x^-(v_x)` (for `v_x ≤ 1 / 4`), `v_max(μ_x) = v_x`. -/
theorem betaMaxVar_betaMeanLower {vx : ℝ} (hvx : vx ≤ 1 / 4) :
    betaMaxVar (betaMeanLower vx) = vx := by
  rw [betaMaxVar_def, betaMeanLower_def]
  have hsq : Real.sqrt (1 - 4 * vx) ^ 2 = 1 - 4 * vx := Real.sq_sqrt (by linarith)
  linear_combination -hsq / 4

/-- At `μ_x = μ_x^+(v_x)` (for `v_x ≤ 1 / 4`), `v_max(μ_x) = v_x`. -/
theorem betaMaxVar_betaMeanUpper {vx : ℝ} (hvx : vx ≤ 1 / 4) :
    betaMaxVar (betaMeanUpper vx) = vx := by
  rw [← betaMaxVar_symm, ← betaMeanLower_eq_one_sub_betaMeanUpper]
  exact betaMaxVar_betaMeanLower hvx

/-- Exact admissible mean interval for a fixed variance `v_x ≤ 1 / 4`:
`v_x < v_max(μ_x)` if and only if `μ_x ∈ (μ_x^-(v_x), μ_x^+(v_x))`. -/
theorem vx_lt_betaMaxVar_iff_mem_Ioo {μx vx : ℝ} (hvx : vx ≤ 1 / 4) :
    vx < betaMaxVar μx ↔ μx ∈ Set.Ioo (betaMeanLower vx) (betaMeanUpper vx) := by
  rw [betaMaxVar_def, betaMeanLower_def, betaMeanUpper_def, Set.mem_Ioo]
  have hdisc : 0 ≤ 1 - 4 * vx := by linarith
  have hsq : Real.sqrt (1 - 4 * vx) ^ 2 = 1 - 4 * vx := Real.sq_sqrt hdisc
  have hquad : vx < μx * (1 - μx) ↔ (2 * μx - 1) ^ 2 < Real.sqrt (1 - 4 * vx) ^ 2 := by
    rw [hsq]
    constructor <;> intro h <;> linarith
  rw [hquad, sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_lt]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### Four shape regimes in `(μ_x, v_x)` parameter space -/

/-- Regime boundary curve `b_1(μ_x) = μ_x ^ 2 * (1 - μ_x) / (1 + μ_x)` corresponding to `α = 1`. -/
def betaBoundary1 (μx : ℝ) : ℝ :=
  μx ^ 2 * (1 - μx) / (1 + μx)

/-- Unfolding lemma for `betaBoundary1`. -/
theorem betaBoundary1_def (μx : ℝ) :
    betaBoundary1 μx = μx ^ 2 * (1 - μx) / (1 + μx) := by
  rfl

/-- Regime boundary curve `b_2(μ_x) = μ_x * (1 - μ_x) ^ 2 / (2 - μ_x)` corresponding to `β = 1`. -/
def betaBoundary2 (μx : ℝ) : ℝ :=
  μx * (1 - μx) ^ 2 / (2 - μx)

/-- Unfolding lemma for `betaBoundary2`. -/
theorem betaBoundary2_def (μx : ℝ) :
    betaBoundary2 μx = μx * (1 - μx) ^ 2 / (2 - μx) := by
  rfl

/-- Symmetry `b_2(1 - μ_x) = b_1(μ_x)`. -/
theorem betaBoundary2_one_sub (μx : ℝ) :
    betaBoundary2 (1 - μx) = betaBoundary1 μx := by
  simp only [betaBoundary2_def, betaBoundary1_def]
  ring_nf

/-- Positivity of `b_1(μ_x)` on `(0, 1)`. -/
theorem betaBoundary1_pos {μx : ℝ} (hμ0 : 0 < μx) (hμ1 : μx < 1) :
    0 < betaBoundary1 μx := by
  rw [betaBoundary1_def]
  have h1 : 0 < 1 - μx := sub_pos.mpr hμ1
  have h2 : 0 < 1 + μx := by linarith
  positivity

/-- Positivity of `b_2(μ_x)` on `(0, 1)`. -/
theorem betaBoundary2_pos {μx : ℝ} (hμ0 : 0 < μx) (hμ1 : μx < 1) :
    0 < betaBoundary2 μx := by
  rw [betaBoundary2_def]
  have h1 : 0 < 1 - μx := sub_pos.mpr hμ1
  have h2 : 0 < 2 - μx := by linarith
  positivity

/-- On `(0, 1)`, `b_1(μ_x) < v_max(μ_x)`. -/
theorem betaBoundary1_lt_betaMaxVar {μx : ℝ} (hμ0 : 0 < μx) (hμ1 : μx < 1) :
    betaBoundary1 μx < betaMaxVar μx := by
  rw [betaBoundary1_def, betaMaxVar_def]
  have h1 : 0 < 1 - μx := sub_pos.mpr hμ1
  have h2 : 0 < 1 + μx := by linarith
  have hdiff : μx * (1 - μx) - μx ^ 2 * (1 - μx) / (1 + μx) =
      μx * (1 - μx) / (1 + μx) := by
    field_simp [h2.ne']
    ring
  have hpos : 0 < μx * (1 - μx) / (1 + μx) := div_pos (mul_pos hμ0 h1) h2
  linarith

/-- On `(0, 1)`, `b_2(μ_x) < v_max(μ_x)`. -/
theorem betaBoundary2_lt_betaMaxVar {μx : ℝ} (hμ0 : 0 < μx) (hμ1 : μx < 1) :
    betaBoundary2 μx < betaMaxVar μx := by
  have h := betaBoundary1_lt_betaMaxVar (sub_pos.mpr hμ1) (by linarith : 1 - μx < 1)
  have h1 : betaBoundary1 (1 - μx) = betaBoundary2 μx := by
    rw [← betaBoundary2_one_sub (1 - μx), sub_sub_cancel]
  rwa [h1, betaMaxVar_symm] at h

/-- At `μ_x = 1 / 2`, both boundary curves coincide at `1 / 12`. -/
theorem betaBoundary1_half : betaBoundary1 (1 / 2) = 1 / 12 := by
  rw [betaBoundary1_def]
  norm_num

/-- At `μ_x = 1 / 2`, `betaBoundary2 (1 / 2) = 1 / 12`. -/
theorem betaBoundary2_half : betaBoundary2 (1 / 2) = 1 / 12 := by
  rw [betaBoundary2_def]
  norm_num

/-- On `(0, 1)`, `b_1(μ_x) < b_2(μ_x)` if and only if `μ_x < 1 / 2`. -/
theorem betaBoundary1_lt_betaBoundary2_iff {μx : ℝ} (hμ0 : 0 < μx) (hμ1 : μx < 1) :
    betaBoundary1 μx < betaBoundary2 μx ↔ μx < 1 / 2 := by
  rw [betaBoundary1_def, betaBoundary2_def]
  have h1 : 0 < 1 + μx := by linarith
  have h2 : 0 < 2 - μx := by linarith
  have hdiff : μx * (1 - μx) ^ 2 / (2 - μx) - μx ^ 2 * (1 - μx) / (1 + μx) =
      μx * (1 - μx) * (1 - 2 * μx) / ((1 + μx) * (2 - μx)) := by
    field_simp [h1.ne', h2.ne']
    ring
  have hden : 0 < (1 + μx) * (2 - μx) := mul_pos h1 h2
  have hfac : 0 < μx * (1 - μx) := mul_pos hμ0 (sub_pos.mpr hμ1)
  constructor
  · intro h
    have hpos : 0 < μx * (1 - μx) * (1 - 2 * μx) / ((1 + μx) * (2 - μx)) := by linarith
    have hnum : 0 < μx * (1 - μx) * (1 - 2 * μx) := (div_pos_iff_of_pos_right hden).mp hpos
    have hlin : 0 < 1 - 2 * μx := (mul_pos_iff_of_pos_left hfac).mp hnum
    linarith
  · intro h
    have hlin : 0 < 1 - 2 * μx := by linarith
    have hpos : 0 < μx * (1 - μx) * (1 - 2 * μx) / ((1 + μx) * (2 - μx)) :=
      div_pos (mul_pos hfac hlin) hden
    linarith

/-- On `(0, 1)`, `b_2(μ_x) < b_1(μ_x)` if and only if `1 / 2 < μ_x`. -/
theorem betaBoundary2_lt_betaBoundary1_iff {μx : ℝ} (hμ0 : 0 < μx) (hμ1 : μx < 1) :
    betaBoundary2 μx < betaBoundary1 μx ↔ 1 / 2 < μx := by
  have h := betaBoundary1_lt_betaBoundary2_iff (sub_pos.mpr hμ1) (by linarith : 1 - μx < 1)
  have h1 : betaBoundary1 (1 - μx) = betaBoundary2 μx := by
    rw [← betaBoundary2_one_sub (1 - μx), sub_sub_cancel]
  rw [h1, betaBoundary2_one_sub] at h
  rw [h]
  constructor <;> intro hm <;> linarith

/-- Algebraic sign identity for `α - 1` in terms of `b_1(μ_x) - v_x`. -/
theorem betaAlphaOfMoments_sub_one {μx vx : ℝ} (hμ0 : μx ≠ -1) (hvx : vx ≠ 0) :
    betaAlphaOfMoments μx vx - 1 = (1 + μx) * (betaBoundary1 μx - vx) / vx := by
  rw [betaAlphaOfMoments_def, betaBoundary1_def]
  have h1 : 1 + μx ≠ 0 := by
    intro h
    apply hμ0
    linarith
  field_simp [hvx, h1]
  ring

/-- Algebraic sign identity for `β - 1` in terms of `b_2(μ_x) - v_x`. -/
theorem betaBetaOfMoments_sub_one {μx vx : ℝ} (hμ2 : μx ≠ 2) (hvx : vx ≠ 0) :
    betaBetaOfMoments μx vx - 1 = (2 - μx) * (betaBoundary2 μx - vx) / vx := by
  rw [betaBetaOfMoments_def, betaBoundary2_def]
  have h2 : 2 - μx ≠ 0 := by
    intro h
    apply hμ2
    linarith
  field_simp [hvx, h2]
  ring

/-- Regime (i) in `(μ_x, v_x)` space: `μ_x ∈ (0, 1)` and
`max (b_1(μ_x)) (b_2(μ_x)) < v_x < v_max(μ_x)` (`α < 1, β < 1`). -/
def isBetaRegimeI (μx vx : ℝ) : Prop :=
  μx ∈ Set.Ioo (0 : ℝ) 1 ∧ vx ∈ Set.Ioo (max (betaBoundary1 μx) (betaBoundary2 μx)) (betaMaxVar μx)

/-- Unfolding lemma for `isBetaRegimeI`. -/
theorem isBetaRegimeI_def (μx vx : ℝ) :
    isBetaRegimeI μx vx ↔
      μx ∈ Set.Ioo (0 : ℝ) 1 ∧
        vx ∈ Set.Ioo (max (betaBoundary1 μx) (betaBoundary2 μx)) (betaMaxVar μx) := by
  rfl

/-- Regime (ii) in `(μ_x, v_x)` space: `μ_x ∈ (1 / 2, 1)` and `b_2(μ_x) < v_x < b_1(μ_x)`
(`α > 1, β < 1`). -/
def isBetaRegimeII (μx vx : ℝ) : Prop :=
  μx ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ vx ∈ Set.Ioo (betaBoundary2 μx) (betaBoundary1 μx)

/-- Unfolding lemma for `isBetaRegimeII`. -/
theorem isBetaRegimeII_def (μx vx : ℝ) :
    isBetaRegimeII μx vx ↔
      μx ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ vx ∈ Set.Ioo (betaBoundary2 μx) (betaBoundary1 μx) := by
  rfl

/-- Regime (iii) in `(μ_x, v_x)` space: `μ_x ∈ (0, 1 / 2)` and `b_1(μ_x) < v_x < b_2(μ_x)`
(`α < 1, β > 1`). -/
def isBetaRegimeIII (μx vx : ℝ) : Prop :=
  μx ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ vx ∈ Set.Ioo (betaBoundary1 μx) (betaBoundary2 μx)

/-- Unfolding lemma for `isBetaRegimeIII`. -/
theorem isBetaRegimeIII_def (μx vx : ℝ) :
    isBetaRegimeIII μx vx ↔
      μx ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ vx ∈ Set.Ioo (betaBoundary1 μx) (betaBoundary2 μx) := by
  rfl

/-- Regime (iv) in `(μ_x, v_x)` space: `μ_x ∈ (0, 1)` and `0 < v_x < min (b_1(μ_x)) (b_2(μ_x))`
(`α > 1, β > 1`). -/
def isBetaRegimeIV (μx vx : ℝ) : Prop :=
  μx ∈ Set.Ioo (0 : ℝ) 1 ∧ vx ∈ Set.Ioo (0 : ℝ) (min (betaBoundary1 μx) (betaBoundary2 μx))

/-- Unfolding lemma for `isBetaRegimeIV`. -/
theorem isBetaRegimeIV_def (μx vx : ℝ) :
    isBetaRegimeIV μx vx ↔
      μx ∈ Set.Ioo (0 : ℝ) 1 ∧
        vx ∈ Set.Ioo (0 : ℝ) (min (betaBoundary1 μx) (betaBoundary2 μx)) := by
  rfl

private theorem betaAlpha_lt_one_iff {μx vx : ℝ} (hμ0 : 0 < μx) (hvx0 : 0 < vx) :
    betaAlphaOfMoments μx vx < 1 ↔ betaBoundary1 μx < vx := by
  have h := betaAlphaOfMoments_sub_one (by linarith : μx ≠ -1) hvx0.ne'
  have h1 : 0 < 1 + μx := by linarith
  rw [← sub_neg, h, div_neg_iff]
  constructor
  · rintro (⟨hpos, hneg⟩ | ⟨hneg, _⟩)
    · linarith
    · have hfac : 1 + μx < 0 ∨ betaBoundary1 μx - vx < 0 := by
        rcases mul_neg_iff.mp hneg with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact Or.inr hb
        · exact Or.inl ha
      rcases hfac with ha | hb <;> linarith
  · intro hlt
    refine Or.inr ⟨mul_neg_of_pos_of_neg h1 (by linarith), hvx0⟩

private theorem one_lt_betaAlpha_iff {μx vx : ℝ} (hμ0 : 0 < μx) (hvx0 : 0 < vx) :
    1 < betaAlphaOfMoments μx vx ↔ vx < betaBoundary1 μx := by
  have h := betaAlphaOfMoments_sub_one (by linarith : μx ≠ -1) hvx0.ne'
  have h1 : 0 < 1 + μx := by linarith
  rw [← sub_pos, h, div_pos_iff_of_pos_right hvx0]
  constructor
  · intro hpos
    have : 0 < betaBoundary1 μx - vx := (mul_pos_iff_of_pos_left h1).mp hpos
    linarith
  · intro hlt
    exact mul_pos h1 (by linarith)

private theorem betaBeta_lt_one_iff {μx vx : ℝ} (hμ1 : μx < 1) (hvx0 : 0 < vx) :
    betaBetaOfMoments μx vx < 1 ↔ betaBoundary2 μx < vx := by
  have h := betaBetaOfMoments_sub_one (by linarith : μx ≠ 2) hvx0.ne'
  have h2 : 0 < 2 - μx := by linarith
  rw [← sub_neg, h, div_neg_iff]
  constructor
  · rintro (⟨hpos, hneg⟩ | ⟨hneg, _⟩)
    · linarith
    · have hfac : 2 - μx < 0 ∨ betaBoundary2 μx - vx < 0 := by
        rcases mul_neg_iff.mp hneg with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact Or.inr hb
        · exact Or.inl ha
      rcases hfac with ha | hb <;> linarith
  · intro hlt
    refine Or.inr ⟨mul_neg_of_pos_of_neg h2 (by linarith), hvx0⟩

private theorem one_lt_betaBeta_iff {μx vx : ℝ} (hμ1 : μx < 1) (hvx0 : 0 < vx) :
    1 < betaBetaOfMoments μx vx ↔ vx < betaBoundary2 μx := by
  have h := betaBetaOfMoments_sub_one (by linarith : μx ≠ 2) hvx0.ne'
  have h2 : 0 < 2 - μx := by linarith
  rw [← sub_pos, h, div_pos_iff_of_pos_right hvx0]
  constructor
  · intro hpos
    have : 0 < betaBoundary2 μx - vx := (mul_pos_iff_of_pos_left h2).mp hpos
    linarith
  · intro hlt
    exact mul_pos h2 (by linarith)

/-- Equivalence between `isBetaRegimeI μx vx` and `α < 1 ∧ β < 1` on the admissible `(μ_x, v_x)`
domain. -/
theorem isBetaRegimeI_iff {μx vx : ℝ} (hμ : μx ∈ Set.Ioo (0 : ℝ) 1)
    (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx)) :
    isBetaRegimeI μx vx ↔ betaAlphaOfMoments μx vx < 1 ∧ betaBetaOfMoments μx vx < 1 := by
  rw [isBetaRegimeI_def, betaAlpha_lt_one_iff hμ.1 hvx.1, betaBeta_lt_one_iff hμ.2 hvx.1]
  simp [hμ, hvx.2, max_lt_iff]

/-- Equivalence between `isBetaRegimeII μx vx` and `1 < α ∧ β < 1` on the admissible `(μ_x, v_x)`
domain. -/
theorem isBetaRegimeII_iff {μx vx : ℝ} (hμ : μx ∈ Set.Ioo (0 : ℝ) 1)
    (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx)) :
    isBetaRegimeII μx vx ↔ 1 < betaAlphaOfMoments μx vx ∧ betaBetaOfMoments μx vx < 1 := by
  rw [isBetaRegimeII_def, one_lt_betaAlpha_iff hμ.1 hvx.1, betaBeta_lt_one_iff hμ.2 hvx.1]
  constructor
  · rintro ⟨_, hv1, hv2⟩
    exact ⟨hv2, hv1⟩
  · rintro ⟨hv1, hv2⟩
    have hb21 : betaBoundary2 μx < betaBoundary1 μx := hv2.trans hv1
    have hhalf : 1 / 2 < μx := (betaBoundary2_lt_betaBoundary1_iff hμ.1 hμ.2).mp hb21
    exact ⟨⟨hhalf, hμ.2⟩, hv2, hv1⟩

/-- Equivalence between `isBetaRegimeIII μx vx` and `α < 1 ∧ 1 < β` on the admissible
`(μ_x, v_x)` domain. -/
theorem isBetaRegimeIII_iff {μx vx : ℝ} (hμ : μx ∈ Set.Ioo (0 : ℝ) 1)
    (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx)) :
    isBetaRegimeIII μx vx ↔ betaAlphaOfMoments μx vx < 1 ∧ 1 < betaBetaOfMoments μx vx := by
  rw [isBetaRegimeIII_def, betaAlpha_lt_one_iff hμ.1 hvx.1, one_lt_betaBeta_iff hμ.2 hvx.1]
  constructor
  · rintro ⟨_, hv1, hv2⟩
    exact ⟨hv1, hv2⟩
  · rintro ⟨hv1, hv2⟩
    have hb12 : betaBoundary1 μx < betaBoundary2 μx := hv1.trans hv2
    have hhalf : μx < 1 / 2 := (betaBoundary1_lt_betaBoundary2_iff hμ.1 hμ.2).mp hb12
    exact ⟨⟨hμ.1, hhalf⟩, hv1, hv2⟩

/-- Equivalence between `isBetaRegimeIV μx vx` and `1 < α ∧ 1 < β` on the admissible `(μ_x, v_x)`
domain. -/
theorem isBetaRegimeIV_iff {μx vx : ℝ} (hμ : μx ∈ Set.Ioo (0 : ℝ) 1)
    (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx)) :
    isBetaRegimeIV μx vx ↔ 1 < betaAlphaOfMoments μx vx ∧ 1 < betaBetaOfMoments μx vx := by
  rw [isBetaRegimeIV_def, one_lt_betaAlpha_iff hμ.1 hvx.1, one_lt_betaBeta_iff hμ.2 hvx.1]
  simp [hμ, hvx.1, lt_min_iff]

/-- Every point `(μ_x, v_x)` in any of the four regimes lies in the admissible Beta parameter
domain `(0, 1) × (0, v_max(μ_x))`. -/
theorem mem_admissible_of_isBetaRegime {μx vx : ℝ}
    (h : isBetaRegimeI μx vx ∨ isBetaRegimeII μx vx ∨ isBetaRegimeIII μx vx ∨
      isBetaRegimeIV μx vx) :
    μx ∈ Set.Ioo (0 : ℝ) 1 ∧ vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx) := by
  rcases h with h1 | h2 | h3 | h4
  · rw [isBetaRegimeI_def] at h1
    have hb1 := betaBoundary1_pos h1.1.1 h1.1.2
    exact ⟨h1.1, (hb1.trans_le (le_max_left _ _)).trans h1.2.1, h1.2.2⟩
  · rw [isBetaRegimeII_def] at h2
    have hμ : μx ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [h2.1.1], h2.1.2⟩
    have hb2 := betaBoundary2_pos hμ.1 hμ.2
    have hb1 := betaBoundary1_lt_betaMaxVar hμ.1 hμ.2
    exact ⟨hμ, hb2.trans h2.2.1, h2.2.2.trans hb1⟩
  · rw [isBetaRegimeIII_def] at h3
    have hμ : μx ∈ Set.Ioo (0 : ℝ) 1 := ⟨h3.1.1, by linarith [h3.1.2]⟩
    have hb1 := betaBoundary1_pos hμ.1 hμ.2
    have hb2 := betaBoundary2_lt_betaMaxVar hμ.1 hμ.2
    exact ⟨hμ, hb1.trans h3.2.1, h3.2.2.trans hb2⟩
  · rw [isBetaRegimeIV_def] at h4
    have hb1 := betaBoundary1_lt_betaMaxVar h4.1.1 h4.1.2
    exact ⟨h4.1, h4.2.1, h4.2.2.trans ((min_le_left _ _).trans_lt hb1)⟩

/-- Pairwise disjointness and exhaustive partition of `(0, 1) × (0, v_max(μ_x))` away from the two
boundary curves `b_1(μ_x)` and `b_2(μ_x)`. -/
theorem isBetaRegime_partition {μx vx : ℝ} (hμ : μx ∈ Set.Ioo (0 : ℝ) 1)
    (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx))
    (hne1 : vx ≠ betaBoundary1 μx) (hne2 : vx ≠ betaBoundary2 μx) :
    isBetaRegimeI μx vx ∨ isBetaRegimeII μx vx ∨ isBetaRegimeIII μx vx ∨
      isBetaRegimeIV μx vx := by
  rw [isBetaRegimeI_iff hμ hvx, isBetaRegimeII_iff hμ hvx,
    isBetaRegimeIII_iff hμ hvx, isBetaRegimeIV_iff hμ hvx]
  have hαne : betaAlphaOfMoments μx vx ≠ 1 := by
    intro heq
    apply hne1
    have h := betaAlphaOfMoments_sub_one (by linarith [hμ.1] : μx ≠ -1) hvx.1.ne'
    rw [heq, sub_self] at h
    have hnum : (1 + μx) * (betaBoundary1 μx - vx) = 0 := by
      have := congr_arg (· * vx) h.symm
      simpa [hvx.1.ne'] using this
    rcases mul_eq_zero.mp hnum with h0 | h0
    · linarith [hμ.1]
    · linarith
  have hβne : betaBetaOfMoments μx vx ≠ 1 := by
    intro heq
    apply hne2
    have h := betaBetaOfMoments_sub_one (by linarith [hμ.2] : μx ≠ 2) hvx.1.ne'
    rw [heq, sub_self] at h
    have hnum : (2 - μx) * (betaBoundary2 μx - vx) = 0 := by
      have := congr_arg (· * vx) h.symm
      simpa [hvx.1.ne'] using this
    rcases mul_eq_zero.mp hnum with h0 | h0
    · linarith [hμ.2]
    · linarith
  rcases lt_or_gt_of_ne hαne with hαlt | hαgt <;>
    rcases lt_or_gt_of_ne hβne with hβlt | hβgt
  · exact Or.inl ⟨hαlt, hβlt⟩
  · exact Or.inr (Or.inr (Or.inl ⟨hαlt, hβgt⟩))
  · exact Or.inr (Or.inl ⟨hαgt, hβlt⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hαgt, hβgt⟩))

/-- Mutual disjointness of the four regimes. -/
theorem isBetaRegime_disjoint {μx vx : ℝ} :
    ¬ (isBetaRegimeI μx vx ∧ isBetaRegimeII μx vx) ∧
    ¬ (isBetaRegimeI μx vx ∧ isBetaRegimeIII μx vx) ∧
    ¬ (isBetaRegimeI μx vx ∧ isBetaRegimeIV μx vx) ∧
    ¬ (isBetaRegimeII μx vx ∧ isBetaRegimeIII μx vx) ∧
    ¬ (isBetaRegimeII μx vx ∧ isBetaRegimeIV μx vx) ∧
    ¬ (isBetaRegimeIII μx vx ∧ isBetaRegimeIV μx vx) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨h1, h2⟩
    have ha := mem_admissible_of_isBetaRegime (Or.inl h1)
    rw [isBetaRegimeI_iff ha.1 ha.2] at h1
    rw [isBetaRegimeII_iff ha.1 ha.2] at h2
    linarith [h1.1, h2.1]
  · intro ⟨h1, h3⟩
    have ha := mem_admissible_of_isBetaRegime (Or.inl h1)
    rw [isBetaRegimeI_iff ha.1 ha.2] at h1
    rw [isBetaRegimeIII_iff ha.1 ha.2] at h3
    linarith [h1.2, h3.2]
  · intro ⟨h1, h4⟩
    have ha := mem_admissible_of_isBetaRegime (Or.inl h1)
    rw [isBetaRegimeI_iff ha.1 ha.2] at h1
    rw [isBetaRegimeIV_iff ha.1 ha.2] at h4
    linarith [h1.1, h4.1]
  · intro ⟨h2, h3⟩
    rw [isBetaRegimeII_def] at h2
    rw [isBetaRegimeIII_def] at h3
    linarith [h2.1.1, h3.1.2]
  · intro ⟨h2, h4⟩
    have ha := mem_admissible_of_isBetaRegime (Or.inr (Or.inl h2))
    rw [isBetaRegimeII_iff ha.1 ha.2] at h2
    rw [isBetaRegimeIV_iff ha.1 ha.2] at h4
    linarith [h2.2, h4.2]
  · intro ⟨h3, h4⟩
    have ha := mem_admissible_of_isBetaRegime (Or.inr (Or.inr (Or.inl h3)))
    rw [isBetaRegimeIII_iff ha.1 ha.2] at h3
    rw [isBetaRegimeIV_iff ha.1 ha.2] at h4
    linarith [h3.1, h4.1]

/-! ### Beta PDF endpoint limits, monotonicity, and interior mode/antimode -/

private lemma betaPDFReal_eq_of_mem_Ioo {α β x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    betaPDFReal α β x = (1 / ProbabilityTheory.beta α β) * x ^ (α - 1) * (1 - x) ^ (β - 1) := by
  rw [betaPDFReal, ite_eq_left_iff.mpr (fun h ↦ (h ⟨hx.1, hx.2⟩).elim)]

private lemma eventually_mem_Ioo_nhdsGT_zero_beta :
    ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Set.Ioo (0 : ℝ) 1 :=
  Filter.Eventually.and (eventually_nhdsWithin_of_forall fun _ hx ↦ hx)
    (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))

/-- When `0 < α < 1` and `0 < β`, `betaPDFReal α β x → +∞` as `x → 0⁺` (Regimes (i) and
(iii)). -/
theorem tendsto_betaPDFReal_zero_of_lt_one {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    Tendsto (betaPDFReal α β) (𝓝[>] 0) atTop := by
  have hC : 0 < 1 / ProbabilityTheory.beta α β := one_div_pos.mpr (beta_pos hα0 hβ)
  have hxpow : Tendsto (fun x : ℝ ↦ x ^ (α - 1)) (𝓝[>] 0) atTop :=
    _root_.tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hα1)
  have h1xpow : Tendsto (fun x : ℝ ↦ (1 - x) ^ (β - 1)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ (β - 1)) 0 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto
      (fun x : ℝ ↦ (1 / ProbabilityTheory.beta α β) * (x ^ (α - 1) * (1 - x) ^ (β - 1)))
      (𝓝[>] 0) atTop :=
    (hxpow.atTop_mul_pos zero_lt_one h1xpow).const_mul_atTop hC
  refine hprod.congr' ?_
  filter_upwards [eventually_mem_Ioo_nhdsGT_zero_beta] with x hx
  rw [betaPDFReal_eq_of_mem_Ioo hx, mul_assoc]

/-- When `1 < α`, `betaPDFReal α β x → 0` as `x → 0⁺` (Regimes (ii) and (iv)). -/
theorem tendsto_betaPDFReal_zero_of_one_lt {α β : ℝ} (hα : 1 < α) :
    Tendsto (betaPDFReal α β) (𝓝[>] 0) (𝓝 0) := by
  have hxpow : Tendsto (fun x : ℝ ↦ x ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (α - 1)) 0 :=
      continuousAt_id.rpow_const (Or.inr (sub_pos.mpr hα).le)
    simpa [Real.zero_rpow (sub_pos.mpr hα).ne'] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h1xpow : Tendsto (fun x : ℝ ↦ (1 - x) ^ (β - 1)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ (β - 1)) 0 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto
      (fun x : ℝ ↦ 1 / ProbabilityTheory.beta α β * x ^ (α - 1) * (1 - x) ^ (β - 1))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := 1 / ProbabilityTheory.beta α β)).mul hxpow).mul h1xpow
  refine hprod.congr' ?_
  filter_upwards [eventually_mem_Ioo_nhdsGT_zero_beta] with x hx
  exact (betaPDFReal_eq_of_mem_Ioo hx).symm

private lemma tendsto_one_sub_nhdsLT_one :
    Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : ContinuousAt (fun x : ℝ ↦ 1 - x) 1 := continuousAt_const.sub continuousAt_id
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.mpr hx

/-- When `0 < α` and `0 < β < 1`, `betaPDFReal α β x → +∞` as `x → 1⁻` (Regimes (i) and
(ii)). -/
theorem tendsto_betaPDFReal_one_of_lt_one {α β : ℝ}
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (betaPDFReal α β) (𝓝[<] 1) atTop := by
  have h := (tendsto_betaPDFReal_zero_of_lt_one hβ0 hβ1 hα).comp tendsto_one_sub_nhdsLT_one
  refine h.congr fun x ↦ ?_
  exact TauCeti.Probability.betaPDFReal_one_sub β α x

/-- When `1 < β`, `betaPDFReal α β x → 0` as `x → 1⁻` (Regimes (iii) and (iv)). -/
theorem tendsto_betaPDFReal_one_of_one_lt {α β : ℝ} (hβ : 1 < β) :
    Tendsto (betaPDFReal α β) (𝓝[<] 1) (𝓝 0) := by
  have h := (tendsto_betaPDFReal_zero_of_one_lt (β := α) hβ).comp tendsto_one_sub_nhdsLT_one
  refine h.congr fun x ↦ ?_
  exact TauCeti.Probability.betaPDFReal_one_sub β α x

/-- Tail dominance in Regime (i) (and whenever `0 < β < α`): for every `x ∈ (0, 1 / 2)`,
`betaPDFReal α β x < betaPDFReal α β (1 - x)`. -/
theorem betaPDFReal_lt_refl_of_lt_half {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβα : β < α)
    (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    betaPDFReal α β x < betaPDFReal α β (1 - x) := by
  have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, by linarith⟩
  have h1x_mem : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [betaPDFReal_eq_of_mem_Ioo hx_mem, betaPDFReal_eq_of_mem_Ioo h1x_mem]
  have hC : 0 < 1 / ProbabilityTheory.beta α β := one_div_pos.mpr (beta_pos hα hβ)
  have h1x_pos : 0 < 1 - x := by linarith
  have h1x_gt : x < 1 - x := by linarith
  have hrat : (x / (1 - x)) ^ (α - β) < 1 :=
    Real.rpow_lt_one (div_pos hx0 h1x_pos).le ((div_lt_one h1x_pos).mpr h1x_gt)
      (sub_pos.mpr hβα)
  have hmul : x ^ (α - 1) * (1 - x) ^ (β - 1) < (1 - x) ^ (α - 1) * (1 - (1 - x)) ^ (β - 1) := by
    have hpos : 0 < (1 - x) ^ (α - 1) * x ^ (β - 1) := by positivity
    have hrew : x ^ (α - 1) * (1 - x) ^ (β - 1) =
        ((1 - x) ^ (α - 1) * x ^ (β - 1)) * (x / (1 - x)) ^ (α - β) := by
      rw [Real.div_rpow hx0.le h1x_pos.le]
      have h1 : x ^ (α - 1) = x ^ (β - 1) * x ^ (α - β) := by
        rw [← Real.rpow_add hx0]
        ring_nf
      have h2 : (1 - x) ^ (α - 1) = (1 - x) ^ (β - 1) * (1 - x) ^ (α - β) := by
        rw [← Real.rpow_add h1x_pos]
        ring_nf
      have hne : (1 - x) ^ (α - β) ≠ 0 := (Real.rpow_pos_of_pos h1x_pos _).ne'
      rw [h1, h2]
      field_simp [hne]
    rw [sub_sub_cancel, hrew]
    simpa [mul_one] using mul_lt_mul_of_pos_left hrat hpos
  rw [mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_left hmul hC

/-- When `0 < β < α`, `betaPDFReal α β x / betaPDFReal α β (1 - x) → 0` as `x → 0⁺`, showing that
the divergence at `x = 1` dominates the divergence at `x = 0`. -/
theorem tendsto_betaPDFReal_div_refl_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβα : β < α) :
    Tendsto (fun x : ℝ ↦ betaPDFReal α β x / betaPDFReal α β (1 - x)) (𝓝[>] 0) (𝓝 0) := by
  have hxpow : Tendsto (fun x : ℝ ↦ (x / (1 - x)) ^ (α - β)) (𝓝[>] 0) (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ ↦ x / (1 - x)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun x : ℝ ↦ x / (1 - x)) 0 :=
        continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hrpow : ContinuousAt (fun u : ℝ ↦ u ^ (α - β)) 0 :=
      continuousAt_id.rpow_const (Or.inr (sub_pos.mpr hβα).le)
    have h0 : Tendsto (fun u : ℝ ↦ u ^ (α - β)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_pos.mpr hβα).ne'] using hrpow.tendsto
    exact h0.comp hbase
  refine hxpow.congr' ?_
  filter_upwards [eventually_mem_Ioo_nhdsGT_zero_beta] with x hx
  have h1x_mem : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩
  rw [betaPDFReal_eq_of_mem_Ioo hx, betaPDFReal_eq_of_mem_Ioo h1x_mem, sub_sub_cancel]
  have hbeta : ProbabilityTheory.beta α β ≠ 0 := (beta_pos hα hβ).ne'
  rw [Real.div_rpow hx.1.le (sub_pos.mpr hx.2).le]
  have hx1 : x ^ (α - 1) = x ^ (β - 1) * x ^ (α - β) := by
    rw [← Real.rpow_add hx.1]
    ring_nf
  have h1x1 : (1 - x) ^ (α - 1) = (1 - x) ^ (β - 1) * (1 - x) ^ (α - β) := by
    rw [← Real.rpow_add (sub_pos.mpr hx.2)]
    ring_nf
  have hxb : x ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hx.1 _).ne'
  have h1xb : (1 - x) ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _).ne'
  have h1xab : (1 - x) ^ (α - β) ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _).ne'
  rw [hx1, h1x1]
  field_simp [hbeta, hxb, h1xb, h1xab]

/-- In Regime (ii) (`1 < α` and `0 < β < 1`), `betaPDFReal α β` is strictly increasing on
`(0, 1)`. -/
theorem strictMonoOn_betaPDFReal_of_one_lt_of_lt_one {α β : ℝ}
    (hα : 1 < α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictMonoOn (betaPDFReal α β) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [betaPDFReal_eq_of_mem_Ioo hx, betaPDFReal_eq_of_mem_Ioo hy]
  have hC : 0 < 1 / ProbabilityTheory.beta α β := one_div_pos.mpr (beta_pos hα0 hβ0)
  have h1 : x ^ (α - 1) < y ^ (α - 1) :=
    Real.rpow_lt_rpow hx.1.le hxy (sub_pos.mpr hα)
  have h2 : (1 - x) ^ (β - 1) < (1 - y) ^ (β - 1) :=
    Real.rpow_lt_rpow_of_neg (sub_pos.mpr hy.2) (by linarith) (sub_neg.mpr hβ1)
  have h1_pos : 0 < x ^ (α - 1) := Real.rpow_pos_of_pos hx.1 _
  have h2_pos : 0 < (1 - x) ^ (β - 1) := Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _
  rw [mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_left (mul_lt_mul'' h1 h2 h1_pos.le h2_pos.le) hC

/-- In Regime (iii) (`0 < α < 1` and `1 < β`), `betaPDFReal α β` is strictly decreasing on
`(0, 1)`. -/
theorem strictAntiOn_betaPDFReal_of_lt_one_of_one_lt {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 1 < β) :
    StrictAntiOn (betaPDFReal α β) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rw [betaPDFReal_eq_of_mem_Ioo hx, betaPDFReal_eq_of_mem_Ioo hy]
  have hC : 0 < 1 / ProbabilityTheory.beta α β := one_div_pos.mpr (beta_pos hα0 hβ0)
  have h1 : y ^ (α - 1) < x ^ (α - 1) :=
    Real.rpow_lt_rpow_of_neg hx.1 hxy (sub_neg.mpr hα1)
  have h2 : (1 - y) ^ (β - 1) < (1 - x) ^ (β - 1) :=
    Real.rpow_lt_rpow (sub_pos.mpr hy.2).le (by linarith) (sub_pos.mpr hβ)
  have h1_pos : 0 < y ^ (α - 1) := Real.rpow_pos_of_pos hy.1 _
  have h2_pos : 0 < (1 - y) ^ (β - 1) := Real.rpow_pos_of_pos (sub_pos.mpr hy.2) _
  rw [mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_left (mul_lt_mul'' h1 h2 h1_pos.le h2_pos.le) hC

/-- Interior critical point `(α - 1) / (α + β - 2)` of the Beta density, serving as the unique
strict global mode in Regime (iv) (`1 < α, 1 < β`) and the unique strict global minimum in
Regime (i) (`0 < α < 1, 0 < β < 1`). -/
def betaMode (α β : ℝ) : ℝ :=
  (α - 1) / (α + β - 2)

/-- Unfolding lemma for `betaMode`. -/
theorem betaMode_def (α β : ℝ) :
    betaMode α β = (α - 1) / (α + β - 2) := by
  rfl

/-- In Regime (iv) (`1 < α, 1 < β`), `betaMode α β ∈ (0, 1)`. -/
theorem betaMode_mem_Ioo_of_one_lt {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    betaMode α β ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [betaMode_def, Set.mem_Ioo]
  have hden : 0 < α + β - 2 := by linarith
  refine ⟨div_pos (sub_pos.mpr hα) hden, ?_⟩
  rw [div_lt_one hden]
  linarith

/-- In Regime (i) (`α < 1, β < 1`), `betaMode α β ∈ (0, 1)`. -/
theorem betaMode_mem_Ioo_of_lt_one {α β : ℝ} (hα : α < 1) (hβ : β < 1) :
    betaMode α β ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [betaMode_def, Set.mem_Ioo]
  have hden : α + β - 2 < 0 := by linarith
  refine ⟨div_pos_of_neg_of_neg (sub_neg.mpr hα) hden, ?_⟩
  rw [div_lt_one_of_neg hden]
  linarith

private def betaLogKernel (α β x : ℝ) : ℝ :=
  (α - 1) * Real.log x + (β - 1) * Real.log (1 - x)

private lemma betaPDFReal_eq_const_mul_exp_logKernel {α β x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    betaPDFReal α β x = (1 / ProbabilityTheory.beta α β) * Real.exp (betaLogKernel α β x) := by
  rw [betaPDFReal_eq_of_mem_Ioo hx, betaLogKernel, Real.exp_add,
    Real.rpow_def_of_pos hx.1, Real.rpow_def_of_pos (sub_pos.mpr hx.2),
    mul_comm (α - 1), mul_comm (β - 1), mul_assoc]

private lemma continuousOn_betaLogKernel (α β : ℝ) :
    ContinuousOn (betaLogKernel α β) (Set.Ioo (0 : ℝ) 1) := by
  refine ContinuousOn.add ?_ ?_
  · exact continuousOn_const.mul
      (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.1.ne')
  · refine continuousOn_const.mul (Real.continuousOn_log.comp
      (continuous_const.sub continuous_id).continuousOn ?_)
    intro x hx
    exact (sub_pos.mpr hx.2).ne'

private lemma hasDerivAt_betaLogKernel (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (betaLogKernel α β)
      (((α - 1) * (1 - x) - (β - 1) * x) / (x * (1 - x))) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x0 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.log y) x⁻¹ x := Real.hasDerivAt_log hx0
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((-1 : ℝ) / (1 - x)) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring) |>.log h1x0
  have hcomb : HasDerivAt (betaLogKernel α β)
      ((α - 1) * x⁻¹ + (β - 1) * ((-1 : ℝ) / (1 - x))) x :=
    (h1.const_mul (α - 1)).add (h2.const_mul (β - 1))
  refine hcomb.congr_deriv ?_
  field_simp [hx0, h1x0]
  ring

private lemma betaPDFReal_lt_of_logKernel_lt {α β x y : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hlog : betaLogKernel α β x < betaLogKernel α β y) :
    betaPDFReal α β x < betaPDFReal α β y := by
  rw [betaPDFReal_eq_const_mul_exp_logKernel hx,
    betaPDFReal_eq_const_mul_exp_logKernel hy]
  have hC : 0 < 1 / ProbabilityTheory.beta α β := one_div_pos.mpr (beta_pos hα hβ)
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlog) hC

private lemma betaLogKernel_deriv_num_eq (α β x : ℝ) (hne : α + β - 2 ≠ 0) :
    (α - 1) * (1 - x) - (β - 1) * x = (α + β - 2) * (betaMode α β - x) := by
  rw [betaMode_def]
  field_simp [hne]
  ring

/-- In Regime (iv) (`1 < α, 1 < β`), `betaPDFReal α β` is strictly increasing on
`(0, betaMode α β]`. -/
theorem strictMonoOn_betaPDFReal_Ioc_mode {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    StrictMonoOn (betaPDFReal α β) (Set.Ioc 0 (betaMode α β)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hm : betaMode α β ∈ Set.Ioo (0 : ℝ) 1 := betaMode_mem_Ioo_of_one_lt hα hβ
  have hsub : Set.Ioc (0 : ℝ) (betaMode α β) ⊆ Set.Ioo 0 1 :=
    fun x hx ↦ ⟨hx.1, hx.2.trans_lt hm.2⟩
  have hlogMono : StrictMonoOn (betaLogKernel α β) (Set.Ioc 0 (betaMode α β)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (betaMode α β))
      ((continuousOn_betaLogKernel α β).mono hsub) fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hm.2⟩
    rw [(hasDerivAt_betaLogKernel α β hx_Ioo).deriv,
      betaLogKernel_deriv_num_eq α β x (by linarith)]
    have hnum : 0 < (α + β - 2) * (betaMode α β - x) :=
      mul_pos (by linarith) (sub_pos.mpr hx.2)
    exact div_pos hnum (mul_pos hx_Ioo.1 (sub_pos.mpr hx_Ioo.2))
  exact fun _ hx _ hy hxy ↦
    betaPDFReal_lt_of_logKernel_lt hα0 hβ0 (hsub hx) (hsub hy) (hlogMono hx hy hxy)

/-- In Regime (iv) (`1 < α, 1 < β`), `betaPDFReal α β` is strictly decreasing on
`[betaMode α β, 1)`. -/
theorem strictAntiOn_betaPDFReal_Ico_mode {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) :
    StrictAntiOn (betaPDFReal α β) (Set.Ico (betaMode α β) 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hm : betaMode α β ∈ Set.Ioo (0 : ℝ) 1 := betaMode_mem_Ioo_of_one_lt hα hβ
  have hsub : Set.Ico (betaMode α β) 1 ⊆ Set.Ioo 0 1 :=
    fun x hx ↦ ⟨hm.1.trans_le hx.1, hx.2⟩
  have hlogAnti : StrictAntiOn (betaLogKernel α β) (Set.Ico (betaMode α β) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico (betaMode α β) 1)
      ((continuousOn_betaLogKernel α β).mono hsub) fun x hx ↦ ?_
    rw [interior_Ico] at hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hm.1.trans hx.1, hx.2⟩
    rw [(hasDerivAt_betaLogKernel α β hx_Ioo).deriv,
      betaLogKernel_deriv_num_eq α β x (by linarith)]
    have hnum : (α + β - 2) * (betaMode α β - x) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hx.1)
    exact div_neg_of_neg_of_pos hnum (mul_pos hx_Ioo.1 (sub_pos.mpr hx_Ioo.2))
  exact fun _ hx _ hy hxy ↦
    betaPDFReal_lt_of_logKernel_lt hα0 hβ0 (hsub hy) (hsub hx) (hlogAnti hx hy hxy)

/-- In Regime (iv) (`1 < α, 1 < β`), `betaPDFReal α β` attains a unique strict global maximum on
`(0, 1)` at `betaMode α β`. -/
theorem betaPDFReal_lt_mode {α β x : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hne : x ≠ betaMode α β) :
    betaPDFReal α β x < betaPDFReal α β (betaMode α β) := by
  have hm : betaMode α β ∈ Set.Ioo (0 : ℝ) 1 := betaMode_mem_Ioo_of_one_lt hα hβ
  rcases lt_trichotomy x (betaMode α β) with hlt | heq | hgt
  · exact strictMonoOn_betaPDFReal_Ioc_mode hα hβ ⟨hx.1, hlt.le⟩ ⟨hm.1, le_rfl⟩ hlt
  · exact absurd heq hne
  · exact strictAntiOn_betaPDFReal_Ico_mode hα hβ ⟨le_rfl, hm.2⟩ ⟨hgt.le, hx.2⟩ hgt

/-- In Regime (i) (`0 < α < 1, 0 < β < 1`), `betaPDFReal α β` is strictly decreasing on
`(0, betaMode α β]`. -/
theorem strictAntiOn_betaPDFReal_Ioc_antimode {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictAntiOn (betaPDFReal α β) (Set.Ioc 0 (betaMode α β)) := by
  have hm : betaMode α β ∈ Set.Ioo (0 : ℝ) 1 := betaMode_mem_Ioo_of_lt_one hα1 hβ1
  have hsub : Set.Ioc (0 : ℝ) (betaMode α β) ⊆ Set.Ioo 0 1 :=
    fun x hx ↦ ⟨hx.1, hx.2.trans_lt hm.2⟩
  have hlogAnti : StrictAntiOn (betaLogKernel α β) (Set.Ioc 0 (betaMode α β)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (betaMode α β))
      ((continuousOn_betaLogKernel α β).mono hsub) fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hm.2⟩
    rw [(hasDerivAt_betaLogKernel α β hx_Ioo).deriv,
      betaLogKernel_deriv_num_eq α β x (by linarith)]
    have hnum : (α + β - 2) * (betaMode α β - x) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hx.2)
    exact div_neg_of_neg_of_pos hnum (mul_pos hx_Ioo.1 (sub_pos.mpr hx_Ioo.2))
  exact fun _ hx _ hy hxy ↦
    betaPDFReal_lt_of_logKernel_lt hα0 hβ0 (hsub hy) (hsub hx) (hlogAnti hx hy hxy)

/-- In Regime (i) (`0 < α < 1, 0 < β < 1`), `betaPDFReal α β` is strictly increasing on
`[betaMode α β, 1)`. -/
theorem strictMonoOn_betaPDFReal_Ico_antimode {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictMonoOn (betaPDFReal α β) (Set.Ico (betaMode α β) 1) := by
  have hm : betaMode α β ∈ Set.Ioo (0 : ℝ) 1 := betaMode_mem_Ioo_of_lt_one hα1 hβ1
  have hsub : Set.Ico (betaMode α β) 1 ⊆ Set.Ioo 0 1 :=
    fun x hx ↦ ⟨hm.1.trans_le hx.1, hx.2⟩
  have hlogMono : StrictMonoOn (betaLogKernel α β) (Set.Ico (betaMode α β) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico (betaMode α β) 1)
      ((continuousOn_betaLogKernel α β).mono hsub) fun x hx ↦ ?_
    rw [interior_Ico] at hx
    have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hm.1.trans hx.1, hx.2⟩
    rw [(hasDerivAt_betaLogKernel α β hx_Ioo).deriv,
      betaLogKernel_deriv_num_eq α β x (by linarith)]
    have hnum : 0 < (α + β - 2) * (betaMode α β - x) :=
      mul_pos_of_neg_of_neg (by linarith) (sub_neg.mpr hx.1)
    exact div_pos hnum (mul_pos hx_Ioo.1 (sub_pos.mpr hx_Ioo.2))
  exact fun _ hx _ hy hxy ↦
    betaPDFReal_lt_of_logKernel_lt hα0 hβ0 (hsub hx) (hsub hy) (hlogMono hx hy hxy)

/-- In Regime (i) (`0 < α < 1, 0 < β < 1`), `betaPDFReal α β` is U-shaped on `(0, 1)` with a
unique strict global minimum at `betaMode α β`. -/
theorem mode_lt_betaPDFReal {α β x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hne : x ≠ betaMode α β) :
    betaPDFReal α β (betaMode α β) < betaPDFReal α β x := by
  have hm : betaMode α β ∈ Set.Ioo (0 : ℝ) 1 := betaMode_mem_Ioo_of_lt_one hα1 hβ1
  rcases lt_trichotomy x (betaMode α β) with hlt | heq | hgt
  · exact strictAntiOn_betaPDFReal_Ioc_antimode hα0 hα1 hβ0 hβ1
      ⟨hx.1, hlt.le⟩ ⟨hm.1, le_rfl⟩ hlt
  · exact absurd heq hne
  · exact strictMonoOn_betaPDFReal_Ico_antimode hα0 hα1 hβ0 hβ1
      ⟨le_rfl, hm.2⟩ ⟨hgt.le, hx.2⟩ hgt

/-! ### Figure 3 witnesses across the four regimes -/

private lemma betaMeasure_mean_var_eq {α β μx vx : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h1 : α / (α + β) = μx) (h2 : α * β / ((α + β) ^ 2 * (α + β + 1)) = vx) :
    ∫ x, x ∂betaMeasure α β = μx ∧ variance id (betaMeasure α β) = vx := by
  rw [TauCeti.Probability.integral_id_betaMeasure hα hβ,
    TauCeti.Probability.variance_id_betaMeasure hα hβ]
  exact ⟨h1, h2⟩

/-- Regime (i) concrete witness: `(α, β) = (1 / 2, 1 / 4)`, corresponding to
`(μ_x, v_x) = (2 / 3, 8 / 63)`, with U-shaped PDF diverging at `0⁺` and `1⁻`, unique minimum at
`betaMode (1 / 2) (1 / 4) = 2 / 5`, and `x = 1` tail dominance (`β < α`). -/
theorem fig3_regimeI_witness :
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 4
    let μx : ℝ := 2 / 3
    let vx : ℝ := 8 / 63
    ∫ x, x ∂betaMeasure α β = μx ∧
    variance id (betaMeasure α β) = vx ∧
    isBetaRegimeI μx vx ∧
    betaMode α β = 2 / 5 ∧
    Tendsto (betaPDFReal α β) (𝓝[>] 0) atTop ∧
    Tendsto (betaPDFReal α β) (𝓝[<] 1) atTop ∧
    betaPDFReal α β (2 / 5) < betaPDFReal α β (1 / 10) ∧
    betaPDFReal α β (2 / 5) < betaPDFReal α β (9 / 10) ∧
    betaPDFReal α β (1 / 10) < betaPDFReal α β (9 / 10) := by
  intro α β μx vx
  obtain ⟨hmean, hvar⟩ := betaMeasure_mean_var_eq (α := α) (β := β) (μx := μx) (vx := vx)
    (by norm_num) (by norm_num) (by norm_num [α, β, μx]) (by norm_num [α, β, vx])
  have hreg : isBetaRegimeI μx vx := by
    rw [isBetaRegimeI_def, betaBoundary1_def, betaBoundary2_def, betaMaxVar_def]
    norm_num [μx, vx]
  have hmode : betaMode α β = 2 / 5 := by
    rw [betaMode_def]
    norm_num [α, β]
  have h0 : Tendsto (betaPDFReal α β) (𝓝[>] 0) atTop :=
    tendsto_betaPDFReal_zero_of_lt_one (by norm_num) (by norm_num) (by norm_num)
  have h1 : Tendsto (betaPDFReal α β) (𝓝[<] 1) atTop :=
    tendsto_betaPDFReal_one_of_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hmin1 : betaPDFReal α β (2 / 5) < betaPDFReal α β (1 / 10) := by
    rw [← hmode]
    exact mode_lt_betaPDFReal (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ (by rw [hmode]; norm_num)
  have hmin2 : betaPDFReal α β (2 / 5) < betaPDFReal α β (9 / 10) := by
    rw [← hmode]
    exact mode_lt_betaPDFReal (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ (by rw [hmode]; norm_num)
  have hasym : betaPDFReal α β (1 / 10) < betaPDFReal α β (9 / 10) := by
    have hlt := betaPDFReal_lt_refl_of_lt_half (by norm_num) (by norm_num) (by norm_num : β < α)
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1 / 2)
    rwa [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num] at hlt
  exact ⟨hmean, hvar, hreg, hmode, h0, h1, hmin1, hmin2, hasym⟩

/-- Regime (ii) concrete witness: `(α, β) = (6 / 5, 9 / 25)`, corresponding to
`(μ_x, v_x) = (10 / 13, 375 / 5408)`, with `μ_x > 1 / 2`, `betaPDFReal α β` strictly increasing on
`(0, 1)`, tending to `0` at `0⁺`, and diverging to `+∞` at `1⁻`. -/
theorem fig3_regimeII_witness :
    let α : ℝ := 6 / 5
    let β : ℝ := 9 / 25
    let μx : ℝ := 10 / 13
    let vx : ℝ := 375 / 5408
    ∫ x, x ∂betaMeasure α β = μx ∧
    variance id (betaMeasure α β) = vx ∧
    isBetaRegimeII μx vx ∧
    Tendsto (betaPDFReal α β) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (betaPDFReal α β) (𝓝[<] 1) atTop ∧
    StrictMonoOn (betaPDFReal α β) (Set.Ioo 0 1) := by
  intro α β μx vx
  obtain ⟨hmean, hvar⟩ := betaMeasure_mean_var_eq (α := α) (β := β) (μx := μx) (vx := vx)
    (by norm_num) (by norm_num) (by norm_num [α, β, μx]) (by norm_num [α, β, vx])
  have hreg : isBetaRegimeII μx vx := by
    rw [isBetaRegimeII_def, betaBoundary1_def, betaBoundary2_def]
    norm_num [μx, vx]
  exact ⟨hmean, hvar, hreg,
    tendsto_betaPDFReal_zero_of_one_lt (by norm_num),
    tendsto_betaPDFReal_one_of_lt_one (by norm_num) (by norm_num) (by norm_num),
    strictMonoOn_betaPDFReal_of_one_lt_of_lt_one (by norm_num) (by norm_num) (by norm_num)⟩

/-- Regime (iii) concrete witness: `(α, β) = (89 / 100, 33 / 25)`, corresponding to
`(μ_x, v_x) = (89 / 221, 391600 / 5225987)`, with `μ_x < 1 / 2`, `betaPDFReal α β` strictly
decreasing on `(0, 1)`, diverging to `+∞` at `0⁺`, and tending to `0` at `1⁻`. -/
theorem fig3_regimeIII_witness :
    let α : ℝ := 89 / 100
    let β : ℝ := 33 / 25
    let μx : ℝ := 89 / 221
    let vx : ℝ := 391600 / 5225987
    ∫ x, x ∂betaMeasure α β = μx ∧
    variance id (betaMeasure α β) = vx ∧
    isBetaRegimeIII μx vx ∧
    Tendsto (betaPDFReal α β) (𝓝[>] 0) atTop ∧
    Tendsto (betaPDFReal α β) (𝓝[<] 1) (𝓝 0) ∧
    StrictAntiOn (betaPDFReal α β) (Set.Ioo 0 1) := by
  intro α β μx vx
  obtain ⟨hmean, hvar⟩ := betaMeasure_mean_var_eq (α := α) (β := β) (μx := μx) (vx := vx)
    (by norm_num) (by norm_num) (by norm_num [α, β, μx]) (by norm_num [α, β, vx])
  have hreg : isBetaRegimeIII μx vx := by
    rw [isBetaRegimeIII_def, betaBoundary1_def, betaBoundary2_def]
    norm_num [μx, vx]
  exact ⟨hmean, hvar, hreg,
    tendsto_betaPDFReal_zero_of_lt_one (by norm_num) (by norm_num) (by norm_num),
    tendsto_betaPDFReal_one_of_one_lt (by norm_num),
    strictAntiOn_betaPDFReal_of_lt_one_of_one_lt (by norm_num) (by norm_num) (by norm_num)⟩

/-- Regime (iv) concrete witness: `(α, β) = (3 / 2, 9 / 5)`, corresponding to
`(μ_x, v_x) = (5 / 11, 300 / 5203)`, with unimodal PDF vanishing at `0⁺` and `1⁻` and attaining
its unique strict global maximum at `betaMode (3 / 2) (9 / 5) = 5 / 13`. -/
theorem fig3_regimeIV_witness :
    let α : ℝ := 3 / 2
    let β : ℝ := 9 / 5
    let μx : ℝ := 5 / 11
    let vx : ℝ := 300 / 5203
    ∫ x, x ∂betaMeasure α β = μx ∧
    variance id (betaMeasure α β) = vx ∧
    isBetaRegimeIV μx vx ∧
    betaMode α β = 5 / 13 ∧
    Tendsto (betaPDFReal α β) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (betaPDFReal α β) (𝓝[<] 1) (𝓝 0) ∧
    betaPDFReal α β (1 / 10) < betaPDFReal α β (5 / 13) ∧
    betaPDFReal α β (9 / 10) < betaPDFReal α β (5 / 13) := by
  intro α β μx vx
  obtain ⟨hmean, hvar⟩ := betaMeasure_mean_var_eq (α := α) (β := β) (μx := μx) (vx := vx)
    (by norm_num) (by norm_num) (by norm_num [α, β, μx]) (by norm_num [α, β, vx])
  have hreg : isBetaRegimeIV μx vx := by
    rw [isBetaRegimeIV_def, betaBoundary1_def, betaBoundary2_def]
    norm_num [μx, vx]
  have hmode : betaMode α β = 5 / 13 := by
    rw [betaMode_def]
    norm_num [α, β]
  have hmax1 : betaPDFReal α β (1 / 10) < betaPDFReal α β (5 / 13) := by
    rw [← hmode]
    exact betaPDFReal_lt_mode (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ (by rw [hmode]; norm_num)
  have hmax2 : betaPDFReal α β (9 / 10) < betaPDFReal α β (5 / 13) := by
    rw [← hmode]
    exact betaPDFReal_lt_mode (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ (by rw [hmode]; norm_num)
  exact ⟨hmean, hvar, hreg, hmode,
    tendsto_betaPDFReal_zero_of_one_lt (by norm_num),
    tendsto_betaPDFReal_one_of_one_lt (by norm_num),
    hmax1, hmax2⟩

end Papers.arxiv_2404_00822
