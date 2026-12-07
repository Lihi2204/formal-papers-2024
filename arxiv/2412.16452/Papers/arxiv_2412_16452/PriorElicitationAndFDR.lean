module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flora C. Shi, Stephen Bates, Martin J.
   Wainwright, "Sharp Results for Hypothesis Testing with Risk-Sensitive Agents",
   arXiv:2412.16452 (v1), https://arxiv.org/abs/2412.16452. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16452.StochasticAndComposite

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Prior Elicitation and Sharp Known-`β` Bayes FDR Bounds

This module formalizes the bivariate prior-null and Bayes FDR bound functions, Proposition 1,
and Theorem 1 of Shi, Bates,
and Wainwright (`arXiv:2412.16452v1`), together with Appendices A.1 and A.2 and the log-domain
monotonicity infrastructure of Appendix A.3:

1. Algebraic bound functions `priorNullBound`, `knownBetaBound`, and `logBoundPhi`
   (`main.tex:2253-2329`), with full monotonicity in `(β₀, β₁, Δ₀, Δ₁)`.
2. Proposition 1 (`propPriorElicit_partOne`, `propPriorElicit_partTwo`): sharp and envelope upper
   bounds on the prior null probability `q₀` of an opt-in agent.
3. Theorem 1 (`thmBound_upper`, `thmBound_upper_of_prior`, `thmBound_sharpness`): sharp known-`β`
   upper bound on the Bayes FDR and exact single-agent attainment over mixture priors.

## Main declarations

* `Papers.arxiv_2412_16452.priorNullBound`: bivariate prior-null bound
  `(β₁ Δ₁ - Δ^deny) / (β₁ Δ₁ - β₀ Δ₀)`.
* `Papers.arxiv_2412_16452.logBoundPhi`, `knownBetaBound_mono`: log-domain bound `Φ` and joint
  monotonicity of `knownBetaBound` in `(β₀, β₁, Δ₀, Δ₁)`.
* `Papers.arxiv_2412_16452.propPriorElicit_partOne`,
  `Papers.arxiv_2412_16452.propPriorElicit_partTwo`: Proposition 1.
* `Papers.arxiv_2412_16452.thmBound_upper`, `Papers.arxiv_2412_16452.thmBound_upper_of_prior`,
  `Papers.arxiv_2412_16452.thmBound_sharpness`: Theorem 1 (parts (a) and (b)).

## Source correspondence

* `main.tex:902-926`: `thmBound_upper`,
  `thmBound_upper_of_prior`, `thmBound_sharpness`.
* `main.tex:1104-1121`:
  `propPriorElicit_partOne`, `propPriorElicit_partTwo`.
* `main.tex:2041-2096`: `priorNullBound_mono`, `idealOptIn_of_optsIn`.
* `main.tex:2145-2154`, `2253-2329`: `fdrCurve_priorNullBound`,
  `logBoundPhi`, `hasDerivAt_logBoundPhi_fst`, `hasDerivAt_logBoundPhi_snd`, `knownBetaBound_mono`.

## Formalization Notes

Proposition 1 and Theorem 1 require
`HasUncorrelatedRegimeGain` for composite parameter spaces (`main.tex:1970-1980`), Proposition 1(II)
requires `τ * Δ₀ < κ * Δ₁`, and Theorem 1(b) requires `Δ^deny ≤ β̄₁(τ) * Δ₁`; see
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2412_16452

universe u v

/-! ### Algebraic prior-null and known-`β` bound monotonicity -/

/-- Bivariate prior-null upper bound function
`Ψ_prior(β₀, β₁, Δ₀, Δ₁, Δ^deny) = (β₁ Δ₁ - Δ^deny) / (β₁ Δ₁ - β₀ Δ₀)`. -/
def priorNullBound (β₀ β₁ Δ₀ Δ₁ Δdeny : ℝ) : ℝ :=
  (β₁ * Δ₁ - Δdeny) / (β₁ * Δ₁ - β₀ * Δ₀)

theorem priorNullBound_def (β₀ β₁ Δ₀ Δ₁ Δdeny : ℝ) :
    priorNullBound β₀ β₁ Δ₀ Δ₁ Δdeny = (β₁ * Δ₁ - Δdeny) / (β₁ * Δ₁ - β₀ * Δ₀) := by rfl

/-- Whenever `0 ≤ β₀ < β₁`, `Δ₀ ≤ Δ₁`, and `0 < Δ₁`, the difference `β₁ * Δ₁ - β₀ * Δ₀` is
strictly positive. -/
theorem altGain_mul_sub_nullGain_pos {β₀ β₁ Δ₀ Δ₁ : ℝ} (hβ₀ : 0 ≤ β₀) (hβlt : β₀ < β₁)
    (hΔle : Δ₀ ≤ Δ₁) (hΔ₁_pos : 0 < Δ₁) :
    0 < β₁ * Δ₁ - β₀ * Δ₀ := by
  have h1 : β₀ * Δ₀ ≤ β₀ * Δ₁ := mul_le_mul_of_nonneg_left hΔle hβ₀
  have h2 : β₀ * Δ₁ < β₁ * Δ₁ := mul_lt_mul_of_pos_right hβlt hΔ₁_pos
  linarith

/-- Whenever `0 < β₁ * Δ₁ - β₀ * Δ₀`, `β₀ * Δ₀ ≤ Δdeny`, and `Δdeny ≤ β₁ * Δ₁`,
`priorNullBound β₀ β₁ Δ₀ Δ₁ Δdeny ∈ [0, 1]`. -/
theorem priorNullBound_mem_Icc {β₀ β₁ Δ₀ Δ₁ Δdeny : ℝ}
    (hsub_pos : 0 < β₁ * Δ₁ - β₀ * Δ₀) (hideal : Δdeny ≤ β₁ * Δ₁)
    (hnondeg : β₀ * Δ₀ ≤ Δdeny) :
    priorNullBound β₀ β₁ Δ₀ Δ₁ Δdeny ∈ Icc 0 1 := by
  rw [priorNullBound_def]
  refine ⟨div_nonneg (sub_nonneg.mpr hideal) (le_of_lt hsub_pos), ?_⟩
  rw [div_le_one hsub_pos]
  linarith

/-- If `β₀ Δ₀ < Δ^deny` and `0 < β₁ Δ₁ - β₀ Δ₀`, then `priorNullBound < 1`. -/
theorem priorNullBound_lt_one {β₀ β₁ Δ₀ Δ₁ Δdeny : ℝ}
    (hsub_pos : 0 < β₁ * Δ₁ - β₀ * Δ₀) (hstrict : β₀ * Δ₀ < Δdeny) :
    priorNullBound β₀ β₁ Δ₀ Δ₁ Δdeny < 1 := by
  rw [priorNullBound_def, div_lt_one hsub_pos]
  linarith

/-- Monotonicity of `priorNullBound` in `(β₀, β₁, Δ₀, Δ₁)` when arguments are non-negative,
`0 < β₁ * Δ₁ - β₀ * Δ₀`, `0 < β₁' * Δ₁' - β₀' * Δ₀'`, `Δdeny ≤ β₁ * Δ₁`, and
`β₀' * Δ₀' ≤ Δdeny`. -/
theorem priorNullBound_mono {β₀ β₀' β₁ β₁' Δ₀ Δ₀' Δ₁ Δ₁' Δdeny : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβ₀' : β₀ ≤ β₀') (hβ₁ : β₁ ≤ β₁')
    (hΔ₀ : 0 ≤ Δ₀) (hΔ₀' : Δ₀ ≤ Δ₀') (hΔ₁ : 0 ≤ Δ₁) (hΔ₁' : Δ₁ ≤ Δ₁')
    (hsub_pos : 0 < β₁ * Δ₁ - β₀ * Δ₀) (hsub_pos' : 0 < β₁' * Δ₁' - β₀' * Δ₀')
    (hideal : Δdeny ≤ β₁ * Δ₁) (hnondeg : β₀' * Δ₀' ≤ Δdeny) :
    priorNullBound β₀ β₁ Δ₀ Δ₁ Δdeny ≤ priorNullBound β₀' β₁' Δ₀' Δ₁' Δdeny := by
  rw [priorNullBound_def, priorNullBound_def, div_le_div_iff₀ hsub_pos hsub_pos']
  have hβ₀_prod : β₀ * Δ₀ ≤ β₀' * Δ₀' :=
    mul_le_mul hβ₀' hΔ₀' hΔ₀ (le_trans hβ₀ hβ₀')
  have hβ₁_prod : β₁ * Δ₁ ≤ β₁' * Δ₁' := by
    have hβ₁_nn : 0 ≤ β₁ := by
      have : 0 ≤ β₀ * Δ₀ := mul_nonneg hβ₀ hΔ₀
      nlinarith
    exact mul_le_mul hβ₁ hΔ₁' hΔ₁ (le_trans hβ₁_nn hβ₁)
  have h1 : 0 ≤ (β₁' * Δ₁' - β₁ * Δ₁) * (Δdeny - β₀ * Δ₀) :=
    mul_nonneg (sub_nonneg.mpr hβ₁_prod) (sub_nonneg.mpr (le_trans hβ₀_prod hnondeg))
  have h2 : 0 ≤ (β₀' * Δ₀' - β₀ * Δ₀) * (β₁ * Δ₁ - Δdeny) :=
    mul_nonneg (sub_nonneg.mpr hβ₀_prod) (sub_nonneg.mpr hideal)
  linarith

/-- Whenever `β₁ * Δ₁ - β₀ * Δ₀ ≠ 0`, substituting `priorNullBound β₀ β₁ Δ₀ Δ₁ Δdeny` into
`fdrCurve β₀ β₁` yields `knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny`. -/
theorem fdrCurve_priorNullBound {β₀ β₁ Δ₀ Δ₁ Δdeny : ℝ}
    (hsub_pos : β₁ * Δ₁ - β₀ * Δ₀ ≠ 0) :
    fdrCurve β₀ β₁ (priorNullBound β₀ β₁ Δ₀ Δ₁ Δdeny) =
      knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny := by
  rw [fdrCurve_def, priorNullBound_def, knownBetaBound_def]
  have hnum :
      (β₁ * Δ₁ - Δdeny) / (β₁ * Δ₁ - β₀ * Δ₀) * β₀ =
        β₀ * (β₁ * Δ₁ - Δdeny) / (β₁ * Δ₁ - β₀ * Δ₀) := by ring
  have hden :
      (β₁ * Δ₁ - Δdeny) / (β₁ * Δ₁ - β₀ * Δ₀) * (β₀ - β₁) + β₁ =
        ((β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀)) / (β₁ * Δ₁ - β₀ * Δ₀) := by
    field_simp [hsub_pos]
    ring
  rw [hnum, hden, div_div_div_cancel_right₀ hsub_pos, mul_div_assoc']

/-- Positive denominator of `knownBetaBound` whenever `0 ≤ β₀ < β₁`, `0 < Δdeny`, and
`Δ₀ ≤ Δ₁`. -/
theorem knownBetaBound_denom_pos {β₀ β₁ Δ₀ Δ₁ Δdeny : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβlt : β₀ < β₁) (hΔle : Δ₀ ≤ Δ₁) (hΔdeny : 0 < Δdeny) :
    0 < (β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀) := by
  have h1 : 0 < (β₁ - β₀) * Δdeny := mul_pos (sub_pos.mpr hβlt) hΔdeny
  have h2 : 0 ≤ β₀ * β₁ * (Δ₁ - Δ₀) :=
    mul_nonneg (mul_nonneg hβ₀ (le_of_lt (lt_of_le_of_lt hβ₀ hβlt))) (sub_nonneg.mpr hΔle)
  linarith

/-- Positive denominator of `knownBetaBound` without requiring `β₀ < β₁`, under `0 ≤ β₀`, `0 < β₁`,
`β₀ * Δ₀ < Δdeny`, and `Δdeny ≤ β₁ * Δ₁`. -/
theorem knownBetaBound_denom_pos_of_nondeg {β₀ β₁ Δ₀ Δ₁ Δdeny : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 < β₁) (hnondeg : β₀ * Δ₀ < Δdeny) (hideal : Δdeny ≤ β₁ * Δ₁) :
    0 < (β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀) := by
  have heq : (β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀) =
      β₁ * (Δdeny - β₀ * Δ₀) + β₀ * (β₁ * Δ₁ - Δdeny) := by ring
  rw [heq]
  have h1 : 0 < β₁ * (Δdeny - β₀ * Δ₀) := mul_pos hβ₁ (sub_pos.mpr hnondeg)
  have h2 : 0 ≤ β₀ * (β₁ * Δ₁ - Δdeny) := mul_nonneg hβ₀ (sub_nonneg.mpr hideal)
  linarith

/-- Whenever `0 ≤ β₀ < β₁`, `Δ₀ ≤ Δ₁`, `0 < Δdeny`, and `Δdeny ≤ β₁ * Δ₁`,
`knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny` is non-negative. -/
theorem knownBetaBound_nonneg {β₀ β₁ Δ₀ Δ₁ Δdeny : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβlt : β₀ < β₁) (hΔle : Δ₀ ≤ Δ₁) (hΔdeny : 0 < Δdeny)
    (hideal : Δdeny ≤ β₁ * Δ₁) :
    0 ≤ knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny := by
  rw [knownBetaBound_def]
  exact mul_nonneg hβ₀
    (div_nonneg (sub_nonneg.mpr hideal) (le_of_lt (knownBetaBound_denom_pos hβ₀ hβlt hΔle hΔdeny)))

/-- Log-domain function `log β₀ + log(β₁ Δ₁ - Δ^deny) - log((β₁ - β₀) Δ^deny + β₀ β₁ (Δ₁ - Δ₀))`
used to analyze monotonicity of `knownBetaBound`. -/
def logBoundPhi (Δdeny β₀ β₁ Δ₀ Δ₁ : ℝ) : ℝ :=
  Real.log β₀ + Real.log (β₁ * Δ₁ - Δdeny) -
    Real.log ((β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀))

theorem logBoundPhi_def (Δdeny β₀ β₁ Δ₀ Δ₁ : ℝ) :
    logBoundPhi Δdeny β₀ β₁ Δ₀ Δ₁ =
      Real.log β₀ + Real.log (β₁ * Δ₁ - Δdeny) -
        Real.log ((β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀)) := by rfl

/-- On the strictly positive locus `0 < β₀`, `Δdeny < β₁ * Δ₁`, and
`0 < (β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀)`, `exp (logBoundPhi Δdeny β₀ β₁ Δ₀ Δ₁)` equals
`knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny`. -/
theorem exp_logBoundPhi {Δdeny β₀ β₁ Δ₀ Δ₁ : ℝ} (hβ₀ : 0 < β₀) (hideal : Δdeny < β₁ * Δ₁)
    (hden : 0 < (β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀)) :
    Real.exp (logBoundPhi Δdeny β₀ β₁ Δ₀ Δ₁) = knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny := by
  rw [logBoundPhi_def, Real.exp_sub, Real.exp_add, Real.exp_log hβ₀,
    Real.exp_log (sub_pos.mpr hideal), Real.exp_log hden, knownBetaBound_def, mul_div_assoc']

/-- Exact partial derivative of `logBoundPhi` with respect to `β₀` when `β₀ ≠ 0` and
`(β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀) ≠ 0`. -/
theorem hasDerivAt_logBoundPhi_fst {Δdeny β₀ β₁ Δ₀ Δ₁ : ℝ} (hβ₀ : β₀ ≠ 0)
    (hden : (β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀) ≠ 0) :
    HasDerivAt (fun x ↦ logBoundPhi Δdeny x β₁ Δ₀ Δ₁)
      (1 / β₀ + (Δdeny - β₁ * (Δ₁ - Δ₀)) / ((β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀))) β₀ := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log x) β₀⁻¹ β₀ := Real.hasDerivAt_log hβ₀
  have hd2 : HasDerivAt (fun _ : ℝ ↦ Real.log (β₁ * Δ₁ - Δdeny)) 0 β₀ := hasDerivAt_const β₀ _
  have hd3_in : HasDerivAt (fun x : ℝ ↦ (β₁ - x) * Δdeny + x * β₁ * (Δ₁ - Δ₀))
      (β₁ * (Δ₁ - Δ₀) - Δdeny) β₀ := by
    have ha : HasDerivAt (fun x : ℝ ↦ (β₁ - x) * Δdeny) ((-1) * Δdeny) β₀ := by
      have ha' : HasDerivAt (fun x : ℝ ↦ (β₁ - x) * Δdeny) ((0 - 1) * Δdeny) β₀ :=
        ((hasDerivAt_const β₀ β₁).sub (hasDerivAt_id β₀)).mul_const Δdeny
      exact ha'.congr_deriv (by ring)
    have hb : HasDerivAt (fun x : ℝ ↦ x * (β₁ * (Δ₁ - Δ₀))) (1 * (β₁ * (Δ₁ - Δ₀))) β₀ :=
      (hasDerivAt_id β₀).mul_const _
    refine (ha.add hb).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
        |>.congr_deriv ?_
    · dsimp; ring
    · ring
  have hd3 : HasDerivAt (fun x : ℝ ↦ Real.log ((β₁ - x) * Δdeny + x * β₁ * (Δ₁ - Δ₀)))
      ((β₁ * (Δ₁ - Δ₀) - Δdeny) / ((β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀))) β₀ := by
    simpa [div_eq_mul_inv] using hd3_in.log hden
  refine ((hd1.add hd2).sub hd3).congr_deriv ?_
  ring

theorem hasDerivAt_logBoundPhi_snd {Δdeny β₀ β₁ Δ₀ Δ₁ : ℝ}
    (hideal : β₁ * Δ₁ - Δdeny ≠ 0)
    (hden : (β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀) ≠ 0) :
    HasDerivAt (fun y ↦ logBoundPhi Δdeny β₀ y Δ₀ Δ₁)
      (Δdeny * (Δdeny - β₀ * Δ₀) /
        ((β₁ * Δ₁ - Δdeny) * ((β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀)))) β₁ := by
  have hd1 : HasDerivAt (fun _ : ℝ ↦ Real.log β₀) 0 β₁ := hasDerivAt_const β₁ _
  have hd2_in : HasDerivAt (fun y : ℝ ↦ y * Δ₁ - Δdeny) Δ₁ β₁ := by
    simpa using ((hasDerivAt_id β₁).mul_const Δ₁).sub_const Δdeny
  have hd2 : HasDerivAt (fun y : ℝ ↦ Real.log (y * Δ₁ - Δdeny))
      (Δ₁ / (β₁ * Δ₁ - Δdeny)) β₁ := by
    have hlog := hd2_in.log hideal
    simpa [div_eq_mul_inv] using hlog
  have hd3_in : HasDerivAt (fun y : ℝ ↦ (y - β₀) * Δdeny + β₀ * y * (Δ₁ - Δ₀))
      (Δdeny + β₀ * (Δ₁ - Δ₀)) β₁ := by
    have ha : HasDerivAt (fun y : ℝ ↦ (y - β₀) * Δdeny) (1 * Δdeny) β₁ :=
      ((hasDerivAt_id β₁).sub_const β₀).mul_const Δdeny
    have hb : HasDerivAt (fun y : ℝ ↦ y * (β₀ * (Δ₁ - Δ₀))) (1 * (β₀ * (Δ₁ - Δ₀))) β₁ :=
      (hasDerivAt_id β₁).mul_const _
    refine (ha.add hb).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
        |>.congr_deriv ?_
    · dsimp; ring
    · ring
  have hd3 : HasDerivAt (fun y : ℝ ↦ Real.log ((y - β₀) * Δdeny + β₀ * y * (Δ₁ - Δ₀)))
      ((Δdeny + β₀ * (Δ₁ - Δ₀)) / ((β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀))) β₁ := by
    have hlog := hd3_in.log hden
    simpa [div_eq_mul_inv] using hlog
  refine ((hd1.add hd2).sub hd3).congr_deriv ?_
  rw [zero_add, div_sub_div _ _ hideal hden]
  congr 1
  ring

private theorem knownBetaBound_mono_beta0_of_den {β₀ β₀' β₁ Δ₀ Δ₁ Δdeny : ℝ}
    (hβ₀' : β₀ ≤ β₀') (hβ₁ : 0 < β₁) (hΔdeny : 0 < Δdeny)
    (hideal : Δdeny ≤ β₁ * Δ₁) (hden : 0 < (β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀))
    (hden' : 0 < (β₁ - β₀') * Δdeny + β₀' * β₁ * (Δ₁ - Δ₀)) :
    knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny ≤ knownBetaBound β₀' β₁ Δ₀ Δ₁ Δdeny := by
  rw [knownBetaBound_def, knownBetaBound_def, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ hden hden']
  have hdiff :
      β₀' * (β₁ * Δ₁ - Δdeny) * ((β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀)) -
        β₀ * (β₁ * Δ₁ - Δdeny) * ((β₁ - β₀') * Δdeny + β₀' * β₁ * (Δ₁ - Δ₀)) =
      (β₀' - β₀) * (β₁ * Δ₁ - Δdeny) * β₁ * Δdeny := by ring
  have hnn : 0 ≤ (β₀' - β₀) * (β₁ * Δ₁ - Δdeny) * β₁ * Δdeny :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ₀') (sub_nonneg.mpr hideal))
      (le_of_lt hβ₁)) (le_of_lt hΔdeny)
  linarith

private theorem knownBetaBound_mono_beta1_of_den {β₀ β₁ β₁' Δ₀ Δ₁ Δdeny : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβ₁ : β₁ ≤ β₁') (hΔdeny : 0 < Δdeny) (hnondeg : β₀ * Δ₀ ≤ Δdeny)
    (hden : 0 < (β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀))
    (hden' : 0 < (β₁' - β₀) * Δdeny + β₀ * β₁' * (Δ₁ - Δ₀)) :
    knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny ≤ knownBetaBound β₀ β₁' Δ₀ Δ₁ Δdeny := by
  rw [knownBetaBound_def, knownBetaBound_def, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ hden hden']
  have hdiff :
      β₀ * (β₁' * Δ₁ - Δdeny) * ((β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀)) -
        β₀ * (β₁ * Δ₁ - Δdeny) * ((β₁' - β₀) * Δdeny + β₀ * β₁' * (Δ₁ - Δ₀)) =
      β₀ * (β₁' - β₁) * Δdeny * (Δdeny - β₀ * Δ₀) := by ring
  have hnn : 0 ≤ β₀ * (β₁' - β₁) * Δdeny * (Δdeny - β₀ * Δ₀) :=
    mul_nonneg (mul_nonneg (mul_nonneg hβ₀ (sub_nonneg.mpr hβ₁)) (le_of_lt hΔdeny))
      (sub_nonneg.mpr hnondeg)
  linarith

private theorem knownBetaBound_mono_delta0 {β₀ β₁ Δ₀ Δ₀' Δ₁ Δdeny : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβlt : β₀ < β₁) (hΔ₀' : Δ₀ ≤ Δ₀') (hΔle : Δ₀ ≤ Δ₁) (hΔle' : Δ₀' ≤ Δ₁)
    (hΔdeny : 0 < Δdeny) (hideal : Δdeny ≤ β₁ * Δ₁) :
    knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny ≤ knownBetaBound β₀ β₁ Δ₀' Δ₁ Δdeny := by
  have hden := knownBetaBound_denom_pos hβ₀ hβlt hΔle hΔdeny
  have hden' := knownBetaBound_denom_pos hβ₀ hβlt hΔle' hΔdeny
  rw [knownBetaBound_def, knownBetaBound_def, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ hden hden']
  have hβ₁_pos : 0 < β₁ := lt_of_le_of_lt hβ₀ hβlt
  have hdiff :
      β₀ * (β₁ * Δ₁ - Δdeny) * ((β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀)) -
        β₀ * (β₁ * Δ₁ - Δdeny) * ((β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀')) =
      β₀ ^ 2 * β₁ * (β₁ * Δ₁ - Δdeny) * (Δ₀' - Δ₀) := by ring
  have hnn : 0 ≤ β₀ ^ 2 * β₁ * (β₁ * Δ₁ - Δdeny) * (Δ₀' - Δ₀) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg β₀) (le_of_lt hβ₁_pos))
      (sub_nonneg.mpr hideal)) (sub_nonneg.mpr hΔ₀')
  linarith

private theorem knownBetaBound_mono_delta1 {β₀ β₁ Δ₀ Δ₁ Δ₁' Δdeny : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβlt : β₀ < β₁) (hΔle : Δ₀ ≤ Δ₁) (hΔ₁' : Δ₁ ≤ Δ₁')
    (hΔdeny : 0 < Δdeny) (hnondeg : β₀ * Δ₀ ≤ Δdeny) :
    knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny ≤ knownBetaBound β₀ β₁ Δ₀ Δ₁' Δdeny := by
  have hΔle' : Δ₀ ≤ Δ₁' := le_trans hΔle hΔ₁'
  have hden := knownBetaBound_denom_pos hβ₀ hβlt hΔle hΔdeny
  have hden' := knownBetaBound_denom_pos hβ₀ hβlt hΔle' hΔdeny
  rw [knownBetaBound_def, knownBetaBound_def, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ hden hden']
  have hdiff :
      β₀ * (β₁ * Δ₁' - Δdeny) * ((β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀)) -
        β₀ * (β₁ * Δ₁ - Δdeny) * ((β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁' - Δ₀)) =
      β₀ * β₁ ^ 2 * (Δ₁' - Δ₁) * (Δdeny - β₀ * Δ₀) := by ring
  have hnn : 0 ≤ β₀ * β₁ ^ 2 * (Δ₁' - Δ₁) * (Δdeny - β₀ * Δ₀) :=
    mul_nonneg (mul_nonneg (mul_nonneg hβ₀ (sq_nonneg β₁)) (sub_nonneg.mpr hΔ₁'))
      (sub_nonneg.mpr hnondeg)
  linarith

/-- Monotonicity of `knownBetaBound` in `(β₀, β₁)` with fixed `(Δ₀, Δ₁)`, without requiring
`β₀ < β₁`, provided denominators are strictly positive. -/
theorem knownBetaBound_mono_beta_of_den {β₀ β₀' β₁ β₁' Δ₀ Δ₁ Δdeny : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβ₀' : β₀ ≤ β₀') (hβ₁_pos : 0 < β₁) (hβ₁ : β₁ ≤ β₁')
    (hΔdeny : 0 < Δdeny) (hideal : Δdeny ≤ β₁ * Δ₁) (hnondeg : β₀ * Δ₀ ≤ Δdeny)
    (hden : 0 < (β₁ - β₀) * Δdeny + β₀ * β₁ * (Δ₁ - Δ₀))
    (hden_mid : 0 < (β₁' - β₀) * Δdeny + β₀ * β₁' * (Δ₁ - Δ₀))
    (hden' : 0 < (β₁' - β₀') * Δdeny + β₀' * β₁' * (Δ₁ - Δ₀)) :
    knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny ≤ knownBetaBound β₀' β₁' Δ₀ Δ₁ Δdeny := by
  have hβ₁'_pos : 0 < β₁' := lt_of_lt_of_le hβ₁_pos hβ₁
  have hΔ₁_nn : 0 ≤ Δ₁ := by
    have : 0 < β₁ * Δ₁ := lt_of_lt_of_le hΔdeny hideal
    exact le_of_lt (pos_of_mul_pos_right this (le_of_lt hβ₁_pos))
  have hideal' : Δdeny ≤ β₁' * Δ₁ := le_trans hideal (mul_le_mul_of_nonneg_right hβ₁ hΔ₁_nn)
  calc
    knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny ≤ knownBetaBound β₀ β₁' Δ₀ Δ₁ Δdeny :=
      knownBetaBound_mono_beta1_of_den hβ₀ hβ₁ hΔdeny hnondeg hden hden_mid
    _ ≤ knownBetaBound β₀' β₁' Δ₀ Δ₁ Δdeny :=
      knownBetaBound_mono_beta0_of_den hβ₀' hβ₁'_pos hΔdeny hideal' hden_mid hden'

/-- Joint monotonicity of `knownBetaBound` in `(β₀, β₁, Δ₀, Δ₁)` whenever `0 ≤ β₀ ≤ β₀'`,
`β₁ ≤ β₁'`, `β₀ < β₁`, `β₀' < β₁'`, `0 ≤ Δ₀ ≤ Δ₀' ≤ Δ₁'`, `Δ₀ ≤ Δ₁ ≤ Δ₁'`, `0 < Δdeny`,
`Δdeny ≤ β₁ * Δ₁`, and `β₀' * Δ₀' ≤ Δdeny`. -/
theorem knownBetaBound_mono {β₀ β₀' β₁ β₁' Δ₀ Δ₀' Δ₁ Δ₁' Δdeny : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβ₀' : β₀ ≤ β₀') (hβ₁ : β₁ ≤ β₁')
    (hβlt : β₀ < β₁) (hβlt' : β₀' < β₁')
    (hΔ₀ : 0 ≤ Δ₀) (hΔ₀' : Δ₀ ≤ Δ₀') (hΔ₁' : Δ₁ ≤ Δ₁') (hΔle : Δ₀ ≤ Δ₁) (hΔle' : Δ₀' ≤ Δ₁')
    (hΔdeny : 0 < Δdeny) (hideal : Δdeny ≤ β₁ * Δ₁)
    (hnondeg : β₀' * Δ₀' ≤ Δdeny) :
    knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny ≤ knownBetaBound β₀' β₁' Δ₀' Δ₁' Δdeny := by
  have hβ₁_pos : 0 < β₁ := lt_of_le_of_lt hβ₀ hβlt
  have hβlt_01' : β₀ < β₁' := lt_of_lt_of_le hβlt hβ₁
  have hΔ₀'_nn : 0 ≤ Δ₀' := le_trans hΔ₀ hΔ₀'
  have hΔ₁_nn : 0 ≤ Δ₁ := le_trans hΔ₀ hΔle
  have hnondeg_00 : β₀ * Δ₀ ≤ Δdeny := by
    calc
      β₀ * Δ₀ ≤ β₀ * Δ₀' := mul_le_mul_of_nonneg_left hΔ₀' hβ₀
      _ ≤ β₀' * Δ₀' := mul_le_mul_of_nonneg_right hβ₀' hΔ₀'_nn
      _ ≤ Δdeny := hnondeg
  have hideal' : Δdeny ≤ β₁' * Δ₁' := by
    calc
      Δdeny ≤ β₁ * Δ₁ := hideal
      _ ≤ β₁' * Δ₁' := mul_le_mul hβ₁ hΔ₁' hΔ₁_nn (le_of_lt (lt_of_lt_of_le hβ₁_pos hβ₁))
  have hle_01' : Δ₀ ≤ Δ₁' := le_trans hΔle hΔ₁'
  calc
    knownBetaBound β₀ β₁ Δ₀ Δ₁ Δdeny ≤ knownBetaBound β₀ β₁' Δ₀ Δ₁ Δdeny :=
      knownBetaBound_mono_beta1_of_den hβ₀ hβ₁ hΔdeny hnondeg_00
        (knownBetaBound_denom_pos hβ₀ hβlt hΔle hΔdeny)
        (knownBetaBound_denom_pos hβ₀ hβlt_01' hΔle hΔdeny)
    _ ≤ knownBetaBound β₀ β₁' Δ₀ Δ₁' Δdeny :=
      knownBetaBound_mono_delta1 hβ₀ hβlt_01' hΔle hΔ₁' hΔdeny hnondeg_00
    _ ≤ knownBetaBound β₀ β₁' Δ₀' Δ₁' Δdeny :=
      knownBetaBound_mono_delta0 hβ₀ hβlt_01' hΔ₀' hle_01' hΔle' hΔdeny hideal'
    _ ≤ knownBetaBound β₀' β₁' Δ₀' Δ₁' Δdeny :=
      knownBetaBound_mono_beta0_of_den hβ₀' (lt_of_lt_of_le hβ₁_pos hβ₁) hΔdeny hideal'
        (knownBetaBound_denom_pos hβ₀ hβlt_01' hΔle' hΔdeny)
        (knownBetaBound_denom_pos (le_trans hβ₀ hβ₀') hβlt' hΔle' hΔdeny)

/-! ### Proposition 1: Prior Elicitation -/

private lemma compositeGains_ordered {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v}
    [MeasurableSpace Ω] {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    {Q₀ Q₁ : Measure Θ} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (hQ₀ : Q₀ H.nullSet = 1) (hQ₁ : Q₁ H.altSet = 1)
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hStoch : IsStochasticallyMonotoneReward H P R) (hIndep : HasCondIndepEvidenceReward P X R)
    {U : ℝ → ℝ} {W₀ C : ℝ} (hU : MonotoneOn U (Ici (W₀ - C)))
    (τ : ℝ) (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ))
    (hint₀ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₀ ⊗ₘ P))
    (hint₁ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₁ ⊗ₘ P))
    (hpow : compositeApprovalProb P Q₀ X τ < compositeApprovalProb P Q₁ X τ)
    (hΔ₁_pos : 0 < compositeUtilityGain P Q₁ U W₀ C R) :
    0 ≤ compositeUtilityGain P Q₀ U W₀ C R ∧
      compositeUtilityGain P Q₀ U W₀ C R ≤ compositeUtilityGain P Q₁ U W₀ C R ∧
      0 < compositeApprovalProb P Q₁ X τ * compositeUtilityGain P Q₁ U W₀ C R -
        compositeApprovalProb P Q₀ X τ * compositeUtilityGain P Q₀ U W₀ C R := by
  obtain ⟨_, hint_gain₀, _, _⟩ := expectedOptInUtility_cond Q₀ hX hR hIndep hU τ hR_nn hint₀
  obtain ⟨_, hint_gain₁, _, _⟩ := expectedOptInUtility_cond Q₁ hX hR hIndep hU τ hR_nn hint₁
  have hΔ₀_nn : 0 ≤ compositeUtilityGain P Q₀ U W₀ C R := by
    rw [compositeUtilityGain_def]
    exact integral_nonneg fun θ ↦ pointwiseUtilityGain_nonneg P hU θ (hR_nn θ) (hint θ)
  have hΔle : compositeUtilityGain P Q₀ U W₀ C R ≤ compositeUtilityGain P Q₁ U W₀ C R :=
    hStoch.compositeUtilityGain_le hR hU hR_nn hint hQ₀ hQ₁ hint_gain₀ hint_gain₁
  have hβ₀_nn : 0 ≤ compositeApprovalProb P Q₀ X τ := compositeApprovalProb_nonneg P Q₀ X τ
  exact ⟨hΔ₀_nn, hΔle, altGain_mul_sub_nullGain_pos hβ₀_nn hpow hΔle hΔ₁_pos⟩

/-- Given measurable `X`, `R`, `HasCondIndepEvidenceReward P X R`, `MonotoneOn U (Ici (W₀ - C))`,
`0 ≤ R` a.e., `Q_j ⊗ₘ P`-integrability of `U (W₀ + R - C)`, `HasUncorrelatedRegimeGain` on `Q₀`
and `Q₁`, `q₀ ∈ [0, 1]`, `OptsIn P (mixturePrior q₀ Q₀ Q₁) ...`, and
`β̄₀(τ) * Δ₀ ≤ β̄₁(τ) * Δ₁`, proves ideal-agent participation `denyUtilityLoss U W₀ C ≤
compositeApprovalProb P Q₁ X τ * compositeUtilityGain P Q₁ U W₀ C R`. -/
theorem idealOptIn_of_optsIn {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    {P : Kernel Θ Ω} [IsMarkovKernel P] (Q₀ Q₁ : Measure Θ)
    [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hIndep : HasCondIndepEvidenceReward P X R) {U : ℝ → ℝ} {W₀ C : ℝ}
    (hU : MonotoneOn U (Ici (W₀ - C))) (τ : ℝ) (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint₀ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₀ ⊗ₘ P))
    (hint₁ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₁ ⊗ₘ P))
    (hcov₀ : HasUncorrelatedRegimeGain P Q₀ U W₀ C X R τ)
    (hcov₁ : HasUncorrelatedRegimeGain P Q₁ U W₀ C X R τ)
    {q₀ : ℝ} (hq₀ : q₀ ∈ Icc 0 1) (hopt : OptsIn P (mixturePrior q₀ Q₀ Q₁) U W₀ C X R τ)
    (hslope : compositeApprovalProb P Q₀ X τ * compositeUtilityGain P Q₀ U W₀ C R ≤
      compositeApprovalProb P Q₁ X τ * compositeUtilityGain P Q₁ U W₀ C R) :
    denyUtilityLoss U W₀ C ≤
      compositeApprovalProb P Q₁ X τ * compositeUtilityGain P Q₁ U W₀ C R := by
  have hexp := expectedOptInUtility_mixturePrior_of_uncorrelated hq₀ Q₀ Q₁ hX hR hIndep hU τ
    hR_nn hint₀ hint₁ hcov₀ hcov₁
  have hpart := optsIn_iff.mp hopt
  rw [hexp, optInLinearFun_def] at hpart
  have hnonpos : q₀ * (compositeApprovalProb P Q₀ X τ * compositeUtilityGain P Q₀ U W₀ C R -
      compositeApprovalProb P Q₁ X τ * compositeUtilityGain P Q₁ U W₀ C R) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hq₀.1 (sub_nonpos.mpr hslope)
  rw [denyUtilityLoss_def]
  linarith

/-- Sharp prior-null elicitation bound: for `Q₀(Θ₀) = 1`, `Q₁(Θ₁) = 1`, measurable `X` and `R`,
`IsStochasticallyMonotoneReward H P R`, `HasCondIndepEvidenceReward P X R`,
`MonotoneOn U (Ici (W₀ - C))`, `0 ≤ R` a.e., pointwise and product integrability,
`HasUncorrelatedRegimeGain` on `Q₀` and `Q₁`, `β̄₀(τ) < β̄₁(τ)`, `0 < Δ₁`, and `q₀ ∈ [0, 1]`
satisfying `OptsIn`, proves `q₀ ≤ priorNullBound β̄₀(τ) β̄₁(τ) Δ₀ Δ₁ Δ^deny`. -/
theorem propPriorElicit_partOne {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    {Q₀ Q₁ : Measure Θ} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (hQ₀ : Q₀ H.nullSet = 1) (hQ₁ : Q₁ H.altSet = 1)
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hStoch : IsStochasticallyMonotoneReward H P R) (hIndep : HasCondIndepEvidenceReward P X R)
    {U : ℝ → ℝ} {W₀ C : ℝ} (hU : MonotoneOn U (Ici (W₀ - C)))
    (τ : ℝ) (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ))
    (hint₀ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₀ ⊗ₘ P))
    (hint₁ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₁ ⊗ₘ P))
    (hcov₀ : HasUncorrelatedRegimeGain P Q₀ U W₀ C X R τ)
    (hcov₁ : HasUncorrelatedRegimeGain P Q₁ U W₀ C X R τ)
    (hpow : compositeApprovalProb P Q₀ X τ < compositeApprovalProb P Q₁ X τ)
    (hΔ₁_pos : 0 < compositeUtilityGain P Q₁ U W₀ C R)
    {q₀ : ℝ} (hq₀ : q₀ ∈ Icc 0 1) (hopt : OptsIn P (mixturePrior q₀ Q₀ Q₁) U W₀ C X R τ) :
    q₀ ≤ priorNullBound (compositeApprovalProb P Q₀ X τ) (compositeApprovalProb P Q₁ X τ)
      (compositeUtilityGain P Q₀ U W₀ C R) (compositeUtilityGain P Q₁ U W₀ C R)
      (denyUtilityLoss U W₀ C) := by
  obtain ⟨_, _, hsub_pos⟩ := compositeGains_ordered hQ₀ hQ₁ hX hR hStoch hIndep hU τ hR_nn hint
    hint₀ hint₁ hpow hΔ₁_pos
  have hexp := expectedOptInUtility_mixturePrior_of_uncorrelated hq₀ Q₀ Q₁ hX hR hIndep hU τ
    hR_nn hint₀ hint₁ hcov₀ hcov₁
  have hpart := optsIn_iff.mp hopt
  rw [hexp, optInLinearFun_def] at hpart
  rw [priorNullBound_def, le_div_iff₀ hsub_pos, denyUtilityLoss_def]
  linarith

/-- Envelope prior-null elicitation bound: for `Q₀(Θ₀) = 1`, `Q₁(Θ₁) = 1`, measurable `X` and `R`,
`IsSuperUniformNull H P X`, `IsStochasticallyMonotoneReward H P R`,
`HasCondIndepEvidenceReward P X R`, `MonotoneOn U (Ici (W₀ - C))`, `τ ∈ [0, 1]`, `β̄₁(τ) ≤ κ`,
`τ * Δ₀ < κ * Δ₁`, `0 ≤ R` a.e., pointwise and product integrability,
`HasUncorrelatedRegimeGain` on `Q₀` and `Q₁`, `β̄₀(τ) < β̄₁(τ)`, `0 < Δ₁`,
`β̄₀(τ) * Δ₀ ≤ denyUtilityLoss U W₀ C`, and `q₀ ∈ [0, 1]` satisfying `OptsIn`, proves
`q₀ ≤ priorNullBound (β̄₀(τ)) (β̄₁(τ)) Δ₀ Δ₁ (denyUtilityLoss U W₀ C) ≤`
`priorNullBound τ κ Δ₀ Δ₁ (denyUtilityLoss U W₀ C)`. -/
theorem propPriorElicit_partTwo {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    {Q₀ Q₁ : Measure Θ} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (hQ₀ : Q₀ H.nullSet = 1) (hQ₁ : Q₁ H.altSet = 1)
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hSU : IsSuperUniformNull H P X)
    (hStoch : IsStochasticallyMonotoneReward H P R) (hIndep : HasCondIndepEvidenceReward P X R)
    {U : ℝ → ℝ} {W₀ C : ℝ} (hU : MonotoneOn U (Ici (W₀ - C)))
    {τ κ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hκ : compositeApprovalProb P Q₁ X τ ≤ κ)
    (hτ_lt_κ : τ * compositeUtilityGain P Q₀ U W₀ C R <
      κ * compositeUtilityGain P Q₁ U W₀ C R)
    (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ))
    (hint₀ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₀ ⊗ₘ P))
    (hint₁ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₁ ⊗ₘ P))
    (hcov₀ : HasUncorrelatedRegimeGain P Q₀ U W₀ C X R τ)
    (hcov₁ : HasUncorrelatedRegimeGain P Q₁ U W₀ C X R τ)
    (hpow : compositeApprovalProb P Q₀ X τ < compositeApprovalProb P Q₁ X τ)
    (hΔ₁_pos : 0 < compositeUtilityGain P Q₁ U W₀ C R)
    (hnondeg : compositeApprovalProb P Q₀ X τ * compositeUtilityGain P Q₀ U W₀ C R ≤
      denyUtilityLoss U W₀ C)
    {q₀ : ℝ} (hq₀ : q₀ ∈ Icc 0 1) (hopt : OptsIn P (mixturePrior q₀ Q₀ Q₁) U W₀ C X R τ) :
    q₀ ≤ priorNullBound (compositeApprovalProb P Q₀ X τ) (compositeApprovalProb P Q₁ X τ)
        (compositeUtilityGain P Q₀ U W₀ C R) (compositeUtilityGain P Q₁ U W₀ C R)
        (denyUtilityLoss U W₀ C) ∧
      priorNullBound (compositeApprovalProb P Q₀ X τ) (compositeApprovalProb P Q₁ X τ)
        (compositeUtilityGain P Q₀ U W₀ C R) (compositeUtilityGain P Q₁ U W₀ C R)
        (denyUtilityLoss U W₀ C) ≤
      priorNullBound τ κ
        (compositeUtilityGain P Q₀ U W₀ C R) (compositeUtilityGain P Q₁ U W₀ C R)
        (denyUtilityLoss U W₀ C) := by
  obtain ⟨hΔ₀_nn, _, hsub_pos⟩ := compositeGains_ordered hQ₀ hQ₁ hX hR hStoch hIndep hU τ hR_nn
    hint hint₀ hint₁ hpow hΔ₁_pos
  have hβ₀_nn : 0 ≤ compositeApprovalProb P Q₀ X τ := compositeApprovalProb_nonneg P Q₀ X τ
  have hideal : denyUtilityLoss U W₀ C ≤
      compositeApprovalProb P Q₁ X τ * compositeUtilityGain P Q₁ U W₀ C R :=
    idealOptIn_of_optsIn Q₀ Q₁ hX hR hIndep hU τ hR_nn hint₀ hint₁ hcov₀ hcov₁ hq₀ hopt
      (by linarith)
  have hβ₀_le_τ : compositeApprovalProb P Q₀ X τ ≤ τ :=
    hSU.compositeApprovalProb_le hX Q₀ hQ₀ hτ
  have h1 := propPriorElicit_partOne hQ₀ hQ₁ hX hR hStoch hIndep hU τ hR_nn hint hint₀ hint₁
    hcov₀ hcov₁ hpow hΔ₁_pos hq₀ hopt
  refine ⟨h1, ?_⟩
  by_cases hτ_nondeg : τ * compositeUtilityGain P Q₀ U W₀ C R ≤ denyUtilityLoss U W₀ C
  · exact priorNullBound_mono hβ₀_nn hβ₀_le_τ hκ hΔ₀_nn le_rfl (le_of_lt hΔ₁_pos) le_rfl hsub_pos
      (sub_pos.mpr hτ_lt_κ) hideal hτ_nondeg
  · have hI_le_one :
        priorNullBound (compositeApprovalProb P Q₀ X τ) (compositeApprovalProb P Q₁ X τ)
          (compositeUtilityGain P Q₀ U W₀ C R) (compositeUtilityGain P Q₁ U W₀ C R)
          (denyUtilityLoss U W₀ C) ≤ 1 :=
      (priorNullBound_mem_Icc hsub_pos hideal hnondeg).2
    have hII_ge_one :
        (1 : ℝ) ≤ priorNullBound τ κ (compositeUtilityGain P Q₀ U W₀ C R)
          (compositeUtilityGain P Q₁ U W₀ C R) (denyUtilityLoss U W₀ C) := by
      rw [priorNullBound_def, one_le_div (sub_pos.mpr hτ_lt_κ)]
      linarith [not_le.mp hτ_nondeg]
    exact le_trans hI_le_one hII_ge_one

/-! ### Theorem 1: Sharp Control on Posterior Null -/

/-- Sharp Bayes FDR upper bound for a mixture prior `Q = q₀ Q₀ + (1 - q₀) Q₁`: given
`Q₀(Θ₀) = 1`, `Q₁(Θ₁) = 1`, measurable `X` and `R`, `IsStochasticallyMonotoneReward H P R`,
`HasCondIndepEvidenceReward P X R`, `MonotoneOn U (Ici (W₀ - C))`, `0 ≤ R` a.e., pointwise and
product integrability, `HasUncorrelatedRegimeGain` on `Q₀` and `Q₁`, `β̄₀(τ) < β̄₁(τ)`,
`0 < Δ₁`, `β̄₀(τ) * Δ₀ ≤ Δ^deny`, `q₀ ∈ [0, 1]`, and `OptsIn`, proves
`bayesFDR H P Q X τ ≤ knownBetaBound (β̄₀(τ)) (β̄₁(τ)) Δ₀ Δ₁ Δ^deny`. -/
theorem thmBound_upper {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    {Q₀ Q₁ : Measure Θ} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (hQ₀ : Q₀ H.nullSet = 1) (hQ₁ : Q₁ H.altSet = 1)
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hStoch : IsStochasticallyMonotoneReward H P R) (hIndep : HasCondIndepEvidenceReward P X R)
    {U : ℝ → ℝ} {W₀ C : ℝ} (hU : MonotoneOn U (Ici (W₀ - C)))
    (τ : ℝ) (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ))
    (hint₀ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₀ ⊗ₘ P))
    (hint₁ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₁ ⊗ₘ P))
    (hcov₀ : HasUncorrelatedRegimeGain P Q₀ U W₀ C X R τ)
    (hcov₁ : HasUncorrelatedRegimeGain P Q₁ U W₀ C X R τ)
    (hpow : compositeApprovalProb P Q₀ X τ < compositeApprovalProb P Q₁ X τ)
    (hΔ₁_pos : 0 < compositeUtilityGain P Q₁ U W₀ C R)
    (hnondeg : compositeApprovalProb P Q₀ X τ * compositeUtilityGain P Q₀ U W₀ C R ≤
      denyUtilityLoss U W₀ C)
    {q₀ : ℝ} (hq₀ : q₀ ∈ Icc 0 1) (hopt : OptsIn P (mixturePrior q₀ Q₀ Q₁) U W₀ C X R τ) :
    bayesFDR H P (mixturePrior q₀ Q₀ Q₁) X τ ≤
      knownBetaBound (compositeApprovalProb P Q₀ X τ) (compositeApprovalProb P Q₁ X τ)
        (compositeUtilityGain P Q₀ U W₀ C R) (compositeUtilityGain P Q₁ U W₀ C R)
        (denyUtilityLoss U W₀ C) := by
  obtain ⟨_, _, hsub_pos⟩ := compositeGains_ordered hQ₀ hQ₁ hX hR hStoch hIndep hU τ hR_nn hint
    hint₀ hint₁ hpow hΔ₁_pos
  have hβ₀_nn : 0 ≤ compositeApprovalProb P Q₀ X τ := compositeApprovalProb_nonneg P Q₀ X τ
  have hβ₁_pos : 0 < compositeApprovalProb P Q₁ X τ := lt_of_le_of_lt hβ₀_nn hpow
  have hideal : denyUtilityLoss U W₀ C ≤
      compositeApprovalProb P Q₁ X τ * compositeUtilityGain P Q₁ U W₀ C R :=
    idealOptIn_of_optsIn Q₀ Q₁ hX hR hIndep hU τ hR_nn hint₀ hint₁ hcov₀ hcov₁ hq₀ hopt
      (by linarith)
  have hq_le := propPriorElicit_partOne hQ₀ hQ₁ hX hR hStoch hIndep hU τ hR_nn hint hint₀ hint₁
    hcov₀ hcov₁ hpow hΔ₁_pos hq₀ hopt
  have hq_star_mem :
      priorNullBound (compositeApprovalProb P Q₀ X τ) (compositeApprovalProb P Q₁ X τ)
        (compositeUtilityGain P Q₀ U W₀ C R) (compositeUtilityGain P Q₁ U W₀ C R)
        (denyUtilityLoss U W₀ C) ∈ Icc 0 1 :=
    priorNullBound_mem_Icc hsub_pos hideal hnondeg
  rw [bayesFDR_mixturePrior_eq_fdrCurve H P hq₀ Q₀ Q₁ hQ₀ hQ₁ hX τ,
    ← fdrCurve_priorNullBound (ne_of_gt hsub_pos)]
  exact monotoneOn_fdrCurve hβ₀_nn hβ₁_pos hq₀ hq_star_mem hq_le

/-- Sharp Bayes FDR upper bound for an arbitrary probability prior `Q` with `Q H.nullSet ≠ 0` and
`Q H.altSet ≠ 0`, measurable `X` and `R`, `IsStochasticallyMonotoneReward H P R`,
`HasCondIndepEvidenceReward P X R`, `MonotoneOn U (Ici (W₀ - C))`, `0 ≤ R` a.e., pointwise and
`Q[|H.nullSet] ⊗ₘ P` and `Q[|H.altSet] ⊗ₘ P` integrability of `U (W₀ + R - C)`,
`HasUncorrelatedRegimeGain` on `Q[|H.nullSet]` and `Q[|H.altSet]`, `β̄₀(τ) < β̄₁(τ)`, `0 < Δ₁`,
`β̄₀(τ) * Δ₀ ≤ denyUtilityLoss U W₀ C`, and `OptsIn P Q U W₀ C X R τ`. -/
theorem thmBound_upper_of_prior {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (hQ₀_pos : Q H.nullSet ≠ 0) (hQ₁_pos : Q H.altSet ≠ 0)
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hStoch : IsStochasticallyMonotoneReward H P R) (hIndep : HasCondIndepEvidenceReward P X R)
    {U : ℝ → ℝ} {W₀ C : ℝ} (hU : MonotoneOn U (Ici (W₀ - C)))
    (τ : ℝ) (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ))
    (hint₀ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q[|H.nullSet] ⊗ₘ P))
    (hint₁ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q[|H.altSet] ⊗ₘ P))
    (hcov₀ : HasUncorrelatedRegimeGain P (Q[|H.nullSet]) U W₀ C X R τ)
    (hcov₁ : HasUncorrelatedRegimeGain P (Q[|H.altSet]) U W₀ C X R τ)
    (hpow : compositeApprovalProb P (Q[|H.nullSet]) X τ <
      compositeApprovalProb P (Q[|H.altSet]) X τ)
    (hΔ₁_pos : 0 < compositeUtilityGain P (Q[|H.altSet]) U W₀ C R)
    (hnondeg : compositeApprovalProb P (Q[|H.nullSet]) X τ *
      compositeUtilityGain P (Q[|H.nullSet]) U W₀ C R ≤ denyUtilityLoss U W₀ C)
    (hopt : OptsIn P Q U W₀ C X R τ) :
    bayesFDR H P Q X τ ≤
      knownBetaBound (compositeApprovalProb P (Q[|H.nullSet]) X τ)
        (compositeApprovalProb P (Q[|H.altSet]) X τ)
        (compositeUtilityGain P (Q[|H.nullSet]) U W₀ C R)
        (compositeUtilityGain P (Q[|H.altSet]) U W₀ C R) (denyUtilityLoss U W₀ C) := by
  have : IsProbabilityMeasure (Q[|H.nullSet]) := cond_isProbabilityMeasure hQ₀_pos
  have : IsProbabilityMeasure (Q[|H.altSet]) := cond_isProbabilityMeasure hQ₁_pos
  have hQ₀ : (Q[|H.nullSet]) H.nullSet = 1 :=
    cond_apply_self hQ₀_pos (measure_ne_top Q H.nullSet)
  have hQ₁ : (Q[|H.altSet]) H.altSet = 1 :=
    cond_apply_self hQ₁_pos (measure_ne_top Q H.altSet)
  have hdecomp := eq_mixturePrior_cond H Q
  have hopt_mix : OptsIn P (mixturePrior (H.priorNullProb Q) (Q[|H.nullSet]) (Q[|H.altSet]))
      U W₀ C X R τ := by rwa [← hdecomp]
  have hthm := thmBound_upper hQ₀ hQ₁ hX hR hStoch hIndep hU τ hR_nn hint hint₀ hint₁
    hcov₀ hcov₁ hpow hΔ₁_pos hnondeg (H.priorNullProb_mem_Icc Q) hopt_mix
  rwa [← hdecomp] at hthm

/-- Exact sharpness of the known-`β` Bayes FDR bound: for `Q₀(Θ₀) = 1`, `Q₁(Θ₁) = 1`, measurable
`X` and `R`, `IsStochasticallyMonotoneReward H P R`, `HasCondIndepEvidenceReward P X R`,
`MonotoneOn U (Ici (W₀ - C))`, `0 ≤ R` a.e., pointwise and product integrability,
`HasUncorrelatedRegimeGain` on `Q₀` and `Q₁`, `β̄₀(τ) < β̄₁(τ)`, `0 < Δ₁`, and
`β̄₀(τ) * Δ₀ ≤ Δ^deny ≤ β̄₁(τ) * Δ₁`, there exists `q₀ ∈ [0, 1]` whose mixture prior opts in
with equality `expectedOptInUtility = U W₀` and attains `bayesFDR = knownBetaBound ...`. -/
theorem thmBound_sharpness {Θ : Type u} [MeasurableSpace Θ] {Ω : Type v} [MeasurableSpace Ω]
    {H : HypothesisPartition Θ} {P : Kernel Θ Ω} [IsMarkovKernel P]
    {Q₀ Q₁ : Measure Θ} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    (hQ₀ : Q₀ H.nullSet = 1) (hQ₁ : Q₁ H.altSet = 1)
    {X R : Ω → ℝ} (hX : Measurable X) (hR : Measurable R)
    (hStoch : IsStochasticallyMonotoneReward H P R) (hIndep : HasCondIndepEvidenceReward P X R)
    {U : ℝ → ℝ} {W₀ C : ℝ} (hU : MonotoneOn U (Ici (W₀ - C)))
    (τ : ℝ) (hR_nn : ∀ θ, ∀ᵐ ω ∂(P θ), 0 ≤ R ω)
    (hint : ∀ θ, Integrable (fun ω ↦ U (W₀ + R ω - C)) (P θ))
    (hint₀ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₀ ⊗ₘ P))
    (hint₁ : Integrable (fun z : Θ × Ω ↦ U (W₀ + R z.2 - C)) (Q₁ ⊗ₘ P))
    (hcov₀ : HasUncorrelatedRegimeGain P Q₀ U W₀ C X R τ)
    (hcov₁ : HasUncorrelatedRegimeGain P Q₁ U W₀ C X R τ)
    (hpow : compositeApprovalProb P Q₀ X τ < compositeApprovalProb P Q₁ X τ)
    (hΔ₁_pos : 0 < compositeUtilityGain P Q₁ U W₀ C R)
    (hideal : denyUtilityLoss U W₀ C ≤
      compositeApprovalProb P Q₁ X τ * compositeUtilityGain P Q₁ U W₀ C R)
    (hnondeg : compositeApprovalProb P Q₀ X τ * compositeUtilityGain P Q₀ U W₀ C R ≤
      denyUtilityLoss U W₀ C) :
    ∃ q₀ ∈ Icc (0 : ℝ) 1,
      expectedOptInUtility P (mixturePrior q₀ Q₀ Q₁) U W₀ C X R τ = U W₀ ∧
      OptsIn P (mixturePrior q₀ Q₀ Q₁) U W₀ C X R τ ∧
      bayesFDR H P (mixturePrior q₀ Q₀ Q₁) X τ =
        knownBetaBound (compositeApprovalProb P Q₀ X τ) (compositeApprovalProb P Q₁ X τ)
          (compositeUtilityGain P Q₀ U W₀ C R) (compositeUtilityGain P Q₁ U W₀ C R)
          (denyUtilityLoss U W₀ C) := by
  obtain ⟨_, _, hsub_pos⟩ := compositeGains_ordered hQ₀ hQ₁ hX hR hStoch hIndep hU τ hR_nn hint
    hint₀ hint₁ hpow hΔ₁_pos
  set q₀ : ℝ :=
    priorNullBound (compositeApprovalProb P Q₀ X τ) (compositeApprovalProb P Q₁ X τ)
      (compositeUtilityGain P Q₀ U W₀ C R) (compositeUtilityGain P Q₁ U W₀ C R)
      (denyUtilityLoss U W₀ C)
  have hq₀ : q₀ ∈ Icc 0 1 := priorNullBound_mem_Icc hsub_pos hideal hnondeg
  have hq_eq :
      q₀ * (compositeApprovalProb P Q₀ X τ * compositeUtilityGain P Q₀ U W₀ C R -
        compositeApprovalProb P Q₁ X τ * compositeUtilityGain P Q₁ U W₀ C R) =
        -(compositeApprovalProb P Q₁ X τ * compositeUtilityGain P Q₁ U W₀ C R -
          denyUtilityLoss U W₀ C) := by
    dsimp [q₀]
    rw [priorNullBound_def]
    field_simp [ne_of_gt hsub_pos]
    ring
  refine ⟨q₀, hq₀, ?_, ?_, ?_⟩
  · rw [expectedOptInUtility_mixturePrior_of_uncorrelated hq₀ Q₀ Q₁ hX hR hIndep hU τ hR_nn
      hint₀ hint₁ hcov₀ hcov₁, optInLinearFun_def, hq_eq, denyUtilityLoss_def]
    ring
  · rw [optsIn_iff, expectedOptInUtility_mixturePrior_of_uncorrelated hq₀ Q₀ Q₁ hX hR hIndep hU τ
      hR_nn hint₀ hint₁ hcov₀ hcov₁, optInLinearFun_def, hq_eq, denyUtilityLoss_def]
    linarith
  · rw [bayesFDR_mixturePrior_eq_fdrCurve H P hq₀ Q₀ Q₁ hQ₀ hQ₁ hX τ]
    exact fdrCurve_priorNullBound (ne_of_gt hsub_pos)

end Papers.arxiv_2412_16452
