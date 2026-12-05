module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Barreto, Olivier Marchal, Julyan
   Arbel, "Optimal sub-Gaussian variance proxy for truncated Gaussian and exponential random
   variables", arXiv:2403.08628, https://arxiv.org/abs/2403.08628. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08628.TruncatedGaussian.ConcavityPos
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Truncated Gaussian Concavity (`gaussh` Strict Convexity and Concavity)

Completes the proof of strict convexity of `gaussh α β` on `(-∞, θ₀]` and strict concavity on
`[θ₀, +∞)` for all `α < β` (`θ₀ = (α + β) / 2`) under standard Lean axioms.

## Main declarations

- `gaussF_neg_self_deriv_three`, `gaussF_neg_self_deriv_four`, `deriv_gaussF_neg_self_neg`:
  higher derivatives and linear ODE relations of `gaussF (-β) β`.
- `gaussGBeta`, `lemmaFthird_le_sqrt_three`, `lemmaFthird_gt_sqrt_three`: complete sign and
  zero classification of `deriv^[2] (gaussF (-β) β)` and `deriv^[3] (gaussF (-β) β)` on `(0, ∞)`.
- `lemmaFthird_alpha1_lt_theta1`, `lemmaFthird_counterexample_one`: proof that `α₁ < θ₁` holds
  for all `0 < β ≤ √3`, with `β = 1` as witness refuting `α₁ > θ₁`.
- `gaussZ`, `deriv_two_gaussh_neg_self`, `deriv_gaussZ_zero_neg`, `gaussSuffCond1`: numerator
  `Z_β` of `deriv^[2] (gaussh (-β) β)`, small-`θ` negativity, and zero-free reduction.
- `gaussDisc_pos`, `gaussTPlus`, `gaussTMinus`, `gaussUPlus`, `gaussUMinus`,
  `gaussZ_ne_zero_of_gaussS_pos`, `gaussZ_neg`: discriminant positivity, monotone root branches,
  and unconditional negativity of `gaussZ β` on `(0, ∞)`.
- `strictConcaveOn_Ici_gaussh`, `strictConvexOn_Iic_gaussh`: strict concavity on `[θ₀, +∞)` and
  strict convexity on `(-∞, θ₀]` for `gaussh α β` (`α < β`).

## Source correspondence

Corresponds to Lemma `\label{lem:h_strict_concave}` (Section 2) and Appendix A of
Barreto–Marchal–Arbel (`arXiv:2403.08628`).

## Formalization Notes

- Lemma `\label{LemmaFthird}` (`0 < \beta \leq \sqrt{3}`) asserts `\alpha_1 > \theta_1`; in fact
  `\alpha_1 < \theta_1` always holds (`lemmaFthird_alpha1_lt_theta1`, witness `β = 1` in
  `lemmaFthird_counterexample_one`).
- Lemma `\label{LemmaFthird}` (`\beta > \sqrt{3}`) prints `\alpha_2 \in (\theta_1, \theta_2)`,
  a typographical slip for `\alpha_1 \in (\theta_1, \theta_2)`.
-/

@[expose] public section

open Real Filter ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2403_08628

/-! ### 1. Higher Derivatives, Linear Relations, and Limits at `+∞` -/

section HigherDerivs
/-- Derivative of `deriv^[2] (gaussF (-β) β)` with respect to `θ`. -/
theorem hasDerivAt_deriv_two_gaussF_neg_self (β θ : ℝ) :
    HasDerivAt (deriv^[2] (gaussF (-β) β))
      ((2 / √(2 * π)) * Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2) *
        ((1 - β ^ 2 - θ ^ 2) * Real.sinh (β * θ) + 2 * β * θ * Real.cosh (β * θ))) θ := by
  rw [funext (deriv_two_gaussF_neg_self β)]
  have he : HasDerivAt (fun t ↦ Real.exp (-t ^ 2 / 2 - β ^ 2 / 2))
      (-θ * Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2)) θ :=
    (((hasDerivAt_pow 2 θ).fun_neg.div_const 2).sub_const (β ^ 2 / 2)).exp.congr_deriv (by ring)
  have hs : HasDerivAt (fun t ↦ Real.sinh (β * t)) (β * Real.cosh (β * θ)) θ :=
    ((Real.hasDerivAt_sinh (β * θ)).comp θ ((hasDerivAt_id' θ).const_mul β)).congr_deriv (by ring)
  have hc : HasDerivAt (fun t ↦ Real.cosh (β * t)) (β * Real.sinh (β * θ)) θ :=
    ((Real.hasDerivAt_cosh (β * θ)).comp θ ((hasDerivAt_id' θ).const_mul β)).congr_deriv (by ring)
  refine ((he.const_mul (2 / √(2 * π))).fun_mul
    (((hasDerivAt_id' θ).fun_mul hs).fun_sub (hc.const_mul β))).congr_deriv ?_; ring

/-- Closed-form hyperbolic formula for `deriv^[3] (gaussF (-β) β) θ`. -/
theorem deriv_three_gaussF_neg_self (β θ : ℝ) :
    deriv^[3] (gaussF (-β) β) θ = (2 / √(2 * π)) * Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2) *
      ((1 - β ^ 2 - θ ^ 2) * Real.sinh (β * θ) + 2 * β * θ * Real.cosh (β * θ)) := by
  rw [Function.iterate_succ_apply' deriv 2, (hasDerivAt_deriv_two_gaussF_neg_self β θ).deriv]

/-- Linear differential relation expressing `F'''_{-β, β}` via `F''_{-β, β}` and `F'_{-β, β}`. -/
theorem gaussF_neg_self_deriv_three (β θ : ℝ) :
    deriv^[3] (gaussF (-β) β) θ =
      -(2 * θ) * deriv^[2] (gaussF (-β) β) θ - (θ ^ 2 + 1 - β ^ 2) * deriv (gaussF (-β) β) θ := by
  rw [deriv_three_gaussF_neg_self, deriv_two_gaussF_neg_self, deriv_gaussF_neg_self]; ring

/-- Derivative of `deriv^[3] (gaussF (-β) β)` with respect to `θ`. -/
theorem hasDerivAt_deriv_three_gaussF_neg_self (β θ : ℝ) :
    HasDerivAt (deriv^[3] (gaussF (-β) β))
      (-(2 * θ) * deriv^[3] (gaussF (-β) β) θ - (θ ^ 2 + 3 - β ^ 2) * deriv^[2] (gaussF (-β) β) θ -
        (2 * θ) * deriv (gaussF (-β) β) θ) θ := by
  rw [funext (gaussF_neg_self_deriv_three β)]
  have h2 : HasDerivAt (deriv^[2] (gaussF (-β) β)) (deriv^[3] (gaussF (-β) β) θ) θ := by
    rw [Function.iterate_succ_apply' deriv 2]
    exact (hasDerivAt_deriv_two_gaussF_neg_self β θ).congr_deriv
      (hasDerivAt_deriv_two_gaussF_neg_self β θ).deriv.symm
  have h4 : HasDerivAt (deriv (gaussF (-β) β)) (deriv^[2] (gaussF (-β) β) θ) θ := by
    rw [deriv_two_gaussF_neg_self]; exact hasDerivAt_deriv_gaussF_neg_self β θ
  refine ((((hasDerivAt_id' θ).const_mul 2).fun_neg.fun_mul h2).fun_sub
    ((((hasDerivAt_pow 2 θ).add_const 1).sub_const (β ^ 2)).fun_mul h4)).congr_deriv ?_
  rw [gaussF_neg_self_deriv_three]; ring

/-- Linear differential relation for `deriv^[4] (gaussF (-β) β) θ`. -/
theorem gaussF_neg_self_deriv_four (β θ : ℝ) :
    deriv^[4] (gaussF (-β) β) θ =
      -(2 * θ) * deriv^[3] (gaussF (-β) β) θ - (θ ^ 2 + 3 - β ^ 2) * deriv^[2] (gaussF (-β) β) θ -
        (2 * θ) * deriv (gaussF (-β) β) θ := by
  rw [Function.iterate_succ_apply' deriv 3, (hasDerivAt_deriv_three_gaussF_neg_self β θ).deriv]
private lemma hasDerivAt_gaussF_chain (β θ : ℝ) :
    HasDerivAt (gaussF (-β) β) (deriv (gaussF (-β) β) θ) θ ∧
    HasDerivAt (deriv (gaussF (-β) β)) (deriv^[2] (gaussF (-β) β) θ) θ ∧
    HasDerivAt (deriv^[2] (gaussF (-β) β)) (deriv^[3] (gaussF (-β) β) θ) θ ∧
    HasDerivAt (deriv^[3] (gaussF (-β) β)) (deriv^[4] (gaussF (-β) β) θ) θ :=
  ⟨(hasDerivAt_gaussF (-β) β θ).congr_deriv (hasDerivAt_gaussF (-β) β θ).deriv.symm,
   by rw [deriv_two_gaussF_neg_self]; exact hasDerivAt_deriv_gaussF_neg_self β θ,
   by rw [Function.iterate_succ_apply' deriv 2]
      exact (hasDerivAt_deriv_two_gaussF_neg_self β θ).congr_deriv
        (hasDerivAt_deriv_two_gaussF_neg_self β θ).deriv.symm,
   by rw [gaussF_neg_self_deriv_four]; exact hasDerivAt_deriv_three_gaussF_neg_self β θ⟩

/-- Strict negativity of `deriv (gaussF (-β) β) θ` for `0 < β` and `0 < θ`. -/
theorem deriv_gaussF_neg_self_neg {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) :
    deriv (gaussF (-β) β) θ < 0 := by
  rw [deriv_gaussF_neg_self]; have : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have : 0 < Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2) := Real.exp_pos _
  have : 0 < Real.sinh (β * θ) := Real.sinh_pos_iff.mpr (mul_pos hβ hθ)
  linarith [show 0 < 2 / √(2 * π) * Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2) * Real.sinh (β * θ)
    by positivity]
/-- Vanishing of `deriv (gaussF (-β) β)` at `0`. -/
@[simp] theorem deriv_gaussF_neg_self_zero (β : ℝ) : deriv (gaussF (-β) β) 0 = 0 := by
  simp [deriv_gaussF_neg_self]
/-- Evaluation of `deriv^[2] (gaussF (-β) β)` at `0`. -/
@[simp] theorem deriv_two_gaussF_neg_self_zero (β : ℝ) :
    deriv^[2] (gaussF (-β) β) 0 = -(2 / √(2 * π)) * Real.exp (-β ^ 2 / 2) * β := by
  rw [deriv_two_gaussF_neg_self, mul_zero, Real.sinh_zero, Real.cosh_zero,
    show (-(0 : ℝ) ^ 2 / 2 - β ^ 2 / 2 : ℝ) = -β ^ 2 / 2 by ring]; ring

/-- Strict negativity of `deriv^[2] (gaussF (-β) β) 0` for `0 < β`. -/
theorem deriv_two_gaussF_neg_self_zero_neg {β : ℝ} (hβ : 0 < β) :
    deriv^[2] (gaussF (-β) β) 0 < 0 := by
  rw [deriv_two_gaussF_neg_self_zero]; have : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have : 0 < Real.exp (-β ^ 2 / 2) := Real.exp_pos _
  linarith [show 0 < 2 / √(2 * π) * Real.exp (-β ^ 2 / 2) * β by positivity]
private lemma tendsto_const_sub_atTop_atBot (c : ℝ) : Tendsto (fun θ : ℝ ↦ c - θ) atTop atBot :=
  Filter.tendsto_atBot.mpr fun M ↦ eventually_atTop.mpr ⟨c - M, fun _ _ ↦ by linarith⟩

/-- Limit `gaussF (-β) β θ → 0` as `θ → +∞`. -/
theorem tendsto_gaussF_neg_self_atTop (β : ℝ) : Tendsto (gaussF (-β) β) atTop (𝓝 0) := by
  rw [funext (gaussF_def (-β) β)]
  simpa using ((tendsto_cdf_atBot (gaussianReal 0 1)).comp (tendsto_const_sub_atTop_atBot β)).sub
    ((tendsto_cdf_atBot (gaussianReal 0 1)).comp (tendsto_const_sub_atTop_atBot (-β)))
private lemma tendsto_gaussianPDFReal_const_sub_atTop (c : ℝ) :
    Tendsto (fun θ : ℝ ↦ gaussianPDFReal 0 1 (c - θ)) atTop (𝓝 0) := by
  rw [show (fun θ ↦ gaussianPDFReal 0 1 (c - θ)) = fun θ ↦ (√(2 * π))⁻¹ * Real.exp
    (-((c - θ) ^ 2 / 2)) from funext fun θ ↦ TauCeti.Probability.gaussianPDFReal_zero_one (c - θ)]
  have hquad : Tendsto (fun θ : ℝ ↦ -((c - θ) ^ 2 / 2)) atTop atBot :=
    Filter.tendsto_atBot.mpr fun M ↦ eventually_atTop.mpr ⟨c + √(2 * max (-M) 0), fun θ hθ ↦ by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith : √(2 * max (-M) 0) ≤ θ - c) 2
      rw [Real.sq_sqrt (by positivity)] at h1; nlinarith [le_max_left (-M) 0]⟩
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hquad)

/-- Limit `deriv (gaussF (-β) β) θ → 0` as `θ → +∞`. -/
theorem tendsto_deriv_gaussF_neg_self_atTop (β : ℝ) :
    Tendsto (deriv (gaussF (-β) β)) atTop (𝓝 0) := by
  rw [show deriv (gaussF (-β) β) = fun θ ↦
    gaussianPDFReal 0 1 (-β - θ) - gaussianPDFReal 0 1 (β - θ) from
    funext fun θ ↦ (hasDerivAt_gaussF (-β) β θ).deriv]
  simpa using (tendsto_gaussianPDFReal_const_sub_atTop (-β)).sub
    (tendsto_gaussianPDFReal_const_sub_atTop β)

/-- Limit `deriv^[2] (gaussF (-β) β) θ → 0` as `θ → +∞`. -/
theorem tendsto_deriv_two_gaussF_neg_self_atTop (β : ℝ) :
    Tendsto (deriv^[2] (gaussF (-β) β)) atTop (𝓝 0) := by
  have heq : deriv^[2] (gaussF (-β) β) = fun θ : ℝ ↦
      (-β - θ) * gaussianPDFReal 0 1 (-β - θ) - (β - θ) * gaussianPDFReal 0 1 (β - θ) := by
    ext θ; rw [deriv_two_gaussF_neg_self, TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one, Real.sinh_eq, Real.cosh_eq,
      show -((-β - θ) ^ 2 / 2) = (-θ ^ 2 / 2 - β ^ 2 / 2) + -(β * θ) by ring,
      show -((β - θ) ^ 2 / 2) = (-θ ^ 2 / 2 - β ^ 2 / 2) + β * θ by ring,
      Real.exp_add, Real.exp_add, Real.exp_neg]; ring
  rw [heq]
  have hmul := TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
    atBot_le_cocompact
  simpa using (hmul.comp (tendsto_const_sub_atTop_atBot (-β))).sub
    (hmul.comp (tendsto_const_sub_atTop_atBot β))
end HigherDerivs

/-! ### 2. Sign Analysis of `F'''_{-β, β}` and `F''_{-β, β}` (`LemmaFthird`) -/

section LemmaFthird
/-- Auxiliary function `g_β(s)` controlling the sign and zeros of `F'''_{-β, β}(s / β)`. -/
noncomputable def gaussGBeta (β s : ℝ) : ℝ :=
  (1 - (s / β - β) ^ 2) * Real.exp (2 * s) - 1 + (s / β + β) ^ 2
/-- Definitional unfolding of `gaussGBeta`. -/
theorem gaussGBeta_def (β s : ℝ) :
    gaussGBeta β s = (1 - (s / β - β) ^ 2) * Real.exp (2 * s) - 1 + (s / β + β) ^ 2 := rfl
/-- Evaluation of `gaussGBeta` at `0`. -/
@[simp] theorem gaussGBeta_zero (β : ℝ) : gaussGBeta β 0 = 0 := by simp [gaussGBeta_def]

/-- First derivative expression `g'_β(s)` of `gaussGBeta β`. -/
noncomputable def gaussGBetaDeriv (β s : ℝ) : ℝ :=
  -(2 * (β ^ 4 - 2 * (s + 1) * β ^ 2 + s ^ 2 + s) / β ^ 2) * Real.exp (2 * s) +
    2 * (β ^ 2 + s) / β ^ 2
/-- Definitional unfolding of `gaussGBetaDeriv`. -/
theorem gaussGBetaDeriv_def (β s : ℝ) :
    gaussGBetaDeriv β s = -(2 * (β ^ 4 - 2 * (s + 1) * β ^ 2 + s ^ 2 + s) / β ^ 2) *
      Real.exp (2 * s) + 2 * (β ^ 2 + s) / β ^ 2 := rfl

/-- Second derivative expression `g''_β(s)` of `gaussGBeta β`. -/
noncomputable def gaussGBetaDeriv2 (β s : ℝ) : ℝ :=
  -(2 * (2 * β ^ 4 - 4 * β ^ 2 * s - 6 * β ^ 2 + 2 * s ^ 2 + 4 * s + 1) / β ^ 2) *
    Real.exp (2 * s) + 2 / β ^ 2
/-- Definitional unfolding of `gaussGBetaDeriv2`. -/
theorem gaussGBetaDeriv2_def (β s : ℝ) : gaussGBetaDeriv2 β s =
    -(2 * (2 * β ^ 4 - 4 * β ^ 2 * s - 6 * β ^ 2 + 2 * s ^ 2 + 4 * s + 1) / β ^ 2) *
      Real.exp (2 * s) + 2 / β ^ 2 := rfl

/-- Third derivative expression `g'''_β(s)` of `gaussGBeta β`. -/
noncomputable def gaussGBetaDeriv3 (β s : ℝ) : ℝ :=
  -(4 * (2 * s ^ 2 - (4 * β ^ 2 - 6) * s + (2 * β ^ 4 - 8 * β ^ 2 + 3)) / β ^ 2) *
    Real.exp (2 * s)
/-- Definitional unfolding of `gaussGBetaDeriv3`. -/
theorem gaussGBetaDeriv3_def (β s : ℝ) : gaussGBetaDeriv3 β s =
    -(4 * (2 * s ^ 2 - (4 * β ^ 2 - 6) * s + (2 * β ^ 4 - 8 * β ^ 2 + 3)) / β ^ 2) *
      Real.exp (2 * s) := rfl
/-- Value of `gaussGBetaDeriv` at `0`. -/
@[simp] theorem gaussGBetaDeriv_zero {β : ℝ} (hβ : β ≠ 0) :
    gaussGBetaDeriv β 0 = 2 * (3 - β ^ 2) := by
  rw [gaussGBetaDeriv_def, mul_zero, Real.exp_zero]; field_simp [hβ]; ring
/-- Value of `gaussGBetaDeriv2` at `0`. -/
@[simp] theorem gaussGBetaDeriv2_zero {β : ℝ} (hβ : β ≠ 0) :
    gaussGBetaDeriv2 β 0 = 4 * (3 - β ^ 2) := by
  rw [gaussGBetaDeriv2_def, show (2 : ℝ) * 0 = 0 by norm_num, Real.exp_zero]; field_simp [hβ]; ring
private lemma hasDerivAt_quad (a b c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t ^ 2 + b * t + c) (2 * a * x + b) x :=
  ((((hasDerivAt_pow 2 x).const_mul a).fun_add
    ((hasDerivAt_id' x).const_mul b)).add_const c).congr_deriv (by ring)

private lemma hasDerivAt_exp2 (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (2 * Real.exp (2 * s)) s :=
  ((Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id' s).const_mul 2)).congr_deriv (by ring)
private lemma hasDerivAt_quad_mul_exp2 (a b c s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (a * t ^ 2 + b * t + c) * Real.exp (2 * t))
      (((2 * a * s + b) + 2 * (a * s ^ 2 + b * s + c)) * Real.exp (2 * s)) s :=
  ((hasDerivAt_quad a b c s).fun_mul (hasDerivAt_exp2 s)).congr_deriv (by ring)

/-- Derivative of `gaussGBeta β` with respect to `s`. -/
theorem hasDerivAt_gaussGBeta {β : ℝ} (hβ : β ≠ 0) (s : ℝ) :
    HasDerivAt (gaussGBeta β) (gaussGBetaDeriv β s) s := by
  rw [funext (gaussGBeta_def β), gaussGBetaDeriv_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - (t / β - β) ^ 2) (-2 * (s / β - β) / β) s :=
    ((hasDerivAt_const s (1 : ℝ)).fun_sub
      ((((hasDerivAt_id' s).div_const β).sub_const β).fun_pow 2)).congr_deriv (by norm_num; ring)
  have h3 : HasDerivAt (fun t : ℝ ↦ (t / β + β) ^ 2) (2 * (s / β + β) / β) s :=
    ((((hasDerivAt_id' s).div_const β).add_const β).fun_pow 2).congr_deriv (by norm_num; ring)
  refine (((h1.fun_mul (hasDerivAt_exp2 s)).sub_const 1).fun_add h3).congr_deriv ?_
  field_simp [hβ]; ring

/-- Derivative of `gaussGBetaDeriv β` with respect to `s`. -/
theorem hasDerivAt_gaussGBetaDeriv {β : ℝ} (hβ : β ≠ 0) (s : ℝ) :
    HasDerivAt (gaussGBetaDeriv β) (gaussGBetaDeriv2 β s) s := by
  rw [funext (gaussGBetaDeriv_def β), gaussGBetaDeriv2_def]
  rw [show (fun t : ℝ ↦ -(2 * (β ^ 4 - 2 * (t + 1) * β ^ 2 + t ^ 2 + t) / β ^ 2) *
      Real.exp (2 * t) + 2 * (β ^ 2 + t) / β ^ 2) = fun t ↦ ((-2 / β ^ 2) * t ^ 2 +
      (4 - 2 / β ^ 2) * t + (4 - 2 * β ^ 2)) * Real.exp (2 * t) + 2 * (β ^ 2 + t) / β ^ 2
    from funext fun t ↦ by field_simp [hβ]; ring]
  refine ((hasDerivAt_quad_mul_exp2 (-2 / β ^ 2) (4 - 2 / β ^ 2) (4 - 2 * β ^ 2) s).fun_add
    ((((hasDerivAt_id' s).const_add (β ^ 2)).const_mul 2).div_const (β ^ 2))).congr_deriv ?_
  field_simp [hβ]; ring

/-- Derivative of `gaussGBetaDeriv2 β` with respect to `s`. -/
theorem hasDerivAt_gaussGBetaDeriv2 {β : ℝ} (hβ : β ≠ 0) (s : ℝ) :
    HasDerivAt (gaussGBetaDeriv2 β) (gaussGBetaDeriv3 β s) s := by
  rw [funext (gaussGBetaDeriv2_def β), gaussGBetaDeriv3_def]
  rw [show (fun t : ℝ ↦ -(2 * (2 * β ^ 4 - 4 * β ^ 2 * t - 6 * β ^ 2 + 2 * t ^ 2 + 4 * t + 1) /
      β ^ 2) * Real.exp (2 * t) + 2 / β ^ 2) = fun t ↦ ((-4 / β ^ 2) * t ^ 2 +
      (8 - 8 / β ^ 2) * t + (-4 * β ^ 2 + 12 - 2 / β ^ 2)) * Real.exp (2 * t) + 2 / β ^ 2
    from funext fun t ↦ by field_simp [hβ]; ring]
  refine ((hasDerivAt_quad_mul_exp2 (-4 / β ^ 2) (8 - 8 / β ^ 2) (-4 * β ^ 2 + 12 - 2 / β ^ 2) s
    ).add_const (2 / β ^ 2)).congr_deriv ?_; field_simp [hβ]; ring

/-- Change-of-variables formula relating `deriv^[3] (gaussF (-β) β) (s / β)` and
`gaussGBeta β s`. -/
theorem deriv_three_gaussF_neg_self_div {β : ℝ} (hβ : β ≠ 0) (s : ℝ) :
    deriv^[3] (gaussF (-β) β) (s / β) =
      (1 / √(2 * π)) * Real.exp (-(β ^ 2 + (s / β) ^ 2) / 2) * Real.exp (-s) *
        gaussGBeta β s := by
  rw [deriv_three_gaussF_neg_self, gaussGBeta_def, mul_div_cancel₀ s hβ,
    Real.sinh_eq, Real.cosh_eq, Real.exp_neg, show Real.exp (2 * s) = Real.exp s * Real.exp s by
      rw [two_mul, Real.exp_add],
    show Real.exp (-(s / β) ^ 2 / 2 - β ^ 2 / 2) = Real.exp (-(β ^ 2 + (s / β) ^ 2) / 2) by
      congr 1; ring]
  field_simp [Real.exp_ne_zero s]; ring
private lemma deriv_four_gaussF_neg_self_div_of_root {β s : ℝ} (hβ : 0 < β)
    (hs : gaussGBeta β s = 0) :
    deriv^[4] (gaussF (-β) β) (s / β) =
      β * (1 / √(2 * π)) * Real.exp (-(β ^ 2 + (s / β) ^ 2) / 2) * Real.exp (-s) *
        gaussGBetaDeriv β s := by
  have hlhs : HasDerivAt (fun u : ℝ ↦ deriv^[3] (gaussF (-β) β) (u / β))
      ((1 / β) * deriv^[4] (gaussF (-β) β) (s / β)) s :=
    ((hasDerivAt_gaussF_chain β (s / β)).2.2.2.comp s ((hasDerivAt_id' s).div_const β)).congr_deriv
      (by ring)
  have hrhs := (by fun_prop : DifferentiableAt ℝ (fun u : ℝ ↦
      (1 / √(2 * π)) * Real.exp (-(β ^ 2 + (u / β) ^ 2) / 2) * Real.exp (-u)) s
    ).hasDerivAt.fun_mul (hasDerivAt_gaussGBeta hβ.ne' s)
  rw [hs, mul_zero, zero_add, show (fun u ↦ (1 / √(2 * π)) * Real.exp (-(β ^ 2 + (u / β) ^ 2) / 2)
    * Real.exp (-u) * gaussGBeta β u) = fun u ↦ deriv^[3] (gaussF (-β) β) (u / β) from
    funext fun u ↦ (deriv_three_gaussF_neg_self_div hβ.ne' u).symm] at hrhs
  rw [show deriv^[4] (gaussF (-β) β) (s / β) = β * ((1 / β) * deriv^[4] (gaussF (-β) β) (s / β))
    by field_simp [hβ.ne'], hlhs.unique hrhs]; ring
private lemma strictMonoOn_Icc_hasDeriv {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Set.Ioo a b, 0 < f' x) : StrictMonoOn f (Set.Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) (Differentiable.continuous fun x ↦
    (hf x).differentiableAt).continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hf x).deriv]; exact h x hx
private lemma strictAntiOn_Icc_hasDeriv {f f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Set.Ioo a b, f' x < 0) : StrictAntiOn f (Set.Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b) (Differentiable.continuous fun x ↦
    (hf x).differentiableAt).continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hf x).deriv]; exact h x hx
private lemma strictAntiOn_Ici_hasDeriv {f f' : ℝ → ℝ} {c : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Set.Ioi c, f' x < 0) : StrictAntiOn f (Set.Ici c) :=
  strictAntiOn_of_deriv_neg (convex_Ici c) (Differentiable.continuous fun x ↦
    (hf x).differentiableAt).continuousOn fun x hx ↦ by
      rw [interior_Ici] at hx; rw [(hf x).deriv]; exact h x hx

/-- For every `β > 0`, `deriv^[3] (gaussF (-β) β)` attains a strictly positive value on `(0, ∞)`. -/
theorem exists_pos_deriv_three_gaussF_neg_self_pos {β : ℝ} (hβ : 0 < β) :
    ∃ θ, 0 < θ ∧ 0 < deriv^[3] (gaussF (-β) β) θ := by
  by_contra hle; push Not at hle
  have hanti : AntitoneOn (deriv^[2] (gaussF (-β) β)) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (Differentiable.continuous fun t ↦
      (hasDerivAt_deriv_two_gaussF_neg_self β t).differentiableAt).continuousOn (fun t _ ↦
      (hasDerivAt_deriv_two_gaussF_neg_self β t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht; rw [← Function.iterate_succ_apply' deriv 2]; exact hle t ht
  linarith [le_of_tendsto (tendsto_deriv_two_gaussF_neg_self_atTop β) (eventually_atTop.mpr
    ⟨0, fun θ hθ ↦ hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hθ) hθ⟩),
    deriv_two_gaussF_neg_self_zero_neg hβ]
private lemma tendsto_quad_exp_atBot (a b c d e f : ℝ) (ha : 0 < a) :
    Tendsto (fun s : ℝ ↦ -(a * s ^ 2 + b * s + c) * Real.exp (2 * s) +
      (d * s ^ 2 + e * s + f)) atTop atBot := by
  rw [Filter.tendsto_atBot]; intro M; set R : ℝ := |d| + |e| + |f|
  refine eventually_atTop.mpr ⟨max (1 : ℝ) (max ((|b| + |c| + 1) / (a / 2)) ((R + |M| + 1) / a)),
    fun s hs ↦ ?_⟩
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hbc : |b| + |c| + 1 ≤ s * (a / 2) := (div_le_iff₀ (by positivity)).mp
    (((le_max_left _ _).trans (le_max_right _ _)).trans hs)
  have hR : R + |M| + 1 ≤ s * a := (div_le_iff₀ ha).mp
    (((le_max_right _ _).trans (le_max_right _ _)).trans hs)
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hcs : |c| ≤ |c| * s := le_mul_of_one_le_right (abs_nonneg c) hs1
  have hp : (a / 2) * s ^ 2 ≤ a * s ^ 2 + b * s + c := by nlinarith [neg_le_abs b, neg_le_abs c]
  have hq : d * s ^ 2 + e * s + f ≤ R * s ^ 2 := by
    have : d * s ^ 2 ≤ |d| * s ^ 2 := by nlinarith [le_abs_self d, sq_nonneg s]
    have : e * s ≤ |e| * s := by nlinarith [le_abs_self e]
    have : |e| * s ≤ |e| * s ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg e)
    have : f ≤ |f| * s ^ 2 := by nlinarith [le_abs_self f, abs_nonneg f]
    dsimp [R]; linarith
  have hexp : 2 * s ≤ Real.exp (2 * s) := by linarith [Real.add_one_le_exp (2 * s)]
  have hprod : a * s * s ^ 2 ≤ (a * s ^ 2 + b * s + c) * Real.exp (2 * s) := by
    nlinarith [show 0 ≤ (a / 2) * s ^ 2 by positivity]
  have : (R + |M| + 1) * s ^ 2 ≤ a * s * s ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
  have : |M| ≤ |M| * s ^ 2 := le_mul_of_one_le_right (abs_nonneg M) hs2; linarith [neg_le_abs M]
private lemma tendsto_gaussGBeta_atTop {β : ℝ} (hβ : 0 < β) : Tendsto (gaussGBeta β) atTop atBot :=
  (tendsto_quad_exp_atBot (1 / β ^ 2) (-2) (β ^ 2 - 1) (1 / β ^ 2) 2 (β ^ 2 - 1)
    (by positivity)).congr fun s ↦ by rw [gaussGBeta_def]; field_simp [hβ.ne']; ring
private lemma tendsto_gaussGBetaDeriv_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (gaussGBetaDeriv β) atTop atBot :=
  (tendsto_quad_exp_atBot (2 / β ^ 2) (-4 + 2 / β ^ 2) (2 * β ^ 2 - 4) 0 (2 / β ^ 2) 2
    (by positivity)).congr fun s ↦ by rw [gaussGBetaDeriv_def]; field_simp [hβ.ne']; ring
private lemma tendsto_gaussGBetaDeriv2_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (gaussGBetaDeriv2 β) atTop atBot :=
  (tendsto_quad_exp_atBot (4 / β ^ 2) (-8 + 8 / β ^ 2) (4 * β ^ 2 - 12 + 2 / β ^ 2)
    0 0 (2 / β ^ 2) (by positivity)).congr fun s ↦ by
    rw [gaussGBetaDeriv2_def]; field_simp [hβ.ne']; ring
private lemma gaussGBetaDeriv3_sign {β : ℝ} (hβ : 0 < β) :
    (∀ s, s < (2 * β ^ 2 - 3 - √(4 * β ^ 2 + 3)) / 2 → gaussGBetaDeriv3 β s < 0) ∧
    (∀ s, (2 * β ^ 2 - 3 - √(4 * β ^ 2 + 3)) / 2 < s →
      s < (2 * β ^ 2 - 3 + √(4 * β ^ 2 + 3)) / 2 → 0 < gaussGBetaDeriv3 β s) ∧
    (∀ s, (2 * β ^ 2 - 3 + √(4 * β ^ 2 + 3)) / 2 < s → gaussGBetaDeriv3 β s < 0) := by
  set r : ℝ := √(4 * β ^ 2 + 3)
  set s₁ : ℝ := (2 * β ^ 2 - 3 - r) / 2; set s₂ : ℝ := (2 * β ^ 2 - 3 + r) / 2
  have hfac : ∀ s : ℝ, gaussGBetaDeriv3 β s =
      -((8 / β ^ 2) * Real.exp (2 * s) * ((s - s₁) * (s - s₂))) := fun s ↦ by
    rw [gaussGBetaDeriv3_def]; have hsq : r ^ 2 = 4 * β ^ 2 + 3 := Real.sq_sqrt (by positivity)
    dsimp [s₁, s₂]; ring_nf; rw [hsq]; ring
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  refine ⟨fun s hs ↦ ?_, fun s h1 h2 ↦ ?_, fun s hs ↦ ?_⟩ <;>
    rw [hfac] <;> have : 0 < Real.exp (2 * s) := Real.exp_pos _ <;>
    have hpos : 0 < (8 / β ^ 2) * Real.exp (2 * s) := by positivity
  · exact neg_neg_of_pos (mul_pos hpos (mul_pos_of_neg_of_neg (by linarith)
      (by dsimp [s₁, s₂] at hs ⊢; linarith)))
  · exact neg_pos_of_neg (mul_neg_of_pos_of_neg hpos
      (mul_neg_of_pos_of_neg (by linarith) (by linarith)))
  · exact neg_neg_of_pos (mul_pos hpos
      (mul_pos (by dsimp [s₁, s₂] at hs ⊢; linarith) (by linarith)))
private lemma gaussGBetaDeriv2_at_s2_pos {β : ℝ} (hβ : 0 < β) :
    0 < gaussGBetaDeriv2 β ((2 * β ^ 2 - 3 + √(4 * β ^ 2 + 3)) / 2) := by
  set r : ℝ := √(4 * β ^ 2 + 3); set s₂ : ℝ := (2 * β ^ 2 - 3 + r) / 2
  have hr_sq : r ^ 2 = 4 * β ^ 2 + 3 := Real.sq_sqrt (by positivity)
  have hr1 : 1 < r := by
    simpa [r] using (Real.lt_sqrt (by norm_num)).mpr (by linarith [sq_pos_of_pos hβ])
  have hpoly : 2 * β ^ 4 - 4 * β ^ 2 * s₂ - 6 * β ^ 2 + 2 * s₂ ^ 2 + 4 * s₂ + 1 = 1 - r := by
    dsimp [s₂]; ring_nf; rw [hr_sq]; ring
  rw [gaussGBetaDeriv2_def, hpoly, show -(2 * (1 - r) / β ^ 2) * Real.exp (2 * s₂) + 2 / β ^ 2 =
    (2 / β ^ 2) * ((r - 1) * Real.exp (2 * s₂) + 1) by ring]
  have : 0 < Real.exp (2 * s₂) := Real.exp_pos _; positivity
private lemma pos_of_strictAntiOn_tendsto_zero {f : ℝ → ℝ} {a : ℝ}
    (hanti : StrictAntiOn f (Set.Ici a)) (hlim : Tendsto f atTop (𝓝 0))
    {x : ℝ} (hx : a ≤ x) : 0 < f x := by
  by_contra hle; push Not at hle
  have h1 : f (x + 1) < 0 :=
    (hanti (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (by linarith)) (by linarith)).trans_le hle
  linarith [le_of_tendsto hlim (eventually_atTop.mpr ⟨x + 1, fun y hy ↦
    hanti.antitoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hy⟩)]
private lemma exists_unique_root_of_strictAnti {f : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn f (Set.Ici a)) (hanti : StrictAntiOn f (Set.Ici a)) (ha : 0 < f a)
    (hlim : Tendsto f atTop atBot) :
    ∃ r, a < r ∧ f r = 0 ∧ (∀ x ∈ Set.Ico a r, 0 < f x) ∧ (∀ x ∈ Set.Ioi r, f x < 0) := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_atBot (0 : ℝ)))
  obtain ⟨r, ⟨har, _⟩, hr0⟩ := intermediate_value_Icc' (by linarith [le_max_left (a + 1) M₀])
    (hcont.mono Set.Icc_subset_Ici_self) ⟨(hM₀ (max (a + 1) M₀) (le_max_right _ _)).le, ha.le⟩
  have har' : a < r := lt_of_le_of_ne har fun heq ↦ by rw [← heq] at hr0; linarith
  exact ⟨r, har', hr0,
    fun x hx ↦ by linarith [hanti (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr har) hx.2],
    fun x hx ↦ by linarith [hanti (Set.mem_Ici.mpr har) (Set.mem_Ici.mpr (har.trans hx.le)) hx]⟩
private lemma exists_unique_root_of_peak {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hlim : Tendsto f atTop atBot) {c : ℝ} (hc : 0 ≤ c) (hf0 : 0 ≤ f 0)
    (hc0 : c = 0 → 0 < f 0) (hf'pos : 0 < c → ∀ x ∈ Set.Ioo 0 c, 0 < f' x)
    (hf'neg : ∀ x ∈ Set.Ioi c, f' x < 0) :
    ∃ r, c < r ∧ f r = 0 ∧ (∀ x ∈ Set.Ioo 0 r, 0 < f x) ∧ (∀ x ∈ Set.Ioi r, f x < 0) := by
  have hcont : Continuous f := Differentiable.continuous fun x ↦ (hf x).differentiableAt
  have hfc : 0 < f c ∧ (0 < c → ∀ x ∈ Set.Ioc 0 c, 0 < f x) := by
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · exact ⟨hc0 rfl, fun h ↦ absurd h (lt_irrefl 0)⟩
    · have hmono := strictMonoOn_Icc_hasDeriv hf (hf'pos hcpos)
      exact ⟨hf0.trans_lt (hmono (Set.left_mem_Icc.mpr hc) (Set.right_mem_Icc.mpr hc) hcpos),
        fun _ x hx ↦ hf0.trans_lt (hmono (Set.left_mem_Icc.mpr hc) ⟨hx.1.le, hx.2⟩ hx.1)⟩
  obtain ⟨r, hcr, hr0, hpos_tail, hneg_tail⟩ :=
    exists_unique_root_of_strictAnti hcont.continuousOn (strictAntiOn_Ici_hasDeriv hf hf'neg)
      hfc.1 hlim
  refine ⟨r, hcr, hr0, fun x hx ↦ ?_, hneg_tail⟩
  rcases le_or_gt x c with hxc | hcx
  · rcases eq_or_lt_of_le hc with rfl | hcpos
    · linarith [hx.1]
    · exact hfc.2 hcpos x ⟨hx.1, hxc⟩
  · exact hpos_tail x ⟨hcx.le, hx.2⟩
private lemma exists_two_roots_of_valley_peak {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hlim : Tendsto f atTop atBot) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₁₂ : c₁ < c₂) (hf0 : f 0 ≤ 0)
    (hc0 : c₁ = 0 → f 0 < 0) (hf'neg1 : 0 < c₁ → ∀ x ∈ Set.Ioo 0 c₁, f' x < 0)
    (hf'pos : ∀ x ∈ Set.Ioo c₁ c₂, 0 < f' x) (hf'neg2 : ∀ x ∈ Set.Ioi c₂, f' x < 0)
    (hpeak : 0 < f c₂) :
    ∃ r₁ r₂, c₁ < r₁ ∧ r₁ < c₂ ∧ c₂ < r₂ ∧ f r₁ = 0 ∧ f r₂ = 0 ∧
      (∀ x ∈ Set.Ioo 0 r₁, f x < 0) ∧ (∀ x ∈ Set.Ioo r₁ r₂, 0 < f x) ∧
      (∀ x ∈ Set.Ioi r₂, f x < 0) := by
  have hcont : Continuous f := Differentiable.continuous fun x ↦ (hf x).differentiableAt
  have hfc₁ : f c₁ < 0 ∧ (0 < c₁ → ∀ x ∈ Set.Ioc 0 c₁, f x < 0) := by
    rcases eq_or_lt_of_le hc₁ with rfl | hcpos
    · exact ⟨hc0 rfl, fun h ↦ absurd h (lt_irrefl 0)⟩
    · have hanti1 := strictAntiOn_Icc_hasDeriv hf (hf'neg1 hcpos)
      exact ⟨(hanti1 (Set.left_mem_Icc.mpr hc₁) (Set.right_mem_Icc.mpr hc₁) hcpos).trans_le hf0,
        fun _ x hx ↦ (hanti1 (Set.left_mem_Icc.mpr hc₁) ⟨hx.1.le, hx.2⟩ hx.1).trans_le hf0⟩
  have hmono := strictMonoOn_Icc_hasDeriv hf hf'pos
  obtain ⟨r₁, ⟨hc₁r₁, hr₁c₂⟩, hr₁0⟩ :=
    intermediate_value_Icc hc₁₂.le hcont.continuousOn ⟨hfc₁.1.le, hpeak.le⟩
  have hc₁r₁' : c₁ < r₁ := lt_of_le_of_ne hc₁r₁ fun e ↦ by rw [← e] at hr₁0; linarith [hfc₁.1]
  have hr₁c₂' : r₁ < c₂ := lt_of_le_of_ne hr₁c₂ fun e ↦ by rw [e] at hr₁0; linarith
  obtain ⟨r₂, hc₂r₂, hr₂0, hpos_tail, hneg_tail⟩ := exists_unique_root_of_strictAnti
    hcont.continuousOn (strictAntiOn_Ici_hasDeriv hf hf'neg2) hpeak hlim
  refine ⟨r₁, r₂, hc₁r₁', hr₁c₂', hc₂r₂, hr₁0, hr₂0, ?_, ?_, hneg_tail⟩
  · intro x hx; rcases le_or_gt x c₁ with hxc₁ | hc₁x
    · rcases eq_or_lt_of_le hc₁ with rfl | hcpos
      · linarith [hx.1]
      · exact hfc₁.2 hcpos x ⟨hx.1, hxc₁⟩
    · linarith [hmono ⟨hc₁x.le, hx.2.le.trans hr₁c₂⟩ ⟨hc₁r₁, hr₁c₂⟩ hx.2]
  · intro x hx; rcases le_or_gt x c₂ with hxc₂ | hc₂x
    · linarith [hmono ⟨hc₁r₁, hr₁c₂⟩ ⟨hc₁r₁.trans hx.1.le, hxc₂⟩ hx.1]
    · exact hpos_tail x ⟨hc₂x.le, hx.2⟩
private lemma peak_pos_of_exists_pos {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₁₂ : c₁ < c₂) (hf0 : f 0 ≤ 0)
    (hf'neg1 : 0 < c₁ → ∀ x ∈ Set.Ioo 0 c₁, f' x < 0)
    (hf'pos : ∀ x ∈ Set.Ioo c₁ c₂, 0 < f' x) (hf'neg2 : ∀ x ∈ Set.Ioi c₂, f' x < 0)
    (hex : ∃ x > 0, 0 < f x) : 0 < f c₂ := by
  obtain ⟨x, hx0, hfx⟩ := hex
  rcases le_or_gt x c₁ with hxc₁ | hc₁x
  · rcases eq_or_lt_of_le hc₁ with rfl | hcpos
    · linarith
    · linarith [(strictAntiOn_Icc_hasDeriv hf (hf'neg1 hcpos))
        (Set.left_mem_Icc.mpr hc₁) ⟨hx0.le, hxc₁⟩ hx0]
  · rcases le_or_gt x c₂ with hxc₂ | hc₂x
    · exact hfx.trans_le ((strictMonoOn_Icc_hasDeriv hf hf'pos).monotoneOn
        ⟨hc₁x.le, hxc₂⟩ (Set.right_mem_Icc.mpr hc₁₂.le) hxc₂)
    · exact hfx.trans_le ((strictAntiOn_Ici_hasDeriv hf hf'neg2).antitoneOn
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hc₂x.le) hc₂x.le)
private lemma deriv_three_sign_of_g {β θ : ℝ} (hβ : 0 < β) :
    (0 < deriv^[3] (gaussF (-β) β) θ ↔ 0 < gaussGBeta β (β * θ)) ∧
    (deriv^[3] (gaussF (-β) β) θ < 0 ↔ gaussGBeta β (β * θ) < 0) ∧
    (deriv^[3] (gaussF (-β) β) θ = 0 ↔ gaussGBeta β (β * θ) = 0) := by
  have h3 := deriv_three_gaussF_neg_self_div hβ.ne' (β * θ)
  rw [mul_div_cancel_left₀ θ hβ.ne'] at h3
  have : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < (1 / √(2 * π)) * Real.exp (-(β ^ 2 + θ ^ 2) / 2) * Real.exp (-(β * θ)) := by
    positivity
  rw [h3]
  exact ⟨mul_pos_iff_of_pos_left hc, ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc h⟩,
    ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hc.ne', fun h ↦ by rw [h, mul_zero]⟩⟩
private lemma uniq_zero_of_neg_pos {f : ℝ → ℝ} {r : ℝ} (hr : f r = 0)
    (hneg : ∀ x ∈ Set.Ioo 0 r, f x < 0) (hpos : ∀ x ∈ Set.Ioi r, 0 < f x) :
    ∀ x : ℝ, 0 < x → (f x = 0 ↔ x = r) := fun x hx ↦
  ⟨fun h ↦ by rcases lt_trichotomy x r with h1 | rfl | h1 <;>
    [linarith [hneg x ⟨hx, h1⟩]; rfl; linarith [hpos x h1]], fun e ↦ e ▸ hr⟩
private lemma gaussF_deriv2_unique_root_of_tail {β a b : ℝ} (hab : a < b)
    (ha : deriv^[2] (gaussF (-β) β) a < 0)
    (hmono : StrictMonoOn (deriv^[2] (gaussF (-β) β)) (Set.Icc a b))
    (hanti : StrictAntiOn (deriv^[2] (gaussF (-β) β)) (Set.Ici b)) :
    ∃ α₁, a < α₁ ∧ α₁ < b ∧ deriv^[2] (gaussF (-β) β) α₁ = 0 ∧
      (∀ θ ∈ Set.Ico a α₁, deriv^[2] (gaussF (-β) β) θ < 0) ∧
      (∀ θ ∈ Set.Ioi α₁, 0 < deriv^[2] (gaussF (-β) β) θ) := by
  have hcont : Continuous (deriv^[2] (gaussF (-β) β)) :=
    Differentiable.continuous fun t ↦ (hasDerivAt_deriv_two_gaussF_neg_self β t).differentiableAt
  have htail : ∀ θ ∈ Set.Ici b, 0 < deriv^[2] (gaussF (-β) β) θ := fun θ hθ ↦
    pos_of_strictAntiOn_tendsto_zero hanti (tendsto_deriv_two_gaussF_neg_self_atTop β) hθ
  obtain ⟨α₁, ⟨haα, hαb⟩, hα0⟩ :=
    intermediate_value_Icc hab.le hcont.continuousOn ⟨ha.le, (htail b le_rfl).le⟩
  have haα' : a < α₁ := lt_of_le_of_ne haα fun heq ↦ by rw [← heq] at hα0; linarith
  have hαb' : α₁ < b := lt_of_le_of_ne hαb fun heq ↦ by rw [heq] at hα0; linarith [htail b le_rfl]
  refine ⟨α₁, haα', hαb', hα0,
    fun θ hθ ↦ by linarith [hmono ⟨hθ.1, hθ.2.le.trans hαb⟩ ⟨haα, hαb⟩ hθ.2], fun θ hθ ↦ ?_⟩
  rcases le_or_gt θ b with hθb | hbθ
  · linarith [hmono ⟨haα, hαb⟩ ⟨haα.trans hθ.le, hθb⟩ hθ]
  · exact htail θ hbθ.le

/-- For `0 < β ≤ √3`, `deriv^[3] (gaussF (-β) β)` has a unique positive zero `θ₁`, is strictly
positive on `(0, θ₁)` and strictly negative on `(θ₁, ∞)`, while `deriv^[2] (gaussF (-β) β)` has a
unique positive zero `α₁ < θ₁`. -/
theorem lemmaFthird_le_sqrt_three {β : ℝ} (hβ : 0 < β) (hβ3 : β ≤ √3) :
    ∃ θ₁ α₁ : ℝ, 0 < α₁ ∧ α₁ < θ₁ ∧ deriv^[3] (gaussF (-β) β) θ₁ = 0 ∧
      (∀ θ : ℝ, 0 < θ → (deriv^[3] (gaussF (-β) β) θ = 0 ↔ θ = θ₁)) ∧
      (∀ θ ∈ Set.Ioo 0 θ₁, 0 < deriv^[3] (gaussF (-β) β) θ) ∧
      (∀ θ ∈ Set.Ioi θ₁, deriv^[3] (gaussF (-β) β) θ < 0) ∧
      deriv^[4] (gaussF (-β) β) θ₁ < 0 ∧
      StrictMonoOn (deriv^[2] (gaussF (-β) β)) (Set.Icc 0 θ₁) ∧
      StrictAntiOn (deriv^[2] (gaussF (-β) β)) (Set.Ici θ₁) ∧
      deriv^[2] (gaussF (-β) β) α₁ = 0 ∧
      (∀ θ : ℝ, 0 < θ → (deriv^[2] (gaussF (-β) β) θ = 0 ↔ θ = α₁)) ∧
      (∀ θ ∈ Set.Ioo 0 α₁, deriv^[2] (gaussF (-β) β) θ < 0) ∧
      (∀ θ ∈ Set.Ioi α₁, 0 < deriv^[2] (gaussF (-β) β) θ) := by
  have hβ2_le : β ^ 2 ≤ 3 := by
    have h1 := pow_le_pow_left₀ hβ.le hβ3 2; rwa [Real.sq_sqrt (by norm_num)] at h1
  set r : ℝ := √(4 * β ^ 2 + 3)
  set s₁ : ℝ := (2 * β ^ 2 - 3 - r) / 2; set s₂ : ℝ := (2 * β ^ 2 - 3 + r) / 2
  obtain ⟨_, hs3_pos, hs3_neg2⟩ := gaussGBetaDeriv3_sign hβ
  have hs₁_neg : s₁ < 0 := by
    have : 0 < r := Real.sqrt_pos.mpr (by positivity)
    by_cases hlin : 2 * β ^ 2 - 3 ≤ 0
    · dsimp [s₁]; linarith
    · have : (2 * β ^ 2 - 3) ^ 2 < r ^ 2 := by rw [Real.sq_sqrt (by positivity)]; nlinarith
      dsimp [s₁]; nlinarith
  have hc0 : max 0 s₂ = 0 → 0 < gaussGBetaDeriv2 β 0 := fun hm ↦ by
    have hs₂ : s₂ ≤ 0 := max_eq_left_iff.mp hm
    have : β ^ 2 < 3 := lt_of_le_of_ne hβ2_le fun heq ↦ by
      have : 0 < s₂ := by dsimp [s₂, r]; rw [heq]; positivity
      linarith
    rw [gaussGBetaDeriv2_zero hβ.ne']; linarith
  obtain ⟨s₄, hs₄_gt, _, hpos2, hneg2⟩ := exists_unique_root_of_peak
    (hasDerivAt_gaussGBetaDeriv2 hβ.ne') (tendsto_gaussGBetaDeriv2_atTop hβ) (le_max_left 0 s₂)
    (by rw [gaussGBetaDeriv2_zero hβ.ne']; linarith) hc0
    (fun _ s hs ↦ hs3_pos s (hs₁_neg.trans hs.1)
      (by rcases le_or_gt s₂ 0 with h | h <;> [dsimp [s₂] at h; dsimp [s₂] at h ⊢] <;>
        [linarith [max_eq_left h, hs.2]; linarith [max_eq_right h.le, hs.2]]))
    (fun s hs ↦ hs3_neg2 s ((le_max_right 0 s₂).trans_lt hs))
  have hs₄_pos : 0 < s₄ := (le_max_left 0 s₂).trans_lt hs₄_gt
  obtain ⟨s₆, hs₆_gt, _, hpos1, hneg1⟩ := exists_unique_root_of_peak
    (hasDerivAt_gaussGBetaDeriv hβ.ne') (tendsto_gaussGBetaDeriv_atTop hβ) hs₄_pos.le
    (by rw [gaussGBetaDeriv_zero hβ.ne']; linarith) (fun h ↦ absurd h hs₄_pos.ne')
    (fun _ ↦ hpos2) hneg2
  have hs₆_pos : 0 < s₆ := hs₄_pos.trans hs₆_gt
  obtain ⟨s₈, hs₈_gt, hs₈_root, hpos0, hneg0⟩ := exists_unique_root_of_peak
    (hasDerivAt_gaussGBeta hβ.ne') (tendsto_gaussGBeta_atTop hβ) hs₆_pos.le (gaussGBeta_zero β).ge
    (fun h ↦ absurd h hs₆_pos.ne') (fun _ ↦ hpos1) hneg1
  set θ₁ : ℝ := s₈ / β; have hθ₁_pos : 0 < θ₁ := div_pos (hs₆_pos.trans hs₈_gt) hβ
  have hθ₁_root : deriv^[3] (gaussF (-β) β) θ₁ = 0 :=
    (deriv_three_sign_of_g hβ).2.2.mpr (by rw [mul_div_cancel₀ s₈ hβ.ne']; exact hs₈_root)
  have h3_pos : ∀ θ ∈ Set.Ioo 0 θ₁, 0 < deriv^[3] (gaussF (-β) β) θ := fun θ hθ ↦
    (deriv_three_sign_of_g hβ).1.mpr (hpos0 (β * θ) ⟨mul_pos hβ hθ.1, (lt_div_iff₀' hβ).mp hθ.2⟩)
  have h3_neg : ∀ θ ∈ Set.Ioi θ₁, deriv^[3] (gaussF (-β) β) θ < 0 := fun θ hθ ↦
    (deriv_three_sign_of_g hβ).2.1.mpr (hneg0 (β * θ) ((div_lt_iff₀' hβ).mp hθ))
  have h3_uniq : ∀ θ : ℝ, 0 < θ → (deriv^[3] (gaussF (-β) β) θ = 0 ↔ θ = θ₁) := fun θ hθ ↦
    ⟨fun h0 ↦ by rcases lt_trichotomy θ θ₁ with h | rfl | h <;>
      [linarith [h3_pos θ ⟨hθ, h⟩]; rfl; linarith [h3_neg θ h]], fun e ↦ e ▸ hθ₁_root⟩
  have h4_neg : deriv^[4] (gaussF (-β) β) θ₁ < 0 := by
    rw [show θ₁ = s₈ / β from rfl, deriv_four_gaussF_neg_self_div_of_root hβ hs₈_root]
    have : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
    exact mul_neg_of_pos_of_neg (by positivity) (hneg1 s₈ hs₈_gt)
  have hmono2 := strictMonoOn_Icc_hasDeriv (fun t ↦ (hasDerivAt_gaussF_chain β t).2.2.1) h3_pos
  have hanti2 := strictAntiOn_Ici_hasDeriv (fun t ↦ (hasDerivAt_gaussF_chain β t).2.2.1) h3_neg
  obtain ⟨α₁, hα₁_pos, hα₁_lt, hα₁_root, h2_neg_Ico, h2_pos_Ioi⟩ :=
    gaussF_deriv2_unique_root_of_tail hθ₁_pos (deriv_two_gaussF_neg_self_zero_neg hβ) hmono2 hanti2
  exact ⟨θ₁, α₁, hα₁_pos, hα₁_lt, hθ₁_root, h3_uniq, h3_pos, h3_neg, h4_neg, hmono2, hanti2,
    hα₁_root, uniq_zero_of_neg_pos hα₁_root (fun θ hθ ↦ h2_neg_Ico θ ⟨hθ.1.le, hθ.2⟩) h2_pos_Ioi,
    fun θ hθ ↦ h2_neg_Ico θ ⟨hθ.1.le, hθ.2⟩, h2_pos_Ioi⟩

/-- Compiled erratum refutation: for every `0 < β ≤ √3`, any positive zeros `α₁` of
`deriv^[2] (gaussF (-β) β)` and `θ₁` of `deriv^[3] (gaussF (-β) β)` satisfy `α₁ < θ₁`. -/
theorem lemmaFthird_alpha1_lt_theta1 {β α₁ θ₁ : ℝ} (hβ : 0 < β) (hβ3 : β ≤ √3)
    (hα₁ : 0 < α₁) (hθ₁ : 0 < θ₁) (h2 : deriv^[2] (gaussF (-β) β) α₁ = 0)
    (h3 : deriv^[3] (gaussF (-β) β) θ₁ = 0) : α₁ < θ₁ := by
  obtain ⟨_, _, _, hlt, _, h3u, _, _, _, _, _, _, h2u, _, _⟩ := lemmaFthird_le_sqrt_three hβ hβ3
  rw [(h2u α₁ hα₁).mp h2, (h3u θ₁ hθ₁).mp h3]; exact hlt

/-- Concrete witness `β = 1` disproving `α₁ > θ₁` in the second bullet of the third-derivative
lemma. -/
theorem lemmaFthird_counterexample_one :
    0 < (1 : ℝ) ∧ 1 ≤ √3 ∧ ∃ α₁ θ₁, 0 < α₁ ∧ 0 < θ₁ ∧
      deriv^[2] (gaussF (-1) 1) α₁ = 0 ∧ deriv^[3] (gaussF (-1) 1) θ₁ = 0 ∧
      α₁ < θ₁ ∧ ¬ (θ₁ < α₁) := by
  have h13 : (1 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  obtain ⟨θ₁, α₁, hα₁, hlt, h3, _, _, _, _, _, _, h2, _, _, _⟩ :=
    lemmaFthird_le_sqrt_three one_pos h13
  exact ⟨one_pos, h13, α₁, θ₁, hα₁, hα₁.trans hlt, h2, h3, hlt, not_lt.mpr hlt.le⟩

/-- For `β > √3`, `deriv^[3] (gaussF (-β) β)` has two positive zeros `0 < θ₁ < θ₂`, while
`deriv^[2] (gaussF (-β) β)` has a unique positive zero `α₁ ∈ (θ₁, θ₂)`. -/
theorem lemmaFthird_gt_sqrt_three {β : ℝ} (hβ3 : √3 < β) :
    ∃ θ₁ θ₂ α₁ : ℝ, 0 < θ₁ ∧ θ₁ < α₁ ∧ α₁ < θ₂ ∧
      deriv^[3] (gaussF (-β) β) θ₁ = 0 ∧ deriv^[3] (gaussF (-β) β) θ₂ = 0 ∧
      (∀ θ : ℝ, 0 < θ → (deriv^[3] (gaussF (-β) β) θ = 0 ↔ θ = θ₁ ∨ θ = θ₂)) ∧
      (∀ θ ∈ Set.Ioo 0 θ₁, deriv^[3] (gaussF (-β) β) θ < 0) ∧
      (∀ θ ∈ Set.Ioo θ₁ θ₂, 0 < deriv^[3] (gaussF (-β) β) θ) ∧
      (∀ θ ∈ Set.Ioi θ₂, deriv^[3] (gaussF (-β) β) θ < 0) ∧
      0 < deriv^[4] (gaussF (-β) β) θ₁ ∧ deriv^[4] (gaussF (-β) β) θ₂ < 0 ∧
      StrictAntiOn (deriv^[2] (gaussF (-β) β)) (Set.Icc 0 θ₁) ∧
      StrictMonoOn (deriv^[2] (gaussF (-β) β)) (Set.Icc θ₁ θ₂) ∧
      StrictAntiOn (deriv^[2] (gaussF (-β) β)) (Set.Ici θ₂) ∧
      deriv^[2] (gaussF (-β) β) α₁ = 0 ∧
      (∀ θ : ℝ, 0 < θ → (deriv^[2] (gaussF (-β) β) θ = 0 ↔ θ = α₁)) ∧
      (∀ θ ∈ Set.Ioo 0 α₁, deriv^[2] (gaussF (-β) β) θ < 0) ∧
      (∀ θ ∈ Set.Ioi α₁, 0 < deriv^[2] (gaussF (-β) β) θ) := by
  have hβ : 0 < β := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hβ3
  have hβ2_gt : 3 < β ^ 2 := by
    have h1 := pow_lt_pow_left₀ hβ3 (Real.sqrt_nonneg 3) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by norm_num)] at h1
  set s₁ : ℝ := (2 * β ^ 2 - 3 - √(4 * β ^ 2 + 3)) / 2
  set s₂ : ℝ := (2 * β ^ 2 - 3 + √(4 * β ^ 2 + 3)) / 2
  obtain ⟨hs3_neg1, hs3_pos, hs3_neg2⟩ := gaussGBetaDeriv3_sign hβ
  have hrpos : 0 < √(4 * β ^ 2 + 3) := Real.sqrt_pos.mpr (by positivity)
  have hs₁₂ : s₁ < s₂ := by dsimp [s₁, s₂]; linarith
  have hs₂_pos : 0 < s₂ := by dsimp [s₂]; linarith
  have h2_0_neg : gaussGBetaDeriv2 β 0 < 0 := by rw [gaussGBetaDeriv2_zero hβ.ne']; linarith
  have h1_0_neg : gaussGBetaDeriv β 0 < 0 := by rw [gaussGBetaDeriv_zero hβ.ne']; linarith
  obtain ⟨s₃, s₄, hs₃_gt, hs₃_lt, hs₄_gt, _, _, h2_neg1, h2_pos, h2_neg2⟩ :=
    exists_two_roots_of_valley_peak (hasDerivAt_gaussGBetaDeriv2 hβ.ne')
      (tendsto_gaussGBetaDeriv2_atTop hβ) (le_max_left 0 s₁) (max_lt hs₂_pos hs₁₂) h2_0_neg.le
      (fun _ ↦ h2_0_neg)
      (fun _ s hs ↦ hs3_neg1 s
        (by rcases le_or_gt s₁ 0 with h1 | h1 <;> [dsimp [s₁] at h1; dsimp [s₁] at h1 ⊢] <;>
          [linarith [max_eq_left h1, hs.1]; linarith [max_eq_right h1.le, hs.2]]))
      (fun s hs ↦ hs3_pos s ((le_max_right 0 s₁).trans_lt hs.1) hs.2)
      hs3_neg2 (gaussGBetaDeriv2_at_s2_pos hβ)
  have hs₃_pos : 0 < s₃ := (le_max_left 0 s₁).trans_lt hs₃_gt
  have hs₃₄ : s₃ < s₄ := hs₃_lt.trans hs₄_gt
  have hex_g : ∃ s > 0, 0 < gaussGBeta β s :=
    let ⟨θ, hθ, h3⟩ := exists_pos_deriv_three_gaussF_neg_self_pos hβ
    ⟨β * θ, mul_pos hβ hθ, (deriv_three_sign_of_g hβ).1.mp h3⟩
  have hex_g' : ∃ s > 0, 0 < gaussGBetaDeriv β s := by
    by_contra hle; push Not at hle
    have hanti := antitoneOn_of_deriv_nonpos (convex_Ici 0) (Differentiable.continuous fun t ↦
      (hasDerivAt_gaussGBeta hβ.ne' t).differentiableAt).continuousOn (fun t _ ↦
      (hasDerivAt_gaussGBeta hβ.ne' t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hasDerivAt_gaussGBeta hβ.ne' t).deriv]; exact hle t ht
    obtain ⟨s, hs, _⟩ := hex_g
    linarith [hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs.le, gaussGBeta_zero β]
  have hs₄_peak := peak_pos_of_exists_pos (hasDerivAt_gaussGBetaDeriv hβ.ne') hs₃_pos.le hs₃₄
    h1_0_neg.le (fun _ ↦ h2_neg1) h2_pos h2_neg2 hex_g'
  obtain ⟨s₅, s₆, hs₅_gt, hs₅_lt, hs₆_gt, _, _, h1_neg1, h1_pos, h1_neg2⟩ :=
    exists_two_roots_of_valley_peak (hasDerivAt_gaussGBetaDeriv hβ.ne')
      (tendsto_gaussGBetaDeriv_atTop hβ) hs₃_pos.le hs₃₄ h1_0_neg.le (fun h ↦ absurd h hs₃_pos.ne')
      (fun _ ↦ h2_neg1) h2_pos h2_neg2 hs₄_peak
  have hs₅_pos : 0 < s₅ := hs₃_pos.trans hs₅_gt; have hs₅₆ : s₅ < s₆ := hs₅_lt.trans hs₆_gt
  have hs₆_peak := peak_pos_of_exists_pos (hasDerivAt_gaussGBeta hβ.ne') hs₅_pos.le hs₅₆
    (gaussGBeta_zero β).le (fun _ ↦ h1_neg1) h1_pos h1_neg2 hex_g
  obtain ⟨s₇, s₈, hs₇_gt, hs₇_lt, hs₈_gt, hs₇_root, hs₈_root, h0_neg1, h0_pos, h0_neg2⟩ :=
    exists_two_roots_of_valley_peak (hasDerivAt_gaussGBeta hβ.ne')
      (tendsto_gaussGBeta_atTop hβ) hs₅_pos.le hs₅₆ (gaussGBeta_zero β).le
      (fun h ↦ absurd h hs₅_pos.ne') (fun _ ↦ h1_neg1) h1_pos h1_neg2 hs₆_peak
  set θ₁ : ℝ := s₇ / β; set θ₂ : ℝ := s₈ / β
  have hθ₁_pos : 0 < θ₁ := div_pos (hs₅_pos.trans hs₇_gt) hβ
  have hθ₁₂ : θ₁ < θ₂ := div_lt_div_of_pos_right (hs₇_lt.trans hs₈_gt) hβ
  have hθ₁_root : deriv^[3] (gaussF (-β) β) θ₁ = 0 :=
    (deriv_three_sign_of_g hβ).2.2.mpr (by rw [mul_div_cancel₀ s₇ hβ.ne']; exact hs₇_root)
  have hθ₂_root : deriv^[3] (gaussF (-β) β) θ₂ = 0 :=
    (deriv_three_sign_of_g hβ).2.2.mpr (by rw [mul_div_cancel₀ s₈ hβ.ne']; exact hs₈_root)
  have h3_neg1 : ∀ θ ∈ Set.Ioo 0 θ₁, deriv^[3] (gaussF (-β) β) θ < 0 := fun θ hθ ↦
    (deriv_three_sign_of_g hβ).2.1.mpr
      (h0_neg1 (β * θ) ⟨mul_pos hβ hθ.1, (lt_div_iff₀' hβ).mp hθ.2⟩)
  have h3_pos : ∀ θ ∈ Set.Ioo θ₁ θ₂, 0 < deriv^[3] (gaussF (-β) β) θ := fun θ hθ ↦
    (deriv_three_sign_of_g hβ).1.mpr
      (h0_pos (β * θ) ⟨(div_lt_iff₀' hβ).mp hθ.1, (lt_div_iff₀' hβ).mp hθ.2⟩)
  have h3_neg2 : ∀ θ ∈ Set.Ioi θ₂, deriv^[3] (gaussF (-β) β) θ < 0 := fun θ hθ ↦
    (deriv_three_sign_of_g hβ).2.1.mpr (h0_neg2 (β * θ) ((div_lt_iff₀' hβ).mp hθ))
  have h3_uniq : ∀ θ : ℝ, 0 < θ → (deriv^[3] (gaussF (-β) β) θ = 0 ↔ θ = θ₁ ∨ θ = θ₂) :=
    fun θ hθ ↦ ⟨fun _ ↦ by
      rcases lt_trichotomy θ θ₁ with h1 | rfl | h1
      · linarith [h3_neg1 θ ⟨hθ, h1⟩]
      · exact Or.inl rfl
      · rcases lt_trichotomy θ θ₂ with h2 | rfl | h2
        · linarith [h3_pos θ ⟨h1, h2⟩]
        · exact Or.inr rfl
        · linarith [h3_neg2 θ h2],
      fun h ↦ h.elim (fun e ↦ e ▸ hθ₁_root) fun e ↦ e ▸ hθ₂_root⟩
  have h4_θ₁ : 0 < deriv^[4] (gaussF (-β) β) θ₁ := by
    rw [show θ₁ = s₇ / β from rfl, deriv_four_gaussF_neg_self_div_of_root hβ hs₇_root]
    have : 0 < gaussGBetaDeriv β s₇ := h1_pos s₇ ⟨hs₇_gt, hs₇_lt⟩
    have : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity); positivity
  have h4_θ₂ : deriv^[4] (gaussF (-β) β) θ₂ < 0 := by
    rw [show θ₂ = s₈ / β from rfl, deriv_four_gaussF_neg_self_div_of_root hβ hs₈_root]
    have : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
    exact mul_neg_of_pos_of_neg (by positivity) (h1_neg2 s₈ hs₈_gt)
  have hanti1 := strictAntiOn_Icc_hasDeriv (fun t ↦ (hasDerivAt_gaussF_chain β t).2.2.1) h3_neg1
  have hmono := strictMonoOn_Icc_hasDeriv (fun t ↦ (hasDerivAt_gaussF_chain β t).2.2.1) h3_pos
  have hanti2 := strictAntiOn_Ici_hasDeriv (fun t ↦ (hasDerivAt_gaussF_chain β t).2.2.1) h3_neg2
  have h2_neg_Ioc : ∀ θ ∈ Set.Ioc 0 θ₁, deriv^[2] (gaussF (-β) β) θ < 0 := fun θ hθ ↦
    (hanti1 (Set.left_mem_Icc.mpr hθ₁_pos.le) ⟨hθ.1.le, hθ.2⟩ hθ.1).trans
      (deriv_two_gaussF_neg_self_zero_neg hβ)
  obtain ⟨α₁, hθ₁_α₁, hα₁_θ₂, hα₁_root, h2_neg_Ico, h2_pos_Ioi⟩ :=
    gaussF_deriv2_unique_root_of_tail hθ₁₂ (h2_neg_Ioc θ₁ ⟨hθ₁_pos, le_rfl⟩) hmono hanti2
  have h2_neg_Ioo : ∀ θ ∈ Set.Ioo 0 α₁, deriv^[2] (gaussF (-β) β) θ < 0 := fun θ hθ ↦
    (le_or_gt θ θ₁).elim (fun h ↦ h2_neg_Ioc θ ⟨hθ.1, h⟩) fun h ↦ h2_neg_Ico θ ⟨h.le, hθ.2⟩
  exact ⟨θ₁, θ₂, α₁, hθ₁_pos, hθ₁_α₁, hα₁_θ₂, hθ₁_root, hθ₂_root, h3_uniq, h3_neg1, h3_pos,
    h3_neg2, h4_θ₁, h4_θ₂, hanti1, hmono, hanti2, hα₁_root,
    uniq_zero_of_neg_pos hα₁_root h2_neg_Ioo h2_pos_Ioi, h2_neg_Ioo, h2_pos_Ioi⟩
end LemmaFthird

/-! ### 3. Numerator `Z_β`, Small-`θ` Sign, and Sufficient Condition (`SuffCond1`) -/

section ZAndSuffCond1
/-- Numerator polynomial `Z_β(θ)` of `h''_{-β, β}(θ)`. -/
noncomputable def gaussZ (β θ : ℝ) : ℝ :=
  gaussF (-β) β θ ^ 2 * deriv^[3] (gaussF (-β) β) θ -
    3 * gaussF (-β) β θ * deriv (gaussF (-β) β) θ * deriv^[2] (gaussF (-β) β) θ +
    2 * deriv (gaussF (-β) β) θ ^ 3
/-- Definitional unfolding of `gaussZ`. -/
theorem gaussZ_def (β θ : ℝ) : gaussZ β θ =
    gaussF (-β) β θ ^ 2 * deriv^[3] (gaussF (-β) β) θ -
      3 * gaussF (-β) β θ * deriv (gaussF (-β) β) θ * deriv^[2] (gaussF (-β) β) θ +
      2 * deriv (gaussF (-β) β) θ ^ 3 := rfl
/-- Vanishing of `gaussZ β` at `0`. -/
@[simp] theorem gaussZ_zero (β : ℝ) : gaussZ β 0 = 0 := by
  have h3 : deriv^[3] (gaussF (-β) β) 0 = 0 := by
    rw [gaussF_neg_self_deriv_three, deriv_gaussF_neg_self_zero]; ring
  simp [gaussZ_def, h3]
private lemma deriv_gaussh_neg_self_eq {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    deriv (gaussh (-β) β) θ =
      (gaussF (-β) β θ * deriv^[2] (gaussF (-β) β) θ - deriv (gaussF (-β) β) θ ^ 2) /
        gaussF (-β) β θ ^ 2 := by
  have hFne : gaussF (-β) β θ ≠ 0 := gaussF_ne_zero (by linarith) θ
  have hg : gaussh (-β) β = fun t : ℝ ↦ deriv (gaussF (-β) β) t / gaussF (-β) β t := by
    ext t; rw [gaussh_def, (hasDerivAt_gaussF (-β) β t).deriv]
  obtain ⟨hF, hF', _, _⟩ := hasDerivAt_gaussF_chain β θ
  rw [hg, (hF'.fun_div hF hFne).deriv]; ring

/-- Second derivative of `gaussh (-β) β` expressed via `gaussZ β`. -/
theorem deriv_two_gaussh_neg_self {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    deriv^[2] (gaussh (-β) β) θ = gaussZ β θ / gaussF (-β) β θ ^ 3 := by
  have hFne : gaussF (-β) β θ ≠ 0 := gaussF_ne_zero (by linarith) θ
  have heq : deriv (gaussh (-β) β) = fun t : ℝ ↦
      (gaussF (-β) β t * deriv^[2] (gaussF (-β) β) t - deriv (gaussF (-β) β) t ^ 2) /
        gaussF (-β) β t ^ 2 := funext (deriv_gaussh_neg_self_eq hβ)
  obtain ⟨hF, hF', hF'', _⟩ := hasDerivAt_gaussF_chain β θ
  have hquot := ((hF.fun_mul hF'').fun_sub (hF'.fun_pow 2)).fun_div (hF.fun_pow 2)
    (pow_ne_zero 2 hFne)
  rw [Function.iterate_succ_apply' deriv 1, Function.iterate_one, heq, hquot.deriv, gaussZ_def]
  field_simp [hFne]; ring

/-- Derivative of `gaussZ β` with respect to `θ`. -/
theorem hasDerivAt_gaussZ (β θ : ℝ) :
    HasDerivAt (gaussZ β)
      (gaussF (-β) β θ ^ 2 * deriv^[4] (gaussF (-β) β) θ -
        gaussF (-β) β θ * deriv (gaussF (-β) β) θ * deriv^[3] (gaussF (-β) β) θ -
        3 * gaussF (-β) β θ * deriv^[2] (gaussF (-β) β) θ ^ 2 +
        3 * deriv (gaussF (-β) β) θ ^ 2 * deriv^[2] (gaussF (-β) β) θ) θ := by
  rw [funext (gaussZ_def β)]
  obtain ⟨hF, hF', hF'', hF'''⟩ := hasDerivAt_gaussF_chain β θ
  exact (((hF.fun_pow 2).fun_mul hF''').fun_sub
    (((hF.const_mul 3).fun_mul hF').fun_mul hF'')).fun_add
    ((hF'.fun_pow 3).const_mul 2) |>.congr_deriv (by ring)

/-- Derivative of `gaussZ β` at `0`. -/
theorem hasDerivAt_gaussZ_zero (β : ℝ) :
    HasDerivAt (gaussZ β)
      (-2 * β * gaussianPDFReal 0 1 β * gaussF (-β) β 0 *
        ((β ^ 2 - 3) * gaussF (-β) β 0 + 6 * β * gaussianPDFReal 0 1 β)) 0 := by
  have h2_0 : deriv^[2] (gaussF (-β) β) 0 = -2 * β * gaussianPDFReal 0 1 β := by
    rw [deriv_two_gaussF_neg_self_zero, TauCeti.Probability.gaussianPDFReal_zero_one,
      show -(β ^ 2 / 2) = -β ^ 2 / 2 by ring]; ring
  have h4_0 : deriv^[4] (gaussF (-β) β) 0 = (β ^ 2 - 3) * deriv^[2] (gaussF (-β) β) 0 := by
    rw [gaussF_neg_self_deriv_four]; ring
  refine (hasDerivAt_gaussZ β 0).congr_deriv ?_; rw [deriv_gaussF_neg_self_zero, h4_0, h2_0]; ring

/-- Pointwise derivative value `deriv (gaussZ β) 0`. -/
theorem deriv_gaussZ_zero (β : ℝ) :
    deriv (gaussZ β) 0 = -2 * β * gaussianPDFReal 0 1 β * gaussF (-β) β 0 *
      ((β ^ 2 - 3) * gaussF (-β) β 0 + 6 * β * gaussianPDFReal 0 1 β) :=
  (hasDerivAt_gaussZ_zero β).deriv

/-- Strict negativity of `deriv (gaussZ β) 0` for all `β > 0`. -/
theorem deriv_gaussZ_zero_neg {β : ℝ} (hβ : 0 < β) : deriv (gaussZ β) 0 < 0 := by
  rw [deriv_gaussZ_zero]; have hF0 : 0 < gaussF (-β) β 0 := gaussF_pos (by linarith) 0
  have hφ0 : 0 < gaussianPDFReal 0 1 β := gaussianPDFReal_pos 0 1 β one_ne_zero
  have hlead : 0 < 2 * β * gaussianPDFReal 0 1 β * gaussF (-β) β 0 := by positivity
  have hinner : 0 < (β ^ 2 - 3) * gaussF (-β) β 0 + 6 * β * gaussianPDFReal 0 1 β := by
    by_cases hβ3 : 3 ≤ β ^ 2
    · linarith [mul_nonneg (sub_nonneg.mpr hβ3) hF0.le,
        show 0 < 6 * β * gaussianPDFReal 0 1 β by positivity]
    · push Not at hβ3; set s : ℝ := √(2 * π)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hpi2 : π = s ^ 2 / 2 := by linarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * π)]
      let f₁ : ℝ → ℝ := fun t ↦ 6 * t / (π * (t ^ 2 - 3)) * Real.exp (-t ^ 2 / 2) +
        2 / s * (2 * cdf (gaussianReal 0 1) t - 1)
      have hf₁0 : f₁ 0 = 0 := by simp [f₁, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      have hf₁_deriv : ∀ t ∈ Set.Icc 0 β, HasDerivAt f₁
          (-(4 * t ^ 4 * Real.exp (-t ^ 2 / 2) / (π * (t ^ 2 - 3) ^ 2))) t := fun t ht ↦ by
        have ht2 : t ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
        have ht3 : t ^ 2 - 3 ≠ 0 := by linarith
        have hden : π * (t ^ 2 - 3) ≠ 0 := mul_ne_zero Real.pi_ne_zero ht3
        have hpoly : HasDerivAt (fun x : ℝ ↦ π * (x ^ 2 - 3)) (2 * π * t) t :=
          (((hasDerivAt_pow 2 t).sub_const 3).const_mul π).congr_deriv (by ring)
        have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t :=
          (((hasDerivAt_pow 2 t).fun_neg.div_const 2).exp).congr_deriv (by ring)
        have hcdf := ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).const_mul
          2).sub_const 1
        refine (((((hasDerivAt_id' t).const_mul 6).fun_div hpoly hden).fun_mul hexp).fun_add
          (hcdf.const_mul (2 / s))).congr_deriv ?_
        rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(t ^ 2 / 2) = -t ^ 2 / 2 by ring]
        change _ / (π * (t ^ 2 - 3)) ^ 2 * _ + _ + 2 / s * (2 * (s⁻¹ * _)) = _
        field_simp [ht3, Real.pi_ne_zero, hs_pos.ne']; rw [hpi2]; ring
      have hanti : StrictAntiOn f₁ (Set.Icc 0 β) := strictAntiOn_of_deriv_neg (convex_Icc 0 β)
        (fun t ht ↦ (hf₁_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hf₁_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
          have : 0 < t := ht.1; have : t ^ 2 < 3 := by nlinarith [ht.2]
          have : 0 < (t ^ 2 - 3) ^ 2 := sq_pos_of_ne_zero (by linarith)
          have : 0 < Real.exp (-t ^ 2 / 2) := Real.exp_pos _
          linarith [show 0 < 4 * t ^ 4 * Real.exp (-t ^ 2 / 2) / (π * (t ^ 2 - 3) ^ 2) by
            positivity]
      have hf₁_neg : f₁ β < 0 := by
        simpa [hf₁0] using hanti (Set.left_mem_Icc.mpr hβ.le) (Set.right_mem_Icc.mpr hβ.le) hβ
      have hid : (β ^ 2 - 3) * f₁ β =
          (2 / s) * ((β ^ 2 - 3) * gaussF (-β) β 0 + 6 * β * gaussianPDFReal 0 1 β) := by
        dsimp [f₁]; rw [gaussF_zero, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
          TauCeti.Probability.gaussianPDFReal_zero_one, show -(β ^ 2 / 2) = -β ^ 2 / 2 by ring]
        change (β ^ 2 - 3) * (6 * β / (π * (β ^ 2 - 3)) * _ + 2 / s * _) =
          2 / s * ((β ^ 2 - 3) * _ + 6 * β * (s⁻¹ * _))
        field_simp [show β ^ 2 - 3 ≠ 0 by linarith, Real.pi_ne_zero, hs_pos.ne']; rw [hpi2]; ring
      exact pos_of_mul_pos_right (hid ▸ mul_pos_of_neg_of_neg (sub_neg.mpr hβ3) hf₁_neg)
        (by positivity)
  nlinarith

/-- Existence of a positive point `θ₀ > 0` where `gaussZ β θ₀ < 0`. -/
theorem exists_pos_gaussZ_neg {β : ℝ} (hβ : 0 < β) :
    ∃ θ₀, 0 < θ₀ ∧ gaussZ β θ₀ < 0 := by
  have hd := (hasDerivAt_gaussZ_zero β).tendsto_slope; rw [← deriv_gaussZ_zero] at hd
  have hgt : Tendsto (fun θ : ℝ ↦ (gaussZ β θ - gaussZ β 0) / (θ - 0))
      (𝓝[>] 0) (𝓝 (deriv (gaussZ β) 0)) :=
    (hd.mono_left (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from
      fun _ hx ↦ hx.ne'))).congr fun _ ↦ slope_def_field _ _ _
  have hs : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨θ₀, hθ₀_pos, hq⟩ :=
    (hs.and (hgt.eventually (Iio_mem_nhds (deriv_gaussZ_zero_neg hβ)))).exists
  rw [gaussZ_zero, sub_zero, sub_zero] at hq
  exact ⟨θ₀, hθ₀_pos, (div_lt_iff₀ hθ₀_pos).mp hq |>.trans_eq (zero_mul _)⟩

/-- If `gaussZ β` has no positive zeros, then `gaussZ β θ < 0` for all `θ > 0`. -/
theorem gaussSuffCond1 {β : ℝ} (hβ : 0 < β) (hnez : ∀ θ : ℝ, 0 < θ → gaussZ β θ ≠ 0) :
    ∀ θ : ℝ, 0 < θ → gaussZ β θ < 0 := by
  intro θ _; obtain ⟨θ₀, _, hZ₀⟩ := exists_pos_gaussZ_neg hβ
  by_contra hle; push Not at hle
  have hcont : Continuous (gaussZ β) :=
    Differentiable.continuous fun t ↦ (hasDerivAt_gaussZ β t).differentiableAt
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_uIcc (a := θ₀) (b := θ) hcont.continuousOn
    (Set.Icc_subset_uIcc ⟨hZ₀.le, hle⟩)
  exact hnez c (by rcases Set.mem_uIcc.mp hc_mem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith) hc_eq
end ZAndSuffCond1

/-! ### 4. Discriminant Positivity, Monotone Branches, and Strict Concavity of `gaussh` -/

section ConcavityMain
/-- Quadratic coefficient `a_β(θ) = F'''_{-β, β}(θ)` in `Z_β(θ)`. -/
noncomputable def gaussA3 (β θ : ℝ) : ℝ := deriv^[3] (gaussF (-β) β) θ
/-- Definitional unfolding of `gaussA3`. -/
theorem gaussA3_def (β θ : ℝ) : gaussA3 β θ = deriv^[3] (gaussF (-β) β) θ := rfl

/-- Linear coefficient `b_β(θ) = -3 F'_{-β, β}(θ) F''_{-β, β}(θ)` in `Z_β(θ)`. -/
noncomputable def gaussB3 (β θ : ℝ) : ℝ :=
  -3 * deriv (gaussF (-β) β) θ * deriv^[2] (gaussF (-β) β) θ
/-- Definitional unfolding of `gaussB3`. -/
theorem gaussB3_def (β θ : ℝ) :
    gaussB3 β θ = -3 * deriv (gaussF (-β) β) θ * deriv^[2] (gaussF (-β) β) θ := rfl

/-- Constant coefficient `c_β(θ) = 2 (F'_{-β, β}(θ))^3` in `Z_β(θ)`. -/
noncomputable def gaussC3 (β θ : ℝ) : ℝ := 2 * deriv (gaussF (-β) β) θ ^ 3
/-- Definitional unfolding of `gaussC3`. -/
theorem gaussC3_def (β θ : ℝ) : gaussC3 β θ = 2 * deriv (gaussF (-β) β) θ ^ 3 := rfl

/-- Discriminant `b_β(θ)^2 - 4 a_β(θ) c_β(θ)` of `Z_β(θ)` as a quadratic in `F_{-β, β}(θ)`. -/
noncomputable def gaussDisc (β θ : ℝ) : ℝ :=
  gaussB3 β θ ^ 2 - 4 * gaussA3 β θ * gaussC3 β θ
/-- Definitional unfolding of `gaussDisc`. -/
theorem gaussDisc_def (β θ : ℝ) :
    gaussDisc β θ = gaussB3 β θ ^ 2 - 4 * gaussA3 β θ * gaussC3 β θ := rfl

/-- Quadratic expansion of `gaussZ β θ` in `gaussF (-β) β θ`. -/
theorem gaussZ_eq_quadratic (β θ : ℝ) : gaussZ β θ =
    gaussA3 β θ * gaussF (-β) β θ ^ 2 + gaussB3 β θ * gaussF (-β) β θ + gaussC3 β θ := by
  rw [gaussZ_def, gaussA3_def, gaussB3_def, gaussC3_def]; ring

/-- Strict positivity of `gaussDisc β θ` for all `0 < β` and `0 < θ`. -/
theorem gaussDisc_pos {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) : 0 < gaussDisc β θ := by
  rw [gaussDisc_def, gaussA3_def, gaussB3_def, gaussC3_def]
  set c : ℝ := 2 / √(2 * π) * Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2); set s : ℝ := β * θ
  have hc2 : Real.cosh s ^ 2 = Real.sinh s ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq s]
  have hmul : β ^ 2 * ((-3 * deriv (gaussF (-β) β) θ * deriv^[2] (gaussF (-β) β) θ) ^ 2 -
      4 * deriv^[3] (gaussF (-β) β) θ * (2 * deriv (gaussF (-β) β) θ ^ 3)) =
      c ^ 4 * Real.sinh s ^ 2 * ((s * Real.sinh s - β ^ 2 * Real.cosh s) ^ 2 +
        8 * β ^ 4 + 8 * β ^ 2 * Real.sinh s ^ 2) := by
    rw [deriv_gaussF_neg_self, deriv_two_gaussF_neg_self, deriv_three_gaussF_neg_self]
    dsimp [c, s]; ring_nf; rw [show Real.cosh (β * θ) ^ 2 = Real.sinh (β * θ) ^ 2 + 1 from hc2]
    ring
  have : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have : 0 < c := by dsimp [c]; positivity
  have : 0 < Real.sinh s := Real.sinh_pos_iff.mpr (mul_pos hβ hθ)
  have : 0 < (s * Real.sinh s - β ^ 2 * Real.cosh s) ^ 2 + 8 * β ^ 4 +
      8 * β ^ 2 * Real.sinh s ^ 2 := by
    nlinarith [sq_nonneg (s * Real.sinh s - β ^ 2 * Real.cosh s), sq_nonneg (Real.sinh s),
      pow_pos hβ 4]
  exact pos_of_mul_pos_right (by rw [hmul]; positivity) (sq_nonneg β)

/-- Upper quadratic root branch `T_{β, +}(θ)`. -/
noncomputable def gaussTPlus (β θ : ℝ) : ℝ :=
  (-gaussB3 β θ + √(gaussDisc β θ)) / (2 * gaussA3 β θ) - gaussF (-β) β θ
/-- Definitional unfolding of `gaussTPlus`. -/
theorem gaussTPlus_def (β θ : ℝ) : gaussTPlus β θ =
    (-gaussB3 β θ + √(gaussDisc β θ)) / (2 * gaussA3 β θ) - gaussF (-β) β θ := rfl

/-- Lower quadratic root branch `T_{β, -}(θ)`. -/
noncomputable def gaussTMinus (β θ : ℝ) : ℝ :=
  (-gaussB3 β θ - √(gaussDisc β θ)) / (2 * gaussA3 β θ) - gaussF (-β) β θ
/-- Definitional unfolding of `gaussTMinus`. -/
theorem gaussTMinus_def (β θ : ℝ) : gaussTMinus β θ =
    (-gaussB3 β θ - √(gaussDisc β θ)) / (2 * gaussA3 β θ) - gaussF (-β) β θ := rfl

/-- Rationalized upper root branch `U_+(θ)`, continuous across roots of `gaussA3 β` where
`gaussB3 > 0`. -/
noncomputable def gaussUPlus (β θ : ℝ) : ℝ :=
  -(2 * gaussC3 β θ) / (gaussB3 β θ + √(gaussDisc β θ)) - gaussF (-β) β θ
/-- Definitional unfolding of `gaussUPlus`. -/
theorem gaussUPlus_def (β θ : ℝ) : gaussUPlus β θ =
    -(2 * gaussC3 β θ) / (gaussB3 β θ + √(gaussDisc β θ)) - gaussF (-β) β θ := rfl

/-- Rationalized lower root branch `U_-(θ)`, continuous across roots of `gaussA3 β` where
`gaussB3 < 0`. -/
noncomputable def gaussUMinus (β θ : ℝ) : ℝ :=
  2 * gaussC3 β θ / (-gaussB3 β θ + √(gaussDisc β θ)) - gaussF (-β) β θ
/-- Definitional unfolding of `gaussUMinus`. -/
theorem gaussUMinus_def (β θ : ℝ) : gaussUMinus β θ =
    2 * gaussC3 β θ / (-gaussB3 β θ + √(gaussDisc β θ)) - gaussF (-β) β θ := rfl

/-- Agreement `gaussTPlus β θ = gaussUPlus β θ` when `gaussA3 β θ ≠ 0` and
`gaussB3 β θ + √(gaussDisc β θ) ≠ 0`. -/
theorem gaussTPlus_eq_gaussUPlus {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (ha : gaussA3 β θ ≠ 0)
    (hden : gaussB3 β θ + √(gaussDisc β θ) ≠ 0) : gaussTPlus β θ = gaussUPlus β θ := by
  rw [gaussTPlus_def, gaussUPlus_def]
  have hd2 : √(gaussDisc β θ) ^ 2 = gaussDisc β θ := Real.sq_sqrt (gaussDisc_pos hβ hθ).le
  field_simp [ha, hden]; ring_nf; rw [hd2, gaussDisc_def]; ring

/-- Agreement `gaussTMinus β θ = gaussUMinus β θ` when `gaussA3 β θ ≠ 0` and
`-gaussB3 β θ + √(gaussDisc β θ) ≠ 0`. -/
theorem gaussTMinus_eq_gaussUMinus {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (ha : gaussA3 β θ ≠ 0)
    (hden : -gaussB3 β θ + √(gaussDisc β θ) ≠ 0) : gaussTMinus β θ = gaussUMinus β θ := by
  rw [gaussTMinus_def, gaussUMinus_def]
  have hd2 : √(gaussDisc β θ) ^ 2 = gaussDisc β θ := Real.sq_sqrt (gaussDisc_pos hβ hθ).le
  field_simp [ha, hden]; ring_nf; rw [hd2, gaussDisc_def]; ring
private lemma gaussZ_eq_mul_T_branches {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (ha : gaussA3 β θ ≠ 0) :
    gaussZ β θ = gaussA3 β θ * gaussTPlus β θ * gaussTMinus β θ := by
  rw [gaussZ_eq_quadratic, gaussTPlus_def, gaussTMinus_def]
  have hd2 : √(gaussDisc β θ) ^ 2 = gaussDisc β θ := Real.sq_sqrt (gaussDisc_pos hβ hθ).le
  field_simp [ha]; ring_nf; rw [hd2, gaussDisc_def]; ring
private lemma gaussUPlus_at_root {β θ : ℝ} (ha : gaussA3 β θ = 0) (hb : 0 < gaussB3 β θ) :
    gaussUPlus β θ = -gaussZ β θ / gaussB3 β θ := by
  have hdisc : gaussDisc β θ = gaussB3 β θ ^ 2 := by rw [gaussDisc_def, ha]; ring
  rw [gaussUPlus_def, gaussZ_eq_quadratic, ha, hdisc, Real.sqrt_sq hb.le]; field_simp [hb.ne']; ring
private lemma gaussUMinus_at_root {β θ : ℝ} (ha : gaussA3 β θ = 0) (hb : gaussB3 β θ < 0) :
    gaussUMinus β θ = -gaussZ β θ / gaussB3 β θ := by
  have hdisc : gaussDisc β θ = (-gaussB3 β θ) ^ 2 := by rw [gaussDisc_def, ha]; ring
  rw [gaussUMinus_def, gaussZ_eq_quadratic, ha, hdisc, Real.sqrt_sq (neg_pos.mpr hb).le]
  field_simp [hb.ne]; ring
private noncomputable def gaussB3Deriv (β θ : ℝ) : ℝ :=
  -3 * deriv^[2] (gaussF (-β) β) θ ^ 2 - 3 * deriv (gaussF (-β) β) θ * gaussA3 β θ
private noncomputable def gaussC3Deriv (β θ : ℝ) : ℝ :=
  6 * deriv (gaussF (-β) β) θ ^ 2 * deriv^[2] (gaussF (-β) β) θ
private noncomputable def gaussPrad (β θ : ℝ) : ℝ :=
  -gaussB3Deriv β θ * gaussA3 β θ + gaussB3 β θ * deriv^[4] (gaussF (-β) β) θ -
    2 * gaussA3 β θ ^ 2 * deriv (gaussF (-β) β) θ
private noncomputable def gaussPrat (β θ : ℝ) : ℝ :=
  gaussA3 β θ * gaussB3 β θ * gaussB3Deriv β θ - 2 * gaussA3 β θ ^ 2 * gaussC3Deriv β θ -
    deriv^[4] (gaussF (-β) β) θ * gaussB3 β θ ^ 2 +
    2 * gaussA3 β θ * deriv^[4] (gaussF (-β) β) θ * gaussC3 β θ
private lemma hasDerivAt_gaussA3 (β θ : ℝ) :
    HasDerivAt (gaussA3 β) (deriv^[4] (gaussF (-β) β) θ) θ := by
  rw [funext (gaussA3_def β)]; exact (hasDerivAt_gaussF_chain β θ).2.2.2
private lemma hasDerivAt_gaussB3 (β θ : ℝ) : HasDerivAt (gaussB3 β) (gaussB3Deriv β θ) θ := by
  rw [funext (gaussB3_def β), gaussB3Deriv, gaussA3_def]
  obtain ⟨_, h1, h2, _⟩ := hasDerivAt_gaussF_chain β θ
  exact ((h1.const_mul (-3)).fun_mul h2).congr_deriv (by ring)
private lemma hasDerivAt_gaussC3 (β θ : ℝ) : HasDerivAt (gaussC3 β) (gaussC3Deriv β θ) θ := by
  rw [funext (gaussC3_def β), gaussC3Deriv]
  exact (((hasDerivAt_gaussF_chain β θ).2.1.fun_pow 3).const_mul 2).congr_deriv (by ring)
private lemma continuous_gaussABCD (β : ℝ) :
    Continuous (gaussA3 β) ∧ Continuous (gaussB3 β) ∧ Continuous (gaussC3 β) ∧
      Continuous (gaussDisc β) ∧ Continuous (gaussF (-β) β) :=
  let hA := Differentiable.continuous fun t ↦ (hasDerivAt_gaussA3 β t).differentiableAt
  let hB := Differentiable.continuous fun t ↦ (hasDerivAt_gaussB3 β t).differentiableAt
  let hC := Differentiable.continuous fun t ↦ (hasDerivAt_gaussC3 β t).differentiableAt
  ⟨hA, hB, hC, by rw [funext (gaussDisc_def β)]; fun_prop,
   Differentiable.continuous fun t ↦ (hasDerivAt_gaussF (-β) β t).differentiableAt⟩
private lemma hasDerivAt_gaussT_pm (σ : ℝ) {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (ha : gaussA3 β θ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (-gaussB3 β t + σ * √(gaussDisc β t)) / (2 * gaussA3 β t) -
        gaussF (-β) β t)
      ((gaussPrad β θ * √(gaussDisc β θ) + σ * gaussPrat β θ) /
        (2 * gaussA3 β θ ^ 2 * √(gaussDisc β θ))) θ := by
  have hdisc : HasDerivAt (gaussDisc β) (2 * gaussB3 β θ * gaussB3Deriv β θ -
      4 * (deriv^[4] (gaussF (-β) β) θ * gaussC3 β θ + gaussA3 β θ * gaussC3Deriv β θ)) θ := by
    rw [show gaussDisc β = fun t ↦ gaussB3 β t * gaussB3 β t - 4 * (gaussA3 β t * gaussC3 β t)
      from funext fun t ↦ by rw [gaussDisc_def]; ring]
    exact (((hasDerivAt_gaussB3 β θ).fun_mul (hasDerivAt_gaussB3 β θ)).fun_sub
      (((hasDerivAt_gaussA3 β θ).fun_mul (hasDerivAt_gaussC3 β θ)).const_mul 4)).congr_deriv
      (by ring)
  have hnum := (hasDerivAt_gaussB3 β θ).fun_neg.fun_add
    ((hdisc.sqrt (gaussDisc_pos hβ hθ).ne').const_mul σ)
  refine ((hnum.fun_div ((hasDerivAt_gaussA3 β θ).const_mul 2) (mul_ne_zero two_ne_zero ha)).fun_sub
    (hasDerivAt_gaussF_chain β θ).1).congr_deriv ?_
  set d : ℝ := √(gaussDisc β θ)
  have hd2 : d ^ 2 = gaussDisc β θ := Real.sq_sqrt (gaussDisc_pos hβ hθ).le
  have hd0 : d ≠ 0 := (Real.sqrt_pos.mpr (gaussDisc_pos hβ hθ)).ne'
  field_simp [ha, hd0]; ring_nf; rw [hd2, gaussDisc_def, gaussPrad, gaussPrat]; ring
private lemma gaussPrad_sq_identity (β θ : ℝ) :
    gaussPrad β θ ^ 2 * gaussDisc β θ - gaussPrat β θ ^ 2 =
      -8 * gaussA3 β θ ^ 2 * deriv (gaussF (-β) β) θ ^ 3 * gaussS β θ := by
  have hdd : deriv (deriv (gaussF (-β) β)) θ = deriv^[2] (gaussF (-β) β) θ := by
    rw [Function.iterate_succ_apply' deriv 1, Function.iterate_one]
  rw [gaussPrad, gaussPrat, gaussDisc_def, gaussB3Deriv, gaussC3Deriv, gaussB3_def, gaussC3_def,
    gaussA3_def, gaussS_def, gaussSPoly_def, gaussF_neg_self_deriv_four,
      gaussF_neg_self_deriv_three]
  set f2 : ℝ := deriv^[2] (gaussF (-β) β) θ
  rw [show deriv (deriv (gaussF (-β) β)) θ = f2 from hdd]; ring
private lemma deriv_gaussF_pow3_neg {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) :
    deriv (gaussF (-β) β) θ ^ 3 < 0 := by
  have hf1 := deriv_gaussF_neg_self_neg hβ hθ
  rw [show deriv (gaussF (-β) β) θ ^ 3 = deriv (gaussF (-β) β) θ * deriv (gaussF (-β) β) θ ^ 2
    by ring]
  exact mul_neg_of_neg_of_pos hf1 (sq_pos_of_ne_zero hf1.ne)
private lemma gaussC3_neg {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) : gaussC3 β θ < 0 := by
  rw [gaussC3_def]; exact mul_neg_of_pos_of_neg two_pos (deriv_gaussF_pow3_neg hβ hθ)
private lemma gaussB3_pos_of_deriv2_pos {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (h2 : 0 < deriv^[2] (gaussF (-β) β) θ) : 0 < gaussB3 β θ := by
  rw [gaussB3_def]; nlinarith [deriv_gaussF_neg_self_neg hβ hθ]
private lemma gaussB3_neg_of_deriv2_neg {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (h2 : deriv^[2] (gaussF (-β) β) θ < 0) : gaussB3 β θ < 0 := by
  rw [gaussB3_def]; nlinarith [deriv_gaussF_neg_self_neg hβ hθ]
private lemma gaussPrad_neg {β : ℝ} (hβ : 0 < β)
    (hS : ∀ θ : ℝ, 0 < θ → 0 < gaussS β θ) {θ : ℝ} (hθ : 0 < θ) : gaussPrad β θ < 0 := by
  obtain ⟨hA, _, _, _, _⟩ := continuous_gaussABCD β
  have h1 := Differentiable.continuous fun t ↦ (hasDerivAt_gaussF_chain β t).2.1.differentiableAt
  have h2 := Differentiable.continuous fun t ↦ (hasDerivAt_gaussF_chain β t).2.2.1.differentiableAt
  have h4 : Continuous (deriv^[4] (gaussF (-β) β)) := by
    rw [funext (gaussF_neg_self_deriv_four β)]
    exact (((continuous_const.mul continuous_id).neg.mul hA).sub
      ((((continuous_pow 2).add continuous_const).sub continuous_const).mul h2)).sub
      ((continuous_const.mul continuous_id).mul h1)
  have hcont : Continuous (gaussPrad β) := by
    change Continuous fun t ↦
      -(-3 * deriv^[2] (gaussF (-β) β) t ^ 2 - 3 * deriv (gaussF (-β) β) t * gaussA3 β t) *
        gaussA3 β t + gaussB3 β t * deriv^[4] (gaussF (-β) β) t -
        2 * gaussA3 β t ^ 2 * deriv (gaussF (-β) β) t
    fun_prop
  have hroots : (∀ t, 0 < t → gaussA3 β t = 0 → gaussB3 β t ≠ 0 ∧ deriv^[4] (gaussF (-β) β) t ≠ 0)
      ∧ ∃ t₁, 0 < t₁ ∧ gaussA3 β t₁ = 0 ∧
        gaussB3 β t₁ * deriv^[4] (gaussF (-β) β) t₁ < 0 := by
    by_cases hβ3 : β ≤ √3
    · obtain ⟨θ₁, α₁, hα₁, hlt, h3, h3u, _, _, h4_neg, _, _, _, _, _, h2_pos⟩ :=
        lemmaFthird_le_sqrt_three hβ hβ3
      have hb := gaussB3_pos_of_deriv2_pos hβ (hα₁.trans hlt) (h2_pos θ₁ hlt)
      exact ⟨fun t ht ha ↦ by rw [(h3u t ht).mp ha]; exact ⟨hb.ne', h4_neg.ne⟩,
        θ₁, hα₁.trans hlt, h3, mul_neg_of_pos_of_neg hb h4_neg⟩
    · obtain ⟨θ₁, θ₂, α₁, hθ₁, hθ₁α₁, hα₁θ₂, h3, _, h3u, _, _, _, h4_θ₁, h4_θ₂, _, _, _, _, _,
          h2_neg, h2_pos⟩ := lemmaFthird_gt_sqrt_three (not_le.mp hβ3)
      have hb1 := gaussB3_neg_of_deriv2_neg hβ hθ₁ (h2_neg θ₁ ⟨hθ₁, hθ₁α₁⟩)
      have hb2 := gaussB3_pos_of_deriv2_pos hβ (hθ₁.trans (hθ₁α₁.trans hα₁θ₂)) (h2_pos θ₂ hα₁θ₂)
      exact ⟨fun t ht ha ↦ by
          rcases (h3u t ht).mp ha with rfl | rfl
          · exact ⟨hb1.ne, h4_θ₁.ne'⟩
          · exact ⟨hb2.ne', h4_θ₂.ne⟩,
        θ₁, hθ₁, h3, mul_neg_of_neg_of_pos hb1 h4_θ₁⟩
  obtain ⟨t₁, _, ha₁, _⟩ := hroots.2
  have hpt₁ : gaussPrad β t₁ < 0 := by
    rwa [show gaussPrad β t₁ = gaussB3 β t₁ * deriv^[4] (gaussF (-β) β) t₁ by
      rw [gaussPrad, ha₁]; ring]
  by_contra hle; push Not at hle
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_uIcc (a := t₁) (b := θ) hcont.continuousOn
    (Set.Icc_subset_uIcc ⟨hpt₁.le, hle⟩)
  have hc : 0 < c := by rcases Set.mem_uIcc.mp hc_mem with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  by_cases ha : gaussA3 β c = 0
  · obtain ⟨hb, h4c⟩ := hroots.1 c hc ha
    exact mul_ne_zero hb h4c (by rw [gaussPrad, ha] at hc_eq; ring_nf at hc_eq ⊢; exact hc_eq)
  · have hid := gaussPrad_sq_identity β c
    rw [hc_eq, zero_pow two_ne_zero, zero_mul, zero_sub] at hid
    have hrhs : 0 < -8 * gaussA3 β c ^ 2 * deriv (gaussF (-β) β) c ^ 3 * gaussS β c :=
      mul_pos (mul_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero ha])
        (deriv_gaussF_pow3_neg hβ hc)) (hS c hc)
    linarith [sq_nonneg (gaussPrat β c)]
private lemma deriv_gaussT_branches_neg {β : ℝ} (hβ : 0 < β)
    (hS : ∀ θ : ℝ, 0 < θ → 0 < gaussS β θ) {θ : ℝ} (hθ : 0 < θ) (ha : gaussA3 β θ ≠ 0) :
    deriv (gaussTPlus β) θ < 0 ∧ deriv (gaussTMinus β) θ < 0 := by
  have hprad := gaussPrad_neg hβ hS hθ; have hdisc_pos := gaussDisc_pos hβ hθ
  have hsq_pos : 0 < √(gaussDisc β θ) := Real.sqrt_pos.mpr hdisc_pos
  have hrhs : 0 < -8 * gaussA3 β θ ^ 2 * deriv (gaussF (-β) β) θ ^ 3 * gaussS β θ :=
    mul_pos (mul_pos_of_neg_of_neg (by nlinarith [sq_pos_of_ne_zero ha])
      (deriv_gaussF_pow3_neg hβ hθ)) (hS θ hθ)
  have hsq_lt : gaussPrat β θ ^ 2 < (-gaussPrad β θ * √(gaussDisc β θ)) ^ 2 := by
    rw [mul_pow, neg_sq, Real.sq_sqrt hdisc_pos.le]; linarith [gaussPrad_sq_identity β θ]
  rcases abs_lt_of_sq_lt_sq' hsq_lt (mul_nonneg (neg_pos.mpr hprad).le hsq_pos.le) with ⟨h1, h2⟩
  have hden : 0 < 2 * gaussA3 β θ ^ 2 * √(gaussDisc β θ) := by positivity
  have hp : deriv (gaussTPlus β) θ = (gaussPrad β θ * √(gaussDisc β θ) + 1 * gaussPrat β θ) /
      (2 * gaussA3 β θ ^ 2 * √(gaussDisc β θ)) := by
    rw [funext (gaussTPlus_def β)]
    simpa only [one_mul] using (hasDerivAt_gaussT_pm 1 hβ hθ ha).deriv
  have hm : deriv (gaussTMinus β) θ = (gaussPrad β θ * √(gaussDisc β θ) + (-1) * gaussPrat β θ) /
      (2 * gaussA3 β θ ^ 2 * √(gaussDisc β θ)) := by
    rw [funext (gaussTMinus_def β)]
    simpa only [neg_one_mul, ← sub_eq_add_neg] using (hasDerivAt_gaussT_pm (-1) hβ hθ ha).deriv
  rw [hp, hm]
  exact ⟨div_neg_of_neg_of_pos (by linarith) hden, div_neg_of_neg_of_pos (by linarith) hden⟩
private lemma tendsto_gaussT_branches_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (gaussTPlus β) atTop (𝓝 0) ∧ Tendsto (gaussTMinus β) atTop (𝓝 0) := by
  have hcosh_le : ∀ θ : ℝ, 1 / β ≤ θ → Real.cosh (β * θ) ≤ 2 * Real.sinh (β * θ) := fun θ hθ ↦ by
    have h1 : 1 ≤ β * θ := (div_le_iff₀' hβ).mp hθ
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 := Real.exp_le_exp.mpr (show (1 : ℝ) + 1 ≤ 2 * (β * θ) by linarith)
    rw [Real.exp_add] at h2; have : 3 ≤ Real.exp (2 * (β * θ)) := by nlinarith
    have : Real.exp (2 * (β * θ)) * Real.exp (-(β * θ)) = Real.exp (β * θ) := by
      rw [← Real.exp_add]; congr 1; ring
    have : 0 < Real.exp (-(β * θ)) := Real.exp_pos _; rw [Real.cosh_eq, Real.sinh_eq]; nlinarith
  set K : ℝ := max (1 / β) (max (2 * β) (max 1 (4 * β + √(2 * (1 + β ^ 2)) + 4 * β + 2)))
  have hbound : ∀ (σ : ℝ), |σ| ≤ 1 → ∀ θ : ℝ, K ≤ θ →
      |(-gaussB3 β θ + σ * √(gaussDisc β θ)) / (2 * gaussA3 β θ) - gaussF (-β) β θ| ≤
        12 * (-deriv (gaussF (-β) β) θ) / θ + |gaussF (-β) β θ| := by
    intro σ hσ θ hθ
    have hθ1 : 1 / β ≤ θ := (le_max_left _ _).trans hθ
    have hθ2β : 2 * β ≤ θ := ((le_max_left _ _).trans (le_max_right _ _)).trans hθ
    have hθ_big : 4 * β + √(2 * (1 + β ^ 2)) + 4 * β + 2 ≤ θ :=
      ((le_max_right _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hθ
    have hθ_pos : 0 < θ := by linarith [Real.sqrt_nonneg (2 * (1 + β ^ 2))]
    have hf1_neg := deriv_gaussF_neg_self_neg hβ hθ_pos
    set f1 := -deriv (gaussF (-β) β) θ; have hf1_pos : 0 < f1 := neg_pos.mpr hf1_neg
    set c := 2 / √(2 * π) * Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2)
    have hc_nn : 0 ≤ c := by
      have : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity); dsimp [c]; positivity
    have hf1_eq : f1 = c * Real.sinh (β * θ) := by dsimp [f1, c]; rw [deriv_gaussF_neg_self]; ring
    have hc_le : c * Real.cosh (β * θ) ≤ 2 * f1 := by rw [hf1_eq]; nlinarith [hcosh_le θ hθ1]
    have hf2_abs : |deriv^[2] (gaussF (-β) β) θ| ≤ 2 * θ * f1 := by
      rw [deriv_two_gaussF_neg_self, show 2 / √(2 * π) * Real.exp (-θ ^ 2 / 2 - β ^ 2 / 2) *
        (θ * Real.sinh (β * θ) - β * Real.cosh (β * θ)) = θ * f1 - β * (c * Real.cosh (β * θ))
        by rw [hf1_eq]; ring]
      have : f1 ≤ c * Real.cosh (β * θ) := by rw [hf1_eq]; nlinarith [Real.sinh_lt_cosh (β * θ)]
      rw [abs_le]; constructor <;> nlinarith
    have ha_neg : gaussA3 β θ ≤ -(θ ^ 2 / 2 * f1) := by
      rw [gaussA3_def, deriv_three_gaussF_neg_self, show 2 / √(2 * π) * Real.exp (-θ ^ 2 / 2 -
          β ^ 2 / 2) * ((1 - β ^ 2 - θ ^ 2) * Real.sinh (β * θ) + 2 * β * θ * Real.cosh (β * θ)) =
          -(θ ^ 2 + β ^ 2 - 1) * f1 + 2 * β * θ * (c * Real.cosh (β * θ)) by rw [hf1_eq]; ring]
      have hquad : 2 * (1 + β ^ 2) ≤ θ ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (by linarith : √(2 * (1 + β ^ 2)) ≤ θ) 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hpoly : θ ^ 2 / 2 ≤ θ ^ 2 + β ^ 2 - 1 - 4 * β * θ := by
        nlinarith [Real.sqrt_nonneg (2 * (1 + β ^ 2))]
      nlinarith [mul_le_mul_of_nonneg_left hc_le (by positivity : 0 ≤ 2 * β * θ)]
    have ha_strict_neg : gaussA3 β θ < 0 := by linarith [show 0 < θ ^ 2 / 2 * f1 by positivity]
    have ha_abs : θ ^ 2 / 2 * f1 ≤ |gaussA3 β θ| := by rw [abs_of_neg ha_strict_neg]; linarith
    have h4ac : 0 < 4 * gaussA3 β θ * gaussC3 β θ := mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (by norm_num) ha_strict_neg) (gaussC3_neg hβ hθ_pos)
    have hsqrt_le : √(gaussDisc β θ) ≤ |gaussB3 β θ| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by rw [gaussDisc_def]; linarith)
    have hb_abs : |gaussB3 β θ| ≤ 6 * θ * f1 ^ 2 := by
      rw [gaussB3_def, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_neg hf1_neg]; nlinarith
    have hnum : |-gaussB3 β θ + σ * √(gaussDisc β θ)| ≤ 2 * |gaussB3 β θ| :=
      (abs_add_le _ _).trans <| by
        rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith [Real.sqrt_nonneg (gaussDisc β θ)]
    have hfrac : |(-gaussB3 β θ + σ * √(gaussDisc β θ)) / (2 * gaussA3 β θ)| ≤ 12 * f1 / θ := by
      rw [abs_div, abs_mul 2, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
      calc _ ≤ (12 * θ * f1 ^ 2) / (θ ^ 2 * f1) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
        _ = 12 * f1 / θ := by field_simp [hθ_pos.ne', hf1_pos.ne']
    exact (abs_sub _ _).trans (by linarith)
  have hlim_rhs : Tendsto
      (fun θ : ℝ ↦ 12 * (-deriv (gaussF (-β) β) θ) / θ + |gaussF (-β) β θ|) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (((tendsto_deriv_gaussF_neg_self_atTop β).neg.const_mul 12).mul tendsto_inv_atTop_zero).add
        (tendsto_gaussF_neg_self_atTop β).abs
  exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨K, fun θ hθ ↦ by
      rw [Real.norm_eq_abs, gaussTPlus_def]; simpa only [one_mul] using
        hbound 1 (by norm_num) θ hθ⟩) hlim_rhs),
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨K, fun θ hθ ↦ by
        rw [Real.norm_eq_abs, gaussTMinus_def, sub_eq_add_neg (-gaussB3 β θ)]
        simpa only [neg_one_mul] using hbound (-1) (by norm_num) θ hθ⟩) hlim_rhs)⟩
private lemma add_sqrt_disc_pos_of_a_pos {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (ha : 0 < gaussA3 β θ) :
    0 < gaussB3 β θ + √(gaussDisc β θ) ∧ 0 < -gaussB3 β θ + √(gaussDisc β θ) := by
  have hc := gaussC3_neg hβ hθ
  have hlt : |gaussB3 β θ| < √(gaussDisc β θ) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _)
      (by rw [gaussDisc_def]; nlinarith)
  exact ⟨by linarith [neg_le_abs (gaussB3 β θ)], by linarith [le_abs_self (gaussB3 β θ)]⟩
private lemma strictAntiOn_glue {f : ℝ → ℝ} {a b : ℝ} (hanti1 : StrictAntiOn f (Set.Ioc a b))
    (hanti2 : StrictAntiOn f (Set.Ici b)) (hab : a < b) : StrictAntiOn f (Set.Ioi a) := by
  intro x hx y hy hxy; rcases le_or_gt x b with hxb | hbx
  · rcases le_or_gt y b with hyb | hby
    · exact hanti1 ⟨hx, hxb⟩ ⟨hy, hyb⟩ hxy
    · exact (hanti2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hby.le) hby).trans_le
        (hanti1.antitoneOn ⟨hx, hxb⟩ ⟨hab, le_rfl⟩ hxb)
  · exact hanti2 (Set.mem_Ici.mpr hbx.le) (Set.mem_Ici.mpr (hbx.trans hxy).le) hxy
private lemma strictAntiOn_of_eq_branch {f g : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hcont : ContinuousOn g D) (heq : ∀ θ ∈ interior D, g =ᶠ[𝓝 θ] f ∧ deriv f θ < 0) :
    StrictAntiOn g D :=
  strictAntiOn_of_deriv_neg hD hcont fun θ hθ ↦ by rcases heq θ hθ with ⟨hf, hd⟩; rwa [hf.deriv_eq]
private lemma gaussUPlus_pos_on_Ioi {β θa θb : ℝ} (hβ : 0 < β)
    (hS : ∀ θ : ℝ, 0 < θ → 0 < gaussS β θ) (hθa : 0 ≤ θa) (hab : θa < θb)
    (hden : ∀ θ ∈ Set.Ioi θa, 0 < gaussB3 β θ + √(gaussDisc β θ))
    (hne : ∀ θ ∈ Set.Ioi θa, θ ≠ θb → gaussA3 β θ ≠ 0)
    (hlim : Tendsto (gaussTPlus β) atTop (𝓝 0)) : ∀ θ ∈ Set.Ioi θa, 0 < gaussUPlus β θ := by
  obtain ⟨_, hcontB, hcontC, hcontD, hcontF⟩ := continuous_gaussABCD β
  have hUcont : ContinuousOn (gaussUPlus β) (Set.Ioi θa) := by
    rw [funext (gaussUPlus_def β)]
    exact ((hcontC.continuousOn (s := Set.Ioi θa)).const_mul 2 |>.neg.div
      ((hcontB.add hcontD.sqrt).continuousOn)
      fun θ (hθ : θ ∈ Set.Ioi θa) ↦ (hden θ hθ).ne').sub hcontF.continuousOn
  have hU_eq : ∀ θ ∈ Set.Ioi θa, θ ≠ θb → gaussUPlus β θ = gaussTPlus β θ := fun θ hθ hne' ↦
    (gaussTPlus_eq_gaussUPlus hβ (hθa.trans_lt hθ) (hne θ hθ hne') (hden θ hθ).ne').symm
  have hUanti1 := strictAntiOn_of_eq_branch (convex_Ioc θa θb)
    (hUcont.mono Set.Ioc_subset_Ioi_self) fun θ hθ ↦ by
      rw [interior_Ioc] at hθ
      exact ⟨by filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht; exact hU_eq t ht.1 ht.2.ne,
        (deriv_gaussT_branches_neg hβ hS (hθa.trans_lt hθ.1) (hne θ hθ.1 hθ.2.ne)).1⟩
  have hUanti2 := strictAntiOn_of_eq_branch (convex_Ici θb)
    (hUcont.mono (Set.Ici_subset_Ioi.mpr hab)) fun θ hθ ↦ by
      rw [interior_Ici] at hθ
      exact ⟨by filter_upwards [isOpen_Ioi.mem_nhds hθ] with t ht
                exact hU_eq t (hab.trans ht) ht.ne',
        (deriv_gaussT_branches_neg hβ hS ((hθa.trans_lt hab).trans hθ)
          (hne θ (hab.trans hθ) hθ.ne')).1⟩
  exact fun θ hθ ↦ pos_of_strictAntiOn_tendsto_zero
    ((strictAntiOn_glue hUanti1 hUanti2 hab).mono (Set.Ici_subset_Ioi.mpr hθ))
    (hlim.congr' (eventually_atTop.mpr ⟨θb + 1, fun θ hθ ↦
      (hU_eq θ (hab.trans (by linarith)) (by linarith)).symm⟩)) le_rfl
private lemma gaussTMinus_pos_on_Ioi {β θb : ℝ} (hβ : 0 < β)
    (hS : ∀ θ : ℝ, 0 < θ → 0 < gaussS β θ) (hθb : 0 < θb)
    (hne : ∀ θ ∈ Set.Ioi θb, gaussA3 β θ ≠ 0) (hlim : Tendsto (gaussTMinus β) atTop (𝓝 0)) :
    ∀ θ ∈ Set.Ioi θb, 0 < gaussTMinus β θ := by
  obtain ⟨hcontA, hcontB, _, hcontD, hcontF⟩ := continuous_gaussABCD β
  have hanti := strictAntiOn_of_deriv_neg (convex_Ioi θb)
    (((hcontB.continuousOn.neg.sub hcontD.sqrt.continuousOn).div
      (hcontA.continuousOn.const_mul 2) fun θ (hθ : θ ∈ Set.Ioi θb) ↦
        mul_ne_zero two_ne_zero (hne θ hθ)).sub hcontF.continuousOn) fun θ hθ ↦ by
      rw [interior_Ioi] at hθ; exact (deriv_gaussT_branches_neg hβ hS (hθb.trans hθ) (hne θ hθ)).2
  exact fun θ hθ ↦ pos_of_strictAntiOn_tendsto_zero (hanti.mono (Set.Ici_subset_Ioi.mpr hθ))
    hlim le_rfl
private lemma absurd_U_root {U Z B : ℝ} (hU : 0 < U) (he : U = -Z / B) (hZ : Z = 0) : False := by
  rw [he, hZ, neg_zero, zero_div] at hU; exact lt_irrefl 0 hU

/-- Sufficient condition: if `gaussS β > 0` on `(0, ∞)`, then `gaussZ β` never vanishes on
`(0, ∞)`. -/
theorem gaussZ_ne_zero_of_gaussS_pos {β : ℝ} (hβ : 0 < β)
    (hS : ∀ θ : ℝ, 0 < θ → 0 < gaussS β θ) : ∀ θ : ℝ, 0 < θ → gaussZ β θ ≠ 0 := by
  obtain ⟨hlim_plus, hlim_minus⟩ := tendsto_gaussT_branches_atTop hβ
  by_cases hβ3 : β ≤ √3
  · obtain ⟨θ₁, α₁, hα₁, hα₁θ₁, h3_θ₁, h3_uniq, h3_pos, h3_neg, _, _, _, _, _, _, h2_pos⟩ :=
      lemmaFthird_le_sqrt_three hβ hβ3
    have hθ₁ : 0 < θ₁ := hα₁.trans hα₁θ₁
    have hden_pos : ∀ θ ∈ Set.Ioi (0 : ℝ), 0 < gaussB3 β θ + √(gaussDisc β θ) := fun θ hθ ↦
      (lt_or_ge θ θ₁).elim (fun h ↦ (add_sqrt_disc_pos_of_a_pos hβ hθ (h3_pos θ ⟨hθ, h⟩)).1)
        fun h ↦ add_pos (gaussB3_pos_of_deriv2_pos hβ hθ (h2_pos θ (hα₁θ₁.trans_le h)))
          (Real.sqrt_pos.mpr (gaussDisc_pos hβ hθ))
    have hne : ∀ θ ∈ Set.Ioi (0 : ℝ), θ ≠ θ₁ → gaussA3 β θ ≠ 0 :=
      fun θ h h' ↦ mt (h3_uniq θ h).mp h'
    have hU_pos := gaussUPlus_pos_on_Ioi hβ hS le_rfl hθ₁ hden_pos hne hlim_plus
    have hTm_pos := gaussTMinus_pos_on_Ioi hβ hS hθ₁ (fun θ hθ ↦ (h3_neg θ hθ).ne) hlim_minus
    intro θ hθ; by_cases hθeq : θ = θ₁
    · subst hθeq; exact fun hZ ↦ absurd_U_root (hU_pos θ hθ)
        (gaussUPlus_at_root h3_θ₁ (gaussB3_pos_of_deriv2_pos hβ hθ (h2_pos θ hα₁θ₁))) hZ
    · have ha := hne θ hθ hθeq
      have hTp : gaussTPlus β θ ≠ 0 := by
        rw [gaussTPlus_eq_gaussUPlus hβ hθ ha (hden_pos θ hθ).ne']; exact (hU_pos θ hθ).ne'
      have hTm : gaussTMinus β θ ≠ 0 := (lt_or_gt_of_ne hθeq).elim (fun hlt ↦ by
        rw [gaussTMinus_def, gaussA3_def]
        have := (add_sqrt_disc_pos_of_a_pos hβ hθ (h3_pos θ ⟨hθ, hlt⟩)).1
        linarith [div_neg_of_neg_of_pos (by linarith : -gaussB3 β θ - √(gaussDisc β θ) < 0)
          (mul_pos two_pos (h3_pos θ ⟨hθ, hlt⟩)), gaussF_pos (neg_lt_self hβ) θ])
        fun hgt ↦ (hTm_pos θ hgt).ne'
      rw [gaussZ_eq_mul_T_branches hβ hθ ha]; exact mul_ne_zero (mul_ne_zero ha hTp) hTm
  · obtain ⟨θ₁, θ₂, α₁, hθ₁, hθ₁α₁, hα₁θ₂, h3_θ₁, h3_θ₂, h3_uniq, h3_neg1, h3_pos, h3_neg2,
        _, _, _, _, _, _, _, h2_neg, h2_pos⟩ := lemmaFthird_gt_sqrt_three (not_le.mp hβ3)
    have hθ₁₂ : θ₁ < θ₂ := hθ₁α₁.trans hα₁θ₂
    have hden_UP : ∀ θ ∈ Set.Ioi θ₁, 0 < gaussB3 β θ + √(gaussDisc β θ) := fun θ hθ ↦
      (lt_or_ge θ θ₂).elim (fun h ↦ (add_sqrt_disc_pos_of_a_pos hβ (hθ₁.trans hθ)
        (h3_pos θ ⟨hθ, h⟩)).1) fun h ↦ add_pos (gaussB3_pos_of_deriv2_pos hβ (hθ₁.trans hθ)
          (h2_pos θ (hα₁θ₂.trans_le h))) (Real.sqrt_pos.mpr (gaussDisc_pos hβ (hθ₁.trans hθ)))
    have hne_UP : ∀ θ ∈ Set.Ioi θ₁, θ ≠ θ₂ → gaussA3 β θ ≠ 0 := fun θ hθ hne' h0 ↦
      ((h3_uniq θ (hθ₁.trans hθ)).mp h0).elim (fun h1 ↦ (h1 ▸ hθ).false) hne'
    have hUP_pos := gaussUPlus_pos_on_Ioi hβ hS hθ₁.le hθ₁₂ hden_UP hne_UP hlim_plus
    have hTm_pos := gaussTMinus_pos_on_Ioi hβ hS (hθ₁.trans hθ₁₂)
      (fun θ hθ ↦ (h3_neg2 θ hθ).ne) hlim_minus
    have hden_UM : ∀ θ ∈ Set.Ioo 0 θ₂, 0 < -gaussB3 β θ + √(gaussDisc β θ) := fun θ hθ ↦ by
      rcases le_or_gt θ α₁ with hle | hgt
      · have hb : gaussB3 β θ ≤ 0 := by
          rw [gaussB3_def]; rcases eq_or_lt_of_le hle with rfl | hlt
          · rw [show deriv^[2] (gaussF (-β) β) θ = 0 by assumption]; linarith
          · nlinarith [deriv_gaussF_neg_self_neg hβ hθ.1, h2_neg θ ⟨hθ.1, hlt⟩]
        linarith [Real.sqrt_pos.mpr (gaussDisc_pos hβ hθ.1)]
      · exact (add_sqrt_disc_pos_of_a_pos hβ hθ.1 (h3_pos θ ⟨hθ₁α₁.trans hgt, hθ.2⟩)).2
    obtain ⟨_, hcontB, hcontC, hcontD, hcontF⟩ := continuous_gaussABCD β
    have hUM_cont : ContinuousOn (gaussUMinus β) (Set.Ico θ₁ θ₂) := by
      rw [funext (gaussUMinus_def β)]
      exact (((hcontC.continuousOn (s := Set.Ico θ₁ θ₂)).const_mul 2).div
        ((hcontB.neg.add hcontD.sqrt).continuousOn) fun θ (hθ : θ ∈ Set.Ico θ₁ θ₂) ↦
          (hden_UM θ ⟨hθ₁.trans_le hθ.1, hθ.2⟩).ne').sub hcontF.continuousOn
    have hUM_eq : ∀ θ ∈ Set.Ioo 0 θ₂, θ ≠ θ₁ → gaussUMinus β θ = gaussTMinus β θ :=
      fun θ hθ hne' ↦ (gaussTMinus_eq_gaussUMinus hβ hθ.1 (fun h0 ↦
        ((h3_uniq θ hθ.1).mp h0).elim hne' fun h2 ↦ (h2 ▸ hθ.2).false) (hden_UM θ hθ).ne').symm
    have hUM_anti2 := strictAntiOn_of_eq_branch (convex_Ico θ₁ θ₂) hUM_cont fun θ hθ ↦ by
      rw [interior_Ico] at hθ
      refine ⟨?_, (deriv_gaussT_branches_neg hβ hS (hθ₁.trans hθ.1) (h3_pos θ hθ).ne').2⟩
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
      exact hUM_eq t ⟨hθ₁.trans ht.1, ht.2⟩ ht.1.ne'
    have hUM_neg0 : ∀ θ ∈ Set.Ioo 0 θ₂, θ ≤ θ₁ → gaussUMinus β θ < 0 := fun θ hθ hle ↦ by
      rw [gaussUMinus_def]; have := gaussB3_neg_of_deriv2_neg hβ hθ.1 (h2_neg θ ⟨hθ.1, hle.trans_lt
        hθ₁α₁⟩); linarith [div_neg_of_neg_of_pos (by linarith [gaussC3_neg hβ hθ.1] :
        2 * gaussC3 β θ < 0) (hden_UM θ hθ), gaussF_pos (neg_lt_self hβ) θ]
    have hUM_neg : ∀ θ ∈ Set.Ioo 0 θ₂, gaussUMinus β θ < 0 := fun θ hθ ↦ (le_or_gt θ θ₁).elim
      (hUM_neg0 θ hθ) fun hgt ↦ (hUM_anti2.antitoneOn ⟨le_rfl, hθ₁₂⟩ ⟨hgt.le, hθ.2⟩ hgt.le
        ).trans_lt (hUM_neg0 θ₁ ⟨hθ₁, hθ₁₂⟩ le_rfl)
    intro θ hθ; by_cases hθ1 : θ = θ₁
    · subst hθ1; exact fun hZ ↦ absurd_U_root (B := -gaussB3 β θ)
        (neg_pos.mpr (hUM_neg θ ⟨hθ, hθ₁₂⟩)) (by rw [gaussUMinus_at_root h3_θ₁
          (gaussB3_neg_of_deriv2_neg hβ hθ (h2_neg θ ⟨hθ, hθ₁α₁⟩))]; ring) hZ
    · by_cases hθ2 : θ = θ₂
      · subst hθ2; exact fun hZ ↦ absurd_U_root (hUP_pos θ hθ₁₂)
          (gaussUPlus_at_root h3_θ₂ (gaussB3_pos_of_deriv2_pos hβ hθ (h2_pos θ hα₁θ₂))) hZ
      · have ha : gaussA3 β θ ≠ 0 := mt (h3_uniq θ hθ).mp (not_or.mpr ⟨hθ1, hθ2⟩)
        have hTp : gaussTPlus β θ ≠ 0 := (lt_or_gt_of_ne hθ1).elim (fun hlt ↦ by
          rw [gaussTPlus_def, gaussA3_def]; have := h3_neg1 θ ⟨hθ, hlt⟩
          have := gaussB3_neg_of_deriv2_neg hβ hθ (h2_neg θ ⟨hθ, hlt.trans hθ₁α₁⟩)
          have := Real.sqrt_pos.mpr (gaussDisc_pos hβ hθ)
          linarith [div_neg_of_pos_of_neg (by linarith : 0 < -gaussB3 β θ + √(gaussDisc β θ))
            (by linarith : 2 * deriv^[3] (gaussF (-β) β) θ < 0),
            gaussF_pos (neg_lt_self hβ) θ]) fun hgt ↦ by
          rw [gaussTPlus_eq_gaussUPlus hβ hθ ha (hden_UP θ hgt).ne']; exact (hUP_pos θ hgt).ne'
        have hTm : gaussTMinus β θ ≠ 0 := (lt_or_gt_of_ne hθ2).elim
          (fun hlt ↦ by rw [← hUM_eq θ ⟨hθ, hlt⟩ hθ1]; exact (hUM_neg θ ⟨hθ, hlt⟩).ne)
          fun hgt ↦ (hTm_pos θ hgt).ne'
        rw [gaussZ_eq_mul_T_branches hβ hθ ha]; exact mul_ne_zero (mul_ne_zero ha hTp) hTm

/-- Unconditional nonvanishing of `gaussZ β` on `(0, ∞)` for `β > 0`. -/
theorem gaussZ_ne_zero {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) : gaussZ β θ ≠ 0 :=
  gaussZ_ne_zero_of_gaussS_pos hβ (fun _ ht ↦ gaussS_pos hβ ht) θ hθ

/-- Unconditional strict negativity of `gaussZ β` on `(0, ∞)` for `β > 0`. -/
theorem gaussZ_neg {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) : gaussZ β θ < 0 :=
  gaussSuffCond1 hβ (fun _ ht ↦ gaussZ_ne_zero hβ ht) θ hθ

/-- Strict negativity of `deriv^[2] (gaussh (-β) β) θ` for `0 < β` and `0 < θ`. -/
theorem deriv_two_gaussh_neg_self_neg {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) :
    deriv^[2] (gaussh (-β) β) θ < 0 := by
  rw [deriv_two_gaussh_neg_self hβ]
  exact div_neg_of_neg_of_pos (gaussZ_neg hβ hθ) (pow_pos (gaussF_pos (neg_lt_self hβ) θ) 3)

/-- Strict concavity of `gaussh (-β) β` on `[0, +∞)` for `0 < β`. -/
theorem strictConcaveOn_Ici_gaussh_neg_self {β : ℝ} (hβ : 0 < β) :
    StrictConcaveOn ℝ (Set.Ici 0) (gaussh (-β) β) :=
  strictConcaveOn_of_deriv2_neg (convex_Ici 0) (Differentiable.continuous fun t ↦
    (hasDerivAt_gaussh (neg_lt_self hβ) t).differentiableAt).continuousOn fun θ hθ ↦ by
    rw [interior_Ici, Set.mem_Ioi] at hθ; exact deriv_two_gaussh_neg_self_neg hβ hθ

/-- Strict concavity of `gaussh (-β) β` on `(0, +∞)` for `0 < β`. -/
theorem strictConcaveOn_Ioi_gaussh_neg_self {β : ℝ} (hβ : 0 < β) :
    StrictConcaveOn ℝ (Set.Ioi 0) (gaussh (-β) β) :=
  ⟨convex_Ioi 0, fun _ hx _ hy hxy _ _ ha hb hab ↦
    (strictConcaveOn_Ici_gaussh_neg_self hβ).2 hx.le hy.le hxy ha hb hab⟩
private lemma gaussh_eq_shift {α β : ℝ} (x : ℝ) :
    gaussh α β x = gaussh (-((β - α) / 2)) ((β - α) / 2) (x - gaussTheta0 α β) := by
  have h1 : α - x = -((β - α) / 2) - (x - gaussTheta0 α β) := by rw [gaussTheta0_def]; ring
  have h2 : β - x = (β - α) / 2 - (x - gaussTheta0 α β) := by rw [gaussTheta0_def]; ring
  simp only [gaussh_def, gaussF_def, h1, h2]
private lemma deriv_gaussh_eq_shift (α β x : ℝ) : deriv (gaussh α β) x =
    deriv (gaussh (-((β - α) / 2)) ((β - α) / 2)) (x - gaussTheta0 α β) := by
  rw [funext (gaussh_eq_shift (α := α) (β := β))]; exact deriv_comp_sub_const _ _ x
private lemma deriv_two_gaussh_eq_shift (α β θ : ℝ) : deriv^[2] (gaussh α β) θ =
    deriv^[2] (gaussh (-((β - α) / 2)) ((β - α) / 2)) (θ - gaussTheta0 α β) := by
  rw [Function.iterate_succ_apply' deriv 1, Function.iterate_one,
    Function.iterate_succ_apply' deriv 1, Function.iterate_one, funext (deriv_gaussh_eq_shift α β)]
  exact deriv_comp_sub_const _ _ θ

/-- Strict negativity of `deriv^[2] (gaussh α β) θ` for `α < β` and `gaussTheta0 α β < θ`. -/
theorem deriv_two_gaussh_gt_theta0_neg {α β θ : ℝ} (hαβ : α < β) (hθ : gaussTheta0 α β < θ) :
    deriv^[2] (gaussh α β) θ < 0 := by
  rw [deriv_two_gaussh_eq_shift]
  exact deriv_two_gaussh_neg_self_neg (by linarith : 0 < (β - α) / 2) (sub_pos.mpr hθ)
private lemma deriv_comp_const_sub_of_diff {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c x : ℝ) :
    deriv (fun t : ℝ ↦ f (c - t)) x = -deriv f (c - x) := by
  have hd : HasDerivAt (fun t : ℝ ↦ f (c - t)) (deriv f (c - x) * -1) x :=
    (hf (c - x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_sub c)
  rw [hd.deriv]; ring

/-- Strict positivity of `deriv^[2] (gaussh α β) θ` for `α < β` and `θ < gaussTheta0 α β`. -/
theorem deriv_two_gaussh_lt_theta0_pos {α β θ : ℝ} (hαβ : α < β) (hθ : θ < gaussTheta0 α β) :
    0 < deriv^[2] (gaussh α β) θ := by
  set θ₀ : ℝ := gaussTheta0 α β; set γ : ℝ := (β - α) / 2
  have hdiff_h : Differentiable ℝ (gaussh α β) := fun x ↦ (hasDerivAt_gaussh hαβ x).differentiableAt
  have hdiff_h' : Differentiable ℝ (deriv (gaussh α β)) := fun x ↦ by
    rw [funext (deriv_gaussh_eq_shift α β)]; have hγ : 0 < γ := by dsimp [γ]; linarith
    obtain ⟨h1, h2, h3, _⟩ := hasDerivAt_gaussF_chain γ (x - θ₀)
    have hd' : DifferentiableAt ℝ (deriv (gaussh (-γ) γ)) (x - θ₀) := by
      rw [funext (deriv_gaussh_neg_self_eq hγ)]
      exact ((h1.differentiableAt.mul h3.differentiableAt).sub (h2.differentiableAt.pow 2)).div
        (h1.differentiableAt.pow 2) (pow_ne_zero 2 (gaussF_ne_zero (neg_lt_self hγ) _))
    exact hd'.comp x ((hasDerivAt_id' x).sub_const θ₀).differentiableAt
  have hsym : gaussh α β = fun x : ℝ ↦ -gaussh α β (2 * θ₀ - x) := funext fun x ↦ by
    have h := gaussh_symm α β (θ₀ - x)
    rwa [show θ₀ - (θ₀ - x) = x by ring, show θ₀ + (θ₀ - x) = 2 * θ₀ - x by ring] at h
  have h1 : deriv (gaussh α β) = fun x : ℝ ↦ deriv (gaussh α β) (2 * θ₀ - x) := funext fun x ↦ by
    conv_lhs => rw [hsym]
    rw [deriv.fun_neg, deriv_comp_const_sub_of_diff hdiff_h (2 * θ₀) x, neg_neg]
  have h2eq : deriv^[2] (gaussh α β) θ = -deriv^[2] (gaussh α β) (2 * θ₀ - θ) := by
    rw [Function.iterate_succ_apply' deriv 1, Function.iterate_one]; conv_lhs => rw [h1]
    exact deriv_comp_const_sub_of_diff hdiff_h' (2 * θ₀) θ
  rw [h2eq]; linarith [deriv_two_gaussh_gt_theta0_neg hαβ
    (show gaussTheta0 α β < 2 * θ₀ - θ by dsimp [θ₀]; linarith)]

/-- Strict concavity of `gaussh α β` on `[θ₀, +∞)` for `α < β`. -/
theorem strictConcaveOn_Ici_gaussh {α β : ℝ} (hαβ : α < β) :
    StrictConcaveOn ℝ (Set.Ici (gaussTheta0 α β)) (gaussh α β) :=
  strictConcaveOn_of_deriv2_neg (convex_Ici _) (Differentiable.continuous fun t ↦
    (hasDerivAt_gaussh hαβ t).differentiableAt).continuousOn fun θ hθ ↦ by
    rw [interior_Ici, Set.mem_Ioi] at hθ; exact deriv_two_gaussh_gt_theta0_neg hαβ hθ

/-- Strict concavity of `gaussh α β` on `(θ₀, +∞)` for `α < β`. -/
theorem strictConcaveOn_Ioi_gaussh {α β : ℝ} (hαβ : α < β) :
    StrictConcaveOn ℝ (Set.Ioi (gaussTheta0 α β)) (gaussh α β) :=
  ⟨convex_Ioi _, fun _ hx _ hy hxy _ _ ha hb hab ↦
    (strictConcaveOn_Ici_gaussh hαβ).2 hx.le hy.le hxy ha hb hab⟩

/-- Strict convexity of `gaussh α β` on `(-∞, θ₀]` for `α < β`. -/
theorem strictConvexOn_Iic_gaussh {α β : ℝ} (hαβ : α < β) :
    StrictConvexOn ℝ (Set.Iic (gaussTheta0 α β)) (gaussh α β) :=
  strictConvexOn_of_deriv2_pos (convex_Iic _) (Differentiable.continuous fun t ↦
    (hasDerivAt_gaussh hαβ t).differentiableAt).continuousOn fun θ hθ ↦ by
    rw [interior_Iic, Set.mem_Iio] at hθ; exact deriv_two_gaussh_lt_theta0_pos hαβ hθ

/-- Strict convexity of `gaussh α β` on `(-∞, θ₀)` for `α < β`. -/
theorem strictConvexOn_Iio_gaussh {α β : ℝ} (hαβ : α < β) :
    StrictConvexOn ℝ (Set.Iio (gaussTheta0 α β)) (gaussh α β) :=
  ⟨convex_Iio _, fun _ hx _ hy hxy _ _ ha hb hab ↦
    (strictConvexOn_Iic_gaussh hαβ).2 hx.le hy.le hxy ha hb hab⟩
end ConcavityMain
end Papers.arxiv_2403_08628
