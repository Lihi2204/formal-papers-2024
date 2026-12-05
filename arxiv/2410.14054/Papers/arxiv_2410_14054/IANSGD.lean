module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yufeng Yang, Erin E. Tripp, Yifan Sun, Shaofeng Zou, and Yi Zhou, "Adaptive Gradient Normalization
and Independent Sampling for (Stochastic) Generalized-Smooth Optimization", arXiv:2410.14054 (TMLR
07/2025 camera-ready source), https://arxiv.org/abs/2410.14054. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2410_14054.Foundations

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Notation

/-!
# IAN-SGD Foundations, Noise Bounds, and One-Step Expected Descent

Shared foundations for Section 6 and Appendices G, H, I, and J of Yang, Tripp, Sun, Zou, and Zhou,
*Adaptive Gradient Normalization and Independent Sampling for (Stochastic) Generalized-Smooth
Optimization* (`arXiv:2410.14054`, TMLR 07/2025 camera-ready source):

1. Algorithm definitions (`Optimization.ianSgdNorm`, `Optimization.ianSgdStep`,
   `Optimization.ianSgdIterate`) and exact normalization power formulas
   (`Optimization.ianSgdNorm_rpow_eq_max` for `0 < β` and `Optimization.ianSgdNorm_rpow_zero_eq_max`
   for `β = 0`).
2. Stochastic gradient assumptions (`Optimization.IsUnbiasedStochasticGrad`,
   `Optimization.HasAffineGradError`) and Lemma 2 (`Optimization.stochastic_grad_norm_bounds`).
3. Appendix H noise-term lemma (`Optimization.ianSgd_noise_term_bound`), coefficient bound
   `Optimization.ianSgd_coeff_le_half`, and progress lower bound
   `Optimization.ianSgd_progress_lower_bound`.
4. Measurability (`Optimization.measurable_ianSgdIterate`), inductive almost-sure boundedness
   (`Optimization.ianSgdIterate_ae_bdd`), Fubini evaluation of the independent linear term, and
   one-step expected descent (`Optimization.ianSgd_one_step_expected_descent` for `0 < β` and
   `Optimization.ianSgd_one_step_expected_descent_zero_beta` for `α = β = 0`).

## Main declarations

- `Optimization.ianSgdNorm`, `Optimization.ianSgdStep`, `Optimization.ianSgdIterate`.
- `Optimization.ianSgdNorm_rpow_eq_max`, `Optimization.ianSgdNorm_rpow_zero_eq_max`.
- `Optimization.IsUnbiasedStochasticGrad`, `Optimization.HasAffineGradError`.
- `Optimization.stochastic_grad_norm_bounds`: Lemma 2 (Appendix G).
- `Optimization.ianSgd_noise_term_bound`: Appendix H noise-term lemma.
- `Optimization.ianSgd_coeff_le_half`, `Optimization.ianSgd_progress_lower_bound`.
- `Optimization.measurable_ianSgdIterate`, `Optimization.ianSgdIterate_ae_bdd`.
- `Optimization.ianSgd_one_step_expected_descent`,
  `Optimization.ianSgd_one_step_expected_descent_zero_beta`.

## Source correspondence

Read against `main.tex` (compiled section numbering):
- Section 6.2, eq. `\ref{update rule}` (lines 409–410): `ianSgdNorm`, `ianSgdStep`,
  `ianSgdIterate`.
- Section 6.3, Assumption 3 (, lines 418–420): `IsUnbiasedStochasticGrad`.
- Section 6.3, Assumption 4 (, lines 421–427): `HasAffineGradError`.
- Section 6.3, Lemma 2 (, lines 435–442; Appendix G,
  ): `stochastic_grad_norm_bounds`.
- Appendix H, Lemma 5 (, lines 1431–1488):
  `ianSgd_noise_term_bound`.
- Appendix I, eqs. `\ref{second momentum}`, `\ref{eq: des_lem}`,
  `\ref{step size relation1}`, `\ref{step size relation2}`, `\ref{for telescope sum}`, `\ref{LHS}`:
  `norm_sq_le_of_affine_error`, `ianSgd_one_step_raw_bound`, `ianSgd_one_step_expected_descent`,
  `ianSgd_one_step_expected_descent_zero_beta`, `ianSgd_coeff_le_half`,
  `ianSgd_progress_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped Gradient RealInnerProductSpace ENNReal

namespace Optimization

/-! ### IAN-SGD algorithm definitions and algebraic bounds -/

section IanSgdDefs

/-- Clipped adaptive normalization denominator `h = max 1 (Γ * (A * ‖g'‖ + δ))`. -/
noncomputable def ianSgdNorm {E : Type*} [NormedAddCommGroup E] (A Γ δ : ℝ) (g' : E) : ℝ :=
  max 1 (Γ * (A * ‖g'‖ + δ))

/-- Definitional unfolding of `Optimization.ianSgdNorm`. -/
theorem ianSgdNorm_def {E : Type*} [NormedAddCommGroup E] (A Γ δ : ℝ) (g' : E) :
    ianSgdNorm A Γ δ g' = max 1 (Γ * (A * ‖g'‖ + δ)) := rfl

/-- The normalization factor `h` is always at least `1`. -/
theorem one_le_ianSgdNorm {E : Type*} [NormedAddCommGroup E] (A Γ δ : ℝ) (g' : E) :
    1 ≤ ianSgdNorm A Γ δ g' :=
  le_max_left _ _

/-- Positivity of `ianSgdNorm`. -/
theorem ianSgdNorm_pos {E : Type*} [NormedAddCommGroup E] (A Γ δ : ℝ) (g' : E) :
    0 < ianSgdNorm A Γ δ g' :=
  lt_of_lt_of_le zero_lt_one (one_le_ianSgdNorm A Γ δ g')

/-- Single IAN-SGD parameter update `w ↦ w - (γ / h ^ β) • g` where
`h = ianSgdNorm A Γ δ g'`. -/
noncomputable def ianSgdStep {E : Type*} [NormedAddCommGroup E] [SMul ℝ E]
    (γ β A Γ δ : ℝ) (g g' w : E) : E :=
  w - (γ / (ianSgdNorm A Γ δ g') ^ β) • g

/-- Definitional unfolding of `Optimization.ianSgdStep`. -/
theorem ianSgdStep_def {E : Type*} [NormedAddCommGroup E] [SMul ℝ E]
    (γ β A Γ δ : ℝ) (g g' w : E) :
    ianSgdStep γ β A Γ δ g g' w = w - (γ / (ianSgdNorm A Γ δ g') ^ β) • g := rfl

/-- Exact power formula for `h ^ β` when `0 < β` under the canonical scaling
`Γ = (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / β)`. -/
theorem ianSgdNorm_rpow_eq_max {E : Type*} [NormedAddCommGroup E] {L₁ γ τ₁ β A δ : ℝ}
    (hL₁ : 0 < L₁) (hγ : 0 < γ) (hβ_pos : 0 < β) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (g' : E) :
    (ianSgdNorm A ((4 * L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / β)) δ g') ^ β =
      max 1 (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * (A * ‖g'‖ + δ) ^ β) := by
  have hc_pos : 0 < 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) := by positivity
  set c := 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1)
  set X := A * ‖g'‖ + δ
  have hX : 0 ≤ X := add_nonneg (mul_nonneg hA (norm_nonneg g')) hδ
  have hΓ : 0 ≤ c ^ (1 / β) := Real.rpow_nonneg hc_pos.le _
  simp only [ianSgdNorm]
  rcases le_total 1 (c ^ (1 / β) * X) with hle | hge
  · rw [max_eq_right hle, Real.mul_rpow hΓ hX, ← Real.rpow_mul hc_pos.le,
      one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
    have h1 : 1 ≤ c * X ^ β := by
      have hp := Real.rpow_le_rpow zero_le_one hle hβ_pos.le
      rw [Real.one_rpow, Real.mul_rpow hΓ hX, ← Real.rpow_mul hc_pos.le,
        one_div_mul_cancel hβ_pos.ne', Real.rpow_one] at hp
      exact hp
    exact (max_eq_right h1).symm
  · rw [max_eq_left hge, Real.one_rpow]
    have h1 : c * X ^ β ≤ 1 := by
      have hp := Real.rpow_le_rpow (mul_nonneg hΓ hX) hge hβ_pos.le
      rw [Real.one_rpow, Real.mul_rpow hΓ hX, ← Real.rpow_mul hc_pos.le,
        one_div_mul_cancel hβ_pos.ne', Real.rpow_one] at hp
      exact hp
    exact (max_eq_left h1).symm

/-- Exact power formula for `h ^ 0` at `β = 0` with arbitrary scaling `Γ : ℝ`:
when `4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) ≤ 1`, `(ianSgdNorm A Γ δ g') ^ 0 = 1 = max 1 (...)`. -/
theorem ianSgdNorm_rpow_zero_eq_max {E : Type*} [NormedAddCommGroup E] {L₁ γ τ₁ A Γ δ : ℝ}
    (hγL₁ : 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) ≤ 1) (g' : E) :
    (ianSgdNorm A Γ δ g') ^ (0 : ℝ) =
      max 1 (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * (A * ‖g'‖ + δ) ^ (0 : ℝ)) := by
  simp only [Real.rpow_zero, mul_one]
  exact (max_eq_left hγL₁).symm

/-- Recursive IAN-SGD iterate trajectory driven by stochastic gradient oracle `g : Ξ → E → E`
and two sample streams `ξ, ξ' : ℕ → Ω → Ξ`, starting from deterministic initial point `w₀ : E`. -/
noncomputable def ianSgdIterate {E Ω Ξ : Type*} [NormedAddCommGroup E] [SMul ℝ E]
    (g : Ξ → E → E) (γ β A Γ δ : ℝ) (w₀ : E) (ξ ξ' : ℕ → Ω → Ξ) : ℕ → Ω → E
  | 0, _ => w₀
  | t + 1, ω =>
      let wt := ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t ω
      ianSgdStep γ β A Γ δ (g (ξ t ω) wt) (g (ξ' t ω) wt) wt

@[simp, grind =]
theorem ianSgdIterate_zero {E Ω Ξ : Type*} [NormedAddCommGroup E] [SMul ℝ E]
    (g : Ξ → E → E) (γ β A Γ δ : ℝ) (w₀ : E) (ξ ξ' : ℕ → Ω → Ξ) (ω : Ω) :
    ianSgdIterate g γ β A Γ δ w₀ ξ ξ' 0 ω = w₀ := rfl

@[simp, grind =]
theorem ianSgdIterate_succ {E Ω Ξ : Type*} [NormedAddCommGroup E] [SMul ℝ E]
    (g : Ξ → E → E) (γ β A Γ δ : ℝ) (w₀ : E) (ξ ξ' : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    ianSgdIterate g γ β A Γ δ w₀ ξ ξ' (t + 1) ω =
      ianSgdStep γ β A Γ δ
        (g (ξ t ω) (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t ω))
        (g (ξ' t ω) (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t ω))
        (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t ω) := rfl

end IanSgdDefs

/-! ### Stochastic gradient assumptions and pointwise norm bounds -/

section NormBounds

variable {E : Type*} [NormedAddCommGroup E]

/-- Pointwise deterministic affine-error norm comparison: if `τ₁ < 1` and
`‖v - u‖ ≤ τ₁ * ‖u‖ + τ₂`, then `‖u‖ ≤ (1 / (1 - τ₁)) * ‖v‖ + τ₂ / (1 - τ₁)` and
`‖v‖ ≤ (1 + τ₁) * ‖u‖ + τ₂`. -/
theorem norm_bounds_of_affine_error {u v : E} {τ₁ τ₂ : ℝ} (hτ₁_lt : τ₁ < 1)
    (herr : ‖v - u‖ ≤ τ₁ * ‖u‖ + τ₂) :
    ‖u‖ ≤ (1 / (1 - τ₁)) * ‖v‖ + τ₂ / (1 - τ₁) ∧ ‖v‖ ≤ (1 + τ₁) * ‖u‖ + τ₂ := by
  have h1τ : 0 < 1 - τ₁ := sub_pos.2 hτ₁_lt
  constructor
  · have htri : ‖u‖ - ‖v‖ ≤ ‖v - u‖ := by
      have := norm_sub_norm_le u v
      rwa [norm_sub_rev] at this
    have hmul : (1 - τ₁) * ‖u‖ ≤ ‖v‖ + τ₂ := by linarith
    have hdiv := (le_div_iff₀ h1τ).2 (by linarith : ‖u‖ * (1 - τ₁) ≤ ‖v‖ + τ₂)
    calc ‖u‖ ≤ (‖v‖ + τ₂) / (1 - τ₁) := hdiv
      _ = (1 / (1 - τ₁)) * ‖v‖ + τ₂ / (1 - τ₁) := by ring
  · have htri : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
      simpa [sub_add_cancel] using norm_add_le (v - u) u
    linarith

/-- Pointwise squared-norm bound under affine error: if `‖v - u‖ ≤ τ₁ * ‖u‖ + τ₂`, then
`‖v‖ ^ 2 ≤ (4 * τ₁ ^ 2 + 2) * ‖u‖ ^ 2 + 4 * τ₂ ^ 2`. -/
theorem norm_sq_le_of_affine_error {u v : E} {τ₁ τ₂ : ℝ}
    (herr : ‖v - u‖ ≤ τ₁ * ‖u‖ + τ₂) :
    ‖v‖ ^ 2 ≤ (4 * τ₁ ^ 2 + 2) * ‖u‖ ^ 2 + 4 * τ₂ ^ 2 := by
  have htri : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
    simpa [sub_add_cancel] using norm_add_le (v - u) u
  have h1 : ‖v‖ ^ 2 ≤ 2 * ‖v - u‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    have hsq : ‖v‖ ^ 2 ≤ (‖v - u‖ + ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖v - u‖ - ‖u‖)]
  have h2 : ‖v - u‖ ^ 2 ≤ (τ₁ * ‖u‖ + τ₂) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) herr 2
  have h3 : (τ₁ * ‖u‖ + τ₂) ^ 2 ≤ 2 * τ₁ ^ 2 * ‖u‖ ^ 2 + 2 * τ₂ ^ 2 := by
    nlinarith [sq_nonneg (τ₁ * ‖u‖ - τ₂)]
  linarith

end NormBounds

section StochasticAssumptions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Unbiased stochastic gradient oracle: `∫ x, g x w ∂P = ∇ F w` for every `w : E`. -/
def IsUnbiasedStochasticGrad (P : Measure Ξ) (F : E → ℝ) (g : Ξ → E → E) : Prop :=
  ∀ w : E, ∫ x, g x w ∂P = ∇ F w

/-- Definitional unfolding of `Optimization.IsUnbiasedStochasticGrad`. -/
theorem isUnbiasedStochasticGrad_def (P : Measure Ξ) (F : E → ℝ) (g : Ξ → E → E) :
    IsUnbiasedStochasticGrad P F g = (∀ w : E, ∫ x, g x w ∂P = ∇ F w) := rfl

@[simp, grind =]
theorem isUnbiasedStochasticGrad_iff (P : Measure Ξ) (F : E → ℝ) (g : Ξ → E → E) :
    IsUnbiasedStochasticGrad P F g ↔ ∀ w : E, ∫ x, g x w ∂P = ∇ F w := Iff.rfl

/-- Affine stochastic gradient approximation error: `0 ≤ τ₁ < 1`, `0 < τ₂`, and for every `w : E`,
`‖g x w - ∇ F w‖ ≤ τ₁ * ‖∇ F w‖ + τ₂` for `P`-almost every `x`. -/
def HasAffineGradError (P : Measure Ξ) (τ₁ τ₂ : ℝ) (F : E → ℝ) (g : Ξ → E → E) : Prop :=
  0 ≤ τ₁ ∧ τ₁ < 1 ∧ 0 < τ₂ ∧
    ∀ w : E, ∀ᵐ x ∂P, ‖g x w - ∇ F w‖ ≤ τ₁ * ‖∇ F w‖ + τ₂

/-- Definitional unfolding of `Optimization.HasAffineGradError`. -/
theorem hasAffineGradError_def (P : Measure Ξ) (τ₁ τ₂ : ℝ) (F : E → ℝ) (g : Ξ → E → E) :
    HasAffineGradError P τ₁ τ₂ F g =
      (0 ≤ τ₁ ∧ τ₁ < 1 ∧ 0 < τ₂ ∧
        ∀ w : E, ∀ᵐ x ∂P, ‖g x w - ∇ F w‖ ≤ τ₁ * ‖∇ F w‖ + τ₂) := rfl

@[simp, grind =]
theorem hasAffineGradError_iff (P : Measure Ξ) (τ₁ τ₂ : ℝ) (F : E → ℝ) (g : Ξ → E → E) :
    HasAffineGradError P τ₁ τ₂ F g ↔
      0 ≤ τ₁ ∧ τ₁ < 1 ∧ 0 < τ₂ ∧
        ∀ w : E, ∀ᵐ x ∂P, ‖g x w - ∇ F w‖ ≤ τ₁ * ‖∇ F w‖ + τ₂ := Iff.rfl

/-- Almost-sure two-sided stochastic gradient norm comparison under `HasAffineGradError`:
for every `w : E`, `P`-almost every `x` satisfies
`‖∇ F w‖ ≤ (1 / (1 - τ₁)) * ‖g x w‖ + τ₂ / (1 - τ₁)` and
`‖g x w‖ ≤ (1 + τ₁) * ‖∇ F w‖ + τ₂`. -/
theorem stochastic_grad_norm_bounds {P : Measure Ξ} {τ₁ τ₂ : ℝ} {F : E → ℝ} {g : Ξ → E → E}
    (herr : HasAffineGradError P τ₁ τ₂ F g) (w : E) :
    ∀ᵐ x ∂P,
      ‖∇ F w‖ ≤ (1 / (1 - τ₁)) * ‖g x w‖ + τ₂ / (1 - τ₁) ∧
      ‖g x w‖ ≤ (1 + τ₁) * ‖∇ F w‖ + τ₂ := by
  filter_upwards [herr.2.2.2 w] with x hx
  exact norm_bounds_of_affine_error herr.2.1 hx

end StochasticAssumptions

/-! ### Pointwise noise absorption, step-size coefficient, and progress bounds -/

section PointwiseBounds

/-- Pointwise noise-term upper bound for IAN-SGD: for `L₀, L₁ > 0`, `0 ≤ α ≤ β ≤ 1`,
`0 < γ ≤ 1 / (4 * L₀ * (2 * τ₁ ^ 2 + 1))`, `0 ≤ g`, `1 ≤ h`, and
`4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * g ^ β ≤ h ^ β`,
`(1 / 2) * γ ^ 2 * ((L₀ + L₁ * g ^ α) / h ^ (2 * β)) * (4 * τ₂ ^ 2) ≤`
`  (1 / 2) * γ ^ 2 * (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ 2 + (γ / (4 * h ^ β)) * g ^ 2`. -/
theorem ianSgd_noise_term_bound {L₀ L₁ α β τ₁ τ₂ γ g h : ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (hγ_pos : 0 < γ) (hγL₀ : γ ≤ 1 / (4 * L₀ * (2 * τ₁ ^ 2 + 1)))
    (hg : 0 ≤ g) (hh : 1 ≤ h) (hhβ : 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * g ^ β ≤ h ^ β) :
    (1 / 2 : ℝ) * γ ^ 2 * ((L₀ + L₁ * g ^ α) / h ^ (2 * β)) * (4 * τ₂ ^ 2) ≤
      (1 / 2 : ℝ) * γ ^ 2 * (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ 2 + (γ / (4 * h ^ β)) * g ^ 2 := by
  have hβ0 : 0 ≤ β := hα0.trans hαβ
  have hτ_pos : 0 < 2 * τ₁ ^ 2 + 1 := by positivity
  have hτ_ge1 : 1 ≤ 2 * τ₁ ^ 2 + 1 := by nlinarith [sq_nonneg τ₁]
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh
  have hhβ_ge1 : 1 ≤ h ^ β := Real.one_le_rpow hh hβ0
  have hhβ_pos : 0 < h ^ β := lt_of_lt_of_le zero_lt_one hhβ_ge1
  have hh2β_eq : h ^ (2 * β) = h ^ β * h ^ β := by
    rw [show 2 * β = β + β by ring, Real.rpow_add hh_pos]
  have hh2β_ge1 : 1 ≤ h ^ (2 * β) := by rw [hh2β_eq]; nlinarith
  set M := Real.sqrt (1 + 4 * τ₂ ^ 2 / (2 * τ₁ ^ 2 + 1))
  have hM_sq : M ^ 2 = 1 + 4 * τ₂ ^ 2 / (2 * τ₁ ^ 2 + 1) :=
    Real.sq_sqrt (by positivity)
  have hM_ge1 : 1 ≤ M := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [div_nonneg (by positivity : 0 ≤ 4 * τ₂ ^ 2) hτ_pos.le])
  by_cases hgM : g ≤ M
  · have hMα_ge1 : 1 ≤ M ^ α := Real.one_le_rpow hM_ge1 hα0
    have hgα_le : g ^ α ≤ M ^ α := Real.rpow_le_rpow hg hgM hα0
    have hM_le : M ^ α ≤ (1 + 4 * τ₂ ^ 2) ^ (α / 2) := by
      have hrad : 1 + 4 * τ₂ ^ 2 / (2 * τ₁ ^ 2 + 1) ≤ 1 + 4 * τ₂ ^ 2 := by
        linarith [div_le_self (by positivity : 0 ≤ 4 * τ₂ ^ 2) hτ_ge1]
      have hsq_le : M ≤ Real.sqrt (1 + 4 * τ₂ ^ 2) := Real.sqrt_le_sqrt hrad
      calc M ^ α ≤ (Real.sqrt (1 + 4 * τ₂ ^ 2)) ^ α :=
            Real.rpow_le_rpow (by positivity) hsq_le hα0
        _ = ((1 + 4 * τ₂ ^ 2) ^ (1 / 2 : ℝ)) ^ α := by rw [Real.sqrt_eq_rpow]
        _ = (1 + 4 * τ₂ ^ 2) ^ (α / 2) := by
            rw [← Real.rpow_mul (by positivity)]; congr 1; ring
    have hL_le : L₀ + L₁ * g ^ α ≤ (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ (α / 2) := by
      have h1 : L₀ + L₁ * g ^ α ≤ L₀ * M ^ α + L₁ * M ^ α := by
        nlinarith [mul_le_mul_of_nonneg_left hgα_le hL₁.le]
      have h2 : (L₀ + L₁) * M ^ α ≤ (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ (α / 2) :=
        mul_le_mul_of_nonneg_left hM_le (by linarith)
      linarith
    have hpow_le : (1 + 4 * τ₂ ^ 2) ^ (α / 2) * (1 + 4 * τ₂ ^ 2) ≤ (1 + 4 * τ₂ ^ 2) ^ 2 := by
      have hbase : 1 ≤ 1 + 4 * τ₂ ^ 2 := by linarith [sq_nonneg τ₂]
      calc (1 + 4 * τ₂ ^ 2) ^ (α / 2) * (1 + 4 * τ₂ ^ 2)
          = (1 + 4 * τ₂ ^ 2) ^ (α / 2 + 1) := by
              rw [Real.rpow_add (by positivity), Real.rpow_one]
        _ ≤ (1 + 4 * τ₂ ^ 2) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
        _ = (1 + 4 * τ₂ ^ 2) ^ 2 := Real.rpow_two _
    have hdiv_le : (L₀ + L₁ * g ^ α) / h ^ (2 * β) ≤ L₀ + L₁ * g ^ α :=
      div_le_self (add_nonneg hL₀.le (mul_nonneg hL₁.le (Real.rpow_nonneg hg α))) hh2β_ge1
    have hterm1 : (1 / 2 : ℝ) * γ ^ 2 * ((L₀ + L₁ * g ^ α) / h ^ (2 * β)) * (4 * τ₂ ^ 2) ≤
        (1 / 2 : ℝ) * γ ^ 2 * (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ 2 := by
      have h4τ : 4 * τ₂ ^ 2 ≤ 1 + 4 * τ₂ ^ 2 := by linarith
      have hcomb : ((L₀ + L₁ * g ^ α) / h ^ (2 * β)) * (4 * τ₂ ^ 2) ≤
          (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ 2 := by
        calc ((L₀ + L₁ * g ^ α) / h ^ (2 * β)) * (4 * τ₂ ^ 2)
            ≤ (L₀ + L₁ * g ^ α) * (1 + 4 * τ₂ ^ 2) :=
              mul_le_mul hdiv_le h4τ (by positivity)
                (add_nonneg hL₀.le (mul_nonneg hL₁.le (Real.rpow_nonneg hg α)))
          _ ≤ ((L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ (α / 2)) * (1 + 4 * τ₂ ^ 2) :=
              mul_le_mul_of_nonneg_right hL_le (by positivity)
          _ = (L₀ + L₁) * ((1 + 4 * τ₂ ^ 2) ^ (α / 2) * (1 + 4 * τ₂ ^ 2)) := by ring
          _ ≤ (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ 2 :=
              mul_le_mul_of_nonneg_left hpow_le (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (1 / 2 : ℝ) * γ ^ 2)
      linarith
    have hnonneg2 : 0 ≤ (γ / (4 * h ^ β)) * g ^ 2 := by positivity
    linarith
  · push Not at hgM
    have hg_gt1 : 1 < g := lt_of_le_of_lt hM_ge1 hgM
    have hg_sq : 4 * τ₂ ^ 2 / (2 * τ₁ ^ 2 + 1) ≤ g ^ 2 := by
      have hsq : M ^ 2 < g ^ 2 := by nlinarith
      linarith
    have hL₀_part : (1 / 2 : ℝ) * γ ^ 2 * (L₀ / h ^ (2 * β)) * (4 * τ₂ ^ 2) ≤
        (γ / (8 * h ^ β)) * g ^ 2 := by
      have hγL₀' : 4 * L₀ * (2 * τ₁ ^ 2 + 1) * γ ≤ 1 := by
        have := (le_div_iff₀ (by positivity : 0 < 4 * L₀ * (2 * τ₁ ^ 2 + 1))).1 hγL₀
        linarith
      have h4τ_le : 4 * τ₂ ^ 2 ≤ (2 * τ₁ ^ 2 + 1) * g ^ 2 := by
        have := (div_le_iff₀ hτ_pos).1 hg_sq; linarith
      have h1 : (1 / 2 : ℝ) * γ ^ 2 * (L₀ / h ^ (2 * β)) * (4 * τ₂ ^ 2) ≤
          (1 / 2 : ℝ) * γ ^ 2 * (L₀ / h ^ β) * (4 * τ₂ ^ 2) := by
        rw [hh2β_eq]
        have hdiv : L₀ / (h ^ β * h ^ β) ≤ L₀ / h ^ β := by
          rw [div_le_div_iff₀ (mul_pos hhβ_pos hhβ_pos) hhβ_pos]
          nlinarith [mul_le_mul_of_nonneg_left hhβ_ge1 (mul_nonneg hL₀.le hhβ_pos.le)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (1 / 2 : ℝ) * γ ^ 2))
          (by positivity : 0 ≤ 4 * τ₂ ^ 2)
      have h2 : (1 / 2 : ℝ) * γ ^ 2 * (L₀ / h ^ β) * (4 * τ₂ ^ 2) ≤
          (γ / (8 * h ^ β)) * g ^ 2 := by
        have h3 : (1 / 2 : ℝ) * γ ^ 2 * (L₀ / h ^ β) * (4 * τ₂ ^ 2) ≤
            (1 / 2 : ℝ) * γ ^ 2 * (L₀ / h ^ β) * ((2 * τ₁ ^ 2 + 1) * g ^ 2) :=
          mul_le_mul_of_nonneg_left h4τ_le (by positivity)
        have h4 : (1 / 2 : ℝ) * γ ^ 2 * (L₀ / h ^ β) * ((2 * τ₁ ^ 2 + 1) * g ^ 2) =
            (4 * L₀ * (2 * τ₁ ^ 2 + 1) * γ) * ((γ / (8 * h ^ β)) * g ^ 2) := by
          field_simp [hhβ_pos.ne']; ring
        rw [h4] at h3
        exact h3.trans (mul_le_of_le_one_left (by positivity) hγL₀')
      exact h1.trans h2
    have hL₁_part : (1 / 2 : ℝ) * γ ^ 2 * (L₁ * g ^ α / h ^ (2 * β)) * (4 * τ₂ ^ 2) ≤
        (γ / (8 * h ^ β)) * g ^ 2 := by
      have hg_αβ : g ^ α ≤ g ^ β := Real.rpow_le_rpow_of_exponent_le hg_gt1.le hαβ
      have h4τ_le : 4 * τ₂ ^ 2 ≤ (2 * τ₁ ^ 2 + 1) * g ^ 2 := by
        have := (div_le_iff₀ hτ_pos).1 hg_sq; linarith
      have hnum : (1 / 2 : ℝ) * γ ^ 2 * (L₁ * g ^ α) * (4 * τ₂ ^ 2) ≤
          (γ / 8) * h ^ β * g ^ 2 := by
        have hstep1 : L₁ * g ^ α * (4 * τ₂ ^ 2) ≤ L₁ * g ^ β * ((2 * τ₁ ^ 2 + 1) * g ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hg_αβ hL₁.le) h4τ_le (by positivity) (by positivity)
        have hstep2 : (1 / 2 : ℝ) * γ ^ 2 * (L₁ * g ^ α) * (4 * τ₂ ^ 2) ≤
            (γ / 8) * (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * g ^ β) * g ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hstep1 (by positivity : 0 ≤ (1 / 2 : ℝ) * γ ^ 2)
          linarith
        exact hstep2.trans (by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hhβ (by positivity : 0 ≤ γ / 8)) (sq_nonneg g)
          linarith)
      rw [hh2β_eq]
      calc (1 / 2 : ℝ) * γ ^ 2 * (L₁ * g ^ α / (h ^ β * h ^ β)) * (4 * τ₂ ^ 2)
          = ((1 / 2 : ℝ) * γ ^ 2 * (L₁ * g ^ α) * (4 * τ₂ ^ 2)) / (h ^ β * h ^ β) := by ring
        _ ≤ ((γ / 8) * h ^ β * g ^ 2) / (h ^ β * h ^ β) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (γ / (8 * h ^ β)) * g ^ 2 := by field_simp [hhβ_pos.ne']
    have hsplit : (1 / 2 : ℝ) * γ ^ 2 * ((L₀ + L₁ * g ^ α) / h ^ (2 * β)) * (4 * τ₂ ^ 2) =
        (1 / 2 : ℝ) * γ ^ 2 * (L₀ / h ^ (2 * β)) * (4 * τ₂ ^ 2) +
        (1 / 2 : ℝ) * γ ^ 2 * (L₁ * g ^ α / h ^ (2 * β)) * (4 * τ₂ ^ 2) := by ring
    have hfirst_nn : 0 ≤ (1 / 2 : ℝ) * γ ^ 2 * (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ 2 := by positivity
    have hsum_8 : (γ / (8 * h ^ β)) * g ^ 2 + (γ / (8 * h ^ β)) * g ^ 2 =
        (γ / (4 * h ^ β)) * g ^ 2 := by ring
    linarith

/-- Step-size bound for the quadratic coefficient in IAN-SGD descent:
`γ * (2 * τ₁ ^ 2 + 1) * ((L₀ + L₁ * g ^ α) / h ^ β) ≤ 1 / 2`. -/
theorem ianSgd_coeff_le_half {L₀ L₁ α β τ₁ γ g h : ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hα0 : 0 ≤ α) (hαβ : α ≤ β)
    (hγ_pos : 0 < γ) (hγL₀ : γ ≤ 1 / (4 * L₀ * (2 * τ₁ ^ 2 + 1)))
    (hγL₁ : γ ≤ 1 / (4 * L₁ * (2 * τ₁ ^ 2 + 1)))
    (hg : 0 ≤ g) (hh : 1 ≤ h) (hhβ : 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * g ^ β ≤ h ^ β) :
    γ * (2 * τ₁ ^ 2 + 1) * ((L₀ + L₁ * g ^ α) / h ^ β) ≤ 1 / 2 := by
  have hβ0 : 0 ≤ β := hα0.trans hαβ
  have hτ_pos : 0 < 2 * τ₁ ^ 2 + 1 := by positivity
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh
  have hhβ_ge1 : 1 ≤ h ^ β := Real.one_le_rpow hh hβ0
  have hhβ_pos : 0 < h ^ β := lt_of_lt_of_le zero_lt_one hhβ_ge1
  have hL₀_part : γ * (2 * τ₁ ^ 2 + 1) * (L₀ / h ^ β) ≤ 1 / 4 := by
    have h1 : γ * (2 * τ₁ ^ 2 + 1) * L₀ ≤ 1 / 4 := by
      have := (le_div_iff₀ (by positivity : 0 < 4 * L₀ * (2 * τ₁ ^ 2 + 1))).1 hγL₀
      linarith
    have h2 : L₀ / h ^ β ≤ L₀ := div_le_self hL₀.le hhβ_ge1
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hγ_pos.le hτ_pos.le)]
  have hL₁_part : γ * (2 * τ₁ ^ 2 + 1) * (L₁ * g ^ α / h ^ β) ≤ 1 / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hhβ_pos]
    have hc_pos : 0 < 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) := by positivity
    have hc_le1 : 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) ≤ 1 := by
      have := (le_div_iff₀ (by positivity : 0 < 4 * L₁ * (2 * τ₁ ^ 2 + 1))).1 hγL₁
      linarith
    rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
    · have hα_eq0 : α = 0 := le_antisymm hαβ hα0
      rw [hα_eq0, Real.rpow_zero, Real.rpow_zero, mul_one]
      linarith
    · have hα_div_β : 0 ≤ α / β ∧ α / β ≤ 1 := ⟨div_nonneg hα0 hβ_pos.le, (div_le_one hβ_pos).2 hαβ⟩
      have h1 : (h ^ β) ^ (α / β) ≤ h ^ β := by
        rw [← Real.rpow_mul hh_pos.le, mul_div_cancel₀ _ hβ_pos.ne']
        exact Real.rpow_le_rpow_of_exponent_le hh hαβ
      have h2 : (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * g ^ β) ^ (α / β) ≤ (h ^ β) ^ (α / β) :=
        Real.rpow_le_rpow (by positivity) hhβ hα_div_β.1
      rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hg β), ← Real.rpow_mul hg,
        mul_div_cancel₀ _ hβ_pos.ne'] at h2
      have h3 : 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) ≤ (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (α / β) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hc_pos hc_le1 hα_div_β.2
      have h4 : 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * g ^ α ≤ h ^ β :=
        (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hg α)).trans (h2.trans h1)
      linarith
  have hsplit : γ * (2 * τ₁ ^ 2 + 1) * ((L₀ + L₁ * g ^ α) / h ^ β) =
      γ * (2 * τ₁ ^ 2 + 1) * (L₀ / h ^ β) + γ * (2 * τ₁ ^ 2 + 1) * (L₁ * g ^ α / h ^ β) := by
    ring
  linarith

/-- Lower bound on `γ * g ^ 2 / hβ` eliminating dependence on the auxiliary stochastic norm `g'`. -/
theorem ianSgd_progress_lower_bound {L₁ β τ₁ τ₂ γ g g' : ℝ}
    (hL₁ : 0 < L₁) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hτ₁0 : 0 ≤ τ₁) (hτ₁1 : τ₁ < 1) (hτ₂ : 0 < τ₂)
    (hγ_pos : 0 < γ)
    (hγτ₂ : γ ≤ 1 / (8 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 * τ₂ / (1 - τ₁)) ^ β))
    (hg : 0 ≤ g) (hg' : 0 ≤ g') (herr : g' ≤ (1 + τ₁) * g + τ₂) :
    let A := 1 / (1 - τ₁)
    let δ := τ₂ / (1 - τ₁)
    let C₁ := (1 + τ₁) / (1 - τ₁)
    let hβ := max 1 (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * (A * g' + δ) ^ β)
    min (γ * g ^ 2) (g ^ (2 - β) / (4 * (2 * C₁) ^ β * L₁ * (2 * τ₁ ^ 2 + 1))) ≤
      γ * g ^ 2 / hβ := by
  intro A δ C₁ hβ
  have h1τ : 0 < 1 - τ₁ := sub_pos.2 hτ₁1
  have hτ_pos : 0 < 2 * τ₁ ^ 2 + 1 := by positivity
  have hC₁_pos : 0 < C₁ := div_pos (by linarith) h1τ
  set C₂ : ℝ := 2 * τ₂ / (1 - τ₁)
  have hC₂_pos : 0 < C₂ := div_pos (by linarith) h1τ
  have hAδ_le : A * g' + δ ≤ C₁ * g + C₂ := by
    have hmul := mul_le_mul_of_nonneg_left herr (div_nonneg zero_le_one h1τ.le)
    calc A * g' + δ ≤ (1 / (1 - τ₁)) * ((1 + τ₁) * g + τ₂) + τ₂ / (1 - τ₁) := by linarith
      _ = C₁ * g + C₂ := by simp only [C₁, C₂]; ring
  have hsum_rpow : (A * g' + δ) ^ β ≤ max ((2 * C₁ * g) ^ β) ((2 * C₂) ^ β) := by
    have hmax : C₁ * g + C₂ ≤ max (2 * C₁ * g) (2 * C₂) := by
      rcases le_total (C₁ * g) C₂ with hle | hge
      · exact (by linarith : C₁ * g + C₂ ≤ 2 * C₂).trans (le_max_right _ _)
      · exact (by linarith : C₁ * g + C₂ ≤ 2 * C₁ * g).trans (le_max_left _ _)
    have h1 := Real.rpow_le_rpow (by positivity) (hAδ_le.trans hmax) hβ0
    rcases le_total (2 * C₁ * g) (2 * C₂) with hle | hge
    · rw [max_eq_right hle] at h1; exact h1.trans (le_max_right _ _)
    · rw [max_eq_left hge] at h1; exact h1.trans (le_max_left _ _)
  have hhβ_pos : 0 < hβ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hhβ_le : hβ ≤ max 1 (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * (2 * C₁ * g) ^ β) := by
    simp only [hβ]
    refine max_le (le_max_left _ _) ?_
    have hmul := mul_le_mul_of_nonneg_left hsum_rpow
      (by positivity : 0 ≤ 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1))
    rcases le_total ((2 * C₁ * g) ^ β) ((2 * C₂) ^ β) with hle | hge
    · rw [max_eq_right hle] at hmul
      have h2β : (2 : ℝ) ^ β ≤ 2 := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ1
      have hC₂_bound : 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * (2 * C₂) ^ β ≤ 1 := by
        rw [Real.mul_rpow zero_le_two hC₂_pos.le]
        have hγ8 : 8 * L₁ * (2 * τ₁ ^ 2 + 1) * C₂ ^ β * γ ≤ 1 := by
          have := (le_div_iff₀ (by positivity : 0 < 8 * L₁ * (2 * τ₁ ^ 2 + 1) * C₂ ^ β)).1 hγτ₂
          linarith
        have h1 : 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * ((2 : ℝ) ^ β * C₂ ^ β) ≤
            4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * (2 * C₂ ^ β) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2β (Real.rpow_nonneg hC₂_pos.le β))
            (by positivity)
        linarith
      exact (hmul.trans hC₂_bound).trans (le_max_left _ _)
    · rw [max_eq_left hge] at hmul
      exact hmul.trans (le_max_right _ _)
  rcases eq_or_lt_of_le hg with rfl | hg_pos
  · simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div,
      Real.zero_rpow (by linarith : (2 - β : ℝ) ≠ 0), min_self, le_rfl]
  · have hstep1 : γ * g ^ 2 / max 1 (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * (2 * C₁ * g) ^ β) ≤
        γ * g ^ 2 / hβ :=
      div_le_div_of_nonneg_left (by positivity) hhβ_pos hhβ_le
    refine le_trans ?_ hstep1
    rcases le_total 1 (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * (2 * C₁ * g) ^ β) with hmax | hmax
    · rw [max_eq_right hmax]
      refine (min_le_right _ _).trans_eq ?_
      rw [Real.mul_rpow (by positivity : 0 ≤ 2 * C₁) hg_pos.le]
      have hpow : g ^ 2 / g ^ β = g ^ (2 - β) := by
        rw [Real.rpow_sub hg_pos, Real.rpow_two]
      have hne1 : (2 * C₁) ^ β ≠ 0 := (Real.rpow_pos_of_pos (by positivity) β).ne'
      have hne2 : g ^ β ≠ 0 := (Real.rpow_pos_of_pos hg_pos β).ne'
      calc g ^ (2 - β) / (4 * (2 * C₁) ^ β * L₁ * (2 * τ₁ ^ 2 + 1))
          = (g ^ 2 / g ^ β) / (4 * (2 * C₁) ^ β * L₁ * (2 * τ₁ ^ 2 + 1)) := by rw [hpow]
        _ = γ * g ^ 2 / (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * ((2 * C₁) ^ β * g ^ β)) := by
            field_simp [hL₁.ne', hγ_pos.ne', hτ_pos.ne', hne1, hne2]
    · rw [max_eq_left hmax, div_one]
      exact min_le_left _ _

end PointwiseBounds

/-! ### Measure-theoretic independence and shared one-step expected descent -/

section MeasurableHelpers

variable {E : Type*} [MeasurableSpace E]
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- If `w : Ω → E` and `ξ : Ω → Ξ` are independent with `μ.map ξ = P`, and `S ⊆ E × Ξ` is
measurable with `∀ x, ∀ᵐ y ∂P, (x, y) ∈ S`, then `∀ᵐ ω ∂μ, (w ω, ξ ω) ∈ S`. -/
lemma ae_of_indepFun_forall_ae {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {w : Ω → E} {ξ : Ω → Ξ} (hw : Measurable w) (hξ : Measurable ξ)
    (hind : IndepFun w ξ μ) (hmap : μ.map ξ = P)
    {S : Set (E × Ξ)} (hS : MeasurableSet S) (hP : ∀ x : E, ∀ᵐ y ∂P, (x, y) ∈ S) :
    ∀ᵐ ω ∂μ, (w ω, ξ ω) ∈ S := by
  have hprod : μ.map (fun ω ↦ (w ω, ξ ω)) = (μ.map w).prod P := by
    rw [← hmap]
    exact (indepFun_iff_map_prod_eq_prod_map_map hw.aemeasurable hξ.aemeasurable).1 hind
  have hzero : ((μ.map w).prod P) Sᶜ = 0 := by
    rw [Measure.prod_apply hS.compl]
    have hinner : ∀ x : E, P (Prod.mk x ⁻¹' Sᶜ) = 0 := fun x ↦ by
      have hx := hP x
      rwa [ae_iff] at hx
    exact lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun x ↦ hinner x)
  rw [ae_iff]
  have hpre : (fun ω ↦ (w ω, ξ ω)) ⁻¹' Sᶜ = {ω | ¬ (w ω, ξ ω) ∈ S} := rfl
  rw [← hpre, ← Measure.map_apply (hw.prodMk hξ) hS.compl, hprod, hzero]

/-- Measurability of the `t`-th IAN-SGD iterate when `(x, w) ↦ g x w` is jointly measurable. -/
lemma measurable_ianSgdIterate [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [BorelSpace E] [SecondCountableTopology E]
    {g : Ξ → E → E} (hg : Measurable (Function.uncurry g)) (γ β A Γ δ : ℝ) (w₀ : E)
    {ξ ξ' : ℕ → Ω → Ξ} (hξ : ∀ t, Measurable (ξ t)) (hξ' : ∀ t, Measurable (ξ' t)) (t : ℕ) :
    Measurable (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hg1 : Measurable (fun ω ↦ g (ξ t ω) (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t ω)) :=
      hg.comp ((hξ t).prodMk ih)
    have hg2 : Measurable (fun ω ↦ g (ξ' t ω) (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t ω)) :=
      hg.comp ((hξ' t).prodMk ih)
    have hnorm : Measurable (fun ω ↦ ianSgdNorm A Γ δ (g (ξ' t ω)
        (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t ω))) :=
      measurable_const.max
        (measurable_const.mul ((measurable_const.mul hg2.norm).add measurable_const))
    have hcoeff : Measurable (fun ω ↦ γ / (ianSgdNorm A Γ δ (g (ξ' t ω)
        (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t ω))) ^ β) :=
      measurable_const.div (hnorm.pow_const β)
    exact ih.sub (hcoeff.smul hg1)

end MeasurableHelpers

section StochasticIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Measurability of the affine-error set `{(w, x) | ‖g x w - ∇ F w‖ ≤ τ₁ * ‖∇ F w‖ + τ₂}`. -/
lemma measurableSet_affineGradError [BorelSpace E] [SecondCountableTopology E]
    {F : E → ℝ} {g : Ξ → E → E} (hF : Continuous (∇ F)) (hg_meas : Measurable (Function.uncurry g))
    (τ₁ τ₂ : ℝ) :
    MeasurableSet {p : E × Ξ | ‖g p.2 p.1 - ∇ F p.1‖ ≤ τ₁ * ‖∇ F p.1‖ + τ₂} := by
  have h1 : Measurable (fun p : E × Ξ ↦ ‖g p.2 p.1 - ∇ F p.1‖) :=
    ((hg_meas.comp (measurable_snd.prodMk measurable_fst)).sub
      (hF.measurable.comp measurable_fst)).norm
  have h2 : Measurable (fun p : E × Ξ ↦ τ₁ * ‖∇ F p.1‖ + τ₂) :=
    (measurable_const.mul (hF.measurable.comp measurable_fst).norm).add measurable_const
  exact measurableSet_le h1 h2

/-- Almost-sure boundedness of the `t`-th IAN-SGD iterate starting from deterministic `w₀ : E`,
proved by induction on `t` from linear gradient growth (`IsAsymGenSmooth`) and affine stochastic
gradient error (`HasAffineGradError`). -/
theorem ianSgdIterate_ae_bdd [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {L₀ L₁ α τ₁ τ₂ : ℝ} {F : E → ℝ} {g : Ξ → E → E}
    (hF : IsAsymGenSmooth L₀ L₁ α F)
    (herr : HasAffineGradError P τ₁ τ₂ F g)
    (hg_meas : Measurable (Function.uncurry g))
    {γ β A Γ δ : ℝ} (hγ_pos : 0 < γ) (hβ0 : 0 ≤ β) (w₀ : E)
    {ξ ξ' : ℕ → Ω → Ξ}
    (hξ_meas : ∀ t, Measurable (ξ t)) (hξ'_meas : ∀ t, Measurable (ξ' t))
    (hξ_map : ∀ t, μ.map (ξ t) = P)
    {T : ℕ}
    (hind_wx : ∀ t < T, IndepFun (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t) (ξ t) μ) :
    ∀ t ≤ T, ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ ω ∂μ, ‖ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t ω‖ ≤ R := by
  intro t ht
  set w : ℕ → Ω → E := ianSgdIterate g γ β A Γ δ w₀ ξ ξ'
  induction t with
  | zero => exact ⟨‖w₀‖, norm_nonneg w₀, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩
  | succ t ih =>
    obtain ⟨R, hR0, hR⟩ := ih (Nat.le_of_succ_le ht)
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    have hwt_meas : Measurable (w t) :=
      measurable_ianSgdIterate hg_meas γ β A Γ δ w₀ hξ_meas hξ'_meas t
    have hae_x : ∀ᵐ ω ∂μ, ‖g (ξ t ω) (w t ω) - ∇ F (w t ω)‖ ≤ τ₁ * ‖∇ F (w t ω)‖ + τ₂ :=
      ae_of_indepFun_forall_ae hwt_meas (hξ_meas t) (hind_wx t ht_lt) (hξ_map t)
        (measurableSet_affineGradError hF.continuous_gradient hg_meas τ₁ τ₂) herr.2.2.2
    set K0 : ℝ := L₀ + L₁ * ‖∇ F 0‖ ^ α
    have hK0 : 0 ≤ K0 := add_nonneg hF.L₀_pos.le
      (mul_nonneg hF.L₁_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
    set G0 : ℝ := ‖∇ F 0‖ + K0 * R
    have hG0 : 0 ≤ G0 := by positivity
    refine ⟨R + γ * ((1 + τ₁) * G0 + τ₂), by
      have : 0 ≤ (1 + τ₁) * G0 + τ₂ := by
        linarith [herr.1, herr.2.2.1, mul_nonneg (by linarith [herr.1] : 0 ≤ 1 + τ₁) hG0]
      positivity, ?_⟩
    filter_upwards [hR, hae_x] with ω hωR hωx
    have hgrad_le : ‖∇ F (w t ω)‖ ≤ G0 := by
      have h1 := hF.norm_gradient_le_add_mul 0 (w t ω)
      rw [sub_zero] at h1
      linarith [mul_le_mul_of_nonneg_left hωR hK0]
    have hg_le : ‖g (ξ t ω) (w t ω)‖ ≤ (1 + τ₁) * G0 + τ₂ := by
      have h1 := (norm_bounds_of_affine_error herr.2.1 hωx).2
      linarith [mul_le_mul_of_nonneg_left hgrad_le (by linarith [herr.1] : 0 ≤ 1 + τ₁)]
    have hh_ge1 : 1 ≤ (ianSgdNorm A Γ δ (g (ξ' t ω) (w t ω))) ^ β :=
      Real.one_le_rpow (one_le_ianSgdNorm _ _ _ _) hβ0
    have hstep : ‖w (t + 1) ω - w t ω‖ ≤ γ * ((1 + τ₁) * G0 + τ₂) := by
      have hsub : w (t + 1) ω - w t ω =
          -((γ / (ianSgdNorm A Γ δ (g (ξ' t ω) (w t ω))) ^ β) • g (ξ t ω) (w t ω)) := by
        simp only [w, ianSgdIterate_succ]
        rw [ianSgdStep_def]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hγ_pos.le (le_trans zero_le_one hh_ge1))]
      exact mul_le_mul (div_le_self hγ_pos.le hh_ge1) hg_le (norm_nonneg _) hγ_pos.le
    have htri : ‖w (t + 1) ω‖ ≤ ‖w (t + 1) ω - w t ω‖ + ‖w t ω‖ := by
      simpa [sub_add_cancel] using norm_add_le (w (t + 1) ω - w t ω) (w t ω)
    linarith

private lemma measurable_ianSgd_linFun {F : E → ℝ} {g : Ξ → E → E}
    [BorelSpace E] [SecondCountableTopology E]
    (hF : Continuous (∇ F)) (hg : Measurable (Function.uncurry g))
    (γ β A Γ δ : ℝ) :
    Measurable (fun p : (E × Ξ) × Ξ ↦
      -(γ / (ianSgdNorm A Γ δ (g p.1.2 p.1.1)) ^ β) * ⟪∇ F p.1.1, g p.2 p.1.1⟫) := by
  have hp11 : Measurable (fun p : (E × Ξ) × Ξ ↦ p.1.1) := measurable_fst.comp measurable_fst
  have hp12 : Measurable (fun p : (E × Ξ) × Ξ ↦ p.1.2) := measurable_snd.comp measurable_fst
  have hp2 : Measurable (fun p : (E × Ξ) × Ξ ↦ p.2) := measurable_snd
  have hg1 : Measurable (fun p : (E × Ξ) × Ξ ↦ g p.1.2 p.1.1) := hg.comp (hp12.prodMk hp11)
  have hg2 : Measurable (fun p : (E × Ξ) × Ξ ↦ g p.2 p.1.1) := hg.comp (hp2.prodMk hp11)
  have hgrad : Measurable (fun p : (E × Ξ) × Ξ ↦ ∇ F p.1.1) := hF.measurable.comp hp11
  have hnorm : Measurable (fun p : (E × Ξ) × Ξ ↦ ianSgdNorm A Γ δ (g p.1.2 p.1.1)) :=
    measurable_const.max
      (measurable_const.mul ((measurable_const.mul hg1.norm).add measurable_const))
  have h1 : Measurable (fun p : (E × Ξ) × Ξ ↦ -(γ / (ianSgdNorm A Γ δ (g p.1.2 p.1.1)) ^ β)) :=
    (measurable_const.div (hnorm.pow_const β)).neg
  have h2 : Measurable (fun p : (E × Ξ) × Ξ ↦ ⟪∇ F p.1.1, g p.2 p.1.1⟫) :=
    continuous_inner.measurable.comp (hgrad.prodMk hg2)
  exact h1.mul h2

omit [MeasurableSpace E] [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private lemma abs_le_of_isAsymGenSmooth_norm_le {L₀ L₁ α : ℝ} {F : E → ℝ}
    (hF : IsAsymGenSmooth L₀ L₁ α F) (B : ℝ) (v : E) (hv : ‖v‖ ≤ B) :
    |F v| ≤ |F 0| + ‖∇ F 0‖ * B + (1 / 2 : ℝ) * (L₀ + L₁ * ‖∇ F 0‖ ^ α) * B ^ 2 := by
  set K0 : ℝ := L₀ + L₁ * ‖∇ F 0‖ ^ α
  have hK0 : 0 ≤ K0 :=
    add_nonneg hF.L₀_pos.le (mul_nonneg hF.L₁_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
  have habs := hF.abs_sub_sub_inner_le v 0
  rw [sub_zero] at habs
  have h1 : |F v - F 0| ≤ ‖∇ F 0‖ * ‖v‖ + (1 / 2 : ℝ) * K0 * ‖v‖ ^ 2 := by
    have htri : |F v - F 0| ≤ |F v - F 0 - ⟪∇ F 0, v⟫| + |⟪∇ F 0, v⟫| := by
      simpa [sub_add_cancel] using abs_add_le (F v - F 0 - ⟪∇ F 0, v⟫) ⟪∇ F 0, v⟫
    linarith [abs_real_inner_le_norm (∇ F 0) v]
  have h2 : |F v| ≤ |F 0| + |F v - F 0| := by
    have := abs_add_le (F v - F 0) (F 0)
    rw [sub_add_cancel] at this
    linarith
  have hsq : ‖v‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
  nlinarith [mul_le_mul_of_nonneg_left hv (norm_nonneg (∇ F 0)), mul_le_mul_of_nonneg_left hsq hK0]

private lemma ianSgd_one_step_lin_eval [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {L₀ L₁ α β τ₁ τ₂ γ A Γ δ G0 : ℝ} {F : E → ℝ} {g : Ξ → E → E}
    (hF : IsAsymGenSmooth L₀ L₁ α F)
    (hunb : IsUnbiasedStochasticGrad P F g)
    (herr : HasAffineGradError P τ₁ τ₂ F g)
    (hg_meas : Measurable (Function.uncurry g))
    (hβ0 : 0 ≤ β) (hγ_pos : 0 < γ) (hG0 : 0 ≤ G0)
    {wt : Ω → E} {x x' : Ω → Ξ}
    (hwt_meas : Measurable wt) (hx_meas : Measurable x) (hx'_meas : Measurable x')
    (hx_map : μ.map x = P)
    (hind_pair : IndepFun (fun ω ↦ (wt ω, x' ω)) x μ)
    (hgrad_bdd : ∀ᵐ ω ∂μ, ‖∇ F (wt ω)‖ ≤ G0)
    (hae_x : ∀ᵐ ω ∂μ, ‖g (x ω) (wt ω) - ∇ F (wt ω)‖ ≤ τ₁ * ‖∇ F (wt ω)‖ + τ₂) :
    let ht := fun ω ↦ ianSgdNorm A Γ δ (g (x' ω) (wt ω))
    Integrable (fun ω ↦ -(γ / (ht ω) ^ β) * ⟪∇ F (wt ω), g (x ω) (wt ω)⟫) μ ∧
    ∫ ω, -(γ / (ht ω) ^ β) * ⟪∇ F (wt ω), g (x ω) (wt ω)⟫ ∂μ =
      ∫ ω, -(γ / (ht ω) ^ β) * ‖∇ F (wt ω)‖ ^ 2 ∂μ := by
  intro ht
  have hgx_meas : Measurable (fun ω ↦ g (x ω) (wt ω)) := hg_meas.comp (hx_meas.prodMk hwt_meas)
  have hgx'_meas : Measurable (fun ω ↦ g (x' ω) (wt ω)) := hg_meas.comp (hx'_meas.prodMk hwt_meas)
  have hht_meas : Measurable ht :=
    measurable_const.max
      (measurable_const.mul ((measurable_const.mul hgx'_meas.norm).add measurable_const))
  have hgrad_meas : Measurable (fun ω ↦ ∇ F (wt ω)) :=
    hF.continuous_gradient.measurable.comp hwt_meas
  let linFun : (E × Ξ) × Ξ → ℝ := fun p ↦
    -(γ / (ianSgdNorm A Γ δ (g p.1.2 p.1.1)) ^ β) * ⟪∇ F p.1.1, g p.2 p.1.1⟫
  have hlin_meas : Measurable linFun :=
    measurable_ianSgd_linFun hF.continuous_gradient hg_meas γ β A Γ δ
  have hInt_lin_ω : Integrable (fun ω ↦ -(γ / (ht ω) ^ β) * ⟪∇ F (wt ω), g (x ω) (wt ω)⟫) μ := by
    have hmeas : Measurable (fun ω ↦ -(γ / (ht ω) ^ β) * ⟪∇ F (wt ω), g (x ω) (wt ω)⟫) :=
      ((measurable_const.div (hht_meas.pow_const β)).neg).mul
        (continuous_inner.measurable.comp (hgrad_meas.prodMk hgx_meas))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (γ * (G0 * ((1 + τ₁) * G0 + τ₂))) ?_
    filter_upwards [hgrad_bdd, hae_x] with ω hωG hωx
    have hg_le : ‖g (x ω) (wt ω)‖ ≤ (1 + τ₁) * G0 + τ₂ := by
      have h1 := (norm_bounds_of_affine_error herr.2.1 hωx).2
      linarith [mul_le_mul_of_nonneg_left hωG (by linarith [herr.1] : 0 ≤ 1 + τ₁)]
    have hh_ge1 : 1 ≤ (ht ω) ^ β := Real.one_le_rpow (one_le_ianSgdNorm _ _ _ _) hβ0
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ γ / (ht ω) ^ β)]
    exact mul_le_mul (div_le_self hγ_pos.le hh_ge1)
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul hωG hg_le (norm_nonneg _) hG0))
      (abs_nonneg _) hγ_pos.le
  refine ⟨hInt_lin_ω, ?_⟩
  have hprod_map : μ.map (fun ω ↦ ((wt ω, x' ω), x ω)) =
      (μ.map (fun ω ↦ (wt ω, x' ω))).prod P := by
    rw [← hx_map]
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (hwt_meas.prodMk hx'_meas).aemeasurable hx_meas.aemeasurable).1 hind_pair
  have hInt_lin_prod : Integrable linFun ((μ.map (fun ω ↦ (wt ω, x' ω))).prod P) := by
    rw [← hprod_map]
    exact (integrable_map_measure hlin_meas.aestronglyMeasurable
      ((hwt_meas.prodMk hx'_meas).prodMk hx_meas).aemeasurable).2 hInt_lin_ω
  have h1 : ∫ ω, -(γ / (ht ω) ^ β) * ⟪∇ F (wt ω), g (x ω) (wt ω)⟫ ∂μ =
      ∫ p, linFun p ∂(μ.map (fun ω ↦ ((wt ω, x' ω), x ω))) := by
    rw [integral_map ((hwt_meas.prodMk hx'_meas).prodMk hx_meas).aemeasurable
      hlin_meas.aestronglyMeasurable]
  rw [h1, hprod_map, integral_prod linFun hInt_lin_prod]
  have hinner_eq : ∀ q : E × Ξ, ∫ y, linFun (q, y) ∂P =
      -(γ / (ianSgdNorm A Γ δ (g q.2 q.1)) ^ β) * ‖∇ F q.1‖ ^ 2 := by
    intro q
    simp only [linFun]
    rw [integral_const_mul]
    congr 1
    have hgq_int : Integrable (fun y ↦ g y q.1) P := by
      have hmeas_y : Measurable (fun y ↦ g y q.1) :=
        hg_meas.comp (measurable_id.prodMk measurable_const)
      refine Integrable.of_bound hmeas_y.aestronglyMeasurable ((1 + τ₁) * ‖∇ F q.1‖ + τ₂) ?_
      filter_upwards [herr.2.2.2 q.1] with y hy
      exact (norm_bounds_of_affine_error herr.2.1 hy).2
    have hcomm := (innerSL ℝ (∇ F q.1)).integral_comp_comm hgq_int
    simp only [innerSL_apply_apply] at hcomm
    rw [hcomm, hunb q.1, real_inner_self_eq_norm_sq]
  simp_rw [hinner_eq]
  have hmeas_q : Measurable (fun q : E × Ξ ↦
      -(γ / (ianSgdNorm A Γ δ (g q.2 q.1)) ^ β) * ‖∇ F q.1‖ ^ 2) :=
    ((measurable_const.div
      ((measurable_const.max
        (measurable_const.mul
          ((measurable_const.mul
            (hg_meas.comp (measurable_snd.prodMk measurable_fst)).norm).add
            measurable_const))).pow_const β)).neg).mul
      ((hF.continuous_gradient.measurable.comp measurable_fst).norm.pow_const 2)
  rw [integral_map (hwt_meas.prodMk hx'_meas).aemeasurable hmeas_q.aestronglyMeasurable]

/-- Shared one-step descent identity/bound before absorbing the noise term, valid for any scaling
parameter `Γ : ℝ` and exponent `0 ≤ β`: establishes integrability of `F (wt)`, `F (wt1)`,
`(γ / (4 * h ^ β)) * ‖∇ F (wt)‖ ^ 2`, and `quadBdd`, together with
`∫ F (wt1) - ∫ F (wt) ≤ ∫ (-(γ / h ^ β) * ‖∇ F (wt)‖ ^ 2 + quadBdd)`. -/
lemma ianSgd_one_step_raw_bound [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {L₀ L₁ α β τ₁ τ₂ γ Γ : ℝ} {F : E → ℝ} {g : Ξ → E → E}
    (hF : IsAsymGenSmooth L₀ L₁ α F)
    (hunb : IsUnbiasedStochasticGrad P F g)
    (herr : HasAffineGradError P τ₁ τ₂ F g)
    (hg_meas : Measurable (Function.uncurry g))
    (hβ0 : 0 ≤ β) (hγ_pos : 0 < γ)
    {wt : Ω → E} {x x' : Ω → Ξ}
    (hwt_meas : Measurable wt) (hx_meas : Measurable x) (hx'_meas : Measurable x')
    (hx_map : μ.map x = P)
    (hind_pair : IndepFun (fun ω ↦ (wt ω, x' ω)) x μ)
    (hwt_bdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ ω ∂μ, ‖wt ω‖ ≤ R) :
    let A := 1 / (1 - τ₁)
    let δ := τ₂ / (1 - τ₁)
    let wt1 := fun ω ↦ ianSgdStep γ β A Γ δ (g (x ω) (wt ω)) (g (x' ω) (wt ω)) (wt ω)
    let ht := fun ω ↦ ianSgdNorm A Γ δ (g (x' ω) (wt ω))
    let quadBdd : Ω → ℝ := fun ω ↦
      (1 / 2 : ℝ) * γ ^ 2 * (L₀ + L₁ * ‖∇ F (wt ω)‖ ^ α) *
        (((4 * τ₁ ^ 2 + 2) * ‖∇ F (wt ω)‖ ^ 2 + 4 * τ₂ ^ 2) / (ht ω) ^ (2 * β))
    Integrable (fun ω ↦ F (wt ω)) μ ∧
    Integrable (fun ω ↦ F (wt1 ω)) μ ∧
    Integrable (fun ω ↦ (γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2) μ ∧
    Integrable quadBdd μ ∧
    ∫ ω, F (wt1 ω) ∂μ - ∫ ω, F (wt ω) ∂μ ≤
      ∫ ω, (-(γ / (ht ω) ^ β) * ‖∇ F (wt ω)‖ ^ 2 + quadBdd ω) ∂μ := by
  intro A δ wt1 ht quadBdd
  obtain ⟨R, hR0, hR⟩ := hwt_bdd
  have hgx_meas : Measurable (fun ω ↦ g (x ω) (wt ω)) := hg_meas.comp (hx_meas.prodMk hwt_meas)
  have hgx'_meas : Measurable (fun ω ↦ g (x' ω) (wt ω)) := hg_meas.comp (hx'_meas.prodMk hwt_meas)
  have hht_meas : Measurable ht :=
    measurable_const.max
      (measurable_const.mul ((measurable_const.mul hgx'_meas.norm).add measurable_const))
  have hwt1_meas : Measurable wt1 := by
    change Measurable (fun ω ↦ wt ω - (γ / (ht ω) ^ β) • g (x ω) (wt ω))
    exact hwt_meas.sub ((measurable_const.div (hht_meas.pow_const β)).smul hgx_meas)
  have hgrad_meas : Measurable (fun ω ↦ ∇ F (wt ω)) :=
    hF.continuous_gradient.measurable.comp hwt_meas
  have hFwt_meas : Measurable (fun ω ↦ F (wt ω)) :=
    hF.differentiable.continuous.measurable.comp hwt_meas
  have hFwt1_meas : Measurable (fun ω ↦ F (wt1 ω)) :=
    hF.differentiable.continuous.measurable.comp hwt1_meas
  have hind_wx : IndepFun wt x μ := hind_pair.comp measurable_fst measurable_id
  have hae_x : ∀ᵐ ω ∂μ, ‖g (x ω) (wt ω) - ∇ F (wt ω)‖ ≤ τ₁ * ‖∇ F (wt ω)‖ + τ₂ :=
    ae_of_indepFun_forall_ae hwt_meas hx_meas hind_wx hx_map
      (measurableSet_affineGradError hF.continuous_gradient hg_meas τ₁ τ₂) herr.2.2.2
  set K0 : ℝ := L₀ + L₁ * ‖∇ F 0‖ ^ α
  have hK0 : 0 ≤ K0 :=
    add_nonneg hF.L₀_pos.le (mul_nonneg hF.L₁_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
  set G0 : ℝ := ‖∇ F 0‖ + K0 * R
  have hG0 : 0 ≤ G0 := by positivity
  have hgrad_bdd : ∀ᵐ ω ∂μ, ‖∇ F (wt ω)‖ ≤ G0 := by
    filter_upwards [hR] with ω hω
    have h1 := hF.norm_gradient_le_add_mul 0 (wt ω)
    rw [sub_zero] at h1
    linarith [mul_le_mul_of_nonneg_left hω hK0]
  have hInt_Fwt : Integrable (fun ω ↦ F (wt ω)) μ := by
    refine Integrable.of_bound hFwt_meas.aestronglyMeasurable
      (|F 0| + ‖∇ F 0‖ * R + (1 / 2 : ℝ) * K0 * R ^ 2) ?_
    filter_upwards [hR] with ω hω
    simpa [Real.norm_eq_abs] using abs_le_of_isAsymGenSmooth_norm_le hF R (wt ω) hω
  set R1 : ℝ := R + γ * ((1 + τ₁) * G0 + τ₂)
  have hwt1_bdd : ∀ᵐ ω ∂μ, ‖wt1 ω‖ ≤ R1 := by
    filter_upwards [hR, hgrad_bdd, hae_x] with ω hωR hωG hωx
    have hg_le : ‖g (x ω) (wt ω)‖ ≤ (1 + τ₁) * G0 + τ₂ := by
      have h1 := (norm_bounds_of_affine_error herr.2.1 hωx).2
      linarith [mul_le_mul_of_nonneg_left hωG (by linarith [herr.1] : 0 ≤ 1 + τ₁)]
    have hh_ge1 : 1 ≤ (ht ω) ^ β := Real.one_le_rpow (one_le_ianSgdNorm _ _ _ _) hβ0
    have hstep : ‖wt1 ω - wt ω‖ ≤ γ * ((1 + τ₁) * G0 + τ₂) := by
      have hsub : wt1 ω - wt ω = -((γ / (ht ω) ^ β) • g (x ω) (wt ω)) := by
        simp only [wt1, ht, ianSgdStep]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hγ_pos.le (le_trans zero_le_one hh_ge1))]
      exact mul_le_mul (div_le_self hγ_pos.le hh_ge1) hg_le (norm_nonneg _) hγ_pos.le
    have htri : ‖wt1 ω‖ ≤ ‖wt1 ω - wt ω‖ + ‖wt ω‖ := by
      simpa [sub_add_cancel] using norm_add_le (wt1 ω - wt ω) (wt ω)
    linarith
  have hInt_Fwt1 : Integrable (fun ω ↦ F (wt1 ω)) μ := by
    refine Integrable.of_bound hFwt1_meas.aestronglyMeasurable
      (|F 0| + ‖∇ F 0‖ * R1 + (1 / 2 : ℝ) * K0 * R1 ^ 2) ?_
    filter_upwards [hwt1_bdd] with ω hω
    simpa [Real.norm_eq_abs] using abs_le_of_isAsymGenSmooth_norm_le hF R1 (wt1 ω) hω
  have hInt_lhs : Integrable (fun ω ↦ (γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2) μ := by
    have hmeas : Measurable (fun ω ↦ (γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2) :=
      (measurable_const.div (measurable_const.mul (hht_meas.pow_const β))).mul
        (hgrad_meas.norm.pow_const 2)
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((γ / 4) * G0 ^ 2) ?_
    filter_upwards [hgrad_bdd] with ω hωG
    have hh_ge1 : 1 ≤ (ht ω) ^ β := Real.one_le_rpow (one_le_ianSgdNorm _ _ _ _) hβ0
    have hnn : 0 ≤ (γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hdiv : γ / (4 * (ht ω) ^ β) ≤ γ / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact mul_le_mul hdiv (pow_le_pow_left₀ (norm_nonneg _) hωG 2) (sq_nonneg _) (by positivity)
  have hInt_quadBdd : Integrable quadBdd μ := by
    have hmeas : Measurable quadBdd :=
      ((measurable_const.mul
        (measurable_const.add (measurable_const.mul (hgrad_meas.norm.pow_const α)))).mul
        (((measurable_const.mul (hgrad_meas.norm.pow_const 2)).add measurable_const).div
          (hht_meas.pow_const (2 * β))))
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      ((1 / 2 : ℝ) * γ ^ 2 * (L₀ + L₁ * G0 ^ α) * ((4 * τ₁ ^ 2 + 2) * G0 ^ 2 + 4 * τ₂ ^ 2)) ?_
    filter_upwards [hgrad_bdd] with ω hωG
    have hh2_ge1 : 1 ≤ (ht ω) ^ (2 * β) :=
      Real.one_le_rpow (one_le_ianSgdNorm _ _ _ _) (by linarith)
    have hnn : 0 ≤ quadBdd ω := by
      simp only [quadBdd]
      have : 0 ≤ L₀ + L₁ * ‖∇ F (wt ω)‖ ^ α :=
        add_nonneg hF.L₀_pos.le (mul_nonneg hF.L₁_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
      have : 0 ≤ (4 * τ₁ ^ 2 + 2) * ‖∇ F (wt ω)‖ ^ 2 + 4 * τ₂ ^ 2 := by positivity
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    simp only [quadBdd]
    have h1 : L₀ + L₁ * ‖∇ F (wt ω)‖ ^ α ≤ L₀ + L₁ * G0 ^ α :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hωG hF.alpha_nonneg) hF.L₁_pos.le) L₀
    have h2 : ((4 * τ₁ ^ 2 + 2) * ‖∇ F (wt ω)‖ ^ 2 + 4 * τ₂ ^ 2) / (ht ω) ^ (2 * β) ≤
        (4 * τ₁ ^ 2 + 2) * G0 ^ 2 + 4 * τ₂ ^ 2 := by
      refine (div_le_self (by positivity) hh2_ge1).trans ?_
      have hsq : ‖∇ F (wt ω)‖ ^ 2 ≤ G0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hωG 2
      nlinarith [sq_nonneg τ₁]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity)
      (mul_nonneg (by positivity)
        (add_nonneg hF.L₀_pos.le (mul_nonneg hF.L₁_pos.le (Real.rpow_nonneg hG0 α))))
  refine ⟨hInt_Fwt, hInt_Fwt1, hInt_lhs, hInt_quadBdd, ?_⟩
  obtain ⟨hInt_lin_ω, hlin_eval⟩ := ianSgd_one_step_lin_eval (A := A) (Γ := Γ) (δ := δ)
    hF hunb herr hg_meas hβ0 hγ_pos hG0 hwt_meas hx_meas hx'_meas hx_map hind_pair hgrad_bdd hae_x
  have hpt_desc : ∀ᵐ ω ∂μ, F (wt1 ω) - F (wt ω) ≤
      -(γ / (ht ω) ^ β) * ⟪∇ F (wt ω), g (x ω) (wt ω)⟫ + quadBdd ω := by
    filter_upwards [hae_x] with ω hωx
    have hd := hF.descent (wt1 ω) (wt ω)
    have hsub : wt1 ω - wt ω = -((γ / (ht ω) ^ β) • g (x ω) (wt ω)) := by
      simp only [wt1, ht, ianSgdStep]; abel
    have hhβ_pos : 0 < (ht ω) ^ β := Real.rpow_pos_of_pos (ianSgdNorm_pos _ _ _ _) β
    have hh2β : ((ht ω) ^ β) ^ 2 = (ht ω) ^ (2 * β) := by
      rw [sq, ← Real.rpow_add (ianSgdNorm_pos _ _ _ _)]; congr 1; ring
    rw [hsub, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hγ_pos hhβ_pos)] at hd
    have hnorm_sq : (γ / (ht ω) ^ β * ‖g (x ω) (wt ω)‖) ^ 2 =
        γ ^ 2 * (‖g (x ω) (wt ω)‖ ^ 2 / (ht ω) ^ (2 * β)) := by
      rw [← hh2β]; ring
    rw [hnorm_sq] at hd
    have h2nd := norm_sq_le_of_affine_error hωx
    have hdiv : ‖g (x ω) (wt ω)‖ ^ 2 / (ht ω) ^ (2 * β) ≤
        ((4 * τ₁ ^ 2 + 2) * ‖∇ F (wt ω)‖ ^ 2 + 4 * τ₂ ^ 2) / (ht ω) ^ (2 * β) :=
      div_le_div_of_nonneg_right h2nd (Real.rpow_nonneg (ianSgdNorm_pos _ _ _ _).le _)
    have hLnn : 0 ≤ (1 / 2 : ℝ) * (L₀ + L₁ * ‖∇ F (wt ω)‖ ^ α) * γ ^ 2 := by
      have : 0 ≤ L₀ + L₁ * ‖∇ F (wt ω)‖ ^ α :=
        add_nonneg hF.L₀_pos.le (mul_nonneg hF.L₁_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
      positivity
    have hmul := mul_le_mul_of_nonneg_left hdiv hLnn
    simp only [quadBdd]
    linarith
  have hInt_lin2 : Integrable (fun ω ↦ -(γ / (ht ω) ^ β) * ‖∇ F (wt ω)‖ ^ 2) μ := by
    have heq : (fun ω ↦ -(γ / (ht ω) ^ β) * ‖∇ F (wt ω)‖ ^ 2) =
        fun ω ↦ (-4 : ℝ) * ((γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2) := by
      ext ω; ring
    rw [heq]; exact hInt_lhs.const_mul (-4)
  have hint1 : ∫ ω, (F (wt1 ω) - F (wt ω)) ∂μ ≤
      ∫ ω, (-(γ / (ht ω) ^ β) * ⟪∇ F (wt ω), g (x ω) (wt ω)⟫ + quadBdd ω) ∂μ :=
    integral_mono_ae (hInt_Fwt1.sub hInt_Fwt) (hInt_lin_ω.add hInt_quadBdd) hpt_desc
  rw [integral_sub hInt_Fwt1 hInt_Fwt, integral_add hInt_lin_ω hInt_quadBdd, hlin_eval,
    ← integral_add hInt_lin2 hInt_quadBdd] at hint1
  exact hint1

private lemma ianSgd_one_step_expected_descent_core [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {L₀ L₁ α β τ₁ τ₂ γ Γ : ℝ} {F : E → ℝ} {g : Ξ → E → E}
    (hF : IsAsymGenSmooth L₀ L₁ α F)
    (hunb : IsUnbiasedStochasticGrad P F g)
    (herr : HasAffineGradError P τ₁ τ₂ F g)
    (hg_meas : Measurable (Function.uncurry g))
    (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (hγ_pos : 0 < γ)
    (hγL₀ : γ ≤ 1 / (4 * L₀ * (2 * τ₁ ^ 2 + 1)))
    (hγL₁ : γ ≤ 1 / (4 * L₁ * (2 * τ₁ ^ 2 + 1)))
    (hhβ_max : ∀ v : E,
      (ianSgdNorm (1 / (1 - τ₁)) Γ (τ₂ / (1 - τ₁)) v) ^ β =
        max 1 (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) *
          ((1 / (1 - τ₁)) * ‖v‖ + τ₂ / (1 - τ₁)) ^ β))
    {wt : Ω → E} {x x' : Ω → Ξ}
    (hwt_meas : Measurable wt) (hx_meas : Measurable x) (hx'_meas : Measurable x')
    (hx_map : μ.map x = P) (hx'_map : μ.map x' = P)
    (hind_pair : IndepFun (fun ω ↦ (wt ω, x' ω)) x μ)
    (hind_wx' : IndepFun wt x' μ)
    (hwt_bdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ ω ∂μ, ‖wt ω‖ ≤ R) :
    let A := 1 / (1 - τ₁)
    let δ := τ₂ / (1 - τ₁)
    let wt1 := fun ω ↦ ianSgdStep γ β A Γ δ (g (x ω) (wt ω)) (g (x' ω) (wt ω)) (wt ω)
    let ht := fun ω ↦ ianSgdNorm A Γ δ (g (x' ω) (wt ω))
    Integrable (fun ω ↦ F (wt ω)) μ ∧
    Integrable (fun ω ↦ F (wt1 ω)) μ ∧
    Integrable (fun ω ↦ (γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2) μ ∧
    ∫ ω, (γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2 ∂μ ≤
      ∫ ω, F (wt ω) ∂μ - ∫ ω, F (wt1 ω) ∂μ +
        (1 / 2 : ℝ) * (L₀ + L₁) * γ ^ 2 * (1 + 4 * τ₂ ^ 2) ^ 2 := by
  intro A δ wt1 ht
  have hβ0 : 0 ≤ β := hF.alpha_nonneg.trans hαβ
  have hτ_pos : 0 < 2 * τ₁ ^ 2 + 1 := by positivity
  obtain ⟨hInt_Fwt, hInt_Fwt1, hInt_lhs, hInt_quadBdd, hint1⟩ :=
    ianSgd_one_step_raw_bound (Γ := Γ) hF hunb herr hg_meas hβ0 hγ_pos hwt_meas hx_meas hx'_meas
      hx_map hind_pair hwt_bdd
  have hae_x' : ∀ᵐ ω ∂μ, ‖g (x' ω) (wt ω) - ∇ F (wt ω)‖ ≤ τ₁ * ‖∇ F (wt ω)‖ + τ₂ :=
    ae_of_indepFun_forall_ae hwt_meas hx'_meas hind_wx' hx'_map
      (measurableSet_affineGradError hF.continuous_gradient hg_meas τ₁ τ₂) herr.2.2.2
  have hpt_comb : ∀ᵐ ω ∂μ, -(γ / (ht ω) ^ β) * ‖∇ F (wt ω)‖ ^ 2 +
      ((1 / 2 : ℝ) * γ ^ 2 * (L₀ + L₁ * ‖∇ F (wt ω)‖ ^ α) *
        (((4 * τ₁ ^ 2 + 2) * ‖∇ F (wt ω)‖ ^ 2 + 4 * τ₂ ^ 2) / (ht ω) ^ (2 * β))) ≤
      -((γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2) +
        (1 / 2 : ℝ) * (L₀ + L₁) * γ ^ 2 * (1 + 4 * τ₂ ^ 2) ^ 2 := by
    filter_upwards [hae_x'] with ω hωx'
    have hgrad_le := (norm_bounds_of_affine_error herr.2.1 hωx').1
    have hhβ_eq := hhβ_max (g (x' ω) (wt ω))
    have hhβ_ge : 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * ‖∇ F (wt ω)‖ ^ β ≤ (ht ω) ^ β := by
      have h1 : 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * ‖∇ F (wt ω)‖ ^ β ≤
          4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * (A * ‖g (x' ω) (wt ω)‖ + δ) ^ β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hgrad_le hβ0)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hF.L₁_pos.le) hγ_pos.le) hτ_pos.le)
      exact h1.trans (by rw [show (ht ω) ^ β = _ from hhβ_eq]; exact le_max_right _ _)
    have hcoeff := ianSgd_coeff_le_half hF.L₀_pos hF.L₁_pos hF.alpha_nonneg hαβ hγ_pos hγL₀ hγL₁
      (norm_nonneg _) (one_le_ianSgdNorm _ _ _ _) hhβ_ge
    have hnoise := ianSgd_noise_term_bound (τ₂ := τ₂) hF.L₀_pos hF.L₁_pos hF.alpha_nonneg hαβ hβ1
      hγ_pos hγL₀ (norm_nonneg _) (one_le_ianSgdNorm _ _ _ _) hhβ_ge
    have hh2β : (ht ω) ^ (2 * β) = (ht ω) ^ β * (ht ω) ^ β := by
      rw [show 2 * β = β + β by ring, Real.rpow_add (ianSgdNorm_pos _ _ _ _)]
    have hsplit : (1 / 2 : ℝ) * γ ^ 2 * (L₀ + L₁ * ‖∇ F (wt ω)‖ ^ α) *
          (((4 * τ₁ ^ 2 + 2) * ‖∇ F (wt ω)‖ ^ 2 + 4 * τ₂ ^ 2) / (ht ω) ^ (2 * β)) =
        (γ / (ht ω) ^ β) * (γ * (2 * τ₁ ^ 2 + 1) * ((L₀ + L₁ * ‖∇ F (wt ω)‖ ^ α) / (ht ω) ^ β)) *
          ‖∇ F (wt ω)‖ ^ 2 +
        (1 / 2 : ℝ) * γ ^ 2 * ((L₀ + L₁ * ‖∇ F (wt ω)‖ ^ α) / (ht ω) ^ (2 * β)) * (4 * τ₂ ^ 2) := by
      rw [hh2β]; ring
    rw [hsplit]
    have hmain_le : (γ / (ht ω) ^ β) *
          (γ * (2 * τ₁ ^ 2 + 1) * ((L₀ + L₁ * ‖∇ F (wt ω)‖ ^ α) / (ht ω) ^ β)) *
          ‖∇ F (wt ω)‖ ^ 2 ≤
        (γ / (2 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2 := by
      have hhβ_pos : 0 < (ht ω) ^ β := Real.rpow_pos_of_pos (ianSgdNorm_pos _ _ _ _) β
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoeff (div_nonneg hγ_pos.le hhβ_pos.le))
        (sq_nonneg ‖∇ F (wt ω)‖)
      have h2 : (γ / (ht ω) ^ β) * (1 / 2 : ℝ) * ‖∇ F (wt ω)‖ ^ 2 =
          (γ / (2 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2 := by ring
      linarith
    have h4eq : -(γ / (ht ω) ^ β) * ‖∇ F (wt ω)‖ ^ 2 +
        (γ / (2 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2 +
        (γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2 =
        -((γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2) := by ring
    linarith
  have hInt_lin2 : Integrable (fun ω ↦ -(γ / (ht ω) ^ β) * ‖∇ F (wt ω)‖ ^ 2) μ := by
    have heq : (fun ω ↦ -(γ / (ht ω) ^ β) * ‖∇ F (wt ω)‖ ^ 2) =
        fun ω ↦ (-4 : ℝ) * ((γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2) := by
      ext ω; ring
    rw [heq]; exact hInt_lhs.const_mul (-4)
  have hint2 := integral_mono_ae (hInt_lin2.add hInt_quadBdd)
    (hInt_lhs.neg.add (integrable_const _)) hpt_comb
  have hrhs_int : ∫ ω, (-((γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2) +
        (1 / 2 : ℝ) * (L₀ + L₁) * γ ^ 2 * (1 + 4 * τ₂ ^ 2) ^ 2) ∂μ =
      -∫ ω, (γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2 ∂μ +
        (1 / 2 : ℝ) * (L₀ + L₁) * γ ^ 2 * (1 + 4 * τ₂ ^ 2) ^ 2 := by
    have h1 : ∫ ω, (-((γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2) +
          (1 / 2 : ℝ) * (L₀ + L₁) * γ ^ 2 * (1 + 4 * τ₂ ^ 2) ^ 2) ∂μ =
        ∫ ω, -((γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2) ∂μ +
          ∫ _ : Ω, (1 / 2 : ℝ) * (L₀ + L₁) * γ ^ 2 * (1 + 4 * τ₂ ^ 2) ^ 2 ∂μ :=
      integral_add hInt_lhs.neg (integrable_const _)
    rw [h1, integral_neg, integral_const, probReal_univ, one_smul]
  have hint2' : ∫ ω, (-(γ / (ht ω) ^ β) * ‖∇ F (wt ω)‖ ^ 2 +
        ((1 / 2 : ℝ) * γ ^ 2 * (L₀ + L₁ * ‖∇ F (wt ω)‖ ^ α) *
          (((4 * τ₁ ^ 2 + 2) * ‖∇ F (wt ω)‖ ^ 2 + 4 * τ₂ ^ 2) / (ht ω) ^ (2 * β)))) ∂μ ≤
      -∫ ω, (γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2 ∂μ +
        (1 / 2 : ℝ) * (L₀ + L₁) * γ ^ 2 * (1 + 4 * τ₂ ^ 2) ^ 2 :=
    hint2.trans_eq hrhs_int
  exact ⟨hInt_Fwt, hInt_Fwt1, hInt_lhs, by linarith⟩

/-- One-step expected descent inequality for IAN-SGD with `0 < β ≤ 1` and canonical scaling
`Γ = (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / β)`. -/
theorem ianSgd_one_step_expected_descent [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {L₀ L₁ α β τ₁ τ₂ γ : ℝ} {F : E → ℝ} {g : Ξ → E → E}
    (hF : IsAsymGenSmooth L₀ L₁ α F)
    (hunb : IsUnbiasedStochasticGrad P F g)
    (herr : HasAffineGradError P τ₁ τ₂ F g)
    (hg_meas : Measurable (Function.uncurry g))
    (hβ_pos : 0 < β) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (hγ_pos : 0 < γ)
    (hγL₀ : γ ≤ 1 / (4 * L₀ * (2 * τ₁ ^ 2 + 1)))
    (hγL₁ : γ ≤ 1 / (4 * L₁ * (2 * τ₁ ^ 2 + 1)))
    {wt : Ω → E} {x x' : Ω → Ξ}
    (hwt_meas : Measurable wt) (hx_meas : Measurable x) (hx'_meas : Measurable x')
    (hx_map : μ.map x = P) (hx'_map : μ.map x' = P)
    (hind_pair : IndepFun (fun ω ↦ (wt ω, x' ω)) x μ)
    (hind_wx' : IndepFun wt x' μ)
    (hwt_bdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ ω ∂μ, ‖wt ω‖ ≤ R) :
    let A := 1 / (1 - τ₁)
    let δ := τ₂ / (1 - τ₁)
    let Γ := (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / β)
    let wt1 := fun ω ↦ ianSgdStep γ β A Γ δ (g (x ω) (wt ω)) (g (x' ω) (wt ω)) (wt ω)
    let ht := fun ω ↦ ianSgdNorm A Γ δ (g (x' ω) (wt ω))
    Integrable (fun ω ↦ F (wt ω)) μ ∧
    Integrable (fun ω ↦ F (wt1 ω)) μ ∧
    Integrable (fun ω ↦ (γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2) μ ∧
    ∫ ω, (γ / (4 * (ht ω) ^ β)) * ‖∇ F (wt ω)‖ ^ 2 ∂μ ≤
      ∫ ω, F (wt ω) ∂μ - ∫ ω, F (wt1 ω) ∂μ +
        (1 / 2 : ℝ) * (L₀ + L₁) * γ ^ 2 * (1 + 4 * τ₂ ^ 2) ^ 2 := by
  have h1τ : 0 < 1 - τ₁ := sub_pos.2 herr.2.1
  exact ianSgd_one_step_expected_descent_core hF hunb herr hg_meas hαβ hβ1 hγ_pos hγL₀ hγL₁
    (fun v ↦ ianSgdNorm_rpow_eq_max hF.L₁_pos hγ_pos hβ_pos (div_nonneg zero_le_one h1τ.le)
      (div_nonneg herr.2.2.1.le h1τ.le) v)
    hwt_meas hx_meas hx'_meas hx_map hx'_map hind_pair hind_wx' hwt_bdd

/-- One-step expected descent inequality for IAN-SGD in the unnormalized `α = β = 0` regime
(with arbitrary scaling `Γ : ℝ`, since `h ^ 0 = 1`). -/
theorem ianSgd_one_step_expected_descent_zero_beta [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {L₀ L₁ τ₁ τ₂ γ Γ : ℝ} {F : E → ℝ} {g : Ξ → E → E}
    (hF : IsAsymGenSmooth L₀ L₁ 0 F)
    (hunb : IsUnbiasedStochasticGrad P F g)
    (herr : HasAffineGradError P τ₁ τ₂ F g)
    (hg_meas : Measurable (Function.uncurry g))
    (hγ_pos : 0 < γ)
    (hγL₀ : γ ≤ 1 / (4 * L₀ * (2 * τ₁ ^ 2 + 1)))
    (hγL₁ : γ ≤ 1 / (4 * L₁ * (2 * τ₁ ^ 2 + 1)))
    {wt : Ω → E} {x x' : Ω → Ξ}
    (hwt_meas : Measurable wt) (hx_meas : Measurable x) (hx'_meas : Measurable x')
    (hx_map : μ.map x = P) (hx'_map : μ.map x' = P)
    (hind_pair : IndepFun (fun ω ↦ (wt ω, x' ω)) x μ)
    (hind_wx' : IndepFun wt x' μ)
    (hwt_bdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ ω ∂μ, ‖wt ω‖ ≤ R) :
    let A := 1 / (1 - τ₁)
    let δ := τ₂ / (1 - τ₁)
    let wt1 := fun ω ↦ ianSgdStep γ 0 A Γ δ (g (x ω) (wt ω)) (g (x' ω) (wt ω)) (wt ω)
    let ht := fun ω ↦ ianSgdNorm A Γ δ (g (x' ω) (wt ω))
    Integrable (fun ω ↦ F (wt ω)) μ ∧
    Integrable (fun ω ↦ F (wt1 ω)) μ ∧
    Integrable (fun ω ↦ (γ / (4 * (ht ω) ^ (0 : ℝ))) * ‖∇ F (wt ω)‖ ^ 2) μ ∧
    ∫ ω, (γ / (4 * (ht ω) ^ (0 : ℝ))) * ‖∇ F (wt ω)‖ ^ 2 ∂μ ≤
      ∫ ω, F (wt ω) ∂μ - ∫ ω, F (wt1 ω) ∂μ +
        (1 / 2 : ℝ) * (L₀ + L₁) * γ ^ 2 * (1 + 4 * τ₂ ^ 2) ^ 2 := by
  have hτ_pos : 0 < 2 * τ₁ ^ 2 + 1 := by positivity
  have hγL₁' : 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) ≤ 1 := by
    have := (le_div_iff₀ (mul_pos (mul_pos (by norm_num) hF.L₁_pos) hτ_pos)).1 hγL₁
    linarith
  exact ianSgd_one_step_expected_descent_core (Γ := Γ) hF hunb herr hg_meas le_rfl zero_le_one
    hγ_pos hγL₀ hγL₁ (fun v ↦ ianSgdNorm_rpow_zero_eq_max hγL₁' v)
    hwt_meas hx_meas hx'_meas hx_map hx'_map hind_pair hind_wx' hwt_bdd

end StochasticIntegrability

end Optimization
