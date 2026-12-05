module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sridhar B Mudhangulla, Naveen K Rajarajan, Olugbenga Moses Anubi (Naveen Kumar Rajarajan,
Sridhar Babu Mudhangulla, Olugbenga Moses Anubi), "Passive Stability and Adaptive Control of
Teleoperated System using Wave Variables and Predictor Techniques", arXiv:2408.07878 (2024;
version tag unspecified in staged source), https://arxiv.org/abs/2408.07878. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smith Predictor and Minimum-Jerk Predictor for Time-Delayed Teleoperation

Formalization of the operator-end Smith predictor and remote-end Minimum Jerk (MJ) predictor
introduced in Sections 3.3 and 3.4 of Mudhangulla, Rajarajan, and Anubi (`arXiv:2408.07878`).

## Main declarations

* **Smith predictor (time and Laplace domains)**:
  `Papers.arxiv_2408_07878.smithOutput`, `Papers.arxiv_2408_07878.smithOutput_def`,
  `Papers.arxiv_2408_07878.smithOutput_apply`,
  `Papers.arxiv_2408_07878.smithOutput_eq_of_exact`,
  `Papers.arxiv_2408_07878.smithOutput_sub_eq`,
  `Papers.arxiv_2408_07878.norm_smithOutput_sub_le`,
  `Papers.arxiv_2408_07878.smithTransfer`, `Papers.arxiv_2408_07878.smithTransfer_def`,
  `Papers.arxiv_2408_07878.smithTransfer_apply`,
  `Papers.arxiv_2408_07878.smithTransfer_eq_of_exact`,
  `Papers.arxiv_2408_07878.smithTransfer_closedLoop_denom_eq`,
  `Papers.arxiv_2408_07878.smithTransfer_closedLoop_eq_of_exact`.
* **Minimum-jerk quintic polynomial**:
  `Papers.arxiv_2408_07878.mjtPoly`, `Papers.arxiv_2408_07878.mjtPoly_def`,
  `Papers.arxiv_2408_07878.mjtPoly_zero`,
  `Papers.arxiv_2408_07878.mjtPoly_one`, `Papers.arxiv_2408_07878.mjtPoly_one_sub`,
  `Papers.arxiv_2408_07878.mjtPolyDeriv1`..`Papers.arxiv_2408_07878.mjtPolyDeriv5`,
  `Papers.arxiv_2408_07878.hasDerivAt_mjtPoly`..
    `Papers.arxiv_2408_07878.hasDerivAt_mjtPolyDeriv5`,
  `Papers.arxiv_2408_07878.monotone_mjtPoly`, `Papers.arxiv_2408_07878.monotoneOn_mjtPoly_Icc`,
  `Papers.arxiv_2408_07878.mjtPoly_mem_Icc`,
  `Papers.arxiv_2408_07878.integral_mjtPolyDeriv3_sq`.
* **Minimum-jerk trajectory and variational optimality**:
  `Papers.arxiv_2408_07878.mjtCurve`, `Papers.arxiv_2408_07878.mjtCurve_def`,
  `Papers.arxiv_2408_07878.mjtCurve_left`,
  `Papers.arxiv_2408_07878.mjtCurve_right`, `Papers.arxiv_2408_07878.contDiff_mjtCurve`,
  `Papers.arxiv_2408_07878.mjtCurveDeriv1`..`Papers.arxiv_2408_07878.mjtCurveDeriv5`,
  `Papers.arxiv_2408_07878.hasDerivAt_mjtCurve`..
    `Papers.arxiv_2408_07878.hasDerivAt_mjtCurveDeriv5`,
  `Papers.arxiv_2408_07878.mjtCurveDeriv1_left`, `Papers.arxiv_2408_07878.mjtCurveDeriv1_right`,
  `Papers.arxiv_2408_07878.mjtCurveDeriv2_left`, `Papers.arxiv_2408_07878.mjtCurveDeriv2_right`,
  `Papers.arxiv_2408_07878.mjtCurveDeriv3_norm_sq_integral`,
  `Papers.arxiv_2408_07878.integral_inner_derivWithin_eq_sub`,
  `Papers.arxiv_2408_07878.integral_inner_thirdDeriv_eq`,
  `Papers.arxiv_2408_07878.mjtCurve_minimizes_jerk_sq`,
  `Papers.arxiv_2408_07878.mjtCurve_minimizes_jerk_sq_value`,
  `Papers.arxiv_2408_07878.mjtCurve_jerk_sq_eq_iff`.
* **Concrete non-degenerate witnesses**:
  `Papers.arxiv_2408_07878.exists_mjtCurve_fin2_witness`,
  `Papers.arxiv_2408_07878.exists_smith_fin2_witness`.

## Source correspondence

Read against `main.tex` (`arXiv:2408.07878`, version tag
unspecified in staged source):

* `\subsection{Smith-Predictor}` (lines 154–164): `Papers.arxiv_2408_07878.smithOutput`,
  `Papers.arxiv_2408_07878.smithOutput_eq_of_exact`,
  `Papers.arxiv_2408_07878.norm_smithOutput_sub_le`,
  `Papers.arxiv_2408_07878.smithTransfer`, `Papers.arxiv_2408_07878.smithTransfer_eq_of_exact`,
  `Papers.arxiv_2408_07878.smithTransfer_closedLoop_eq_of_exact`.
* `\subsection{MJ-Predictor}` and `\label{eq_mj}` (lines 166–172; lines 173–187 inside
  `\iffalse...\fi` are excluded): `Papers.arxiv_2408_07878.mjtPoly`,
  `Papers.arxiv_2408_07878.mjtCurve`,
  derivatives, `Papers.arxiv_2408_07878.mjtCurveDeriv3_norm_sq_integral`, and
  `Papers.arxiv_2408_07878.mjtCurve_minimizes_jerk_sq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2408_07878

/-! ### Section 3.3: Smith predictor in time and Laplace domains -/

section SmithTime

variable {E : Type*} [AddCommGroup E]

/-- Time-domain Smith predictor output
`y(t) = f(x)(t - 2τ) - f̃(x)(t - 2τ) + f̃(x)(t)` for round-trip delay `2τ`, true plant map
`f`, internal plant model `fTilde`, input signal `x`, and time `t`. -/
def smithOutput (τ : ℝ) (f fTilde : (ℝ → E) → (ℝ → E)) (x : ℝ → E) (t : ℝ) : E :=
  f x (t - 2 * τ) - fTilde x (t - 2 * τ) + fTilde x t

/-- Defining formula for `Papers.arxiv_2408_07878.smithOutput`. -/
theorem smithOutput_def (τ : ℝ) (f fTilde : (ℝ → E) → (ℝ → E)) (x : ℝ → E) (t : ℝ) :
    smithOutput τ f fTilde x t = f x (t - 2 * τ) - fTilde x (t - 2 * τ) + fTilde x t := rfl

@[simp, grind =]
theorem smithOutput_apply (τ : ℝ) (f fTilde : (ℝ → E) → (ℝ → E)) (x : ℝ → E) (t : ℝ) :
    smithOutput τ f fTilde x t = f x (t - 2 * τ) - fTilde x (t - 2 * τ) + fTilde x t := rfl

/-- When the internal model equals the true plant (`fTilde = f`), the Smith predictor reproduces
the delay-free plant output `f x t`. -/
theorem smithOutput_eq_of_exact (τ : ℝ) {f fTilde : (ℝ → E) → (ℝ → E)} (x : ℝ → E) (t : ℝ)
    (h : fTilde = f) : smithOutput τ f fTilde x t = f x t := by
  subst h
  simp only [smithOutput_apply, sub_self, zero_add]

/-- Decomposition of the time-domain Smith prediction error relative to the delay-free plant
output `f x t` into delayed and undelayed model-mismatch terms. -/
theorem smithOutput_sub_eq (τ : ℝ) (f fTilde : (ℝ → E) → (ℝ → E)) (x : ℝ → E) (t : ℝ) :
    smithOutput τ f fTilde x t - f x t =
      (f x (t - 2 * τ) - fTilde x (t - 2 * τ)) - (f x t - fTilde x t) := by
  simp only [smithOutput_apply]
  abel

end SmithTime

section SmithNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- Norm bound on the time-domain Smith prediction error in terms of delayed and undelayed
plant-model mismatch. -/
theorem norm_smithOutput_sub_le (τ : ℝ) (f fTilde : (ℝ → E) → (ℝ → E)) (x : ℝ → E) (t : ℝ) :
    ‖smithOutput τ f fTilde x t - f x t‖ ≤
      ‖f x (t - 2 * τ) - fTilde x (t - 2 * τ)‖ + ‖f x t - fTilde x t‖ := by
  rw [smithOutput_sub_eq]
  exact norm_sub_le _ _

end SmithNorm

section SmithLaplace

/-- Laplace-domain Smith predictor output transfer expression
`F(s) e^{-2τs} - F̃(s) e^{-2τs} + F̃(s)`. -/
noncomputable def smithTransfer (τ : ℝ) (F FTilde s : ℂ) : ℂ :=
  F * Complex.exp (-2 * ↑τ * s) - FTilde * Complex.exp (-2 * ↑τ * s) + FTilde

/-- Defining formula for `Papers.arxiv_2408_07878.smithTransfer`. -/
theorem smithTransfer_def (τ : ℝ) (F FTilde s : ℂ) :
    smithTransfer τ F FTilde s =
      F * Complex.exp (-2 * ↑τ * s) - FTilde * Complex.exp (-2 * ↑τ * s) + FTilde := rfl

@[simp, grind =]
theorem smithTransfer_apply (τ : ℝ) (F FTilde s : ℂ) :
    smithTransfer τ F FTilde s =
      F * Complex.exp (-2 * ↑τ * s) - FTilde * Complex.exp (-2 * ↑τ * s) + FTilde := rfl

/-- When `FTilde = F`, the Laplace-domain Smith predictor cancels the delay factor `e^{-2τs}`
and yields `F`. -/
theorem smithTransfer_eq_of_exact (τ : ℝ) {F FTilde : ℂ} (s : ℂ) (h : FTilde = F) :
    smithTransfer τ F FTilde s = F := by
  subst h
  simp only [smithTransfer_apply, sub_self, zero_add]

/-- Denominator algebraic identity relating `1 + C * smithTransfer τ G GTilde s` to the
expanded Smith-predictor feedback loop denominator. -/
theorem smithTransfer_closedLoop_denom_eq (τ : ℝ) (C G GTilde s : ℂ) :
    1 + C * smithTransfer τ G GTilde s =
      1 + C * GTilde +
        C * (G * Complex.exp (-2 * ↑τ * s) - GTilde * Complex.exp (-2 * ↑τ * s)) := by
  simp only [smithTransfer_apply]
  ring

/-- Closed-loop Smith predictor feedback cancellation theorem: when the internal plant model
matches the true plant (`GTilde = G`) and `1 + C * G ≠ 0`, the delay term cancels out of the
closed-loop denominator, leaving `(C * G / (1 + C * G)) * e^{-2τs}`. -/
theorem smithTransfer_closedLoop_eq_of_exact (τ : ℝ) {C G GTilde : ℂ} (s : ℂ)
    (hG : GTilde = G) (hden : 1 + C * G ≠ 0) :
    (C * G * Complex.exp (-2 * ↑τ * s)) /
      (1 + C * GTilde +
        C * (G * Complex.exp (-2 * ↑τ * s) - GTilde * Complex.exp (-2 * ↑τ * s))) =
      (C * G / (1 + C * G)) * Complex.exp (-2 * ↑τ * s) := by
  rw [← smithTransfer_closedLoop_denom_eq, smithTransfer_eq_of_exact τ s hG]
  field_simp

end SmithLaplace

/-! ### Section 3.4: Minimum-jerk quintic polynomial and derivative chain -/

section MJTPolynomial

/-- Minimum-jerk quintic interpolating polynomial `6γ⁵ - 15γ⁴ + 10γ³`. -/
def mjtPoly (γ : ℝ) : ℝ := 6 * γ ^ 5 - 15 * γ ^ 4 + 10 * γ ^ 3

/-- Defining formula for `Papers.arxiv_2408_07878.mjtPoly`. -/
theorem mjtPoly_def (γ : ℝ) : mjtPoly γ = 6 * γ ^ 5 - 15 * γ ^ 4 + 10 * γ ^ 3 := rfl

@[simp, grind =]
theorem mjtPoly_zero : mjtPoly 0 = 0 := by norm_num [mjtPoly_def]

@[simp, grind =]
theorem mjtPoly_one : mjtPoly 1 = 1 := by norm_num [mjtPoly_def]

/-- Symmetry identity `mjtPoly (1 - γ) = 1 - mjtPoly γ`. -/
theorem mjtPoly_one_sub (γ : ℝ) : mjtPoly (1 - γ) = 1 - mjtPoly γ := by
  simp only [mjtPoly_def]
  ring

/-- First derivative `30γ⁴ - 60γ³ + 30γ²` of `Papers.arxiv_2408_07878.mjtPoly`. -/
def mjtPolyDeriv1 (γ : ℝ) : ℝ := 30 * γ ^ 4 - 60 * γ ^ 3 + 30 * γ ^ 2

/-- Second derivative `120γ³ - 180γ² + 60γ` of `Papers.arxiv_2408_07878.mjtPoly`. -/
def mjtPolyDeriv2 (γ : ℝ) : ℝ := 120 * γ ^ 3 - 180 * γ ^ 2 + 60 * γ

/-- Third derivative `360γ² - 360γ + 60` of `Papers.arxiv_2408_07878.mjtPoly`. -/
def mjtPolyDeriv3 (γ : ℝ) : ℝ := 360 * γ ^ 2 - 360 * γ + 60

/-- Fourth derivative `720γ - 360` of `Papers.arxiv_2408_07878.mjtPoly`. -/
def mjtPolyDeriv4 (γ : ℝ) : ℝ := 720 * γ - 360

/-- Fifth derivative (constant `720`) of `Papers.arxiv_2408_07878.mjtPoly`. -/
def mjtPolyDeriv5 : ℝ → ℝ := fun _ ↦ 720

/-- Defining formula for `Papers.arxiv_2408_07878.mjtPolyDeriv1`. -/
theorem mjtPolyDeriv1_def (γ : ℝ) :
    mjtPolyDeriv1 γ = 30 * γ ^ 4 - 60 * γ ^ 3 + 30 * γ ^ 2 := rfl

/-- Defining formula for `Papers.arxiv_2408_07878.mjtPolyDeriv2`. -/
theorem mjtPolyDeriv2_def (γ : ℝ) :
    mjtPolyDeriv2 γ = 120 * γ ^ 3 - 180 * γ ^ 2 + 60 * γ := rfl

/-- Defining formula for `Papers.arxiv_2408_07878.mjtPolyDeriv3`. -/
theorem mjtPolyDeriv3_def (γ : ℝ) :
    mjtPolyDeriv3 γ = 360 * γ ^ 2 - 360 * γ + 60 := rfl

/-- Defining formula for `Papers.arxiv_2408_07878.mjtPolyDeriv4`. -/
theorem mjtPolyDeriv4_def (γ : ℝ) : mjtPolyDeriv4 γ = 720 * γ - 360 := rfl

/-- Defining formula for `Papers.arxiv_2408_07878.mjtPolyDeriv5`. -/
theorem mjtPolyDeriv5_def (γ : ℝ) : mjtPolyDeriv5 γ = 720 := rfl

@[simp, grind =]
theorem mjtPolyDeriv1_zero : mjtPolyDeriv1 0 = 0 := by norm_num [mjtPolyDeriv1_def]

@[simp, grind =]
theorem mjtPolyDeriv1_one : mjtPolyDeriv1 1 = 0 := by norm_num [mjtPolyDeriv1_def]

@[simp, grind =]
theorem mjtPolyDeriv2_zero : mjtPolyDeriv2 0 = 0 := by norm_num [mjtPolyDeriv2_def]

@[simp, grind =]
theorem mjtPolyDeriv2_one : mjtPolyDeriv2 1 = 0 := by norm_num [mjtPolyDeriv2_def]

/-- Factorization `30 * γ ^ 2 * (1 - γ) ^ 2` of `Papers.arxiv_2408_07878.mjtPolyDeriv1`. -/
theorem mjtPolyDeriv1_eq_sq_mul (γ : ℝ) :
    mjtPolyDeriv1 γ = 30 * γ ^ 2 * (1 - γ) ^ 2 := by
  simp only [mjtPolyDeriv1_def]
  ring

/-- Nonnegativity of `Papers.arxiv_2408_07878.mjtPolyDeriv1` everywhere on `ℝ`. -/
theorem mjtPolyDeriv1_nonneg (γ : ℝ) : 0 ≤ mjtPolyDeriv1 γ := by
  rw [mjtPolyDeriv1_eq_sq_mul]
  positivity

/-- First derivative of `Papers.arxiv_2408_07878.mjtPoly`. -/
theorem hasDerivAt_mjtPoly (γ : ℝ) : HasDerivAt mjtPoly (mjtPolyDeriv1 γ) γ := by
  have h5 := (hasDerivAt_pow 5 γ).const_mul (6 : ℝ)
  have h4 := (hasDerivAt_pow 4 γ).const_mul (15 : ℝ)
  have h3 := (hasDerivAt_pow 3 γ).const_mul (10 : ℝ)
  exact ((h5.sub h4).add h3).congr_deriv (by simp only [mjtPolyDeriv1_def]; norm_num; ring)

/-- Derivative of `Papers.arxiv_2408_07878.mjtPolyDeriv1`. -/
theorem hasDerivAt_mjtPolyDeriv1 (γ : ℝ) :
    HasDerivAt mjtPolyDeriv1 (mjtPolyDeriv2 γ) γ := by
  have h4 := (hasDerivAt_pow 4 γ).const_mul (30 : ℝ)
  have h3 := (hasDerivAt_pow 3 γ).const_mul (60 : ℝ)
  have h2 := (hasDerivAt_pow 2 γ).const_mul (30 : ℝ)
  exact ((h4.sub h3).add h2).congr_deriv (by simp only [mjtPolyDeriv2_def]; norm_num; ring)

/-- Derivative of `Papers.arxiv_2408_07878.mjtPolyDeriv2`. -/
theorem hasDerivAt_mjtPolyDeriv2 (γ : ℝ) :
    HasDerivAt mjtPolyDeriv2 (mjtPolyDeriv3 γ) γ := by
  have h3 := (hasDerivAt_pow 3 γ).const_mul (120 : ℝ)
  have h2 := (hasDerivAt_pow 2 γ).const_mul (180 : ℝ)
  have h1 := (hasDerivAt_id γ).const_mul (60 : ℝ)
  exact ((h3.sub h2).add h1).congr_deriv (by simp only [mjtPolyDeriv3_def]; norm_num; ring)

/-- Derivative of `Papers.arxiv_2408_07878.mjtPolyDeriv3`. -/
theorem hasDerivAt_mjtPolyDeriv3 (γ : ℝ) :
    HasDerivAt mjtPolyDeriv3 (mjtPolyDeriv4 γ) γ := by
  have h2 := (hasDerivAt_pow 2 γ).const_mul (360 : ℝ)
  have h1 := (hasDerivAt_id γ).const_mul (360 : ℝ)
  have h0 := hasDerivAt_const γ (60 : ℝ)
  exact ((h2.sub h1).add h0).congr_deriv (by simp only [mjtPolyDeriv4_def]; norm_num; ring)

/-- Derivative of `Papers.arxiv_2408_07878.mjtPolyDeriv4`. -/
theorem hasDerivAt_mjtPolyDeriv4 (γ : ℝ) :
    HasDerivAt mjtPolyDeriv4 (mjtPolyDeriv5 γ) γ := by
  have h1 := (hasDerivAt_id γ).const_mul (720 : ℝ)
  have h0 := hasDerivAt_const γ (360 : ℝ)
  exact (h1.sub h0).congr_deriv (by simp only [mjtPolyDeriv5_def]; norm_num)

/-- Sixth derivative of `Papers.arxiv_2408_07878.mjtPoly` vanishes identically. -/
theorem hasDerivAt_mjtPolyDeriv5 (γ : ℝ) : HasDerivAt mjtPolyDeriv5 0 γ :=
  hasDerivAt_const γ (720 : ℝ)

/-- Global monotonicity of `Papers.arxiv_2408_07878.mjtPoly` on `ℝ`. -/
theorem monotone_mjtPoly : Monotone mjtPoly :=
  monotone_of_hasDerivAt_nonneg hasDerivAt_mjtPoly mjtPolyDeriv1_nonneg

/-- Monotonicity of `Papers.arxiv_2408_07878.mjtPoly` on `[0, 1]`. -/
theorem monotoneOn_mjtPoly_Icc : MonotoneOn mjtPoly (Set.Icc 0 1) :=
  monotone_mjtPoly.monotoneOn _

/-- For `γ ∈ [0, 1]`, `mjtPoly γ ∈ [0, 1]`. -/
theorem mjtPoly_mem_Icc {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1) : mjtPoly γ ∈ Set.Icc 0 1 := by
  refine ⟨?_, ?_⟩
  · simpa only [mjtPoly_zero] using monotoneOn_mjtPoly_Icc (left_mem_Icc.2 zero_le_one) hγ hγ.1
  · simpa only [mjtPoly_one] using monotoneOn_mjtPoly_Icc hγ (right_mem_Icc.2 zero_le_one) hγ.2

/-- Normalized squared-jerk integral `∫₀¹ (mjtPolyDeriv3 γ)² dγ = 720`. -/
theorem integral_mjtPolyDeriv3_sq : (∫ γ in (0 : ℝ)..1, (mjtPolyDeriv3 γ) ^ 2) = 720 := by
  let F : ℝ → ℝ := fun γ ↦ 3600 * ((36 / 5 : ℝ) * γ ^ 5 - 18 * γ ^ 4 + 16 * γ ^ 3 -
    6 * γ ^ 2 + γ)
  have hF : ∀ γ ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((mjtPolyDeriv3 γ) ^ 2) γ := fun γ _ ↦ by
    have h5 := (hasDerivAt_pow 5 γ).const_mul (36 / 5 : ℝ)
    have h4 := (hasDerivAt_pow 4 γ).const_mul (18 : ℝ)
    have h3 := (hasDerivAt_pow 3 γ).const_mul (16 : ℝ)
    have h2 := (hasDerivAt_pow 2 γ).const_mul (6 : ℝ)
    have h1 := hasDerivAt_id γ
    exact ((((h5.sub h4).add h3).sub h2).add h1).const_mul (3600 : ℝ) |>.congr_deriv
      (by simp only [mjtPolyDeriv3_def]; norm_num; ring)
  have hint : IntervalIntegrable (fun γ ↦ (mjtPolyDeriv3 γ) ^ 2) volume 0 1 :=
    (Continuous.pow (continuous_iff_continuousAt.2 fun γ ↦
      (hasDerivAt_mjtPolyDeriv3 γ).continuousAt) 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  norm_num [F]

end MJTPolynomial

/-! ### Minimum-jerk curve, derivative chain, and jerk energy -/

section MJTCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Minimum-jerk interpolating curve between `x₁` at `t₁` and `x₂` at `t₂`:
`x₁ + mjtPoly ((t - t₁) / (t₂ - t₁)) • (x₂ - x₁)`. -/
noncomputable def mjtCurve (t₁ t₂ : ℝ) (x₁ x₂ : E) (t : ℝ) : E :=
  x₁ + mjtPoly ((t - t₁) / (t₂ - t₁)) • (x₂ - x₁)

/-- Defining formula for `Papers.arxiv_2408_07878.mjtCurve`. -/
theorem mjtCurve_def (t₁ t₂ : ℝ) (x₁ x₂ : E) (t : ℝ) :
    mjtCurve t₁ t₂ x₁ x₂ t = x₁ + mjtPoly ((t - t₁) / (t₂ - t₁)) • (x₂ - x₁) := rfl

private theorem normalized_left {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) :
    (t₁ - t₁) / (t₂ - t₁) = 0 :=
  (div_eq_iff (sub_ne_zero.2 ht.symm)).2 (by simp)

/-- Left endpoint condition `mjtCurve t₁ t₂ x₁ x₂ t₁ = x₁` for `t₁ ≠ t₂`. -/
theorem mjtCurve_left {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) (x₁ x₂ : E) :
    mjtCurve t₁ t₂ x₁ x₂ t₁ = x₁ := by
  rw [mjtCurve_def, normalized_left ht, mjtPoly_zero, zero_smul, add_zero]

/-- Right endpoint condition `mjtCurve t₁ t₂ x₁ x₂ t₂ = x₂` for `t₁ ≠ t₂`. -/
theorem mjtCurve_right {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) (x₁ x₂ : E) :
    mjtCurve t₁ t₂ x₁ x₂ t₂ = x₂ := by
  have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.2 ht.symm
  simp [mjtCurve_def, div_self hne]

/-- Smoothness (`ContDiff ℝ n`) of `Papers.arxiv_2408_07878.mjtCurve`. -/
theorem contDiff_mjtCurve (t₁ t₂ : ℝ) (x₁ x₂ : E) {n : WithTop ℕ∞} :
    ContDiff ℝ n (mjtCurve t₁ t₂ x₁ x₂) := by
  have hγ : ContDiff ℝ n (fun t : ℝ ↦ (t - t₁) / (t₂ - t₁)) :=
    (contDiff_id.sub contDiff_const).div_const (t₂ - t₁)
  have hp : ContDiff ℝ n (fun t : ℝ ↦ mjtPoly ((t - t₁) / (t₂ - t₁))) := by
    simp only [mjtPoly_def]
    exact (((contDiff_const.mul (hγ.pow 5)).sub (contDiff_const.mul (hγ.pow 4))).add
      (contDiff_const.mul (hγ.pow 3)))
  exact contDiff_const.add (hp.smul contDiff_const)

/-- First time derivative of `Papers.arxiv_2408_07878.mjtCurve`. -/
noncomputable def mjtCurveDeriv1 (t₁ t₂ : ℝ) (x₁ x₂ : E) (t : ℝ) : E :=
  (mjtPolyDeriv1 ((t - t₁) / (t₂ - t₁)) / (t₂ - t₁)) • (x₂ - x₁)

/-- Second time derivative of `Papers.arxiv_2408_07878.mjtCurve`. -/
noncomputable def mjtCurveDeriv2 (t₁ t₂ : ℝ) (x₁ x₂ : E) (t : ℝ) : E :=
  (mjtPolyDeriv2 ((t - t₁) / (t₂ - t₁)) / (t₂ - t₁) ^ 2) • (x₂ - x₁)

/-- Third time derivative (jerk) of `Papers.arxiv_2408_07878.mjtCurve`. -/
noncomputable def mjtCurveDeriv3 (t₁ t₂ : ℝ) (x₁ x₂ : E) (t : ℝ) : E :=
  (mjtPolyDeriv3 ((t - t₁) / (t₂ - t₁)) / (t₂ - t₁) ^ 3) • (x₂ - x₁)

/-- Fourth time derivative (snap) of `Papers.arxiv_2408_07878.mjtCurve`. -/
noncomputable def mjtCurveDeriv4 (t₁ t₂ : ℝ) (x₁ x₂ : E) (t : ℝ) : E :=
  (mjtPolyDeriv4 ((t - t₁) / (t₂ - t₁)) / (t₂ - t₁) ^ 4) • (x₂ - x₁)

/-- Fifth time derivative (crackle, constant in `t`) of `Papers.arxiv_2408_07878.mjtCurve`. -/
noncomputable def mjtCurveDeriv5 (t₁ t₂ : ℝ) (x₁ x₂ : E) (t : ℝ) : E :=
  (mjtPolyDeriv5 ((t - t₁) / (t₂ - t₁)) / (t₂ - t₁) ^ 5) • (x₂ - x₁)

/-- Defining formula for `Papers.arxiv_2408_07878.mjtCurveDeriv1`. -/
theorem mjtCurveDeriv1_def (t₁ t₂ : ℝ) (x₁ x₂ : E) (t : ℝ) :
    mjtCurveDeriv1 t₁ t₂ x₁ x₂ t =
      (mjtPolyDeriv1 ((t - t₁) / (t₂ - t₁)) / (t₂ - t₁)) • (x₂ - x₁) := rfl

/-- Defining formula for `Papers.arxiv_2408_07878.mjtCurveDeriv2`. -/
theorem mjtCurveDeriv2_def (t₁ t₂ : ℝ) (x₁ x₂ : E) (t : ℝ) :
    mjtCurveDeriv2 t₁ t₂ x₁ x₂ t =
      (mjtPolyDeriv2 ((t - t₁) / (t₂ - t₁)) / (t₂ - t₁) ^ 2) • (x₂ - x₁) := rfl

/-- Defining formula for `Papers.arxiv_2408_07878.mjtCurveDeriv3`. -/
theorem mjtCurveDeriv3_def (t₁ t₂ : ℝ) (x₁ x₂ : E) (t : ℝ) :
    mjtCurveDeriv3 t₁ t₂ x₁ x₂ t =
      (mjtPolyDeriv3 ((t - t₁) / (t₂ - t₁)) / (t₂ - t₁) ^ 3) • (x₂ - x₁) := rfl

/-- Defining formula for `Papers.arxiv_2408_07878.mjtCurveDeriv4`. -/
theorem mjtCurveDeriv4_def (t₁ t₂ : ℝ) (x₁ x₂ : E) (t : ℝ) :
    mjtCurveDeriv4 t₁ t₂ x₁ x₂ t =
      (mjtPolyDeriv4 ((t - t₁) / (t₂ - t₁)) / (t₂ - t₁) ^ 4) • (x₂ - x₁) := rfl

/-- Defining formula for `Papers.arxiv_2408_07878.mjtCurveDeriv5`. -/
theorem mjtCurveDeriv5_def (t₁ t₂ : ℝ) (x₁ x₂ : E) (t : ℝ) :
    mjtCurveDeriv5 t₁ t₂ x₁ x₂ t =
      (mjtPolyDeriv5 ((t - t₁) / (t₂ - t₁)) / (t₂ - t₁) ^ 5) • (x₂ - x₁) := rfl

private theorem hasDerivAt_mjt_scale {g g' : ℝ → ℝ} (hg : ∀ u : ℝ, HasDerivAt g (g' u) u)
    {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) (k : ℕ) (v : E) (t : ℝ) :
    HasDerivAt (fun s ↦ (g ((s - t₁) / (t₂ - t₁)) / (t₂ - t₁) ^ k) • v)
      ((g' ((t - t₁) / (t₂ - t₁)) / (t₂ - t₁) ^ (k + 1)) • v) t := by
  have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.2 ht.symm
  have hγ : HasDerivAt (fun s ↦ (s - t₁) / (t₂ - t₁)) (1 / (t₂ - t₁)) t := by
    simpa only [id_eq] using ((hasDerivAt_id t).sub_const t₁).div_const (t₂ - t₁)
  have hcomp : HasDerivAt (fun s ↦ g ((s - t₁) / (t₂ - t₁)) / (t₂ - t₁) ^ k)
      ((g' ((t - t₁) / (t₂ - t₁)) * (1 / (t₂ - t₁))) / (t₂ - t₁) ^ k) t :=
    ((hg ((t - t₁) / (t₂ - t₁))).comp t hγ).div_const ((t₂ - t₁) ^ k)
  refine (hcomp.smul_const v).congr_deriv ?_
  congr 1
  field_simp [hne]
  ring

/-- First derivative identity for `Papers.arxiv_2408_07878.mjtCurve`. -/
theorem hasDerivAt_mjtCurve {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) (x₁ x₂ : E) (t : ℝ) :
    HasDerivAt (mjtCurve t₁ t₂ x₁ x₂) (mjtCurveDeriv1 t₁ t₂ x₁ x₂ t) t := by
  rw [funext (mjtCurve_def t₁ t₂ x₁ x₂), mjtCurveDeriv1_def]
  have h := (hasDerivAt_mjt_scale hasDerivAt_mjtPoly ht 0 (x₂ - x₁) t).const_add x₁
  simpa only [pow_zero, div_one, zero_add, pow_one] using h

/-- Derivative identity from `Papers.arxiv_2408_07878.mjtCurveDeriv1` to
`Papers.arxiv_2408_07878.mjtCurveDeriv2`. -/
theorem hasDerivAt_mjtCurveDeriv1 {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) (x₁ x₂ : E) (t : ℝ) :
    HasDerivAt (mjtCurveDeriv1 t₁ t₂ x₁ x₂) (mjtCurveDeriv2 t₁ t₂ x₁ x₂ t) t := by
  rw [funext (mjtCurveDeriv1_def t₁ t₂ x₁ x₂), mjtCurveDeriv2_def]
  simpa only [pow_one] using hasDerivAt_mjt_scale hasDerivAt_mjtPolyDeriv1 ht 1 (x₂ - x₁) t

/-- Derivative identity from `Papers.arxiv_2408_07878.mjtCurveDeriv2` to
`Papers.arxiv_2408_07878.mjtCurveDeriv3`. -/
theorem hasDerivAt_mjtCurveDeriv2 {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) (x₁ x₂ : E) (t : ℝ) :
    HasDerivAt (mjtCurveDeriv2 t₁ t₂ x₁ x₂) (mjtCurveDeriv3 t₁ t₂ x₁ x₂ t) t := by
  rw [funext (mjtCurveDeriv2_def t₁ t₂ x₁ x₂), mjtCurveDeriv3_def]
  exact hasDerivAt_mjt_scale hasDerivAt_mjtPolyDeriv2 ht 2 (x₂ - x₁) t

/-- Derivative identity from `Papers.arxiv_2408_07878.mjtCurveDeriv3` to
`Papers.arxiv_2408_07878.mjtCurveDeriv4`. -/
theorem hasDerivAt_mjtCurveDeriv3 {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) (x₁ x₂ : E) (t : ℝ) :
    HasDerivAt (mjtCurveDeriv3 t₁ t₂ x₁ x₂) (mjtCurveDeriv4 t₁ t₂ x₁ x₂ t) t := by
  rw [funext (mjtCurveDeriv3_def t₁ t₂ x₁ x₂), mjtCurveDeriv4_def]
  exact hasDerivAt_mjt_scale hasDerivAt_mjtPolyDeriv3 ht 3 (x₂ - x₁) t

/-- Derivative identity from `Papers.arxiv_2408_07878.mjtCurveDeriv4` to
`Papers.arxiv_2408_07878.mjtCurveDeriv5`. -/
theorem hasDerivAt_mjtCurveDeriv4 {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) (x₁ x₂ : E) (t : ℝ) :
    HasDerivAt (mjtCurveDeriv4 t₁ t₂ x₁ x₂) (mjtCurveDeriv5 t₁ t₂ x₁ x₂ t) t := by
  rw [funext (mjtCurveDeriv4_def t₁ t₂ x₁ x₂), mjtCurveDeriv5_def]
  exact hasDerivAt_mjt_scale hasDerivAt_mjtPolyDeriv4 ht 4 (x₂ - x₁) t

/-- Sixth derivative of `Papers.arxiv_2408_07878.mjtCurve` vanishes identically. -/
theorem hasDerivAt_mjtCurveDeriv5 (t₁ t₂ : ℝ) (x₁ x₂ : E) (t : ℝ) :
    HasDerivAt (mjtCurveDeriv5 t₁ t₂ x₁ x₂) 0 t := by
  have hconst : mjtCurveDeriv5 t₁ t₂ x₁ x₂ = fun _ ↦ (720 / (t₂ - t₁) ^ 5) • (x₂ - x₁) := by
    ext s; simp only [mjtCurveDeriv5_def, mjtPolyDeriv5_def]
  rw [hconst]
  exact hasDerivAt_const t _

/-- Zero initial velocity `mjtCurveDeriv1 t₁ t₂ x₁ x₂ t₁ = 0` for `t₁ ≠ t₂`. -/
theorem mjtCurveDeriv1_left {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) (x₁ x₂ : E) :
    mjtCurveDeriv1 t₁ t₂ x₁ x₂ t₁ = 0 := by
  rw [mjtCurveDeriv1_def, normalized_left ht, mjtPolyDeriv1_zero, zero_div, zero_smul]

/-- Zero terminal velocity `mjtCurveDeriv1 t₁ t₂ x₁ x₂ t₂ = 0` for `t₁ ≠ t₂`. -/
theorem mjtCurveDeriv1_right {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) (x₁ x₂ : E) :
    mjtCurveDeriv1 t₁ t₂ x₁ x₂ t₂ = 0 := by
  have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.2 ht.symm
  simp [mjtCurveDeriv1_def, div_self hne]

/-- Zero initial acceleration `mjtCurveDeriv2 t₁ t₂ x₁ x₂ t₁ = 0` for `t₁ ≠ t₂`. -/
theorem mjtCurveDeriv2_left {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) (x₁ x₂ : E) :
    mjtCurveDeriv2 t₁ t₂ x₁ x₂ t₁ = 0 := by
  rw [mjtCurveDeriv2_def, normalized_left ht, mjtPolyDeriv2_zero, zero_div, zero_smul]

/-- Zero terminal acceleration `mjtCurveDeriv2 t₁ t₂ x₁ x₂ t₂ = 0` for `t₁ ≠ t₂`. -/
theorem mjtCurveDeriv2_right {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) (x₁ x₂ : E) :
    mjtCurveDeriv2 t₁ t₂ x₁ x₂ t₂ = 0 := by
  have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.2 ht.symm
  simp [mjtCurveDeriv2_def, div_self hne]

/-- Continuity of `Papers.arxiv_2408_07878.mjtCurveDeriv3` when `t₁ ≠ t₂`. -/
theorem continuous_mjtCurveDeriv3 {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) (x₁ x₂ : E) :
    Continuous (mjtCurveDeriv3 t₁ t₂ x₁ x₂) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_mjtCurveDeriv3 ht x₁ x₂ t).continuousAt

/-- Continuity of `Papers.arxiv_2408_07878.mjtCurveDeriv4` when `t₁ ≠ t₂`. -/
theorem continuous_mjtCurveDeriv4 {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) (x₁ x₂ : E) :
    Continuous (mjtCurveDeriv4 t₁ t₂ x₁ x₂) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_mjtCurveDeriv4 ht x₁ x₂ t).continuousAt

/-- Continuity of `Papers.arxiv_2408_07878.mjtCurveDeriv5`. -/
theorem continuous_mjtCurveDeriv5 (t₁ t₂ : ℝ) (x₁ x₂ : E) :
    Continuous (mjtCurveDeriv5 t₁ t₂ x₁ x₂) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_mjtCurveDeriv5 t₁ t₂ x₁ x₂ t).continuousAt

/-- Exact squared-jerk energy of the minimum-jerk trajectory on `[t₁, t₂]` (`t₁ < t₂`):
`∫ t in t₁..t₂, ‖mjtCurveDeriv3 t₁ t₂ x₁ x₂ t‖ ^ 2 = 720 * ‖x₂ - x₁‖ ^ 2 / (t₂ - t₁) ^ 5`. -/
theorem mjtCurveDeriv3_norm_sq_integral {t₁ t₂ : ℝ} (ht : t₁ < t₂) (x₁ x₂ : E) :
    (∫ t in t₁..t₂, ‖mjtCurveDeriv3 t₁ t₂ x₁ x₂ t‖ ^ 2) =
      720 * ‖x₂ - x₁‖ ^ 2 / (t₂ - t₁) ^ 5 := by
  set h : ℝ := t₂ - t₁
  have hh_pos : 0 < h := sub_pos.2 ht
  have hh_ne : h ≠ 0 := hh_pos.ne'
  have hnorm_eq : ∀ t : ℝ, ‖mjtCurveDeriv3 t₁ t₂ x₁ x₂ t‖ ^ 2 =
      (‖x₂ - x₁‖ ^ 2 / h ^ 6) * (mjtPolyDeriv3 (t / h - t₁ / h)) ^ 2 := fun t ↦ by
    have hdiv : (t - t₁) / h = t / h - t₁ / h := by ring
    rw [mjtCurveDeriv3_def, hdiv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
      ← pow_mul]
    ring
  simp_rw [hnorm_eq, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_div_sub
    (f := fun γ ↦ (mjtPolyDeriv3 γ) ^ 2) hh_ne (t₁ / h) (a := t₁) (b := t₂)
  have hlow : t₁ / h - t₁ / h = 0 := sub_self _
  have hhigh : t₂ / h - t₁ / h = 1 := by
    rw [← sub_div]; exact div_self hh_ne
  rw [hlow, hhigh, smul_eq_mul, integral_mjtPolyDeriv3_sq] at hsub
  rw [hsub]
  field_simp [hh_ne]

end MJTCurve

/-! ### Three-fold integration by parts and variational optimality of the MJT -/

section VariationalOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem continuousOn_of_hasDerivWithinAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f f' : ℝ → F} {s : Set ℝ}
    (h : ∀ t ∈ s, HasDerivWithinAt f (f' t) s t) : ContinuousOn f s :=
  fun t ht ↦ (h t ht).continuousWithinAt

/-- Single integration by parts for the real inner product `⟪u, v⟫_ℝ` on `[a, b]` (`a < b`)
using one-sided derivatives `HasDerivWithinAt ... (Set.Icc a b)`. -/
theorem integral_inner_derivWithin_eq_sub {a b : ℝ} (hab : a < b)
    {u u1 v v1 : ℝ → E}
    (hu : ∀ t ∈ Set.Icc a b, HasDerivWithinAt u (u1 t) (Set.Icc a b) t)
    (hv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt v (v1 t) (Set.Icc a b) t)
    (hu1 : ContinuousOn u1 (Set.Icc a b)) (hv1 : ContinuousOn v1 (Set.Icc a b)) :
    (∫ t in a..b, ⟪u t, v1 t⟫_ℝ) =
      ⟪u b, v b⟫_ℝ - ⟪u a, v a⟫_ℝ - ∫ t in a..b, ⟪u1 t, v t⟫_ℝ := by
  have hu_cont : ContinuousOn u (Set.Icc a b) := continuousOn_of_hasDerivWithinAt hu
  have hv_cont : ContinuousOn v (Set.Icc a b) := continuousOn_of_hasDerivWithinAt hv
  have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s ↦ ⟪u s, v s⟫_ℝ)
      (⟪u t, v1 t⟫_ℝ + ⟪u1 t, v t⟫_ℝ) t := fun t ht ↦
    ((hu t (Ioo_subset_Icc_self ht)).inner ℝ
      (hv t (Ioo_subset_Icc_self ht))).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hint₁ : IntervalIntegrable (fun t ↦ ⟪u t, v1 t⟫_ℝ) volume a b :=
    (hu_cont.inner hv1).intervalIntegrable_of_Icc hab.le
  have hint₂ : IntervalIntegrable (fun t ↦ ⟪u1 t, v t⟫_ℝ) volume a b :=
    (hu1.inner hv_cont).intervalIntegrable_of_Icc hab.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (hu_cont.inner hv_cont) hderiv (hint₁.add hint₂)
  rw [intervalIntegral.integral_add hint₁ hint₂] at hftc
  linarith

/-- Three-fold integration by parts for the real inner product on `[a, b]` (`a < b`). -/
theorem integral_inner_thirdDeriv_eq {a b : ℝ} (hab : a < b)
    {u u1 u2 u3 v v1 v2 v3 : ℝ → E}
    (hu : ∀ t ∈ Set.Icc a b, HasDerivWithinAt u (u1 t) (Set.Icc a b) t)
    (hu1 : ∀ t ∈ Set.Icc a b, HasDerivWithinAt u1 (u2 t) (Set.Icc a b) t)
    (hu2 : ∀ t ∈ Set.Icc a b, HasDerivWithinAt u2 (u3 t) (Set.Icc a b) t)
    (hv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt v (v1 t) (Set.Icc a b) t)
    (hv1 : ∀ t ∈ Set.Icc a b, HasDerivWithinAt v1 (v2 t) (Set.Icc a b) t)
    (hv2 : ∀ t ∈ Set.Icc a b, HasDerivWithinAt v2 (v3 t) (Set.Icc a b) t)
    (hu3 : ContinuousOn u3 (Set.Icc a b)) (hv3 : ContinuousOn v3 (Set.Icc a b)) :
    (∫ t in a..b, ⟪u t, v3 t⟫_ℝ) =
      (⟪u b, v2 b⟫_ℝ - ⟪u a, v2 a⟫_ℝ) - (⟪u1 b, v1 b⟫_ℝ - ⟪u1 a, v1 a⟫_ℝ) +
        (⟪u2 b, v b⟫_ℝ - ⟪u2 a, v a⟫_ℝ) - ∫ t in a..b, ⟪u3 t, v t⟫_ℝ := by
  have h1 := integral_inner_derivWithin_eq_sub hab hu hv2
    (continuousOn_of_hasDerivWithinAt hu1) hv3
  have h2 := integral_inner_derivWithin_eq_sub hab hu1 hv1
    (continuousOn_of_hasDerivWithinAt hu2) (continuousOn_of_hasDerivWithinAt hv2)
  have h3 := integral_inner_derivWithin_eq_sub hab hu2 hv
    hu3 (continuousOn_of_hasDerivWithinAt hv1)
  linarith

private theorem derivWithin_eq_zero_of_eqOn_zero {a b : ℝ} (hab : a < b) {f f' : ℝ → E}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (f' t) (Set.Icc a b) t)
    (hf0 : ∀ t ∈ Set.Icc a b, f t = 0) : ∀ t ∈ Set.Icc a b, f' t = 0 := fun t ht ↦ by
  have hzero : HasDerivWithinAt (fun _ : ℝ ↦ (0 : E)) 0 (Set.Icc a b) t :=
    hasDerivWithinAt_const t (Set.Icc a b) 0
  have hft : HasDerivWithinAt (fun _ : ℝ ↦ (0 : E)) (f' t) (Set.Icc a b) t :=
    (hf t ht).congr (fun s hs ↦ (hf0 s hs).symm) (hf0 t ht).symm
  exact (uniqueDiffOn_Icc hab t ht).eq_deriv (Set.Icc a b) hft hzero

private theorem eq_zero_on_Icc_of_hasDerivWithinAt_zero {a b : ℝ} {f f' : ℝ → E}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (f' t) (Set.Icc a b) t)
    (hf' : ∀ t ∈ Set.Icc a b, f' t = 0) (ha : f a = 0) :
    ∀ t ∈ Set.Icc a b, f t = 0 := by
  have hright : ∀ t ∈ Set.Ico a b, HasDerivWithinAt f 0 (Set.Ici t) t := fun t ht ↦ by
    have h1 := (hf t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
    rwa [hf' t (Set.Ico_subset_Icc_self ht)] at h1
  intro t ht
  rw [constant_of_has_deriv_right_zero (continuousOn_of_hasDerivWithinAt hf) hright t ht, ha]

private theorem variational_pythagorean_identity {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    {x₁ x₂ : E} {x x1 x2 x3 : ℝ → E}
    (hx : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt x (x1 t) (Set.Icc t₁ t₂) t)
    (hx1 : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt x1 (x2 t) (Set.Icc t₁ t₂) t)
    (hx2 : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt x2 (x3 t) (Set.Icc t₁ t₂) t)
    (hx3 : ContinuousOn x3 (Set.Icc t₁ t₂))
    (hxt₁ : x t₁ = x₁) (hxt₂ : x t₂ = x₂)
    (hx1t₁ : x1 t₁ = 0) (hx1t₂ : x1 t₂ = 0)
    (hx2t₁ : x2 t₁ = 0) (hx2t₂ : x2 t₂ = 0) :
    (∫ t in t₁..t₂, ‖x3 t‖ ^ 2) =
      (∫ t in t₁..t₂, ‖mjtCurveDeriv3 t₁ t₂ x₁ x₂ t‖ ^ 2) +
        ∫ t in t₁..t₂, ‖x3 t - mjtCurveDeriv3 t₁ t₂ x₁ x₂ t‖ ^ 2 := by
  have hne : t₁ ≠ t₂ := ht.ne
  let m := mjtCurve t₁ t₂ x₁ x₂
  let m1 := mjtCurveDeriv1 t₁ t₂ x₁ x₂
  let m2 := mjtCurveDeriv2 t₁ t₂ x₁ x₂
  let m3 := mjtCurveDeriv3 t₁ t₂ x₁ x₂
  let m4 := mjtCurveDeriv4 t₁ t₂ x₁ x₂
  let m5 := mjtCurveDeriv5 t₁ t₂ x₁ x₂
  let η : ℝ → E := fun t ↦ x t - m t
  let η1 : ℝ → E := fun t ↦ x1 t - m1 t
  let η2 : ℝ → E := fun t ↦ x2 t - m2 t
  let η3 : ℝ → E := fun t ↦ x3 t - m3 t
  have hη : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt η (η1 t) (Set.Icc t₁ t₂) t := fun t mem ↦
    (hx t mem).sub (hasDerivAt_mjtCurve hne x₁ x₂ t).hasDerivWithinAt
  have hη1 : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt η1 (η2 t) (Set.Icc t₁ t₂) t := fun t mem ↦
    (hx1 t mem).sub (hasDerivAt_mjtCurveDeriv1 hne x₁ x₂ t).hasDerivWithinAt
  have hη2 : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt η2 (η3 t) (Set.Icc t₁ t₂) t := fun t mem ↦
    (hx2 t mem).sub (hasDerivAt_mjtCurveDeriv2 hne x₁ x₂ t).hasDerivWithinAt
  have hm3_cont : ContinuousOn m3 (Set.Icc t₁ t₂) :=
    (continuous_mjtCurveDeriv3 hne x₁ x₂).continuousOn
  have hη3_cont : ContinuousOn η3 (Set.Icc t₁ t₂) := hx3.sub hm3_cont
  have hibp := integral_inner_thirdDeriv_eq ht
    (u := m3) (u1 := m4) (u2 := m5) (u3 := fun _ ↦ (0 : E))
    (v := η) (v1 := η1) (v2 := η2) (v3 := η3)
    (fun t _ ↦ (hasDerivAt_mjtCurveDeriv3 hne x₁ x₂ t).hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_mjtCurveDeriv4 hne x₁ x₂ t).hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_mjtCurveDeriv5 t₁ t₂ x₁ x₂ t).hasDerivWithinAt)
    hη hη1 hη2 continuousOn_const hη3_cont
  have hηt₁ : η t₁ = 0 := by simp only [η, m, hxt₁, mjtCurve_left hne, sub_self]
  have hηt₂ : η t₂ = 0 := by simp only [η, m, hxt₂, mjtCurve_right hne, sub_self]
  have hη1t₁ : η1 t₁ = 0 := by simp only [η1, m1, hx1t₁, mjtCurveDeriv1_left hne, sub_self]
  have hη1t₂ : η1 t₂ = 0 := by simp only [η1, m1, hx1t₂, mjtCurveDeriv1_right hne, sub_self]
  have hη2t₁ : η2 t₁ = 0 := by simp only [η2, m2, hx2t₁, mjtCurveDeriv2_left hne, sub_self]
  have hη2t₂ : η2 t₂ = 0 := by simp only [η2, m2, hx2t₂, mjtCurveDeriv2_right hne, sub_self]
  have horth : (∫ t in t₁..t₂, ⟪m3 t, η3 t⟫_ℝ) = 0 := by
    rw [hibp, hηt₁, hηt₂, hη1t₁, hη1t₂, hη2t₁, hη2t₂]
    simp only [inner_zero_right, inner_zero_left, intervalIntegral.integral_zero, sub_self,
      add_zero]
  have hint_m : IntervalIntegrable (fun t ↦ ‖m3 t‖ ^ 2) volume t₁ t₂ :=
    (hm3_cont.norm.pow 2).intervalIntegrable_of_Icc ht.le
  have hint_c : IntervalIntegrable (fun t ↦ 2 * ⟪m3 t, η3 t⟫_ℝ) volume t₁ t₂ :=
    (continuousOn_const.mul (hm3_cont.inner hη3_cont)).intervalIntegrable_of_Icc ht.le
  have hint_η : IntervalIntegrable (fun t ↦ ‖η3 t‖ ^ 2) volume t₁ t₂ :=
    (hη3_cont.norm.pow 2).intervalIntegrable_of_Icc ht.le
  have hexp : ∀ t : ℝ, ‖x3 t‖ ^ 2 = ‖m3 t‖ ^ 2 + 2 * ⟪m3 t, η3 t⟫_ℝ + ‖η3 t‖ ^ 2 := fun t ↦ by
    have hx_split : x3 t = m3 t + η3 t := by simp only [η3, add_sub_cancel]
    rw [hx_split, norm_add_sq_real]
  simp_rw [hexp]
  rw [intervalIntegral.integral_add (hint_m.add hint_c) hint_η,
    intervalIntegral.integral_add hint_m hint_c,
    intervalIntegral.integral_const_mul, horth, mul_zero, add_zero]

/-- **Variational optimality and uniqueness of the Minimum Jerk Trajectory.**
Among all `C³`-on-`[t₁, t₂]` trajectories in a real inner product space `E` satisfying the
rest-to-rest boundary conditions `x(t₁) = x₁`, `x(t₂) = x₂`, `x'(t₁) = x'(t₂) = 0`,
`x''(t₁) = x''(t₂) = 0`, `mjtCurve t₁ t₂ x₁ x₂` minimizes `∫ t in t₁..t₂, ‖x'''(t)‖²` and is
the unique minimizer on `[t₁, t₂]`. -/
theorem mjtCurve_minimizes_jerk_sq {t₁ t₂ : ℝ} (ht : t₁ < t₂) (x₁ x₂ : E)
    {x x1 x2 x3 : ℝ → E}
    (hx : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt x (x1 t) (Set.Icc t₁ t₂) t)
    (hx1 : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt x1 (x2 t) (Set.Icc t₁ t₂) t)
    (hx2 : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt x2 (x3 t) (Set.Icc t₁ t₂) t)
    (hx3 : ContinuousOn x3 (Set.Icc t₁ t₂))
    (hxt₁ : x t₁ = x₁) (hxt₂ : x t₂ = x₂)
    (hx1t₁ : x1 t₁ = 0) (hx1t₂ : x1 t₂ = 0)
    (hx2t₁ : x2 t₁ = 0) (hx2t₂ : x2 t₂ = 0) :
    ((∫ t in t₁..t₂, ‖mjtCurveDeriv3 t₁ t₂ x₁ x₂ t‖ ^ 2) ≤ ∫ t in t₁..t₂, ‖x3 t‖ ^ 2) ∧
      ((∫ t in t₁..t₂, ‖x3 t‖ ^ 2 = ∫ t in t₁..t₂, ‖mjtCurveDeriv3 t₁ t₂ x₁ x₂ t‖ ^ 2) ↔
        Set.EqOn x (mjtCurve t₁ t₂ x₁ x₂) (Set.Icc t₁ t₂)) := by
  have hpyth := variational_pythagorean_identity ht hx hx1 hx2 hx3 hxt₁ hxt₂ hx1t₁ hx1t₂ hx2t₁
    hx2t₂
  have hnonneg : 0 ≤ ∫ t in t₁..t₂, ‖x3 t - mjtCurveDeriv3 t₁ t₂ x₁ x₂ t‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.le fun t _ ↦ sq_nonneg _
  refine ⟨by linarith, ?_⟩
  have hne : t₁ ≠ t₂ := ht.ne
  let m := mjtCurve t₁ t₂ x₁ x₂
  let m1 := mjtCurveDeriv1 t₁ t₂ x₁ x₂
  let m2 := mjtCurveDeriv2 t₁ t₂ x₁ x₂
  let m3 := mjtCurveDeriv3 t₁ t₂ x₁ x₂
  let η : ℝ → E := fun t ↦ x t - m t
  let η1 : ℝ → E := fun t ↦ x1 t - m1 t
  let η2 : ℝ → E := fun t ↦ x2 t - m2 t
  let η3 : ℝ → E := fun t ↦ x3 t - m3 t
  have hη : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt η (η1 t) (Set.Icc t₁ t₂) t := fun t mem ↦
    (hx t mem).sub (hasDerivAt_mjtCurve hne x₁ x₂ t).hasDerivWithinAt
  have hη1 : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt η1 (η2 t) (Set.Icc t₁ t₂) t := fun t mem ↦
    (hx1 t mem).sub (hasDerivAt_mjtCurveDeriv1 hne x₁ x₂ t).hasDerivWithinAt
  have hη2 : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt η2 (η3 t) (Set.Icc t₁ t₂) t := fun t mem ↦
    (hx2 t mem).sub (hasDerivAt_mjtCurveDeriv2 hne x₁ x₂ t).hasDerivWithinAt
  have hm3_cont : ContinuousOn m3 (Set.Icc t₁ t₂) :=
    (continuous_mjtCurveDeriv3 hne x₁ x₂).continuousOn
  have hη3_cont : ContinuousOn η3 (Set.Icc t₁ t₂) := hx3.sub hm3_cont
  constructor
  · intro heq
    have hint_zero : (∫ t in t₁..t₂, ‖η3 t‖ ^ 2) = 0 := by linarith
    have hη3_zero : ∀ t ∈ Set.Icc t₁ t₂, η3 t = 0 := by
      intro t ht_mem
      by_contra hne_t
      have hpos : 0 < ∫ s in t₁..t₂, ‖η3 s‖ ^ 2 :=
        intervalIntegral.integral_pos ht (hη3_cont.norm.pow 2)
          (fun s _ ↦ sq_nonneg _) ⟨t, ht_mem, pow_pos (norm_pos_iff.2 hne_t) 2⟩
      linarith
    have hη2_zero : ∀ t ∈ Set.Icc t₁ t₂, η2 t = 0 :=
      eq_zero_on_Icc_of_hasDerivWithinAt_zero hη2 hη3_zero
        (by simp only [η2, m2, hx2t₁, mjtCurveDeriv2_left hne, sub_self])
    have hη1_zero : ∀ t ∈ Set.Icc t₁ t₂, η1 t = 0 :=
      eq_zero_on_Icc_of_hasDerivWithinAt_zero hη1 hη2_zero
        (by simp only [η1, m1, hx1t₁, mjtCurveDeriv1_left hne, sub_self])
    have hη_zero : ∀ t ∈ Set.Icc t₁ t₂, η t = 0 :=
      eq_zero_on_Icc_of_hasDerivWithinAt_zero hη hη1_zero
        (by simp only [η, m, hxt₁, mjtCurve_left hne, sub_self])
    intro t ht_mem
    exact sub_eq_zero.1 (hη_zero t ht_mem)
  · intro heqOn
    have hη_zero : ∀ t ∈ Set.Icc t₁ t₂, η t = 0 := fun t ht_mem ↦
      sub_eq_zero.2 (heqOn ht_mem)
    have hη1_zero : ∀ t ∈ Set.Icc t₁ t₂, η1 t = 0 :=
      derivWithin_eq_zero_of_eqOn_zero ht hη hη_zero
    have hη2_zero : ∀ t ∈ Set.Icc t₁ t₂, η2 t = 0 :=
      derivWithin_eq_zero_of_eqOn_zero ht hη1 hη1_zero
    have hη3_zero : ∀ t ∈ Set.Icc t₁ t₂, η3 t = 0 :=
      derivWithin_eq_zero_of_eqOn_zero ht hη2 hη2_zero
    have hint_zero : (∫ t in t₁..t₂, ‖η3 t‖ ^ 2) = 0 := by
      rw [intervalIntegral.integral_congr (f := fun t ↦ ‖η3 t‖ ^ 2) (g := fun _ ↦ (0 : ℝ))
        (uIcc_of_le ht.le ▸ fun t ht_mem ↦ by simp [hη3_zero t ht_mem])]
      exact intervalIntegral.integral_zero
    linarith

/-- Explicit lower-bound corollary of `Papers.arxiv_2408_07878.mjtCurve_minimizes_jerk_sq`
expressing
the optimal jerk integral as `720 * ‖x₂ - x₁‖ ^ 2 / (t₂ - t₁) ^ 5`. -/
theorem mjtCurve_minimizes_jerk_sq_value {t₁ t₂ : ℝ} (ht : t₁ < t₂) (x₁ x₂ : E)
    {x x1 x2 x3 : ℝ → E}
    (hx : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt x (x1 t) (Set.Icc t₁ t₂) t)
    (hx1 : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt x1 (x2 t) (Set.Icc t₁ t₂) t)
    (hx2 : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt x2 (x3 t) (Set.Icc t₁ t₂) t)
    (hx3 : ContinuousOn x3 (Set.Icc t₁ t₂))
    (hxt₁ : x t₁ = x₁) (hxt₂ : x t₂ = x₂)
    (hx1t₁ : x1 t₁ = 0) (hx1t₂ : x1 t₂ = 0)
    (hx2t₁ : x2 t₁ = 0) (hx2t₂ : x2 t₂ = 0) :
    720 * ‖x₂ - x₁‖ ^ 2 / (t₂ - t₁) ^ 5 ≤ ∫ t in t₁..t₂, ‖x3 t‖ ^ 2 := by
  rw [← mjtCurveDeriv3_norm_sq_integral ht x₁ x₂]
  exact (mjtCurve_minimizes_jerk_sq ht x₁ x₂ hx hx1 hx2 hx3 hxt₁ hxt₂ hx1t₁ hx1t₂ hx2t₁ hx2t₂).1

/-- Equality characterization for `Papers.arxiv_2408_07878.mjtCurve_minimizes_jerk_sq`. -/
theorem mjtCurve_jerk_sq_eq_iff {t₁ t₂ : ℝ} (ht : t₁ < t₂) (x₁ x₂ : E)
    {x x1 x2 x3 : ℝ → E}
    (hx : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt x (x1 t) (Set.Icc t₁ t₂) t)
    (hx1 : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt x1 (x2 t) (Set.Icc t₁ t₂) t)
    (hx2 : ∀ t ∈ Set.Icc t₁ t₂, HasDerivWithinAt x2 (x3 t) (Set.Icc t₁ t₂) t)
    (hx3 : ContinuousOn x3 (Set.Icc t₁ t₂))
    (hxt₁ : x t₁ = x₁) (hxt₂ : x t₂ = x₂)
    (hx1t₁ : x1 t₁ = 0) (hx1t₂ : x1 t₂ = 0)
    (hx2t₁ : x2 t₁ = 0) (hx2t₂ : x2 t₂ = 0) :
    ((∫ t in t₁..t₂, ‖x3 t‖ ^ 2) = ∫ t in t₁..t₂, ‖mjtCurveDeriv3 t₁ t₂ x₁ x₂ t‖ ^ 2) ↔
      Set.EqOn x (mjtCurve t₁ t₂ x₁ x₂) (Set.Icc t₁ t₂) :=
  (mjtCurve_minimizes_jerk_sq ht x₁ x₂ hx hx1 hx2 hx3 hxt₁ hxt₂ hx1t₁ hx1t₂ hx2t₁ hx2t₂).2

end VariationalOptimality

/-! ### Concrete non-degenerate witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Non-degenerate Minimum Jerk Trajectory witness on `EuclideanSpace ℝ (Fin 2)` over `[0, 2]`
with distinct nonzero endpoints `x₁ ≠ x₂`, exact jerk energy `1125 / 2`, and a competing
rest-to-rest trajectory having strictly larger jerk energy. -/
theorem exists_mjtCurve_fin2_witness :
    ∃ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₁ ≠ x₂ ∧
      mjtCurve 0 2 x₁ x₂ 0 = x₁ ∧
      mjtCurve 0 2 x₁ x₂ 2 = x₂ ∧
      mjtCurve 0 2 x₁ x₂ 1 = x₁ + (1 / 2 : ℝ) • (x₂ - x₁) ∧
      mjtCurveDeriv1 0 2 x₁ x₂ 0 = 0 ∧
      mjtCurveDeriv1 0 2 x₁ x₂ 2 = 0 ∧
      mjtCurveDeriv2 0 2 x₁ x₂ 0 = 0 ∧
      mjtCurveDeriv2 0 2 x₁ x₂ 2 = 0 ∧
      (∫ t in (0 : ℝ)..2, ‖mjtCurveDeriv3 0 2 x₁ x₂ t‖ ^ 2) = 1125 / 2 ∧
      ∃ y y1 y2 y3 : ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivWithinAt y (y1 t) (Set.Icc 0 2) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivWithinAt y1 (y2 t) (Set.Icc 0 2) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivWithinAt y2 (y3 t) (Set.Icc 0 2) t) ∧
        ContinuousOn y3 (Set.Icc 0 2) ∧
        y 0 = x₁ ∧ y 2 = x₂ ∧ y1 0 = 0 ∧ y1 2 = 0 ∧ y2 0 = 0 ∧ y2 2 = 0 ∧
        (∫ t in (0 : ℝ)..2, ‖mjtCurveDeriv3 0 2 x₁ x₂ t‖ ^ 2) < ∫ t in (0 : ℝ)..2, ‖y3 t‖ ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let x₁ : EuclideanSpace ℝ (Fin 2) := e₀
  let x₂ : EuclideanSpace ℝ (Fin 2) := (4 : ℝ) • e₀ + (4 : ℝ) • e₁
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he_orth : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    simp [e₀, e₁]
  have hx₁_ne : x₁ ≠ 0 := by
    intro h0
    have hn : ‖x₁‖ = 0 := by simp [h0]
    simp only [x₁, he₀_norm] at hn
    norm_num at hn
  have hdiff_eq : x₂ - x₁ = (3 : ℝ) • e₀ + (4 : ℝ) • e₁ := by
    simp only [x₁, x₂]
    ext i
    fin_cases i <;> simp <;> ring
  have hdiff_norm_sq : ‖x₂ - x₁‖ ^ 2 = 25 := by
    rw [hdiff_eq, norm_add_sq_real, norm_smul, norm_smul, he₀_norm, he₁_norm,
      inner_smul_left, inner_smul_right, he_orth]
    norm_num
  have hdiff_ne : x₂ - x₁ ≠ 0 := by
    intro h0
    have hn : ‖x₂ - x₁‖ ^ 2 = 0 := by simp [h0]
    linarith
  have hx₁₂_ne : x₁ ≠ x₂ := fun h ↦ hdiff_ne (sub_eq_zero.2 h.symm)
  have hx₂_ne : x₂ ≠ 0 := by
    intro h0
    have : ‖x₂‖ ^ 2 = 32 := by
      simp only [x₂, norm_add_sq_real, norm_smul, he₀_norm, he₁_norm,
        inner_smul_left, inner_smul_right, he_orth]
      norm_num
    simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    norm_num at this
  have ht02 : (0 : ℝ) ≠ 2 := by norm_num
  have hmid : mjtCurve 0 2 x₁ x₂ 1 = x₁ + (1 / 2 : ℝ) • (x₂ - x₁) := by
    have hpoly : mjtPoly ((1 - 0 : ℝ) / (2 - 0)) = 1 / 2 := by
      norm_num [mjtPoly_def]
    rw [mjtCurve_def, hpoly]
  have hint_val : (∫ t in (0 : ℝ)..2, ‖mjtCurveDeriv3 0 2 x₁ x₂ t‖ ^ 2) = 1125 / 2 := by
    rw [mjtCurveDeriv3_norm_sq_integral (by norm_num) x₁ x₂, hdiff_norm_sq]
    norm_num
  let φ : ℝ → ℝ := fun t ↦ -t ^ 6 + 6 * t ^ 5 - 12 * t ^ 4 + 8 * t ^ 3
  let φ1 : ℝ → ℝ := fun t ↦ -6 * t ^ 5 + 30 * t ^ 4 - 48 * t ^ 3 + 24 * t ^ 2
  let φ2 : ℝ → ℝ := fun t ↦ -30 * t ^ 4 + 120 * t ^ 3 - 144 * t ^ 2 + 48 * t
  let φ3 : ℝ → ℝ := fun t ↦ -120 * t ^ 3 + 360 * t ^ 2 - 288 * t + 48
  have hφ : ∀ t : ℝ, HasDerivAt φ (φ1 t) t := fun t ↦ by
    have h6 := (hasDerivAt_pow 6 t).neg
    have h5 := (hasDerivAt_pow 5 t).const_mul (6 : ℝ)
    have h4 := (hasDerivAt_pow 4 t).const_mul (12 : ℝ)
    have h3 := (hasDerivAt_pow 3 t).const_mul (8 : ℝ)
    exact (((h6.add h5).sub h4).add h3).congr_deriv (by simp only [φ1]; norm_num; ring)
  have hφ1 : ∀ t : ℝ, HasDerivAt φ1 (φ2 t) t := fun t ↦ by
    have h5 := (hasDerivAt_pow 5 t).const_mul (-6 : ℝ)
    have h4 := (hasDerivAt_pow 4 t).const_mul (30 : ℝ)
    have h3 := (hasDerivAt_pow 3 t).const_mul (48 : ℝ)
    have h2 := (hasDerivAt_pow 2 t).const_mul (24 : ℝ)
    exact (((h5.add h4).sub h3).add h2).congr_deriv (by simp only [φ2]; norm_num; ring)
  have hφ2 : ∀ t : ℝ, HasDerivAt φ2 (φ3 t) t := fun t ↦ by
    have h4 := (hasDerivAt_pow 4 t).const_mul (-30 : ℝ)
    have h3 := (hasDerivAt_pow 3 t).const_mul (120 : ℝ)
    have h2 := (hasDerivAt_pow 2 t).const_mul (144 : ℝ)
    have h1 := (hasDerivAt_id t).const_mul (48 : ℝ)
    exact (((h4.add h3).sub h2).add h1).congr_deriv (by simp only [φ3]; norm_num; ring)
  have hφ3_cont : Continuous φ3 := by
    change Continuous fun t : ℝ ↦ -120 * t ^ 3 + 360 * t ^ 2 - 288 * t + 48
    fun_prop
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ mjtCurve 0 2 x₁ x₂ t + φ t • e₀
  let y1 : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ mjtCurveDeriv1 0 2 x₁ x₂ t + φ1 t • e₀
  let y2 : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ mjtCurveDeriv2 0 2 x₁ x₂ t + φ2 t • e₀
  let y3 : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ mjtCurveDeriv3 0 2 x₁ x₂ t + φ3 t • e₀
  have hy : ∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivWithinAt y (y1 t) (Set.Icc 0 2) t := fun t _ ↦
    ((hasDerivAt_mjtCurve ht02 x₁ x₂ t).add ((hφ t).smul_const e₀)).hasDerivWithinAt
  have hy1 : ∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivWithinAt y1 (y2 t) (Set.Icc 0 2) t := fun t _ ↦
    ((hasDerivAt_mjtCurveDeriv1 ht02 x₁ x₂ t).add ((hφ1 t).smul_const e₀)).hasDerivWithinAt
  have hy2 : ∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivWithinAt y2 (y3 t) (Set.Icc 0 2) t := fun t _ ↦
    ((hasDerivAt_mjtCurveDeriv2 ht02 x₁ x₂ t).add ((hφ2 t).smul_const e₀)).hasDerivWithinAt
  have hy3_cont : ContinuousOn y3 (Set.Icc 0 2) :=
    ((continuous_mjtCurveDeriv3 ht02 x₁ x₂).add (hφ3_cont.smul continuous_const)).continuousOn
  have hy0 : y 0 = x₁ := by
    have hφ0 : φ 0 = 0 := by norm_num [φ]
    simp [y, mjtCurve_left ht02, hφ0]
  have hy2_end : y 2 = x₂ := by
    have hφ2v : φ 2 = 0 := by norm_num [φ]
    simp [y, mjtCurve_right ht02, hφ2v]
  have hy10 : y1 0 = 0 := by
    have hφ10 : φ1 0 = 0 := by norm_num [φ1]
    simp [y1, mjtCurveDeriv1_left ht02, hφ10]
  have hy12 : y1 2 = 0 := by
    have hφ12 : φ1 2 = 0 := by norm_num [φ1]
    simp [y1, mjtCurveDeriv1_right ht02, hφ12]
  have hy20 : y2 0 = 0 := by
    have hφ20 : φ2 0 = 0 := by norm_num [φ2]
    simp [y2, mjtCurveDeriv2_left ht02, hφ20]
  have hy22 : y2 2 = 0 := by
    have hφ22 : φ2 2 = 0 := by norm_num [φ2]
    simp [y2, mjtCurveDeriv2_right ht02, hφ22]
  have hopt := mjtCurve_minimizes_jerk_sq (by norm_num) x₁ x₂ hy hy1 hy2 hy3_cont
    hy0 hy2_end hy10 hy12 hy20 hy22
  have hstrict : (∫ t in (0 : ℝ)..2, ‖mjtCurveDeriv3 0 2 x₁ x₂ t‖ ^ 2) <
      ∫ t in (0 : ℝ)..2, ‖y3 t‖ ^ 2 := by
    refine lt_of_le_of_ne hopt.1 fun heq ↦ ?_
    have heqOn := hopt.2.1 heq.symm
    have h1 := heqOn (by norm_num : (1 : ℝ) ∈ Set.Icc 0 2)
    have hφ1_val : φ 1 = 1 := by norm_num [φ]
    have he0_zero : e₀ = 0 := by
      simpa only [y, hφ1_val, one_smul, add_eq_left] using h1
    have hn : ‖e₀‖ = 0 := by simp [he0_zero]
    rw [he₀_norm] at hn
    norm_num at hn
  exact ⟨x₁, x₂, hx₁_ne, hx₂_ne, hx₁₂_ne, mjtCurve_left ht02 x₁ x₂, mjtCurve_right ht02 x₁ x₂,
    hmid, mjtCurveDeriv1_left ht02 x₁ x₂, mjtCurveDeriv1_right ht02 x₁ x₂,
    mjtCurveDeriv2_left ht02 x₁ x₂, mjtCurveDeriv2_right ht02 x₁ x₂, hint_val,
    y, y1, y2, y3, hy, hy1, hy2, hy3_cont, hy0, hy2_end, hy10, hy12, hy20, hy22, hstrict⟩

/-- Non-degenerate Smith predictor witness on `EuclideanSpace ℝ (Fin 2)` in both the time domain
(exact delay compensation and quantitative model-mismatch error) and Laplace domain. -/
theorem exists_smith_fin2_witness :
    ∃ (τ : ℝ) (f fTilde : (ℝ → EuclideanSpace ℝ (Fin 2)) → (ℝ → EuclideanSpace ℝ (Fin 2)))
      (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      0 < τ ∧
      smithOutput τ f f x t = f x t ∧
      0 < ‖smithOutput τ f fTilde x t - f x t‖ ∧
      ‖smithOutput τ f fTilde x t - f x t‖ ≤
        ‖f x (t - 2 * τ) - fTilde x (t - 2 * τ)‖ + ‖f x t - fTilde x t‖ ∧
      ∀ s : ℂ, (1 : ℂ) + (2 : ℂ) * (3 : ℂ) ≠ 0 ∧
        ((2 : ℂ) * (3 : ℂ) * Complex.exp (-2 * ↑τ * s)) /
          (1 + (2 : ℂ) * (3 : ℂ) +
            (2 : ℂ) * ((3 : ℂ) * Complex.exp (-2 * ↑τ * s) -
              (3 : ℂ) * Complex.exp (-2 * ↑τ * s))) =
          ((2 : ℂ) * (3 : ℂ) / (1 + (2 : ℂ) * (3 : ℂ))) * Complex.exp (-2 * ↑τ * s) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let f : (ℝ → EuclideanSpace ℝ (Fin 2)) → (ℝ → EuclideanSpace ℝ (Fin 2)) :=
    fun u r ↦ (2 : ℝ) • u r
  let fTilde : (ℝ → EuclideanSpace ℝ (Fin 2)) → (ℝ → EuclideanSpace ℝ (Fin 2)) :=
    fun u r ↦ u r + e₁
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ r • e₀
  have hnorm_err : ‖smithOutput (1 / 2) f fTilde x 3 - f x 3‖ = ‖e₀‖ := by
    have heq : smithOutput (1 / 2) f fTilde x 3 - f x 3 = (-1 : ℝ) • e₀ := by
      simp only [smithOutput_apply, f, fTilde, x]
      ext i
      fin_cases i <;> simp <;> ring
    rw [heq, norm_smul]
    norm_num
  have hpos : 0 < ‖smithOutput (1 / 2) f fTilde x 3 - f x 3‖ := by
    rw [hnorm_err]
    simp [e₀]
  refine ⟨1 / 2, f, fTilde, x, 3, by norm_num, smithOutput_eq_of_exact (1 / 2) x 3 rfl,
    hpos, norm_smithOutput_sub_le (1 / 2) f fTilde x 3, fun s ↦ ⟨by norm_num, ?_⟩⟩
  exact smithTransfer_closedLoop_eq_of_exact (1 / 2) s rfl (by norm_num)

end Witnesses

end Papers.arxiv_2408_07878
