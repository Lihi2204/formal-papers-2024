module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Padilla, Robert G. C. Smith,
   "Smoothed asymptotics: from number theory to QFT", arXiv:2401.10981 (v1),
   https://arxiv.org/abs/2401.10981. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2401_10981.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Schwinger Proper-Time Regulators (Algorithm 3)

This module formalizes Algorithm 3 of Section 2.2 of Padilla and Smith (`arXiv:2401.10981v1`,
lines 302–315 and 334): the Schwinger proper-time family $\lambda_n(x)$, sharp cutoff
regularity conditions `IsSchwingerCutoff` on $\rho(u)$, continuous extension at $x = 0$, the
complementary integral representation proving $C^\infty$ smoothness and half-line Schwartz decay,
the Mellin transform identity `\eqref{Mellinlam}`, the enhanced linear combination
`\eqref{enhlam}`, and the sign-change theorem for enhanced regulators under standard Lean axioms.

## Main declarations

- `lambdaIntegral`, `lambdaRegulator`, `lambdaComplement`: `\eqref{lambdan}`, its continuous
  extension $\lambda_n(0) = 1$, and its complementary representation.
- `IsSchwingerCutoff`, `isSchwingerCutoff_smoothTransition`: sharp cutoff hypotheses on $\rho$
  and a smooth-transition witness.
- `lambdaRegulator_eq_lambdaComplement`, `contDiff_lambdaRegulator`,
  `isHalfLineSchwartz_lambdaRegulator`, `isRegulator_lambdaRegulator`: smoothness and
  regulator verification for $\lambda_n$ ($n \ge 1$).
- `integrableOn_schwingerCutoff_mul_rpow`, `mellinMoment_lambdaRegulator`: `\eqref{Mellinlam}`.
- `schwingerCoeff`, `schwingerCoeff_strictAnti`, `enhLambdaRegulator`,
  `isRegulator_enhLambdaRegulator`, `enhLambdaRegulator_isEnhancedOrder`: `\eqref{enhlam}`.
- `exists_neg_of_isEnhancedOrder`: sign-change theorem for enhanced regulators (`line 334`).

## Source correspondence

- `QFT1PRDv1revised.tex` (`arXiv:2401.10981v1`):
  Section 2.2 (`\label{SectTaosmoothasymptotics}`, lines 302–315 and 334).

## Formalization Notes

- At `QFT1PRDv1revised.tex:304-306`, the integral `\eqref{lambdan}` vanishes at $x = 0$ and is
  continuously extended here by `lambdaRegulator n ρ 0 = 1`; rapid decay of $1 - \rho(u)$ as
  $u \to \infty$ (and continuity on $(0, \infty)$) is required for smoothness at $x = 0$.
-/

public section

namespace Papers.arxiv_2401_10981

open MeasureTheory Filter Set Real
open scoped Topology ContDiff

/-! ### 1. Schwinger Proper-Time Integral and Continuous Extension -/

/-- Schwinger proper-time integral `\eqref{lambdan}`:
$\frac{1}{(n-1)!} \int_0^\infty u^{-1} \rho(u) (ux^2)^n e^{-ux^2}\,du$. -/
noncomputable def lambdaIntegral (n : ℕ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((n - 1).factorial : ℝ)⁻¹ *
    ∫ u in Ioi (0 : ℝ), u⁻¹ * ρ u * (u * x ^ 2) ^ n * Real.exp (-(u * x ^ 2))

/-- Unapplied definitional unfolding of `lambdaIntegral`. -/
theorem lambdaIntegral_def :
    lambdaIntegral = fun (n : ℕ) (ρ : ℝ → ℝ) (x : ℝ) ↦ ((n - 1).factorial : ℝ)⁻¹ *
      ∫ u in Ioi (0 : ℝ), u⁻¹ * ρ u * (u * x ^ 2) ^ n * Real.exp (-(u * x ^ 2)) := by rfl

/-- Evaluation formula for `lambdaIntegral n ρ x`. -/
@[simp]
theorem lambdaIntegral_apply (n : ℕ) (ρ : ℝ → ℝ) (x : ℝ) :
    lambdaIntegral n ρ x = ((n - 1).factorial : ℝ)⁻¹ *
      ∫ u in Ioi (0 : ℝ), u⁻¹ * ρ u * (u * x ^ 2) ^ n * Real.exp (-(u * x ^ 2)) := by rfl

/-- For `n ≥ 1`, `lambdaIntegral n ρ 0 = 0`. -/
theorem lambdaIntegral_zero {n : ℕ} (hn : 1 ≤ n) (ρ : ℝ → ℝ) : lambdaIntegral n ρ 0 = 0 := by
  have hn0 : n ≠ 0 := by omega
  simp [lambdaIntegral_apply, hn0]

/-- `lambdaIntegral n ρ` is an even function of `x`. -/
theorem lambdaIntegral_neg (n : ℕ) (ρ : ℝ → ℝ) (x : ℝ) :
    lambdaIntegral n ρ (-x) = lambdaIntegral n ρ x := by simp [lambdaIntegral_apply]

/-- Continuously extended Schwinger proper-time regulator $\lambda_n(x)$, normalized to `1`
at `x = 0`. -/
noncomputable def lambdaRegulator (n : ℕ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then 1 else lambdaIntegral n ρ x

/-- Unapplied definitional unfolding of `lambdaRegulator`. -/
theorem lambdaRegulator_def :
    lambdaRegulator = fun (n : ℕ) (ρ : ℝ → ℝ) (x : ℝ) ↦
      if x = 0 then 1 else lambdaIntegral n ρ x := by rfl

/-- Evaluation formula for `lambdaRegulator n ρ x`. -/
@[simp]
theorem lambdaRegulator_apply (n : ℕ) (ρ : ℝ → ℝ) (x : ℝ) :
    lambdaRegulator n ρ x = if x = 0 then 1 else lambdaIntegral n ρ x := by rfl

/-- Normalization `lambdaRegulator n ρ 0 = 1`. -/
theorem lambdaRegulator_zero (n : ℕ) (ρ : ℝ → ℝ) : lambdaRegulator n ρ 0 = 1 := by
  simp [lambdaRegulator_apply]

/-- Off `x = 0`, `lambdaRegulator n ρ x` agrees with `lambdaIntegral n ρ x`. -/
theorem lambdaRegulator_of_ne_zero (n : ℕ) (ρ : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    lambdaRegulator n ρ x = lambdaIntegral n ρ x := by simp [lambdaRegulator_apply, hx]

/-- `lambdaRegulator n ρ` is an even function of `x`. -/
theorem lambdaRegulator_neg (n : ℕ) (ρ : ℝ → ℝ) (x : ℝ) :
    lambdaRegulator n ρ (-x) = lambdaRegulator n ρ x := by simp [lambdaRegulator_apply]

/-! ### 2. Sharp Cutoff Regularity Conditions `IsSchwingerCutoff` -/

/-- Sharp regularity assumptions on the Schwinger cutoff function `ρ : ℝ → ℝ` ensuring that
$\lambda_n(x)$ is smooth at $x = 0$, rapidly decaying at $\infty$, and Mellin-integrable. -/
structure IsSchwingerCutoff (ρ : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn ρ (Ioi 0)
  bounded : ∃ M : ℝ, ∀ u > 0, |ρ u| ≤ M
  decay_zero : ∀ k : ℕ, ∃ C : ℝ, ∀ u ∈ Ioc (0 : ℝ) 1, |ρ u| ≤ C * u ^ k
  decay_one_atTop : ∀ k : ℕ, ∃ C : ℝ, ∀ u ≥ 1, u ^ k * |1 - ρ u| ≤ C

namespace IsSchwingerCutoff

/-- Positive global uniform bound on `|ρ u|` for `u > 0`. -/
theorem exists_bound_pos {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ) :
    ∃ M : ℝ, 0 < M ∧ ∀ u > 0, |ρ u| ≤ M := by
  rcases hρ.bounded with ⟨M, hM⟩
  exact ⟨max M 1, by positivity, fun u hu ↦ (hM u hu).trans (le_max_left _ _)⟩

/-- Global rapid decay bound at `0`: `|ρ u| ≤ C * u ^ k` for all `u > 0`. -/
theorem decay_zero_all {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u > 0, |ρ u| ≤ C * u ^ k := by
  rcases hρ.decay_zero k with ⟨C₁, hC₁⟩
  rcases hρ.exists_bound_pos with ⟨M, _, hM⟩
  refine ⟨max (max C₁ M) 1, by positivity, fun u hu ↦ ?_⟩
  by_cases hu1 : u ≤ 1
  · exact (hC₁ u ⟨hu, hu1⟩).trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₁ M).trans (le_max_left _ _)) (pow_nonneg hu.le k))
  · push Not at hu1
    calc |ρ u| ≤ M * 1 := by simpa using hM u hu
      _ ≤ max (max C₁ M) 1 * u ^ k := mul_le_mul ((le_max_right C₁ M).trans (le_max_left _ _))
          (one_le_pow₀ hu1.le) zero_le_one (by positivity)

/-- Global rapid approach to `1` at `∞`: `u ^ k * |1 - ρ u| ≤ C` for all `u > 0`. -/
theorem decay_one_all {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u > 0, u ^ k * |1 - ρ u| ≤ C := by
  rcases hρ.decay_one_atTop k with ⟨C₁, hC₁⟩
  rcases hρ.exists_bound_pos with ⟨M, _, hM⟩
  refine ⟨max (max C₁ (1 + M)) 1, by positivity, fun u hu ↦ ?_⟩
  by_cases hu1 : 1 ≤ u
  · exact (hC₁ u hu1).trans ((le_max_left _ _).trans (le_max_left _ _))
  · push Not at hu1
    have hdiff : |1 - ρ u| ≤ 1 + M :=
      (abs_sub _ _).trans (by simp only [abs_one]; linarith [hM u hu])
    exact (mul_le_mul (pow_le_one₀ hu.le hu1.le) hdiff (abs_nonneg _) zero_le_one).trans
      (by rw [one_mul]; exact (le_max_right _ _).trans (le_max_left _ _))

end IsSchwingerCutoff

/-- Concrete `IsSchwingerCutoff` witness `u ↦ Real.smoothTransition (u - 1)`. -/
theorem isSchwingerCutoff_smoothTransition :
    IsSchwingerCutoff (fun u ↦ Real.smoothTransition (u - 1)) where
  continuousOn :=
    ((Real.smoothTransition.contDiff (n := 0)).continuous.comp
      (continuous_id.sub continuous_const)).continuousOn
  bounded := ⟨1, fun u _ ↦ Real.smoothTransition.abs_le_one (u - 1)⟩
  decay_zero := fun k ↦ ⟨0, fun u hu ↦ by
    have h0 : Real.smoothTransition (u - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [hu.2])
    simp [h0]⟩
  decay_one_atTop := fun k ↦ ⟨2 ^ k * 2, fun u hu ↦ by
    by_cases hu2 : 2 ≤ u
    · simp [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ u - 1)]
    · push Not at hu2
      have hdiff : |1 - Real.smoothTransition (u - 1)| ≤ 2 := by
        linarith [abs_sub (1 : ℝ) (Real.smoothTransition (u - 1)), (abs_one : |(1 : ℝ)| = 1),
          Real.smoothTransition.abs_le_one (u - 1)]
      exact mul_le_mul (pow_le_pow_left₀ (by linarith) hu2.le k) hdiff (abs_nonneg _)
        (by positivity)⟩

/-! ### 3. Complementary Representation, Smoothness, and Half-Line Schwartz Decay -/

/-- Complementary integral representation of the Schwinger proper-time regulator, valid on all
of `ℝ`: $1 - \frac{1}{(n-1)!} \int_0^\infty (1 - \rho(u)) u^{n-1} x^{2n} e^{-ux^2}\,du$. -/
noncomputable def lambdaComplement (n : ℕ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - ((n - 1).factorial : ℝ)⁻¹ *
    ∫ u in Ioi (0 : ℝ), (1 - ρ u) * u ^ (n - 1) * x ^ (2 * n) * Real.exp (-(u * x ^ 2))

/-- Unapplied definitional unfolding of `lambdaComplement`. -/
theorem lambdaComplement_def :
    lambdaComplement = fun (n : ℕ) (ρ : ℝ → ℝ) (x : ℝ) ↦ 1 - ((n - 1).factorial : ℝ)⁻¹ *
      ∫ u in Ioi (0 : ℝ), (1 - ρ u) * u ^ (n - 1) * x ^ (2 * n) * Real.exp (-(u * x ^ 2)) := by rfl

/-- Evaluation formula for `lambdaComplement n ρ x`. -/
@[simp]
theorem lambdaComplement_apply (n : ℕ) (ρ : ℝ → ℝ) (x : ℝ) :
    lambdaComplement n ρ x = 1 - ((n - 1).factorial : ℝ)⁻¹ *
      ∫ u in Ioi (0 : ℝ), (1 - ρ u) * u ^ (n - 1) * x ^ (2 * n) * Real.exp (-(u * x ^ 2)) := by rfl

private lemma integrableOn_abs_one_sub_mul_pow {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ) (m : ℕ) :
    IntegrableOn (fun u ↦ |(1 - ρ u) * u ^ m|) (Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun u ↦ |(1 - ρ u) * u ^ m|) (Ioi (0 : ℝ)) :=
    ((continuousOn_const.sub hρ.continuousOn).mul (continuous_pow m).continuousOn).abs
  rcases hρ.exists_bound_pos with ⟨M, _, hM⟩
  rcases hρ.decay_one_all (m + 2) with ⟨C, _, hC⟩
  have hIoc : IntegrableOn (fun u ↦ |(1 - ρ u) * u ^ m|) (Ioc (0 : ℝ) 1) := by
    have hdom : IntegrableOn (fun _ : ℝ ↦ 1 + M) (Ioc (0 : ℝ) 1) :=
      integrableOn_const measure_Ioc_lt_top.ne
    refine hdom.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hdiff : |1 - ρ u| ≤ 1 + M :=
      (abs_sub _ _).trans (by simp only [abs_one]; linarith [hM u hu.1])
    rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (pow_nonneg hu.1.le m)]
    simpa [mul_one] using
      mul_le_mul hdiff (pow_le_one₀ hu.1.le hu.2) (pow_nonneg hu.1.le m) (by positivity)
  have hIoi : IntegrableOn (fun u ↦ |(1 - ρ u) * u ^ m|) (Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun u : ℝ ↦ C * u ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul C
    refine hdom.mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : (1 : ℝ) < u := hu
    have hu0 : 0 < u := by linarith
    have hbd := hC u hu0; rw [pow_add] at hbd
    rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (pow_nonneg hu0.le m),
      Real.rpow_neg hu0.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith [show |1 - ρ u| * u ^ m * u ^ 2 = u ^ m * u ^ 2 * |1 - ρ u| by ring]
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi

private lemma integrableOn_gaussianParam {w : ℝ → ℝ} (hw : ContinuousOn w (Ioi 0)) (k : ℕ)
    (x : ℝ) {a₀ : ℝ} (ha₀ : a₀ ≤ x ^ 2)
    (hw_int : IntegrableOn (fun u ↦ |w u| * Real.exp (-(a₀ * u))) (Ioi (0 : ℝ))) :
    IntegrableOn (fun u ↦ w u * x ^ k * Real.exp (-(u * x ^ 2))) (Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun u ↦ w u * x ^ k * Real.exp (-(u * x ^ 2))) (Ioi (0 : ℝ)) :=
    (hw.mul continuousOn_const).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).continuousOn
  refine (hw_int.const_mul (|x| ^ k)).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  have hexp : Real.exp (-(u * x ^ 2)) ≤ Real.exp (-(a₀ * u)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  calc |w u| * |x| ^ k * Real.exp (-(u * x ^ 2))
      ≤ |w u| * |x| ^ k * Real.exp (-(a₀ * u)) := by gcongr
    _ = |x| ^ k * (|w u| * Real.exp (-(a₀ * u))) := by ring

private lemma integrableOn_pow_mul_exp_neg_sq_param (m k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    IntegrableOn (fun u ↦ u ^ m * x ^ k * Real.exp (-(u * x ^ 2))) (Ioi (0 : ℝ)) := by
  have heq : (fun u ↦ u ^ m * x ^ k * Real.exp (-(u * x ^ 2))) =
      fun u ↦ x ^ k * (u ^ m * Real.exp (-(x ^ 2 * u))) := by funext u; ring
  rw [heq]
  exact (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi m (sq_pos_of_ne_zero hx)).const_mul _

private lemma integral_pow_mul_exp_neg_sq_param (m k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ∫ u in Ioi (0 : ℝ), u ^ m * x ^ k * Real.exp (-(u * x ^ 2)) =
      (m.factorial : ℝ) * (x ^ k / (x ^ 2) ^ (m + 1)) := by
  have heq : (fun u ↦ u ^ m * x ^ k * Real.exp (-(u * x ^ 2))) =
      fun u ↦ x ^ k * (u ^ m * Real.exp (-(x ^ 2 * u))) := by funext u; ring
  rw [heq, integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi m (sq_pos_of_ne_zero hx)]
  ring

/-- Equivalence between `lambdaRegulator` and `lambdaComplement` for all `n ≥ 1` and `x : ℝ`. -/
theorem lambdaRegulator_eq_lambdaComplement {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ → ℝ}
    (hρ : IsSchwingerCutoff ρ) (x : ℝ) :
    lambdaRegulator n ρ x = lambdaComplement n ρ x := by
  by_cases hx : x = 0
  · subst hx; have h2n : 2 * n ≠ 0 := by omega
    simp [lambdaComplement_apply, h2n]
  · rw [lambdaRegulator_of_ne_zero n ρ hx, lambdaIntegral_apply, lambdaComplement_apply]
    have hint1 := integrableOn_pow_mul_exp_neg_sq_param (n - 1) (2 * n) hx
    have hint2 : IntegrableOn
        (fun u ↦ (1 - ρ u) * u ^ (n - 1) * x ^ (2 * n) * Real.exp (-(u * x ^ 2)))
        (Ioi (0 : ℝ)) :=
      integrableOn_gaussianParam ((continuousOn_const.sub hρ.continuousOn).mul
        (continuous_pow _).continuousOn) (2 * n) x (sq_nonneg x)
        (by simpa using integrableOn_abs_one_sub_mul_pow hρ (n - 1))
    have hcongr : (∫ u in Ioi (0 : ℝ), u⁻¹ * ρ u * (u * x ^ 2) ^ n * Real.exp (-(u * x ^ 2))) =
        ∫ u in Ioi (0 : ℝ), (u ^ (n - 1) * x ^ (2 * n) * Real.exp (-(u * x ^ 2)) -
          (1 - ρ u) * u ^ (n - 1) * x ^ (2 * n) * Real.exp (-(u * x ^ 2))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hux : (u * x ^ 2) ^ n = u * u ^ (n - 1) * x ^ (2 * n) := by
        rw [mul_pow, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hn]
      rw [hux]
      calc u⁻¹ * ρ u * (u * u ^ (n - 1) * x ^ (2 * n)) * Real.exp (-(u * x ^ 2))
          = (u⁻¹ * u) * ρ u * u ^ (n - 1) * x ^ (2 * n) * Real.exp (-(u * x ^ 2)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hu.ne']; ring
    have heval1 : (∫ u in Ioi (0 : ℝ), u ^ (n - 1) * x ^ (2 * n) * Real.exp (-(u * x ^ 2))) =
        ((n - 1).factorial : ℝ) := by
      rw [integral_pow_mul_exp_neg_sq_param (n - 1) (2 * n) hx, Nat.sub_add_cancel hn, ← pow_mul]
      field_simp [pow_ne_zero (2 * n) hx]
    have hfact_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hcongr, integral_sub hint1 hint2, heval1, mul_sub, inv_mul_cancel₀ hfact_ne]

private noncomputable def gaussianParam (w : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), w u * x ^ k * Real.exp (-(u * x ^ 2))

private lemma hasDerivAt_gaussianParam {w : ℝ → ℝ} (hw : ContinuousOn w (Ioi 0)) (k : ℕ)
    {x : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x) {R a₀ : ℝ}
    (hR : ∀ y ∈ s, |y| ≤ R) (ha₀_le : ∀ y ∈ s, a₀ ≤ y ^ 2)
    (hint0 : IntegrableOn (fun u ↦ |w u| * Real.exp (-(a₀ * u))) (Ioi (0 : ℝ)))
    (hint1 : IntegrableOn (fun u ↦ |w u * u| * Real.exp (-(a₀ * u))) (Ioi (0 : ℝ))) :
    HasDerivAt (gaussianParam w k)
      ((k : ℝ) * gaussianParam w (k - 1) x - 2 * gaussianParam (fun u ↦ w u * u) (k + 1) x) x := by
  let F : ℝ → ℝ → ℝ := fun y u ↦ w u * y ^ k * Real.exp (-(u * y ^ 2))
  let F' : ℝ → ℝ → ℝ := fun y u ↦
    (k : ℝ) * (w u * y ^ (k - 1) * Real.exp (-(u * y ^ 2))) -
      2 * (w u * u * y ^ (k + 1) * Real.exp (-(u * y ^ 2)))
  let bound : ℝ → ℝ := fun u ↦ (k : ℝ) * R ^ (k - 1) * (|w u| * Real.exp (-(a₀ * u))) +
    2 * R ^ (k + 1) * (|w u * u| * Real.exp (-(a₀ * u)))
  have hx_mem : x ∈ s := mem_of_mem_nhds hs
  have hR0 : 0 ≤ R := (abs_nonneg x).trans (hR x hx_mem)
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hs] with y hy
    exact (integrableOn_gaussianParam hw k y (ha₀_le y hy) hint0).aestronglyMeasurable
  have hF_int : Integrable (F x) (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_gaussianParam hw k x (ha₀_le x hx_mem) hint0
  have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (Ioi (0 : ℝ))) :=
    ((integrableOn_gaussianParam hw (k - 1) x (ha₀_le x hx_mem) hint0).const_mul _).sub
      ((integrableOn_gaussianParam (hw.mul continuousOn_id) (k + 1) x
        (ha₀_le x hx_mem) hint1).const_mul 2) |>.aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ∀ y ∈ s, ‖F' y u‖ ≤ bound u := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu y hy ↦ ?_
    have hu0 : 0 < u := hu
    have hexp : Real.exp (-(u * y ^ 2)) ≤ Real.exp (-(a₀ * u)) :=
      Real.exp_le_exp.mpr (by nlinarith [ha₀_le y hy])
    have hpow1 : |y ^ (k - 1)| ≤ R ^ (k - 1) := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg y) (hR y hy) _
    have hpow2 : |y ^ (k + 1)| ≤ R ^ (k + 1) := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg y) (hR y hy) _
    have hnw1 : 0 ≤ |w u| * R ^ (k - 1) := mul_nonneg (abs_nonneg _) (pow_nonneg hR0 _)
    have hnw2 : 0 ≤ |w u * u| * R ^ (k + 1) := mul_nonneg (abs_nonneg _) (pow_nonneg hR0 _)
    rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [bound]
    have h1 : |w u| * |y ^ (k - 1)| * Real.exp (-(u * y ^ 2)) ≤
        |w u| * R ^ (k - 1) * Real.exp (-(a₀ * u)) := by gcongr
    have h2 : |w u| * |u| * |y ^ (k + 1)| * Real.exp (-(u * y ^ 2)) ≤
        |w u * u| * R ^ (k + 1) * Real.exp (-(a₀ * u)) := by rw [← abs_mul (w u) u]; gcongr
    linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)]
  have h_diff : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ∀ y ∈ s, HasDerivAt (F · u) (F' y u) y := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u _ y _ ↦ ?_
    have hexp_arg : HasDerivAt (fun z : ℝ ↦ -(u * z ^ 2)) (-(u * ((2 : ℕ) * y ^ (2 - 1)))) y :=
      ((hasDerivAt_pow 2 y).const_mul u).neg
    have hprod :=
      ((hasDerivAt_pow k y).const_mul (w u)).mul ((Real.hasDerivAt_exp _).comp y hexp_arg)
    exact hprod.congr_deriv (by simp only [Function.comp_apply, F']; rw [pow_succ]; ring)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound ((hint0.const_mul _).add (hint1.const_mul _)) h_diff).2
  have hint_eq : (∫ u in Ioi (0 : ℝ), F' x u) =
      (k : ℝ) * gaussianParam w (k - 1) x - 2 * gaussianParam (fun u ↦ w u * u) (k + 1) x := by
    have hi1 := integrableOn_gaussianParam hw (k - 1) x (ha₀_le x hx_mem) hint0
    have hw_mul : ContinuousOn (fun u ↦ w u * u) (Ioi 0) := hw.mul continuousOn_id
    have hi2 := integrableOn_gaussianParam hw_mul (k + 1) x (ha₀_le x hx_mem) hint1
    dsimp only [F']
    rw [integral_sub (hi1.const_mul (k : ℝ)) (hi2.const_mul 2), integral_const_mul,
      integral_const_mul]; rfl
  rw [← hint_eq]; exact key

private lemma hasDerivAt_compTerm (n j k : ℕ) {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ) (x : ℝ) :
    HasDerivAt (gaussianParam (fun u ↦ (1 - ρ u) * u ^ (n - 1 + j)) k)
      ((k : ℝ) * gaussianParam (fun u ↦ (1 - ρ u) * u ^ (n - 1 + j)) (k - 1) x -
        2 * gaussianParam (fun u ↦ (1 - ρ u) * u ^ (n - 1 + (j + 1))) (k + 1) x) x := by
  have hw : ContinuousOn (fun u ↦ (1 - ρ u) * u ^ (n - 1 + j)) (Ioi 0) :=
    (continuousOn_const.sub hρ.continuousOn).mul (continuous_pow _).continuousOn
  have heq' : ∀ u : ℝ, (1 - ρ u) * u ^ (n - 1 + j) * u = (1 - ρ u) * u ^ (n - 1 + (j + 1)) :=
    fun u ↦ by rw [← Nat.add_assoc, pow_succ]; ring
  have hint1 : IntegrableOn (fun u ↦ |(1 - ρ u) * u ^ (n - 1 + j) * u| * Real.exp (-(0 * u)))
      (Ioi (0 : ℝ)) := by
    simp_rw [heq']; simpa using integrableOn_abs_one_sub_mul_pow hρ (n - 1 + (j + 1))
  have key := hasDerivAt_gaussianParam hw k (Metric.ball_mem_nhds x one_pos)
    (R := |x| + 1) (a₀ := 0)
    (fun y hy ↦ by
      have : |y - x| < 1 := by simpa [Real.dist_eq] using hy
      linarith [abs_add_le (y - x) x, show |y - x + x| = |y| by ring_nf])
    (fun y _ ↦ sq_nonneg y)
    (by simpa using integrableOn_abs_one_sub_mul_pow hρ (n - 1 + j)) hint1
  simpa only [funext heq'] using key

private lemma contDiff_nat_compTerm (n : ℕ) {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ) :
    ∀ m j k : ℕ, ContDiff ℝ m (gaussianParam (fun u ↦ (1 - ρ u) * u ^ (n - 1 + j)) k)
  | 0, j, k => contDiff_zero.mpr (Differentiable.continuous fun x ↦
      (hasDerivAt_compTerm n j k hρ x).differentiableAt)
  | m + 1, j, k => by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hasDerivAt_compTerm n j k hρ x).differentiableAt, fun h ↦ by simp at h, ?_⟩
      have hderiv : deriv (gaussianParam (fun u ↦ (1 - ρ u) * u ^ (n - 1 + j)) k) =
          fun x ↦ (k : ℝ) * gaussianParam (fun u ↦ (1 - ρ u) * u ^ (n - 1 + j)) (k - 1) x -
            2 * gaussianParam (fun u ↦ (1 - ρ u) * u ^ (n - 1 + (j + 1))) (k + 1) x := by
        funext x; exact (hasDerivAt_compTerm n j k hρ x).deriv
      rw [hderiv]
      exact (contDiff_const.mul (contDiff_nat_compTerm n hρ m j (k - 1))).sub
        (contDiff_const.mul (contDiff_nat_compTerm n hρ m (j + 1) (k + 1)))

/-- `lambdaRegulator n ρ` is $C^\infty$ on all of `ℝ` for every `n ≥ 1` and
`IsSchwingerCutoff ρ`. -/
theorem contDiff_lambdaRegulator {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ) :
    ContDiff ℝ ∞ (lambdaRegulator n ρ) := by
  have hcd : ContDiff ℝ ∞ (gaussianParam (fun u ↦ (1 - ρ u) * u ^ (n - 1 + 0)) (2 * n)) :=
    contDiff_infty.mpr fun m ↦ contDiff_nat_compTerm n hρ m 0 (2 * n)
  have heq : lambdaRegulator n ρ = fun x ↦ 1 - ((n - 1).factorial : ℝ)⁻¹ *
      gaussianParam (fun u ↦ (1 - ρ u) * u ^ (n - 1 + 0)) (2 * n) x := by
    funext x; rw [lambdaRegulator_eq_lambdaComplement hn hρ x, lambdaComplement_apply]
    simp [gaussianParam]
  rw [heq]; exact contDiff_const.sub (contDiff_const.mul hcd)

/-- Continuity of `lambdaRegulator n ρ` yields $\lim_{x \to 0} \lambda_n(x) = 1$. -/
theorem tendsto_lambdaIntegral_zero {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ) :
    Tendsto (lambdaIntegral n ρ) (𝓝[≠] 0) (𝓝 1) := by
  have hcont : Tendsto (lambdaRegulator n ρ) (𝓝[≠] 0) (𝓝 1) := by
    simpa [lambdaRegulator_zero] using
      ((contDiff_lambdaRegulator hn hρ).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  exact hcont.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx; exact lambdaRegulator_of_ne_zero n ρ hx)

private lemma integrableOn_posWeight {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ) (m : ℕ) {a₀ : ℝ}
    (ha₀ : 0 < a₀) :
    IntegrableOn (fun u ↦ |ρ u * u ^ m| * Real.exp (-(a₀ * u))) (Ioi (0 : ℝ)) := by
  rcases hρ.exists_bound_pos with ⟨M, _, hM⟩
  have hcont : ContinuousOn (fun u ↦ |ρ u * u ^ m| * Real.exp (-(a₀ * u))) (Ioi (0 : ℝ)) :=
    (hρ.continuousOn.mul (continuous_pow m).continuousOn).abs.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  refine ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi m ha₀).const_mul M).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le),
    abs_mul, abs_of_nonneg (pow_nonneg hu0.le m)]
  have hMu := hM u hu0
  calc |ρ u| * u ^ m * Real.exp (-(a₀ * u)) ≤ M * u ^ m * Real.exp (-(a₀ * u)) := by gcongr
    _ = M * (u ^ m * Real.exp (-(a₀ * u))) := by ring

private lemma contDiffAt_posTerm (n j k : ℕ) {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ)
    {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + j)) k) x := by
  have heq : gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + j)) k =ᶠ[𝓝 x]
      fun y ↦ ((n - 1 + j).factorial : ℝ) * (y ^ k / (y ^ 2) ^ (n - 1 + j + 1)) -
        gaussianParam (fun u ↦ (1 - ρ u) * u ^ (n - 1 + j)) k y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    have hint1 := integrableOn_pow_mul_exp_neg_sq_param (n - 1 + j) k hy
    have hint2 : IntegrableOn
        (fun u ↦ (1 - ρ u) * u ^ (n - 1 + j) * y ^ k * Real.exp (-(u * y ^ 2))) (Ioi (0 : ℝ)) :=
      integrableOn_gaussianParam ((continuousOn_const.sub hρ.continuousOn).mul
        (continuous_pow _).continuousOn) k y (sq_nonneg y)
        (by simpa using integrableOn_abs_one_sub_mul_pow hρ (n - 1 + j))
    have hsub : gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + j)) k y =
        ∫ u in Ioi (0 : ℝ), (u ^ (n - 1 + j) * y ^ k * Real.exp (-(u * y ^ 2)) -
          (1 - ρ u) * u ^ (n - 1 + j) * y ^ k * Real.exp (-(u * y ^ 2))) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
    rw [hsub, integral_sub hint1 hint2, integral_pow_mul_exp_neg_sq_param (n - 1 + j) k hy]
    rfl
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hden : (x ^ 2) ^ (n - 1 + j + 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hx)
  exact (contDiffAt_const.mul
    (((contDiffAt_id (𝕜 := ℝ)).pow k).div (((contDiffAt_id (𝕜 := ℝ)).pow 2).pow _) hden)).sub
      (contDiff_infty.mpr fun m ↦ contDiff_nat_compTerm n hρ m j k).contDiffAt

private lemma hasDerivAt_posTerm (n j k : ℕ) {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + j)) k)
      ((k : ℝ) * gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + j)) (k - 1) x -
        2 * gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + (j + 1))) (k + 1) x) x := by
  have hw : ContinuousOn (fun u ↦ ρ u * u ^ (n - 1 + j)) (Ioi 0) :=
    hρ.continuousOn.mul (continuous_pow _).continuousOn
  have heq' : ∀ u : ℝ, ρ u * u ^ (n - 1 + j) * u = ρ u * u ^ (n - 1 + (j + 1)) := fun u ↦ by
    rw [← Nat.add_assoc, pow_succ]; ring
  let s : Set ℝ := Ioo (x / 2) (x + 1)
  have hs : s ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  let a₀ : ℝ := (x / 2) ^ 2
  have ha₀ : 0 < a₀ := sq_pos_of_pos (by linarith)
  have hint1 : IntegrableOn (fun u ↦ |ρ u * u ^ (n - 1 + j) * u| * Real.exp (-(a₀ * u)))
      (Ioi (0 : ℝ)) := by
    simp_rw [heq']; exact integrableOn_posWeight hρ (n - 1 + (j + 1)) ha₀
  have key := hasDerivAt_gaussianParam hw k hs (R := x + 1) (a₀ := a₀)
    (fun y hy ↦ by rw [abs_of_pos (by linarith [hy.1])]; exact hy.2.le)
    (fun y hy ↦ by dsimp only [a₀]; nlinarith [hy.1, hx])
    (integrableOn_posWeight hρ (n - 1 + j) ha₀) hint1
  simpa only [funext heq'] using key

private lemma decay_posTerm_ge_one (n : ℕ) {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ) :
    ∀ m j k p : ℕ, ∃ C : ℝ, ∀ x ≥ 1,
      x ^ p * |iteratedDeriv m (gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + j)) k) x| ≤ C
  | 0, j, k, p => by
      let q : ℕ := p + k
      rcases hρ.decay_zero_all q with ⟨Cq, _, hbd⟩
      refine ⟨Cq * ((q + (n - 1 + j)).factorial : ℝ), fun x hx ↦ ?_⟩
      have hx0 : 0 < x := by linarith
      have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx0
      have hint_k : IntegrableOn (fun u ↦ ρ u * u ^ (n - 1 + j) * x ^ k * Real.exp (-(u * x ^ 2)))
          (Ioi (0 : ℝ)) :=
        integrableOn_gaussianParam (hρ.continuousOn.mul (continuous_pow _).continuousOn)
          k x (le_refl _) (integrableOn_posWeight hρ (n - 1 + j) hx2)
      have hint_dom : IntegrableOn
          (fun u ↦ (Cq * x ^ k) * (u ^ (q + (n - 1 + j)) * Real.exp (-(x ^ 2 * u))))
          (Ioi (0 : ℝ)) :=
        (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (q + (n - 1 + j)) hx2).const_mul _
      have hnorm : |gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + j)) k x| ≤
          Cq * ((q + (n - 1 + j)).factorial : ℝ) * (x ^ k / (x ^ 2) ^ (q + (n - 1 + j) + 1)) := by
        rw [gaussianParam, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hint_k.norm hint_dom
          measurableSet_Ioi fun u hu ↦ ?_).trans_eq ?_)
        · have hu0 : 0 < u := hu
          simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hu0.le,
            abs_of_nonneg hx0.le, abs_of_pos (Real.exp_pos _)]
          calc |ρ u| * u ^ (n - 1 + j) * x ^ k * Real.exp (-(u * x ^ 2))
              ≤ (Cq * u ^ q) * u ^ (n - 1 + j) * x ^ k * Real.exp (-(u * x ^ 2)) := by
                gcongr; exact hbd u hu0
            _ = (Cq * x ^ k) * (u ^ (q + (n - 1 + j)) * Real.exp (-(x ^ 2 * u))) := by
                rw [mul_assoc Cq, ← pow_add]; ring
        · rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi (q + (n - 1 + j)) hx2]
          ring
      have hpow_le : x ^ p * (x ^ k / (x ^ 2) ^ (q + (n - 1 + j) + 1)) ≤ 1 := by
        rw [← pow_mul, mul_div_assoc', div_le_one (by positivity), ← pow_add]
        exact pow_le_pow_right₀ hx (by dsimp only [q]; omega)
      calc x ^ p * |gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + j)) k x|
          ≤ Cq * ((q + (n - 1 + j)).factorial : ℝ) *
              (x ^ p * (x ^ k / (x ^ 2) ^ (q + (n - 1 + j) + 1))) := by
            have := mul_le_mul_of_nonneg_left hnorm (pow_nonneg hx0.le p)
            linarith
        _ ≤ Cq * ((q + (n - 1 + j)).factorial : ℝ) * 1 := by gcongr
        _ = Cq * ((q + (n - 1 + j)).factorial : ℝ) := mul_one _
  | m + 1, j, k, p => by
      obtain ⟨C₁, hC₁⟩ := decay_posTerm_ge_one n hρ m j (k - 1) p
      obtain ⟨C₂, hC₂⟩ := decay_posTerm_ge_one n hρ m (j + 1) (k + 1) p
      refine ⟨(k : ℝ) * max C₁ 0 + 2 * max C₂ 0, fun x hx ↦ ?_⟩
      have hx0 : 0 < x := by linarith
      have heq_deriv : deriv (gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + j)) k) =ᶠ[𝓝 x]
          fun y ↦ (k : ℝ) * gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + j)) (k - 1) y -
            2 * gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + (j + 1))) (k + 1) y := by
        filter_upwards [isOpen_Ioi.mem_nhds hx0] with y hy
        exact (hasDerivAt_posTerm n j k hρ hy).deriv
      have hm1 : ContDiffAt ℝ m
          (fun y ↦ (k : ℝ) * gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + j)) (k - 1) y) x :=
        contDiffAt_const.mul ((contDiffAt_posTerm n j (k - 1) hρ hx0.ne').of_le (mod_cast le_top))
      have hm2 : ContDiffAt ℝ m
          (fun y ↦ 2 * gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + (j + 1))) (k + 1) y) x :=
        contDiffAt_const.mul
          ((contDiffAt_posTerm n (j + 1) (k + 1) hρ hx0.ne').of_le (mod_cast le_top))
      have hsub : (fun y ↦ (k : ℝ) * gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + j)) (k - 1) y -
            2 * gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + (j + 1))) (k + 1) y) =
          (fun y ↦ (k : ℝ) * gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + j)) (k - 1) y) -
            (fun y ↦ 2 * gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + (j + 1))) (k + 1) y) := rfl
      rw [iteratedDeriv_succ', heq_deriv.iteratedDeriv_eq m, hsub, iteratedDeriv_sub hm1 hm2,
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
      have htri : |(k : ℝ) *
          iteratedDeriv m (gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + j)) (k - 1)) x -
          2 * iteratedDeriv m (gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + (j + 1))) (k + 1)) x| ≤
          (k : ℝ) *
            |iteratedDeriv m (gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + j)) (k - 1)) x| +
            2 * |iteratedDeriv m
              (gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + (j + 1))) (k + 1)) x| :=
        (abs_sub _ _).trans (by simp [abs_mul])
      have h1 := (hC₁ x hx).trans (le_max_left C₁ 0)
      have h2 := (hC₂ x hx).trans (le_max_left C₂ 0)
      calc x ^ p * |(k : ℝ) *
              iteratedDeriv m (gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + j)) (k - 1)) x -
              2 * iteratedDeriv m
                (gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + (j + 1))) (k + 1)) x|
          ≤ x ^ p * ((k : ℝ) *
              |iteratedDeriv m (gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + j)) (k - 1)) x| +
              2 * |iteratedDeriv m
                (gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + (j + 1))) (k + 1)) x|) := by gcongr
        _ ≤ (k : ℝ) * max C₁ 0 + 2 * max C₂ 0 := by
            linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k),
              mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)]

/-- Every Schwinger regulator `lambdaRegulator n ρ` (`n ≥ 1`, `IsSchwingerCutoff ρ`) has
half-line Schwartz decay. -/
theorem isHalfLineSchwartz_lambdaRegulator {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ → ℝ}
    (hρ : IsSchwingerCutoff ρ) :
    IsHalfLineSchwartz (lambdaRegulator n ρ) := by
  have hcd := contDiff_lambdaRegulator hn hρ
  refine (isHalfLineSchwartz_def _).mpr ⟨hcd, fun p m ↦ ?_⟩
  have hcont : Continuous (fun x : ℝ ↦ x ^ p * |iteratedDeriv m (lambdaRegulator n ρ) x|) :=
    (continuous_pow p).mul (((hcd.of_le (mod_cast le_top)).continuous_iteratedDeriv m le_rfl).abs)
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  obtain ⟨C₁, hC₁⟩ := decay_posTerm_ge_one n hρ m 0 (2 * n) p
  refine ⟨max (x₀ ^ p * |iteratedDeriv m (lambdaRegulator n ρ) x₀|)
      (((n - 1).factorial : ℝ)⁻¹ * max C₁ 0), fun x hx ↦ ?_⟩
  by_cases hx1 : x ≤ 1
  · exact (hx₀ ⟨hx, hx1⟩).trans (le_max_left _ _)
  · push Not at hx1
    have heq_pos : lambdaRegulator n ρ =ᶠ[𝓝 x]
        fun y ↦ ((n - 1).factorial : ℝ)⁻¹ *
          gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + 0)) (2 * n) y := by
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith : 0 < x)] with y hy
      rw [lambdaRegulator_of_ne_zero n ρ hy.ne', lambdaIntegral_apply, gaussianParam]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hux : (u * y ^ 2) ^ n = u * u ^ (n - 1) * y ^ (2 * n) := by
        rw [mul_pow, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hn]
      rw [hux]
      calc u⁻¹ * ρ u * (u * u ^ (n - 1) * y ^ (2 * n)) * Real.exp (-(u * y ^ 2))
          = (u⁻¹ * u) * ρ u * u ^ (n - 1) * y ^ (2 * n) * Real.exp (-(u * y ^ 2)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hu.ne', one_mul, add_zero]
    rw [heq_pos.iteratedDeriv_eq m, iteratedDeriv_const_mul_field, abs_mul,
      abs_of_nonneg (by positivity)]
    have hbd := (hC₁ x hx1.le).trans (le_max_left C₁ 0)
    calc x ^ p * (((n - 1).factorial : ℝ)⁻¹ *
            |iteratedDeriv m (gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + 0)) (2 * n)) x|)
        = ((n - 1).factorial : ℝ)⁻¹ * (x ^ p *
            |iteratedDeriv m (gaussianParam (fun u ↦ ρ u * u ^ (n - 1 + 0)) (2 * n)) x|) := by
          ring
      _ ≤ ((n - 1).factorial : ℝ)⁻¹ * max C₁ 0 := by gcongr
      _ ≤ _ := le_max_right _ _

/-- Every Schwinger regulator `lambdaRegulator n ρ` (`n ≥ 1`, `IsSchwingerCutoff ρ`) is a
valid regulator (`IsRegulator`). -/
theorem isRegulator_lambdaRegulator {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ) :
    IsRegulator (lambdaRegulator n ρ) :=
  (isRegulator_iff _).mpr ⟨isHalfLineSchwartz_lambdaRegulator hn hρ, lambdaRegulator_zero n ρ⟩

/-! ### 4. Mellin Transform Formula `\eqref{Mellinlam}` -/

private lemma integrableOn_abs_schwingerCutoff_mul_rpow {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ)
    (z : ℕ) :
    IntegrableOn (fun u ↦ |ρ u| * u ^ (-(((z : ℝ) + 3) / 2))) (Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun u ↦ |ρ u| * u ^ (-(((z : ℝ) + 3) / 2))) (Ioi (0 : ℝ)) :=
    hρ.continuousOn.abs.mul (continuousOn_id.rpow_const fun u hu ↦ Or.inl (ne_of_gt hu))
  rcases hρ.decay_zero (z + 2) with ⟨C, hC⟩
  rcases hρ.exists_bound_pos with ⟨M, _, hM⟩
  have hIoc : IntegrableOn (fun u ↦ |ρ u| * u ^ (-(((z : ℝ) + 3) / 2))) (Ioc (0 : ℝ) 1) := by
    have hdom : IntegrableOn (fun _ : ℝ ↦ max C 0) (Ioc (0 : ℝ) 1) :=
      integrableOn_const measure_Ioc_lt_top.ne
    refine hdom.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    have hpow_le : u ^ (z + 2) * u ^ (-(((z : ℝ) + 3) / 2)) ≤ 1 := by
      have hexp : (((z + 2 : ℕ) : ℝ)) + (-(((z : ℝ) + 3) / 2)) = ((z : ℝ) + 1) / 2 := by
        push_cast; ring
      rw [← Real.rpow_natCast u (z + 2), ← Real.rpow_add hu0, hexp]
      exact Real.rpow_le_one hu0.le hu.2 (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (Real.rpow_nonneg hu0.le _)]
    calc |ρ u| * u ^ (-(((z : ℝ) + 3) / 2))
        ≤ (C * u ^ (z + 2)) * u ^ (-(((z : ℝ) + 3) / 2)) := by gcongr; exact hC u hu
      _ ≤ max C 0 * 1 := by
          rw [mul_assoc]
          exact mul_le_mul (le_max_left C 0) hpow_le (by positivity) (le_max_right C 0)
      _ = max C 0 := mul_one _
  have hIoi : IntegrableOn (fun u ↦ |ρ u| * u ^ (-(((z : ℝ) + 3) / 2))) (Ioi (1 : ℝ)) := by
    have hlt : -(((z : ℝ) + 3) / 2) < -1 := by linarith [Nat.cast_nonneg (α := ℝ) z]
    refine ((integrableOn_Ioi_rpow_of_lt hlt zero_lt_one).const_mul M).mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : (1 : ℝ) < u := hu
    have hu0 : 0 < u := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (Real.rpow_nonneg hu0.le _)]
    exact mul_le_mul_of_nonneg_right (hM u hu0) (Real.rpow_nonneg hu0.le _)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi

/-- Integrability of `u ↦ ρ u * u ^ (-((z + 3) / 2))` on `(0, ∞)` for any
`IsSchwingerCutoff ρ`. -/
theorem integrableOn_schwingerCutoff_mul_rpow {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ) (z : ℕ) :
    IntegrableOn (fun u ↦ ρ u * u ^ (-(((z : ℝ) + 3) / 2))) (Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun u ↦ ρ u * u ^ (-(((z : ℝ) + 3) / 2))) (Ioi (0 : ℝ)) :=
    hρ.continuousOn.mul (continuousOn_id.rpow_const fun u hu ↦ Or.inl (ne_of_gt hu))
  refine (integrableOn_abs_schwingerCutoff_mul_rpow hρ z).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.le _)]

private lemma integrableOn_pow_mul_exp_neg_sq (k : ℕ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-(u * x ^ 2))) (Ioi (0 : ℝ)) := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ k * Real.exp (-(u * x ^ 2))) :=
    (continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)).neg)
  have hIoc : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-(u * x ^ 2))) (Ioc (0 : ℝ) 1) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-(u * x ^ 2))) (Ioi (1 : ℝ)) := by
    refine ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k hu).mono_set
      (Ioi_subset_Ioi zero_le_one)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx; have hx0 : 0 ≤ x := by linarith
    have hxle : x ≤ x ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 k), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (pow_nonneg hx0 k)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi

private lemma integral_pow_mul_exp_neg_sq (k : ℕ) {u : ℝ} (hu : 0 < u) :
    ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-(u * x ^ 2)) =
      u ^ (-(((k : ℝ) + 1) / 2)) * (1 / 2) * Real.Gamma (((k : ℝ) + 1) / 2) := by
  have heq : (fun x : ℝ ↦ x ^ k * Real.exp (-(u * x ^ 2))) =
      fun x : ℝ ↦ x ^ (k : ℝ) * Real.exp (-u * x ^ (2 : ℝ)) := by
    funext x; rw [Real.rpow_natCast, Real.rpow_two, neg_mul]
  rw [heq, integral_rpow_mul_exp_neg_mul_rpow (by norm_num)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) hu]
  congr 1; ring

/-- Mellin transform formula `\eqref{Mellinlam}` for Schwinger proper-time regulators:
$C_z[\lambda_n] = \frac{\Gamma(n + (z+1)/2)}{2(n-1)!} \int_0^\infty \rho(u)\,u^{-(z+3)/2}\,du$. -/
theorem mellinMoment_lambdaRegulator {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ → ℝ}
    (hρ : IsSchwingerCutoff ρ) (z : ℕ) :
    mellinMoment z (lambdaRegulator n ρ) =
      Real.Gamma ((n : ℝ) + ((z : ℝ) + 1) / 2) / (2 * ((n - 1).factorial : ℝ)) *
        ∫ u in Ioi (0 : ℝ), ρ u * u ^ (-(((z : ℝ) + 3) / 2)) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let G : ℝ → ℝ → ℝ := fun x u ↦ (ρ u * u ^ (n - 1)) * (x ^ (z + 2 * n) * Real.exp (-(u * x ^ 2)))
  have hG_eq : ∀ x ∈ Ioi (0 : ℝ), ∀ u ∈ Ioi (0 : ℝ),
      x ^ z * (u⁻¹ * ρ u * (u * x ^ 2) ^ n * Real.exp (-(u * x ^ 2))) = G x u := by
    intro x _ u hu
    have hux : (u * x ^ 2) ^ n = u * u ^ (n - 1) * x ^ (2 * n) := by
      rw [mul_pow, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hn]
    dsimp only [G]; rw [hux, pow_add]
    calc x ^ z * (u⁻¹ * ρ u * (u * u ^ (n - 1) * x ^ (2 * n)) * Real.exp (-(u * x ^ 2)))
        = (u⁻¹ * u) * (ρ u * u ^ (n - 1)) * (x ^ z * x ^ (2 * n) * Real.exp (-(u * x ^ 2))) := by
          ring
      _ = _ := by rw [inv_mul_cancel₀ hu.ne', one_mul]
  have h_rewrite : mellinMoment z (lambdaRegulator n ρ) =
      ((n - 1).factorial : ℝ)⁻¹ * ∫ x in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), G x u := by
    rw [mellinMoment_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [lambdaRegulator_of_ne_zero n ρ hx.ne', lambdaIntegral_apply, ← mul_assoc,
      ← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [← hG_eq x hx u hu]; ring
  have h_aem : AEStronglyMeasurable (Function.uncurry G) (μ.prod μ) :=
    (((hρ.continuousOn.mul (continuous_pow (n - 1)).continuousOn).aestronglyMeasurable
      measurableSet_Ioi).comp_snd).mul
      (((continuous_fst.pow _).mul (Real.continuous_exp.comp
        ((continuous_snd.mul (continuous_fst.pow 2)).neg))).aestronglyMeasurable)
  have hexp_simpl : (((z + 2 * n : ℕ) : ℝ) + 1) / 2 = (n : ℝ) + ((z : ℝ) + 1) / 2 := by
    push_cast; ring
  have hu_pow_simpl : ∀ u > (0 : ℝ),
      u ^ (n - 1) * u ^ (-((n : ℝ) + ((z : ℝ) + 1) / 2)) = u ^ (-(((z : ℝ) + 3) / 2)) := by
    intro u hu
    have hexp : ((n - 1 : ℕ) : ℝ) + (-((n : ℝ) + ((z : ℝ) + 1) / 2)) = -(((z : ℝ) + 3) / 2) := by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring
    rw [← Real.rpow_natCast u (n - 1), ← Real.rpow_add hu, hexp]
  have h_prod : Integrable (Function.uncurry G) (μ.prod μ) := by
    refine (integrable_prod_iff' h_aem).mpr ⟨?_, ?_⟩
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
      exact (integrableOn_pow_mul_exp_neg_sq (z + 2 * n) hu).const_mul (ρ u * u ^ (n - 1))
    · have hdom : Integrable (fun u ↦ (1 / 2 * Real.Gamma ((n : ℝ) + ((z : ℝ) + 1) / 2)) *
          (|ρ u| * u ^ (-(((z : ℝ) + 3) / 2)))) μ :=
        (integrableOn_abs_schwingerCutoff_mul_rpow hρ z).const_mul _
      refine hdom.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
      dsimp only [Function.uncurry]
      have hcongr : (∫ x in Ioi (0 : ℝ), ‖G x u‖) = (|ρ u| * u ^ (n - 1)) *
          ∫ x in Ioi (0 : ℝ), x ^ (z + 2 * n) * Real.exp (-(u * x ^ 2)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        simp only [G, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hu.le,
          abs_of_nonneg hx.le, abs_of_pos (Real.exp_pos _)]
      rw [hcongr, integral_pow_mul_exp_neg_sq (z + 2 * n) hu, hexp_simpl, ← hu_pow_simpl u hu]
      ring
  rw [h_rewrite, integral_integral_swap h_prod]
  have h_inner : (∫ u in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), G x u) =
      (1 / 2 * Real.Gamma ((n : ℝ) + ((z : ℝ) + 1) / 2)) *
        ∫ u in Ioi (0 : ℝ), ρ u * u ^ (-(((z : ℝ) + 3) / 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    dsimp only [G]
    rw [integral_const_mul, integral_pow_mul_exp_neg_sq (z + 2 * n) hu, hexp_simpl,
      ← hu_pow_simpl u hu]; ring
  rw [h_inner]; ring

/-! ### 5. Enhanced Schwinger Regulators `\eqref{enhlam}` and Sign-Change Property -/

/-- Normalization coefficient $c_{n, z} = \frac{(n-1)!}{\Gamma(n + (z+1)/2)}$ appearing in
`\eqref{enhlam}`. -/
noncomputable def schwingerCoeff (n z : ℕ) : ℝ :=
  ((n - 1).factorial : ℝ) / Real.Gamma ((n : ℝ) + ((z : ℝ) + 1) / 2)

/-- Unapplied definitional unfolding of `schwingerCoeff`. -/
theorem schwingerCoeff_def :
    schwingerCoeff = fun (n z : ℕ) ↦
      ((n - 1).factorial : ℝ) / Real.Gamma ((n : ℝ) + ((z : ℝ) + 1) / 2) := by rfl

/-- Evaluation formula for `schwingerCoeff n z`. -/
@[simp]
theorem schwingerCoeff_apply (n z : ℕ) :
    schwingerCoeff n z = ((n - 1).factorial : ℝ) / Real.Gamma ((n : ℝ) + ((z : ℝ) + 1) / 2) := by
  rfl

/-- Positivity of `schwingerCoeff n z` for all `n, z : ℕ`. -/
theorem schwingerCoeff_pos (n z : ℕ) : 0 < schwingerCoeff n z :=
  div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Real.Gamma_pos_of_pos (by positivity))

private lemma schwingerCoeff_succ_lt {k : ℕ} (hk : 1 ≤ k) (z : ℕ) :
    schwingerCoeff (k + 1) z < schwingerCoeff k z := by
  have harg : (0 : ℝ) < (k : ℝ) + ((z : ℝ) + 1) / 2 := by positivity
  have hgamma_ne : Real.Gamma ((k : ℝ) + ((z : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos harg).ne'
  have hrec : schwingerCoeff (k + 1) z =
      ((k : ℝ) / ((k : ℝ) + ((z : ℝ) + 1) / 2)) * schwingerCoeff k z := by
    rw [schwingerCoeff_apply, schwingerCoeff_apply]
    have hfac : ((k + 1 - 1).factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      have hk' : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hk', Nat.factorial_succ, Nat.cast_mul, Nat.sub_add_cancel hk]
    have hg : Real.Gamma (((k + 1 : ℕ) : ℝ) + ((z : ℝ) + 1) / 2) =
        ((k : ℝ) + ((z : ℝ) + 1) / 2) * Real.Gamma ((k : ℝ) + ((z : ℝ) + 1) / 2) := by
      have heq : ((k + 1 : ℕ) : ℝ) + ((z : ℝ) + 1) / 2 = ((k : ℝ) + ((z : ℝ) + 1) / 2) + 1 := by
        push_cast; ring
      rw [heq, Real.Gamma_add_one harg.ne']
    rw [hfac, hg]; field_simp [harg.ne', hgamma_ne]
  rw [hrec]
  have hfrac : (k : ℝ) / ((k : ℝ) + ((z : ℝ) + 1) / 2) < 1 :=
    (div_lt_one harg).mpr (by linarith [show (0 : ℝ) < ((z : ℝ) + 1) / 2 by positivity])
  simpa using mul_lt_mul_of_pos_right hfrac (schwingerCoeff_pos k z)

/-- `n ↦ schwingerCoeff n z` is strictly decreasing on `1 ≤ n`. -/
theorem schwingerCoeff_strictAnti (z : ℕ) : StrictAntiOn (fun n ↦ schwingerCoeff n z) (Ici 1) := by
  intro n hn m hm hnm; simp only [mem_Ici] at hn hm; dsimp only
  induction m, hnm using Nat.le_induction with
  | base => exact schwingerCoeff_succ_lt hn z
  | succ k hk ih =>
      have hk1 : 1 ≤ k := hn.trans (Nat.le_of_succ_le hk)
      exact (schwingerCoeff_succ_lt hk1 z).trans (ih hk1)

/-- Distinct indices `n ≠ m` (`1 ≤ n, m`) yield distinct Schwinger coefficients. -/
theorem schwingerCoeff_ne_of_ne {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ≠ m) (z : ℕ) :
    schwingerCoeff n z ≠ schwingerCoeff m z := by
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · exact (schwingerCoeff_strictAnti z hn hm hlt).ne'
  · exact (schwingerCoeff_strictAnti z hm hn hgt).ne

/-- Enhanced Schwinger regulator `\eqref{enhlam}` of order `z`:
$\eta_{[z]}(x) = \frac{c_{n,z}\lambda_n(x) - c_{m,z}\lambda_m(x)}{c_{n,z} - c_{m,z}}$. -/
noncomputable def enhLambdaRegulator (n m z : ℕ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (schwingerCoeff n z * lambdaRegulator n ρ x - schwingerCoeff m z * lambdaRegulator m ρ x) /
    (schwingerCoeff n z - schwingerCoeff m z)

/-- Unapplied definitional unfolding of `enhLambdaRegulator`. -/
theorem enhLambdaRegulator_def :
    enhLambdaRegulator = fun (n m z : ℕ) (ρ : ℝ → ℝ) (x : ℝ) ↦
      (schwingerCoeff n z * lambdaRegulator n ρ x - schwingerCoeff m z * lambdaRegulator m ρ x) /
        (schwingerCoeff n z - schwingerCoeff m z) := by rfl

/-- Evaluation formula for `enhLambdaRegulator n m z ρ x`. -/
@[simp]
theorem enhLambdaRegulator_apply (n m z : ℕ) (ρ : ℝ → ℝ) (x : ℝ) :
    enhLambdaRegulator n m z ρ x =
      (schwingerCoeff n z * lambdaRegulator n ρ x - schwingerCoeff m z * lambdaRegulator m ρ x) /
        (schwingerCoeff n z - schwingerCoeff m z) := by rfl

/-- Normalization `enhLambdaRegulator n m z ρ 0 = 1` for `1 ≤ n`, `1 ≤ m`, `n ≠ m`. -/
theorem enhLambdaRegulator_zero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ≠ m) (z : ℕ)
    (ρ : ℝ → ℝ) :
    enhLambdaRegulator n m z ρ 0 = 1 := by
  simp only [enhLambdaRegulator_apply, lambdaRegulator_zero, mul_one]
  exact div_self (sub_ne_zero.mpr (schwingerCoeff_ne_of_ne hn hm hnm z))

private lemma enhLambdaRegulator_eq_sub (n m z : ℕ) (ρ : ℝ → ℝ) :
    enhLambdaRegulator n m z ρ =
      (fun x ↦ (schwingerCoeff n z - schwingerCoeff m z)⁻¹ *
          (schwingerCoeff n z * lambdaRegulator n ρ x)) -
        (fun x ↦ (schwingerCoeff n z - schwingerCoeff m z)⁻¹ *
          (schwingerCoeff m z * lambdaRegulator m ρ x)) := by
  funext x; simp only [enhLambdaRegulator_apply, Pi.sub_apply]; ring

/-- The enhanced Schwinger combination `enhLambdaRegulator n m z ρ` is a valid regulator
for `1 ≤ n`, `1 ≤ m`, `n ≠ m`, and `IsSchwingerCutoff ρ`. -/
theorem isRegulator_enhLambdaRegulator {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ≠ m)
    (z : ℕ) {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ) :
    IsRegulator (enhLambdaRegulator n m z ρ) := by
  refine (isRegulator_iff _).mpr ⟨?_, enhLambdaRegulator_zero hn hm hnm z ρ⟩
  rw [enhLambdaRegulator_eq_sub]
  exact (((isHalfLineSchwartz_lambdaRegulator hn hρ).smul _).smul _).sub
    (((isHalfLineSchwartz_lambdaRegulator hm hρ).smul _).smul _)

/-- The enhanced Schwinger combination `\eqref{enhlam}` is an enhanced regulator of order `z`
(`IsEnhancedOrder z`) for all `1 ≤ n`, `1 ≤ m` with `n ≠ m` and `IsSchwingerCutoff ρ`. -/
theorem enhLambdaRegulator_isEnhancedOrder {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ≠ m)
    (z : ℕ) {ρ : ℝ → ℝ} (hρ : IsSchwingerCutoff ρ) :
    IsEnhancedOrder z (enhLambdaRegulator n m z ρ) := by
  refine (isEnhancedOrder_iff _ _).mpr ⟨isRegulator_enhLambdaRegulator hn hm hnm z hρ, ?_⟩
  have hs1 := ((isHalfLineSchwartz_lambdaRegulator hn hρ).smul (schwingerCoeff n z)).smul
    (schwingerCoeff n z - schwingerCoeff m z)⁻¹
  have hs2 := ((isHalfLineSchwartz_lambdaRegulator hm hρ).smul (schwingerCoeff m z)).smul
    (schwingerCoeff n z - schwingerCoeff m z)⁻¹
  rw [enhLambdaRegulator_eq_sub, mellinMoment_sub z hs1 hs2, mellinMoment_const_mul,
    mellinMoment_const_mul, mellinMoment_const_mul, mellinMoment_const_mul,
    mellinMoment_lambdaRegulator hn hρ z, mellinMoment_lambdaRegulator hm hρ z]
  have hc_mul : ∀ k : ℕ, schwingerCoeff k z *
      (Real.Gamma ((k : ℝ) + ((z : ℝ) + 1) / 2) / (2 * ((k - 1).factorial : ℝ)) *
        ∫ u in Ioi (0 : ℝ), ρ u * u ^ (-(((z : ℝ) + 3) / 2))) =
      1 / 2 * ∫ u in Ioi (0 : ℝ), ρ u * u ^ (-(((z : ℝ) + 3) / 2)) := by
    intro k
    have hfac : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hg : Real.Gamma ((k : ℝ) + ((z : ℝ) + 1) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [schwingerCoeff_apply]; field_simp [hfac, hg]
  rw [hc_mul n, hc_mul m]; ring

/-- Sign-change theorem (`QFT1PRDv1revised.tex:334`): every enhanced regulator of order `z` must
take a strictly negative value on `(0, ∞)`. -/
theorem exists_neg_of_isEnhancedOrder {z : ℕ} {η : ℝ → ℝ} (hη : IsEnhancedOrder z η) :
    ∃ x ∈ Ioi (0 : ℝ), η x < 0 := by
  by_contra hnonneg; push Not at hnonneg
  obtain ⟨hreg, hmom⟩ := (isEnhancedOrder_iff _ _).mp hη
  have hhs : IsHalfLineSchwartz η := hreg.isHalfLineSchwartz
  have hcont : Continuous (fun x ↦ x ^ z * η x) := (continuous_pow z).mul hhs.continuous
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x ↦ x ^ z * η x :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      mul_nonneg (pow_nonneg hx.le z) (hnonneg x hx)
  have hae : (fun x ↦ x ^ z * η x) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn (hhs.integrableOn_pow_mul z)).mp
      (by simpa [mellinMoment_def] using hmom)
  have hzero_on : ∀ x ∈ Ioi (0 : ℝ), η x = 0 := by
    intro x hx
    have hprod_zero : x ^ z * η x = 0 := by
      by_contra hne
      have hpos : 0 < volume (Ioi (0 : ℝ) ∩ {y : ℝ | y ^ z * η y ≠ 0}) :=
        (isOpen_Ioi.inter (isOpen_ne.preimage hcont)).measure_pos volume ⟨x, hx, hne⟩
      have hae' : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), y ^ z * η y = 0 := hae
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi, inter_comm] at hae'
      exact hpos.ne' hae'
    exact (mul_eq_zero.mp hprod_zero).resolve_left (pow_ne_zero z hx.ne')
  have htend0 : Tendsto η (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx; exact (hzero_on x hx).symm)
  linarith [tendsto_nhds_unique hhs.continuous.continuousWithinAt htend0, hreg.eval_zero]

end Papers.arxiv_2401_10981
