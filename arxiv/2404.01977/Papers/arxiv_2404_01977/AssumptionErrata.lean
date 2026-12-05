module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Lei, Kehui Chen, Haeun Moon, "Least
   Squares Inference for Data with Network Dependency", arXiv:2404.01977 (v1),
   https://arxiv.org/abs/2404.01977v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01977.Assumptions
public import PaperLib.Statistics.Dependence.Correlation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Assumption 2(c) Source Discrepancy Counterexamples

Formalizes concrete i.i.d. Rademacher noise counterexamples accompanying
`README.md#formalization-notes` for the
literal statement of Assumption 2(c) (`\label{ass:decay}`, `OLSnetwork.tex` lines 286--287) in
Jing Lei, Kehui Chen, and Haeun Moon, "Least Squares Inference for Data with Network Dependency"
(`arXiv:2404.01977v1`).

## Main declarations

- `Papers.arxiv_2404_01977.rademacherProdMeasure`,
  `Papers.arxiv_2404_01977.rademacherNoise`: canonical i.i.d. Rademacher product law on
  `Fin n → Bool` (`Measure.pi fun _ ↦ ProbabilityTheory.fairBoolMeasure`) and coordinate random
  variables (`ProbabilityTheory.rademacherBool`).
- `Papers.arxiv_2404_01977.radNoise_fails_isLiteralPaperDecay`: i.i.d. Rademacher noise violates
  `IsLiteralPaperDecay` for every `ρ, c : ℝ` and every network distance `d`.
- `Papers.arxiv_2404_01977.radNoise_fails_isLiteralPaperDecay_nonneg_t`: even when restricted to
  `t ≥ 0`, omitting test-function norms `‖h‖_∞ + ‖h'‖_∞` violates Assumption 2(c) on i.i.d.
  Rademacher noise.
- `Papers.arxiv_2404_01977.rademacher_cov_pos_negative_t_fails`: omitting `|t|` allows
  `1 + t |U| < 0` for `t < -|U|⁻¹`, making the right-hand side strictly negative while the
  covariance magnitude on the left-hand side is nonnegative.

## Source correspondence

Accompanies `\label{ass:decay}` part (c) in `OLSnetwork.tex`
(`arXiv:2404.01977v1`, lines 286--287).

## Formalization Notes

See `README.md#formalization-notes` for details on the test-function norm factor and `|t|` in
`\label{ass:decay}` part (c).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2404_01977

section ErrataCounterexamples

/-- Product Rademacher probability measure on `Fin n → Bool`, built as the finite product of
`ProbabilityTheory.fairBoolMeasure`. -/
noncomputable def rademacherProdMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ ↦ ProbabilityTheory.fairBoolMeasure

/-- Coordinate i.i.d. Rademacher noise vector `ω ↦ (i ↦ ±1)` built from
`ProbabilityTheory.rademacherBool`. -/
def rademacherNoise (n : ℕ) (ω : Fin n → Bool) (i : Fin n) : ℝ :=
  ProbabilityTheory.rademacherBool (ω i)

lemma rademacherNoise_def (n : ℕ) (ω : Fin n → Bool) (i : Fin n) :
    rademacherNoise n ω i = ProbabilityTheory.rademacherBool (ω i) := rfl

/-- `rademacherProdMeasure n` is a probability measure for every `n : ℕ`. -/
instance instIsProbabilityMeasureRademacherProdMeasure (n : ℕ) :
    IsProbabilityMeasure (rademacherProdMeasure n) := by
  dsimp [rademacherProdMeasure]; infer_instance

private lemma measurable_rademacherBool : Measurable ProbabilityTheory.rademacherBool := by
  have hEq : ProbabilityTheory.rademacherBool = fun b : Bool ↦ if b then (1 : ℝ) else -1 := by
    ext b; cases b <;> simp [ProbabilityTheory.rademacherBool_false,
      ProbabilityTheory.rademacherBool_true]
  rw [hEq]
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const measurable_const

private lemma rademacherNoise_measurable (n : ℕ) (i : Fin n) :
    Measurable (fun ω ↦ rademacherNoise n ω i) :=
  measurable_rademacherBool.comp (measurable_pi_apply i)

private lemma rademacherNoise_abs_eq_one (n : ℕ) (ω : Fin n → Bool) (i : Fin n) :
    |rademacherNoise n ω i| = 1 := by
  dsimp [rademacherNoise]
  cases ω i <;> simp [ProbabilityTheory.rademacherBool_false,
    ProbabilityTheory.rademacherBool_true]

private lemma rademacherNoise_sq_eq_one (n : ℕ) (ω : Fin n → Bool) (i : Fin n) :
    (rademacherNoise n ω i) ^ 2 = 1 := by
  rw [← sq_abs, rademacherNoise_abs_eq_one, one_pow]

private lemma rademacherNoise_integral_eq_zero (n : ℕ) (i : Fin n) :
    ∫ ω, rademacherNoise n ω i ∂(rademacherProdMeasure n) = 0 := by
  have hMap : Measure.map (fun ω : Fin n → Bool ↦ ω i) (rademacherProdMeasure n) =
      ProbabilityTheory.fairBoolMeasure :=
    (measurePreserving_eval (fun _ : Fin n ↦ ProbabilityTheory.fairBoolMeasure) i).map_eq
  have hEq : ∫ ω, rademacherNoise n ω i ∂(rademacherProdMeasure n) =
      ∫ b : Bool, ProbabilityTheory.rademacherBool b ∂ProbabilityTheory.fairBoolMeasure := by
    rw [← hMap, integral_map (measurable_pi_apply i).aemeasurable
      measurable_rademacherBool.aestronglyMeasurable]
    rfl
  rw [hEq, ProbabilityTheory.integral_rademacherBool]

private lemma rademacherNoise_ae_ne_zero :
    ¬ ((fun ω ↦ rademacherNoise 1 ω 0) =ᵐ[rademacherProdMeasure 1] 0) := by
  intro hAe
  have hInt : ∫ ω, (rademacherNoise 1 ω 0) ^ 2 ∂(rademacherProdMeasure 1) = 0 := by
    have hAe2 : (fun ω ↦ (rademacherNoise 1 ω 0) ^ 2) =ᵐ[rademacherProdMeasure 1] 0 :=
      hAe.mono fun ω hω ↦ by
        change (rademacherNoise 1 ω 0) ^ 2 = 0
        have h0 : rademacherNoise 1 ω 0 = 0 := hω
        rw [h0, zero_pow two_ne_zero]
    simpa using integral_congr_ae hAe2
  have hOne : (fun ω ↦ (rademacherNoise 1 ω 0) ^ 2) = fun _ ↦ (1 : ℝ) :=
    funext fun ω ↦ rademacherNoise_sq_eq_one 1 ω 0
  rw [hOne, integral_const] at hInt
  simp at hInt

/-- Standard i.i.d. Rademacher errors violate `IsLiteralPaperDecay` for every choice of `ρ, c : ℝ`
and every network distance `d`. -/
theorem radNoise_fails_isLiteralPaperDecay
    (d : ∀ n, Fin n → Fin n → ℝ≥0∞) (ρ c : ℝ) :
    ¬ IsLiteralPaperDecay rademacherProdMeasure d rademacherNoise ρ c := by
  intro hLit
  have hInt : ∀ n i, Integrable (fun ω ↦ rademacherNoise n ω i) (rademacherProdMeasure n) :=
    fun n i ↦ Integrable.of_bound (rademacherNoise_measurable n i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, rademacherNoise_abs_eq_one])
  have hAe := literalPaperDecay_imp_ae_eq_zero (fun _ ↦ inferInstance)
    rademacherNoise_measurable hInt rademacherNoise_integral_eq_zero hLit 1 0
  exact rademacherNoise_ae_ne_zero hAe

/-- Even when restricted to nonnegative `t ≥ 0`, i.i.d. Rademacher errors violate any uniform
covariance decay bound that omits test-function uniform and derivative norms. -/
theorem radNoise_fails_isLiteralPaperDecay_nonneg_t
    (d : ∀ n, Fin n → Fin n → ℝ≥0∞) (ρ c : ℝ) :
    ¬ (∀ n (i : Fin n) (U : Finset (Fin n)) (t : ℝ), 0 ≤ t →
      ∀ (h : ℝ → ℝ) (B₀ B₁ : ℝ),
        Differentiable ℝ h → (∀ x, |h x| ≤ B₀) → (∀ x, |deriv h x| ≤ B₁) →
        |ProbabilityTheory.covariance (fun ω ↦ rademacherNoise n ω i)
          (fun ω ↦ h (t * ∑ j ∈ U, rademacherNoise n ω j)) (rademacherProdMeasure n)| ≤
          c * (1 + t * (U.card : ℝ)) * decayPow ρ (setDist (d n) i U)) := by
  intro hLit
  let C₀ : ℝ := c * (1 + (1 : ℝ) * (({0} : Finset (Fin 1)).card : ℝ)) *
    decayPow ρ (setDist (d 1) 0 {0})
  let I : ℝ := ProbabilityTheory.covariance (fun ω ↦ rademacherNoise 1 ω 0)
    (fun ω ↦ Real.arctan (rademacherNoise 1 ω 0)) (rademacherProdMeasure 1)
  have hCovVal : I = Real.arctan 1 := by
    have hProdConst : (fun ω ↦ rademacherNoise 1 ω 0 * Real.arctan (rademacherNoise 1 ω 0)) =
        fun _ ↦ Real.arctan 1 := funext fun ω ↦ by
      dsimp [rademacherNoise]
      cases ω 0 <;> simp [ProbabilityTheory.rademacherBool_false,
        ProbabilityTheory.rademacherBool_true, Real.arctan_neg]
    dsimp [I]
    rw [ProbabilityTheory.covariance]
    have hSub : (fun ω ↦ (rademacherNoise 1 ω 0 -
          ∫ ω', rademacherNoise 1 ω' 0 ∂(rademacherProdMeasure 1)) *
        (Real.arctan (rademacherNoise 1 ω 0) -
          ∫ ω', Real.arctan (rademacherNoise 1 ω' 0) ∂(rademacherProdMeasure 1))) =
        fun ω ↦ Real.arctan 1 - rademacherNoise 1 ω 0 *
          ∫ ω', Real.arctan (rademacherNoise 1 ω' 0) ∂(rademacherProdMeasure 1) := by
      ext ω
      rw [rademacherNoise_integral_eq_zero]
      have hP : rademacherNoise 1 ω 0 * Real.arctan (rademacherNoise 1 ω 0) = Real.arctan 1 :=
        congr_fun hProdConst ω
      nlinarith
    have hIntRad : Integrable (fun ω ↦ rademacherNoise 1 ω 0) (rademacherProdMeasure 1) :=
      Integrable.of_bound (rademacherNoise_measurable 1 0).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, rademacherNoise_abs_eq_one])
    rw [hSub, integral_sub (integrable_const _) (hIntRad.mul_const _),
      integral_mul_const, rademacherNoise_integral_eq_zero, zero_mul, sub_zero, integral_const]
    simp
  have hIPos : 0 < I := hCovVal ▸ Real.arctan_pos.mpr zero_lt_one
  let M : ℝ := (max C₀ 0 + 1) / I
  have hMPos : 0 < M := by positivity
  have hBound := hLit 1 0 {0} 1 zero_le_one (fun x ↦ M * Real.arctan x)
    (M * (Real.pi / 2)) M (Real.differentiable_arctan.const_mul M)
    (fun x ↦ by
      rw [abs_mul, abs_of_pos hMPos]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le,
        (Real.arctan_lt_pi_div_two x).le⟩) hMPos.le)
    (fun x ↦ by
      have hDeriv : deriv (fun y : ℝ ↦ M * Real.arctan y) x = M * (1 + x ^ 2)⁻¹ := by
        simp [Real.deriv_arctan]
      rw [hDeriv, abs_mul, abs_of_pos hMPos, abs_of_pos (inv_pos.mpr (by positivity))]
      exact mul_le_of_le_one_right hMPos.le
        (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg x))))
  have hSum1 : (fun ω : Fin 1 → Bool ↦ M * Real.arctan ((1 : ℝ) * ∑ j ∈ ({0} : Finset (Fin 1)),
      rademacherNoise 1 ω j)) = fun ω ↦ M * Real.arctan (rademacherNoise 1 ω 0) := by
    ext ω; simp
  rw [hSum1] at hBound
  have hCovScale : ProbabilityTheory.covariance (fun ω ↦ rademacherNoise 1 ω 0)
      (fun ω ↦ M * Real.arctan (rademacherNoise 1 ω 0)) (rademacherProdMeasure 1) = M * I :=
    ProbabilityTheory.covariance_const_mul_right M
  rw [hCovScale, abs_mul, abs_of_pos hMPos, abs_of_pos hIPos] at hBound
  have hEval : M * I = max C₀ 0 + 1 := by dsimp [M]; field_simp
  have hMax : C₀ < max C₀ 0 + 1 := lt_of_le_of_lt (le_max_left C₀ 0) (lt_add_one _)
  linarith

/-- Without an absolute value `|t|` on the scalar multiplier `t`, a sufficiently negative `t` makes
`c * (1 + t * |U|) < 0`, which strictly underbounds the nonnegative covariance magnitude
`|Cov(εᵢ, h(t S_U))| ≥ 0`. -/
theorem rademacher_cov_pos_negative_t_fails
    (d : ∀ n, Fin n → Fin n → ℝ≥0∞) {ρ c : ℝ} (hc : 0 < c)
    {n : ℕ} (i : Fin n) (U : Finset (Fin n)) (hU : U.Nonempty) (hDist : setDist (d n) i U = 0)
    (t : ℝ) (ht : t < -(U.card : ℝ)⁻¹) :
    ∃ (h : ℝ → ℝ) (B₀ B₁ : ℝ),
      Differentiable ℝ h ∧ (∀ x, |h x| ≤ B₀) ∧ (∀ x, |deriv h x| ≤ B₁) ∧
      c * (1 + t * (U.card : ℝ)) * decayPow ρ (setDist (d n) i U) <
        |ProbabilityTheory.covariance (fun ω ↦ rademacherNoise n ω i)
          (fun ω ↦ h (t * ∑ j ∈ U, rademacherNoise n ω j)) (rademacherProdMeasure n)| := by
  refine ⟨fun _ ↦ (0 : ℝ), 0, 0, differentiable_const 0, fun _ ↦ by simp,
    fun _ ↦ by simp, ?_⟩
  have hUCard : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU.card_pos
  have hNeg : 1 + t * (U.card : ℝ) < 0 := by
    have hMul := mul_lt_mul_of_pos_right ht hUCard
    rw [neg_mul, inv_mul_cancel₀ hUCard.ne'] at hMul
    linarith
  have hRhs : c * (1 + t * (U.card : ℝ)) * decayPow ρ (setDist (d n) i U) < 0 := by
    rw [hDist, decayPow_zero, mul_one]
    exact mul_neg_of_pos_of_neg hc hNeg
  exact hRhs.trans_le (abs_nonneg _)

end ErrataCounterexamples

end Papers.arxiv_2404_01977
