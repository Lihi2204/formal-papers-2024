module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananda Theertha Suresh, Andrew Thangaraj,
   Aditya Nanda Kishore Khandavally, "Rate of Model Collapse in Recursive Training",
   arXiv:2412.17646 (v1), https://arxiv.org/abs/2412.17646. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17646.GaussianMixtureML

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Approximate Joint ML Estimation and Adaptive Variance Bounds for Symmetric GMMs

Formalizes the approximate joint maximum-likelihood estimator `(gmmApproxMean, gmmApproxVar)` for
the symmetric two-component Gaussian mixture model, its explicit curve-circle intersection
characterization and variance sandwich bounds, the adaptive approximate joint ML estimator
`approxJointMLEst` for recursive training, and the counterexample witness for the fixed `a = 50`
lower bound in `arXiv:2412.17646v1`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.17646».gmmApproxCurveMu`,
  `Papers.«arxiv-2412.17646».gmmApproxCurveSigmaSq`,
  `Papers.«arxiv-2412.17646».gmmApproxVar`,
  `Papers.«arxiv-2412.17646».gmmApproxMean`: approximate joint ML curves and closed-form mean and
  variance estimators, sign invariance, nonnegativity, and circle identity.
- `Papers.«arxiv-2412.17646».gmmApproxJointML_exists_unique`,
  `Papers.«arxiv-2412.17646».gmmApproxJointML_no_sol`,
  `Papers.«arxiv-2412.17646».gmmApproxVar_le_mul`,
  `Papers.«arxiv-2412.17646».gmmApproxVar_bounds`: explicit intersection characterization and
  variance sandwich bounds for `a > 2`.
- `Papers.«arxiv-2412.17646».approxJointMLKappa`,
  `Papers.«arxiv-2412.17646».approxJointMLA`,
  `Papers.«arxiv-2412.17646».approxJointMLVar`,
  `Papers.«arxiv-2412.17646».approxJointMLMean`,
  `Papers.«arxiv-2412.17646».approxJointMLEst`,
  `Papers.«arxiv-2412.17646».approxJointMLVar_le_mul_gmmAbsVariance`,
  `Papers.«arxiv-2412.17646».approxJointMLVar_lt_gmmAbsVariance_counterexample`: adaptive
  estimator, variance upper bound, sign invariance, measurability, and fixed-parameter lower-bound
  counterexample.

## Source correspondence

- `arXiv:2412.17646v1` (`content_arxiv.tex`):
  - `\label{sec:approxjointml}`, `\eqref{eq:curveapprox1}`, `\eqref{eq:circleapprox2}`:
    `gmmApproxCurveMu`, `gmmApproxCurveSigmaSq`, `gmmApproxVar`, `gmmApproxMean`,
    `gmmApproxMean_sq_add_gmmApproxVar`.
  - `\label{lem:jointmlapprox}`, `\eqref{eq:gmmvarbnd}`: `gmmApproxJointML_exists_unique`,
    `gmmApproxJointML_no_sol`, `gmmApproxVar_le_mul`, `gmmApproxVar_bounds`.
  - `\label{alg:approx}`: `approxJointMLKappa`, `approxJointMLA`, `approxJointMLVar`,
    `approxJointMLMean`, `approxJointMLEst`, `approxJointMLVar_le_mul_gmmAbsVariance`,
    `approxJointMLVar_lt_gmmAbsVariance_counterexample`.

## Formalization notes

- In `\label{alg:approx}`, setting fixed `a = 50` when
  `gmmSecondMoment x ≤ (1 + κ) * gmmAbsMean x ^ 2` preserves the upper bound
  `approxJointMLVar n x ≤ (1 + κ) * gmmAbsVariance x` (`approxJointMLVar_le_mul_gmmAbsVariance`),
  whereas the lower bound `gmmAbsVariance x ≤ approxJointMLVar n x` from `\eqref{eq:gmmvarbnd}`
  requires `2 * gmmSecondMoment x / gmmAbsVariance x ≤ a` as in `\label{lem:jointmlapprox}` and
  fails when `gmmAbsVariance x < (2 / 50) * gmmSecondMoment x`, witnessed by
  `approxJointMLVar_lt_gmmAbsVariance_counterexample`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2412_17646

section ApproximateJointML

/-- Approximate mean curve `widehat{μ}_{a, α}(x)` for parameter `a > 2` and `α > 0`. -/
def gmmApproxCurveMu {n : ℕ} (x : Fin n → ℝ) (a α : ℝ) : ℝ :=
  a * gmmAbsMean x ^ 2 /
    (Real.sqrt (a ^ 2 * gmmAbsMean x ^ 2 +
      (a * gmmAbsMean x ^ 2 / gmmSecondMoment x + 1) ^ 2 * α ^ 2) - α)

/-- Unapplied definitional equality for `gmmApproxCurveMu`. -/
theorem gmmApproxCurveMu_def {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    gmmApproxCurveMu x a = fun α ↦ a * gmmAbsMean x ^ 2 /
      (Real.sqrt (a ^ 2 * gmmAbsMean x ^ 2 +
        (a * gmmAbsMean x ^ 2 / gmmSecondMoment x + 1) ^ 2 * α ^ 2) - α) :=
  (rfl)

/-- Pointwise evaluation of `gmmApproxCurveMu`. -/
@[simp]
theorem gmmApproxCurveMu_apply {n : ℕ} (x : Fin n → ℝ) (a α : ℝ) :
    gmmApproxCurveMu x a α = a * gmmAbsMean x ^ 2 /
      (Real.sqrt (a ^ 2 * gmmAbsMean x ^ 2 +
        (a * gmmAbsMean x ^ 2 / gmmSecondMoment x + 1) ^ 2 * α ^ 2) - α) :=
  (rfl)

/-- Approximate variance curve `widehat{σ}_{a, α} ^ 2(x) = α * widehat{μ}_{a, α}(x)`. -/
def gmmApproxCurveSigmaSq {n : ℕ} (x : Fin n → ℝ) (a α : ℝ) : ℝ :=
  α * gmmApproxCurveMu x a α

/-- Unapplied definitional equality for `gmmApproxCurveSigmaSq`. -/
theorem gmmApproxCurveSigmaSq_def {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    gmmApproxCurveSigmaSq x a = fun α ↦ α * gmmApproxCurveMu x a α :=
  (rfl)

/-- Pointwise evaluation of `gmmApproxCurveSigmaSq`. -/
@[simp]
theorem gmmApproxCurveSigmaSq_apply {n : ℕ} (x : Fin n → ℝ) (a α : ℝ) :
    gmmApproxCurveSigmaSq x a α = α * gmmApproxCurveMu x a α :=
  (rfl)

/-- Closed-form variance estimate `widehat{σ}_{a, ML} ^ 2(x)` of the approximate joint ML
estimator. -/
def gmmApproxVar {n : ℕ} (x : Fin n → ℝ) (a : ℝ) : ℝ :=
  if gmmSecondMoment x ≤ (2 * a / (a - 2)) * gmmAbsMean x ^ 2 then
    a * gmmSecondMoment x * gmmAbsVariance x / (a * gmmAbsMean x ^ 2 + 2 * gmmSecondMoment x)
  else
    gmmSecondMoment x

/-- Unapplied definitional equality for `gmmApproxVar`. -/
theorem gmmApproxVar_def {n : ℕ} (a : ℝ) :
    (gmmApproxVar (n := n) · a) = fun x ↦
      if gmmSecondMoment x ≤ (2 * a / (a - 2)) * gmmAbsMean x ^ 2 then
        a * gmmSecondMoment x * gmmAbsVariance x / (a * gmmAbsMean x ^ 2 + 2 * gmmSecondMoment x)
      else
        gmmSecondMoment x :=
  (rfl)

/-- Pointwise evaluation of `gmmApproxVar`. -/
@[simp]
theorem gmmApproxVar_apply {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    gmmApproxVar x a =
      if gmmSecondMoment x ≤ (2 * a / (a - 2)) * gmmAbsMean x ^ 2 then
        a * gmmSecondMoment x * gmmAbsVariance x / (a * gmmAbsMean x ^ 2 + 2 * gmmSecondMoment x)
      else
        gmmSecondMoment x :=
  (rfl)

/-- Closed-form mean estimate `widehat{μ}_{a, ML}(x)` of the approximate joint ML estimator. -/
def gmmApproxMean {n : ℕ} (x : Fin n → ℝ) (a : ℝ) : ℝ :=
  Real.sqrt (gmmSecondMoment x - gmmApproxVar x a)

/-- Unapplied definitional equality for `gmmApproxMean`. -/
theorem gmmApproxMean_def {n : ℕ} (a : ℝ) :
    (gmmApproxMean (n := n) · a) = fun x ↦ Real.sqrt (gmmSecondMoment x - gmmApproxVar x a) :=
  (rfl)

/-- Pointwise evaluation of `gmmApproxMean`. -/
@[simp]
theorem gmmApproxMean_apply {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    gmmApproxMean x a = Real.sqrt (gmmSecondMoment x - gmmApproxVar x a) :=
  (rfl)

/-- `gmmApproxCurveMu` is invariant under coordinatewise absolute values. -/
theorem gmmApproxCurveMu_abs {n : ℕ} (x : Fin n → ℝ) (a α : ℝ) :
    gmmApproxCurveMu (fun i ↦ |x i|) a α = gmmApproxCurveMu x a α := by
  simp only [gmmApproxCurveMu_apply, gmmAbsMean_abs, gmmSecondMoment_abs]

/-- `gmmApproxCurveSigmaSq` is invariant under coordinatewise absolute values. -/
theorem gmmApproxCurveSigmaSq_abs {n : ℕ} (x : Fin n → ℝ) (a α : ℝ) :
    gmmApproxCurveSigmaSq (fun i ↦ |x i|) a α = gmmApproxCurveSigmaSq x a α := by
  rw [gmmApproxCurveSigmaSq_apply, gmmApproxCurveMu_abs, ← gmmApproxCurveSigmaSq_apply]

/-- `gmmApproxVar` is invariant under coordinatewise absolute values. -/
theorem gmmApproxVar_abs {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    gmmApproxVar (fun i ↦ |x i|) a = gmmApproxVar x a := by
  simp only [gmmApproxVar_apply, gmmSecondMoment_abs, gmmAbsMean_abs, gmmAbsVariance_abs]

/-- `gmmApproxMean` is invariant under coordinatewise absolute values. -/
theorem gmmApproxMean_abs {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    gmmApproxMean (fun i ↦ |x i|) a = gmmApproxMean x a := by
  rw [gmmApproxMean_apply, gmmSecondMoment_abs, gmmApproxVar_abs, ← gmmApproxMean_apply]

/-- Nonnegativity of `gmmApproxVar x a` for `2 < a`. -/
theorem gmmApproxVar_nonneg {n : ℕ} (x : Fin n → ℝ) {a : ℝ} (ha : 2 < a) :
    0 ≤ gmmApproxVar x a := by
  rw [gmmApproxVar_apply]
  split_ifs with h
  · refine div_nonneg ?_ ?_
    · exact mul_nonneg (mul_nonneg (by linarith) (gmmSecondMoment_nonneg x))
        (gmmAbsVariance_nonneg x)
    · have := gmmAbsMean_nonneg x
      have := gmmSecondMoment_nonneg x
      positivity
  · exact gmmSecondMoment_nonneg x

/-- `gmmApproxVar x a ≤ gmmSecondMoment x` for all `2 < a`. -/
theorem gmmApproxVar_le_gmmSecondMoment {n : ℕ} (x : Fin n → ℝ) {a : ℝ} (ha : 2 < a) :
    gmmApproxVar x a ≤ gmmSecondMoment x := by
  rw [gmmApproxVar_apply]
  split_ifs with h
  · set μ₀ := gmmAbsMean x
    set s₂ := gmmSecondMoment x
    have hs₂ : 0 ≤ s₂ := gmmSecondMoment_nonneg x
    have hμ₀ : 0 ≤ μ₀ := gmmAbsMean_nonneg x
    have hden : 0 ≤ a * μ₀ ^ 2 + 2 * s₂ := by positivity
    rcases eq_or_lt_of_le hden with hden0 | hden_pos
    · have hs₂0 : s₂ = 0 := by nlinarith [sq_nonneg μ₀]
      change a * s₂ * gmmAbsVariance x / (a * μ₀ ^ 2 + 2 * s₂) ≤ s₂
      rw [hs₂0]
      simp
    · rw [div_le_iff₀ hden_pos]
      have ha2 : 0 < a - 2 := by linarith
      have hmul : (a - 2) * s₂ ≤ 2 * a * μ₀ ^ 2 := by
        have h' := mul_le_mul_of_nonneg_right h ha2.le
        field_simp at h' ⊢
        linarith
      rw [gmmAbsVariance_apply]
      nlinarith
  · exact le_rfl

/-- `gmmApproxMean x a` is nonnegative. -/
theorem gmmApproxMean_nonneg {n : ℕ} (x : Fin n → ℝ) (a : ℝ) : 0 ≤ gmmApproxMean x a :=
  Real.sqrt_nonneg _

/-- Circle identity `gmmApproxMean x a ^ 2 + gmmApproxVar x a = gmmSecondMoment x` for `2 < a`. -/
theorem gmmApproxMean_sq_add_gmmApproxVar {n : ℕ} (x : Fin n → ℝ) {a : ℝ} (ha : 2 < a) :
    gmmApproxMean x a ^ 2 + gmmApproxVar x a = gmmSecondMoment x := by
  rw [gmmApproxMean_apply, Real.sq_sqrt (sub_nonneg.mpr (gmmApproxVar_le_gmmSecondMoment x ha))]
  ring

private theorem gmmApprox_poly_rel {a μ₀ s₂ α v : ℝ} (ha : a ≠ 0) (hμ₀ : μ₀ ≠ 0) (hs₂ : s₂ ≠ 0) :
    (s₂ ^ 2 / (a * μ₀ ^ 2)) *
        (v ^ 2 * (a ^ 2 * μ₀ ^ 2 + (a * μ₀ ^ 2 / s₂ + 1) ^ 2 * α ^ 2) -
          α ^ 2 * (a * μ₀ ^ 2 + v) ^ 2) =
      a * s₂ ^ 2 * v ^ 2 -
        α ^ 2 * (s₂ - v) * (a * μ₀ ^ 2 * s₂ + v * (a * μ₀ ^ 2 + 2 * s₂)) := by
  field_simp
  ring

private theorem gmmApprox_rad_gt {n : ℕ} (x : Fin n → ℝ) {a α : ℝ}
    (ha : 0 < a) (hμ₀ : 0 < gmmAbsMean x) (hs₂ : 0 < gmmSecondMoment x) (hα : 0 < α) :
    α < Real.sqrt (a ^ 2 * gmmAbsMean x ^ 2 +
      (a * gmmAbsMean x ^ 2 / gmmSecondMoment x + 1) ^ 2 * α ^ 2) := by
  refine Real.lt_sqrt_of_sq_lt ?_
  have hgt1 : 1 < a * gmmAbsMean x ^ 2 / gmmSecondMoment x + 1 := by
    have : 0 < a * gmmAbsMean x ^ 2 / gmmSecondMoment x := by positivity
    linarith
  have hsq1 : 1 < (a * gmmAbsMean x ^ 2 / gmmSecondMoment x + 1) ^ 2 := by nlinarith
  have hmul : α ^ 2 < (a * gmmAbsMean x ^ 2 / gmmSecondMoment x + 1) ^ 2 * α ^ 2 :=
    lt_mul_of_one_lt_left (pow_pos hα 2) hsq1
  linarith [sq_nonneg (a * gmmAbsMean x)]

private theorem gmmSecondMoment_pos_of_gmmAbsVariance_pos {n : ℕ} {x : Fin n → ℝ}
    (hvar : 0 < gmmAbsVariance x) : 0 < gmmSecondMoment x := by
  have hsub := gmmAbsVariance_apply x
  nlinarith [sq_nonneg (gmmAbsMean x)]

private theorem gmmApprox_v0_lt_secondMoment {n : ℕ} (x : Fin n → ℝ) {a : ℝ} (ha : 2 < a)
    (hvar : 0 < gmmAbsVariance x)
    (hlt : gmmSecondMoment x < (2 * a / (a - 2)) * gmmAbsMean x ^ 2) :
    a * gmmSecondMoment x * gmmAbsVariance x /
      (a * gmmAbsMean x ^ 2 + 2 * gmmSecondMoment x) < gmmSecondMoment x := by
  have hs₂ : 0 < gmmSecondMoment x := gmmSecondMoment_pos_of_gmmAbsVariance_pos hvar
  have ha0 : 0 < a := by linarith
  have ha2 : 0 < a - 2 := by linarith
  have hden : 0 < a * gmmAbsMean x ^ 2 + 2 * gmmSecondMoment x := by positivity
  have h1 : (a - 2) * gmmSecondMoment x < 2 * a * gmmAbsMean x ^ 2 := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ ha2] at hlt
    linarith
  rw [div_lt_iff₀ hden, gmmAbsVariance_apply]
  nlinarith

private theorem gmmApproxCurve_at_alpha {n : ℕ} (x : Fin n → ℝ) {a α : ℝ}
    (ha : 2 < a) (hμ₀ : 0 < gmmAbsMean x) (hvar : 0 < gmmAbsVariance x)
    (hlt : gmmSecondMoment x < (2 * a / (a - 2)) * gmmAbsMean x ^ 2)
    (hα_eq : α = (a * gmmSecondMoment x * gmmAbsVariance x /
      (a * gmmAbsMean x ^ 2 + 2 * gmmSecondMoment x)) /
        Real.sqrt (gmmSecondMoment x - a * gmmSecondMoment x * gmmAbsVariance x /
          (a * gmmAbsMean x ^ 2 + 2 * gmmSecondMoment x))) :
    let v₀ := a * gmmSecondMoment x * gmmAbsVariance x /
      (a * gmmAbsMean x ^ 2 + 2 * gmmSecondMoment x)
    gmmApproxCurveMu x a α = Real.sqrt (gmmSecondMoment x - v₀) ∧
      gmmApproxCurveSigmaSq x a α = v₀ := by
  set μ₀ := gmmAbsMean x
  set s₂ := gmmSecondMoment x
  set σs2 := gmmAbsVariance x
  have hs₂ : 0 < s₂ := gmmSecondMoment_pos_of_gmmAbsVariance_pos hvar
  have ha0 : 0 < a := by linarith
  have hden_v₀ : 0 < a * μ₀ ^ 2 + 2 * s₂ := by positivity
  set v₀ := a * s₂ * σs2 / (a * μ₀ ^ 2 + 2 * s₂)
  have hv₀_pos : 0 < v₀ := by positivity
  have hv₀_lt : v₀ < s₂ := gmmApprox_v0_lt_secondMoment x ha hvar hlt
  have hsub_pos : 0 < s₂ - v₀ := sub_pos.mpr hv₀_lt
  have hα : 0 < α := by rw [hα_eq]; positivity
  set R := Real.sqrt (a ^ 2 * μ₀ ^ 2 + (a * μ₀ ^ 2 / s₂ + 1) ^ 2 * α ^ 2)
  have hR_rad : 0 ≤ a ^ 2 * μ₀ ^ 2 + (a * μ₀ ^ 2 / s₂ + 1) ^ 2 * α ^ 2 := by positivity
  have hR_sq : R ^ 2 = a ^ 2 * μ₀ ^ 2 + (a * μ₀ ^ 2 / s₂ + 1) ^ 2 * α ^ 2 :=
    Real.sq_sqrt hR_rad
  have hR_gt : α < R := gmmApprox_rad_gt x ha0 hμ₀ hs₂ hα
  have hR_sub_pos : 0 < R - α := sub_pos.mpr hR_gt
  have hα_sq : α ^ 2 * (s₂ - v₀) = v₀ ^ 2 := by
    rw [hα_eq, div_pow, Real.sq_sqrt hsub_pos.le, div_mul_cancel₀ _ hsub_pos.ne']
  have hv₀R_sq : v₀ ^ 2 * R ^ 2 = α ^ 2 * (a * μ₀ ^ 2 + v₀) ^ 2 := by
    have hv₀_mul : v₀ * (a * μ₀ ^ 2 + 2 * s₂) = a * s₂ * (s₂ - μ₀ ^ 2) := by
      dsimp [v₀]
      have hσs : σs2 = s₂ - μ₀ ^ 2 := gmmAbsVariance_apply x
      rw [hσs, div_mul_cancel₀ _ hden_v₀.ne']
    have hrel := gmmApprox_poly_rel ha0.ne' hμ₀.ne' hs₂.ne' (α := α) (v := v₀)
    have hzero : a * s₂ ^ 2 * v₀ ^ 2 -
        α ^ 2 * (s₂ - v₀) * (a * μ₀ ^ 2 * s₂ + v₀ * (a * μ₀ ^ 2 + 2 * s₂)) = 0 := by
      rw [hα_sq, hv₀_mul]; ring
    rw [hzero] at hrel
    rcases mul_eq_zero.mp hrel with hc | hc
    · have hpos : 0 < s₂ ^ 2 / (a * μ₀ ^ 2) := by positivity
      linarith
    · rw [hR_sq]; linarith
  have hv₀R : v₀ * R = α * (a * μ₀ ^ 2 + v₀) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (by nlinarith)
  have hm_eq : gmmApproxCurveMu x a α = Real.sqrt (s₂ - v₀) := by
    have h1 : gmmApproxCurveMu x a α = a * μ₀ ^ 2 / (R - α) := rfl
    have h2 : α * (a * μ₀ ^ 2) = v₀ * (R - α) := by linarith
    have h3 : gmmApproxCurveMu x a α = v₀ / α := by
      rw [h1, div_eq_div_iff hR_sub_pos.ne' hα.ne']; linarith
    rw [h3, hα_eq, div_div_eq_mul_div, mul_div_cancel_left₀ _ hv₀_pos.ne']
  refine ⟨hm_eq, ?_⟩
  rw [gmmApproxCurveSigmaSq_apply, hm_eq, hα_eq, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hsub_pos).ne']

private theorem gmmApproxCurve_intersection_iff {n : ℕ} (x : Fin n → ℝ) {a α : ℝ}
    (ha : 2 < a) (hμ₀ : 0 < gmmAbsMean x) (hvar : 0 < gmmAbsVariance x) (hα : 0 < α) :
    gmmApproxCurveMu x a α ^ 2 + gmmApproxCurveSigmaSq x a α = gmmSecondMoment x ↔
      gmmSecondMoment x < (2 * a / (a - 2)) * gmmAbsMean x ^ 2 ∧
        let v₀ := a * gmmSecondMoment x * gmmAbsVariance x /
          (a * gmmAbsMean x ^ 2 + 2 * gmmSecondMoment x)
        α = v₀ / Real.sqrt (gmmSecondMoment x - v₀) := by
  set μ₀ := gmmAbsMean x
  set s₂ := gmmSecondMoment x
  set σs2 := gmmAbsVariance x
  have hs₂ : 0 < s₂ := gmmSecondMoment_pos_of_gmmAbsVariance_pos hvar
  have ha0 : 0 < a := by linarith
  have hden_v₀ : 0 < a * μ₀ ^ 2 + 2 * s₂ := by positivity
  set v₀ := a * s₂ * σs2 / (a * μ₀ ^ 2 + 2 * s₂)
  constructor
  · intro hmv
    set R := Real.sqrt (a ^ 2 * μ₀ ^ 2 + (a * μ₀ ^ 2 / s₂ + 1) ^ 2 * α ^ 2)
    have hR_rad : 0 ≤ a ^ 2 * μ₀ ^ 2 + (a * μ₀ ^ 2 / s₂ + 1) ^ 2 * α ^ 2 := by positivity
    have hR_sq : R ^ 2 = a ^ 2 * μ₀ ^ 2 + (a * μ₀ ^ 2 / s₂ + 1) ^ 2 * α ^ 2 :=
      Real.sq_sqrt hR_rad
    have hR_gt : α < R := gmmApprox_rad_gt x ha0 hμ₀ hs₂ hα
    have hR_sub_pos : 0 < R - α := sub_pos.mpr hR_gt
    set m := gmmApproxCurveMu x a α
    set v := gmmApproxCurveSigmaSq x a α
    have hm_eq : m = a * μ₀ ^ 2 / (R - α) := rfl
    have hv_eq : v = α * m := rfl
    have hm_pos : 0 < m := by rw [hm_eq]; positivity
    have hv_pos : 0 < v := by rw [hv_eq]; positivity
    have hvR : v * R = α * (a * μ₀ ^ 2 + v) := by rw [hv_eq, hm_eq]; field_simp; ring
    have hvR_sq : v ^ 2 * R ^ 2 = α ^ 2 * (a * μ₀ ^ 2 + v) ^ 2 := by
      calc
        v ^ 2 * R ^ 2 = (v * R) ^ 2 := by ring
        _ = (α * (a * μ₀ ^ 2 + v)) ^ 2 := by rw [hvR]
        _ = α ^ 2 * (a * μ₀ ^ 2 + v) ^ 2 := by ring
    have hrel := gmmApprox_poly_rel ha0.ne' hμ₀.ne' hs₂.ne' (α := α) (v := v)
    have hdiff : v ^ 2 * (a ^ 2 * μ₀ ^ 2 + (a * μ₀ ^ 2 / s₂ + 1) ^ 2 * α ^ 2) -
        α ^ 2 * (a * μ₀ ^ 2 + v) ^ 2 = 0 := by rw [← hR_sq, hvR_sq, sub_self]
    rw [hdiff, mul_zero] at hrel
    have hcircle : α ^ 2 * (s₂ - v) = v ^ 2 := by
      have h1 : (m ^ 2 + v) * α ^ 2 = s₂ * α ^ 2 := by rw [hmv]
      rw [add_mul, show m ^ 2 * α ^ 2 = v ^ 2 by rw [hv_eq]; ring] at h1
      linarith
    have hpoly : a * s₂ ^ 2 * v ^ 2 =
        v ^ 2 * (a * μ₀ ^ 2 * s₂ + v * (a * μ₀ ^ 2 + 2 * s₂)) := by
      rw [hcircle] at hrel
      linarith
    have hv_mul : a * s₂ ^ 2 = a * μ₀ ^ 2 * s₂ + v * (a * μ₀ ^ 2 + 2 * s₂) := by
      have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv_pos.ne'
      exact mul_left_cancel₀ hv2 (by linarith [hpoly])
    have hv_eq_v₀ : v = v₀ := by
      dsimp [v₀]
      have hσs : σs2 = s₂ - μ₀ ^ 2 := gmmAbsVariance_apply x
      rw [hσs]
      symm
      rw [div_eq_iff hden_v₀.ne']
      linarith
    have hv₀_lt : v₀ < s₂ := by
      rw [← hv_eq_v₀]
      have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm_pos
      linarith
    have hs₂_lt : s₂ < (2 * a / (a - 2)) * μ₀ ^ 2 := by
      have ha2 : 0 < a - 2 := by linarith
      have hv₀_mul : a * s₂ * (s₂ - μ₀ ^ 2) < s₂ * (a * μ₀ ^ 2 + 2 * s₂) := by
        have hlt := (div_lt_iff₀ hden_v₀).mp hv₀_lt
        have hσs : σs2 = s₂ - μ₀ ^ 2 := gmmAbsVariance_apply x
        rwa [hσs] at hlt
      rw [div_mul_eq_mul_div, lt_div_iff₀ ha2]; nlinarith
    refine ⟨hs₂_lt, ?_⟩
    dsimp only
    have hsub_pos : 0 < s₂ - v₀ := sub_pos.mpr hv₀_lt
    have hα_sq : α ^ 2 = (v₀ / Real.sqrt (s₂ - v₀)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hsub_pos.le, eq_div_iff hsub_pos.ne']
      rw [hv_eq_v₀] at hcircle; linarith
    exact (sq_eq_sq₀ hα.le (by positivity)).mp hα_sq
  · rintro ⟨hlt, hα_eq⟩
    obtain ⟨hm_eq, hv_eq⟩ := gmmApproxCurve_at_alpha x ha hμ₀ hvar hlt hα_eq
    have hv₀_lt : v₀ < s₂ := gmmApprox_v0_lt_secondMoment x ha hvar hlt
    rw [hm_eq, hv_eq, Real.sq_sqrt (sub_pos.mpr hv₀_lt).le]
    ring

/-- Unique finite intersection and closed-form characterization for `gmmSecondMoment x < ...`. -/
theorem gmmApproxJointML_exists_unique {n : ℕ} (x : Fin n → ℝ) {a : ℝ}
    (ha : 2 < a) (hμ₀ : 0 < gmmAbsMean x) (hvar : 0 < gmmAbsVariance x)
    (hlt : gmmSecondMoment x < (2 * a / (a - 2)) * gmmAbsMean x ^ 2) :
    (∃! α : ℝ, 0 < α ∧
      gmmApproxCurveMu x a α ^ 2 + gmmApproxCurveSigmaSq x a α = gmmSecondMoment x) ∧
      ∀ α : ℝ, 0 < α →
        gmmApproxCurveMu x a α ^ 2 + gmmApproxCurveSigmaSq x a α = gmmSecondMoment x →
          gmmApproxMean x a = gmmApproxCurveMu x a α ∧
            gmmApproxVar x a = gmmApproxCurveSigmaSq x a α := by
  set v₀ := a * gmmSecondMoment x * gmmAbsVariance x /
    (a * gmmAbsMean x ^ 2 + 2 * gmmSecondMoment x)
  have hs₂ : 0 < gmmSecondMoment x := gmmSecondMoment_pos_of_gmmAbsVariance_pos hvar
  have hden : 0 < a * gmmAbsMean x ^ 2 + 2 * gmmSecondMoment x := by positivity
  have hv₀_lt : v₀ < gmmSecondMoment x := gmmApprox_v0_lt_secondMoment x ha hvar hlt
  have hsub_pos : 0 < gmmSecondMoment x - v₀ := sub_pos.mpr hv₀_lt
  set αs := v₀ / Real.sqrt (gmmSecondMoment x - v₀)
  have hαs_pos : 0 < αs := by positivity
  have hiff := fun α hα ↦ gmmApproxCurve_intersection_iff x ha hμ₀ hvar hα (α := α)
  have hvar_eq : gmmApproxVar x a = v₀ := by
    rw [gmmApproxVar_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
  have hmean_eq : gmmApproxMean x a = Real.sqrt (gmmSecondMoment x - v₀) := by
    rw [gmmApproxMean_apply, hvar_eq]
  refine ⟨⟨αs, ⟨hαs_pos, (hiff αs hαs_pos).mpr ⟨hlt, rfl⟩⟩, ?_⟩, ?_⟩
  · rintro α ⟨hα, hsol⟩
    exact ((hiff α hα).mp hsol).2
  · intro α hα hsol
    have hα_eq : α = αs := ((hiff α hα).mp hsol).2
    obtain ⟨hm_eq, hv_eq⟩ := gmmApproxCurve_at_alpha x ha hμ₀ hvar hlt hα_eq
    exact ⟨hmean_eq.trans hm_eq.symm, hvar_eq.trans hv_eq.symm⟩

/-- Non-existence of finite positive intersections when `gmmSecondMoment x ≥ ...`. -/
theorem gmmApproxJointML_no_sol {n : ℕ} (x : Fin n → ℝ) {a : ℝ}
    (ha : 2 < a) (hμ₀ : 0 < gmmAbsMean x) (hvar : 0 < gmmAbsVariance x)
    (hge : (2 * a / (a - 2)) * gmmAbsMean x ^ 2 ≤ gmmSecondMoment x) :
    (¬ ∃ α : ℝ, 0 < α ∧
      gmmApproxCurveMu x a α ^ 2 + gmmApproxCurveSigmaSq x a α = gmmSecondMoment x) ∧
      gmmApproxVar x a = gmmSecondMoment x ∧ gmmApproxMean x a = 0 := by
  have hvar_eq : gmmApproxVar x a = gmmSecondMoment x := by
    rw [gmmApproxVar_apply]
    split_ifs with hle
    · have heq : gmmSecondMoment x = (2 * a / (a - 2)) * gmmAbsMean x ^ 2 := le_antisymm hle hge
      have ha2 : a - 2 ≠ 0 := by linarith
      have hden : a * gmmAbsMean x ^ 2 + 2 * gmmSecondMoment x ≠ 0 := by
        have := gmmSecondMoment_nonneg x; positivity
      rw [gmmAbsVariance_apply, heq]; field_simp; ring
    · rfl
  refine ⟨?_, hvar_eq, ?_⟩
  · rintro ⟨α, hα, hsol⟩
    have hlt := ((gmmApproxCurve_intersection_iff x ha hμ₀ hvar hα).mp hsol).1
    linarith
  · rw [gmmApproxMean_apply, hvar_eq, sub_self, Real.sqrt_zero]

/-- Variance upper bound for `gmmApproxVar x a` under the approximate joint ML parameter
conditions. -/
theorem gmmApproxVar_le_mul {n : ℕ} (x : Fin n → ℝ) {a κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hvar : 0 < gmmAbsVariance x) (ha : 2 < a)
    (hupper : gmmSecondMoment x ≤ (1 + κ) * gmmAbsMean x ^ 2 ∨
      a ≤ 2 * (1 + κ) * gmmSecondMoment x /
        (gmmSecondMoment x - (1 + κ) * gmmAbsMean x ^ 2)) :
    gmmApproxVar x a ≤ (1 + κ) * gmmAbsVariance x := by
  set μ₀ := gmmAbsMean x
  set s₂ := gmmSecondMoment x
  set σs2 := gmmAbsVariance x
  have hs₂ : 0 < s₂ := gmmSecondMoment_pos_of_gmmAbsVariance_pos hvar
  have hμ₀ : 0 ≤ μ₀ := gmmAbsMean_nonneg x
  have ha0 : 0 < a := by linarith
  have ha2 : 0 < a - 2 := by linarith
  have hden : 0 < a * μ₀ ^ 2 + 2 * s₂ := by positivity
  rw [gmmApproxVar_apply]
  split_ifs with hle
  · rw [div_le_iff₀ hden]
    rcases hupper with hle_m | hle_a
    · have h1 : a * s₂ ≤ (1 + κ) * (a * μ₀ ^ 2) := by nlinarith
      have h2 : 0 ≤ (1 + κ) * (2 * s₂) := by positivity
      nlinarith
    · have hsub_gt : (1 + κ) * μ₀ ^ 2 < s₂ := by
        by_contra hcon; push Not at hcon
        have hnonpos : 2 * (1 + κ) * s₂ / (s₂ - (1 + κ) * μ₀ ^ 2) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        linarith
      have hmul : a * (s₂ - (1 + κ) * μ₀ ^ 2) ≤ 2 * (1 + κ) * s₂ := by
        rwa [le_div_iff₀ (sub_pos.mpr hsub_gt)] at hle_a
      nlinarith
  · push Not at hle
    have hmul_gt : 2 * a * μ₀ ^ 2 < (a - 2) * s₂ := by
      have h1 := mul_lt_mul_of_pos_right hle ha2; field_simp at h1; linarith
    have hsub_gt : (1 + κ) * μ₀ ^ 2 < s₂ := by
      have h2 : (1 + κ) * (a - 2) ≤ 2 * (a - 2) :=
        mul_le_mul_of_nonneg_right (by linarith) ha2.le
      nlinarith [sq_nonneg μ₀]
    have hle_a : a ≤ 2 * (1 + κ) * s₂ / (s₂ - (1 + κ) * μ₀ ^ 2) := by
      rcases hupper with hle_m | hle_a
      · linarith
      · exact hle_a
    have hmul_a : a * (s₂ - (1 + κ) * μ₀ ^ 2) ≤ 2 * (1 + κ) * s₂ := by
      rwa [le_div_iff₀ (sub_pos.mpr hsub_gt)] at hle_a
    have hkey1 : 2 * (a - 2 * (1 + κ)) * s₂ ≤ (1 + κ) * (a - 2) * s₂ := by
      have h2 := mul_le_mul_of_nonneg_left hmul_gt.le (by linarith : 0 ≤ 1 + κ)
      nlinarith
    have hkey2 : a * (1 - κ) ≤ 2 * (1 + κ) := by
      have := le_of_mul_le_mul_right hkey1 hs₂; linarith
    have hstep1 : 2 * a * (1 + κ) * μ₀ ^ 2 ≤ (1 + κ) * (a - 2) * s₂ := by
      have := mul_le_mul_of_nonneg_left hmul_gt.le (by linarith : 0 ≤ 1 + κ); linarith
    have hstep2 : (1 + κ) * (a - 2) * s₂ ≤ 2 * a * κ * s₂ :=
      mul_le_mul_of_nonneg_right (by linarith) hs₂.le
    have hstep3 : (1 + κ) * μ₀ ^ 2 ≤ κ * s₂ := by nlinarith
    have hσs : σs2 = s₂ - μ₀ ^ 2 := gmmAbsVariance_apply x
    rw [hσs]; linarith

/-- Sandwich bounds `gmmAbsVariance x ≤ gmmApproxVar x a ≤ (1 + κ) * gmmAbsVariance x`. -/
theorem gmmApproxVar_bounds {n : ℕ} (x : Fin n → ℝ) {a κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hvar : 0 < gmmAbsVariance x) (ha : 2 < a)
    (hlower : 2 * gmmSecondMoment x / gmmAbsVariance x ≤ a)
    (hupper : gmmSecondMoment x ≤ (1 + κ) * gmmAbsMean x ^ 2 ∨
      a ≤ 2 * (1 + κ) * gmmSecondMoment x /
        (gmmSecondMoment x - (1 + κ) * gmmAbsMean x ^ 2)) :
    gmmAbsVariance x ≤ gmmApproxVar x a ∧ gmmApproxVar x a ≤ (1 + κ) * gmmAbsVariance x := by
  refine ⟨?_, gmmApproxVar_le_mul x hκ₀ hκ₁ hvar ha hupper⟩
  set μ₀ := gmmAbsMean x
  set s₂ := gmmSecondMoment x
  set σs2 := gmmAbsVariance x
  have hs₂ : 0 < s₂ := gmmSecondMoment_pos_of_gmmAbsVariance_pos hvar
  have hμ₀ : 0 ≤ μ₀ := gmmAbsMean_nonneg x
  have hden : 0 < a * μ₀ ^ 2 + 2 * s₂ := by positivity
  rw [gmmApproxVar_apply]
  split_ifs with hle
  · rw [le_div_iff₀ hden]
    have hmul : 2 * s₂ ≤ a * σs2 := by rwa [div_le_iff₀ hvar] at hlower
    have hσs : σs2 = s₂ - μ₀ ^ 2 := gmmAbsVariance_apply x
    nlinarith
  · exact gmmAbsVariance_le_gmmSecondMoment x

end ApproximateJointML

section Algorithm1

/-- Tolerance parameter `κ(n) = exp(1 / (2 n (4 n - 1))) - 1` for adaptive approximate joint ML
estimation. -/
def approxJointMLKappa (n : ℕ) : ℝ :=
  Real.exp (1 / (2 * (n : ℝ) * (4 * (n : ℝ) - 1))) - 1

/-- Unapplied definitional equality for `approxJointMLKappa`. -/
theorem approxJointMLKappa_def :
    approxJointMLKappa = fun n : ℕ ↦ Real.exp (1 / (2 * (n : ℝ) * (4 * (n : ℝ) - 1))) - 1 :=
  (rfl)

/-- Pointwise evaluation of `approxJointMLKappa`. -/
@[simp]
theorem approxJointMLKappa_apply (n : ℕ) :
    approxJointMLKappa n = Real.exp (1 / (2 * (n : ℝ) * (4 * (n : ℝ) - 1))) - 1 :=
  (rfl)

/-- Adaptive approximation parameter `a(n, x)` for approximate joint ML estimation. -/
def approxJointMLA (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  if gmmSecondMoment x ≤ (1 + approxJointMLKappa n) * gmmAbsMean x ^ 2 then 50
  else 2 * (1 + approxJointMLKappa n) * gmmSecondMoment x /
    (gmmSecondMoment x - (1 + approxJointMLKappa n) * gmmAbsMean x ^ 2)

/-- Unapplied definitional equality for `approxJointMLA`. -/
theorem approxJointMLA_def (n : ℕ) :
    approxJointMLA n = fun x ↦
      if gmmSecondMoment x ≤ (1 + approxJointMLKappa n) * gmmAbsMean x ^ 2 then 50
      else 2 * (1 + approxJointMLKappa n) * gmmSecondMoment x /
        (gmmSecondMoment x - (1 + approxJointMLKappa n) * gmmAbsMean x ^ 2) :=
  (rfl)

/-- Pointwise evaluation of `approxJointMLA`. -/
@[simp]
theorem approxJointMLA_apply (n : ℕ) (x : Fin n → ℝ) :
    approxJointMLA n x =
      if gmmSecondMoment x ≤ (1 + approxJointMLKappa n) * gmmAbsMean x ^ 2 then 50
      else 2 * (1 + approxJointMLKappa n) * gmmSecondMoment x /
        (gmmSecondMoment x - (1 + approxJointMLKappa n) * gmmAbsMean x ^ 2) :=
  (rfl)

/-- Variance estimate `widehat{σ}_{a, ML} ^ 2(x)` of the adaptive approximate joint ML estimator. -/
def approxJointMLVar (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  gmmApproxVar x (approxJointMLA n x)

/-- Unapplied definitional equality for `approxJointMLVar`. -/
theorem approxJointMLVar_def (n : ℕ) :
    approxJointMLVar n = fun x ↦ gmmApproxVar x (approxJointMLA n x) :=
  (rfl)

/-- Pointwise evaluation of `approxJointMLVar`. -/
@[simp]
theorem approxJointMLVar_apply (n : ℕ) (x : Fin n → ℝ) :
    approxJointMLVar n x = gmmApproxVar x (approxJointMLA n x) :=
  (rfl)

/-- Mean estimate `widehat{μ}_{a, ML}(x)` of the adaptive approximate joint ML estimator. -/
def approxJointMLMean (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (gmmSecondMoment x - approxJointMLVar n x)

/-- Unapplied definitional equality for `approxJointMLMean`. -/
theorem approxJointMLMean_def (n : ℕ) :
    approxJointMLMean n = fun x ↦ Real.sqrt (gmmSecondMoment x - approxJointMLVar n x) :=
  (rfl)

/-- Pointwise evaluation of `approxJointMLMean`. -/
@[simp]
theorem approxJointMLMean_apply (n : ℕ) (x : Fin n → ℝ) :
    approxJointMLMean n x = Real.sqrt (gmmSecondMoment x - approxJointMLVar n x) :=
  (rfl)

/-- Nonnegative parameter pair `(widehat{μ}, widehat{σ})` of the adaptive approximate joint ML
estimator. -/
def approxJointMLEst (n : ℕ) (x : Fin n → ℝ) : ℝ≥0 × ℝ≥0 :=
  ((approxJointMLMean n x).toNNReal, (Real.sqrt (approxJointMLVar n x)).toNNReal)

/-- Unapplied definitional equality for `approxJointMLEst`. -/
theorem approxJointMLEst_def (n : ℕ) :
    approxJointMLEst n = fun x ↦
      ((approxJointMLMean n x).toNNReal, (Real.sqrt (approxJointMLVar n x)).toNNReal) :=
  (rfl)

/-- Pointwise evaluation of `approxJointMLEst`. -/
@[simp]
theorem approxJointMLEst_apply (n : ℕ) (x : Fin n → ℝ) :
    approxJointMLEst n x =
      ((approxJointMLMean n x).toNNReal, (Real.sqrt (approxJointMLVar n x)).toNNReal) :=
  (rfl)

/-- Nonnegativity of `approxJointMLMean n x`. -/
theorem approxJointMLMean_nonneg (n : ℕ) (x : Fin n → ℝ) : 0 ≤ approxJointMLMean n x :=
  Real.sqrt_nonneg _

/-- For `1 ≤ n`, `0 < approxJointMLKappa n`. -/
theorem approxJointMLKappa_pos {n : ℕ} (hn : 1 ≤ n) : 0 < approxJointMLKappa n := by
  rw [approxJointMLKappa_apply]
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have harg : 0 < 1 / (2 * (n : ℝ) * (4 * (n : ℝ) - 1)) := by
    have : 0 < 2 * (n : ℝ) * (4 * (n : ℝ) - 1) := by nlinarith
    positivity
  linarith [Real.one_lt_exp_iff.mpr harg]

/-- For `1 ≤ n`, `approxJointMLKappa n ≤ 1`. -/
theorem approxJointMLKappa_le_one {n : ℕ} (hn : 1 ≤ n) : approxJointMLKappa n ≤ 1 := by
  rw [approxJointMLKappa_apply]
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set u : ℝ := 1 / (2 * (n : ℝ) * (4 * (n : ℝ) - 1))
  have hu_le : u ≤ 1 / 2 := by
    have hden : 2 ≤ 2 * (n : ℝ) * (4 * (n : ℝ) - 1) := by nlinarith
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
  have hneg : 1 / 2 ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hmul := mul_le_mul_of_nonneg_right hneg hexp_pos.le
  rw [Real.exp_neg, inv_mul_cancel₀ hexp_pos.ne'] at hmul
  linarith

/-- For `1 ≤ n`, `2 < approxJointMLA n x`. -/
theorem two_lt_approxJointMLA {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    2 < approxJointMLA n x := by
  rw [approxJointMLA_apply]
  split_ifs with h
  · norm_num
  · push Not at h
    have hκ : 0 < approxJointMLKappa n := approxJointMLKappa_pos hn
    have hsub : 0 < gmmSecondMoment x - (1 + approxJointMLKappa n) * gmmAbsMean x ^ 2 :=
      sub_pos.mpr h
    have hle : gmmSecondMoment x - (1 + approxJointMLKappa n) * gmmAbsMean x ^ 2 ≤
        gmmSecondMoment x :=
      sub_le_self _ (mul_nonneg (by linarith) (sq_nonneg _))
    have hs₂ : 0 < gmmSecondMoment x := by linarith
    have hratio : 1 ≤ gmmSecondMoment x /
        (gmmSecondMoment x - (1 + approxJointMLKappa n) * gmmAbsMean x ^ 2) :=
      (one_le_div hsub).mpr hle
    have hmul : 2 * (1 + approxJointMLKappa n) ≤
        2 * (1 + approxJointMLKappa n) * gmmSecondMoment x /
          (gmmSecondMoment x - (1 + approxJointMLKappa n) * gmmAbsMean x ^ 2) := by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_right (by positivity) hratio
    linarith

/-- For all `3 ≤ n` and `x`, `0 ≤ approxJointMLVar n x`. -/
theorem approxJointMLVar_nonneg {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) :
    0 ≤ approxJointMLVar n x :=
  gmmApproxVar_nonneg x (two_lt_approxJointMLA (by omega) x)

/-- For all `3 ≤ n` and `x`, `approxJointMLVar n x ≤ gmmSecondMoment x`. -/
theorem approxJointMLVar_le_gmmSecondMoment {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) :
    approxJointMLVar n x ≤ gmmSecondMoment x :=
  gmmApproxVar_le_gmmSecondMoment x (two_lt_approxJointMLA (by omega) x)

/-- For all `3 ≤ n` and `x : Fin n → ℝ`,
`approxJointMLVar n x ≤ (1 + approxJointMLKappa n) * gmmAbsVariance x`. -/
theorem approxJointMLVar_le_mul_gmmAbsVariance {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) :
    approxJointMLVar n x ≤ (1 + approxJointMLKappa n) * gmmAbsVariance x := by
  have hn1 : 1 ≤ n := by omega
  have hκ₀ : 0 ≤ approxJointMLKappa n := (approxJointMLKappa_pos hn1).le
  have hκ₁ : approxJointMLKappa n ≤ 1 := approxJointMLKappa_le_one hn1
  have ha : 2 < approxJointMLA n x := two_lt_approxJointMLA hn1 x
  rcases eq_or_lt_of_le (gmmAbsVariance_nonneg x) with hvar0 | hvar_pos
  · have hμ₀_sq : gmmSecondMoment x = gmmAbsMean x ^ 2 := by
      rw [gmmAbsVariance_apply] at hvar0; linarith
    have hκ_pos : 0 < approxJointMLKappa n := approxJointMLKappa_pos hn1
    have hle : gmmSecondMoment x ≤ (1 + approxJointMLKappa n) * gmmAbsMean x ^ 2 := by
      rw [hμ₀_sq]; nlinarith [sq_nonneg (gmmAbsMean x)]
    have ha50 : approxJointMLA n x = 50 := by
      rw [approxJointMLA_apply, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    rw [approxJointMLVar_apply, ha50, gmmApproxVar_apply, ← hvar0]
    split_ifs with hcond
    · simp
    · exfalso; apply hcond; rw [hμ₀_sq]; nlinarith [sq_nonneg (gmmAbsMean x)]
  · refine gmmApproxVar_le_mul x hκ₀ hκ₁ hvar_pos ha ?_
    rw [approxJointMLA_apply]
    split_ifs with hle
    · exact Or.inl hle
    · exact Or.inr le_rfl

/-- `approxJointMLMean n x ^ 2 + approxJointMLVar n x = gmmSecondMoment x` for `3 ≤ n`. -/
theorem approxJointMLMean_sq_add_approxJointMLVar {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) :
    approxJointMLMean n x ^ 2 + approxJointMLVar n x = gmmSecondMoment x := by
  rw [approxJointMLMean_apply,
    Real.sq_sqrt (sub_nonneg.mpr (approxJointMLVar_le_gmmSecondMoment hn x))]
  ring

/-- Coercion of the first coordinate of `approxJointMLEst n x` equals `approxJointMLMean n x`. -/
theorem approxJointMLEst_fst_coe (n : ℕ) (x : Fin n → ℝ) :
    ((approxJointMLEst n x).1 : ℝ) = approxJointMLMean n x := by
  rw [approxJointMLEst_apply, Real.coe_toNNReal _ (approxJointMLMean_nonneg n x)]

/-- Squared coercion of the second coordinate of `approxJointMLEst n x` equals
`approxJointMLVar n x` for `3 ≤ n`. -/
theorem approxJointMLEst_snd_coe_sq {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) :
    ((approxJointMLEst n x).2 : ℝ) ^ 2 = approxJointMLVar n x := by
  rw [approxJointMLEst_apply, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    Real.sq_sqrt (approxJointMLVar_nonneg hn x)]

/-- Sign invariance of `approxJointMLA`. -/
theorem approxJointMLA_abs (n : ℕ) (x : Fin n → ℝ) :
    approxJointMLA n (fun i ↦ |x i|) = approxJointMLA n x := by
  simp only [approxJointMLA_apply, gmmSecondMoment_abs, gmmAbsMean_abs]

/-- Sign invariance of `approxJointMLVar`. -/
theorem approxJointMLVar_abs (n : ℕ) (x : Fin n → ℝ) :
    approxJointMLVar n (fun i ↦ |x i|) = approxJointMLVar n x := by
  rw [approxJointMLVar_apply, approxJointMLA_abs, gmmApproxVar_abs, ← approxJointMLVar_apply]

/-- Sign invariance of `approxJointMLMean`. -/
theorem approxJointMLMean_abs (n : ℕ) (x : Fin n → ℝ) :
    approxJointMLMean n (fun i ↦ |x i|) = approxJointMLMean n x := by
  rw [approxJointMLMean_apply, gmmSecondMoment_abs, approxJointMLVar_abs,
    ← approxJointMLMean_apply]

/-- Sign invariance of `approxJointMLEst`. -/
theorem approxJointMLEst_abs (n : ℕ) (x : Fin n → ℝ) :
    approxJointMLEst n (fun i ↦ |x i|) = approxJointMLEst n x := by
  rw [approxJointMLEst_apply, approxJointMLMean_abs, approxJointMLVar_abs,
    ← approxJointMLEst_apply]

/-- Measurability of `approxJointMLA n`. -/
@[fun_prop]
theorem measurable_approxJointMLA (n : ℕ) : Measurable (approxJointMLA n) := by
  rw [approxJointMLA_def]
  have hp : MeasurableSet
      {x : Fin n → ℝ | gmmSecondMoment x ≤ (1 + approxJointMLKappa n) * gmmAbsMean x ^ 2} :=
    measurableSet_le (measurable_gmmSecondMoment n)
      (((measurable_gmmAbsMean n).pow_const 2).const_mul (1 + approxJointMLKappa n))
  exact Measurable.ite hp measurable_const (by fun_prop)

/-- Measurability of `approxJointMLVar n`. -/
@[fun_prop]
theorem measurable_approxJointMLVar (n : ℕ) : Measurable (approxJointMLVar n) := by
  have heq : approxJointMLVar n = fun x ↦
      if gmmSecondMoment x ≤ (2 * approxJointMLA n x / (approxJointMLA n x - 2)) *
          gmmAbsMean x ^ 2 then
        approxJointMLA n x * gmmSecondMoment x * gmmAbsVariance x /
          (approxJointMLA n x * gmmAbsMean x ^ 2 + 2 * gmmSecondMoment x)
      else gmmSecondMoment x := by
    ext x
    rw [approxJointMLVar_apply, gmmApproxVar_apply]
  rw [heq]
  have hp : MeasurableSet {x : Fin n → ℝ | gmmSecondMoment x ≤
      (2 * approxJointMLA n x / (approxJointMLA n x - 2)) * gmmAbsMean x ^ 2} :=
    measurableSet_le (measurable_gmmSecondMoment n) (by fun_prop)
  exact Measurable.ite hp (by fun_prop) (measurable_gmmSecondMoment n)

/-- Measurability of `approxJointMLMean n`. -/
@[fun_prop]
theorem measurable_approxJointMLMean (n : ℕ) : Measurable (approxJointMLMean n) := by
  rw [approxJointMLMean_def]
  exact Real.continuous_sqrt.measurable.comp ((measurable_gmmSecondMoment n).sub
    (measurable_approxJointMLVar n))

/-- Measurability of `approxJointMLEst n`. -/
@[fun_prop]
theorem measurable_approxJointMLEst (n : ℕ) : Measurable (approxJointMLEst n) := by
  rw [approxJointMLEst_def]
  exact ((measurable_approxJointMLMean n).real_toNNReal).prodMk
    ((Real.continuous_sqrt.measurable.comp (measurable_approxJointMLVar n)).real_toNNReal)

/-- Explicit counterexample witness showing that with fixed `a = 50` in the first branch of
`approxJointMLA`, `gmmAbsVariance x ≤ approxJointMLVar n x` fails when
`gmmAbsVariance x < (2 / 50) * gmmSecondMoment x`. -/
theorem approxJointMLVar_lt_gmmAbsVariance_counterexample :
    let x : Fin 4 → ℝ := ![99, 99, 101, 101]
    0 < gmmAbsMean x ∧ 0 < gmmAbsVariance x ∧
      gmmAbsVariance x < (2 / 50) * gmmSecondMoment x ∧
      approxJointMLVar 4 x < gmmAbsVariance x := by
  intro x
  have hμ₀ : gmmAbsMean x = 100 := by
    rw [gmmAbsMean_apply, Fin.sum_univ_four]
    dsimp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hs₂ : gmmSecondMoment x = 10001 := by
    rw [gmmSecondMoment_apply, Fin.sum_univ_four]
    dsimp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hvar : gmmAbsVariance x = 1 := by
    rw [gmmAbsVariance_apply, hs₂, hμ₀]
    norm_num
  have hκ_ge : (1 : ℝ) / 120 ≤ approxJointMLKappa 4 := by
    rw [approxJointMLKappa_apply]
    have hadd := Real.add_one_le_exp (1 / (2 * (4 : ℝ) * (4 * (4 : ℝ) - 1)))
    have hval : (1 : ℝ) / (2 * (4 : ℝ) * (4 * (4 : ℝ) - 1)) = 1 / 120 := by norm_num
    linarith
  have hbranch1 : gmmSecondMoment x ≤ (1 + approxJointMLKappa 4) * gmmAbsMean x ^ 2 := by
    rw [hs₂, hμ₀]; nlinarith
  have ha50 : approxJointMLA 4 x = 50 := by
    rw [approxJointMLA_apply, ite_eq_left_iff.mpr fun h ↦ absurd hbranch1 h]
  have hbranch2 : gmmSecondMoment x ≤ (2 * 50 / (50 - 2)) * gmmAbsMean x ^ 2 := by
    rw [hs₂, hμ₀]; norm_num
  have hval_var : approxJointMLVar 4 x = 500050 / 520002 := by
    rw [approxJointMLVar_apply, ha50, gmmApproxVar_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hbranch2 h, hs₂, hμ₀, hvar]
    norm_num
  rw [hμ₀, hvar, hs₂, hval_var]
  norm_num

end Algorithm1

end Papers.arxiv_2412_17646
