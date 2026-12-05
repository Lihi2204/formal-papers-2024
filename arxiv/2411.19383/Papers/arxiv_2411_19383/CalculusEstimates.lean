module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, Vitaly Volpert,
   "Existence of stationary solutions for some integro-differential equations with the double
   scale anomalous diffusion", arXiv:2411.19383, https://arxiv.org/abs/2411.19383. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_19383/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.Compact

/-!
# Radial Splitting Optimization, C²(I) Calculus Bounds, and Threshold Inequalities

This module establishes the real-analytic calculus estimates underlying the fixed-point existence
and continuity theory for double-scale anomalous diffusion equations in `ℝ³`:

1. **Radial split optimization** (`radialSplitFun`, `radialSplitMinimizer`, `radialSplitMinVal`),
   characterizing the unique global minimum of `R ↦ α * R ^ (3 - 4 * s₁) + 1 / R ^ (4 * s₁)` on
   `(0, ∞)` for `1 / 4 < s₁ < 3 / 4` and `0 < α`, together with the two algebraic specializations
   for `α = A ^ 2 / (8 * π ^ 2 * (3 - 4 * s₁))` and `α = A ^ 2 / (2 * π ^ 2 * (3 - 4 * s₁))`.
2. **`C²(I)` norm, closed ball `D_M`, and pointwise difference estimates** (`supNormOn`,
   `c2NormOn`, `c2BallOn`) on compact symmetric intervals `I = [-L, L]`: interior differentiability
   at `0`, uniform first-order difference bounds, and sharp sign-safe second-order difference
   bounds under `g 0 = 0` and `deriv g 0 = 0`.
3. **Contraction-threshold comparison** (`sigma_lt_thresholdH_aux`,
   `sigma_lt_thresholdH_aux_of_one_lt`), showing that the Lipschitz factor `σ` lies strictly below
   the ball-invariance constant `H` whenever `0 < K₁` or `1 < A`.

## Main declarations

* `Papers.arxiv_2411_19383.radialSplitFun`, `Papers.arxiv_2411_19383.radialSplitMinimizer`,
  `Papers.arxiv_2411_19383.radialSplitMinVal`,
  `Papers.arxiv_2411_19383.radialSplitFun_minimizer`,
  `Papers.arxiv_2411_19383.radialSplitMinVal_le`,
  `Papers.arxiv_2411_19383.isMinOn_radialSplitFun`,
  `Papers.arxiv_2411_19383.radialSplitMinVal_lt_of_ne`,
  `Papers.arxiv_2411_19383.radialSplitMinVal_div_eight_pi_sq`,
  `Papers.arxiv_2411_19383.radialSplitMinVal_div_two_pi_sq`.
* `Papers.arxiv_2411_19383.supNormOn`, `Papers.arxiv_2411_19383.c2NormOn`,
  `Papers.arxiv_2411_19383.c2BallOn`,
  `Papers.arxiv_2411_19383.differentiableAt_zero_of_contDiffOn_Icc_neg`,
  `Papers.arxiv_2411_19383.derivWithin_Icc_neg_eq_deriv_zero`,
  `Papers.arxiv_2411_19383.abs_sub_le_c2NormOn`,
  `Papers.arxiv_2411_19383.abs_sub_le_supNormOn_iteratedDerivWithin`,
  `Papers.arxiv_2411_19383.abs_sub_le_c2NormOn_half`,
  `Papers.arxiv_2411_19383.abs_le_c2NormOn_mul`,
  `Papers.arxiv_2411_19383.abs_le_c2NormOn_sq_half`.
* `Papers.arxiv_2411_19383.sigma_lt_thresholdH_aux`,
  `Papers.arxiv_2411_19383.sigma_lt_thresholdH_aux_of_one_lt`.

## Source correspondence

* `main.tex` (`arXiv:2411.19383v1`):
  * `\label{M}` (eq. `(1.15)`), `\label{gn}` (eq. `(1.16)`): `c2BallOn`, `c2NormOn`, `supNormOn`.
  * Lemma 1.4 (`lines 513–525`): `radialSplitFun`, `radialSplitMinimizer`, `radialSplitMinVal`,
    `radialSplitFun_minimizer`, `radialSplitMinVal_le`, `isMinOn_radialSplitFun`,
    `radialSplitMinVal_lt_of_ne`.
  * Lines `489–493`, `657–677`, `691–699`, `797–819`, `840–851`, `885–886`, `932–940`,
    `1007–1038`, `1059–1070`: `radialSplitMinVal_div_eight_pi_sq`,
    `radialSplitMinVal_div_two_pi_sq`, `abs_sub_le_c2NormOn`, `abs_sub_le_c2NormOn_half`,
    `abs_le_c2NormOn_mul`, `abs_le_c2NormOn_sq_half`, `sigma_lt_thresholdH_aux`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_19383

open Metric Set
open scoped ContDiff Real Topology

section RadialSplit

/-- Radial splitting objective function `φ(R) = α * R ^ (3 - 4 * s₁) + 1 / R ^ (4 * s₁)` for
`R > 0`. -/
def radialSplitFun (s₁ α R : ℝ) : ℝ :=
  α * R ^ (3 - 4 * s₁) + 1 / R ^ (4 * s₁)

/-- Definitional formula for `radialSplitFun`. -/
theorem radialSplitFun_def (s₁ α R : ℝ) :
    radialSplitFun s₁ α R = α * R ^ (3 - 4 * s₁) + 1 / R ^ (4 * s₁) := by rfl

@[simp, grind =]
theorem radialSplitFun_apply (s₁ α R : ℝ) :
    radialSplitFun s₁ α R = α * R ^ (3 - 4 * s₁) + 1 / R ^ (4 * s₁) := by rfl

/-- Unique positive minimizer `R^* = (4 * s₁ / (α * (3 - 4 * s₁))) ^ (1 / 3)` of
`radialSplitFun s₁ α`. -/
def radialSplitMinimizer (s₁ α : ℝ) : ℝ :=
  (4 * s₁ / (α * (3 - 4 * s₁))) ^ ((1 : ℝ) / 3)

/-- Definitional formula for `radialSplitMinimizer`. -/
theorem radialSplitMinimizer_def (s₁ α : ℝ) :
    radialSplitMinimizer s₁ α = (4 * s₁ / (α * (3 - 4 * s₁))) ^ ((1 : ℝ) / 3) := by rfl

/-- Minimum value of `radialSplitFun s₁ α` at `radialSplitMinimizer s₁ α`. -/
def radialSplitMinVal (s₁ α : ℝ) : ℝ :=
  3 * (3 - 4 * s₁) ^ (4 * s₁ / 3 - 1) * (4 * s₁) ^ (-(4 * s₁ / 3)) * α ^ (4 * s₁ / 3)

/-- Definitional formula for `radialSplitMinVal`. -/
theorem radialSplitMinVal_def (s₁ α : ℝ) :
    radialSplitMinVal s₁ α =
      3 * (3 - 4 * s₁) ^ (4 * s₁ / 3 - 1) * (4 * s₁) ^ (-(4 * s₁ / 3)) * α ^ (4 * s₁ / 3) := by
  rfl

section RadialEstimates

variable {s₁ α : ℝ} (hs₁_low : 1 / 4 < s₁) (hs₁_high : s₁ < 3 / 4) (hα : 0 < α)
include hs₁_low hs₁_high hα

/-- Positivity of `radialSplitMinimizer s₁ α` for `1 / 4 < s₁ < 3 / 4` and `0 < α`. -/
theorem radialSplitMinimizer_pos : 0 < radialSplitMinimizer s₁ α := by
  rw [radialSplitMinimizer_def]
  have hs₁_pos : 0 < 4 * s₁ := by linarith
  have h3_pos : 0 < 3 - 4 * s₁ := by linarith
  exact Real.rpow_pos_of_pos (div_pos hs₁_pos (mul_pos hα h3_pos)) _

/-- Positivity of `radialSplitMinVal s₁ α` for `1 / 4 < s₁ < 3 / 4` and `0 < α`. -/
theorem radialSplitMinVal_pos : 0 < radialSplitMinVal s₁ α := by
  rw [radialSplitMinVal_def]
  have hs₁_pos : 0 < 4 * s₁ := by linarith
  have h3_pos : 0 < 3 - 4 * s₁ := by linarith
  positivity

private lemma radialSplit_weighted_prod_eq {R : ℝ} (hR : 0 < R) :
    (((3 / (4 * s₁)) * α * R ^ (3 - 4 * s₁)) ^ (4 * s₁ / 3)) *
      (((3 / (3 - 4 * s₁)) * (1 / R ^ (4 * s₁))) ^ ((3 - 4 * s₁) / 3)) =
      radialSplitMinVal s₁ α := by
  have hs₁_pos : 0 < 4 * s₁ := by linarith
  have h3_pos : 0 < 3 - 4 * s₁ := by linarith
  have hRpow1 : 0 < R ^ (3 - 4 * s₁) := Real.rpow_pos_of_pos hR _
  have hRpow2 : 0 < R ^ (4 * s₁) := Real.rpow_pos_of_pos hR _
  have h1 : ((3 / (4 * s₁)) * α * R ^ (3 - 4 * s₁)) ^ (4 * s₁ / 3) =
      3 ^ (4 * s₁ / 3) * (4 * s₁) ^ (-(4 * s₁ / 3)) * α ^ (4 * s₁ / 3) *
        R ^ ((3 - 4 * s₁) * (4 * s₁ / 3)) := by
    rw [Real.mul_rpow (by positivity) hRpow1.le, Real.mul_rpow (by positivity) hα.le,
      Real.div_rpow (by positivity) hs₁_pos.le, Real.rpow_neg hs₁_pos.le,
      ← Real.rpow_mul hR.le]
    ring
  have h2 : ((3 / (3 - 4 * s₁)) * (1 / R ^ (4 * s₁))) ^ ((3 - 4 * s₁) / 3) =
      3 ^ ((3 - 4 * s₁) / 3) * (3 - 4 * s₁) ^ (4 * s₁ / 3 - 1) *
        R ^ (-(4 * s₁ * ((3 - 4 * s₁) / 3))) := by
    rw [one_div, Real.mul_rpow (by positivity) (inv_nonneg.mpr hRpow2.le),
      Real.div_rpow (by positivity) h3_pos.le, Real.inv_rpow hRpow2.le,
      ← Real.rpow_neg hRpow2.le, ← Real.rpow_mul hR.le, div_eq_mul_inv,
      ← Real.rpow_neg h3_pos.le]
    have hexp1 : -((3 - 4 * s₁) / 3) = 4 * s₁ / 3 - 1 := by ring
    have hexp2 : 4 * s₁ * (4 * s₁ / 3 - 1) = -(4 * s₁ * ((3 - 4 * s₁) / 3)) := by ring
    rw [hexp1, hexp2]
  have h3pow : (3 : ℝ) ^ (4 * s₁ / 3) * (3 : ℝ) ^ ((3 - 4 * s₁) / 3) = 3 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    have hexp : 4 * s₁ / 3 + (3 - 4 * s₁) / 3 = 1 := by ring
    rw [hexp, Real.rpow_one]
  have hRcancel :
      R ^ ((3 - 4 * s₁) * (4 * s₁ / 3)) * R ^ (-(4 * s₁ * ((3 - 4 * s₁) / 3))) = 1 := by
    rw [← Real.rpow_add hR]
    have hexp : (3 - 4 * s₁) * (4 * s₁ / 3) + -(4 * s₁ * ((3 - 4 * s₁) / 3)) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  rw [h1, h2, radialSplitMinVal_def]
  calc
    3 ^ (4 * s₁ / 3) * (4 * s₁) ^ (-(4 * s₁ / 3)) * α ^ (4 * s₁ / 3) *
        R ^ ((3 - 4 * s₁) * (4 * s₁ / 3)) *
        (3 ^ ((3 - 4 * s₁) / 3) * (3 - 4 * s₁) ^ (4 * s₁ / 3 - 1) *
          R ^ (-(4 * s₁ * ((3 - 4 * s₁) / 3))))
      = (3 ^ (4 * s₁ / 3) * 3 ^ ((3 - 4 * s₁) / 3)) *
          (3 - 4 * s₁) ^ (4 * s₁ / 3 - 1) * (4 * s₁) ^ (-(4 * s₁ / 3)) * α ^ (4 * s₁ / 3) *
          (R ^ ((3 - 4 * s₁) * (4 * s₁ / 3)) * R ^ (-(4 * s₁ * ((3 - 4 * s₁) / 3)))) := by ring
    _ = 3 * (3 - 4 * s₁) ^ (4 * s₁ / 3 - 1) * (4 * s₁) ^ (-(4 * s₁ / 3)) * α ^ (4 * s₁ / 3) := by
          rw [h3pow, hRcancel, mul_one]

private lemma radialSplit_weighted_eq_iff {R : ℝ} (hR : 0 < R) :
    (3 / (4 * s₁)) * α * R ^ (3 - 4 * s₁) = (3 / (3 - 4 * s₁)) * (1 / R ^ (4 * s₁)) ↔
      R = radialSplitMinimizer s₁ α := by
  have hs₁_pos : 0 < 4 * s₁ := by linarith
  have h3_pos : 0 < 3 - 4 * s₁ := by linarith
  have hRpow2 : 0 < R ^ (4 * s₁) := Real.rpow_pos_of_pos hR _
  have hcube : (R ^ (3 - 4 * s₁)) * R ^ (4 * s₁) = R ^ (3 : ℝ) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  constructor
  · intro heq
    have hmul : α * (3 - 4 * s₁) * R ^ (3 : ℝ) = 4 * s₁ := by
      have h1 := congrArg (fun x ↦ (4 * s₁) * (3 - 4 * s₁) * R ^ (4 * s₁) * x / 3) heq
      have hLHS :
          (4 * s₁) * (3 - 4 * s₁) * R ^ (4 * s₁) * ((3 / (4 * s₁)) * α * R ^ (3 - 4 * s₁)) / 3 =
            α * (3 - 4 * s₁) * (R ^ (3 - 4 * s₁) * R ^ (4 * s₁)) := by
        field_simp [hs₁_pos.ne']
      have hRHS :
          (4 * s₁) * (3 - 4 * s₁) * R ^ (4 * s₁) * ((3 / (3 - 4 * s₁)) * (1 / R ^ (4 * s₁))) / 3 =
            4 * s₁ := by
        field_simp [h3_pos.ne', hRpow2.ne']
      rw [hLHS, hRHS, hcube] at h1
      exact h1
    have hR3 : R ^ (3 : ℝ) = 4 * s₁ / (α * (3 - 4 * s₁)) :=
      eq_div_of_mul_eq (mul_pos hα h3_pos).ne' (by linarith)
    calc
      R = (R ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_mul hR.le]
        norm_num
      _ = radialSplitMinimizer s₁ α := by
        rw [hR3, radialSplitMinimizer_def]
  · rintro rfl
    have hRstar_pos : 0 < radialSplitMinimizer s₁ α := radialSplitMinimizer_pos hs₁_low hs₁_high hα
    have hR3 : (radialSplitMinimizer s₁ α) ^ (3 : ℝ) = 4 * s₁ / (α * (3 - 4 * s₁)) := by
      rw [radialSplitMinimizer_def, ← Real.rpow_mul (div_pos hs₁_pos (mul_pos hα h3_pos)).le]
      norm_num
    have hpow_ne : (radialSplitMinimizer s₁ α) ^ (4 * s₁) ≠ 0 :=
      (Real.rpow_pos_of_pos hRstar_pos _).ne'
    have hcube' :
        (radialSplitMinimizer s₁ α) ^ (3 - 4 * s₁) *
          (radialSplitMinimizer s₁ α) ^ (4 * s₁) =
          (radialSplitMinimizer s₁ α) ^ (3 : ℝ) := by
      rw [← Real.rpow_add hRstar_pos]
      congr 1
      ring
    have hmain :
        α * (3 - 4 * s₁) *
          ((radialSplitMinimizer s₁ α) ^ (3 - 4 * s₁) *
            (radialSplitMinimizer s₁ α) ^ (4 * s₁)) = 4 * s₁ := by
      rw [hcube', hR3]
      field_simp [(mul_pos hα h3_pos).ne']
    field_simp [hs₁_pos.ne', h3_pos.ne', hpow_ne]
    linarith

/-- Evaluation of `radialSplitFun` at its minimizer `radialSplitMinimizer`. -/
theorem radialSplitFun_minimizer :
    radialSplitFun s₁ α (radialSplitMinimizer s₁ α) = radialSplitMinVal s₁ α := by
  have hs₁_pos : 0 < 4 * s₁ := by linarith
  have h3_pos : 0 < 3 - 4 * s₁ := by linarith
  have hw₁ : 0 < 4 * s₁ / 3 := by positivity
  have hw₂ : 0 < (3 - 4 * s₁) / 3 := by positivity
  have hw : 4 * s₁ / 3 + (3 - 4 * s₁) / 3 = 1 := by ring
  have hR : 0 < radialSplitMinimizer s₁ α := radialSplitMinimizer_pos hs₁_low hs₁_high hα
  let z₁ : ℝ := (3 / (4 * s₁)) * α * (radialSplitMinimizer s₁ α) ^ (3 - 4 * s₁)
  let z₂ : ℝ := (3 / (3 - 4 * s₁)) * (1 / (radialSplitMinimizer s₁ α) ^ (4 * s₁))
  have hz_eq : z₁ = z₂ := (radialSplit_weighted_eq_iff hs₁_low hs₁_high hα hR).mpr rfl
  have ham : z₁ ^ (4 * s₁ / 3) * z₂ ^ ((3 - 4 * s₁) / 3) =
      (4 * s₁ / 3) * z₁ + ((3 - 4 * s₁) / 3) * z₂ :=
    (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw₁ hw₂
      (by dsimp [z₁]; positivity) (by dsimp [z₂]; positivity) hw).mpr hz_eq
  have hprod : z₁ ^ (4 * s₁ / 3) * z₂ ^ ((3 - 4 * s₁) / 3) = radialSplitMinVal s₁ α :=
    radialSplit_weighted_prod_eq hs₁_low hs₁_high hα hR
  rw [hprod] at ham
  rw [ham, radialSplitFun_apply]
  dsimp [z₁, z₂]
  field_simp [hs₁_pos.ne', h3_pos.ne']

/-- Global lower bound: `radialSplitMinVal s₁ α ≤ radialSplitFun s₁ α R` for all `0 < R`. -/
theorem radialSplitMinVal_le {R : ℝ} (hR : 0 < R) :
    radialSplitMinVal s₁ α ≤ radialSplitFun s₁ α R := by
  have hs₁_pos : 0 < 4 * s₁ := by linarith
  have h3_pos : 0 < 3 - 4 * s₁ := by linarith
  have hw₁ : 0 ≤ 4 * s₁ / 3 := by positivity
  have hw₂ : 0 ≤ (3 - 4 * s₁) / 3 := by positivity
  have hw : 4 * s₁ / 3 + (3 - 4 * s₁) / 3 = 1 := by ring
  let z₁ : ℝ := (3 / (4 * s₁)) * α * R ^ (3 - 4 * s₁)
  let z₂ : ℝ := (3 / (3 - 4 * s₁)) * (1 / R ^ (4 * s₁))
  have ham := Real.geom_mean_le_arith_mean2_weighted (p₁ := z₁) (p₂ := z₂) hw₁ hw₂
    (by change 0 ≤ (3 / (4 * s₁)) * α * R ^ (3 - 4 * s₁); positivity)
    (by change 0 ≤ (3 / (3 - 4 * s₁)) * (1 / R ^ (4 * s₁)); positivity) hw
  have hprod : z₁ ^ (4 * s₁ / 3) * z₂ ^ ((3 - 4 * s₁) / 3) = radialSplitMinVal s₁ α :=
    radialSplit_weighted_prod_eq hs₁_low hs₁_high hα hR
  rw [hprod] at ham
  refine ham.trans ?_
  rw [radialSplitFun_apply]
  have heq :
      4 * s₁ / 3 * z₁ + (3 - 4 * s₁) / 3 * z₂ = α * R ^ (3 - 4 * s₁) + 1 / R ^ (4 * s₁) := by
    change 4 * s₁ / 3 * (3 / (4 * s₁) * α * R ^ (3 - 4 * s₁)) +
        (3 - 4 * s₁) / 3 * (3 / (3 - 4 * s₁) * (1 / R ^ (4 * s₁))) =
      α * R ^ (3 - 4 * s₁) + 1 / R ^ (4 * s₁)
    field_simp [hs₁_pos.ne', h3_pos.ne']
  exact heq.le

/-- `radialSplitMinimizer s₁ α` minimizes `radialSplitFun s₁ α` on `(0, ∞)`. -/
theorem isMinOn_radialSplitFun :
    IsMinOn (radialSplitFun s₁ α) (Ioi 0) (radialSplitMinimizer s₁ α) := by
  intro R hR
  rw [radialSplitFun_minimizer hs₁_low hs₁_high hα]
  exact radialSplitMinVal_le hs₁_low hs₁_high hα hR

/-- Strict global minimum on `(0, ∞)`: `radialSplitMinVal s₁ α < radialSplitFun s₁ α R` whenever
`0 < R` and `R ≠ radialSplitMinimizer s₁ α`. -/
theorem radialSplitMinVal_lt_of_ne {R : ℝ} (hR : 0 < R) (hne : R ≠ radialSplitMinimizer s₁ α) :
    radialSplitMinVal s₁ α < radialSplitFun s₁ α R := by
  have hs₁_pos : 0 < 4 * s₁ := by linarith
  have h3_pos : 0 < 3 - 4 * s₁ := by linarith
  have hw₁ : 0 < 4 * s₁ / 3 := by positivity
  have hw₂ : 0 < (3 - 4 * s₁) / 3 := by positivity
  have hw : 4 * s₁ / 3 + (3 - 4 * s₁) / 3 = 1 := by ring
  let z₁ : ℝ := (3 / (4 * s₁)) * α * R ^ (3 - 4 * s₁)
  let z₂ : ℝ := (3 / (3 - 4 * s₁)) * (1 / R ^ (4 * s₁))
  have hzne : z₁ ≠ z₂ := mt (radialSplit_weighted_eq_iff hs₁_low hs₁_high hα hR).mp hne
  have ham := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos hw₁ hw₂
    (by dsimp [z₁]; positivity) (by dsimp [z₂]; positivity) hw).mpr hzne
  have hprod : z₁ ^ (4 * s₁ / 3) * z₂ ^ ((3 - 4 * s₁) / 3) = radialSplitMinVal s₁ α :=
    radialSplit_weighted_prod_eq hs₁_low hs₁_high hα hR
  rw [hprod] at ham
  refine ham.trans_eq ?_
  rw [radialSplitFun_apply]
  dsimp [z₁, z₂]
  field_simp [hs₁_pos.ne', h3_pos.ne']

end RadialEstimates

section RadialSpecializations

variable {s₁ A : ℝ} (hs₁_low : 1 / 4 < s₁) (hs₁_high : s₁ < 3 / 4) (hA : 0 < A)
include hs₁_low hs₁_high hA

/-- Algebraic specialization of `radialSplitMinVal` for `α = A ^ 2 / (8 * π ^ 2 * (3 - 4 * s₁))`,
with prefactor `A ^ 2`. -/
theorem radialSplitMinVal_div_eight_pi_sq :
    A ^ 2 * radialSplitMinVal s₁ (A ^ 2 / (8 * Real.pi ^ 2 * (3 - 4 * s₁))) =
      A ^ (2 + 8 * s₁ / 3) *
        (3 / ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
          (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3))) := by
  have hs₁_pos : 0 < s₁ := by linarith
  have h3_pos : 0 < 3 - 4 * s₁ := by linarith
  have h4s_eq : (4 * s₁) ^ (-(4 * s₁ / 3)) =
      (2 : ℝ) ^ (-(8 * s₁ / 3)) * s₁ ^ (-(4 * s₁ / 3)) := by
    have h4 : (4 : ℝ) * s₁ = (2 : ℝ) ^ (2 : ℝ) * s₁ := by norm_num
    rw [h4, Real.mul_rpow (by positivity) hs₁_pos.le, ← Real.rpow_mul (by positivity)]
    congr 1; ring_nf
  have hα_eq : (A ^ 2 / (8 * Real.pi ^ 2 * (3 - 4 * s₁))) ^ (4 * s₁ / 3) =
      A ^ (8 * s₁ / 3) / ((2 : ℝ) ^ (4 * s₁) * Real.pi ^ (8 * s₁ / 3) *
        (3 - 4 * s₁) ^ (4 * s₁ / 3)) := by
    have hden : 8 * Real.pi ^ 2 * (3 - 4 * s₁) =
        (2 : ℝ) ^ (3 : ℝ) * Real.pi ^ (2 : ℝ) * (3 - 4 * s₁) := by norm_num
    rw [Real.div_rpow (sq_nonneg A) (by positivity), hden,
      Real.mul_rpow (by positivity) h3_pos.le,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast A 2, ← Real.rpow_mul hA.le,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul Real.pi_pos.le]
    have he1 : (2 : ℕ) * (4 * s₁ / 3) = 8 * s₁ / 3 := by norm_num; ring
    have he2 : (3 : ℝ) * (4 * s₁ / 3) = 4 * s₁ := by ring
    have he3 : (2 : ℝ) * (4 * s₁ / 3) = 8 * s₁ / 3 := by ring
    rw [he1, he2, he3]
  have hA_pow : A ^ 2 * A ^ (8 * s₁ / 3) = A ^ (2 + 8 * s₁ / 3) := by
    rw [← Real.rpow_natCast A 2, ← Real.rpow_add hA]
    norm_num
  have h3_cancel :
      (3 - 4 * s₁) ^ (4 * s₁ / 3 - 1) / (3 - 4 * s₁) ^ (4 * s₁ / 3) = (3 - 4 * s₁)⁻¹ := by
    rw [← Real.rpow_sub h3_pos, show 4 * s₁ / 3 - 1 - 4 * s₁ / 3 = (-1 : ℝ) by ring,
      Real.rpow_neg_one]
  have h2_pow : (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3) =
      (2 : ℝ) ^ (4 * s₁) * (2 : ℝ) ^ (8 * s₁ / 3) :=
    Real.rpow_add (by positivity) _ _
  rw [radialSplitMinVal_def, h4s_eq, hα_eq]
  rw [show A ^ 2 * (3 * (3 - 4 * s₁) ^ (4 * s₁ / 3 - 1) *
      ((2 : ℝ) ^ (-(8 * s₁ / 3)) * s₁ ^ (-(4 * s₁ / 3))) *
      (A ^ (8 * s₁ / 3) / ((2 : ℝ) ^ (4 * s₁) * Real.pi ^ (8 * s₁ / 3) *
        (3 - 4 * s₁) ^ (4 * s₁ / 3)))) =
      (A ^ 2 * A ^ (8 * s₁ / 3)) *
        (3 * ((3 - 4 * s₁) ^ (4 * s₁ / 3 - 1) / (3 - 4 * s₁) ^ (4 * s₁ / 3)) *
          s₁ ^ (-(4 * s₁ / 3)) * (2 : ℝ) ^ (-(8 * s₁ / 3)) /
          ((2 : ℝ) ^ (4 * s₁) * Real.pi ^ (8 * s₁ / 3))) by ring]
  rw [hA_pow, h3_cancel, Real.rpow_neg hs₁_pos.le, Real.rpow_neg (by positivity), h2_pow]
  field_simp [h3_pos.ne', (Real.rpow_pos_of_pos hs₁_pos _).ne',
    (Real.rpow_pos_of_pos Real.pi_pos _).ne',
    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2) (4 * s₁)).ne',
    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2) (8 * s₁ / 3)).ne']

/-- Algebraic specialization of `radialSplitMinVal` for `α = A ^ 2 / (2 * π ^ 2 * (3 - 4 * s₁))`. -/
theorem radialSplitMinVal_div_two_pi_sq :
    radialSplitMinVal s₁ (A ^ 2 / (2 * Real.pi ^ 2 * (3 - 4 * s₁))) =
      (3 / (3 - 4 * s₁)) *
        (A ^ (8 * s₁ / 3) / (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁))) := by
  have hs₁_pos : 0 < s₁ := by linarith
  have h3_pos : 0 < 3 - 4 * s₁ := by linarith
  have h4s_eq : (4 * s₁) ^ (-(4 * s₁ / 3)) =
      (2 : ℝ) ^ (-(8 * s₁ / 3)) * s₁ ^ (-(4 * s₁ / 3)) := by
    have h4 : (4 : ℝ) * s₁ = (2 : ℝ) ^ (2 : ℝ) * s₁ := by norm_num
    rw [h4, Real.mul_rpow (by positivity) hs₁_pos.le, ← Real.rpow_mul (by positivity)]
    congr 1; ring_nf
  have hα_eq : (A ^ 2 / (2 * Real.pi ^ 2 * (3 - 4 * s₁))) ^ (4 * s₁ / 3) =
      A ^ (8 * s₁ / 3) / ((2 : ℝ) ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
        (3 - 4 * s₁) ^ (4 * s₁ / 3)) := by
    have hden : 2 * Real.pi ^ 2 * (3 - 4 * s₁) =
        (2 : ℝ) * Real.pi ^ (2 : ℝ) * (3 - 4 * s₁) := by norm_num
    rw [Real.div_rpow (sq_nonneg A) (by positivity), hden,
      Real.mul_rpow (by positivity) h3_pos.le,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast A 2, ← Real.rpow_mul hA.le,
      ← Real.rpow_mul Real.pi_pos.le]
    have he1 : (2 : ℕ) * (4 * s₁ / 3) = 8 * s₁ / 3 := by norm_num; ring
    have he2 : (2 : ℝ) * (4 * s₁ / 3) = 8 * s₁ / 3 := by ring
    rw [he1, he2]
  have h3_cancel :
      (3 - 4 * s₁) ^ (4 * s₁ / 3 - 1) / (3 - 4 * s₁) ^ (4 * s₁ / 3) = (3 - 4 * s₁)⁻¹ := by
    rw [← Real.rpow_sub h3_pos, show 4 * s₁ / 3 - 1 - 4 * s₁ / 3 = (-1 : ℝ) by ring,
      Real.rpow_neg_one]
  have h2_pow : (2 : ℝ) ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁ / 3) = (2 : ℝ) ^ (4 * s₁) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1; ring
  rw [radialSplitMinVal_def, h4s_eq, hα_eq]
  rw [show 3 * (3 - 4 * s₁) ^ (4 * s₁ / 3 - 1) *
      ((2 : ℝ) ^ (-(8 * s₁ / 3)) * s₁ ^ (-(4 * s₁ / 3))) *
      (A ^ (8 * s₁ / 3) / ((2 : ℝ) ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
        (3 - 4 * s₁) ^ (4 * s₁ / 3))) =
      3 * ((3 - 4 * s₁) ^ (4 * s₁ / 3 - 1) / (3 - 4 * s₁) ^ (4 * s₁ / 3)) *
        (A ^ (8 * s₁ / 3) * s₁ ^ (-(4 * s₁ / 3)) * (2 : ℝ) ^ (-(8 * s₁ / 3)) /
          ((2 : ℝ) ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3))) by ring]
  rw [h3_cancel, Real.rpow_neg hs₁_pos.le, Real.rpow_neg (by positivity)]
  rw [← h2_pow]
  field_simp [h3_pos.ne', (Real.rpow_pos_of_pos hs₁_pos _).ne',
    (Real.rpow_pos_of_pos Real.pi_pos _).ne',
    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2) (4 * s₁ / 3)).ne',
    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2) (8 * s₁ / 3)).ne']

end RadialSpecializations

end RadialSplit

section C2Calculus

/-- Supremum norm of a real-valued function `h` on a set `I : Set ℝ`. -/
def supNormOn (I : Set ℝ) (h : ℝ → ℝ) : ℝ :=
  sSup ((fun z ↦ |h z|) '' I)

/-- Definitional formula for `supNormOn`. -/
theorem supNormOn_def (I : Set ℝ) (h : ℝ → ℝ) :
    supNormOn I h = sSup ((fun z ↦ |h z|) '' I) := by rfl

/-- `C²(I)` norm `‖g‖_{C²(I)} = ‖g‖_{C(I)} + ‖g'‖_{C(I)} + ‖g''‖_{C(I)}` on `I : Set ℝ`. -/
def c2NormOn (I : Set ℝ) (g : ℝ → ℝ) : ℝ :=
  supNormOn I g + supNormOn I (derivWithin g I) + supNormOn I (iteratedDerivWithin 2 g I)

/-- Definitional formula for `c2NormOn`. -/
theorem c2NormOn_def (I : Set ℝ) (g : ℝ → ℝ) :
    c2NormOn I g =
      supNormOn I g + supNormOn I (derivWithin g I) + supNormOn I (iteratedDerivWithin 2 g I) := by
  rfl

/-- Closed ball `D_M = {g ∈ C²(I) | ‖g‖_{C²(I)} ≤ M}` of `C²(I)` functions. -/
def c2BallOn (I : Set ℝ) (M : ℝ) : Set (ℝ → ℝ) :=
  {g | ContDiffOn ℝ 2 g I ∧ c2NormOn I g ≤ M}

/-- Definitional formula for `c2BallOn`. -/
theorem c2BallOn_def (I : Set ℝ) (M : ℝ) :
    c2BallOn I M = {g | ContDiffOn ℝ 2 g I ∧ c2NormOn I g ≤ M} := by rfl

@[simp, grind =]
theorem mem_c2BallOn_iff {I : Set ℝ} {M : ℝ} {g : ℝ → ℝ} :
    g ∈ c2BallOn I M ↔ ContDiffOn ℝ 2 g I ∧ c2NormOn I g ≤ M := by rfl

/-- Nonnegativity of `supNormOn I h`. -/
theorem supNormOn_nonneg (I : Set ℝ) (h : ℝ → ℝ) : 0 ≤ supNormOn I h := by
  rw [supNormOn_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ abs_nonneg _

/-- Nonnegativity of `c2NormOn I g`. -/
theorem c2NormOn_nonneg (I : Set ℝ) (g : ℝ → ℝ) : 0 ≤ c2NormOn I g := by
  rw [c2NormOn_def]
  exact add_nonneg (add_nonneg (supNormOn_nonneg _ _) (supNormOn_nonneg _ _))
    (supNormOn_nonneg _ _)

section IntervalIcc

variable {a b : ℝ} (hab : a < b)

/-- Pointwise bound by `supNormOn` on `[a, b]` for a continuous function. -/
theorem abs_le_supNormOn_of_continuousOn {h : ℝ → ℝ} (hh : ContinuousOn h (Icc a b))
    {z : ℝ} (hz : z ∈ Icc a b) : |h z| ≤ supNormOn (Icc a b) h := by
  rw [supNormOn_def]
  exact hh.abs.le_sSup_image_Icc hz

include hab in
/-- Pointwise bound for `derivWithin g (Icc a b)` by `supNormOn` for `g ∈ C²([a, b])`. -/
theorem abs_derivWithin_le_supNormOn_of_contDiffOn {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc a b)) {z : ℝ} (hz : z ∈ Icc a b) :
    |derivWithin g (Icc a b) z| ≤ supNormOn (Icc a b) (derivWithin g (Icc a b)) := by
  have hcont : ContinuousOn (derivWithin g (Icc a b)) (Icc a b) := by
    rw [← iteratedDerivWithin_one]
    exact hg.continuousOn_iteratedDerivWithin (by norm_cast) (uniqueDiffOn_Icc hab)
  exact abs_le_supNormOn_of_continuousOn hcont hz

include hab in
/-- Pointwise bound for `iteratedDerivWithin 2 g (Icc a b)` by `supNormOn` for `g ∈ C²([a, b])`. -/
theorem abs_iteratedDerivWithin_two_le_supNormOn_of_contDiffOn {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc a b)) {z : ℝ} (hz : z ∈ Icc a b) :
    |iteratedDerivWithin 2 g (Icc a b) z| ≤
      supNormOn (Icc a b) (iteratedDerivWithin 2 g (Icc a b)) :=
  abs_le_supNormOn_of_continuousOn
    (hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)) hz

include hab in
/-- On `[a, b]` with `a < b`, `c2NormOn` of a globally `C²` function uses global `deriv` and
`iteratedDeriv 2`. -/
theorem c2NormOn_Icc_eq_global {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    c2NormOn (Icc a b) g =
      supNormOn (Icc a b) g + supNormOn (Icc a b) (deriv g) +
        supNormOn (Icc a b) (iteratedDeriv 2 g) := by
  have h1 : (fun z ↦ |derivWithin g (Icc a b) z|) '' Icc a b =
      (fun z ↦ |deriv g z|) '' Icc a b := by
    refine Set.image_congr fun z hz ↦ ?_
    rw [← iteratedDerivWithin_one, ← iteratedDeriv_one,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
        ((hg.of_le (by norm_cast)).contDiffAt) hz]
  have h2 : (fun z ↦ |iteratedDerivWithin 2 g (Icc a b) z|) '' Icc a b =
      (fun z ↦ |iteratedDeriv 2 g z|) '' Icc a b := by
    refine Set.image_congr fun z hz ↦ ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) (hg.contDiffAt) hz]
  simp only [c2NormOn_def, supNormOn_def, h1, h2]

end IntervalIcc

section SymmetricInterval

variable {L : ℝ} (hL : 0 < L)
include hL

private lemma mem_Icc_neg_self_zero : (0 : ℝ) ∈ Icc (-L) L := ⟨by linarith, by linarith⟩

/-- Any `g ∈ C²([-L, L])` with `0 < L` is differentiable at the interior point `0`. -/
theorem differentiableAt_zero_of_contDiffOn_Icc_neg {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc (-L) L)) : DifferentiableAt ℝ g 0 :=
  (hg.contDiffAt (Icc_mem_nhds (by linarith) hL)).differentiableAt (by norm_num)

/-- At `0 ∈ (-L, L)`, `derivWithin g (Icc (-L) L) 0` agrees with `deriv g 0`. -/
theorem derivWithin_Icc_neg_eq_deriv_zero (g : ℝ → ℝ) :
    derivWithin g (Icc (-L) L) 0 = deriv g 0 :=
  derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith) hL)

private lemma diffOn_Icc_neg_self {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc (-L) L)) :
    DifferentiableOn ℝ g (Icc (-L) L) := by
  rw [← iteratedDerivWithin_zero (f := g) (s := Icc (-L) L)]
  exact hg.differentiableOn_iteratedDerivWithin (by norm_cast)
    (uniqueDiffOn_Icc (by linarith : -L < L))

private lemma diffOn_derivWithin_Icc_neg_self {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc (-L) L)) :
    DifferentiableOn ℝ (derivWithin g (Icc (-L) L)) (Icc (-L) L) := by
  rw [← iteratedDerivWithin_one (f := g) (s := Icc (-L) L)]
  exact hg.differentiableOn_iteratedDerivWithin (by norm_cast)
    (uniqueDiffOn_Icc (by linarith : -L < L))

/-- First-order difference bound on `[-L, L]` via the derivative supremum norm. -/
theorem abs_sub_le_supNormOn_derivWithin {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc (-L) L))
    {w₁ w₂ : ℝ} (hw₁ : w₁ ∈ Icc (-L) L) (hw₂ : w₂ ∈ Icc (-L) L) :
    |g w₁ - g w₂| ≤ supNormOn (Icc (-L) L) (derivWithin g (Icc (-L) L)) * |w₁ - w₂| := by
  have hbound : ∀ y ∈ Icc (-L) L, ‖derivWithin g (Icc (-L) L) y‖ ≤
      supNormOn (Icc (-L) L) (derivWithin g (Icc (-L) L)) := fun y hy ↦ by
    rw [Real.norm_eq_abs]
    exact abs_derivWithin_le_supNormOn_of_contDiffOn (by linarith) hg hy
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-L) L).norm_image_sub_le_of_norm_derivWithin_le (diffOn_Icc_neg_self hL hg)
      hbound hw₂ hw₁

/-- First-order difference bound on `[-L, L]` via `c2NormOn`. -/
theorem abs_sub_le_c2NormOn {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc (-L) L))
    {w₁ w₂ : ℝ} (hw₁ : w₁ ∈ Icc (-L) L) (hw₂ : w₂ ∈ Icc (-L) L) :
    |g w₁ - g w₂| ≤ c2NormOn (Icc (-L) L) g * |w₁ - w₂| := by
  refine (abs_sub_le_supNormOn_derivWithin hL hg hw₁ hw₂).trans ?_
  gcongr
  rw [c2NormOn_def]
  linarith [supNormOn_nonneg (Icc (-L) L) g,
    supNormOn_nonneg (Icc (-L) L) (iteratedDerivWithin 2 g (Icc (-L) L))]

/-- Linear bound on `|g' y|` on `[-L, L]` when `g' 0 = 0`. -/
theorem abs_derivWithin_le_supNormOn_iteratedDerivWithin_mul {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc (-L) L)) (hgd0 : deriv g 0 = 0)
    {y : ℝ} (hy : y ∈ Icc (-L) L) :
    |derivWithin g (Icc (-L) L) y| ≤
      supNormOn (Icc (-L) L) (iteratedDerivWithin 2 g (Icc (-L) L)) * |y| := by
  have hbound : ∀ z ∈ Icc (-L) L, ‖derivWithin (derivWithin g (Icc (-L) L)) (Icc (-L) L) z‖ ≤
      supNormOn (Icc (-L) L) (iteratedDerivWithin 2 g (Icc (-L) L)) := fun z hz ↦ by
    rw [Real.norm_eq_abs, ← iteratedDerivWithin_one (f := derivWithin g (Icc (-L) L)),
      ← iteratedDerivWithin_succ' (n := 1)]
    exact abs_iteratedDerivWithin_two_le_supNormOn_of_contDiffOn (by linarith) hg hz
  have hmvt := (convex_Icc (-L) L).norm_image_sub_le_of_norm_derivWithin_le
    (diffOn_derivWithin_Icc_neg_self hL hg) hbound (mem_Icc_neg_self_zero hL) hy
  simpa only [derivWithin_Icc_neg_eq_deriv_zero hL g, hgd0, sub_zero, Real.norm_eq_abs] using hmvt

omit hL in
private lemma hasDerivWithinAt_quad_sub (C a : ℝ) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun y ↦ (C / 2) * (y ^ 2 - a ^ 2)) (C * t) s t := by
  have hid := hasDerivWithinAt_id t s
  have h1 : HasDerivWithinAt (fun y : ℝ ↦ y ^ 2) (t + t) s t := by
    have hmul := hid.mul hid
    simpa [Pi.mul_def, sq] using hmul
  have h2 := (h1.sub_const (a ^ 2)).const_mul (C / 2)
  convert h2 using 1
  ring

/-- Sharp sign-safe second-order difference bound on `[-L, L]` when `g' 0 = 0`:
`|g w₁ - g w₂|` is bounded by `(1 / 2) * supNormOn (Icc (-L) L) g'' * |w₁ - w₂| * (|w₁| + |w₂|)`. -/
theorem abs_sub_le_supNormOn_iteratedDerivWithin {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc (-L) L)) (hgd0 : deriv g 0 = 0)
    {w₁ w₂ : ℝ} (hw₁ : w₁ ∈ Icc (-L) L) (hw₂ : w₂ ∈ Icc (-L) L) :
    |g w₁ - g w₂| ≤
      (1 / 2) * supNormOn (Icc (-L) L) (iteratedDerivWithin 2 g (Icc (-L) L)) *
        |w₁ - w₂| * (|w₁| + |w₂|) := by
  let C : ℝ := supNormOn (Icc (-L) L) (iteratedDerivWithin 2 g (Icc (-L) L))
  have hC : 0 ≤ C := supNormOn_nonneg _ _
  have h_same_sign : ∀ a b : ℝ, a ∈ Icc (-L) L → b ∈ Icc (-L) L → 0 ≤ a → a ≤ b →
      |g b - g a| ≤ (1 / 2) * C * (b - a) * (a + b) := by
    intro a b ha hb ha0 hab
    let F : ℝ → ℝ := fun t ↦ g t - g a - (C / 2) * (t ^ 2 - a ^ 2)
    let G : ℝ → ℝ := fun t ↦ -(g t - g a) - (C / 2) * (t ^ 2 - a ^ 2)
    have hsubI : Icc a b ⊆ Icc (-L) L := fun z hz ↦ ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩
    have hF_deriv : ∀ t ∈ Icc a b,
        HasDerivWithinAt F (derivWithin g (Icc (-L) L) t - C * t) (Icc a b) t := by
      intro t ht
      have hg_t := ((diffOn_Icc_neg_self hL hg t (hsubI ht)).hasDerivWithinAt).mono hsubI
      exact (hg_t.sub_const (g a)).sub (hasDerivWithinAt_quad_sub C a (Icc a b) t)
    have hG_deriv : ∀ t ∈ Icc a b,
        HasDerivWithinAt G (-derivWithin g (Icc (-L) L) t - C * t) (Icc a b) t := by
      intro t ht
      have hg_t := ((diffOn_Icc_neg_self hL hg t (hsubI ht)).hasDerivWithinAt).mono hsubI
      exact (hg_t.sub_const (g a)).neg.sub (hasDerivWithinAt_quad_sub C a (Icc a b) t)
    have hF_anti : AntitoneOn F (Icc a b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
        (fun t ht ↦ (hF_deriv t ht).continuousWithinAt)
        (fun t ht ↦ (hF_deriv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
      have hle := abs_derivWithin_le_supNormOn_iteratedDerivWithin_mul hL hg hgd0
        (hsubI (interior_subset ht))
      have ht0 : 0 ≤ t := ha0.trans (interior_subset ht).1
      rw [abs_of_nonneg ht0] at hle
      change derivWithin g (Icc (-L) L) t - C * t ≤ 0
      linarith [(abs_le.mp hle).2]
    have hG_anti : AntitoneOn G (Icc a b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
        (fun t ht ↦ (hG_deriv t ht).continuousWithinAt)
        (fun t ht ↦ (hG_deriv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
      have hle := abs_derivWithin_le_supNormOn_iteratedDerivWithin_mul hL hg hgd0
        (hsubI (interior_subset ht))
      have ht0 : 0 ≤ t := ha0.trans (interior_subset ht).1
      rw [abs_of_nonneg ht0] at hle
      change -derivWithin g (Icc (-L) L) t - C * t ≤ 0
      linarith [(abs_le.mp hle).1]
    have hFa : F b ≤ F a := hF_anti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    have hGa : G b ≤ G a := hG_anti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    have hFa0 : F a = 0 := by simp [F]
    have hGa0 : G a = 0 := by simp [G]
    rw [hFa0] at hFa
    rw [hGa0] at hGa
    have hFb : g b - g a - (C / 2) * (b ^ 2 - a ^ 2) ≤ 0 := hFa
    have hGb : -(g b - g a) - (C / 2) * (b ^ 2 - a ^ 2) ≤ 0 := hGa
    have habs : |g b - g a| ≤ (C / 2) * (b ^ 2 - a ^ 2) := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |g b - g a| ≤ (C / 2) * (b ^ 2 - a ^ 2) := habs
      _ = (1 / 2) * C * (b - a) * (a + b) := by ring
  have h_nonpos : ∀ a b : ℝ, a ∈ Icc (-L) L → b ∈ Icc (-L) L → a ≤ b → b ≤ 0 →
      |g b - g a| ≤ (1 / 2) * C * (b - a) * (-a + -b) := by
    intro a b ha hb hab hb0
    let F : ℝ → ℝ := fun t ↦ g t - g a + (C / 2) * (t ^ 2 - a ^ 2)
    let G : ℝ → ℝ := fun t ↦ -(g t - g a) + (C / 2) * (t ^ 2 - a ^ 2)
    have hsubI : Icc a b ⊆ Icc (-L) L := fun z hz ↦ ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩
    have hF_deriv : ∀ t ∈ Icc a b,
        HasDerivWithinAt F (derivWithin g (Icc (-L) L) t + C * t) (Icc a b) t := by
      intro t ht
      have hg_t := ((diffOn_Icc_neg_self hL hg t (hsubI ht)).hasDerivWithinAt).mono hsubI
      exact (hg_t.sub_const (g a)).add (hasDerivWithinAt_quad_sub C a (Icc a b) t)
    have hG_deriv : ∀ t ∈ Icc a b,
        HasDerivWithinAt G (-derivWithin g (Icc (-L) L) t + C * t) (Icc a b) t := by
      intro t ht
      have hg_t := ((diffOn_Icc_neg_self hL hg t (hsubI ht)).hasDerivWithinAt).mono hsubI
      exact (hg_t.sub_const (g a)).neg.add (hasDerivWithinAt_quad_sub C a (Icc a b) t)
    have hF_anti : AntitoneOn F (Icc a b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
        (fun t ht ↦ (hF_deriv t ht).continuousWithinAt)
        (fun t ht ↦ (hF_deriv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
      have hle := abs_derivWithin_le_supNormOn_iteratedDerivWithin_mul hL hg hgd0
        (hsubI (interior_subset ht))
      have ht0 : t ≤ 0 := (interior_subset ht).2.trans hb0
      rw [abs_of_nonpos ht0] at hle
      change derivWithin g (Icc (-L) L) t + C * t ≤ 0
      linarith [(abs_le.mp hle).2]
    have hG_anti : AntitoneOn G (Icc a b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
        (fun t ht ↦ (hG_deriv t ht).continuousWithinAt)
        (fun t ht ↦ (hG_deriv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
      have hle := abs_derivWithin_le_supNormOn_iteratedDerivWithin_mul hL hg hgd0
        (hsubI (interior_subset ht))
      have ht0 : t ≤ 0 := (interior_subset ht).2.trans hb0
      rw [abs_of_nonpos ht0] at hle
      change -derivWithin g (Icc (-L) L) t + C * t ≤ 0
      linarith [(abs_le.mp hle).1]
    have hFa : F b ≤ F a := hF_anti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    have hGa : G b ≤ G a := hG_anti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    have hFa0 : F a = 0 := by simp [F]
    have hGa0 : G a = 0 := by simp [G]
    rw [hFa0] at hFa
    rw [hGa0] at hGa
    have hFb : g b - g a + (C / 2) * (b ^ 2 - a ^ 2) ≤ 0 := hFa
    have hGb : -(g b - g a) + (C / 2) * (b ^ 2 - a ^ 2) ≤ 0 := hGa
    have habs : |g b - g a| ≤ (C / 2) * (a ^ 2 - b ^ 2) := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |g b - g a| ≤ (C / 2) * (a ^ 2 - b ^ 2) := habs
      _ = (1 / 2) * C * (b - a) * (-a + -b) := by ring
  have h_ordered : ∀ a b : ℝ, a ∈ Icc (-L) L → b ∈ Icc (-L) L → a ≤ b →
      |g b - g a| ≤ (1 / 2) * C * |b - a| * (|a| + |b|) := by
    intro a b ha hb hab
    by_cases ha0 : 0 ≤ a
    · have hb0 : 0 ≤ b := ha0.trans hab
      rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg ha0, abs_of_nonneg hb0]
      exact h_same_sign a b ha hb ha0 hab
    · push Not at ha0
      by_cases hb0 : b ≤ 0
      · rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_neg ha0, abs_of_nonpos hb0]
        exact h_nonpos a b ha hb hab hb0
      · push Not at hb0
        have hz := mem_Icc_neg_self_zero hL
        have h1 := h_nonpos a 0 ha hz ha0.le le_rfl
        have h2 := h_same_sign 0 b hz hb le_rfl hb0.le
        have htri : |g b - g a| ≤ |g 0 - g a| + |g b - g 0| := by
          calc
            |g b - g a| = |(g 0 - g a) + (g b - g 0)| := by ring_nf
            _ ≤ |g 0 - g a| + |g b - g 0| := abs_add_le _ _
        have hsum1 : |g 0 - g a| + |g b - g 0| ≤
            (1 / 2) * C * (a ^ 2 + b ^ 2) := by
          linarith [show (1 / 2) * C * (0 - a) * (-a + -0) + (1 / 2) * C * (b - 0) * (0 + b) =
            (1 / 2) * C * (a ^ 2 + b ^ 2) by ring]
        have hsq : a ^ 2 + b ^ 2 ≤ (|a| + |b|) ^ 2 := by
          rw [← sq_abs a, ← sq_abs b]
          nlinarith [abs_nonneg a, abs_nonneg b]
        have hprod : (1 / 2) * C * (a ^ 2 + b ^ 2) ≤ (1 / 2) * C * (|a| + |b|) ^ 2 := by
          gcongr
        have hid : |b - a| = |a| + |b| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_neg ha0, abs_of_pos hb0]
          ring
        calc
          |g b - g a| ≤ |g 0 - g a| + |g b - g 0| := htri
          _ ≤ (1 / 2) * C * (a ^ 2 + b ^ 2) := hsum1
          _ ≤ (1 / 2) * C * (|a| + |b|) ^ 2 := hprod
          _ = (1 / 2) * C * |b - a| * (|a| + |b|) := by rw [hid]; ring
  rcases le_total w₁ w₂ with h12 | h21
  · rw [abs_sub_comm (g w₁) (g w₂), abs_sub_comm w₁ w₂]
    exact h_ordered w₁ w₂ hw₁ hw₂ h12
  · exact (h_ordered w₂ w₁ hw₂ hw₁ h21).trans_eq (by rw [add_comm |w₂| |w₁|])

/-- Second-order difference bound on `[-L, L]` via `c2NormOn`. -/
theorem abs_sub_le_c2NormOn_half {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc (-L) L))
    (hgd0 : deriv g 0 = 0) {w₁ w₂ : ℝ} (hw₁ : w₁ ∈ Icc (-L) L) (hw₂ : w₂ ∈ Icc (-L) L) :
    |g w₁ - g w₂| ≤ (c2NormOn (Icc (-L) L) g / 2) * |w₁ - w₂| * (|w₁| + |w₂|) := by
  refine (abs_sub_le_supNormOn_iteratedDerivWithin hL hg hgd0 hw₁ hw₂).trans ?_
  have hsup : supNormOn (Icc (-L) L) (iteratedDerivWithin 2 g (Icc (-L) L)) ≤
      c2NormOn (Icc (-L) L) g := by
    rw [c2NormOn_def]
    linarith [supNormOn_nonneg (Icc (-L) L) g,
      supNormOn_nonneg (Icc (-L) L) (derivWithin g (Icc (-L) L))]
  have hhalf : (1 / 2) * supNormOn (Icc (-L) L) (iteratedDerivWithin 2 g (Icc (-L) L)) ≤
      c2NormOn (Icc (-L) L) g / 2 := by linarith
  gcongr

/-- Pointwise linear bound `|g w| ≤ c2NormOn [-L, L] g * |w|` on `[-L, L]` when `g 0 = 0`. -/
theorem abs_le_c2NormOn_mul {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc (-L) L))
    (hg0 : g 0 = 0) {w : ℝ} (hw : w ∈ Icc (-L) L) :
    |g w| ≤ c2NormOn (Icc (-L) L) g * |w| := by
  simpa only [hg0, sub_zero] using
    abs_sub_le_c2NormOn hL hg hw (mem_Icc_neg_self_zero hL)

/-- Pointwise quadratic bound `|g w| ≤ (c2NormOn [-L, L] g / 2) * |w| ^ 2` on `[-L, L]` when
`g 0 = 0` and `deriv g 0 = 0`. -/
theorem abs_le_c2NormOn_sq_half {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc (-L) L))
    (hg0 : g 0 = 0) (hgd0 : deriv g 0 = 0) {w : ℝ} (hw : w ∈ Icc (-L) L) :
    |g w| ≤ (c2NormOn (Icc (-L) L) g / 2) * |w| ^ 2 := by
  have h := abs_sub_le_c2NormOn_half hL hg hgd0 hw (mem_Icc_neg_self_zero hL)
  rw [hg0, sub_zero, abs_zero, add_zero] at h
  have hrhs : c2NormOn (Icc (-L) L) g / 2 * |w - 0| * |w| =
      c2NormOn (Icc (-L) L) g / 2 * |w| ^ 2 := by
    rw [sub_zero]
    ring
  exact h.trans_eq hrhs

end SymmetricInterval

end C2Calculus

section ThresholdComparison

private lemma threshold_rhs_term_eq {s₁ A K₁ : ℝ} :
    (K₁ ^ 2 * A ^ (8 * s₁ / 3 - 2) * 3) /
        ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
          (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) =
      ((K₁ ^ 2 * A ^ (8 * s₁ / 3 - 2)) /
        (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁)) * (3 / (3 - 4 * s₁))) /
        (2 : ℝ) ^ (8 * s₁ / 3) := by
  rw [Real.rpow_add (by positivity : (0 : ℝ) < 2)]
  field_simp

/-- Strict comparison between the contraction constant `σ` and the threshold `H` when `0 < K₁`. -/
theorem sigma_lt_thresholdH_aux {s₁ M A K₁ Q : ℝ}
    (hs₁_low : 1 / 4 < s₁) (hs₁_high : s₁ < 3 / 4)
    (hM : 0 < M) (hA : 1 ≤ A) (hK₁ : 0 < K₁) (hQ : 0 < Q) :
    M * A * Real.sqrt ((K₁ ^ 2 * A ^ (8 * s₁ / 3 - 2)) /
        (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁)) * (3 / (3 - 4 * s₁)) +
        Q ^ 2) <
      2 * M * A ^ 2 * Real.sqrt (((K₁ ^ 2 * A ^ (8 * s₁ / 3 - 2) * 3) /
        ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
          (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3))) + Q ^ 2 / 4) := by
  have hs₁_pos : 0 < s₁ := by linarith
  have h3_pos : 0 < 3 - 4 * s₁ := by linarith
  have hA_pos : 0 < A := by linarith
  let T : ℝ := (K₁ ^ 2 * A ^ (8 * s₁ / 3 - 2)) /
    (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁)) * (3 / (3 - 4 * s₁))
  have hT_pos : 0 < T := by positivity
  have hexp_lt : 8 * s₁ / 3 < 2 := by linarith
  have hpow_lt : (2 : ℝ) ^ (8 * s₁ / 3) < (2 : ℝ) ^ (2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
  have h2_2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  rw [h2_2] at hpow_lt
  have h4T_lt : T < 4 * (T / (2 : ℝ) ^ (8 * s₁ / 3)) := by
    have hpos2 : 0 < (2 : ℝ) ^ (8 * s₁ / 3) := by positivity
    rw [show 4 * (T / (2 : ℝ) ^ (8 * s₁ / 3)) = T * (4 / (2 : ℝ) ^ (8 * s₁ / 3)) by ring]
    exact lt_mul_of_one_lt_right hT_pos ((one_lt_div hpos2).mpr hpow_lt)
  have hrad_lt : T + Q ^ 2 < 4 * (T / (2 : ℝ) ^ (8 * s₁ / 3) + Q ^ 2 / 4) := by linarith
  have hsqrt_lt :
      Real.sqrt (T + Q ^ 2) < 2 * Real.sqrt (T / (2 : ℝ) ^ (8 * s₁ / 3) + Q ^ 2 / 4) := by
    have hsq_rhs : 2 * Real.sqrt (T / (2 : ℝ) ^ (8 * s₁ / 3) + Q ^ 2 / 4) =
        Real.sqrt (4 * (T / (2 : ℝ) ^ (8 * s₁ / 3) + Q ^ 2 / 4)) := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hsq_rhs]
    exact Real.sqrt_lt_sqrt (by positivity) hrad_lt
  have hMA : 0 < M * A := mul_pos hM hA_pos
  have hA2 : A ≤ A ^ 2 := by nlinarith
  calc
    M * A * Real.sqrt (T + Q ^ 2)
      < M * A * (2 * Real.sqrt (T / (2 : ℝ) ^ (8 * s₁ / 3) + Q ^ 2 / 4)) :=
          mul_lt_mul_of_pos_left hsqrt_lt hMA
    _ = 2 * M * A * Real.sqrt (T / (2 : ℝ) ^ (8 * s₁ / 3) + Q ^ 2 / 4) := by ring
    _ ≤ 2 * M * A ^ 2 * Real.sqrt (T / (2 : ℝ) ^ (8 * s₁ / 3) + Q ^ 2 / 4) := by
          gcongr
    _ = 2 * M * A ^ 2 * Real.sqrt (((K₁ ^ 2 * A ^ (8 * s₁ / 3 - 2) * 3) /
          ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
            (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3))) + Q ^ 2 / 4) := by
          rw [threshold_rhs_term_eq]

/-- Strict comparison between `σ` and `H` when `1 < A` and `0 ≤ K₁`. -/
theorem sigma_lt_thresholdH_aux_of_one_lt {s₁ M A K₁ Q : ℝ}
    (hs₁_low : 1 / 4 < s₁) (hs₁_high : s₁ < 3 / 4)
    (hM : 0 < M) (hA : 1 < A) (hK₁ : 0 ≤ K₁) (hQ : 0 < Q) :
    M * A * Real.sqrt ((K₁ ^ 2 * A ^ (8 * s₁ / 3 - 2)) /
        (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁)) * (3 / (3 - 4 * s₁)) +
        Q ^ 2) <
      2 * M * A ^ 2 * Real.sqrt (((K₁ ^ 2 * A ^ (8 * s₁ / 3 - 2) * 3) /
        ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
          (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3))) + Q ^ 2 / 4) := by
  have hs₁_pos : 0 < s₁ := by linarith
  have h3_pos : 0 < 3 - 4 * s₁ := by linarith
  have hA_pos : 0 < A := by linarith
  let T : ℝ := (K₁ ^ 2 * A ^ (8 * s₁ / 3 - 2)) /
    (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁)) * (3 / (3 - 4 * s₁))
  have hT_nn : 0 ≤ T := by
    change 0 ≤ (K₁ ^ 2 * A ^ (8 * s₁ / 3 - 2)) /
      (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁)) * (3 / (3 - 4 * s₁))
    have hK₁_sq : 0 ≤ K₁ ^ 2 := sq_nonneg K₁
    have hK₁_nn := hK₁
    positivity
  have hexp_lt : 8 * s₁ / 3 < 2 := by linarith
  have hpow_le : (2 : ℝ) ^ (8 * s₁ / 3) ≤ 4 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_lt.le
    norm_num at h
    exact h
  have h4T_le : T ≤ 4 * (T / (2 : ℝ) ^ (8 * s₁ / 3)) := by
    have hpos2 : 0 < (2 : ℝ) ^ (8 * s₁ / 3) := by positivity
    rw [show 4 * (T / (2 : ℝ) ^ (8 * s₁ / 3)) = T * (4 / (2 : ℝ) ^ (8 * s₁ / 3)) by ring]
    exact le_mul_of_one_le_right hT_nn ((one_le_div hpos2).mpr hpow_le)
  have hrad_le : T + Q ^ 2 ≤ 4 * (T / (2 : ℝ) ^ (8 * s₁ / 3) + Q ^ 2 / 4) := by linarith
  have hsqrt_le :
      Real.sqrt (T + Q ^ 2) ≤ 2 * Real.sqrt (T / (2 : ℝ) ^ (8 * s₁ / 3) + Q ^ 2 / 4) := by
    have hsq_rhs : 2 * Real.sqrt (T / (2 : ℝ) ^ (8 * s₁ / 3) + Q ^ 2 / 4) =
        Real.sqrt (4 * (T / (2 : ℝ) ^ (8 * s₁ / 3) + Q ^ 2 / 4)) := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hsq_rhs]
    exact Real.sqrt_le_sqrt hrad_le
  have hsqrt_pos : 0 < Real.sqrt (T / (2 : ℝ) ^ (8 * s₁ / 3) + Q ^ 2 / 4) := by
    rw [Real.sqrt_pos]
    have hQ2 : 0 < Q ^ 2 / 4 := by positivity
    have hT2 : 0 ≤ T / (2 : ℝ) ^ (8 * s₁ / 3) := by positivity
    linarith
  have hA2 : A < A ^ 2 := by nlinarith
  calc
    M * A * Real.sqrt (T + Q ^ 2)
      ≤ M * A * (2 * Real.sqrt (T / (2 : ℝ) ^ (8 * s₁ / 3) + Q ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (mul_pos hM hA_pos).le
    _ = 2 * M * A * Real.sqrt (T / (2 : ℝ) ^ (8 * s₁ / 3) + Q ^ 2 / 4) := by ring
    _ < 2 * M * A ^ 2 * Real.sqrt (T / (2 : ℝ) ^ (8 * s₁ / 3) + Q ^ 2 / 4) := by
          exact mul_lt_mul_of_pos_right (by gcongr) hsqrt_pos
    _ = 2 * M * A ^ 2 * Real.sqrt (((K₁ ^ 2 * A ^ (8 * s₁ / 3 - 2) * 3) /
          ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
            (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3))) + Q ^ 2 / 4) := by
          rw [threshold_rhs_term_eq]

end ThresholdComparison

end Papers.arxiv_2411_19383
