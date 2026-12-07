module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Borghi, Hui Huang, Jinniao Qiu, "A
   Particle Consensus Approach to Solving Nonconvex-Nonconcave Min-Max Problems",
   arXiv:2407.17373v1, https://arxiv.org/abs/2407.17373, DOI: https://doi.org/10.1137/25m1766760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17373.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Explicit Nonconvex-Nonconcave Objective from Remark 3.1

Formalizes the explicit nonconvex, nonconcave, nondifferentiable objective function from Remark 3.1
(`CBO_for_MinMax_Problems.tex`, lines 513--516) and proves that it satisfies all conditions
(i)--(vii) of Assumption 1 (`IsMinMaxLandscape`) with global min-max solution `(0, 0)`.

## Main declarations

- `Papers.«arxiv-2407.17373».remark31Obj`, `remark31Obj_def`, `remark31Obj_apply`
- `Papers.«arxiv-2407.17373».remark31YBar`, `remark31YBar_def`, `remark31YBar_apply_zero`
- `Papers.«arxiv-2407.17373».isMinMaxLandscape_remark31Obj`
- `Papers.«arxiv-2407.17373».not_convexOn_remark31Obj_left`
- `Papers.«arxiv-2407.17373».not_concaveOn_remark31Obj_right`
- `Papers.«arxiv-2407.17373».not_differentiableAt_remark31Obj_left`

## Source correspondence

- Remark 3.1 (`CBO_for_MinMax_Problems.tex`, lines 513--516): `remark31Obj`, `remark31YBar`,
  `isMinMaxLandscape_remark31Obj`, `not_convexOn_remark31Obj_left`,
  `not_concaveOn_remark31Obj_right`, `not_differentiableAt_remark31Obj_left`.
-/

public section

open Filter Set
open scoped NNReal

namespace Papers.arxiv_2407_17373

section Remark31

/-- Explicit nonconvex, nonconcave, nondifferentiable objective from Remark 3.1 on
`EuclideanSpace ℝ (Fin 1)`:
`E(x, y) = -(y₀ - (1+x₀²)⁻¹ sin(x₀))² / (1 + (y₀ - (1+x₀²)⁻² sin(x₀))²) +`
`(1 + sin²(x₀))⁻¹ |tanh(x₀)|`.
-/
@[expose] noncomputable def remark31Obj (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(y 0 - Real.sin (x 0) / (1 + (x 0) ^ 2)) ^ 2 /
      (1 + (y 0 - Real.sin (x 0) / (1 + (x 0) ^ 2) ^ 2) ^ 2) +
    |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2)

lemma remark31Obj_def (x y : EuclideanSpace ℝ (Fin 1)) :
    remark31Obj x y =
      -(y 0 - Real.sin (x 0) / (1 + (x 0) ^ 2)) ^ 2 /
          (1 + (y 0 - Real.sin (x 0) / (1 + (x 0) ^ 2) ^ 2) ^ 2) +
        |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2) := rfl

@[simp, grind =]
lemma remark31Obj_apply (x y : EuclideanSpace ℝ (Fin 1)) :
    remark31Obj x y =
      -(y 0 - Real.sin (x 0) / (1 + (x 0) ^ 2)) ^ 2 /
          (1 + (y 0 - Real.sin (x 0) / (1 + (x 0) ^ 2) ^ 2) ^ 2) +
        |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2) := rfl

/-- Exact inner maximizer `yBar(x) = (sin(x₀) / (1 + x₀²)) • e₀` for `remark31Obj`. -/
@[expose] noncomputable def remark31YBar (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  PiLp.single 2 (0 : Fin 1) (Real.sin (x 0) / (1 + (x 0) ^ 2))

lemma remark31YBar_def (x : EuclideanSpace ℝ (Fin 1)) :
    remark31YBar x = PiLp.single 2 (0 : Fin 1) (Real.sin (x 0) / (1 + (x 0) ^ 2)) := rfl

@[simp, grind =]
lemma remark31YBar_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    remark31YBar x 0 = Real.sin (x 0) / (1 + (x 0) ^ 2) := by
  simp [remark31YBar]

private lemma norm_fin1_r31 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma hasDerivAt_real_tanh_r31 (t : ℝ) :
    HasDerivAt Real.tanh (1 / (Real.cosh t) ^ 2) t := by
  have h : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne' using 1
  have hcs := Real.cosh_sq_sub_sinh_sq t
  rw [← sq, ← sq, hcs]

private lemma continuous_real_tanh_r31 : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_real_tanh_r31 t).continuousAt

private lemma abs_tanh_sub_le_r31 (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  have hb : ∀ t : ℝ, ‖(1 : ℝ) / (Real.cosh t) ^ 2‖ ≤ 1 := fun t ↦ by
    rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
    have h1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
    nlinarith
  have hlip : LipschitzWith 1 Real.tanh :=
    lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ (hasDerivAt_real_tanh_r31 t).differentiableAt)
      (fun t ↦ by
        rw [(hasDerivAt_real_tanh_r31 t).deriv, ← NNReal.coe_le_coe, coe_nnNorm]
        exact hb t)
  simpa [Real.dist_eq] using LipschitzWith.dist_le_mul hlip a b

private lemma strictMono_real_tanh_r31 : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun t ↦ by
    rw [(hasDerivAt_real_tanh_r31 t).deriv]; positivity

private lemma abs_tanh_ge_of_abs_le_one_r31 {t : ℝ} (ht : |t| ≤ 1) :
    (1 / 4 : ℝ) * |t| ≤ |Real.tanh t| := by
  have hc_le : ∀ s ∈ Set.Icc (-1 : ℝ) 1, 1 / (Real.cosh s) ^ 2 ≥ 1 / 4 := fun s hs ↦ by
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hcs : Real.cosh s < 2 := by
      rw [Real.cosh_eq]
      rcases le_total s 0 with hs0 | hs0
      · have h1 : Real.exp s ≤ 1 := Real.exp_le_one_iff.mpr hs0
        have h2 : Real.exp (-s) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hs.1])
        linarith
      · have h1 : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.mpr hs.2
        have h2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
    have hcs_pos : 0 < Real.cosh s := Real.cosh_pos s
    have hsq : (Real.cosh s) ^ 2 ≤ 4 := by nlinarith
    rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  rcases le_total t 0 with ht0 | ht0
  · rw [abs_of_nonpos ht0, abs_of_nonpos (show Real.tanh t ≤ 0 by
      simpa [Real.tanh_zero] using strictMono_real_tanh_r31.monotone ht0)]
    rcases eq_or_lt_of_le ht0 with rfl | hlt
    · simp [Real.tanh_zero]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.tanh
        (fun s ↦ 1 / (Real.cosh s) ^ 2) hlt
        (fun s _ ↦ (hasDerivAt_real_tanh_r31 s).continuousAt.continuousWithinAt)
        (fun s _ ↦ hasDerivAt_real_tanh_r31 s)
      have hcc : c ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [abs_le.mp ht, hc.1], by linarith [hc.2]⟩
      have hd : (1 / 4 : ℝ) ≤ (Real.tanh 0 - Real.tanh t) / (0 - t) := by
        rw [← hslope]; exact hc_le c hcc
      rw [Real.tanh_zero, zero_sub, zero_sub] at hd
      have hneg : 0 < -t := by linarith
      have hmul := (le_div_iff₀ hneg).mp hd
      linarith
  · rw [abs_of_nonneg ht0, abs_of_nonneg (show 0 ≤ Real.tanh t by
      simpa [Real.tanh_zero] using strictMono_real_tanh_r31.monotone ht0)]
    rcases eq_or_lt_of_le ht0 with rfl | hlt
    · simp [Real.tanh_zero]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.tanh
        (fun s ↦ 1 / (Real.cosh s) ^ 2) hlt
        (fun s _ ↦ (hasDerivAt_real_tanh_r31 s).continuousAt.continuousWithinAt)
        (fun s _ ↦ hasDerivAt_real_tanh_r31 s)
      have hcc : c ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hc.1], by linarith [abs_le.mp ht, hc.2]⟩
      have hd : (1 / 4 : ℝ) ≤ (Real.tanh t - Real.tanh 0) / (t - 0) := by
        rw [← hslope]; exact hc_le c hcc
      rw [Real.tanh_zero, sub_zero, sub_zero] at hd
      exact (le_div_iff₀ hlt).mp hd

private noncomputable def r31A (u : ℝ) : ℝ := Real.sin u / (1 + u ^ 2)

private noncomputable def r31B (u : ℝ) : ℝ := Real.sin u / (1 + u ^ 2) ^ 2

private lemma abs_r31A_le_one (u : ℝ) : |r31A u| ≤ 1 := by
  dsimp [r31A]
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 1 + u ^ 2 by positivity),
    div_le_one (show (0 : ℝ) < 1 + u ^ 2 by positivity)]
  exact (Real.abs_sin_le_one u).trans (by linarith [sq_nonneg u])

private lemma abs_r31B_le_one (u : ℝ) : |r31B u| ≤ 1 := by
  dsimp [r31B]
  rw [abs_div, abs_of_pos (show (0 : ℝ) < (1 + u ^ 2) ^ 2 by positivity),
    div_le_one (show (0 : ℝ) < (1 + u ^ 2) ^ 2 by positivity)]
  have h1 : 1 ≤ (1 + u ^ 2) ^ 2 := by nlinarith [sq_nonneg u]
  exact (Real.abs_sin_le_one u).trans h1

private lemma abs_r31A_sub_r31B_le (u : ℝ) : |r31A u - r31B u| ≤ 1 / 4 := by
  dsimp [r31A, r31B]
  have hden : 0 < (1 + u ^ 2) ^ 2 := by positivity
  have heq : Real.sin u / (1 + u ^ 2) - Real.sin u / (1 + u ^ 2) ^ 2 =
      Real.sin u * u ^ 2 / (1 + u ^ 2) ^ 2 := by
    field_simp [show (1 + u ^ 2) ≠ 0 by positivity]; ring
  rw [heq, abs_div, abs_mul, abs_of_pos hden, abs_of_nonneg (sq_nonneg u), div_le_iff₀ hden]
  have hsin : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
  have h4 : 4 * u ^ 2 ≤ (1 + u ^ 2) ^ 2 := by nlinarith [sq_nonneg (1 - u ^ 2)]
  nlinarith [sq_nonneg u]

private lemma r31A_lip (u v : ℝ) : |r31A u - r31A v| ≤ 2 * |u - v| := by
  have hd : ∀ t : ℝ, HasDerivAt r31A
      ((Real.cos t * (1 + t ^ 2) - Real.sin t * (2 * t)) / (1 + t ^ 2) ^ 2) t := fun t ↦ by
    change HasDerivAt (fun s ↦ Real.sin s / (1 + s ^ 2)) _ t
    have h1 : HasDerivAt (fun s ↦ 1 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id t).pow 2 |>.const_add 1
    exact (Real.hasDerivAt_sin t).div h1 (by positivity)
  have hb : ∀ t : ℝ, ‖(Real.cos t * (1 + t ^ 2) - Real.sin t * (2 * t)) / (1 + t ^ 2) ^ 2‖ ≤ 2 :=
    fun t ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (show (0 : ℝ) < (1 + t ^ 2) ^ 2 by positivity),
        div_le_iff₀ (show (0 : ℝ) < (1 + t ^ 2) ^ 2 by positivity)]
      have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
      have hsin : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
      have h2t : |2 * t| ≤ 1 + t ^ 2 := by
        rw [abs_mul, abs_of_pos two_pos]
        nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
      have htri : |Real.cos t * (1 + t ^ 2) - Real.sin t * (2 * t)| ≤
          |Real.cos t| * (1 + t ^ 2) + |Real.sin t| * |2 * t| := by
        calc |Real.cos t * (1 + t ^ 2) - Real.sin t * (2 * t)|
            ≤ |Real.cos t * (1 + t ^ 2)| + |Real.sin t * (2 * t)| := abs_sub _ _
          _ = |Real.cos t| * (1 + t ^ 2) + |Real.sin t| * |2 * t| := by
            rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 + t ^ 2 by positivity), abs_mul]
      have hnum : |Real.cos t| * (1 + t ^ 2) + |Real.sin t| * |2 * t| ≤ 2 * (1 + t ^ 2) ^ 2 := by
        have h1 : |Real.cos t| * (1 + t ^ 2) ≤ 1 * (1 + t ^ 2) :=
          mul_le_mul_of_nonneg_right hcos (by positivity)
        have h2 : |Real.sin t| * |2 * t| ≤ 1 * (1 + t ^ 2) :=
          mul_le_mul hsin h2t (abs_nonneg _) zero_le_one
        have h3 : (1 : ℝ) + t ^ 2 ≤ (1 + t ^ 2) ^ 2 := by
          nlinarith [sq_nonneg t]
        linarith
      exact htri.trans hnum
  have hlip : LipschitzWith 2 r31A :=
    lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ by
        rw [(hd t).deriv, ← NNReal.coe_le_coe, coe_nnNorm]
        exact hb t)
  simpa [Real.dist_eq, NNReal.coe_ofNat] using LipschitzWith.dist_le_mul hlip u v

private lemma r31B_lip (u v : ℝ) : |r31B u - r31B v| ≤ 3 * |u - v| := by
  have hd : ∀ t : ℝ, HasDerivAt r31B
      ((Real.cos t * (1 + t ^ 2) ^ 2 - Real.sin t * (2 * (1 + t ^ 2) * (2 * t))) /
        ((1 + t ^ 2) ^ 2) ^ 2) t := fun t ↦ by
    change HasDerivAt (fun s ↦ Real.sin s / (1 + s ^ 2) ^ 2) _ t
    have h1 : HasDerivAt (fun s ↦ 1 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id t).pow 2 |>.const_add 1
    have h2 : HasDerivAt (fun s ↦ (1 + s ^ 2) ^ 2) (2 * (1 + t ^ 2) * (2 * t)) t := by
      simpa [mul_assoc] using h1.fun_pow 2
    exact (Real.hasDerivAt_sin t).div h2 (by positivity)
  have hb : ∀ t : ℝ,
      ‖(Real.cos t * (1 + t ^ 2) ^ 2 - Real.sin t * (2 * (1 + t ^ 2) * (2 * t))) /
        ((1 + t ^ 2) ^ 2) ^ 2‖ ≤ 3 := fun t ↦ by
    rw [Real.norm_eq_abs, abs_div,
      abs_of_pos (show (0 : ℝ) < ((1 + t ^ 2) ^ 2) ^ 2 by positivity),
      div_le_iff₀ (show (0 : ℝ) < ((1 + t ^ 2) ^ 2) ^ 2 by positivity)]
    have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
    have hsin : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
    have h2t : |2 * t| ≤ 1 + t ^ 2 := by
      rw [abs_mul, abs_of_pos two_pos]
      nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    have htri : |Real.cos t * (1 + t ^ 2) ^ 2 - Real.sin t * (2 * (1 + t ^ 2) * (2 * t))| ≤
        |Real.cos t| * (1 + t ^ 2) ^ 2 + |Real.sin t| * (2 * (1 + t ^ 2) * |2 * t|) := by
      calc |Real.cos t * (1 + t ^ 2) ^ 2 - Real.sin t * (2 * (1 + t ^ 2) * (2 * t))|
          ≤ |Real.cos t * (1 + t ^ 2) ^ 2| + |Real.sin t * (2 * (1 + t ^ 2) * (2 * t))| :=
            abs_sub _ _
        _ = |Real.cos t| * (1 + t ^ 2) ^ 2 + |Real.sin t| * (2 * (1 + t ^ 2) * |2 * t|) := by
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < (1 + t ^ 2) ^ 2 by positivity),
            abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * (1 + t ^ 2) by positivity)]
    have hpow : (1 + t ^ 2) ^ 2 ≤ ((1 + t ^ 2) ^ 2) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
      nlinarith
    have hnum : |Real.cos t| * (1 + t ^ 2) ^ 2 + |Real.sin t| * (2 * (1 + t ^ 2) * |2 * t|) ≤
        3 * ((1 + t ^ 2) ^ 2) ^ 2 := by
      have h1 : |Real.cos t| * (1 + t ^ 2) ^ 2 ≤ 1 * (1 + t ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hcos (by positivity)
      have h2 : |Real.sin t| * (2 * (1 + t ^ 2) * |2 * t|) ≤
          1 * (2 * (1 + t ^ 2) * (1 + t ^ 2)) :=
        mul_le_mul hsin (mul_le_mul_of_nonneg_left h2t (by positivity))
          (by positivity) zero_le_one
      have h3 :
          1 * (1 + t ^ 2) ^ 2 + 1 * (2 * (1 + t ^ 2) * (1 + t ^ 2)) = 3 * (1 + t ^ 2) ^ 2 := by
        ring
      linarith
    exact htri.trans hnum
  have hlip : LipschitzWith 3 r31B :=
    lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ by
        rw [(hd t).deriv, ← NNReal.coe_le_coe, coe_nnNorm]
        exact hb t)
  simpa [Real.dist_eq, NNReal.coe_ofNat] using LipschitzWith.dist_le_mul hlip u v

private lemma inv_one_add_sin_sq_lip (u v : ℝ) :
    |(1 + Real.sin u ^ 2)⁻¹ - (1 + Real.sin v ^ 2)⁻¹| ≤ 2 * |u - v| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ (1 + Real.sin s ^ 2)⁻¹)
      (-(2 * Real.sin t * Real.cos t) / (1 + Real.sin t ^ 2) ^ 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ 1 + Real.sin s ^ 2) (2 * Real.sin t * Real.cos t) t := by
      simpa [mul_assoc] using ((Real.hasDerivAt_sin t).pow 2).const_add 1
    exact h1.inv (by positivity)
  have hb : ∀ t : ℝ, ‖-(2 * Real.sin t * Real.cos t) / (1 + Real.sin t ^ 2) ^ 2‖ ≤ 2 := fun t ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (show (0 : ℝ) < (1 + Real.sin t ^ 2) ^ 2 by positivity),
      div_le_iff₀ (show (0 : ℝ) < (1 + Real.sin t ^ 2) ^ 2 by positivity)]
    have h1 : |2 * Real.sin t * Real.cos t| ≤ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      nlinarith [Real.abs_sin_le_one t, Real.abs_cos_le_one t, abs_nonneg (Real.sin t)]
    have h2 : 1 ≤ (1 + Real.sin t ^ 2) ^ 2 := by nlinarith [sq_nonneg (Real.sin t)]
    linarith
  have hlip : LipschitzWith 2 (fun s ↦ (1 + Real.sin s ^ 2)⁻¹) :=
    lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ by
        rw [(hd t).deriv, ← NNReal.coe_le_coe, coe_nnNorm]
        exact hb t)
  simpa [Real.dist_eq, NNReal.coe_ofNat] using LipschitzWith.dist_le_mul hlip u v

private lemma remark31_env_lip (u v : ℝ) :
    |(|Real.tanh u| / (1 + Real.sin u ^ 2)) - (|Real.tanh v| / (1 + Real.sin v ^ 2))| ≤
      3 * |u - v| := by
  have heq : |Real.tanh u| / (1 + Real.sin u ^ 2) - |Real.tanh v| / (1 + Real.sin v ^ 2) =
      (|Real.tanh u| - |Real.tanh v|) * (1 + Real.sin u ^ 2)⁻¹ +
        |Real.tanh v| * ((1 + Real.sin u ^ 2)⁻¹ - (1 + Real.sin v ^ 2)⁻¹) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [heq]
  have h1 : |(|Real.tanh u| - |Real.tanh v|) * (1 + Real.sin u ^ 2)⁻¹| ≤ |u - v| := by
    rw [abs_mul, abs_inv, abs_of_pos (show (0 : ℝ) < 1 + Real.sin u ^ 2 by positivity)]
    have ha : abs (|Real.tanh u| - |Real.tanh v|) ≤ |u - v| :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_tanh_sub_le_r31 u v)
    have hb : (1 + Real.sin u ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [sq_nonneg (Real.sin u)])
    nlinarith [abs_nonneg (u - v), inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + Real.sin u ^ 2)]
  have h2 : abs (|Real.tanh v| * ((1 + Real.sin u ^ 2)⁻¹ - (1 + Real.sin v ^ 2)⁻¹)) ≤
      2 * |u - v| := by
    rw [abs_mul, abs_abs]
    have ha : |Real.tanh v| ≤ 1 := le_of_lt (Real.abs_tanh_lt_one v)
    have hb := inv_one_add_sin_sq_lip u v
    nlinarith [abs_nonneg (Real.tanh v), abs_nonneg (u - v)]
  exact (abs_add_le _ _).trans (by linarith)

private lemma remark31_continuous_E :
    Continuous (Function.uncurry remark31Obj) := by
  have hx : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
  have hy : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd
  have ha : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      Real.sin (p.1 0) / (1 + (p.1 0) ^ 2)) :=
    (Real.continuous_sin.comp hx).div (continuous_const.add (hx.pow 2))
      fun _ ↦ ne_of_gt (by positivity)
  have hb : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      Real.sin (p.1 0) / (1 + (p.1 0) ^ 2) ^ 2) :=
    (Real.continuous_sin.comp hx).div ((continuous_const.add (hx.pow 2)).pow 2)
      fun _ ↦ ne_of_gt (by positivity)
  have hnum : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      -((p.2 0 - Real.sin (p.1 0) / (1 + (p.1 0) ^ 2)) ^ 2)) :=
    ((hy.sub ha).pow 2).neg
  have hden : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      1 + (p.2 0 - Real.sin (p.1 0) / (1 + (p.1 0) ^ 2) ^ 2) ^ 2) :=
    continuous_const.add ((hy.sub hb).pow 2)
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      -((p.2 0 - Real.sin (p.1 0) / (1 + (p.1 0) ^ 2)) ^ 2) /
        (1 + (p.2 0 - Real.sin (p.1 0) / (1 + (p.1 0) ^ 2) ^ 2) ^ 2)) :=
    hnum.div hden fun _ ↦ ne_of_gt (by positivity)
  have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      |Real.tanh (p.1 0)| / (1 + Real.sin (p.1 0) ^ 2)) :=
    (continuous_real_tanh_r31.comp hx).abs.div
      (continuous_const.add ((Real.continuous_sin.comp hx).pow 2))
      fun _ ↦ ne_of_gt (by positivity)
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      -((p.2 0 - Real.sin (p.1 0) / (1 + (p.1 0) ^ 2)) ^ 2) /
        (1 + (p.2 0 - Real.sin (p.1 0) / (1 + (p.1 0) ^ 2) ^ 2) ^ 2) +
      |Real.tanh (p.1 0)| / (1 + Real.sin (p.1 0) ^ 2)) := h1.add h2
  exact hcont

private lemma remark31_cLow_le (x y : EuclideanSpace ℝ (Fin 1)) :
    (-2 : ℝ) ≤ remark31Obj x y := by
  rw [remark31Obj_apply]
  set u := y 0 - r31A (x 0)
  set v := y 0 - r31B (x 0)
  have huv : |u - v| ≤ 1 / 4 := by
    rw [show u - v = -(r31A (x 0) - r31B (x 0)) by dsimp [u, v]; ring, abs_neg]
    exact abs_r31A_sub_r31B_le (x 0)
  have hu_sq : u ^ 2 ≤ 2 * (1 + v ^ 2) := by
    have h1 : (u - v) ^ 2 ≤ 1 / 16 := by nlinarith [sq_abs (u - v), abs_nonneg (u - v)]
    nlinarith [sq_nonneg (u - 2 * v)]
  have hq : u ^ 2 / (1 + v ^ 2) ≤ 2 := (div_le_iff₀ (by positivity)).mpr hu_sq
  have h2 : 0 ≤ |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2) := by positivity
  change (-2 : ℝ) ≤ -u ^ 2 / (1 + v ^ 2) + |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2)
  rw [neg_div]; linarith

private lemma remark31_lip_E (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin 1)) :
    |remark31Obj x₁ y₁ - remark31Obj x₂ y₂| ≤
      21 * (1 + ‖x₁‖ + ‖x₂‖ + ‖y₁‖ + ‖y₂‖) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  rw [remark31Obj_apply, remark31Obj_apply]
  set u₁ := y₁ 0 - r31A (x₁ 0)
  set u₂ := y₂ 0 - r31A (x₂ 0)
  set v₁ := y₁ 0 - r31B (x₁ 0)
  set v₂ := y₂ 0 - r31B (x₂ 0)
  have hsplit : (-u₁ ^ 2 / (1 + v₁ ^ 2) + |Real.tanh (x₁ 0)| / (1 + Real.sin (x₁ 0) ^ 2)) -
      (-u₂ ^ 2 / (1 + v₂ ^ 2) + |Real.tanh (x₂ 0)| / (1 + Real.sin (x₂ 0) ^ 2)) =
      -(u₁ ^ 2 / (1 + v₁ ^ 2) - u₂ ^ 2 / (1 + v₂ ^ 2)) +
        (|Real.tanh (x₁ 0)| / (1 + Real.sin (x₁ 0) ^ 2) -
          |Real.tanh (x₂ 0)| / (1 + Real.sin (x₂ 0) ^ 2)) := by ring
  change |(-u₁ ^ 2 / (1 + v₁ ^ 2) + |Real.tanh (x₁ 0)| / (1 + Real.sin (x₁ 0) ^ 2)) -
      (-u₂ ^ 2 / (1 + v₂ ^ 2) + |Real.tanh (x₂ 0)| / (1 + Real.sin (x₂ 0) ^ 2))| ≤ _
  rw [hsplit]
  have hq_eq : u₁ ^ 2 / (1 + v₁ ^ 2) - u₂ ^ 2 / (1 + v₂ ^ 2) =
      (u₁ - u₂) * ((u₁ + u₂) / (1 + v₁ ^ 2)) +
        (u₂ ^ 2 / (1 + v₂ ^ 2)) * (v₂ - v₁) * ((v₁ + v₂) / (1 + v₁ ^ 2)) := by
    have d1 : 1 + v₁ ^ 2 ≠ 0 := by positivity
    have d2 : 1 + v₂ ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hu1_le : |u₁| ≤ |y₁ 0| + 1 :=
    (abs_sub _ _).trans (by linarith [abs_r31A_le_one (x₁ 0)])
  have hu2_le : |u₂| ≤ |y₂ 0| + 1 :=
    (abs_sub _ _).trans (by linarith [abs_r31A_le_one (x₂ 0)])
  have hv2_le : |v₂| ≤ |y₂ 0| + 1 :=
    (abs_sub _ _).trans (by linarith [abs_r31B_le_one (x₂ 0)])
  have hu_sum : |(u₁ + u₂) / (1 + v₁ ^ 2)| ≤ 2 + |y₁ 0| + |y₂ 0| := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 1 + v₁ ^ 2 by positivity)]
    calc |u₁ + u₂| / (1 + v₁ ^ 2)
        ≤ |u₁ + u₂| := div_le_self (abs_nonneg _) (by linarith [sq_nonneg v₁])
      _ ≤ |u₁| + |u₂| := abs_add_le u₁ u₂
      _ ≤ 2 + |y₁ 0| + |y₂ 0| := by linarith
  have hv_sum : |(v₁ + v₂) / (1 + v₁ ^ 2)| ≤ 2 + |y₂ 0| := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 1 + v₁ ^ 2 by positivity)]
    have h1 : |v₁| / (1 + v₁ ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by
      nlinarith [sq_abs v₁, sq_nonneg (|v₁| - 1)])
    have h2 : |v₂| / (1 + v₁ ^ 2) ≤ |v₂| :=
      div_le_self (abs_nonneg v₂) (by linarith [sq_nonneg v₁])
    calc |v₁ + v₂| / (1 + v₁ ^ 2)
        ≤ (|v₁| + |v₂|) / (1 + v₁ ^ 2) :=
          div_le_div_of_nonneg_right (abs_add_le v₁ v₂) (by positivity)
      _ = |v₁| / (1 + v₁ ^ 2) + |v₂| / (1 + v₁ ^ 2) := add_div _ _ _
      _ ≤ 1 + |v₂| := add_le_add h1 h2
      _ ≤ 2 + |y₂ 0| := by linarith
  have hu2_rat : |u₂ ^ 2 / (1 + v₂ ^ 2)| ≤ 2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have huv2 : |u₂ - v₂| ≤ 1 / 4 := by
      rw [show u₂ - v₂ = -(r31A (x₂ 0) - r31B (x₂ 0)) by dsimp [u₂, v₂]; ring, abs_neg]
      exact abs_r31A_sub_r31B_le (x₂ 0)
    have hsq : (u₂ - v₂) ^ 2 ≤ 1 / 16 := by nlinarith [sq_abs (u₂ - v₂), abs_nonneg (u₂ - v₂)]
    nlinarith [sq_nonneg (u₂ - 2 * v₂)]
  have hu_diff : |u₁ - u₂| ≤ |y₁ 0 - y₂ 0| + 2 * |x₁ 0 - x₂ 0| := by
    rw [show u₁ - u₂ = (y₁ 0 - y₂ 0) - (r31A (x₁ 0) - r31A (x₂ 0)) by dsimp [u₁, u₂]; ring]
    exact (abs_sub _ _).trans (by linarith [r31A_lip (x₁ 0) (x₂ 0)])
  have hv_diff : |v₂ - v₁| ≤ |y₁ 0 - y₂ 0| + 3 * |x₁ 0 - x₂ 0| := by
    rw [show v₂ - v₁ = (y₂ 0 - y₁ 0) - (r31B (x₂ 0) - r31B (x₁ 0)) by dsimp [v₁, v₂]; ring]
    calc |(y₂ 0 - y₁ 0) - (r31B (x₂ 0) - r31B (x₁ 0))|
        ≤ |y₂ 0 - y₁ 0| + |r31B (x₂ 0) - r31B (x₁ 0)| := abs_sub _ _
      _ = |y₁ 0 - y₂ 0| + |r31B (x₁ 0) - r31B (x₂ 0)| := by
        rw [abs_sub_comm, abs_sub_comm (r31B _)]
      _ ≤ |y₁ 0 - y₂ 0| + 3 * |x₁ 0 - x₂ 0| := by linarith [r31B_lip (x₁ 0) (x₂ 0)]
  have hq_bound : |-(u₁ ^ 2 / (1 + v₁ ^ 2) - u₂ ^ 2 / (1 + v₂ ^ 2))| ≤
      (2 + |y₁ 0| + |y₂ 0|) * (|y₁ 0 - y₂ 0| + 2 * |x₁ 0 - x₂ 0|) +
        2 * (2 + |y₂ 0|) * (|y₁ 0 - y₂ 0| + 3 * |x₁ 0 - x₂ 0|) := by
    rw [abs_neg, hq_eq]
    have ha : |(u₁ - u₂) * ((u₁ + u₂) / (1 + v₁ ^ 2))| ≤
        (2 + |y₁ 0| + |y₂ 0|) * (|y₁ 0 - y₂ 0| + 2 * |x₁ 0 - x₂ 0|) := by
      rw [abs_mul]
      exact mul_le_mul hu_diff hu_sum (abs_nonneg _) (by positivity) |>.trans_eq (mul_comm _ _)
    have hb : |(u₂ ^ 2 / (1 + v₂ ^ 2)) * (v₂ - v₁) * ((v₁ + v₂) / (1 + v₁ ^ 2))| ≤
        2 * (2 + |y₂ 0|) * (|y₁ 0 - y₂ 0| + 3 * |x₁ 0 - x₂ 0|) := by
      rw [abs_mul, abs_mul]
      have h12 : |u₂ ^ 2 / (1 + v₂ ^ 2)| * |v₂ - v₁| ≤
          2 * (|y₁ 0 - y₂ 0| + 3 * |x₁ 0 - x₂ 0|) :=
        mul_le_mul hu2_rat hv_diff (abs_nonneg _) (by norm_num)
      have h123 := mul_le_mul h12 hv_sum (abs_nonneg _) (by positivity)
      linarith
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  have hnx : |x₁ 0 - x₂ 0| = ‖x₁ - x₂‖ := by rw [norm_fin1_r31, PiLp.sub_apply]
  have hny : |y₁ 0 - y₂ 0| = ‖y₁ - y₂‖ := by rw [norm_fin1_r31, PiLp.sub_apply]
  have hny1 : |y₁ 0| = ‖y₁‖ := (norm_fin1_r31 y₁).symm
  have hny2 : |y₂ 0| = ‖y₂‖ := (norm_fin1_r31 y₂).symm
  have henv := remark31_env_lip (x₁ 0) (x₂ 0)
  have htri := abs_add_le (-(u₁ ^ 2 / (1 + v₁ ^ 2) - u₂ ^ 2 / (1 + v₂ ^ 2)))
    (|Real.tanh (x₁ 0)| / (1 + Real.sin (x₁ 0) ^ 2) -
      |Real.tanh (x₂ 0)| / (1 + Real.sin (x₂ 0) ^ 2))
  rw [hnx] at henv
  rw [hnx, hny, hny1, hny2] at hq_bound
  set S : ℝ := 1 + ‖x₁‖ + ‖x₂‖ + ‖y₁‖ + ‖y₂‖
  set D : ℝ := ‖x₁ - x₂‖ + ‖y₁ - y₂‖
  have hS1 : 1 ≤ S := by
    dsimp [S]; linarith [norm_nonneg x₁, norm_nonneg x₂, norm_nonneg y₁, norm_nonneg y₂]
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hS_a : 2 + ‖y₁‖ + ‖y₂‖ ≤ 2 * S := by
    dsimp [S]; linarith [norm_nonneg x₁, norm_nonneg x₂, norm_nonneg y₁, norm_nonneg y₂]
  have hD_a : ‖y₁ - y₂‖ + 2 * ‖x₁ - x₂‖ ≤ 2 * D := by
    dsimp [D]; linarith [norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)]
  have hS_b : 2 * (2 + ‖y₂‖) ≤ 4 * S := by
    dsimp [S]; linarith [norm_nonneg x₁, norm_nonneg x₂, norm_nonneg y₁, norm_nonneg y₂]
  have hD_b : ‖y₁ - y₂‖ + 3 * ‖x₁ - x₂‖ ≤ 3 * D := by
    dsimp [D]; linarith [norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)]
  have hA : (2 + ‖y₁‖ + ‖y₂‖) * (‖y₁ - y₂‖ + 2 * ‖x₁ - x₂‖) ≤ 4 * (S * D) := by
    calc (2 + ‖y₁‖ + ‖y₂‖) * (‖y₁ - y₂‖ + 2 * ‖x₁ - x₂‖)
        ≤ (2 * S) * (2 * D) := mul_le_mul hS_a hD_a (by positivity) (by positivity)
      _ = 4 * (S * D) := by ring
  have hB : 2 * (2 + ‖y₂‖) * (‖y₁ - y₂‖ + 3 * ‖x₁ - x₂‖) ≤ 12 * (S * D) := by
    calc 2 * (2 + ‖y₂‖) * (‖y₁ - y₂‖ + 3 * ‖x₁ - x₂‖)
        ≤ (4 * S) * (3 * D) := mul_le_mul hS_b hD_b (by positivity) (by positivity)
      _ = 12 * (S * D) := by ring
  have hC : 3 * ‖x₁ - x₂‖ ≤ 3 * (S * D) := by
    have hxD : ‖x₁ - x₂‖ ≤ D := by dsimp [D]; linarith [norm_nonneg (y₁ - y₂)]
    calc 3 * ‖x₁ - x₂‖ ≤ 3 * (1 * D) := by linarith
      _ ≤ 3 * (S * D) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS1 hD0) (by norm_num)
  have hSD : 0 ≤ S * D := mul_nonneg (by linarith) hD0
  change _ ≤ 21 * S * D
  rw [mul_assoc 21 S D]
  linarith

private lemma remark31_invCont_y (x y : EuclideanSpace ℝ (Fin 1))
    (hy : y ∈ linfClosedBall (remark31YBar x) 1) :
    (1 / 2 : ℝ) * ‖y - remark31YBar x‖ ≤
      |remark31Obj x y - remark31Obj x (remark31YBar x)| ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, remark31Obj_apply, remark31Obj_apply,
    remark31YBar_apply_zero, norm_fin1_r31, PiLp.sub_apply, remark31YBar_apply_zero]
  set u := y 0 - r31A (x 0)
  set v := y 0 - r31B (x 0)
  have hu_le : |u| ≤ 1 := by simpa [u, r31A, remark31YBar_apply_zero] using hy 0
  have huv : |u - v| ≤ 1 / 4 := by
    rw [show u - v = -(r31A (x 0) - r31B (x 0)) by dsimp [u, v]; ring, abs_neg]
    exact abs_r31A_sub_r31B_le (x 0)
  have hv_le : |v| ≤ 5 / 4 := by
    calc |v| = |u - (u - v)| := by ring_nf
      _ ≤ |u| + |u - v| := abs_sub _ _
      _ ≤ 1 + 1 / 4 := add_le_add hu_le huv
      _ = 5 / 4 := by norm_num
  have hden_le : 1 + v ^ 2 ≤ 3 := by nlinarith [sq_abs v, abs_nonneg v]
  have hdiff : (-u ^ 2 / (1 + v ^ 2) + |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2)) -
      (-(0 : ℝ) ^ 2 / (1 + (r31A (x 0) - r31B (x 0)) ^ 2) +
        |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2)) = -(u ^ 2 / (1 + v ^ 2)) := by ring
  change (1 / 2 : ℝ) * |u| ≤
    Real.sqrt |(-u ^ 2 / (1 + v ^ 2) + |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2)) -
      (-(r31A (x 0) - r31A (x 0)) ^ 2 / (1 + (r31A (x 0) - r31B (x 0)) ^ 2) +
        |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2))|
  rw [sub_self, hdiff, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg u) (by positivity))]
  have hsq_le : ((1 / 2 : ℝ) * |u|) ^ 2 ≤ u ^ 2 / (1 + v ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_abs u, sq_nonneg u]
  simpa [Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * |u|)] using Real.sqrt_le_sqrt hsq_le

private lemma remark31_farField_y (x y : EuclideanSpace ℝ (Fin 1))
    (hy : y ∉ linfClosedBall (remark31YBar x) 1) :
    (1 / 3 : ℝ) < remark31Obj x (remark31YBar x) - remark31Obj x y := by
  rw [mem_linfClosedBall_iff] at hy; push Not at hy
  obtain ⟨k, hk⟩ := hy
  have hk0 : k = 0 := Subsingleton.elim k 0
  subst hk0
  rw [remark31YBar_apply_zero] at hk
  rw [remark31Obj_apply, remark31Obj_apply, remark31YBar_apply_zero]
  set u := y 0 - r31A (x 0)
  set v := y 0 - r31B (x 0)
  have hu_gt : 1 < |u| := by simpa [u, r31A] using hk
  have huv : |u - v| ≤ 1 / 4 := by
    rw [show u - v = -(r31A (x 0) - r31B (x 0)) by dsimp [u, v]; ring, abs_neg]
    exact abs_r31A_sub_r31B_le (x 0)
  have hv_le : |v| ≤ (5 / 4 : ℝ) * |u| := by
    calc |v| = |u - (u - v)| := by ring_nf
      _ ≤ |u| + |u - v| := abs_sub _ _
      _ ≤ |u| + 1 / 4 := by linarith
      _ ≤ |u| + (1 / 4 : ℝ) * |u| := by nlinarith
      _ = (5 / 4 : ℝ) * |u| := by ring
  have hv_sq : 1 + v ^ 2 < 3 * u ^ 2 := by
    have hv2 : v ^ 2 ≤ (25 / 16 : ℝ) * u ^ 2 := by
      nlinarith [sq_abs v, sq_abs u, abs_nonneg u, abs_nonneg v]
    have hu2 : 1 < u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
    linarith
  have hdiff : (-(0 : ℝ) ^ 2 / (1 + (r31A (x 0) - r31B (x 0)) ^ 2) +
        |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2)) -
      (-u ^ 2 / (1 + v ^ 2) + |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2)) =
      u ^ 2 / (1 + v ^ 2) := by ring
  change (1 / 3 : ℝ) < (-(r31A (x 0) - r31A (x 0)) ^ 2 / (1 + (r31A (x 0) - r31B (x 0)) ^ 2) +
        |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2)) -
      (-u ^ 2 / (1 + v ^ 2) + |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2))
  rw [sub_self, hdiff, lt_div_iff₀ (by positivity)]
  linarith

private lemma remark31_invCont_x (x : EuclideanSpace ℝ (Fin 1)) (hx : x ∈ linfClosedBall 0 1) :
    (1 / 8 : ℝ) * ‖x - 0‖ ≤
      |remark31Obj x (remark31YBar x) - remark31Obj 0 (remark31YBar 0)| ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, remark31Obj_apply, remark31Obj_apply,
    remark31YBar_apply_zero, remark31YBar_apply_zero, norm_fin1_r31, sub_zero]
  simp only [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, zero_add,
    PiLp.zero_apply, Real.tanh_zero, abs_zero, sub_zero]
  have hx_le : |x 0| ≤ 1 := by simpa using hx 0
  have htan : (1 / 4 : ℝ) * |x 0| ≤ |Real.tanh (x 0)| := abs_tanh_ge_of_abs_le_one_r31 hx_le
  have hden : 1 + Real.sin (x 0) ^ 2 ≤ 2 := by linarith [Real.sin_sq_le_one (x 0)]
  have hval : (1 / 8 : ℝ) * |x 0| ≤ |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [abs_nonneg (x 0)]
  have hsq_le : ((1 / 8 : ℝ) * |x 0|) ^ 2 ≤ |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2) := by
    have hx1 : (1 / 8 : ℝ) * |x 0| ≤ 1 := by linarith
    nlinarith [abs_nonneg (x 0)]
  rw [abs_of_nonneg (by positivity : 0 ≤ |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2))]
  simpa [Real.sqrt_sq (by positivity : 0 ≤ (1 / 8 : ℝ) * |x 0|)] using
    Real.sqrt_le_sqrt hsq_le

private lemma remark31_farField_x (x : EuclideanSpace ℝ (Fin 1)) (hx : x ∉ linfClosedBall 0 1) :
    (1 / 3 : ℝ) < remark31Obj x (remark31YBar x) - remark31Obj 0 (remark31YBar 0) := by
  rw [mem_linfClosedBall_iff] at hx; push Not at hx
  obtain ⟨k, hk⟩ := hx
  have hk0 : k = 0 := Subsingleton.elim k 0
  subst hk0
  simp only [PiLp.zero_apply, sub_zero] at hk
  rw [remark31Obj_apply, remark31Obj_apply,
    remark31YBar_apply_zero, remark31YBar_apply_zero]
  simp only [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, zero_add,
    PiLp.zero_apply, Real.tanh_zero, abs_zero, sub_zero]
  have htanh1 : (3 / 4 : ℝ) < Real.tanh 1 := by
    rw [Real.tanh_eq, lt_div_iff₀ (by positivity)]
    have hmul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith [Real.exp_pos 1]
  have htan_gt : (3 / 4 : ℝ) < |Real.tanh (x 0)| := by
    rcases lt_or_gt_of_ne (show x 0 ≠ 0 by intro h0; rw [h0, abs_zero] at hk; linarith) with
      hneg | hpos
    · have h1 : Real.tanh (x 0) < Real.tanh (-1) :=
        strictMono_real_tanh_r31 (by rw [abs_of_neg hneg] at hk; linarith)
      rw [Real.tanh_neg] at h1
      rw [abs_of_neg (by linarith : Real.tanh (x 0) < 0)]; linarith
    · have h1 : Real.tanh 1 < Real.tanh (x 0) :=
        strictMono_real_tanh_r31 (by rw [abs_of_pos hpos] at hk; linarith)
      rw [abs_of_pos (by linarith : 0 < Real.tanh (x 0))]; linarith
  have hden : 1 + Real.sin (x 0) ^ 2 ≤ 2 := by linarith [Real.sin_sq_le_one (x 0)]
  rw [lt_div_iff₀ (by positivity)]; linarith

/-- `remark31Obj` satisfies all conditions (i)--(vii) of Assumption 1 (`IsMinMaxLandscape`)
with global min-max solution `(0, 0)`, `yBar = remark31YBar`, `cLow = -2`, `cHigh = 1`,
`L = 21`, `cBar1 = 2`, `cBar2 = 1`, `EInf = 1/3`, `eta = 1/2`, `nu = 1/2`, `R0 = 1`,
`EInfStar = 1/3`, and `etaStar = 1/8`. -/
theorem isMinMaxLandscape_remark31Obj :
    IsMinMaxLandscape remark31Obj 0 0 remark31YBar
      (-2) 1 21 2 1 (1 / 3) (1 / 2) (1 / 2) 1 (1 / 3) (1 / 8) where
  continuous_E := remark31_continuous_E
  cLow_le := remark31_cLow_le
  le_cHigh x y := by
    rw [remark31Obj_apply]
    have h1 : -(y 0 - Real.sin (x 0) / (1 + (x 0) ^ 2)) ^ 2 /
        (1 + (y 0 - Real.sin (x 0) / (1 + (x 0) ^ 2) ^ 2) ^ 2) ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))
    have h2 : |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact (le_of_lt (Real.abs_tanh_lt_one (x 0))).trans (by linarith [sq_nonneg (Real.sin (x 0))])
    linarith
  L_pos := by norm_num
  lip_E := remark31_lip_E
  isMax_yBar x y := by
    rw [remark31Obj_apply, remark31Obj_apply, remark31YBar_apply_zero]
    have hnonpos : -(y 0 - Real.sin (x 0) / (1 + (x 0) ^ 2)) ^ 2 /
        (1 + (y 0 - Real.sin (x 0) / (1 + (x 0) ^ 2) ^ 2) ^ 2) ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))
    simp only [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, zero_add]; linarith
  yBar_xStar := by
    ext k; fin_cases k; simp [remark31YBar_apply_zero, Real.sin_zero]
  isMin_xStar x := by
    rw [remark31Obj_apply, remark31Obj_apply, remark31YBar_apply_zero, remark31YBar_apply_zero]
    simp only [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, zero_add,
      PiLp.zero_apply, Real.tanh_zero, abs_zero]
    positivity
  cBar1_pos := by norm_num
  cBar2_pos := by norm_num
  lip_yBar x₁ x₂ := by
    rw [norm_fin1_r31, norm_fin1_r31, PiLp.sub_apply, PiLp.sub_apply,
      remark31YBar_apply_zero, remark31YBar_apply_zero]
    exact r31A_lip (x₁ 0) (x₂ 0)
  norm_yBar_le x := by
    rw [norm_fin1_r31, remark31YBar_apply_zero]
    exact abs_r31A_le_one (x 0)
  EInf_pos := by norm_num
  eta_pos := by norm_num
  nu_pos := by norm_num
  R0_pos := by norm_num
  invCont_y := remark31_invCont_y
  farField_y := remark31_farField_y
  unifMod_y q hq := by
    refine ⟨min 1 q, ⟨lt_min one_pos hq, min_le_left 1 q⟩, fun x y hy ↦ ?_⟩
    rw [remark31Obj_apply, remark31Obj_apply, remark31YBar_apply_zero]
    set u := y 0 - r31A (x 0)
    set v := y 0 - r31B (x 0)
    have hu_le : |u| ≤ min 1 q := by simpa [u, r31A, remark31YBar_apply_zero] using hy 0
    have hdiff : (-u ^ 2 / (1 + v ^ 2) + |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2)) -
        (-(0 : ℝ) ^ 2 / (1 + (r31A (x 0) - r31B (x 0)) ^ 2) +
          |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2)) = -(u ^ 2 / (1 + v ^ 2)) := by ring
    change |(-u ^ 2 / (1 + v ^ 2) + |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2)) -
        (-(r31A (x 0) - r31A (x 0)) ^ 2 / (1 + (r31A (x 0) - r31B (x 0)) ^ 2) +
          |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2))| ≤ q
    rw [sub_self, hdiff, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg u) (by positivity))]
    calc u ^ 2 / (1 + v ^ 2) ≤ u ^ 2 / 1 :=
          div_le_div_of_nonneg_left (sq_nonneg u) one_pos (by linarith [sq_nonneg v])
      _ = |u| * |u| := by rw [div_one, ← sq_abs, sq]
      _ ≤ 1 * q := mul_le_mul (hu_le.trans (min_le_left 1 q)) (hu_le.trans (min_le_right 1 q))
          (abs_nonneg u) zero_le_one
      _ = q := one_mul q
  EInfStar_pos := by norm_num
  etaStar_pos := by norm_num
  invCont_x := remark31_invCont_x
  farField_x := remark31_farField_x
  unifMod_x q hq := by
    refine ⟨min 1 q, ⟨lt_min one_pos hq, min_le_left 1 q⟩, fun x hx ↦ ?_⟩
    rw [remark31Obj_apply, remark31Obj_apply,
      remark31YBar_apply_zero, remark31YBar_apply_zero]
    simp only [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, zero_add,
      PiLp.zero_apply, Real.tanh_zero, abs_zero, sub_zero]
    rw [abs_of_nonneg (by positivity)]
    have h1 : |Real.tanh (x 0)| / (1 + Real.sin (x 0) ^ 2) ≤ |Real.tanh (x 0)| :=
      div_le_self (abs_nonneg _) (by linarith [sq_nonneg (Real.sin (x 0))])
    have htan : |Real.tanh (x 0)| ≤ |x 0| := by
      simpa [Real.tanh_zero] using abs_tanh_sub_le_r31 (x 0) 0
    have hx_le : |x 0| ≤ min 1 q := by simpa using hx 0
    exact h1.trans (htan.trans (hx_le.trans (min_le_right 1 q)))

/-- `remark31Obj` is not convex in `x` (at `y = 0`). -/
theorem not_convexOn_remark31Obj_left :
    ¬ ConvexOn ℝ Set.univ (fun x ↦ remark31Obj x 0) := by
  intro hconv
  let x1 : EuclideanSpace ℝ (Fin 1) := 0
  let x2 : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 (0 : Fin 1) (2 * Real.pi)
  have hmid := hconv.2 (Set.mem_univ x1) (Set.mem_univ x2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have h0_mid : ((1 / 2 : ℝ) • x1 + (1 / 2 : ℝ) • x2) 0 = Real.pi := by simp [x1, x2]
  have h0_x1 : x1 0 = 0 := rfl
  have h0_x2 : x2 0 = 2 * Real.pi := by simp [x2]
  have hsin2pi : Real.sin (2 * Real.pi) = 0 := by simp
  simp only [remark31Obj_apply, PiLp.zero_apply, h0_mid, h0_x1, h0_x2, Real.sin_zero,
    Real.sin_pi, hsin2pi, Real.tanh_zero, zero_div, sub_zero, zero_pow two_ne_zero,
    neg_zero, abs_zero, add_zero, zero_add, div_one, smul_eq_mul] at hmid
  have hpi_gt : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  have htpi : (3 / 4 : ℝ) < Real.tanh Real.pi := by
    have ht1 : (3 / 4 : ℝ) < Real.tanh 1 := by
      rw [Real.tanh_eq, lt_div_iff₀ (by positivity)]
      have hmul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
      have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith [Real.exp_pos 1]
    exact ht1.trans (strictMono_real_tanh_r31 hpi_gt)
  have ht2pi_pos : 0 < Real.tanh (2 * Real.pi) := by
    rw [← Real.tanh_zero]; exact strictMono_real_tanh_r31 (by positivity)
  rw [abs_of_pos (by linarith : 0 < Real.tanh Real.pi), abs_of_pos ht2pi_pos] at hmid
  linarith [Real.tanh_lt_one (2 * Real.pi)]

/-- `remark31Obj` is not concave in `y` (at `x = 0`). -/
theorem not_concaveOn_remark31Obj_right :
    ¬ ConcaveOn ℝ Set.univ (fun y ↦ remark31Obj 0 y) := by
  intro hconc
  let y1 : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 (0 : Fin 1) (1 : ℝ)
  let y2 : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 (0 : Fin 1) (3 : ℝ)
  have hmid := hconc.2 (Set.mem_univ y1) (Set.mem_univ y2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have h0_mid : ((1 / 2 : ℝ) • y1 + (1 / 2 : ℝ) • y2) 0 = 2 := by simp [y1, y2]; norm_num
  have h0_y1 : y1 0 = 1 := by simp [y1]
  have h0_y2 : y2 0 = 3 := by simp [y2]
  simp only [remark31Obj_apply, PiLp.zero_apply, h0_mid, h0_y1, h0_y2, Real.sin_zero,
    Real.tanh_zero, zero_div, sub_zero, abs_zero, add_zero, smul_eq_mul] at hmid
  norm_num at hmid

/-- `remark31Obj` is not differentiable in `x` at `0` (with `y = 0`). -/
theorem not_differentiableAt_remark31Obj_left :
    ¬ DifferentiableAt ℝ (fun x ↦ remark31Obj x 0) 0 := by
  intro hdiff
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (PiLp.single 2 (0 : Fin 1) (1 : ℝ))
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ remark31Obj (e t) 0) 0 :=
    (show DifferentiableAt ℝ (fun x ↦ remark31Obj x 0) (e 0) by
      rwa [map_zero e]).comp 0 e.differentiableAt
  let smoothPart : ℝ → ℝ := fun t ↦
    -(r31A t) ^ 2 / (1 + (r31B t) ^ 2)
  have hfun : (fun t : ℝ ↦ remark31Obj (e t) 0) =
      fun t : ℝ ↦ smoothPart t + |Real.tanh t| / (1 + Real.sin t ^ 2) := by
    ext t; have het : (e t) 0 = t := by simp [e]
    simp only [remark31Obj_apply, PiLp.zero_apply, het, zero_sub, neg_sq, smoothPart, r31A, r31B]
  rw [hfun] at hcomp
  have ha_diff : DifferentiableAt ℝ r31A 0 :=
    Real.differentiableAt_sin.div ((differentiableAt_const _).add ((differentiableAt_id).pow 2))
      (by positivity)
  have hb_diff : DifferentiableAt ℝ r31B 0 :=
    Real.differentiableAt_sin.div
      (((differentiableAt_const _).add ((differentiableAt_id).pow 2)).pow 2) (by positivity)
  have hsmooth : DifferentiableAt ℝ smoothPart 0 :=
    ((ha_diff.fun_pow 2).neg).div ((differentiableAt_const _).add (hb_diff.fun_pow 2))
      (by positivity)
  have hquot_diff : DifferentiableAt ℝ (fun t : ℝ ↦ |Real.tanh t| / (1 + Real.sin t ^ 2)) 0 := by
    have hsub := hcomp.sub hsmooth
    have hEq : (fun t : ℝ ↦ |Real.tanh t| / (1 + Real.sin t ^ 2)) =
        (fun t : ℝ ↦ smoothPart t + |Real.tanh t| / (1 + Real.sin t ^ 2)) - smoothPart := by
      ext t; simp
    rwa [hEq]
  have hden_diff : DifferentiableAt ℝ (fun t : ℝ ↦ 1 + Real.sin t ^ 2) 0 :=
    (differentiableAt_const _).add (Real.differentiableAt_sin.fun_pow 2)
  have habs_diff : DifferentiableAt ℝ (fun t : ℝ ↦ |Real.tanh t|) 0 := by
    have hmul := hquot_diff.mul hden_diff
    have hEq : (fun t : ℝ ↦ |Real.tanh t|) =
        fun t : ℝ ↦ (|Real.tanh t| / (1 + Real.sin t ^ 2)) * (1 + Real.sin t ^ 2) := by
      ext t; field_simp [show (1 + Real.sin t ^ 2) ≠ 0 by positivity]
    rwa [hEq]
  have hd0 : HasDerivAt Real.tanh 1 0 := by simpa [Real.cosh_zero] using hasDerivAt_real_tanh_r31 0
  have hsub_pos : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_gt ht
  have hsub_neg : Iio (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_lt ht
  have hlim_pos : Tendsto (fun t : ℝ ↦ (|Real.tanh t| - |Real.tanh 0|) / t)
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hEq : (fun t : ℝ ↦ (|Real.tanh t| - |Real.tanh 0|) / t) =ᶠ[nhdsWithin 0 (Ioi 0)]
        fun t : ℝ ↦ (Real.tanh t - Real.tanh 0) / t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htp : 0 < Real.tanh t := by
        rw [← Real.tanh_zero]; exact strictMono_real_tanh_r31 ht
      simp [Real.tanh_zero, abs_of_pos htp]
    have hs : Tendsto (fun t : ℝ ↦ (Real.tanh t - Real.tanh 0) / t)
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hd0).mono_left (nhdsWithin_mono 0 hsub_pos)
      simpa [div_eq_inv_mul] using h0
    exact hs.congr' hEq.symm
  have hlim_neg : Tendsto (fun t : ℝ ↦ (|Real.tanh t| - |Real.tanh 0|) / t)
      (nhdsWithin 0 (Iio 0)) (nhds (-1)) := by
    have hEq : (fun t : ℝ ↦ (|Real.tanh t| - |Real.tanh 0|) / t) =ᶠ[nhdsWithin 0 (Iio 0)]
        fun t : ℝ ↦ -((Real.tanh t - Real.tanh 0) / t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htn : Real.tanh t < 0 := by
        rw [← Real.tanh_zero]; exact strictMono_real_tanh_r31 ht
      simp [Real.tanh_zero, abs_of_neg htn, neg_div]
    have hs : Tendsto (fun t : ℝ ↦ -((Real.tanh t - Real.tanh 0) / t))
        (nhdsWithin 0 (Iio 0)) (nhds (-1)) := by
      have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hd0).mono_left (nhdsWithin_mono 0 hsub_neg)
      simpa [div_eq_inv_mul] using h0.neg
    exact hs.congr' hEq.symm
  have hd_pos : Tendsto (fun t : ℝ ↦ (|Real.tanh t| - |Real.tanh 0|) / t)
      (nhdsWithin 0 (Ioi 0)) (nhds (deriv (fun t : ℝ ↦ |Real.tanh t|) 0)) := by
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp habs_diff.hasDerivAt).mono_left
      (nhdsWithin_mono 0 hsub_pos)
    simpa [div_eq_inv_mul] using hs
  have hd_neg : Tendsto (fun t : ℝ ↦ (|Real.tanh t| - |Real.tanh 0|) / t)
      (nhdsWithin 0 (Iio 0)) (nhds (deriv (fun t : ℝ ↦ |Real.tanh t|) 0)) := by
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp habs_diff.hasDerivAt).mono_left
      (nhdsWithin_mono 0 hsub_neg)
    simpa [div_eq_inv_mul] using hs
  linarith [tendsto_nhds_unique hd_pos hlim_pos, tendsto_nhds_unique hd_neg hlim_neg]

end Remark31

end Papers.arxiv_2407_17373

end
