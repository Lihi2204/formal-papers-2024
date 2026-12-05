module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ada Šadl Praprotnik, Aleš Vavpetič, Emil
   Žagar, "Optimal one-sided approximants of circular arc", arXiv:2401.09129v1,
   https://arxiv.org/abs/2401.09129, DOI: https://doi.org/10.1016/j.cagd.2024.102401. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09129.QuarticG2

/-!
# Optimal Inner Quartic $G^1$ Circular Arc Approximants

This module formalizes Subsection 7.1 (`\label{sec:G41}`, lines 619–648) of Ada Šadl Praprotnik,
Aleš Vavpetič, and Emil Žagar, *Optimal one-sided approximants of circular arc*
(`arXiv:2401.09129v1`) on top of `Papers.arxiv_2401_09129.QuarticG2`:

1. **Optimal inner quartic $G^1$ parameters and coincidence with $G^2$**: explicit parameters
   `Papers.arxiv_2401_09129.quarticG1InnerXi` ($\xi^\lor$) and
   `Papers.arxiv_2401_09129.quarticG1InnerEta` ($\eta^\lor$), exact coincidence `(quarticG1InnerXi
   φ, quarticG1InnerEta φ) = (quarticG2InnerXi φ, quarticG2InnerEta φ)` across all $0 < \varphi \le
   \pi / 2$, $G^2$ circular arc continuity, vanishing center error $\psi(0, \xi^\lor, \eta^\lor) =
   0$ and boundary second derivative $\psi''(1, \xi^\lor, \eta^\lor) = 0$, exact leading
   coefficient, exact `maxSimplifiedError`, `maxRadialError`, and `arcHausdorffDist`, and the global
   uniform upper bound `maxSimplifiedError ≤ 27 * (2 - √3) ^ 2 / 1024` (attained at $\varphi = \pi /
   2$).
2. **Global unique optimality across all inner quartic $G^1$ approximants**: strict global
   optimality of `(quarticG1InnerXi φ, quarticG1InnerEta φ)` across all $0 < \varphi \le \pi / 2$
   with respect to `maxSimplifiedError`, `maxRadialError`, and `arcHausdorffDist` — both in
   $(\xi, \eta)$ with $\xi > 0$ and at the curve level over all abscissa-symmetric
   degree-at-most-$4$ $G^1$ inner circular arc approximants.

## Main declarations

- Optimal inner quartic $G^1$ parameters and $G^2$ coincidence:
  `Papers.arxiv_2401_09129.quarticG1InnerXi`, `Papers.arxiv_2401_09129.quarticG1InnerEta`,
  `Papers.arxiv_2401_09129.quarticG1InnerXi_pi_div_two`,
  `Papers.arxiv_2401_09129.quarticG1InnerEta_pi_div_two`,
  `Papers.arxiv_2401_09129.quarticG1InnerXi_eq_quarticG2InnerXi`,
  `Papers.arxiv_2401_09129.quarticG1InnerEta_eq_quarticG2InnerEta`,
  `Papers.arxiv_2401_09129.quarticG1InnerXi_pos`,
  `Papers.arxiv_2401_09129.quarticG1InnerEta_pos`,
  `Papers.arxiv_2401_09129.isG2ArcApprox_quarticG1Inner`,
  `Papers.arxiv_2401_09129.isInnerApprox_quarticG1Inner`.
- Radial error profile, boundary/center evaluations, leading coefficient, and uniform bounds:
  `Papers.arxiv_2401_09129.simplifiedRadialError_quarticG1Inner`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_quarticG1Inner_zero`,
  `Papers.arxiv_2401_09129.iteratedDeriv_two_simplifiedRadialError_quarticG1Inner_one`,
  `Papers.arxiv_2401_09129.quarticG1CoeffA2_quarticG1Inner_sq`,
  `Papers.arxiv_2401_09129.quarticG1CoeffA2_quarticG1Inner`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_quarticG1Inner`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_quarticG1Inner_pi_div_two`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_quarticG1Inner_le`,
  `Papers.arxiv_2401_09129.maxRadialError_quarticG1Inner`,
  `Papers.arxiv_2401_09129.arcHausdorffDist_quarticG1Inner`.
- Global unique optimality:
  `Papers.arxiv_2401_09129.quarticG1Inner_strictly_optimal_simplified`,
  `Papers.arxiv_2401_09129.quarticG1Inner_strictly_optimal_radial`,
  `Papers.arxiv_2401_09129.quarticG1Inner_strictly_optimal_hausdorff`,
  `Papers.arxiv_2401_09129.quarticG1Inner_unique_optimal_curve`.

## Source correspondence

- `\label{sec:G41}` (Subsection 7.1, lines 619–648, building on `\label{subsec:G24_inner}`):
  - Explicit parameters $(\xi^\lor, \eta^\lor)$, coincidence with the optimal inner quartic $G^2$
    approximant, $\psi(0, \xi^\lor, \eta^\lor) = 0$, $\psi''(1, \xi^\lor, \eta^\lor) = 0$, leading
    coefficient, exact uniform simplified error, and global bound $\frac{27(2 - \sqrt{3})^2}{1024}$
    (lines 620–631, 638):
    `Papers.arxiv_2401_09129.quarticG1InnerXi`, `Papers.arxiv_2401_09129.quarticG1InnerEta`,
    `Papers.arxiv_2401_09129.quarticG1InnerXi_eq_quarticG2InnerXi`,
    `Papers.arxiv_2401_09129.quarticG1InnerEta_eq_quarticG2InnerEta`,
    `Papers.arxiv_2401_09129.isG2ArcApprox_quarticG1Inner`,
    `Papers.arxiv_2401_09129.simplifiedRadialError_quarticG1Inner_zero`,
    `Papers.arxiv_2401_09129.iteratedDeriv_two_simplifiedRadialError_quarticG1Inner_one`,
    `Papers.arxiv_2401_09129.quarticG1CoeffA2_quarticG1Inner`,
    `Papers.arxiv_2401_09129.maxSimplifiedError_quarticG1Inner`,
    `Papers.arxiv_2401_09129.maxSimplifiedError_quarticG1Inner_le`.
  - Strict global optimality among all inner quartic $G^1$ circular arc approximants across
    $0 < \varphi \le \pi / 2$ (lines 632–648):
    `Papers.arxiv_2401_09129.quarticG1Inner_strictly_optimal_simplified`,
    `Papers.arxiv_2401_09129.quarticG1Inner_strictly_optimal_radial`,
    `Papers.arxiv_2401_09129.quarticG1Inner_strictly_optimal_hausdorff`,
    `Papers.arxiv_2401_09129.quarticG1Inner_unique_optimal_curve`.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2401_09129

/-! ### 1. Optimal inner quartic $G^1$ parameters, $G^2$ coincidence, and error bounds -/

section QuarticG1InnerParams

/-- Optimal inner quartic $G^1$ tangent-length parameter
$$\xi^\lor(\varphi) =
\frac{\cos\varphi\,(1 - \cos^2\varphi) +
(1 - \cos\varphi)^2\sqrt{3 + 4\cos\varphi + \cos^2\varphi}}{2\sqrt{1 - \cos^2\varphi}}.$$ -/
noncomputable def quarticG1InnerXi (φ : ℝ) : ℝ :=
  (Real.cos φ * (1 - Real.cos φ ^ 2) +
    (1 - Real.cos φ) ^ 2 * √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) /
    (2 * √(1 - Real.cos φ ^ 2))

lemma quarticG1InnerXi_def (φ : ℝ) :
    quarticG1InnerXi φ =
      (Real.cos φ * (1 - Real.cos φ ^ 2) +
        (1 - Real.cos φ) ^ 2 * √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) /
        (2 * √(1 - Real.cos φ ^ 2)) := by rfl

/-- Optimal inner quartic $G^1$ middle control-point abscissa
$$\eta^\lor(\varphi) =
\frac{8 - 7\cos\varphi + 2\cos^3\varphi -
2(1 - \cos\varphi)^2\sqrt{3 + 4\cos\varphi + \cos^2\varphi}}{3}.$$ -/
noncomputable def quarticG1InnerEta (φ : ℝ) : ℝ :=
  (8 - 7 * Real.cos φ + 2 * Real.cos φ ^ 3 -
    2 * (1 - Real.cos φ) ^ 2 * √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) / 3

lemma quarticG1InnerEta_def (φ : ℝ) :
    quarticG1InnerEta φ =
      (8 - 7 * Real.cos φ + 2 * Real.cos φ ^ 3 -
        2 * (1 - Real.cos φ) ^ 2 * √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) / 3 := by rfl

/-- For all $0 < \varphi \le \pi / 2$, the optimal inner quartic $G^1$ parameter
`quarticG1InnerXi φ` coincides with the optimal inner quartic $G^2$ parameter
`quarticG2InnerXi φ`. -/
theorem quarticG1InnerXi_eq_quarticG2InnerXi {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    quarticG1InnerXi φ = quarticG2InnerXi φ := by
  set c := Real.cos φ
  have hc₀ : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩
  have hc₁ : c < 1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc2_pos : 0 < 1 - c ^ 2 := one_sub_cos_sq_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs_pos : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr hc2_pos
  have hs_sq : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hc2_pos.le
  have hs1m_sq : √(1 - c) ^ 2 = 1 - c := Real.sq_sqrt (by linarith)
  rw [quarticG1InnerXi_def, quarticG2InnerXi_def, quarticG2Beta3_def]
  change (c * (1 - c ^ 2) + (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2)) / (2 * √(1 - c ^ 2)) =
    (c * √(1 - c ^ 2) + √(3 - 8 * c + 6 * c ^ 2 - c ^ 4)) / 2
  rw [div_eq_div_iff (by positivity) (by norm_num),
    sqrt_three_add_four_mul_eq (by linarith), sqrt_radicand_beta_sub_eq hc₁.le]
  calc (c * (1 - c ^ 2) + (1 - c) ^ 2 * (√(1 + c) * √(3 + c))) * 2
      = 2 * c * √(1 - c ^ 2) ^ 2 +
          2 * (1 - c) * √(1 - c) ^ 2 * (√(1 + c) * √(3 + c)) := by
          rw [hs_sq, hs1m_sq]; ring
    _ = 2 * c * √(1 - c ^ 2) ^ 2 +
          2 * ((1 - c) * √(1 - c) * √(3 + c)) * (√(1 - c) * √(1 + c)) := by ring
    _ = (c * √(1 - c ^ 2) + (1 - c) * √(1 - c) * √(3 + c)) * (2 * √(1 - c ^ 2)) := by
          rw [← sqrt_one_sub_sq_eq hc₁.le]; ring

/-- The optimal inner quartic $G^1$ parameter `quarticG1InnerEta φ` coincides identically with the
optimal inner quartic $G^2$ parameter `quarticG2InnerEta φ`. -/
theorem quarticG1InnerEta_eq_quarticG2InnerEta (φ : ℝ) :
    quarticG1InnerEta φ = quarticG2InnerEta φ := by
  rw [quarticG1InnerEta_def, quarticG2InnerEta_def]

/-- Semicircle evaluation $\xi^\lor(\pi / 2) = \sqrt{3} / 2$. -/
@[simp, grind =] theorem quarticG1InnerXi_pi_div_two :
    quarticG1InnerXi (Real.pi / 2) = √3 / 2 := by
  rw [quarticG1InnerXi_eq_quarticG2InnerXi (by positivity) le_rfl, quarticG2InnerXi_pi_div_two]

/-- Semicircle evaluation $\eta^\lor(\pi / 2) = \frac{2}{3}(4 - \sqrt{3})$. -/
@[simp, grind =] theorem quarticG1InnerEta_pi_div_two :
    quarticG1InnerEta (Real.pi / 2) = (2 / 3) * (4 - √3) := by
  rw [quarticG1InnerEta_eq_quarticG2InnerEta, quarticG2InnerEta_pi_div_two]

/-- Strict positivity $\xi^\lor(\varphi) > 0$ for all $0 < \varphi \le \pi / 2$. -/
theorem quarticG1InnerXi_pos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < quarticG1InnerXi φ := by
  rw [quarticG1InnerXi_eq_quarticG2InnerXi hφ₀ hφ₁]
  exact quarticG2InnerXi_pos hφ₀ hφ₁

/-- Strict positivity $\eta^\lor(\varphi) > 0$ for all $0 < \varphi \le \pi / 2$. -/
theorem quarticG1InnerEta_pos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < quarticG1InnerEta φ := by
  rw [quarticG1InnerEta_eq_quarticG2InnerEta]
  exact quarticG2InnerEta_pos hφ₀ hφ₁

/-- For all $0 < \varphi \le \pi / 2$, the optimal inner quartic $G^1$ curve satisfies $G^2$
circular arc continuity. -/
theorem isG2ArcApprox_quarticG1Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    IsG2ArcApprox φ (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)) := by
  rw [quarticG1InnerXi_eq_quarticG2InnerXi hφ₀ hφ₁, quarticG1InnerEta_eq_quarticG2InnerEta]
  exact isG2ArcApprox_quarticG2Inner hφ₀ hφ₁

/-- For all $0 < \varphi \le \pi / 2$, the optimal inner quartic $G^1$ curve is an inner
approximant of the unit circular arc. -/
theorem isInnerApprox_quarticG1Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    IsInnerApprox (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)) := by
  rw [quarticG1InnerXi_eq_quarticG2InnerXi hφ₀ hφ₁, quarticG1InnerEta_eq_quarticG2InnerEta]
  exact isInnerApprox_quarticG2Inner hφ₀ hφ₁

/-- Exact degree-eight profile representation of the simplified radial error of the optimal inner
quartic $G^1$ curve across all $0 < \varphi \le \pi / 2$. -/
theorem simplifiedRadialError_quarticG1Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (t : ℝ) :
    simplifiedRadialError (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)) t =
      -(1 / 4) * (1 - Real.cos φ) ^ 4 *
        (2 + Real.cos φ - √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) ^ 2 *
        quarticInnerProfile t := by
  rw [quarticG1InnerXi_eq_quarticG2InnerXi hφ₀ hφ₁, quarticG1InnerEta_eq_quarticG2InnerEta]
  exact simplifiedRadialError_quarticG2Inner hφ₀ hφ₁ t

/-- At $t = 0$, the simplified radial error of the optimal inner quartic $G^1$ curve vanishes for
all $0 < \varphi \le \pi / 2$. -/
theorem simplifiedRadialError_quarticG1Inner_zero {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    simplifiedRadialError (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)) 0 = 0 := by
  rw [simplifiedRadialError_quarticG1Inner hφ₀ hφ₁, quarticInnerProfile_def]
  ring

/-- At $t = 1$, the second derivative of the simplified radial error of the optimal inner quartic
$G^1$ curve vanishes for all $0 < \varphi \le \pi / 2$. -/
theorem iteratedDeriv_two_simplifiedRadialError_quarticG1Inner_one {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    deriv (deriv (simplifiedRadialError
      (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)))) 1 = 0 := by
  rw [iteratedDeriv_two_simplifiedRadialError_quarticG1Curve_one,
    quarticG1InnerXi_eq_quarticG2InnerXi hφ₀ hφ₁, quarticG1InnerEta_eq_quarticG2InnerEta]
  rcases eq_or_lt_of_le hφ₁ with rfl | hlt
  · rw [quarticG2InnerXi_pi_div_two, Real.cos_pi_div_two]
    linear_combination 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  · rw [quarticG2InnerEta_eq_quarticG2Eta hφ₀ hlt]
    exact quarticG2_curvature_rel
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne' _

private lemma sqrt_one_sub_cos_sq_eq_sin {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    √(1 - Real.cos φ ^ 2) = Real.sin φ := by
  have h1 : 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 := by linear_combination -Real.sin_sq_add_cos_sq φ
  rw [h1, Real.sqrt_sq (Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])).le]

private lemma quarticG1ToUV_quarticG1Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    quarticG1ToUV φ (quarticG1InnerXi φ) (quarticG1InnerEta φ) =
      (3 * Real.cos φ + 4 * (1 - Real.cos φ) ^ 2 *
        (2 + Real.cos φ - √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)),
        8 - 5 * Real.cos φ) := by
  have hs_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])
  have hs_ne : Real.sin φ ≠ 0 := hs_pos.ne'
  rw [quarticG1ToUV_def, quarticG1InnerXi_def, quarticG1InnerEta_def,
    sqrt_one_sub_cos_sq_eq_sin hφ₀ hφ₁]
  ext <;> · field_simp [hs_ne]; ring

/-- Squared-factor formula for the leading biquadratic coefficient $a_2(\cos\varphi, \xi^\lor,
\eta^\lor)$ across all $0 < \varphi \le \pi / 2$. -/
theorem quarticG1CoeffA2_quarticG1Inner_sq {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    quarticG1CoeffA2 (Real.cos φ) (quarticG1InnerXi φ) (quarticG1InnerEta φ) =
      (1 / 4) * (1 - Real.cos φ) ^ 4 *
        (2 + Real.cos φ - √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) ^ 2 := by
  have huv := congrArg Prod.fst (quarticG1ToUV_quarticG1Inner hφ₀ hφ₁)
  rw [quarticG1ToUV_fst] at huv
  rw [quarticG1CoeffA2_cos hφ₀.le (by linarith [Real.pi_pos]), huv]
  ring

/-- Expanded formula for the leading biquadratic coefficient
$a_2(\cos\varphi, \xi^\lor, \eta^\lor)$ across all $0 < \varphi \le \pi / 2$. -/
theorem quarticG1CoeffA2_quarticG1Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    quarticG1CoeffA2 (Real.cos φ) (quarticG1InnerXi φ) (quarticG1InnerEta φ) =
      (1 / 4) * (1 - Real.cos φ) ^ 4 *
        (7 + 8 * Real.cos φ + 2 * Real.cos φ ^ 2 -
          2 * (2 + Real.cos φ) * √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) := by
  rw [quarticG1CoeffA2_quarticG1Inner_sq hφ₀ hφ₁]
  set c := Real.cos φ
  have hc₀ : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩
  have hsq : √(3 + 4 * c + c ^ 2) ^ 2 = 3 + 4 * c + c ^ 2 := Real.sq_sqrt (by positivity)
  linear_combination (1 / 4) * (1 - c) ^ 4 * hsq

/-- Exact uniform simplified radial error of the optimal inner quartic $G^1$ approximant across all
$0 < \varphi \le \pi / 2$. -/
theorem maxSimplifiedError_quarticG1Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    maxSimplifiedError (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)) =
      (27 / 1024) * (1 - Real.cos φ) ^ 4 *
        ((2 + Real.cos φ) - √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) ^ 2 := by
  rw [quarticG1InnerXi_eq_quarticG2InnerXi hφ₀ hφ₁, quarticG1InnerEta_eq_quarticG2InnerEta,
    maxSimplifiedError_quarticG2Inner hφ₀ hφ₁]

/-- At the semicircle half-angle $\varphi = \pi / 2$, the optimal inner quartic $G^1$ simplified
radial error equals $\frac{27(2 - \sqrt{3})^2}{1024}$. -/
theorem maxSimplifiedError_quarticG1Inner_pi_div_two :
    maxSimplifiedError
      (quarticG1Curve (Real.pi / 2) (quarticG1InnerXi (Real.pi / 2))
        (quarticG1InnerEta (Real.pi / 2))) =
      27 * (2 - √3) ^ 2 / 1024 := by
  rw [maxSimplifiedError_quarticG1Inner (by positivity) le_rfl, Real.cos_pi_div_two]
  ring_nf

private lemma two_add_sub_sqrt_pos {c : ℝ} (hc₀ : 0 ≤ c) :
    0 < 2 + c - √(3 + 4 * c + c ^ 2) := by
  rw [sqrt_three_add_four_mul_eq (by linarith)]
  exact sub_pos.mpr (two_add_gt_sqrt_prod (by linarith))

private lemma two_add_sub_sqrt_le_two_sub_sqrt_three {c : ℝ} (hc₀ : 0 ≤ c) :
    2 + c - √(3 + 4 * c + c ^ 2) ≤ 2 - √3 := by
  have hsqc : √(3 + 4 * c + c ^ 2) ^ 2 = 3 + 4 * c + c ^ 2 := Real.sq_sqrt (by positivity)
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hconj_c : (2 + c - √(3 + 4 * c + c ^ 2)) * (2 + c + √(3 + 4 * c + c ^ 2)) = 1 := by
    linear_combination -hsqc
  have hconj_3 : (2 - √3) * (2 + √3) = 1 := by linear_combination -hsq3
  have hsqrt_le : √3 ≤ √(3 + 4 * c + c ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
  have hsum_pos : 0 < 2 + √3 := by positivity
  have hdiff_pos : 0 < 2 + c - √(3 + 4 * c + c ^ 2) := two_add_sub_sqrt_pos hc₀
  have hmul_le : (2 + c - √(3 + 4 * c + c ^ 2)) * (2 + √3) ≤ (2 - √3) * (2 + √3) := by
    calc (2 + c - √(3 + 4 * c + c ^ 2)) * (2 + √3)
        ≤ (2 + c - √(3 + 4 * c + c ^ 2)) * (2 + c + √(3 + 4 * c + c ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hdiff_pos.le
      _ = 1 := hconj_c
      _ = (2 - √3) * (2 + √3) := hconj_3.symm
  exact le_of_mul_le_mul_right hmul_le hsum_pos

/-- Global uniform upper bound on `maxSimplifiedError` of the optimal inner quartic $G^1$
approximant across all $0 < \varphi \le \pi / 2$. -/
theorem maxSimplifiedError_quarticG1Inner_le {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    maxSimplifiedError (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)) ≤
      27 * (2 - √3) ^ 2 / 1024 := by
  rw [maxSimplifiedError_quarticG1Inner hφ₀ hφ₁]
  set c := Real.cos φ
  have hc₀ : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩
  have hc₁ : c < 1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have hpow : (1 - c) ^ 4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hdiff_pos : 0 ≤ 2 + c - √(3 + 4 * c + c ^ 2) := (two_add_sub_sqrt_pos hc₀).le
  have hdiff_le : 2 + c - √(3 + 4 * c + c ^ 2) ≤ 2 - √3 :=
    two_add_sub_sqrt_le_two_sub_sqrt_three hc₀
  have hsq_le : (2 + c - √(3 + 4 * c + c ^ 2)) ^ 2 ≤ (2 - √3) ^ 2 :=
    pow_le_pow_left₀ hdiff_pos hdiff_le 2
  have hprod_le : (1 - c) ^ 4 * (2 + c - √(3 + 4 * c + c ^ 2)) ^ 2 ≤ 1 * (2 - √3) ^ 2 :=
    mul_le_mul hpow hsq_le (sq_nonneg _) zero_le_one
  linarith

/-- Exact uniform radial error of the optimal inner quartic $G^1$ approximant across all
$0 < \varphi \le \pi / 2$. -/
theorem maxRadialError_quarticG1Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    maxRadialError (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)) =
      1 - √(1 - (27 / 1024) * (1 - Real.cos φ) ^ 4 *
        ((2 + Real.cos φ) - √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) ^ 2) := by
  rw [quarticG1InnerXi_eq_quarticG2InnerXi hφ₀ hφ₁, quarticG1InnerEta_eq_quarticG2InnerEta,
    maxRadialError_quarticG2Inner hφ₀ hφ₁]

/-- Exact Hausdorff distance coincidence for the optimal inner quartic $G^1$ approximant across all
$0 < \varphi \le \pi / 2$. -/
theorem arcHausdorffDist_quarticG1Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    arcHausdorffDist φ (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)) =
      maxRadialError (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)) := by
  rw [quarticG1InnerXi_eq_quarticG2InnerXi hφ₀ hφ₁, quarticG1InnerEta_eq_quarticG2InnerEta,
    arcHausdorffDist_quarticG2Inner hφ₀ hφ₁]

end QuarticG1InnerParams

/-! ### 2. Global unique optimality across all inner quartic $G^1$ approximants -/

section QuarticG1InnerOptimality

private lemma four_mul_two_sub_sqrt_three_lt : 4 * (2 - √3) < 11 / 10 := by
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ √3 := Real.sqrt_nonneg 3
  nlinarith

private lemma deriv_two_quarticG1PsiUV_taylor_inner {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (uv vv du dv : ℝ) :
    8 * (1 - Real.cos φ ^ 2) *
        (deriv (deriv (quarticG1PsiUV φ (uv - du) (vv - dv))) 1 -
          deriv (deriv (quarticG1PsiUV φ uv vv)) 1) =
      (dv - du) ^ 2 +
        2 * ((vv - uv) - 4 * Real.cos φ * (1 - Real.cos φ ^ 2)) * du -
        2 * ((vv - uv) + 4 * Real.cos φ * (1 - Real.cos φ ^ 2)) * dv := by
  have hc2 : 1 - Real.cos φ ^ 2 ≠ 0 := (one_sub_cos_sq_pos_of_Ioc_pi_div_two hφ₀ hφ₁).ne'
  rw [deriv_two_quarticG1PsiUV_one hφ₀ hφ₁, deriv_two_quarticG1PsiUV_one hφ₀ hφ₁]
  field_simp [hc2]; ring

private lemma quarticG1PsiUV_diff_inner_eq_evalQuadAt {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (u v uv vv t : ℝ) :
    quarticG1PsiUV φ u v t - quarticG1PsiUV φ uv vv t =
      (1 - t ^ 2) ^ 2 *
        evalQuadAt
          (quarticG1CoeffA2 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
            quarticG1CoeffA2 (Real.cos φ) (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv))
          (quarticG1CoeffA1 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
            quarticG1CoeffA1 (Real.cos φ) (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv))
          (quarticG1CoeffA0 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
            quarticG1CoeffA0 (Real.cos φ) (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv))
          (t ^ 2) := by
  rw [quarticG1PsiUV_def, quarticG1PsiUV_def,
    simplifiedRadialError_quarticG1Curve hφ₀.le (by linarith [Real.pi_pos]),
    simplifiedRadialError_quarticG1Curve hφ₀.le (by linarith [Real.pi_pos]),
    evalQuadAt_def, evalQuadAt_def, evalQuadAt_def]
  ring

private lemma inner_du_dv_eq_zero_of_bounds {c deltav du dv : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1)
    (hdu_nn : 0 ≤ du) (hdv_nn : 0 ≤ dv)
    (hdeltav_le : deltav ≤ (11 / 10) * (1 - c) ^ 2)
    (hdv_le_du : 30 * dv ≤ deltav * du)
    (htaylor : (dv - du) ^ 2 +
      2 * (4 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2)) * du -
      2 * (8 * c * (1 - c ^ 2) + 4 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2)) * dv ≤ 0) :
    du = 0 ∧ dv = 0 := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc₁
  have hrad_ge : (3 / 2 : ℝ) ≤ √(3 + 4 * c + c ^ 2) := by
    have h94 : √(9 / 4 : ℝ) ≤ √(3 + 4 * c + c ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
    have heq : √(9 / 4 : ℝ) = 3 / 2 := by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hrad_le : √(3 + 4 * c + c ^ 2) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hFu : 12 * (1 - c) ^ 2 * du ≤ 2 * (4 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2)) * du := by
    have h1 : 6 * (1 - c) ^ 2 ≤ 4 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2) := by
      nlinarith [pow_nonneg h1c.le 2]
    nlinarith
  have hFv : 2 * (8 * c * (1 - c ^ 2) + 4 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2)) * dv ≤
      56 * (1 - c) * dv := by
    have h8c : 8 * c * (1 - c ^ 2) ≤ 16 * (1 - c) := by
      have hid : 16 * (1 - c) - 8 * c * (1 - c ^ 2) = 8 * (1 - c) * (2 - c - c ^ 2) := by ring
      have h2 : 0 ≤ 2 - c - c ^ 2 := by nlinarith
      linarith [mul_nonneg (by positivity : 0 ≤ 8 * (1 - c)) h2]
    have h4r : 4 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2) ≤ 12 * (1 - c) := by
      have h1 : 4 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2) ≤ 4 * (1 - c) ^ 2 * 3 :=
        mul_le_mul_of_nonneg_left hrad_le (by positivity)
      have h2 : (1 - c) ^ 2 ≤ 1 - c := by nlinarith
      linarith
    have hsum : 8 * c * (1 - c ^ 2) + 4 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2) ≤ 28 * (1 - c) := by
      linarith
    nlinarith
  have hsq_nn : 0 ≤ (dv - du) ^ 2 := sq_nonneg _
  have hdu_dv_1c : 3 * (1 - c) * du ≤ 14 * dv := by
    have h12 : 12 * (1 - c) ^ 2 * du ≤ 56 * (1 - c) * dv := by linarith
    have hfac : 4 * (1 - c) * (3 * (1 - c) * du) ≤ 4 * (1 - c) * (14 * dv) := by linarith
    exact le_of_mul_le_mul_left hfac (by positivity)
  have hdeltav_1c : deltav ≤ (11 / 10) * (1 - c) := by
    have h2 : (1 - c) ^ 2 ≤ 1 - c := by nlinarith
    linarith
  have h3delta : 3 * deltav * du ≤ (154 / 10) * dv := by
    calc 3 * deltav * du
        ≤ 3 * ((11 / 10) * (1 - c)) * du := by nlinarith
      _ = (11 / 10) * (3 * (1 - c) * du) := by ring
      _ ≤ (11 / 10) * (14 * dv) := mul_le_mul_of_nonneg_left hdu_dv_1c (by norm_num)
      _ = (154 / 10) * dv := by ring
  have hdv_eq : dv = 0 := by linarith
  rw [hdv_eq] at htaylor
  have h1c2_pos : 0 < 12 * (1 - c) ^ 2 := by positivity
  have hdu_le_zero : 12 * (1 - c) ^ 2 * du ≤ 0 := by nlinarith [sq_nonneg du]
  have hdu_eq : du = 0 := le_antisymm (nonpos_of_mul_nonpos_right hdu_le_zero h1c2_pos) hdu_nn
  exact ⟨hdu_eq, hdv_eq⟩

private lemma inner_quad_diff_bounds {φ u v uv vv : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (huv_eq : quarticG1ToUV φ (quarticG1InnerXi φ) (quarticG1InnerEta φ) = (uv, vv))
    (hin : IsInnerApprox (quarticG1Curve φ (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)))
    (hle : maxSimplifiedError (quarticG1Curve φ (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)) ≤
      maxSimplifiedError (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ))) :
    -maxSimplifiedError (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)) ≤
        quarticG1CoeffA0 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
          quarticG1CoeffA0 (Real.cos φ) (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv) ∧
      quarticG1CoeffA0 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
          quarticG1CoeffA0 (Real.cos φ) (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv) ≤ 0 ∧
      quarticG1CoeffA2 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
          quarticG1CoeffA2 (Real.cos φ) (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv) ≤
        4 * (quarticG1CoeffA0 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
          quarticG1CoeffA0 (Real.cos φ) (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv)) ∧
      evalQuadAt
        (quarticG1CoeffA2 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
          quarticG1CoeffA2 (Real.cos φ) (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv))
        (quarticG1CoeffA1 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
          quarticG1CoeffA1 (Real.cos φ) (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv))
        (quarticG1CoeffA0 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
          quarticG1CoeffA0 (Real.cos φ) (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv)) 1 ≤
        0 := by
  let c := Real.cos φ
  let da2 := quarticG1CoeffA2 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
    quarticG1CoeffA2 c (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv)
  let da1 := quarticG1CoeffA1 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
    quarticG1CoeffA1 c (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv)
  let da0 := quarticG1CoeffA0 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
    quarticG1CoeffA0 c (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv)
  let Mv := maxSimplifiedError (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ))
  have hs_ne : Real.sin φ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])).ne'
  have hxi_v : quarticG1XiOfUV φ uv vv = quarticG1InnerXi φ := by
    have h := quarticG1XiOfUV_quarticG1ToUV hs_ne (quarticG1InnerXi φ) (quarticG1InnerEta φ)
    rwa [huv_eq] at h
  have heta_v : quarticG1EtaOfUV uv vv = quarticG1InnerEta φ := by
    have h := quarticG1EtaOfUV_quarticG1ToUV φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)
    rwa [huv_eq] at h
  let p := quarticG1Curve φ (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)
  have hp_cont : ContinuousOn p (Icc (-1 : ℝ) 1) := (continuous_quarticG1Curve _ _ _).continuousOn
  have hdiff := quarticG1PsiUV_diff_inner_eq_evalQuadAt hφ₀ hφ₁ u v uv vv
  have hQ0_bounds : -Mv ≤ da0 ∧ da0 ≤ 0 := by
    have hin0 : quarticG1PsiUV φ u v 0 ≤ 0 := by
      rw [quarticG1PsiUV_def]; exact (isInnerApprox_def p).mp hin 0 ⟨by norm_num, by norm_num⟩
    have habs0 : |quarticG1PsiUV φ u v 0| ≤ Mv := by
      rw [quarticG1PsiUV_def]
      exact ((maxSimplifiedError_le_iff hp_cont Mv).mp hle) 0 ⟨by norm_num, by norm_num⟩
    have hv0 : quarticG1PsiUV φ uv vv 0 = 0 := by
      rw [quarticG1PsiUV_def, hxi_v, heta_v, simplifiedRadialError_quarticG1Inner_zero hφ₀ hφ₁]
    have hd0 := hdiff 0; rw [hv0, sub_zero, evalQuadAt_def] at hd0
    have hd0' : quarticG1PsiUV φ u v 0 = da0 := by linarith
    exact ⟨by linarith [(abs_le.mp habs0).1], by linarith⟩
  have hQ_quarter : 0 ≤ evalQuadAt da2 da1 da0 (1 / 4) := by
    have habs_h : |quarticG1PsiUV φ u v (1 / 2)| ≤ Mv := by
      rw [quarticG1PsiUV_def]
      exact ((maxSimplifiedError_le_iff hp_cont Mv).mp hle) (1 / 2) ⟨by norm_num, by norm_num⟩
    have hvh : quarticG1PsiUV φ uv vv (1 / 2) = -Mv := by
      rw [quarticG1PsiUV_def, hxi_v, heta_v, simplifiedRadialError_quarticG1Inner hφ₀ hφ₁,
        quarticInnerProfile_half]
      dsimp [Mv]; rw [maxSimplifiedError_quarticG1Inner hφ₀ hφ₁]; ring
    have hdh := hdiff (1 / 2)
    rw [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num, hvh] at hdh
    nlinarith [(abs_le.mp habs_h).1]
  have hQ_one : evalQuadAt da2 da1 da0 1 ≤ 0 := by
    let P : ℝ → ℝ := fun t ↦
      evalQuadAt (quarticG1CoeffA2 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v))
        (quarticG1CoeffA1 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v))
        (quarticG1CoeffA0 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)) (t ^ 2)
    have hP_cont : ContinuousAt P 1 := by dsimp [P]; simp_rw [evalQuadAt_def]; fun_prop
    have hP1_le : P 1 ≤ 0 := nonpos_at_one_of_one_sub_sq_pow_mul_nonpos (m := 2) hP_cont
      fun t ht ↦ by
        have hpsi_t := (isInnerApprox_def p).mp hin t (Ioo_subset_Icc_self ht)
        rw [simplifiedRadialError_quarticG1Curve hφ₀.le (by linarith [Real.pi_pos])] at hpsi_t
        have heq_fac : (1 - t ^ 2) ^ 2 * P t = (t ^ 2 - 1) ^ 2 * P t := by ring
        rwa [heq_fac]
    have hPv1_eq : evalQuadAt
        (quarticG1CoeffA2 c (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv))
        (quarticG1CoeffA1 c (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv))
        (quarticG1CoeffA0 c (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv)) 1 = 0 := by
      have hd2 := deriv_two_simplifiedRadialError_quarticG1Curve_one_eq_evalQuadAt
        hφ₀.le (by linarith [Real.pi_pos]) (quarticG1InnerXi φ) (quarticG1InnerEta φ)
      rw [iteratedDeriv_two_simplifiedRadialError_quarticG1Inner_one hφ₀ hφ₁,
        ← hxi_v, ← heta_v] at hd2
      linarith
    dsimp [P] at hP1_le; rw [one_pow] at hP1_le
    rw [evalQuadAt_def] at hP1_le hPv1_eq ⊢
    dsimp [da2, da1, da0]; linarith
  have hda2_le_4da0 : da2 ≤ 4 * da0 := by
    have hdd : (3 / 4) * da2 =
        3 * evalQuadAt da2 da1 da0 0 - 4 * evalQuadAt da2 da1 da0 (1 / 4) +
          evalQuadAt da2 da1 da0 1 := by
      rw [evalQuadAt_def, evalQuadAt_def, evalQuadAt_def]; ring
    have h0_eq : evalQuadAt da2 da1 da0 0 = da0 := by rw [evalQuadAt_def]; ring
    linarith [hQ0_bounds.2]
  exact ⟨hQ0_bounds.1, hQ0_bounds.2, hda2_le_4da0, hQ_one⟩

private lemma maxSimplifiedError_le_inner_imp_uv_eq {φ u v : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (huv : u < v)
    (hin : IsInnerApprox (quarticG1Curve φ (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)))
    (hle : maxSimplifiedError (quarticG1Curve φ (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)) ≤
      maxSimplifiedError (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ))) :
    u = (quarticG1ToUV φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)).1 ∧
      v = (quarticG1ToUV φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)).2 := by
  set c : ℝ := Real.cos φ
  have hc₀ : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩
  have hc₁ : c < 1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have h1c : 0 < 1 - c := sub_pos.mpr hc₁
  have hs_ne : Real.sin φ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])).ne'
  set deltav : ℝ := 4 * (1 - c) ^ 2 * (2 + c - √(3 + 4 * c + c ^ 2))
  set uv : ℝ := 3 * c + deltav
  set vv : ℝ := 8 - 5 * c
  have huv_inner : quarticG1ToUV φ (quarticG1InnerXi φ) (quarticG1InnerEta φ) = (uv, vv) :=
    quarticG1ToUV_quarticG1Inner hφ₀ hφ₁
  have hxi_v : quarticG1XiOfUV φ uv vv = quarticG1InnerXi φ := by
    have h := quarticG1XiOfUV_quarticG1ToUV hs_ne (quarticG1InnerXi φ) (quarticG1InnerEta φ)
    rwa [huv_inner] at h
  have heta_v : quarticG1EtaOfUV uv vv = quarticG1InnerEta φ := by
    have h := quarticG1EtaOfUV_quarticG1ToUV φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)
    rwa [huv_inner] at h
  have hdeltav_pos : 0 < deltav := mul_pos (by positivity) (two_add_sub_sqrt_pos hc₀)
  have hdeltav_lt : deltav < (11 / 10) * (1 - c) ^ 2 := by
    have hle_3 := two_add_sub_sqrt_le_two_sub_sqrt_three hc₀
    have hlt_3 := four_mul_two_sub_sqrt_three_lt
    have h1c2 : 0 < (1 - c) ^ 2 := pow_pos h1c 2
    nlinarith [show deltav = 4 * (1 - c) ^ 2 * (2 + c - √(3 + 4 * c + c ^ 2)) from rfl]
  have hdeltav_sq_lt : deltav ^ 2 < 2 := by
    have h1c2_le : (1 - c) ^ 2 ≤ 1 := pow_le_one₀ h1c.le (by linarith)
    have hd_lt : deltav < 11 / 10 := by
      linarith [mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 11 / 10) h1c2_le]
    nlinarith
  set Mv := maxSimplifiedError (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ))
  have hMv_eq : Mv = (27 / 256) * (deltav ^ 2 / 64) := by
    dsimp [Mv, deltav, c]; rw [maxSimplifiedError_quarticG1Inner hφ₀ hφ₁]; ring
  have hMv_lt : Mv < 1 / 64 := by rw [hMv_eq]; linarith
  set da2 := quarticG1CoeffA2 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
    quarticG1CoeffA2 c (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv)
  set da1 := quarticG1CoeffA1 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
    quarticG1CoeffA1 c (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv)
  set da0 := quarticG1CoeffA0 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) -
    quarticG1CoeffA0 c (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv)
  obtain ⟨hda0_ge, hda0_le, hda2_le_4da0, hQ_one⟩ :
      -Mv ≤ da0 ∧ da0 ≤ 0 ∧ da2 ≤ 4 * da0 ∧ evalQuadAt da2 da1 da0 1 ≤ 0 :=
    inner_quad_diff_bounds hφ₀ hφ₁ huv_inner hin hle
  have ha0_v : quarticG1CoeffA0 c (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv) = 0 := by
    rw [quarticG1CoeffA0_ofUV hφ₀ hφ₁]; dsimp [vv, c]; ring
  have hda0_eq : da0 = ((v + 5 * c) ^ 2 - 64) / 64 := by
    dsimp [da0, c]; rw [ha0_v, sub_zero, quarticG1CoeffA0_ofUV hφ₀ hφ₁]
  have hu_sq_le : (u - 3 * c) ^ 2 ≤ deltav ^ 2 := by
    have h1 : da2 ≤ 0 := by linarith
    dsimp [da2, c] at h1
    rw [quarticG1CoeffA2_ofUV hφ₀ hφ₁, quarticG1CoeffA2_ofUV hφ₀ hφ₁] at h1
    have huv_sub : uv - 3 * c = deltav := by dsimp [uv]; ring
    rw [huv_sub] at h1; linarith
  have hv_sq_gt : 63 < (v + 5 * c) ^ 2 := by rw [hda0_eq] at hda0_ge; linarith
  have hv_sq_le : (v + 5 * c) ^ 2 ≤ 64 := by rw [hda0_eq] at hda0_le; linarith
  have hv_pos : 0 < v + 5 * c := by
    by_contra hv_le0
    have hv_lt_neg7 : v + 5 * c < -7 := by
      have habs : 7 < -(v + 5 * c) := by
        have h49 : (7 : ℝ) ^ 2 < (-(v + 5 * c)) ^ 2 := by linarith
        exact (sq_lt_sq₀ (by norm_num) (by linarith [not_lt.mp hv_le0])).mp h49
      linarith
    have hu_sub : 7 < 3 * c - u := by linarith
    have hu_sq_gt : 49 < (u - 3 * c) ^ 2 := by
      have h49 : (7 : ℝ) ^ 2 < (3 * c - u) ^ 2 :=
        (sq_lt_sq₀ (by norm_num) (by linarith)).mpr hu_sub
      linarith
    linarith
  have hv_bounds : 7 < v + 5 * c ∧ v + 5 * c ≤ 8 :=
    ⟨(sq_lt_sq₀ (by norm_num) hv_pos.le).mp (by linarith),
      (sq_le_sq₀ hv_pos.le (by norm_num)).mp (by linarith)⟩
  set du : ℝ := uv - u
  set dv : ℝ := vv - v
  have hdv_nn : 0 ≤ dv := by dsimp [dv, vv]; linarith [hv_bounds.2]
  have hdv_lt_one : dv < 1 := by dsimp [dv, vv]; linarith [hv_bounds.1]
  have hdu_nn : 0 ≤ du := by
    have hu_abs : |u - 3 * c| ≤ deltav :=
      (sq_le_sq₀ (abs_nonneg _) hdeltav_pos.le).mp (by rwa [sq_abs])
    have hu_le : u - 3 * c ≤ deltav := (le_abs_self _).trans hu_abs
    dsimp [du, uv]; linarith
  have hdv_le_du : 30 * dv ≤ deltav * du := by
    have hda0_bound : (15 / 64) * dv ≤ -da0 := by
      have hid : -da0 = dv * (16 - dv) / 64 := by rw [hda0_eq]; dsimp [dv, vv]; ring
      have hprod : 15 * dv ≤ dv * (16 - dv) := by
        have h15 : (15 : ℝ) ≤ 16 - dv := by linarith
        calc 15 * dv = dv * 15 := by ring
          _ ≤ dv * (16 - dv) := mul_le_mul_of_nonneg_left h15 hdv_nn
      rw [hid]; linarith
    have hda2_upper : -da2 ≤ (deltav / 32) * du := by
      have hid : -da2 = (2 * deltav * du - du ^ 2) / 64 := by
        dsimp [da2, c]
        rw [quarticG1CoeffA2_ofUV hφ₀ hφ₁, quarticG1CoeffA2_ofUV hφ₀ hφ₁]
        dsimp [du, uv]; ring
      rw [hid]; linarith [sq_nonneg du]
    linarith
  have hdd_le : deriv (deriv (quarticG1PsiUV φ (uv - du) (vv - dv))) 1 -
      deriv (deriv (quarticG1PsiUV φ uv vv)) 1 ≤ 0 := by
    have heq_u : uv - du = u := by dsimp [du]; ring
    have heq_v : vv - dv = v := by dsimp [dv]; ring
    rw [heq_u, heq_v]
    have h1 : deriv (deriv (quarticG1PsiUV φ u v)) 1 =
        8 * evalQuadAt (quarticG1CoeffA2 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v))
          (quarticG1CoeffA1 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v))
          (quarticG1CoeffA0 c (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)) 1 := by
      rw [funext (quarticG1PsiUV_def φ u v)]
      exact deriv_two_simplifiedRadialError_quarticG1Curve_one_eq_evalQuadAt
        hφ₀.le (by linarith [Real.pi_pos]) _ _
    have h2 : deriv (deriv (quarticG1PsiUV φ uv vv)) 1 = 0 := by
      rw [funext (quarticG1PsiUV_def φ uv vv), hxi_v, heta_v,
        iteratedDeriv_two_simplifiedRadialError_quarticG1Inner_one hφ₀ hφ₁]
    have hPv1_eq : evalQuadAt
        (quarticG1CoeffA2 c (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv))
        (quarticG1CoeffA1 c (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv))
        (quarticG1CoeffA0 c (quarticG1XiOfUV φ uv vv) (quarticG1EtaOfUV uv vv)) 1 = 0 := by
      have hd2 := deriv_two_simplifiedRadialError_quarticG1Curve_one_eq_evalQuadAt
        hφ₀.le (by linarith [Real.pi_pos]) (quarticG1InnerXi φ) (quarticG1InnerEta φ)
      rw [iteratedDeriv_two_simplifiedRadialError_quarticG1Inner_one hφ₀ hφ₁,
        ← hxi_v, ← heta_v] at hd2
      linarith
    rw [h1, h2, sub_zero]
    rw [evalQuadAt_def] at hQ_one hPv1_eq ⊢
    dsimp [da2, da1, da0] at hQ_one; linarith
  have htaylor : (dv - du) ^ 2 +
      2 * (4 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2)) * du -
      2 * (8 * c * (1 - c ^ 2) + 4 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2)) * dv ≤ 0 := by
    have ht := deriv_two_quarticG1PsiUV_taylor_inner hφ₀ hφ₁ uv vv du dv
    have hc2_pos := one_sub_cos_sq_pos_of_Ioc_pi_div_two hφ₀ hφ₁
    have hlhs : 8 * (1 - c ^ 2) *
        (deriv (deriv (quarticG1PsiUV φ (uv - du) (vv - dv))) 1 -
          deriv (deriv (quarticG1PsiUV φ uv vv)) 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hdd_le
    have hdiff_uv : vv - uv = 4 * c * (1 - c ^ 2) + 4 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2) := by
      dsimp [uv, vv, deltav]; ring
    have hrhs_eq : (dv - du) ^ 2 +
        2 * ((vv - uv) - 4 * c * (1 - c ^ 2)) * du -
        2 * ((vv - uv) + 4 * c * (1 - c ^ 2)) * dv =
        (dv - du) ^ 2 +
          2 * (4 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2)) * du -
          2 * (8 * c * (1 - c ^ 2) + 4 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2)) * dv := by
      rw [hdiff_uv]; ring
    change 8 * (1 - c ^ 2) * _ = _ at ht
    linarith
  obtain ⟨hdu0, hdv0⟩ :=
    inner_du_dv_eq_zero_of_bounds hc₀ hc₁ hdu_nn hdv_nn hdeltav_lt.le hdv_le_du htaylor
  rw [huv_inner]
  exact ⟨by dsimp [du] at hdu0; linarith, by dsimp [dv] at hdv0; linarith⟩

/-- Strict global optimality of `(quarticG1InnerXi φ, quarticG1InnerEta φ)` in
`maxSimplifiedError` across all inner quartic $G^1$ parameters $(\xi, \eta)$ with $\xi > 0$ for
$0 < \varphi \le \pi / 2$. -/
theorem quarticG1Inner_strictly_optimal_simplified {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hin : IsInnerApprox (quarticG1Curve φ ξ η))
    (hne : (ξ, η) ≠ (quarticG1InnerXi φ, quarticG1InnerEta φ)) :
    maxSimplifiedError (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)) <
      maxSimplifiedError (quarticG1Curve φ ξ η) := by
  by_contra hle; have hle' := not_lt.mp hle
  have hs_ne : Real.sin φ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])).ne'
  let u := (quarticG1ToUV φ ξ η).1; let v := (quarticG1ToUV φ ξ η).2
  have hxi_eq : quarticG1XiOfUV φ u v = ξ := quarticG1XiOfUV_quarticG1ToUV hs_ne ξ η
  have heta_eq : quarticG1EtaOfUV u v = η := quarticG1EtaOfUV_quarticG1ToUV φ ξ η
  rw [← hxi_eq, ← heta_eq] at hin hle'
  have huv : u < v := (quarticG1XiOfUV_pos_iff hφ₀ hφ₁ u v).mp (hxi_eq.symm ▸ hξ)
  have heq := maxSimplifiedError_le_inner_imp_uv_eq hφ₀ hφ₁ huv hin hle'
  exact hne (Prod.ext
    (by rw [← hxi_eq, heq.1, heq.2, quarticG1XiOfUV_quarticG1ToUV hs_ne])
    (by rw [← heta_eq, heq.1, heq.2, quarticG1EtaOfUV_quarticG1ToUV]))

/-- Strict global optimality of `(quarticG1InnerXi φ, quarticG1InnerEta φ)` in `maxRadialError`
across all inner quartic $G^1$ parameters $(\xi, \eta)$ with $\xi > 0$ for
$0 < \varphi \le \pi / 2$. -/
theorem quarticG1Inner_strictly_optimal_radial {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hin : IsInnerApprox (quarticG1Curve φ ξ η))
    (hne : (ξ, η) ≠ (quarticG1InnerXi φ, quarticG1InnerEta φ)) :
    maxRadialError (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)) <
      maxRadialError (quarticG1Curve φ ξ η) := by
  rw [maxRadialError_lt_iff_maxSimplifiedError_lt_of_isInnerApprox
    (continuous_quarticG1Curve _ _ _).continuousOn
    (continuous_quarticG1Curve _ _ _).continuousOn
    (isInnerApprox_quarticG1Inner hφ₀ hφ₁) hin]
  exact quarticG1Inner_strictly_optimal_simplified hφ₀ hφ₁ hξ hin hne

/-- Strict global optimality of `(quarticG1InnerXi φ, quarticG1InnerEta φ)` in `arcHausdorffDist`
across all inner quartic $G^1$ parameters $(\xi, \eta)$ with $\xi > 0$ for
$0 < \varphi \le \pi / 2$. -/
theorem quarticG1Inner_strictly_optimal_hausdorff {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hin : IsInnerApprox (quarticG1Curve φ ξ η))
    (hne : (ξ, η) ≠ (quarticG1InnerXi φ, quarticG1InnerEta φ)) :
    arcHausdorffDist φ (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)) <
      arcHausdorffDist φ (quarticG1Curve φ ξ η) := by
  rw [arcHausdorffDist_quarticG1Inner hφ₀ hφ₁]
  exact (quarticG1Inner_strictly_optimal_radial hφ₀ hφ₁ hξ hin hne).trans_le
    (maxRadialError_le_arcHausdorffDist hφ₀.le (continuous_quarticG1Curve _ _ _).continuousOn)

/-- Curve-level global unique optimality of the inner quartic $G^1$ approximant across all
abscissa-symmetric degree-at-most-$4$ $G^1$ inner circular arc approximants for
$0 < \varphi \le \pi / 2$, simultaneously in `maxSimplifiedError`, `maxRadialError`, and
`arcHausdorffDist`. -/
theorem quarticG1Inner_unique_optimal_curve {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hdeg : IsPlanarPolyCurveDeg 4 p) (hsym : IsAbscissaSymmetric p)
    (hg1 : IsG1ArcApprox φ p) (hin : IsInnerApprox p)
    (hne : p ≠ quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)) :
    maxSimplifiedError (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)) <
        maxSimplifiedError p ∧
      maxRadialError (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)) <
        maxRadialError p ∧
      arcHausdorffDist φ (quarticG1Curve φ (quarticG1InnerXi φ) (quarticG1InnerEta φ)) <
        arcHausdorffDist φ p := by
  obtain ⟨q, ⟨hq1, rfl⟩, _⟩ :=
    (isPlanarPolyCurveDeg_four_symm_g1_iff_quarticG1Curve φ p).mp ⟨hdeg, hsym, hg1⟩
  have hq_ne : (q.1, q.2) ≠ (quarticG1InnerXi φ, quarticG1InnerEta φ) := fun heq ↦ by
    apply hne; rw [Prod.ext_iff] at heq; rw [heq.1, heq.2]
  exact ⟨quarticG1Inner_strictly_optimal_simplified hφ₀ hφ₁ hq1 hin hq_ne,
    quarticG1Inner_strictly_optimal_radial hφ₀ hφ₁ hq1 hin hq_ne,
    quarticG1Inner_strictly_optimal_hausdorff hφ₀ hφ₁ hq1 hin hq_ne⟩

end QuarticG1InnerOptimality

end Papers.arxiv_2401_09129
