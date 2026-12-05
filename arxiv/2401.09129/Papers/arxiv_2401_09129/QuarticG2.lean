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

public import Papers.arxiv_2401_09129.QuarticG2Family

/-!
# Optimal Inner and Outer Quartic $G^2$ Circular Arc Approximants

This module completes the formalization of Section 5 (`\label{sec:G42}`, including Subsection 5.1
`\label{subsec:G24_inner}` and Subsection 5.2) of Ada Šadl Praprotnik, Aleš Vavpetič, and
Emil Žagar, *Optimal one-sided approximants of circular arc* (`arXiv:2401.09129v1`) on top of
`Papers.arxiv_2401_09129.QuarticG2Family`:

1. **Optimal inner quartic $G^2$ approximant**: explicit parameters
   `Papers.arxiv_2401_09129.quarticG2InnerXi` ($\xi^\lor = \beta_3$) and
   `Papers.arxiv_2401_09129.quarticG2InnerEta`, the quarter-turn limit
   `Papers.arxiv_2401_09129.tendsto_quarticG2Eta_beta3_zero_right`
   ($\lim_{c \to 0^+} \frac{3 - 4\beta_3^2}{3c} = \frac{2}{3}(4 - \sqrt{3})$), exact radial error
   profile via `Papers.arxiv_2401_09129.quarticInnerProfile`, exact `maxSimplifiedError`,
   `maxRadialError`, and `arcHausdorffDist` coincidence, and strict global optimality across all
   $0 < \varphi \le \pi / 2$ at both the parameter level and the curve level.
2. **Optimal outer quartic $G^2$ approximant (Subsection 5.2)**: existence, uniqueness, and
   $(\delta_2(c), \beta_3(c))$ localization of the root `Papers.arxiv_2401_09129.quarticG2XiHat`
   of $\mathrm{td}(c, \cdot)$ on $[\delta_2(c), \infty)$,
   `Papers.arxiv_2401_09129.quarticG2OuterXi` and `Papers.arxiv_2401_09129.quarticG2OuterEta`,
   both quarter-turn limits `Papers.arxiv_2401_09129.tendsto_quarticG2XiHat_zero_right`
   ($\xi^\land \to \frac{\sqrt{3}}{2}$) and
   `Papers.arxiv_2401_09129.tendsto_quarticG2Eta_xiHat_zero_right` ($\frac{3 - 4(\xi^\land)^2}{3c}
   \to \frac{8\sqrt{3}}{9}$), exact $(1 - t^2)^4$ error profile, Hausdorff coincidence, and strict
   global optimality across all $0 < \varphi \le \pi / 2$.

## Main declarations

- Optimal inner quartic $G^2$ approximant:
  `Papers.arxiv_2401_09129.quarticG2InnerXi`, `Papers.arxiv_2401_09129.quarticG2InnerEta`,
  `Papers.arxiv_2401_09129.tendsto_quarticG2Eta_beta3_zero_right`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_quarticG2Inner`,
  `Papers.arxiv_2401_09129.isInnerApprox_quarticG2Inner`,
  `Papers.arxiv_2401_09129.isG2ArcApprox_quarticG2Inner`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_quarticG2Inner`,
  `Papers.arxiv_2401_09129.maxRadialError_quarticG2Inner`,
  `Papers.arxiv_2401_09129.arcHausdorffDist_quarticG2Inner`,
  `Papers.arxiv_2401_09129.quarticG2Inner_strictly_optimal_simplified_param`,
  `Papers.arxiv_2401_09129.quarticG2Inner_strictly_optimal_simplified_pi_div_two`,
  `Papers.arxiv_2401_09129.quarticG2Inner_strictly_optimal_radial_param`,
  `Papers.arxiv_2401_09129.quarticG2Inner_strictly_optimal_hausdorff_param`,
  `Papers.arxiv_2401_09129.quarticG2Inner_unique_optimal_curve`.
- Optimal outer quartic $G^2$ approximant:
  `Papers.arxiv_2401_09129.existsUnique_quarticG2Td_root_Ici`,
  `Papers.arxiv_2401_09129.quarticG2Td_root_mem_Ioo`,
  `Papers.arxiv_2401_09129.quarticG2XiHat`, `Papers.arxiv_2401_09129.quarticG2XiHat_spec`,
  `Papers.arxiv_2401_09129.quarticG2XiHat_unique`,
  `Papers.arxiv_2401_09129.tendsto_quarticG2XiHat_zero_right`,
  `Papers.arxiv_2401_09129.tendsto_quarticG2Eta_xiHat_zero_right`,
  `Papers.arxiv_2401_09129.quarticG2OuterXi`, `Papers.arxiv_2401_09129.quarticG2OuterEta`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_quarticG2Outer`,
  `Papers.arxiv_2401_09129.isOuterApprox_quarticG2Outer`,
  `Papers.arxiv_2401_09129.isG2ArcApprox_quarticG2Outer`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_quarticG2Outer`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_quarticG2Outer_pi_div_two`,
  `Papers.arxiv_2401_09129.maxRadialError_quarticG2Outer`,
  `Papers.arxiv_2401_09129.arcHausdorffDist_quarticG2Outer`,
  `Papers.arxiv_2401_09129.quarticG2Outer_strictly_optimal_simplified_param`,
  `Papers.arxiv_2401_09129.quarticG2Outer_strictly_optimal_simplified_pi_div_two`,
  `Papers.arxiv_2401_09129.quarticG2Outer_strictly_optimal_radial_param`,
  `Papers.arxiv_2401_09129.quarticG2Outer_strictly_optimal_hausdorff_param`,
  `Papers.arxiv_2401_09129.quarticG2Outer_unique_optimal_curve`.

## Source correspondence

- `\label{subsec:G24_inner}` (Subsection 5.1, lines 307–315), re-exporting Section 5.0
  (`\label{sec:G42}`, lines 253–306) from `Papers.arxiv_2401_09129.QuarticG2Family`:
  `Papers.arxiv_2401_09129.quarticG2InnerXi`, `Papers.arxiv_2401_09129.quarticG2InnerEta`,
  `Papers.arxiv_2401_09129.tendsto_quarticG2Eta_beta3_zero_right`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_quarticG2Inner`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_quarticG2Inner`,
  `Papers.arxiv_2401_09129.quarticG2Inner_unique_optimal_curve`.
- Subsection 5.2 (lines 316–325):
  `Papers.arxiv_2401_09129.existsUnique_quarticG2Td_root_Ici`,
  `Papers.arxiv_2401_09129.quarticG2XiHat`,
  `Papers.arxiv_2401_09129.tendsto_quarticG2XiHat_zero_right`,
  `Papers.arxiv_2401_09129.tendsto_quarticG2Eta_xiHat_zero_right`,
  `Papers.arxiv_2401_09129.quarticG2OuterXi`, `Papers.arxiv_2401_09129.quarticG2OuterEta`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_quarticG2Outer`,
  `Papers.arxiv_2401_09129.quarticG2Outer_unique_optimal_curve`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2401_09129

/-! ### 1. Optimal inner quartic $G^2$ approximant -/

section QuarticG2Inner

/-- Optimal inner quartic $G^2$ tangent-length parameter
$\xi^\lor(\varphi) = \beta_3(\cos\varphi)$. -/
noncomputable def quarticG2InnerXi (φ : ℝ) : ℝ := quarticG2Beta3 (Real.cos φ)
lemma quarticG2InnerXi_def (φ : ℝ) : quarticG2InnerXi φ = quarticG2Beta3 (Real.cos φ) := by rfl

/-- Optimal inner quartic $G^2$ middle control abscissa
$$\eta^\lor(\varphi) = \frac{8 - 7\cos\varphi + 2\cos^3\varphi -
2(1 - \cos\varphi)^2\sqrt{3 + 4\cos\varphi + \cos^2\varphi}}{3},$$
extending `(3 - 4 * ξ^\lor ^ 2) / (3 * cos φ)` continuously across $\varphi = \pi / 2$. -/
noncomputable def quarticG2InnerEta (φ : ℝ) : ℝ :=
  (8 - 7 * Real.cos φ + 2 * Real.cos φ ^ 3 -
    2 * (1 - Real.cos φ) ^ 2 * √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) / 3
lemma quarticG2InnerEta_def (φ : ℝ) :
    quarticG2InnerEta φ = (8 - 7 * Real.cos φ + 2 * Real.cos φ ^ 3 -
      2 * (1 - Real.cos φ) ^ 2 * √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) / 3 := by rfl

/-- Semicircle evaluation $\xi^\lor(\pi / 2) = \sqrt{3} / 2$. -/
@[simp, grind =] theorem quarticG2InnerXi_pi_div_two :
    quarticG2InnerXi (Real.pi / 2) = √3 / 2 := by
  rw [quarticG2InnerXi_def, quarticG2Beta3_def, Real.cos_pi_div_two]; ring_nf

/-- Semicircle evaluation $\eta^\lor(\pi / 2) = \frac{2}{3}(4 - \sqrt{3})$. -/
@[simp, grind =] theorem quarticG2InnerEta_pi_div_two :
    quarticG2InnerEta (Real.pi / 2) = (2 / 3) * (4 - √3) := by
  rw [quarticG2InnerEta_def, Real.cos_pi_div_two]; ring_nf

private lemma three_sub_four_beta3_sq_div {c : ℝ} (hc₀ : -1 ≤ c) (hc₁ : c ≤ 1) (hc : c ≠ 0) :
    (3 - 4 * quarticG2Beta3 c ^ 2) / (3 * c) =
      (8 - 7 * c + 2 * c ^ 3 - 2 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2)) / 3 := by
  have hb := quarticG2_beta_prod_23_eq hc₀ hc₁ (quarticG2Beta3 c)
  rw [sub_self, mul_zero] at hb
  have hnum : 3 - 4 * quarticG2Beta3 c ^ 2 =
      8 * c - 5 * c ^ 2 - 4 * c * √(1 - c ^ 2) * quarticG2Beta3 c := by linarith
  have hprod : 4 * √(1 - c ^ 2) * quarticG2Beta3 c =
      2 * c * (1 - c ^ 2) + 2 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2) := by
    rw [quarticG2Beta3_def, sqrt_one_sub_sq_eq hc₁, sqrt_radicand_beta_sub_eq hc₁,
      sqrt_three_add_four_mul_eq hc₀]
    have h1m : √(1 - c) ^ 2 = 1 - c := Real.sq_sqrt (by linarith)
    have h1p : √(1 + c) ^ 2 = 1 + c := Real.sq_sqrt (by linarith)
    calc 4 * (√(1 - c) * √(1 + c)) *
          ((c * (√(1 - c) * √(1 + c)) + (1 - c) * √(1 - c) * √(3 + c)) / 2)
        = 2 * c * √(1 - c) ^ 2 * √(1 + c) ^ 2 +
            2 * (1 - c) * √(1 - c) ^ 2 * (√(1 + c) * √(3 + c)) := by ring
      _ = 2 * c * (1 - c ^ 2) + 2 * (1 - c) ^ 2 * (√(1 + c) * √(3 + c)) := by rw [h1m, h1p]; ring
  have hnum' : 3 - 4 * quarticG2Beta3 c ^ 2 =
      c * (8 - 7 * c + 2 * c ^ 3 - 2 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2)) := by
    calc 3 - 4 * quarticG2Beta3 c ^ 2
        = 8 * c - 5 * c ^ 2 - c * (4 * √(1 - c ^ 2) * quarticG2Beta3 c) := by rw [hnum]; ring
      _ = c * (8 - 7 * c + 2 * c ^ 3 - 2 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2)) := by
            rw [hprod]; ring
  rw [hnum']; field_simp [hc]

/-- For $0 < \varphi < \pi / 2$, `quarticG2InnerEta φ` coincides with
`quarticG2Eta φ (quarticG2InnerXi φ)`. -/
theorem quarticG2InnerEta_eq_quarticG2Eta {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    quarticG2InnerEta φ = quarticG2Eta φ (quarticG2InnerXi φ) := by
  have hc_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩
  rw [quarticG2InnerEta_def, quarticG2Eta_def, quarticG2InnerXi_def,
    three_sub_four_beta3_sq_div (Real.neg_one_le_cos φ) (Real.cos_le_one φ) hc_pos.ne']

/-- Right-hand quarter-turn limit
$\lim_{c \to 0^+} \frac{3 - 4\beta_3(c)^2}{3c} = \frac{2}{3}(4 - \sqrt{3})$. -/
theorem tendsto_quarticG2Eta_beta3_zero_right :
    Tendsto (fun c ↦ (3 - 4 * quarticG2Beta3 c ^ 2) / (3 * c))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 / 3) * (4 - √3))) := by
  let g : ℝ → ℝ := fun c ↦
    (8 - 7 * c + 2 * c ^ 3 - 2 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2)) / 3
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg0 : g 0 = (2 / 3) * (4 - √3) := by dsimp [g]; ring_nf
  have h_eq : g =ᶠ[𝓝[>] (0 : ℝ)] fun c ↦ (3 - 4 * quarticG2Beta3 c ^ 2) / (3 * c) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with c hc
    exact (three_sub_four_beta3_sq_div (by linarith [hc.1]) hc.2.le hc.1.ne').symm
  rw [← hg0]; exact (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' h_eq

/-- Strict positivity $\xi^\lor(\varphi) > 0$ for $0 < \varphi \le \pi / 2$. -/
theorem quarticG2InnerXi_pos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < quarticG2InnerXi φ := by
  rw [quarticG2InnerXi_def]
  have hc₀ : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩
  have hc₁ : Real.cos φ < 1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  exact lt_of_le_of_lt (by rw [quarticG2Gamma2_def]; positivity)
    ((quarticG2Gamma2_lt_delta2 hc₀ hc₁).trans (quarticG2Delta2_lt_beta3 hc₀ hc₁))

/-- Strict positivity $\eta^\lor(\varphi) > 0$ for $0 < \varphi \le \pi / 2$. -/
theorem quarticG2InnerEta_pos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < quarticG2InnerEta φ := by
  rw [quarticG2InnerEta_def]; set c := Real.cos φ
  have hc₀ : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩
  have hc₁ : c ≤ 1 := Real.cos_le_one φ
  have hrad_lt : √(3 + 4 * c + c ^ 2) ≤ 2 + c := by
    rw [sqrt_three_add_four_mul_eq (by linarith)]; exact (two_add_gt_sqrt_prod (by linarith)).le
  have hmul : 2 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2) ≤ 2 * (1 - c) ^ 2 * (2 + c) :=
    mul_le_mul_of_nonneg_left hrad_lt (by positivity)
  have hid : 8 - 7 * c + 2 * c ^ 3 - 2 * (1 - c) ^ 2 * (2 + c) = 4 - c := by ring
  linarith

private lemma quarticG2Inner_curvature_rel {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    8 * quarticG2InnerXi φ ^ 2 + 6 * Real.cos φ * quarticG2InnerEta φ - 6 = 0 := by
  rcases eq_or_lt_of_le hφ₁ with rfl | hlt
  · rw [quarticG2InnerXi_pi_div_two, Real.cos_pi_div_two]
    linear_combination 2 * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  · rw [quarticG2InnerEta_eq_quarticG2Eta hφ₀ hlt]
    exact quarticG2_curvature_rel
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne' _

private lemma quarticG2Inner_coeffA2 {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    quarticG1CoeffA2 (Real.cos φ) (quarticG2InnerXi φ) (quarticG2InnerEta φ) =
      (1 / 4) * (1 - Real.cos φ) ^ 4 *
        (2 + Real.cos φ - √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) ^ 2 := by
  rcases eq_or_lt_of_le hφ₁ with rfl | hlt
  · rw [quarticG2InnerXi_pi_div_two, quarticG2InnerEta_pi_div_two,
      quarticG1CoeffA2_cos (by positivity) (by linarith [Real.pi_pos]),
      Real.cos_pi_div_two, Real.sin_pi_div_two]; ring_nf
  · have hc_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    rw [quarticG2InnerEta_eq_quarticG2Eta hφ₀ hlt, quarticG2Eta_def, quarticG2InnerXi_def,
      quarticG2_coeffA2_at_beta3 hc_pos (Real.cos_le_one φ),
      sqrt_three_add_four_mul_eq (Real.neg_one_le_cos φ)]

private lemma quarticG2Inner_coeffA0 {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    quarticG1CoeffA0 (Real.cos φ) (quarticG2InnerXi φ) (quarticG2InnerEta φ) = 0 := by
  rcases eq_or_lt_of_le hφ₁ with rfl | hlt
  · rw [quarticG2InnerXi_pi_div_two, quarticG2InnerEta_pi_div_two,
      quarticG1CoeffA0_cos (by positivity) (by linarith [Real.pi_pos]),
      Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  · have hc_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    rw [quarticG2InnerEta_eq_quarticG2Eta hφ₀ hlt, quarticG2Eta_def, quarticG2InnerXi_def]
    exact quarticG2_coeffA0_at_beta3 hc_pos (Real.cos_le_one φ)

/-- Exact degree-eight profile representation of the simplified radial error of the optimal inner
quartic $G^2$ curve across all $0 < \varphi \le \pi / 2$. -/
theorem simplifiedRadialError_quarticG2Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (t : ℝ) :
    simplifiedRadialError (quarticG1Curve φ (quarticG2InnerXi φ) (quarticG2InnerEta φ)) t =
      -(1 / 4) * (1 - Real.cos φ) ^ 4 *
        (2 + Real.cos φ - √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) ^ 2 *
        quarticInnerProfile t := by
  rw [simplifiedRadialError_quarticG1Curve_eq_quarticG2Reduced hφ₀.le
      (by linarith [Real.pi_pos]) (quarticG2Inner_curvature_rel hφ₀ hφ₁),
    quarticG2Inner_coeffA2 hφ₀ hφ₁, quarticG2Inner_coeffA0 hφ₀ hφ₁,
    quarticG2Reduced_def, quarticInnerProfile_def]; ring

/-- The optimal inner quartic $G^2$ curve is an inner approximant for $0 < \varphi \le \pi / 2$. -/
theorem isInnerApprox_quarticG2Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    IsInnerApprox (quarticG1Curve φ (quarticG2InnerXi φ) (quarticG2InnerEta φ)) := by
  rw [isInnerApprox_def]; intro t ht; rw [simplifiedRadialError_quarticG2Inner hφ₀ hφ₁]
  have hnn : 0 ≤ (1 / 4) * (1 - Real.cos φ) ^ 4 *
      (2 + Real.cos φ - √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) ^ 2 := by positivity
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (quarticInnerProfile_nonneg ht)

/-- The optimal inner quartic $G^2$ curve satisfies $G^2$ circular arc continuity across all
$0 < \varphi \le \pi / 2$. -/
theorem isG2ArcApprox_quarticG2Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    IsG2ArcApprox φ (quarticG1Curve φ (quarticG2InnerXi φ) (quarticG2InnerEta φ)) := by
  rcases eq_or_lt_of_le hφ₁ with rfl | hlt
  · rw [quarticG2InnerXi_pi_div_two]; exact isG2ArcApprox_quarticG1Curve_pi_div_two _
  · rw [quarticG2InnerEta_eq_quarticG2Eta hφ₀ hlt, ← quarticG2Curve_def]
    exact isG2ArcApprox_quarticG2Curve
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne'
      (quarticG2InnerXi_pos hφ₀ hφ₁)

/-- Exact uniform simplified radial error of the optimal inner quartic $G^2$ approximant across all
$0 < \varphi \le \pi / 2$. -/
theorem maxSimplifiedError_quarticG2Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    maxSimplifiedError (quarticG1Curve φ (quarticG2InnerXi φ) (quarticG2InnerEta φ)) =
      (27 / 1024) * (1 - Real.cos φ) ^ 4 *
        (2 + Real.cos φ - √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) ^ 2 := by
  set C : ℝ := (1 / 4) * (1 - Real.cos φ) ^ 4 *
    (2 + Real.cos φ - √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) ^ 2
  have hC_nn : 0 ≤ C := by positivity
  have htarget : (27 / 1024) * (1 - Real.cos φ) ^ 4 *
      (2 + Real.cos φ - √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) ^ 2 = C * (27 / 256) := by
    dsimp [C]; ring
  rw [htarget]
  refine maxSimplifiedError_eq_of_bound_and_attained
    (continuous_quarticG1Curve _ _ _).continuousOn (fun t ht ↦ ?_)
    (t₀ := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_
  · rw [simplifiedRadialError_quarticG2Inner hφ₀ hφ₁]
    have heq : -(1 / 4) * (1 - Real.cos φ) ^ 4 *
        (2 + Real.cos φ - √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) ^ 2 *
        quarticInnerProfile t = -(C * quarticInnerProfile t) := by dsimp [C]; ring
    rw [heq, abs_neg, abs_of_nonneg (mul_nonneg hC_nn (quarticInnerProfile_nonneg ht))]
    exact mul_le_mul_of_nonneg_left (quarticInnerProfile_le t) hC_nn
  · rw [simplifiedRadialError_quarticG2Inner hφ₀ hφ₁, quarticInnerProfile_half]
    have heq : -(1 / 4) * (1 - Real.cos φ) ^ 4 *
        (2 + Real.cos φ - √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) ^ 2 * (27 / 256) =
        -(C * (27 / 256)) := by dsimp [C]; ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]

/-- Exact uniform radial error of the optimal inner quartic $G^2$ approximant across all
$0 < \varphi \le \pi / 2$. -/
theorem maxRadialError_quarticG2Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    maxRadialError (quarticG1Curve φ (quarticG2InnerXi φ) (quarticG2InnerEta φ)) =
      1 - √(1 - (27 / 1024) * (1 - Real.cos φ) ^ 4 *
        (2 + Real.cos φ - √(3 + 4 * Real.cos φ + Real.cos φ ^ 2)) ^ 2) := by
  rw [maxRadialError_eq_of_isInnerApprox (continuous_quarticG1Curve _ _ _).continuousOn
      (isInnerApprox_quarticG2Inner hφ₀ hφ₁),
    maxSimplifiedError_quarticG2Inner hφ₀ hφ₁]

/-- Exact Hausdorff distance coincidence for the optimal inner quartic $G^2$ approximant across all
$0 < \varphi \le \pi / 2$. -/
theorem arcHausdorffDist_quarticG2Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    arcHausdorffDist φ (quarticG1Curve φ (quarticG2InnerXi φ) (quarticG2InnerEta φ)) =
      maxRadialError (quarticG1Curve φ (quarticG2InnerXi φ) (quarticG2InnerEta φ)) := by
  have hc₀ : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩
  have hle_a2 : quarticG2InnerXi φ ≤ quarticG2Alpha2 (Real.cos φ) := by
    rw [quarticG2InnerXi_def]; exact quarticG2Beta3_le_alpha2 hc₀ (Real.cos_le_one φ)
  exact arcHausdorffDist_quarticG1Curve_eq_maxRadialError hφ₀ hφ₁ (quarticG2InnerXi_pos hφ₀ hφ₁)
    ((mul_le_mul_of_nonneg_right hle_a2 hc₀).trans (quarticG2Alpha2_mul_cos_le_sin hφ₀ hφ₁))
    (quarticG2InnerEta_pos hφ₀ hφ₁)

private lemma le_maxSimplifiedError_of_g2_inner_half {φ ξ η : ℝ}
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi)
    (hg2 : 8 * ξ ^ 2 + 6 * Real.cos φ * η - 6 = 0)
    (hin : IsInnerApprox (quarticG1Curve φ ξ η)) :
    (quarticG1CoeffA0 (Real.cos φ) ξ η ≤ 0 ∧
      quarticG1CoeffA0 (Real.cos φ) ξ η - quarticG1CoeffA2 (Real.cos φ) ξ η ≤ 0) ∧
    (27 / 256) * (quarticG1CoeffA2 (Real.cos φ) ξ η -
        4 * quarticG1CoeffA0 (Real.cos φ) ξ η) ≤
      maxSimplifiedError (quarticG1Curve φ ξ η) := by
  set A := quarticG1CoeffA2 (Real.cos φ) ξ η
  set B := quarticG1CoeffA0 (Real.cos φ) ξ η
  have hred := simplifiedRadialError_quarticG1Curve_eq_quarticG2Reduced hφ₀ hφ₁ hg2
  have ⟨hB, hBA⟩ := (quarticG2Reduced_nonpos_on_Icc_iff A B).mp fun t ht ↦ by
    rw [← hred t]; exact (isInnerApprox_def _).mp hin t ht
  refine ⟨⟨hB, hBA⟩, ?_⟩
  have hmem : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hval : simplifiedRadialError (quarticG1Curve φ ξ η) (1 / 2) =
      -((27 / 256) * (A - 4 * B)) := by rw [hred (1 / 2), quarticG2Reduced_def]; ring
  refine le_maxSimplifiedError_of_mem (continuous_quarticG1Curve _ _ _).continuousOn hmem ?_
  rw [hval, abs_neg, abs_of_nonneg (by linarith)]

/-- Parameter-level strict global optimality of `quarticG2InnerXi φ` in `maxSimplifiedError` across
all inner quartic $G^2$ parameters $\xi > 0$ for $0 < \varphi < \pi / 2$. -/
theorem quarticG2Inner_strictly_optimal_simplified_param {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (hξ : 0 < ξ)
    (hin : IsInnerApprox (quarticG2Curve φ ξ)) (hne : ξ ≠ quarticG2InnerXi φ) :
    maxSimplifiedError (quarticG1Curve φ (quarticG2InnerXi φ) (quarticG2InnerEta φ)) <
      maxSimplifiedError (quarticG2Curve φ ξ) := by
  set c := Real.cos φ
  have hc₀ : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩
  have hc₁ : c < 1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁.le
  rw [quarticG2Curve_def] at hin ⊢
  obtain ⟨⟨hB, _⟩, hhalf_le⟩ := le_maxSimplifiedError_of_g2_inner_half hφ₀.le
    (by linarith [Real.pi_pos]) (quarticG2_curvature_rel hc₀.ne' ξ) hin
  set A := quarticG1CoeffA2 c ξ (quarticG2Eta φ ξ)
  set B := quarticG1CoeffA0 c ξ (quarticG2Eta φ ξ)
  set Astar := quarticG1CoeffA2 c (quarticG2InnerXi φ) (quarticG2InnerEta φ)
  have hmax_star : maxSimplifiedError
      (quarticG1Curve φ (quarticG2InnerXi φ) (quarticG2InnerEta φ)) = (27 / 256) * Astar := by
    dsimp [Astar, c]
    rw [maxSimplifiedError_quarticG2Inner hφ₀ hφ₁.le, quarticG2Inner_coeffA2 hφ₀ hφ₁.le]; ring
  rw [hmax_star]
  suffices hlt : Astar < A - 4 * B by linarith
  obtain ⟨_, _, hd2_b3, hb3_a2, _, _⟩ := quarticG2_root_chain_le hc₀.le hc₁
  rcases lt_trichotomy ξ (quarticG2Beta3 c) with hξ_lt_b3 | hξ_eq_b3 | hξ_gt_b3
  · have hA_gt : Astar < A := by
      dsimp [Astar, A]
      rw [quarticG2InnerEta_eq_quarticG2Eta hφ₀ hφ₁, quarticG2InnerXi_def, quarticG2Eta_def,
        quarticG2Eta_def]
      exact quarticG2_coeffA2_strictAnti hc₀ hc₁ hξ.le hξ_lt_b3 hb3_a2
    linarith
  · exact (hne (hξ_eq_b3.trans (quarticG2InnerXi_def φ).symm)).elim
  · have htd_lt : quarticG2Td c (quarticG2Beta3 c) < quarticG2Td c ξ :=
      strictMonoOn_quarticG2Td_Ici hc₀ hc₁ (mem_Ici.mpr hd2_b3)
        (mem_Ici.mpr (hd2_b3.trans hξ_gt_b3.le)) hξ_gt_b3
    have htd_b3 : quarticG2Td c (quarticG2Beta3 c) = 48 * Astar := by
      dsimp [Astar, c]
      rw [quarticG2InnerEta_eq_quarticG2Eta hφ₀ hφ₁, quarticG2InnerXi_def,
        quarticG2Td_eq_coeff_sub hc₀.ne', quarticG2Eta_def, quarticG2_coeffA0_at_beta3 hc₀ hc₁.le]
      ring
    have htd_ξ : quarticG2Td c ξ = 48 * (A - B) := quarticG2Td_eq_coeff_sub hc₀.ne' ξ
    linarith

/-- Semicircle parameter-level strict global optimality of `quarticG2InnerEta (Real.pi / 2)` in
`maxSimplifiedError` across all inner quartic $G^2$ parameters $\eta \in \mathbb{R}$. -/
theorem quarticG2Inner_strictly_optimal_simplified_pi_div_two {η : ℝ}
    (hin : IsInnerApprox (quarticG1Curve (Real.pi / 2) (√3 / 2) η))
    (hne : η ≠ quarticG2InnerEta (Real.pi / 2)) :
    maxSimplifiedError
        (quarticG1Curve (Real.pi / 2) (quarticG2InnerXi (Real.pi / 2))
          (quarticG2InnerEta (Real.pi / 2))) <
      maxSimplifiedError (quarticG1Curve (Real.pi / 2) (√3 / 2) η) := by
  have hg2 : 8 * (√3 / 2) ^ 2 + 6 * Real.cos (Real.pi / 2) * η - 6 = 0 := by
    rw [Real.cos_pi_div_two]; linear_combination 2 * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  have hφ₀ : (0 : ℝ) < Real.pi / 2 := by positivity
  obtain ⟨⟨hB, _⟩, hhalf_le⟩ :=
    le_maxSimplifiedError_of_g2_inner_half hφ₀.le (by linarith [Real.pi_pos]) hg2 hin
  set A := quarticG1CoeffA2 (Real.cos (Real.pi / 2)) (√3 / 2) η
  set B := quarticG1CoeffA0 (Real.cos (Real.pi / 2)) (√3 / 2) η
  set Astar := quarticG1CoeffA2 (Real.cos (Real.pi / 2))
    (quarticG2InnerXi (Real.pi / 2)) (quarticG2InnerEta (Real.pi / 2))
  have hmax_star : maxSimplifiedError
      (quarticG1Curve (Real.pi / 2) (quarticG2InnerXi (Real.pi / 2))
        (quarticG2InnerEta (Real.pi / 2))) = (27 / 256) * Astar := by
    dsimp [Astar]
    rw [maxSimplifiedError_quarticG2Inner hφ₀ le_rfl, quarticG2Inner_coeffA2 hφ₀ le_rfl]; ring
  rw [hmax_star]
  suffices hlt : Astar < A - 4 * B by linarith
  have hA_eq : A = (3 * η - 2 * √3) ^ 2 / 64 := by
    dsimp [A]; rw [quarticG1CoeffA2_cos hφ₀.le (by linarith [Real.pi_pos]),
      Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hB_eq : B = ((3 * η + 2 * √3) ^ 2 - 64) / 64 := by
    dsimp [B]; rw [quarticG1CoeffA0_cos hφ₀.le (by linarith [Real.pi_pos]),
      Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hAstar_eq : Astar = (8 - 4 * √3) ^ 2 / 64 := by
    dsimp [Astar]; rw [quarticG2InnerXi_pi_div_two, quarticG2InnerEta_pi_div_two,
      quarticG1CoeffA2_cos hφ₀.le (by linarith [Real.pi_pos]),
      Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hsq_le : (3 * η + 2 * √3) ^ 2 ≤ 64 := by rw [hB_eq] at hB; linarith
  have hlow : -8 ≤ 3 * η + 2 * √3 := by nlinarith
  have hhigh : 3 * η + 2 * √3 ≤ 8 := by nlinarith
  have hstrict_high : 3 * η < 8 - 2 * √3 := by
    refine lt_of_le_of_ne (by linarith) fun heq ↦ hne ?_
    rw [quarticG2InnerEta_pi_div_two]; linarith
  have hfac : 64 * ((A - 4 * B) - Astar) =
      (8 - 2 * √3 - 3 * η) * (9 * η + 24 + 14 * √3) := by
    rw [hA_eq, hB_eq, hAstar_eq]; ring
  have hf1 : 0 < 8 - 2 * √3 - 3 * η := by linarith
  have hf2 : 0 < 9 * η + 24 + 14 * √3 := by
    have hs3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hprod_pos : 0 < 64 * ((A - 4 * B) - Astar) := by rw [hfac]; exact mul_pos hf1 hf2
  linarith

/-- Parameter-level strict global optimality of `quarticG2InnerXi φ` in `maxRadialError` for
$0 < \varphi < \pi / 2$. -/
theorem quarticG2Inner_strictly_optimal_radial_param {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (hξ : 0 < ξ)
    (hin : IsInnerApprox (quarticG2Curve φ ξ)) (hne : ξ ≠ quarticG2InnerXi φ) :
    maxRadialError (quarticG1Curve φ (quarticG2InnerXi φ) (quarticG2InnerEta φ)) <
      maxRadialError (quarticG2Curve φ ξ) := by
  rw [maxRadialError_lt_iff_maxSimplifiedError_lt_of_isInnerApprox
    (continuous_quarticG1Curve _ _ _).continuousOn (continuous_quarticG2Curve _ _).continuousOn
    (isInnerApprox_quarticG2Inner hφ₀ hφ₁.le) hin]
  exact quarticG2Inner_strictly_optimal_simplified_param hφ₀ hφ₁ hξ hin hne

/-- Parameter-level strict global optimality of `quarticG2InnerXi φ` in `arcHausdorffDist` for
$0 < \varphi < \pi / 2$. -/
theorem quarticG2Inner_strictly_optimal_hausdorff_param {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (hξ : 0 < ξ)
    (hin : IsInnerApprox (quarticG2Curve φ ξ)) (hne : ξ ≠ quarticG2InnerXi φ) :
    arcHausdorffDist φ (quarticG1Curve φ (quarticG2InnerXi φ) (quarticG2InnerEta φ)) <
      arcHausdorffDist φ (quarticG2Curve φ ξ) := by
  rw [arcHausdorffDist_quarticG2Inner hφ₀ hφ₁.le]
  exact (quarticG2Inner_strictly_optimal_radial_param hφ₀ hφ₁ hξ hin hne).trans_le
    (maxRadialError_le_arcHausdorffDist hφ₀.le (continuous_quarticG2Curve _ _).continuousOn)

/-- Curve-level global unique optimality of the inner quartic $G^2$ approximant across all
abscissa-symmetric degree-at-most-$4$ $G^2$ inner circular arc approximants for
$0 < \varphi \le \pi / 2$, simultaneously in `maxSimplifiedError`, `maxRadialError`, and
`arcHausdorffDist`. -/
theorem quarticG2Inner_unique_optimal_curve {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hdeg : IsPlanarPolyCurveDeg 4 p) (hsym : IsAbscissaSymmetric p)
    (hg2 : IsG2ArcApprox φ p) (hin : IsInnerApprox p)
    (hne : p ≠ quarticG1Curve φ (quarticG2InnerXi φ) (quarticG2InnerEta φ)) :
    maxSimplifiedError (quarticG1Curve φ (quarticG2InnerXi φ) (quarticG2InnerEta φ)) <
        maxSimplifiedError p ∧
      maxRadialError (quarticG1Curve φ (quarticG2InnerXi φ) (quarticG2InnerEta φ)) <
        maxRadialError p ∧
      arcHausdorffDist φ (quarticG1Curve φ (quarticG2InnerXi φ) (quarticG2InnerEta φ)) <
        arcHausdorffDist φ p := by
  have hsimp_lt :
      maxSimplifiedError (quarticG1Curve φ (quarticG2InnerXi φ) (quarticG2InnerEta φ)) <
        maxSimplifiedError p ∧ ContinuousOn p (Icc (-1 : ℝ) 1) := by
    rcases eq_or_lt_of_le hφ₁ with rfl | hlt
    · obtain ⟨η, rfl, _⟩ :=
        (isPlanarPolyCurveDeg_four_symm_g2_pi_div_two_iff_quarticG1Curve p).mp ⟨hdeg, hsym, hg2⟩
      have hη_ne : η ≠ quarticG2InnerEta (Real.pi / 2) := fun heq ↦
        hne (by rw [quarticG2InnerXi_pi_div_two, heq])
      exact ⟨quarticG2Inner_strictly_optimal_simplified_pi_div_two hin hη_ne,
        (continuous_quarticG1Curve _ _ _).continuousOn⟩
    · have hc : Real.cos φ ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne'
      obtain ⟨ξ, ⟨hξ_pos, rfl⟩, _⟩ :=
        (isPlanarPolyCurveDeg_four_symm_g2_iff_quarticG2Curve hc p).mp ⟨hdeg, hsym, hg2⟩
      have hξ_ne : ξ ≠ quarticG2InnerXi φ := fun heq ↦
        hne (by rw [heq, quarticG2Curve_def, quarticG2InnerEta_eq_quarticG2Eta hφ₀ hlt])
      exact ⟨quarticG2Inner_strictly_optimal_simplified_param hφ₀ hlt hξ_pos hin hξ_ne,
        (continuous_quarticG2Curve _ _).continuousOn⟩
  have hrad_lt :
      maxRadialError (quarticG1Curve φ (quarticG2InnerXi φ) (quarticG2InnerEta φ)) <
        maxRadialError p := by
    rw [maxRadialError_lt_iff_maxSimplifiedError_lt_of_isInnerApprox
      (continuous_quarticG1Curve _ _ _).continuousOn hsimp_lt.2
      (isInnerApprox_quarticG2Inner hφ₀ hφ₁) hin]
    exact hsimp_lt.1
  refine ⟨hsimp_lt.1, hrad_lt, ?_⟩
  rw [arcHausdorffDist_quarticG2Inner hφ₀ hφ₁]
  exact hrad_lt.trans_le (maxRadialError_le_arcHausdorffDist hφ₀.le hsimp_lt.2)

end QuarticG2Inner

/-! ### 2. Optimal outer quartic $G^2$ approximant -/

section QuarticG2Outer

private lemma quarticG2Td_root_bundle {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    (∃! ξ, ξ ∈ Ici (quarticG2Delta2 c) ∧ quarticG2Td c ξ = 0) ∧
      ∀ ξ ∈ Ici (quarticG2Delta2 c), quarticG2Td c ξ = 0 →
        ξ ∈ Ioo (quarticG2Delta2 c) (quarticG2Beta3 c) := by
  have hcont : ContinuousOn (quarticG2Td c) (Ici (quarticG2Delta2 c)) := by
    rw [funext (quarticG2Td_def c)]; fun_prop
  exact existsUnique_root_Ici_of_strictMonoOn_of_pos
    (quarticG2Delta2_lt_beta3 hc₀.le hc₁) hcont (strictMonoOn_quarticG2Td_Ici hc₀ hc₁)
    (quarticG2Td_delta2_neg hc₀ hc₁) (quarticG2Td_beta3_pos hc₀ hc₁)

/-- For $0 < c < 1$, $\mathrm{td}(c, \cdot)$ has a unique zero on $[\delta_2(c), \infty)$. -/
theorem existsUnique_quarticG2Td_root_Ici {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    ∃! ξ, ξ ∈ Ici (quarticG2Delta2 c) ∧ quarticG2Td c ξ = 0 :=
  (quarticG2Td_root_bundle hc₀ hc₁).1

/-- For $0 < c < 1$, any zero of $\mathrm{td}(c, \cdot)$ on $[\delta_2(c), \infty)$ lies strictly
inside $(\delta_2(c), \beta_3(c))$. -/
theorem quarticG2Td_root_mem_Ioo {c ξ : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hξ : ξ ∈ Ici (quarticG2Delta2 c)) (htd : quarticG2Td c ξ = 0) :
    ξ ∈ Ioo (quarticG2Delta2 c) (quarticG2Beta3 c) :=
  (quarticG2Td_root_bundle hc₀ hc₁).2 ξ hξ htd

/-- Optimal outer quartic $G^2$ root $\xi^\land(c)$ as a function of $c = \cos\varphi$: the unique
root of $\mathrm{td}(c, \cdot)$ on $[\delta_2(c), \infty)$ for $0 < c < 1$, and $\sqrt{3} / 2$
otherwise. -/
noncomputable def quarticG2XiHat (c : ℝ) : ℝ :=
  if hc : 0 < c ∧ c < 1 then (existsUnique_quarticG2Td_root_Ici hc.1 hc.2).choose else √3 / 2

lemma quarticG2XiHat_def (c : ℝ) :
    quarticG2XiHat c =
      if hc : 0 < c ∧ c < 1 then (existsUnique_quarticG2Td_root_Ici hc.1 hc.2).choose
      else √3 / 2 := by rfl

@[simp, grind =] theorem quarticG2XiHat_zero : quarticG2XiHat 0 = √3 / 2 := by
  unfold quarticG2XiHat
  exact dite_eq_iff.mpr (Or.inr ⟨by norm_num, rfl⟩)

/-- Specification of `quarticG2XiHat c` on $0 < c < 1$: it lies in $(\delta_2(c), \beta_3(c))$ and
satisfies $\mathrm{td}(c, \xi^\land(c)) = 0$. -/
theorem quarticG2XiHat_spec {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    quarticG2XiHat c ∈ Ioo (quarticG2Delta2 c) (quarticG2Beta3 c) ∧
      quarticG2Td c (quarticG2XiHat c) = 0 := by
  have hc : 0 < c ∧ c < 1 := ⟨hc₀, hc₁⟩
  have heq : quarticG2XiHat c = (existsUnique_quarticG2Td_root_Ici hc.1 hc.2).choose := by
    unfold quarticG2XiHat; exact dite_eq_iff.mpr (Or.inl ⟨hc, rfl⟩)
  rw [heq]
  obtain ⟨hmem, htd⟩ := (existsUnique_quarticG2Td_root_Ici hc₀ hc₁).choose_spec.1
  exact ⟨quarticG2Td_root_mem_Ioo hc₀ hc₁ hmem htd, htd⟩

/-- Uniqueness characterization of `quarticG2XiHat c` on $[\delta_2(c), \infty)$ for
$0 < c < 1$. -/
theorem quarticG2XiHat_unique {c ξ : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hξ : ξ ∈ Ici (quarticG2Delta2 c)) (htd : quarticG2Td c ξ = 0) :
    ξ = quarticG2XiHat c :=
  (existsUnique_quarticG2Td_root_Ici hc₀ hc₁).unique ⟨hξ, htd⟩
    ⟨(quarticG2XiHat_spec hc₀ hc₁).1.1.le, (quarticG2XiHat_spec hc₀ hc₁).2⟩

theorem quarticG2XiHat_pos {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) : 0 < quarticG2XiHat c := by
  rcases eq_or_lt_of_le hc₀ with rfl | hpos
  · rw [quarticG2XiHat_zero]; positivity
  · have hg2 : 0 ≤ quarticG2Gamma2 c := by rw [quarticG2Gamma2_def]; positivity
    exact lt_of_le_of_lt hg2
      ((quarticG2Gamma2_lt_delta2 hc₀ hc₁).trans (quarticG2XiHat_spec hpos hc₁).1.1)

private lemma three_sub_four_xiHat_sq_div {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    (3 - 4 * quarticG2XiHat c ^ 2) / (3 * c) =
      (4 * quarticG2XiHat c ^ 2 - c * √(1 - c ^ 2) * quarticG2XiHat c + 1 - c ^ 2) /
        (3 * √(1 - c ^ 2) * quarticG2XiHat c) := by
  set ξ := quarticG2XiHat c
  have hξ_pos : 0 < ξ := quarticG2XiHat_pos hc₀.le hc₁
  have hs_pos : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have htd := (quarticG2XiHat_spec hc₀ hc₁).2
  rw [quarticG2Td_def] at htd
  have hc_ne : c ≠ 0 := hc₀.ne'
  have hs_ne : √(1 - c ^ 2) ≠ 0 := hs_pos.ne'
  have hξ_ne : ξ ≠ 0 := hξ_pos.ne'
  have hrel : 12 * √(1 - c ^ 2) * ξ * (3 - 4 * ξ ^ 2) =
      12 * c * (4 * ξ ^ 2 - c * √(1 - c ^ 2) * ξ + 1 - c ^ 2) := by
    have hmul : (48 * √(1 - c ^ 2) * ξ ^ 3 / c + 48 * ξ ^ 2 -
        12 * √(1 - c ^ 2) * (3 / c + c) * ξ + 12 * (1 - c ^ 2)) * c = 0 := by
      rw [htd, zero_mul]
    have hid : (48 * √(1 - c ^ 2) * ξ ^ 3 / c + 48 * ξ ^ 2 -
        12 * √(1 - c ^ 2) * (3 / c + c) * ξ + 12 * (1 - c ^ 2)) * c =
        12 * c * (4 * ξ ^ 2 - c * √(1 - c ^ 2) * ξ + 1 - c ^ 2) -
          12 * √(1 - c ^ 2) * ξ * (3 - 4 * ξ ^ 2) := by field_simp [hc_ne]; ring
    linarith
  rw [div_eq_div_iff (mul_ne_zero (by norm_num) hc_ne)
    (mul_ne_zero (mul_ne_zero (by norm_num) hs_ne) hξ_ne)]
  linear_combination (1 / 4) * hrel

private lemma xiHat_num_pos {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    0 < 4 * quarticG2XiHat c ^ 2 - c * √(1 - c ^ 2) * quarticG2XiHat c + 1 - c ^ 2 := by
  have hs2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hid : 4 * quarticG2XiHat c ^ 2 - c * √(1 - c ^ 2) * quarticG2XiHat c + 1 - c ^ 2 =
      (2 * quarticG2XiHat c - c * √(1 - c ^ 2) / 4) ^ 2 +
        (1 - c ^ 2) * (1 - c ^ 2 / 16) := by
    calc 4 * quarticG2XiHat c ^ 2 - c * √(1 - c ^ 2) * quarticG2XiHat c + 1 - c ^ 2
        = (2 * quarticG2XiHat c - c * √(1 - c ^ 2) / 4) ^ 2 + 1 - c ^ 2 -
            c ^ 2 * √(1 - c ^ 2) ^ 2 / 16 := by ring
      _ = (2 * quarticG2XiHat c - c * √(1 - c ^ 2) / 4) ^ 2 +
            (1 - c ^ 2) * (1 - c ^ 2 / 16) := by rw [hs2]; ring
  have hpos : 0 < (1 - c ^ 2) * (1 - c ^ 2 / 16) := mul_pos (by nlinarith) (by nlinarith)
  linarith [sq_nonneg (2 * quarticG2XiHat c - c * √(1 - c ^ 2) / 4)]

/-- Right-hand quarter-turn limit $\lim_{c \to 0^+} \xi^\land(c) = \frac{\sqrt{3}}{2}$. -/
theorem tendsto_quarticG2XiHat_zero_right :
    Tendsto quarticG2XiHat (𝓝[>] (0 : ℝ)) (𝓝 (√3 / 2)) := by
  let g60 : ℝ → ℝ := fun c ↦ 60 * c
  have h60 : Tendsto g60 (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hg_cont : Continuous g60 := by dsimp [g60]; fun_prop
    have ht := (hg_cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hg0 : g60 0 = 0 := by dsimp [g60]; norm_num
    rwa [hg0] at ht
  have hsq_tendsto : Tendsto (fun c ↦ 3 - 4 * quarticG2XiHat c ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h60 ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with c hc
      have hdiv_pos : 0 < (3 - 4 * quarticG2XiHat c ^ 2) / (3 * c) := by
        rw [three_sub_four_xiHat_sq_div hc.1 hc.2]
        have hs : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hc.1, hc.2])
        have hξ : 0 < quarticG2XiHat c := quarticG2XiHat_pos hc.1.le hc.2
        exact div_pos (xiHat_num_pos hc.1 hc.2) (by positivity)
      exact (div_pos_iff_of_pos_right (by linarith [hc.1])).mp hdiv_pos |>.le
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with c hc
      have hc0 : 0 < c := hc.1
      have hc_half : c < 1 / 2 := hc.2
      have hc1 : c < 1 := by linarith
      have hc2_lt : c ^ 2 < 1 := by nlinarith
      have hc4_lt : c ^ 4 < 1 := by nlinarith
      have hs_pos : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
      have hs_le : √(1 - c ^ 2) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
      have hd2_gt : 1 / 6 ≤ quarticG2Delta2 c := by
        rw [quarticG2Delta2_def]
        have hD_gt : 2 ≤ √(9 - 2 * c ^ 2 - 3 * c ^ 4) := by
          have h4 : √(4 : ℝ) ≤ √(9 - 2 * c ^ 2 - 3 * c ^ 4) :=
            Real.sqrt_le_sqrt (by linarith)
          have h4_eq : √(4 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith
        rw [le_div_iff₀ (by positivity)]; linarith
      have hξ_ge : 1 / 6 ≤ quarticG2XiHat c :=
        hd2_gt.trans (quarticG2XiHat_spec hc0 hc1).1.1.le
      have hξ_le : quarticG2XiHat c ≤ 1 := by
        have hb3 : quarticG2XiHat c ≤ quarticG2Alpha2 c :=
          (quarticG2XiHat_spec hc0 hc1).1.2.le.trans (quarticG2Beta3_le_alpha2 hc0.le hc1.le)
        have ha2 : quarticG2Alpha2 c ≤ 1 := by
          rw [quarticG2Alpha2_def]
          have h3_le : √(3 + c ^ 2) ≤ 2 :=
            Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
          have h3_ge : c ≤ √(3 + c ^ 2) := by
            have h1 : √(c ^ 2) ≤ √(3 + c ^ 2) := Real.sqrt_le_sqrt (by linarith)
            rwa [Real.sqrt_sq hc0.le] at h1
          have hdiff_le : √(3 + c ^ 2) - c ≤ 2 := by linarith
          have hdiff_nn : 0 ≤ √(3 + c ^ 2) - c := by linarith
          have hprod_le : √(1 - c ^ 2) * (√(3 + c ^ 2) - c) ≤ 1 * 2 :=
            mul_le_mul hs_le hdiff_le hdiff_nn (by norm_num)
          linarith
        exact hb3.trans ha2
      have hs_ge : 1 / 2 ≤ √(1 - c ^ 2) := by
        have hquarter : √(1 / 4 : ℝ) ≤ √(1 - c ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        have hq_eq : √(1 / 4 : ℝ) = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      have hden_ge : 1 / 4 ≤ 3 * √(1 - c ^ 2) * quarticG2XiHat c := by nlinarith
      have hnum_le : 4 * quarticG2XiHat c ^ 2 - c * √(1 - c ^ 2) * quarticG2XiHat c +
          1 - c ^ 2 ≤ 5 := by
        have hξ_pos : 0 ≤ quarticG2XiHat c := by linarith
        have hnn : 0 ≤ c * √(1 - c ^ 2) * quarticG2XiHat c :=
          mul_nonneg (mul_nonneg hc0.le hs_pos.le) hξ_pos
        nlinarith [sq_nonneg c]
      have hdiv_le : (3 - 4 * quarticG2XiHat c ^ 2) / (3 * c) ≤ 20 := by
        rw [three_sub_four_xiHat_sq_div hc0 hc1, div_le_iff₀ (by linarith)]
        linarith
      dsimp [g60]
      exact (div_le_iff₀ (by linarith)).mp hdiv_le |>.trans (by linarith)
  have hx2 : Tendsto (fun c ↦ quarticG2XiHat c ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (3 / 4)) := by
    have h1 := (tendsto_const_nhds (x := (3 : ℝ)).sub hsq_tendsto).div_const 4
    have heq : (3 - (0 : ℝ)) / 4 = 3 / 4 := by norm_num
    rw [heq] at h1
    exact h1.congr fun c ↦ by ring
  have hsqrt : Tendsto (fun c ↦ √(quarticG2XiHat c ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 (√(3 / 4))) :=
    (Real.continuous_sqrt.tendsto (3 / 4)).comp hx2
  have hval : √(3 / 4) = √3 / 2 := by
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_div (by norm_num), h4]
  rw [hval] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with c hc
  exact Real.sqrt_sq (quarticG2XiHat_pos hc.1.le hc.2).le

/-- Right-hand quarter-turn limit
$\lim_{c \to 0^+} \frac{3 - 4\xi^\land(c)^2}{3c} = \frac{8\sqrt{3}}{9}$. -/
theorem tendsto_quarticG2Eta_xiHat_zero_right :
    Tendsto (fun c ↦ (3 - 4 * quarticG2XiHat c ^ 2) / (3 * c))
      (𝓝[>] (0 : ℝ)) (𝓝 (8 * √3 / 9)) := by
  have hx := tendsto_quarticG2XiHat_zero_right
  have hc : Tendsto (fun c : ℝ ↦ c) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let sfun : ℝ → ℝ := fun c ↦ √(1 - c ^ 2)
  have hs_cont : Continuous sfun := by dsimp [sfun]; fun_prop
  have hs : Tendsto sfun (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h0 : sfun 0 = 1 := by dsimp [sfun]; norm_num
    rw [← h0]; exact (hs_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnum := (((hx.pow 2).const_mul 4).sub ((hc.mul hs).mul hx)).add
    (tendsto_const_nhds (x := (1 : ℝ))) |>.sub (hc.pow 2)
  have hden := (hs.const_mul 3).mul hx
  have hden_ne : (3 : ℝ) * 1 * (√3 / 2) ≠ 0 := by positivity
  have hquot := hnum.div hden hden_ne
  have hval : (4 * (√3 / 2) ^ 2 - 0 * 1 * (√3 / 2) + 1 - 0 ^ 2) / (3 * 1 * (√3 / 2)) =
      8 * √3 / 9 := by
    have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnum_eq : 4 * (√3 / 2) ^ 2 - 0 * 1 * (√3 / 2) + 1 - 0 ^ 2 = 4 := by
      rw [div_pow, hsq3]; norm_num
    rw [hnum_eq, div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination -12 * hsq3
  rw [hval] at hquot
  refine hquot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with c hc_mem
  exact (three_sub_four_xiHat_sq_div hc_mem.1 hc_mem.2).symm

/-- Optimal outer quartic $G^2$ tangent-length parameter
$\xi^\land(\varphi) = \xi^\land(\cos\varphi)$. -/
noncomputable def quarticG2OuterXi (φ : ℝ) : ℝ := quarticG2XiHat (Real.cos φ)
lemma quarticG2OuterXi_def (φ : ℝ) : quarticG2OuterXi φ = quarticG2XiHat (Real.cos φ) := by rfl

/-- Optimal outer quartic $G^2$ middle control abscissa $\eta^\land(\varphi)$: equal to
`quarticG2Eta φ (quarticG2OuterXi φ)` when $\cos\varphi \neq 0$, and $\frac{8\sqrt{3}}{9}$ when
$\cos\varphi = 0$. -/
noncomputable def quarticG2OuterEta (φ : ℝ) : ℝ :=
  if Real.cos φ = 0 then 8 * √3 / 9 else quarticG2Eta φ (quarticG2OuterXi φ)
lemma quarticG2OuterEta_def (φ : ℝ) :
    quarticG2OuterEta φ =
      if Real.cos φ = 0 then 8 * √3 / 9 else quarticG2Eta φ (quarticG2OuterXi φ) := by rfl

@[simp, grind =] theorem quarticG2OuterXi_pi_div_two :
    quarticG2OuterXi (Real.pi / 2) = √3 / 2 := by
  rw [quarticG2OuterXi_def, Real.cos_pi_div_two, quarticG2XiHat_zero]

@[simp, grind =] theorem quarticG2OuterEta_pi_div_two :
    quarticG2OuterEta (Real.pi / 2) = 8 * √3 / 9 := by
  rw [quarticG2OuterEta_def, Real.cos_pi_div_two]
  exact ite_eq_iff.mpr (Or.inl ⟨rfl, rfl⟩)

theorem quarticG2OuterEta_eq_quarticG2Eta {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    quarticG2OuterEta φ = quarticG2Eta φ (quarticG2OuterXi φ) := by
  have hc : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩).ne'
  rw [quarticG2OuterEta_def]
  exact ite_eq_iff.mpr (Or.inr ⟨hc, rfl⟩)

theorem quarticG2OuterXi_pos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < quarticG2OuterXi φ := by
  rw [quarticG2OuterXi_def]
  exact quarticG2XiHat_pos (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩)
    (cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁)

theorem quarticG2OuterEta_pos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < quarticG2OuterEta φ := by
  rcases eq_or_lt_of_le hφ₁ with rfl | hlt
  · rw [quarticG2OuterEta_pi_div_two]; positivity
  · have hc₀ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    have hc₁ : Real.cos φ < 1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
    rw [quarticG2OuterEta_eq_quarticG2Eta hφ₀ hlt, quarticG2Eta_def, quarticG2OuterXi_def,
      three_sub_four_xiHat_sq_div hc₀ hc₁]
    have hs : 0 < √(1 - Real.cos φ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    have hξ : 0 < quarticG2XiHat (Real.cos φ) := quarticG2XiHat_pos hc₀.le hc₁
    exact div_pos (xiHat_num_pos hc₀ hc₁) (by positivity)

private lemma quarticG2Outer_curvature_rel {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    8 * quarticG2OuterXi φ ^ 2 + 6 * Real.cos φ * quarticG2OuterEta φ - 6 = 0 := by
  rcases eq_or_lt_of_le hφ₁ with rfl | hlt
  · rw [quarticG2OuterXi_pi_div_two, Real.cos_pi_div_two]
    linear_combination 2 * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  · rw [quarticG2OuterEta_eq_quarticG2Eta hφ₀ hlt]
    exact quarticG2_curvature_rel
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne' _

private lemma quarticG2Outer_coeffA2_eq_coeffA0 {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    quarticG1CoeffA2 (Real.cos φ) (quarticG2OuterXi φ) (quarticG2OuterEta φ) =
      quarticG1CoeffA0 (Real.cos φ) (quarticG2OuterXi φ) (quarticG2OuterEta φ) := by
  rcases eq_or_lt_of_le hφ₁ with rfl | hlt
  · rw [quarticG2OuterXi_pi_div_two, quarticG2OuterEta_pi_div_two,
      quarticG1CoeffA2_cos (by positivity) (by linarith [Real.pi_pos]),
      quarticG1CoeffA0_cos (by positivity) (by linarith [Real.pi_pos]),
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination -(1 / 3) * hsq3
  · have hc₀ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    have hc₁ : Real.cos φ < 1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
    have htd : quarticG2Td (Real.cos φ) (quarticG2OuterXi φ) = 0 := by
      rw [quarticG2OuterXi_def]; exact (quarticG2XiHat_spec hc₀ hc₁).2
    rw [quarticG2OuterEta_eq_quarticG2Eta hφ₀ hlt]
    have hsub := quarticG2Td_eq_coeff_sub hc₀.ne' (quarticG2OuterXi φ)
    linarith

/-- Exact degree-eight profile representation of the simplified radial error of the optimal outer
quartic $G^2$ curve across all $0 < \varphi \le \pi / 2$. -/
theorem simplifiedRadialError_quarticG2Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (t : ℝ) :
    simplifiedRadialError (quarticG1Curve φ (quarticG2OuterXi φ) (quarticG2OuterEta φ)) t =
      quarticG1CoeffA0 (Real.cos φ) (quarticG2OuterXi φ) (quarticG2OuterEta φ) *
        (1 - t ^ 2) ^ 4 := by
  rw [simplifiedRadialError_quarticG1Curve_eq_quarticG2Reduced hφ₀.le
      (by linarith [Real.pi_pos]) (quarticG2Outer_curvature_rel hφ₀ hφ₁),
    quarticG2Outer_coeffA2_eq_coeffA0 hφ₀ hφ₁, quarticG2Reduced_def]; ring

/-- The optimal outer quartic $G^2$ curve is an outer approximant across all
$0 < \varphi \le \pi / 2$. -/
theorem isOuterApprox_quarticG2Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    IsOuterApprox (quarticG1Curve φ (quarticG2OuterXi φ) (quarticG2OuterEta φ)) := by
  rw [isOuterApprox_def]; intro t ht
  rw [simplifiedRadialError_quarticG2Outer hφ₀ hφ₁,
    ← quarticG2Outer_coeffA2_eq_coeffA0 hφ₀ hφ₁]
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  exact mul_nonneg (quarticG1CoeffA2_nonneg _ _ _) (pow_nonneg ht2 4)

/-- The optimal outer quartic $G^2$ curve satisfies $G^2$ circular arc continuity across all
$0 < \varphi \le \pi / 2$. -/
theorem isG2ArcApprox_quarticG2Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    IsG2ArcApprox φ (quarticG1Curve φ (quarticG2OuterXi φ) (quarticG2OuterEta φ)) := by
  rcases eq_or_lt_of_le hφ₁ with rfl | hlt
  · rw [quarticG2OuterXi_pi_div_two]; exact isG2ArcApprox_quarticG1Curve_pi_div_two _
  · rw [quarticG2OuterEta_eq_quarticG2Eta hφ₀ hlt, ← quarticG2Curve_def]
    exact isG2ArcApprox_quarticG2Curve
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne'
      (quarticG2OuterXi_pos hφ₀ hφ₁)

/-- Exact uniform simplified radial error of the optimal outer quartic $G^2$ approximant across all
$0 < \varphi \le \pi / 2$, attained at $t = 0$. -/
theorem maxSimplifiedError_quarticG2Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    maxSimplifiedError (quarticG1Curve φ (quarticG2OuterXi φ) (quarticG2OuterEta φ)) =
      quarticG1CoeffA0 (Real.cos φ) (quarticG2OuterXi φ) (quarticG2OuterEta φ) := by
  have hB_nn : 0 ≤ quarticG1CoeffA0 (Real.cos φ) (quarticG2OuterXi φ) (quarticG2OuterEta φ) := by
    rw [← quarticG2Outer_coeffA2_eq_coeffA0 hφ₀ hφ₁]; exact quarticG1CoeffA2_nonneg _ _ _
  refine maxSimplifiedError_eq_of_bound_and_attained
    (continuous_quarticG1Curve _ _ _).continuousOn (fun t ht ↦ ?_)
    (t₀ := 0) ⟨by norm_num, by norm_num⟩ ?_
  · rw [simplifiedRadialError_quarticG2Outer hφ₀ hφ₁]
    have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hp4 : (1 - t ^ 2) ^ 4 ≤ 1 := pow_le_one₀ ht2 (by nlinarith [sq_nonneg t])
    rw [abs_of_nonneg (mul_nonneg hB_nn (pow_nonneg ht2 4))]
    exact mul_le_of_le_one_right hB_nn hp4
  · rw [simplifiedRadialError_quarticG2Outer hφ₀ hφ₁]
    have hmul1 : quarticG1CoeffA0 (Real.cos φ) (quarticG2OuterXi φ) (quarticG2OuterEta φ) *
        (1 - (0 : ℝ) ^ 2) ^ 4 =
        quarticG1CoeffA0 (Real.cos φ) (quarticG2OuterXi φ) (quarticG2OuterEta φ) := by ring
    rw [hmul1, abs_of_nonneg hB_nn]

/-- Semicircle uniform simplified error evaluation `maxSimplifiedError = 1 / 48` at
$\varphi = \pi / 2$. -/
theorem maxSimplifiedError_quarticG2Outer_pi_div_two :
    maxSimplifiedError
      (quarticG1Curve (Real.pi / 2) (quarticG2OuterXi (Real.pi / 2))
        (quarticG2OuterEta (Real.pi / 2))) = 1 / 48 := by
  have hφ₀ : (0 : ℝ) < Real.pi / 2 := by positivity
  rw [maxSimplifiedError_quarticG2Outer hφ₀ le_rfl, quarticG2OuterXi_pi_div_two,
    quarticG2OuterEta_pi_div_two, quarticG1CoeffA0_cos hφ₀.le (by linarith [Real.pi_pos]),
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (49 / 144) * hsq3

/-- Exact uniform radial error of the optimal outer quartic $G^2$ approximant across all
$0 < \varphi \le \pi / 2$. -/
theorem maxRadialError_quarticG2Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    maxRadialError (quarticG1Curve φ (quarticG2OuterXi φ) (quarticG2OuterEta φ)) =
      √(1 + quarticG1CoeffA0 (Real.cos φ) (quarticG2OuterXi φ) (quarticG2OuterEta φ)) - 1 := by
  rw [maxRadialError_eq_of_isOuterApprox (continuous_quarticG1Curve _ _ _).continuousOn
      (isOuterApprox_quarticG2Outer hφ₀ hφ₁),
    maxSimplifiedError_quarticG2Outer hφ₀ hφ₁]

/-- Exact Hausdorff distance coincidence for the optimal outer quartic $G^2$ approximant across all
$0 < \varphi \le \pi / 2$. -/
theorem arcHausdorffDist_quarticG2Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    arcHausdorffDist φ (quarticG1Curve φ (quarticG2OuterXi φ) (quarticG2OuterEta φ)) =
      maxRadialError (quarticG1Curve φ (quarticG2OuterXi φ) (quarticG2OuterEta φ)) := by
  have hc₀ : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩
  have hle_a2 : quarticG2OuterXi φ ≤ quarticG2Alpha2 (Real.cos φ) := by
    rcases eq_or_lt_of_le hφ₁ with rfl | hlt
    · rw [quarticG2OuterXi_pi_div_two, quarticG2Alpha2_def, Real.cos_pi_div_two]
      norm_num
    · have hc_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
      have hc₁ : Real.cos φ < 1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
      rw [quarticG2OuterXi_def]
      exact (quarticG2XiHat_spec hc_pos hc₁).1.2.le.trans (quarticG2Beta3_le_alpha2 hc₀ hc₁.le)
  exact arcHausdorffDist_quarticG1Curve_eq_maxRadialError hφ₀ hφ₁ (quarticG2OuterXi_pos hφ₀ hφ₁)
    ((mul_le_mul_of_nonneg_right hle_a2 hc₀).trans (quarticG2Alpha2_mul_cos_le_sin hφ₀ hφ₁))
    (quarticG2OuterEta_pos hφ₀ hφ₁)

private lemma le_maxSimplifiedError_of_g2_outer_zero {φ ξ η : ℝ}
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi)
    (hg2 : 8 * ξ ^ 2 + 6 * Real.cos φ * η - 6 = 0)
    (hout : IsOuterApprox (quarticG1Curve φ ξ η)) :
    (0 ≤ quarticG1CoeffA0 (Real.cos φ) ξ η ∧
      quarticG1CoeffA2 (Real.cos φ) ξ η ≤ quarticG1CoeffA0 (Real.cos φ) ξ η) ∧
    quarticG1CoeffA0 (Real.cos φ) ξ η ≤ maxSimplifiedError (quarticG1Curve φ ξ η) := by
  set A := quarticG1CoeffA2 (Real.cos φ) ξ η
  set B := quarticG1CoeffA0 (Real.cos φ) ξ η
  have hred := simplifiedRadialError_quarticG1Curve_eq_quarticG2Reduced hφ₀ hφ₁ hg2
  have ⟨hB, hBA⟩ := (quarticG2Reduced_nonneg_on_Icc_iff A B).mp fun t ht ↦ by
    rw [← hred t]; exact (isOuterApprox_def _).mp hout t ht
  refine ⟨⟨hB, by linarith⟩, ?_⟩
  have hmem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hval : simplifiedRadialError (quarticG1Curve φ ξ η) 0 = B := by
    rw [hred 0, quarticG2Reduced_def]; ring
  refine le_maxSimplifiedError_of_mem (continuous_quarticG1Curve _ _ _).continuousOn hmem ?_
  rw [hval, abs_of_nonneg hB]

/-- Parameter-level strict global optimality of `quarticG2OuterXi φ` in `maxSimplifiedError` across
all outer quartic $G^2$ parameters $\xi > 0$ for $0 < \varphi < \pi / 2$. -/
theorem quarticG2Outer_strictly_optimal_simplified_param {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (hξ : 0 < ξ)
    (hout : IsOuterApprox (quarticG2Curve φ ξ)) (hne : ξ ≠ quarticG2OuterXi φ) :
    maxSimplifiedError (quarticG1Curve φ (quarticG2OuterXi φ) (quarticG2OuterEta φ)) <
      maxSimplifiedError (quarticG2Curve φ ξ) := by
  set c := Real.cos φ
  have hc₀ : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩
  have hc₁ : c < 1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁.le
  rw [quarticG2Curve_def] at hout ⊢
  obtain ⟨⟨_, hA_le_B⟩, hB_le_max⟩ := le_maxSimplifiedError_of_g2_outer_zero hφ₀.le
    (by linarith [Real.pi_pos]) (quarticG2_curvature_rel hc₀.ne' ξ) hout
  rw [maxSimplifiedError_quarticG2Outer hφ₀ hφ₁.le, ← quarticG2Outer_coeffA2_eq_coeffA0 hφ₀ hφ₁.le]
  obtain ⟨⟨hd2_lt_hat, hhat_lt_b3⟩, htd_hat⟩ := quarticG2XiHat_spec hc₀ hc₁
  have hξ_lt_hat : ξ < quarticG2XiHat c := by
    rcases lt_trichotomy ξ (quarticG2XiHat c) with hlt | heq | hgt
    · exact hlt
    · exact (hne (heq.trans (quarticG2OuterXi_def φ).symm)).elim
    · exfalso
      have htd_pos : 0 < quarticG2Td c ξ := by
        rw [← htd_hat]
        exact strictMonoOn_quarticG2Td_Ici hc₀ hc₁ (mem_Ici.mpr hd2_lt_hat.le)
          (mem_Ici.mpr (hd2_lt_hat.le.trans hgt.le)) hgt
      have htd_eq := quarticG2Td_eq_coeff_sub hc₀.ne' ξ
      linarith
  have hA_lt : quarticG1CoeffA2 c (quarticG2OuterXi φ) (quarticG2OuterEta φ) <
      quarticG1CoeffA2 c ξ (quarticG2Eta φ ξ) := by
    rw [quarticG2OuterEta_eq_quarticG2Eta hφ₀ hφ₁, quarticG2OuterXi_def, quarticG2Eta_def,
      quarticG2Eta_def]
    exact quarticG2_coeffA2_strictAnti hc₀ hc₁ hξ.le hξ_lt_hat
      (hhat_lt_b3.le.trans (quarticG2Beta3_le_alpha2 hc₀.le hc₁.le))
  linarith

/-- Semicircle parameter-level strict global optimality of `quarticG2OuterEta (Real.pi / 2)` in
`maxSimplifiedError` across all outer quartic $G^2$ parameters $\eta \in \mathbb{R}$. -/
theorem quarticG2Outer_strictly_optimal_simplified_pi_div_two {η : ℝ}
    (hout : IsOuterApprox (quarticG1Curve (Real.pi / 2) (√3 / 2) η))
    (hne : η ≠ quarticG2OuterEta (Real.pi / 2)) :
    maxSimplifiedError
        (quarticG1Curve (Real.pi / 2) (quarticG2OuterXi (Real.pi / 2))
          (quarticG2OuterEta (Real.pi / 2))) <
      maxSimplifiedError (quarticG1Curve (Real.pi / 2) (√3 / 2) η) := by
  have hg2 : 8 * (√3 / 2) ^ 2 + 6 * Real.cos (Real.pi / 2) * η - 6 = 0 := by
    rw [Real.cos_pi_div_two]; linear_combination 2 * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  have hφ₀ : (0 : ℝ) < Real.pi / 2 := by positivity
  obtain ⟨⟨_, hA_le_B⟩, hB_le_max⟩ :=
    le_maxSimplifiedError_of_g2_outer_zero hφ₀.le (by linarith [Real.pi_pos]) hg2 hout
  rw [maxSimplifiedError_quarticG2Outer_pi_div_two]
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hA_eq : quarticG1CoeffA2 (Real.cos (Real.pi / 2)) (√3 / 2) η =
      (3 * η - 2 * √3) ^ 2 / 64 := by
    rw [quarticG1CoeffA2_cos hφ₀.le (by linarith [Real.pi_pos]),
      Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hB_eq : quarticG1CoeffA0 (Real.cos (Real.pi / 2)) (√3 / 2) η =
      ((3 * η + 2 * √3) ^ 2 - 64) / 64 := by
    rw [quarticG1CoeffA0_cos hφ₀.le (by linarith [Real.pi_pos]),
      Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hge_64 : 64 ≤ 24 * √3 * η := by rw [hA_eq, hB_eq] at hA_le_B; linarith
  have hgt_64 : 64 < 24 * √3 * η := by
    refine lt_of_le_of_ne hge_64 fun heq ↦ hne ?_
    rw [quarticG2OuterEta_pi_div_two]
    have hm : √3 * (24 * √3 * η - 64) = 0 := by rw [← heq, sub_self, mul_zero]
    linear_combination (1 / 72) * hm - (1 / 3) * η * hsq3
  have hsub_gt : 2 * √3 / 3 < 3 * η - 2 * √3 := by
    have hm : 8 * √3 * (2 * √3 / 3) < 8 * √3 * (3 * η - 2 * √3) := by
      have hL : 8 * √3 * (2 * √3 / 3) = (16 / 3) * √3 ^ 2 := by ring
      have hR : 8 * √3 * (3 * η - 2 * √3) = 24 * √3 * η - 16 * √3 ^ 2 := by ring
      rw [hL, hR, hsq3]; linarith
    exact lt_of_mul_lt_mul_left hm (by positivity)
  have hA_gt : 1 / 48 < (3 * η - 2 * √3) ^ 2 / 64 := by
    have hsq_gt : (2 * √3 / 3) ^ 2 < (3 * η - 2 * √3) ^ 2 := by nlinarith
    have hval : (2 * √3 / 3) ^ 2 / 64 = 1 / 48 := by linear_combination (1 / 144) * hsq3
    linarith
  linarith [hA_eq]

/-- Parameter-level strict global optimality of `quarticG2OuterXi φ` in `maxRadialError` for
$0 < \varphi < \pi / 2$. -/
theorem quarticG2Outer_strictly_optimal_radial_param {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (hξ : 0 < ξ)
    (hout : IsOuterApprox (quarticG2Curve φ ξ)) (hne : ξ ≠ quarticG2OuterXi φ) :
    maxRadialError (quarticG1Curve φ (quarticG2OuterXi φ) (quarticG2OuterEta φ)) <
      maxRadialError (quarticG2Curve φ ξ) := by
  rw [maxRadialError_lt_iff_maxSimplifiedError_lt_of_isOuterApprox
    (continuous_quarticG1Curve _ _ _).continuousOn (continuous_quarticG2Curve _ _).continuousOn
    (isOuterApprox_quarticG2Outer hφ₀ hφ₁.le) hout]
  exact quarticG2Outer_strictly_optimal_simplified_param hφ₀ hφ₁ hξ hout hne

/-- Parameter-level strict global optimality of `quarticG2OuterXi φ` in `arcHausdorffDist` for
$0 < \varphi < \pi / 2$. -/
theorem quarticG2Outer_strictly_optimal_hausdorff_param {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) (hξ : 0 < ξ)
    (hout : IsOuterApprox (quarticG2Curve φ ξ)) (hne : ξ ≠ quarticG2OuterXi φ) :
    arcHausdorffDist φ (quarticG1Curve φ (quarticG2OuterXi φ) (quarticG2OuterEta φ)) <
      arcHausdorffDist φ (quarticG2Curve φ ξ) := by
  rw [arcHausdorffDist_quarticG2Outer hφ₀ hφ₁.le]
  exact (quarticG2Outer_strictly_optimal_radial_param hφ₀ hφ₁ hξ hout hne).trans_le
    (maxRadialError_le_arcHausdorffDist hφ₀.le (continuous_quarticG2Curve _ _).continuousOn)

/-- Curve-level global unique optimality of the outer quartic $G^2$ approximant across all
abscissa-symmetric degree-at-most-$4$ $G^2$ outer circular arc approximants for
$0 < \varphi \le \pi / 2$, simultaneously in `maxSimplifiedError`, `maxRadialError`, and
`arcHausdorffDist`. -/
theorem quarticG2Outer_unique_optimal_curve {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hdeg : IsPlanarPolyCurveDeg 4 p) (hsym : IsAbscissaSymmetric p)
    (hg2 : IsG2ArcApprox φ p) (hout : IsOuterApprox p)
    (hne : p ≠ quarticG1Curve φ (quarticG2OuterXi φ) (quarticG2OuterEta φ)) :
    maxSimplifiedError (quarticG1Curve φ (quarticG2OuterXi φ) (quarticG2OuterEta φ)) <
        maxSimplifiedError p ∧
      maxRadialError (quarticG1Curve φ (quarticG2OuterXi φ) (quarticG2OuterEta φ)) <
        maxRadialError p ∧
      arcHausdorffDist φ (quarticG1Curve φ (quarticG2OuterXi φ) (quarticG2OuterEta φ)) <
        arcHausdorffDist φ p := by
  have hsimp_lt :
      maxSimplifiedError (quarticG1Curve φ (quarticG2OuterXi φ) (quarticG2OuterEta φ)) <
        maxSimplifiedError p ∧ ContinuousOn p (Icc (-1 : ℝ) 1) := by
    rcases eq_or_lt_of_le hφ₁ with rfl | hlt
    · obtain ⟨η, rfl, _⟩ :=
        (isPlanarPolyCurveDeg_four_symm_g2_pi_div_two_iff_quarticG1Curve p).mp ⟨hdeg, hsym, hg2⟩
      have hη_ne : η ≠ quarticG2OuterEta (Real.pi / 2) := fun heq ↦
        hne (by rw [quarticG2OuterXi_pi_div_two, heq])
      exact ⟨quarticG2Outer_strictly_optimal_simplified_pi_div_two hout hη_ne,
        (continuous_quarticG1Curve _ _ _).continuousOn⟩
    · have hc : Real.cos φ ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne'
      obtain ⟨ξ, ⟨hξ_pos, rfl⟩, _⟩ :=
        (isPlanarPolyCurveDeg_four_symm_g2_iff_quarticG2Curve hc p).mp ⟨hdeg, hsym, hg2⟩
      have hξ_ne : ξ ≠ quarticG2OuterXi φ := fun heq ↦
        hne (by rw [heq, quarticG2Curve_def, quarticG2OuterEta_eq_quarticG2Eta hφ₀ hlt])
      exact ⟨quarticG2Outer_strictly_optimal_simplified_param hφ₀ hlt hξ_pos hout hξ_ne,
        (continuous_quarticG2Curve _ _).continuousOn⟩
  have hrad_lt :
      maxRadialError (quarticG1Curve φ (quarticG2OuterXi φ) (quarticG2OuterEta φ)) <
        maxRadialError p := by
    rw [maxRadialError_lt_iff_maxSimplifiedError_lt_of_isOuterApprox
      (continuous_quarticG1Curve _ _ _).continuousOn hsimp_lt.2
      (isOuterApprox_quarticG2Outer hφ₀ hφ₁) hout]
    exact hsimp_lt.1
  refine ⟨hsimp_lt.1, hrad_lt, ?_⟩
  rw [arcHausdorffDist_quarticG2Outer hφ₀ hφ₁]
  exact hrad_lt.trans_le (maxRadialError_le_arcHausdorffDist hφ₀.le hsimp_lt.2)

end QuarticG2Outer

end Papers.arxiv_2401_09129
