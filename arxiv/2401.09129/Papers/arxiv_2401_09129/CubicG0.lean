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

public import Papers.arxiv_2401_09129.CubicG0Family

/-!
# Optimal Inner and Outer Cubic $G^0$ Circular Arc Approximants

This module completes the formalization of Section 6 of Ada Šadl Praprotnik,
Aleš Vavpetič, and Emil Žagar, *Optimal one-sided approximants of circular arc*
(`arXiv:2401.09129v1`) on top of `Papers.arxiv_2401_09129.CubicG0Family`:

1. **Global optimality of the inner cubic $G^0$ approximant (Subsection 6.1, Lemma 3 and
   Theorem 4)**: positivity of the parameter-box slope expression, the triangle-vs.-ellipse
   positivity lemma at $t = 1 / 2$, and strict global optimality of
   `(cubicG0InnerXi φ, cubicG0InnerEta φ)` across all $0 < \varphi \le \pi / 2$ in
   `Papers.arxiv_2401_09129.maxSimplifiedError`, `Papers.arxiv_2401_09129.maxRadialError`, and
   `Papers.arxiv_2401_09129.arcHausdorffDist` (both at parameter level and over all
   abscissa-symmetric degree-at-most-$3$ $G^0$ inner approximants).
2. **Optimal outer cubic $G^0$ approximant (Subsection 6.2)**: the explicit outer parameters
   `Papers.arxiv_2401_09129.cubicG0OuterXi` and `Papers.arxiv_2401_09129.cubicG0OuterEta`, $G^1$
   geometric continuity (`Papers.arxiv_2401_09129.isG1ArcApprox_cubicG0Outer`), exact endpoint
   planar signed curvature $1 - (1 - \cos\varphi)^2 / 4 < 1$
   (`Papers.arxiv_2401_09129.not_isG2ArcApprox_cubicG0Outer`), exact error profile, and strict
   global optimality across all $0 < \varphi \le \pi / 2$.

## Main declarations

- Subsection 6.1 (`\label{lem:cubicG0}` and Theorem 4):
  `Papers.arxiv_2401_09129.cubicG0_box_slope_pos`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG0Curve_half_pos_of_deriv_lt`,
  `Papers.arxiv_2401_09129.cubicG0Inner_strictly_optimal_simplified`,
  `Papers.arxiv_2401_09129.cubicG0Inner_strictly_optimal_simplified_pos_xi`,
  `Papers.arxiv_2401_09129.cubicG0Inner_strictly_optimal_radial`,
  `Papers.arxiv_2401_09129.cubicG0Inner_strictly_optimal_radial_pos_xi`,
  `Papers.arxiv_2401_09129.cubicG0Inner_strictly_optimal_hausdorff`,
  `Papers.arxiv_2401_09129.cubicG0Inner_unique_optimal_curve_lt_pi_div_two`,
  `Papers.arxiv_2401_09129.cubicG0Inner_unique_optimal_curve_hausdorff`.
- Subsection 6.2 (optimal outer cubic $G^0$ approximant):
  `Papers.arxiv_2401_09129.cubicG0OuterXi`, `Papers.arxiv_2401_09129.cubicG0OuterEta`,
  `Papers.arxiv_2401_09129.cubicG0OuterXi_pos`,
  `Papers.arxiv_2401_09129.cubicG0OuterEta_eq_sqrt`,
  `Papers.arxiv_2401_09129.isG1ArcApprox_cubicG0Outer`,
  `Papers.arxiv_2401_09129.planarSignedCurvature_cubicG0Outer_endpoints`,
  `Papers.arxiv_2401_09129.not_isG2ArcApprox_cubicG0Outer`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG0Outer`,
  `Papers.arxiv_2401_09129.isOuterApprox_cubicG0Outer`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_cubicG0Outer`,
  `Papers.arxiv_2401_09129.maxRadialError_cubicG0Outer`,
  `Papers.arxiv_2401_09129.arcHausdorffDist_cubicG0Outer`,
  `Papers.arxiv_2401_09129.cubicG0Outer_strictly_optimal_simplified_lt_pi_div_two`,
  `Papers.arxiv_2401_09129.cubicG0Outer_strictly_optimal_simplified`,
  `Papers.arxiv_2401_09129.cubicG0Outer_strictly_optimal_radial`,
  `Papers.arxiv_2401_09129.cubicG0Outer_strictly_optimal_hausdorff`,
  `Papers.arxiv_2401_09129.cubicG0Outer_unique_optimal_curve_lt_pi_div_two`,
  `Papers.arxiv_2401_09129.cubicG0Outer_unique_optimal_curve_hausdorff`.

## Source correspondence

- `\label{sec:G30}` (Section 6, lines 427–596, re-exporting lines 328–426 from
  `Papers.arxiv_2401_09129.CubicG0Family`):
  - Tangent-slope comparison Lemma 3 `\label{lem:cubicG0}` and Theorem 4 (lines 427–575):
    `Papers.arxiv_2401_09129.cubicG0_box_slope_pos`,
    `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG0Curve_half_pos_of_deriv_lt`,
    `Papers.arxiv_2401_09129.cubicG0Inner_strictly_optimal_simplified`,
    `Papers.arxiv_2401_09129.cubicG0Inner_strictly_optimal_simplified_pos_xi`,
    `Papers.arxiv_2401_09129.cubicG0Inner_strictly_optimal_hausdorff`,
    `Papers.arxiv_2401_09129.cubicG0Inner_unique_optimal_curve_hausdorff`.
  - Optimal outer cubic $G^0$ approximant (Subsection 6.2, lines 577–596):
    `Papers.arxiv_2401_09129.cubicG0OuterXi`, `Papers.arxiv_2401_09129.cubicG0OuterEta`,
    `Papers.arxiv_2401_09129.isG1ArcApprox_cubicG0Outer`,
    `Papers.arxiv_2401_09129.planarSignedCurvature_cubicG0Outer_endpoints`,
    `Papers.arxiv_2401_09129.not_isG2ArcApprox_cubicG0Outer`,
    `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG0Outer`,
    `Papers.arxiv_2401_09129.cubicG0Outer_strictly_optimal_simplified`,
    `Papers.arxiv_2401_09129.cubicG0Outer_strictly_optimal_hausdorff`,
    `Papers.arxiv_2401_09129.cubicG0Outer_unique_optimal_curve_hausdorff`.

## Formalization Notes

- Subsection 6.2, line 578 states that the optimal outer cubic $G^0$ approximant is a "$G^2$
  approximant". As derived immediately from the defining conditions $\psi(0, \xi^\land, \eta^\land)
  = 0$ and $\psi'(1, \xi^\land, \eta^\land) = 0$ on line 578, this curve is a $G^1$ circular arc
  approximant (`Papers.arxiv_2401_09129.isG1ArcApprox_cubicG0Outer`), whereas its endpoint signed
  curvature at $t = \mp 1$ equals $1 - (1 - \cos\varphi)^2 / 4 < 1$ for every
  $0 < \varphi \le \pi / 2$
  (`Papers.arxiv_2401_09129.planarSignedCurvature_cubicG0Outer_endpoints`,
  `Papers.arxiv_2401_09129.not_isG2ArcApprox_cubicG0Outer`).
- At the semicircle $\varphi = \pi / 2$ ($c = 0$), the simplified radial error $\psi(t, \xi, \eta)$
  is even in $\xi$, so reflecting $\xi \mapsto -\xi$ preserves `maxSimplifiedError` and
  `maxRadialError` while mapping the curve into the left half-plane; strict parameter-level
  optimality in `maxSimplifiedError`/`maxRadialError` holds unconditionally on the paper's domain
  $\xi > 0$ (line 334, `Papers.arxiv_2401_09129.cubicG0Inner_strictly_optimal_simplified_pos_xi`,
  `Papers.arxiv_2401_09129.cubicG0Outer_strictly_optimal_simplified`) and across all
  $(\xi, \eta) \in \mathbb{R}^2$ for $0 < \varphi < \pi / 2$
  (`Papers.arxiv_2401_09129.cubicG0Inner_strictly_optimal_simplified`,
  `Papers.arxiv_2401_09129.cubicG0Outer_strictly_optimal_simplified_lt_pi_div_two`), while strict
  optimality in `arcHausdorffDist` holds unconditionally across all $(\xi, \eta) \in \mathbb{R}^2$
  and all abscissa-symmetric cubic $G^0$ curves for every $0 < \varphi \le \pi / 2$
  (`Papers.arxiv_2401_09129.cubicG0Inner_unique_optimal_curve_hausdorff`,
  `Papers.arxiv_2401_09129.cubicG0Outer_unique_optimal_curve_hausdorff`). Also in Subsection 6.2
  (lines 584–594), the algebraic elimination divides by $c = \cos\varphi$; the semicircle case
  $\varphi = \pi / 2$ ($c = 0$) is proved directly without division by $c$.
-/

public section

open Set

namespace Papers.arxiv_2401_09129

/-! ### 1. Global optimality of the inner cubic $G^0$ approximant (Subsection 6.1) -/

section CubicG0InnerOptimality

private lemma sin_pos_of_Ioc_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])

private lemma cos_nonneg_of_Ioc_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩

private lemma cos_lt_one_of_Ioc_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    Real.cos φ < 1 := by
  have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨hφ₀.le, by linarith [Real.pi_pos]⟩ hφ₀
  simpa using hlt

private lemma one_sub_cos_sq_pos_of_Ioc_pi_div_two {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < 1 - Real.cos φ ^ 2 := by
  have hc0 := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  nlinarith

/-- Slope inequality $\sin\varphi\,(12\xi + 5\cos\varphi) - 3\cos\varphi\,\eta > 0$ across the
entire parameter box $I \times J$ for $0 < \varphi \le \pi / 2$. -/
theorem cubicG0_box_slope_pos {φ ξ η : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (hξ : ξ ∈ Set.Ioo (cubicG0XiMin (Real.cos φ)) (cubicG0XiMax (Real.cos φ)))
    (hη : η ∈ Set.Ioo (cubicG0EtaMin (Real.cos φ)) (cubicG0EtaMax (Real.cos φ))) :
    0 < Real.sin φ * (12 * ξ + 5 * Real.cos φ) - 3 * Real.cos φ * η := by
  let c := Real.cos φ
  have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc₁ := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs_pos := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  obtain ⟨_, hmin_gt1, _⟩ := cubicG0XiMin_gt_one_and_lt_xiMax hc₀ hc₁
  have hξ_gt1 : 1 < ξ := lt_trans hmin_gt1 hξ.1
  have hη_lt_s : η < Real.sin φ := by
    refine lt_of_lt_of_le hη.2 ?_
    rw [cubicG0EtaMax_def, sqrt_one_sub_cos_sq_of_Icc_pi hφ₀.le (by linarith [Real.pi_pos])]
    have hfrac : (3 - c) / (1 + c) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hmul := mul_le_mul_of_nonneg_right hfrac (show 0 ≤ Real.sin φ / 3 by positivity)
    linarith
  have h1 : 3 * c * η ≤ 3 * c * Real.sin φ := mul_le_mul_of_nonneg_left hη_lt_s.le (by positivity)
  have h2 : Real.sin φ * (12 + 5 * c) < Real.sin φ * (12 * ξ + 5 * c) :=
    mul_lt_mul_of_pos_left (by linarith) hs_pos
  nlinarith

/-- Triangle-vs.-ellipse positivity at $t = 1 / 2$: for $0 < \varphi \le \pi / 2$, if
$\xi > \xi^\lor(\varphi)$, $\eta \le \eta^\lor(\varphi)$, and
$\psi'(1, \xi, \eta) < \psi'(1, \xi^\lor(\varphi), \eta^\lor(\varphi))$, then
$\psi(1 / 2, \xi, \eta) > 0$ and `cubicG0Curve φ ξ η` is not an inner approximant. -/
theorem simplifiedRadialError_cubicG0Curve_half_pos_of_deriv_lt {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (hξ : cubicG0InnerXi φ < ξ) (hη : η ≤ cubicG0InnerEta φ)
    (hder : deriv (simplifiedRadialError (cubicG0Curve φ ξ η)) 1 <
      deriv (simplifiedRadialError (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ))) 1) :
    0 < simplifiedRadialError (cubicG0Curve φ ξ η) (1 / 2) ∧
      ¬ IsInnerApprox (cubicG0Curve φ ξ η) := by
  let c := Real.cos φ
  let s := Real.sin φ
  let ξv := cubicG0InnerXi φ
  let ηv := cubicG0InnerEta φ
  have hs_pos : 0 < s := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hslope_pos : 0 < s * (12 * ξv + 5 * c) - 3 * c * ηv :=
    cubicG0_box_slope_pos hφ₀ hφ₁ (cubicG0InnerXi_spec hφ₀ hφ₁).1 (cubicG0InnerEta_mem_Ioo hφ₀ hφ₁)
  have heta_pos : 0 < ηv := by
    refine lt_of_le_of_lt ?_ (cubicG0InnerEta_mem_Ioo hφ₀ hφ₁).1
    rw [cubicG0EtaMin_def]; positivity
  have hη_nonpos : η - ηv ≤ 0 := sub_nonpos.mpr hη
  rw [deriv_simplifiedRadialError_cubicG0Curve_one,
    deriv_simplifiedRadialError_cubicG0Curve_one] at hder
  have hD_pos : 0 < c * (ξ - ξv) + s * (η - ηv) := by
    change 0 < Real.cos φ * (ξ - ξv) + Real.sin φ * (η - ηv)
    linarith [hη_nonpos]
  have hval_opt : simplifiedRadialError (cubicG0Curve φ ξv ηv) (1 / 2) = 0 := by
    rw [simplifiedRadialError_cubicG0Inner hφ₀ hφ₁, chebCubicInnerProfile_half, mul_zero]
  rw [simplifiedRadialError_cubicG0Curve_half] at hval_opt
  have hE_opt : 4 * (9 * ξv + 7 * c) ^ 2 + (9 * ηv + 13 * s) ^ 2 - 1024 = 0 := by
    change (4 * (9 * ξv + 7 * c) ^ 2 + (9 * ηv + 13 * s) ^ 2 - 1024) / 1024 = 0 at hval_opt
    linarith
  have hid : s * ((4 * (9 * ξ + 7 * c) ^ 2 + (9 * η + 13 * s) ^ 2 - 1024) -
      (4 * (9 * ξv + 7 * c) ^ 2 + (9 * ηv + 13 * s) ^ 2 - 1024)) =
      54 * (s * (12 * ξv + 5 * c) - 3 * c * ηv) * (ξ - ξv) +
        18 * (9 * ηv + 13 * s) * (c * (ξ - ξv) + s * (η - ηv)) +
        s * (324 * (ξ - ξv) ^ 2 + 81 * (η - ηv) ^ 2) := by ring
  rw [hE_opt, sub_zero] at hid
  have hrhs_pos : 0 < 54 * (s * (12 * ξv + 5 * c) - 3 * c * ηv) * (ξ - ξv) +
      18 * (9 * ηv + 13 * s) * (c * (ξ - ξv) + s * (η - ηv)) +
      s * (324 * (ξ - ξv) ^ 2 + 81 * (η - ηv) ^ 2) := by
    have h1 : 0 < 54 * (s * (12 * ξv + 5 * c) - 3 * c * ηv) * (ξ - ξv) :=
      mul_pos (mul_pos (by norm_num) hslope_pos) (sub_pos.mpr hξ)
    have h2 : 0 < 18 * (9 * ηv + 13 * s) * (c * (ξ - ξv) + s * (η - ηv)) :=
      mul_pos (by positivity) hD_pos
    have h3 : 0 ≤ s * (324 * (ξ - ξv) ^ 2 + 81 * (η - ηv) ^ 2) := by positivity
    linarith
  have hE_pos : 0 < 4 * (9 * ξ + 7 * c) ^ 2 + (9 * η + 13 * s) ^ 2 - 1024 :=
    pos_of_mul_pos_right (hid.symm ▸ hrhs_pos) hs_pos.le
  have hhalf_pos : 0 < simplifiedRadialError (cubicG0Curve φ ξ η) (1 / 2) := by
    rw [simplifiedRadialError_cubicG0Curve_half]
    change 0 < (4 * (9 * ξ + 7 * c) ^ 2 + (9 * η + 13 * s) ^ 2 - 1024) / 1024
    linarith
  refine ⟨hhalf_pos, fun hin ↦ ?_⟩
  have hle0 := (isInnerApprox_def _).mp hin (1 / 2) ⟨by norm_num, by norm_num⟩
  linarith

private lemma cubicG0Inner_eq_or_neg_of_coeffs_eq {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (ha2_eq : cubicG0CoeffA2 (Real.cos φ) η =
      cubicG0CoeffA2 (Real.cos φ) (cubicG0InnerEta φ))
    (ha1_eq : cubicG0CoeffA1 (Real.cos φ) ξ η =
      cubicG0CoeffA1 (Real.cos φ) (cubicG0InnerXi φ) (cubicG0InnerEta φ))
    (ha0_eq : cubicG0CoeffA0 (Real.cos φ) ξ =
      cubicG0CoeffA0 (Real.cos φ) (cubicG0InnerXi φ)) :
    (ξ = cubicG0InnerXi φ ∧ η = cubicG0InnerEta φ) ∨
      (Real.cos φ = 0 ∧ ξ = -cubicG0InnerXi φ ∧ η = cubicG0InnerEta φ) := by
  let c := Real.cos φ
  let s := Real.sin φ
  let ξv := cubicG0InnerXi φ
  let ηv := cubicG0InnerEta φ
  have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc₁ := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs_pos : 0 < s := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  obtain ⟨_, hmin_gt1, _⟩ := cubicG0XiMin_gt_one_and_lt_xiMax hc₀ hc₁
  obtain ⟨hxi_mem, _⟩ := cubicG0InnerXi_spec hφ₀ hφ₁
  have hξv_gt1 : 1 < ξv := lt_trans hmin_gt1 hxi_mem.1
  obtain ⟨heta_gt, _⟩ := cubicG0InnerEta_mem_Ioo hφ₀ hφ₁
  have h3ηv_gt_s : s < 3 * ηv := by
    rw [cubicG0EtaMin_def,
      sqrt_one_sub_cos_sq_of_Icc_pi hφ₀.le (by linarith [Real.pi_pos])] at heta_gt
    change s / 3 < ηv at heta_gt; linarith
  have hder_eq : deriv (simplifiedRadialError (cubicG0Curve φ ξ η)) 1 =
      deriv (simplifiedRadialError (cubicG0Curve φ ξv ηv)) 1 := by
    rw [deriv_simplifiedRadialError_cubicG0Curve_one_eq_evalQuadAt hφ₀.le
        (by linarith [Real.pi_pos]),
      deriv_simplifiedRadialError_cubicG0Curve_one_eq_evalQuadAt hφ₀.le
        (by linarith [Real.pi_pos]), ha2_eq, ha1_eq, ha0_eq]
  rw [deriv_simplifiedRadialError_cubicG0Curve_one,
    deriv_simplifiedRadialError_cubicG0Curve_one] at hder_eq
  have hlin_cs : c * (ξ - ξv) + s * (η - ηv) = 0 := by
    change 3 * (1 - ξ * c - η * s) = 3 * (1 - ξv * c - ηv * s) at hder_eq; linarith
  rw [cubicG0CoeffA2_cos hφ₀.le (by linarith [Real.pi_pos]),
    cubicG0CoeffA2_cos hφ₀.le (by linarith [Real.pi_pos])] at ha2_eq
  rw [cubicG0CoeffA1_cos hφ₀.le (by linarith [Real.pi_pos]),
    cubicG0CoeffA1_cos hφ₀.le (by linarith [Real.pi_pos])] at ha1_eq
  rw [cubicG0CoeffA0_def, cubicG0CoeffA0_def] at ha0_eq
  have hξ_sq_eq : (3 * ξ + c) ^ 2 = (3 * ξv + c) ^ 2 := by
    change (16 - (3 * ξ + c) ^ 2) / 16 = (16 - (3 * ξv + c) ^ 2) / 16 at ha0_eq; linarith
  have hη_eq : η = ηv := by
    change (3 * η - s) ^ 2 / 16 = (3 * ηv - s) ^ 2 / 16 at ha2_eq
    have hfac : (η - ηv) * (3 * η + 3 * ηv - 2 * s) = 0 := by linear_combination (16 / 3) * ha2_eq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have hη_lt_ηv : η < ηv := by linarith
      have hdiff_a1 : 9 * ((ξ - c) ^ 2 - (ξv - c) ^ 2) =
          9 * ((η + s) ^ 2 - (ηv + s) ^ 2) := by
        change (16 * (1 - c ^ 2) - 9 * (η + s) ^ 2 + 9 * (ξ - c) ^ 2) / 16 =
          (16 * (1 - c ^ 2) - 9 * (ηv + s) ^ 2 + 9 * (ξv - c) ^ 2) / 16 at ha1_eq
        linarith
      have hrhs_neg : 9 * ((η + s) ^ 2 - (ηv + s) ^ 2) < 0 := by
        have hsum_pos : 0 < η + ηv + 2 * s := by linarith
        have hfac_eta : (η + s) ^ 2 - (ηv + s) ^ 2 = (η - ηv) * (η + ηv + 2 * s) := by ring
        rw [hfac_eta]
        exact mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos (by linarith) hsum_pos)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hξ_sq_eq with hξ1 | hξ2
      · have hξ_eq' : ξ = ξv := by linarith
        rw [hξ_eq'] at hdiff_a1; linarith
      · have hξ_val : ξ = -ξv - (2 / 3) * c := by linarith
        have hξ_sub : (ξ - c) ^ 2 - (ξv - c) ^ 2 = (16 / 9) * c * (3 * ξv + c) := by
          rw [hξ_val]; ring
        have hlhs_nn : 0 ≤ 9 * ((ξ - c) ^ 2 - (ξv - c) ^ 2) := by rw [hξ_sub]; positivity
        linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hξ_sq_eq with hξ1 | hξ2
  · exact Or.inl ⟨by linarith, hη_eq⟩
  · rw [hη_eq, sub_self, mul_zero, add_zero] at hlin_cs
    rcases mul_eq_zero.mp hlin_cs with hc_z | hξ_z
    · rw [hc_z] at hξ2
      exact Or.inr ⟨hc_z, by linarith, hη_eq⟩
    · exact Or.inl ⟨sub_eq_zero.mp hξ_z, hη_eq⟩

private lemma cubicG0Inner_nodes_nonpos_nonneg {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (hin : IsInnerApprox (cubicG0Curve φ ξ η))
    (hle : maxSimplifiedError (cubicG0Curve φ ξ η) ≤
      maxSimplifiedError (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ))) :
    let c := Real.cos φ
    let d₂ := cubicG0CoeffA2 c η - cubicG0CoeffA2 c (cubicG0InnerEta φ)
    let d₁ := cubicG0CoeffA1 c ξ η -
      cubicG0CoeffA1 c (cubicG0InnerXi φ) (cubicG0InnerEta φ)
    let d₀ := cubicG0CoeffA0 c ξ - cubicG0CoeffA0 c (cubicG0InnerXi φ)
    evalQuadAt d₂ d₁ d₀ 0 ≤ 0 ∧
      0 ≤ evalQuadAt d₂ d₁ d₀ (1 / 4) ∧
      evalQuadAt d₂ d₁ d₀ (3 / 4) ≤ 0 := by
  intro c d₂ d₁ d₀
  let ξv := cubicG0InnerXi φ
  let ηv := cubicG0InnerEta φ
  let p := cubicG0Curve φ ξ η
  have hp_cont : ContinuousOn p (Set.Icc (-1 : ℝ) 1) :=
    (continuous_cubicG0Curve φ ξ η).continuousOn
  have hM : maxSimplifiedError p ≤ cubicG0CoeffA2 c ηv / 16 := by
    rwa [← maxSimplifiedError_cubicG0Inner hφ₀ hφ₁]
  have hdiff : ∀ t : ℝ,
      simplifiedRadialError (cubicG0Curve φ ξv ηv) t - simplifiedRadialError p t =
        (1 - t ^ 2) * evalQuadAt d₂ d₁ d₀ (t ^ 2) := fun t ↦ by
    rw [simplifiedRadialError_cubicG0Curve hφ₀.le (by linarith [Real.pi_pos]),
      simplifiedRadialError_cubicG0Curve hφ₀.le (by linarith [Real.pi_pos]),
      evalQuadAt_def, evalQuadAt_def, evalQuadAt_def]
    dsimp [d₂, d₁, d₀]; ring
  refine ⟨?_, ?_, ?_⟩
  · have hle0 := ((maxSimplifiedError_le_iff hp_cont _).mp hM) 0 ⟨by norm_num, by norm_num⟩
    have hpsi0 : -(cubicG0CoeffA2 c ηv / 16) ≤ simplifiedRadialError p 0 := by
      have habs := neg_abs_le (simplifiedRadialError p 0); linarith
    have hopt0 : simplifiedRadialError (cubicG0Curve φ ξv ηv) 0 =
        -(cubicG0CoeffA2 c ηv / 16) := by
      rw [simplifiedRadialError_cubicG0Inner hφ₀ hφ₁, chebCubicInnerProfile_zero]; ring
    have hd := hdiff 0; rw [evalQuadAt_def] at hd ⊢
    have hsub : simplifiedRadialError (cubicG0Curve φ ξv ηv) 0 - simplifiedRadialError p 0 ≤ 0 := by
      linarith
    linarith
  · have hin_half : simplifiedRadialError p (1 / 2) ≤ 0 :=
      (isInnerApprox_def p).mp hin (1 / 2) ⟨by norm_num, by norm_num⟩
    have hopt_half : simplifiedRadialError (cubicG0Curve φ ξv ηv) (1 / 2) = 0 := by
      rw [simplifiedRadialError_cubicG0Inner hφ₀ hφ₁, chebCubicInnerProfile_half, mul_zero]
    have hd := hdiff (1 / 2)
    have h14 : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
    rw [h14] at hd; nlinarith
  · have hsq3 : (√3 / 2 : ℝ) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hle_p := ((maxSimplifiedError_le_iff hp_cont _).mp hM)
      (√3 / 2) sqrt_three_div_two_mem_Icc
    have hpsi_p : -(cubicG0CoeffA2 c ηv / 16) ≤ simplifiedRadialError p (√3 / 2) := by
      have habs := neg_abs_le (simplifiedRadialError p (√3 / 2)); linarith
    have hopt_p : simplifiedRadialError (cubicG0Curve φ ξv ηv) (√3 / 2) =
        -(cubicG0CoeffA2 c ηv / 16) := by
      rw [simplifiedRadialError_cubicG0Inner hφ₀ hφ₁, chebCubicInnerProfile_sqrt_three_div_two]
      ring
    have hd := hdiff (√3 / 2); rw [hsq3] at hd; nlinarith

private lemma cubicG0Inner_le_imp_eq_or_neg_symm {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (hin : IsInnerApprox (cubicG0Curve φ ξ η))
    (hle : maxSimplifiedError (cubicG0Curve φ ξ η) ≤
      maxSimplifiedError (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ))) :
    (ξ = cubicG0InnerXi φ ∧ η = cubicG0InnerEta φ) ∨
      (Real.cos φ = 0 ∧ ξ = -cubicG0InnerXi φ ∧ η = cubicG0InnerEta φ) := by
  let c := Real.cos φ
  let s := Real.sin φ
  let ξv := cubicG0InnerXi φ
  let ηv := cubicG0InnerEta φ
  have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc₁ := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs_pos : 0 < s := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  obtain ⟨_, hmin_gt1, _⟩ := cubicG0XiMin_gt_one_and_lt_xiMax hc₀ hc₁
  obtain ⟨hxi_mem, _⟩ := cubicG0InnerXi_spec hφ₀ hφ₁
  have hξv_gt1 : 1 < ξv := lt_trans hmin_gt1 hxi_mem.1
  obtain ⟨heta_gt, _⟩ := cubicG0InnerEta_mem_Ioo hφ₀ hφ₁
  have h3ηv_gt_s : s < 3 * ηv := by
    rw [cubicG0EtaMin_def,
      sqrt_one_sub_cos_sq_of_Icc_pi hφ₀.le (by linarith [Real.pi_pos])] at heta_gt
    change s / 3 < ηv at heta_gt; linarith
  let p := cubicG0Curve φ ξ η
  let d₂ := cubicG0CoeffA2 c η - cubicG0CoeffA2 c ηv
  let d₁ := cubicG0CoeffA1 c ξ η - cubicG0CoeffA1 c ξv ηv
  let d₀ := cubicG0CoeffA0 c ξ - cubicG0CoeffA0 c ξv
  obtain ⟨hd₀_le, hd₁_ge, hd₂_le⟩ := cubicG0Inner_nodes_nonpos_nonneg hφ₀ hφ₁ hin hle
  have hc₂_le : d₂ ≤ 0 := evalQuadAt_lead_nonpos_of_cubic_nodes hd₀_le hd₁_ge hd₂_le
  have hone_le : evalQuadAt d₂ d₁ d₀ 1 ≤ 0 :=
    evalQuadAt_one_nonpos_of_cubic_nodes hd₀_le hd₁_ge hd₂_le
  have hη_le : η ≤ ηv := by
    have ha2_le : cubicG0CoeffA2 c η ≤ cubicG0CoeffA2 c ηv := sub_nonpos.mp hc₂_le
    rw [cubicG0CoeffA2_cos hφ₀.le (by linarith [Real.pi_pos]),
      cubicG0CoeffA2_cos hφ₀.le (by linarith [Real.pi_pos])] at ha2_le
    change (3 * η - s) ^ 2 / 16 ≤ (3 * ηv - s) ^ 2 / 16 at ha2_le
    have hsq : (3 * η - s) ^ 2 ≤ (3 * ηv - s) ^ 2 := by linarith
    have habs : |3 * η - s| ≤ 3 * ηv - s := by
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by linarith)] at h1
    linarith [(abs_le.mp habs).2]
  have hder_diff : deriv (simplifiedRadialError p) 1 -
      deriv (simplifiedRadialError (cubicG0Curve φ ξv ηv)) 1 =
      2 * evalQuadAt d₂ d₁ d₀ 1 := by
    rw [deriv_simplifiedRadialError_cubicG0Curve_one_eq_evalQuadAt hφ₀.le
        (by linarith [Real.pi_pos]),
      deriv_simplifiedRadialError_cubicG0Curve_one_eq_evalQuadAt hφ₀.le
        (by linarith [Real.pi_pos]),
      evalQuadAt_def, evalQuadAt_def, evalQuadAt_def]
    dsimp [d₂, d₁, d₀]; ring
  have hder_le : deriv (simplifiedRadialError p) 1 ≤
      deriv (simplifiedRadialError (cubicG0Curve φ ξv ηv)) 1 := by linarith
  have h3ξ_sq : (3 * ξv + c) ^ 2 ≤ (3 * ξ + c) ^ 2 := by
    have ha0_le : cubicG0CoeffA0 c ξ ≤ cubicG0CoeffA0 c ξv := by
      rw [evalQuadAt_def] at hd₀_le; linarith
    rw [cubicG0CoeffA0_def, cubicG0CoeffA0_def] at ha0_le; linarith
  have hξ_cases : ξv ≤ ξ ∨ 3 * ξ + c ≤ -(3 * ξv + c) := by
    have habs : 3 * ξv + c ≤ |3 * ξ + c| := by
      have h1 := Real.sqrt_le_sqrt h3ξ_sq
      rwa [Real.sqrt_sq (by linarith), Real.sqrt_sq_eq_abs] at h1
    rcases le_abs.mp habs with hpos | hneg
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hξ_cases with hξ_ge | hξ_neg
  · rcases eq_or_lt_of_le hder_le with hder_eq | hder_lt
    · have hone_ge : 0 ≤ evalQuadAt d₂ d₁ d₀ 1 := by linarith
      obtain ⟨hd2_z, hd1_z, hd0_z⟩ :=
        evalQuadAt_eq_zero_of_cubic_nodes_of_one_nonneg hd₀_le hd₁_ge hd₂_le hone_ge
      exact cubicG0Inner_eq_or_neg_of_coeffs_eq hφ₀ hφ₁
        (sub_eq_zero.mp hd2_z) (sub_eq_zero.mp hd1_z) (sub_eq_zero.mp hd0_z)
    · rcases eq_or_lt_of_le hξ_ge with hξ_eq_v | hξ_gt
      · exfalso
        dsimp [p] at hder_lt
        rw [← hξ_eq_v, deriv_simplifiedRadialError_cubicG0Curve_one,
          deriv_simplifiedRadialError_cubicG0Curve_one] at hder_lt
        have hlin : 0 < s * (η - ηv) := by
          change 3 * (1 - ξv * c - η * s) < 3 * (1 - ξv * c - ηv * s) at hder_lt; linarith
        linarith [mul_nonpos_of_nonneg_of_nonpos hs_pos.le (sub_nonpos.mpr hη_le)]
      · exfalso
        exact (simplifiedRadialError_cubicG0Curve_half_pos_of_deriv_lt
          hφ₀ hφ₁ hξ_gt hη_le hder_lt).2 hin
  · have hξ_lt : ξ < ξv := by linarith
    have hcs_ge : 0 ≤ c * (ξ - ξv) + s * (η - ηv) := by
      have hd := hder_le
      dsimp [p] at hd
      rw [deriv_simplifiedRadialError_cubicG0Curve_one,
        deriv_simplifiedRadialError_cubicG0Curve_one] at hd
      change 3 * (1 - ξ * c - η * s) ≤ 3 * (1 - ξv * c - ηv * s) at hd; linarith
    rcases eq_or_lt_of_le hc₀ with hc_zero | hc_pos
    · have hc_eq : c = 0 := hc_zero.symm
      have hs_eta_nn : 0 ≤ s * (η - ηv) := by rw [hc_eq, zero_mul, zero_add] at hcs_ge; exact hcs_ge
      have hη_ge : ηv ≤ η := by
        have h := nonneg_of_mul_nonneg_right hs_eta_nn hs_pos; linarith
      have hη_eq : η = ηv := le_antisymm hη_le hη_ge
      have hone_ge : 0 ≤ evalQuadAt d₂ d₁ d₀ 1 := by
        have hder_eq : deriv (simplifiedRadialError p) 1 =
            deriv (simplifiedRadialError (cubicG0Curve φ ξv ηv)) 1 := by
          dsimp [p]
          rw [deriv_simplifiedRadialError_cubicG0Curve_one,
            deriv_simplifiedRadialError_cubicG0Curve_one]
          change 3 * (1 - ξ * c - η * s) = 3 * (1 - ξv * c - ηv * s)
          rw [hc_eq, hη_eq]; ring
        linarith
      obtain ⟨hd2_z, hd1_z, hd0_z⟩ :=
        evalQuadAt_eq_zero_of_cubic_nodes_of_one_nonneg hd₀_le hd₁_ge hd₂_le hone_ge
      exact cubicG0Inner_eq_or_neg_of_coeffs_eq hφ₀ hφ₁
        (sub_eq_zero.mp hd2_z) (sub_eq_zero.mp hd1_z) (sub_eq_zero.mp hd0_z)
    · exfalso
      have h1 : c * (ξ - ξv) < 0 := mul_neg_of_pos_of_neg hc_pos (sub_neg.mpr hξ_lt)
      have h2 : s * (η - ηv) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_pos.le (sub_nonpos.mpr hη_le)
      linarith

/-- Strict global optimality of `(cubicG0InnerXi φ, cubicG0InnerEta φ)` in `maxSimplifiedError`
across all $(\xi, \eta) \in \mathbb{R}^2$ for $0 < \varphi < \pi / 2$. -/
theorem cubicG0Inner_strictly_optimal_simplified {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hin : IsInnerApprox (cubicG0Curve φ ξ η))
    (hne : (ξ, η) ≠ (cubicG0InnerXi φ, cubicG0InnerEta φ)) :
    maxSimplifiedError (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) <
      maxSimplifiedError (cubicG0Curve φ ξ η) := by
  by_contra hle
  have hc_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩
  rcases cubicG0Inner_le_imp_eq_or_neg_symm hφ₀ hφ₁.le hin (not_lt.mp hle) with
    ⟨rfl, rfl⟩ | ⟨hc_z, _, _⟩
  · exact hne rfl
  · exact hc_pos.ne' hc_z

/-- Strict global optimality of `(cubicG0InnerXi φ, cubicG0InnerEta φ)` in `maxSimplifiedError`
across all $(\xi, \eta)$ with $\xi > 0$ for every $0 < \varphi \le \pi / 2$ (including the
semicircle $\varphi = \pi / 2$). -/
theorem cubicG0Inner_strictly_optimal_simplified_pos_xi {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hin : IsInnerApprox (cubicG0Curve φ ξ η))
    (hne : (ξ, η) ≠ (cubicG0InnerXi φ, cubicG0InnerEta φ)) :
    maxSimplifiedError (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) <
      maxSimplifiedError (cubicG0Curve φ ξ η) := by
  by_contra hle
  have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc₁ := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  obtain ⟨_, hmin_gt1, _⟩ := cubicG0XiMin_gt_one_and_lt_xiMax hc₀ hc₁
  obtain ⟨hxi_mem, _⟩ := cubicG0InnerXi_spec hφ₀ hφ₁
  rcases cubicG0Inner_le_imp_eq_or_neg_symm hφ₀ hφ₁ hin (not_lt.mp hle) with
    ⟨rfl, rfl⟩ | ⟨_, hξ_neg, _⟩
  · exact hne rfl
  · linarith [hxi_mem.1]

/-- Strict global optimality of `(cubicG0InnerXi φ, cubicG0InnerEta φ)` in `maxRadialError`
across all $(\xi, \eta) \in \mathbb{R}^2$ for $0 < \varphi < \pi / 2$. -/
theorem cubicG0Inner_strictly_optimal_radial {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hin : IsInnerApprox (cubicG0Curve φ ξ η))
    (hne : (ξ, η) ≠ (cubicG0InnerXi φ, cubicG0InnerEta φ)) :
    maxRadialError (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) <
      maxRadialError (cubicG0Curve φ ξ η) := by
  rw [maxRadialError_lt_iff_maxSimplifiedError_lt_of_isInnerApprox
    (continuous_cubicG0Curve _ _ _).continuousOn
    (continuous_cubicG0Curve _ _ _).continuousOn
    (isInnerApprox_cubicG0Inner hφ₀ hφ₁.le) hin]
  exact cubicG0Inner_strictly_optimal_simplified hφ₀ hφ₁ hin hne

/-- Strict global optimality of `(cubicG0InnerXi φ, cubicG0InnerEta φ)` in `maxRadialError`
across all $(\xi, \eta)$ with $\xi > 0$ for every $0 < \varphi \le \pi / 2$. -/
theorem cubicG0Inner_strictly_optimal_radial_pos_xi {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hin : IsInnerApprox (cubicG0Curve φ ξ η))
    (hne : (ξ, η) ≠ (cubicG0InnerXi φ, cubicG0InnerEta φ)) :
    maxRadialError (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) <
      maxRadialError (cubicG0Curve φ ξ η) := by
  rw [maxRadialError_lt_iff_maxSimplifiedError_lt_of_isInnerApprox
    (continuous_cubicG0Curve _ _ _).continuousOn
    (continuous_cubicG0Curve _ _ _).continuousOn
    (isInnerApprox_cubicG0Inner hφ₀ hφ₁) hin]
  exact cubicG0Inner_strictly_optimal_simplified_pos_xi hφ₀ hφ₁ hξ hin hne

private lemma one_lt_arcHausdorffDist_of_neg_abscissa_at_zero {φ : ℝ}
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi / 2)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ContinuousOn p (Set.Icc (-1 : ℝ) 1))
    (hx_neg : (p 0) 0 < 0) (hy_zero : (p 0) 1 = 0) :
    1 < arcHausdorffDist φ p := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := unitCircularArc '' Set.Icc (-φ) φ
  let P : Set (EuclideanSpace ℝ (Fin 2)) := p '' Set.Icc (-1 : ℝ) 1
  have hC_ne : C.Nonempty := (Set.nonempty_Icc.mpr (by linarith)).image _
  have hP_ne : P.Nonempty := (Set.nonempty_Icc.mpr (by norm_num)).image _
  have hfin : Metric.hausdorffEDist P C ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hP_ne hC_ne
      (isCompact_Icc.image_of_continuousOn hp).isBounded
      (isCompact_Icc.image continuous_unitCircularArc).isBounded
  have hsq_pos : 0 < (p 0) 0 ^ 2 := sq_pos_of_neg hx_neg
  have hgt_one : 1 < √(1 + (p 0) 0 ^ 2) := by
    have hlt_rad : (1 : ℝ) < 1 + (p 0) 0 ^ 2 := lt_add_of_pos_right 1 hsq_pos
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hlt_rad
  have hle_inf : √(1 + (p 0) 0 ^ 2) ≤ Metric.infDist (p 0) C := by
    refine (Metric.le_infDist hC_ne).mpr fun a ha ↦ ?_
    rcases ha with ⟨α, hα, rfl⟩
    have hcos_nn : 0 ≤ Real.cos α :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1], by linarith [hα.2]⟩
    rw [dist_eq_norm, norm_eq_sqrt_coords]
    refine Real.sqrt_le_sqrt ?_
    simp only [PiLp.sub_apply, unitCircularArc_zero_coord, unitCircularArc_one_coord, hy_zero,
      zero_sub, neg_sq]
    have hsc := Real.sin_sq_add_cos_sq α
    nlinarith
  have hmem0 : p 0 ∈ P := ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  rw [arcHausdorffDist_def, Metric.hausdorffDist_comm]
  exact lt_of_lt_of_le hgt_one (hle_inf.trans (Metric.infDist_le_hausdorffDist_of_mem hmem0 hfin))

/-- Strict global optimality of `(cubicG0InnerXi φ, cubicG0InnerEta φ)` in `arcHausdorffDist`
across **all** $(\xi, \eta) \in \mathbb{R}^2$ (without any sign restriction on $\xi$) for every
$0 < \varphi \le \pi / 2$. -/
theorem cubicG0Inner_strictly_optimal_hausdorff {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (hin : IsInnerApprox (cubicG0Curve φ ξ η))
    (hne : (ξ, η) ≠ (cubicG0InnerXi φ, cubicG0InnerEta φ)) :
    arcHausdorffDist φ (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) <
      arcHausdorffDist φ (cubicG0Curve φ ξ η) := by
  rw [arcHausdorffDist_cubicG0Inner hφ₀ hφ₁]
  by_cases hle : maxSimplifiedError (cubicG0Curve φ ξ η) ≤
      maxSimplifiedError (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ))
  · rcases cubicG0Inner_le_imp_eq_or_neg_symm hφ₀ hφ₁ hin hle with
      ⟨rfl, rfl⟩ | ⟨hc_z, hξ_eq, _⟩
    · exact (hne rfl).elim
    · have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
      have hc₁ := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
      obtain ⟨_, hmin_gt1, _⟩ := cubicG0XiMin_gt_one_and_lt_xiMax hc₀ hc₁
      obtain ⟨hxi_mem, _⟩ := cubicG0InnerXi_spec hφ₀ hφ₁
      have hξ_neg : ξ < 0 := by rw [hξ_eq]; linarith [hxi_mem.1]
      have hrad_le1 : maxRadialError
          (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) ≤ 1 := by
        rw [maxRadialError_cubicG0Inner hφ₀ hφ₁]
        linarith [Real.sqrt_nonneg (1 - cubicG0CoeffA2 (Real.cos φ) (cubicG0InnerEta φ) / 16)]
      have hgt1 : 1 < arcHausdorffDist φ (cubicG0Curve φ ξ η) := by
        refine one_lt_arcHausdorffDist_of_neg_abscissa_at_zero hφ₀.le hφ₁
          (continuous_cubicG0Curve φ ξ η).continuousOn ?_ ?_
        · rw [cubicG0Curve_zero, planarPoint_zero, hc_z, zero_add]; linarith
        · rw [cubicG0Curve_zero, planarPoint_one]
      exact lt_of_le_of_lt hrad_le1 hgt1
  · have hlt_simp : maxSimplifiedError (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) <
        maxSimplifiedError (cubicG0Curve φ ξ η) := not_le.mp hle
    have hlt_rad : maxRadialError (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) <
        maxRadialError (cubicG0Curve φ ξ η) :=
      (maxRadialError_lt_iff_maxSimplifiedError_lt_of_isInnerApprox
        (continuous_cubicG0Curve _ _ _).continuousOn
        (continuous_cubicG0Curve _ _ _).continuousOn
        (isInnerApprox_cubicG0Inner hφ₀ hφ₁) hin).mpr hlt_simp
    exact hlt_rad.trans_le
      (maxRadialError_le_arcHausdorffDist hφ₀.le (continuous_cubicG0Curve φ ξ η).continuousOn)

/-- Curve-level global unique optimality of the inner cubic $G^0$ approximant in
`maxSimplifiedError`, `maxRadialError`, and `arcHausdorffDist` across all abscissa-symmetric
degree-at-most-$3$ $G^0$ inner approximants for $0 < \varphi < \pi / 2$. -/
theorem cubicG0Inner_unique_optimal_curve_lt_pi_div_two {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hdeg : IsPlanarPolyCurveDeg 3 p) (hsym : IsAbscissaSymmetric p)
    (hg0 : IsG0ArcApprox φ p) (hin : IsInnerApprox p)
    (hne : p ≠ cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) :
    maxSimplifiedError (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) <
        maxSimplifiedError p ∧
      maxRadialError (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) <
        maxRadialError p ∧
      arcHausdorffDist φ (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) <
        arcHausdorffDist φ p := by
  obtain ⟨q, rfl, _⟩ :=
    (isPlanarPolyCurveDeg_three_symm_g0_iff_cubicG0Curve φ p).mp ⟨hdeg, hsym, hg0⟩
  have hq_ne : (q.1, q.2) ≠ (cubicG0InnerXi φ, cubicG0InnerEta φ) := fun heq ↦ by
    apply hne; rw [Prod.ext_iff] at heq; rw [heq.1, heq.2]
  exact ⟨cubicG0Inner_strictly_optimal_simplified hφ₀ hφ₁ hin hq_ne,
    cubicG0Inner_strictly_optimal_radial hφ₀ hφ₁ hin hq_ne,
    cubicG0Inner_strictly_optimal_hausdorff hφ₀ hφ₁.le hin hq_ne⟩

/-- Curve-level global unique optimality of the inner cubic $G^0$ approximant in
`arcHausdorffDist` across all abscissa-symmetric degree-at-most-$3$ $G^0$ inner approximants for
every $0 < \varphi \le \pi / 2$ (including the semicircle $\varphi = \pi / 2$). -/
theorem cubicG0Inner_unique_optimal_curve_hausdorff {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hdeg : IsPlanarPolyCurveDeg 3 p) (hsym : IsAbscissaSymmetric p)
    (hg0 : IsG0ArcApprox φ p) (hin : IsInnerApprox p)
    (hne : p ≠ cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) :
    arcHausdorffDist φ (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) <
      arcHausdorffDist φ p := by
  obtain ⟨q, rfl, _⟩ :=
    (isPlanarPolyCurveDeg_three_symm_g0_iff_cubicG0Curve φ p).mp ⟨hdeg, hsym, hg0⟩
  have hq_ne : (q.1, q.2) ≠ (cubicG0InnerXi φ, cubicG0InnerEta φ) := fun heq ↦ by
    apply hne; rw [Prod.ext_iff] at heq; rw [heq.1, heq.2]
  exact cubicG0Inner_strictly_optimal_hausdorff hφ₀ hφ₁ hin hq_ne

end CubicG0InnerOptimality

/-! ### 2. Optimal outer cubic $G^0$ approximant (Subsection 6.2) -/

section CubicG0Outer

/-- The optimal outer cubic $G^0$ abscissa parameter
$\xi^\land(\varphi) = \frac{4 - \cos\varphi}{3}$. -/
noncomputable def cubicG0OuterXi (φ : ℝ) : ℝ :=
  (4 - Real.cos φ) / 3

lemma cubicG0OuterXi_def (φ : ℝ) : cubicG0OuterXi φ = (4 - Real.cos φ) / 3 := by rfl

/-- The optimal outer cubic $G^0$ ordinate parameter
$\eta^\land(\varphi) = \frac{3 - 4\cos\varphi + \cos^2\varphi}{3\sin\varphi}$. -/
noncomputable def cubicG0OuterEta (φ : ℝ) : ℝ :=
  (3 - 4 * Real.cos φ + Real.cos φ ^ 2) / (3 * Real.sin φ)

lemma cubicG0OuterEta_def (φ : ℝ) :
    cubicG0OuterEta φ = (3 - 4 * Real.cos φ + Real.cos φ ^ 2) / (3 * Real.sin φ) := by rfl

/-- For every real $\varphi$, `cubicG0OuterXi φ` is strictly positive ($\ge 1$). -/
theorem cubicG0OuterXi_pos (φ : ℝ) : 0 < cubicG0OuterXi φ := by
  rw [cubicG0OuterXi_def]; linarith [Real.cos_le_one φ]

/-- For $0 < \varphi \le \pi / 2$, `cubicG0OuterEta φ` equals
$\frac{3 - 4 c + c^2}{3\sqrt{1 - c^2}}$ where $c = \cos\varphi$. -/
theorem cubicG0OuterEta_eq_sqrt {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    cubicG0OuterEta φ =
      (3 - 4 * Real.cos φ + Real.cos φ ^ 2) / (3 * √(1 - Real.cos φ ^ 2)) := by
  rw [cubicG0OuterEta_def, sqrt_one_sub_cos_sq_of_Icc_pi hφ₀.le (by linarith [Real.pi_pos])]

/-- For $0 < \varphi \le \pi / 2$, the optimal outer cubic $G^0$ approximant satisfies $G^1$
geometric continuity with the canonical circular arc. -/
theorem isG1ArcApprox_cubicG0Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    IsG1ArcApprox φ (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) := by
  have hs_pos : 0 < Real.sin φ := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc₁ : Real.cos φ < 1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq φ
  let μ : ℝ := 4 * (1 - Real.cos φ) / (3 * Real.sin φ)
  have hμ_pos : 0 < μ := div_pos (by linarith) (by positivity)
  have hbundle : IsPlanarPolyCurveDeg 3 (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) ∧
      IsAbscissaSymmetric (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) ∧
      IsG1ArcApprox φ (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) := by
    rw [isPlanarPolyCurveDeg_three_symm_g1_iff]
    have hp_eq : cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ) =
        bezierCurve ![planarPoint (Real.cos φ) (-Real.sin φ),
          planarPoint (Real.cos φ + μ * Real.sin φ) (-Real.sin φ + μ * Real.cos φ),
          planarPoint (Real.cos φ + μ * Real.sin φ) (Real.sin φ - μ * Real.cos φ),
          planarPoint (Real.cos φ) (Real.sin φ)] := by
      rw [cubicG0Curve_def]; congr 1; ext i : 1
      match i with
      | 0 => exact cubicG0Control_zero _ _ _
      | 1 =>
        rw [cubicG0Control_one]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, planarPoint_ext_iff,
          cubicG0OuterXi_def, cubicG0OuterEta_def]
        dsimp [μ]
        exact ⟨by field_simp [hs_pos.ne']; ring,
          by field_simp [hs_pos.ne']; linear_combination 3 * hs2⟩
      | 2 =>
        rw [cubicG0Control_two]
        simp only [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
          Matrix.cons_val_succ, Matrix.cons_val_zero, planarPoint_ext_iff,
          cubicG0OuterXi_def, cubicG0OuterEta_def]
        dsimp [μ]
        exact ⟨by field_simp [hs_pos.ne']; ring,
          by field_simp [hs_pos.ne']; linear_combination -3 * hs2⟩
      | 3 => exact cubicG0Control_three _ _ _
    refine ⟨μ, ⟨hμ_pos, hp_eq⟩, fun μ' ⟨_, hμ'⟩ ↦ ?_⟩
    have hinj := bezierCurve_injective (hμ'.symm.trans hp_eq)
    have h10 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun hinj 1)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, planarPoint_zero] at h10
    have hmul : (μ' - μ) * Real.sin φ = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hs_pos.ne')
  exact hbundle.2.2

/-- Exact endpoint planar signed curvature of the optimal outer cubic $G^0$ approximant: for
$0 < \varphi \le \pi / 2$,
$\kappa_s(\mathbf{p})(\mp 1) = 1 - \frac{(1 - \cos\varphi)^2}{4}$. -/
theorem planarSignedCurvature_cubicG0Outer_endpoints {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    planarSignedCurvature (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) (-1) =
        1 - (1 - Real.cos φ) ^ 2 / 4 ∧
      planarSignedCurvature (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) 1 =
        1 - (1 - Real.cos φ) ^ 2 / 4 := by
  let b := cubicG0Control φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)
  have hs_pos : 0 < Real.sin φ := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc₁ : Real.cos φ < 1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq φ
  have h1c_pos : 0 < 1 - Real.cos φ := sub_pos.mpr hc₁
  have hd_neg : deriv (bezierCurve b) (-1) =
      planarPoint (2 * (1 - Real.cos φ)) (2 * (1 - Real.cos φ) * Real.cos φ / Real.sin φ) := by
    rw [deriv_bezierCurve_three_neg_one]
    simp only [b, cubicG0Control_one, cubicG0Control_zero, cubicG0OuterXi_def,
      cubicG0OuterEta_def, planarPoint_sub, planarPoint_smul, planarPoint_ext_iff]
    exact ⟨by ring, by field_simp [hs_pos.ne']; linear_combination 3 * hs2⟩
  have hd_pos : deriv (bezierCurve b) 1 =
      planarPoint (-2 * (1 - Real.cos φ)) (2 * (1 - Real.cos φ) * Real.cos φ / Real.sin φ) := by
    rw [deriv_bezierCurve_three_one]
    simp only [b, cubicG0Control_three, cubicG0Control_two, cubicG0OuterXi_def,
      cubicG0OuterEta_def, planarPoint_sub, planarPoint_smul, planarPoint_ext_iff]
    exact ⟨by ring, by field_simp [hs_pos.ne']; linear_combination 3 * hs2⟩
  have hnorm_sq : (2 * (1 - Real.cos φ)) ^ 2 +
      (2 * (1 - Real.cos φ) * Real.cos φ / Real.sin φ) ^ 2 =
      (2 * (1 - Real.cos φ) / Real.sin φ) ^ 2 := by
    field_simp [hs_pos.ne']; rw [hs2]; ring
  have hnorm_neg : ‖deriv (bezierCurve b) (-1)‖ = 2 * (1 - Real.cos φ) / Real.sin φ := by
    rw [hd_neg, norm_eq_sqrt_coords, planarPoint_zero, planarPoint_one, hnorm_sq,
      Real.sqrt_sq (by positivity)]
  have hnorm_pos : ‖deriv (bezierCurve b) 1‖ = 2 * (1 - Real.cos φ) / Real.sin φ := by
    have hneg_sq : (-2 * (1 - Real.cos φ)) ^ 2 = (2 * (1 - Real.cos φ)) ^ 2 := by ring
    rw [hd_pos, norm_eq_sqrt_coords, planarPoint_zero, planarPoint_one, hneg_sq, hnorm_sq,
      Real.sqrt_sq (by positivity)]
  have hd2_neg : deriv (deriv (bezierCurve b)) (-1) =
      planarPoint (-2 * (1 - Real.cos φ)) (3 * (1 - Real.cos φ) ^ 2 / Real.sin φ) := by
    rw [deriv_two_bezierCurve_three_neg_one]
    simp only [b, cubicG0Control_two, cubicG0Control_one, cubicG0Control_zero,
      cubicG0OuterXi_def, cubicG0OuterEta_def, planarPoint_smul, planarPoint_sub, planarPoint_add,
      planarPoint_ext_iff]
    exact ⟨by ring, by field_simp [hs_pos.ne']; linear_combination -3 * hs2⟩
  have hd2_pos : deriv (deriv (bezierCurve b)) 1 =
      planarPoint (-2 * (1 - Real.cos φ)) (-3 * (1 - Real.cos φ) ^ 2 / Real.sin φ) := by
    rw [deriv_two_bezierCurve_three_one]
    simp only [b, cubicG0Control_three, cubicG0Control_two, cubicG0Control_one,
      cubicG0OuterXi_def, cubicG0OuterEta_def, planarPoint_smul, planarPoint_sub, planarPoint_add,
      planarPoint_ext_iff]
    exact ⟨by ring, by field_simp [hs_pos.ne']; linear_combination 3 * hs2⟩
  rw [cubicG0Curve_def]
  constructor
  · rw [planarSignedCurvature_def, hnorm_neg, hd_neg, hd2_neg, planarPoint_zero, planarPoint_one,
      planarPoint_zero, planarPoint_one]
    field_simp [hs_pos.ne', h1c_pos.ne']
    rw [hs2]; ring
  · rw [planarSignedCurvature_def, hnorm_pos, hd_pos, hd2_pos, planarPoint_zero, planarPoint_one,
      planarPoint_zero, planarPoint_one]
    field_simp [hs_pos.ne', h1c_pos.ne']
    rw [hs2]; ring

/-- For every $0 < \varphi \le \pi / 2$, the optimal outer cubic $G^0$ approximant is **not** a
$G^2$ circular arc approximant because its endpoint signed curvature is strictly less than $1$. -/
theorem not_isG2ArcApprox_cubicG0Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    ¬ IsG2ArcApprox φ (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) := by
  intro hg2
  obtain ⟨_, _, hcurv1⟩ := (isG2ArcApprox_iff φ _).mp hg2
  rw [(planarSignedCurvature_cubicG0Outer_endpoints hφ₀ hφ₁).2] at hcurv1
  have h1c_pos : 0 < 1 - Real.cos φ := sub_pos.mpr (cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁)
  nlinarith [sq_pos_of_pos h1c_pos]

/-- Exact factored profile of the simplified radial error of the optimal outer cubic $G^0$
approximant:
$\psi(t, \xi^\land, \eta^\land) =
\frac{(1 - \cos\varphi)^3}{4(1 + \cos\varphi)}\,t^2(1 - t^2)^2$. -/
theorem simplifiedRadialError_cubicG0Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (t : ℝ) :
    simplifiedRadialError (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) t =
      ((1 - Real.cos φ) ^ 3 / (4 * (1 + Real.cos φ))) * chebCubicOuterProfile t := by
  have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs_pos : 0 < Real.sin φ := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have h1c_pos : 0 < 1 + Real.cos φ := by linarith
  have hs2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq φ
  have ha2 : cubicG0CoeffA2 (Real.cos φ) (cubicG0OuterEta φ) =
      (1 - Real.cos φ) ^ 3 / (4 * (1 + Real.cos φ)) := by
    rw [cubicG0CoeffA2_cos hφ₀.le (by linarith [Real.pi_pos]), cubicG0OuterEta_def]
    have hdiff : 3 * ((3 - 4 * Real.cos φ + Real.cos φ ^ 2) / (3 * Real.sin φ)) - Real.sin φ =
        2 * (1 - Real.cos φ) ^ 2 / Real.sin φ := by
      field_simp [hs_pos.ne']; linear_combination -hs2
    rw [hdiff, div_pow, hs2]
    field_simp [h1c_pos.ne', (one_sub_cos_sq_pos_of_Ioc_pi_div_two hφ₀ hφ₁).ne']; ring
  have ha1 : cubicG0CoeffA1 (Real.cos φ) (cubicG0OuterXi φ) (cubicG0OuterEta φ) =
      -((1 - Real.cos φ) ^ 3 / (4 * (1 + Real.cos φ))) := by
    rw [cubicG0CoeffA1_cos hφ₀.le (by linarith [Real.pi_pos]), cubicG0OuterXi_def,
      cubicG0OuterEta_def]
    have hsum : (3 - 4 * Real.cos φ + Real.cos φ ^ 2) / (3 * Real.sin φ) + Real.sin φ =
        (6 - 4 * Real.cos φ - 2 * Real.cos φ ^ 2) / (3 * Real.sin φ) := by
      field_simp [hs_pos.ne']; linear_combination 3 * hs2
    rw [hsum, div_pow, mul_pow, hs2]
    field_simp [h1c_pos.ne', (one_sub_cos_sq_pos_of_Ioc_pi_div_two hφ₀ hφ₁).ne']; ring
  have ha0 : cubicG0CoeffA0 (Real.cos φ) (cubicG0OuterXi φ) = 0 := by
    rw [cubicG0CoeffA0_def, cubicG0OuterXi_def]; ring
  rw [simplifiedRadialError_cubicG0Curve hφ₀.le (by linarith [Real.pi_pos]), ha2, ha1, ha0,
    evalQuadAt_def, chebCubicOuterProfile_def]
  ring

/-- For $0 < \varphi \le \pi / 2$, the optimal outer cubic $G^0$ curve is an outer approximant. -/
theorem isOuterApprox_cubicG0Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    IsOuterApprox (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) := by
  have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc₁ := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  rw [isOuterApprox_def]; intro t _
  rw [simplifiedRadialError_cubicG0Outer hφ₀ hφ₁]
  have h1c : 0 < 1 - Real.cos φ := sub_pos.mpr hc₁
  exact mul_nonneg (div_nonneg (pow_nonneg h1c.le 3) (by linarith)) (chebCubicOuterProfile_nonneg t)

/-- Exact uniform simplified radial error of the optimal outer cubic $G^0$ approximant:
$\max_{t \in [-1, 1]} |\psi(t, \xi^\land, \eta^\land)| =
\frac{(1 - \cos\varphi)^3}{27(1 + \cos\varphi)}$. -/
theorem maxSimplifiedError_cubicG0Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    maxSimplifiedError (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) =
      (1 - Real.cos φ) ^ 3 / (27 * (1 + Real.cos φ)) := by
  have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc₁ := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have h1c_pos : 0 < 1 + Real.cos φ := by linarith
  have hlead_nn : 0 ≤ (1 - Real.cos φ) ^ 3 / (4 * (1 + Real.cos φ)) :=
    div_nonneg (pow_nonneg (sub_nonneg.mpr hc₁.le) 3) (by linarith)
  have hpeak_val : ((1 - Real.cos φ) ^ 3 / (4 * (1 + Real.cos φ))) * (4 / 27) =
      (1 - Real.cos φ) ^ 3 / (27 * (1 + Real.cos φ)) := by
    field_simp [h1c_pos.ne']
  refine maxSimplifiedError_eq_of_bound_and_attained
    (continuous_cubicG0Curve _ _ _).continuousOn (fun t ht ↦ ?_)
    (t₀ := √3 / 3) sqrt_three_div_three_mem_Icc ?_
  · rw [simplifiedRadialError_cubicG0Outer hφ₀ hφ₁,
      abs_of_nonneg (mul_nonneg hlead_nn (chebCubicOuterProfile_nonneg t))]
    exact (mul_le_mul_of_nonneg_left (chebCubicOuterProfile_le ht) hlead_nn).trans_eq hpeak_val
  · rw [simplifiedRadialError_cubicG0Outer hφ₀ hφ₁, chebCubicOuterProfile_sqrt_three_div_three,
      abs_of_nonneg (by positivity), hpeak_val]

/-- Exact uniform radial error of the optimal outer cubic $G^0$ approximant. -/
theorem maxRadialError_cubicG0Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    maxRadialError (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) =
      √(1 + (1 - Real.cos φ) ^ 3 / (27 * (1 + Real.cos φ))) - 1 := by
  rw [maxRadialError_eq_of_isOuterApprox (continuous_cubicG0Curve _ _ _).continuousOn
    (isOuterApprox_cubicG0Outer hφ₀ hφ₁), maxSimplifiedError_cubicG0Outer hφ₀ hφ₁]

/-- Exact Hausdorff distance coincidence for the optimal outer cubic $G^0$ approximant:
`arcHausdorffDist` equals `maxRadialError` for all $0 < \varphi \le \pi / 2$. -/
theorem arcHausdorffDist_cubicG0Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    arcHausdorffDist φ (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) =
      maxRadialError (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) := by
  let c := Real.cos φ
  let s := Real.sin φ
  have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc₁ := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs_pos : 0 < s := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linear_combination Real.sin_sq_add_cos_sq φ
  have heta_pos : 0 < cubicG0OuterEta φ := by
    rw [cubicG0OuterEta_def]
    have hnum : 3 - 4 * c + c ^ 2 = (1 - c) * (3 - c) := by ring
    rw [hnum]; exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  have hcone_mid : cubicG0OuterEta φ * c ≤ cubicG0OuterXi φ * s := by
    rw [cubicG0OuterEta_def, cubicG0OuterXi_def]
    change ((3 - 4 * c + c ^ 2) / (3 * s)) * c ≤ ((4 - c) / 3) * s
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hdiff : 0 ≤ ((4 - c) / 3) * s * (3 * s) - (3 - 4 * c + c ^ 2) * c := by
      have hid : ((4 - c) / 3) * s * (3 * s) - (3 - 4 * c + c ^ 2) * c =
          4 * (1 - c) + (4 - c) * (s ^ 2 - (1 - c ^ 2)) := by ring
      rw [hid, hs2, sub_self, mul_zero, add_zero]; linarith
    linarith
  rw [cubicG0Curve_def]
  refine arcHausdorffDist_bezierCurve_eq_maxRadialError_of_control_sector hφ₀ hφ₁
    (by rw [← cubicG0Curve_def]; exact isG0ArcApprox_cubicG0Curve _ _ _)
    (fun i ↦ ?_) ⟨(1 : Fin 4), by decide, by decide, ?_⟩
  · fin_cases i
    · change |cubicG0Control φ (cubicG0OuterXi φ) (cubicG0OuterEta φ) 0 1| * c ≤
          cubicG0Control φ (cubicG0OuterXi φ) (cubicG0OuterEta φ) 0 0 * s
      rw [cubicG0Control_zero, planarPoint_zero, planarPoint_one, abs_neg, abs_of_pos hs_pos]
      linarith
    · change |cubicG0Control φ (cubicG0OuterXi φ) (cubicG0OuterEta φ) 1 1| * c ≤
          cubicG0Control φ (cubicG0OuterXi φ) (cubicG0OuterEta φ) 1 0 * s
      rw [cubicG0Control_one, planarPoint_zero, planarPoint_one, abs_neg, abs_of_pos heta_pos]
      exact hcone_mid
    · change |cubicG0Control φ (cubicG0OuterXi φ) (cubicG0OuterEta φ) 2 1| * c ≤
          cubicG0Control φ (cubicG0OuterXi φ) (cubicG0OuterEta φ) 2 0 * s
      rw [cubicG0Control_two, planarPoint_zero, planarPoint_one, abs_of_pos heta_pos]
      exact hcone_mid
    · change |cubicG0Control φ (cubicG0OuterXi φ) (cubicG0OuterEta φ) 3 1| * c ≤
          cubicG0Control φ (cubicG0OuterXi φ) (cubicG0OuterEta φ) 3 0 * s
      rw [cubicG0Control_three, planarPoint_zero, planarPoint_one, abs_of_pos hs_pos]
      linarith
  · rw [cubicG0Control_one, planarPoint_zero]; exact cubicG0OuterXi_pos φ

private lemma cubicG0Outer_neg_xi_impossible_of_cos_pos {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hc_pos : 0 < Real.cos φ)
    (hξ_neg_case : 3 * ξ + Real.cos φ ≤ -4)
    (hlin_ge1 : 1 ≤ ξ * Real.cos φ + η * Real.sin φ)
    (hpeak_ineq : (3 * η + 5 * Real.sin φ) ^ 2 + 27 * (ξ + Real.cos φ) ^ 2 ≤
      (3 * cubicG0OuterEta φ + 5 * Real.sin φ) ^ 2 +
        27 * (cubicG0OuterXi φ + Real.cos φ) ^ 2) :
    False := by
  let c := Real.cos φ
  let s := Real.sin φ
  let ξh := cubicG0OuterXi φ
  let ηh := cubicG0OuterEta φ
  have hc₁ := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs_pos : 0 < s := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linear_combination Real.sin_sq_add_cos_sq φ
  have hd_nn : 0 ≤ -4 - c - 3 * ξ := by linarith
  have h3ηh_s : 3 * ηh * s = 3 - 4 * c + c ^ 2 := by
    dsimp [ηh]; rw [cubicG0OuterEta_def]
    change 3 * ((3 - 4 * c + c ^ 2) / (3 * s)) * s = 3 - 4 * c + c ^ 2
    field_simp [hs_pos.ne']
  have h3ξh : 3 * ξh = 4 - c := by
    dsimp [ξh]; rw [cubicG0OuterXi_def]; change 3 * ((4 - c) / 3) = 4 - c; ring
  have hmul_peak : ((3 * η + 5 * s) ^ 2 + 27 * (ξ + c) ^ 2) * s ^ 2 ≤
      ((3 * ηh + 5 * s) ^ 2 + 27 * (ξh + c) ^ 2) * s ^ 2 :=
    mul_le_mul_of_nonneg_right hpeak_ineq (sq_nonneg s)
  have hrhs_eq : ((3 * ηh + 5 * s) ^ 2 + 27 * (ξh + c) ^ 2) * s ^ 2 =
      (8 - 4 * c - 4 * c ^ 2) ^ 2 + 3 * (1 - c ^ 2) * (4 + 2 * c) ^ 2 := by
    have h1 : (3 * ηh + 5 * s) * s = 8 - 4 * c - 4 * c ^ 2 := by
      calc (3 * ηh + 5 * s) * s = 3 * ηh * s + 5 * s ^ 2 := by ring
        _ = 8 - 4 * c - 4 * c ^ 2 := by rw [h3ηh_s, hs2]; ring
    have h2 : ξh + c = (4 + 2 * c) / 3 := by linarith
    calc ((3 * ηh + 5 * s) ^ 2 + 27 * (ξh + c) ^ 2) * s ^ 2
        = ((3 * ηh + 5 * s) * s) ^ 2 + 27 * s ^ 2 * (ξh + c) ^ 2 := by ring
      _ = (8 - 4 * c - 4 * c ^ 2) ^ 2 + 3 * (1 - c ^ 2) * (4 + 2 * c) ^ 2 := by
          rw [h1, hs2, h2]; ring
  have hlhs_ge : (8 - 5 * c ^ 2 - 3 * ξ * c) ^ 2 + 27 * (1 - c ^ 2) * (ξ + c) ^ 2 ≤
      ((3 * η + 5 * s) ^ 2 + 27 * (ξ + c) ^ 2) * s ^ 2 := by
    have hlin_s : 8 - 5 * c ^ 2 - 3 * ξ * c ≤ (3 * η + 5 * s) * s := by
      calc 8 - 5 * c ^ 2 - 3 * ξ * c = 3 * (1 - ξ * c) + 5 * (1 - c ^ 2) := by ring
        _ ≤ 3 * (η * s) + 5 * s ^ 2 := by rw [hs2]; linarith
        _ = (3 * η + 5 * s) * s := by ring
    have hpos_l : 0 < 8 - 5 * c ^ 2 - 3 * ξ * c := by nlinarith
    have hsq_l : (8 - 5 * c ^ 2 - 3 * ξ * c) ^ 2 ≤ ((3 * η + 5 * s) * s) ^ 2 := by nlinarith
    have heq_r : ((3 * η + 5 * s) ^ 2 + 27 * (ξ + c) ^ 2) * s ^ 2 =
        ((3 * η + 5 * s) * s) ^ 2 + 27 * (1 - c ^ 2) * (ξ + c) ^ 2 := by
      rw [← hs2]; ring
    linarith
  have hgap_id : (8 - 5 * c ^ 2 - 3 * ξ * c) ^ 2 + 27 * (1 - c ^ 2) * (ξ + c) ^ 2 -
      ((8 - 4 * c - 4 * c ^ 2) ^ 2 + 3 * (1 - c ^ 2) * (4 + 2 * c) ^ 2) =
      (3 - 2 * c ^ 2) * (-4 - c - 3 * ξ) ^ 2 +
        4 * (1 + c) * (2 - c) * (3 - c) * (-4 - c - 3 * ξ) +
        32 * c * (c ^ 2 + 1) := by ring
  have hgap_pos : 0 < (3 - 2 * c ^ 2) * (-4 - c - 3 * ξ) ^ 2 +
      4 * (1 + c) * (2 - c) * (3 - c) * (-4 - c - 3 * ξ) +
      32 * c * (c ^ 2 + 1) := by
    have h1 : 0 ≤ (3 - 2 * c ^ 2) * (-4 - c - 3 * ξ) ^ 2 :=
      mul_nonneg (by nlinarith) (sq_nonneg _)
    have h2 : 0 ≤ 4 * (1 + c) * (2 - c) * (3 - c) * (-4 - c - 3 * ξ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hd_nn
    have h3 : 0 < 32 * c * (c ^ 2 + 1) := by positivity
    linarith
  linarith

private lemma cubicG0Outer_neg_xi_pi_div_two {φ ξ η : ℝ}
    (hc_eq : Real.cos φ = 0) (hs_pos : 0 < Real.sin φ)
    (hs2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2)
    (hξ_neg_case : 3 * ξ + Real.cos φ ≤ -4)
    (hlin_ge1 : 1 ≤ ξ * Real.cos φ + η * Real.sin φ)
    (hpeak_ineq : (3 * η + 5 * Real.sin φ) ^ 2 + 27 * (ξ + Real.cos φ) ^ 2 ≤
      (3 * cubicG0OuterEta φ + 5 * Real.sin φ) ^ 2 +
        27 * (cubicG0OuterXi φ + Real.cos φ) ^ 2) :
    Real.cos φ = 0 ∧ ξ = -cubicG0OuterXi φ ∧ η = cubicG0OuterEta φ := by
  have hs_sq1 : Real.sin φ ^ 2 = (1 : ℝ) ^ 2 := by rw [hs2, hc_eq]; ring
  have hs_eq1 : Real.sin φ = 1 := (sq_eq_sq₀ hs_pos.le zero_le_one).mp hs_sq1
  have hηh_eq1 : cubicG0OuterEta φ = 1 := by
    rw [cubicG0OuterEta_def, hc_eq, hs_eq1]; norm_num
  have hξh_eq : cubicG0OuterXi φ = 4 / 3 := by
    rw [cubicG0OuterXi_def, hc_eq]; norm_num
  have hη_ge1 : 1 ≤ η := by rw [hc_eq, hs_eq1] at hlin_ge1; linarith
  have hξ_le_neg : ξ ≤ -4 / 3 := by rw [hc_eq] at hξ_neg_case; linarith
  rw [hc_eq, hs_eq1, hηh_eq1, hξh_eq] at hpeak_ineq
  have hη_diff : 0 ≤ (3 * η + 5) ^ 2 - 64 := by
    have hid : (3 * η + 5) ^ 2 - 64 = 3 * (η - 1) * (3 * η + 13) := by ring
    rw [hid]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hξ_diff : 0 ≤ 27 * ξ ^ 2 - 48 := by
    have hid : 27 * ξ ^ 2 - 48 = 3 * (-4 - 3 * ξ) * (4 - 3 * ξ) := by ring
    rw [hid]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hsum_le : ((3 * η + 5) ^ 2 - 64) + (27 * ξ ^ 2 - 48) ≤ 0 := by linarith
  have hη_sq_eq : (3 * η + 5) ^ 2 = (8 : ℝ) ^ 2 := by linarith
  have hη_eq1 : η = 1 := by
    have h := (sq_eq_sq₀ (by linarith) (by norm_num)).mp hη_sq_eq; linarith
  have hξ_sq_eq : (-ξ) ^ 2 = (4 / 3 : ℝ) ^ 2 := by linarith
  have hξ_eq_neg : ξ = -4 / 3 := by
    have h := (sq_eq_sq₀ (by linarith) (by norm_num)).mp hξ_sq_eq; linarith
  exact ⟨hc_eq, by rw [hξ_eq_neg, hξh_eq]; ring, by rw [hη_eq1, hηh_eq1]⟩

private lemma cubicG0Outer_pos_xi_eq {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (hξ_ge : 4 ≤ 3 * ξ + Real.cos φ)
    (hlin_ge1 : 1 ≤ ξ * Real.cos φ + η * Real.sin φ)
    (hpeak_ineq : (3 * η + 5 * Real.sin φ) ^ 2 + 27 * (ξ + Real.cos φ) ^ 2 ≤
      (3 * cubicG0OuterEta φ + 5 * Real.sin φ) ^ 2 +
        27 * (cubicG0OuterXi φ + Real.cos φ) ^ 2) :
    ξ = cubicG0OuterXi φ ∧ η = cubicG0OuterEta φ := by
  let c := Real.cos φ
  let s := Real.sin φ
  let ξh := cubicG0OuterXi φ
  let ηh := cubicG0OuterEta φ
  have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc₁ := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs_pos : 0 < s := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linear_combination Real.sin_sq_add_cos_sq φ
  have hlin_hat : ξh * c + ηh * s = 1 := by
    dsimp [ξh, ηh]; rw [cubicG0OuterXi_def, cubicG0OuterEta_def]
    change ((4 - c) / 3) * c + ((3 - 4 * c + c ^ 2) / (3 * s)) * s = 1
    field_simp [hs_pos.ne']; ring
  have h3ηh_le_4s : 3 * ηh ≤ 4 * s := by
    dsimp [ηh]; rw [cubicG0OuterEta_def]
    change 3 * ((3 - 4 * c + c ^ 2) / (3 * s)) ≤ 4 * s
    have h1 : 3 * ((3 - 4 * c + c ^ 2) / (3 * s)) = (3 - 4 * c + c ^ 2) / s := by
      field_simp [hs_pos.ne']
    rw [h1, div_le_iff₀ hs_pos]
    have hid : 4 * s ^ 2 - (3 - 4 * c + c ^ 2) = (1 - c) * (1 + 5 * c) := by rw [hs2]; ring
    nlinarith
  have hξ_ge_hat : ξh ≤ ξ := by dsimp [ξh]; rw [cubicG0OuterXi_def]; linarith
  have hξc_sq : (ξh + c) ^ 2 ≤ (ξ + c) ^ 2 := by
    have hpos : 0 ≤ ξh + c := by dsimp [ξh]; rw [cubicG0OuterXi_def]; linarith
    nlinarith
  have hηs_sq : (3 * η + 5 * s) ^ 2 ≤ (3 * ηh + 5 * s) ^ 2 := by linarith
  have hη_le_hat : η ≤ ηh := by
    have hηh_pos : 0 < ηh := by
      dsimp [ηh]; rw [cubicG0OuterEta_def]
      have hnum : 3 - 4 * c + c ^ 2 = (1 - c) * (3 - c) := by ring
      rw [hnum]; exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    have habs : |3 * η + 5 * s| ≤ 3 * ηh + 5 * s := by
      have h1 := Real.sqrt_le_sqrt hηs_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h1
    linarith [(abs_le.mp habs).2]
  rcases eq_or_lt_of_le hc₀ with hc_zero | hc_pos
  · have hc_eq : c = 0 := hc_zero.symm
    have hη_ge_hat : ηh ≤ η := by
      change 1 ≤ ξ * c + η * s at hlin_ge1
      have h1 : 1 ≤ η * s := by rw [hc_eq, mul_zero, zero_add] at hlin_ge1; exact hlin_ge1
      have h2 : ηh * s = 1 := by rw [hc_eq, mul_zero, zero_add] at hlin_hat; exact hlin_hat
      have h3 : 0 ≤ (η - ηh) * s := by linarith
      linarith [nonneg_of_mul_nonneg_left h3 hs_pos]
    have hη_eq : η = ηh := le_antisymm hη_le_hat hη_ge_hat
    rw [hη_eq] at hpeak_ineq
    have hξ_sq_eq : (ξ + c) ^ 2 = (ξh + c) ^ 2 := le_antisymm (by linarith) hξc_sq
    have hξ_eq : ξ = ξh := by
      have hpos1 : 0 ≤ ξh + c := by dsimp [ξh]; rw [cubicG0OuterXi_def]; linarith
      have hpos2 : 0 ≤ ξ + c := by linarith
      linarith [(sq_eq_sq₀ hpos2 hpos1).mp hξ_sq_eq]
    exact ⟨hξ_eq, hη_eq⟩
  · let ξ_sub : ℝ := (s * (ηh - η) + c * ξh) / c
    have hξ_ge_sub : ξ_sub ≤ ξ := by dsimp [ξ_sub]; rw [div_le_iff₀ hc_pos]; linarith
    have hsub_pos : 0 ≤ ξ_sub + c := by
      dsimp [ξ_sub]
      have h1 : 0 ≤ s * (ηh - η) := mul_nonneg hs_pos.le (sub_nonneg.mpr hη_le_hat)
      have h2 : 0 < ξh := cubicG0OuterXi_pos φ
      positivity
    have hsub_sq : (ξ_sub + c) ^ 2 ≤ (ξ + c) ^ 2 := by nlinarith
    have hdiff_ge0 : 0 ≤ (3 * ηh + 5 * s) ^ 2 + 27 * (ξh + c) ^ 2 -
        (3 * η + 5 * s) ^ 2 - 27 * (ξ_sub + c) ^ 2 := by linarith
    have hid_593 : c ^ 2 * ((3 * ηh + 5 * s) ^ 2 + 27 * (ξh + c) ^ 2 -
        (3 * η + 5 * s) ^ 2 - 27 * (ξ_sub + c) ^ 2) =
        -3 * (ηh - η) *
          ((9 - 6 * c ^ 2) * (ηh - η) + 2 * c ^ 2 * (4 * s - 3 * ηh) +
            18 * c * s * ξh) := by
      have hdiv : c * ξ_sub = s * (ηh - η) + c * ξh := by
        dsimp [ξ_sub]; exact mul_div_cancel₀ _ hc_pos.ne'
      have hexp : c ^ 2 * (27 * (ξ_sub + c) ^ 2) = 27 * (c * ξ_sub + c ^ 2) ^ 2 := by ring
      rw [mul_sub, mul_sub, mul_add, hexp, hdiv]
      linear_combination -27 * (ηh - η) ^ 2 * hs2
    have hmul_ge0 : 0 ≤ -3 * (ηh - η) *
        ((9 - 6 * c ^ 2) * (ηh - η) + 2 * c ^ 2 * (4 * s - 3 * ηh) +
          18 * c * s * ξh) := by
      rw [← hid_593]; exact mul_nonneg (sq_nonneg c) hdiff_ge0
    have hbr_pos : 0 < (9 - 6 * c ^ 2) * (ηh - η) + 2 * c ^ 2 * (4 * s - 3 * ηh) +
        18 * c * s * ξh := by
      have h1 : 0 ≤ (9 - 6 * c ^ 2) * (ηh - η) :=
        mul_nonneg (by nlinarith) (sub_nonneg.mpr hη_le_hat)
      have h2 : 0 ≤ 2 * c ^ 2 * (4 * s - 3 * ηh) :=
        mul_nonneg (by positivity) (by linarith)
      have h3 : 0 < 18 * c * s * ξh := by
        have hξh_pos := cubicG0OuterXi_pos φ; positivity
      linarith
    have hη_eq : η = ηh := by
      by_contra hne_η
      have hpos_diff : 0 < ηh - η := sub_pos.mpr (lt_of_le_of_ne hη_le_hat hne_η)
      have hneg : -3 * (ηh - η) *
          ((9 - 6 * c ^ 2) * (ηh - η) + 2 * c ^ 2 * (4 * s - 3 * ηh) +
            18 * c * s * ξh) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hbr_pos
      linarith
    rw [hη_eq] at hpeak_ineq
    have hξ_sq_eq : (ξ + c) ^ 2 = (ξh + c) ^ 2 := le_antisymm (by linarith) hξc_sq
    have hξ_eq : ξ = ξh := by
      have hpos1 : 0 ≤ ξh + c := by dsimp [ξh]; rw [cubicG0OuterXi_def]; linarith
      have hpos2 : 0 ≤ ξ + c := by linarith
      linarith [(sq_eq_sq₀ hpos2 hpos1).mp hξ_sq_eq]
    exact ⟨hξ_eq, hη_eq⟩

private lemma cubicG0Outer_le_imp_eq_or_neg_symm {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (hout : IsOuterApprox (cubicG0Curve φ ξ η))
    (hle : maxSimplifiedError (cubicG0Curve φ ξ η) ≤
      maxSimplifiedError (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ))) :
    (ξ = cubicG0OuterXi φ ∧ η = cubicG0OuterEta φ) ∨
      (Real.cos φ = 0 ∧ ξ = -cubicG0OuterXi φ ∧ η = cubicG0OuterEta φ) := by
  let c := Real.cos φ
  let s := Real.sin φ
  let ξh := cubicG0OuterXi φ
  let ηh := cubicG0OuterEta φ
  have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs_pos : 0 < s := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linear_combination Real.sin_sq_add_cos_sq φ
  have hout0 : 0 ≤ simplifiedRadialError (cubicG0Curve φ ξ η) 0 :=
    (isOuterApprox_def _).mp hout 0 ⟨by norm_num, by norm_num⟩
  rw [simplifiedRadialError_cubicG0Curve_zero] at hout0
  have h3ξ_sq : 16 ≤ (3 * ξ + c) ^ 2 := by
    change (3 * ξ + c) ^ 2 / 16 - 1 ≥ 0 at hout0; linarith
  have hder_nonpos : deriv (simplifiedRadialError (cubicG0Curve φ ξ η)) 1 ≤ 0 := by
    let P : ℝ → ℝ := fun t ↦
      evalQuadAt (cubicG0CoeffA2 c η) (cubicG0CoeffA1 c ξ η) (cubicG0CoeffA0 c ξ) (t ^ 2)
    have hcont : ContinuousAt P 1 := by dsimp [P]; simp_rw [evalQuadAt_def]; fun_prop
    have hq1_le : P 1 ≤ 0 := by
      refine nonpos_at_one_of_one_sub_sq_pow_mul_nonpos (m := 1) hcont fun t ht ↦ ?_
      have hout_t := (isOuterApprox_def _).mp hout t (Set.Ioo_subset_Icc_self ht)
      rw [simplifiedRadialError_cubicG0Curve hφ₀.le (by linarith [Real.pi_pos])] at hout_t
      dsimp [P]
      have heq : (1 - t ^ 2) ^ 1 *
          evalQuadAt (cubicG0CoeffA2 c η) (cubicG0CoeffA1 c ξ η) (cubicG0CoeffA0 c ξ) (t ^ 2) =
          -((t ^ 2 - 1) * evalQuadAt (cubicG0CoeffA2 c η)
            (cubicG0CoeffA1 c ξ η) (cubicG0CoeffA0 c ξ) (t ^ 2)) := by ring
      rw [heq]; dsimp [c]; linarith
    have hq1_eval : evalQuadAt (cubicG0CoeffA2 (Real.cos φ) η)
        (cubicG0CoeffA1 (Real.cos φ) ξ η) (cubicG0CoeffA0 (Real.cos φ) ξ) 1 ≤ 0 := by
      simpa only [P, one_pow] using hq1_le
    rw [deriv_simplifiedRadialError_cubicG0Curve_one_eq_evalQuadAt hφ₀.le
      (by linarith [Real.pi_pos])]
    linarith
  rw [deriv_simplifiedRadialError_cubicG0Curve_one] at hder_nonpos
  have hlin_ge1 : 1 ≤ ξ * c + η * s := by
    change 3 * (1 - ξ * c - η * s) ≤ 0 at hder_nonpos; linarith
  have hp_cont : ContinuousOn (cubicG0Curve φ ξ η) (Set.Icc (-1 : ℝ) 1) :=
    (continuous_cubicG0Curve φ ξ η).continuousOn
  have hval_peak_le : simplifiedRadialError (cubicG0Curve φ ξ η) (√3 / 3) ≤
      simplifiedRadialError (cubicG0Curve φ ξh ηh) (√3 / 3) := by
    have hle_p := ((maxSimplifiedError_le_iff hp_cont _).mp hle)
      (√3 / 3) sqrt_three_div_three_mem_Icc
    have habs_le := (le_abs_self _).trans hle_p
    have hpeak_hat : simplifiedRadialError (cubicG0Curve φ ξh ηh) (√3 / 3) =
        maxSimplifiedError (cubicG0Curve φ ξh ηh) := by
      have h1c_pos : 0 < 1 + Real.cos φ := by linarith
      rw [simplifiedRadialError_cubicG0Outer hφ₀ hφ₁, chebCubicOuterProfile_sqrt_three_div_three,
        maxSimplifiedError_cubicG0Outer hφ₀ hφ₁]
      field_simp [h1c_pos.ne']
    linarith
  rw [simplifiedRadialError_cubicG0Curve_sqrt_three_div_three,
    simplifiedRadialError_cubicG0Curve_sqrt_three_div_three] at hval_peak_le
  have hpeak_ineq : (3 * η + 5 * s) ^ 2 + 27 * (ξ + c) ^ 2 ≤
      (3 * ηh + 5 * s) ^ 2 + 27 * (ξh + c) ^ 2 := by
    change ((3 * η + 5 * s) ^ 2 + 27 * (ξ + c) ^ 2 - 108) / 108 ≤
      ((3 * ηh + 5 * s) ^ 2 + 27 * (ξh + c) ^ 2 - 108) / 108 at hval_peak_le
    linarith
  have habs_3ξ : 4 ≤ |3 * ξ + c| := by
    have h4 : (4 : ℝ) ^ 2 ≤ (3 * ξ + c) ^ 2 := by linarith
    have h1 := Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_sq (by norm_num), Real.sqrt_sq_eq_abs] at h1
  rcases le_abs.mp habs_3ξ with hξ_ge | hξ_neg_case
  · exact Or.inl (cubicG0Outer_pos_xi_eq hφ₀ hφ₁ hξ_ge hlin_ge1 hpeak_ineq)
  · have hξ_le_neg4 : 3 * ξ + Real.cos φ ≤ -4 := by dsimp [c] at hξ_neg_case; linarith
    rcases eq_or_lt_of_le hc₀ with hc_zero | hc_pos
    · exact Or.inr (cubicG0Outer_neg_xi_pi_div_two hc_zero.symm hs_pos hs2
        hξ_le_neg4 hlin_ge1 hpeak_ineq)
    · exact (cubicG0Outer_neg_xi_impossible_of_cos_pos hφ₀ hφ₁ hc_pos hξ_le_neg4
        hlin_ge1 hpeak_ineq).elim

/-- Strict global optimality of `(cubicG0OuterXi φ, cubicG0OuterEta φ)` in `maxSimplifiedError`
across all $(\xi, \eta) \in \mathbb{R}^2$ for $0 < \varphi < \pi / 2$. -/
theorem cubicG0Outer_strictly_optimal_simplified_lt_pi_div_two {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hout : IsOuterApprox (cubicG0Curve φ ξ η))
    (hne : (ξ, η) ≠ (cubicG0OuterXi φ, cubicG0OuterEta φ)) :
    maxSimplifiedError (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) <
      maxSimplifiedError (cubicG0Curve φ ξ η) := by
  by_contra hle
  have hc_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩
  rcases cubicG0Outer_le_imp_eq_or_neg_symm hφ₀ hφ₁.le hout (not_lt.mp hle) with
    ⟨rfl, rfl⟩ | ⟨hc_z, _, _⟩
  · exact hne rfl
  · exact hc_pos.ne' hc_z

/-- Strict global optimality of `(cubicG0OuterXi φ, cubicG0OuterEta φ)` in `maxSimplifiedError`
across all $(\xi, \eta)$ with $\xi > 0$ for every $0 < \varphi \le \pi / 2$ (including the
semicircle $\varphi = \pi / 2$). -/
theorem cubicG0Outer_strictly_optimal_simplified {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hout : IsOuterApprox (cubicG0Curve φ ξ η))
    (hne : (ξ, η) ≠ (cubicG0OuterXi φ, cubicG0OuterEta φ)) :
    maxSimplifiedError (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) <
      maxSimplifiedError (cubicG0Curve φ ξ η) := by
  by_contra hle
  rcases cubicG0Outer_le_imp_eq_or_neg_symm hφ₀ hφ₁ hout (not_lt.mp hle) with
    ⟨rfl, rfl⟩ | ⟨_, hξ_neg, _⟩
  · exact hne rfl
  · linarith [cubicG0OuterXi_pos φ]

/-- Strict global optimality of `(cubicG0OuterXi φ, cubicG0OuterEta φ)` in `maxRadialError`
across all $(\xi, \eta)$ with $\xi > 0$ for every $0 < \varphi \le \pi / 2$. -/
theorem cubicG0Outer_strictly_optimal_radial {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hout : IsOuterApprox (cubicG0Curve φ ξ η))
    (hne : (ξ, η) ≠ (cubicG0OuterXi φ, cubicG0OuterEta φ)) :
    maxRadialError (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) <
      maxRadialError (cubicG0Curve φ ξ η) := by
  rw [maxRadialError_lt_iff_maxSimplifiedError_lt_of_isOuterApprox
    (continuous_cubicG0Curve _ _ _).continuousOn
    (continuous_cubicG0Curve _ _ _).continuousOn
    (isOuterApprox_cubicG0Outer hφ₀ hφ₁) hout]
  exact cubicG0Outer_strictly_optimal_simplified hφ₀ hφ₁ hξ hout hne

/-- Strict global optimality of `(cubicG0OuterXi φ, cubicG0OuterEta φ)` in `arcHausdorffDist`
across **all** $(\xi, \eta) \in \mathbb{R}^2$ (without any sign restriction on $\xi$) for every
$0 < \varphi \le \pi / 2$. -/
theorem cubicG0Outer_strictly_optimal_hausdorff {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (hout : IsOuterApprox (cubicG0Curve φ ξ η))
    (hne : (ξ, η) ≠ (cubicG0OuterXi φ, cubicG0OuterEta φ)) :
    arcHausdorffDist φ (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) <
      arcHausdorffDist φ (cubicG0Curve φ ξ η) := by
  rw [arcHausdorffDist_cubicG0Outer hφ₀ hφ₁]
  by_cases hle : maxSimplifiedError (cubicG0Curve φ ξ η) ≤
      maxSimplifiedError (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ))
  · rcases cubicG0Outer_le_imp_eq_or_neg_symm hφ₀ hφ₁ hout hle with
      ⟨rfl, rfl⟩ | ⟨hc_z, hξ_eq, _⟩
    · exact (hne rfl).elim
    · have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
      have hc₁ := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
      have hξ_neg : ξ < 0 := by rw [hξ_eq]; linarith [cubicG0OuterXi_pos φ]
      have hrad_le1 : maxRadialError
          (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) ≤ 1 := by
        rw [maxRadialError_cubicG0Outer hφ₀ hφ₁]
        have hM_le : (1 - Real.cos φ) ^ 3 / (27 * (1 + Real.cos φ)) ≤ 1 := by
          rw [div_le_iff₀ (by linarith)]
          have h1 : (1 - Real.cos φ) ^ 3 ≤ 1 :=
            pow_le_one₀ (sub_nonneg.mpr hc₁.le) (by linarith)
          linarith
        have hsqrt_le : √(1 + (1 - Real.cos φ) ^ 3 / (27 * (1 + Real.cos φ))) ≤ 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by linarith)
        linarith
      have hgt1 : 1 < arcHausdorffDist φ (cubicG0Curve φ ξ η) := by
        refine one_lt_arcHausdorffDist_of_neg_abscissa_at_zero hφ₀.le hφ₁
          (continuous_cubicG0Curve φ ξ η).continuousOn ?_ ?_
        · rw [cubicG0Curve_zero, planarPoint_zero, hc_z, zero_add]; linarith
        · rw [cubicG0Curve_zero, planarPoint_one]
      exact lt_of_le_of_lt hrad_le1 hgt1
  · have hlt_simp : maxSimplifiedError (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) <
        maxSimplifiedError (cubicG0Curve φ ξ η) := not_le.mp hle
    have hlt_rad : maxRadialError (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) <
        maxRadialError (cubicG0Curve φ ξ η) :=
      (maxRadialError_lt_iff_maxSimplifiedError_lt_of_isOuterApprox
        (continuous_cubicG0Curve _ _ _).continuousOn
        (continuous_cubicG0Curve _ _ _).continuousOn
        (isOuterApprox_cubicG0Outer hφ₀ hφ₁) hout).mpr hlt_simp
    exact hlt_rad.trans_le
      (maxRadialError_le_arcHausdorffDist hφ₀.le (continuous_cubicG0Curve φ ξ η).continuousOn)

/-- Curve-level global unique optimality of the outer cubic $G^0$ approximant in
`maxSimplifiedError`, `maxRadialError`, and `arcHausdorffDist` across all abscissa-symmetric
degree-at-most-$3$ $G^0$ outer approximants for $0 < \varphi < \pi / 2$. -/
theorem cubicG0Outer_unique_optimal_curve_lt_pi_div_two {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hdeg : IsPlanarPolyCurveDeg 3 p) (hsym : IsAbscissaSymmetric p)
    (hg0 : IsG0ArcApprox φ p) (hout : IsOuterApprox p)
    (hne : p ≠ cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) :
    maxSimplifiedError (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) <
        maxSimplifiedError p ∧
      maxRadialError (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) <
        maxRadialError p ∧
      arcHausdorffDist φ (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) <
        arcHausdorffDist φ p := by
  obtain ⟨q, rfl, _⟩ :=
    (isPlanarPolyCurveDeg_three_symm_g0_iff_cubicG0Curve φ p).mp ⟨hdeg, hsym, hg0⟩
  have hq_ne : (q.1, q.2) ≠ (cubicG0OuterXi φ, cubicG0OuterEta φ) := fun heq ↦ by
    apply hne; rw [Prod.ext_iff] at heq; rw [heq.1, heq.2]
  have hlt_simp := cubicG0Outer_strictly_optimal_simplified_lt_pi_div_two hφ₀ hφ₁ hout hq_ne
  have hlt_rad := (maxRadialError_lt_iff_maxSimplifiedError_lt_of_isOuterApprox
    (continuous_cubicG0Curve _ _ _).continuousOn
    (continuous_cubicG0Curve _ _ _).continuousOn
    (isOuterApprox_cubicG0Outer hφ₀ hφ₁.le) hout).mpr hlt_simp
  exact ⟨hlt_simp, hlt_rad, cubicG0Outer_strictly_optimal_hausdorff hφ₀ hφ₁.le hout hq_ne⟩

/-- Curve-level global unique optimality of the outer cubic $G^0$ approximant in
`arcHausdorffDist` across all abscissa-symmetric degree-at-most-$3$ $G^0$ outer approximants for
every $0 < \varphi \le \pi / 2$ (including the semicircle $\varphi = \pi / 2$). -/
theorem cubicG0Outer_unique_optimal_curve_hausdorff {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hdeg : IsPlanarPolyCurveDeg 3 p) (hsym : IsAbscissaSymmetric p)
    (hg0 : IsG0ArcApprox φ p) (hout : IsOuterApprox p)
    (hne : p ≠ cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) :
    arcHausdorffDist φ (cubicG0Curve φ (cubicG0OuterXi φ) (cubicG0OuterEta φ)) <
      arcHausdorffDist φ p := by
  obtain ⟨q, rfl, _⟩ :=
    (isPlanarPolyCurveDeg_three_symm_g0_iff_cubicG0Curve φ p).mp ⟨hdeg, hsym, hg0⟩
  have hq_ne : (q.1, q.2) ≠ (cubicG0OuterXi φ, cubicG0OuterEta φ) := fun heq ↦ by
    apply hne; rw [Prod.ext_iff] at heq; rw [heq.1, heq.2]
  exact cubicG0Outer_strictly_optimal_hausdorff hφ₀ hφ₁ hout hq_ne

end CubicG0Outer

end Papers.arxiv_2401_09129
