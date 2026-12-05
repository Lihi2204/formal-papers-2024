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

public import Papers.arxiv_2401_09129.CircularArc
public import Papers.arxiv_2401_09129.PolyBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Cubic $G^0$ Circular Arc Family, Error Polynomial, and Inner Equioscillation System

This module formalizes Section 6.0 and the equioscillating inner construction (Lemmas 1–2 and
Chebyshev equioscillation profile) of Section 6.1 of Ada Šadl Praprotnik,
Aleš Vavpetič, and Emil Žagar, *Optimal one-sided approximants of circular arc*
(`arXiv:2401.09129v1`). Global optimality of the inner approximant (`\label{lem:cubicG0}` and
Theorem 4) and the complete Subsection 6.2 analysis of the optimal outer cubic $G^0$ approximant
are proved in `Papers.arxiv_2401_09129.CubicG0`.

## Main declarations

- Section 6.0 (cubic $G^0$ family and error polynomial): `Papers.arxiv_2401_09129.cubicG0Control`,
  `Papers.arxiv_2401_09129.cubicG0Curve`, `Papers.arxiv_2401_09129.cubicG0Curve_eq_iff`,
  `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_three_symm_g0_iff_cubicG0Curve`,
  `Papers.arxiv_2401_09129.cubicG0CoeffA2`, `Papers.arxiv_2401_09129.cubicG0CoeffA1`,
  `Papers.arxiv_2401_09129.cubicG0CoeffA0`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG0Curve`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG0Curve_zero`,
  `Papers.arxiv_2401_09129.deriv_simplifiedRadialError_cubicG0Curve_one`,
  `Papers.arxiv_2401_09129.deriv_simplifiedRadialError_cubicG0Curve_one_cos`,
  `Papers.arxiv_2401_09129.deriv_simplifiedRadialError_cubicG0Curve_one_eq_evalQuadAt`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG0Curve_half`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG0Curve_sqrt_three_div_three`.
- Subsection 6.1 (Gröbner reduction, Lemmas 1–2, and equioscillation profile):
  `Papers.arxiv_2401_09129.cubicG0G1`, `Papers.arxiv_2401_09129.cubicG0P1`,
  `Papers.arxiv_2401_09129.cubicG0G2`, `Papers.arxiv_2401_09129.cubicG0XiMin`,
  `Papers.arxiv_2401_09129.cubicG0XiMax`, `Papers.arxiv_2401_09129.cubicG0EtaMin`,
  `Papers.arxiv_2401_09129.cubicG0EtaMax`,
  `Papers.arxiv_2401_09129.cubicG0XiMin_gt_one_and_lt_xiMax`,
  `Papers.arxiv_2401_09129.cubicG0_half_eq_zero_and_deriv_eq_zero_iff_g1_g2`,
  `Papers.arxiv_2401_09129.existsUnique_pos_root_cubicG0G1`,
  `Papers.arxiv_2401_09129.cubicG0InnerXi`, `Papers.arxiv_2401_09129.cubicG0InnerXi_spec`,
  `Papers.arxiv_2401_09129.cubicG0InnerXi_eq`, `Papers.arxiv_2401_09129.cubicG0InnerEta`,
  `Papers.arxiv_2401_09129.cubicG0InnerEta_mem_Ioo`,
  `Papers.arxiv_2401_09129.existsUnique_cubicG0_system_gt_cos`,
  `Papers.arxiv_2401_09129.existsUnique_cubicG0_system_mem_box`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG0Inner`,
  `Papers.arxiv_2401_09129.isInnerApprox_cubicG0Inner`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_cubicG0Inner`,
  `Papers.arxiv_2401_09129.maxRadialError_cubicG0Inner`,
  `Papers.arxiv_2401_09129.arcHausdorffDist_cubicG0Inner`.

## Source correspondence

- `\label{sec:G30}` (Section 6, lines 328–426):
  - Control polygon and factored degree-six simplified radial error `\label{eq:cubicpsi_lc_0_der1}`
    (lines 330–346): `Papers.arxiv_2401_09129.cubicG0Control`,
    `Papers.arxiv_2401_09129.cubicG0Curve`,
    `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG0Curve`,
    `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG0Curve_zero`,
    `Papers.arxiv_2401_09129.deriv_simplifiedRadialError_cubicG0Curve_one`.
  - Ellipse identity `\label{eq:G30_ellipse}` (line 524) and $\sqrt{3} / 3$ evaluation (line 586):
    `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG0Curve_half`,
    `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG0Curve_sqrt_three_div_three`.
  - Gröbner basis reduction of `\label{eq:cubic_G0_system}` and Lemma 1 `\label{eq:g1_cubic}`
    (lines 363–396): `Papers.arxiv_2401_09129.cubicG0_half_eq_zero_and_deriv_eq_zero_iff_g1_g2`,
    `Papers.arxiv_2401_09129.cubicG0XiMin_gt_one_and_lt_xiMax`,
    `Papers.arxiv_2401_09129.existsUnique_pos_root_cubicG0G1`.
  - Parameter enclosure `\label{eq:eta_opt_G30}` and Lemma 2 `\label{lem:etaG30}` (lines 397–426):
    `Papers.arxiv_2401_09129.cubicG0InnerXi`, `Papers.arxiv_2401_09129.cubicG0InnerEta`,
    `Papers.arxiv_2401_09129.cubicG0InnerEta_mem_Ioo`,
    `Papers.arxiv_2401_09129.existsUnique_cubicG0_system_gt_cos`,
    `Papers.arxiv_2401_09129.existsUnique_cubicG0_system_mem_box`.

## Formalization Notes

None.
-/

public section

open Set
open scoped ContDiff

namespace Papers.arxiv_2401_09129

/-! ### 1. Cubic $G^0$ Bézier control polygon and factored radial error polynomial -/

section CubicG0Family

/-- The four control points $\mathbf{b}_0 = (\cos\varphi, -\sin\varphi)$,
$\mathbf{b}_1 = (\xi, -\eta)$, $\mathbf{b}_2 = (\xi, \eta)$, and
$\mathbf{b}_3 = (\cos\varphi, \sin\varphi)$ of an abscissa-symmetric cubic $G^0$ circular arc
approximant for half-angle $\varphi$ and parameters $(\xi, \eta)$. -/
noncomputable def cubicG0Control (φ ξ η : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![planarPoint (Real.cos φ) (-Real.sin φ),
    planarPoint ξ (-η),
    planarPoint ξ η,
    planarPoint (Real.cos φ) (Real.sin φ)]

lemma cubicG0Control_def (φ ξ η : ℝ) :
    cubicG0Control φ ξ η =
      ![planarPoint (Real.cos φ) (-Real.sin φ),
        planarPoint ξ (-η),
        planarPoint ξ η,
        planarPoint (Real.cos φ) (Real.sin φ)] := by rfl

@[simp, grind =] lemma cubicG0Control_zero (φ ξ η : ℝ) :
    cubicG0Control φ ξ η 0 = planarPoint (Real.cos φ) (-Real.sin φ) := by rfl

@[simp, grind =] lemma cubicG0Control_one (φ ξ η : ℝ) :
    cubicG0Control φ ξ η 1 = planarPoint ξ (-η) := by rfl

@[simp, grind =] lemma cubicG0Control_two (φ ξ η : ℝ) :
    cubicG0Control φ ξ η 2 = planarPoint ξ η := by rfl

@[simp, grind =] lemma cubicG0Control_three (φ ξ η : ℝ) :
    cubicG0Control φ ξ η 3 = planarPoint (Real.cos φ) (Real.sin φ) := by rfl

/-- The abscissa-symmetric cubic $G^0$ Bézier curve associated with half-angle $\varphi$ and
control-point parameters $(\xi, \eta)$. -/
noncomputable def cubicG0Curve (φ ξ η : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  bezierCurve (cubicG0Control φ ξ η)

lemma cubicG0Curve_def (φ ξ η : ℝ) :
    cubicG0Curve φ ξ η = bezierCurve (cubicG0Control φ ξ η) := by rfl

lemma cubicG0Curve_apply (φ ξ η t : ℝ) :
    cubicG0Curve φ ξ η t = bezierCurve (cubicG0Control φ ξ η) t := by rfl

/-- Left-endpoint value of `cubicG0Curve φ ξ η` at $t = -1$. -/
@[simp, grind =] theorem cubicG0Curve_neg_one (φ ξ η : ℝ) :
    cubicG0Curve φ ξ η (-1) = planarPoint (Real.cos φ) (-Real.sin φ) := by
  rw [cubicG0Curve_def, bezierCurve_neg_one, cubicG0Control_zero]

/-- Right-endpoint value of `cubicG0Curve φ ξ η` at $t = 1$. -/
@[simp, grind =] theorem cubicG0Curve_one (φ ξ η : ℝ) :
    cubicG0Curve φ ξ η 1 = planarPoint (Real.cos φ) (Real.sin φ) := by
  rw [cubicG0Curve_def, bezierCurve_one]; rfl

/-- Smoothness ($C^k$) of `cubicG0Curve φ ξ η`. -/
@[fun_prop] theorem contDiff_cubicG0Curve {k : WithTop ℕ∞} (φ ξ η : ℝ) :
    ContDiff ℝ k (cubicG0Curve φ ξ η) := by
  rw [cubicG0Curve_def]; exact contDiff_bezierCurve _

/-- Differentiability of `cubicG0Curve φ ξ η` on $\mathbb{R}$. -/
@[fun_prop] theorem differentiable_cubicG0Curve (φ ξ η : ℝ) :
    Differentiable ℝ (cubicG0Curve φ ξ η) := by
  rw [cubicG0Curve_def]; exact differentiable_bezierCurve _

/-- Continuity of `cubicG0Curve φ ξ η` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_cubicG0Curve (φ ξ η : ℝ) :
    Continuous (cubicG0Curve φ ξ η) := by
  rw [cubicG0Curve_def]; exact continuous_bezierCurve _

/-- Every `cubicG0Curve φ ξ η` is a planar polynomial curve of degree at most $3$. -/
theorem isPlanarPolyCurveDeg_cubicG0Curve (φ ξ η : ℝ) :
    IsPlanarPolyCurveDeg 3 (cubicG0Curve φ ξ η) := by
  rw [cubicG0Curve_def]; exact isPlanarPolyCurveDeg_bezierCurve _

/-- Every `cubicG0Curve φ ξ η` is symmetric across the abscissa on $[-1, 1]$. -/
theorem isAbscissaSymmetric_cubicG0Curve (φ ξ η : ℝ) :
    IsAbscissaSymmetric (cubicG0Curve φ ξ η) := by
  rw [cubicG0Curve_def, isAbscissaSymmetric_bezierCurve_iff]; intro i
  fin_cases i
  · change cubicG0Control φ ξ η 3 =
        planarPoint (cubicG0Control φ ξ η 0 0) (-(cubicG0Control φ ξ η 0 1))
    rw [cubicG0Control_three, cubicG0Control_zero, planarPoint_zero, planarPoint_one,
      planarPoint_ext_iff]
    exact ⟨rfl, by ring⟩
  · change cubicG0Control φ ξ η 2 =
        planarPoint (cubicG0Control φ ξ η 1 0) (-(cubicG0Control φ ξ η 1 1))
    rw [cubicG0Control_two, cubicG0Control_one, planarPoint_zero, planarPoint_one,
      planarPoint_ext_iff]
    exact ⟨rfl, by ring⟩
  · change cubicG0Control φ ξ η 1 =
        planarPoint (cubicG0Control φ ξ η 2 0) (-(cubicG0Control φ ξ η 2 1))
    rw [cubicG0Control_one, cubicG0Control_two, planarPoint_zero, planarPoint_one,
      planarPoint_ext_iff]
    exact ⟨rfl, by ring⟩
  · change cubicG0Control φ ξ η 0 =
        planarPoint (cubicG0Control φ ξ η 3 0) (-(cubicG0Control φ ξ η 3 1))
    rw [cubicG0Control_zero, cubicG0Control_three, planarPoint_zero, planarPoint_one,
      planarPoint_ext_iff]
    exact ⟨rfl, by ring⟩

/-- Every `cubicG0Curve φ ξ η` is a $G^0$ approximant of the circular arc of half-angle
$\varphi$. -/
theorem isG0ArcApprox_cubicG0Curve (φ ξ η : ℝ) :
    IsG0ArcApprox φ (cubicG0Curve φ ξ η) := by
  rw [cubicG0Curve_def, isG0ArcApprox_bezierCurve_iff]; exact ⟨rfl, rfl⟩

/-- Parameter injectivity of `cubicG0Curve φ`. -/
@[simp, grind =] theorem cubicG0Curve_eq_iff (φ ξ₁ η₁ ξ₂ η₂ : ℝ) :
    cubicG0Curve φ ξ₁ η₁ = cubicG0Curve φ ξ₂ η₂ ↔ ξ₁ = ξ₂ ∧ η₁ = η₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hξ, hη⟩ ↦ by rw [hξ, hη]⟩
  rw [cubicG0Curve_def, cubicG0Curve_def] at h
  have h2 := congrFun (bezierCurve_injective h) 2
  have h20 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h2
  have h21 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h2
  simpa only [cubicG0Control_two, planarPoint_zero, planarPoint_one] using And.intro h20 h21

/-- Unique parameterization of abscissa-symmetric planar polynomial curves of degree at most $3$
satisfying $G^0$ circular arc interpolation by `cubicG0Curve φ q.1 q.2`. -/
theorem isPlanarPolyCurveDeg_three_symm_g0_iff_cubicG0Curve (φ : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (IsPlanarPolyCurveDeg 3 p ∧ IsAbscissaSymmetric p ∧ IsG0ArcApprox φ p) ↔
      ∃! q : ℝ × ℝ, p = cubicG0Curve φ q.1 q.2 := by
  rw [isPlanarPolyCurveDeg_three_symm_g0_iff]; rfl

/-- Evaluation of `cubicG0Curve φ ξ η` at the midpoint $t = 0$:
$\mathbf{p}(0) = \bigl(\frac{\cos\varphi + 3\xi}{4}, 0\bigr)$. -/
theorem cubicG0Curve_zero (φ ξ η : ℝ) :
    cubicG0Curve φ ξ η 0 = planarPoint ((Real.cos φ + 3 * ξ) / 4) 0 := by
  rw [cubicG0Curve_def, bezierCurve_three_apply]
  simp only [cubicG0Control_zero, cubicG0Control_one, cubicG0Control_two, cubicG0Control_three,
    planarPoint_smul, planarPoint_add, planarPoint_ext_iff]
  constructor <;> ring

/-- Leading biquadratic coefficient
$a_2(c, \eta) = \frac{1}{16}\bigl(3\eta - \sqrt{1 - c^2}\bigr)^2$ in the factored cubic $G^0$
simplified radial error. -/
noncomputable def cubicG0CoeffA2 (c η : ℝ) : ℝ :=
  (3 * η - √(1 - c ^ 2)) ^ 2 / 16

lemma cubicG0CoeffA2_def (c η : ℝ) :
    cubicG0CoeffA2 c η = (3 * η - √(1 - c ^ 2)) ^ 2 / 16 := by rfl

/-- Middle biquadratic coefficient
$a_1(c, \xi, \eta) = \frac{1}{16}(16(1 - c^2) - 9(\eta + \sqrt{1 - c^2})^2 + 9(\xi - c)^2)$
in the factored cubic $G^0$ simplified radial error. -/
noncomputable def cubicG0CoeffA1 (c ξ η : ℝ) : ℝ :=
  (16 * (1 - c ^ 2) - 9 * (η + √(1 - c ^ 2)) ^ 2 + 9 * (ξ - c) ^ 2) / 16

lemma cubicG0CoeffA1_def (c ξ η : ℝ) :
    cubicG0CoeffA1 c ξ η =
      (16 * (1 - c ^ 2) - 9 * (η + √(1 - c ^ 2)) ^ 2 + 9 * (ξ - c) ^ 2) / 16 := by rfl

/-- Constant biquadratic coefficient $a_0(c, \xi) = \frac{1}{16}\bigl(16 - (3\xi + c)^2\bigr)$ in
the factored cubic $G^0$ simplified radial error. -/
noncomputable def cubicG0CoeffA0 (c ξ : ℝ) : ℝ :=
  (16 - (3 * ξ + c) ^ 2) / 16

lemma cubicG0CoeffA0_def (c ξ : ℝ) :
    cubicG0CoeffA0 c ξ = (16 - (3 * ξ + c) ^ 2) / 16 := by rfl

/-- The leading coefficient `cubicG0CoeffA2 c η` is always nonnegative. -/
theorem cubicG0CoeffA2_nonneg (c η : ℝ) : 0 ≤ cubicG0CoeffA2 c η := by
  rw [cubicG0CoeffA2_def]; positivity

/-- For $0 \le \varphi \le \pi$, $\sqrt{1 - \cos^2\varphi} = \sin\varphi$. -/
theorem sqrt_one_sub_cos_sq_of_Icc_pi {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) :
    √(1 - Real.cos φ ^ 2) = Real.sin φ := by
  have h1 : 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 := by linear_combination -Real.sin_sq_add_cos_sq φ
  rw [h1, Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc ⟨hφ₀, hφ₁⟩)]

/-- Trigonometric form of `cubicG0CoeffA2 (Real.cos φ) η` for $0 \le \varphi \le \pi$. -/
theorem cubicG0CoeffA2_cos {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (η : ℝ) :
    cubicG0CoeffA2 (Real.cos φ) η = (3 * η - Real.sin φ) ^ 2 / 16 := by
  rw [cubicG0CoeffA2_def, sqrt_one_sub_cos_sq_of_Icc_pi hφ₀ hφ₁]

/-- Trigonometric form of `cubicG0CoeffA1 (Real.cos φ) ξ η` for $0 \le \varphi \le \pi$. -/
theorem cubicG0CoeffA1_cos {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (ξ η : ℝ) :
    cubicG0CoeffA1 (Real.cos φ) ξ η =
      (16 * (1 - Real.cos φ ^ 2) - 9 * (η + Real.sin φ) ^ 2 +
        9 * (ξ - Real.cos φ) ^ 2) / 16 := by
  rw [cubicG0CoeffA1_def, sqrt_one_sub_cos_sq_of_Icc_pi hφ₀ hφ₁]

private lemma simplifiedRadialError_cubicG0Curve_sin_cos (φ ξ η t : ℝ) :
    simplifiedRadialError (cubicG0Curve φ ξ η) t =
      (t ^ 2 - 1) *
        evalQuadAt ((3 * η - Real.sin φ) ^ 2 / 16)
          ((16 * (1 - Real.cos φ ^ 2) - 9 * (η + Real.sin φ) ^ 2 +
            9 * (ξ - Real.cos φ) ^ 2) / 16)
          ((16 - (3 * ξ + Real.cos φ) ^ 2) / 16) (t ^ 2) := by
  rw [simplifiedRadialError_apply, cubicG0Curve_def, bezierCurve_three_apply, norm_sq_eq_coords,
    evalQuadAt_def]
  simp only [cubicG0Control_zero, cubicG0Control_one, cubicG0Control_two, cubicG0Control_three,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPoint_zero, planarPoint_one]
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  linear_combination t ^ 4 * hsc

/-- Factored degree-six representation of the simplified radial error of `cubicG0Curve φ ξ η` for
$0 \le \varphi \le \pi$. -/
theorem simplifiedRadialError_cubicG0Curve {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi)
    (ξ η t : ℝ) :
    simplifiedRadialError (cubicG0Curve φ ξ η) t =
      (t ^ 2 - 1) *
        evalQuadAt (cubicG0CoeffA2 (Real.cos φ) η)
          (cubicG0CoeffA1 (Real.cos φ) ξ η)
          (cubicG0CoeffA0 (Real.cos φ) ξ) (t ^ 2) := by
  rw [simplifiedRadialError_cubicG0Curve_sin_cos, cubicG0CoeffA2_cos hφ₀ hφ₁,
    cubicG0CoeffA1_cos hφ₀ hφ₁, cubicG0CoeffA0_def]

/-- Center evaluation of the simplified radial error at $t = 0$:
$\psi(0, \xi, \eta) = \frac{1}{16}(3\xi + \cos\varphi)^2 - 1$. -/
theorem simplifiedRadialError_cubicG0Curve_zero (φ ξ η : ℝ) :
    simplifiedRadialError (cubicG0Curve φ ξ η) 0 =
      (3 * ξ + Real.cos φ) ^ 2 / 16 - 1 := by
  rw [simplifiedRadialError_cubicG0Curve_sin_cos, evalQuadAt_def]; ring

/-- Evaluation of the simplified radial error at $t = 1 / 2$ in ellipse form:
$\psi(1 / 2, \xi, \eta) =
\frac{4(9\xi + 7\cos\varphi)^2 + (9\eta + 13\sin\varphi)^2 - 1024}{1024}$. -/
theorem simplifiedRadialError_cubicG0Curve_half (φ ξ η : ℝ) :
    simplifiedRadialError (cubicG0Curve φ ξ η) (1 / 2) =
      (4 * (9 * ξ + 7 * Real.cos φ) ^ 2 + (9 * η + 13 * Real.sin φ) ^ 2 - 1024) / 1024 := by
  rw [simplifiedRadialError_cubicG0Curve_sin_cos, evalQuadAt_def]
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  linear_combination -(64 / 1024) * hsc

/-- Evaluation of the simplified radial error at $t = \sqrt{3} / 3$:
$\psi(\sqrt{3} / 3, \xi, \eta) =
\frac{(3\eta + 5\sin\varphi)^2 + 27(\xi + \cos\varphi)^2 - 108}{108}$. -/
theorem simplifiedRadialError_cubicG0Curve_sqrt_three_div_three (φ ξ η : ℝ) :
    simplifiedRadialError (cubicG0Curve φ ξ η) (√3 / 3) =
      ((3 * η + 5 * Real.sin φ) ^ 2 + 27 * (ξ + Real.cos φ) ^ 2 - 108) / 108 := by
  have hsq : (√3 / 3 : ℝ) ^ 2 = 1 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [simplifiedRadialError_cubicG0Curve_sin_cos, hsq, evalQuadAt_def]
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  linear_combination -(3 / 27) * hsc

private lemma hasDerivAt_sq_sub_one_evalQuadAt (a₂ a₁ a₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s ^ 2 - 1) * evalQuadAt a₂ a₁ a₀ (s ^ 2))
      (2 * t * evalQuadAt a₂ a₁ a₀ (t ^ 2) +
        (t ^ 2 - 1) * (4 * a₂ * t ^ 3 + 2 * a₁ * t)) t := by
  have hd_lhs : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const (1 : ℝ)
  have hd_rhs : HasDerivAt (fun s : ℝ ↦ evalQuadAt a₂ a₁ a₀ (s ^ 2))
      (4 * a₂ * t ^ 3 + 2 * a₁ * t) t := by
    have h4 : HasDerivAt (fun s : ℝ ↦ a₂ * s ^ 4) (a₂ * (4 * t ^ 3)) t := by
      simpa using (hasDerivAt_pow 4 t).const_mul a₂
    have h2 : HasDerivAt (fun s : ℝ ↦ a₁ * s ^ 2) (a₁ * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul a₁
    have hsum : HasDerivAt (fun s : ℝ ↦ a₂ * s ^ 4 + a₁ * s ^ 2 + a₀)
        (a₂ * (4 * t ^ 3) + a₁ * (2 * t)) t := (h4.add h2).add_const a₀
    have hfun : (fun s : ℝ ↦ a₂ * s ^ 4 + a₁ * s ^ 2 + a₀) =
        fun s ↦ evalQuadAt a₂ a₁ a₀ (s ^ 2) := by funext s; rw [evalQuadAt_def]; ring
    rw [hfun] at hsum; convert hsum using 1; ring
  exact hd_lhs.mul hd_rhs

/-- First derivative at $t = 1$ of the simplified radial error of `cubicG0Curve φ ξ η`:
$\psi'(1, \xi, \eta) = 3(1 - \xi\cos\varphi - \eta\sin\varphi)$. -/
@[simp, grind =] theorem deriv_simplifiedRadialError_cubicG0Curve_one (φ ξ η : ℝ) :
    deriv (simplifiedRadialError (cubicG0Curve φ ξ η)) 1 =
      3 * (1 - ξ * Real.cos φ - η * Real.sin φ) := by
  have hfun : simplifiedRadialError (cubicG0Curve φ ξ η) =
      fun t : ℝ ↦ (t ^ 2 - 1) *
        evalQuadAt ((3 * η - Real.sin φ) ^ 2 / 16)
          ((16 * (1 - Real.cos φ ^ 2) - 9 * (η + Real.sin φ) ^ 2 +
            9 * (ξ - Real.cos φ) ^ 2) / 16)
          ((16 - (3 * ξ + Real.cos φ) ^ 2) / 16) (t ^ 2) :=
    funext (simplifiedRadialError_cubicG0Curve_sin_cos φ ξ η)
  rw [hfun, (hasDerivAt_sq_sub_one_evalQuadAt _ _ _ 1).deriv, evalQuadAt_def]
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  linear_combination (-1) * hsc

/-- For $0 \le \varphi \le \pi$, $\psi'(1, \xi, \eta) = 3\bigl(1 - \xi c - \eta\sqrt{1 - c^2}\bigr)$
where $c = \cos\varphi$. -/
theorem deriv_simplifiedRadialError_cubicG0Curve_one_cos {φ : ℝ}
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (ξ η : ℝ) :
    deriv (simplifiedRadialError (cubicG0Curve φ ξ η)) 1 =
      3 * (1 - ξ * Real.cos φ - η * √(1 - Real.cos φ ^ 2)) := by
  rw [deriv_simplifiedRadialError_cubicG0Curve_one, sqrt_one_sub_cos_sq_of_Icc_pi hφ₀ hφ₁]

/-- For $0 \le \varphi \le \pi$, the endpoint derivative $\psi'(1, \xi, \eta)$ equals
$2(a_2 + a_1 + a_0)$. -/
theorem deriv_simplifiedRadialError_cubicG0Curve_one_eq_evalQuadAt {φ : ℝ}
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (ξ η : ℝ) :
    deriv (simplifiedRadialError (cubicG0Curve φ ξ η)) 1 =
      2 * evalQuadAt (cubicG0CoeffA2 (Real.cos φ) η)
        (cubicG0CoeffA1 (Real.cos φ) ξ η) (cubicG0CoeffA0 (Real.cos φ) ξ) 1 := by
  have hfun : simplifiedRadialError (cubicG0Curve φ ξ η) =
      fun t : ℝ ↦ (t ^ 2 - 1) *
        evalQuadAt (cubicG0CoeffA2 (Real.cos φ) η)
          (cubicG0CoeffA1 (Real.cos φ) ξ η)
          (cubicG0CoeffA0 (Real.cos φ) ξ) (t ^ 2) :=
    funext (simplifiedRadialError_cubicG0Curve hφ₀ hφ₁ ξ η)
  rw [hfun, (hasDerivAt_sq_sub_one_evalQuadAt _ _ _ 1).deriv, one_pow]; ring

end CubicG0Family

/-! ### 2. Inner cubic $G^0$ Gröbner system, root bounds, and equioscillation profile -/

section CubicG0InnerSystem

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

/-- The cubic Gröbner polynomial
$g_1(c, \xi) = 2187\xi^3 + 3807c\xi^2 + (1953c^2 - 3840)\xi + 245c^3 - 4352c$
governing the abscissa $\xi^\lor$ of the equioscillating inner cubic $G^0$ approximant. -/
def cubicG0G1 (c ξ : ℝ) : ℝ :=
  2187 * ξ ^ 3 + 3807 * c * ξ ^ 2 + (1953 * c ^ 2 - 3840) * ξ + 245 * c ^ 3 - 4352 * c

lemma cubicG0G1_def (c ξ : ℝ) :
    cubicG0G1 c ξ =
      2187 * ξ ^ 3 + 3807 * c * ξ ^ 2 + (1953 * c ^ 2 - 3840) * ξ + 245 * c ^ 3 - 4352 * c := by
  rfl

@[simp, grind =] lemma cubicG0G1_apply (c ξ : ℝ) :
    cubicG0G1 c ξ =
      2187 * ξ ^ 3 + 3807 * c * ξ ^ 2 + (1953 * c ^ 2 - 3840) * ξ + 245 * c ^ 3 - 4352 * c := by
  rfl

/-- The full degree-four Gröbner elimination polynomial $p_1(c, \xi) = (\xi - c) g_1(c, \xi)$. -/
def cubicG0P1 (c ξ : ℝ) : ℝ :=
  (ξ - c) * cubicG0G1 c ξ

lemma cubicG0P1_def (c ξ : ℝ) : cubicG0P1 c ξ = (ξ - c) * cubicG0G1 c ξ := by rfl

@[simp, grind =] lemma cubicG0P1_apply (c ξ : ℝ) :
    cubicG0P1 c ξ = (ξ - c) * cubicG0G1 c ξ := by rfl

/-- The second Gröbner polynomial
$g_2(c, \xi, \eta) = -8(1 - c^2)\eta + \sqrt{1 - c^2}(27\xi^2 + 10c\xi + 3c^2 - 40)$,
linear in $\eta$. -/
noncomputable def cubicG0G2 (c ξ η : ℝ) : ℝ :=
  -8 * (1 - c ^ 2) * η + √(1 - c ^ 2) * (27 * ξ ^ 2 + 10 * c * ξ + 3 * c ^ 2 - 40)

lemma cubicG0G2_def (c ξ η : ℝ) :
    cubicG0G2 c ξ η =
      -8 * (1 - c ^ 2) * η + √(1 - c ^ 2) * (27 * ξ ^ 2 + 10 * c * ξ + 3 * c ^ 2 - 40) := by rfl

@[simp, grind =] lemma cubicG0G2_apply (c ξ η : ℝ) :
    cubicG0G2 c ξ η =
      -8 * (1 - c ^ 2) * η + √(1 - c ^ 2) * (27 * ξ ^ 2 + 10 * c * ξ + 3 * c ^ 2 - 40) := by rfl

/-- Lower endpoint $\xi_{\min}(c) = \frac{-5c + 8\sqrt{2}\sqrt{9 - c^2}}{27}$ of the interval $I$
enclosing the unique positive zero of `cubicG0G1 c`. -/
noncomputable def cubicG0XiMin (c : ℝ) : ℝ :=
  (-5 * c + 8 * √2 * √(9 - c ^ 2)) / 27

lemma cubicG0XiMin_def (c : ℝ) :
    cubicG0XiMin c = (-5 * c + 8 * √2 * √(9 - c ^ 2)) / 27 := by rfl

/-- Upper endpoint $\xi_{\max}(c) = \frac{4 - c}{3}$ of the interval $I$ enclosing the unique
positive zero of `cubicG0G1 c`. -/
noncomputable def cubicG0XiMax (c : ℝ) : ℝ :=
  (4 - c) / 3

lemma cubicG0XiMax_def (c : ℝ) : cubicG0XiMax c = (4 - c) / 3 := by rfl

/-- Lower endpoint $\eta_{\min}(c) = \frac{\sqrt{1 - c^2}}{3}$ of the interval $J$ enclosing
$\eta^\lor$. -/
noncomputable def cubicG0EtaMin (c : ℝ) : ℝ :=
  √(1 - c ^ 2) / 3

lemma cubicG0EtaMin_def (c : ℝ) : cubicG0EtaMin c = √(1 - c ^ 2) / 3 := by rfl

/-- Upper endpoint $\eta_{\max}(c) = \frac{3 - c}{1 + c}\frac{\sqrt{1 - c^2}}{3}$ of the interval
$J$ enclosing $\eta^\lor$. -/
noncomputable def cubicG0EtaMax (c : ℝ) : ℝ :=
  ((3 - c) / (1 + c)) * (√(1 - c ^ 2) / 3)

lemma cubicG0EtaMax_def (c : ℝ) :
    cubicG0EtaMax c = ((3 - c) / (1 + c)) * (√(1 - c ^ 2) / 3) := by rfl

/-- For every $c \in [0, 1)$, the interval endpoints satisfy
$c < 1 < \xi_{\min}(c) < \xi_{\max}(c)$. -/
theorem cubicG0XiMin_gt_one_and_lt_xiMax {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    c < 1 ∧ 1 < cubicG0XiMin c ∧ cubicG0XiMin c < cubicG0XiMax c := by
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq9 : √(9 - c ^ 2) ^ 2 = 9 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hprod_sq : (√2 * √(9 - c ^ 2)) ^ 2 = 18 - 2 * c ^ 2 := by
    rw [mul_pow, hsq2, hsq9]; ring
  have hprod_nn : 0 ≤ √2 * √(9 - c ^ 2) := by positivity
  have hgt_low : 27 + 5 * c < 8 * (√2 * √(9 - c ^ 2)) := by
    have hsq_lt : (27 + 5 * c) ^ 2 < (8 * (√2 * √(9 - c ^ 2))) ^ 2 := by
      rw [mul_pow, hprod_sq]; nlinarith
    nlinarith
  have hlt_high : 8 * (√2 * √(9 - c ^ 2)) < 36 - 4 * c := by
    have hsq_lt : (8 * (√2 * √(9 - c ^ 2))) ^ 2 < (36 - 4 * c) ^ 2 := by
      rw [mul_pow, hprod_sq]
      have hid : (36 - 4 * c) ^ 2 - 64 * (18 - 2 * c ^ 2) = 144 * (1 - c) ^ 2 := by ring
      have hpos : 0 < 144 * (1 - c) ^ 2 := by positivity
      linarith
    nlinarith
  rw [cubicG0XiMin_def, cubicG0XiMax_def]
  exact ⟨hc₁, by linarith, by linarith⟩

private lemma cubicG0_half_eq_zero_and_deriv_eq_zero_iff_quad {φ : ℝ}
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (ξ η : ℝ) :
    (simplifiedRadialError (cubicG0Curve φ ξ η) (1 / 2) = 0 ∧
        deriv (simplifiedRadialError (cubicG0Curve φ ξ η)) (1 / 2) = 0) ↔
      cubicG0CoeffA1 (Real.cos φ) ξ η = -(1 / 2) * cubicG0CoeffA2 (Real.cos φ) η ∧
        cubicG0CoeffA0 (Real.cos φ) ξ = (1 / 16) * cubicG0CoeffA2 (Real.cos φ) η := by
  let a₂ := cubicG0CoeffA2 (Real.cos φ) η
  let a₁ := cubicG0CoeffA1 (Real.cos φ) ξ η
  let a₀ := cubicG0CoeffA0 (Real.cos φ) ξ
  have hfun : simplifiedRadialError (cubicG0Curve φ ξ η) =
      fun t : ℝ ↦ (t ^ 2 - 1) * evalQuadAt a₂ a₁ a₀ (t ^ 2) :=
    funext (simplifiedRadialError_cubicG0Curve hφ₀ hφ₁ ξ η)
  have hval : simplifiedRadialError (cubicG0Curve φ ξ η) (1 / 2) =
      -(3 / 4) * (a₂ / 16 + a₁ / 4 + a₀) := by
    rw [simplifiedRadialError_cubicG0Curve hφ₀ hφ₁, evalQuadAt_def]; ring
  have hder : deriv (simplifiedRadialError (cubicG0Curve φ ξ η)) (1 / 2) =
      (a₂ / 16 + a₁ / 4 + a₀) - (3 / 4) * (a₂ / 2 + a₁) := by
    rw [hfun, (hasDerivAt_sq_sub_one_evalQuadAt a₂ a₁ a₀ (1 / 2)).deriv, evalQuadAt_def]; ring
  rw [hval, hder]
  constructor
  · rintro ⟨hv, hd⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨ha₁, ha₀⟩; exact ⟨by linarith, by linarith⟩

/-- Gröbner basis equivalence for the inner cubic $G^0$ equioscillation system: for
$0 < \varphi \le \pi / 2$ and $\xi \neq \cos\varphi$, $\psi(1 / 2, \xi, \eta) = 0$ and
$\psi'(1 / 2, \xi, \eta) = 0$ hold if and only if $g_1(\cos\varphi, \xi) = 0$ and
$g_2(\cos\varphi, \xi, \eta) = 0$. -/
theorem cubicG0_half_eq_zero_and_deriv_eq_zero_iff_g1_g2 {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : ξ ≠ Real.cos φ) :
    (simplifiedRadialError (cubicG0Curve φ ξ η) (1 / 2) = 0 ∧
        deriv (simplifiedRadialError (cubicG0Curve φ ξ η)) (1 / 2) = 0) ↔
      cubicG0G1 (Real.cos φ) ξ = 0 ∧ cubicG0G2 (Real.cos φ) ξ η = 0 := by
  let c := Real.cos φ
  let s := √(1 - c ^ 2)
  have hc2_pos : 0 < 1 - c ^ 2 := one_sub_cos_sq_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc2_pos
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hc2_pos.le
  rw [cubicG0_half_eq_zero_and_deriv_eq_zero_iff_quad hφ₀.le (by linarith [Real.pi_pos])]
  have hg2_id : 16 * s * (cubicG0CoeffA2 c η + cubicG0CoeffA1 c ξ η - 8 * cubicG0CoeffA0 c ξ) =
      3 * cubicG0G2 c ξ η := by
    rw [cubicG0CoeffA2_def, cubicG0CoeffA1_def, cubicG0CoeffA0_def, cubicG0G2_def]
    change 16 * s * ((3 * η - s) ^ 2 / 16 +
        (16 * (1 - c ^ 2) - 9 * (η + s) ^ 2 + 9 * (ξ - c) ^ 2) / 16 -
        8 * ((16 - (3 * ξ + c) ^ 2) / 16)) =
      3 * (-8 * (1 - c ^ 2) * η + s * (27 * ξ ^ 2 + 10 * c * ξ + 3 * c ^ 2 - 40))
    linear_combination -8 * s * hs_sq - 24 * η * hs_sq
  have hp1_of_g2 : cubicG0G2 c ξ η = 0 →
      1024 * (1 - c ^ 2) * (cubicG0CoeffA2 c η - 16 * cubicG0CoeffA0 c ξ) = 3 * cubicG0P1 c ξ := by
    intro hg2
    have hg2' := hg2
    rw [cubicG0G2_def] at hg2'
    change -8 * (1 - c ^ 2) * η + s * (27 * ξ ^ 2 + 10 * c * ξ + 3 * c ^ 2 - 40) = 0 at hg2'
    have hmul : s * (8 * s * η - (27 * ξ ^ 2 + 10 * c * ξ + 3 * c ^ 2 - 40)) = 0 := by
      linear_combination 8 * η * hs_sq - hg2'
    have heta_mul : 8 * s * η = 27 * ξ ^ 2 + 10 * c * ξ + 3 * c ^ 2 - 40 := by
      linarith [(mul_eq_zero.mp hmul).resolve_left hs_pos.ne']
    have hsq_eta : (8 * s * η) ^ 2 = (27 * ξ ^ 2 + 10 * c * ξ + 3 * c ^ 2 - 40) ^ 2 := by
      rw [heta_mul]
    rw [cubicG0CoeffA2_def, cubicG0CoeffA0_def, cubicG0P1_def, cubicG0G1_def]
    change 1024 * (1 - c ^ 2) * ((3 * η - s) ^ 2 / 16 - 16 * ((16 - (3 * ξ + c) ^ 2) / 16)) =
      3 * ((ξ - c) * (2187 * ξ ^ 3 + 3807 * c * ξ ^ 2 +
        (1953 * c ^ 2 - 3840) * ξ + 245 * c ^ 3 - 4352 * c))
    linear_combination (64 * (1 - c ^ 2) - 576 * η ^ 2) * hs_sq +
      9 * hsq_eta - 48 * (1 - c ^ 2) * heta_mul
  constructor
  · rintro ⟨ha₁, ha₀⟩
    have hcomb : cubicG0CoeffA2 c η + cubicG0CoeffA1 c ξ η - 8 * cubicG0CoeffA0 c ξ = 0 := by
      dsimp [c]; linarith
    have hg2 : cubicG0G2 c ξ η = 0 := by rw [hcomb, mul_zero] at hg2_id; linarith
    have hp1_id := hp1_of_g2 hg2
    have ha2_16 : cubicG0CoeffA2 c η - 16 * cubicG0CoeffA0 c ξ = 0 := by dsimp [c]; linarith
    have hp1_zero : cubicG0P1 c ξ = 0 := by rw [ha2_16, mul_zero] at hp1_id; linarith
    rw [cubicG0P1_def] at hp1_zero
    exact ⟨(mul_eq_zero.mp hp1_zero).resolve_left (sub_ne_zero.mpr hξ), hg2⟩
  · rintro ⟨hg1, hg2⟩
    have hp1_id := hp1_of_g2 hg2
    have hp1_zero : cubicG0P1 c ξ = 0 := by rw [cubicG0P1_def]; dsimp [c]; rw [hg1, mul_zero]
    rw [hp1_zero, mul_zero] at hp1_id
    have ha₀_rel : cubicG0CoeffA2 c η - 16 * cubicG0CoeffA0 c ξ = 0 :=
      (mul_eq_zero.mp hp1_id).resolve_left (by positivity)
    have hg2_c : cubicG0G2 c ξ η = 0 := hg2
    rw [hg2_c, mul_zero] at hg2_id
    have hcomb_rel : cubicG0CoeffA2 c η + cubicG0CoeffA1 c ξ η - 8 * cubicG0CoeffA0 c ξ = 0 :=
      (mul_eq_zero.mp hg2_id).resolve_left (by positivity)
    exact ⟨by linarith, by linarith⟩

private lemma cubicG0G1_at_xiMin {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    cubicG0G1 c (cubicG0XiMin c) =
      -(2048 * (1 - c ^ 2) ^ 2) / (4 * c + √2 * √(9 - c ^ 2)) := by
  let t := √2 * √(9 - c ^ 2)
  have ht_pos : 0 < t := by
    dsimp [t]; exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by nlinarith))
  have hden_pos : 0 < 4 * c + t := by linarith
  have ht_sq : t ^ 2 = 18 - 2 * c ^ 2 := by
    dsimp [t]
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by nlinarith)]; ring
  refine (eq_div_iff hden_pos.ne').mpr ?_
  have hxm : cubicG0XiMin c = (-5 * c + 8 * t) / 27 := by
    rw [cubicG0XiMin_def]; dsimp [t]; ring
  rw [hxm, cubicG0G1_def]
  linear_combination (512 / 9) * (t ^ 2 + 8 * c * t + 18 * c ^ 2 - 2) * ht_sq

private lemma cubicG0G1_at_xiMax (c : ℝ) :
    cubicG0G1 c (cubicG0XiMax c) = 64 * (1 - c) ^ 3 := by
  rw [cubicG0XiMax_def, cubicG0G1_def]; ring

private lemma cubicG0G1_neg_on_Ioo_zero_one {c x : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1)
    (hx₀ : 0 < x) (hx₁ : x ≤ 1) :
    cubicG0G1 c x < 0 := by
  rw [cubicG0G1_def]
  have hx2_le : x ^ 2 ≤ x := by nlinarith
  have hx3_le : x ^ 3 ≤ x := by nlinarith
  have hcx2 : c * x ^ 2 ≤ c * x := mul_le_mul_of_nonneg_left hx2_le hc₀
  have hlin : 2187 * x ^ 3 + 3807 * c * x ^ 2 + (1953 * c ^ 2 - 3840) * x +
      245 * c ^ 3 - 4352 * c ≤
      (1953 * c ^ 2 + 3807 * c - 1653) * x + c * (245 * c ^ 2 - 4352) := by linarith
  by_cases hsign : 1953 * c ^ 2 + 3807 * c - 1653 ≤ 0
  · have h1 : (1953 * c ^ 2 + 3807 * c - 1653) * x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hsign hx₀.le
    rcases eq_or_lt_of_le hc₀ with rfl | hc_pos
    · norm_num at hlin ⊢; nlinarith
    · have h2 : c * (245 * c ^ 2 - 4352) < 0 := mul_neg_of_pos_of_neg hc_pos (by nlinarith)
      linarith
  · have hpos : 0 < 1953 * c ^ 2 + 3807 * c - 1653 := not_le.mp hsign
    have hle1 : (1953 * c ^ 2 + 3807 * c - 1653) * x ≤ 1953 * c ^ 2 + 3807 * c - 1653 :=
      mul_le_of_le_one_right hpos.le hx₁
    have hval1 : 1953 * c ^ 2 + 3807 * c - 1653 + c * (245 * c ^ 2 - 4352) =
        -(1 - c) * (245 * c ^ 2 + 2198 * c + 1653) := by ring
    have hneg1 : -(1 - c) * (245 * c ^ 2 + 2198 * c + 1653) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith

private lemma strictMonoOn_cubicG0G1_Ici_one {c : ℝ} (hc₀ : 0 ≤ c) :
    StrictMonoOn (cubicG0G1 c) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ x := hx
  have hy1 : 1 ≤ y := hy
  have hdiff : cubicG0G1 c y - cubicG0G1 c x =
      (y - x) * (2187 * (y ^ 2 + y * x + x ^ 2) + 3807 * c * (y + x) +
        1953 * c ^ 2 - 3840) := by
    rw [cubicG0G1_def, cubicG0G1_def]; ring
  have hquad_pos : 0 < 2187 * (y ^ 2 + y * x + x ^ 2) + 3807 * c * (y + x) +
      1953 * c ^ 2 - 3840 := by nlinarith
  have hpos := mul_pos (sub_pos.mpr hxy) hquad_pos
  linarith

/-- For every $c \in [0, 1)$, the cubic polynomial `cubicG0G1 c` has a unique positive zero, and
every positive zero of `cubicG0G1 c` lies in the open interval
$(\xi_{\min}(c), \xi_{\max}(c))$. -/
theorem existsUnique_pos_root_cubicG0G1 {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    (∃! ξ : ℝ, 0 < ξ ∧ cubicG0G1 c ξ = 0) ∧
      ∀ ξ : ℝ, 0 < ξ → cubicG0G1 c ξ = 0 →
        ξ ∈ Set.Ioo (cubicG0XiMin c) (cubicG0XiMax c) := by
  obtain ⟨_, hmin_gt1, hmin_lt_max⟩ := cubicG0XiMin_gt_one_and_lt_xiMax hc₀ hc₁
  have hcont : Continuous (cubicG0G1 c) := by rw [funext (cubicG0G1_def c)]; fun_prop
  have hmono_Icc : StrictMonoOn (cubicG0G1 c) (Set.Icc (cubicG0XiMin c) (cubicG0XiMax c)) :=
    (strictMonoOn_cubicG0G1_Ici_one hc₀).mono fun z hz ↦ le_trans hmin_gt1.le hz.1
  have hg_min : cubicG0G1 c (cubicG0XiMin c) < 0 := by
    rw [cubicG0G1_at_xiMin hc₀ hc₁]
    have hc2_pos : 0 < 1 - c ^ 2 := by nlinarith
    have hden_pos : 0 < 4 * c + √2 * √(9 - c ^ 2) :=
      add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by nlinarith)))
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hden_pos
  have hg_max : 0 < cubicG0G1 c (cubicG0XiMax c) := by
    rw [cubicG0G1_at_xiMax]; have h1c : 0 < 1 - c := sub_pos.mpr hc₁; positivity
  obtain ⟨ξ₀, ⟨hξ₀_Ioo, hg_ξ₀⟩, huniq_Ioo⟩ :=
    existsUnique_root_Ioo_of_strictMonoOn hmin_lt_max hcont.continuousOn hmono_Icc hg_min hg_max
  have hmem_of_pos : ∀ ξ : ℝ, 0 < ξ → cubicG0G1 c ξ = 0 →
      ξ ∈ Set.Ioo (cubicG0XiMin c) (cubicG0XiMax c) := by
    intro ξ hξ_pos hg_ξ
    have hξ_gt1 : 1 < ξ := by
      by_contra hle1
      exact (cubicG0G1_neg_on_Ioo_zero_one hc₀ hc₁ hξ_pos (not_lt.mp hle1)).ne hg_ξ
    exact root_mem_Ioo_of_strictMonoOn_Ici
      ((strictMonoOn_cubicG0G1_Ici_one hc₀).mono fun z hz ↦ le_trans hmin_gt1.le hz)
      hg_min hmin_lt_max.le hg_max
      (by
        by_contra hlt_min
        have hlt' : ξ < cubicG0XiMin c := not_le.mp hlt_min
        have hlt_val := strictMonoOn_cubicG0G1_Ici_one hc₀ hξ_gt1.le hmin_gt1.le hlt'
        linarith)
      hg_ξ
  refine ⟨⟨ξ₀, ⟨lt_trans zero_lt_one (lt_trans hmin_gt1 hξ₀_Ioo.1), hg_ξ₀⟩, ?_⟩, hmem_of_pos⟩
  rintro ξ ⟨hξ_pos, hg_ξ⟩
  exact huniq_Ioo ξ ⟨hmem_of_pos ξ hξ_pos hg_ξ, hg_ξ⟩

/-- The optimal inner cubic $G^0$ abscissa parameter $\xi^\lor(\varphi)$ for
$0 < \varphi \le \pi / 2$, defined as the unique positive root of `cubicG0G1 (Real.cos φ)`. -/
noncomputable def cubicG0InnerXi (φ : ℝ) : ℝ :=
  if h : 0 < φ ∧ φ ≤ Real.pi / 2 then
    (existsUnique_pos_root_cubicG0G1 (cos_nonneg_of_Ioc_pi_div_two h.1 h.2)
      (cos_lt_one_of_Ioc_pi_div_two h.1 h.2)).1.choose
  else 0

/-- Specification of `Papers.arxiv_2401_09129.cubicG0InnerXi` for $0 < \varphi \le \pi / 2$: it
lies in $(\xi_{\min}(\cos\varphi), \xi_{\max}(\cos\varphi))$ and satisfies $g_1(\cos\varphi,
\xi^\lor) = 0$. -/
theorem cubicG0InnerXi_spec {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    cubicG0InnerXi φ ∈ Set.Ioo (cubicG0XiMin (Real.cos φ)) (cubicG0XiMax (Real.cos φ)) ∧
      cubicG0G1 (Real.cos φ) (cubicG0InnerXi φ) = 0 := by
  have h : 0 < φ ∧ φ ≤ Real.pi / 2 := ⟨hφ₀, hφ₁⟩
  have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc₁ := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have hsub : cubicG0InnerXi φ = (existsUnique_pos_root_cubicG0G1 hc₀ hc₁).1.choose := by
    unfold cubicG0InnerXi; exact dite_eq_iff.mpr (Or.inl ⟨h, rfl⟩)
  rw [hsub]
  obtain ⟨hpos, hg1⟩ := (existsUnique_pos_root_cubicG0G1 hc₀ hc₁).1.choose_spec.1
  exact ⟨(existsUnique_pos_root_cubicG0G1 hc₀ hc₁).2 _ hpos hg1, hg1⟩

/-- Uniqueness characterization of `Papers.arxiv_2401_09129.cubicG0InnerXi` among positive roots
of `cubicG0G1 (Real.cos φ)`. -/
theorem cubicG0InnerXi_eq {φ ξ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (hξ : 0 < ξ) (hg1 : cubicG0G1 (Real.cos φ) ξ = 0) :
    ξ = cubicG0InnerXi φ := by
  have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc₁ := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  obtain ⟨hmem, hg1_opt⟩ := cubicG0InnerXi_spec hφ₀ hφ₁
  obtain ⟨_, hmin_gt1, _⟩ := cubicG0XiMin_gt_one_and_lt_xiMax hc₀ hc₁
  exact (existsUnique_pos_root_cubicG0G1 hc₀ hc₁).1.unique ⟨hξ, hg1⟩
    ⟨lt_trans zero_lt_one (lt_trans hmin_gt1 hmem.1), hg1_opt⟩

/-- The optimal inner cubic $G^0$ ordinate parameter
$\eta^\lor(\varphi) = \frac{27(\xi^\lor)^2 + 10 c \xi^\lor + 3 c^2 - 40}{8\sqrt{1 - c^2}}$
where $c = \cos\varphi$. -/
noncomputable def cubicG0InnerEta (φ : ℝ) : ℝ :=
  (27 * cubicG0InnerXi φ ^ 2 + 10 * Real.cos φ * cubicG0InnerXi φ +
    3 * Real.cos φ ^ 2 - 40) / (8 * √(1 - Real.cos φ ^ 2))

lemma cubicG0InnerEta_def (φ : ℝ) :
    cubicG0InnerEta φ =
      (27 * cubicG0InnerXi φ ^ 2 + 10 * Real.cos φ * cubicG0InnerXi φ +
        3 * Real.cos φ ^ 2 - 40) / (8 * √(1 - Real.cos φ ^ 2)) := by rfl

/-- For $0 < \varphi \le \pi / 2$, `cubicG0InnerEta φ` satisfies
$g_2(\cos\varphi, \xi^\lor(\varphi), \eta^\lor(\varphi)) = 0$. -/
theorem cubicG0G2_inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    cubicG0G2 (Real.cos φ) (cubicG0InnerXi φ) (cubicG0InnerEta φ) = 0 := by
  have hc2_pos := one_sub_cos_sq_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs_pos : 0 < √(1 - Real.cos φ ^ 2) := Real.sqrt_pos.mpr hc2_pos
  have hs_sq : √(1 - Real.cos φ ^ 2) ^ 2 = 1 - Real.cos φ ^ 2 := Real.sq_sqrt hc2_pos.le
  rw [cubicG0G2_def, cubicG0InnerEta_def]
  field_simp [hs_pos.ne']
  linear_combination hs_sq *
    (27 * cubicG0InnerXi φ ^ 2 + 10 * Real.cos φ * cubicG0InnerXi φ + 3 * Real.cos φ ^ 2 - 40)

/-- For $0 < \varphi \le \pi / 2$, the ordinate parameter `cubicG0InnerEta φ` lies strictly inside
the interval $(\eta_{\min}(\cos\varphi), \eta_{\max}(\cos\varphi))$. -/
theorem cubicG0InnerEta_mem_Ioo {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    cubicG0InnerEta φ ∈ Set.Ioo (cubicG0EtaMin (Real.cos φ)) (cubicG0EtaMax (Real.cos φ)) := by
  let c := Real.cos φ
  let s := √(1 - c ^ 2)
  have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc₁ := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc2_pos := one_sub_cos_sq_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc2_pos
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hc2_pos.le
  obtain ⟨⟨hxi_gt, hxi_lt⟩, _⟩ := cubicG0InnerXi_spec hφ₀ hφ₁
  obtain ⟨_, hmin_gt1, _⟩ := cubicG0XiMin_gt_one_and_lt_xiMax hc₀ hc₁
  have hxi_pos : 0 < cubicG0InnerXi φ := lt_trans zero_lt_one (lt_trans hmin_gt1 hxi_gt)
  have hmin_pos : 0 < cubicG0XiMin c := lt_trans zero_lt_one hmin_gt1
  have hnum_min : 27 * cubicG0XiMin c ^ 2 + 10 * c * cubicG0XiMin c + 3 * c ^ 2 - 40 =
      (8 / 3) * (1 - c ^ 2) := by
    let t := √2 * √(9 - c ^ 2)
    have ht_sq : t ^ 2 = 18 - 2 * c ^ 2 := by
      dsimp [t]; rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by nlinarith)]; ring
    have hxm : cubicG0XiMin c = (-5 * c + 8 * t) / 27 := by
      rw [cubicG0XiMin_def]; dsimp [t]; ring
    rw [hxm]; linear_combination (64 / 27) * ht_sq
  have hnum_max : 27 * cubicG0XiMax c ^ 2 + 10 * c * cubicG0XiMax c + 3 * c ^ 2 - 40 =
      (8 / 3) * (1 - c) * (3 - c) := by
    rw [cubicG0XiMax_def]; ring
  have hnum_gt : (8 / 3) * (1 - c ^ 2) <
      27 * cubicG0InnerXi φ ^ 2 + 10 * c * cubicG0InnerXi φ + 3 * c ^ 2 - 40 := by
    rw [← hnum_min]
    have hdiff : (27 * cubicG0InnerXi φ ^ 2 + 10 * c * cubicG0InnerXi φ + 3 * c ^ 2 - 40) -
        (27 * cubicG0XiMin c ^ 2 + 10 * c * cubicG0XiMin c + 3 * c ^ 2 - 40) =
        (cubicG0InnerXi φ - cubicG0XiMin c) *
          (27 * (cubicG0InnerXi φ + cubicG0XiMin c) + 10 * c) := by ring
    have hpos : 0 < (cubicG0InnerXi φ - cubicG0XiMin c) *
        (27 * (cubicG0InnerXi φ + cubicG0XiMin c) + 10 * c) :=
      mul_pos (sub_pos.mpr hxi_gt) (by positivity)
    linarith
  have hnum_lt : 27 * cubicG0InnerXi φ ^ 2 + 10 * c * cubicG0InnerXi φ + 3 * c ^ 2 - 40 <
      (8 / 3) * (1 - c) * (3 - c) := by
    rw [← hnum_max]
    have hdiff : (27 * cubicG0XiMax c ^ 2 + 10 * c * cubicG0XiMax c + 3 * c ^ 2 - 40) -
        (27 * cubicG0InnerXi φ ^ 2 + 10 * c * cubicG0InnerXi φ + 3 * c ^ 2 - 40) =
        (cubicG0XiMax c - cubicG0InnerXi φ) *
          (27 * (cubicG0XiMax c + cubicG0InnerXi φ) + 10 * c) := by ring
    have hmax_pos : 0 < cubicG0XiMax c := lt_trans hxi_pos hxi_lt
    have hpos : 0 < (cubicG0XiMax c - cubicG0InnerXi φ) *
        (27 * (cubicG0XiMax c + cubicG0InnerXi φ) + 10 * c) :=
      mul_pos (sub_pos.mpr hxi_lt) (by positivity)
    linarith
  have heta_min_eq : ((8 / 3) * (1 - c ^ 2)) / (8 * s) = cubicG0EtaMin c := by
    rw [cubicG0EtaMin_def]; change ((8 / 3) * (1 - c ^ 2)) / (8 * s) = s / 3
    field_simp [hs_pos.ne']; linear_combination -hs_sq
  have heta_max_eq : ((8 / 3) * (1 - c) * (3 - c)) / (8 * s) = cubicG0EtaMax c := by
    have h1c_pos : 0 < 1 + c := by linarith
    rw [cubicG0EtaMax_def]
    change ((8 / 3) * (1 - c) * (3 - c)) / (8 * s) = ((3 - c) / (1 + c)) * (s / 3)
    field_simp [hs_pos.ne', h1c_pos.ne']
    linear_combination -(3 - c) * hs_sq
  rw [Set.mem_Ioo, cubicG0InnerEta_def, ← heta_min_eq, ← heta_max_eq]
  exact ⟨div_lt_div_of_pos_right hnum_gt (by positivity),
    div_lt_div_of_pos_right hnum_lt (by positivity)⟩

/-- For $0 < \varphi \le \pi / 2$, `(cubicG0InnerXi φ, cubicG0InnerEta φ)` is the unique pair
$(\xi, \eta)$ with $\xi > \cos\varphi$ satisfying the equioscillation system
$\psi(1 / 2, \xi, \eta) = 0$ and $\psi'(1 / 2, \xi, \eta) = 0$. -/
theorem existsUnique_cubicG0_system_gt_cos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    ∃! q : ℝ × ℝ, Real.cos φ < q.1 ∧
      simplifiedRadialError (cubicG0Curve φ q.1 q.2) (1 / 2) = 0 ∧
      deriv (simplifiedRadialError (cubicG0Curve φ q.1 q.2)) (1 / 2) = 0 := by
  have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc₁ := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc2_pos := one_sub_cos_sq_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  obtain ⟨hxi_mem, hg1_opt⟩ := cubicG0InnerXi_spec hφ₀ hφ₁
  obtain ⟨_, hmin_gt1, _⟩ := cubicG0XiMin_gt_one_and_lt_xiMax hc₀ hc₁
  have hxi_gt_cos : Real.cos φ < cubicG0InnerXi φ := lt_trans hc₁ (lt_trans hmin_gt1 hxi_mem.1)
  have hsys_opt : simplifiedRadialError (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ))
        (1 / 2) = 0 ∧
      deriv (simplifiedRadialError (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)))
        (1 / 2) = 0 :=
    (cubicG0_half_eq_zero_and_deriv_eq_zero_iff_g1_g2 hφ₀ hφ₁ hxi_gt_cos.ne').mpr
      ⟨hg1_opt, cubicG0G2_inner hφ₀ hφ₁⟩
  refine ⟨(cubicG0InnerXi φ, cubicG0InnerEta φ), ⟨hxi_gt_cos, hsys_opt⟩, ?_⟩
  rintro ⟨ξ, η⟩ ⟨hξ_gt, hsys⟩
  obtain ⟨hg1, hg2⟩ :=
    (cubicG0_half_eq_zero_and_deriv_eq_zero_iff_g1_g2 hφ₀ hφ₁ hξ_gt.ne').mp hsys
  have hξ_pos : 0 < ξ := lt_of_le_of_lt hc₀ hξ_gt
  have hξ_eq : ξ = cubicG0InnerXi φ := cubicG0InnerXi_eq hφ₀ hφ₁ hξ_pos hg1
  rw [hξ_eq] at hg2
  have hg2_diff : cubicG0G2 (Real.cos φ) (cubicG0InnerXi φ) η -
      cubicG0G2 (Real.cos φ) (cubicG0InnerXi φ) (cubicG0InnerEta φ) = 0 := by
    rw [hg2, cubicG0G2_inner hφ₀ hφ₁, sub_self]
  rw [cubicG0G2_def, cubicG0G2_def] at hg2_diff
  have hmul : -8 * (1 - Real.cos φ ^ 2) * (η - cubicG0InnerEta φ) = 0 := by linarith
  have hη_eq : η = cubicG0InnerEta φ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by nlinarith))
  exact Prod.ext hξ_eq hη_eq

/-- For $0 < \varphi \le \pi / 2$, `(cubicG0InnerXi φ, cubicG0InnerEta φ)` is the unique solution
of $\psi(1 / 2, \xi, \eta) = 0$ and $\psi'(1 / 2, \xi, \eta) = 0$ inside the parameter box
$I \times J$. -/
theorem existsUnique_cubicG0_system_mem_box {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    ∃! q : ℝ × ℝ,
      q ∈ Set.Ioo (cubicG0XiMin (Real.cos φ)) (cubicG0XiMax (Real.cos φ)) ×ˢ
          Set.Ioo (cubicG0EtaMin (Real.cos φ)) (cubicG0EtaMax (Real.cos φ)) ∧
        simplifiedRadialError (cubicG0Curve φ q.1 q.2) (1 / 2) = 0 ∧
        deriv (simplifiedRadialError (cubicG0Curve φ q.1 q.2)) (1 / 2) = 0 := by
  have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc₁ := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  obtain ⟨_, hmin_gt1, _⟩ := cubicG0XiMin_gt_one_and_lt_xiMax hc₀ hc₁
  obtain ⟨q₀, ⟨_, hsys₀⟩, huniq⟩ := existsUnique_cubicG0_system_gt_cos hφ₀ hφ₁
  have hq₀_eq : q₀ = (cubicG0InnerXi φ, cubicG0InnerEta φ) := by
    refine (huniq (cubicG0InnerXi φ, cubicG0InnerEta φ) ?_).symm
    have ⟨hxi_mem, hg1_opt⟩ := cubicG0InnerXi_spec hφ₀ hφ₁
    have hgt : Real.cos φ < cubicG0InnerXi φ := lt_trans hc₁ (lt_trans hmin_gt1 hxi_mem.1)
    exact ⟨hgt, (cubicG0_half_eq_zero_and_deriv_eq_zero_iff_g1_g2 hφ₀ hφ₁ hgt.ne').mpr
      ⟨hg1_opt, cubicG0G2_inner hφ₀ hφ₁⟩⟩
  rw [hq₀_eq] at hsys₀ huniq
  refine ⟨(cubicG0InnerXi φ, cubicG0InnerEta φ),
    ⟨⟨(cubicG0InnerXi_spec hφ₀ hφ₁).1, cubicG0InnerEta_mem_Ioo hφ₀ hφ₁⟩, hsys₀⟩, ?_⟩
  rintro ⟨ξ, η⟩ ⟨⟨hξ_mem, _⟩, hsys⟩
  exact huniq (ξ, η) ⟨lt_trans hc₁ (lt_trans hmin_gt1 hξ_mem.1), hsys⟩

/-- Exact Chebyshev equioscillation factorization of the simplified radial error of the optimal
inner cubic $G^0$ approximant:
$\psi(t, \xi^\lor, \eta^\lor) = -a_2(\cos\varphi, \eta^\lor)\,(1 - t^2)(t^2 - 1 / 4)^2$. -/
theorem simplifiedRadialError_cubicG0Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (t : ℝ) :
    simplifiedRadialError (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) t =
      -cubicG0CoeffA2 (Real.cos φ) (cubicG0InnerEta φ) * chebCubicInnerProfile t := by
  have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc₁ := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  obtain ⟨_, hmin_gt1, _⟩ := cubicG0XiMin_gt_one_and_lt_xiMax hc₀ hc₁
  obtain ⟨hxi_mem, hg1_opt⟩ := cubicG0InnerXi_spec hφ₀ hφ₁
  have hxi_gt : Real.cos φ < cubicG0InnerXi φ := lt_trans hc₁ (lt_trans hmin_gt1 hxi_mem.1)
  have hsys := (cubicG0_half_eq_zero_and_deriv_eq_zero_iff_g1_g2 hφ₀ hφ₁ hxi_gt.ne').mpr
    ⟨hg1_opt, cubicG0G2_inner hφ₀ hφ₁⟩
  obtain ⟨ha₁, ha₀⟩ :=
    (cubicG0_half_eq_zero_and_deriv_eq_zero_iff_quad hφ₀.le (by linarith [Real.pi_pos])
      (cubicG0InnerXi φ) (cubicG0InnerEta φ)).mp hsys
  rw [simplifiedRadialError_cubicG0Curve hφ₀.le (by linarith [Real.pi_pos]), ha₁, ha₀,
    evalQuadAt_def, chebCubicInnerProfile_def]
  ring

/-- The optimal inner cubic $G^0$ curve is an inner approximant for $0 < \varphi \le \pi / 2$. -/
theorem isInnerApprox_cubicG0Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    IsInnerApprox (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) := by
  rw [isInnerApprox_def]; intro t ht
  rw [simplifiedRadialError_cubicG0Inner hφ₀ hφ₁]
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (cubicG0CoeffA2_nonneg _ _)) (chebCubicInnerProfile_nonneg ht)

/-- Exact uniform simplified radial error of the optimal inner cubic $G^0$ approximant:
$\max_{t \in [-1, 1]} |\psi(t, \xi^\lor, \eta^\lor)| = \frac{1}{16} a_2(\cos\varphi, \eta^\lor)$. -/
theorem maxSimplifiedError_cubicG0Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    maxSimplifiedError (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) =
      cubicG0CoeffA2 (Real.cos φ) (cubicG0InnerEta φ) / 16 := by
  have ha2_nn := cubicG0CoeffA2_nonneg (Real.cos φ) (cubicG0InnerEta φ)
  refine maxSimplifiedError_eq_of_bound_and_attained
    (continuous_cubicG0Curve _ _ _).continuousOn (fun t ht ↦ ?_)
    (t₀ := 0) ⟨by norm_num, by norm_num⟩ ?_
  · rw [simplifiedRadialError_cubicG0Inner hφ₀ hφ₁,
      abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha2_nn)
        (chebCubicInnerProfile_nonneg ht))]
    have hle := mul_le_mul_of_nonneg_left (chebCubicInnerProfile_le t) ha2_nn
    linarith
  · rw [simplifiedRadialError_cubicG0Inner hφ₀ hφ₁, chebCubicInnerProfile_zero,
      abs_of_nonpos (by linarith)]
    ring

/-- Exact uniform radial error of the optimal inner cubic $G^0$ approximant. -/
theorem maxRadialError_cubicG0Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    maxRadialError (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) =
      1 - √(1 - cubicG0CoeffA2 (Real.cos φ) (cubicG0InnerEta φ) / 16) := by
  rw [maxRadialError_eq_of_isInnerApprox (continuous_cubicG0Curve _ _ _).continuousOn
    (isInnerApprox_cubicG0Inner hφ₀ hφ₁), maxSimplifiedError_cubicG0Inner hφ₀ hφ₁]

/-- Exact Hausdorff distance coincidence for the optimal inner cubic $G^0$ approximant:
`arcHausdorffDist` equals `maxRadialError` for all $0 < \varphi \le \pi / 2$. -/
theorem arcHausdorffDist_cubicG0Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    arcHausdorffDist φ (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) =
      maxRadialError (cubicG0Curve φ (cubicG0InnerXi φ) (cubicG0InnerEta φ)) := by
  let c := Real.cos φ
  have hc₀ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc₁ := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs_pos := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  obtain ⟨_, hmin_gt1, _⟩ := cubicG0XiMin_gt_one_and_lt_xiMax hc₀ hc₁
  obtain ⟨hxi_mem, _⟩ := cubicG0InnerXi_spec hφ₀ hφ₁
  have hxi_gt1 : 1 < cubicG0InnerXi φ := lt_trans hmin_gt1 hxi_mem.1
  obtain ⟨heta_gt, heta_lt⟩ := cubicG0InnerEta_mem_Ioo hφ₀ hφ₁
  have heta_pos : 0 < cubicG0InnerEta φ := by
    refine lt_of_le_of_lt ?_ heta_gt
    rw [cubicG0EtaMin_def]; positivity
  have heta_le_sin : cubicG0InnerEta φ ≤ Real.sin φ := by
    refine heta_lt.le.trans ?_
    rw [cubicG0EtaMax_def, sqrt_one_sub_cos_sq_of_Icc_pi hφ₀.le (by linarith [Real.pi_pos])]
    have hfrac : (3 - c) / (1 + c) ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hmul := mul_le_mul_of_nonneg_right hfrac (show 0 ≤ Real.sin φ / 3 by positivity)
    linarith
  have hcone_mid : cubicG0InnerEta φ * c ≤ cubicG0InnerXi φ * Real.sin φ := by
    calc cubicG0InnerEta φ * c ≤ Real.sin φ * c := mul_le_mul_of_nonneg_right heta_le_sin hc₀
      _ ≤ Real.sin φ * 1 := mul_le_mul_of_nonneg_left hc₁.le hs_pos.le
      _ ≤ cubicG0InnerXi φ * Real.sin φ := by
          linarith [mul_le_mul_of_nonneg_right hxi_gt1.le hs_pos.le]
  rw [cubicG0Curve_def]
  refine arcHausdorffDist_bezierCurve_eq_maxRadialError_of_control_sector hφ₀ hφ₁
    (by rw [← cubicG0Curve_def]; exact isG0ArcApprox_cubicG0Curve _ _ _)
    (fun i ↦ ?_) ⟨(1 : Fin 4), by decide, by decide, ?_⟩
  · fin_cases i
    · change |cubicG0Control φ (cubicG0InnerXi φ) (cubicG0InnerEta φ) 0 1| * c ≤
          cubicG0Control φ (cubicG0InnerXi φ) (cubicG0InnerEta φ) 0 0 * Real.sin φ
      rw [cubicG0Control_zero, planarPoint_zero, planarPoint_one, abs_neg, abs_of_pos hs_pos]
      linarith
    · change |cubicG0Control φ (cubicG0InnerXi φ) (cubicG0InnerEta φ) 1 1| * c ≤
          cubicG0Control φ (cubicG0InnerXi φ) (cubicG0InnerEta φ) 1 0 * Real.sin φ
      rw [cubicG0Control_one, planarPoint_zero, planarPoint_one, abs_neg, abs_of_pos heta_pos]
      exact hcone_mid
    · change |cubicG0Control φ (cubicG0InnerXi φ) (cubicG0InnerEta φ) 2 1| * c ≤
          cubicG0Control φ (cubicG0InnerXi φ) (cubicG0InnerEta φ) 2 0 * Real.sin φ
      rw [cubicG0Control_two, planarPoint_zero, planarPoint_one, abs_of_pos heta_pos]
      exact hcone_mid
    · change |cubicG0Control φ (cubicG0InnerXi φ) (cubicG0InnerEta φ) 3 1| * c ≤
          cubicG0Control φ (cubicG0InnerXi φ) (cubicG0InnerEta φ) 3 0 * Real.sin φ
      rw [cubicG0Control_three, planarPoint_zero, planarPoint_one, abs_of_pos hs_pos]
      linarith
  · rw [cubicG0Control_one, planarPoint_zero]; linarith

end CubicG0InnerSystem

end Papers.arxiv_2401_09129
