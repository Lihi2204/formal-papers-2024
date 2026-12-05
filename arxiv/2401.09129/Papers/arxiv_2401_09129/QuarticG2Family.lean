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

public import Papers.arxiv_2401_09129.QuarticG1Family

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Quartic $G^2$ Circular Arc Approximant Family and Root Ordering

This module formalizes the geometric family, degree-eight radial error reduction, characteristic
roots, boundary third-derivative polynomial, and complete root ordering of Section 5
(`\label{sec:G42}`, lines 253–306) of Ada Šadl Praprotnik, Aleš Vavpetič, and Emil Žagar,
*Optimal one-sided approximants of circular arc* (`arXiv:2401.09129v1`):

1. **Quartic $G^2$ control polygon and reduced radial error**: the middle control-point abscissa
   `Papers.arxiv_2401_09129.quarticG2Eta`, control polygon
   `Papers.arxiv_2401_09129.quarticG2Control`, curve family
   `Papers.arxiv_2401_09129.quarticG2Curve`, $G^2$ Bézier characterizations for $\cos\varphi \neq
   0$ (`Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_four_symm_g2_iff_quarticG2Curve`) and
   $\varphi = \pi / 2$ (`isPlanarPolyCurveDeg_four_symm_g2_pi_div_two_iff_quarticG1Curve`), and the
   unified reduction of `Papers.arxiv_2401_09129.simplifiedRadialError` to
   `Papers.arxiv_2401_09129.quarticG2Reduced` whenever $8\xi^2 + 6\cos\varphi\,\eta - 6 = 0$.
2. **Characteristic root functions and boundary third derivative**: the root functions
   $\alpha_{1,2}$, $\beta_{1,2,3,4}$, $\gamma_{1,2,3}$, $\delta_{1,2}$, and the boundary third
   derivative $\mathrm{td}(c, \xi) = \psi'''(1, \xi)$ (`Papers.arxiv_2401_09129.quarticG2Td`),
   together with factored radial error, center error and parameter derivative, $\mathrm{td}'$
   factorization, boundary evaluations $\mathrm{td}(c, 0)$, $\mathrm{td}'(c, 0)$, $\mathrm{td}(c,
   \beta_3(c))$, and $\mathrm{td}(c, \delta_2(c))$, strict monotonicity on $[\delta_2(c), \infty)$,
   and the complete ordering $\beta_2 \le \gamma_2 \le \delta_2 \le \beta_3 \le \alpha_2 \le
   \gamma_3 \le \beta_4$.

## Main declarations

- Quartic $G^2$ family:
  `Papers.arxiv_2401_09129.quarticG2Eta`, `Papers.arxiv_2401_09129.quarticG2Control`,
  `Papers.arxiv_2401_09129.quarticG2Curve`,
  `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_four_symm_g2_iff_quarticG2Curve`,
  `isPlanarPolyCurveDeg_four_symm_g2_pi_div_two_iff_quarticG1Curve`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_quarticG1Curve_eq_quarticG2Reduced`,
  `Papers.arxiv_2401_09129.arcHausdorffDist_quarticG1Curve_eq_maxRadialError`.
- Characteristic roots, $\mathrm{td}$, and root ordering:
  `Papers.arxiv_2401_09129.quarticG2Alpha1`, `Papers.arxiv_2401_09129.quarticG2Alpha2`,
  `Papers.arxiv_2401_09129.quarticG2Beta1`, `Papers.arxiv_2401_09129.quarticG2Beta2`,
  `Papers.arxiv_2401_09129.quarticG2Beta3`, `Papers.arxiv_2401_09129.quarticG2Beta4`,
  `Papers.arxiv_2401_09129.quarticG2Gamma1`, `Papers.arxiv_2401_09129.quarticG2Gamma2`,
  `Papers.arxiv_2401_09129.quarticG2Gamma3`, `Papers.arxiv_2401_09129.quarticG2Delta1`,
  `Papers.arxiv_2401_09129.quarticG2Delta2`, `Papers.arxiv_2401_09129.quarticG2Td`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_quarticG2Curve_factored`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_quarticG2Curve_zero`,
  `Papers.arxiv_2401_09129.deriv_simplifiedRadialError_quarticG2Curve_zero`,
  `Papers.arxiv_2401_09129.deriv_three_simplifiedRadialError_quarticG2Curve_one`,
  `Papers.arxiv_2401_09129.deriv_quarticG2Td`, `Papers.arxiv_2401_09129.quarticG2Td_beta3`,
  `Papers.arxiv_2401_09129.quarticG2Td_delta2`,
  `Papers.arxiv_2401_09129.strictMonoOn_quarticG2Td_Ici`,
  `Papers.arxiv_2401_09129.quarticG2_root_chain_le`,
  `Papers.arxiv_2401_09129.quarticG2Beta2_nonneg_iff`.

## Source correspondence

- `\label{sec:G42}` (Section 5, lines 253–306):
  - Quartic $G^2$ Bézier control polygon and degree-eight simplified radial error factorization
    (lines 257–278): `Papers.arxiv_2401_09129.quarticG2Eta`,
    `Papers.arxiv_2401_09129.quarticG2Control`, `Papers.arxiv_2401_09129.quarticG2Curve`,
    `Papers.arxiv_2401_09129.simplifiedRadialError_quarticG1Curve_eq_quarticG2Reduced`,
    `Papers.arxiv_2401_09129.simplifiedRadialError_quarticG2Curve_factored`.
  - Center evaluation $\psi(0, \xi)$, parameter derivative $\partial_\xi\psi(0, \xi)$, boundary
    third derivative $\mathrm{td}(\xi) = \psi'''(1, \xi)$, critical points $\delta_{1,2}$, signs of
    $\mathrm{td}(0)$, $\mathrm{td}'(0)$, $\mathrm{td}(\beta_3)$, $\mathrm{td}(\delta_2)$, and root
    ordering (lines 280–305): `Papers.arxiv_2401_09129.simplifiedRadialError_quarticG2Curve_zero`,
    `Papers.arxiv_2401_09129.deriv_simplifiedRadialError_quarticG2Curve_zero`,
    `Papers.arxiv_2401_09129.deriv_three_simplifiedRadialError_quarticG2Curve_one`,
    `Papers.arxiv_2401_09129.deriv_quarticG2Td`, `Papers.arxiv_2401_09129.quarticG2Td_beta3`,
    `Papers.arxiv_2401_09129.quarticG2Td_delta2`,
    `Papers.arxiv_2401_09129.quarticG2_root_chain_le`,
    `Papers.arxiv_2401_09129.quarticG2Beta2_nonneg_iff`.

## Formalization Notes

None.
-/

public section

open Set
open scoped ContDiff

namespace Papers.arxiv_2401_09129

/-! ### 1. Quartic $G^2$ Bézier control polygon and unified reduced radial error -/

section QuarticG2Family

/-- Middle control-point abscissa $\eta(\varphi, \xi) = \frac{3 - 4\xi^2}{3\cos\varphi}$ of an
abscissa-symmetric quartic $G^2$ circular arc approximant when $\cos\varphi \neq 0$. -/
noncomputable def quarticG2Eta (φ ξ : ℝ) : ℝ :=
  (3 - 4 * ξ ^ 2) / (3 * Real.cos φ)

lemma quarticG2Eta_def (φ ξ : ℝ) :
    quarticG2Eta φ ξ = (3 - 4 * ξ ^ 2) / (3 * Real.cos φ) := by rfl

/-- The five Bézier control points of an abscissa-symmetric quartic $G^2$ circular arc approximant
for half-angle $\varphi$ and tangent-length parameter $\xi$. -/
noncomputable def quarticG2Control (φ ξ : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  quarticG1Control φ ξ (quarticG2Eta φ ξ)

lemma quarticG2Control_def (φ ξ : ℝ) :
    quarticG2Control φ ξ = quarticG1Control φ ξ (quarticG2Eta φ ξ) := by rfl

@[simp, grind =] lemma quarticG2Control_zero (φ ξ : ℝ) :
    quarticG2Control φ ξ 0 = planarPoint (Real.cos φ) (-Real.sin φ) := by
  rw [quarticG2Control_def, quarticG1Control_zero]

@[simp, grind =] lemma quarticG2Control_one (φ ξ : ℝ) :
    quarticG2Control φ ξ 1 =
      planarPoint (Real.cos φ + ξ * Real.sin φ) (-Real.sin φ + ξ * Real.cos φ) := by
  rw [quarticG2Control_def, quarticG1Control_one]

@[simp, grind =] lemma quarticG2Control_two (φ ξ : ℝ) :
    quarticG2Control φ ξ 2 = planarPoint (quarticG2Eta φ ξ) 0 := by
  rw [quarticG2Control_def, quarticG1Control_two]

@[simp, grind =] lemma quarticG2Control_three (φ ξ : ℝ) :
    quarticG2Control φ ξ 3 =
      planarPoint (Real.cos φ + ξ * Real.sin φ) (Real.sin φ - ξ * Real.cos φ) := by
  rw [quarticG2Control_def, quarticG1Control_three]

@[simp, grind =] lemma quarticG2Control_four (φ ξ : ℝ) :
    quarticG2Control φ ξ 4 = planarPoint (Real.cos φ) (Real.sin φ) := by
  rw [quarticG2Control_def, quarticG1Control_four]

/-- The abscissa-symmetric quartic $G^2$ Bézier curve associated with half-angle $\varphi$ and
parameter $\xi$. -/
noncomputable def quarticG2Curve (φ ξ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  quarticG1Curve φ ξ (quarticG2Eta φ ξ)

lemma quarticG2Curve_def (φ ξ : ℝ) :
    quarticG2Curve φ ξ = quarticG1Curve φ ξ (quarticG2Eta φ ξ) := by rfl

lemma quarticG2Curve_apply (φ ξ t : ℝ) :
    quarticG2Curve φ ξ t = quarticG1Curve φ ξ (quarticG2Eta φ ξ) t := by rfl

@[fun_prop] theorem contDiff_quarticG2Curve {k : WithTop ℕ∞} (φ ξ : ℝ) :
    ContDiff ℝ k (quarticG2Curve φ ξ) := by
  rw [quarticG2Curve_def]; exact contDiff_quarticG1Curve φ ξ _

@[fun_prop] theorem differentiable_quarticG2Curve (φ ξ : ℝ) :
    Differentiable ℝ (quarticG2Curve φ ξ) := by
  rw [quarticG2Curve_def]; exact differentiable_quarticG1Curve φ ξ _

@[fun_prop] theorem continuous_quarticG2Curve (φ ξ : ℝ) :
    Continuous (quarticG2Curve φ ξ) := by
  rw [quarticG2Curve_def]; exact continuous_quarticG1Curve φ ξ _

theorem isPlanarPolyCurveDeg_quarticG2Curve (φ ξ : ℝ) :
    IsPlanarPolyCurveDeg 4 (quarticG2Curve φ ξ) := by
  rw [quarticG2Curve_def]; exact isPlanarPolyCurveDeg_quarticG1Curve φ ξ _

theorem isAbscissaSymmetric_quarticG2Curve (φ ξ : ℝ) :
    IsAbscissaSymmetric (quarticG2Curve φ ξ) := by
  rw [quarticG2Curve_def]; exact isAbscissaSymmetric_quarticG1Curve φ ξ _

theorem isG0ArcApprox_quarticG2Curve (φ ξ : ℝ) :
    IsG0ArcApprox φ (quarticG2Curve φ ξ) := by
  rw [quarticG2Curve_def]; exact isG0ArcApprox_quarticG1Curve φ ξ _

@[simp, grind =] theorem quarticG2Curve_eq_iff (φ ξ₁ ξ₂ : ℝ) :
    quarticG2Curve φ ξ₁ = quarticG2Curve φ ξ₂ ↔ ξ₁ = ξ₂ := by
  rw [quarticG2Curve_def, quarticG2Curve_def, quarticG1Curve_eq_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h]⟩⟩

/-- When $\cos\varphi \neq 0$, a planar curve is an abscissa-symmetric quartic $G^2$ approximant of
the circular arc of half-angle $\varphi$ if and only if it is uniquely of the form
`quarticG2Curve φ ξ` with $\xi > 0$. -/
theorem isPlanarPolyCurveDeg_four_symm_g2_iff_quarticG2Curve {φ : ℝ} (hc : Real.cos φ ≠ 0)
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (IsPlanarPolyCurveDeg 4 p ∧ IsAbscissaSymmetric p ∧ IsG2ArcApprox φ p) ↔
      ∃! ξ : ℝ, 0 < ξ ∧ p = quarticG2Curve φ ξ := by
  rw [isPlanarPolyCurveDeg_four_symm_g2_iff hc]
  have hcurve : ∀ ξ : ℝ,
      bezierCurve ![planarPoint (Real.cos φ) (-Real.sin φ),
        planarPoint (Real.cos φ + ξ * Real.sin φ) (-Real.sin φ + ξ * Real.cos φ),
        planarPoint ((3 - 4 * ξ ^ 2) / (3 * Real.cos φ)) 0,
        planarPoint (Real.cos φ + ξ * Real.sin φ) (Real.sin φ - ξ * Real.cos φ),
        planarPoint (Real.cos φ) (Real.sin φ)] = quarticG2Curve φ ξ := fun ξ ↦ by
    rw [quarticG2Curve_def, quarticG1Curve_def, quarticG1Control_def, quarticG2Eta_def]
  simp_rw [hcurve]

/-- When $\cos\varphi \neq 0$ and $\xi > 0$, `quarticG2Curve φ ξ` is a $G^2$ approximant of the
circular arc of half-angle $\varphi$. -/
theorem isG2ArcApprox_quarticG2Curve {φ ξ : ℝ} (hc : Real.cos φ ≠ 0) (hξ : 0 < ξ) :
    IsG2ArcApprox φ (quarticG2Curve φ ξ) := by
  have h : IsPlanarPolyCurveDeg 4 (quarticG2Curve φ ξ) ∧
      IsAbscissaSymmetric (quarticG2Curve φ ξ) ∧ IsG2ArcApprox φ (quarticG2Curve φ ξ) := by
    rw [isPlanarPolyCurveDeg_four_symm_g2_iff_quarticG2Curve hc]
    exact ⟨ξ, ⟨hξ, rfl⟩, fun ξ' ⟨_, hξ'⟩ ↦ ((quarticG2Curve_eq_iff φ ξ ξ').mp hξ').symm⟩
  exact h.2.2

/-- At the semicircle half-angle $\varphi = \pi / 2$, a planar curve is an abscissa-symmetric
quartic $G^2$ approximant if and only if it is uniquely of the form
`quarticG1Curve (Real.pi / 2) (√3 / 2) η` for $\eta \in \mathbb{R}$. -/
theorem isPlanarPolyCurveDeg_four_symm_g2_pi_div_two_iff_quarticG1Curve
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (IsPlanarPolyCurveDeg 4 p ∧ IsAbscissaSymmetric p ∧ IsG2ArcApprox (Real.pi / 2) p) ↔
      ∃! η : ℝ, p = quarticG1Curve (Real.pi / 2) (√3 / 2) η := by
  rw [isPlanarPolyCurveDeg_four_symm_g2_pi_div_two_iff]
  have hctrl : ∀ η : ℝ,
      (![planarPoint 0 (-1), planarPoint (√3 / 2) (-1), planarPoint η 0,
        planarPoint (√3 / 2) 1, planarPoint 0 1] : Fin 5 → EuclideanSpace ℝ (Fin 2)) =
        quarticG1Control (Real.pi / 2) (√3 / 2) η := fun η ↦ by
    ext i : 1; fin_cases i <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp_rw [hctrl, ← quarticG1Curve_def]

/-- At $\varphi = \pi / 2$, `quarticG1Curve (Real.pi / 2) (√3 / 2) η` is a $G^2$ circular arc
approximant for every $\eta \in \mathbb{R}$. -/
theorem isG2ArcApprox_quarticG1Curve_pi_div_two (η : ℝ) :
    IsG2ArcApprox (Real.pi / 2) (quarticG1Curve (Real.pi / 2) (√3 / 2) η) := by
  have h : IsPlanarPolyCurveDeg 4 (quarticG1Curve (Real.pi / 2) (√3 / 2) η) ∧
      IsAbscissaSymmetric (quarticG1Curve (Real.pi / 2) (√3 / 2) η) ∧
      IsG2ArcApprox (Real.pi / 2) (quarticG1Curve (Real.pi / 2) (√3 / 2) η) := by
    rw [isPlanarPolyCurveDeg_four_symm_g2_pi_div_two_iff_quarticG1Curve]
    exact ⟨η, rfl, fun η' hη' ↦ ((quarticG1Curve_eq_iff _ _ η _ η').mp hη').2.symm⟩
  exact h.2.2

/-- When $\cos\varphi \neq 0$, `quarticG2Eta φ ξ` satisfies the boundary curvature relation
$8\xi^2 + 6\cos\varphi\,\eta - 6 = 0$. -/
theorem quarticG2_curvature_rel {φ : ℝ} (hc : Real.cos φ ≠ 0) (ξ : ℝ) :
    8 * ξ ^ 2 + 6 * Real.cos φ * quarticG2Eta φ ξ - 6 = 0 := by
  rw [quarticG2Eta_def]; field_simp [hc]; ring

/-- Unified $G^2$ degree-eight radial error reduction: for all $0 \le \varphi \le \pi$ and any
parameters $(\xi, \eta)$ satisfying $8\xi^2 + 6\cos\varphi\,\eta - 6 = 0$, the simplified radial
error of `quarticG1Curve φ ξ η` reduces to `quarticG2Reduced a₂ a₀`. -/
theorem simplifiedRadialError_quarticG1Curve_eq_quarticG2Reduced {φ ξ η : ℝ}
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi)
    (hg2 : 8 * ξ ^ 2 + 6 * Real.cos φ * η - 6 = 0) (t : ℝ) :
    simplifiedRadialError (quarticG1Curve φ ξ η) t =
      quarticG2Reduced (quarticG1CoeffA2 (Real.cos φ) ξ η)
        (quarticG1CoeffA0 (Real.cos φ) ξ η) t := by
  have hsum : evalQuadAt (quarticG1CoeffA2 (Real.cos φ) ξ η)
      (quarticG1CoeffA1 (Real.cos φ) ξ η) (quarticG1CoeffA0 (Real.cos φ) ξ η) 1 = 0 := by
    have hd2 := deriv_two_simplifiedRadialError_quarticG1Curve_one_eq_evalQuadAt hφ₀ hφ₁ ξ η
    rw [iteratedDeriv_two_simplifiedRadialError_quarticG1Curve_one, hg2] at hd2; linarith
  rw [evalQuadAt_def] at hsum
  have ha1 : quarticG1CoeffA1 (Real.cos φ) ξ η =
      -quarticG1CoeffA2 (Real.cos φ) ξ η - quarticG1CoeffA0 (Real.cos φ) ξ η := by linarith
  rw [simplifiedRadialError_quarticG1Curve hφ₀ hφ₁, ha1, evalQuadAt_def, quarticG2Reduced_def]
  ring

/-- For $0 \le \varphi \le \pi$ with $\cos\varphi \neq 0$, the simplified radial error of
`quarticG2Curve φ ξ` equals `quarticG2Reduced a₂ a₀`. -/
theorem simplifiedRadialError_quarticG2Curve_eq_quarticG2Reduced {φ : ℝ}
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (hc : Real.cos φ ≠ 0) (ξ t : ℝ) :
    simplifiedRadialError (quarticG2Curve φ ξ) t =
      quarticG2Reduced (quarticG1CoeffA2 (Real.cos φ) ξ (quarticG2Eta φ ξ))
        (quarticG1CoeffA0 (Real.cos φ) ξ (quarticG2Eta φ ξ)) t := by
  rw [quarticG2Curve_def]
  exact simplifiedRadialError_quarticG1Curve_eq_quarticG2Reduced hφ₀ hφ₁
    (quarticG2_curvature_rel hc ξ) t

private lemma deriv_three_quarticG2Reduced_one (A B : ℝ) :
    deriv (deriv (deriv (quarticG2Reduced A B))) 1 = 48 * (A - B) := by
  have hd1 : deriv (quarticG2Reduced A B) =
      fun t : ℝ ↦ (t ^ 2 - 1) ^ 2 * (8 * A * t ^ 3 - (2 * A + 6 * B) * t) := by
    funext t; rw [funext (quarticG2Reduced_eq_pow_sub_one A B)]
    have hu : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * t) t := by
      convert (hasDerivAt_pow 2 t).sub_const (1 : ℝ) using 1; ring
    have hl : HasDerivAt (fun s : ℝ ↦ (s ^ 2 - 1) ^ 3) (3 * (t ^ 2 - 1) ^ 2 * (2 * t)) t := by
      convert hu.pow 3 using 1
    have hr : HasDerivAt (fun s : ℝ ↦ A * s ^ 2 - B) (A * (2 * t)) t := by
      convert ((hasDerivAt_pow 2 t).const_mul A).sub_const B using 1; ring
    have hprod := (hl.mul hr).deriv
    change deriv ((fun s : ℝ ↦ (s ^ 2 - 1) ^ 3) * (fun s : ℝ ↦ A * s ^ 2 - B)) t = _
    rw [hprod]; ring
  have hd2 : deriv (deriv (quarticG2Reduced A B)) =
      fun t : ℝ ↦ (t - 1) * (4 * t * (t + 1) * (8 * A * t ^ 3 - (2 * A + 6 * B) * t) +
        (t - 1) * (t + 1) ^ 2 * (24 * A * t ^ 2 - (2 * A + 6 * B))) := by
    rw [hd1]; funext t
    have hu : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * t) t := by
      convert (hasDerivAt_pow 2 t).sub_const (1 : ℝ) using 1; ring
    have hl : HasDerivAt (fun s : ℝ ↦ (s ^ 2 - 1) ^ 2) (4 * t * (t ^ 2 - 1)) t := by
      convert hu.pow 2 using 1; ring
    have hr : HasDerivAt (fun s : ℝ ↦ 8 * A * s ^ 3 - (2 * A + 6 * B) * s)
        (24 * A * t ^ 2 - (2 * A + 6 * B)) t := by
      have h3 : HasDerivAt (fun s : ℝ ↦ 8 * A * s ^ 3) (24 * A * t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).const_mul (8 * A) using 1; ring
      have h1 : HasDerivAt (fun s : ℝ ↦ (2 * A + 6 * B) * s) (2 * A + 6 * B) t := by
        convert (hasDerivAt_id' t).const_mul (2 * A + 6 * B) using 1; ring
      exact h3.sub h1
    have hprod := (hl.mul hr).deriv
    change deriv ((fun s : ℝ ↦ (s ^ 2 - 1) ^ 2) *
      (fun s : ℝ ↦ 8 * A * s ^ 3 - (2 * A + 6 * B) * s)) t = _
    rw [hprod]; ring
  rw [hd2]
  let H : ℝ → ℝ := fun t ↦ 4 * t * (t + 1) * (8 * A * t ^ 3 - (2 * A + 6 * B) * t) +
    (t - 1) * (t + 1) ^ 2 * (24 * A * t ^ 2 - (2 * A + 6 * B))
  have hH_diff : DifferentiableAt ℝ H 1 := by dsimp [H]; fun_prop
  have hd_sub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 1 := (hasDerivAt_id 1).sub_const 1
  have hd3 := (hd_sub.mul hH_diff.hasDerivAt).deriv
  change deriv ((fun s : ℝ ↦ s - 1) * H) 1 = _
  rw [hd3]; dsimp [H]; ring

/-- For all $0 \le \varphi \le \pi$ and $(\xi, \eta)$ satisfying
$8\xi^2 + 6\cos\varphi\,\eta - 6 = 0$, the third derivative at $t = 1$ of
`simplifiedRadialError (quarticG1Curve φ ξ η)` equals $48(a_2 - a_0)$. -/
theorem deriv_three_simplifiedRadialError_quarticG1Curve_one_of_g2 {φ ξ η : ℝ}
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi)
    (hg2 : 8 * ξ ^ 2 + 6 * Real.cos φ * η - 6 = 0) :
    deriv (deriv (deriv (simplifiedRadialError (quarticG1Curve φ ξ η)))) 1 =
      48 * (quarticG1CoeffA2 (Real.cos φ) ξ η - quarticG1CoeffA0 (Real.cos φ) ξ η) := by
  rw [funext (simplifiedRadialError_quarticG1Curve_eq_quarticG2Reduced hφ₀ hφ₁ hg2),
    deriv_three_quarticG2Reduced_one]

/-- Sector Hausdorff-distance coincidence for `quarticG1Curve φ ξ η` whenever $\xi > 0$,
$\xi\cos\varphi \le \sin\varphi$, and $\eta > 0$. -/
theorem arcHausdorffDist_quarticG1Curve_eq_maxRadialError {φ ξ η : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (hξ_pos : 0 < ξ) (hξ_le : ξ * Real.cos φ ≤ Real.sin φ) (hη_pos : 0 < η) :
    arcHausdorffDist φ (quarticG1Curve φ ξ η) = maxRadialError (quarticG1Curve φ ξ η) := by
  have hs_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])
  have hc_nn : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩
  have hg0 : IsG0ArcApprox φ (bezierCurve (quarticG1Control φ ξ η)) := by
    rw [← quarticG1Curve_def]; exact isG0ArcApprox_quarticG1Curve φ ξ η
  rw [quarticG1Curve_def]
  refine arcHausdorffDist_bezierCurve_eq_maxRadialError_of_control_sector hφ₀ hφ₁
    hg0 (fun i ↦ ?_) ⟨(2 : Fin 5), by decide, by decide, ?_⟩
  · fin_cases i
    · change |quarticG1Control φ ξ η 0 1| * Real.cos φ ≤
          quarticG1Control φ ξ η 0 0 * Real.sin φ
      rw [quarticG1Control_zero, planarPoint_zero, planarPoint_one, abs_neg, abs_of_pos hs_pos]
      linarith
    · change |quarticG1Control φ ξ η 1 1| * Real.cos φ ≤
          quarticG1Control φ ξ η 1 0 * Real.sin φ
      rw [quarticG1Control_one, planarPoint_zero, planarPoint_one, abs_of_nonpos (by linarith)]
      nlinarith [sq_nonneg (Real.sin φ), sq_nonneg (Real.cos φ)]
    · change |quarticG1Control φ ξ η 2 1| * Real.cos φ ≤
          quarticG1Control φ ξ η 2 0 * Real.sin φ
      rw [quarticG1Control_two, planarPoint_zero, planarPoint_one, abs_zero, zero_mul]; positivity
    · change |quarticG1Control φ ξ η 3 1| * Real.cos φ ≤
          quarticG1Control φ ξ η 3 0 * Real.sin φ
      rw [quarticG1Control_three, planarPoint_zero, planarPoint_one, abs_of_nonneg (by linarith)]
      nlinarith [sq_nonneg (Real.sin φ), sq_nonneg (Real.cos φ)]
    · change |quarticG1Control φ ξ η 4 1| * Real.cos φ ≤
          quarticG1Control φ ξ η 4 0 * Real.sin φ
      rw [quarticG1Control_four, planarPoint_zero, planarPoint_one, abs_of_pos hs_pos]; linarith
  · rw [quarticG1Control_two, planarPoint_zero]; exact hη_pos

end QuarticG2Family

/-! ### 2. Characteristic root functions, boundary third derivative, and root ordering -/

section QuarticG2Roots

/-- Negative leading-coefficient root
$\alpha_1(c) = -\frac{1}{2}\sqrt{1 - c^2}(\sqrt{3 + c^2} + c)$. -/
noncomputable def quarticG2Alpha1 (c : ℝ) : ℝ := -(√(1 - c ^ 2) * (√(3 + c ^ 2) + c)) / 2
lemma quarticG2Alpha1_def (c : ℝ) :
    quarticG2Alpha1 c = -(√(1 - c ^ 2) * (√(3 + c ^ 2) + c)) / 2 := by rfl

/-- Positive leading-coefficient root
$\alpha_2(c) = \frac{1}{2}\sqrt{1 - c^2}(\sqrt{3 + c^2} - c)$. -/
noncomputable def quarticG2Alpha2 (c : ℝ) : ℝ := √(1 - c ^ 2) * (√(3 + c ^ 2) - c) / 2
lemma quarticG2Alpha2_def (c : ℝ) :
    quarticG2Alpha2 c = √(1 - c ^ 2) * (√(3 + c ^ 2) - c) / 2 := by rfl

/-- First center-error root
$\beta_1(c) = \frac{1}{2}(c\sqrt{1 - c^2} - \sqrt{3 + 8c + 6c^2 - c^4})$. -/
noncomputable def quarticG2Beta1 (c : ℝ) : ℝ :=
  (c * √(1 - c ^ 2) - √(3 + 8 * c + 6 * c ^ 2 - c ^ 4)) / 2
lemma quarticG2Beta1_def (c : ℝ) :
    quarticG2Beta1 c = (c * √(1 - c ^ 2) - √(3 + 8 * c + 6 * c ^ 2 - c ^ 4)) / 2 := by rfl

/-- Second center-error root
$\beta_2(c) = \frac{1}{2}(c\sqrt{1 - c^2} - \sqrt{3 - 8c + 6c^2 - c^4})$. -/
noncomputable def quarticG2Beta2 (c : ℝ) : ℝ :=
  (c * √(1 - c ^ 2) - √(3 - 8 * c + 6 * c ^ 2 - c ^ 4)) / 2
lemma quarticG2Beta2_def (c : ℝ) :
    quarticG2Beta2 c = (c * √(1 - c ^ 2) - √(3 - 8 * c + 6 * c ^ 2 - c ^ 4)) / 2 := by rfl

/-- Third center-error root
$\beta_3(c) = \frac{1}{2}(c\sqrt{1 - c^2} + \sqrt{3 - 8c + 6c^2 - c^4})$. -/
noncomputable def quarticG2Beta3 (c : ℝ) : ℝ :=
  (c * √(1 - c ^ 2) + √(3 - 8 * c + 6 * c ^ 2 - c ^ 4)) / 2
lemma quarticG2Beta3_def (c : ℝ) :
    quarticG2Beta3 c = (c * √(1 - c ^ 2) + √(3 - 8 * c + 6 * c ^ 2 - c ^ 4)) / 2 := by rfl

/-- Fourth center-error root
$\beta_4(c) = \frac{1}{2}(c\sqrt{1 - c^2} + \sqrt{3 + 8c + 6c^2 - c^4})$. -/
noncomputable def quarticG2Beta4 (c : ℝ) : ℝ :=
  (c * √(1 - c ^ 2) + √(3 + 8 * c + 6 * c ^ 2 - c ^ 4)) / 2
lemma quarticG2Beta4_def (c : ℝ) :
    quarticG2Beta4 c = (c * √(1 - c ^ 2) + √(3 + 8 * c + 6 * c ^ 2 - c ^ 4)) / 2 := by rfl

/-- First critical point $\gamma_1(c) = \frac{1}{2}(c\sqrt{1 - c^2} - \sqrt{3 + 6c^2 - c^4})$ of
$\xi \mapsto \psi(0, \xi)$. -/
noncomputable def quarticG2Gamma1 (c : ℝ) : ℝ :=
  (c * √(1 - c ^ 2) - √(3 + 6 * c ^ 2 - c ^ 4)) / 2
lemma quarticG2Gamma1_def (c : ℝ) :
    quarticG2Gamma1 c = (c * √(1 - c ^ 2) - √(3 + 6 * c ^ 2 - c ^ 4)) / 2 := by rfl

/-- Second critical point $\gamma_2(c) = \frac{1}{2}c\sqrt{1 - c^2}$ of
$\xi \mapsto \psi(0, \xi)$. -/
noncomputable def quarticG2Gamma2 (c : ℝ) : ℝ := c * √(1 - c ^ 2) / 2
lemma quarticG2Gamma2_def (c : ℝ) : quarticG2Gamma2 c = c * √(1 - c ^ 2) / 2 := by rfl

/-- Third critical point $\gamma_3(c) = \frac{1}{2}(c\sqrt{1 - c^2} + \sqrt{3 + 6c^2 - c^4})$ of
$\xi \mapsto \psi(0, \xi)$. -/
noncomputable def quarticG2Gamma3 (c : ℝ) : ℝ :=
  (c * √(1 - c ^ 2) + √(3 + 6 * c ^ 2 - c ^ 4)) / 2
lemma quarticG2Gamma3_def (c : ℝ) :
    quarticG2Gamma3 c = (c * √(1 - c ^ 2) + √(3 + 6 * c ^ 2 - c ^ 4)) / 2 := by rfl

/-- Negative critical point $\delta_1(c) = \frac{-2c - \sqrt{9 - 2c^2 - 3c^4}}{6\sqrt{1 - c^2}}$
of $\mathrm{td}(c, \cdot)$. -/
noncomputable def quarticG2Delta1 (c : ℝ) : ℝ :=
  (-2 * c - √(9 - 2 * c ^ 2 - 3 * c ^ 4)) / (6 * √(1 - c ^ 2))
lemma quarticG2Delta1_def (c : ℝ) :
    quarticG2Delta1 c = (-2 * c - √(9 - 2 * c ^ 2 - 3 * c ^ 4)) / (6 * √(1 - c ^ 2)) := by rfl

/-- Positive critical point $\delta_2(c) = \frac{-2c + \sqrt{9 - 2c^2 - 3c^4}}{6\sqrt{1 - c^2}}$
of $\mathrm{td}(c, \cdot)$. -/
noncomputable def quarticG2Delta2 (c : ℝ) : ℝ :=
  (-2 * c + √(9 - 2 * c ^ 2 - 3 * c ^ 4)) / (6 * √(1 - c ^ 2))
lemma quarticG2Delta2_def (c : ℝ) :
    quarticG2Delta2 c = (-2 * c + √(9 - 2 * c ^ 2 - 3 * c ^ 4)) / (6 * √(1 - c ^ 2)) := by rfl

/-- Boundary third-derivative cubic polynomial
$\mathrm{td}(c, \xi) = \frac{48\sqrt{1 - c^2}}{c}\xi^3 + 48\xi^2 -
12\sqrt{1 - c^2}\left(\frac{3}{c} + c\right)\xi + 12(1 - c^2)$. -/
noncomputable def quarticG2Td (c ξ : ℝ) : ℝ :=
  48 * √(1 - c ^ 2) * ξ ^ 3 / c + 48 * ξ ^ 2 -
    12 * √(1 - c ^ 2) * (3 / c + c) * ξ + 12 * (1 - c ^ 2)
lemma quarticG2Td_def (c ξ : ℝ) :
    quarticG2Td c ξ = 48 * √(1 - c ^ 2) * ξ ^ 3 / c + 48 * ξ ^ 2 -
      12 * √(1 - c ^ 2) * (3 / c + c) * ξ + 12 * (1 - c ^ 2) := by rfl

private lemma radicand_beta_sub_eq (c : ℝ) :
    3 - 8 * c + 6 * c ^ 2 - c ^ 4 = (1 - c) ^ 3 * (3 + c) := by ring

private lemma radicand_beta_add_eq (c : ℝ) :
    3 + 8 * c + 6 * c ^ 2 - c ^ 4 = (1 + c) ^ 3 * (3 - c) := by ring

lemma quarticG2_alpha_prod_eq {c : ℝ} (hc₀ : -1 ≤ c) (hc₁ : c ≤ 1) (ξ : ℝ) :
    (ξ - quarticG2Alpha1 c) * (ξ - quarticG2Alpha2 c) =
      ξ ^ 2 + c * √(1 - c ^ 2) * ξ - 3 * (1 - c ^ 2) / 4 := by
  rw [quarticG2Alpha1_def, quarticG2Alpha2_def]
  have hs2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have h3 : √(3 + c ^ 2) ^ 2 = 3 + c ^ 2 := Real.sq_sqrt (by positivity)
  calc (ξ - -(√(1 - c ^ 2) * (√(3 + c ^ 2) + c)) / 2) *
        (ξ - √(1 - c ^ 2) * (√(3 + c ^ 2) - c) / 2)
      = ξ ^ 2 + c * √(1 - c ^ 2) * ξ -
          √(1 - c ^ 2) ^ 2 * (√(3 + c ^ 2) ^ 2 - c ^ 2) / 4 := by ring
    _ = ξ ^ 2 + c * √(1 - c ^ 2) * ξ - 3 * (1 - c ^ 2) / 4 := by rw [hs2, h3]; ring

lemma quarticG2_beta_prod_23_eq {c : ℝ} (hc₀ : -1 ≤ c) (hc₁ : c ≤ 1) (ξ : ℝ) :
    (ξ - quarticG2Beta2 c) * (ξ - quarticG2Beta3 c) =
      ξ ^ 2 - c * √(1 - c ^ 2) * ξ - (3 - 8 * c + 5 * c ^ 2) / 4 := by
  rw [quarticG2Beta2_def, quarticG2Beta3_def]
  have hs2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hnn : 0 ≤ 3 - 8 * c + 6 * c ^ 2 - c ^ 4 := by
    rw [radicand_beta_sub_eq]; exact mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
  calc (ξ - (c * √(1 - c ^ 2) - √(3 - 8 * c + 6 * c ^ 2 - c ^ 4)) / 2) *
        (ξ - (c * √(1 - c ^ 2) + √(3 - 8 * c + 6 * c ^ 2 - c ^ 4)) / 2)
      = ξ ^ 2 - c * √(1 - c ^ 2) * ξ +
          (c ^ 2 * √(1 - c ^ 2) ^ 2 - √(3 - 8 * c + 6 * c ^ 2 - c ^ 4) ^ 2) / 4 := by ring
    _ = ξ ^ 2 - c * √(1 - c ^ 2) * ξ - (3 - 8 * c + 5 * c ^ 2) / 4 := by
        rw [hs2, Real.sq_sqrt hnn]; ring

private lemma beta_prod_14_eq {c : ℝ} (hc₀ : -1 ≤ c) (hc₁ : c ≤ 1) (ξ : ℝ) :
    (ξ - quarticG2Beta1 c) * (ξ - quarticG2Beta4 c) =
      ξ ^ 2 - c * √(1 - c ^ 2) * ξ - (3 + 8 * c + 5 * c ^ 2) / 4 := by
  rw [quarticG2Beta1_def, quarticG2Beta4_def]
  have hs2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hnn : 0 ≤ 3 + 8 * c + 6 * c ^ 2 - c ^ 4 := by
    rw [radicand_beta_add_eq]; exact mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
  calc (ξ - (c * √(1 - c ^ 2) - √(3 + 8 * c + 6 * c ^ 2 - c ^ 4)) / 2) *
        (ξ - (c * √(1 - c ^ 2) + √(3 + 8 * c + 6 * c ^ 2 - c ^ 4)) / 2)
      = ξ ^ 2 - c * √(1 - c ^ 2) * ξ +
          (c ^ 2 * √(1 - c ^ 2) ^ 2 - √(3 + 8 * c + 6 * c ^ 2 - c ^ 4) ^ 2) / 4 := by ring
    _ = ξ ^ 2 - c * √(1 - c ^ 2) * ξ - (3 + 8 * c + 5 * c ^ 2) / 4 := by
        rw [hs2, Real.sq_sqrt hnn]; ring

private lemma beta_prod_all_eq {c : ℝ} (hc₀ : -1 ≤ c) (hc₁ : c ≤ 1) (ξ : ℝ) :
    (ξ - quarticG2Beta1 c) * (ξ - quarticG2Beta2 c) *
        (ξ - quarticG2Beta3 c) * (ξ - quarticG2Beta4 c) =
      ((3 - 4 * ξ ^ 2 + 4 * c * √(1 - c ^ 2) * ξ + 5 * c ^ 2) ^ 2 - 64 * c ^ 2) / 16 := by
  calc (ξ - quarticG2Beta1 c) * (ξ - quarticG2Beta2 c) *
        (ξ - quarticG2Beta3 c) * (ξ - quarticG2Beta4 c)
      = ((ξ - quarticG2Beta1 c) * (ξ - quarticG2Beta4 c)) *
          ((ξ - quarticG2Beta2 c) * (ξ - quarticG2Beta3 c)) := by ring
    _ = ((3 - 4 * ξ ^ 2 + 4 * c * √(1 - c ^ 2) * ξ + 5 * c ^ 2) ^ 2 - 64 * c ^ 2) / 16 := by
        rw [beta_prod_14_eq hc₀ hc₁ ξ, quarticG2_beta_prod_23_eq hc₀ hc₁ ξ]; ring

lemma quarticG2_coeffA2_eq {c : ℝ} (hc₀ : -1 ≤ c) (hc₁ : c ≤ 1) (hc : c ≠ 0) (ξ : ℝ) :
    quarticG1CoeffA2 c ξ ((3 - 4 * ξ ^ 2) / (3 * c)) =
      16 * (ξ - quarticG2Alpha1 c) ^ 2 * (ξ - quarticG2Alpha2 c) ^ 2 / (64 * c ^ 2) := by
  rw [quarticG1CoeffA2_def]
  have hnum : 3 * ((3 - 4 * ξ ^ 2) / (3 * c)) - 4 * √(1 - c ^ 2) * ξ - 3 * c =
      -4 * ((ξ - quarticG2Alpha1 c) * (ξ - quarticG2Alpha2 c)) / c := by
    rw [quarticG2_alpha_prod_eq hc₀ hc₁ ξ]; field_simp [hc]; ring
  rw [hnum]; field_simp [hc]; ring

lemma quarticG2_coeffA0_eq {c : ℝ} (hc₀ : -1 ≤ c) (hc₁ : c ≤ 1) (hc : c ≠ 0) (ξ : ℝ) :
    quarticG1CoeffA0 c ξ ((3 - 4 * ξ ^ 2) / (3 * c)) =
      (ξ - quarticG2Beta1 c) * (ξ - quarticG2Beta2 c) *
        (ξ - quarticG2Beta3 c) * (ξ - quarticG2Beta4 c) / (4 * c ^ 2) := by
  rw [quarticG1CoeffA0_def, beta_prod_all_eq hc₀ hc₁ ξ]; field_simp [hc]; ring

private lemma quarticG2Td_eq_coeff_sub_algebraic {c : ℝ} (hc : c ≠ 0) (ξ : ℝ) :
    quarticG2Td c ξ =
      48 * (quarticG1CoeffA2 c ξ ((3 - 4 * ξ ^ 2) / (3 * c)) -
        quarticG1CoeffA0 c ξ ((3 - 4 * ξ ^ 2) / (3 * c))) := by
  rw [quarticG2Td_def, quarticG1CoeffA2_def, quarticG1CoeffA0_def]; field_simp [hc]; ring

/-- Factored leading coefficient of $\psi(\cdot, \xi)$ in terms of $\alpha_1$ and $\alpha_2$ when
$\cos\varphi \neq 0$. -/
theorem quarticG1CoeffA2_quarticG2Eta {φ : ℝ} (hc : Real.cos φ ≠ 0) (ξ : ℝ) :
    quarticG1CoeffA2 (Real.cos φ) ξ (quarticG2Eta φ ξ) =
      16 * (ξ - quarticG2Alpha1 (Real.cos φ)) ^ 2 *
        (ξ - quarticG2Alpha2 (Real.cos φ)) ^ 2 / (64 * Real.cos φ ^ 2) := by
  rw [quarticG2Eta_def]; exact quarticG2_coeffA2_eq (Real.neg_one_le_cos φ) (Real.cos_le_one φ) hc ξ

/-- Factored constant coefficient $\psi(0, \xi)$ in terms of $\beta_1, \beta_2, \beta_3, \beta_4$
when $\cos\varphi \neq 0$. -/
theorem quarticG1CoeffA0_quarticG2Eta {φ : ℝ} (hc : Real.cos φ ≠ 0) (ξ : ℝ) :
    quarticG1CoeffA0 (Real.cos φ) ξ (quarticG2Eta φ ξ) =
      (ξ - quarticG2Beta1 (Real.cos φ)) * (ξ - quarticG2Beta2 (Real.cos φ)) *
        (ξ - quarticG2Beta3 (Real.cos φ)) * (ξ - quarticG2Beta4 (Real.cos φ)) /
        (4 * Real.cos φ ^ 2) := by
  rw [quarticG2Eta_def]; exact quarticG2_coeffA0_eq (Real.neg_one_le_cos φ) (Real.cos_le_one φ) hc ξ

/-- Factored degree-eight representation of the simplified radial error $\psi(t, \xi)$ of
`quarticG2Curve φ ξ` in terms of $\alpha_{1,2}$ and $\beta_{1,2,3,4}$ for $0 \le \varphi \le \pi$
with $\cos\varphi \neq 0$. -/
theorem simplifiedRadialError_quarticG2Curve_factored {φ : ℝ}
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (hc : Real.cos φ ≠ 0) (ξ t : ℝ) :
    simplifiedRadialError (quarticG2Curve φ ξ) t =
      (t ^ 2 - 1) ^ 3 / (64 * Real.cos φ ^ 2) *
        (16 * (ξ - quarticG2Alpha1 (Real.cos φ)) ^ 2 *
            (ξ - quarticG2Alpha2 (Real.cos φ)) ^ 2 * t ^ 2 -
          16 * (ξ - quarticG2Beta1 (Real.cos φ)) * (ξ - quarticG2Beta2 (Real.cos φ)) *
            (ξ - quarticG2Beta3 (Real.cos φ)) * (ξ - quarticG2Beta4 (Real.cos φ))) := by
  rw [simplifiedRadialError_quarticG2Curve_eq_quarticG2Reduced hφ₀ hφ₁ hc,
    quarticG2Reduced_eq_pow_sub_one, quarticG1CoeffA2_quarticG2Eta hc,
    quarticG1CoeffA0_quarticG2Eta hc]
  field_simp [hc]; ring

/-- Factored formula for the center value $\psi(0, \xi)$ of `quarticG2Curve φ ξ` when
$0 \le \varphi \le \pi$ and $\cos\varphi \neq 0$. -/
theorem simplifiedRadialError_quarticG2Curve_zero {φ : ℝ}
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (hc : Real.cos φ ≠ 0) (ξ : ℝ) :
    simplifiedRadialError (quarticG2Curve φ ξ) 0 =
      (ξ - quarticG2Beta1 (Real.cos φ)) * (ξ - quarticG2Beta2 (Real.cos φ)) *
        (ξ - quarticG2Beta3 (Real.cos φ)) * (ξ - quarticG2Beta4 (Real.cos φ)) /
        (4 * Real.cos φ ^ 2) := by
  rw [simplifiedRadialError_quarticG2Curve_factored hφ₀ hφ₁ hc]; field_simp [hc]; ring

/-- Parameter derivative $\frac{\partial\psi}{\partial\xi}(0, \xi)$ of the center radial error in
terms of $\gamma_1, \gamma_2, \gamma_3$ when $0 \le \varphi \le \pi$ and $\cos\varphi \neq 0$. -/
theorem deriv_simplifiedRadialError_quarticG2Curve_zero {φ : ℝ}
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (hc : Real.cos φ ≠ 0) (ξ : ℝ) :
    deriv (fun ζ ↦ simplifiedRadialError (quarticG2Curve φ ζ) 0) ξ =
      (ξ - quarticG2Gamma1 (Real.cos φ)) * (ξ - quarticG2Gamma2 (Real.cos φ)) *
        (ξ - quarticG2Gamma3 (Real.cos φ)) / Real.cos φ ^ 2 := by
  have hc₀ : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
  have hc₁ : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hfun : (fun ζ ↦ simplifiedRadialError (quarticG2Curve φ ζ) 0) =
      fun ζ : ℝ ↦
        ((3 - 4 * ζ ^ 2 + 4 * Real.cos φ * √(1 - Real.cos φ ^ 2) * ζ +
            5 * Real.cos φ ^ 2) ^ 2 - 64 * Real.cos φ ^ 2) / (64 * Real.cos φ ^ 2) := by
    funext ζ; rw [simplifiedRadialError_quarticG2Curve_zero hφ₀ hφ₁ hc, beta_prod_all_eq hc₀ hc₁]
    field_simp [hc]; ring
  rw [hfun]; set c := Real.cos φ
  have hu : HasDerivAt (fun ζ : ℝ ↦ 3 - 4 * ζ ^ 2 + 4 * c * √(1 - c ^ 2) * ζ + 5 * c ^ 2)
      (-8 * ξ + 4 * c * √(1 - c ^ 2)) ξ := by
    have hq : HasDerivAt (fun ζ : ℝ ↦ 3 - 4 * ζ ^ 2) (-8 * ξ) ξ := by
      convert ((hasDerivAt_pow 2 ξ).const_mul 4).const_sub (3 : ℝ) using 1; ring
    have hl : HasDerivAt (fun ζ : ℝ ↦ 4 * c * √(1 - c ^ 2) * ζ) (4 * c * √(1 - c ^ 2)) ξ := by
      convert (hasDerivAt_id' ξ).const_mul (4 * c * √(1 - c ^ 2)) using 1; ring
    exact (hq.add hl).add_const (5 * c ^ 2)
  have hsq : HasDerivAt
      (fun ζ : ℝ ↦ ((3 - 4 * ζ ^ 2 + 4 * c * √(1 - c ^ 2) * ζ + 5 * c ^ 2) ^ 2 - 64 * c ^ 2) /
        (64 * c ^ 2))
      ((2 * (3 - 4 * ξ ^ 2 + 4 * c * √(1 - c ^ 2) * ξ + 5 * c ^ 2) *
        (-8 * ξ + 4 * c * √(1 - c ^ 2))) / (64 * c ^ 2)) ξ := by
    convert ((hu.pow 2).sub_const (64 * c ^ 2)).div_const (64 * c ^ 2) using 1; ring
  rw [hsq.deriv, quarticG2Gamma1_def, quarticG2Gamma2_def, quarticG2Gamma3_def]
  have hs2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hg2 : √(3 + 6 * c ^ 2 - c ^ 4) ^ 2 = 3 + 6 * c ^ 2 - c ^ 4 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg c])
  have hprod : (ξ - (c * √(1 - c ^ 2) - √(3 + 6 * c ^ 2 - c ^ 4)) / 2) *
      (ξ - c * √(1 - c ^ 2) / 2) * (ξ - (c * √(1 - c ^ 2) + √(3 + 6 * c ^ 2 - c ^ 4)) / 2) =
      (ξ - c * √(1 - c ^ 2) / 2) * (ξ ^ 2 - c * √(1 - c ^ 2) * ξ - (3 + 5 * c ^ 2) / 4) := by
    calc (ξ - (c * √(1 - c ^ 2) - √(3 + 6 * c ^ 2 - c ^ 4)) / 2) *
          (ξ - c * √(1 - c ^ 2) / 2) * (ξ - (c * √(1 - c ^ 2) + √(3 + 6 * c ^ 2 - c ^ 4)) / 2)
        = (ξ - c * √(1 - c ^ 2) / 2) * (ξ ^ 2 - c * √(1 - c ^ 2) * ξ +
            (c ^ 2 * √(1 - c ^ 2) ^ 2 - √(3 + 6 * c ^ 2 - c ^ 4) ^ 2) / 4) := by ring
      _ = (ξ - c * √(1 - c ^ 2) / 2) * (ξ ^ 2 - c * √(1 - c ^ 2) * ξ - (3 + 5 * c ^ 2) / 4) := by
            rw [hs2, hg2]; ring
  rw [hprod]; field_simp [hc]; ring

/-- Identity $\mathrm{td}(c, \xi) = 48(a_2(c, \xi, \eta) - a_0(c, \xi, \eta))$ along the $G^2$
curve family when $\cos\varphi \neq 0$. -/
theorem quarticG2Td_eq_coeff_sub {φ : ℝ} (hc : Real.cos φ ≠ 0) (ξ : ℝ) :
    quarticG2Td (Real.cos φ) ξ =
      48 * (quarticG1CoeffA2 (Real.cos φ) ξ (quarticG2Eta φ ξ) -
        quarticG1CoeffA0 (Real.cos φ) ξ (quarticG2Eta φ ξ)) := by
  rw [quarticG2Eta_def]; exact quarticG2Td_eq_coeff_sub_algebraic hc ξ

/-- For $0 \le \varphi \le \pi$ with $\cos\varphi \neq 0$, the third derivative at $t = 1$ of
`simplifiedRadialError (quarticG2Curve φ ξ)` equals `quarticG2Td (Real.cos φ) ξ`. -/
theorem deriv_three_simplifiedRadialError_quarticG2Curve_one {φ : ℝ}
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (hc : Real.cos φ ≠ 0) (ξ : ℝ) :
    deriv (deriv (deriv (simplifiedRadialError (quarticG2Curve φ ξ)))) 1 =
      quarticG2Td (Real.cos φ) ξ := by
  rw [quarticG2Curve_def,
    deriv_three_simplifiedRadialError_quarticG1Curve_one_of_g2 hφ₀ hφ₁
      (quarticG2_curvature_rel hc ξ),
    quarticG2Td_eq_coeff_sub hc]

/-- Value $\mathrm{td}(c, 0) = 12(1 - c^2)$ at $\xi = 0$. -/
@[simp, grind =] theorem quarticG2Td_zero (c : ℝ) :
    quarticG2Td c 0 = 12 * (1 - c ^ 2) := by
  rw [quarticG2Td_def]; ring

/-- Strict positivity $\mathrm{td}(c, 0) > 0$ for $-1 < c < 1$. -/
theorem quarticG2Td_zero_pos {c : ℝ} (hc₀ : -1 < c) (hc₁ : c < 1) :
    0 < quarticG2Td c 0 := by
  rw [quarticG2Td_zero]; nlinarith

/-- Derivative of $\xi \mapsto \mathrm{td}(c, \xi)$ at any $\xi \in \mathbb{R}$. -/
theorem hasDerivAt_quarticG2Td (c ξ : ℝ) :
    HasDerivAt (quarticG2Td c)
      (144 * √(1 - c ^ 2) * ξ ^ 2 / c + 96 * ξ - 12 * √(1 - c ^ 2) * (3 / c + c)) ξ := by
  have h3 : HasDerivAt (fun ζ : ℝ ↦ 48 * √(1 - c ^ 2) * ζ ^ 3 / c)
      (144 * √(1 - c ^ 2) * ξ ^ 2 / c) ξ := by
    convert ((hasDerivAt_pow 3 ξ).const_mul (48 * √(1 - c ^ 2))).div_const c using 1; ring
  have h2 : HasDerivAt (fun ζ : ℝ ↦ 48 * ζ ^ 2) (96 * ξ) ξ := by
    convert (hasDerivAt_pow 2 ξ).const_mul 48 using 1; ring
  have h1 : HasDerivAt (fun ζ : ℝ ↦ 12 * √(1 - c ^ 2) * (3 / c + c) * ζ)
      (12 * √(1 - c ^ 2) * (3 / c + c)) ξ := by
    convert (hasDerivAt_id' ξ).const_mul (12 * √(1 - c ^ 2) * (3 / c + c)) using 1; ring
  have hsum := ((h3.add h2).sub h1).add_const (12 * (1 - c ^ 2))
  convert hsum using 1
  ext ζ; rw [quarticG2Td_def]; rfl

/-- Factored formula
$\mathrm{td}'(c, \xi) = \frac{144}{c}\sqrt{1 - c^2}(\xi - \delta_1)(\xi - \delta_2)$ for
$0 < c < 1$. -/
theorem deriv_quarticG2Td {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) (ξ : ℝ) :
    deriv (quarticG2Td c) ξ =
      144 * √(1 - c ^ 2) / c * (ξ - quarticG2Delta1 c) * (ξ - quarticG2Delta2 c) := by
  rw [(hasDerivAt_quarticG2Td c ξ).deriv, quarticG2Delta1_def, quarticG2Delta2_def]
  have hs_pos : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hs2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hD_nn : 0 ≤ 9 - 2 * c ^ 2 - 3 * c ^ 4 := by
    have hc2 : c ^ 2 < 1 := by nlinarith
    have hc4 : c ^ 4 < 1 := by nlinarith
    linarith
  have hD2 : √(9 - 2 * c ^ 2 - 3 * c ^ 4) ^ 2 = 9 - 2 * c ^ 2 - 3 * c ^ 4 := Real.sq_sqrt hD_nn
  have hc_ne : c ≠ 0 := hc₀.ne'
  have hs_ne : √(1 - c ^ 2) ≠ 0 := hs_pos.ne'
  have hprod : (ξ - (-2 * c - √(9 - 2 * c ^ 2 - 3 * c ^ 4)) / (6 * √(1 - c ^ 2))) *
      (ξ - (-2 * c + √(9 - 2 * c ^ 2 - 3 * c ^ 4)) / (6 * √(1 - c ^ 2))) =
      ((6 * √(1 - c ^ 2) * ξ + 2 * c) ^ 2 - √(9 - 2 * c ^ 2 - 3 * c ^ 4) ^ 2) /
        (36 * √(1 - c ^ 2) ^ 2) := by field_simp [hs_ne]; ring
  have hprod' : (ξ - (-2 * c - √(9 - 2 * c ^ 2 - 3 * c ^ 4)) / (6 * √(1 - c ^ 2))) *
      (ξ - (-2 * c + √(9 - 2 * c ^ 2 - 3 * c ^ 4)) / (6 * √(1 - c ^ 2))) =
      ξ ^ 2 + 2 * c * ξ / (3 * √(1 - c ^ 2)) - (3 + c ^ 2) / 12 := by
    rw [hprod, hD2]
    have hexp : (6 * √(1 - c ^ 2) * ξ + 2 * c) ^ 2 =
        36 * √(1 - c ^ 2) ^ 2 * ξ ^ 2 + 24 * c * √(1 - c ^ 2) * ξ + 4 * c ^ 2 := by ring
    rw [hexp, hs2]
    have h1c2_ne : 1 - c ^ 2 ≠ 0 := by nlinarith
    field_simp [hs_ne, h1c2_ne]
    linear_combination 864 * c * ξ * hs2
  calc 144 * √(1 - c ^ 2) * ξ ^ 2 / c + 96 * ξ - 12 * √(1 - c ^ 2) * (3 / c + c)
      = 144 * √(1 - c ^ 2) / c *
          (ξ ^ 2 + 2 * c * ξ / (3 * √(1 - c ^ 2)) - (3 + c ^ 2) / 12) := by
          field_simp [hc_ne, hs_ne]; ring
    _ = 144 * √(1 - c ^ 2) / c *
          ((ξ - (-2 * c - √(9 - 2 * c ^ 2 - 3 * c ^ 4)) / (6 * √(1 - c ^ 2))) *
            (ξ - (-2 * c + √(9 - 2 * c ^ 2 - 3 * c ^ 4)) / (6 * √(1 - c ^ 2)))) := by
          rw [hprod']
    _ = 144 * √(1 - c ^ 2) / c *
          (ξ - (-2 * c - √(9 - 2 * c ^ 2 - 3 * c ^ 4)) / (6 * √(1 - c ^ 2))) *
          (ξ - (-2 * c + √(9 - 2 * c ^ 2 - 3 * c ^ 4)) / (6 * √(1 - c ^ 2))) := by ring

/-- Slope $\mathrm{td}'(c, 0) = -\frac{12}{c}\sqrt{1 - c^2}(3 + c^2)$ at $\xi = 0$ for
$c \neq 0$. -/
theorem deriv_quarticG2Td_zero {c : ℝ} (hc : c ≠ 0) :
    deriv (quarticG2Td c) 0 = -12 * √(1 - c ^ 2) * (3 + c ^ 2) / c := by
  rw [(hasDerivAt_quarticG2Td c 0).deriv]; field_simp [hc]; ring

/-- Strict negativity $\mathrm{td}'(c, 0) < 0$ for $0 < c < 1$. -/
theorem deriv_quarticG2Td_zero_neg {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    deriv (quarticG2Td c) 0 < 0 := by
  rw [deriv_quarticG2Td_zero hc₀.ne']
  have hs_pos : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  exact div_neg_of_neg_of_pos (by nlinarith) hc₀

lemma two_add_gt_sqrt_prod {c : ℝ} (hc : -1 ≤ c) :
    √(1 + c) * √(3 + c) < 2 + c := by
  have h1 : 0 ≤ 1 + c := by linarith
  have h3 : 0 ≤ 3 + c := by linarith
  have hsq : (√(1 + c) * √(3 + c)) ^ 2 < (2 + c) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h3]; linarith
  nlinarith [mul_nonneg (Real.sqrt_nonneg (1 + c)) (Real.sqrt_nonneg (3 + c))]

lemma sqrt_three_add_four_mul_eq {c : ℝ} (hc : -1 ≤ c) :
    √(3 + 4 * c + c ^ 2) = √(1 + c) * √(3 + c) := by
  have hfac : 3 + 4 * c + c ^ 2 = (1 + c) * (3 + c) := by ring
  rw [hfac, Real.sqrt_mul (by linarith)]

lemma sqrt_radicand_beta_sub_eq {c : ℝ} (hc₁ : c ≤ 1) :
    √(3 - 8 * c + 6 * c ^ 2 - c ^ 4) = (1 - c) * √(1 - c) * √(3 + c) := by
  have h1 : 0 ≤ 1 - c := by linarith
  have hfac : 3 - 8 * c + 6 * c ^ 2 - c ^ 4 = ((1 - c) ^ 2 * (1 - c)) * (3 + c) := by ring
  rw [hfac, Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1]

lemma sqrt_one_sub_sq_eq {c : ℝ} (hc₁ : c ≤ 1) :
    √(1 - c ^ 2) = √(1 - c) * √(1 + c) := by
  have hfac : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
  rw [hfac, Real.sqrt_mul (by linarith)]

private lemma alpha_prod_at_beta3 {c : ℝ} (hc₀ : -1 ≤ c) (hc₁ : c ≤ 1) :
    (quarticG2Beta3 c - quarticG2Alpha1 c) * (quarticG2Beta3 c - quarticG2Alpha2 c) =
      -c * (1 - c) ^ 2 * (2 + c - √(1 + c) * √(3 + c)) := by
  have hap := quarticG2_alpha_prod_eq hc₀ hc₁ (quarticG2Beta3 c)
  have hb := quarticG2_beta_prod_23_eq hc₀ hc₁ (quarticG2Beta3 c)
  rw [sub_self, mul_zero] at hb
  have hlin : (quarticG2Beta3 c - quarticG2Alpha1 c) * (quarticG2Beta3 c - quarticG2Alpha2 c) =
      2 * c * √(1 - c ^ 2) * quarticG2Beta3 c - 2 * c * (1 - c) := by linarith
  rw [hlin, quarticG2Beta3_def, sqrt_one_sub_sq_eq hc₁, sqrt_radicand_beta_sub_eq hc₁]
  have h1m : √(1 - c) ^ 2 = 1 - c := Real.sq_sqrt (by linarith)
  have h1p : √(1 + c) ^ 2 = 1 + c := Real.sq_sqrt (by linarith)
  calc 2 * c * (√(1 - c) * √(1 + c)) *
          ((c * (√(1 - c) * √(1 + c)) + (1 - c) * √(1 - c) * √(3 + c)) / 2) - 2 * c * (1 - c)
      = c ^ 2 * √(1 - c) ^ 2 * √(1 + c) ^ 2 +
          c * (1 - c) * √(1 - c) ^ 2 * (√(1 + c) * √(3 + c)) - 2 * c * (1 - c) := by ring
    _ = -c * (1 - c) ^ 2 * (2 + c - √(1 + c) * √(3 + c)) := by rw [h1m, h1p]; ring

lemma quarticG2_coeffA2_at_beta3 {c : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ 1) :
    quarticG1CoeffA2 c (quarticG2Beta3 c) ((3 - 4 * quarticG2Beta3 c ^ 2) / (3 * c)) =
      (1 / 4) * (1 - c) ^ 4 * (2 + c - √(1 + c) * √(3 + c)) ^ 2 := by
  have hc_ge : -1 ≤ c := by linarith
  have hc_ne : c ≠ 0 := hc₀.ne'
  rw [quarticG2_coeffA2_eq hc_ge hc₁ hc_ne]
  have hprod : (quarticG2Beta3 c - quarticG2Alpha1 c) ^ 2 *
      (quarticG2Beta3 c - quarticG2Alpha2 c) ^ 2 =
      ((quarticG2Beta3 c - quarticG2Alpha1 c) * (quarticG2Beta3 c - quarticG2Alpha2 c)) ^ 2 := by
    ring
  rw [mul_assoc 16, hprod, alpha_prod_at_beta3 hc_ge hc₁]
  field_simp [hc_ne]; ring

lemma quarticG2_coeffA0_at_beta3 {c : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ 1) :
    quarticG1CoeffA0 c (quarticG2Beta3 c) ((3 - 4 * quarticG2Beta3 c ^ 2) / (3 * c)) = 0 := by
  rw [quarticG2_coeffA0_eq (by linarith) hc₁ hc₀.ne', sub_self, mul_zero, zero_mul, zero_div]

/-- Exact evaluation $\mathrm{td}(c, \beta_3(c)) = 12(1 - c)^4(2 + c - \sqrt{1 + c}\sqrt{3 + c})^2$
for $0 < c \le 1$. -/
theorem quarticG2Td_beta3 {c : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ 1) :
    quarticG2Td c (quarticG2Beta3 c) =
      12 * (1 - c) ^ 4 * (2 + c - √(1 + c) * √(3 + c)) ^ 2 := by
  rw [quarticG2Td_eq_coeff_sub_algebraic hc₀.ne', quarticG2_coeffA2_at_beta3 hc₀ hc₁,
    quarticG2_coeffA0_at_beta3 hc₀ hc₁]
  ring

/-- Strict positivity $\mathrm{td}(c, \beta_3(c)) > 0$ for $0 < c < 1$. -/
theorem quarticG2Td_beta3_pos {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    0 < quarticG2Td c (quarticG2Beta3 c) := by
  rw [quarticG2Td_beta3 hc₀ hc₁.le]
  have h1 : 0 < 1 - c := sub_pos.mpr hc₁
  have h2 : 0 < 2 + c - √(1 + c) * √(3 + c) := sub_pos.mpr (two_add_gt_sqrt_prod (by linarith))
  positivity

/-- Exact rationalized formula for $\mathrm{td}(c, \delta_2(c))$ when $0 < c < 1$. -/
theorem quarticG2Td_delta2 {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    quarticG2Td c (quarticG2Delta2 c) =
      -(48 * (1 - c ^ 2) ^ 3 * (27 - 18 * c ^ 2 - c ^ 4)) /
        (c * (8 * c * (27 * (1 - c ^ 2) ^ 2 + 22 * c ^ 2 - 18 * c ^ 4) +
          4 * (9 - 2 * c ^ 2 - 3 * c ^ 4) * √(9 - 2 * c ^ 2 - 3 * c ^ 4))) := by
  set D : ℝ := 9 - 2 * c ^ 2 - 3 * c ^ 4
  have hc2 : c ^ 2 < 1 := by nlinarith
  have hc4 : c ^ 4 < 1 := by nlinarith
  have h1c2 : 0 < 1 - c ^ 2 := by linarith
  have hD_pos : 0 < D := by linarith
  have hs_pos : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr h1c2
  have hs2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1c2.le
  have hD2 : √D ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hbr_pos : 0 < 27 * (1 - c ^ 2) ^ 2 + 22 * c ^ 2 - 18 * c ^ 4 := by
    have hid : 27 * (1 - c ^ 2) ^ 2 + 22 * c ^ 2 - 18 * c ^ 4 =
        27 * (1 - c ^ 2) ^ 2 + 4 * c ^ 2 + 18 * c ^ 2 * (1 - c ^ 2) := by ring
    rw [hid]; positivity
  have hden_pos : 0 < 8 * c * (27 * (1 - c ^ 2) ^ 2 + 22 * c ^ 2 - 18 * c ^ 4) + 4 * D * √D := by
    have hD_sqrt_pos : 0 < √D := Real.sqrt_pos.mpr hD_pos
    positivity
  have hstep1 : 9 * c * (1 - c ^ 2) * quarticG2Td c (quarticG2Delta2 c) =
      8 * c * (27 * (1 - c ^ 2) ^ 2 + 22 * c ^ 2 - 18 * c ^ 4) - 4 * D * √D := by
    rw [quarticG2Td_def, quarticG2Delta2_def]
    change 9 * c * (1 - c ^ 2) *
        (48 * √(1 - c ^ 2) * ((-2 * c + √D) / (6 * √(1 - c ^ 2))) ^ 3 / c +
          48 * ((-2 * c + √D) / (6 * √(1 - c ^ 2))) ^ 2 -
          12 * √(1 - c ^ 2) * (3 / c + c) * ((-2 * c + √D) / (6 * √(1 - c ^ 2))) +
          12 * (1 - c ^ 2)) = _
    have hc_ne : c ≠ 0 := hc₀.ne'
    have hs_ne : √(1 - c ^ 2) ≠ 0 := hs_pos.ne'
    have h1c2_ne : 1 - c ^ 2 ≠ 0 := h1c2.ne'
    have hpow2 : ((-2 * c + √D) / (6 * √(1 - c ^ 2))) ^ 2 =
        (4 * c ^ 2 - 4 * c * √D + D) / (36 * (1 - c ^ 2)) := by
      have hnum2 : (-2 * c + √D) ^ 2 = 4 * c ^ 2 - 4 * c * √D + D := by
        calc (-2 * c + √D) ^ 2 = 4 * c ^ 2 - 4 * c * √D + √D ^ 2 := by ring
          _ = 4 * c ^ 2 - 4 * c * √D + D := by rw [hD2]
      have hden2 : (6 * √(1 - c ^ 2)) ^ 2 = 36 * (1 - c ^ 2) := by
        rw [mul_pow, hs2]; ring
      rw [div_pow, hnum2, hden2]
    have hpow3 : ((-2 * c + √D) / (6 * √(1 - c ^ 2))) ^ 3 =
        ((-8 * c ^ 3 - 6 * c * D) + (12 * c ^ 2 + D) * √D) /
          (216 * (1 - c ^ 2) * √(1 - c ^ 2)) := by
      rw [div_pow]
      have hden3 : (6 * √(1 - c ^ 2)) ^ 3 = 216 * (1 - c ^ 2) * √(1 - c ^ 2) := by
        calc (6 * √(1 - c ^ 2)) ^ 3 = 216 * √(1 - c ^ 2) ^ 2 * √(1 - c ^ 2) := by ring
          _ = 216 * (1 - c ^ 2) * √(1 - c ^ 2) := by rw [hs2]
      have hnum3 : (-2 * c + √D) ^ 3 = (-8 * c ^ 3 - 6 * c * D) + (12 * c ^ 2 + D) * √D := by
        calc (-2 * c + √D) ^ 3 =
              (-8 * c ^ 3 - 6 * c * √D ^ 2) + (12 * c ^ 2 + √D ^ 2) * √D := by ring
          _ = (-8 * c ^ 3 - 6 * c * D) + (12 * c ^ 2 + D) * √D := by rw [hD2]
      rw [hden3, hnum3]
    rw [hpow3, hpow2]; field_simp [hc_ne, hs_ne, h1c2_ne]; dsimp [D]; ring
  have hstep2 :
      (8 * c * (27 * (1 - c ^ 2) ^ 2 + 22 * c ^ 2 - 18 * c ^ 4) - 4 * D * √D) *
        (8 * c * (27 * (1 - c ^ 2) ^ 2 + 22 * c ^ 2 - 18 * c ^ 4) + 4 * D * √D) =
      -432 * (1 - c ^ 2) ^ 4 * (27 - 18 * c ^ 2 - c ^ 4) := by
    calc (8 * c * (27 * (1 - c ^ 2) ^ 2 + 22 * c ^ 2 - 18 * c ^ 4) - 4 * D * √D) *
          (8 * c * (27 * (1 - c ^ 2) ^ 2 + 22 * c ^ 2 - 18 * c ^ 4) + 4 * D * √D)
        = (8 * c * (27 * (1 - c ^ 2) ^ 2 + 22 * c ^ 2 - 18 * c ^ 4)) ^ 2 -
            16 * D ^ 2 * √D ^ 2 := by ring
      _ = -432 * (1 - c ^ 2) ^ 4 * (27 - 18 * c ^ 2 - c ^ 4) := by rw [hD2]; dsimp [D]; ring
  have hfull_den_ne : c * (8 * c * (27 * (1 - c ^ 2) ^ 2 + 22 * c ^ 2 - 18 * c ^ 4) +
      4 * D * √D) ≠ 0 := mul_ne_zero hc₀.ne' hden_pos.ne'
  refine (eq_div_iff hfull_den_ne).mpr ?_
  have hmul : 9 * (1 - c ^ 2) * (quarticG2Td c (quarticG2Delta2 c) *
      (c * (8 * c * (27 * (1 - c ^ 2) ^ 2 + 22 * c ^ 2 - 18 * c ^ 4) + 4 * D * √D))) =
      9 * (1 - c ^ 2) * (-(48 * (1 - c ^ 2) ^ 3 * (27 - 18 * c ^ 2 - c ^ 4))) := by
    calc 9 * (1 - c ^ 2) * (quarticG2Td c (quarticG2Delta2 c) *
          (c * (8 * c * (27 * (1 - c ^ 2) ^ 2 + 22 * c ^ 2 - 18 * c ^ 4) + 4 * D * √D)))
        = (9 * c * (1 - c ^ 2) * quarticG2Td c (quarticG2Delta2 c)) *
            (8 * c * (27 * (1 - c ^ 2) ^ 2 + 22 * c ^ 2 - 18 * c ^ 4) + 4 * D * √D) := by ring
      _ = -432 * (1 - c ^ 2) ^ 4 * (27 - 18 * c ^ 2 - c ^ 4) := by rw [hstep1, hstep2]
      _ = 9 * (1 - c ^ 2) * (-(48 * (1 - c ^ 2) ^ 3 * (27 - 18 * c ^ 2 - c ^ 4))) := by ring
  exact mul_left_cancel₀ (by positivity : (9 : ℝ) * (1 - c ^ 2) ≠ 0) hmul

/-- Strict negativity $\mathrm{td}(c, \delta_2(c)) < 0$ for $0 < c < 1$. -/
theorem quarticG2Td_delta2_neg {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    quarticG2Td c (quarticG2Delta2 c) < 0 := by
  rw [quarticG2Td_delta2 hc₀ hc₁]
  have hc2 : c ^ 2 < 1 := by nlinarith
  have hc4 : c ^ 4 < 1 := by nlinarith
  have h1c2 : 0 < 1 - c ^ 2 := by linarith
  have h27 : 0 < 27 - 18 * c ^ 2 - c ^ 4 := by linarith
  have hD : 0 < 9 - 2 * c ^ 2 - 3 * c ^ 4 := by linarith
  have hbr : 0 < 27 * (1 - c ^ 2) ^ 2 + 22 * c ^ 2 - 18 * c ^ 4 := by
    have hid : 27 * (1 - c ^ 2) ^ 2 + 22 * c ^ 2 - 18 * c ^ 4 =
        27 * (1 - c ^ 2) ^ 2 + 4 * c ^ 2 + 18 * c ^ 2 * (1 - c ^ 2) := by ring
    rw [hid]; positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)

/-- Nonpositivity $\alpha_1(c) \le 0$ for all $c \in \mathbb{R}$ (strict for $-1 < c < 1$). -/
theorem quarticG2Alpha1_nonpos (c : ℝ) : quarticG2Alpha1 c ≤ 0 := by
  rw [quarticG2Alpha1_def]
  have hsum : 0 ≤ √(3 + c ^ 2) + c := by
    have hsq : c ^ 2 < √(3 + c ^ 2) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; linarith
    nlinarith [Real.sqrt_nonneg (3 + c ^ 2)]
  linarith [mul_nonneg (Real.sqrt_nonneg (1 - c ^ 2)) hsum]

/-- Strict negativity $\alpha_1(c) < 0$ for $-1 < c < 1$. -/
theorem quarticG2Alpha1_neg {c : ℝ} (hc₀ : -1 < c) (hc₁ : c < 1) : quarticG2Alpha1 c < 0 := by
  rw [quarticG2Alpha1_def]
  have hs : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hsum : 0 < √(3 + c ^ 2) + c := by
    have hsq : c ^ 2 < √(3 + c ^ 2) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; linarith
    nlinarith [Real.sqrt_nonneg (3 + c ^ 2)]
  linarith [mul_pos hs hsum]

/-- Strict negativity $\beta_1(c) < 0$ for $0 \le c \le 1$. -/
theorem quarticG2Beta1_neg {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) : quarticG2Beta1 c < 0 := by
  rw [quarticG2Beta1_def]
  have hlt : (c * √(1 - c ^ 2)) ^ 2 < 3 + 8 * c + 6 * c ^ 2 - c ^ 4 := by
    rw [mul_pow, Real.sq_sqrt (by nlinarith)]; nlinarith
  have hle : c * √(1 - c ^ 2) < √(3 + 8 * c + 6 * c ^ 2 - c ^ 4) := by
    rw [← Real.sqrt_sq (mul_nonneg hc₀ (Real.sqrt_nonneg _))]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  linarith

/-- Strict negativity $\gamma_1(c) < 0$ for $0 \le c \le 1$. -/
theorem quarticG2Gamma1_neg {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) : quarticG2Gamma1 c < 0 := by
  rw [quarticG2Gamma1_def]
  have hlt : (c * √(1 - c ^ 2)) ^ 2 < 3 + 6 * c ^ 2 - c ^ 4 := by
    rw [mul_pow, Real.sq_sqrt (by nlinarith)]; nlinarith
  have hle : c * √(1 - c ^ 2) < √(3 + 6 * c ^ 2 - c ^ 4) := by
    rw [← Real.sqrt_sq (mul_nonneg hc₀ (Real.sqrt_nonneg _))]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  linarith

/-- Strict negativity $\delta_1(c) < 0$ for $0 \le c < 1$. -/
theorem quarticG2Delta1_neg {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) : quarticG2Delta1 c < 0 := by
  rw [quarticG2Delta1_def]
  have hc2 : c ^ 2 < 1 := by nlinarith
  have hc4 : c ^ 4 < 1 := by nlinarith
  have hs : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hD : 0 < √(9 - 2 * c ^ 2 - 3 * c ^ 4) := Real.sqrt_pos.mpr (by linarith)
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Strict inequality $\gamma_2(c) < \delta_2(c)$ for $0 \le c < 1$. -/
theorem quarticG2Gamma2_lt_delta2 {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    quarticG2Gamma2 c < quarticG2Delta2 c := by
  rw [quarticG2Gamma2_def, quarticG2Delta2_def]
  have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
  have hs : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr h1c2
  have hs2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1c2.le
  have h5 : 0 ≤ c * (5 - 3 * c ^ 2) := mul_nonneg hc₀ (by nlinarith)
  have hD_gt : (c * (5 - 3 * c ^ 2)) ^ 2 < 9 - 2 * c ^ 2 - 3 * c ^ 4 := by
    have hid : 9 - 2 * c ^ 2 - 3 * c ^ 4 - (c * (5 - 3 * c ^ 2)) ^ 2 = 9 * (1 - c ^ 2) ^ 3 := by
      ring
    linarith [pow_pos h1c2 3]
  have hsqrt_gt : c * (5 - 3 * c ^ 2) < √(9 - 2 * c ^ 2 - 3 * c ^ 4) := by
    rw [← Real.sqrt_sq h5]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hD_gt
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  have hlhs : c * √(1 - c ^ 2) * (6 * √(1 - c ^ 2)) = 6 * c * (1 - c ^ 2) := by
    calc c * √(1 - c ^ 2) * (6 * √(1 - c ^ 2)) = 6 * c * √(1 - c ^ 2) ^ 2 := by ring
      _ = 6 * c * (1 - c ^ 2) := by rw [hs2]
  rw [hlhs]; linarith

/-- Strict inequality $\delta_2(c) < \beta_3(c)$ for $0 \le c < 1$. -/
theorem quarticG2Delta2_lt_beta3 {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    quarticG2Delta2 c < quarticG2Beta3 c := by
  rw [quarticG2Delta2_def, quarticG2Beta3_def]
  have h1c : 0 < 1 - c := sub_pos.mpr hc₁
  have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
  have hs : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr h1c2
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have hprod : (c * √(1 - c ^ 2) + √(3 - 8 * c + 6 * c ^ 2 - c ^ 4)) * (6 * √(1 - c ^ 2)) =
      6 * c * (1 - c ^ 2) + 6 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2) := by
    rw [sqrt_radicand_beta_sub_eq hc₁.le, sqrt_one_sub_sq_eq hc₁.le,
      sqrt_three_add_four_mul_eq (by linarith)]
    have hsq1m : √(1 - c) ^ 2 = 1 - c := Real.sq_sqrt h1c.le
    have hsq1p : √(1 + c) ^ 2 = 1 + c := Real.sq_sqrt (by linarith)
    calc (c * (√(1 - c) * √(1 + c)) + (1 - c) * √(1 - c) * √(3 + c)) *
          (6 * (√(1 - c) * √(1 + c)))
        = 6 * c * √(1 - c) ^ 2 * √(1 + c) ^ 2 +
            6 * (1 - c) * √(1 - c) ^ 2 * (√(1 + c) * √(3 + c)) := by ring
      _ = 6 * c * (1 - c ^ 2) + 6 * (1 - c) ^ 2 * (√(1 + c) * √(3 + c)) := by
            rw [hsq1m, hsq1p]; ring
  rw [hprod]
  let P : ℝ := c * (5 - 3 * c ^ 2)
  let Q : ℝ := 3 * (1 - c) ^ 2 * √(3 + 4 * c + c ^ 2)
  have h5_nn : 0 ≤ 5 - 3 * c ^ 2 := by nlinarith
  have hP_nn : 0 ≤ P := mul_nonneg hc₀ h5_nn
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  have hrad_ge : 1 + c ≤ √(3 + 4 * c + c ^ 2) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + c)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hrad_sq : √(3 + 4 * c + c ^ 2) ^ 2 = 3 + 4 * c + c ^ 2 := Real.sq_sqrt (by positivity)
  have hkey : 9 * (1 - c ^ 2) ^ 3 < 2 * P * Q + Q ^ 2 := by
    have hQ2 : Q ^ 2 = 9 * (1 - c) ^ 4 * (3 + 4 * c + c ^ 2) := by
      dsimp [Q]; rw [mul_pow, hrad_sq]; ring
    have hPQ_ge : 6 * c * (5 - 3 * c ^ 2) * (1 - c) ^ 2 * (1 + c) ≤ 2 * P * Q := by
      have hfac_nn : 0 ≤ 6 * c * (5 - 3 * c ^ 2) * (1 - c) ^ 2 :=
        mul_nonneg (mul_nonneg (by positivity) h5_nn) (sq_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left hrad_ge hfac_nn
      dsimp [P, Q]; linarith
    have hpoly : 9 * (1 - c ^ 2) ^ 3 <
        6 * c * (5 - 3 * c ^ 2) * (1 - c) ^ 2 * (1 + c) +
          9 * (1 - c) ^ 4 * (3 + 4 * c + c ^ 2) := by
      have hid : 6 * c * (5 - 3 * c ^ 2) * (1 - c) ^ 2 * (1 + c) +
          9 * (1 - c) ^ 4 * (3 + 4 * c + c ^ 2) - 9 * (1 - c ^ 2) ^ 3 =
          3 * (1 - c) ^ 2 * (1 + c) * (6 * (c - 2 / 3) ^ 2 + 10 / 3) := by ring
      have hpos : 0 < 3 * (1 - c) ^ 2 * (1 + c) * (6 * (c - 2 / 3) ^ 2 + 10 / 3) := by positivity
      linarith
    linarith
  have hsq_gt : 9 - 2 * c ^ 2 - 3 * c ^ 4 < (P + Q) ^ 2 := by
    have hid : 9 - 2 * c ^ 2 - 3 * c ^ 4 - P ^ 2 = 9 * (1 - c ^ 2) ^ 3 := by dsimp [P]; ring
    nlinarith
  have hD_nn : 0 ≤ 9 - 2 * c ^ 2 - 3 * c ^ 4 := by
    have hc4 : c ^ 4 < 1 := by nlinarith
    linarith
  have hsqrt_lt : √(9 - 2 * c ^ 2 - 3 * c ^ 4) < P + Q := by
    rw [← Real.sqrt_sq (add_nonneg hP_nn hQ_pos.le)]
    exact Real.sqrt_lt_sqrt hD_nn hsq_gt
  dsimp [P, Q] at hsqrt_lt; linarith

private lemma beta3_alpha2_sq_diff {c : ℝ} (hc₀ : 0 ≤ c) :
    (√(1 + c) * √(3 + c ^ 2)) ^ 2 -
      (2 * c * √(1 + c) + (1 - c) * √(3 + c)) ^ 2 =
      4 * c * (1 - c) * (2 + c - √(1 + c) * √(3 + c)) := by
  have h1 : √(1 + c) ^ 2 = 1 + c := Real.sq_sqrt (by linarith)
  have h3 : √(3 + c) ^ 2 = 3 + c := Real.sq_sqrt (by linarith)
  have h3c2 : √(3 + c ^ 2) ^ 2 = 3 + c ^ 2 := Real.sq_sqrt (by positivity)
  calc (√(1 + c) * √(3 + c ^ 2)) ^ 2 - (2 * c * √(1 + c) + (1 - c) * √(3 + c)) ^ 2
      = √(1 + c) ^ 2 * √(3 + c ^ 2) ^ 2 - 4 * c ^ 2 * √(1 + c) ^ 2 -
          (1 - c) ^ 2 * √(3 + c) ^ 2 - 4 * c * (1 - c) * (√(1 + c) * √(3 + c)) := by ring
    _ = 4 * c * (1 - c) * (2 + c - √(1 + c) * √(3 + c)) := by rw [h1, h3, h3c2]; ring

/-- Inequality $\beta_3(c) \le \alpha_2(c)$ for $0 \le c \le 1$ (strict for $0 < c < 1$). -/
theorem quarticG2Beta3_le_alpha2 {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    quarticG2Beta3 c ≤ quarticG2Alpha2 c := by
  rw [quarticG2Beta3_def, quarticG2Alpha2_def,
    sqrt_radicand_beta_sub_eq hc₁, sqrt_one_sub_sq_eq hc₁]
  suffices h : 2 * c * √(1 + c) + (1 - c) * √(3 + c) ≤ √(1 + c) * √(3 + c ^ 2) by
    have hmul := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (1 - c))
    linarith
  have hlhs_nn : 0 ≤ 2 * c * √(1 + c) + (1 - c) * √(3 + c) :=
    add_nonneg (by positivity) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hrhs_nn : 0 ≤ √(1 + c) * √(3 + c ^ 2) := by positivity
  have hsq_le : (2 * c * √(1 + c) + (1 - c) * √(3 + c)) ^ 2 ≤
      (√(1 + c) * √(3 + c ^ 2)) ^ 2 := by
    have hid := beta3_alpha2_sq_diff hc₀
    have hpos : 0 ≤ 4 * c * (1 - c) * (2 + c - √(1 + c) * √(3 + c)) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith))
        (sub_nonneg.mpr (two_add_gt_sqrt_prod (by linarith)).le)
    linarith
  nlinarith

/-- Strict inequality $\beta_3(c) < \alpha_2(c)$ for $0 < c < 1$. -/
theorem quarticG2Beta3_lt_alpha2 {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    quarticG2Beta3 c < quarticG2Alpha2 c := by
  rw [quarticG2Beta3_def, quarticG2Alpha2_def,
    sqrt_radicand_beta_sub_eq hc₁.le, sqrt_one_sub_sq_eq hc₁.le]
  have hs1m : 0 < √(1 - c) := Real.sqrt_pos.mpr (by linarith)
  suffices h : 2 * c * √(1 + c) + (1 - c) * √(3 + c) < √(1 + c) * √(3 + c ^ 2) by
    have hmul := mul_lt_mul_of_pos_left h hs1m
    linarith
  have hlhs_nn : 0 ≤ 2 * c * √(1 + c) + (1 - c) * √(3 + c) := by positivity
  have hrhs_nn : 0 ≤ √(1 + c) * √(3 + c ^ 2) := by positivity
  have hsq_lt : (2 * c * √(1 + c) + (1 - c) * √(3 + c)) ^ 2 <
      (√(1 + c) * √(3 + c ^ 2)) ^ 2 := by
    have hid := beta3_alpha2_sq_diff hc₀.le
    have hpos : 0 < 4 * c * (1 - c) * (2 + c - √(1 + c) * √(3 + c)) :=
      mul_pos (mul_pos (by positivity) (by linarith))
        (sub_pos.mpr (two_add_gt_sqrt_prod (by linarith)))
    linarith
  nlinarith

/-- Complete ordering $\beta_2 \le \gamma_2 \le \delta_2 \le \beta_3 \le \alpha_2 \le \gamma_3 \le
\beta_4$ of the characteristic parameters on $0 \le c < 1$. -/
theorem quarticG2_root_chain_le {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    quarticG2Beta2 c ≤ quarticG2Gamma2 c ∧
      quarticG2Gamma2 c ≤ quarticG2Delta2 c ∧
      quarticG2Delta2 c ≤ quarticG2Beta3 c ∧
      quarticG2Beta3 c ≤ quarticG2Alpha2 c ∧
      quarticG2Alpha2 c ≤ quarticG2Gamma3 c ∧
      quarticG2Gamma3 c ≤ quarticG2Beta4 c := by
  refine ⟨?_, (quarticG2Gamma2_lt_delta2 hc₀ hc₁).le, (quarticG2Delta2_lt_beta3 hc₀ hc₁).le,
    quarticG2Beta3_le_alpha2 hc₀ hc₁.le, ?_, ?_⟩
  · rw [quarticG2Beta2_def, quarticG2Gamma2_def]
    linarith [Real.sqrt_nonneg (3 - 8 * c + 6 * c ^ 2 - c ^ 4)]
  · rw [quarticG2Alpha2_def, quarticG2Gamma3_def]
    have hprod : √(1 - c ^ 2) * √(3 + c ^ 2) ≤ √(3 + 6 * c ^ 2 - c ^ 4) := by
      rw [← Real.sqrt_mul (by nlinarith)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c])
    have hc_s : 0 ≤ c * √(1 - c ^ 2) := mul_nonneg hc₀ (Real.sqrt_nonneg _)
    linarith
  · rw [quarticG2Gamma3_def, quarticG2Beta4_def]
    have hrad : √(3 + 6 * c ^ 2 - c ^ 4) ≤ √(3 + 8 * c + 6 * c ^ 2 - c ^ 4) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith

/-- For $-1 \le c \le 1$, $\beta_2(c) \ge 0$ if and only if $c \ge 3 / 5$. -/
theorem quarticG2Beta2_nonneg_iff {c : ℝ} (hc₀ : -1 ≤ c) (hc₁ : c ≤ 1) :
    0 ≤ quarticG2Beta2 c ↔ 3 / 5 ≤ c := by
  rw [quarticG2Beta2_def]
  have hrad_nn : 0 ≤ 3 - 8 * c + 6 * c ^ 2 - c ^ 4 := by
    rw [radicand_beta_sub_eq]; exact mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
  constructor
  · intro h
    have hge : √(3 - 8 * c + 6 * c ^ 2 - c ^ 4) ≤ c * √(1 - c ^ 2) := by linarith
    have hc_nn : 0 ≤ c := by
      by_contra hneg
      have hle0 : c * √(1 - c ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
      have hpos : 0 < 3 - 8 * c + 6 * c ^ 2 - c ^ 4 := by
        rw [radicand_beta_sub_eq]; exact mul_pos (pow_pos (by linarith) 3) (by linarith)
      linarith [Real.sqrt_pos.mpr hpos]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
    rw [Real.sq_sqrt hrad_nn, mul_pow, Real.sq_sqrt (by nlinarith)] at hsq
    have hfac : (1 - c) * (3 - 5 * c) ≤ 0 := by linarith
    rcases eq_or_lt_of_le hc₁ with rfl | hlt
    · norm_num
    · have h1 : 0 < 1 - c := sub_pos.mpr hlt
      by_contra h5; nlinarith
  · intro hc35
    have hc_nn : 0 ≤ c := by linarith
    have hsq : 3 - 8 * c + 6 * c ^ 2 - c ^ 4 ≤ (c * √(1 - c ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith)]
      have hfac : (1 - c) * (3 - 5 * c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    have hle : √(3 - 8 * c + 6 * c ^ 2 - c ^ 4) ≤ c * √(1 - c ^ 2) := by
      rw [← Real.sqrt_sq (mul_nonneg hc_nn (Real.sqrt_nonneg _))]
      exact Real.sqrt_le_sqrt hsq
    linarith

/-- Strict monotonicity of $\mathrm{td}(c, \cdot)$ on $[\delta_2(c), \infty)$ for $0 < c < 1$. -/
theorem strictMonoOn_quarticG2Td_Ici {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    StrictMonoOn (quarticG2Td c) (Ici (quarticG2Delta2 c)) := by
  have hcont : ContinuousOn (quarticG2Td c) (Ici (quarticG2Delta2 c)) := by
    rw [funext (quarticG2Td_def c)]; fun_prop
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont fun ξ hξ ↦ ?_
  rw [interior_Ici] at hξ; rw [deriv_quarticG2Td hc₀ hc₁ ξ]
  have hs : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hd1_lt : quarticG2Delta1 c < quarticG2Delta2 c :=
    (quarticG2Delta1_neg hc₀.le hc₁).trans
      (lt_of_le_of_lt (by rw [quarticG2Gamma2_def]; positivity)
        (quarticG2Gamma2_lt_delta2 hc₀.le hc₁))
  have hf1 : 0 < ξ - quarticG2Delta1 c := by linarith [mem_Ioi.mp hξ]
  have hf2 : 0 < ξ - quarticG2Delta2 c := sub_pos.mpr (mem_Ioi.mp hξ)
  positivity

/-- Strict antitone property of the $G^2$ leading coefficient $a_2$ on $[0, \alpha_2(c)]$. -/
theorem quarticG2_coeffA2_strictAnti {c ξ₁ ξ₂ : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hξ₁ : 0 ≤ ξ₁) (hlt : ξ₁ < ξ₂) (hξ₂ : ξ₂ ≤ quarticG2Alpha2 c) :
    quarticG1CoeffA2 c ξ₂ ((3 - 4 * ξ₂ ^ 2) / (3 * c)) <
      quarticG1CoeffA2 c ξ₁ ((3 - 4 * ξ₁ ^ 2) / (3 * c)) := by
  have hs_pos : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hp1 := quarticG2_alpha_prod_eq (by linarith) hc₁.le ξ₁
  have hp2 := quarticG2_alpha_prod_eq (by linarith) hc₁.le ξ₂
  have hquad_lt : (ξ₂ - quarticG2Alpha1 c) * (quarticG2Alpha2 c - ξ₂) <
      (ξ₁ - quarticG2Alpha1 c) * (quarticG2Alpha2 c - ξ₁) := by
    have he2 : (ξ₂ - quarticG2Alpha1 c) * (quarticG2Alpha2 c - ξ₂) =
        3 * (1 - c ^ 2) / 4 - c * √(1 - c ^ 2) * ξ₂ - ξ₂ ^ 2 := by linarith
    have he1 : (ξ₁ - quarticG2Alpha1 c) * (quarticG2Alpha2 c - ξ₁) =
        3 * (1 - c ^ 2) / 4 - c * √(1 - c ^ 2) * ξ₁ - ξ₁ ^ 2 := by linarith
    rw [he2, he1]
    have hcs : c * √(1 - c ^ 2) * ξ₁ < c * √(1 - c ^ 2) * ξ₂ :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    nlinarith
  have hquad_nn : 0 ≤ (ξ₂ - quarticG2Alpha1 c) * (quarticG2Alpha2 c - ξ₂) :=
    mul_nonneg (by linarith [quarticG2Alpha1_neg (by linarith) hc₁]) (sub_nonneg.mpr hξ₂)
  rw [quarticG2_coeffA2_eq (by linarith) hc₁.le hc₀.ne',
    quarticG2_coeffA2_eq (by linarith) hc₁.le hc₀.ne']
  have heq : ∀ ζ : ℝ, 16 * (ζ - quarticG2Alpha1 c) ^ 2 * (ζ - quarticG2Alpha2 c) ^ 2 =
      16 * ((ζ - quarticG2Alpha1 c) * (quarticG2Alpha2 c - ζ)) ^ 2 := fun ζ ↦ by ring
  rw [heq ξ₂, heq ξ₁]
  have hsq_lt : ((ξ₂ - quarticG2Alpha1 c) * (quarticG2Alpha2 c - ξ₂)) ^ 2 <
      ((ξ₁ - quarticG2Alpha1 c) * (quarticG2Alpha2 c - ξ₁)) ^ 2 := by nlinarith
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Sector bound $\alpha_2(\cos\varphi)\cos\varphi \le \sin\varphi$ for
$0 < \varphi \le \pi / 2$. -/
theorem quarticG2Alpha2_mul_cos_le_sin {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    quarticG2Alpha2 (Real.cos φ) * Real.cos φ ≤ Real.sin φ := by
  set c := Real.cos φ
  have hc₀ : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩
  have hc₁ : c ≤ 1 := Real.cos_le_one φ
  have hs_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])
  have hs_eq : √(1 - c ^ 2) = Real.sin φ := by
    have h1 : 1 - c ^ 2 = Real.sin φ ^ 2 := by linear_combination -Real.sin_sq_add_cos_sq φ
    rw [h1, Real.sqrt_sq hs_pos.le]
  rw [quarticG2Alpha2_def, hs_eq]
  have h3_le : √(3 + c ^ 2) ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hc_le_sqrt : c ≤ √(3 + c ^ 2) := by
    have h1 : √(c ^ 2) ≤ √(3 + c ^ 2) := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_sq hc₀] at h1
  have hfac_le : c * (√(3 + c ^ 2) - c) / 2 ≤ 1 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hfac_le hs_pos.le]

end QuarticG2Roots

end Papers.arxiv_2401_09129
