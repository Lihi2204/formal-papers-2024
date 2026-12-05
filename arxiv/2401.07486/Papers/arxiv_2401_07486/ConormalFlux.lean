module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "A derivation of first
   variation formulas from the strain-displacement relations in thin shell theory",
   arXiv:2401.07486 (v1), https://arxiv.org/abs/2401.07486. Original paper copyright (c) 2024
   Yoshiki Jikumaru, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensor is implied. See README.md.
-/

public import Papers.arxiv_2401_07486.AreaVolumePatch
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import TauCeti.Analysis.Calculus.FDeriv.Integral

/-!
# Geometric Conormal Flux and Curved-Boundary First Variations of Area and Volume

Geometric boundary line element `ds`, outward-pointing unit conormal `t = (R ∘ γ)' × N / ds`, and
conormal flux integrals `∫ ⟨W, t⟩ ds` along parameter curves, reconciling `patchBoundaryFlux` on
coordinate rectangles with counterclockwise geometric conormal flux, together with general Bochner
surface integrals, compact-domain parametric differentiation, smooth cornerless disk divergence and
first variation theorems for area and volume, and boundaryless interior first variations on
arbitrary compact domains.

## Main declarations

- `Papers.arxiv_2401_07486.curveLineElement`, `Papers.arxiv_2401_07486.deriv_comp_curve_eq`,
  `Papers.arxiv_2401_07486.curveLineElement_eq_sqrt`,
  `Papers.arxiv_2401_07486.curveLineElement_pos`, `Papers.arxiv_2401_07486.outwardUnitConormal`,
  `Papers.arxiv_2401_07486.inner_outwardUnitConormal_unitNormal`,
  `Papers.arxiv_2401_07486.inner_outwardUnitConormal_deriv`,
  `Papers.arxiv_2401_07486.outwardUnitConormal_eq_frame`,
  `Papers.arxiv_2401_07486.norm_outwardUnitConormal`,
  `Papers.arxiv_2401_07486.inner_outwardUnitConormal_mul_curveLineElement`,
  `Papers.arxiv_2401_07486.curveConormalFlux`, `Papers.arxiv_2401_07486.rectBottomCurve`,
  `Papers.arxiv_2401_07486.rectRightCurve`, `Papers.arxiv_2401_07486.rectTopCurve`,
  `Papers.arxiv_2401_07486.rectLeftCurve`,
  `Papers.arxiv_2401_07486.patchBoundaryFlux_eq_sum_curveConormalFlux`.
- `Papers.arxiv_2401_07486.surfaceIntegral`, `Papers.arxiv_2401_07486.surfaceArea`,
  `Papers.arxiv_2401_07486.surfaceVolume`,
  `Papers.arxiv_2401_07486.surfaceVolume_eq_third_surfaceIntegral`,
  `Papers.arxiv_2401_07486.hasDerivAt_setIntegral_compact`,
  `Papers.arxiv_2401_07486.circleCurve`,
  `Papers.arxiv_2401_07486.closedBall_surfaceIntegral_curvatureLineDiv`,
  `Papers.arxiv_2401_07486.surfaceIntegral_curvatureLineDiv_eq_zero_of_tsupport_subset`,
  `Papers.arxiv_2401_07486.hasDerivAt_closedBall_surfaceArea`,
  `Papers.arxiv_2401_07486.hasDerivAt_closedBall_surfaceVolume`,
  `Papers.arxiv_2401_07486.hasDerivAt_surfaceArea_of_tsupport_subset`,
  `Papers.arxiv_2401_07486.hasDerivAt_surfaceVolume_of_tsupport_subset`.

## Source correspondence
Corresponds to Sections 4 and 5 (Theorem 4.3 and Theorem 5.3) of `variation.tex`
(`arXiv:2401.07486v1`).

## Formalization notes
None.
-/

@[expose] public section

open Filter Matrix MeasureTheory PaperLib Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology Interval

noncomputable section

namespace Papers.arxiv_2401_07486

open ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Geometric boundary line element and outward-pointing unit conormal -/

section ConormalGeometry

/-- Boundary arc-length line element `ds = ‖(R ∘ γ)'(s)‖` along a parameter curve `γ : ℝ → ℝ²`. -/
def curveLineElement (R : ℝ² → ℝ³) (γ : ℝ → ℝ²) (s : ℝ) : ℝ := ‖deriv (R ∘ γ) s‖
/-- Defining formula for `Papers.arxiv_2401_07486.curveLineElement`. -/
theorem curveLineElement_def (R : ℝ² → ℝ³) (γ : ℝ → ℝ²) (s : ℝ) :
    curveLineElement R γ s = ‖deriv (R ∘ γ) s‖ := rfl

/-- Nonnegativity of `curveLineElement`. -/
theorem curveLineElement_nonneg (R : ℝ² → ℝ³) (γ : ℝ → ℝ²) (s : ℝ) :
    0 ≤ curveLineElement R γ s := norm_nonneg _

private lemma deriv_curve_coord {γ : ℝ → ℝ²} {s : ℝ} (hγ : DifferentiableAt ℝ γ s) (i : Fin 2) :
    deriv (fun t ↦ γ t i) s = deriv γ s i :=
  ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt s
    hγ.hasDerivAt).deriv

/-- Tangent vector `(R ∘ γ)'(s)` expanded in `(e₁, e₂)` at a regular point:
`deriv (R ∘ γ) s = (γ₀'(s) A₁) e₁ + (γ₁'(s) A₂) e₂`. -/
theorem deriv_comp_curve_eq {R : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hR : DifferentiableAt ℝ R (γ s)) (hγ : DifferentiableAt ℝ γ s)
    (hnc : normalCross R (γ s) ≠ 0) :
    deriv (R ∘ γ) s =
      (deriv (fun t ↦ γ t 0) s * scaleFactor1 R (γ s)) • unitTangent1 R (γ s) +
        (deriv (fun t ↦ γ t 1) s * scaleFactor2 R (γ s)) • unitTangent2 R (γ s) := by
  have hcomp : deriv (R ∘ γ) s = fderiv ℝ R (γ s) (deriv γ s) :=
    (hR.hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt).deriv
  have hvec : deriv γ s =
      deriv (fun t ↦ γ t 0) s • EuclideanSpace.single 0 1 +
        deriv (fun t ↦ γ t 1) s • EuclideanSpace.single 1 1 := by
    rw [deriv_curve_coord hγ 0, deriv_curve_coord hγ 1]; ext i; fin_cases i <;> simp
  rw [hcomp, hvec, map_add, map_smul, map_smul, ← paramTangent_def, ← paramTangent_def,
    paramTangent_zero_eq_scaleFactor1_smul hnc, paramTangent_one_eq_scaleFactor2_smul hnc,
    smul_smul, smul_smul]

/-- Formula `ds = √((γ₀'(s) A₁)² + (γ₁'(s) A₂)²)` for `curveLineElement` at a curvature-line
point. -/
theorem curveLineElement_eq_sqrt {R : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hR : DifferentiableAt ℝ R (γ s)) (hγ : DifferentiableAt ℝ γ s)
    (h : IsCurvatureLineAt R (γ s)) :
    curveLineElement R γ s =
      √((deriv (fun t ↦ γ t 0) s * scaleFactor1 R (γ s)) ^ 2 +
        (deriv (fun t ↦ γ t 1) s * scaleFactor2 R (γ s)) ^ 2) := by
  have hnc : normalCross R (γ s) ≠ 0 := ((isCurvatureLineAt_iff R (γ s)).mp h).1
  rw [curveLineElement_def, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    deriv_comp_curve_eq hR hγ hnc]
  congr 1
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_self_unitTangent1 hnc, inner_self_unitTangent2 hnc,
    inner_unitTangent1_unitTangent2 h, inner_unitTangent2_unitTangent1 h]; ring

/-- Positivity of `curveLineElement` along a curve with `deriv γ s ≠ 0` at a curvature-line
point. -/
theorem curveLineElement_pos {R : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hR : DifferentiableAt ℝ R (γ s)) (hγ : DifferentiableAt ℝ γ s)
    (h : IsCurvatureLineAt R (γ s)) (hdγ : deriv γ s ≠ 0) :
    0 < curveLineElement R γ s := by
  rw [curveLineElement_eq_sqrt hR hγ h, Real.sqrt_pos]
  by_contra hle; push Not at hle
  have h0 : deriv (fun t ↦ γ t 0) s * scaleFactor1 R (γ s) = 0 := by
    nlinarith [sq_nonneg (deriv (fun t ↦ γ t 0) s * scaleFactor1 R (γ s)),
      sq_nonneg (deriv (fun t ↦ γ t 1) s * scaleFactor2 R (γ s))]
  have h1 : deriv (fun t ↦ γ t 1) s * scaleFactor2 R (γ s) = 0 := by
    nlinarith [sq_nonneg (deriv (fun t ↦ γ t 0) s * scaleFactor1 R (γ s)),
      sq_nonneg (deriv (fun t ↦ γ t 1) s * scaleFactor2 R (γ s))]
  have hc0 : deriv γ s 0 = 0 := by
    rw [← deriv_curve_coord hγ 0]; exact (mul_eq_zero.mp h0).resolve_right h.scaleFactor1_pos.ne'
  have hc1 : deriv γ s 1 = 0 := by
    rw [← deriv_curve_coord hγ 1]; exact (mul_eq_zero.mp h1).resolve_right h.scaleFactor2_pos.ne'
  apply hdγ; ext i; fin_cases i <;> assumption

/-- Outward-pointing unit conormal vector `t(s) = ds(s)⁻¹ • ((R ∘ γ)'(s) × N(γ(s)))` along a
counterclockwise boundary parameter curve `γ : ℝ → ℝ²`. -/
def outwardUnitConormal (R : ℝ² → ℝ³) (γ : ℝ → ℝ²) (s : ℝ) : ℝ³ :=
  (curveLineElement R γ s)⁻¹ • toLp 2 (ofLp (deriv (R ∘ γ) s) ⨯₃ ofLp (unitNormal R (γ s)))
/-- Defining formula for `Papers.arxiv_2401_07486.outwardUnitConormal`. -/
theorem outwardUnitConormal_def (R : ℝ² → ℝ³) (γ : ℝ → ℝ²) (s : ℝ) :
    outwardUnitConormal R γ s =
      (curveLineElement R γ s)⁻¹ •
        toLp 2 (ofLp (deriv (R ∘ γ) s) ⨯₃ ofLp (unitNormal R (γ s))) := rfl

private lemma inner_cross_self_right (u v : ℝ³) :
    inner ℝ (toLp 2 (ofLp u ⨯₃ ofLp v) : ℝ³) v = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; exact dot_cross_self (ofLp u) (ofLp v)

private lemma inner_cross_self_left (u v : ℝ³) :
    inner ℝ (toLp 2 (ofLp u ⨯₃ ofLp v) : ℝ³) u = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; exact dot_self_cross (ofLp u) (ofLp v)

/-- `outwardUnitConormal` is orthogonal to `unitNormal`, hence tangent to the surface. -/
@[simp]
theorem inner_outwardUnitConormal_unitNormal (R : ℝ² → ℝ³) (γ : ℝ → ℝ²) (s : ℝ) :
    inner ℝ (outwardUnitConormal R γ s) (unitNormal R (γ s)) = 0 := by
  rw [outwardUnitConormal_def, real_inner_smul_left, inner_cross_self_right, mul_zero]

/-- `outwardUnitConormal` is orthogonal to the curve velocity vector `deriv (R ∘ γ) s`. -/
@[simp]
theorem inner_outwardUnitConormal_deriv (R : ℝ² → ℝ³) (γ : ℝ → ℝ²) (s : ℝ) :
    inner ℝ (outwardUnitConormal R γ s) (deriv (R ∘ γ) s) = 0 := by
  rw [outwardUnitConormal_def, real_inner_smul_left, inner_cross_self_left, mul_zero]

private lemma cross_deriv_comp_unitNormal {R : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hR : DifferentiableAt ℝ R (γ s)) (hγ : DifferentiableAt ℝ γ s)
    (h : IsCurvatureLineAt R (γ s)) :
    (toLp 2 (ofLp (deriv (R ∘ γ) s) ⨯₃ ofLp (unitNormal R (γ s))) : ℝ³) =
      (deriv (fun t ↦ γ t 1) s * scaleFactor2 R (γ s)) • unitTangent1 R (γ s) -
        (deriv (fun t ↦ γ t 0) s * scaleFactor1 R (γ s)) • unitTangent2 R (γ s) := by
  have hnc : normalCross R (γ s) ≠ 0 := ((isCurvatureLineAt_iff R (γ s)).mp h).1
  have h1N : (toLp 2 (ofLp (unitTangent1 R (γ s)) ⨯₃ ofLp (unitNormal R (γ s))) : ℝ³) =
      -unitTangent2 R (γ s) := by
    rw [← cross_unitNormal_unitTangent1 h]; ext k; fin_cases k <;> simp [cross_apply] <;> ring
  have hlin : ∀ (a b : ℝ) (u v w : ℝ³),
      (toLp 2 (ofLp (a • u + b • v) ⨯₃ ofLp w) : ℝ³) =
        a • toLp 2 (ofLp u ⨯₃ ofLp w) + b • toLp 2 (ofLp v ⨯₃ ofLp w) := by
    intro a b u v w; ext k; fin_cases k <;> simp [cross_apply, sub_eq_add_neg]
  rw [deriv_comp_curve_eq hR hγ hnc, hlin, cross_unitTangent2_unitNormal h, h1N, smul_neg,
    sub_eq_add_neg, add_comm]

/-- Expansion of `outwardUnitConormal` in the unit tangent frame `(e₁, e₂)` at a curvature-line
point: `t(s) = ds(s)⁻¹ • ((γ₁'(s) A₂) e₁ - (γ₀'(s) A₁) e₂)`. -/
theorem outwardUnitConormal_eq_frame {R : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hR : DifferentiableAt ℝ R (γ s)) (hγ : DifferentiableAt ℝ γ s)
    (h : IsCurvatureLineAt R (γ s)) :
    outwardUnitConormal R γ s =
      (curveLineElement R γ s)⁻¹ •
        ((deriv (fun t ↦ γ t 1) s * scaleFactor2 R (γ s)) • unitTangent1 R (γ s) -
          (deriv (fun t ↦ γ t 0) s * scaleFactor1 R (γ s)) • unitTangent2 R (γ s)) := by
  rw [outwardUnitConormal_def, cross_deriv_comp_unitNormal hR hγ h]

/-- Unit norm `‖outwardUnitConormal R γ s‖ = 1` when `curveLineElement R γ s ≠ 0` at a
curvature-line point. -/
theorem norm_outwardUnitConormal {R : ℝ² → ℝ³} {γ : ℝ → ℝ²} {s : ℝ}
    (hR : DifferentiableAt ℝ R (γ s)) (hγ : DifferentiableAt ℝ γ s)
    (h : IsCurvatureLineAt R (γ s)) (hds : curveLineElement R γ s ≠ 0) :
    ‖outwardUnitConormal R γ s‖ = 1 := by
  have hnc : normalCross R (γ s) ≠ 0 := ((isCurvatureLineAt_iff R (γ s)).mp h).1
  have hnorm_vec :
      ‖(deriv (fun t ↦ γ t 1) s * scaleFactor2 R (γ s)) • unitTangent1 R (γ s) -
          (deriv (fun t ↦ γ t 0) s * scaleFactor1 R (γ s)) • unitTangent2 R (γ s)‖ =
        curveLineElement R γ s := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      curveLineElement_eq_sqrt hR hγ h]
    congr 1
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      inner_self_unitTangent1 hnc, inner_self_unitTangent2 hnc,
      inner_unitTangent1_unitTangent2 h, inner_unitTangent2_unitTangent1 h]; ring
  rw [outwardUnitConormal_eq_frame hR hγ h, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (curveLineElement_nonneg R γ s), hnorm_vec, inv_mul_cancel₀ hds]

/-- Coordinate differential-form identity for the conormal flux integrand `⟨W(γ(s)), t(s)⟩ ds(s)` at
any curvature-line point (valid even when `curveLineElement R γ s = 0`):
`⟨W(γ(s)), t(s)⟩ ds(s) = ⟨W, e₁⟩ A₂ γ₁'(s) - ⟨W, e₂⟩ A₁ γ₀'(s)`. -/
theorem inner_outwardUnitConormal_mul_curveLineElement {R : ℝ² → ℝ³} (W : ℝ² → ℝ³)
    {γ : ℝ → ℝ²} {s : ℝ} (hR : DifferentiableAt ℝ R (γ s)) (hγ : DifferentiableAt ℝ γ s)
    (h : IsCurvatureLineAt R (γ s)) :
    inner ℝ (W (γ s)) (outwardUnitConormal R γ s) * curveLineElement R γ s =
      inner ℝ (W (γ s)) (unitTangent1 R (γ s)) * scaleFactor2 R (γ s) *
          deriv (fun t ↦ γ t 1) s -
        inner ℝ (W (γ s)) (unitTangent2 R (γ s)) * scaleFactor1 R (γ s) *
          deriv (fun t ↦ γ t 0) s := by
  by_cases hds : curveLineElement R γ s = 0
  · have hsq : (deriv (fun t ↦ γ t 0) s * scaleFactor1 R (γ s)) ^ 2 +
        (deriv (fun t ↦ γ t 1) s * scaleFactor2 R (γ s)) ^ 2 = 0 :=
      (Real.sqrt_eq_zero (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp
        ((curveLineElement_eq_sqrt hR hγ h).symm.trans hds)
    have h0 : deriv (fun t ↦ γ t 0) s * scaleFactor1 R (γ s) = 0 := by
      nlinarith [sq_nonneg (deriv (fun t ↦ γ t 0) s * scaleFactor1 R (γ s)),
        sq_nonneg (deriv (fun t ↦ γ t 1) s * scaleFactor2 R (γ s))]
    have h1 : deriv (fun t ↦ γ t 1) s * scaleFactor2 R (γ s) = 0 := by
      nlinarith [sq_nonneg (deriv (fun t ↦ γ t 0) s * scaleFactor1 R (γ s)),
        sq_nonneg (deriv (fun t ↦ γ t 1) s * scaleFactor2 R (γ s))]
    rw [hds, mul_zero,
      show inner ℝ (W (γ s)) (unitTangent1 R (γ s)) * scaleFactor2 R (γ s) *
          deriv (fun t ↦ γ t 1) s -
        inner ℝ (W (γ s)) (unitTangent2 R (γ s)) * scaleFactor1 R (γ s) *
          deriv (fun t ↦ γ t 0) s =
        inner ℝ (W (γ s)) (unitTangent1 R (γ s)) * (deriv (fun t ↦ γ t 1) s *
          scaleFactor2 R (γ s)) - inner ℝ (W (γ s)) (unitTangent2 R (γ s)) *
          (deriv (fun t ↦ γ t 0) s * scaleFactor1 R (γ s)) by ring, h0, h1]; ring
  · rw [outwardUnitConormal_eq_frame hR hγ h, real_inner_smul_right, mul_comm _ (inner ℝ _ _),
      mul_assoc, inv_mul_cancel₀ hds, mul_one, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right]; ring

/-- Outward conormal flux `∫_{a}^{b} ⟨W(γ(s)), t(s)⟩ ds` of a vector field `W : ℝ² → ℝ³` along a
parameter curve `γ : ℝ → ℝ²`. -/
def curveConormalFlux (R W : ℝ² → ℝ³) (γ : ℝ → ℝ²) (a b : ℝ) : ℝ :=
  ∫ s in a..b, inner ℝ (W (γ s)) (outwardUnitConormal R γ s) * curveLineElement R γ s
/-- Defining formula for `Papers.arxiv_2401_07486.curveConormalFlux`. -/
theorem curveConormalFlux_def (R W : ℝ² → ℝ³) (γ : ℝ → ℝ²) (a b : ℝ) :
    curveConormalFlux R W γ a b =
      ∫ s in a..b, inner ℝ (W (γ s)) (outwardUnitConormal R γ s) * curveLineElement R γ s := rfl

end ConormalGeometry

/-! ### Counterclockwise geometric conormal flux on coordinate rectangles -/

section RectBoundaryConormalFlux

/-- Counterclockwise bottom edge `s ↦ (s, a₂)` of `coordRect a₁ b₁ a₂ b₂` on `a₁..b₁`. -/
def rectBottomCurve (a₂ : ℝ) (s : ℝ) : ℝ² := toLp 2 ![s, a₂]
/-- Defining formula for `Papers.arxiv_2401_07486.rectBottomCurve`. -/
theorem rectBottomCurve_def (a₂ : ℝ) (s : ℝ) : rectBottomCurve a₂ s = toLp 2 ![s, a₂] := rfl

/-- Counterclockwise right edge `s ↦ (b₁, s)` of `coordRect a₁ b₁ a₂ b₂` on `a₂..b₂`. -/
def rectRightCurve (b₁ : ℝ) (s : ℝ) : ℝ² := toLp 2 ![b₁, s]
/-- Defining formula for `Papers.arxiv_2401_07486.rectRightCurve`. -/
theorem rectRightCurve_def (b₁ : ℝ) (s : ℝ) : rectRightCurve b₁ s = toLp 2 ![b₁, s] := rfl

/-- Counterclockwise top edge `s ↦ (a₁ + b₁ - s, b₂)` of `coordRect a₁ b₁ a₂ b₂` on `a₁..b₁`. -/
def rectTopCurve (a₁ b₁ b₂ : ℝ) (s : ℝ) : ℝ² := toLp 2 ![a₁ + b₁ - s, b₂]
/-- Defining formula for `Papers.arxiv_2401_07486.rectTopCurve`. -/
theorem rectTopCurve_def (a₁ b₁ b₂ : ℝ) (s : ℝ) :
    rectTopCurve a₁ b₁ b₂ s = toLp 2 ![a₁ + b₁ - s, b₂] := rfl

/-- Counterclockwise left edge `s ↦ (a₁, a₂ + b₂ - s)` of `coordRect a₁ b₁ a₂ b₂` on `a₂..b₂`. -/
def rectLeftCurve (a₁ a₂ b₂ : ℝ) (s : ℝ) : ℝ² := toLp 2 ![a₁, a₂ + b₂ - s]
/-- Defining formula for `Papers.arxiv_2401_07486.rectLeftCurve`. -/
theorem rectLeftCurve_def (a₁ a₂ b₂ : ℝ) (s : ℝ) :
    rectLeftCurve a₁ a₂ b₂ s = toLp 2 ![a₁, a₂ + b₂ - s] := rfl

private lemma differentiableAt_toLp_pair {f g : ℝ → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) :
    DifferentiableAt ℝ (fun t : ℝ ↦ (toLp 2 ![f t, g t] : ℝ²)) s := by
  rw [show (fun t : ℝ ↦ (toLp 2 ![f t, g t] : ℝ²)) =
      fun t ↦ f t • EuclideanSpace.single 0 1 + g t • EuclideanSpace.single 1 1 by
    funext t; ext i; fin_cases i <;> simp]
  exact (hf.smul_const _).add (hg.smul_const _)

/-- Identification of `patchBoundaryFlux` on `coordRect a₁ b₁ a₂ b₂` with the sum of geometric
outward conormal fluxes along the four counterclockwise-oriented boundary curves. -/
theorem patchBoundaryFlux_eq_sum_curveConormalFlux {R W : ℝ² → ℝ³} {U : Set ℝ²}
    {a₁ b₁ a₂ b₂ : ℝ} (hU : IsOpen U) (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hsub : coordRect a₁ b₁ a₂ b₂ ⊆ U) (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U) :
    patchBoundaryFlux R a₁ b₁ a₂ b₂ W =
      curveConormalFlux R W (rectBottomCurve a₂) a₁ b₁ +
        curveConormalFlux R W (rectRightCurve b₁) a₂ b₂ +
        curveConormalFlux R W (rectTopCurve a₁ b₁ b₂) a₁ b₁ +
        curveConormalFlux R W (rectLeftCurve a₁ a₂ b₂) a₂ b₂ := by
  have hdR : ∀ p ∈ U, DifferentiableAt ℝ R p := fun p hp ↦
    ((hR p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  have hcurv_p : ∀ p ∈ U, IsCurvatureLineAt R p := (isCurvatureLineOn_iff R U).mp hcurv
  have hbot : curveConormalFlux R W (rectBottomCurve a₂) a₁ b₁ =
      -∫ α in a₁..b₁, inner ℝ (W (toLp 2 ![α, a₂])) (unitTangent2 R (toLp 2 ![α, a₂])) *
          scaleFactor1 R (toLp 2 ![α, a₂]) := by
    rw [curveConormalFlux_def, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [Set.uIcc_of_le ha₁] at hs
    have hpU : rectBottomCurve a₂ s ∈ U := hsub (by
      rw [coordRect_def, rectBottomCurve_def]; exact ⟨hs, le_rfl, ha₂⟩)
    rw [inner_outwardUnitConormal_mul_curveLineElement W (hdR _ hpU)
      (differentiableAt_toLp_pair differentiableAt_id (differentiableAt_const a₂)) (hcurv_p _ hpU)]
    simp only [rectBottomCurve_def, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      deriv_id'', deriv_const']; ring
  have hright : curveConormalFlux R W (rectRightCurve b₁) a₂ b₂ =
      ∫ β in a₂..b₂, inner ℝ (W (toLp 2 ![b₁, β])) (unitTangent1 R (toLp 2 ![b₁, β])) *
          scaleFactor2 R (toLp 2 ![b₁, β]) := by
    rw [curveConormalFlux_def]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [Set.uIcc_of_le ha₂] at hs
    have hpU : rectRightCurve b₁ s ∈ U := hsub (by
      rw [coordRect_def, rectRightCurve_def]; exact ⟨⟨ha₁, le_rfl⟩, hs⟩)
    rw [inner_outwardUnitConormal_mul_curveLineElement W (hdR _ hpU)
      (differentiableAt_toLp_pair (differentiableAt_const b₁) differentiableAt_id) (hcurv_p _ hpU)]
    simp only [rectRightCurve_def, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      deriv_id'', deriv_const']; ring
  have htop : curveConormalFlux R W (rectTopCurve a₁ b₁ b₂) a₁ b₁ =
      ∫ α in a₁..b₁, inner ℝ (W (toLp 2 ![α, b₂])) (unitTangent2 R (toLp 2 ![α, b₂])) *
          scaleFactor1 R (toLp 2 ![α, b₂]) := by
    rw [curveConormalFlux_def]
    have hcongr : ∀ s ∈ Set.uIcc a₁ b₁,
        inner ℝ (W (rectTopCurve a₁ b₁ b₂ s))
            (outwardUnitConormal R (rectTopCurve a₁ b₁ b₂) s) *
          curveLineElement R (rectTopCurve a₁ b₁ b₂) s =
        inner ℝ (W (toLp 2 ![a₁ + b₁ - s, b₂]))
            (unitTangent2 R (toLp 2 ![a₁ + b₁ - s, b₂])) *
          scaleFactor1 R (toLp 2 ![a₁ + b₁ - s, b₂]) := fun s hs ↦ by
      rw [Set.uIcc_of_le ha₁] at hs
      have hpU : rectTopCurve a₁ b₁ b₂ s ∈ U := hsub (by
        rw [coordRect_def, rectTopCurve_def]
        exact ⟨⟨by simp only [Matrix.cons_val_zero]; linarith [hs.2],
          by simp only [Matrix.cons_val_zero]; linarith [hs.1]⟩, ha₂, le_rfl⟩)
      have hd0 : deriv (fun t ↦ rectTopCurve a₁ b₁ b₂ t 0) s = -1 := by simp [rectTopCurve_def]
      rw [inner_outwardUnitConormal_mul_curveLineElement W (hdR _ hpU)
        (differentiableAt_toLp_pair ((differentiableAt_const (a₁ + b₁)).sub differentiableAt_id)
          (differentiableAt_const b₂)) (hcurv_p _ hpU), hd0]
      simp only [rectTopCurve_def, ofLp_toLp, Matrix.cons_val_one, deriv_const']; ring
    rw [intervalIntegral.integral_congr hcongr]
    simpa [add_sub_cancel_right, add_sub_cancel_left] using
      intervalIntegral.integral_comp_sub_left
        (fun α ↦ inner ℝ (W (toLp 2 ![α, b₂])) (unitTangent2 R (toLp 2 ![α, b₂])) *
          scaleFactor1 R (toLp 2 ![α, b₂])) (a₁ + b₁) (a := a₁) (b := b₁)
  have hleft : curveConormalFlux R W (rectLeftCurve a₁ a₂ b₂) a₂ b₂ =
      -∫ β in a₂..b₂, inner ℝ (W (toLp 2 ![a₁, β])) (unitTangent1 R (toLp 2 ![a₁, β])) *
          scaleFactor2 R (toLp 2 ![a₁, β]) := by
    rw [curveConormalFlux_def]
    have hcongr : ∀ s ∈ Set.uIcc a₂ b₂,
        inner ℝ (W (rectLeftCurve a₁ a₂ b₂ s))
            (outwardUnitConormal R (rectLeftCurve a₁ a₂ b₂) s) *
          curveLineElement R (rectLeftCurve a₁ a₂ b₂) s =
        -(inner ℝ (W (toLp 2 ![a₁, a₂ + b₂ - s]))
            (unitTangent1 R (toLp 2 ![a₁, a₂ + b₂ - s])) *
          scaleFactor2 R (toLp 2 ![a₁, a₂ + b₂ - s])) := fun s hs ↦ by
      rw [Set.uIcc_of_le ha₂] at hs
      have hpU : rectLeftCurve a₁ a₂ b₂ s ∈ U := hsub (by
        rw [coordRect_def, rectLeftCurve_def]
        exact ⟨⟨le_rfl, ha₁⟩,
          by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hs.2],
          by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hs.1]⟩)
      have hd1 : deriv (fun t ↦ rectLeftCurve a₁ a₂ b₂ t 1) s = -1 := by simp [rectLeftCurve_def]
      rw [inner_outwardUnitConormal_mul_curveLineElement W (hdR _ hpU)
        (differentiableAt_toLp_pair (differentiableAt_const a₁)
          ((differentiableAt_const (a₂ + b₂)).sub differentiableAt_id)) (hcurv_p _ hpU), hd1]
      simp only [rectLeftCurve_def, ofLp_toLp, Matrix.cons_val_zero, deriv_const']; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg]
    simpa [add_sub_cancel_right, add_sub_cancel_left] using congrArg Neg.neg
      (intervalIntegral.integral_comp_sub_left
        (fun β ↦ inner ℝ (W (toLp 2 ![a₁, β])) (unitTangent1 R (toLp 2 ![a₁, β])) *
          scaleFactor2 R (toLp 2 ![a₁, β])) (a₂ + b₂) (a := a₂) (b := b₂))
  rw [patchBoundaryFlux_def, hbot, hright, htop, hleft]; ring

end RectBoundaryConormalFlux

/-! ### Bochner surface integrals, curved-boundary disks, and compact-support variations -/

section SurfaceIntegralsAndVariations

/-- Bochner surface integral `∫ q in M, f q * areaElement R q` over a parameter set `M ⊆ ℝ²`. -/
def surfaceIntegral (R : ℝ² → ℝ³) (M : Set ℝ²) (f : ℝ² → ℝ) : ℝ :=
  ∫ q in M, f q * areaElement R q
/-- Defining formula for `Papers.arxiv_2401_07486.surfaceIntegral`. -/
theorem surfaceIntegral_def (R : ℝ² → ℝ³) (M : Set ℝ²) (f : ℝ² → ℝ) :
    surfaceIntegral R M f = ∫ q in M, f q * areaElement R q := rfl

/-- Bochner surface area `∫ q in M, areaElement R q` over a parameter set `M ⊆ ℝ²`. -/
def surfaceArea (R : ℝ² → ℝ³) (M : Set ℝ²) : ℝ := ∫ q in M, areaElement R q
/-- Defining formula for `Papers.arxiv_2401_07486.surfaceArea`. -/
theorem surfaceArea_def (R : ℝ² → ℝ³) (M : Set ℝ²) :
    surfaceArea R M = ∫ q in M, areaElement R q := rfl

/-- Enclosed algebraic volume `(1 / 3) * ∫ q in M, ⟨R q, normalCross R q⟩` over `M ⊆ ℝ²`. -/
def surfaceVolume (R : ℝ² → ℝ³) (M : Set ℝ²) : ℝ :=
  (1 / 3 : ℝ) * ∫ q in M, inner ℝ (R q) (normalCross R q)
/-- Defining formula for `Papers.arxiv_2401_07486.surfaceVolume`. -/
theorem surfaceVolume_def (R : ℝ² → ℝ³) (M : Set ℝ²) :
    surfaceVolume R M = (1 / 3 : ℝ) * ∫ q in M, inner ℝ (R q) (normalCross R q) := rfl

/-- `surfaceVolume R M = (1 / 3) * surfaceIntegral R M (fun q ↦ ⟨R q, unitNormal R q⟩)`. -/
theorem surfaceVolume_eq_third_surfaceIntegral (R : ℝ² → ℝ³) (M : Set ℝ²) :
    surfaceVolume R M =
      (1 / 3 : ℝ) * surfaceIntegral R M (fun q ↦ inner ℝ (R q) (unitNormal R q)) := by
  rw [surfaceVolume_def, surfaceIntegral_def]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
  by_cases hnc : normalCross R q = 0
  · simp [hnc, areaElement_eq_norm_normalCross]
  · rw [unitNormal_def, real_inner_smul_right, areaElement_eq_norm_normalCross]
    field_simp [norm_ne_zero_iff.mpr hnc]

/-- Differentiation under `t ↦ ∫ q in M, G (t, q)` over compact `M ⊆ ℝ²` when `G` is `C¹` on an
open neighborhood `W` of `{t₀} × M`. -/
theorem hasDerivAt_setIntegral_compact {G : ℝ × ℝ² → ℝ} {W : Set (ℝ × ℝ²)} {M : Set ℝ²}
    (hW : IsOpen W) (hG : ContDiffOn ℝ 1 G W) (hM : IsCompact M) {t₀ : ℝ}
    (hsub : {t₀} ×ˢ M ⊆ W) :
    HasDerivAt (fun t : ℝ ↦ ∫ q in M, G (t, q))
      (∫ q in M, deriv (fun s : ℝ ↦ G (s, q)) t₀) t₀ := by
  obtain ⟨u, v, huo, _, hu, hv, huv⟩ := generalized_tube_lemma isCompact_singleton hM hW hsub
  have ht₀u : t₀ ∈ u := hu (Set.mem_singleton t₀)
  have hf_cd : ContDiffOn ℝ 1 (Function.uncurry fun (t : ℝ) (q : ℝ²) ↦ G (t, q)) (u ×ˢ M) :=
    hG.mono fun z hz ↦ huv ⟨hz.1, hv hz.2⟩
  have hd := (hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun (t : ℝ) (q : ℝ²) ↦ G (t, q)) (huo.mem_nhds ht₀u) hM hM.measure_lt_top.ne
    Subset.rfl hf_cd).hasDerivAt
  have hf_cont : ContinuousOn (fun q : ℝ² ↦ fderiv ℝ (fun t ↦ G (t, q)) t₀) M :=
    ((hf_cd.fderiv_left huo (n := 0)).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn fun q hq ↦ ⟨ht₀u, hq⟩
  have hlin := (ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
    (hf_cont.integrableOn_compact (μ := volume) hM)).symm
  simpa only [ContinuousLinearMap.apply_apply, deriv] using (hlin ▸ hd)

/-- Counterclockwise circle parametrization `θ ↦ p₀ + (r cos θ, r sin θ)` in `ℝ²`. -/
def circleCurve (p₀ : ℝ²) (r : ℝ) (θ : ℝ) : ℝ² :=
  p₀ + toLp 2 ![r * Real.cos θ, r * Real.sin θ]
/-- Defining formula for `Papers.arxiv_2401_07486.circleCurve`. -/
theorem circleCurve_def (p₀ : ℝ²) (r : ℝ) (θ : ℝ) :
    circleCurve p₀ r θ = p₀ + toLp 2 ![r * Real.cos θ, r * Real.sin θ] := rfl

private lemma contDiffOn_frame_components {R : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hnc : ∀ p ∈ U, normalCross R p ≠ 0) :
    ContDiffOn ℝ 1 (unitTangent1 R) U ∧ ContDiffOn ℝ 1 (unitTangent2 R) U ∧
      ContDiffOn ℝ 1 (scaleFactor1 R) U ∧ ContDiffOn ℝ 1 (scaleFactor2 R) U ∧
      ContDiffOn ℝ 1 (unitNormal R) U :=
  ⟨fun p hp ↦ (contDiffAt_unitTangent1 ((hR p hp).contDiffAt (hU.mem_nhds hp))
      (hnc p hp)).contDiffWithinAt,
    fun p hp ↦ (contDiffAt_unitTangent2 ((hR p hp).contDiffAt (hU.mem_nhds hp))
      (hnc p hp)).contDiffWithinAt,
    fun p hp ↦ (contDiffAt_scaleFactor1 ((hR p hp).contDiffAt (hU.mem_nhds hp))
      (hnc p hp)).contDiffWithinAt,
    fun p hp ↦ (contDiffAt_scaleFactor2 ((hR p hp).contDiffAt (hU.mem_nhds hp))
      (hnc p hp)).contDiffWithinAt,
    fun p hp ↦ (contDiffAt_unitNormal ((hR p hp).contDiffAt (hU.mem_nhds hp))
      (hnc p hp)).contDiffWithinAt⟩

private lemma continuousOn_partialDeriv_local {f : ℝ² → ℝ} {U : Set ℝ²}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (i : Fin 2) :
    ContinuousOn (Curvilinear.partialDeriv i f) U := by
  rw [show Curvilinear.partialDeriv i f = fun q ↦ fderiv ℝ f q (EuclideanSpace.single i 1) from
    funext fun q ↦ Curvilinear.partialDeriv_eq_fderiv i f q]
  exact (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

private lemma continuousOn_areaElement_local {R : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) : ContinuousOn (areaElement R) U := by
  rw [show areaElement R = fun q ↦ ‖normalCross R q‖ from
    funext (areaElement_eq_norm_normalCross R)]
  exact fun p hp ↦
    (contDiffAt_normalCross ((hR p hp).contDiffAt (hU.mem_nhds hp))).continuousAt.norm
      |>.continuousWithinAt

private lemma continuousOn_curvatureLineDiv_local {R W : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U)
    (hW : ContDiffOn ℝ 1 W U) : ContinuousOn (curvatureLineDiv R W) U := by
  have hcurv_p := (isCurvatureLineOn_iff R U).mp hcurv
  have ⟨he1, he2, hA1, hA2, _⟩ := contDiffOn_frame_components hU hR fun p hp ↦ (hcurv_p p hp).1
  have hF1 := (hW.inner ℝ he1).mul hA2
  have hF2 := (hW.inner ℝ he2).mul hA1
  have hprod_ne : ∀ p ∈ U, scaleFactor1 R p * scaleFactor2 R p ≠ 0 := fun p hp ↦
    (mul_pos (hcurv_p p hp).scaleFactor1_pos (hcurv_p p hp).scaleFactor2_pos).ne'
  rw [show curvatureLineDiv R W = fun p ↦ (scaleFactor1 R p * scaleFactor2 R p)⁻¹ *
      (Curvilinear.partialDeriv 0 (fun q ↦ inner ℝ (W q) (unitTangent1 R q) * scaleFactor2 R q) p +
        Curvilinear.partialDeriv 1 (fun q ↦ inner ℝ (W q) (unitTangent2 R q) * scaleFactor1 R q) p)
    from funext (curvatureLineDiv_def R W)]
  exact ((hA1.continuousOn.mul hA2.continuousOn).inv₀ hprod_ne).mul
    ((continuousOn_partialDeriv_local hU hF1 0).add (continuousOn_partialDeriv_local hU hF2 1))

/-- **Smooth Cornerless Disk Divergence Theorem**:
On a closed Euclidean disk `Metric.closedBall p₀ r ⊆ U` (`0 ≤ r`), for `C²` curvature-line `R` and
`C¹` vector field `W`,
`surfaceIntegral R (Metric.closedBall p₀ r) (curvatureLineDiv R W) =
  curveConormalFlux R W (circleCurve p₀ r) (-π) π`. -/
theorem closedBall_surfaceIntegral_curvatureLineDiv {R W : ℝ² → ℝ³} {U : Set ℝ²}
    {p₀ : ℝ²} {r : ℝ} (hU : IsOpen U) (hr : 0 ≤ r) (hsub : Metric.closedBall p₀ r ⊆ U)
    (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U) (hW : ContDiffOn ℝ 1 W U) :
    surfaceIntegral R (Metric.closedBall p₀ r) (curvatureLineDiv R W) =
      curveConormalFlux R W (circleCurve p₀ r) (-Real.pi) Real.pi := by
  let e : ℂ ≃ₗᵢ[ℝ] ℝ² := Complex.orthonormalBasisOneI.repr
  let z₀ : ℂ := e.symm p₀
  have hcurv_p : ∀ p ∈ U, IsCurvatureLineAt R p := (isCurvatureLineOn_iff R U).mp hcurv
  have ⟨he1_cd, he2_cd, hA1_cd, hA2_cd, _⟩ :=
    contDiffOn_frame_components hU hR fun p hp ↦ (hcurv_p p hp).1
  let F₁ : ℝ² → ℝ := fun q ↦ inner ℝ (W q) (unitTangent1 R q) * scaleFactor2 R q
  let F₂ : ℝ² → ℝ := fun q ↦ inner ℝ (W q) (unitTangent2 R q) * scaleFactor1 R q
  have hF₁_cd : ContDiffOn ℝ 1 F₁ U := (hW.inner ℝ he1_cd).mul hA2_cd
  have hF₂_cd : ContDiffOn ℝ 1 F₂ U := (hW.inner ℝ he2_cd).mul hA1_cd
  let dxC : ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.reCLM
  let dyC : ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.imCLM
  let dω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := fun z ↦ (-F₂ (e z)) • dxC + F₁ (e z) • dyC
  have he_ball : e ⁻¹' Metric.closedBall p₀ r = Metric.closedBall z₀ r := by
    ext z; simp only [Set.mem_preimage, Metric.mem_closedBall, z₀]
    rw [← e.dist_map z (e.symm p₀), e.apply_symm_apply]
  have he_cd : ContDiff ℝ 1 e := e.toContinuousLinearMap.contDiff
  have hω_cd : ∀ z ∈ Metric.closedBall z₀ r, ContDiffAt ℝ 1 dω z := fun z hz ↦ by
    have hez : e z ∈ U := hsub (by rwa [← Set.mem_preimage, he_ball])
    exact ((((hF₂_cd.contDiffAt (hU.mem_nhds hez)).comp z he_cd.contDiffAt).neg).smul
      contDiffAt_const).add
      (((hF₁_cd.contDiffAt (hU.mem_nhds hez)).comp z he_cd.contDiffAt).smul contDiffAt_const)
  have hstokes := TauCeti.integral_extDeriv_closedBall hr hω_cd
  have he1 : e.toContinuousLinearMap 1 = EuclideanSpace.single 0 1 := by
    change e 1 = _; ext i; fin_cases i <;> simp [e]
  have heI : e.toContinuousLinearMap Complex.I = EuclideanSpace.single 1 1 := by
    change e Complex.I = _; ext i; fin_cases i <;> simp [e]
  have hdω : ∀ z ∈ Metric.closedBall z₀ r,
      extDeriv dω z ![1, Complex.I] = curvatureLineDiv R W (e z) * areaElement R (e z) := by
    intro z hz
    have hez : e z ∈ U := hsub (by rwa [← Set.mem_preimage, he_ball])
    have h_eval_I : (fun y : ℂ ↦ dω y (fun _ ↦ Complex.I)) = fun y : ℂ ↦ F₁ (e y) := by
      funext y; simp [dω, dxC, dyC]
    have h_eval_1 : (fun y : ℂ ↦ dω y (fun _ ↦ (1 : ℂ))) = fun y : ℂ ↦ -F₂ (e y) := by
      funext y; simp [dω, dxC, dyC]
    rw [TauCeti.extDeriv_apply_pair_of_differentiableAt ((hω_cd z hz).differentiableAt one_ne_zero),
      h_eval_I, h_eval_1]
    have hdF1 : HasFDerivAt (fun y : ℂ ↦ F₁ (e y))
        ((fderiv ℝ F₁ (e z)).comp e.toContinuousLinearMap) z :=
      (((hF₁_cd.contDiffAt (hU.mem_nhds hez)).differentiableAt one_ne_zero).hasFDerivAt).comp z
        e.toContinuousLinearMap.hasFDerivAt
    have hdF2 : HasFDerivAt (fun y : ℂ ↦ -F₂ (e y))
        (-((fderiv ℝ F₂ (e z)).comp e.toContinuousLinearMap)) z :=
      ((((hF₂_cd.contDiffAt (hU.mem_nhds hez)).differentiableAt one_ne_zero).hasFDerivAt).comp z
        e.toContinuousLinearMap.hasFDerivAt).neg
    have hq := hcurv_p (e z) hez
    rw [hdF1.fderiv, hdF2.fderiv, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.comp_apply, he1, heI, sub_neg_eq_add,
      ← Curvilinear.partialDeriv_eq_fderiv, ← Curvilinear.partialDeriv_eq_fderiv,
      curvatureLineDiv_def, areaElement_eq_mul_scaleFactors hq]
    dsimp only [F₁, F₂]
    rw [mul_comm _ (scaleFactor1 R (e z) * scaleFactor2 R (e z)), ← mul_assoc,
      mul_inv_cancel₀ (mul_pos hq.scaleFactor1_pos hq.scaleFactor2_pos).ne', one_mul]
  have hlhs : (∫ z in Metric.closedBall z₀ r, extDeriv dω z ![1, Complex.I]) =
      surfaceIntegral R (Metric.closedBall p₀ r) (curvatureLineDiv R W) := by
    rw [setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet hdω, ← he_ball,
      surfaceIntegral_def]
    exact e.measurePreserving.setIntegral_preimage_emb e.toMeasurableEquiv.measurableEmbedding
      (fun q ↦ curvatureLineDiv R W q * areaElement R q) (Metric.closedBall p₀ r)
  have he_circle : ∀ θ : ℝ, e (circleMap z₀ r θ) = circleCurve p₀ r θ := fun θ ↦ by
    have hp₀ : e z₀ = p₀ := e.apply_symm_apply p₀
    ext i; fin_cases i <;> simp [e, circleMap, circleCurve_def, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← hp₀]
  have hrhs : (∫ θ in -Real.pi..Real.pi,
        dω (circleMap z₀ r θ) (fun _ ↦ circleMap 0 r θ * Complex.I)) =
      curveConormalFlux R W (circleCurve p₀ r) (-Real.pi) Real.pi := by
    rw [curveConormalFlux_def]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hγθ_mem : circleCurve p₀ r θ ∈ U := he_circle θ ▸
      hsub (by rw [← Set.mem_preimage, he_ball]; exact circleMap_mem_closedBall z₀ hr θ)
    have hdR_θ : DifferentiableAt ℝ R (circleCurve p₀ r θ) :=
      ((hR _ hγθ_mem).contDiffAt (hU.mem_nhds hγθ_mem)).differentiableAt (by norm_num)
    have hγ_diff : DifferentiableAt ℝ (circleCurve p₀ r) θ :=
      (differentiableAt_const p₀).add (differentiableAt_toLp_pair
        ((differentiableAt_const r).mul Real.differentiableAt_cos)
        ((differentiableAt_const r).mul Real.differentiableAt_sin))
    have hd0 : deriv (fun t ↦ circleCurve p₀ r t 0) θ = -r * Real.sin θ := by
      rw [show (fun t ↦ circleCurve p₀ r t 0) = fun t ↦ p₀ 0 + r * Real.cos t from
        funext fun t ↦ by simp [circleCurve_def],
        (((Real.hasDerivAt_cos θ).const_mul r).const_add (p₀ 0)).deriv]; ring
    have hd1 : deriv (fun t ↦ circleCurve p₀ r t 1) θ = r * Real.cos θ := by
      rw [show (fun t ↦ circleCurve p₀ r t 1) = fun t ↦ p₀ 1 + r * Real.sin t from
        funext fun t ↦ by simp [circleCurve_def],
        (((Real.hasDerivAt_sin θ).const_mul r).const_add (p₀ 1)).deriv]
    have hdx_eval : dxC (fun _ ↦ circleMap 0 r θ * Complex.I) = -r * Real.sin θ := by
      simp [dxC, circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hdy_eval : dyC (fun _ ↦ circleMap 0 r θ * Complex.I) = r * Real.cos θ := by
      simp [dyC, circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [dω, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, he_circle θ, hdx_eval, hdy_eval,
      inner_outwardUnitConormal_mul_curveLineElement W hdR_θ hγ_diff (hcurv_p _ hγθ_mem),
      hd0, hd1, F₁, F₂]; ring
  rw [← hlhs, ← hrhs, hstokes]

private lemma setIntegral_partialDeriv_eq_zero_of_compact_support {F : ℝ² → ℝ} {U M K : Set ℝ²}
    (hU : IsOpen U) (hM : IsCompact M) (hK : IsClosed K) (hKM : K ⊆ interior M)
    (hMU : M ⊆ U) (hF : ContDiffOn ℝ 1 F U) (hzero : ∀ q, q ∉ K → F q = 0) (i : Fin 2) :
    (∫ q in M, Curvilinear.partialDeriv i F q) = 0 := by
  let g : ℝ² → ℝ := M.indicator F
  have hg_diff : ∀ q, HasFDerivAt g (M.indicator (fderiv ℝ F) q) q := fun q ↦ by
    by_cases hq_int : q ∈ interior M
    · have hqM := interior_subset hq_int; have hqU := hMU hqM
      have hdF :=
        ((hF.differentiableOn one_ne_zero q hqU).differentiableAt (hU.mem_nhds hqU)).hasFDerivAt
      have hev : g =ᶠ[𝓝 q] F := Filter.Eventually.mono (isOpen_interior.mem_nhds hq_int)
        fun _ hy ↦ Set.indicator_of_mem (interior_subset hy) F
      simpa [Set.indicator_of_mem hqM] using hdF.congr_of_eventuallyEq hev
    · have hqK : q ∉ K := fun h ↦ hq_int (hKM h)
      have hev_g : g =ᶠ[𝓝 q] 0 := by
        filter_upwards [hK.isOpen_compl.mem_nhds hqK] with y hy
        by_cases hyM : y ∈ M <;> simp [g, hyM, hzero y hy]
      have hfd_zero : M.indicator (fderiv ℝ F) q = 0 := by
        by_cases hqM : q ∈ M
        · rw [Set.indicator_of_mem hqM]
          have hev_F : F =ᶠ[𝓝 q] 0 :=
            Filter.Eventually.mono (hK.isOpen_compl.mem_nhds hqK) fun y hy ↦ hzero y hy
          simpa using (hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq hev_F |>.fderiv
        · exact Set.indicator_of_notMem hqM _
      rw [hfd_zero]; exact (hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq hev_g
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun q ↦
    (hg_diff q).differentiableAt.continuousAt
  have hzero_all := TauCeti.integral_apply_eq_zero_of_hasFDerivAt_off_countable
    (μ := volume) countable_empty hg_cont
    (HasCompactSupport.intro hM fun q hqM ↦ Set.indicator_of_notMem hqM F) (fun q _ ↦ hg_diff q)
    (EuclideanSpace.single i 1)
  have hcompl : ∀ q, q ∉ M → (M.indicator (fderiv ℝ F) q) (EuclideanSpace.single i 1) = 0 :=
    fun q hqM ↦ by simp [Set.indicator_of_notMem hqM]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl] at hzero_all
  refine (setIntegral_congr_fun hM.measurableSet fun q hqM ↦ ?_).trans hzero_all
  simp [Curvilinear.partialDeriv_eq_fderiv, Set.indicator_of_mem hqM]

/-- **Compactly Supported Surface Divergence Vanishing**:
On any compact parameter set `M ⊆ U`, if `W` is `C¹` on `U` with `tsupport W ⊆ interior M`, then
`surfaceIntegral R M (curvatureLineDiv R W) = 0`. -/
theorem surfaceIntegral_curvatureLineDiv_eq_zero_of_tsupport_subset {R W : ℝ² → ℝ³} {U M : Set ℝ²}
    (hU : IsOpen U) (hM : IsCompact M) (hsub : M ⊆ U) (hR : ContDiffOn ℝ 2 R U)
    (hcurv : IsCurvatureLineOn R U) (hW : ContDiffOn ℝ 1 W U) (htsupp : tsupport W ⊆ interior M) :
    surfaceIntegral R M (curvatureLineDiv R W) = 0 := by
  have hcurv_p : ∀ p ∈ U, IsCurvatureLineAt R p := (isCurvatureLineOn_iff R U).mp hcurv
  have ⟨he1_cd, he2_cd, hA1_cd, hA2_cd, _⟩ :=
    contDiffOn_frame_components hU hR fun p hp ↦ (hcurv_p p hp).1
  let F₁ : ℝ² → ℝ := fun q ↦ inner ℝ (W q) (unitTangent1 R q) * scaleFactor2 R q
  let F₂ : ℝ² → ℝ := fun q ↦ inner ℝ (W q) (unitTangent2 R q) * scaleFactor1 R q
  have hF₁_cd : ContDiffOn ℝ 1 F₁ U := (hW.inner ℝ he1_cd).mul hA2_cd
  have hF₂_cd : ContDiffOn ℝ 1 F₂ U := (hW.inner ℝ he2_cd).mul hA1_cd
  have hcongr : surfaceIntegral R M (curvatureLineDiv R W) =
      ∫ q in M, (Curvilinear.partialDeriv 0 F₁ q + Curvilinear.partialDeriv 1 F₂ q) := by
    rw [surfaceIntegral_def]; refine setIntegral_congr_fun hM.measurableSet fun q hqM ↦ ?_
    have hq := hcurv_p q (hsub hqM)
    rw [curvatureLineDiv_def, areaElement_eq_mul_scaleFactors hq]; dsimp only [F₁, F₂]
    rw [mul_comm _ (scaleFactor1 R q * scaleFactor2 R q), ← mul_assoc,
      mul_inv_cancel₀ (mul_pos hq.scaleFactor1_pos hq.scaleFactor2_pos).ne', one_mul]
  rw [hcongr, integral_add
      (((continuousOn_partialDeriv_local hU hF₁_cd 0).mono hsub).integrableOn_compact hM)
      (((continuousOn_partialDeriv_local hU hF₂_cd 1).mono hsub).integrableOn_compact hM),
    setIntegral_partialDeriv_eq_zero_of_compact_support hU hM (isClosed_tsupport W) htsupp hsub
      hF₁_cd (fun q hq ↦ by simp [F₁, image_eq_zero_of_notMem_tsupport hq]) 0,
    setIntegral_partialDeriv_eq_zero_of_compact_support hU hM (isClosed_tsupport W) htsupp hsub
      hF₂_cd (fun q hq ↦ by simp [F₂, image_eq_zero_of_notMem_tsupport hq]) 1,
    add_zero]

private lemma contDiffOn_normalCross_prod {R V : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hV : ContDiffOn ℝ 2 V U)
    {W : Set (ℝ × ℝ²)} (hWU : ∀ z ∈ W, z.2 ∈ U) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ² ↦ normalCross (fun q ↦ R q + z.1 • V q) z.2) W := by
  have hP_cd : ContDiffOn ℝ 1 (Prod.snd : ℝ × ℝ² → ℝ²) W := (contDiff_snd (n := 1)).contDiffOn
  have hfst_cd : ContDiffOn ℝ 1 (Prod.fst : ℝ × ℝ² → ℝ) W := (contDiff_fst (n := 1)).contDiffOn
  have htR : ∀ i, ContDiffOn ℝ 1 (fun q ↦ paramTangent R q i) U := fun i p hp ↦
    (contDiffAt_paramTangent ((hR p hp).contDiffAt (hU.mem_nhds hp)) i).contDiffWithinAt
  have htV : ∀ i, ContDiffOn ℝ 1 (fun q ↦ paramTangent V q i) U := fun i p hp ↦
    (contDiffAt_paramTangent ((hV p hp).contDiffAt (hU.mem_nhds hp)) i).contDiffWithinAt
  let A : ℝ × ℝ² → ℝ³ := fun z ↦ paramTangent R z.2 0 + z.1 • paramTangent V z.2 0
  let B : ℝ × ℝ² → ℝ³ := fun z ↦ paramTangent R z.2 1 + z.1 • paramTangent V z.2 1
  have hA : ContDiffOn ℝ 1 A W :=
    ((htR 0).comp hP_cd hWU).add (hfst_cd.smul ((htV 0).comp hP_cd hWU))
  have hB : ContDiffOn ℝ 1 B W :=
    ((htR 1).comp hP_cd hWU).add (hfst_cd.smul ((htV 1).comp hP_cd hWU))
  let pr : Fin 3 → ℝ³ →L[ℝ] ℝ := fun k ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k
  have hAc : ∀ k, ContDiffOn ℝ 1 (fun z ↦ pr k (A z)) W := fun k ↦
    ((pr k).contDiff (n := 1)).contDiffOn.comp hA (mapsTo_univ _ _)
  have hBc : ∀ k, ContDiffOn ℝ 1 (fun z ↦ pr k (B z)) W := fun k ↦
    ((pr k).contDiff (n := 1)).contDiffOn.comp hB (mapsTo_univ _ _)
  refine ((((((hAc 1).mul (hBc 2)).sub ((hAc 2).mul (hBc 1))).smul
    (contDiffOn_const (c := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))).add
    ((((hAc 2).mul (hBc 0)).sub ((hAc 0).mul (hBc 2))).smul
      (contDiffOn_const (c := EuclideanSpace.single (1 : Fin 3) (1 : ℝ))))).add
    ((((hAc 0).mul (hBc 1)).sub ((hAc 1).mul (hBc 0))).smul
      (contDiffOn_const (c := EuclideanSpace.single (2 : Fin 3) (1 : ℝ))))).congr fun z hz ↦ ?_
  have hzU : z.2 ∈ U := hWU z hz
  have hdR := ((hR z.2 hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by norm_num)
  have hdV := ((hV z.2 hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by norm_num)
  have hd_zV : DifferentiableAt ℝ (fun q ↦ z.1 • V q) z.2 := hdV.const_smul z.1
  have ht0 : paramTangent (fun q ↦ R q + z.1 • V q) z.2 0 = A z := by
    rw [← vecPartialDeriv_self, vecPartialDeriv_add hdR hd_zV 0,
      vecPartialDeriv_const_smul z.1 hdV 0, vecPartialDeriv_self, vecPartialDeriv_self]
  have ht1 : paramTangent (fun q ↦ R q + z.1 • V q) z.2 1 = B z := by
    rw [← vecPartialDeriv_self, vecPartialDeriv_add hdR hd_zV 1,
      vecPartialDeriv_const_smul z.1 hdV 1, vecPartialDeriv_self, vecPartialDeriv_self]
  rw [normalCross_def, ht0, ht1]; ext k; fin_cases k <;> simp [cross_apply, pr]

private lemma open_tube_around_compact_set_variation {R V : ℝ² → ℝ³} {U M : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) (hsub : M ⊆ U) :
    ∃ W : Set (ℝ × ℝ²), IsOpen W ∧ {0} ×ˢ M ⊆ W ∧
      (∀ z ∈ W, z.2 ∈ U) ∧
      (∀ z ∈ W, normalCross (fun q ↦ R q + z.1 • V q) z.2 ≠ 0) := by
  let U₂ : Set (ℝ × ℝ²) := Prod.snd ⁻¹' U
  have hU₂ : IsOpen U₂ := hU.preimage continuous_snd
  have hN₂_cont : ContinuousOn
      (fun z : ℝ × ℝ² ↦ normalCross (fun q ↦ R q + z.1 • V q) z.2) U₂ :=
    (contDiffOn_normalCross_prod hU hR hV fun _ hz ↦ hz).continuousOn
  refine ⟨U₂ ∩ (fun z : ℝ × ℝ² ↦ normalCross (fun q ↦ R q + z.1 • V q) z.2) ⁻¹' {0}ᶜ,
    hN₂_cont.isOpen_inter_preimage hU₂ isOpen_compl_singleton, fun z hz ↦ ?_,
    fun _ hz ↦ hz.1, fun _ hz ↦ hz.2⟩
  have hzU : z ∈ U₂ := hsub hz.2
  exact ⟨hzU, by simpa [Set.mem_singleton_iff.mp hz.1] using
    ((isCurvatureLineOn_iff R U).mp hcurv z.2 hzU).1⟩

private lemma contDiffOn_variation_fields {R V : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    ContDiffOn ℝ 1 (tangentialPart R V) U ∧
      ContDiffOn ℝ 1 (normalComp R V) U ∧
      ContDiffOn ℝ 1 (fun q ↦
        inner ℝ (R q) (unitNormal R q) • tangentialPart R V q - normalComp R V q • R q) U := by
  have hcurv_p := (isCurvatureLineOn_iff R U).mp hcurv
  have ⟨he1, he2, _, _, hN⟩ := contDiffOn_frame_components hU hR fun p hp ↦ (hcurv_p p hp).1
  have hη : ContDiffOn ℝ 1 (tangentialPart R V) U := by
    have heq : tangentialPart R V = fun p ↦
        inner ℝ (V p) (unitTangent1 R p) • unitTangent1 R p +
          inner ℝ (V p) (unitTangent2 R p) • unitTangent2 R p :=
      funext fun p ↦ by rw [tangentialPart_def, tangentialComp1_def, tangentialComp2_def]
    rw [heq]
    exact (((hV.of_le (by norm_num)).inner ℝ he1).smul he1).add
      (((hV.of_le (by norm_num)).inner ℝ he2).smul he2)
  have hvn : ContDiffOn ℝ 1 (normalComp R V) U := by
    rw [show normalComp R V = fun q ↦ inner ℝ (V q) (unitNormal R q) from
      funext (normalComp_def R V)]
    exact (hV.of_le (by norm_num)).inner ℝ hN
  exact ⟨hη, hvn,
    (((hR.of_le (by norm_num)).inner ℝ hN).smul hη).sub (hvn.smul (hR.of_le (by norm_num)))⟩

private lemma continuousOn_meanCurvature_local {R : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U) :
    ContinuousOn (meanCurvature R) U := by
  have hcurv_p := (isCurvatureLineOn_iff R U).mp hcurv
  have ⟨he1, he2, hA1, hA2, hN⟩ := contDiffOn_frame_components hU hR fun p hp ↦ (hcurv_p p hp).1
  have hh_c : ContinuousOn (hCirc R) U :=
    (((hN.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      (continuousOn_const (c := EuclideanSpace.single (0 : Fin 2) 1))).inner
      he1.continuousOn).congr fun p _ ↦ by rw [hCirc_def, vecPartialDeriv_def]
  have hk_c : ContinuousOn (kCirc R) U :=
    (((hN.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      (continuousOn_const (c := EuclideanSpace.single (1 : Fin 2) 1))).inner
      he2.continuousOn).congr fun p _ ↦ by rw [kCirc_def, vecPartialDeriv_def]
  exact ((continuousOn_const (c := (1 / 2 : ℝ))).mul
    (((hh_c.neg.div hA1.continuousOn fun p hp ↦ (hcurv_p p hp).scaleFactor1_pos.ne')).add
      (hk_c.neg.div hA2.continuousOn fun p hp ↦ (hcurv_p p hp).scaleFactor2_pos.ne'))).congr
    fun p hp ↦ by
      rw [meanCurvature_eq_half_sum_principalCurvatures ((hR p hp).contDiffAt (hU.mem_nhds hp))
        (hcurv_p p hp), principalCurvature1_def, principalCurvature2_def]; rfl

private lemma hasDerivAt_surfaceArea_compact {R V : ℝ² → ℝ³} {U M : Set ℝ²}
    (hU : IsOpen U) (hM : IsCompact M) (hsub : M ⊆ U)
    (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U) (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ surfaceArea (fun q ↦ R q + t • V q) M)
      (-2 * surfaceIntegral R M (fun q ↦ meanCurvature R q * inner ℝ (V q) (unitNormal R q)) +
        surfaceIntegral R M (curvatureLineDiv R (tangentialPart R V))) 0 := by
  obtain ⟨W, hWo, hsubW, hWU, hWnc⟩ := open_tube_around_compact_set_variation hU hR hcurv hV hsub
  let G : ℝ × ℝ² → ℝ := fun z ↦ areaElement (fun q ↦ R q + z.1 • V q) z.2
  have hG_cd : ContDiffOn ℝ 1 G W :=
    ((contDiffOn_normalCross_prod hU hR hV hWU).norm ℝ hWnc).congr
      fun _ _ ↦ areaElement_eq_norm_normalCross _ _
  have hdiff := hasDerivAt_setIntegral_compact hWo hG_cd hM hsubW
  have ⟨hη_cd, hvn_cd, _⟩ := contDiffOn_variation_fields hU hR hcurv hV
  have hcongr_deriv :
      (∫ q in M, deriv (fun s : ℝ ↦ G (s, q)) 0) =
      -2 * surfaceIntegral R M (fun q ↦ meanCurvature R q * inner ℝ (V q) (unitNormal R q)) +
        surfaceIntegral R M (curvatureLineDiv R (tangentialPart R V)) := by
    have hpt : ∀ q ∈ M,
        deriv (fun s : ℝ ↦ G (s, q)) 0 =
          (-2 : ℝ) * (meanCurvature R q * inner ℝ (V q) (unitNormal R q) * areaElement R q) +
            curvatureLineDiv R (tangentialPart R V) q * areaElement R q := fun q hqM ↦ by
      have hqU : q ∈ U := hsub hqM
      have hd := (hasDerivAt_areaElement_div_sub_two_meanCurvature hU hqU
        ((hR q hqU).contDiffAt (hU.mem_nhds hqU)) hcurv
        (((hV q hqU).contDiffAt (hU.mem_nhds hqU)).differentiableAt (by norm_num))).deriv
      rw [show (fun s : ℝ ↦ G (s, q)) = fun s : ℝ ↦ areaElement (fun y ↦ R y + s • V y) q from rfl,
        hd, normalComp_def]; ring
    have hi1 : IntegrableOn
        (fun q ↦ (-2 : ℝ) * (meanCurvature R q * inner ℝ (V q) (unitNormal R q) *
          areaElement R q)) M :=
      (((continuousOn_const (c := (-2 : ℝ))).mul
        (((continuousOn_meanCurvature_local hU hR hcurv).mul
          (hvn_cd.continuousOn.congr fun q _ ↦ normalComp_def R V q)).mul
          (continuousOn_areaElement_local hU hR))).mono hsub).integrableOn_compact hM
    have hi2 : IntegrableOn
        (fun q ↦ curvatureLineDiv R (tangentialPart R V) q * areaElement R q) M :=
      (((continuousOn_curvatureLineDiv_local hU hR hcurv hη_cd).mul
        (continuousOn_areaElement_local hU hR)).mono hsub).integrableOn_compact hM
    rw [setIntegral_congr_fun hM.measurableSet hpt, integral_add hi1 hi2,
      integral_const_mul, ← surfaceIntegral_def, ← surfaceIntegral_def]
  simpa only [surfaceArea_def, G, hcongr_deriv] using hdiff

private lemma hasDerivAt_surfaceVolume_compact {R V : ℝ² → ℝ³} {U M : Set ℝ²}
    (hU : IsOpen U) (hM : IsCompact M) (hsub : M ⊆ U)
    (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U) (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ surfaceVolume (fun q ↦ R q + t • V q) M)
      (surfaceIntegral R M (normalComp R V) +
        (1 / 3 : ℝ) * surfaceIntegral R M (curvatureLineDiv R
          (fun q ↦ inner ℝ (R q) (unitNormal R q) • tangentialPart R V q -
            normalComp R V q • R q))) 0 := by
  obtain ⟨W, hWo, hsubW, hWU, _⟩ := open_tube_around_compact_set_variation hU hR hcurv hV hsub
  have hPos_cd : ContDiffOn ℝ 1 (fun z : ℝ × ℝ² ↦ R z.2 + z.1 • V z.2) W :=
    ((hR.of_le (by norm_num)).comp (contDiff_snd (n := 1)).contDiffOn hWU).add
      ((contDiff_fst (n := 1)).contDiffOn.smul
        ((hV.of_le (by norm_num)).comp (contDiff_snd (n := 1)).contDiffOn hWU))
  let G : ℝ × ℝ² → ℝ := fun z ↦
    inner ℝ (R z.2 + z.1 • V z.2) (normalCross (fun q ↦ R q + z.1 • V q) z.2)
  have hdiff := (hasDerivAt_setIntegral_compact hWo
    (hPos_cd.inner ℝ (contDiffOn_normalCross_prod hU hR hV hWU)) hM hsubW).const_mul (1 / 3 : ℝ)
  have ⟨_, hvn_cd, hZ_cd⟩ := contDiffOn_variation_fields hU hR hcurv hV
  let Z : ℝ² → ℝ³ := fun q ↦
    inner ℝ (R q) (unitNormal R q) • tangentialPart R V q - normalComp R V q • R q
  have hZ_eq : Z = fun q ↦
      -normalComp R V q • R q + inner ℝ (R q) (unitNormal R q) • tangentialPart R V q := by
    funext q; simp only [Z, neg_smul, sub_eq_add_neg, add_comm]
  have hcongr_deriv :
      (1 / 3 : ℝ) * (∫ q in M, deriv (fun s : ℝ ↦ G (s, q)) 0) =
      surfaceIntegral R M (normalComp R V) +
        (1 / 3 : ℝ) * surfaceIntegral R M (curvatureLineDiv R Z) := by
    have hpt : ∀ q ∈ M,
        deriv (fun s : ℝ ↦ G (s, q)) 0 =
          (3 : ℝ) * (normalComp R V q * areaElement R q) +
            curvatureLineDiv R Z q * areaElement R q := fun q hqM ↦ by
      have hqU : q ∈ U := hsub hqM
      have hd := (hasDerivAt_inner_position_normalCross hU hqU
        ((hR q hqU).contDiffAt (hU.mem_nhds hqU)) hcurv
        (((hV q hqU).contDiffAt (hU.mem_nhds hqU)).differentiableAt (by norm_num))).deriv
      rw [show (fun s : ℝ ↦ G (s, q)) =
          fun s : ℝ ↦ inner ℝ (R q + s • V q) (normalCross (fun y ↦ R y + s • V y) q) from rfl,
        hd, hZ_eq]; ring
    have hi1 : IntegrableOn (fun q ↦ (3 : ℝ) * (normalComp R V q * areaElement R q)) M :=
      (((continuousOn_const (c := (3 : ℝ))).mul (hvn_cd.continuousOn.mul
        (continuousOn_areaElement_local hU hR))).mono hsub).integrableOn_compact hM
    have hi2 : IntegrableOn (fun q ↦ curvatureLineDiv R Z q * areaElement R q) M :=
      (((continuousOn_curvatureLineDiv_local hU hR hcurv hZ_cd).mul
        (continuousOn_areaElement_local hU hR)).mono hsub).integrableOn_compact hM
    rw [setIntegral_congr_fun hM.measurableSet hpt, integral_add hi1 hi2,
      integral_const_mul, ← surfaceIntegral_def, ← surfaceIntegral_def]; ring
  simpa only [surfaceVolume_def, G, Z, hcongr_deriv] using hdiff

/-- **Smooth Cornerless Disk First Variation of Area**:
On `Metric.closedBall p₀ r ⊆ U` (`0 ≤ r`), for `C²` curvature-line `R` and `C²` variation `V`,
`d/dt|_{t=0} surfaceArea (R + t • V) (Metric.closedBall p₀ r) =
  -2 * surfaceIntegral R (Metric.closedBall p₀ r) (fun q ↦ H(q) ⟨V(q), N(q)⟩) +
    curveConormalFlux R (tangentialPart R V) (circleCurve p₀ r) (-π) π`. -/
theorem hasDerivAt_closedBall_surfaceArea {R V : ℝ² → ℝ³} {U : Set ℝ²} {p₀ : ℝ²} {r : ℝ}
    (hU : IsOpen U) (hr : 0 ≤ r) (hsub : Metric.closedBall p₀ r ⊆ U)
    (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U) (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ surfaceArea (fun q ↦ R q + t • V q) (Metric.closedBall p₀ r))
      (-2 * surfaceIntegral R (Metric.closedBall p₀ r)
          (fun q ↦ meanCurvature R q * inner ℝ (V q) (unitNormal R q)) +
        curveConormalFlux R (tangentialPart R V) (circleCurve p₀ r) (-Real.pi) Real.pi) 0 := by
  have ⟨hη_cd, _, _⟩ := contDiffOn_variation_fields hU hR hcurv hV
  rw [← closedBall_surfaceIntegral_curvatureLineDiv hU hr hsub hR hcurv hη_cd]
  exact hasDerivAt_surfaceArea_compact hU (isCompact_closedBall p₀ r) hsub hR hcurv hV

/-- **Smooth Cornerless Disk First Variation of Volume**:
On `Metric.closedBall p₀ r ⊆ U` (`0 ≤ r`), for `C²` curvature-line `R` and `C²` variation `V`,
`d/dt|_{t=0} surfaceVolume (R + t • V) (Metric.closedBall p₀ r) =
  surfaceIntegral R (Metric.closedBall p₀ r) (normalComp R V) +
    (1 / 3) * curveConormalFlux R (fun q ↦ ⟨R(q), N(q)⟩ • η(q) - vₙ(q) • R(q))
      (circleCurve p₀ r) (-π) π`. -/
theorem hasDerivAt_closedBall_surfaceVolume {R V : ℝ² → ℝ³} {U : Set ℝ²} {p₀ : ℝ²} {r : ℝ}
    (hU : IsOpen U) (hr : 0 ≤ r) (hsub : Metric.closedBall p₀ r ⊆ U)
    (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U) (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ surfaceVolume (fun q ↦ R q + t • V q) (Metric.closedBall p₀ r))
      (surfaceIntegral R (Metric.closedBall p₀ r) (normalComp R V) +
        (1 / 3 : ℝ) * curveConormalFlux R
          (fun q ↦ inner ℝ (R q) (unitNormal R q) • tangentialPart R V q -
            normalComp R V q • R q)
          (circleCurve p₀ r) (-Real.pi) Real.pi) 0 := by
  have ⟨_, _, hZ_cd⟩ := contDiffOn_variation_fields hU hR hcurv hV
  rw [← closedBall_surfaceIntegral_curvatureLineDiv hU hr hsub hR hcurv hZ_cd]
  exact hasDerivAt_surfaceVolume_compact hU (isCompact_closedBall p₀ r) hsub hR hcurv hV

/-- **Interior First Variation of Area on Arbitrary Compact Domains**:
For compact `M ⊆ U` and `C²` variation `V` with `tsupport V ⊆ interior M`, `d/dt|_{t=0}
surfaceArea (R + t • V) M = -2 * surfaceIntegral R M (fun q ↦ meanCurvature R q * ⟨V q, N q⟩)`. -/
theorem hasDerivAt_surfaceArea_of_tsupport_subset {R V : ℝ² → ℝ³} {U M : Set ℝ²}
    (hU : IsOpen U) (hM : IsCompact M) (hsub : M ⊆ U)
    (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) (htsupp : tsupport V ⊆ interior M) :
    HasDerivAt (fun t : ℝ ↦ surfaceArea (fun q ↦ R q + t • V q) M)
      (-2 * surfaceIntegral R M
        (fun q ↦ meanCurvature R q * inner ℝ (V q) (unitNormal R q))) 0 := by
  have ⟨hη_cd, _, _⟩ := contDiffOn_variation_fields hU hR hcurv hV
  have htsupp_η : tsupport (tangentialPart R V) ⊆ interior M :=
    (closure_minimal (fun q hq ↦ subset_tsupport V (Function.mem_support.mpr fun hVq ↦
      Function.mem_support.mp hq (by
        rw [tangentialPart_def, tangentialComp1_def, tangentialComp2_def, hVq]; simp)))
      (isClosed_tsupport V)).trans htsupp
  have hdiv := surfaceIntegral_curvatureLineDiv_eq_zero_of_tsupport_subset hU hM hsub hR hcurv
    hη_cd htsupp_η
  simpa [hdiv] using hasDerivAt_surfaceArea_compact hU hM hsub hR hcurv hV

/-- **Interior First Variation of Volume on Arbitrary Compact Domains**:
For compact `M ⊆ U` and `C²` variation `V` with `tsupport V ⊆ interior M`,
`d/dt|_{t=0} surfaceVolume (R + t • V) M = surfaceIntegral R M (normalComp R V)`. -/
theorem hasDerivAt_surfaceVolume_of_tsupport_subset {R V : ℝ² → ℝ³} {U M : Set ℝ²}
    (hU : IsOpen U) (hM : IsCompact M) (hsub : M ⊆ U)
    (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) (htsupp : tsupport V ⊆ interior M) :
    HasDerivAt (fun t : ℝ ↦ surfaceVolume (fun q ↦ R q + t • V q) M)
      (surfaceIntegral R M (normalComp R V)) 0 := by
  have ⟨_, _, hZ_cd⟩ := contDiffOn_variation_fields hU hR hcurv hV
  let Z : ℝ² → ℝ³ := fun q ↦
    inner ℝ (R q) (unitNormal R q) • tangentialPart R V q - normalComp R V q • R q
  have htsupp_Z : tsupport Z ⊆ interior M :=
    (closure_minimal (fun q hq ↦ subset_tsupport V (Function.mem_support.mpr fun hVq ↦
      Function.mem_support.mp hq (by
        simp only [Z]; rw [tangentialPart_def, tangentialComp1_def, tangentialComp2_def,
          normalComp_def, hVq]; simp))) (isClosed_tsupport V)).trans htsupp
  have hdiv := surfaceIntegral_curvatureLineDiv_eq_zero_of_tsupport_subset hU hM hsub hR hcurv
    hZ_cd htsupp_Z
  simpa [Z, hdiv] using hasDerivAt_surfaceVolume_compact hU hM hsub hR hcurv hV

end SurfaceIntegralsAndVariations

end Papers.arxiv_2401_07486

end
