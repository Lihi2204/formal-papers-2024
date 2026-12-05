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

public import Papers.arxiv_2401_07486.CurvatureLine

/-!
# Strain-Displacement Relations in Curvature-Line Coordinates

Finite and infinitesimal strain-displacement relations, deformed tangent expansions, the area
variation divergence relation `ε̄₁ + ε̄₂ = div η - 2 H vₙ`, and a non-degenerate circular cylinder
curvature-line witness.

## Main declarations

- `Papers.arxiv_2401_07486.displacementVec`, `Papers.arxiv_2401_07486.normalStrain1`,
  `Papers.arxiv_2401_07486.normalStrain2`, `Papers.arxiv_2401_07486.shearStrain1`,
  `Papers.arxiv_2401_07486.shearStrain2`, `Papers.arxiv_2401_07486.shearStrain`,
  `Papers.arxiv_2401_07486.rotStrain1`, `Papers.arxiv_2401_07486.rotStrain2`,
  `Papers.arxiv_2401_07486.deform_paramTangent_0`,
  `Papers.arxiv_2401_07486.deform_paramTangent_1`.
- `Papers.arxiv_2401_07486.tangentialComp1`, `Papers.arxiv_2401_07486.tangentialComp2`,
  `Papers.arxiv_2401_07486.normalComp`, `Papers.arxiv_2401_07486.tangentialPart`,
  `Papers.arxiv_2401_07486.eq_tangentialPart_add_normalComp`,
  `Papers.arxiv_2401_07486.displacementVec_variation_eq`,
  `Papers.arxiv_2401_07486.infNormalStrain1`, `Papers.arxiv_2401_07486.infNormalStrain2`,
  `Papers.arxiv_2401_07486.infShearStrain1`, `Papers.arxiv_2401_07486.infShearStrain2`,
  `Papers.arxiv_2401_07486.infRotStrain1`, `Papers.arxiv_2401_07486.infRotStrain2`,
  `Papers.arxiv_2401_07486.deform_variation_paramTangent_0`,
  `Papers.arxiv_2401_07486.deform_variation_paramTangent_1`,
  `Papers.arxiv_2401_07486.infNormalStrain1_add_infNormalStrain2`.
- `Papers.arxiv_2401_07486.cylinderParam`, `Papers.arxiv_2401_07486.contDiff_cylinderParam`,
  `Papers.arxiv_2401_07486.isCurvatureLineOn_cylinderParam`,
  `Papers.arxiv_2401_07486.principalCurvature1_ne_principalCurvature2_cylinderParam`.

## Source correspondence

Corresponds to Section 3 and Lemma 4.2 of `variation.tex` (`arXiv:2401.07486v1`).

## Formalization notes

None.
-/

@[expose] public section

open Matrix PaperLib Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2401_07486

open ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Finite and infinitesimal strain-displacement relations -/

section StrainDisplacement

/-- Displacement vector `Δ = u e₁ + v e₂ + w N`. -/
def displacementVec (R : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (p : ℝ²) : ℝ³ :=
  u p • unitTangent1 R p + v p • unitTangent2 R p + w p • unitNormal R p
/-- Defining formula for `Papers.arxiv_2401_07486.displacementVec`. -/
theorem displacementVec_def (R : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (p : ℝ²) :
    displacementVec R u v w p =
      u p • unitTangent1 R p + v p • unitTangent2 R p + w p • unitNormal R p := rfl

/-- First finite normal strain `ε₁ = A₁⁻¹ (u_α + p v + H_∘ w)`. -/
def normalStrain1 (R : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (p : ℝ²) : ℝ :=
  (scaleFactor1 R p)⁻¹ * (Curvilinear.partialDeriv 0 u p + pCoeff R p * v p + hCirc R p * w p)
/-- Defining formula for `Papers.arxiv_2401_07486.normalStrain1`. -/
theorem normalStrain1_def (R : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (p : ℝ²) :
    normalStrain1 R u v w p =
      (scaleFactor1 R p)⁻¹ *
        (Curvilinear.partialDeriv 0 u p + pCoeff R p * v p + hCirc R p * w p) := rfl

/-- Second finite normal strain `ε₂ = A₂⁻¹ (v_β + q u + K_∘ w)`. -/
def normalStrain2 (R : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (p : ℝ²) : ℝ :=
  (scaleFactor2 R p)⁻¹ * (Curvilinear.partialDeriv 1 v p + qCoeff R p * u p + kCirc R p * w p)
/-- Defining formula for `Papers.arxiv_2401_07486.normalStrain2`. -/
theorem normalStrain2_def (R : ℝ² → ℝ³) (u v w : ℝ² → ℝ) (p : ℝ²) :
    normalStrain2 R u v w p =
      (scaleFactor2 R p)⁻¹ *
        (Curvilinear.partialDeriv 1 v p + qCoeff R p * u p + kCirc R p * w p) := rfl

/-- First finite shear strain component `ω₁ = A₁⁻¹ (v_α - p u)`. -/
def shearStrain1 (R : ℝ² → ℝ³) (u v : ℝ² → ℝ) (p : ℝ²) : ℝ :=
  (scaleFactor1 R p)⁻¹ * (Curvilinear.partialDeriv 0 v p - pCoeff R p * u p)
/-- Defining formula for `Papers.arxiv_2401_07486.shearStrain1`. -/
theorem shearStrain1_def (R : ℝ² → ℝ³) (u v : ℝ² → ℝ) (p : ℝ²) :
    shearStrain1 R u v p =
      (scaleFactor1 R p)⁻¹ * (Curvilinear.partialDeriv 0 v p - pCoeff R p * u p) := rfl

/-- Second finite shear strain component `ω₂ = A₂⁻¹ (u_β - q v)`. -/
def shearStrain2 (R : ℝ² → ℝ³) (u v : ℝ² → ℝ) (p : ℝ²) : ℝ :=
  (scaleFactor2 R p)⁻¹ * (Curvilinear.partialDeriv 1 u p - qCoeff R p * v p)
/-- Defining formula for `Papers.arxiv_2401_07486.shearStrain2`. -/
theorem shearStrain2_def (R : ℝ² → ℝ³) (u v : ℝ² → ℝ) (p : ℝ²) :
    shearStrain2 R u v p =
      (scaleFactor2 R p)⁻¹ * (Curvilinear.partialDeriv 1 u p - qCoeff R p * v p) := rfl

/-- Total finite shear strain `ω = ω₁ + ω₂`. -/
def shearStrain (R : ℝ² → ℝ³) (u v : ℝ² → ℝ) (p : ℝ²) : ℝ :=
  shearStrain1 R u v p + shearStrain2 R u v p
/-- Defining formula for `Papers.arxiv_2401_07486.shearStrain`. -/
theorem shearStrain_def (R : ℝ² → ℝ³) (u v : ℝ² → ℝ) (p : ℝ²) :
    shearStrain R u v p = shearStrain1 R u v p + shearStrain2 R u v p := rfl

/-- First finite rotation strain `ϑ = A₁⁻¹ (-w_α + H_∘ u)`. -/
def rotStrain1 (R : ℝ² → ℝ³) (u w : ℝ² → ℝ) (p : ℝ²) : ℝ :=
  (scaleFactor1 R p)⁻¹ * (-Curvilinear.partialDeriv 0 w p + hCirc R p * u p)
/-- Defining formula for `Papers.arxiv_2401_07486.rotStrain1`. -/
theorem rotStrain1_def (R : ℝ² → ℝ³) (u w : ℝ² → ℝ) (p : ℝ²) :
    rotStrain1 R u w p =
      (scaleFactor1 R p)⁻¹ * (-Curvilinear.partialDeriv 0 w p + hCirc R p * u p) := rfl

/-- Second finite rotation strain `ψ = A₂⁻¹ (-w_β + K_∘ v)`. -/
def rotStrain2 (R : ℝ² → ℝ³) (v w : ℝ² → ℝ) (p : ℝ²) : ℝ :=
  (scaleFactor2 R p)⁻¹ * (-Curvilinear.partialDeriv 1 w p + kCirc R p * v p)
/-- Defining formula for `Papers.arxiv_2401_07486.rotStrain2`. -/
theorem rotStrain2_def (R : ℝ² → ℝ³) (v w : ℝ² → ℝ) (p : ℝ²) :
    rotStrain2 R v w p =
      (scaleFactor2 R p)⁻¹ * (-Curvilinear.partialDeriv 1 w p + kCirc R p * v p) := rfl

private lemma vecPartialDeriv_displacementVec {R : ℝ² → ℝ³} {u v w : ℝ² → ℝ} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hnc : normalCross R p ≠ 0)
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (hw : DifferentiableAt ℝ w p)
    (i : Fin 2) :
    vecPartialDeriv i (displacementVec R u v w) p =
      (Curvilinear.partialDeriv i u p • unitTangent1 R p +
          u p • vecPartialDeriv i (unitTangent1 R) p) +
        (Curvilinear.partialDeriv i v p • unitTangent2 R p +
          v p • vecPartialDeriv i (unitTangent2 R) p) +
        (Curvilinear.partialDeriv i w p • unitNormal R p +
          w p • vecPartialDeriv i (unitNormal R) p) := by
  have hde1 := differentiableAt_unitTangent1 hR hnc
  have hde2 := differentiableAt_unitTangent2 hR hnc
  have hdN := differentiableAt_unitNormal hR hnc
  have h1 : DifferentiableAt ℝ (fun q ↦ u q • unitTangent1 R q) p := hu.smul hde1
  have h2 : DifferentiableAt ℝ (fun q ↦ v q • unitTangent2 R q) p := hv.smul hde2
  have h3 : DifferentiableAt ℝ (fun q ↦ w q • unitNormal R q) p := hw.smul hdN
  rw [show displacementVec R u v w =
      fun q ↦ (u q • unitTangent1 R q + v q • unitTangent2 R q) + w q • unitNormal R q from rfl,
    vecPartialDeriv_add (h1.fun_add h2) h3 i, vecPartialDeriv_add h1 h2 i,
    vecPartialDeriv_smul hu hde1 i, vecPartialDeriv_smul hv hde2 i, vecPartialDeriv_smul hw hdN i]

/-- Deformed first tangent expansion `A₁⁻¹ r_α = (1 + ε₁) e₁ + ω₁ e₂ - ϑ N` for `r = R + Δ`. -/
theorem deform_paramTangent_0 {R : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U)
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (hw : DifferentiableAt ℝ w p) :
    (scaleFactor1 R p)⁻¹ • paramTangent (fun q ↦ R q + displacementVec R u v w q) p 0 =
      (1 + normalStrain1 R u v w p) • unitTangent1 R p + shearStrain1 R u v p • unitTangent2 R p -
        rotStrain1 R u w p • unitNormal R p := by
  have h := hcurv p hp
  have hdΔ : DifferentiableAt ℝ (displacementVec R u v w) p :=
    ((hu.smul (differentiableAt_unitTangent1 hR h.1)).fun_add
      (hv.smul (differentiableAt_unitTangent2 hR h.1))).fun_add
      (hw.smul (differentiableAt_unitNormal hR h.1))
  have hr : paramTangent (fun q ↦ R q + displacementVec R u v w q) p 0 =
      paramTangent R p 0 + vecPartialDeriv 0 (displacementVec R u v w) p := by
    rw [← vecPartialDeriv_self, vecPartialDeriv_add (hR.differentiableAt (by norm_num)) hdΔ 0,
      vecPartialDeriv_self]
  rw [hr, paramTangent_zero_eq_scaleFactor1_smul h.1,
    vecPartialDeriv_displacementVec hR h.1 hu hv hw 0,
    gauss_unitTangent1_0 hU hp hR hcurv, vecPartialDeriv_unitTangent2_0 hR h,
    vecPartialDeriv_unitNormal_0 hR h, normalStrain1_def, shearStrain1_def, rotStrain1_def]
  simp only [smul_add, smul_sub, smul_smul, add_smul, one_smul]
  rw [inv_mul_cancel₀ h.scaleFactor1_pos.ne']; module

/-- Deformed second tangent expansion `A₂⁻¹ r_β = ω₂ e₁ + (1 + ε₂) e₂ - ψ N` for `r = R + Δ`. -/
theorem deform_paramTangent_1 {R : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U)
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (hw : DifferentiableAt ℝ w p) :
    (scaleFactor2 R p)⁻¹ • paramTangent (fun q ↦ R q + displacementVec R u v w q) p 1 =
      shearStrain2 R u v p • unitTangent1 R p + (1 + normalStrain2 R u v w p) • unitTangent2 R p -
        rotStrain2 R v w p • unitNormal R p := by
  have h := hcurv p hp
  have hdΔ : DifferentiableAt ℝ (displacementVec R u v w) p :=
    ((hu.smul (differentiableAt_unitTangent1 hR h.1)).fun_add
      (hv.smul (differentiableAt_unitTangent2 hR h.1))).fun_add
      (hw.smul (differentiableAt_unitNormal hR h.1))
  have hr : paramTangent (fun q ↦ R q + displacementVec R u v w q) p 1 =
      paramTangent R p 1 + vecPartialDeriv 1 (displacementVec R u v w) p := by
    rw [← vecPartialDeriv_self, vecPartialDeriv_add (hR.differentiableAt (by norm_num)) hdΔ 1,
      vecPartialDeriv_self]
  rw [hr, paramTangent_one_eq_scaleFactor2_smul h.1,
    vecPartialDeriv_displacementVec hR h.1 hu hv hw 1,
    vecPartialDeriv_unitTangent1_1 hR h, gauss_unitTangent2_1 hU hp hR hcurv,
    vecPartialDeriv_unitNormal_1 hR h, normalStrain2_def, shearStrain2_def, rotStrain2_def]
  simp only [smul_add, smul_sub, smul_smul, add_smul, one_smul]
  rw [inv_mul_cancel₀ h.scaleFactor2_pos.ne']; module

/-- First tangential component `v₁ = ⟨V, e₁⟩` of a variation vector field `V : ℝ² → ℝ³`. -/
def tangentialComp1 (R V : ℝ² → ℝ³) (p : ℝ²) : ℝ := inner ℝ (V p) (unitTangent1 R p)
/-- Defining formula for `Papers.arxiv_2401_07486.tangentialComp1`. -/
theorem tangentialComp1_def (R V : ℝ² → ℝ³) (p : ℝ²) :
    tangentialComp1 R V p = inner ℝ (V p) (unitTangent1 R p) := rfl

/-- Second tangential component `v₂ = ⟨V, e₂⟩` of a variation vector field `V : ℝ² → ℝ³`. -/
def tangentialComp2 (R V : ℝ² → ℝ³) (p : ℝ²) : ℝ := inner ℝ (V p) (unitTangent2 R p)
/-- Defining formula for `Papers.arxiv_2401_07486.tangentialComp2`. -/
theorem tangentialComp2_def (R V : ℝ² → ℝ³) (p : ℝ²) :
    tangentialComp2 R V p = inner ℝ (V p) (unitTangent2 R p) := rfl

/-- Normal component `vₙ = ⟨V, N⟩` of a variation vector field `V : ℝ² → ℝ³`. -/
def normalComp (R V : ℝ² → ℝ³) (p : ℝ²) : ℝ := inner ℝ (V p) (unitNormal R p)
/-- Defining formula for `Papers.arxiv_2401_07486.normalComp`. -/
theorem normalComp_def (R V : ℝ² → ℝ³) (p : ℝ²) :
    normalComp R V p = inner ℝ (V p) (unitNormal R p) := rfl

/-- Tangential part `η = v₁ e₁ + v₂ e₂` of a variation vector field `V : ℝ² → ℝ³`. -/
def tangentialPart (R V : ℝ² → ℝ³) (p : ℝ²) : ℝ³ :=
  tangentialComp1 R V p • unitTangent1 R p + tangentialComp2 R V p • unitTangent2 R p
/-- Defining formula for `Papers.arxiv_2401_07486.tangentialPart`. -/
theorem tangentialPart_def (R V : ℝ² → ℝ³) (p : ℝ²) :
    tangentialPart R V p =
      tangentialComp1 R V p • unitTangent1 R p + tangentialComp2 R V p • unitTangent2 R p := rfl

/-- Orthogonal decomposition `V = η + vₙ N` at a curvature-line point. -/
theorem eq_tangentialPart_add_normalComp {R : ℝ² → ℝ³} {p : ℝ²} (h : IsCurvatureLineAt R p)
    (V : ℝ² → ℝ³) : V p = tangentialPart R V p + normalComp R V p • unitNormal R p :=
  eq_inner_frame_basis h (V p)

/-- `displacementVec` on `(v₁, v₂, vₙ)` equals `V` at a curvature-line point. -/
theorem displacementVec_variation_eq {R : ℝ² → ℝ³} {p : ℝ²} (h : IsCurvatureLineAt R p)
    (V : ℝ² → ℝ³) :
    displacementVec R (tangentialComp1 R V) (tangentialComp2 R V) (normalComp R V) p = V p :=
  (eq_tangentialPart_add_normalComp h V).symm

/-- First infinitesimal normal strain `ε̄₁` associated with a variation field `V`. -/
def infNormalStrain1 (R V : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  normalStrain1 R (tangentialComp1 R V) (tangentialComp2 R V) (normalComp R V) p
/-- Defining formula for `Papers.arxiv_2401_07486.infNormalStrain1`. -/
theorem infNormalStrain1_def (R V : ℝ² → ℝ³) (p : ℝ²) :
    infNormalStrain1 R V p =
      (scaleFactor1 R p)⁻¹ *
        (Curvilinear.partialDeriv 0 (tangentialComp1 R V) p +
          pCoeff R p * tangentialComp2 R V p + hCirc R p * normalComp R V p) := rfl

/-- Second infinitesimal normal strain `ε̄₂` associated with a variation field `V`. -/
def infNormalStrain2 (R V : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  normalStrain2 R (tangentialComp1 R V) (tangentialComp2 R V) (normalComp R V) p
/-- Defining formula for `Papers.arxiv_2401_07486.infNormalStrain2`. -/
theorem infNormalStrain2_def (R V : ℝ² → ℝ³) (p : ℝ²) :
    infNormalStrain2 R V p =
      (scaleFactor2 R p)⁻¹ *
        (Curvilinear.partialDeriv 1 (tangentialComp2 R V) p +
          qCoeff R p * tangentialComp1 R V p + kCirc R p * normalComp R V p) := rfl

/-- First infinitesimal shear strain component `ω̄₁` associated with a variation field `V`. -/
def infShearStrain1 (R V : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  shearStrain1 R (tangentialComp1 R V) (tangentialComp2 R V) p
/-- Defining formula for `Papers.arxiv_2401_07486.infShearStrain1`. -/
theorem infShearStrain1_def (R V : ℝ² → ℝ³) (p : ℝ²) :
    infShearStrain1 R V p =
      (scaleFactor1 R p)⁻¹ *
        (Curvilinear.partialDeriv 0 (tangentialComp2 R V) p -
          pCoeff R p * tangentialComp1 R V p) := rfl

/-- Second infinitesimal shear strain component `ω̄₂` associated with a variation field `V`. -/
def infShearStrain2 (R V : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  shearStrain2 R (tangentialComp1 R V) (tangentialComp2 R V) p
/-- Defining formula for `Papers.arxiv_2401_07486.infShearStrain2`. -/
theorem infShearStrain2_def (R V : ℝ² → ℝ³) (p : ℝ²) :
    infShearStrain2 R V p =
      (scaleFactor2 R p)⁻¹ *
        (Curvilinear.partialDeriv 1 (tangentialComp1 R V) p -
          qCoeff R p * tangentialComp2 R V p) := rfl

/-- First infinitesimal rotation strain `ϑ̄` associated with a variation field `V`. -/
def infRotStrain1 (R V : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  rotStrain1 R (tangentialComp1 R V) (normalComp R V) p
/-- Defining formula for `Papers.arxiv_2401_07486.infRotStrain1`. -/
theorem infRotStrain1_def (R V : ℝ² → ℝ³) (p : ℝ²) :
    infRotStrain1 R V p =
      (scaleFactor1 R p)⁻¹ *
        (-Curvilinear.partialDeriv 0 (normalComp R V) p +
          hCirc R p * tangentialComp1 R V p) := rfl

/-- Second infinitesimal rotation strain `ψ̄` associated with a variation field `V`. -/
def infRotStrain2 (R V : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  rotStrain2 R (tangentialComp2 R V) (normalComp R V) p
/-- Defining formula for `Papers.arxiv_2401_07486.infRotStrain2`. -/
theorem infRotStrain2_def (R V : ℝ² → ℝ³) (p : ℝ²) :
    infRotStrain2 R V p =
      (scaleFactor2 R p)⁻¹ *
        (-Curvilinear.partialDeriv 1 (normalComp R V) p +
          kCirc R p * tangentialComp2 R V p) := rfl

/-- Scaling of finite `normalStrain1` under `t • V`: `ε₁(t V) = t * ε̄₁(V)`. -/
theorem normalStrain1_smul (R V : ℝ² → ℝ³) (t : ℝ) (p : ℝ²) :
    normalStrain1 R (fun q ↦ t * tangentialComp1 R V q)
      (fun q ↦ t * tangentialComp2 R V q) (fun q ↦ t * normalComp R V q) p =
      t * infNormalStrain1 R V p := by
  rw [normalStrain1_def, infNormalStrain1_def, Curvilinear.partialDeriv_const_mul]; ring

/-- Scaling of finite `normalStrain2` under `t • V`: `ε₂(t V) = t * ε̄₂(V)`. -/
theorem normalStrain2_smul (R V : ℝ² → ℝ³) (t : ℝ) (p : ℝ²) :
    normalStrain2 R (fun q ↦ t * tangentialComp1 R V q)
      (fun q ↦ t * tangentialComp2 R V q) (fun q ↦ t * normalComp R V q) p =
      t * infNormalStrain2 R V p := by
  rw [normalStrain2_def, infNormalStrain2_def, Curvilinear.partialDeriv_const_mul]; ring

/-- Scaling of finite `shearStrain1` under `t • V`: `ω₁(t V) = t * ω̄₁(V)`. -/
theorem shearStrain1_smul (R V : ℝ² → ℝ³) (t : ℝ) (p : ℝ²) :
    shearStrain1 R (fun q ↦ t * tangentialComp1 R V q)
      (fun q ↦ t * tangentialComp2 R V q) p = t * infShearStrain1 R V p := by
  rw [shearStrain1_def, infShearStrain1_def, Curvilinear.partialDeriv_const_mul]; ring

/-- Scaling of finite `shearStrain2` under `t • V`: `ω₂(t V) = t * ω̄₂(V)`. -/
theorem shearStrain2_smul (R V : ℝ² → ℝ³) (t : ℝ) (p : ℝ²) :
    shearStrain2 R (fun q ↦ t * tangentialComp1 R V q)
      (fun q ↦ t * tangentialComp2 R V q) p = t * infShearStrain2 R V p := by
  rw [shearStrain2_def, infShearStrain2_def, Curvilinear.partialDeriv_const_mul]; ring

/-- Scaling of finite `rotStrain1` under `t • V`: `ϑ(t V) = t * ϑ̄(V)`. -/
theorem rotStrain1_smul (R V : ℝ² → ℝ³) (t : ℝ) (p : ℝ²) :
    rotStrain1 R (fun q ↦ t * tangentialComp1 R V q)
      (fun q ↦ t * normalComp R V q) p = t * infRotStrain1 R V p := by
  rw [rotStrain1_def, infRotStrain1_def, Curvilinear.partialDeriv_const_mul]; ring

/-- Scaling of finite `rotStrain2` under `t • V`: `ψ(t V) = t * ψ̄(V)`. -/
theorem rotStrain2_smul (R V : ℝ² → ℝ³) (t : ℝ) (p : ℝ²) :
    rotStrain2 R (fun q ↦ t * tangentialComp2 R V q)
      (fun q ↦ t * normalComp R V q) p = t * infRotStrain2 R V p := by
  rw [rotStrain2_def, infRotStrain2_def, Curvilinear.partialDeriv_const_mul]; ring

private lemma eventuallyEq_linear_variation {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hcurv : IsCurvatureLineOn R U) (t : ℝ) :
    (fun q ↦ R q + t • V q) =ᶠ[𝓝 p]
      fun q ↦ R q + displacementVec R (fun y ↦ t * tangentialComp1 R V y)
        (fun y ↦ t * tangentialComp2 R V y) (fun y ↦ t * normalComp R V y) q := by
  filter_upwards [eventually_isCurvatureLineAt hU hp hcurv] with q hq
  rw [displacementVec_def]
  have hV_eq := eq_tangentialPart_add_normalComp hq V
  rw [tangentialPart_def] at hV_eq
  nth_rw 1 [hV_eq]; simp only [smul_add, smul_smul]

/-- Deformed first tangent expansion for `r = R + t • V`:
`A₁⁻¹ (R + t • V)_α = (1 + t ε̄₁) e₁ + t ω̄₁ e₂ - t ϑ̄ N`. -/
theorem deform_variation_paramTangent_0 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U)
    (hV : DifferentiableAt ℝ V p) (t : ℝ) :
    (scaleFactor1 R p)⁻¹ • paramTangent (fun q ↦ R q + t • V q) p 0 =
      (1 + t * infNormalStrain1 R V p) • unitTangent1 R p +
        (t * infShearStrain1 R V p) • unitTangent2 R p -
        (t * infRotStrain1 R V p) • unitNormal R p := by
  have hnc := (hcurv p hp).1
  have hv1 : DifferentiableAt ℝ (fun y ↦ t * tangentialComp1 R V y) p :=
    (hV.inner ℝ (differentiableAt_unitTangent1 hR hnc)).const_mul t
  have hv2 : DifferentiableAt ℝ (fun y ↦ t * tangentialComp2 R V y) p :=
    (hV.inner ℝ (differentiableAt_unitTangent2 hR hnc)).const_mul t
  have hvn : DifferentiableAt ℝ (fun y ↦ t * normalComp R V y) p :=
    (hV.inner ℝ (differentiableAt_unitNormal hR hnc)).const_mul t
  have htan : paramTangent (fun q ↦ R q + t • V q) p 0 =
      paramTangent (fun q ↦ R q + displacementVec R (fun y ↦ t * tangentialComp1 R V y)
        (fun y ↦ t * tangentialComp2 R V y) (fun y ↦ t * normalComp R V y) q) p 0 :=
    vecPartialDeriv_congr_eventuallyEq (eventuallyEq_linear_variation hU hp hcurv t) 0
  rw [htan, deform_paramTangent_0 hU hp hR hcurv hv1 hv2 hvn,
    normalStrain1_smul, shearStrain1_smul, rotStrain1_smul]

/-- Deformed second tangent expansion for `r = R + t • V`:
`A₂⁻¹ (R + t • V)_β = t ω̄₂ e₁ + (1 + t ε̄₂) e₂ - t ψ̄ N`. -/
theorem deform_variation_paramTangent_1 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U)
    (hV : DifferentiableAt ℝ V p) (t : ℝ) :
    (scaleFactor2 R p)⁻¹ • paramTangent (fun q ↦ R q + t • V q) p 1 =
      (t * infShearStrain2 R V p) • unitTangent1 R p +
        (1 + t * infNormalStrain2 R V p) • unitTangent2 R p -
        (t * infRotStrain2 R V p) • unitNormal R p := by
  have hnc := (hcurv p hp).1
  have hv1 : DifferentiableAt ℝ (fun y ↦ t * tangentialComp1 R V y) p :=
    (hV.inner ℝ (differentiableAt_unitTangent1 hR hnc)).const_mul t
  have hv2 : DifferentiableAt ℝ (fun y ↦ t * tangentialComp2 R V y) p :=
    (hV.inner ℝ (differentiableAt_unitTangent2 hR hnc)).const_mul t
  have hvn : DifferentiableAt ℝ (fun y ↦ t * normalComp R V y) p :=
    (hV.inner ℝ (differentiableAt_unitNormal hR hnc)).const_mul t
  have htan : paramTangent (fun q ↦ R q + t • V q) p 1 =
      paramTangent (fun q ↦ R q + displacementVec R (fun y ↦ t * tangentialComp1 R V y)
        (fun y ↦ t * tangentialComp2 R V y) (fun y ↦ t * normalComp R V y) q) p 1 :=
    vecPartialDeriv_congr_eventuallyEq (eventuallyEq_linear_variation hU hp hcurv t) 1
  rw [htan, deform_paramTangent_1 hU hp hR hcurv hv1 hv2 hvn,
    normalStrain2_smul, shearStrain2_smul, rotStrain2_smul]

/-- **Sum of infinitesimal normal strains** for `V` on an open curvature-line domain:
`ε̄₁ + ε̄₂ = div η - 2 H vₙ`. -/
theorem infNormalStrain1_add_infNormalStrain2 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U)
    (hV : DifferentiableAt ℝ V p) :
    infNormalStrain1 R V p + infNormalStrain2 R V p =
      curvatureLineDiv R (tangentialPart R V) p - 2 * meanCurvature R p * normalComp R V p := by
  have h := hcurv p hp
  have hv1 : DifferentiableAt ℝ (tangentialComp1 R V) p :=
    hV.inner ℝ (differentiableAt_unitTangent1 hR h.1)
  have hv2 : DifferentiableAt ℝ (tangentialComp2 R V) p :=
    hV.inner ℝ (differentiableAt_unitTangent2 hR h.1)
  have hdiv : curvatureLineDiv R (tangentialPart R V) p =
      (scaleFactor1 R p)⁻¹ *
          (Curvilinear.partialDeriv 0 (tangentialComp1 R V) p +
            pCoeff R p * tangentialComp2 R V p) +
        (scaleFactor2 R p)⁻¹ *
          (Curvilinear.partialDeriv 1 (tangentialComp2 R V) p +
            qCoeff R p * tangentialComp1 R V p) :=
    curvatureLineDiv_tangential hU hp hR hcurv hv1 hv2
  rw [infNormalStrain1_def, infNormalStrain2_def, hdiv,
    meanCurvature_eq_half_sum_principalCurvatures hR h,
    hCirc_eq_neg_principalCurvature1_mul h.1,
    kCirc_eq_neg_principalCurvature2_mul h.1]
  field_simp [h.scaleFactor1_pos.ne', h.scaleFactor2_pos.ne']; ring

end StrainDisplacement

/-! ### Non-degenerate curvature-line surface witness: circular cylinder -/

section CylinderWitness

/-- Circular cylinder parametrization `(θ, z) ↦ (r₀ cos θ, r₀ sin θ, z)` in `ℝ³`. -/
def cylinderParam (r₀ : ℝ) (p : ℝ²) : ℝ³ :=
  toLp 2 ![r₀ * Real.cos (p 0), r₀ * Real.sin (p 0), p 1]

/-- Defining formula for `Papers.arxiv_2401_07486.cylinderParam`. -/
theorem cylinderParam_def (r₀ : ℝ) (p : ℝ²) :
    cylinderParam r₀ p = toLp 2 ![r₀ * Real.cos (p 0), r₀ * Real.sin (p 0), p 1] := rfl

private lemma cylinderParam_eq_sum (r₀ : ℝ) :
    cylinderParam r₀ = fun p ↦
      (r₀ * Real.cos (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 p)) •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (r₀ * Real.sin (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 p)) •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 p •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  funext p; ext k; fin_cases k <;> simp [cylinderParam_def]

/-- The circular cylinder parametrization `cylinderParam r₀` is `C^∞` on `ℝ²`. -/
theorem contDiff_cylinderParam (r₀ : ℝ) : ContDiff ℝ ∞ (cylinderParam r₀) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  rw [cylinderParam_eq_sum]
  exact (((contDiff_const.mul (Real.contDiff_cos.comp P0.contDiff)).smul contDiff_const).add
    ((contDiff_const.mul (Real.contDiff_sin.comp P0.contDiff)).smul contDiff_const)).add
    (P1.contDiff.smul contDiff_const)

private lemma hasFDerivAt_proj_comp {f : ℝ → ℝ} {f' : ℝ} (i : Fin 2) (p : ℝ²)
    (hf : HasDerivAt f f' (p i)) :
    HasFDerivAt (fun q : ℝ² ↦ f (q i))
      (f' • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i) p :=
  hf.comp_hasFDerivAt p ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt (x := p))

private lemma paramTangent_cylinderParam (r₀ : ℝ) (p : ℝ²) (i : Fin 2) :
    paramTangent (cylinderParam r₀) p i =
      if i = 0 then toLp 2 ![-r₀ * Real.sin (p 0), r₀ * Real.cos (p 0), 0]
      else EuclideanSpace.single 2 1 := by
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hcos := hasFDerivAt_proj_comp 0 p ((Real.hasDerivAt_cos (p 0)).const_mul r₀)
  have hsin := hasFDerivAt_proj_comp 0 p ((Real.hasDerivAt_sin (p 0)).const_mul r₀)
  have hsum := ((hcos.smul_const e0).fun_add (hsin.smul_const e1)).fun_add
    ((P1.hasFDerivAt (x := p)).smul_const e2)
  rw [paramTangent_def, cylinderParam_eq_sum]
  change (fderiv ℝ (fun q ↦ (r₀ * Real.cos (q 0)) • e0 + (r₀ * Real.sin (q 0)) • e1 + P1 q • e2)
      p) (EuclideanSpace.single i 1) = _
  rw [hsum.fderiv]; fin_cases i <;> ext k <;> fin_cases k <;> simp [P1, e0, e1, e2]

private lemma normalCross_cylinderParam (r₀ : ℝ) (p : ℝ²) :
    normalCross (cylinderParam r₀) p =
      toLp 2 ![r₀ * Real.cos (p 0), r₀ * Real.sin (p 0), 0] := by
  rw [normalCross_def, paramTangent_cylinderParam, paramTangent_cylinderParam]
  ext k; fin_cases k <;> simp [cross_apply]

private lemma norm_normalCross_cylinderParam {r₀ : ℝ} (hr : 0 < r₀) (p : ℝ²) :
    ‖normalCross (cylinderParam r₀) p‖ = r₀ := by
  rw [normalCross_cylinderParam]; refine sq_eq_sq₀ (norm_nonneg _) hr.le |>.mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  change (r₀ * Real.cos (p 0)) ^ 2 + (r₀ * Real.sin (p 0)) ^ 2 + 0 ^ 2 = r₀ ^ 2
  nlinarith [Real.cos_sq_add_sin_sq (p 0)]

private lemma unitNormal_cylinderParam {r₀ : ℝ} (hr : 0 < r₀) (p : ℝ²) :
    unitNormal (cylinderParam r₀) p = toLp 2 ![Real.cos (p 0), Real.sin (p 0), 0] := by
  rw [unitNormal_def, norm_normalCross_cylinderParam hr, normalCross_cylinderParam]
  ext k; fin_cases k
  · change r₀⁻¹ * (r₀ * Real.cos (p 0)) = Real.cos (p 0); field_simp [hr.ne']
  · change r₀⁻¹ * (r₀ * Real.sin (p 0)) = Real.sin (p 0); field_simp [hr.ne']
  · simp

private lemma paramSecondDeriv_cylinderParam (r₀ : ℝ) (p : ℝ²) (i j : Fin 2) :
    paramSecondDeriv (cylinderParam r₀) p i j =
      if i = 0 ∧ j = 0 then toLp 2 ![-r₀ * Real.cos (p 0), -r₀ * Real.sin (p 0), 0] else 0 := by
  rw [paramSecondDeriv_def]
  let e0 : ℝ³ := EuclideanSpace.single 0 1; let e1 : ℝ³ := EuclideanSpace.single 1 1
  fin_cases j <;> dsimp
  · have hfun : (fun q ↦ paramTangent (cylinderParam r₀) q 0) =
        fun q ↦ (-r₀ * Real.sin (q 0)) • e0 + (r₀ * Real.cos (q 0)) • e1 := by
      funext q; ext k; fin_cases k <;> simp [paramTangent_cylinderParam, e0, e1]
    have h0 := hasFDerivAt_proj_comp 0 p ((Real.hasDerivAt_sin (p 0)).const_mul (-r₀))
    have h1 := hasFDerivAt_proj_comp 0 p ((Real.hasDerivAt_cos (p 0)).const_mul r₀)
    rw [hfun, ((h0.smul_const e0).fun_add (h1.smul_const e1)).fderiv]
    fin_cases i <;> ext k <;> fin_cases k <;> simp [e0, e1]
  · have hfun : (fun q ↦ paramTangent (cylinderParam r₀) q 1) =
        fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      funext q; simp [paramTangent_cylinderParam]
    rw [hfun, fderiv_const_apply]; fin_cases i <;> rfl

/-- For `0 < r₀`, `cylinderParam r₀` is parametrized by curvature-line coordinates on `ℝ²`. -/
theorem isCurvatureLineOn_cylinderParam {r₀ : ℝ} (hr : 0 < r₀) :
    IsCurvatureLineOn (cylinderParam r₀) Set.univ := by
  intro p _; refine ⟨?_, ?_, ?_⟩
  · rw [← norm_ne_zero_iff, norm_normalCross_cylinderParam hr]; exact hr.ne'
  · rw [firstFundForm_apply, paramTangent_cylinderParam, paramTangent_cylinderParam]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  · rw [secondFundFormMat_apply, paramSecondDeriv_cylinderParam]; simp

/-- For `0 < r₀`, `cylinderParam r₀` has distinct principal curvatures at every point `p : ℝ²`
(`κ₁ = -1 / r₀ ≠ 0 = κ₂`). -/
theorem principalCurvature1_ne_principalCurvature2_cylinderParam {r₀ : ℝ} (hr : 0 < r₀) (p : ℝ²) :
    principalCurvature1 (cylinderParam r₀) p ≠ principalCurvature2 (cylinderParam r₀) p := by
  have hR : ContDiffAt ℝ 2 (cylinderParam r₀) p :=
    ((contDiff_cylinderParam r₀).of_le (by simp)).contDiffAt
  have hnc : normalCross (cylinderParam r₀) p ≠ 0 :=
    (isCurvatureLineOn_cylinderParam hr p (mem_univ p)).1
  have hA1 : scaleFactor1 (cylinderParam r₀) p = r₀ := by
    rw [scaleFactor1_def, paramTangent_cylinderParam]; simp only [↓reduceIte]
    refine sq_eq_sq₀ (norm_nonneg _) hr.le |>.mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (-r₀ * Real.sin (p 0)) ^ 2 + (r₀ * Real.cos (p 0)) ^ 2 + 0 ^ 2 = r₀ ^ 2
    nlinarith [Real.cos_sq_add_sin_sq (p 0)]
  have hA2 : scaleFactor2 (cylinderParam r₀) p = 1 := by
    rw [scaleFactor2_def, paramTangent_cylinderParam]; simp
  have hII00 : secondFundFormMat (cylinderParam r₀) p 0 0 = -r₀ := by
    rw [secondFundFormMat_apply, paramSecondDeriv_cylinderParam, unitNormal_cylinderParam hr]
    simp only [and_self, ↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    have h0 : Real.cos (p 0) * (-r₀ * Real.cos (p 0)) +
        Real.sin (p 0) * (-r₀ * Real.sin (p 0)) = -r₀ := by
      nlinarith [Real.cos_sq_add_sin_sq (p 0)]
    simpa [Matrix.vecHead, Matrix.vecTail] using h0
  have hII11 : secondFundFormMat (cylinderParam r₀) p 1 1 = 0 := by
    rw [secondFundFormMat_apply, paramSecondDeriv_cylinderParam]; simp
  have hk1 : principalCurvature1 (cylinderParam r₀) p = -r₀⁻¹ := by
    have h00 := secondFundFormMat_zero_zero hR hnc; rw [hII00, hA1] at h00
    have hmul : principalCurvature1 (cylinderParam r₀) p * r₀ = -1 := by
      nlinarith [mul_comm (principalCurvature1 (cylinderParam r₀) p) r₀]
    calc
      principalCurvature1 (cylinderParam r₀) p
        = (principalCurvature1 (cylinderParam r₀) p * r₀) * r₀⁻¹ := by field_simp [hr.ne']
      _ = -1 * r₀⁻¹ := by rw [hmul]
      _ = -r₀⁻¹ := by ring
  have hk2 : principalCurvature2 (cylinderParam r₀) p = 0 := by
    have h11 := secondFundFormMat_one_one hR hnc; rw [hII11, hA2, one_pow, mul_one] at h11
    exact h11.symm
  rw [hk1, hk2]; exact neg_ne_zero.mpr (inv_ne_zero hr.ne')

end CylinderWitness

end Papers.arxiv_2401_07486

end
