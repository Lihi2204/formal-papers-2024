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

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature

/-!
# Curvature-Line Coordinates and the Gauss–Weingarten–Codazzi System

Curvature-line differential geometry, moving frame identities, principal curvatures, the
Gauss–Weingarten matrix equations, the Gauss–Mainardi–Codazzi integrability equations, and
intrinsic curvature-line `div` and `∇` operators for parametrized surfaces `R : ℝ² → ℝ³`.

## Main declarations

- `Papers.arxiv_2401_07486.IsCurvatureLineAt`, `Papers.arxiv_2401_07486.IsCurvatureLineOn`,
  `Papers.arxiv_2401_07486.scaleFactor1`, `Papers.arxiv_2401_07486.scaleFactor2`,
  `Papers.arxiv_2401_07486.unitTangent1`, `Papers.arxiv_2401_07486.unitTangent2`,
  `Papers.arxiv_2401_07486.areaElement_eq_mul_scaleFactors`,
  `Papers.arxiv_2401_07486.normalCross_eq_scaleFactors_smul_unitNormal`,
  `Papers.arxiv_2401_07486.eq_inner_frame_basis`,
  `Papers.arxiv_2401_07486.cross_unitTangent1_unitTangent2`,
  `Papers.arxiv_2401_07486.cross_unitTangent2_unitNormal`,
  `Papers.arxiv_2401_07486.cross_unitNormal_unitTangent1`.
- `Papers.arxiv_2401_07486.vecPartialDeriv`, `Papers.arxiv_2401_07486.pCoeff`,
  `Papers.arxiv_2401_07486.qCoeff`, `Papers.arxiv_2401_07486.hCirc`,
  `Papers.arxiv_2401_07486.kCirc`, `Papers.arxiv_2401_07486.principalCurvature1`,
  `Papers.arxiv_2401_07486.principalCurvature2`, `Papers.arxiv_2401_07486.principalRadius1`,
  `Papers.arxiv_2401_07486.principalRadius2`, `Papers.arxiv_2401_07486.weingarten_unitNormal_0`,
  `Papers.arxiv_2401_07486.weingarten_unitNormal_1`,
  `Papers.arxiv_2401_07486.weingartenMatrix_eq_diagonal`,
  `Papers.arxiv_2401_07486.meanCurvature_eq_half_sum_principalCurvatures`,
  `Papers.arxiv_2401_07486.gaussCurvature_eq_mul_principalCurvatures`.
- `Papers.arxiv_2401_07486.gauss_unitTangent1_0`,
  `Papers.arxiv_2401_07486.gauss_unitTangent2_1`, `Papers.arxiv_2401_07486.frameMatrix`,
  `Papers.arxiv_2401_07486.gaussWeingartenMat1`, `Papers.arxiv_2401_07486.gaussWeingartenMat2`,
  `Papers.arxiv_2401_07486.partialDeriv_frameMatrix_0`,
  `Papers.arxiv_2401_07486.partialDeriv_frameMatrix_1`,
  `Papers.arxiv_2401_07486.gauss_equation`, `Papers.arxiv_2401_07486.codazzi_hCirc`,
  `Papers.arxiv_2401_07486.codazzi_kCirc`.
- `Papers.arxiv_2401_07486.curvatureLineDiv`, `Papers.arxiv_2401_07486.curvatureLineGrad`,
  `Papers.arxiv_2401_07486.curvatureLineDiv_eq_surfaceDiv`,
  `Papers.arxiv_2401_07486.curvatureLineDiv_tangential`,
  `Papers.arxiv_2401_07486.curvatureLineDiv_add_normal_smul`,
  `Papers.arxiv_2401_07486.curvatureLineDiv_smul`.

## Source correspondence

Corresponds to Section 2 of `variation.tex` (`arXiv:2401.07486v1`).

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

/-! ### Curvature-line coordinates, scale factors, and moving frame -/

section CurvatureLineFrame

/-- A surface `R : ℝ² → ℝ³` has **curvature-line coordinates** at `p` when it is regular
(`normalCross R p ≠ 0`) and both `firstFundForm R p 0 1 = 0` and `secondFundFormMat R p 0 1 = 0`.
-/
def IsCurvatureLineAt (R : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  normalCross R p ≠ 0 ∧ firstFundForm R p 0 1 = 0 ∧ secondFundFormMat R p 0 1 = 0

/-- Defining formula for `Papers.arxiv_2401_07486.IsCurvatureLineAt`. -/
theorem isCurvatureLineAt_def (R : ℝ² → ℝ³) (p : ℝ²) :
    IsCurvatureLineAt R p =
      (normalCross R p ≠ 0 ∧ firstFundForm R p 0 1 = 0 ∧ secondFundFormMat R p 0 1 = 0) := rfl

/-- Characterization of `Papers.arxiv_2401_07486.IsCurvatureLineAt`. -/
@[simp, grind =]
theorem isCurvatureLineAt_iff (R : ℝ² → ℝ³) (p : ℝ²) :
    IsCurvatureLineAt R p ↔
      normalCross R p ≠ 0 ∧ firstFundForm R p 0 1 = 0 ∧ secondFundFormMat R p 0 1 = 0 := Iff.rfl

/-- `R : ℝ² → ℝ³` has **curvature-line coordinates on** `U ⊆ ℝ²` if `IsCurvatureLineAt R p`
holds at every `p ∈ U`. -/
def IsCurvatureLineOn (R : ℝ² → ℝ³) (U : Set ℝ²) : Prop := ∀ p ∈ U, IsCurvatureLineAt R p

/-- Defining formula for `Papers.arxiv_2401_07486.IsCurvatureLineOn`. -/
theorem isCurvatureLineOn_def (R : ℝ² → ℝ³) (U : Set ℝ²) :
    IsCurvatureLineOn R U = ∀ p ∈ U, IsCurvatureLineAt R p := rfl

/-- Characterization of `Papers.arxiv_2401_07486.IsCurvatureLineOn`. -/
@[simp, grind =]
theorem isCurvatureLineOn_iff (R : ℝ² → ℝ³) (U : Set ℝ²) :
    IsCurvatureLineOn R U ↔ ∀ p ∈ U, IsCurvatureLineAt R p := Iff.rfl

/-- First Lamé scale factor `A₁(p) = ‖∂₀ R(p)‖`. -/
def scaleFactor1 (R : ℝ² → ℝ³) (p : ℝ²) : ℝ := ‖paramTangent R p 0‖
/-- Defining formula for `Papers.arxiv_2401_07486.scaleFactor1`. -/
theorem scaleFactor1_def (R : ℝ² → ℝ³) (p : ℝ²) : scaleFactor1 R p = ‖paramTangent R p 0‖ := rfl

/-- Second Lamé scale factor `A₂(p) = ‖∂₁ R(p)‖`. -/
def scaleFactor2 (R : ℝ² → ℝ³) (p : ℝ²) : ℝ := ‖paramTangent R p 1‖
/-- Defining formula for `Papers.arxiv_2401_07486.scaleFactor2`. -/
theorem scaleFactor2_def (R : ℝ² → ℝ³) (p : ℝ²) : scaleFactor2 R p = ‖paramTangent R p 1‖ := rfl

/-- Nonnegativity of `scaleFactor1`. -/
theorem scaleFactor1_nonneg (R : ℝ² → ℝ³) (p : ℝ²) : 0 ≤ scaleFactor1 R p := norm_nonneg _
/-- Nonnegativity of `scaleFactor2`. -/
theorem scaleFactor2_nonneg (R : ℝ² → ℝ³) (p : ℝ²) : 0 ≤ scaleFactor2 R p := norm_nonneg _

/-- Squared first scale factor equals `firstFundForm R p 0 0`. -/
@[simp]
theorem scaleFactor1_sq_eq_firstFundForm (R : ℝ² → ℝ³) (p : ℝ²) :
    scaleFactor1 R p ^ 2 = firstFundForm R p 0 0 := by
  rw [scaleFactor1_def, firstFundForm_apply, real_inner_self_eq_norm_sq]

/-- Squared second scale factor equals `firstFundForm R p 1 1`. -/
@[simp]
theorem scaleFactor2_sq_eq_firstFundForm (R : ℝ² → ℝ³) (p : ℝ²) :
    scaleFactor2 R p ^ 2 = firstFundForm R p 1 1 := by
  rw [scaleFactor2_def, firstFundForm_apply, real_inner_self_eq_norm_sq]

/-- At a regular point (`normalCross R p ≠ 0`), `0 < scaleFactor1 R p`. -/
theorem scaleFactor1_pos {R : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross R p ≠ 0) :
    0 < scaleFactor1 R p := by
  rw [scaleFactor1_def, norm_pos_iff]; intro h0; apply hnc; rw [normalCross_def, h0]
  ext k; fin_cases k <;> simp

/-- At a regular point (`normalCross R p ≠ 0`), `0 < scaleFactor2 R p`. -/
theorem scaleFactor2_pos {R : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross R p ≠ 0) :
    0 < scaleFactor2 R p := by
  rw [scaleFactor2_def, norm_pos_iff]; intro h0; apply hnc; rw [normalCross_def, h0]
  ext k; fin_cases k <;> simp

/-- Positivity of `scaleFactor1` at a curvature-line point. -/
theorem IsCurvatureLineAt.scaleFactor1_pos {R : ℝ² → ℝ³} {p : ℝ²} (h : IsCurvatureLineAt R p) :
    0 < scaleFactor1 R p := Papers.arxiv_2401_07486.scaleFactor1_pos h.1

/-- Positivity of `scaleFactor2` at a curvature-line point. -/
theorem IsCurvatureLineAt.scaleFactor2_pos {R : ℝ² → ℝ³} {p : ℝ²} (h : IsCurvatureLineAt R p) :
    0 < scaleFactor2 R p := Papers.arxiv_2401_07486.scaleFactor2_pos h.1

/-- At a curvature-line point, `firstFundForm R p` is diagonal with entries `A₁²` and `A₂²`. -/
theorem firstFundForm_eq_diagonal {R : ℝ² → ℝ³} {p : ℝ²} (h : IsCurvatureLineAt R p) :
    firstFundForm R p = Matrix.diagonal ![scaleFactor1 R p ^ 2, scaleFactor2 R p ^ 2] := by
  have h01 : firstFundForm R p 0 1 = 0 := h.2.1
  have h10 : firstFundForm R p 1 0 = 0 := by rw [(firstFundForm_isSymm R p).apply 0 1, h01]
  ext i j; fin_cases i <;> fin_cases j
  · simp [firstFundForm_apply]
  · simpa [firstFundForm_apply] using h01
  · simpa [firstFundForm_apply] using h10
  · simp [firstFundForm_apply]

/-- At a curvature-line point, `areaElement R p = A₁ * A₂`. -/
theorem areaElement_eq_mul_scaleFactors {R : ℝ² → ℝ³} {p : ℝ²} (h : IsCurvatureLineAt R p) :
    areaElement R p = scaleFactor1 R p * scaleFactor2 R p := by
  rw [areaElement_def, firstFundForm_eq_diagonal h, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_pow]
  exact Real.sqrt_sq (mul_nonneg (scaleFactor1_nonneg R p) (scaleFactor2_nonneg R p))

/-- At a curvature-line point, `normalCross R p = (A₁ * A₂) • unitNormal R p`. -/
theorem normalCross_eq_scaleFactors_smul_unitNormal {R : ℝ² → ℝ³} {p : ℝ²}
    (h : IsCurvatureLineAt R p) :
    normalCross R p = (scaleFactor1 R p * scaleFactor2 R p) • unitNormal R p := by
  have hnorm : ‖normalCross R p‖ = scaleFactor1 R p * scaleFactor2 R p := by
    rw [← areaElement_eq_norm_normalCross, areaElement_eq_mul_scaleFactors h]
  rw [unitNormal_def, smul_smul, ← hnorm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h.1), one_smul]

/-- First unit tangent vector `e₁(p) = A₁(p)⁻¹ • ∂₀ R(p)` (`0` if degenerate). -/
def unitTangent1 (R : ℝ² → ℝ³) (p : ℝ²) : ℝ³ := (scaleFactor1 R p)⁻¹ • paramTangent R p 0
/-- Defining formula for `Papers.arxiv_2401_07486.unitTangent1`. -/
theorem unitTangent1_def (R : ℝ² → ℝ³) (p : ℝ²) :
    unitTangent1 R p = (scaleFactor1 R p)⁻¹ • paramTangent R p 0 := rfl

/-- Second unit tangent vector `e₂(p) = A₂(p)⁻¹ • ∂₁ R(p)` (`0` if degenerate). -/
def unitTangent2 (R : ℝ² → ℝ³) (p : ℝ²) : ℝ³ := (scaleFactor2 R p)⁻¹ • paramTangent R p 1
/-- Defining formula for `Papers.arxiv_2401_07486.unitTangent2`. -/
theorem unitTangent2_def (R : ℝ² → ℝ³) (p : ℝ²) :
    unitTangent2 R p = (scaleFactor2 R p)⁻¹ • paramTangent R p 1 := rfl

/-- Tangent recovery `∂₀ R = A₁ e₁` at a regular point. -/
theorem paramTangent_zero_eq_scaleFactor1_smul {R : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross R p ≠ 0) : paramTangent R p 0 = scaleFactor1 R p • unitTangent1 R p := by
  rw [unitTangent1_def, smul_smul, mul_inv_cancel₀ (scaleFactor1_pos hnc).ne', one_smul]

/-- Tangent recovery `∂₁ R = A₂ e₂` at a regular point. -/
theorem paramTangent_one_eq_scaleFactor2_smul {R : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross R p ≠ 0) : paramTangent R p 1 = scaleFactor2 R p • unitTangent2 R p := by
  rw [unitTangent2_def, smul_smul, mul_inv_cancel₀ (scaleFactor2_pos hnc).ne', one_smul]

/-- At a regular point, `‖unitTangent1 R p‖ = 1`. -/
theorem norm_unitTangent1 {R : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross R p ≠ 0) :
    ‖unitTangent1 R p‖ = 1 := by
  rw [unitTangent1_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (scaleFactor1_pos hnc)), ← scaleFactor1_def,
    inv_mul_cancel₀ (scaleFactor1_pos hnc).ne']

/-- At a regular point, `‖unitTangent2 R p‖ = 1`. -/
theorem norm_unitTangent2 {R : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross R p ≠ 0) :
    ‖unitTangent2 R p‖ = 1 := by
  rw [unitTangent2_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (scaleFactor2_pos hnc)), ← scaleFactor2_def,
    inv_mul_cancel₀ (scaleFactor2_pos hnc).ne']

/-- Unit self-inner product of `unitTangent1` at a regular point. -/
theorem inner_self_unitTangent1 {R : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross R p ≠ 0) :
    inner ℝ (unitTangent1 R p) (unitTangent1 R p) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitTangent1 hnc, one_pow]

/-- Unit self-inner product of `unitTangent2` at a regular point. -/
theorem inner_self_unitTangent2 {R : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross R p ≠ 0) :
    inner ℝ (unitTangent2 R p) (unitTangent2 R p) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitTangent2 hnc, one_pow]

/-- `unitTangent1` is orthogonal to `unitNormal`. -/
@[simp]
theorem inner_unitTangent1_unitNormal (R : ℝ² → ℝ³) (p : ℝ²) :
    inner ℝ (unitTangent1 R p) (unitNormal R p) = 0 := by
  simp [unitTangent1_def, real_inner_smul_left]

/-- `unitNormal` is orthogonal to `unitTangent1`. -/
@[simp]
theorem inner_unitNormal_unitTangent1 (R : ℝ² → ℝ³) (p : ℝ²) :
    inner ℝ (unitNormal R p) (unitTangent1 R p) = 0 := by
  rw [real_inner_comm, inner_unitTangent1_unitNormal]

/-- `unitTangent2` is orthogonal to `unitNormal`. -/
@[simp]
theorem inner_unitTangent2_unitNormal (R : ℝ² → ℝ³) (p : ℝ²) :
    inner ℝ (unitTangent2 R p) (unitNormal R p) = 0 := by
  simp [unitTangent2_def, real_inner_smul_left]

/-- `unitNormal` is orthogonal to `unitTangent2`. -/
@[simp]
theorem inner_unitNormal_unitTangent2 (R : ℝ² → ℝ³) (p : ℝ²) :
    inner ℝ (unitNormal R p) (unitTangent2 R p) = 0 := by
  rw [real_inner_comm, inner_unitTangent2_unitNormal]

/-- `unitTangent1` and `unitTangent2` are orthogonal at a curvature-line point. -/
theorem inner_unitTangent1_unitTangent2 {R : ℝ² → ℝ³} {p : ℝ²} (h : IsCurvatureLineAt R p) :
    inner ℝ (unitTangent1 R p) (unitTangent2 R p) = 0 := by
  rw [unitTangent1_def, unitTangent2_def, real_inner_smul_left, real_inner_smul_right,
    ← firstFundForm_apply, h.2.1, mul_zero, mul_zero]

/-- `unitTangent2` and `unitTangent1` are orthogonal at a curvature-line point. -/
theorem inner_unitTangent2_unitTangent1 {R : ℝ² → ℝ³} {p : ℝ²} (h : IsCurvatureLineAt R p) :
    inner ℝ (unitTangent2 R p) (unitTangent1 R p) = 0 := by
  rw [real_inner_comm, inner_unitTangent1_unitTangent2 h]

private lemma orthonormal_frame {R : ℝ² → ℝ³} {p : ℝ²} (h : IsCurvatureLineAt R p) :
    Orthonormal ℝ ![unitTangent1 R p, unitTangent2 R p, unitNormal R p] := by
  rw [orthonormal_iff_ite]; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [norm_unitTangent1 h.1, norm_unitTangent2 h.1, norm_unitNormal_of_ne_zero h.1,
      inner_unitTangent1_unitTangent2 h, inner_unitTangent2_unitTangent1 h]

/-- Orthonormal basis expansion in `(e₁, e₂, N)` at a curvature-line point:
`v = ⟨v, e₁⟩ e₁ + ⟨v, e₂⟩ e₂ + ⟨v, N⟩ N`. -/
theorem eq_inner_frame_basis {R : ℝ² → ℝ³} {p : ℝ²} (h : IsCurvatureLineAt R p) (v : ℝ³) :
    v = inner ℝ v (unitTangent1 R p) • unitTangent1 R p +
      inner ℝ v (unitTangent2 R p) • unitTangent2 R p +
      inner ℝ v (unitNormal R p) • unitNormal R p := by
  let f : Fin 3 → ℝ³ := ![unitTangent1 R p, unitTangent2 R p, unitNormal R p]
  have hon : Orthonormal ℝ f := orthonormal_frame h
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  let b : OrthonormalBasis (Fin 3) ℝ ℝ³ := OrthonormalBasis.mk hon hsp
  have hsum :
      ∑ i : Fin 3, inner ℝ (b i) v • b i =
        inner ℝ v (unitTangent1 R p) • unitTangent1 R p +
          inner ℝ v (unitTangent2 R p) • unitTangent2 R p +
          inner ℝ v (unitNormal R p) • unitNormal R p := by
    rw [Fin.sum_univ_three]
    simp only [b, OrthonormalBasis.coe_mk, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, real_inner_comm v]; abel
  rw [← hsum]; exact (b.sum_repr' v).symm

/-- Right-handed cross product `e₁ × e₂ = N` at a curvature-line point. -/
theorem cross_unitTangent1_unitTangent2 {R : ℝ² → ℝ³} {p : ℝ²} (h : IsCurvatureLineAt R p) :
    toLp 2 (ofLp (unitTangent1 R p) ⨯₃ ofLp (unitTangent2 R p)) = unitNormal R p := by
  have hA1 := h.scaleFactor1_pos; have hA2 := h.scaleFactor2_pos
  have hcross :
      toLp 2 (ofLp (unitTangent1 R p) ⨯₃ ofLp (unitTangent2 R p)) =
        (scaleFactor1 R p * scaleFactor2 R p)⁻¹ • normalCross R p := by
    rw [unitTangent1_def, unitTangent2_def, normalCross_def]
    ext k; fin_cases k <;> simp [cross_apply] <;> field_simp [hA1.ne', hA2.ne']
  rw [hcross, normalCross_eq_scaleFactors_smul_unitNormal h, smul_smul,
    inv_mul_cancel₀ (mul_pos hA1 hA2).ne', one_smul]

private lemma dotProduct_eq_inner_ofLp (x y : ℝ³) : ofLp x ⬝ᵥ ofLp y = inner ℝ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Right-handed cross product `e₂ × N = e₁` at a curvature-line point. -/
theorem cross_unitTangent2_unitNormal {R : ℝ² → ℝ³} {p : ℝ²} (h : IsCurvatureLineAt R p) :
    toLp 2 (ofLp (unitTangent2 R p) ⨯₃ ofLp (unitNormal R p)) = unitTangent1 R p := by
  rw [← cross_unitTangent1_unitTangent2 h]; ext k
  have heq := cross_cross_eq_smul_sub_smul'
    (ofLp (unitTangent2 R p)) (ofLp (unitTangent1 R p)) (ofLp (unitTangent2 R p))
  rw [dotProduct_eq_inner_ofLp, dotProduct_eq_inner_ofLp, inner_self_unitTangent2 h.1,
    inner_unitTangent1_unitTangent2 h, one_smul, zero_smul, sub_zero] at heq
  change (ofLp (unitTangent2 R p) ⨯₃ (ofLp (unitTangent1 R p) ⨯₃ ofLp (unitTangent2 R p))) k =
    ofLp (unitTangent1 R p) k
  rw [heq]

/-- Right-handed cross product `N × e₁ = e₂` at a curvature-line point. -/
theorem cross_unitNormal_unitTangent1 {R : ℝ² → ℝ³} {p : ℝ²} (h : IsCurvatureLineAt R p) :
    toLp 2 (ofLp (unitNormal R p) ⨯₃ ofLp (unitTangent1 R p)) = unitTangent2 R p := by
  rw [← cross_unitTangent1_unitTangent2 h]; ext k
  have heq := cross_cross_eq_smul_sub_smul
    (ofLp (unitTangent1 R p)) (ofLp (unitTangent2 R p)) (ofLp (unitTangent1 R p))
  rw [dotProduct_eq_inner_ofLp, dotProduct_eq_inner_ofLp, inner_self_unitTangent1 h.1,
    inner_unitTangent2_unitTangent1 h, one_smul, zero_smul, sub_zero] at heq
  change ((ofLp (unitTangent1 R p) ⨯₃ ofLp (unitTangent2 R p)) ⨯₃ ofLp (unitTangent1 R p)) k =
    ofLp (unitTangent2 R p) k
  rw [heq]

end CurvatureLineFrame

/-! ### Vector partial derivative calculus and regularity helpers -/

section VectorPartialDeriv

/-- Coordinate partial derivative `∂_i F(p)` of a vector field `F : ℝ² → ℝ³`. -/
def vecPartialDeriv (i : Fin 2) (F : ℝ² → ℝ³) (p : ℝ²) : ℝ³ :=
  fderiv ℝ F p (EuclideanSpace.single i 1)
/-- Defining formula for `Papers.arxiv_2401_07486.vecPartialDeriv`. -/
theorem vecPartialDeriv_def (i : Fin 2) (F : ℝ² → ℝ³) (p : ℝ²) :
    vecPartialDeriv i F p = fderiv ℝ F p (EuclideanSpace.single i 1) := rfl

/-- Coordinate derivative of `paramTangent` equals `paramSecondDeriv`. -/
theorem vecPartialDeriv_paramTangent (R : ℝ² → ℝ³) (p : ℝ²) (j i : Fin 2) :
    vecPartialDeriv j (fun q ↦ paramTangent R q i) p = paramSecondDeriv R p j i := rfl

/-- Coordinate derivative of `R` equals `paramTangent`. -/
@[simp]
theorem vecPartialDeriv_self (R : ℝ² → ℝ³) (p : ℝ²) (j : Fin 2) :
    vecPartialDeriv j R p = paramTangent R p j := rfl

/-- Additivity of `vecPartialDeriv`. -/
theorem vecPartialDeriv_add {F G : ℝ² → ℝ³} {p : ℝ²} (hF : DifferentiableAt ℝ F p)
    (hG : DifferentiableAt ℝ G p) (i : Fin 2) :
    vecPartialDeriv i (fun q ↦ F q + G q) p = vecPartialDeriv i F p + vecPartialDeriv i G p := by
  simp only [vecPartialDeriv_def]; change fderiv ℝ (F + G) p _ = _
  rw [fderiv_add hF hG, add_apply]

/-- Subtraction law for `vecPartialDeriv`. -/
theorem vecPartialDeriv_sub {F G : ℝ² → ℝ³} {p : ℝ²} (hF : DifferentiableAt ℝ F p)
    (hG : DifferentiableAt ℝ G p) (i : Fin 2) :
    vecPartialDeriv i (fun q ↦ F q - G q) p = vecPartialDeriv i F p - vecPartialDeriv i G p := by
  simp only [vecPartialDeriv_def]; change fderiv ℝ (F - G) p _ = _
  rw [fderiv_sub hF hG, sub_apply]

/-- Constant scalar multiplication commutes with `vecPartialDeriv`. -/
theorem vecPartialDeriv_const_smul {F : ℝ² → ℝ³} {p : ℝ²} (c : ℝ)
    (hF : DifferentiableAt ℝ F p) (i : Fin 2) :
    vecPartialDeriv i (fun q ↦ c • F q) p = c • vecPartialDeriv i F p := by
  simp only [vecPartialDeriv_def]; change fderiv ℝ (c • F) p _ = _
  rw [fderiv_const_smul hF, smul_apply]

/-- Scalar-vector Leibniz rule: `∂_i (f F)(p) = (∂_i f)(p) • F(p) + f(p) • (∂_i F)(p)`. -/
theorem vecPartialDeriv_smul {f : ℝ² → ℝ} {F : ℝ² → ℝ³} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hF : DifferentiableAt ℝ F p) (i : Fin 2) :
    vecPartialDeriv i (fun q ↦ f q • F q) p =
      Curvilinear.partialDeriv i f p • F p + f p • vecPartialDeriv i F p := by
  simp only [vecPartialDeriv_def, Curvilinear.partialDeriv_eq_fderiv]
  rw [fderiv_fun_smul hf hF]; simp [add_comm]

/-- Inner-product Leibniz rule for `Curvilinear.partialDeriv` and `vecPartialDeriv`. -/
theorem partialDeriv_inner {F G : ℝ² → ℝ³} {p : ℝ²}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) (i : Fin 2) :
    Curvilinear.partialDeriv i (fun q ↦ inner ℝ (F q) (G q)) p =
      inner ℝ (vecPartialDeriv i F p) (G p) + inner ℝ (F p) (vecPartialDeriv i G p) := by
  rw [Curvilinear.partialDeriv_eq_fderiv, vecPartialDeriv_def, vecPartialDeriv_def,
    fderiv_inner_apply (𝕜 := ℝ) hF hG, add_comm]

/-- Local congruence for `vecPartialDeriv`. -/
theorem vecPartialDeriv_congr_eventuallyEq {F G : ℝ² → ℝ³} {p : ℝ²}
    (h : F =ᶠ[𝓝 p] G) (i : Fin 2) : vecPartialDeriv i F p = vecPartialDeriv i G p := by
  simp only [vecPartialDeriv_def, h.fderiv_eq]

/-- Coordinatewise relation between `vecPartialDeriv` and scalar `Curvilinear.partialDeriv`. -/
theorem vecPartialDeriv_apply_coord {F : ℝ² → ℝ³} {p : ℝ²}
    (hF : DifferentiableAt ℝ F p) (i : Fin 2) (k : Fin 3) :
    vecPartialDeriv i F p k = Curvilinear.partialDeriv i (fun q ↦ F q k) p := by
  let P := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k
  have hcomp : fderiv ℝ (fun q ↦ F q k) p = P.comp (fderiv ℝ F p) :=
    (P.hasFDerivAt.comp p hF.hasFDerivAt).fderiv
  rw [vecPartialDeriv_def, Curvilinear.partialDeriv_eq_fderiv, hcomp,
    ContinuousLinearMap.comp_apply]; rfl

/-- Mixed partial derivative symmetry for `C²` vector fields `F : ℝ² → ℝ³`. -/
theorem vecPartialDeriv_comm {F : ℝ² → ℝ³} {p : ℝ²} (hF : ContDiffAt ℝ 2 F p) (i j : Fin 2) :
    vecPartialDeriv i (vecPartialDeriv j F) p = vecPartialDeriv j (vecPartialDeriv i F) p := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hstep : ∀ a b : Fin 2, vecPartialDeriv a (vecPartialDeriv b F) p =
      fderiv ℝ (fderiv ℝ F) p (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    have hfun : vecPartialDeriv b F = fun q ↦ fderiv ℝ F q (EuclideanSpace.single b 1) := rfl
    rw [vecPartialDeriv_def, hfun,
      fderiv_clm_apply hfd (differentiableAt_const (EuclideanSpace.single b 1))]; simp
  rw [hstep i j, hstep j i]; exact (hF.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- Smoothness of `paramTangent` at a `C^{m+1}` point. -/
theorem contDiffAt_paramTangent {R : ℝ² → ℝ³} {p : ℝ²} {m : ℕ}
    (hR : ContDiffAt ℝ (m + 1 : ℕ) R p) (i : Fin 2) :
    ContDiffAt ℝ m (fun q ↦ paramTangent R q i) p :=
  (hR.fderiv_right (m := (m : WithTop ℕ∞)) le_rfl).clm_apply contDiffAt_const

/-- Smoothness of `scaleFactor1` at a regular `C^{m+1}` point. -/
theorem contDiffAt_scaleFactor1 {R : ℝ² → ℝ³} {p : ℝ²} {m : ℕ}
    (hR : ContDiffAt ℝ (m + 1 : ℕ) R p) (hnc : normalCross R p ≠ 0) :
    ContDiffAt ℝ m (scaleFactor1 R) p := by
  have ht0 : paramTangent R p 0 ≠ 0 := by
    rw [← norm_ne_zero_iff, ← scaleFactor1_def]; exact (scaleFactor1_pos hnc).ne'
  exact (contDiffAt_paramTangent hR 0).norm ℝ ht0

/-- Smoothness of `scaleFactor2` at a regular `C^{m+1}` point. -/
theorem contDiffAt_scaleFactor2 {R : ℝ² → ℝ³} {p : ℝ²} {m : ℕ}
    (hR : ContDiffAt ℝ (m + 1 : ℕ) R p) (hnc : normalCross R p ≠ 0) :
    ContDiffAt ℝ m (scaleFactor2 R) p := by
  have ht1 : paramTangent R p 1 ≠ 0 := by
    rw [← norm_ne_zero_iff, ← scaleFactor2_def]; exact (scaleFactor2_pos hnc).ne'
  exact (contDiffAt_paramTangent hR 1).norm ℝ ht1

/-- Smoothness of `unitTangent1` at a regular `C^{m+1}` point. -/
theorem contDiffAt_unitTangent1 {R : ℝ² → ℝ³} {p : ℝ²} {m : ℕ}
    (hR : ContDiffAt ℝ (m + 1 : ℕ) R p) (hnc : normalCross R p ≠ 0) :
    ContDiffAt ℝ m (unitTangent1 R) p :=
  ((contDiffAt_scaleFactor1 hR hnc).inv (scaleFactor1_pos hnc).ne').smul
    (contDiffAt_paramTangent hR 0)

/-- Smoothness of `unitTangent2` at a regular `C^{m+1}` point. -/
theorem contDiffAt_unitTangent2 {R : ℝ² → ℝ³} {p : ℝ²} {m : ℕ}
    (hR : ContDiffAt ℝ (m + 1 : ℕ) R p) (hnc : normalCross R p ≠ 0) :
    ContDiffAt ℝ m (unitTangent2 R) p :=
  ((contDiffAt_scaleFactor2 hR hnc).inv (scaleFactor2_pos hnc).ne').smul
    (contDiffAt_paramTangent hR 1)

/-- Smoothness of `normalCross` at a `C^{m+1}` point. -/
theorem contDiffAt_normalCross {R : ℝ² → ℝ³} {p : ℝ²} {m : ℕ}
    (hR : ContDiffAt ℝ (m + 1 : ℕ) R p) : ContDiffAt ℝ m (normalCross R) p := by
  let P : Fin 3 → ℝ³ →L[ℝ] ℝ := fun k ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k
  let e : Fin 3 → ℝ³ := fun k ↦ EuclideanSpace.single k 1
  have hfun : normalCross R = fun q ↦
      ((P 1 (paramTangent R q 0) * P 2 (paramTangent R q 1) -
          P 2 (paramTangent R q 0) * P 1 (paramTangent R q 1)) • e 0) +
      ((P 2 (paramTangent R q 0) * P 0 (paramTangent R q 1) -
          P 0 (paramTangent R q 0) * P 2 (paramTangent R q 1)) • e 1) +
      ((P 0 (paramTangent R q 0) * P 1 (paramTangent R q 1) -
          P 1 (paramTangent R q 0) * P 0 (paramTangent R q 1)) • e 2) := by
    funext q; ext k; fin_cases k <;> simp [normalCross_def, cross_apply, P, e]
  rw [hfun]
  have hc0 : ∀ k : Fin 3, ContDiffAt ℝ m (fun q ↦ P k (paramTangent R q 0)) p := fun k ↦
    (P k).contDiff.contDiffAt.comp p (contDiffAt_paramTangent hR 0)
  have hc1 : ∀ k : Fin 3, ContDiffAt ℝ m (fun q ↦ P k (paramTangent R q 1)) p := fun k ↦
    (P k).contDiff.contDiffAt.comp p (contDiffAt_paramTangent hR 1)
  exact ((((hc0 1).mul (hc1 2)).sub ((hc0 2).mul (hc1 1))).smul contDiffAt_const).add
    ((((hc0 2).mul (hc1 0)).sub ((hc0 0).mul (hc1 2))).smul contDiffAt_const)
    |>.add ((((hc0 0).mul (hc1 1)).sub ((hc0 1).mul (hc1 0))).smul contDiffAt_const)

/-- Smoothness of `unitNormal` at a regular `C^{m+1}` point. -/
theorem contDiffAt_unitNormal {R : ℝ² → ℝ³} {p : ℝ²} {m : ℕ}
    (hR : ContDiffAt ℝ (m + 1 : ℕ) R p) (hnc : normalCross R p ≠ 0) :
    ContDiffAt ℝ m (unitNormal R) p :=
  (((contDiffAt_normalCross hR).norm ℝ hnc).inv (norm_ne_zero_iff.mpr hnc)).smul
    (contDiffAt_normalCross hR)

/-- Differentiability of `scaleFactor1` at a regular `C²` point. -/
theorem differentiableAt_scaleFactor1 {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hnc : normalCross R p ≠ 0) :
    DifferentiableAt ℝ (scaleFactor1 R) p :=
  (contDiffAt_scaleFactor1 (m := 1) hR hnc).differentiableAt (by norm_num)

/-- Differentiability of `scaleFactor2` at a regular `C²` point. -/
theorem differentiableAt_scaleFactor2 {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hnc : normalCross R p ≠ 0) :
    DifferentiableAt ℝ (scaleFactor2 R) p :=
  (contDiffAt_scaleFactor2 (m := 1) hR hnc).differentiableAt (by norm_num)

/-- Differentiability of `unitTangent1` at a regular `C²` point. -/
theorem differentiableAt_unitTangent1 {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hnc : normalCross R p ≠ 0) :
    DifferentiableAt ℝ (unitTangent1 R) p :=
  (contDiffAt_unitTangent1 (m := 1) hR hnc).differentiableAt (by norm_num)

/-- Differentiability of `unitTangent2` at a regular `C²` point. -/
theorem differentiableAt_unitTangent2 {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hnc : normalCross R p ≠ 0) :
    DifferentiableAt ℝ (unitTangent2 R) p :=
  (contDiffAt_unitTangent2 (m := 1) hR hnc).differentiableAt (by norm_num)

/-- Differentiability of `unitNormal` at a regular `C²` point. -/
theorem differentiableAt_unitNormal {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hnc : normalCross R p ≠ 0) :
    DifferentiableAt ℝ (unitNormal R) p :=
  (contDiffAt_unitNormal (m := 1) hR hnc).differentiableAt (by norm_num)

/-- Local persistence of `IsCurvatureLineAt` on an open set. -/
theorem eventually_isCurvatureLineAt {R : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hcurv : IsCurvatureLineOn R U) :
    ∀ᶠ q in 𝓝 p, IsCurvatureLineAt R q :=
  Filter.Eventually.mono (hU.mem_nhds hp) fun q hq ↦ hcurv q hq

/-- Local persistence of regularity `normalCross R q ≠ 0`. -/
theorem eventually_normalCross_ne_zero {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hnc : normalCross R p ≠ 0) :
    ∀ᶠ q in 𝓝 p, normalCross R q ≠ 0 :=
  ((contDiffAt_normalCross (m := 1) hR).continuousAt).eventually_ne hnc

end VectorPartialDeriv

/-! ### Curvature-line structure coefficients, Weingarten/Rodrigues, and Gauss–Mainardi–Codazzi -/

section StructureEquations

/-- First rotation coefficient `p = A₂⁻¹ ∂₁ A₁`. -/
def pCoeff (R : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  (scaleFactor2 R p)⁻¹ * Curvilinear.partialDeriv 1 (scaleFactor1 R) p
/-- Defining formula for `Papers.arxiv_2401_07486.pCoeff`. -/
theorem pCoeff_def (R : ℝ² → ℝ³) (p : ℝ²) :
    pCoeff R p = (scaleFactor2 R p)⁻¹ * Curvilinear.partialDeriv 1 (scaleFactor1 R) p := rfl

/-- Second rotation coefficient `q = A₁⁻¹ ∂₀ A₂`. -/
def qCoeff (R : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  (scaleFactor1 R p)⁻¹ * Curvilinear.partialDeriv 0 (scaleFactor2 R) p
/-- Defining formula for `Papers.arxiv_2401_07486.qCoeff`. -/
theorem qCoeff_def (R : ℝ² → ℝ³) (p : ℝ²) :
    qCoeff R p = (scaleFactor1 R p)⁻¹ * Curvilinear.partialDeriv 0 (scaleFactor2 R) p := rfl

/-- First Weingarten frame coefficient `H_∘ = ⟨∂₀ N, e₁⟩`. -/
def hCirc (R : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  inner ℝ (vecPartialDeriv 0 (unitNormal R) p) (unitTangent1 R p)
/-- Defining formula for `Papers.arxiv_2401_07486.hCirc`. -/
theorem hCirc_def (R : ℝ² → ℝ³) (p : ℝ²) :
    hCirc R p = inner ℝ (vecPartialDeriv 0 (unitNormal R) p) (unitTangent1 R p) := rfl

/-- Second Weingarten frame coefficient `K_∘ = ⟨∂₁ N, e₂⟩`. -/
def kCirc (R : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  inner ℝ (vecPartialDeriv 1 (unitNormal R) p) (unitTangent2 R p)
/-- Defining formula for `Papers.arxiv_2401_07486.kCirc`. -/
theorem kCirc_def (R : ℝ² → ℝ³) (p : ℝ²) :
    kCirc R p = inner ℝ (vecPartialDeriv 1 (unitNormal R) p) (unitTangent2 R p) := rfl

/-- First principal curvature `κ₁ = -H_∘ / A₁`. -/
def principalCurvature1 (R : ℝ² → ℝ³) (p : ℝ²) : ℝ := -hCirc R p / scaleFactor1 R p
/-- Defining formula for `Papers.arxiv_2401_07486.principalCurvature1`. -/
theorem principalCurvature1_def (R : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvature1 R p = -hCirc R p / scaleFactor1 R p := rfl

/-- Second principal curvature `κ₂ = -K_∘ / A₂`. -/
def principalCurvature2 (R : ℝ² → ℝ³) (p : ℝ²) : ℝ := -kCirc R p / scaleFactor2 R p
/-- Defining formula for `Papers.arxiv_2401_07486.principalCurvature2`. -/
theorem principalCurvature2_def (R : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvature2 R p = -kCirc R p / scaleFactor2 R p := rfl

/-- First principal curvature radius `R₁ = -κ₁⁻¹` (`0` when `κ₁ = 0`). -/
def principalRadius1 (R : ℝ² → ℝ³) (p : ℝ²) : ℝ := -(principalCurvature1 R p)⁻¹
/-- Defining formula for `Papers.arxiv_2401_07486.principalRadius1`. -/
theorem principalRadius1_def (R : ℝ² → ℝ³) (p : ℝ²) :
    principalRadius1 R p = -(principalCurvature1 R p)⁻¹ := rfl

/-- Second principal curvature radius `R₂ = -κ₂⁻¹` (`0` when `κ₂ = 0`). -/
def principalRadius2 (R : ℝ² → ℝ³) (p : ℝ²) : ℝ := -(principalCurvature2 R p)⁻¹
/-- Defining formula for `Papers.arxiv_2401_07486.principalRadius2`. -/
theorem principalRadius2_def (R : ℝ² → ℝ³) (p : ℝ²) :
    principalRadius2 R p = -(principalCurvature2 R p)⁻¹ := rfl

/-- Relation `∂₁ A₁ = p A₂` at a regular point. -/
theorem partialDeriv_scaleFactor1_1 {R : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross R p ≠ 0) :
    Curvilinear.partialDeriv 1 (scaleFactor1 R) p = pCoeff R p * scaleFactor2 R p := by
  rw [pCoeff_def, mul_comm _ (Curvilinear.partialDeriv 1 (scaleFactor1 R) p), mul_assoc,
    inv_mul_cancel₀ (scaleFactor2_pos hnc).ne', mul_one]

/-- Relation `∂₀ A₂ = q A₁` at a regular point. -/
theorem partialDeriv_scaleFactor2_0 {R : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross R p ≠ 0) :
    Curvilinear.partialDeriv 0 (scaleFactor2 R) p = qCoeff R p * scaleFactor1 R p := by
  rw [qCoeff_def, mul_comm _ (Curvilinear.partialDeriv 0 (scaleFactor2 R) p), mul_assoc,
    inv_mul_cancel₀ (scaleFactor1_pos hnc).ne', mul_one]

private lemma inner_self_deriv_eq_zero {F : ℝ² → ℝ³} {p : ℝ²} (hF : DifferentiableAt ℝ F p)
    (hev : (fun q ↦ inner ℝ (F q) (F q)) =ᶠ[𝓝 p] fun _ ↦ (1 : ℝ)) (i : Fin 2) :
    inner ℝ (vecPartialDeriv i F p) (F p) = 0 := by
  have h0 : Curvilinear.partialDeriv i (fun q ↦ inner ℝ (F q) (F q)) p = 0 := by
    rw [Curvilinear.partialDeriv_congr_eventuallyEq hev i, Curvilinear.partialDeriv_const]
  rw [partialDeriv_inner hF hF i] at h0
  have hc : inner ℝ (F p) (vecPartialDeriv i F p) = inner ℝ (vecPartialDeriv i F p) (F p) :=
    real_inner_comm _ _
  linarith

private lemma inner_unitTangent1_vecPartialDeriv {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hnc : normalCross R p ≠ 0) (i : Fin 2) :
    inner ℝ (vecPartialDeriv i (unitTangent1 R) p) (unitTangent1 R p) = 0 :=
  inner_self_deriv_eq_zero (differentiableAt_unitTangent1 hR hnc)
    ((eventually_normalCross_ne_zero hR hnc).mono fun _ hq ↦ inner_self_unitTangent1 hq) i

private lemma inner_unitTangent2_vecPartialDeriv {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hnc : normalCross R p ≠ 0) (i : Fin 2) :
    inner ℝ (vecPartialDeriv i (unitTangent2 R) p) (unitTangent2 R p) = 0 :=
  inner_self_deriv_eq_zero (differentiableAt_unitTangent2 hR hnc)
    ((eventually_normalCross_ne_zero hR hnc).mono fun _ hq ↦ inner_self_unitTangent2 hq) i

private lemma inner_unitNormal_vecPartialDeriv {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hnc : normalCross R p ≠ 0) (i : Fin 2) :
    inner ℝ (vecPartialDeriv i (unitNormal R) p) (unitNormal R p) = 0 :=
  inner_self_deriv_eq_zero (differentiableAt_unitNormal hR hnc)
    ((eventually_normalCross_ne_zero hR hnc).mono fun _ hq ↦ inner_self_unitNormal_of_ne_zero hq) i

private lemma inner_vecPartialDeriv_unitTangent1_unitNormal {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hnc : normalCross R p ≠ 0) (i : Fin 2) :
    inner ℝ (vecPartialDeriv i (unitTangent1 R) p) (unitNormal R p) =
      -inner ℝ (vecPartialDeriv i (unitNormal R) p) (unitTangent1 R p) := by
  have h0 :
      Curvilinear.partialDeriv i (fun q ↦ inner ℝ (unitTangent1 R q) (unitNormal R q)) p = 0 := by
    have hev : (fun q ↦ inner ℝ (unitTangent1 R q) (unitNormal R q)) = fun _ ↦ (0 : ℝ) := by
      funext q; exact inner_unitTangent1_unitNormal R q
    rw [hev, Curvilinear.partialDeriv_const]
  rw [partialDeriv_inner (differentiableAt_unitTangent1 hR hnc)
      (differentiableAt_unitNormal hR hnc) i] at h0
  have hc : inner ℝ (unitTangent1 R p) (vecPartialDeriv i (unitNormal R) p) =
      inner ℝ (vecPartialDeriv i (unitNormal R) p) (unitTangent1 R p) := real_inner_comm _ _
  linarith

private lemma inner_vecPartialDeriv_unitTangent2_unitNormal {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hnc : normalCross R p ≠ 0) (i : Fin 2) :
    inner ℝ (vecPartialDeriv i (unitTangent2 R) p) (unitNormal R p) =
      -inner ℝ (vecPartialDeriv i (unitNormal R) p) (unitTangent2 R p) := by
  have h0 :
      Curvilinear.partialDeriv i (fun q ↦ inner ℝ (unitTangent2 R q) (unitNormal R q)) p = 0 := by
    have hev : (fun q ↦ inner ℝ (unitTangent2 R q) (unitNormal R q)) = fun _ ↦ (0 : ℝ) := by
      funext q; exact inner_unitTangent2_unitNormal R q
    rw [hev, Curvilinear.partialDeriv_const]
  rw [partialDeriv_inner (differentiableAt_unitTangent2 hR hnc)
      (differentiableAt_unitNormal hR hnc) i] at h0
  have hc : inner ℝ (unitTangent2 R p) (vecPartialDeriv i (unitNormal R) p) =
      inner ℝ (vecPartialDeriv i (unitNormal R) p) (unitTangent2 R p) := real_inner_comm _ _
  linarith

private lemma inner_vecPartialDeriv_unitTangent1_unitTangent2 {R : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U)
    (i : Fin 2) :
    inner ℝ (vecPartialDeriv i (unitTangent1 R) p) (unitTangent2 R p) =
      -inner ℝ (vecPartialDeriv i (unitTangent2 R) p) (unitTangent1 R p) := by
  have hnc := (hcurv p hp).1
  have hev : (fun q ↦ inner ℝ (unitTangent1 R q) (unitTangent2 R q)) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
    (eventually_isCurvatureLineAt hU hp hcurv).mono fun _ hq ↦ inner_unitTangent1_unitTangent2 hq
  have h0 :
      Curvilinear.partialDeriv i (fun q ↦ inner ℝ (unitTangent1 R q) (unitTangent2 R q)) p = 0 := by
    rw [Curvilinear.partialDeriv_congr_eventuallyEq hev i, Curvilinear.partialDeriv_const]
  rw [partialDeriv_inner (differentiableAt_unitTangent1 hR hnc)
      (differentiableAt_unitTangent2 hR hnc) i] at h0
  have hc : inner ℝ (unitTangent1 R p) (vecPartialDeriv i (unitTangent2 R) p) =
      inner ℝ (vecPartialDeriv i (unitTangent2 R) p) (unitTangent1 R p) := real_inner_comm _ _
  linarith

private lemma mixed_paramTangent_eq_frame {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hnc : normalCross R p ≠ 0) :
    Curvilinear.partialDeriv 1 (scaleFactor1 R) p • unitTangent1 R p +
        scaleFactor1 R p • vecPartialDeriv 1 (unitTangent1 R) p =
      Curvilinear.partialDeriv 0 (scaleFactor2 R) p • unitTangent2 R p +
        scaleFactor2 R p • vecPartialDeriv 0 (unitTangent2 R) p := by
  have hev0 : (fun q ↦ paramTangent R q 0) =ᶠ[𝓝 p]
      fun q ↦ scaleFactor1 R q • unitTangent1 R q :=
    (eventually_normalCross_ne_zero hR hnc).mono fun _ hq ↦
      paramTangent_zero_eq_scaleFactor1_smul hq
  have hev1 : (fun q ↦ paramTangent R q 1) =ᶠ[𝓝 p]
      fun q ↦ scaleFactor2 R q • unitTangent2 R q :=
    (eventually_normalCross_ne_zero hR hnc).mono fun _ hq ↦
      paramTangent_one_eq_scaleFactor2_smul hq
  have hL : paramSecondDeriv R p 1 0 =
      Curvilinear.partialDeriv 1 (scaleFactor1 R) p • unitTangent1 R p +
        scaleFactor1 R p • vecPartialDeriv 1 (unitTangent1 R) p := by
    rw [← vecPartialDeriv_paramTangent, vecPartialDeriv_congr_eventuallyEq hev0 1,
      vecPartialDeriv_smul (differentiableAt_scaleFactor1 hR hnc)
        (differentiableAt_unitTangent1 hR hnc) 1]
  have hR_eq : paramSecondDeriv R p 0 1 =
      Curvilinear.partialDeriv 0 (scaleFactor2 R) p • unitTangent2 R p +
        scaleFactor2 R p • vecPartialDeriv 0 (unitTangent2 R) p := by
    rw [← vecPartialDeriv_paramTangent, vecPartialDeriv_congr_eventuallyEq hev1 0,
      vecPartialDeriv_smul (differentiableAt_scaleFactor2 hR hnc)
        (differentiableAt_unitTangent2 hR hnc) 0]
  rw [← hL, ← hR_eq]; exact paramSecondDeriv_comm hR 1 0

/-- Relation `(e₁)_β = q e₂` at a `C²` curvature-line point. -/
theorem vecPartialDeriv_unitTangent1_1 {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (h : IsCurvatureLineAt R p) :
    vecPartialDeriv 1 (unitTangent1 R) p = qCoeff R p • unitTangent2 R p := by
  have hnc := h.1; have hA1 := h.scaleFactor1_pos
  have he1_1 := inner_unitTangent1_vecPartialDeriv hR hnc 1
  have he1_2 : inner ℝ (vecPartialDeriv 1 (unitTangent1 R) p) (unitTangent2 R p) = qCoeff R p := by
    have hdot := congrArg (fun v : ℝ³ ↦ inner ℝ v (unitTangent2 R p))
      (mixed_paramTangent_eq_frame hR hnc)
    simp only [inner_add_left, real_inner_smul_left, inner_unitTangent1_unitTangent2 h, mul_zero,
      zero_add, inner_self_unitTangent2 hnc, mul_one,
      inner_unitTangent2_vecPartialDeriv hR hnc 0, add_zero] at hdot
    rw [qCoeff_def, ← hdot, inv_mul_cancel_left₀ hA1.ne']
  have he1_N : inner ℝ (vecPartialDeriv 1 (unitTangent1 R) p) (unitNormal R p) = 0 := by
    have h0 : secondFundFormMat R p 1 0 = 0 := by
      rw [(secondFundFormMat_isSymm hR).apply 0 1, h.2.2]
    have hev0 : (fun q ↦ paramTangent R q 0) =ᶠ[𝓝 p]
        fun q ↦ scaleFactor1 R q • unitTangent1 R q :=
      (eventually_normalCross_ne_zero hR hnc).mono fun _ hq ↦
        paramTangent_zero_eq_scaleFactor1_smul hq
    have hL : paramSecondDeriv R p 1 0 =
        Curvilinear.partialDeriv 1 (scaleFactor1 R) p • unitTangent1 R p +
          scaleFactor1 R p • vecPartialDeriv 1 (unitTangent1 R) p := by
      rw [← vecPartialDeriv_paramTangent, vecPartialDeriv_congr_eventuallyEq hev0 1,
        vecPartialDeriv_smul (differentiableAt_scaleFactor1 hR hnc)
          (differentiableAt_unitTangent1 hR hnc) 1]
    rw [secondFundFormMat_apply, hL, inner_add_left, real_inner_smul_left,
      inner_unitTangent1_unitNormal, mul_zero, zero_add, real_inner_smul_left] at h0
    exact (mul_eq_zero.mp h0).resolve_left hA1.ne'
  have hexp := eq_inner_frame_basis h (vecPartialDeriv 1 (unitTangent1 R) p)
  rw [he1_1, he1_2, he1_N, zero_smul, zero_smul, zero_add, add_zero] at hexp; exact hexp

/-- Relation `(e₂)_α = p e₁` at a `C²` curvature-line point. -/
theorem vecPartialDeriv_unitTangent2_0 {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (h : IsCurvatureLineAt R p) :
    vecPartialDeriv 0 (unitTangent2 R) p = pCoeff R p • unitTangent1 R p := by
  have hnc := h.1; have hA2 := h.scaleFactor2_pos
  have he2_2 := inner_unitTangent2_vecPartialDeriv hR hnc 0
  have he2_1 : inner ℝ (vecPartialDeriv 0 (unitTangent2 R) p) (unitTangent1 R p) = pCoeff R p := by
    have hdot := congrArg (fun v : ℝ³ ↦ inner ℝ v (unitTangent1 R p))
      (mixed_paramTangent_eq_frame hR hnc)
    simp only [inner_add_left, real_inner_smul_left, inner_self_unitTangent1 hnc, mul_one,
      inner_unitTangent2_unitTangent1 h, mul_zero, zero_add,
      inner_unitTangent1_vecPartialDeriv hR hnc 1, add_zero] at hdot
    rw [pCoeff_def, hdot, inv_mul_cancel_left₀ hA2.ne']
  have he2_N : inner ℝ (vecPartialDeriv 0 (unitTangent2 R) p) (unitNormal R p) = 0 := by
    have h0 : secondFundFormMat R p 0 1 = 0 := h.2.2
    have hev1 : (fun q ↦ paramTangent R q 1) =ᶠ[𝓝 p]
        fun q ↦ scaleFactor2 R q • unitTangent2 R q :=
      (eventually_normalCross_ne_zero hR hnc).mono fun _ hq ↦
        paramTangent_one_eq_scaleFactor2_smul hq
    have hR_eq : paramSecondDeriv R p 0 1 =
        Curvilinear.partialDeriv 0 (scaleFactor2 R) p • unitTangent2 R p +
          scaleFactor2 R p • vecPartialDeriv 0 (unitTangent2 R) p := by
      rw [← vecPartialDeriv_paramTangent, vecPartialDeriv_congr_eventuallyEq hev1 0,
        vecPartialDeriv_smul (differentiableAt_scaleFactor2 hR hnc)
          (differentiableAt_unitTangent2 hR hnc) 0]
    rw [secondFundFormMat_apply, hR_eq, inner_add_left, real_inner_smul_left,
      inner_unitTangent2_unitNormal, mul_zero, zero_add, real_inner_smul_left] at h0
    exact (mul_eq_zero.mp h0).resolve_left hA2.ne'
  have hexp := eq_inner_frame_basis h (vecPartialDeriv 0 (unitTangent2 R) p)
  rw [he2_1, he2_2, he2_N, zero_smul, zero_smul, add_zero, add_zero] at hexp; exact hexp

/-- First Weingarten equation in frame form: `N_α = H_∘ e₁` at a `C²` curvature-line point. -/
theorem vecPartialDeriv_unitNormal_0 {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (h : IsCurvatureLineAt R p) :
    vecPartialDeriv 0 (unitNormal R) p = hCirc R p • unitTangent1 R p := by
  have hN_2 : inner ℝ (vecPartialDeriv 0 (unitNormal R) p) (unitTangent2 R p) = 0 := by
    have hneg := inner_vecPartialDeriv_unitTangent2_unitNormal hR h.1 0
    rw [vecPartialDeriv_unitTangent2_0 hR h, real_inner_smul_left, inner_unitTangent1_unitNormal,
      mul_zero] at hneg
    linarith
  have hN_N := inner_unitNormal_vecPartialDeriv hR h.1 0
  have hexp := eq_inner_frame_basis h (vecPartialDeriv 0 (unitNormal R) p)
  rw [← hCirc_def, hN_2, hN_N, zero_smul, zero_smul, add_zero, add_zero] at hexp; exact hexp

/-- Second Weingarten equation in frame form: `N_β = K_∘ e₂` at a `C²` curvature-line point. -/
theorem vecPartialDeriv_unitNormal_1 {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (h : IsCurvatureLineAt R p) :
    vecPartialDeriv 1 (unitNormal R) p = kCirc R p • unitTangent2 R p := by
  have hN_1 : inner ℝ (vecPartialDeriv 1 (unitNormal R) p) (unitTangent1 R p) = 0 := by
    have hneg := inner_vecPartialDeriv_unitTangent1_unitNormal hR h.1 1
    rw [vecPartialDeriv_unitTangent1_1 hR h, real_inner_smul_left, inner_unitTangent2_unitNormal,
      mul_zero] at hneg
    linarith
  have hN_N := inner_unitNormal_vecPartialDeriv hR h.1 1
  have hexp := eq_inner_frame_basis h (vecPartialDeriv 1 (unitNormal R) p)
  rw [← kCirc_def, hN_1, hN_N, zero_smul, zero_smul, zero_add, add_zero] at hexp; exact hexp

/-- Relation `H_∘ = -κ₁ A₁` at a regular point. -/
theorem hCirc_eq_neg_principalCurvature1_mul {R : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross R p ≠ 0) : hCirc R p = -principalCurvature1 R p * scaleFactor1 R p := by
  rw [principalCurvature1_def]; field_simp [(scaleFactor1_pos hnc).ne']

/-- Relation `H_∘ = A₁ / R₁` when `principalCurvature1 R p ≠ 0`. -/
theorem hCirc_eq_scaleFactor1_div_principalRadius1 {R : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross R p ≠ 0) (hk : principalCurvature1 R p ≠ 0) :
    hCirc R p = scaleFactor1 R p / principalRadius1 R p := by
  rw [principalRadius1_def, hCirc_eq_neg_principalCurvature1_mul hnc]
  field_simp [(scaleFactor1_pos hnc).ne', hk]

/-- Relation `K_∘ = -κ₂ A₂` at a regular point. -/
theorem kCirc_eq_neg_principalCurvature2_mul {R : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross R p ≠ 0) : kCirc R p = -principalCurvature2 R p * scaleFactor2 R p := by
  rw [principalCurvature2_def]; field_simp [(scaleFactor2_pos hnc).ne']

/-- Relation `K_∘ = A₂ / R₂` when `principalCurvature2 R p ≠ 0`. -/
theorem kCirc_eq_scaleFactor2_div_principalRadius2 {R : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross R p ≠ 0) (hk : principalCurvature2 R p ≠ 0) :
    kCirc R p = scaleFactor2 R p / principalRadius2 R p := by
  rw [principalRadius2_def, kCirc_eq_neg_principalCurvature2_mul hnc]
  field_simp [(scaleFactor2_pos hnc).ne', hk]

/-- **Weingarten / Rodrigues formula** along the first coordinate: `N_α = -κ₁ R_α`. -/
theorem weingarten_unitNormal_0 {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (h : IsCurvatureLineAt R p) :
    vecPartialDeriv 0 (unitNormal R) p = -principalCurvature1 R p • paramTangent R p 0 := by
  rw [vecPartialDeriv_unitNormal_0 hR h, hCirc_eq_neg_principalCurvature1_mul h.1,
    paramTangent_zero_eq_scaleFactor1_smul h.1, smul_smul, neg_mul]

/-- **Weingarten / Rodrigues formula** along the second coordinate: `N_β = -κ₂ R_β`. -/
theorem weingarten_unitNormal_1 {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (h : IsCurvatureLineAt R p) :
    vecPartialDeriv 1 (unitNormal R) p = -principalCurvature2 R p • paramTangent R p 1 := by
  rw [vecPartialDeriv_unitNormal_1 hR h, kCirc_eq_neg_principalCurvature2_mul h.1,
    paramTangent_one_eq_scaleFactor2_smul h.1, smul_smul, neg_mul]

/-- The `(0, 0)`-entry of the second fundamental form equals `κ₁ A₁²`. -/
theorem secondFundFormMat_zero_zero {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hnc : normalCross R p ≠ 0) :
    secondFundFormMat R p 0 0 = principalCurvature1 R p * scaleFactor1 R p ^ 2 := by
  have hd0 := (contDiffAt_paramTangent (m := 1) hR 0).differentiableAt (by norm_num)
  have hdN := differentiableAt_unitNormal hR hnc
  have h0 :
      Curvilinear.partialDeriv 0 (fun q ↦ inner ℝ (paramTangent R q 0) (unitNormal R q)) p = 0 := by
    have hev : (fun q ↦ inner ℝ (paramTangent R q 0) (unitNormal R q)) = fun _ ↦ (0 : ℝ) := by
      funext q; exact inner_paramTangent_unitNormal R q 0
    rw [hev, Curvilinear.partialDeriv_const]
  rw [partialDeriv_inner hd0 hdN 0, vecPartialDeriv_paramTangent, ← secondFundFormMat_apply,
    paramTangent_zero_eq_scaleFactor1_smul hnc, real_inner_smul_left,
    real_inner_comm (vecPartialDeriv 0 (unitNormal R) p), ← hCirc_def] at h0
  rw [principalCurvature1_def]; field_simp [(scaleFactor1_pos hnc).ne']; linarith

/-- The `(1, 1)`-entry of the second fundamental form equals `κ₂ A₂²`. -/
theorem secondFundFormMat_one_one {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hnc : normalCross R p ≠ 0) :
    secondFundFormMat R p 1 1 = principalCurvature2 R p * scaleFactor2 R p ^ 2 := by
  have hd1 := (contDiffAt_paramTangent (m := 1) hR 1).differentiableAt (by norm_num)
  have hdN := differentiableAt_unitNormal hR hnc
  have h0 :
      Curvilinear.partialDeriv 1 (fun q ↦ inner ℝ (paramTangent R q 1) (unitNormal R q)) p = 0 := by
    have hev : (fun q ↦ inner ℝ (paramTangent R q 1) (unitNormal R q)) = fun _ ↦ (0 : ℝ) := by
      funext q; exact inner_paramTangent_unitNormal R q 1
    rw [hev, Curvilinear.partialDeriv_const]
  rw [partialDeriv_inner hd1 hdN 1, vecPartialDeriv_paramTangent, ← secondFundFormMat_apply,
    paramTangent_one_eq_scaleFactor2_smul hnc, real_inner_smul_left,
    real_inner_comm (vecPartialDeriv 1 (unitNormal R) p), ← kCirc_def] at h0
  rw [principalCurvature2_def]; field_simp [(scaleFactor2_pos hnc).ne']; linarith

/-- At a `C²` curvature-line point, `weingartenMatrix R p = Matrix.diagonal ![-κ₁, -κ₂]`. -/
theorem weingartenMatrix_eq_diagonal {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (h : IsCurvatureLineAt R p) :
    weingartenMatrix R p =
      Matrix.diagonal ![-principalCurvature1 R p, -principalCurvature2 R p] := by
  have hA1 := h.scaleFactor1_pos.ne'; have hA2 := h.scaleFactor2_pos.ne'
  have hI : firstFundForm R p = Matrix.diagonal ![scaleFactor1 R p ^ 2, scaleFactor2 R p ^ 2] :=
    firstFundForm_eq_diagonal h
  have hIinv : (firstFundForm R p)⁻¹ =
      Matrix.diagonal ![(scaleFactor1 R p ^ 2)⁻¹, (scaleFactor2 R p ^ 2)⁻¹] := by
    refine Matrix.inv_eq_left_inv ?_; rw [hI]
    ext i j; fin_cases i <;> fin_cases j
    · simpa [← scaleFactor1_sq_eq_firstFundForm] using inv_mul_cancel₀ (pow_ne_zero 2 hA1)
    · simp
    · simp
    · simpa [← scaleFactor2_sq_eq_firstFundForm] using inv_mul_cancel₀ (pow_ne_zero 2 hA2)
  have hII00 := secondFundFormMat_zero_zero hR h.1
  have hII11 := secondFundFormMat_one_one hR h.1
  have hII01 : secondFundFormMat R p 0 1 = 0 := h.2.2
  have hII10 : secondFundFormMat R p 1 0 = 0 := by
    rw [(secondFundFormMat_isSymm hR).apply 0 1, hII01]
  have hII : secondFundFormMat R p =
      Matrix.diagonal ![principalCurvature1 R p * scaleFactor1 R p ^ 2,
        principalCurvature2 R p * scaleFactor2 R p ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j
    · simpa [secondFundFormMat_apply] using hII00
    · simpa [secondFundFormMat_apply] using hII01
    · simpa [secondFundFormMat_apply] using hII10
    · simpa [secondFundFormMat_apply] using hII11
  rw [weingartenMatrix_def, hIinv, hII]
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_apply_eq]; dsimp
    field_simp [hA1]
  · simp
  · simp
  · simp only [Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_apply_eq]; dsimp
    field_simp [hA2]

/-- At a `C²` curvature-line point, `meanCurvature R p = (1 / 2) * (κ₁ + κ₂)`. -/
theorem meanCurvature_eq_half_sum_principalCurvatures {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (h : IsCurvatureLineAt R p) :
    meanCurvature R p = (1 / 2 : ℝ) * (principalCurvature1 R p + principalCurvature2 R p) := by
  rw [meanCurvature_def, weingartenMatrix_eq_diagonal hR h, Matrix.trace_diagonal,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- At a `C²` curvature-line point, `gaussCurvature R p = κ₁ * κ₂`. -/
theorem gaussCurvature_eq_mul_principalCurvatures {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (h : IsCurvatureLineAt R p) :
    gaussCurvature R p = principalCurvature1 R p * principalCurvature2 R p := by
  rw [gaussCurvature_def, weingartenMatrix_eq_diagonal hR h, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul_neg]

end StructureEquations

/-! ### Gauss–Weingarten system and Gauss–Mainardi–Codazzi equations -/

section GaussWeingartenAndCodazzi

/-- Gauss formula `(e₁)_α = -p e₂ - H_∘ N` at a `C²` point on an open curvature-line domain. -/
theorem gauss_unitTangent1_0 {R : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U) :
    vecPartialDeriv 0 (unitTangent1 R) p =
      -pCoeff R p • unitTangent2 R p - hCirc R p • unitNormal R p := by
  have h := hcurv p hp
  have he1_1 := inner_unitTangent1_vecPartialDeriv hR h.1 0
  have he1_2 : inner ℝ (vecPartialDeriv 0 (unitTangent1 R) p) (unitTangent2 R p) = -pCoeff R p := by
    rw [inner_vecPartialDeriv_unitTangent1_unitTangent2 hU hp hR hcurv 0,
      vecPartialDeriv_unitTangent2_0 hR h, real_inner_smul_left,
      inner_self_unitTangent1 h.1, mul_one]
  have he1_N : inner ℝ (vecPartialDeriv 0 (unitTangent1 R) p) (unitNormal R p) = -hCirc R p := by
    rw [inner_vecPartialDeriv_unitTangent1_unitNormal hR h.1 0, hCirc_def]
  have hexp := eq_inner_frame_basis h (vecPartialDeriv 0 (unitTangent1 R) p)
  rw [he1_1, he1_2, he1_N, zero_smul, zero_add] at hexp; rw [hexp]; module

/-- Gauss formula `(e₂)_β = -q e₁ - K_∘ N` at a `C²` point on an open curvature-line domain. -/
theorem gauss_unitTangent2_1 {R : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U) :
    vecPartialDeriv 1 (unitTangent2 R) p =
      -qCoeff R p • unitTangent1 R p - kCirc R p • unitNormal R p := by
  have h := hcurv p hp
  have he2_2 := inner_unitTangent2_vecPartialDeriv hR h.1 1
  have he2_1 : inner ℝ (vecPartialDeriv 1 (unitTangent2 R) p) (unitTangent1 R p) = -qCoeff R p := by
    have h12 := inner_vecPartialDeriv_unitTangent1_unitTangent2 hU hp hR hcurv 1
    rw [vecPartialDeriv_unitTangent1_1 hR h, real_inner_smul_left,
      inner_self_unitTangent2 h.1, mul_one] at h12; linarith
  have he2_N : inner ℝ (vecPartialDeriv 1 (unitTangent2 R) p) (unitNormal R p) = -kCirc R p := by
    rw [inner_vecPartialDeriv_unitTangent2_unitNormal hR h.1 1, kCirc_def]
  have hexp := eq_inner_frame_basis h (vecPartialDeriv 1 (unitTangent2 R) p)
  rw [he2_1, he2_2, he2_N, zero_smul, add_zero] at hexp; rw [hexp]; module

/-- Moving frame matrix `(e₁, e₂, N)` whose columns are `unitTangent1`, `unitTangent2`, and
`unitNormal`. -/
def frameMatrix (R : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ![unitTangent1 R p, unitTangent2 R p, unitNormal R p] j i
/-- Defining formula for `Papers.arxiv_2401_07486.frameMatrix`. -/
theorem frameMatrix_def (R : ℝ² → ℝ³) (p : ℝ²) :
    frameMatrix R p =
      Matrix.of fun i j ↦ ![unitTangent1 R p, unitTangent2 R p, unitNormal R p] j i := rfl
/-- Entrywise evaluation of `Papers.arxiv_2401_07486.frameMatrix`. -/
@[simp]
theorem frameMatrix_apply (R : ℝ² → ℝ³) (p : ℝ²) (i j : Fin 3) :
    frameMatrix R p i j = ![unitTangent1 R p, unitTangent2 R p, unitNormal R p] j i := rfl

/-- First Gauss–Weingarten coefficient matrix in the `α`-direction. -/
def gaussWeingartenMat1 (R : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, pCoeff R p, hCirc R p], ![-pCoeff R p, 0, 0], ![-hCirc R p, 0, 0]]
/-- Defining formula for `Papers.arxiv_2401_07486.gaussWeingartenMat1`. -/
theorem gaussWeingartenMat1_def (R : ℝ² → ℝ³) (p : ℝ²) :
    gaussWeingartenMat1 R p =
      Matrix.of ![![0, pCoeff R p, hCirc R p], ![-pCoeff R p, 0, 0], ![-hCirc R p, 0, 0]] := rfl

/-- Second Gauss–Weingarten coefficient matrix in the `β`-direction. -/
def gaussWeingartenMat2 (R : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -qCoeff R p, 0], ![qCoeff R p, 0, kCirc R p], ![0, -kCirc R p, 0]]
/-- Defining formula for `Papers.arxiv_2401_07486.gaussWeingartenMat2`. -/
theorem gaussWeingartenMat2_def (R : ℝ² → ℝ³) (p : ℝ²) :
    gaussWeingartenMat2 R p =
      Matrix.of ![![0, -qCoeff R p, 0], ![qCoeff R p, 0, kCirc R p], ![0, -kCirc R p, 0]] := rfl

private lemma partialDeriv_frameMatrix_entry {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hnc : normalCross R p ≠ 0) (k : Fin 2) (i j : Fin 3) :
    Curvilinear.partialDeriv k (fun q ↦ frameMatrix R q i j) p =
      vecPartialDeriv k (![unitTangent1 R, unitTangent2 R, unitNormal R] j) p i := by
  fin_cases j
  · exact (vecPartialDeriv_apply_coord (differentiableAt_unitTangent1 hR hnc) k i).symm
  · exact (vecPartialDeriv_apply_coord (differentiableAt_unitTangent2 hR hnc) k i).symm
  · exact (vecPartialDeriv_apply_coord (differentiableAt_unitNormal hR hnc) k i).symm

/-- Matrix Gauss–Weingarten equation in the `α`-direction:
`(e₁, e₂, N)_α = (e₁, e₂, N) · gaussWeingartenMat1`. -/
theorem partialDeriv_frameMatrix_0 {R : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U) :
    Matrix.of (fun i j ↦ Curvilinear.partialDeriv 0 (fun q ↦ frameMatrix R q i j) p) =
      frameMatrix R p * gaussWeingartenMat1 R p := by
  have h := hcurv p hp; ext i j
  rw [Matrix.of_apply, partialDeriv_frameMatrix_entry hR h.1 0 i j, Matrix.mul_apply,
    Fin.sum_univ_three]
  fin_cases j
  · change vecPartialDeriv 0 (unitTangent1 R) p i = _
    rw [gauss_unitTangent1_0 hU hp hR hcurv]
    simp [frameMatrix_apply, gaussWeingartenMat1_def, sub_eq_add_neg]; ring
  · change vecPartialDeriv 0 (unitTangent2 R) p i = _
    rw [vecPartialDeriv_unitTangent2_0 hR h]
    simp [frameMatrix_apply, gaussWeingartenMat1_def, mul_comm]
  · change vecPartialDeriv 0 (unitNormal R) p i = _
    rw [vecPartialDeriv_unitNormal_0 hR h]
    simp [frameMatrix_apply, gaussWeingartenMat1_def, mul_comm]

/-- Matrix Gauss–Weingarten equation in the `β`-direction:
`(e₁, e₂, N)_β = (e₁, e₂, N) · gaussWeingartenMat2`. -/
theorem partialDeriv_frameMatrix_1 {R : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U) :
    Matrix.of (fun i j ↦ Curvilinear.partialDeriv 1 (fun q ↦ frameMatrix R q i j) p) =
      frameMatrix R p * gaussWeingartenMat2 R p := by
  have h := hcurv p hp; ext i j
  rw [Matrix.of_apply, partialDeriv_frameMatrix_entry hR h.1 1 i j, Matrix.mul_apply,
    Fin.sum_univ_three]
  fin_cases j
  · change vecPartialDeriv 1 (unitTangent1 R) p i = _
    rw [vecPartialDeriv_unitTangent1_1 hR h]
    simp [frameMatrix_apply, gaussWeingartenMat2_def, mul_comm]
  · change vecPartialDeriv 1 (unitTangent2 R) p i = _
    rw [gauss_unitTangent2_1 hU hp hR hcurv]
    simp [frameMatrix_apply, gaussWeingartenMat2_def, sub_eq_add_neg]; ring
  · change vecPartialDeriv 1 (unitNormal R) p i = _
    rw [vecPartialDeriv_unitNormal_1 hR h]
    simp [frameMatrix_apply, gaussWeingartenMat2_def, mul_comm]

private lemma contDiffAt_pCoeff {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 3 R p) (hnc : normalCross R p ≠ 0) : ContDiffAt ℝ 1 (pCoeff R) p :=
  (((contDiffAt_scaleFactor2 (m := 2) hR hnc).of_le (by norm_num)).inv
    (scaleFactor2_pos hnc).ne').mul
    (Curvilinear.contDiffAt_partialDeriv (contDiffAt_scaleFactor1 (m := 2) hR hnc) 1)

private lemma contDiffAt_qCoeff {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 3 R p) (hnc : normalCross R p ≠ 0) : ContDiffAt ℝ 1 (qCoeff R) p :=
  (((contDiffAt_scaleFactor1 (m := 2) hR hnc).of_le (by norm_num)).inv
    (scaleFactor1_pos hnc).ne').mul
    (Curvilinear.contDiffAt_partialDeriv (contDiffAt_scaleFactor2 (m := 2) hR hnc) 0)

private lemma contDiffAt_hCirc {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 3 R p) (hnc : normalCross R p ≠ 0) : ContDiffAt ℝ 1 (hCirc R) p :=
  (((contDiffAt_unitNormal (m := 2) hR hnc).fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiffAt_const).inner ℝ ((contDiffAt_unitTangent1 (m := 2) hR hnc).of_le (by norm_num))

private lemma contDiffAt_kCirc {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 3 R p) (hnc : normalCross R p ≠ 0) : ContDiffAt ℝ 1 (kCirc R) p :=
  (((contDiffAt_unitNormal (m := 2) hR hnc).fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiffAt_const).inner ℝ ((contDiffAt_unitTangent2 (m := 2) hR hnc).of_le (by norm_num))

private lemma eventually_contDiffOn_nhds {R : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 R q :=
  Filter.Eventually.mono (hU.mem_nhds hp) fun q hq ↦
    ((hR q hq).contDiffAt (hU.mem_nhds hq)).of_le (by norm_num)

private lemma gauss_codazzi_comm_unitNormal {R : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U) :
    (Curvilinear.partialDeriv 1 (hCirc R) p - pCoeff R p * kCirc R p) • unitTangent1 R p +
      (qCoeff R p * hCirc R p - Curvilinear.partialDeriv 0 (kCirc R) p) • unitTangent2 R p = 0 := by
  have hRp : ContDiffAt ℝ 3 R p := (hR p hp).contDiffAt (hU.mem_nhds hp)
  have hRp2 : ContDiffAt ℝ 2 R p := hRp.of_le (by norm_num)
  have h := hcurv p hp
  have hcomm := vecPartialDeriv_comm (contDiffAt_unitNormal (m := 2) hRp h.1) 1 0
  have hev0 : vecPartialDeriv 0 (unitNormal R) =ᶠ[𝓝 p] fun q ↦ hCirc R q • unitTangent1 R q :=
    ((eventually_contDiffOn_nhds hU hp hR).and (eventually_isCurvatureLineAt hU hp hcurv)).mono
      fun _ ⟨hRq, hcq⟩ ↦ vecPartialDeriv_unitNormal_0 hRq hcq
  have hev1 : vecPartialDeriv 1 (unitNormal R) =ᶠ[𝓝 p] fun q ↦ kCirc R q • unitTangent2 R q :=
    ((eventually_contDiffOn_nhds hU hp hR).and (eventually_isCurvatureLineAt hU hp hcurv)).mono
      fun _ ⟨hRq, hcq⟩ ↦ vecPartialDeriv_unitNormal_1 hRq hcq
  rw [vecPartialDeriv_congr_eventuallyEq hev0 1, vecPartialDeriv_congr_eventuallyEq hev1 0,
    vecPartialDeriv_smul ((contDiffAt_hCirc hRp h.1).differentiableAt (by norm_num))
      (differentiableAt_unitTangent1 hRp2 h.1) 1,
    vecPartialDeriv_smul ((contDiffAt_kCirc hRp h.1).differentiableAt (by norm_num))
      (differentiableAt_unitTangent2 hRp2 h.1) 0,
    vecPartialDeriv_unitTangent1_1 hRp2 h, vecPartialDeriv_unitTangent2_0 hRp2 h] at hcomm
  have hsub := sub_eq_zero.mpr hcomm
  convert hsub using 1; simp only [smul_smul]; module

/-- **Mainardi–Codazzi equation** for `H_∘`: `(H_∘)_β = p K_∘`. -/
theorem codazzi_hCirc {R : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U) :
    Curvilinear.partialDeriv 1 (hCirc R) p = pCoeff R p * kCirc R p := by
  have h := hcurv p hp
  have hdot := congrArg (fun v : ℝ³ ↦ inner ℝ v (unitTangent1 R p))
    (gauss_codazzi_comm_unitNormal hU hp hR hcurv)
  simp only [inner_zero_left, inner_add_left, real_inner_smul_left,
    inner_self_unitTangent1 h.1, inner_unitTangent2_unitTangent1 h, mul_one, mul_zero,
    add_zero] at hdot
  linarith

/-- **Mainardi–Codazzi equation** for `K_∘`: `(K_∘)_α = q H_∘`. -/
theorem codazzi_kCirc {R : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U) :
    Curvilinear.partialDeriv 0 (kCirc R) p = qCoeff R p * hCirc R p := by
  have h := hcurv p hp
  have hdot := congrArg (fun v : ℝ³ ↦ inner ℝ v (unitTangent2 R p))
    (gauss_codazzi_comm_unitNormal hU hp hR hcurv)
  simp only [inner_zero_left, inner_add_left, real_inner_smul_left,
    inner_unitTangent1_unitTangent2 h, inner_self_unitTangent2 h.1, mul_zero, mul_one,
    zero_add] at hdot
  linarith

/-- **Gauss equation** in curvature-line coordinates: `p_β + q_α + H_∘ K_∘ = 0`. -/
theorem gauss_equation {R : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U) :
    Curvilinear.partialDeriv 1 (pCoeff R) p + Curvilinear.partialDeriv 0 (qCoeff R) p +
      hCirc R p * kCirc R p = 0 := by
  have hRp : ContDiffAt ℝ 3 R p := (hR p hp).contDiffAt (hU.mem_nhds hp)
  have hRp2 : ContDiffAt ℝ 2 R p := hRp.of_le (by norm_num)
  have h := hcurv p hp; have hnc := h.1
  have hcomm := vecPartialDeriv_comm (contDiffAt_unitTangent2 (m := 2) hRp hnc) 1 0
  have hev0 : vecPartialDeriv 0 (unitTangent2 R) =ᶠ[𝓝 p] fun q ↦ pCoeff R q • unitTangent1 R q :=
    ((eventually_contDiffOn_nhds hU hp hR).and (eventually_isCurvatureLineAt hU hp hcurv)).mono
      fun _ ⟨hRq, hcq⟩ ↦ vecPartialDeriv_unitTangent2_0 hRq hcq
  have hev1 : vecPartialDeriv 1 (unitTangent2 R) =ᶠ[𝓝 p]
      fun q ↦ (-qCoeff R q) • unitTangent1 R q - kCirc R q • unitNormal R q := by
    rcases Metric.isOpen_iff.mp hU p hp with ⟨ε, hε, hsub⟩
    filter_upwards [Metric.ball_mem_nhds p hε] with q hq
    have hRq : ContDiffAt ℝ 2 R q := ((hR q (hsub hq)).contDiffAt (hU.mem_nhds (hsub hq))).of_le
      (by norm_num)
    simpa [neg_smul] using
      gauss_unitTangent2_1 Metric.isOpen_ball hq hRq (fun r hr ↦ hcurv r (hsub hr))
  have hdq := (contDiffAt_qCoeff hRp hnc).differentiableAt (by norm_num)
  have hdk := (contDiffAt_kCirc hRp hnc).differentiableAt (by norm_num)
  have hde1 := differentiableAt_unitTangent1 hRp2 hnc
  have hdN := differentiableAt_unitNormal hRp2 hnc
  have hdiff1 : DifferentiableAt ℝ (fun q ↦ (-qCoeff R q) • unitTangent1 R q) p := hdq.neg.smul hde1
  have hdiff2 : DifferentiableAt ℝ (fun q ↦ kCirc R q • unitNormal R q) p := hdk.smul hdN
  have hneg_smul : (fun q ↦ (-qCoeff R q) • unitTangent1 R q) =
      fun q ↦ (-qCoeff R) q • unitTangent1 R q := rfl
  rw [vecPartialDeriv_congr_eventuallyEq hev0 1, vecPartialDeriv_congr_eventuallyEq hev1 0,
    vecPartialDeriv_smul ((contDiffAt_pCoeff hRp hnc).differentiableAt (by norm_num)) hde1 1,
    vecPartialDeriv_sub hdiff1 hdiff2 0, hneg_smul,
    vecPartialDeriv_smul hdq.neg hde1 0, vecPartialDeriv_smul hdk hdN 0,
    vecPartialDeriv_unitTangent1_1 hRp2 h, gauss_unitTangent1_0 hU hp hRp2 hcurv,
    vecPartialDeriv_unitNormal_0 hRp2 h] at hcomm
  have hneg_q :
      Curvilinear.partialDeriv 0 (-qCoeff R) p = -Curvilinear.partialDeriv 0 (qCoeff R) p :=
    Curvilinear.partialDeriv_neg 0 (qCoeff R) p
  have hcomm_sub : (Curvilinear.partialDeriv 1 (pCoeff R) p • unitTangent1 R p +
      pCoeff R p • qCoeff R p • unitTangent2 R p) -
      (Curvilinear.partialDeriv 0 (-qCoeff R) p • unitTangent1 R p +
        (-qCoeff R) p • (-pCoeff R p • unitTangent2 R p - hCirc R p • unitNormal R p) -
        (Curvilinear.partialDeriv 0 (kCirc R) p • unitNormal R p +
          kCirc R p • hCirc R p • unitTangent1 R p)) = 0 := sub_eq_zero.mpr hcomm
  have hdot := congrArg (fun v : ℝ³ ↦ inner ℝ v (unitTangent1 R p)) hcomm_sub
  simp only [inner_zero_left, inner_sub_left, inner_add_left, real_inner_smul_left,
    inner_self_unitTangent1 hnc, inner_unitTangent2_unitTangent1 h, inner_unitNormal_unitTangent1,
    mul_zero, mul_one, zero_add, add_zero, sub_zero] at hdot
  rw [hneg_q] at hdot; linarith

end GaussWeingartenAndCodazzi

/-! ### Curvature-line intrinsic divergence and gradient operators -/

section IntrinsicOperators

/-- Curvature-line intrinsic surface divergence of `W : ℝ² → ℝ³`:
`div W = (A₁ A₂)⁻¹ (∂₀ (⟨W, e₁⟩ A₂) + ∂₁ (⟨W, e₂⟩ A₁))`. -/
def curvatureLineDiv (R W : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  (scaleFactor1 R p * scaleFactor2 R p)⁻¹ *
    (Curvilinear.partialDeriv 0
        (fun q ↦ inner ℝ (W q) (unitTangent1 R q) * scaleFactor2 R q) p +
      Curvilinear.partialDeriv 1
        (fun q ↦ inner ℝ (W q) (unitTangent2 R q) * scaleFactor1 R q) p)

/-- Defining formula for `Papers.arxiv_2401_07486.curvatureLineDiv`. -/
theorem curvatureLineDiv_def (R W : ℝ² → ℝ³) (p : ℝ²) :
    curvatureLineDiv R W p =
      (scaleFactor1 R p * scaleFactor2 R p)⁻¹ *
        (Curvilinear.partialDeriv 0
            (fun q ↦ inner ℝ (W q) (unitTangent1 R q) * scaleFactor2 R q) p +
          Curvilinear.partialDeriv 1
            (fun q ↦ inner ℝ (W q) (unitTangent2 R q) * scaleFactor1 R q) p) := rfl

/-- Curvature-line intrinsic surface gradient of `f : ℝ² → ℝ`:
`∇ f = (∂₀ f / A₁) e₁ + (∂₁ f / A₂) e₂`. -/
def curvatureLineGrad (R : ℝ² → ℝ³) (f : ℝ² → ℝ) (p : ℝ²) : ℝ³ :=
  (Curvilinear.partialDeriv 0 f p / scaleFactor1 R p) • unitTangent1 R p +
    (Curvilinear.partialDeriv 1 f p / scaleFactor2 R p) • unitTangent2 R p

/-- Defining formula for `Papers.arxiv_2401_07486.curvatureLineGrad`. -/
theorem curvatureLineGrad_def (R : ℝ² → ℝ³) (f : ℝ² → ℝ) (p : ℝ²) :
    curvatureLineGrad R f p =
      (Curvilinear.partialDeriv 0 f p / scaleFactor1 R p) • unitTangent1 R p +
        (Curvilinear.partialDeriv 1 f p / scaleFactor2 R p) • unitTangent2 R p := rfl

/-- `curvatureLineGrad` is orthogonal to `unitNormal`. -/
@[simp]
theorem inner_curvatureLineGrad_unitNormal (R : ℝ² → ℝ³) (f : ℝ² → ℝ) (p : ℝ²) :
    inner ℝ (curvatureLineGrad R f p) (unitNormal R p) = 0 := by
  simp [curvatureLineGrad_def, inner_add_left, real_inner_smul_left]

/-- Bridge between `curvatureLineDiv` and `ParametricSurface.surfaceDiv` on an open
curvature-line domain. -/
theorem curvatureLineDiv_eq_surfaceDiv {R W : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hcurv : IsCurvatureLineOn R U) :
    curvatureLineDiv R W p =
      surfaceDiv R (fun q ↦ toLp 2
        ![inner ℝ (W q) (unitTangent1 R q) / scaleFactor1 R q,
          inner ℝ (W q) (unitTangent2 R q) / scaleFactor2 R q]) p := by
  have h := hcurv p hp
  rw [curvatureLineDiv_def, surfaceDiv_def, areaElement_eq_mul_scaleFactors h,
    Curvilinear.divergence_def, Fin.sum_univ_two]
  congr 1; congr 1
  · refine Curvilinear.partialDeriv_congr_eventuallyEq ?_ 0
    filter_upwards [eventually_isCurvatureLineAt hU hp hcurv] with q hq
    rw [areaElement_eq_mul_scaleFactors hq]; simp only [Matrix.cons_val_zero]
    field_simp [hq.scaleFactor1_pos.ne']
  · refine Curvilinear.partialDeriv_congr_eventuallyEq ?_ 1
    filter_upwards [eventually_isCurvatureLineAt hU hp hcurv] with q hq
    rw [areaElement_eq_mul_scaleFactors hq]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hq.scaleFactor2_pos.ne']

/-- Expansion of `curvatureLineDiv` for a tangential field `v₁ e₁ + v₂ e₂`. -/
theorem curvatureLineDiv_tangential {R : ℝ² → ℝ³} {U : Set ℝ²} {v₁ v₂ : ℝ² → ℝ} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U)
    (hv₁ : DifferentiableAt ℝ v₁ p) (hv₂ : DifferentiableAt ℝ v₂ p) :
    curvatureLineDiv R (fun q ↦ v₁ q • unitTangent1 R q + v₂ q • unitTangent2 R q) p =
      (scaleFactor1 R p)⁻¹ * (Curvilinear.partialDeriv 0 v₁ p + pCoeff R p * v₂ p) +
        (scaleFactor2 R p)⁻¹ * (Curvilinear.partialDeriv 1 v₂ p + qCoeff R p * v₁ p) := by
  have h := hcurv p hp
  have hev1 : (fun q ↦ inner ℝ (v₁ q • unitTangent1 R q + v₂ q • unitTangent2 R q)
        (unitTangent1 R q) * scaleFactor2 R q) =ᶠ[𝓝 p] fun q ↦ v₁ q * scaleFactor2 R q := by
    filter_upwards [eventually_isCurvatureLineAt hU hp hcurv] with q hq
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_self_unitTangent1 hq.1, inner_unitTangent2_unitTangent1 hq]; ring
  have hev2 : (fun q ↦ inner ℝ (v₁ q • unitTangent1 R q + v₂ q • unitTangent2 R q)
        (unitTangent2 R q) * scaleFactor1 R q) =ᶠ[𝓝 p] fun q ↦ v₂ q * scaleFactor1 R q := by
    filter_upwards [eventually_isCurvatureLineAt hU hp hcurv] with q hq
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_unitTangent1_unitTangent2 hq, inner_self_unitTangent2 hq.1]; ring
  rw [curvatureLineDiv_def, Curvilinear.partialDeriv_congr_eventuallyEq hev1 0,
    Curvilinear.partialDeriv_congr_eventuallyEq hev2 1,
    Curvilinear.partialDeriv_mul hv₁ (differentiableAt_scaleFactor2 hR h.1) 0,
    Curvilinear.partialDeriv_mul hv₂ (differentiableAt_scaleFactor1 hR h.1) 1,
    partialDeriv_scaleFactor2_0 h.1, partialDeriv_scaleFactor1_1 h.1]
  field_simp [h.scaleFactor1_pos.ne', h.scaleFactor2_pos.ne']; ring

/-- Adding a normal component `f • unitNormal R` does not change `curvatureLineDiv`. -/
theorem curvatureLineDiv_add_normal_smul (R W : ℝ² → ℝ³) (f : ℝ² → ℝ) (p : ℝ²) :
    curvatureLineDiv R (fun q ↦ W q + f q • unitNormal R q) p = curvatureLineDiv R W p := by
  simp only [curvatureLineDiv_def, inner_add_left, real_inner_smul_left,
    inner_unitNormal_unitTangent1, inner_unitNormal_unitTangent2, mul_zero, add_zero]

/-- Additivity of `curvatureLineDiv` on differentiable vector fields. -/
theorem curvatureLineDiv_add {R W₁ W₂ : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hnc : normalCross R p ≠ 0)
    (hW₁ : DifferentiableAt ℝ W₁ p) (hW₂ : DifferentiableAt ℝ W₂ p) :
    curvatureLineDiv R (fun q ↦ W₁ q + W₂ q) p =
      curvatureLineDiv R W₁ p + curvatureLineDiv R W₂ p := by
  have hdA1 := differentiableAt_scaleFactor1 hR hnc
  have hdA2 := differentiableAt_scaleFactor2 hR hnc
  have hde1 := differentiableAt_unitTangent1 hR hnc
  have hde2 := differentiableAt_unitTangent2 hR hnc
  have hfun1 : (fun q ↦ inner ℝ (W₁ q + W₂ q) (unitTangent1 R q) * scaleFactor2 R q) =
      fun q ↦ inner ℝ (W₁ q) (unitTangent1 R q) * scaleFactor2 R q +
        inner ℝ (W₂ q) (unitTangent1 R q) * scaleFactor2 R q := by
    funext q; simp [inner_add_left, add_mul]
  have hfun2 : (fun q ↦ inner ℝ (W₁ q + W₂ q) (unitTangent2 R q) * scaleFactor1 R q) =
      fun q ↦ inner ℝ (W₁ q) (unitTangent2 R q) * scaleFactor1 R q +
        inner ℝ (W₂ q) (unitTangent2 R q) * scaleFactor1 R q := by
    funext q; simp [inner_add_left, add_mul]
  rw [curvatureLineDiv_def, hfun1, hfun2,
    Curvilinear.partialDeriv_add ((hW₁.inner ℝ hde1).fun_mul hdA2)
      ((hW₂.inner ℝ hde1).fun_mul hdA2) 0,
    Curvilinear.partialDeriv_add ((hW₁.inner ℝ hde2).fun_mul hdA1)
      ((hW₂.inner ℝ hde2).fun_mul hdA1) 1,
    curvatureLineDiv_def, curvatureLineDiv_def]; ring

/-- Product rule for `curvatureLineDiv`: `div (f W) = ⟨∇ f, W⟩ + f · div W`. -/
theorem curvatureLineDiv_smul {R W : ℝ² → ℝ³} {f : ℝ² → ℝ} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (h : IsCurvatureLineAt R p)
    (hf : DifferentiableAt ℝ f p) (hW : DifferentiableAt ℝ W p) :
    curvatureLineDiv R (fun q ↦ f q • W q) p =
      inner ℝ (curvatureLineGrad R f p) (W p) + f p * curvatureLineDiv R W p := by
  have hW1A2 := (hW.inner ℝ (differentiableAt_unitTangent1 hR h.1)).fun_mul
    (differentiableAt_scaleFactor2 hR h.1)
  have hW2A1 := (hW.inner ℝ (differentiableAt_unitTangent2 hR h.1)).fun_mul
    (differentiableAt_scaleFactor1 hR h.1)
  have hfun1 : (fun q ↦ inner ℝ (f q • W q) (unitTangent1 R q) * scaleFactor2 R q) =
      fun q ↦ f q * (inner ℝ (W q) (unitTangent1 R q) * scaleFactor2 R q) := by
    funext q; simp [real_inner_smul_left]; ring
  have hfun2 : (fun q ↦ inner ℝ (f q • W q) (unitTangent2 R q) * scaleFactor1 R q) =
      fun q ↦ f q * (inner ℝ (W q) (unitTangent2 R q) * scaleFactor1 R q) := by
    funext q; simp [real_inner_smul_left]; ring
  rw [curvatureLineDiv_def, hfun1, hfun2,
    Curvilinear.partialDeriv_mul hf hW1A2 0, Curvilinear.partialDeriv_mul hf hW2A1 1,
    curvatureLineDiv_def, curvatureLineGrad_def, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm (unitTangent1 R p), real_inner_comm (unitTangent2 R p)]
  field_simp [h.scaleFactor1_pos.ne', h.scaleFactor2_pos.ne']; ring

end IntrinsicOperators

end Papers.arxiv_2401_07486

end
