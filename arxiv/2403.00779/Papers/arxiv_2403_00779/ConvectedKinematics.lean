module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Acharya, "Mid-surface scaling
   invariance of some bending strain measures", arXiv:2403.00779,
   https://arxiv.org/abs/2403.00779v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.InnerProductSpace.Polar.Isometry
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Convected Shell Kinematics, Right Polar Decomposition, and Curvature Tensors

This module formalizes the convected-coordinate differential geometry and nonlinear shell
kinematics of Amit Acharya, *Mid-surface scaling invariance of some bending strain measures*
(`arXiv:2403.00779`), under standard Lean axioms on parametrized mid-surfaces
$\mathbf{X}, \mathbf{x} : \mathbb{R}^2 \to \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 2) →
EuclideanSpace ℝ (Fin 3)`):

1. **Tangent plane, convected bases, and dual bases**: tangent subspace `tangentPlane`,
   intrinsic convected basis vectors `tangentBasisVec`, the `2`-dimensional basis `convectedBasis`
   at regular points (`ParametricSurface.normalCross σ ξ ≠ 0`), contravariant dual vectors
   `dualTangent` and `dualTangentVec`, biorthogonality, normal orthogonality, vector expansions,
   and the inverse-metric Gram identity.
2. **Dyadic tensor outer product**: rank-one Hilbert-space tensor product `dyad` ($\mathbf{u}
   \otimes \mathbf{v}$) acting by inner-product contraction, bilinearity, composition, and adjoint
   flip `(dyad u v).adjoint = dyad v u`.
3. **Shell deformation gradient**: intrinsic map `defGrad` ($\mathbf{f} : T_{\mathbf{X}} \to
   T_{\mathbf{x}}$) and ambient tensor `ambientDefGrad` ($\mathbf{e}_\alpha \otimes
   \mathbf{E}^\alpha$), basis transport $\mathbf{f}\cdot\mathbf{E}_\alpha = \mathbf{e}_\alpha$,
   Fréchet differential chain rule, bijectivity at regular pairs, and adjoint transport.
4. **Right polar decomposition**: right stretch tensor `rightStretch` ($\mathbf{U}$) and polar
   rotation factor `polarRotation` ($\mathbf{r}$) with $\mathbf{f} = \mathbf{r}\cdot\mathbf{U}$,
   positivity and symmetry of $\mathbf{U}$, $\mathbf{U}^2 = \mathbf{f}^T\mathbf{f}$, isometric
   equivalence `polarRotationIsometry` at regular pairs, and uniqueness of $(\mathbf{r},
   \mathbf{U})$.
5. **Shell curvature tensors**: unit-normal partial derivatives `unitNormalDeriv`
   ($\mathbf{N}_{,\beta}$, $\mathbf{n}_{,\beta}$), tangentiality at $C^2$ regular points,
   Weingarten pairing with `ParametricSurface.secondFundFormMat`, ambient and intrinsic curvature
   tensors `ambientCurvatureTensor` and `curvatureTensor` ($\mathbf{B}$, $\mathbf{b}$), and
   symmetry of `curvatureTensor`.
6. **Stretch Frobenius norm**: `stretchNorm` ($|\mathbf{U}| = \sqrt{\mathbf{U}:\mathbf{U}} =
   \sqrt{\mathrm{tr}(\mathbf{f}^T\mathbf{f})}$), the inverse-reference/deformed metric trace
   formula, strict positivity at regular points, and curved parabolic-cylinder witnesses.

## Main declarations

- `Papers.arxiv_2403_00779.tangentPlane`, `Papers.arxiv_2403_00779.tangentBasisVec`,
  `Papers.arxiv_2403_00779.convectedBasis`, `Papers.arxiv_2403_00779.dualTangent`,
  `Papers.arxiv_2403_00779.dualTangentVec`, `Papers.arxiv_2403_00779.dualBasis`.
- `Papers.arxiv_2403_00779.dyad`, `Papers.arxiv_2403_00779.adjoint_dyad`,
  `Papers.arxiv_2403_00779.dyad_comp_dyad`.
- `Papers.arxiv_2403_00779.defGrad`, `Papers.arxiv_2403_00779.ambientDefGrad`,
  `Papers.arxiv_2403_00779.defGrad_tangentBasisVec`,
  `Papers.arxiv_2403_00779.bijective_defGrad`.
- `Papers.arxiv_2403_00779.rightStretch`, `Papers.arxiv_2403_00779.polarRotation`,
  `Papers.arxiv_2403_00779.polarRotation_comp_rightStretch`,
  `Papers.arxiv_2403_00779.polarRotationIsometry`, `Papers.arxiv_2403_00779.right_polar_unique`.
- `Papers.arxiv_2403_00779.unitNormalDeriv`,
  `Papers.arxiv_2403_00779.unitNormalDeriv_mem_tangentPlane`,
  `Papers.arxiv_2403_00779.inner_paramTangent_unitNormalDeriv`,
  `Papers.arxiv_2403_00779.ambientCurvatureTensor`,
  `Papers.arxiv_2403_00779.curvatureTensor`,
  `Papers.arxiv_2403_00779.isSymmetric_curvatureTensor`.
- `Papers.arxiv_2403_00779.stretchNorm`,
  `Papers.arxiv_2403_00779.stretchNorm_eq_sqrt_trace_rightStretch_sq`,
  `Papers.arxiv_2403_00779.stretchNorm_eq_sqrt_trace_adjoint_defGrad_comp_defGrad`,
  `Papers.arxiv_2403_00779.trace_adjoint_defGrad_comp_defGrad`,
  `Papers.arxiv_2403_00779.stretchNorm_pos_of_regular`.

## Source correspondence

Corresponds to Section 1 (kinematic preliminaries, convected bases, deformation gradient, right
polar decomposition, and curvature tensors) and the stretch-norm identity in Section 2 (eq. after
(2b), $|\mathbf{U}| = \sqrt{\mathbf{U}:\mathbf{U}} = \sqrt{\mathrm{tr}(\mathbf{f}^T\mathbf{f})}$)
of `main.tex` (`arXiv:2403.00779v1`).

## Formalization Notes

None.
-/

public section

open Function Matrix WithLp
open scoped ContDiff InnerProductSpace Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2403_00779

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Tangent plane, convected bases, and dual bases -/

section TangentAndDualBases

/-- The tangent plane $T_{\boldsymbol{\sigma}(\xi)} \subseteq \mathbb{R}^3$ of a parametrized shell
mid-surface $\sigma : \mathbb{R}^2 \to \mathbb{R}^3$ at convected coordinates $\xi$. -/
@[expose] def tangentPlane (σ : ℝ² → ℝ³) (ξ : ℝ²) : Submodule ℝ ℝ³ :=
  LinearMap.range (fderiv ℝ σ ξ : ℝ² →ₗ[ℝ] ℝ³)

/-- Defining formula for `tangentPlane`. -/
theorem tangentPlane_def (σ : ℝ² → ℝ³) (ξ : ℝ²) :
    tangentPlane σ ξ = LinearMap.range (fderiv ℝ σ ξ : ℝ² →ₗ[ℝ] ℝ³) := by rfl

/-- Characterization of `tangentPlane σ ξ` as linear combinations of the two convected tangent
vectors. -/
theorem mem_tangentPlane_iff (σ : ℝ² → ℝ³) (ξ : ℝ²) (w : ℝ³) :
    w ∈ tangentPlane σ ξ ↔
      ∃ c₀ c₁ : ℝ,
        w = c₀ • ParametricSurface.paramTangent σ ξ 0 +
          c₁ • ParametricSurface.paramTangent σ ξ 1 :=
  ParametricSurface.mem_range_fderiv_iff σ ξ w

/-- Each convected coordinate tangent vector lies in `tangentPlane σ ξ`. -/
theorem paramTangent_mem_tangentPlane (σ : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2) :
    ParametricSurface.paramTangent σ ξ α ∈ tangentPlane σ ξ :=
  ⟨EuclideanSpace.single α 1, rfl⟩

/-- The unit normal vector belongs to the orthogonal complement `(tangentPlane σ ξ)ᗮ`. -/
@[simp]
theorem unitNormal_mem_orthogonal_tangentPlane (σ : ℝ² → ℝ³) (ξ : ℝ²) :
    ParametricSurface.unitNormal σ ξ ∈ (tangentPlane σ ξ)ᗮ :=
  ParametricSurface.unitNormal_mem_orthogonal_range_fderiv σ ξ

/-- At a regular point (`ParametricSurface.normalCross σ ξ ≠ 0`), an ambient vector in `ℝ³` lies in
`tangentPlane σ ξ` if and only if it is orthogonal to `ParametricSurface.unitNormal σ ξ`. -/
theorem mem_tangentPlane_iff_inner_unitNormal_eq_zero {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (hnc : ParametricSurface.normalCross σ ξ ≠ 0) (w : ℝ³) :
    w ∈ tangentPlane σ ξ ↔ ⟪ParametricSurface.unitNormal σ ξ, w⟫_ℝ = 0 := by
  refine ⟨fun hw ↦ (Submodule.mem_orthogonal' _ _).mp
    (unitNormal_mem_orthogonal_tangentPlane σ ξ) w hw, fun h0 ↦ ?_⟩
  rw [← Submodule.orthogonal_orthogonal (tangentPlane σ ξ), Submodule.mem_orthogonal]
  intro ν hν
  have hν_eq : ν = ⟪ParametricSurface.unitNormal σ ξ, ν⟫_ℝ • ParametricSurface.unitNormal σ ξ :=
    ParametricSurface.eq_smul_unitNormal_of_mem_orthogonal hnc hν
  rw [hν_eq, real_inner_smul_left, h0, mul_zero]

/-- The $\alpha$-th convected tangent vector bundled as an element of `tangentPlane σ ξ`. -/
def tangentBasisVec (σ : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2) : tangentPlane σ ξ :=
  ⟨ParametricSurface.paramTangent σ ξ α, paramTangent_mem_tangentPlane σ ξ α⟩

/-- Defining formula for `tangentBasisVec`. -/
theorem tangentBasisVec_def (σ : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2) :
    tangentBasisVec σ ξ α =
      ⟨ParametricSurface.paramTangent σ ξ α, paramTangent_mem_tangentPlane σ ξ α⟩ := by rfl

/-- Ambient coercion of `tangentBasisVec`. -/
@[simp, grind =]
theorem coe_tangentBasisVec (σ : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2) :
    (tangentBasisVec σ ξ α : ℝ³) = ParametricSurface.paramTangent σ ξ α := by rfl

/-- Inner products of `tangentBasisVec` reproduce the first fundamental form. -/
theorem inner_tangentBasisVec_tangentBasisVec (σ : ℝ² → ℝ³) (ξ : ℝ²) (α β : Fin 2) :
    ⟪tangentBasisVec σ ξ α, tangentBasisVec σ ξ β⟫_ℝ =
      ParametricSurface.firstFundForm σ ξ α β := by rfl

/-- At a regular point (`ParametricSurface.normalCross σ ξ ≠ 0`), the convected tangent vectors
form a basis of `tangentPlane σ ξ` indexed by `Fin 2`. -/
def convectedBasis {σ : ℝ² → ℝ³} {ξ : ℝ²} (h : ParametricSurface.normalCross σ ξ ≠ 0) :
    Module.Basis (Fin 2) ℝ (tangentPlane σ ξ) :=
  ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).map
    (LinearEquiv.ofInjective (fderiv ℝ σ ξ : ℝ² →ₗ[ℝ] ℝ³)
      ((ParametricSurface.injective_fderiv_iff_normalCross_ne_zero σ ξ).mpr h))

/-- Evaluation of `convectedBasis` at index `α`. -/
@[simp, grind =]
theorem convectedBasis_apply {σ : ℝ² → ℝ³} {ξ : ℝ²} (h : ParametricSurface.normalCross σ ξ ≠ 0)
    (α : Fin 2) :
    convectedBasis h α = tangentBasisVec σ ξ α := by
  have hm := Module.Basis.map_apply ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    (LinearEquiv.ofInjective (fderiv ℝ σ ξ : ℝ² →ₗ[ℝ] ℝ³)
      ((ParametricSurface.injective_fderiv_iff_normalCross_ne_zero σ ξ).mpr h)) α
  exact Subtype.ext ((congrArg Subtype.val hm).trans (by simp [ParametricSurface.paramTangent_def]))

/-- Ambient value of `convectedBasis` at index `α`. -/
theorem coe_convectedBasis_apply {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (h : ParametricSurface.normalCross σ ξ ≠ 0) (α : Fin 2) :
    ((convectedBasis h α : tangentPlane σ ξ) : ℝ³) = ParametricSurface.paramTangent σ ξ α := by
  simp

/-- At a regular point, `tangentPlane σ ξ` has dimension `2`. -/
theorem finrank_tangentPlane_eq_two {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (h : ParametricSurface.normalCross σ ξ ≠ 0) :
    Module.finrank ℝ (tangentPlane σ ξ) = 2 := by
  rw [Module.finrank_eq_card_basis (convectedBasis h), Fintype.card_fin]

/-- The $\alpha$-th contravariant (dual) basis vector $\mathbf{E}^\alpha = I^{\alpha\beta}
\mathbf{E}_\beta$ in ambient $\mathbb{R}^3$. -/
def dualTangent (σ : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2) : ℝ³ :=
  ∑ β : Fin 2,
    ParametricSurface.invFirstFundForm σ ξ α β • ParametricSurface.paramTangent σ ξ β

/-- Defining formula for `dualTangent`. -/
theorem dualTangent_def (σ : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2) :
    dualTangent σ ξ α =
      ∑ β : Fin 2,
        ParametricSurface.invFirstFundForm σ ξ α β •
          ParametricSurface.paramTangent σ ξ β := by rfl

/-- At a singular point (`ParametricSurface.normalCross σ ξ = 0`), `dualTangent` vanishes. -/
@[simp]
theorem dualTangent_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (h : ParametricSurface.normalCross σ ξ = 0) (α : Fin 2) :
    dualTangent σ ξ α = 0 := by
  have hnot : ¬ IsUnit (ParametricSurface.firstFundForm σ ξ).det := by
    rw [ParametricSurface.isUnit_firstFundForm_det_iff]; exact not_not.mpr h
  simp [dualTangent_def, ParametricSurface.invFirstFundForm_def,
    Matrix.nonsing_inv_apply_not_isUnit _ hnot]

/-- Every contravariant basis vector `dualTangent σ ξ α` lies in `tangentPlane σ ξ`. -/
theorem dualTangent_mem_tangentPlane (σ : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2) :
    dualTangent σ ξ α ∈ tangentPlane σ ξ :=
  Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (paramTangent_mem_tangentPlane σ ξ β)

/-- The $\alpha$-th contravariant (dual) tangent vector bundled in `tangentPlane σ ξ`. -/
def dualTangentVec (σ : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2) : tangentPlane σ ξ :=
  ⟨dualTangent σ ξ α, dualTangent_mem_tangentPlane σ ξ α⟩

/-- Defining formula for `dualTangentVec`. -/
theorem dualTangentVec_def (σ : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2) :
    dualTangentVec σ ξ α = ⟨dualTangent σ ξ α, dualTangent_mem_tangentPlane σ ξ α⟩ := by rfl

/-- Ambient coercion of `dualTangentVec`. -/
@[simp, grind =]
theorem coe_dualTangentVec (σ : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2) :
    (dualTangentVec σ ξ α : ℝ³) = dualTangent σ ξ α := by rfl

/-- Expansion of `dualTangentVec` in `tangentBasisVec` via `invFirstFundForm`. -/
theorem dualTangentVec_eq_sum (σ : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2) :
    dualTangentVec σ ξ α =
      ∑ β : Fin 2, ParametricSurface.invFirstFundForm σ ξ α β • tangentBasisVec σ ξ β := by
  apply Subtype.ext
  simp [dualTangent_def, Fin.sum_univ_two]

/-- Biorthogonality $\langle \mathbf{E}^\alpha, \mathbf{E}_\beta \rangle = \delta^\alpha_\beta$ at a
regular point. -/
theorem inner_dualTangent_paramTangent {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (h : ParametricSurface.normalCross σ ξ ≠ 0) (α β : Fin 2) :
    ⟪dualTangent σ ξ α, ParametricSurface.paramTangent σ ξ β⟫_ℝ =
      if α = β then 1 else 0 := by
  have hmul := congrFun (congrFun (ParametricSurface.invFirstFundForm_mul_firstFundForm h) α) β
  calc
    ⟪dualTangent σ ξ α, ParametricSurface.paramTangent σ ξ β⟫_ℝ
      = ∑ γ : Fin 2,
          ParametricSurface.invFirstFundForm σ ξ α γ *
            ParametricSurface.firstFundForm σ ξ γ β := by
        rw [dualTangent_def, sum_inner]
        exact Finset.sum_congr rfl fun γ _ ↦ by rw [real_inner_smul_left]; rfl
    _ = (ParametricSurface.invFirstFundForm σ ξ * ParametricSurface.firstFundForm σ ξ) α β := rfl
    _ = if α = β then 1 else 0 := by simpa [Matrix.one_apply] using hmul

/-- Biorthogonality $\langle \mathbf{E}_\alpha, \mathbf{E}^\beta \rangle = \delta_\alpha^\beta$ at a
regular point. -/
theorem inner_paramTangent_dualTangent {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (h : ParametricSurface.normalCross σ ξ ≠ 0) (α β : Fin 2) :
    ⟪ParametricSurface.paramTangent σ ξ α, dualTangent σ ξ β⟫_ℝ =
      if α = β then 1 else 0 := by
  rw [real_inner_comm, inner_dualTangent_paramTangent h]
  by_cases hαβ : α = β <;> simp [hαβ, Ne.symm]

/-- Subtype biorthogonality $\langle \mathbf{E}^\alpha, \mathbf{E}_\beta \rangle =
\delta^\alpha_\beta$ on `tangentPlane σ ξ`. -/
theorem inner_dualTangentVec_tangentBasisVec {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (h : ParametricSurface.normalCross σ ξ ≠ 0) (α β : Fin 2) :
    ⟪dualTangentVec σ ξ α, tangentBasisVec σ ξ β⟫_ℝ = if α = β then 1 else 0 :=
  inner_dualTangent_paramTangent h α β

/-- Subtype biorthogonality $\langle \mathbf{E}_\alpha, \mathbf{E}^\beta \rangle =
\delta_\alpha^\beta$ on `tangentPlane σ ξ`. -/
theorem inner_tangentBasisVec_dualTangentVec {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (h : ParametricSurface.normalCross σ ξ ≠ 0) (α β : Fin 2) :
    ⟪tangentBasisVec σ ξ α, dualTangentVec σ ξ β⟫_ℝ = if α = β then 1 else 0 :=
  inner_paramTangent_dualTangent h α β

/-- Every contravariant basis vector is orthogonal to `unitNormal`. -/
@[simp]
theorem inner_dualTangent_unitNormal (σ : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2) :
    ⟪dualTangent σ ξ α, ParametricSurface.unitNormal σ ξ⟫_ℝ = 0 := by
  rw [dualTangent_def, sum_inner]
  exact Finset.sum_eq_zero fun β _ ↦ by
    rw [real_inner_smul_left, ParametricSurface.inner_paramTangent_unitNormal, mul_zero]

/-- `unitNormal` is orthogonal to every contravariant basis vector. -/
@[simp]
theorem inner_unitNormal_dualTangent (σ : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2) :
    ⟪ParametricSurface.unitNormal σ ξ, dualTangent σ ξ α⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_dualTangent_unitNormal]

/-- Expansion of any tangent vector $w \in T_{\boldsymbol{\sigma}(\xi)}$ in the convected basis with
dual-basis inner-product coefficients. -/
theorem eq_sum_inner_dualTangent_smul_paramTangent {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (h : ParametricSurface.normalCross σ ξ ≠ 0) {w : ℝ³} (hw : w ∈ tangentPlane σ ξ) :
    w = ∑ α : Fin 2, ⟪dualTangent σ ξ α, w⟫_ℝ • ParametricSurface.paramTangent σ ξ α := by
  rcases (mem_tangentPlane_iff σ ξ w).mp hw with ⟨c₀, c₁, rfl⟩
  rw [Fin.sum_univ_two]
  simp only [inner_add_right, real_inner_smul_right, inner_dualTangent_paramTangent h, Fin.isValue,
    ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero, add_zero, zero_add]

/-- Expansion of any tangent vector $w \in T_{\boldsymbol{\sigma}(\xi)}$ in the dual basis with
convected-basis inner-product coefficients. -/
theorem eq_sum_inner_paramTangent_smul_dualTangent {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (h : ParametricSurface.normalCross σ ξ ≠ 0) {w : ℝ³} (hw : w ∈ tangentPlane σ ξ) :
    w = ∑ α : Fin 2, ⟪ParametricSurface.paramTangent σ ξ α, w⟫_ℝ • dualTangent σ ξ α := by
  have hRHS_mem :
      (∑ α : Fin 2, ⟪ParametricSurface.paramTangent σ ξ α, w⟫_ℝ • dualTangent σ ξ α) ∈
        tangentPlane σ ξ :=
    Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (dualTangent_mem_tangentPlane σ ξ α)
  let diff := w - ∑ α : Fin 2, ⟪ParametricSurface.paramTangent σ ξ α, w⟫_ℝ • dualTangent σ ξ α
  have hdiff_mem : diff ∈ tangentPlane σ ξ := Submodule.sub_mem _ hw hRHS_mem
  have hdiff_dual : ∀ β : Fin 2, ⟪dualTangent σ ξ β, diff⟫_ℝ = 0 := by
    intro β
    have hexp :
        ⟪dualTangent σ ξ β,
            ∑ α : Fin 2, ⟪ParametricSurface.paramTangent σ ξ α, w⟫_ℝ • dualTangent σ ξ α⟫_ℝ =
          ⟪dualTangent σ ξ β, w⟫_ℝ := by
      calc
        ⟪dualTangent σ ξ β,
            ∑ α : Fin 2, ⟪ParametricSurface.paramTangent σ ξ α, w⟫_ℝ • dualTangent σ ξ α⟫_ℝ
          = ∑ α : Fin 2, ⟪ParametricSurface.paramTangent σ ξ α, w⟫_ℝ *
              ⟪dualTangent σ ξ α, dualTangent σ ξ β⟫_ℝ := by
            rw [inner_sum]
            exact Finset.sum_congr rfl fun α _ ↦ by
              rw [real_inner_smul_right, real_inner_comm (dualTangent σ ξ β)]
        _ = ⟪∑ α : Fin 2, ⟪dualTangent σ ξ α, dualTangent σ ξ β⟫_ℝ •
              ParametricSurface.paramTangent σ ξ α, w⟫_ℝ := by
            rw [sum_inner]
            exact Finset.sum_congr rfl fun α _ ↦ by rw [real_inner_smul_left, mul_comm]
        _ = ⟪dualTangent σ ξ β, w⟫_ℝ := by
            rw [← eq_sum_inner_dualTangent_smul_paramTangent h
              (dualTangent_mem_tangentPlane σ ξ β)]
    rw [inner_sub_right, hexp, sub_self]
  have hdiff_zero : diff = 0 := by
    rw [eq_sum_inner_dualTangent_smul_paramTangent h hdiff_mem]
    simp [hdiff_dual]
  exact sub_eq_zero.mp hdiff_zero

/-- Intrinsic expansion of `v : tangentPlane σ ξ` in `tangentBasisVec`. -/
theorem eq_sum_inner_dualTangentVec_smul_tangentBasisVec {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (h : ParametricSurface.normalCross σ ξ ≠ 0) (v : tangentPlane σ ξ) :
    v = ∑ α : Fin 2, ⟪dualTangentVec σ ξ α, v⟫_ℝ • tangentBasisVec σ ξ α := by
  apply Subtype.ext
  have hexp := eq_sum_inner_dualTangent_smul_paramTangent h v.2
  simpa [Fin.sum_univ_two] using hexp

/-- Intrinsic expansion of `v : tangentPlane σ ξ` in `dualTangentVec`. -/
theorem eq_sum_inner_tangentBasisVec_smul_dualTangentVec {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (h : ParametricSurface.normalCross σ ξ ≠ 0) (v : tangentPlane σ ξ) :
    v = ∑ α : Fin 2, ⟪tangentBasisVec σ ξ α, v⟫_ℝ • dualTangentVec σ ξ α := by
  apply Subtype.ext
  have hexp := eq_sum_inner_paramTangent_smul_dualTangent h v.2
  simpa [Fin.sum_univ_two] using hexp

/-- Coordinates of `v : tangentPlane σ ξ` in `convectedBasis h` are given by pairing with
`dualTangentVec`. -/
@[simp]
theorem convectedBasis_repr_apply {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (h : ParametricSurface.normalCross σ ξ ≠ 0) (v : tangentPlane σ ξ) (α : Fin 2) :
    (convectedBasis h).repr v α = ⟪dualTangentVec σ ξ α, v⟫_ℝ := by
  have hv : v = ∑ β : Fin 2, ⟪dualTangentVec σ ξ β, v⟫_ℝ • convectedBasis h β := by
    simpa only [convectedBasis_apply] using eq_sum_inner_dualTangentVec_smul_tangentBasisVec h v
  conv_lhs => rw [hv]
  rw [Fin.sum_univ_two, map_add, map_smul, map_smul, Module.Basis.repr_self,
    Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
  fin_cases α <;> simp

/-- Inverse-metric Gram identity $\langle \mathbf{E}^\alpha, \mathbf{E}^\beta \rangle =
I^{\alpha\beta}$ at a regular point. -/
theorem inner_dualTangent_dualTangent {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (h : ParametricSurface.normalCross σ ξ ≠ 0) (α β : Fin 2) :
    ⟪dualTangent σ ξ α, dualTangent σ ξ β⟫_ℝ =
      ParametricSurface.invFirstFundForm σ ξ α β := by
  rw [dualTangent_def, sum_inner]
  simp [real_inner_smul_left, inner_paramTangent_dualTangent h]

/-- Subtype Gram identity $\langle \mathbf{E}^\alpha, \mathbf{E}^\beta \rangle = I^{\alpha\beta}$ on
`tangentPlane σ ξ`. -/
theorem inner_dualTangentVec_dualTangentVec {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (h : ParametricSurface.normalCross σ ξ ≠ 0) (α β : Fin 2) :
    ⟪dualTangentVec σ ξ α, dualTangentVec σ ξ β⟫_ℝ =
      ParametricSurface.invFirstFundForm σ ξ α β :=
  inner_dualTangent_dualTangent h α β

/-- At a regular point, the contravariant vectors `dualTangentVec σ ξ` form the dual basis of
`tangentPlane σ ξ`. -/
def dualBasis {σ : ℝ² → ℝ³} {ξ : ℝ²} (h : ParametricSurface.normalCross σ ξ ≠ 0) :
    Module.Basis (Fin 2) ℝ (tangentPlane σ ξ) :=
  Module.Basis.mk (v := dualTangentVec σ ξ)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc α
      have hinner := congrArg (fun v : tangentPlane σ ξ ↦ ⟪tangentBasisVec σ ξ α, v⟫_ℝ) hc
      rw [inner_zero_right, inner_sum] at hinner
      have hsum :
          (∑ i : Fin 2, ⟪tangentBasisVec σ ξ α, c i • dualTangentVec σ ξ i⟫_ℝ) = c α := by
        rw [Fin.sum_univ_two, real_inner_smul_right, real_inner_smul_right,
          inner_tangentBasisVec_dualTangentVec h, inner_tangentBasisVec_dualTangentVec h]
        fin_cases α <;> simp
      exact hsum.symm.trans hinner)
    (fun v _ ↦ by
      rw [eq_sum_inner_tangentBasisVec_smul_dualTangentVec h v]
      exact Submodule.sum_mem _ fun α _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩))

/-- Evaluation of `dualBasis` at index `α`. -/
@[simp, grind =]
theorem dualBasis_apply {σ : ℝ² → ℝ³} {ξ : ℝ²} (h : ParametricSurface.normalCross σ ξ ≠ 0)
    (α : Fin 2) :
    dualBasis h α = dualTangentVec σ ξ α := by
  simp [dualBasis]

/-- Coordinates of `v : tangentPlane σ ξ` in `dualBasis h` are given by pairing with
`tangentBasisVec`. -/
@[simp]
theorem dualBasis_repr_apply {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (h : ParametricSurface.normalCross σ ξ ≠ 0) (v : tangentPlane σ ξ) (α : Fin 2) :
    (dualBasis h).repr v α = ⟪tangentBasisVec σ ξ α, v⟫_ℝ := by
  have hv : v = ∑ β : Fin 2, ⟪tangentBasisVec σ ξ β, v⟫_ℝ • dualBasis h β := by
    simpa only [dualBasis_apply] using eq_sum_inner_tangentBasisVec_smul_dualTangentVec h v
  conv_lhs => rw [hv]
  rw [Fin.sum_univ_two, map_add, map_smul, map_smul, Module.Basis.repr_self,
    Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
  fin_cases α <;> simp

end TangentAndDualBases

/-! ### Rank-one dyadic outer product on real inner product spaces -/

section DyadicOuterProduct

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The dyadic outer product $\mathbf{u} \otimes \mathbf{v} : E \to_{\mathbb{R}} F$ of vectors in
real inner product spaces, acting by contraction $(\mathbf{u} \otimes \mathbf{v})\cdot \mathbf{w} =
\langle \mathbf{v}, \mathbf{w}\rangle \mathbf{u}$. -/
def dyad (u : F) (v : E) : E →ₗ[ℝ] F :=
  (InnerProductSpace.rankOne ℝ u v).toLinearMap

/-- Defining formula for `dyad`. -/
theorem dyad_def (u : F) (v : E) :
    dyad u v = (InnerProductSpace.rankOne ℝ u v).toLinearMap := by rfl

/-- Evaluation of `dyad u v` on a vector `w` by inner-product contraction. -/
@[simp, grind =]
theorem dyad_apply (u : F) (v w : E) :
    dyad u v w = ⟪v, w⟫_ℝ • u := by rfl

@[simp]
theorem dyad_zero_left (v : E) : dyad (0 : F) v = 0 := by ext; simp

@[simp]
theorem dyad_zero_right (u : F) : dyad u (0 : E) = 0 := by ext; simp

theorem add_dyad (u₁ u₂ : F) (v : E) :
    dyad (u₁ + u₂) v = dyad u₁ v + dyad u₂ v := by ext w; simp [smul_add]

theorem dyad_add (u : F) (v₁ v₂ : E) :
    dyad u (v₁ + v₂) = dyad u v₁ + dyad u v₂ := by ext w; simp [inner_add_left, add_smul]

theorem smul_dyad (c : ℝ) (u : F) (v : E) :
    dyad (c • u) v = c • dyad u v := by ext w; simp [smul_smul, mul_comm]

theorem dyad_smul (c : ℝ) (u : F) (v : E) :
    dyad u (c • v) = c • dyad u v := by ext w; simp [real_inner_smul_left, smul_smul]

theorem neg_dyad (u : F) (v : E) : dyad (-u) v = -dyad u v := by ext w; simp

theorem dyad_neg (u : F) (v : E) : dyad u (-v) = -dyad u v := by ext w; simp

theorem sub_dyad (u₁ u₂ : F) (v : E) :
    dyad (u₁ - u₂) v = dyad u₁ v - dyad u₂ v := by ext w; simp [smul_sub]

theorem dyad_sub (u : F) (v₁ v₂ : E) :
    dyad u (v₁ - v₂) = dyad u v₁ - dyad u v₂ := by ext w; simp [inner_sub_left, sub_smul]

/-- Left composition of a linear map with a dyad: $L \circ (\mathbf{u} \otimes \mathbf{v}) =
(L\mathbf{u}) \otimes \mathbf{v}$. -/
theorem comp_dyad (L : F →ₗ[ℝ] G) (u : F) (v : E) :
    L.comp (dyad u v) = dyad (L u) v := by ext w; simp

/-- Right composition of a dyad with a finite-dimensional linear map: $(\mathbf{u} \otimes
\mathbf{v}) \circ L = \mathbf{u} \otimes (L^T \mathbf{v})$. -/
theorem dyad_comp [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (u : G) (v : F) (L : E →ₗ[ℝ] F) :
    (dyad u v).comp L = dyad u (L.adjoint v) := by ext w; simp [LinearMap.adjoint_inner_left]

/-- Contraction of two dyads: $(\mathbf{u} \otimes \mathbf{v}) \circ (\mathbf{w} \otimes \mathbf{z})
= \langle \mathbf{v}, \mathbf{w}\rangle (\mathbf{u} \otimes \mathbf{z})$. -/
theorem dyad_comp_dyad (u : G) (v w : F) (z : E) :
    (dyad u v).comp (dyad w z) = ⟪v, w⟫_ℝ • dyad u z := by
  ext x; simp [smul_smul, mul_comm]

/-- Adjoint of a dyad flips its factors: $(\mathbf{u} \otimes \mathbf{v})^T =
\mathbf{v} \otimes \mathbf{u}$. -/
@[simp]
theorem adjoint_dyad [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (u : F) (v : E) :
    (dyad u v).adjoint = dyad v u := by
  ext y
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [LinearMap.adjoint_inner_left, dyad_apply, dyad_apply, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm u y, mul_comm]

/-- Bilinear pairing against `dyad u v`. -/
theorem inner_dyad_apply (y u : F) (v x : E) :
    ⟪y, dyad u v x⟫_ℝ = ⟪y, u⟫_ℝ * ⟪v, x⟫_ℝ := by
  rw [dyad_apply, real_inner_smul_right, mul_comm]

end DyadicOuterProduct

/-! ### Shell deformation gradient and ambient dyadic representation -/

section DeformationGradient

/-- The intrinsic shell deformation gradient $\mathbf{f} = \mathbf{e}_\alpha \otimes
\mathbf{E}^\alpha : T_{\mathbf{X}} \to_{\mathbb{R}} T_{\mathbf{x}}$. -/
def defGrad (X x : ℝ² → ℝ³) (ξ : ℝ²) : tangentPlane X ξ →ₗ[ℝ] tangentPlane x ξ :=
  ∑ α : Fin 2, dyad (tangentBasisVec x ξ α) (dualTangentVec X ξ α)

/-- Defining formula for `defGrad`. -/
theorem defGrad_def (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    defGrad X x ξ = ∑ α : Fin 2, dyad (tangentBasisVec x ξ α) (dualTangentVec X ξ α) := by rfl

/-- Evaluation of `defGrad` on a reference tangent vector. -/
theorem defGrad_apply (X x : ℝ² → ℝ³) (ξ : ℝ²) (v : tangentPlane X ξ) :
    defGrad X x ξ v = ∑ α : Fin 2, ⟪dualTangentVec X ξ α, v⟫_ℝ • tangentBasisVec x ξ α := by
  simp [defGrad_def]

/-- The ambient representation $\mathbf{e}_\alpha \otimes \mathbf{E}^\alpha : \mathbb{R}^3
\to_{\mathbb{R}} \mathbb{R}^3$ of the shell deformation gradient. -/
def ambientDefGrad (X x : ℝ² → ℝ³) (ξ : ℝ²) : ℝ³ →ₗ[ℝ] ℝ³ :=
  ∑ α : Fin 2, dyad (ParametricSurface.paramTangent x ξ α) (dualTangent X ξ α)

/-- Defining formula for `ambientDefGrad`. -/
theorem ambientDefGrad_def (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    ambientDefGrad X x ξ =
      ∑ α : Fin 2, dyad (ParametricSurface.paramTangent x ξ α) (dualTangent X ξ α) := by rfl

/-- Evaluation of `ambientDefGrad` on an ambient vector in `ℝ³`. -/
theorem ambientDefGrad_apply (X x : ℝ² → ℝ³) (ξ : ℝ²) (w : ℝ³) :
    ambientDefGrad X x ξ w =
      ∑ α : Fin 2, ⟪dualTangent X ξ α, w⟫_ℝ • ParametricSurface.paramTangent x ξ α := by
  simp [ambientDefGrad_def]

/-- Ambient compatibility between `defGrad` and `ambientDefGrad`. -/
@[simp]
theorem coe_defGrad_apply (X x : ℝ² → ℝ³) (ξ : ℝ²) (v : tangentPlane X ξ) :
    (defGrad X x ξ v : ℝ³) = ambientDefGrad X x ξ v.1 := by
  simp [defGrad_apply, ambientDefGrad_apply]

/-- Every output of `ambientDefGrad X x ξ` lies in `tangentPlane x ξ`. -/
theorem ambientDefGrad_mem_tangentPlane (X x : ℝ² → ℝ³) (ξ : ℝ²) (w : ℝ³) :
    ambientDefGrad X x ξ w ∈ tangentPlane x ξ := by
  rw [ambientDefGrad_apply]
  exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (paramTangent_mem_tangentPlane x ξ α)

/-- At a regular reference point, $\mathbf{f}\cdot\mathbf{E}_\alpha = \mathbf{e}_\alpha$ on the
intrinsic tangent spaces. -/
@[simp]
theorem defGrad_tangentBasisVec {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (α : Fin 2) :
    defGrad X x ξ (tangentBasisVec X ξ α) = tangentBasisVec x ξ α := by
  simp [defGrad_apply, inner_dualTangentVec_tangentBasisVec hX]

/-- At a regular reference point, the ambient deformation gradient maps $\mathbf{E}_\alpha$ to
$\mathbf{e}_\alpha$. -/
@[simp]
theorem ambientDefGrad_paramTangent {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (α : Fin 2) :
    ambientDefGrad X x ξ (ParametricSurface.paramTangent X ξ α) =
      ParametricSurface.paramTangent x ξ α := by
  simpa using congrArg Subtype.val (defGrad_tangentBasisVec (x := x) hX α)

/-- `ambientDefGrad` annihilates the reference unit normal $\mathbf{N}$. -/
@[simp]
theorem ambientDefGrad_unitNormal (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    ambientDefGrad X x ξ (ParametricSurface.unitNormal X ξ) = 0 := by
  simp [ambientDefGrad_apply]

/-- `ambientDefGrad` vanishes on `(tangentPlane X ξ)ᗮ`. -/
theorem ambientDefGrad_apply_of_mem_orthogonal (X x : ℝ² → ℝ³) (ξ : ℝ²) {ν : ℝ³}
    (hν : ν ∈ (tangentPlane X ξ)ᗮ) :
    ambientDefGrad X x ξ ν = 0 := by
  rw [ambientDefGrad_apply]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [(Submodule.mem_orthogonal _ _).mp hν _ (dualTangent_mem_tangentPlane X ξ α), zero_smul]

/-- **Chain-rule bridge.** At a regular reference point, `defGrad X x ξ` transports the reference
Fréchet differential `fderiv ℝ X ξ w` to `fderiv ℝ x ξ w`. -/
theorem coe_defGrad_fderiv {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (w : ℝ²) :
    (defGrad X x ξ ⟨fderiv ℝ X ξ w, ⟨w, rfl⟩⟩ : ℝ³) = fderiv ℝ x ξ w := by
  have hw : (⟨fderiv ℝ X ξ w, ⟨w, rfl⟩⟩ : tangentPlane X ξ) =
      ∑ α : Fin 2, w α • tangentBasisVec X ξ α := by
    apply Subtype.ext
    simpa [Fin.sum_univ_two] using ParametricSurface.fderiv_eq_sum_paramTangent X ξ w
  rw [hw, map_sum, Fin.sum_univ_two, Submodule.coe_add, ParametricSurface.fderiv_apply_fin_two]
  simp [map_smul, defGrad_tangentBasisVec hX]

/-- Ambient Fréchet differential transport `ambientDefGrad X x ξ (fderiv ℝ X ξ w) =
fderiv ℝ x ξ w`. -/
theorem ambientDefGrad_fderiv {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (w : ℝ²) :
    ambientDefGrad X x ξ (fderiv ℝ X ξ w) = fderiv ℝ x ξ w := by
  simpa using coe_defGrad_fderiv (x := x) hX w

/-- On a regular surface, `defGrad σ σ ξ` is the identity map on `tangentPlane σ ξ`. -/
@[simp]
theorem defGrad_self {σ : ℝ² → ℝ³} {ξ : ℝ²} (hσ : ParametricSurface.normalCross σ ξ ≠ 0) :
    defGrad σ σ ξ = LinearMap.id :=
  (convectedBasis hσ).ext fun α ↦ by simp [hσ]

/-- Transitivity of `defGrad` across a regular intermediate configuration. -/
theorem defGrad_comp_defGrad {X x y : ℝ² → ℝ³} {ξ : ℝ²}
    (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    (defGrad x y ξ).comp (defGrad X x ξ) = defGrad X y ξ := by
  ext1 v
  rw [LinearMap.comp_apply, defGrad_apply X x ξ v, map_sum]
  simp only [map_smul, defGrad_tangentBasisVec hx]
  rw [← defGrad_apply]

/-- When both reference and deformed surfaces are regular at `ξ`, `defGrad X x ξ` is bijective. -/
theorem bijective_defGrad {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    Function.Bijective (defGrad X x ξ) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨defGrad x X ξ, fun v ↦ ?_, fun w ↦ ?_⟩
  · simpa [defGrad_self hX] using LinearMap.congr_fun (defGrad_comp_defGrad (y := X) hx) v
  · simpa [defGrad_self hx] using LinearMap.congr_fun (defGrad_comp_defGrad (y := x) hX) w

/-- When both reference and deformed surfaces are regular at `ξ`, `defGrad X x ξ` is injective. -/
theorem injective_defGrad {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    Function.Injective (defGrad X x ξ) :=
  (bijective_defGrad hX hx).injective

/-- Dyadic expansion of `(defGrad X x ξ).adjoint` ($\mathbf{f}^T = \mathbf{E}^\alpha \otimes
\mathbf{e}_\alpha$). -/
theorem adjoint_defGrad (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    (defGrad X x ξ).adjoint =
      ∑ α : Fin 2, dyad (dualTangentVec X ξ α) (tangentBasisVec x ξ α) := by
  simp [defGrad_def]

/-- Dyadic expansion of `(ambientDefGrad X x ξ).adjoint`. -/
theorem adjoint_ambientDefGrad (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    (ambientDefGrad X x ξ).adjoint =
      ∑ α : Fin 2, dyad (dualTangent X ξ α) (ParametricSurface.paramTangent x ξ α) := by
  simp [ambientDefGrad_def]

/-- Ambient compatibility of `(defGrad X x ξ).adjoint`. -/
@[simp]
theorem coe_adjoint_defGrad_apply (X x : ℝ² → ℝ³) (ξ : ℝ²) (w : tangentPlane x ξ) :
    ((defGrad X x ξ).adjoint w : ℝ³) = (ambientDefGrad X x ξ).adjoint w.1 := by
  simp [adjoint_defGrad, adjoint_ambientDefGrad]

/-- Adjoint pairing $\langle \mathbf{E}_\alpha, \mathbf{f}^T \mathbf{w}\rangle =
\langle \mathbf{e}_\alpha, \mathbf{w}\rangle$ at a regular reference point. -/
theorem inner_tangentBasisVec_adjoint_defGrad {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (α : Fin 2) (w : tangentPlane x ξ) :
    ⟪tangentBasisVec X ξ α, (defGrad X x ξ).adjoint w⟫_ℝ = ⟪tangentBasisVec x ξ α, w⟫_ℝ := by
  rw [LinearMap.adjoint_inner_right, defGrad_tangentBasisVec hX]

/-- Ambient adjoint pairing $\langle \mathbf{E}_\alpha, \mathbf{f}_{\mathrm{amb}}^T
\mathbf{w}\rangle = \langle \mathbf{e}_\alpha, \mathbf{w}\rangle$ at a regular reference point. -/
theorem inner_paramTangent_adjoint_ambientDefGrad {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (α : Fin 2) (w : ℝ³) :
    ⟪ParametricSurface.paramTangent X ξ α, (ambientDefGrad X x ξ).adjoint w⟫_ℝ =
      ⟪ParametricSurface.paramTangent x ξ α, w⟫_ℝ := by
  rw [LinearMap.adjoint_inner_right, ambientDefGrad_paramTangent hX]

/-- Contravariant basis pullback $\mathbf{f}^T \mathbf{e}^\alpha = \mathbf{E}^\alpha$ at a regular
deformed point. -/
@[simp]
theorem adjoint_defGrad_dualTangentVec {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hx : ParametricSurface.normalCross x ξ ≠ 0) (α : Fin 2) :
    (defGrad X x ξ).adjoint (dualTangentVec x ξ α) = dualTangentVec X ξ α := by
  rw [adjoint_defGrad, Fin.sum_univ_two, LinearMap.add_apply, dyad_apply, dyad_apply]
  simp only [Submodule.coe_inner, coe_tangentBasisVec, coe_dualTangentVec,
    inner_paramTangent_dualTangent hx]
  fin_cases α <;> simp

end DeformationGradient

/-! ### Right polar decomposition $\mathbf{f} = \mathbf{r}\cdot\mathbf{U}$ -/

section RightPolarDecomposition

/-- The right stretch tensor $\mathbf{U}(\mathbf{X}) = \sqrt{\mathbf{f}^T\mathbf{f}} :
T_{\mathbf{X}} \to_{\mathbb{R}} T_{\mathbf{X}}$ of the shell deformation gradient. -/
def rightStretch (X x : ℝ² → ℝ³) (ξ : ℝ²) : tangentPlane X ξ →ₗ[ℝ] tangentPlane X ξ :=
  (defGrad X x ξ).operatorAbs

/-- Defining formula for `rightStretch`. -/
theorem rightStretch_def (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    rightStretch X x ξ = (defGrad X x ξ).operatorAbs := by rfl

/-- The canonical polar rotation factor $\mathbf{r}(\mathbf{X}) : T_{\mathbf{X}} \to_{\mathbb{R}}
T_{\mathbf{x}}$ of the shell deformation gradient. -/
def polarRotation (X x : ℝ² → ℝ³) (ξ : ℝ²) : tangentPlane X ξ →ₗ[ℝ] tangentPlane x ξ :=
  (defGrad X x ξ).polarFactor

/-- Defining formula for `polarRotation`. -/
theorem polarRotation_def (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    polarRotation X x ξ = (defGrad X x ξ).polarFactor := by rfl

/-- **Right polar decomposition:** $\mathbf{f} = \mathbf{r}\cdot\mathbf{U}$. -/
@[simp]
theorem polarRotation_comp_rightStretch (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    (polarRotation X x ξ).comp (rightStretch X x ξ) = defGrad X x ξ :=
  (defGrad X x ξ).polarFactor_comp_operatorAbs

/-- Pointwise form of the right polar decomposition $\mathbf{r}(\mathbf{U}\mathbf{v}) =
\mathbf{f}\mathbf{v}$. -/
@[simp]
theorem polarRotation_rightStretch_apply (X x : ℝ² → ℝ³) (ξ : ℝ²) (v : tangentPlane X ξ) :
    polarRotation X x ξ (rightStretch X x ξ v) = defGrad X x ξ v :=
  (defGrad X x ξ).polarFactor_operatorAbs_apply v

/-- `rightStretch` is a positive operator on `tangentPlane X ξ`. -/
theorem isPositive_rightStretch (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    (rightStretch X x ξ).IsPositive :=
  (defGrad X x ξ).isPositive_operatorAbs

/-- `rightStretch` is symmetric on `tangentPlane X ξ`. -/
theorem isSymmetric_rightStretch (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    (rightStretch X x ξ).IsSymmetric :=
  (defGrad X x ξ).isSymmetric_operatorAbs

/-- Self-adjointness $\mathbf{U}^T = \mathbf{U}$ of `rightStretch`. -/
@[simp]
theorem adjoint_rightStretch (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    (rightStretch X x ξ).adjoint = rightStretch X x ξ :=
  (isSymmetric_rightStretch X x ξ).adjoint_eq

/-- Right Cauchy–Green identity $\mathbf{U}^2 = \mathbf{f}^T\mathbf{f}$. -/
theorem rightStretch_sq (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    (rightStretch X x ξ).comp (rightStretch X x ξ) =
      (defGrad X x ξ).adjoint.comp (defGrad X x ξ) :=
  (defGrad X x ξ).operatorAbs_sq

/-- Polar adjoint contraction $\mathbf{r}^T \mathbf{f} = \mathbf{U}$. -/
@[simp]
theorem adjoint_polarRotation_comp_defGrad (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    (polarRotation X x ξ).adjoint.comp (defGrad X x ξ) = rightStretch X x ξ :=
  (defGrad X x ξ).adjoint_polarFactor_comp

/-- Pointwise form of $\mathbf{r}^T(\mathbf{f}\mathbf{v}) = \mathbf{U}\mathbf{v}$. -/
@[simp]
theorem adjoint_polarRotation_defGrad_apply (X x : ℝ² → ℝ³) (ξ : ℝ²) (v : tangentPlane X ξ) :
    (polarRotation X x ξ).adjoint (defGrad X x ξ v) = rightStretch X x ξ v :=
  (defGrad X x ξ).adjoint_polarFactor_apply_apply v

/-- Adjoint polar decomposition $\mathbf{U}\mathbf{r}^T = \mathbf{f}^T$. -/
@[simp]
theorem rightStretch_comp_adjoint_polarRotation (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    (rightStretch X x ξ).comp (polarRotation X x ξ).adjoint = (defGrad X x ξ).adjoint :=
  (defGrad X x ξ).operatorAbs_comp_adjoint_polarFactor

/-- Pointwise form of $\mathbf{U}(\mathbf{r}^T \mathbf{w}) = \mathbf{f}^T \mathbf{w}$. -/
@[simp]
theorem rightStretch_adjoint_polarRotation_apply (X x : ℝ² → ℝ³) (ξ : ℝ²)
    (w : tangentPlane x ξ) :
    rightStretch X x ξ ((polarRotation X x ξ).adjoint w) = (defGrad X x ξ).adjoint w :=
  (defGrad X x ξ).operatorAbs_apply_adjoint_polarFactor_apply w

/-- When both reference and deformed surfaces are regular at `ξ`, `polarRotation X x ξ` upgrades to
a linear isometric equivalence $T_{\mathbf{X}} \simeq_{\ell i} T_{\mathbf{x}}$. -/
def polarRotationIsometry {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    tangentPlane X ξ ≃ₗᵢ[ℝ] tangentPlane x ξ :=
  ((defGrad X x ξ).polarIsometry (injective_defGrad hX hx)).toLinearIsometryEquiv
    ((finrank_tangentPlane_eq_two hX).trans (finrank_tangentPlane_eq_two hx).symm)

@[simp]
theorem coe_polarRotationIsometry {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    ⇑(polarRotationIsometry hX hx) = polarRotation X x ξ := by
  simp [polarRotationIsometry, polarRotation_def]

@[simp]
theorem toLinearMap_polarRotationIsometry {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    (polarRotationIsometry hX hx).toLinearMap = polarRotation X x ξ := by
  ext1 v
  exact congrFun (coe_polarRotationIsometry hX hx) v

theorem toLinearMap_symm_polarRotationIsometry {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    (polarRotationIsometry hX hx).symm.toLinearMap = (polarRotation X x ξ).adjoint := by
  rw [← (polarRotationIsometry hX hx).adjoint_toLinearMap_eq_symm,
    toLinearMap_polarRotationIsometry]

/-- Bijectivity of `polarRotation X x ξ` when both surfaces are regular at `ξ`. -/
theorem bijective_polarRotation_of_regular {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    Function.Bijective (polarRotation X x ξ) := by
  rw [← coe_polarRotationIsometry hX hx]
  exact (polarRotationIsometry hX hx).bijective

/-- Bijectivity of `rightStretch X x ξ` when both surfaces are regular at `ξ`. -/
theorem bijective_rightStretch_of_regular {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    Function.Bijective (rightStretch X x ξ) := by
  rw [rightStretch_def, ← (defGrad X x ξ).coe_operatorAbsEquiv (injective_defGrad hX hx)]
  exact ((defGrad X x ξ).operatorAbsEquiv (injective_defGrad hX hx)).bijective

/-- Final-space orthogonality $\mathbf{r}\mathbf{r}^T = \mathrm{id}_{T_{\mathbf{x}}}$ when both
surfaces are regular at `ξ`. -/
theorem comp_polarRotation_adjoint_of_regular {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    (polarRotation X x ξ).comp (polarRotation X x ξ).adjoint = LinearMap.id := by
  rw [← toLinearMap_symm_polarRotationIsometry hX hx, ← toLinearMap_polarRotationIsometry hX hx]
  ext1 w
  exact (polarRotationIsometry hX hx).apply_symm_apply w

/-- Initial-space orthogonality $\mathbf{r}^T\mathbf{r} = \mathrm{id}_{T_{\mathbf{X}}}$ when both
surfaces are regular at `ξ`. -/
theorem adjoint_comp_polarRotation_of_regular {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    (polarRotation X x ξ).adjoint.comp (polarRotation X x ξ) = LinearMap.id := by
  rw [← toLinearMap_symm_polarRotationIsometry hX hx, ← toLinearMap_polarRotationIsometry hX hx]
  ext1 v
  exact (polarRotationIsometry hX hx).symm_apply_apply v

/-- **Uniqueness of the right stretch tensor.** Any positive operator $C : T_{\mathbf{X}} \to
T_{\mathbf{X}}$ satisfying $W \circ C = \mathbf{f}$ for an isometric embedding $W$ equals
`rightStretch X x ξ`. -/
theorem eq_rightStretch_of_comp_eq {X x : ℝ² → ℝ³} {ξ : ℝ²}
    {C : tangentPlane X ξ →ₗ[ℝ] tangentPlane X ξ} (hC : C.IsPositive)
    (W : tangentPlane X ξ →ₗᵢ[ℝ] tangentPlane x ξ) (hWC : W.toLinearMap.comp C = defGrad X x ξ) :
    C = rightStretch X x ξ :=
  hC.eq_operatorAbs_of_comp_eq W hWC

/-- **Uniqueness of the polar rotation factor.** At regular points, any isometric embedding
$W : T_{\mathbf{X}} \to_{\ell i} T_{\mathbf{x}}$ satisfying $W \circ C = \mathbf{f}$ with $C$
positive agrees with `polarRotation X x ξ`. -/
theorem eq_polarRotation_of_comp_eq {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0)
    {C : tangentPlane X ξ →ₗ[ℝ] tangentPlane X ξ} (hC : C.IsPositive)
    (W : tangentPlane X ξ →ₗᵢ[ℝ] tangentPlane x ξ) (hWC : W.toLinearMap.comp C = defGrad X x ξ) :
    W.toLinearMap = polarRotation X x ξ := by
  have h := congrArg LinearIsometry.toLinearMap
    ((defGrad X x ξ).eq_polarIsometry_of_comp_eq (injective_defGrad hX hx) hC W hWC)
  rwa [LinearMap.polarIsometry_toLinearMap, ← polarRotation_def] at h

/-- **Combined uniqueness of the right polar decomposition.** At regular points, $(\mathbf{r},
\mathbf{U})$ is the unique pair of an isometry $W : T_{\mathbf{X}} \to_{\ell i} T_{\mathbf{x}}$ and
a positive operator $C : T_{\mathbf{X}} \to T_{\mathbf{X}}$ with $W \circ C = \mathbf{f}$. -/
theorem right_polar_unique {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0)
    {C : tangentPlane X ξ →ₗ[ℝ] tangentPlane X ξ} (hC : C.IsPositive)
    (W : tangentPlane X ξ →ₗᵢ[ℝ] tangentPlane x ξ) (hWC : W.toLinearMap.comp C = defGrad X x ξ) :
    W.toLinearMap = polarRotation X x ξ ∧ C = rightStretch X x ξ :=
  ⟨eq_polarRotation_of_comp_eq hX hx hC W hWC, eq_rightStretch_of_comp_eq hC W hWC⟩

end RightPolarDecomposition

/-! ### Shell curvature tensors $\mathbf{B} = \mathbf{N}_{,\beta}\otimes\mathbf{E}^\beta$ and
$\mathbf{b} = \mathbf{n}_{,\beta}\otimes\mathbf{e}^\beta$ -/

section CurvatureTensors

/-- Coordinate partial derivative $\mathbf{N}_{,\beta}(\xi) = \partial_{\xi^\beta}
\mathbf{N}(\xi)$ of the surface unit normal in ambient $\mathbb{R}^3$. -/
def unitNormalDeriv (σ : ℝ² → ℝ³) (ξ : ℝ²) (β : Fin 2) : ℝ³ :=
  fderiv ℝ (ParametricSurface.unitNormal σ) ξ (EuclideanSpace.single β 1)

/-- Defining formula for `unitNormalDeriv`. -/
theorem unitNormalDeriv_def (σ : ℝ² → ℝ³) (ξ : ℝ²) (β : Fin 2) :
    unitNormalDeriv σ ξ β =
      fderiv ℝ (ParametricSurface.unitNormal σ) ξ (EuclideanSpace.single β 1) := by rfl

private theorem differentiableAt_paramTangent {σ : ℝ² → ℝ³} {ξ : ℝ²} (hσ : ContDiffAt ℝ 2 σ ξ)
    (α : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ ParametricSurface.paramTangent σ q α) ξ := by
  have hd : HasFDerivAt (fun q ↦ ParametricSurface.paramTangent σ q α)
      ((fderiv ℝ (fderiv ℝ σ) ξ).flip (EuclideanSpace.single α 1)) ξ := by
    simpa only [ParametricSurface.paramTangent_def] using
      hσ.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single α 1)
  exact hd.differentiableAt

private theorem differentiableAt_normalCross {σ : ℝ² → ℝ³} {ξ : ℝ²} (hσ : ContDiffAt ℝ 2 σ ξ) :
    DifferentiableAt ℝ (ParametricSurface.normalCross σ) ξ := by
  have h0 := differentiableAt_paramTangent hσ 0
  have h1 := differentiableAt_paramTangent hσ 1
  let P : Fin 3 → ℝ³ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ)
  have h0c : ∀ k : Fin 3, DifferentiableAt ℝ (fun q ↦ ParametricSurface.paramTangent σ q 0 k) ξ :=
    fun k ↦ (P k).differentiableAt.comp ξ h0
  have h1c : ∀ k : Fin 3, DifferentiableAt ℝ (fun q ↦ ParametricSurface.paramTangent σ q 1 k) ξ :=
    fun k ↦ (P k).differentiableAt.comp ξ h1
  have hfun : ParametricSurface.normalCross σ = fun q ↦
      (ParametricSurface.paramTangent σ q 0 1 * ParametricSurface.paramTangent σ q 1 2 -
          ParametricSurface.paramTangent σ q 0 2 * ParametricSurface.paramTangent σ q 1 1) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (ParametricSurface.paramTangent σ q 0 2 * ParametricSurface.paramTangent σ q 1 0 -
          ParametricSurface.paramTangent σ q 0 0 * ParametricSurface.paramTangent σ q 1 2) •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (ParametricSurface.paramTangent σ q 0 0 * ParametricSurface.paramTangent σ q 1 1 -
          ParametricSurface.paramTangent σ q 0 1 * ParametricSurface.paramTangent σ q 1 0) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext q
    ext k
    fin_cases k <;> simp [ParametricSurface.normalCross_def, cross_apply]
  rw [hfun]
  exact ((((h0c 1).mul (h1c 2)).sub ((h0c 2).mul (h1c 1))).smul_const _).add
    ((((h0c 2).mul (h1c 0)).sub ((h0c 0).mul (h1c 2))).smul_const _) |>.add
    ((((h0c 0).mul (h1c 1)).sub ((h0c 1).mul (h1c 0))).smul_const _)

/-- At a $C^2$ regular point, `ParametricSurface.unitNormal σ` is Fréchet differentiable at `ξ`. -/
theorem differentiableAt_unitNormal {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ ξ) (hnc : ParametricSurface.normalCross σ ξ ≠ 0) :
    DifferentiableAt ℝ (ParametricSurface.unitNormal σ) ξ := by
  have hnc_diff := differentiableAt_normalCross hσ
  have hsq : DifferentiableAt ℝ (fun q ↦ ⟪ParametricSurface.normalCross σ q,
      ParametricSurface.normalCross σ q⟫_ℝ) ξ :=
    hnc_diff.inner ℝ hnc_diff
  have hsq_ne : ⟪ParametricSurface.normalCross σ ξ, ParametricSurface.normalCross σ ξ⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hnc)
  have hnorm : DifferentiableAt ℝ (fun q ↦ ‖ParametricSurface.normalCross σ q‖) ξ := by
    have hfun : (fun q ↦ ‖ParametricSurface.normalCross σ q‖) =
        fun q ↦ √(⟪ParametricSurface.normalCross σ q, ParametricSurface.normalCross σ q⟫_ℝ) := by
      funext q
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hfun]
    exact ((Real.hasDerivAt_sqrt hsq_ne).comp_hasFDerivAt ξ hsq.hasFDerivAt).differentiableAt
  have hinv : DifferentiableAt ℝ (fun q ↦ ‖ParametricSurface.normalCross σ q‖⁻¹) ξ :=
    hnorm.inv (norm_ne_zero_iff.mpr hnc)
  exact hinv.smul hnc_diff

/-- At a $C^2$ regular point, $\mathbf{N}_{,\beta}$ is orthogonal to $\mathbf{N}$. -/
theorem inner_unitNormal_unitNormalDeriv_eq_zero {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ ξ) (hnc : ParametricSurface.normalCross σ ξ ≠ 0) (β : Fin 2) :
    ⟪ParametricSurface.unitNormal σ ξ, unitNormalDeriv σ ξ β⟫_ℝ = 0 := by
  let eβ : ℝ² := EuclideanSpace.single β 1
  let γ : ℝ → ℝ² := fun t ↦ ξ + t • eβ
  have hγ0 : γ 0 = ξ := by simp [γ]
  have hγ : HasDerivAt γ eβ 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const eβ).const_add ξ
  have hN := (differentiableAt_unitNormal hσ hnc).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  exact ParametricSurface.inner_unitNormal_deriv_eq_zero hγ0 hγ hσ hnc hN

/-- At a $C^2$ regular point, $\mathbf{N}_{,\beta}$ lies in `tangentPlane σ ξ`. -/
theorem unitNormalDeriv_mem_tangentPlane {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ ξ) (hnc : ParametricSurface.normalCross σ ξ ≠ 0) (β : Fin 2) :
    unitNormalDeriv σ ξ β ∈ tangentPlane σ ξ :=
  (mem_tangentPlane_iff_inner_unitNormal_eq_zero hnc _).mpr
    (inner_unitNormal_unitNormalDeriv_eq_zero hσ hnc β)

/-- **Weingarten pairing identity.** At a $C^2$ regular point,
$\langle \mathbf{E}_\alpha, \mathbf{N}_{,\beta}\rangle = -II_{\beta\alpha}$. -/
theorem inner_paramTangent_unitNormalDeriv {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ ξ) (hnc : ParametricSurface.normalCross σ ξ ≠ 0) (α β : Fin 2) :
    ⟪ParametricSurface.paramTangent σ ξ α, unitNormalDeriv σ ξ β⟫_ℝ =
      -ParametricSurface.secondFundFormMat σ ξ β α := by
  have hT := (differentiableAt_paramTangent hσ α).hasFDerivAt
  have hN := (differentiableAt_unitNormal hσ hnc).hasFDerivAt
  have hprod := (hT.inner ℝ hN).fderiv
  have hzero : (fun q ↦ ⟪ParametricSurface.paramTangent σ q α,
      ParametricSurface.unitNormal σ q⟫_ℝ) = fun _ ↦ (0 : ℝ) := by
    funext q; exact ParametricSurface.inner_paramTangent_unitNormal σ q α
  have heval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single β 1)) hprod
  rw [hzero, (hasFDerivAt_const (0 : ℝ) ξ).fderiv, zero_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply] at heval
  change 0 = ⟪ParametricSurface.paramTangent σ ξ α, unitNormalDeriv σ ξ β⟫_ℝ +
      ⟪ParametricSurface.paramSecondDeriv σ ξ β α, ParametricSurface.unitNormal σ ξ⟫_ℝ at heval
  rw [← ParametricSurface.secondFundFormMat_apply] at heval
  linarith

/-- The ambient shell curvature tensor $\mathbf{B}_{\mathrm{amb}} = \mathbf{N}_{,\beta}\otimes
\mathbf{E}^\beta : \mathbb{R}^3 \to_{\mathbb{R}} \mathbb{R}^3$. -/
def ambientCurvatureTensor (σ : ℝ² → ℝ³) (ξ : ℝ²) : ℝ³ →ₗ[ℝ] ℝ³ :=
  ∑ β : Fin 2, dyad (unitNormalDeriv σ ξ β) (dualTangent σ ξ β)

/-- Defining formula for `ambientCurvatureTensor`. -/
theorem ambientCurvatureTensor_def (σ : ℝ² → ℝ³) (ξ : ℝ²) :
    ambientCurvatureTensor σ ξ =
      ∑ β : Fin 2, dyad (unitNormalDeriv σ ξ β) (dualTangent σ ξ β) := by rfl

/-- Evaluation of `ambientCurvatureTensor` on an ambient vector. -/
theorem ambientCurvatureTensor_apply (σ : ℝ² → ℝ³) (ξ : ℝ²) (w : ℝ³) :
    ambientCurvatureTensor σ ξ w =
      ∑ β : Fin 2, ⟪dualTangent σ ξ β, w⟫_ℝ • unitNormalDeriv σ ξ β := by
  simp [ambientCurvatureTensor_def]

/-- At a regular point, `ambientCurvatureTensor` maps $\mathbf{E}_\beta$ to $\mathbf{N}_{,\beta}$.
-/
@[simp]
theorem ambientCurvatureTensor_paramTangent {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (hnc : ParametricSurface.normalCross σ ξ ≠ 0) (β : Fin 2) :
    ambientCurvatureTensor σ ξ (ParametricSurface.paramTangent σ ξ β) =
      unitNormalDeriv σ ξ β := by
  simp [ambientCurvatureTensor_apply, inner_dualTangent_paramTangent hnc, eq_comm]

/-- `ambientCurvatureTensor` annihilates `unitNormal`. -/
@[simp]
theorem ambientCurvatureTensor_unitNormal (σ : ℝ² → ℝ³) (ξ : ℝ²) :
    ambientCurvatureTensor σ ξ (ParametricSurface.unitNormal σ ξ) = 0 := by
  simp [ambientCurvatureTensor_apply]

/-- The intrinsic shell curvature tensor $\mathbf{B} : T_{\boldsymbol{\sigma}} \to_{\mathbb{R}}
T_{\boldsymbol{\sigma}}$, defined via the orthogonal projection of $\mathbf{N}_{,\beta}$ onto
`tangentPlane σ ξ` (which equals $\mathbf{N}_{,\beta}$ itself at every $C^2$ regular point). -/
def curvatureTensor (σ : ℝ² → ℝ³) (ξ : ℝ²) : tangentPlane σ ξ →ₗ[ℝ] tangentPlane σ ξ :=
  ∑ β : Fin 2,
    dyad ((tangentPlane σ ξ).orthogonalProjectionOnto (unitNormalDeriv σ ξ β))
      (dualTangentVec σ ξ β)

/-- Defining formula for `curvatureTensor`. -/
theorem curvatureTensor_def (σ : ℝ² → ℝ³) (ξ : ℝ²) :
    curvatureTensor σ ξ =
      ∑ β : Fin 2,
        dyad ((tangentPlane σ ξ).orthogonalProjectionOnto (unitNormalDeriv σ ξ β))
          (dualTangentVec σ ξ β) := by rfl

/-- Evaluation of `curvatureTensor` on a tangent vector. -/
theorem curvatureTensor_apply (σ : ℝ² → ℝ³) (ξ : ℝ²) (v : tangentPlane σ ξ) :
    curvatureTensor σ ξ v =
      ∑ β : Fin 2,
        ⟪dualTangentVec σ ξ β, v⟫_ℝ •
          (tangentPlane σ ξ).orthogonalProjectionOnto (unitNormalDeriv σ ξ β) := by
  simp [curvatureTensor_def]

/-- At a $C^2$ regular point, `curvatureTensor` agrees ambiently with `ambientCurvatureTensor` on
all tangent vectors. -/
theorem coe_curvatureTensor_apply {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ ξ) (hnc : ParametricSurface.normalCross σ ξ ≠ 0)
    (v : tangentPlane σ ξ) :
    (curvatureTensor σ ξ v : ℝ³) = ambientCurvatureTensor σ ξ v.1 := by
  rw [curvatureTensor_apply, ambientCurvatureTensor_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [SetLike.val_smul, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_eq_self_iff.mpr (unitNormalDeriv_mem_tangentPlane hσ hnc β)]
  rfl

/-- At a $C^2$ regular point, $\mathbf{B}\cdot\mathbf{E}_\beta = \mathbf{N}_{,\beta}$ in ambient
$\mathbb{R}^3$. -/
@[simp]
theorem curvatureTensor_tangentBasisVec {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ ξ) (hnc : ParametricSurface.normalCross σ ξ ≠ 0) (β : Fin 2) :
    (curvatureTensor σ ξ (tangentBasisVec σ ξ β) : ℝ³) = unitNormalDeriv σ ξ β := by
  rw [coe_curvatureTensor_apply hσ hnc, coe_tangentBasisVec,
    ambientCurvatureTensor_paramTangent hnc]

/-- Intrinsic subtype form of $\mathbf{B}\cdot\mathbf{E}_\beta = \mathbf{N}_{,\beta}$ at a $C^2$
regular point. -/
theorem curvatureTensor_tangentBasisVec_eq {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ ξ) (hnc : ParametricSurface.normalCross σ ξ ≠ 0) (β : Fin 2) :
    curvatureTensor σ ξ (tangentBasisVec σ ξ β) =
      ⟨unitNormalDeriv σ ξ β, unitNormalDeriv_mem_tangentPlane hσ hnc β⟩ := by
  apply Subtype.ext
  exact curvatureTensor_tangentBasisVec hσ hnc β

/-- Bilinear pairing $\langle \mathbf{E}_\alpha, \mathbf{B}\mathbf{E}_\beta\rangle =
-II_{\beta\alpha}$ at a $C^2$ regular point. -/
theorem inner_tangentBasisVec_curvatureTensor_tangentBasisVec {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ ξ) (hnc : ParametricSurface.normalCross σ ξ ≠ 0) (α β : Fin 2) :
    ⟪tangentBasisVec σ ξ α, curvatureTensor σ ξ (tangentBasisVec σ ξ β)⟫_ℝ =
      -ParametricSurface.secondFundFormMat σ ξ β α := by
  rw [Submodule.coe_inner, coe_tangentBasisVec, curvatureTensor_tangentBasisVec hσ hnc,
    inner_paramTangent_unitNormalDeriv hσ hnc]

/-- **Symmetry of the shell curvature tensor.** At a $C^2$ regular point, `curvatureTensor σ ξ` is
symmetric on `tangentPlane σ ξ`. -/
theorem isSymmetric_curvatureTensor {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ ξ) (hnc : ParametricSurface.normalCross σ ξ ≠ 0) :
    (curvatureTensor σ ξ).IsSymmetric := by
  intro u v
  rw [eq_sum_inner_dualTangentVec_smul_tangentBasisVec hnc u,
    eq_sum_inner_dualTangentVec_smul_tangentBasisVec hnc v]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  have hsymm :
      ⟪curvatureTensor σ ξ (tangentBasisVec σ ξ β), tangentBasisVec σ ξ α⟫_ℝ =
        ⟪tangentBasisVec σ ξ β, curvatureTensor σ ξ (tangentBasisVec σ ξ α)⟫_ℝ := by
    rw [real_inner_comm, inner_tangentBasisVec_curvatureTensor_tangentBasisVec hσ hnc α β,
      inner_tangentBasisVec_curvatureTensor_tangentBasisVec hσ hnc β α,
      (ParametricSurface.secondFundFormMat_isSymm hσ).apply β α]
  rw [hsymm]

/-- Self-adjointness $\mathbf{B}^T = \mathbf{B}$ of `curvatureTensor` at a $C^2$ regular point. -/
theorem adjoint_curvatureTensor {σ : ℝ² → ℝ³} {ξ : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ ξ) (hnc : ParametricSurface.normalCross σ ξ ≠ 0) :
    (curvatureTensor σ ξ).adjoint = curvatureTensor σ ξ :=
  (isSymmetric_curvatureTensor hσ hnc).adjoint_eq

end CurvatureTensors

/-! ### Stretch Frobenius norm $|\mathbf{U}| = \sqrt{\mathbf{U}:\mathbf{U}} =
\sqrt{\mathrm{tr}(\mathbf{f}^T\mathbf{f})}$ -/

section StretchNorm

/-- The Frobenius norm $|\mathbf{U}|$ of the right stretch tensor `rightStretch X x ξ` on
`tangentPlane X ξ`. -/
def stretchNorm (X x : ℝ² → ℝ³) (ξ : ℝ²) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
    (tangentPlane X ξ) (tangentPlane X ξ) (rightStretch X x ξ)

/-- Defining formula for `stretchNorm`. -/
theorem stretchNorm_def (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    stretchNorm X x ξ =
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
        (tangentPlane X ξ) (tangentPlane X ξ) (rightStretch X x ξ) := by rfl

/-- `stretchNorm` is always nonnegative. -/
theorem stretchNorm_nonneg (X x : ℝ² → ℝ³) (ξ : ℝ²) : 0 ≤ stretchNorm X x ξ :=
  apply_nonneg _ _

/-- Squared Frobenius identity $|\mathbf{U}|^2 = \mathbf{U} : \mathbf{U} =
\mathrm{tr}(\mathbf{U}^T\mathbf{U})$. -/
theorem stretchNorm_sq_eq_trace_rightStretch_sq (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    stretchNorm X x ξ ^ 2 =
      LinearMap.trace ℝ (tangentPlane X ξ)
        ((rightStretch X x ξ).adjoint.comp (rightStretch X x ξ)) := by
  let b := stdOrthonormalBasis ℝ (tangentPlane X ξ)
  rw [stretchNorm_def, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b]
  exact ((rightStretch X x ξ).trace_adjoint_comp_self_eq_sum_norm_apply_sq b).symm

/-- Squared Frobenius identity in symmetric form $|\mathbf{U}|^2 = \mathrm{tr}(\mathbf{U}^2)$. -/
theorem stretchNorm_sq_eq_trace_rightStretch_comp_self (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    stretchNorm X x ξ ^ 2 =
      LinearMap.trace ℝ (tangentPlane X ξ) ((rightStretch X x ξ).comp (rightStretch X x ξ)) := by
  rw [stretchNorm_sq_eq_trace_rightStretch_sq, adjoint_rightStretch]

/-- Squared stretch norm equals $\mathrm{tr}(\mathbf{f}^T\mathbf{f})$. -/
theorem stretchNorm_sq_eq_trace_adjoint_defGrad_comp_defGrad (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    stretchNorm X x ξ ^ 2 =
      LinearMap.trace ℝ (tangentPlane X ξ) ((defGrad X x ξ).adjoint.comp (defGrad X x ξ)) := by
  rw [stretchNorm_sq_eq_trace_rightStretch_comp_self, rightStretch_sq]

/-- First equality of the stretch-norm formula: $|\mathbf{U}| = \sqrt{\mathbf{U} : \mathbf{U}}$. -/
theorem stretchNorm_eq_sqrt_trace_rightStretch_sq (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    stretchNorm X x ξ =
      √(LinearMap.trace ℝ (tangentPlane X ξ)
        ((rightStretch X x ξ).adjoint.comp (rightStretch X x ξ))) := by
  rw [← stretchNorm_sq_eq_trace_rightStretch_sq, Real.sqrt_sq (stretchNorm_nonneg X x ξ)]

/-- Symmetric form $|\mathbf{U}| = \sqrt{\mathrm{tr}(\mathbf{U}^2)}$. -/
theorem stretchNorm_eq_sqrt_trace_rightStretch_comp_self (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    stretchNorm X x ξ =
      √(LinearMap.trace ℝ (tangentPlane X ξ) ((rightStretch X x ξ).comp (rightStretch X x ξ))) := by
  rw [stretchNorm_eq_sqrt_trace_rightStretch_sq, adjoint_rightStretch]

/-- Second equality of the stretch-norm formula: $|\mathbf{U}| =
\sqrt{\mathrm{tr}(\mathbf{f}^T\mathbf{f})}$. -/
theorem stretchNorm_eq_sqrt_trace_adjoint_defGrad_comp_defGrad (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    stretchNorm X x ξ =
      √(LinearMap.trace ℝ (tangentPlane X ξ) ((defGrad X x ξ).adjoint.comp (defGrad X x ξ))) := by
  rw [← stretchNorm_sq_eq_trace_adjoint_defGrad_comp_defGrad,
    Real.sqrt_sq (stretchNorm_nonneg X x ξ)]

/-- `stretchNorm X x ξ` equals the rectangular Frobenius seminorm of `defGrad X x ξ`. -/
theorem stretchNorm_eq_frobenius_defGrad (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    stretchNorm X x ξ =
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
        (tangentPlane X ξ) (tangentPlane x ξ) (defGrad X x ξ) := by
  let b := stdOrthonormalBasis ℝ (tangentPlane X ξ)
  rw [stretchNorm_eq_sqrt_trace_adjoint_defGrad_comp_defGrad,
    TauCeti.UnitarilyInvariantSeminorm.frobenius_apply b,
    (defGrad X x ξ).trace_adjoint_comp_self_eq_sum_norm_apply_sq b]
  rfl

/-- **Coordinate metric formula for $\mathrm{tr}(\mathbf{f}^T\mathbf{f})$.** At a regular reference
point, $\mathrm{tr}(\mathbf{f}^T\mathbf{f}) =
I_{\mathbf{X}}^{\alpha\beta} I_{\mathbf{x},\alpha\beta}$. -/
theorem trace_adjoint_defGrad_comp_defGrad {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    LinearMap.trace ℝ (tangentPlane X ξ) ((defGrad X x ξ).adjoint.comp (defGrad X x ξ)) =
      ∑ α : Fin 2, ∑ β : Fin 2,
        ParametricSurface.invFirstFundForm X ξ α β *
          ParametricSurface.firstFundForm x ξ α β := by
  let b := convectedBasis hX
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, convectedBasis_repr_apply hX,
    convectedBasis_apply hX, LinearMap.comp_apply, defGrad_tangentBasisVec hX,
    LinearMap.adjoint_inner_right, dualTangentVec_eq_sum, map_sum]
  simp only [map_smul, defGrad_tangentBasisVec hX, sum_inner, real_inner_smul_left,
    inner_tangentBasisVec_tangentBasisVec]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [(ParametricSurface.firstFundForm_isSymm x ξ).apply β α]

/-- Coordinate metric expression for `stretchNorm` at a regular reference point. -/
theorem stretchNorm_eq_sqrt_sum_invFirstFundForm_mul_firstFundForm {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) :
    stretchNorm X x ξ =
      √(∑ α : Fin 2, ∑ β : Fin 2,
        ParametricSurface.invFirstFundForm X ξ α β *
          ParametricSurface.firstFundForm x ξ α β) := by
  rw [stretchNorm_eq_sqrt_trace_adjoint_defGrad_comp_defGrad,
    trace_adjoint_defGrad_comp_defGrad hX]

/-- **Strict positivity of `stretchNorm` at regular configurations.** When both reference and
deformed surfaces are regular at `ξ`, `0 < stretchNorm X x ξ`. -/
theorem stretchNorm_pos_of_regular {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    0 < stretchNorm X x ξ := by
  let b := stdOrthonormalBasis ℝ (tangentPlane X ξ)
  let i₀ : Fin (Module.finrank ℝ (tangentPlane X ξ)) :=
    ⟨0, by rw [finrank_tangentPlane_eq_two hX]; omega⟩
  have hb₀_ne : b i₀ ≠ 0 := b.orthonormal.ne_zero i₀
  have hU_inj : Function.Injective (rightStretch X x ξ) :=
    (bijective_rightStretch_of_regular hX hx).injective
  have hUb₀_ne : rightStretch X x ξ (b i₀) ≠ 0 := fun h0 ↦
    hb₀_ne (hU_inj (by rwa [map_zero]))
  have hsq_pos : 0 < stretchNorm X x ξ ^ 2 := by
    rw [stretchNorm_def, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b]
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hUb₀_ne))
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖rightStretch X x ξ (b i)‖) (Finset.mem_univ i₀))
  nlinarith [stretchNorm_nonneg X x ξ]

/-- At regular reference and deformed points, `stretchNorm X x ξ ≠ 0`. -/
theorem stretchNorm_ne_zero_of_regular {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0) (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    stretchNorm X x ξ ≠ 0 :=
  (stretchNorm_pos_of_regular hX hx).ne'

end StretchNorm

/-! ### Canonical curved-shell benchmark witnesses -/

section Witnesses

private theorem firstFundForm_flatPlaneParam (p : ℝ²) :
    ParametricSurface.firstFundForm ParametricSurface.flatPlaneParam p = 1 := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hfun : ParametricSurface.flatPlaneParam = fun q ↦
      P0 q • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        P1 q • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    funext q; ext k; fin_cases k <;> simp [ParametricSurface.flatPlaneParam_def, P0, P1]
  have hd : HasFDerivAt ParametricSurface.flatPlaneParam
      (P0.smulRight (EuclideanSpace.single (0 : Fin 3) 1) +
        P1.smulRight (EuclideanSpace.single (1 : Fin 3) 1)) p := by
    rw [hfun]
    exact ((P0.hasFDerivAt (x := p)).smul_const _).fun_add ((P1.hasFDerivAt (x := p)).smul_const _)
  have hT : ∀ i : Fin 2, ParametricSurface.paramTangent ParametricSurface.flatPlaneParam p i =
      if i = 0 then EuclideanSpace.single (0 : Fin 3) 1
      else EuclideanSpace.single (1 : Fin 3) 1 := by
    intro i
    rw [ParametricSurface.paramTangent_def, hd.fderiv]
    fin_cases i <;> ext k <;> simp [P0, P1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ParametricSurface.firstFundForm_apply, hT, EuclideanSpace.inner_single_left,
      EuclideanSpace.single]

/-- Deforming the flat plane into the parabolic cylinder at `(1, 0)` yields `stretchNorm = √3`. -/
theorem stretchNorm_flatPlane_parabolicCylinder_one_zero :
    stretchNorm ParametricSurface.flatPlaneParam ParametricSurface.parabolicCylinderParam
        (toLp 2 ![1, 0]) = √3 := by
  let ξ₀ : ℝ² := toLp 2 ![1, 0]
  have hX : ParametricSurface.normalCross ParametricSurface.flatPlaneParam ξ₀ ≠ 0 := by
    rw [← ParametricSurface.areaElement_ne_zero_iff, ParametricSurface.areaElement_flatPlaneParam]
    exact one_ne_zero
  have hinv : ParametricSurface.invFirstFundForm ParametricSurface.flatPlaneParam ξ₀ = 1 := by
    rw [ParametricSurface.invFirstFundForm_def, firstFundForm_flatPlaneParam, inv_one]
  rw [stretchNorm_eq_sqrt_sum_invFirstFundForm_mul_firstFundForm hX, hinv,
    ParametricSurface.firstFundForm_parabolicCylinderParam]
  congr 1
  simp [Fin.sum_univ_two, ξ₀]
  norm_num

/-- The parabolic cylinder has a nonzero intrinsic curvature tensor at the origin. -/
theorem curvatureTensor_parabolicCylinderParam_zero_ne_zero :
    curvatureTensor ParametricSurface.parabolicCylinderParam 0 ≠ 0 := by
  have hσ : ContDiffAt ℝ 2 ParametricSurface.parabolicCylinderParam 0 :=
    ParametricSurface.contDiff_parabolicCylinderParam.contDiffAt
  have hnc : ParametricSurface.normalCross ParametricSurface.parabolicCylinderParam 0 ≠ 0 :=
    ParametricSurface.normalCross_parabolicCylinderParam_ne_zero 0
  have hderiv : unitNormalDeriv ParametricSurface.parabolicCylinderParam 0 0 =
      toLp 2 ![-1, 0, 0] := by
    let e0 : ℝ² := EuclideanSpace.single (0 : Fin 2) 1
    have hγ : HasDerivAt (fun t : ℝ ↦ t • e0) e0 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e0
    have hcomp := (differentiableAt_unitNormal hσ hnc).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ
      (zero_smul ℝ e0).symm
    exact hcomp.unique ParametricSurface.hasDerivAt_unitNormal_parabolicCylinderParam_zero
  intro hzero
  have happ := congrArg Subtype.val
    (LinearMap.congr_fun hzero (tangentBasisVec ParametricSurface.parabolicCylinderParam 0 0))
  rw [curvatureTensor_tangentBasisVec hσ hnc, hderiv] at happ
  have h0 := congrArg (fun v : ℝ³ ↦ v 0) happ
  simp at h0

end Witnesses

end Papers.arxiv_2403_00779

end
