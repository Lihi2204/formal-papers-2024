module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Acharya, "Mid-surface scaling
   invariance of some bending strain measures", arXiv:2403.00779,
   https://arxiv.org/abs/2403.00779v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import Papers.arxiv_2403_00779.ConvectedKinematics

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Mid-Surface Scaling Kinematics and Polar Decomposition Transformation Laws

This module formalizes the geometric and kinematic transformation laws under simple mid-surface
scaling $\mathbf{x} \mapsto a \mathbf{x}$ ($0 < a \in \mathbb{R}$, and general $a \neq 0$ or
$a \in \mathbb{R}$ where valid) under standard Lean axioms, building on
`Papers.arxiv_2403_00779.ConvectedKinematics`:

1. **Mid-surface scaling `scaleSurface` and geometric objects**: regularity equivalence, scaling of
   convected tangent vectors $\mathbf{e}_\alpha \mapsto a \mathbf{e}_\alpha$, normal cross
   product $\mapsto a^2 (\mathbf{e}_0 \times \mathbf{e}_1)$, first fundamental form
   $I_{\mathbf{x}} \mapsto a^2 I_{\mathbf{x}}$ and its inverse $I_{\mathbf{x}}^{-1} \mapsto
   a^{-2} I_{\mathbf{x}}^{-1}$, contravariant basis vectors $\mathbf{e}^\alpha \mapsto a^{-1}
   \mathbf{e}^\alpha$, invariance of the oriented unit normal $\mathbf{n}$ and its partial
   derivatives $\mathbf{n}_{,\beta}$, and scaling of the second fundamental form and scalar mean
   curvature.
2. **Tangent-plane equality and canonical isometric transport**: equality of tangent subspaces
   $T_{a\mathbf{x}}(\xi) = T_{\mathbf{x}}(\xi)$ for $a \neq 0$, the ambient-preserving linear
   isometric equivalence `tangentPlaneScaleEquiv`, and transport of `tangentBasisVec`,
   `dualTangentVec`, and `orthogonalProjectionOnto`.
3. **Deformed curvature tensor scaling**: $\mathbf{b}_{\mathrm{amb}} \mapsto a^{-1}
   \mathbf{b}_{\mathrm{amb}}$ and intrinsic conjugation of `curvatureTensor` by
   `tangentPlaneScaleEquiv` yielding $\mathbf{b} \mapsto a^{-1}\mathbf{b}$.
4. **Deformation gradient and right polar decomposition scaling**: $\mathbf{f} \mapsto a\mathbf{f}$,
   right stretch scaling $\mathbf{U} \mapsto |a|\mathbf{U}$ ($= a\mathbf{U}$ for $0 < a$), polar
   rotation invariance $\mathbf{r}_{a\mathbf{x}} = \mathbf{r}_{\mathbf{x}}$ for $0 < a$ (both
   intrinsically via `tangentPlaneScaleEquiv` and on ambient vectors and adjoints), and the
   combined polar decomposition scaling law $a\mathbf{f} = \mathbf{r}\cdot (a\mathbf{U})$.
5. **Stretch norm and curvature pullback laws**: $|\mathbf{U}| \mapsto a|\mathbf{U}|$ for
   $0 < a$, $\mathbf{f}^T \mathbf{b} \mathbf{f} \mapsto a(\mathbf{f}^T \mathbf{b} \mathbf{f})$
   for $a \neq 0$, exact invariance $\mathbf{r}^T \mathbf{b} \mathbf{f} \mapsto \mathbf{r}^T
   \mathbf{b} \mathbf{f}$ for $0 < a$, and normalized pullback invariance
   $|\mathbf{U}|^{-1}\mathbf{f}^T\mathbf{b}\mathbf{f}$.
6. **Concrete scaled curved-shell witnesses**: explicit verification on the scaled parabolic
   cylinder relative to the flat plane.

## Main declarations

- `Papers.arxiv_2403_00779.scaleSurface`, `Papers.arxiv_2403_00779.paramTangent_scaleSurface`,
  `Papers.arxiv_2403_00779.firstFundForm_scaleSurface`,
  `Papers.arxiv_2403_00779.invFirstFundForm_scaleSurface`,
  `Papers.arxiv_2403_00779.dualTangent_scaleSurface`,
  `Papers.arxiv_2403_00779.unitNormal_scaleSurface`,
  `Papers.arxiv_2403_00779.unitNormalDeriv_scaleSurface`.
- `Papers.arxiv_2403_00779.tangentPlane_scaleSurface`,
  `Papers.arxiv_2403_00779.tangentPlaneScaleEquiv`,
  `Papers.arxiv_2403_00779.tangentPlaneScaleEquiv_tangentBasisVec`,
  `Papers.arxiv_2403_00779.tangentPlaneScaleEquiv_dualTangentVec`.
- `Papers.arxiv_2403_00779.ambientCurvatureTensor_scaleSurface`,
  `Papers.arxiv_2403_00779.curvatureTensor_scaleSurface`.
- `Papers.arxiv_2403_00779.ambientDefGrad_scaleSurface`,
  `Papers.arxiv_2403_00779.defGrad_scaleSurface`,
  `Papers.arxiv_2403_00779.rightStretch_scaleSurface_of_pos`,
  `Papers.arxiv_2403_00779.polarRotation_scaleSurface_of_pos`,
  `Papers.arxiv_2403_00779.adjoint_polarRotation_scaleSurface_of_pos`,
  `Papers.arxiv_2403_00779.polar_decomp_scaleSurface_of_pos`.
- `Papers.arxiv_2403_00779.stretchNorm_scaleSurface_of_pos`,
  `Papers.arxiv_2403_00779.pullback_curvature_defGrad_scaleSurface`,
  `Papers.arxiv_2403_00779.pullback_curvature_polarRotation_scaleSurface_of_pos`.

## Source correspondence

Corresponds to Section 2 (`main.tex`, `arXiv:2403.00779v3`):
the mid-surface scaling $\mathbf{x} \mapsto a\mathbf{x}$ ($0 < a \in \mathbb{R}$), its effect on
the right polar decomposition $\mathbf{f} = \mathbf{r}\cdot\mathbf{U} \mapsto a\mathbf{f} =
\mathbf{r}\cdot(a\mathbf{U})$, and the resulting scaling laws for $\mathbf{b}$, $|\mathbf{U}|$,
$\mathbf{f}^T\mathbf{b}\mathbf{f}$, and $\mathbf{r}^T\mathbf{b}\mathbf{f}$.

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

/-! ### Mid-surface scaling and geometric transformation laws -/

section MidSurfaceScaling

/-- Simple ambient scaling $\mathbf{x} \mapsto a \mathbf{x}$ of a parametrized shell mid-surface
$\mathbf{x} : \mathbb{R}^2 \to \mathbb{R}^3$. -/
@[expose] def scaleSurface (a : ℝ) (x : ℝ² → ℝ³) : ℝ² → ℝ³ := fun ξ ↦ a • x ξ

/-- Defining formula for `scaleSurface`. -/
theorem scaleSurface_def (a : ℝ) (x : ℝ² → ℝ³) :
    scaleSurface a x = fun ξ ↦ a • x ξ := by rfl

/-- Pointwise evaluation of `scaleSurface`. -/
@[simp, grind =]
theorem scaleSurface_apply (a : ℝ) (x : ℝ² → ℝ³) (ξ : ℝ²) :
    scaleSurface a x ξ = a • x ξ := by rfl

/-- Unit scaling preserves the surface parametrization. -/
@[simp]
theorem scaleSurface_one (x : ℝ² → ℝ³) : scaleSurface 1 x = x := by
  funext ξ; simp

/-- Zero scaling collapses the surface parametrization to `0`. -/
@[simp]
theorem scaleSurface_zero (x : ℝ² → ℝ³) : scaleSurface 0 x = 0 := by
  funext ξ; simp

/-- Composition of mid-surface scalings. -/
theorem scaleSurface_mul (a b : ℝ) (x : ℝ² → ℝ³) :
    scaleSurface (a * b) x = scaleSurface a (scaleSurface b x) := by
  funext ξ; simp [mul_smul]

/-- Mid-surface scaling preserves $C^n$ regularity at `ξ`. -/
theorem contDiffAt_scaleSurface {n : WithTop ℕ∞} {a : ℝ} {x : ℝ² → ℝ³} {ξ : ℝ²}
    (hx : ContDiffAt ℝ n x ξ) : ContDiffAt ℝ n (scaleSurface a x) ξ :=
  (contDiffAt_const (c := a)).smul hx

/-- For nonzero scaling `a ≠ 0`, $C^n$ regularity of `scaleSurface a x` at `ξ` is equivalent to
$C^n$ regularity of `x` at `ξ`. -/
theorem contDiffAt_scaleSurface_iff {n : WithTop ℕ∞} {a : ℝ} (ha : a ≠ 0)
    (x : ℝ² → ℝ³) (ξ : ℝ²) :
    ContDiffAt ℝ n (scaleSurface a x) ξ ↔ ContDiffAt ℝ n x ξ := by
  refine ⟨fun h ↦ ?_, contDiffAt_scaleSurface⟩
  have hx : x = scaleSurface a⁻¹ (scaleSurface a x) := by
    funext q; simp [inv_smul_smul₀ ha]
  rw [hx]
  exact contDiffAt_scaleSurface h

/-- For nonzero scaling `a ≠ 0`, differentiability of `scaleSurface a x` at `ξ` is equivalent to
differentiability of `x` at `ξ`. -/
theorem differentiableAt_scaleSurface_iff {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²) :
    DifferentiableAt ℝ (scaleSurface a x) ξ ↔ DifferentiableAt ℝ x ξ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_smul a⟩
  have hx : x = fun q ↦ a⁻¹ • scaleSurface a x q := by
    funext q; simp [inv_smul_smul₀ ha]
  rw [hx]
  exact h.const_smul a⁻¹

/-- The Fréchet derivative scales linearly as `a • fderiv ℝ x ξ` for every `a : ℝ`. -/
theorem fderiv_scaleSurface (a : ℝ) (x : ℝ² → ℝ³) (ξ : ℝ²) :
    fderiv ℝ (scaleSurface a x) ξ = a • fderiv ℝ x ξ := by
  by_cases ha : a = 0
  · subst ha
    have hzero : scaleSurface 0 x = fun _ ↦ (0 : ℝ³) := by funext q; simp
    rw [hzero, (hasFDerivAt_const (0 : ℝ³) ξ).fderiv, zero_smul]
  · by_cases hx : DifferentiableAt ℝ x ξ
    · exact fderiv_const_smul hx a
    · have hax : ¬ DifferentiableAt ℝ (scaleSurface a x) ξ := by
        rwa [differentiableAt_scaleSurface_iff ha]
      rw [fderiv_zero_of_not_differentiableAt hx, fderiv_zero_of_not_differentiableAt hax,
        smul_zero]

/-- Convected coordinate tangent vectors scale as $\mathbf{e}_\alpha \mapsto a \mathbf{e}_\alpha$
for every `a : ℝ`. -/
theorem paramTangent_scaleSurface (a : ℝ) (x : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2) :
    ParametricSurface.paramTangent (scaleSurface a x) ξ α =
      a • ParametricSurface.paramTangent x ξ α := by
  rw [ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def,
    fderiv_scaleSurface, smul_apply]

/-- The unnormalized normal cross product scales by $a^2$ for every `a : ℝ`. -/
theorem normalCross_scaleSurface (a : ℝ) (x : ℝ² → ℝ³) (ξ : ℝ²) :
    ParametricSurface.normalCross (scaleSurface a x) ξ =
      a ^ 2 • ParametricSurface.normalCross x ξ := by
  rw [ParametricSurface.normalCross_def, ParametricSurface.normalCross_def,
    paramTangent_scaleSurface, paramTangent_scaleSurface]
  ext k; fin_cases k <;> simp [cross_apply] <;> ring

/-- For nonzero scaling `a ≠ 0`, regularity `normalCross ≠ 0` is invariant under scaling. -/
theorem normalCross_scaleSurface_ne_zero_iff {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²) :
    ParametricSurface.normalCross (scaleSurface a x) ξ ≠ 0 ↔
      ParametricSurface.normalCross x ξ ≠ 0 := by
  rw [normalCross_scaleSurface, smul_ne_zero_iff]
  exact and_iff_right (pow_ne_zero 2 ha)

/-- The first fundamental form scales by $a^2$: $I_{a\mathbf{x}} = a^2 I_{\mathbf{x}}$. -/
theorem firstFundForm_scaleSurface (a : ℝ) (x : ℝ² → ℝ³) (ξ : ℝ²) :
    ParametricSurface.firstFundForm (scaleSurface a x) ξ =
      a ^ 2 • ParametricSurface.firstFundForm x ξ := by
  ext i j
  rw [ParametricSurface.firstFundForm_apply, Matrix.smul_apply,
    ParametricSurface.firstFundForm_apply, paramTangent_scaleSurface, paramTangent_scaleSurface,
    real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  ring

/-- The surface area element scales by $a^2$: $\sqrt{\det I_{a\mathbf{x}}} = a^2 \sqrt{\det
I_{\mathbf{x}}}$. -/
theorem areaElement_scaleSurface (a : ℝ) (x : ℝ² → ℝ³) (ξ : ℝ²) :
    ParametricSurface.areaElement (scaleSurface a x) ξ =
      a ^ 2 * ParametricSurface.areaElement x ξ := by
  rw [ParametricSurface.areaElement_eq_norm_normalCross,
    ParametricSurface.areaElement_eq_norm_normalCross, normalCross_scaleSurface, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg a)]

/-- For nonzero scaling `a ≠ 0`, the inverse first fundamental form scales by $a^{-2}$. -/
theorem invFirstFundForm_scaleSurface {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²) :
    ParametricSurface.invFirstFundForm (scaleSurface a x) ξ =
      (a ^ 2)⁻¹ • ParametricSurface.invFirstFundForm x ξ := by
  rw [ParametricSurface.invFirstFundForm_def, ParametricSurface.invFirstFundForm_def,
    firstFundForm_scaleSurface]
  set I := ParametricSurface.firstFundForm x ξ
  have hc : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  by_cases hI : IsUnit I.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ hI]
  · have hcI : ¬ IsUnit (a ^ 2 • I).det := by
      rw [Matrix.det_smul, Fintype.card_fin]
      exact fun h ↦ hI (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h.ne_zero))
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcI, Matrix.nonsing_inv_apply_not_isUnit _ hI,
      smul_zero]

/-- For nonzero scaling `a ≠ 0`, contravariant (dual) tangent vectors scale by $a^{-1}$:
$\mathbf{e}^\alpha \mapsto a^{-1} \mathbf{e}^\alpha$. -/
theorem dualTangent_scaleSurface {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²) (α : Fin 2) :
    dualTangent (scaleSurface a x) ξ α = a⁻¹ • dualTangent x ξ α := by
  rw [dualTangent_def, dualTangent_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [invFirstFundForm_scaleSurface ha, paramTangent_scaleSurface, Matrix.smul_apply, smul_eq_mul,
    smul_smul, smul_smul]
  congr 1
  field_simp [ha]

/-- For nonzero scaling `a ≠ 0`, the oriented unit normal vector $\mathbf{n}$ is unchanged. -/
theorem unitNormal_scaleSurface {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²) :
    ParametricSurface.unitNormal (scaleSurface a x) ξ = ParametricSurface.unitNormal x ξ :=
  ParametricSurface.unitNormal_const_smul ha x ξ

/-- For nonzero scaling `a ≠ 0`, the unit-normal partial derivatives $\mathbf{n}_{,\beta}$ are
unchanged. -/
theorem unitNormalDeriv_scaleSurface {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²) (β : Fin 2) :
    unitNormalDeriv (scaleSurface a x) ξ β = unitNormalDeriv x ξ β := by
  have hfun : ParametricSurface.unitNormal (scaleSurface a x) = ParametricSurface.unitNormal x := by
    funext q; exact unitNormal_scaleSurface ha x q
  rw [unitNormalDeriv_def, unitNormalDeriv_def, hfun]

/-- For nonzero scaling `a ≠ 0`, the second fundamental form matrix scales by $a$. -/
theorem secondFundFormMat_scaleSurface {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²) :
    ParametricSurface.secondFundFormMat (scaleSurface a x) ξ =
      a • ParametricSurface.secondFundFormMat x ξ :=
  ParametricSurface.secondFundFormMat_const_smul ha x ξ

/-- For nonzero scaling `a ≠ 0`, the scalar mean curvature scales by $a^{-1}$. -/
theorem meanCurvature_scaleSurface {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²) :
    ParametricSurface.meanCurvature (scaleSurface a x) ξ =
      a⁻¹ * ParametricSurface.meanCurvature x ξ :=
  ParametricSurface.meanCurvature_const_smul ha x ξ

end MidSurfaceScaling

/-! ### Tangent plane equality and canonical isometric transport -/

section TangentPlaneTransport

/-- For nonzero scaling `a ≠ 0`, the scaled surface has the same tangent plane in $\mathbb{R}^3$
as the unscaled surface: $T_{a\mathbf{x}}(\xi) = T_{\mathbf{x}}(\xi)$. -/
theorem tangentPlane_scaleSurface {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²) :
    tangentPlane (scaleSurface a x) ξ = tangentPlane x ξ := by
  ext w
  rw [mem_tangentPlane_iff, mem_tangentPlane_iff]
  simp only [paramTangent_scaleSurface]
  constructor
  · rintro ⟨c₀, c₁, rfl⟩
    refine ⟨c₀ * a, c₁ * a, ?_⟩
    simp only [smul_smul]
  · rintro ⟨c₀, c₁, rfl⟩
    refine ⟨c₀ * a⁻¹, c₁ * a⁻¹, ?_⟩
    simp only [smul_smul, mul_assoc, inv_mul_cancel₀ ha, mul_one]

/-- The canonical ambient-preserving linear isometric equivalence identifying
`tangentPlane (scaleSurface a x) ξ` with `tangentPlane x ξ` for `a ≠ 0`. -/
def tangentPlaneScaleEquiv {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²) :
    tangentPlane (scaleSurface a x) ξ ≃ₗᵢ[ℝ] tangentPlane x ξ where
  toFun v := ⟨v.1, tangentPlane_scaleSurface ha x ξ ▸ v.2⟩
  invFun v := ⟨v.1, (tangentPlane_scaleSurface ha x ξ).symm ▸ v.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  norm_map' _ := rfl

/-- Ambient coercion of `tangentPlaneScaleEquiv` is the identity on $\mathbb{R}^3$. -/
@[simp, grind =]
theorem coe_tangentPlaneScaleEquiv_apply {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²)
    (v : tangentPlane (scaleSurface a x) ξ) :
    ((tangentPlaneScaleEquiv ha x ξ v : tangentPlane x ξ) : ℝ³) = (v : ℝ³) := by rfl

/-- Ambient coercion of `(tangentPlaneScaleEquiv ha x ξ).symm` is the identity on $\mathbb{R}^3$.
-/
@[simp, grind =]
theorem coe_tangentPlaneScaleEquiv_symm_apply {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²)
    (v : tangentPlane x ξ) :
    (((tangentPlaneScaleEquiv ha x ξ).symm v : tangentPlane (scaleSurface a x) ξ) : ℝ³) =
      (v : ℝ³) := by rfl

/-- Adjoint of `tangentPlaneScaleEquiv` is its inverse. -/
theorem adjoint_tangentPlaneScaleEquiv {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²) :
    (tangentPlaneScaleEquiv ha x ξ).toLinearMap.adjoint =
      (tangentPlaneScaleEquiv ha x ξ).symm.toLinearMap :=
  (tangentPlaneScaleEquiv ha x ξ).adjoint_toLinearMap_eq_symm

/-- Adjoint of `(tangentPlaneScaleEquiv ha x ξ).symm` is `tangentPlaneScaleEquiv ha x ξ`. -/
theorem adjoint_tangentPlaneScaleEquiv_symm {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²) :
    (tangentPlaneScaleEquiv ha x ξ).symm.toLinearMap.adjoint =
      (tangentPlaneScaleEquiv ha x ξ).toLinearMap :=
  (tangentPlaneScaleEquiv ha x ξ).symm.adjoint_toLinearMap_eq_symm

/-- Transport of `tangentBasisVec` under `tangentPlaneScaleEquiv`: $\mathbf{e}_\alpha \mapsto
a \mathbf{e}_\alpha$. -/
theorem tangentPlaneScaleEquiv_tangentBasisVec {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²)
    (α : Fin 2) :
    tangentPlaneScaleEquiv ha x ξ (tangentBasisVec (scaleSurface a x) ξ α) =
      a • tangentBasisVec x ξ α := by
  apply Subtype.ext
  simp [paramTangent_scaleSurface]

/-- Inverse transport of `tangentBasisVec` under `(tangentPlaneScaleEquiv ha x ξ).symm`. -/
theorem tangentPlaneScaleEquiv_symm_tangentBasisVec {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²)
    (α : Fin 2) :
    (tangentPlaneScaleEquiv ha x ξ).symm (tangentBasisVec x ξ α) =
      a⁻¹ • tangentBasisVec (scaleSurface a x) ξ α := by
  apply Subtype.ext
  simp [paramTangent_scaleSurface, inv_smul_smul₀ ha]

/-- Transport of `dualTangentVec` under `tangentPlaneScaleEquiv`: $\mathbf{e}^\alpha \mapsto
a^{-1} \mathbf{e}^\alpha$. -/
theorem tangentPlaneScaleEquiv_dualTangentVec {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²)
    (α : Fin 2) :
    tangentPlaneScaleEquiv ha x ξ (dualTangentVec (scaleSurface a x) ξ α) =
      a⁻¹ • dualTangentVec x ξ α := by
  apply Subtype.ext
  simp [dualTangent_scaleSurface ha]

/-- Inverse transport of `dualTangentVec` under `(tangentPlaneScaleEquiv ha x ξ).symm`. -/
theorem tangentPlaneScaleEquiv_symm_dualTangentVec {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²)
    (α : Fin 2) :
    (tangentPlaneScaleEquiv ha x ξ).symm (dualTangentVec x ξ α) =
      a • dualTangentVec (scaleSurface a x) ξ α := by
  apply Subtype.ext
  simp [dualTangent_scaleSurface ha, smul_inv_smul₀ ha]

/-- Orthogonal projection onto the tangent plane is ambiently invariant under nonzero scaling. -/
theorem coe_orthogonalProjectionOnto_tangentPlane_scaleSurface {a : ℝ} (ha : a ≠ 0)
    (x : ℝ² → ℝ³) (ξ : ℝ²) (w : ℝ³) :
    ((tangentPlane (scaleSurface a x) ξ).orthogonalProjectionOnto w : ℝ³) =
      ((tangentPlane x ξ).orthogonalProjectionOnto w : ℝ³) := by
  have hmem :
      ((tangentPlane (scaleSurface a x) ξ).orthogonalProjectionOnto w : ℝ³) ∈
        tangentPlane x ξ :=
    tangentPlane_scaleSurface ha x ξ ▸
      ((tangentPlane (scaleSurface a x) ξ).orthogonalProjectionOnto w).2
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun z hz ↦ ?_).symm
  exact Submodule.starProjection_inner_eq_zero w z
    ((tangentPlane_scaleSurface ha x ξ).symm ▸ hz)

/-- Orthogonal projection commutes with `tangentPlaneScaleEquiv`. -/
theorem tangentPlaneScaleEquiv_orthogonalProjectionOnto {a : ℝ} (ha : a ≠ 0)
    (x : ℝ² → ℝ³) (ξ : ℝ²) (w : ℝ³) :
    tangentPlaneScaleEquiv ha x ξ
        ((tangentPlane (scaleSurface a x) ξ).orthogonalProjectionOnto w) =
      (tangentPlane x ξ).orthogonalProjectionOnto w := by
  apply Subtype.ext
  exact coe_orthogonalProjectionOnto_tangentPlane_scaleSurface ha x ξ w

/-- Orthogonal projection commutes with `(tangentPlaneScaleEquiv ha x ξ).symm`. -/
theorem tangentPlaneScaleEquiv_symm_orthogonalProjectionOnto {a : ℝ} (ha : a ≠ 0)
    (x : ℝ² → ℝ³) (ξ : ℝ²) (w : ℝ³) :
    (tangentPlaneScaleEquiv ha x ξ).symm ((tangentPlane x ξ).orthogonalProjectionOnto w) =
      (tangentPlane (scaleSurface a x) ξ).orthogonalProjectionOnto w := by
  apply Subtype.ext
  exact (coe_orthogonalProjectionOnto_tangentPlane_scaleSurface ha x ξ w).symm

end TangentPlaneTransport

/-! ### Scaling of the deformed curvature tensor $\mathbf{b} \mapsto a^{-1}\mathbf{b}$ -/

section CurvatureScaling

/-- For nonzero scaling `a ≠ 0`, the ambient deformed curvature tensor scales by $a^{-1}$:
$\mathbf{b}_{\mathrm{amb}}(a\mathbf{x}) = a^{-1} \mathbf{b}_{\mathrm{amb}}(\mathbf{x})$. -/
theorem ambientCurvatureTensor_scaleSurface {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²) :
    ambientCurvatureTensor (scaleSurface a x) ξ = a⁻¹ • ambientCurvatureTensor x ξ := by
  rw [ambientCurvatureTensor_def, ambientCurvatureTensor_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [unitNormalDeriv_scaleSurface ha, dualTangent_scaleSurface ha, dyad_smul]

/-- For nonzero scaling `a ≠ 0`, conjugating the intrinsic curvature tensor of `scaleSurface a x`
by `tangentPlaneScaleEquiv ha x ξ` equals $a^{-1}$ times `curvatureTensor x ξ`. -/
theorem curvatureTensor_scaleSurface {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²) :
    (tangentPlaneScaleEquiv ha x ξ).toLinearMap.comp
        ((curvatureTensor (scaleSurface a x) ξ).comp
          (tangentPlaneScaleEquiv ha x ξ).symm.toLinearMap) =
      a⁻¹ • curvatureTensor x ξ := by
  ext1 v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  change tangentPlaneScaleEquiv ha x ξ
      (curvatureTensor (scaleSurface a x) ξ ((tangentPlaneScaleEquiv ha x ξ).symm v)) =
    a⁻¹ • curvatureTensor x ξ v
  rw [curvatureTensor_apply, curvatureTensor_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_smul, ← (tangentPlaneScaleEquiv ha x ξ).inner_map_map,
    tangentPlaneScaleEquiv_dualTangentVec ha, LinearIsometryEquiv.apply_symm_apply,
    real_inner_smul_left, unitNormalDeriv_scaleSurface ha,
    tangentPlaneScaleEquiv_orthogonalProjectionOnto ha, smul_smul]

/-- Intrinsic equality expressing `curvatureTensor (scaleSurface a x) ξ` via
`tangentPlaneScaleEquiv`. -/
theorem curvatureTensor_scaleSurface_eq {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²) :
    curvatureTensor (scaleSurface a x) ξ =
      (tangentPlaneScaleEquiv ha x ξ).symm.toLinearMap.comp
        ((a⁻¹ • curvatureTensor x ξ).comp (tangentPlaneScaleEquiv ha x ξ).toLinearMap) := by
  ext1 v
  apply (tangentPlaneScaleEquiv ha x ξ).injective
  have h := LinearMap.congr_fun (curvatureTensor_scaleSurface ha x ξ)
    (tangentPlaneScaleEquiv ha x ξ v)
  simpa using h

/-- Pointwise intrinsic transport of `curvatureTensor (scaleSurface a x) ξ`. -/
theorem curvatureTensor_scaleSurface_apply {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²)
    (v : tangentPlane (scaleSurface a x) ξ) :
    tangentPlaneScaleEquiv ha x ξ (curvatureTensor (scaleSurface a x) ξ v) =
      a⁻¹ • curvatureTensor x ξ (tangentPlaneScaleEquiv ha x ξ v) := by
  simpa using LinearMap.congr_fun (curvatureTensor_scaleSurface ha x ξ)
    (tangentPlaneScaleEquiv ha x ξ v)

/-- Ambient vector form of `curvatureTensor (scaleSurface a x) ξ v`:
$\mathbf{b}_{a\mathbf{x}}\mathbf{v} = a^{-1} \mathbf{b}_{\mathbf{x}}\mathbf{v}$ in $\mathbb{R}^3$.
-/
theorem coe_curvatureTensor_scaleSurface_apply {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²)
    (v : tangentPlane (scaleSurface a x) ξ) :
    (curvatureTensor (scaleSurface a x) ξ v : ℝ³) =
      a⁻¹ • (curvatureTensor x ξ (tangentPlaneScaleEquiv ha x ξ v) : ℝ³) := by
  have h := congrArg Subtype.val (curvatureTensor_scaleSurface_apply ha x ξ v)
  simpa using h

/-- Pointwise intrinsic form on vectors of `tangentPlane x ξ`. -/
theorem curvatureTensor_scaleSurface_symm_apply {a : ℝ} (ha : a ≠ 0) (x : ℝ² → ℝ³) (ξ : ℝ²)
    (v : tangentPlane x ξ) :
    tangentPlaneScaleEquiv ha x ξ
        (curvatureTensor (scaleSurface a x) ξ ((tangentPlaneScaleEquiv ha x ξ).symm v)) =
      a⁻¹ • curvatureTensor x ξ v := by
  simpa using LinearMap.congr_fun (curvatureTensor_scaleSurface ha x ξ) v

/-- Pointwise form of `curvatureTensor (scaleSurface a x) ξ` evaluated at
`(tangentPlaneScaleEquiv ha x ξ).symm v`. -/
theorem curvatureTensor_scaleSurface_symm_apply_eq {a : ℝ} (ha : a ≠ 0)
    (x : ℝ² → ℝ³) (ξ : ℝ²) (v : tangentPlane x ξ) :
    curvatureTensor (scaleSurface a x) ξ ((tangentPlaneScaleEquiv ha x ξ).symm v) =
      (tangentPlaneScaleEquiv ha x ξ).symm (a⁻¹ • curvatureTensor x ξ v) := by
  apply (tangentPlaneScaleEquiv ha x ξ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, curvatureTensor_scaleSurface_symm_apply ha]

end CurvatureScaling

/-! ### Deformation gradient and right polar decomposition scaling -/

section DefGradAndPolarScaling

/-- The ambient deformation gradient scales linearly as `a • ambientDefGrad X x ξ` for every
`a : ℝ`. -/
theorem ambientDefGrad_scaleSurface (a : ℝ) (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    ambientDefGrad X (scaleSurface a x) ξ = a • ambientDefGrad X x ξ := by
  rw [ambientDefGrad_def, ambientDefGrad_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [paramTangent_scaleSurface, smul_dyad]

/-- Ambient vector identity `(defGrad X (scaleSurface a x) ξ v : ℝ³) = a • (defGrad X x ξ v : ℝ³)`
holding for every `a : ℝ`. -/
theorem coe_defGrad_scaleSurface_apply (a : ℝ) (X x : ℝ² → ℝ³) (ξ : ℝ²)
    (v : tangentPlane X ξ) :
    (defGrad X (scaleSurface a x) ξ v : ℝ³) = a • (defGrad X x ξ v : ℝ³) := by
  simp [coe_defGrad_apply, ambientDefGrad_scaleSurface]

/-- For nonzero scaling `a ≠ 0`, transporting the codomain of `defGrad X (scaleSurface a x) ξ`
along `tangentPlaneScaleEquiv` recovers `a • defGrad X x ξ`. -/
theorem defGrad_scaleSurface {a : ℝ} (ha : a ≠ 0) (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    (tangentPlaneScaleEquiv ha x ξ).toLinearMap.comp (defGrad X (scaleSurface a x) ξ) =
      a • defGrad X x ξ := by
  ext1 v
  apply Subtype.ext
  change ((tangentPlaneScaleEquiv ha x ξ (defGrad X (scaleSurface a x) ξ v) :
      tangentPlane x ξ) : ℝ³) = (a • defGrad X x ξ v : ℝ³)
  rw [coe_tangentPlaneScaleEquiv_apply, coe_defGrad_scaleSurface_apply]

/-- Intrinsic formula for `defGrad X (scaleSurface a x) ξ` via
`(tangentPlaneScaleEquiv ha x ξ).symm`. -/
theorem defGrad_scaleSurface_eq {a : ℝ} (ha : a ≠ 0) (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    defGrad X (scaleSurface a x) ξ =
      (tangentPlaneScaleEquiv ha x ξ).symm.toLinearMap.comp (a • defGrad X x ξ) := by
  ext1 v
  apply Subtype.ext
  change (defGrad X (scaleSurface a x) ξ v : ℝ³) =
    (((tangentPlaneScaleEquiv ha x ξ).symm (a • defGrad X x ξ v) :
      tangentPlane (scaleSurface a x) ξ) : ℝ³)
  rw [coe_tangentPlaneScaleEquiv_symm_apply, coe_defGrad_scaleSurface_apply]
  rfl

/-- Scaling of the adjoint deformation gradient $\mathbf{f}^T \mapsto a\mathbf{f}^T$ via
`tangentPlaneScaleEquiv`. -/
theorem adjoint_defGrad_scaleSurface {a : ℝ} (ha : a ≠ 0) (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    (defGrad X (scaleSurface a x) ξ).adjoint =
      a • ((defGrad X x ξ).adjoint.comp (tangentPlaneScaleEquiv ha x ξ).toLinearMap) := by
  ext1 w
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [LinearMap.adjoint_inner_left, LinearMap.smul_apply, real_inner_smul_left,
    LinearMap.comp_apply, LinearMap.adjoint_inner_left, Submodule.coe_inner,
    Submodule.coe_inner, coe_defGrad_scaleSurface_apply, real_inner_smul_right]
  rfl

/-- Action of `(defGrad X (scaleSurface a x) ξ).adjoint` on transported vectors. -/
theorem adjoint_defGrad_scaleSurface_symm {a : ℝ} (ha : a ≠ 0) (X x : ℝ² → ℝ³) (ξ : ℝ²)
    (w : tangentPlane x ξ) :
    (defGrad X (scaleSurface a x) ξ).adjoint ((tangentPlaneScaleEquiv ha x ξ).symm w) =
      a • (defGrad X x ξ).adjoint w := by
  rw [adjoint_defGrad_scaleSurface ha]
  simp

/-- Scaling of the right Cauchy–Green operator $\mathbf{f}^T\mathbf{f} \mapsto a^2
\mathbf{f}^T\mathbf{f}$ for every `a : ℝ`. -/
theorem adjoint_defGrad_comp_defGrad_scaleSurface (a : ℝ) (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    (defGrad X (scaleSurface a x) ξ).adjoint.comp (defGrad X (scaleSurface a x) ξ) =
      a ^ 2 • ((defGrad X x ξ).adjoint.comp (defGrad X x ξ)) := by
  ext1 v
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.smul_apply,
    real_inner_smul_right, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    Submodule.coe_inner, Submodule.coe_inner, coe_defGrad_scaleSurface_apply,
    coe_defGrad_scaleSurface_apply, real_inner_smul_left, real_inner_smul_right]
  ring

/-- For every `a : ℝ`, the right stretch tensor scales by `|a|`:
$\mathbf{U}(a\mathbf{x}) = |a|\mathbf{U}(\mathbf{x})$. -/
theorem rightStretch_scaleSurface (a : ℝ) (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    rightStretch X (scaleSurface a x) ξ = |a| • rightStretch X x ξ := by
  symm
  rw [rightStretch_def X (scaleSurface a x) ξ]
  refine LinearMap.IsPositive.eq_operatorAbs (A := defGrad X (scaleSurface a x) ξ)
      ((isPositive_rightStretch X x ξ).smul_of_nonneg (abs_nonneg a)) ?_
  rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← sq, sq_abs, rightStretch_sq,
    adjoint_defGrad_comp_defGrad_scaleSurface]

/-- For positive scaling `0 < a`, the right stretch tensor scales linearly:
$\mathbf{U}(a\mathbf{x}) = a\mathbf{U}(\mathbf{x})$. -/
theorem rightStretch_scaleSurface_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    rightStretch X (scaleSurface a x) ξ = a • rightStretch X x ξ := by
  rw [rightStretch_scaleSurface, abs_of_pos ha]

/-- For positive scaling `0 < a`, the polar rotation factor `polarRotation` is invariant up to
`tangentPlaneScaleEquiv`. -/
theorem polarRotation_scaleSurface_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    (tangentPlaneScaleEquiv ha.ne' x ξ).toLinearMap.comp (polarRotation X (scaleSurface a x) ξ) =
      polarRotation X x ξ := by
  have hcomp :
      polarRotation X (scaleSurface a x) ξ =
        (tangentPlaneScaleEquiv ha.ne' x ξ).symm.toLinearMap.comp (polarRotation X x ξ) := by
    symm
    rw [polarRotation_def, polarRotation_def]
    refine (defGrad X (scaleSurface a x) ξ).eq_polarFactor ?_ ?_
    · rw [← rightStretch_def, ← polarRotation_def, rightStretch_scaleSurface_of_pos ha,
        LinearMap.comp_assoc, LinearMap.comp_smul, polarRotation_comp_rightStretch]
      exact (defGrad_scaleSurface_eq ha.ne' X x ξ).symm
    · intro v hv
      have hv0 : defGrad X (scaleSurface a x) ξ v = 0 := LinearMap.mem_ker.mp hv
      have hcoe : a • (defGrad X x ξ v : ℝ³) = 0 := by
        rw [← coe_defGrad_scaleSurface_apply a X x ξ v]
        exact congrArg Subtype.val hv0
      have hvx : v ∈ (defGrad X x ξ).ker := by
        rw [LinearMap.mem_ker]
        exact Subtype.ext ((smul_eq_zero_iff_right ha.ne').mp hcoe)
      have hr0 : (defGrad X x ξ).polarFactor v = 0 :=
        (defGrad X x ξ).polarFactor_apply_of_mem_ker hvx
      simp [hr0]
  ext1 v
  rw [LinearMap.comp_apply, hcomp]
  change (tangentPlaneScaleEquiv ha.ne' x ξ)
      ((tangentPlaneScaleEquiv ha.ne' x ξ).symm (polarRotation X x ξ v)) =
    polarRotation X x ξ v
  exact (tangentPlaneScaleEquiv ha.ne' x ξ).apply_symm_apply _

/-- Intrinsic equation `polarRotation X (scaleSurface a x) ξ = (tangentPlaneScaleEquiv ...).symm
∘ₗ polarRotation X x ξ` for `0 < a`. -/
theorem polarRotation_scaleSurface_eq_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    polarRotation X (scaleSurface a x) ξ =
      (tangentPlaneScaleEquiv ha.ne' x ξ).symm.toLinearMap.comp (polarRotation X x ξ) := by
  ext1 v
  apply (tangentPlaneScaleEquiv ha.ne' x ξ).injective
  simpa using LinearMap.congr_fun (polarRotation_scaleSurface_of_pos ha X x ξ) v

/-- For positive scaling `0 < a`, the ambient action of `polarRotation` on any `v : tangentPlane
X ξ` is completely invariant: $(\mathbf{r}_{a\mathbf{x}} \mathbf{v} : \mathbb{R}^3) =
(\mathbf{r}_{\mathbf{x}} \mathbf{v} : \mathbb{R}^3)$. -/
@[simp]
theorem coe_polarRotation_scaleSurface_apply_of_pos {a : ℝ} (ha : 0 < a)
    (X x : ℝ² → ℝ³) (ξ : ℝ²) (v : tangentPlane X ξ) :
    (polarRotation X (scaleSurface a x) ξ v : ℝ³) = (polarRotation X x ξ v : ℝ³) := by
  have h := congrArg Subtype.val
    (LinearMap.congr_fun (polarRotation_scaleSurface_of_pos ha X x ξ) v)
  simpa using h

/-- Adjoint polar rotation factorization under positive scaling `0 < a`. -/
theorem adjoint_polarRotation_scaleSurface_comp_of_pos {a : ℝ} (ha : 0 < a)
    (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    (polarRotation X (scaleSurface a x) ξ).adjoint =
      (polarRotation X x ξ).adjoint.comp (tangentPlaneScaleEquiv ha.ne' x ξ).toLinearMap := by
  rw [polarRotation_scaleSurface_eq_of_pos ha, LinearMap.adjoint_comp,
    adjoint_tangentPlaneScaleEquiv_symm]

/-- For positive scaling `0 < a`, `(polarRotation X (scaleSurface a x) ξ).adjoint` agrees with
`(polarRotation X x ξ).adjoint` on ambiently equal tangent vectors. -/
theorem adjoint_polarRotation_scaleSurface_of_pos {a : ℝ} (ha : 0 < a)
    (X x : ℝ² → ℝ³) (ξ : ℝ²) (w : tangentPlane x ξ) :
    (polarRotation X (scaleSurface a x) ξ).adjoint
        ((tangentPlaneScaleEquiv ha.ne' x ξ).symm w) =
      (polarRotation X x ξ).adjoint w := by
  rw [adjoint_polarRotation_scaleSurface_comp_of_pos ha]
  simp

/-- Forward transport form of `adjoint_polarRotation_scaleSurface_of_pos`. -/
theorem adjoint_polarRotation_scaleSurface_apply_of_pos {a : ℝ} (ha : 0 < a)
    (X x : ℝ² → ℝ³) (ξ : ℝ²) (w : tangentPlane (scaleSurface a x) ξ) :
    (polarRotation X (scaleSurface a x) ξ).adjoint w =
      (polarRotation X x ξ).adjoint (tangentPlaneScaleEquiv ha.ne' x ξ w) := by
  rw [adjoint_polarRotation_scaleSurface_comp_of_pos ha]
  rfl

/-- For positive scaling `0 < a`, the pulled-back projected normal derivatives
$\mathbf{r}^T \mathbf{n}_{,\beta}$ are invariant. -/
theorem adjoint_polarRotation_orthogonalProjectionOnto_unitNormalDeriv_scaleSurface_of_pos
    {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³) (ξ : ℝ²) (β : Fin 2) :
    (polarRotation X (scaleSurface a x) ξ).adjoint
        ((tangentPlane (scaleSurface a x) ξ).orthogonalProjectionOnto
          (unitNormalDeriv (scaleSurface a x) ξ β)) =
      (polarRotation X x ξ).adjoint
        ((tangentPlane x ξ).orthogonalProjectionOnto (unitNormalDeriv x ξ β)) := by
  rw [adjoint_polarRotation_scaleSurface_apply_of_pos ha, unitNormalDeriv_scaleSurface ha.ne',
    tangentPlaneScaleEquiv_orthogonalProjectionOnto ha.ne']

/-- **Right polar decomposition under positive mid-surface scaling:**
$a \mathbf{f} = \mathbf{r} \cdot (a \mathbf{U})$ for $0 < a$, where the polar rotation agrees with
`polarRotation X x ξ` up to `tangentPlaneScaleEquiv` and the right stretch scales to
$a\,\mathbf{U}$. -/
theorem polar_decomp_scaleSurface_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    defGrad X (scaleSurface a x) ξ =
        (polarRotation X (scaleSurface a x) ξ).comp (a • rightStretch X x ξ) ∧
      (tangentPlaneScaleEquiv ha.ne' x ξ).toLinearMap.comp
          (polarRotation X (scaleSurface a x) ξ) = polarRotation X x ξ ∧
      rightStretch X (scaleSurface a x) ξ = a • rightStretch X x ξ :=
  ⟨by rw [← rightStretch_scaleSurface_of_pos ha, polarRotation_comp_rightStretch],
    polarRotation_scaleSurface_of_pos ha X x ξ,
    rightStretch_scaleSurface_of_pos ha X x ξ⟩

/-- Under positive scaling `0 < a` at a regular pair `(X, x)`, `polarRotationIsometry` factors
through `tangentPlaneScaleEquiv`. -/
theorem polarRotationIsometry_scaleSurface_of_pos {a : ℝ} (ha : 0 < a)
    {X x : ℝ² → ℝ³} {ξ : ℝ²}
    (hX : ParametricSurface.normalCross X ξ ≠ 0)
    (hx : ParametricSurface.normalCross x ξ ≠ 0) :
    polarRotationIsometry hX ((normalCross_scaleSurface_ne_zero_iff ha.ne' x ξ).mpr hx) =
      (polarRotationIsometry hX hx).trans (tangentPlaneScaleEquiv ha.ne' x ξ).symm := by
  ext1 v
  apply Subtype.ext
  change (polarRotationIsometry hX
      ((normalCross_scaleSurface_ne_zero_iff ha.ne' x ξ).mpr hx) v : ℝ³) =
    (((tangentPlaneScaleEquiv ha.ne' x ξ).symm (polarRotationIsometry hX hx v) :
      tangentPlane (scaleSurface a x) ξ) : ℝ³)
  simp [ha]

end DefGradAndPolarScaling

/-! ### Stretch norm and curvature pullback scaling laws -/

section StretchNormAndPullbackScaling

/-- For every `a : ℝ`, the stretch Frobenius norm scales by `|a|`:
$|\mathbf{U}(a\mathbf{x})| = |a| |\mathbf{U}(\mathbf{x})|$. -/
theorem stretchNorm_scaleSurface (a : ℝ) (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    stretchNorm X (scaleSurface a x) ξ = |a| * stretchNorm X x ξ := by
  rw [stretchNorm_def, stretchNorm_def, rightStretch_scaleSurface, map_smul_eq_mul,
    Real.norm_eq_abs, abs_abs]

/-- For positive scaling `0 < a`, the stretch Frobenius norm scales linearly:
$|\mathbf{U}(a\mathbf{x})| = a |\mathbf{U}(\mathbf{x})|$. -/
theorem stretchNorm_scaleSurface_of_pos {a : ℝ} (ha : 0 < a) (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    stretchNorm X (scaleSurface a x) ξ = a * stretchNorm X x ξ := by
  rw [stretchNorm_scaleSurface, abs_of_pos ha]

/-- For every `a : ℝ`, $\mathrm{tr}(\mathbf{f}^T\mathbf{f})$ scales by $a^2$. -/
theorem trace_adjoint_defGrad_comp_defGrad_scaleSurface (a : ℝ) (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    LinearMap.trace ℝ (tangentPlane X ξ)
        ((defGrad X (scaleSurface a x) ξ).adjoint.comp (defGrad X (scaleSurface a x) ξ)) =
      a ^ 2 * LinearMap.trace ℝ (tangentPlane X ξ)
        ((defGrad X x ξ).adjoint.comp (defGrad X x ξ)) := by
  rw [adjoint_defGrad_comp_defGrad_scaleSurface, map_smul, smul_eq_mul]

/-- For nonzero scaling `a ≠ 0`, the quadratic curvature pullback transforms as
$\mathbf{f}^T \mathbf{b} \mathbf{f} \mapsto a (\mathbf{f}^T \mathbf{b} \mathbf{f})$. -/
theorem pullback_curvature_defGrad_scaleSurface {a : ℝ} (ha : a ≠ 0)
    (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    (defGrad X (scaleSurface a x) ξ).adjoint.comp
        ((curvatureTensor (scaleSurface a x) ξ).comp (defGrad X (scaleSurface a x) ξ)) =
      a • ((defGrad X x ξ).adjoint.comp ((curvatureTensor x ξ).comp (defGrad X x ξ))) := by
  ext1 v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  have h1 : defGrad X (scaleSurface a x) ξ v =
      (tangentPlaneScaleEquiv ha x ξ).symm (a • defGrad X x ξ v) := by
    rw [defGrad_scaleSurface_eq ha]; rfl
  rw [h1, map_smul, map_smul, curvatureTensor_scaleSurface_symm_apply_eq ha, map_smul,
    adjoint_defGrad_scaleSurface_symm ha, map_smul, smul_smul, smul_smul,
    mul_inv_cancel_right₀ ha]

/-- For positive scaling `0 < a`, the polar curvature pullback is exactly invariant:
$\mathbf{r}^T \mathbf{b} \mathbf{f} \mapsto \mathbf{r}^T \mathbf{b} \mathbf{f}$. -/
theorem pullback_curvature_polarRotation_scaleSurface_of_pos {a : ℝ} (ha : 0 < a)
    (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    (polarRotation X (scaleSurface a x) ξ).adjoint.comp
        ((curvatureTensor (scaleSurface a x) ξ).comp (defGrad X (scaleSurface a x) ξ)) =
      (polarRotation X x ξ).adjoint.comp ((curvatureTensor x ξ).comp (defGrad X x ξ)) := by
  ext1 v
  simp only [LinearMap.comp_apply]
  have h1 : defGrad X (scaleSurface a x) ξ v =
      (tangentPlaneScaleEquiv ha.ne' x ξ).symm (a • defGrad X x ξ v) := by
    rw [defGrad_scaleSurface_eq ha.ne']; rfl
  rw [h1, map_smul, map_smul, curvatureTensor_scaleSurface_symm_apply_eq ha.ne', map_smul,
    adjoint_polarRotation_scaleSurface_of_pos ha, map_smul, smul_smul, mul_inv_cancel₀ ha.ne',
    one_smul]

/-- Ambient component scaling $\langle \mathbf{e}_\alpha, \mathbf{n}_{,\beta}\rangle \mapsto
a \langle \mathbf{e}_\alpha, \mathbf{n}_{,\beta}\rangle$ for `a ≠ 0`. -/
theorem inner_paramTangent_unitNormalDeriv_scaleSurface {a : ℝ} (ha : a ≠ 0)
    (x : ℝ² → ℝ³) (ξ : ℝ²) (α β : Fin 2) :
    ⟪ParametricSurface.paramTangent (scaleSurface a x) ξ α,
        unitNormalDeriv (scaleSurface a x) ξ β⟫_ℝ =
      a * ⟪ParametricSurface.paramTangent x ξ α, unitNormalDeriv x ξ β⟫_ℝ := by
  rw [paramTangent_scaleSurface, unitNormalDeriv_scaleSurface ha, real_inner_smul_left]

/-- For positive scaling `0 < a`, the stretch-normalized quadratic curvature pullback
$|\mathbf{U}|^{-1} \mathbf{f}^T \mathbf{b} \mathbf{f}$ is invariant. -/
theorem inv_stretchNorm_smul_pullback_curvature_defGrad_scaleSurface_of_pos {a : ℝ} (ha : 0 < a)
    (X x : ℝ² → ℝ³) (ξ : ℝ²) :
    (stretchNorm X (scaleSurface a x) ξ)⁻¹ •
        ((defGrad X (scaleSurface a x) ξ).adjoint.comp
          ((curvatureTensor (scaleSurface a x) ξ).comp (defGrad X (scaleSurface a x) ξ))) =
      (stretchNorm X x ξ)⁻¹ •
        ((defGrad X x ξ).adjoint.comp ((curvatureTensor x ξ).comp (defGrad X x ξ))) := by
  rw [stretchNorm_scaleSurface_of_pos ha, pullback_curvature_defGrad_scaleSurface ha.ne',
    smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ ha.ne', one_mul]

end StretchNormAndPullbackScaling

/-! ### Concrete scaled curved-shell witnesses -/

section Witnesses

/-- Scaling the parabolic cylinder by `0 < a` relative to the flat plane at `(1, 0)` multiplies
the stretch norm `√3` by `a`. -/
theorem stretchNorm_flatPlane_scaleSurface_parabolicCylinder_one_zero {a : ℝ} (ha : 0 < a) :
    stretchNorm ParametricSurface.flatPlaneParam
        (scaleSurface a ParametricSurface.parabolicCylinderParam) (toLp 2 ![1, 0]) =
      a * √3 := by
  rw [stretchNorm_scaleSurface_of_pos ha, stretchNorm_flatPlane_parabolicCylinder_one_zero]

/-- For any nonzero scaling `a ≠ 0`, the scaled parabolic cylinder still has a nonzero intrinsic
curvature tensor at the origin. -/
theorem curvatureTensor_scaleSurface_parabolicCylinderParam_zero_ne_zero {a : ℝ} (ha : a ≠ 0) :
    curvatureTensor (scaleSurface a ParametricSurface.parabolicCylinderParam) 0 ≠ 0 := by
  intro hzero
  have hconj := curvatureTensor_scaleSurface ha ParametricSurface.parabolicCylinderParam 0
  rw [hzero, LinearMap.zero_comp, LinearMap.comp_zero] at hconj
  have hzero' : curvatureTensor ParametricSurface.parabolicCylinderParam 0 = 0 := by
    simpa [ha] using congrArg (a • ·) hconj.symm
  exact curvatureTensor_parabolicCylinderParam_zero_ne_zero hzero'

/-- Non-degenerate scaling witness for the quadratic pullback `fᵀ b f`: deforming the flat plane
into the `a`-scaled parabolic cylinder at `0` scales the `(0, 0)`-component of `fᵀ b f` linearly
from `-1` to `-a`. -/
theorem pullback_curvature_defGrad_flatPlane_scaleSurface_parabolicCylinder_zero
    {a : ℝ} (ha : a ≠ 0) :
    ⟪tangentBasisVec ParametricSurface.flatPlaneParam 0 0,
        ((defGrad ParametricSurface.flatPlaneParam
            (scaleSurface a ParametricSurface.parabolicCylinderParam) 0).adjoint.comp
          ((curvatureTensor (scaleSurface a ParametricSurface.parabolicCylinderParam) 0).comp
            (defGrad ParametricSurface.flatPlaneParam
              (scaleSurface a ParametricSurface.parabolicCylinderParam) 0)))
          (tangentBasisVec ParametricSurface.flatPlaneParam 0 0)⟫_ℝ = -a := by
  have hX : ParametricSurface.normalCross ParametricSurface.flatPlaneParam 0 ≠ 0 := by
    rw [← ParametricSurface.areaElement_ne_zero_iff, ParametricSurface.areaElement_flatPlaneParam]
    exact one_ne_zero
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
    rw [unitNormalDeriv_def]
    exact hcomp.unique ParametricSurface.hasDerivAt_unitNormal_parabolicCylinderParam_zero
  have ht0 : ParametricSurface.paramTangent ParametricSurface.parabolicCylinderParam 0 0 =
      toLp 2 ![1, 0, 0] := by
    let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
    let e0 : ℝ³ := EuclideanSpace.single 0 1
    let e1 : ℝ³ := EuclideanSpace.single 1 1
    let e2 : ℝ³ := EuclideanSpace.single 2 1
    have hfun : ParametricSurface.parabolicCylinderParam = fun p ↦
        P0 p • e0 + P1 p • e1 + ((1 / 2 : ℝ) * (P0 p * P0 p)) • e2 := by
      funext p; ext k; fin_cases k <;>
        simp [ParametricSurface.parabolicCylinderParam_def, P0, P1, e0, e1, e2, sq]
    have h0 := (P0.hasFDerivAt (x := 0)).smul_const e0
    have h1 := (P1.hasFDerivAt (x := 0)).smul_const e1
    have hq0 := (((P0.hasFDerivAt (x := 0)).fun_mul (P0.hasFDerivAt (x := 0))).const_mul
      (1 / 2 : ℝ)).smul_const e2
    rw [ParametricSurface.paramTangent_def, hfun, ((h0.fun_add h1).fun_add hq0).fderiv]
    ext k; fin_cases k <;> simp [P0, P1, e0, e1, e2]
  rw [pullback_curvature_defGrad_scaleSurface ha, LinearMap.smul_apply, real_inner_smul_right,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    defGrad_tangentBasisVec hX, Submodule.coe_inner, curvatureTensor_tangentBasisVec hσ hnc,
    coe_tangentBasisVec, hderiv, ht0]
  have hdot : ⟪(toLp 2 ![1, 0, 0] : ℝ³), toLp 2 ![-1, 0, 0]⟫_ℝ = -1 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  rw [hdot, mul_neg_one]

end Witnesses

end Papers.arxiv_2403_00779

end
