module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chengchang Liu, Luo Luo, John C. S. Lui, "An Enhanced Levenberg--Marquardt Method via Gram
Reduction", arXiv:2412.08561 (v1), https://arxiv.org/abs/2412.08561. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Calculus and Jacobian Bridge for Nonlinear Equations on Euclidean Space

This module sets up the analytic foundation for solving nonlinear systems `F(x) = 0` on
`EuclideanSpace ℝ (Fin d)` via the nonlinear least-squares objective `φ(x) = (1 / 2) ‖F(x)‖²`.
The Jacobian matrix `jacobian F x : Matrix (Fin d) (Fin d) ℝ` is defined directly from the
Fréchet derivative `fderiv ℝ F x` via the canonical star-algebra equivalence
`Matrix.toEuclideanCLM`, so that its spectral norm `‖jacobian F x‖` (under
`Matrix.Norms.L2Operator`) coincides with the operator norm `‖fderiv ℝ F x‖` and its transpose
yields the gradient of `φ`.

## Main declarations

- **Jacobian matrix**: `Papers.arxiv_2412_08561.jacobian`,
  `Papers.arxiv_2412_08561.jacobian_def`,
  `Papers.arxiv_2412_08561.toEuclideanCLM_jacobian`,
  `Papers.arxiv_2412_08561.toEuclideanLin_jacobian`,
  `Papers.arxiv_2412_08561.toEuclideanLin_jacobian_apply`,
  `Papers.arxiv_2412_08561.norm_jacobian`, `Papers.arxiv_2412_08561.norm_jacobian_sub`,
  `Papers.arxiv_2412_08561.jacobian_eq_of_hasFDerivAt`,
  `Papers.arxiv_2412_08561.jacobian_affine`, `Papers.arxiv_2412_08561.jacobian_apply`.
- **Nonlinear least-squares objective**: `Papers.arxiv_2412_08561.phi`,
  `Papers.arxiv_2412_08561.phi_def`, `Papers.arxiv_2412_08561.phi_nonneg`,
  `Papers.arxiv_2412_08561.phi_eq_zero_iff`, `Papers.arxiv_2412_08561.hasGradientAt_phi`,
  `Papers.arxiv_2412_08561.gradient_phi`.
- **Approximate stationarity**: `Papers.arxiv_2412_08561.IsEpsStationary`,
  `Papers.arxiv_2412_08561.isEpsStationary_def`,
  `Papers.arxiv_2412_08561.isEpsStationary_iff`,
  `Papers.arxiv_2412_08561.isEpsStationary_iff_norm_gradient`.
- **Bounded Lipschitz Jacobian & descent inequalities**:
  `Papers.arxiv_2412_08561.HasBoundedLipJacobian`,
  `Papers.arxiv_2412_08561.hasBoundedLipJacobian_def`,
  `Papers.arxiv_2412_08561.hasBoundedLipJacobian_iff`,
  `Papers.arxiv_2412_08561.HasBoundedLipJacobian.differentiable`,
  `Papers.arxiv_2412_08561.HasBoundedLipJacobian.L₁_nonneg`,
  `Papers.arxiv_2412_08561.HasBoundedLipJacobian.L₂_nonneg`,
  `Papers.arxiv_2412_08561.HasBoundedLipJacobian.norm_jacobian_le`,
  `Papers.arxiv_2412_08561.HasBoundedLipJacobian.norm_jacobian_sub_le`,
  `Papers.arxiv_2412_08561.HasBoundedLipJacobian.continuous_fderiv`,
  `Papers.arxiv_2412_08561.HasBoundedLipJacobian.norm_sub_le`,
  `Papers.arxiv_2412_08561.HasBoundedLipJacobian.norm_sub_sub_jacobian_le`.
- **Cubic growth & affine inhabitation**: `Papers.arxiv_2412_08561.HasCubicGrowth`,
  `Papers.arxiv_2412_08561.hasCubicGrowth_def`,
  `Papers.arxiv_2412_08561.hasCubicGrowth_iff`,
  `Papers.arxiv_2412_08561.HasCubicGrowth.M_pos`,
  `Papers.arxiv_2412_08561.HasCubicGrowth.bound`,
  `Papers.arxiv_2412_08561.hasBoundedLipJacobian_affine`,
  `Papers.arxiv_2412_08561.hasCubicGrowth_affine`.

## Source correspondence

Formalizes the analytic setup, definitions, assumptions, and smoothness bounds from
`main.tex` (`arXiv:2412.08561v1`):
- Eq. (2) (`main.tex:166`): `Papers.arxiv_2412_08561.phi`, `gradient_phi`.
- Definition 1 (`main.tex:279-281`): `Papers.arxiv_2412_08561.IsEpsStationary`.
- Assumption 2 (`main.tex:283-291`): `Papers.arxiv_2412_08561.HasBoundedLipJacobian`.
- Proposition 3 / Eq. (9) (`main.tex:292-301`): `HasBoundedLipJacobian.norm_sub_le`,
  `HasBoundedLipJacobian.norm_sub_sub_jacobian_le`.
- Assumption 7 (`main.tex:409-417`): `Papers.arxiv_2412_08561.HasCubicGrowth`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2412_08561

variable {d : ℕ}

section Jacobian

/-- The Jacobian matrix of a map `F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` at `x`,
defined as the matrix corresponding to the Fréchet derivative `fderiv ℝ F x` under the canonical
identification `Matrix.toEuclideanCLM`. -/
noncomputable def jacobian
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ F x)

/-- Definitional unfolding of `jacobian`. -/
lemma jacobian_def
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    jacobian F x = (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ F x) := rfl

/-- The continuous linear map associated with `jacobian F x` is `fderiv ℝ F x`. -/
@[simp]
lemma toEuclideanCLM_jacobian
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobian F x) = fderiv ℝ F x :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply (fderiv ℝ F x)

/-- The Euclidean linear map of `jacobian F x` equals the underlying linear map of
`fderiv ℝ F x`. -/
lemma toEuclideanLin_jacobian
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (jacobian F x).toEuclideanLin = (fderiv ℝ F x).toLinearMap := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ), toEuclideanCLM_jacobian]

/-- Applying `jacobian F x` as a Euclidean linear map to `v` agrees with `fderiv ℝ F x v`. -/
@[simp]
lemma toEuclideanLin_jacobian_apply
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x v : EuclideanSpace ℝ (Fin d)) :
    (jacobian F x).toEuclideanLin v = fderiv ℝ F x v := by
  rw [toEuclideanLin_jacobian]
  rfl

/-- The spectral norm of `jacobian F x` equals the operator norm of `fderiv ℝ F x`. -/
lemma norm_jacobian
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖jacobian F x‖ = ‖fderiv ℝ F x‖ := by
  rw [Matrix.cstar_norm_def, toEuclideanCLM_jacobian]

/-- The spectral norm of `jacobian F x - jacobian F y` equals the operator norm of
`fderiv ℝ F x - fderiv ℝ F y`. -/
lemma norm_jacobian_sub
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖jacobian F x - jacobian F y‖ = ‖fderiv ℝ F x - fderiv ℝ F y‖ := by
  rw [Matrix.cstar_norm_def, map_sub, toEuclideanCLM_jacobian, toEuclideanCLM_jacobian]

/-- If `F` has Fréchet derivative `L` at `x` whose underlying linear map is `A.toEuclideanLin`,
then `jacobian F x = A`. -/
lemma jacobian_eq_of_hasFDerivAt
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {A : Matrix (Fin d) (Fin d) ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hF : HasFDerivAt F L x) (hLA : L.toLinearMap = A.toEuclideanLin) :
    jacobian F x = A := by
  have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobian F x) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
    rw [toEuclideanCLM_jacobian, hF.fderiv]
    ext1 v
    change L.toLinearMap v = (Matrix.toEuclideanCLM (𝕜 := ℝ) A).toLinearMap v
    rw [hLA, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective hclm

/-- The Jacobian matrix of an affine map `y ↦ A.toEuclideanLin y + b` at any point `x` is `A`. -/
@[simp]
lemma jacobian_affine (A : Matrix (Fin d) (Fin d) ℝ) (b x : EuclideanSpace ℝ (Fin d)) :
    jacobian (fun y ↦ A.toEuclideanLin y + b) x = A := by
  have hL : HasFDerivAt (fun y ↦ A.toEuclideanLin y + b)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x := by
    have hfun : (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A y + b) =
        fun y ↦ A.toEuclideanLin y + b := by
      ext y i
      rfl
    rw [← hfun]
    exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt (x := x)).add_const b
  exact jacobian_eq_of_hasFDerivAt hL (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A)

/-- Entrywise formula for `jacobian F x`: entry `(i, j)` is the `i`-th coordinate of the
directional derivative of `F` at `x` along the `j`-th standard basis vector. -/
lemma jacobian_apply
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    jacobian F x i j = (fderiv ℝ F x (EuclideanSpace.basisFun (Fin d) ℝ j)).ofLp i := by
  have h := congr_arg WithLp.ofLp
    (toEuclideanLin_jacobian_apply F x (EuclideanSpace.basisFun (Fin d) ℝ j))
  have hi := congr_fun h i
  rw [← hi]
  symm
  change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobian F x))
    (EuclideanSpace.basisFun (Fin d) ℝ j)).ofLp i = jacobian F x i j
  rw [Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]

end Jacobian

section Objective

/-- The nonlinear least-squares objective `φ(x) = (1 / 2) * ‖F x‖²` associated with the system
`F(x) = 0`. -/
noncomputable def phi
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖F x‖ ^ 2

/-- Definitional unfolding of `phi`. -/
lemma phi_def
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    phi F x = (1 / 2 : ℝ) * ‖F x‖ ^ 2 := rfl

/-- The nonlinear least-squares objective `phi F x` is nonnegative. -/
lemma phi_nonneg
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ phi F x := by
  rw [phi_def]
  positivity

/-- The nonlinear least-squares objective `phi F x` vanishes if and only if `F x = 0`. -/
@[simp]
lemma phi_eq_zero_iff
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    phi F x = 0 ↔ F x = 0 := by
  rw [phi_def, mul_eq_zero]
  simp

/-- If `F` is Fréchet-differentiable at `x`, then `phi F` has gradient
`(jacobian F x)ᵀ.toEuclideanLin (F x)` at `x`. -/
theorem hasGradientAt_phi
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) :
    HasGradientAt (phi F) ((jacobian F x)ᵀ.toEuclideanLin (F x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hnorm : HasFDerivAt (fun y ↦ ‖F y‖ ^ 2)
      (2 • (innerSL ℝ (F x)).comp (fderiv ℝ F x)) x :=
    hF.hasFDerivAt.norm_sq
  have hphi : HasFDerivAt (phi F)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (F x)).comp (fderiv ℝ F x))) x :=
    hnorm.const_mul (1 / 2 : ℝ)
  refine hphi.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hhalf : (1 / 2 : ℝ) * (2 * ⟪F x, fderiv ℝ F x v⟫) = ⟪F x, fderiv ℝ F x v⟫ := by
    ring
  rw [hhalf, ← toEuclideanLin_jacobian_apply]
  have hadj := LinearMap.adjoint_inner_left (jacobian F x).toEuclideanLin v (F x)
  have hct : (jacobian F x)ᵀ.toEuclideanLin = (jacobian F x).toEuclideanLin.adjoint := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint (jacobian F x)
  rw [hct, hadj]

/-- If `F` is Fréchet-differentiable at `x`, then the gradient of `phi F` at `x` is
`(jacobian F x)ᵀ.toEuclideanLin (F x)`. -/
theorem gradient_phi
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) :
    gradient (phi F) x = (jacobian F x)ᵀ.toEuclideanLin (F x) :=
  (hasGradientAt_phi hF).gradient

end Objective

section Stationarity

/-- A point `x` is an `eps`-stationary point of the nonlinear least-squares objective associated
with `F` if `‖(jacobian F x)ᵀ.toEuclideanLin (F x)‖ ≤ eps`. -/
def IsEpsStationary
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (eps : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖(jacobian F x)ᵀ.toEuclideanLin (F x)‖ ≤ eps

/-- Definitional unfolding of `IsEpsStationary`. -/
lemma isEpsStationary_def
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (eps : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsEpsStationary F eps x = (‖(jacobian F x)ᵀ.toEuclideanLin (F x)‖ ≤ eps) := rfl

@[simp, grind =]
lemma isEpsStationary_iff
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (eps : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsEpsStationary F eps x ↔ ‖(jacobian F x)ᵀ.toEuclideanLin (F x)‖ ≤ eps := Iff.rfl

/-- At any point where `F` is Fréchet-differentiable, `x` is `eps`-stationary if and only if
`‖gradient (phi F) x‖ ≤ eps`. -/
lemma isEpsStationary_iff_norm_gradient
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {eps : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) :
    IsEpsStationary F eps x ↔ ‖gradient (phi F) x‖ ≤ eps := by
  rw [isEpsStationary_iff, gradient_phi hF]

end Stationarity

section BoundedLipJacobian

/-- `F` has a bounded and Lipschitz-continuous Jacobian with constants `L₁, L₂ ≥ 0`: `F` is
everywhere Fréchet-differentiable, `‖jacobian F x‖ ≤ L₁` for all `x`, and
`‖jacobian F x - jacobian F y‖ ≤ L₂ * ‖x - y‖` for all `x, y`. -/
def HasBoundedLipJacobian
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L₁ L₂ : ℝ) : Prop :=
  Differentiable ℝ F ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧
    (∀ x, ‖jacobian F x‖ ≤ L₁) ∧
    (∀ x y, ‖jacobian F x - jacobian F y‖ ≤ L₂ * ‖x - y‖)

/-- Definitional unfolding of `HasBoundedLipJacobian`. -/
lemma hasBoundedLipJacobian_def
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L₁ L₂ : ℝ) :
    HasBoundedLipJacobian F L₁ L₂ =
      (Differentiable ℝ F ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧
        (∀ x, ‖jacobian F x‖ ≤ L₁) ∧
        (∀ x y, ‖jacobian F x - jacobian F y‖ ≤ L₂ * ‖x - y‖)) := rfl

@[simp, grind =]
lemma hasBoundedLipJacobian_iff
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L₁ L₂ : ℝ) :
    HasBoundedLipJacobian F L₁ L₂ ↔
      Differentiable ℝ F ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧
        (∀ x, ‖jacobian F x‖ ≤ L₁) ∧
        (∀ x y, ‖jacobian F x - jacobian F y‖ ≤ L₂ * ‖x - y‖) := Iff.rfl

namespace HasBoundedLipJacobian

variable {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ : ℝ}

/-- A map with bounded Lipschitz Jacobian is everywhere Fréchet-differentiable. -/
lemma differentiable (h : HasBoundedLipJacobian F L₁ L₂) : Differentiable ℝ F :=
  h.1

/-- The Jacobian norm bound constant `L₁` is nonnegative. -/
lemma L₁_nonneg (h : HasBoundedLipJacobian F L₁ L₂) : 0 ≤ L₁ :=
  h.2.1

/-- The Jacobian Lipschitz constant `L₂` is nonnegative. -/
lemma L₂_nonneg (h : HasBoundedLipJacobian F L₁ L₂) : 0 ≤ L₂ :=
  h.2.2.1

/-- Uniform spectral-norm bound on `jacobian F x`. -/
lemma norm_jacobian_le (h : HasBoundedLipJacobian F L₁ L₂)
    (x : EuclideanSpace ℝ (Fin d)) : ‖jacobian F x‖ ≤ L₁ :=
  h.2.2.2.1 x

/-- Spectral-norm Lipschitz bound on `jacobian F`. -/
lemma norm_jacobian_sub_le (h : HasBoundedLipJacobian F L₁ L₂)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖jacobian F x - jacobian F y‖ ≤ L₂ * ‖x - y‖ :=
  h.2.2.2.2 x y

/-- The Fréchet derivative `fderiv ℝ F` of a map with bounded Lipschitz Jacobian is continuous. -/
lemma continuous_fderiv (h : HasBoundedLipJacobian F L₁ L₂) :
    Continuous (fderiv ℝ F) := by
  have hlip : LipschitzWith ⟨L₂, h.L₂_nonneg⟩ (fderiv ℝ F) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← norm_jacobian_sub]
    exact h.norm_jacobian_sub_le x y
  exact hlip.continuous

/-- First-order Lipschitz bound: if `F` has bounded Lipschitz Jacobian with constants `(L₁, L₂)`,
then `‖F x - F y‖ ≤ L₁ * ‖x - y‖` for all `x, y`. -/
theorem norm_sub_le (h : HasBoundedLipJacobian F L₁ L₂)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖F x - F y‖ ≤ L₁ * ‖x - y‖ := by
  refine Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ h.differentiable z) ?_ convex_univ (Set.mem_univ y) (Set.mem_univ x)
  intro z _
  rw [← norm_jacobian]
  exact h.norm_jacobian_le z

/-- Second-order Taylor remainder bound: if `F` has bounded Lipschitz Jacobian with constants
`(L₁, L₂)`, then `‖F x - F y - (jacobian F y).toEuclideanLin (x - y)‖ ≤ (L₂ / 2) * ‖x - y‖²`
for all `x, y`. -/
theorem norm_sub_sub_jacobian_le (h : HasBoundedLipJacobian F L₁ L₂)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖F x - F y - (jacobian F y).toEuclideanLin (x - y)‖ ≤ (L₂ / 2) * ‖x - y‖ ^ 2 := by
  let v : EuclideanSpace ℝ (Fin d) := x - y
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ y + t • v
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ F (γ t) - t • fderiv ℝ F y v
  let g' : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (fderiv ℝ F (γ t) - fderiv ℝ F y) v
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) t :=
      (hasDerivAt_id t).smul_const v
    rw [one_smul] at h1
    exact h1.const_add y
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦ by
    have hFγ : HasDerivAt (fun s ↦ F (γ s)) (fderiv ℝ F (γ t) v) t :=
      (h.differentiable (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hlin : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ F y v) (fderiv ℝ F y v) t := by
      have h1 := (hasDerivAt_id t).smul_const (fderiv ℝ F y v)
      rwa [one_smul] at h1
    exact hFγ.sub hlin
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hg'_cont : Continuous g' := by
    have hsub : Continuous (fun t : ℝ ↦ fderiv ℝ F (γ t) - fderiv ℝ F y) :=
      (h.continuous_fderiv.comp hγ_cont).sub continuous_const
    exact hsub.clm_apply continuous_const
  have hint : IntervalIntegrable g' MeasureTheory.volume 0 1 :=
    hg'_cont.intervalIntegrable 0 1
  have hftc : ∫ t in (0 : ℝ)..1, g' t = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint
  have hsub_eq : F x - F y - (jacobian F y).toEuclideanLin (x - y) = g 1 - g 0 := by
    have hy1 : γ 1 = x := by simp [γ, v]
    have hy0 : γ 0 = y := by simp [γ]
    rw [toEuclideanLin_jacobian_apply]
    simp only [g, hy1, hy0, one_smul, zero_smul, sub_zero]
    abel
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g' t‖ ≤ (L₂ * ‖v‖ ^ 2) * t := fun t ht ↦ by
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have hγy : γ t - y = t • v := by simp [γ]
    calc ‖g' t‖
        ≤ ‖fderiv ℝ F (γ t) - fderiv ℝ F y‖ * ‖v‖ :=
          (fderiv ℝ F (γ t) - fderiv ℝ F y).le_opNorm v
      _ = ‖jacobian F (γ t) - jacobian F y‖ * ‖v‖ := by
          rw [norm_jacobian_sub]
      _ ≤ (L₂ * ‖γ t - y‖) * ‖v‖ := by
          gcongr
          exact h.norm_jacobian_sub_le (γ t) y
      _ = (L₂ * (t * ‖v‖)) * ‖v‖ := by
          rw [hγy, norm_smul, Real.norm_of_nonneg ht0]
      _ = (L₂ * ‖v‖ ^ 2) * t := by ring
  have hmono :
      ‖∫ t in (0 : ℝ)..1, g' t‖ ≤ ∫ t in (0 : ℝ)..1, (L₂ * ‖v‖ ^ 2) * t := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall hbound) ?_
    exact (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have heval : ∫ t in (0 : ℝ)..1, (L₂ * ‖v‖ ^ 2) * t = (L₂ / 2) * ‖v‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [hsub_eq, ← hftc]
  exact hmono.trans_eq heval

end HasBoundedLipJacobian

end BoundedLipJacobian

section CubicGrowth

/-- Cubic-growth condition for `F` with constant `M`: `0 < M` and
`‖F y‖² ≤ ‖F x + (jacobian F x).toEuclideanLin (y - x)‖² + M * ‖y - x‖³` for all `x, y`. -/
def HasCubicGrowth
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M : ℝ) : Prop :=
  0 < M ∧
    ∀ x y, ‖F y‖ ^ 2 ≤ ‖F x + (jacobian F x).toEuclideanLin (y - x)‖ ^ 2 + M * ‖y - x‖ ^ 3

/-- Definitional unfolding of `HasCubicGrowth`. -/
lemma hasCubicGrowth_def
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    HasCubicGrowth F M =
      (0 < M ∧
        ∀ x y, ‖F y‖ ^ 2 ≤ ‖F x + (jacobian F x).toEuclideanLin (y - x)‖ ^ 2 + M * ‖y - x‖ ^ 3) :=
  rfl

@[simp, grind =]
lemma hasCubicGrowth_iff
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    HasCubicGrowth F M ↔
      0 < M ∧
        ∀ x y, ‖F y‖ ^ 2 ≤ ‖F x + (jacobian F x).toEuclideanLin (y - x)‖ ^ 2 + M * ‖y - x‖ ^ 3 :=
  Iff.rfl

namespace HasCubicGrowth

variable {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {M : ℝ}

/-- The cubic-growth constant `M` is strictly positive. -/
lemma M_pos (h : HasCubicGrowth F M) : 0 < M :=
  h.1

/-- Pointwise cubic-growth inequality for `F`. -/
lemma bound (h : HasCubicGrowth F M) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖F y‖ ^ 2 ≤ ‖F x + (jacobian F x).toEuclideanLin (y - x)‖ ^ 2 + M * ‖y - x‖ ^ 3 :=
  h.2 x y

end HasCubicGrowth

/-- Every affine map `y ↦ A.toEuclideanLin y + b` satisfies `HasBoundedLipJacobian` with
constants `‖A‖` and `0`. -/
theorem hasBoundedLipJacobian_affine
    (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    HasBoundedLipJacobian (fun y ↦ A.toEuclideanLin y + b) ‖A‖ 0 := by
  have hdiff : Differentiable ℝ (fun y ↦ A.toEuclideanLin y + b) := by
    intro x
    exact (((Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt (x := x)).add_const b).differentiableAt
  refine ⟨hdiff, norm_nonneg A, le_rfl, ?_, ?_⟩
  · intro x
    rw [jacobian_affine]
  · intro x y
    simp [jacobian_affine]

/-- Every affine map `y ↦ A.toEuclideanLin y + b` satisfies `HasCubicGrowth` for every `M > 0`. -/
theorem hasCubicGrowth_affine
    (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    {M : ℝ} (hM : 0 < M) :
    HasCubicGrowth (fun y ↦ A.toEuclideanLin y + b) M := by
  refine ⟨hM, fun x y ↦ ?_⟩
  rw [jacobian_affine]
  have hlin : A.toEuclideanLin x + b + A.toEuclideanLin (y - x) = A.toEuclideanLin y + b := by
    rw [map_sub]
    abel
  rw [hlin]
  have hnonneg : 0 ≤ M * ‖y - x‖ ^ 3 := by positivity
  linarith

end CubicGrowth

end Papers.arxiv_2412_08561
