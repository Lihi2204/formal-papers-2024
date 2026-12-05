module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixin Zhang, "Local convergence of
   simultaneous min-max algorithms to differential equilibrium on Riemannian manifold",
   arXiv:2405.13392 (v1), https://arxiv.org/abs/2405.13392v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2405_13392.Ostrowski
public import Papers.arxiv_2405_13392.SpectralGDA

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Papers.arxiv_2405_13392.LocalMinimax
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-! # `τ`-GDA, `τ`-SGA, Asymptotic `τ`-SGA, Metric Similarity, and Auto-Diff Identities

Sections 3.2–3.3 and Apps. H, K, K.1, L.2 of `arXiv:2405.13392v1`: `gdaVec1`/`gdaVec2`/`gdaUpdate`,
`sgaVec1`/`sgaVec2`/`sgaUpdate`, `asympSgaVec1`/`asympSgaUpdate`, App. K skew Jacobian &
orthogonality, `C²` regularity & `dtStar` (`mgOp`, `msOp`), `chartMgPrime_similar_metricNorm`, and
App. L.2 auto-diff detach identities. ## Source discrepancies: None. -/

@[expose] public section
noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module
open Optimization.RiemannianNewton Riemannian.Tensor Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2405_13392

/-! ### 1. `τ`-GDA, `τ`-SGA, and Asymptotic `τ`-SGA Updates -/
section AlgorithmDefs
section
variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) {M₁ : Type*}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)] {M₂ : Type*}
/-- First-player update vector field `-γ • grad_x f(x, y)` of `τ`-GDA (`eq:dertGDAtau`). -/
def gdaVec1 (γ : ℝ) (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) : TangentSpace I₁ x := -γ • gradX I₁ f x y
theorem gdaVec1_def (γ : ℝ) (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    gdaVec1 I₁ γ f x y = -γ • gradX I₁ f x y := rfl
@[simp] theorem gdaVec1_eq_zero_of_gradX {γ : ℝ} {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hx : gradX I₁ f x y = 0) : gdaVec1 I₁ γ f x y = 0 := by simp [gdaVec1, hx]
end
section
variable {M₁ : Type*} {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
/-- Second-player update vector field `(τ * γ) • grad_y f(x, y)` of `τ`-GDA (`eq:dertGDAtau`). -/
def gdaVec2 (τ γ : ℝ) (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) : TangentSpace I₂ y :=
  (τ * γ) • gradY I₂ f x y
theorem gdaVec2_def (τ γ : ℝ) (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    gdaVec2 I₂ τ γ f x y = (τ * γ) • gradY I₂ f x y := rfl
@[simp] theorem gdaVec2_eq_zero_of_gradY {τ γ : ℝ} {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hy : gradY I₂ f x y = 0) : gdaVec2 I₂ τ γ f x y = 0 := by simp [gdaVec2, hy]
end
section
variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) {M₁ : Type*}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  (I₂ : ModelWithCorners ℝ E₂ H₂) {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ 1 M₂] [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
/-- Simultaneous `τ`-GDA update map `T_GDA(x, y)` (`eq:dertGDAtau`). -/
def gdaUpdate (R₁ : (x : M₁) → TangentSpace I₁ x → M₁) (R₂ : (y : M₂) → TangentSpace I₂ y → M₂)
    (τ γ : ℝ) (f : M₁ × M₂ → ℝ) : M₁ × M₂ → M₁ × M₂ :=
  simultaneousUpdate R₁ R₂ (gdaVec1 I₁ γ f) (gdaVec2 I₂ τ γ f)
theorem gdaUpdate_def (R₁ : (x : M₁) → TangentSpace I₁ x → M₁) (R₂ : (y : M₂) → TangentSpace I₂
    y → M₂) (τ γ : ℝ) (f : M₁ × M₂ → ℝ) : gdaUpdate I₁ I₂ R₁ R₂ τ γ f = simultaneousUpdate R₁ R₂
    (gdaVec1 I₁ γ f) (gdaVec2 I₂ τ γ f) := rfl
/-- First-player update vector field of deterministic `τ`-SGA (`eq:dertSGAtau1`). -/
def sgaVec1 (γ τ μ : ℝ) (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) : TangentSpace I₁ x :=
  -γ • (gradX I₁ f x y + (μ * ((τ + 1) * τ / 2)) • gradYX I₁ I₂ f x y (gradY I₂ f x y))
theorem sgaVec1_def (γ τ μ : ℝ) (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) : sgaVec1 I₁ I₂ γ τ μ f x y =
    -γ • (gradX I₁ f x y + (μ * ((τ + 1) * τ / 2)) • gradYX I₁ I₂ f x y (gradY I₂ f x y)) := rfl
/-- Second-player update vector field of deterministic `τ`-SGA (`eq:dertSGAtau2`). -/
def sgaVec2 (γ τ μ : ℝ) (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) : TangentSpace I₂ y :=
  γ • (τ • gradY I₂ f x y - (μ * ((τ + 1) / 2)) • gradXY I₁ I₂ f x y (gradX I₁ f x y))
theorem sgaVec2_def (γ τ μ : ℝ) (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) : sgaVec2 I₁ I₂ γ τ μ f x y =
    γ • (τ • gradY I₂ f x y - (μ * ((τ + 1) / 2)) • gradXY I₁ I₂ f x y (gradX I₁ f x y)) := rfl
/-- Simultaneous deterministic `τ`-SGA update map (`eq:dertSGAtau1`–`eq:dertSGAtau2`). -/
def sgaUpdate (R₁ : (x : M₁) → TangentSpace I₁ x → M₁) (R₂ : (y : M₂) → TangentSpace I₂ y → M₂)
    (γ τ μ : ℝ) (f : M₁ × M₂ → ℝ) : M₁ × M₂ → M₁ × M₂ :=
  simultaneousUpdate R₁ R₂ (sgaVec1 I₁ I₂ γ τ μ f) (sgaVec2 I₁ I₂ γ τ μ f)
theorem sgaUpdate_def (R₁ : (x : M₁) → TangentSpace I₁ x → M₁) (R₂ : (y : M₂) → TangentSpace I₂
    y → M₂) (γ τ μ : ℝ) (f : M₁ × M₂ → ℝ) : sgaUpdate I₁ I₂ R₁ R₂ γ τ μ f = simultaneousUpdate R₁ R₂
    (sgaVec1 I₁ I₂ γ τ μ f) (sgaVec2 I₁ I₂ γ τ μ f) := rfl
/-- First-player update vector field of Asymptotic `τ`-SGA (Section 3.3, line 746). -/
def asympSgaVec1 (γ θ : ℝ) (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) : TangentSpace I₁ x :=
  -γ • (gradX I₁ f x y + θ • gradYX I₁ I₂ f x y (gradY I₂ f x y))
theorem asympSgaVec1_def (γ θ : ℝ) (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) : asympSgaVec1 I₁ I₂ γ θ f
    x y = -γ • (gradX I₁ f x y + θ • gradYX I₁ I₂ f x y (gradY I₂ f x y)) := rfl
@[simp] theorem asympSgaVec1_eq_zero_of_crit {γ θ : ℝ} {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hx : gradX I₁ f x y = 0) (hy : gradY I₂ f x y = 0) :
    asympSgaVec1 I₁ I₂ γ θ f x y = 0 := by simp [asympSgaVec1, hx, hy]
/-- Simultaneous Asymptotic `τ`-SGA update map (Section 3.3, lines 744–747). -/
def asympSgaUpdate (R₁ : (x : M₁) → TangentSpace I₁ x → M₁) (R₂ : (y : M₂) → TangentSpace I₂ y →
    M₂) (τ γ θ : ℝ) (f : M₁ × M₂ → ℝ) : M₁ × M₂ → M₁ × M₂ :=
  simultaneousUpdate R₁ R₂ (asympSgaVec1 I₁ I₂ γ θ f) (gdaVec2 I₂ τ γ f)
theorem asympSgaUpdate_def (R₁ : (x : M₁) → TangentSpace I₁ x → M₁) (R₂ : (y : M₂) → TangentSpace I₂
    y → M₂) (τ γ θ : ℝ) (f : M₁ × M₂ → ℝ) : asympSgaUpdate I₁ I₂ R₁ R₂ τ γ θ f =
    simultaneousUpdate R₁ R₂ (asympSgaVec1 I₁ I₂ γ θ f) (gdaVec2 I₂ τ γ f) := rfl
/-- Under `μ = θ * (2 / (τ * (τ + 1)))` (`τ ≠ 0`, `τ + 1 ≠ 0`), `sgaVec1 = asympSgaVec1`. -/
theorem sgaVec1_reparam_eq_asympSgaVec1 {γ τ μ θ : ℝ} (hμ : μ = θ * (2 / (τ * (τ + 1))))
    (hτ : τ ≠ 0) (hτ1 : τ + 1 ≠ 0) (f : M₁ × M₂ → ℝ) :
    sgaVec1 I₁ I₂ γ τ μ f = asympSgaVec1 I₁ I₂ γ θ f := by
  funext x y; simp [sgaVec1, asympSgaVec1, show μ * ((τ + 1) * τ / 2) = θ by rw [hμ]; field_simp]
theorem asympSgaUpdate_eq_reparam (R₁ : (x : M₁) → TangentSpace I₁ x → M₁) (R₂ : (y : M₂) →
    TangentSpace I₂ y → M₂) {γ τ μ θ : ℝ} (hμ : μ = θ * (2 / (τ * (τ + 1)))) (hτ : τ ≠ 0)
    (hτ1 : τ + 1 ≠ 0) (f : M₁ × M₂ → ℝ) : asympSgaUpdate I₁ I₂ R₁ R₂ τ γ θ f = simultaneousUpdate
    R₁ R₂ (sgaVec1 I₁ I₂ γ τ μ f) (gdaVec2 I₂ τ γ f) := by
  rw [asympSgaUpdate_def, sgaVec1_reparam_eq_asympSgaVec1 I₁ I₂ hμ hτ hτ1 f]
end
end AlgorithmDefs

/-! ### 2. Skew-Symmetric Jacobian Derivation and Orthogonality (Appendix K & K.1) -/
section SharedProducts
variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) {M₁ : Type*}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) {M₂ : Type*}
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
section AppendixK
/-- Block Jacobian `J = [[-Hess_x f, -grad²_{yx} f], [τ grad²_{xy} f, τ Hess_y f]]` (App. K). -/
def gdaJacobianBlock (τ : ℝ) (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    (TangentSpace I₁ x × TangentSpace I₂ y) →L[ℝ] (TangentSpace I₁ x × TangentSpace I₂ y) :=
  ((-(hessX I₁ f x y)).comp (.fst ℝ _ _) + (-(gradYX I₁ I₂ f x y)).comp (.snd ℝ _ _)).prod
    ((τ • gradXY I₁ I₂ f x y).comp (.fst ℝ _ _) + (τ • hessY I₂ f x y).comp (.snd ℝ _ _))
@[simp] theorem gdaJacobianBlock_apply (τ : ℝ) (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) (δ :
    TangentSpace I₁ x) (η : TangentSpace I₂ y) : gdaJacobianBlock I₁ I₂ τ f x y (δ, η) = (-hessX I₁
    f x y δ + -gradYX I₁ I₂ f x y η, τ • gradXY I₁ I₂ f x y δ + τ • hessY I₂ f x y η) := rfl
/-- Adjoint block operator `Jᵀ(x, y)` on `T_x M₁ × T_y M₂` (`Appendix K`, eq. (2381)). -/
def gdaJacobianBlockAdj (τ : ℝ) (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    (TangentSpace I₁ x × TangentSpace I₂ y) →L[ℝ] (TangentSpace I₁ x × TangentSpace I₂ y) :=
  ((-(hessX I₁ f x y)).comp (.fst ℝ _ _) + (τ • gradYX I₁ I₂ f x y).comp (.snd ℝ _ _)).prod
    ((-(gradXY I₁ I₂ f x y)).comp (.fst ℝ _ _) + (τ • hessY I₂ f x y).comp (.snd ℝ _ _))
@[simp] theorem gdaJacobianBlockAdj_apply (τ : ℝ) (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) (δ :
    TangentSpace I₁ x) (η : TangentSpace I₂ y) : gdaJacobianBlockAdj I₁ I₂ τ f x y (δ, η) = (-hessX
    I₁ f x y δ + τ • gradYX I₁ I₂ f x y η, -gradXY I₁ I₂ f x y δ + τ • hessY I₂ f x y η) := rfl
/-- `gdaJacobianBlockAdj` is the metric adjoint of `gdaJacobianBlock` whenever `f` is `C²`. -/
theorem isAdjoint_gdaJacobianBlock [I₁.Boundaryless] [I₂.Boundaryless] {f : M₁ × M₂ → ℝ} {x : M₁}
    {y : M₂} (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) (τ : ℝ) (δ₁ δ₂ : TangentSpace I₁ x)
    (η₁ η₂ : TangentSpace I₂ y) : ⟪(gdaJacobianBlock I₁ I₂ τ f x y (δ₁, η₁)).1, δ₂⟫_ℝ +
      ⟪(gdaJacobianBlock I₁ I₂ τ f x y (δ₁, η₁)).2, η₂⟫_ℝ = ⟪δ₁, (gdaJacobianBlockAdj I₁ I₂ τ f x
      y (δ₂, η₂)).1⟫_ℝ + ⟪η₁, (gdaJacobianBlockAdj I₁ I₂ τ f x y (δ₂, η₂)).2⟫_ℝ := by
  have hX := isSymmetric_hessX I₁ (hf.comp x (contMDiffAt_id.prodMk contMDiffAt_const)) δ₁ δ₂
  have hY := isSymmetric_hessY I₂ (hf.comp y (contMDiffAt_const.prodMk contMDiffAt_id)) η₁ η₂
  change ⟪hessX I₁ f x y δ₁, δ₂⟫_ℝ = ⟪δ₁, hessX I₁ f x y δ₂⟫_ℝ at hX
  change ⟪hessY I₂ f x y η₁, η₂⟫_ℝ = ⟪η₁, hessY I₂ f x y η₂⟫_ℝ at hY
  have hXY := inner_gradXY_eq_inner_gradYX I₁ I₂ hf δ₁ η₂; have hYX := (real_inner_comm _
    _).trans ((inner_gradXY_eq_inner_gradYX I₁ I₂ hf δ₂ η₁).symm.trans (real_inner_comm _ _))
  simp only [gdaJacobianBlock_apply, gdaJacobianBlockAdj_apply, inner_add_left, inner_add_right,
    inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right, hX, hY, hXY, hYX]
  ring
/-- Skew-symmetric part `(1 / 2) • (J - Jᵀ)` of `gdaJacobianBlock` (`Appendix K`, eq. (2382)). -/
theorem skewPart_gdaJacobianBlock_apply (τ : ℝ) (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) (δ :
    TangentSpace I₁ x) (η : TangentSpace I₂ y) : (((1 / 2 : ℝ) • (gdaJacobianBlock I₁ I₂ τ f x y -
      gdaJacobianBlockAdj I₁ I₂ τ f x y)) (δ, η)) = (-((τ + 1) / 2) • gradYX I₁ I₂ f x y η,
      ((τ + 1) / 2) • gradXY I₁ I₂ f x y δ) := by
  simp only [smul_apply, sub_apply, gdaJacobianBlock_apply, gdaJacobianBlockAdj_apply,
    Prod.mk_sub_mk, Prod.smul_mk]; ext <;> module
/-- **Appendix K (`app:dertSGA`, eqs. (2381)–(2396))**: modifying `τ`-GDA by skew Jacobian. -/
theorem sga_direction_eq_skewPart_jacobian (γ τ μ : ℝ) (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    let v : TangentSpace I₁ x × TangentSpace I₂ y := (-gradX I₁ f x y, τ • gradY I₂ f x y)
    γ • (v + μ • (((1 / 2 : ℝ) • (gdaJacobianBlock I₁ I₂ τ f x y - gdaJacobianBlockAdj I₁ I₂ τ f
      x y)) v)) = (sgaVec1 I₁ I₂ γ τ μ f x y, sgaVec2 I₁ I₂ γ τ μ f x y) := by
  dsimp only; rw [skewPart_gdaJacobianBlock_apply]
  simp only [map_smul, map_neg, Prod.smul_mk, Prod.mk_add_mk, sgaVec1, sgaVec2]; ext <;> module
section Orthogonality
omit [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
open scoped TauCeti
/-- **Proposition `eq:symmRcrossgrad` (`App. K.1`)**: SGA adjustment is orthogonal to `τ`-GDA. -/
theorem sga_correction_orthogonal [I₁.Boundaryless] [I₂.Boundaryless] {f : M₁ × M₂ → ℝ}
    {x : M₁} {y : M₂} (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) (τ : ℝ) :
    ⟪τ • gradYX I₁ I₂ f x y (gradY I₂ f x y), gradX I₁ f x y⟫_ℝ +
      ⟪gradXY I₁ I₂ f x y (gradX I₁ f x y), -(τ • gradY I₂ f x y)⟫_ℝ = 0 := by
  simp only [real_inner_smul_left, inner_neg_right, real_inner_smul_right,
    inner_gradXY_eq_inner_gradYX I₁ I₂ hf (gradX I₁ f x y) (gradY I₂ f x y),
    real_inner_comm (gradYX I₁ I₂ f x y (gradY I₂ f x y)) (gradX I₁ f x y)]; ring
/-- Product-tangent-space form of Proposition `eq:symmRcrossgrad` (`Appendix K.1`). -/
theorem inner_gdaDirection_sgaAdjustment_eq_zero [I₁.Boundaryless] [I₂.Boundaryless]
    {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂} (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) (τ : ℝ) :
    let vGDA : TangentSpace (I₁.prod I₂) (x, y) := (tangentSpaceProdEquiv (I := I₁) (J := I₂)
      (x, y)).symm (-gradX I₁ f x y, τ • gradY I₂ f x y)
    let vAdj : TangentSpace (I₁.prod I₂) (x, y) := (tangentSpaceProdEquiv (I := I₁) (J := I₂)
      (x, y)).symm (-τ • gradYX I₁ I₂ f x y (gradY I₂ f x y), -gradXY I₁ I₂ f x y (gradX I₁ f x y))
    ⟪vGDA, vAdj⟫_ℝ = 0 := by
  dsimp only; rw [inner_tangentSpace_prod, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]; have horth := sga_correction_orthogonal I₁ I₂ hf τ
  simp only [inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
    neg_smul, real_inner_comm (gradX I₁ f x y), real_inner_comm (gradY I₂ f x y)] at horth ⊢
  linarith
end Orthogonality
end AppendixK

/-! ### 3. `C²` Regularity, Critical-Point Differentiability, and `dtStar` Formulas -/
section RegularityAndLinearization
open ContinuousLinearMap (apply_apply compL comp_apply flip_apply id_apply prod_apply smulRightL
  smulRight_apply coe_fst' coe_snd')

section VectorBundleHelpers
private abbrev trivAt {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (x₀ : M) := trivializationAt E (TangentSpace I) x₀
private lemma triv_snd_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {x₀ x : M} (hx : x ∈ (trivAt I x₀).baseSet) (v : TangentSpace I x) :
    (trivAt I x₀ ⟨x, v⟩).2 = ((trivAt I x₀).continuousLinearEquivAt ℝ x hx) v :=
  congrArg Prod.snd ((trivAt I x₀).apply_eq_prod_continuousLinearEquivAt ℝ x hx v)
private lemma triv_snd_self {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (x₀ : M) (v : TangentSpace I x₀) : (trivAt I x₀ ⟨x₀, v⟩).2 = v := by
  rw [← (trivAt I x₀).continuousLinearMapAt_apply_of_mem (R := ℝ)
    (FiberBundle.mem_baseSet_trivializationAt' x₀)]
  exact TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self x₀ v
private lemma mdifferentiableAt_add_smul_totalSpace {EP HP P E H M : Type*}
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP
    HP} [TopologicalSpace P] [ChartedSpace HP P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] {proj : P → M} {s₁ s₂ : (z : P) → TangentSpace I (proj z)} {z₀ : P}
    (c₁ c₂ : ℝ) (hs₁ : MDifferentiableAt IP I.tangent (fun z ↦ TotalSpace.mk' E (proj z) (s₁ z))
      z₀) (hs₂ : MDifferentiableAt IP I.tangent (fun z ↦ TotalSpace.mk' E (proj z) (s₂ z)) z₀) :
    MDifferentiableAt IP I.tangent (fun z ↦ TotalSpace.mk' E (proj z) (c₁ • s₁ z + c₂ • s₂ z)) z₀
    := by
  rw [_root_.mdifferentiableAt_totalSpace] at hs₁ hs₂ ⊢
  refine ⟨hs₁.1, ((hs₁.2.const_smul c₁).add (hs₂.2.const_smul c₂)).congr_of_eventuallyEq ?_⟩
  filter_upwards [hs₁.1.continuousAt.preimage_mem_nhds ((trivAt I (proj z₀)).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' _))] with z hz
  simp only [Pi.add_apply, Pi.smul_apply, triv_snd_eq hz, map_add, map_smul]
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
private lemma leviCivitaConnection_const_smul {s : (x : M) → TangentSpace I x} {x₀ : M}
    (hs : MDiffAt (T% s) x₀) (c : ℝ) (v : TangentSpace I x₀) :
    leviCivitaConnection I M (fun x ↦ c • s x) x₀ v = c • leviCivitaConnection I M s x₀ v := by
  have h := (leviCivitaConnection I M).covariantDerivative_smul_section_apply
    (f := fun _ : M ↦ c) (σ := s) mdifferentiableAt_const hs v
  rwa [mvfderiv_const, zero_apply, zero_smul, add_zero] at h
private lemma leviCivitaConnection_apply_of_eq_zero {s : (x : M) → TangentSpace I x} {x₀ : M}
    (hs0 : s x₀ = 0) (hs : MDiffAt (T% s) x₀) (v : TangentSpace I x₀) :
    leviCivitaConnection I M s x₀ v = mvfderiv I (fun x ↦ (trivAt I x₀ ⟨x, s x⟩).2) x₀ v := by
  let e := trivAt I x₀; have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let τ := e.continuousLinearEquivAt ℝ x₀ hx₀
  have heq : (fun x ↦ e.symm x (e ⟨x, s x⟩).2) =ᶠ[𝓝 x₀] s :=
    Filter.Eventually.mono (e.open_baseSet.mem_nhds hx₀) fun x hx ↦ e.symm_apply_apply_mk hx (s x)
  have hcongr := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hs.congr_of_eventuallyEq (heq.mono fun _ hx ↦ by simp only [hx])) hs Filter.univ_mem heq
  have hτ (w : E) : e.symm x₀ w = τ.symm w := by
    rw [← e.symmL_apply (R := ℝ) hx₀ w,
      ← Bundle.Trivialization.symm_continuousLinearEquivAt_eq' e hx₀]; rfl
  have hcov := covariantDerivative_symm_comp_apply_symm (Module.finBasis ℝ E)
    ((leviCivitaConnection I M).isCovariantDerivativeOnUniv.mono (Set.subset_univ _))
    hx₀ ((e.mdifferentiableAt_section_iff I s hx₀).mp hs) (τ v)
  rw [hcongr, hs0, triv_snd_eq hx₀, map_zero, hτ (τ v), τ.symm_apply_apply,
    hτ, map_zero, zero_apply, add_zero] at hcov
  have hτ_symm : ∀ w : E, τ.symm w = w := fun w ↦
    (hτ w).symm.trans (TangentBundle.trivializationAt_symm_apply_self x₀ w)
  rwa [hτ_symm] at hcov
end
end VectorBundleHelpers

section C1Gradients
section
omit [FiniteDimensional ℝ E₁] [IsManifold I₁ 2 M₁] [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁
  x)] [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
/-- For a `C²` function `f : M₁ × M₂ → ℝ`, `gradY I₂ f` is `C¹` globally on `M₁ × M₂`. -/
theorem contMDiff_gradY [I₁.Boundaryless] [I₂.Boundaryless] [IsManifold I₁ 1 M₁] {f : M₁ × M₂ → ℝ}
    (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f) : ContMDiff (I₁.prod I₂) I₂.tangent 1 (fun z : M₁ × M₂
      ↦ TotalSpace.mk' E₂ z.2 (gradY I₂ f z.1 z.2)) := fun ⟨x₀, y₀⟩ ↦
  let ⟨_, _, hV₁, hV₂, hx₀, hy₀, hcd⟩ := contMDiffOn_gradY I₁ I₂ (hf (x₀, y₀))
  hcd.contMDiffAt ((hV₁.prod hV₂).mem_nhds ⟨hx₀, hy₀⟩)
/-- Global `C¹` regularity of `gdaVec2` for a `C²` objective `f`. -/
theorem contMDiff_gdaVec2 [I₁.Boundaryless] [I₂.Boundaryless] [IsManifold I₁ 1 M₁] (τ γ : ℝ) {f :
    M₁ × M₂ → ℝ} (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f) : ContMDiff (I₁.prod I₂) I₂.tangent 1
    (fun z : M₁ × M₂ ↦ TotalSpace.mk' E₂ z.2 (gdaVec2 I₂ τ γ f z.1 z.2)) := fun z ↦
  (contMDiffAt_const (c := τ * γ)).smul_totalSpace (contMDiff_gradY I₁ I₂ hf z)
end
section
omit [FiniteDimensional ℝ E₂] [IsManifold I₂ 2 M₂] [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂
  y)] [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
/-- For a `C²` function `f : M₁ × M₂ → ℝ`, `gradX I₁ f` is `C¹` globally on `M₁ × M₂`. -/
theorem contMDiff_gradX [I₁.Boundaryless] [I₂.Boundaryless] [IsManifold I₂ 1 M₂] {f : M₁ × M₂ → ℝ}
    (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f) : ContMDiff (I₁.prod I₂) I₁.tangent 1 (fun z : M₁ × M₂
      ↦ TotalSpace.mk' E₁ z.1 (gradX I₁ f z.1 z.2)) := fun ⟨x₀, y₀⟩ ↦
  (contMDiff_gradY I₂ I₁ (hf.comp (contMDiff_snd.prodMk contMDiff_fst)) (y₀, x₀)).comp (x₀, y₀)
    (contMDiffAt_snd.prodMk contMDiffAt_fst)
/-- Global `C¹` regularity of `gdaVec1` for a `C²` objective `f`. -/
theorem contMDiff_gdaVec1 [I₁.Boundaryless] [I₂.Boundaryless] [IsManifold I₂ 1 M₂] (γ : ℝ) {f :
    M₁ × M₂ → ℝ} (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f) : ContMDiff (I₁.prod I₂) I₁.tangent 1
    (fun z : M₁ × M₂ ↦ TotalSpace.mk' E₁ z.1 (gdaVec1 I₁ γ f z.1 z.2)) := fun z ↦
  (contMDiffAt_const (c := -γ)).smul_totalSpace (contMDiff_gradX I₁ I₂ hf z)
end
end C1Gradients

section C2Regularity
variable [I₁.Boundaryless] [I₂.Boundaryless]
private def chartGradYXOp (f : M₁ × M₂ → ℝ) (x₀ : M₁) (y₀ : M₂) (p : E₁ × E₂) : E₂ →L[ℝ] E₁ :=
  let b₁ := Module.finBasis ℝ E₁
  ∑ i, ∑ k, (chartInvGramMatrix (I := I₁) x₀ ((extChartAt I₁ x₀).symm p.1) i k) • ((fderiv ℝ
    (fderiv ℝ (chartFun I₁ I₂ f x₀ y₀)) p ∘L .inr ℝ E₁ E₂).flip (b₁ k, 0)).smulRight (b₁ i)
omit [I₂.Boundaryless] [FiniteDimensional ℝ E₂] [IsManifold I₂ 2 M₂] [RiemannianBundle (fun y : M₂ ↦
  TangentSpace I₂ y)] [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)] in
private lemma continuousAt_chartGradYXOp {f : M₁ × M₂ → ℝ} {x₀ : M₁} {y₀ : M₂} (p₀ : E₁ × E₂)
    (hp₀_tgt : p₀.1 ∈ (extChartAt I₁ x₀).target) (hp₀_F : ContDiffAt ℝ 2 (chartFun I₁ I₂ f x₀ y₀)
      p₀) : ContinuousAt (chartGradYXOp I₁ I₂ f x₀ y₀) p₀ := by
  let b₁ := Module.finBasis ℝ E₁
  refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun k _ ↦ ?_
  have hp₀_base : (extChartAt I₁ x₀).symm p₀.1 ∈ (trivAt I₁ x₀).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I₁)] using
      (extChartAt I₁ x₀).map_target hp₀_tgt
  have : IsManifold I₁ ((1 : ℕ∞ω) + 1) M₁ := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I₁ 2 M₁)
  have hgram : ContinuousAt (fun p : E₁ × E₂ ↦ chartInvGramMatrix (I := I₁) x₀
      ((extChartAt I₁ x₀).symm p.1) i k) p₀ := ContinuousAt.comp'
    (f := fun p : E₁ × E₂ ↦ (extChartAt I₁ x₀).symm p.1) ((contMDiffOn_chartInvGramMatrix_entry
      (I := I₁) (n := 1) x₀ i k).continuousOn.continuousAt ((trivAt I₁ x₀).open_baseSet.mem_nhds
      hp₀_base)) (ContinuousAt.comp' ((continuousOn_extChartAt_symm x₀).continuousAt
        ((isOpen_extChartAt_target x₀).mem_nhds hp₀_tgt)) continuousAt_fst)
  have hrow := ((compL ℝ E₂ (E₁ × E₂) ℝ).flip (.inr ℝ E₁ E₂)).continuous.continuousAt.comp'
    ((compL ℝ (E₁ × E₂) ((E₁ × E₂) →L[ℝ] ℝ) ℝ (ContinuousLinearMap.apply ℝ ℝ
      (b₁ k, (0 : E₂)))).continuous.continuousAt.comp' ((hp₀_F.fderiv_right (m := 1)
        (by rw [one_add_one_eq_two])).fderiv_right (m := 0) (by simp)).continuousAt)
  exact hgram.smul ((((smulRightL ℝ E₂ E₁).flip (b₁ i)).continuous.continuousAt.comp' hrow).congr
    (.of_forall fun _ ↦ by ext _; rfl))
omit [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)] [FiniteDimensional ℝ E₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)] in
private lemma trivialization_gradYX_eq_chartGradYXOp {f : M₁ × M₂ → ℝ} {x₀ : M₁} {y₀ : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x₀, y₀)) : ∀ᶠ z : M₁ × M₂ in 𝓝 (x₀, y₀),
    ∀ η : TangentSpace I₂ z.2, (trivAt I₁ x₀ ⟨z.1, gradYX I₁ I₂ f z.1 z.2 η⟩).2 = chartGradYXOp
      I₁ I₂ f x₀ y₀ (extChartAt I₁ x₀ z.1, extChartAt I₂ y₀ z.2) (trivAt I₂ y₀ ⟨z.2, η⟩).2 := by
  let c₁ := extChartAt I₁ x₀; let c₂ := extChartAt I₂ y₀; let F := chartFun I₁ I₂ f x₀ y₀
  let e₁ := trivAt I₁ x₀; let e₂ := trivAt I₂ y₀; let b₁ := Module.finBasis ℝ E₁
  obtain ⟨O, hO_open, hO_mem, hF_on⟩ := (contDiffAt_chartFun I₁ I₂ hf).contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hF_on
  filter_upwards [prod_mem_nhds (((isOpen_extChartAt_source (I := I₁) x₀).inter
      e₁.open_baseSet).mem_nhds ⟨mem_extChartAt_source x₀,
        FiberBundle.mem_baseSet_trivializationAt' x₀⟩) (((isOpen_extChartAt_source (I := I₂)
      y₀).inter e₂.open_baseSet).mem_nhds ⟨mem_extChartAt_source y₀,
        FiberBundle.mem_baseSet_trivializationAt' y₀⟩),
    ((continuousAt_extChartAt (I := I₁) x₀).comp' continuousAt_fst |>.prodMk
      ((continuousAt_extChartAt (I := I₂) y₀).comp' continuousAt_snd)).preimage_mem_nhds
      (hO_open.mem_nhds hO_mem)] with ⟨x, y⟩ ⟨⟨hx_src, hx_base⟩, ⟨hy_src, hy_base⟩⟩ hxy_O η
  have hx_ch : x ∈ (chartAt H₁ x₀).source := (extChartAt_source (I := I₁) x₀) ▸ hx_src
  have hy_ch : y ∈ (chartAt H₂ y₀).source := (extChartAt_source (I := I₂) y₀) ▸ hy_src
  have hcd_at {y' : M₂} (hy' : y' ∈ c₂.source) (hO' : (c₁ x, c₂ y') ∈ O) : ContMDiffAt (I₁.prod I₂)
      𝓘(ℝ) 2 f (x, y') := ((hF_on.contDiffAt (hO_open.mem_nhds hO')).contMDiffAt.comp (x, y')
    ((((contMDiffOn_extChartAt (I := I₁) (x := x₀) (n := 2)).contMDiffAt ((chartAt H₁
      x₀).open_source.mem_nhds hx_ch)).comp (x, y') contMDiffAt_fst).prodMk_space
    (((contMDiffOn_extChartAt (I := I₂) (x := y₀) (n := 2)).contMDiffAt ((chartAt H₂
      y₀).open_source.mem_nhds ((extChartAt_source (I := I₂) y₀).symm ▸ hy'))).comp (x, y')
    contMDiffAt_snd))).congr_of_eventuallyEq (Filter.Eventually.mono (prod_mem_nhds
    ((isOpen_extChartAt_source x₀).mem_nhds hx_src) ((isOpen_extChartAt_source y₀).mem_nhds hy'))
    fun z ⟨hz₁, hz₂⟩ ↦ congrArg f (Prod.ext
      ((extChartAt I₁ x₀).left_inv hz₁).symm ((extChartAt I₂ y₀).left_inv hz₂).symm))
  let g : E₂ → E₁ := fun u₂ ↦ ∑ i, (∑ k, chartInvGramMatrix (I := I₁) x₀ x i k *
    fderiv ℝ F (c₁ x, u₂) (b₁ k, 0)) • b₁ i
  have hgradX_ev : (fun y' : M₂ ↦ (e₁ ⟨x, gradX I₁ f x y'⟩).2) =ᶠ[𝓝 y] (g ∘ c₂) := by
    filter_upwards [inter_mem ((isOpen_extChartAt_source y₀).mem_nhds hy_src)
      ((continuousAt_const.prodMk ((continuousOn_extChartAt y₀).continuousAt
        ((isOpen_extChartAt_source y₀).mem_nhds hy_src))).preimage_mem_nhds
        (hO_open.mem_nhds hxy_O))] with y' ⟨hy'_src, hxy'_O⟩
    have hcoeff (k : Fin (Module.finrank ℝ E₁)) : mvfderiv I₁ (fun z ↦ f (z, y')) x
        (chartLocalFrame (I := I₁) x₀ k x) = fderiv ℝ F (c₁ x, c₂ y') (b₁ k, 0) := by
      rw [show (fun z ↦ f (z, y')) = f ∘ fun x ↦ (id x, y') from rfl, mvfderiv_chartLocalFrame x₀
          hx_ch (((hcd_at hy'_src hxy'_O).comp (I := I₁) x (contMDiffAt_id.prodMk
            contMDiffAt_const)).mdifferentiableAt two_ne_zero) k,
        show (f ∘ fun x ↦ (id x, y')) ∘ c₁.symm = fun u₁ ↦ F (u₁, c₂ y') from funext fun u₁ ↦ by
          change f (c₁.symm u₁, y') = f (c₁.symm u₁, c₂.symm (c₂ y')); rw [c₂.left_inv hy'_src]]
      exact congrArg (· (b₁ k)) (HasFDerivAt.comp (c₁ x) ((hF_on.contDiffAt (hO_open.mem_nhds
        hxy'_O)).differentiableAt two_ne_zero).hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) (c₁ x)
        (c₂ y'))).fderiv
    rw [gradX_eq_sum_chartLocalFrame (I₁ := I₁) f x₀ hx_ch y', triv_snd_eq hx_base]
    simp only [map_sum, map_smul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
    · simp only [Matrix.mulVec, dotProduct, hcoeff]
    · rw [congrFun (e₁.coe_continuousLinearEquivAt_eq hx_base) _, chartLocalFrame_def]
      exact TauCeti.Manifold.continuousLinearMapAt_localFrame b₁ hx_base i
  have hmv := (e₁.continuousLinearEquivAt ℝ x hx_base).toContinuousLinearMap.mvfderiv_comp_apply
    (mdifferentiableAt_gradX I₁ I₂ (hcd_at hy_src hxy_O)) η
  have hmv_eq : mvfderiv I₂ (⇑(e₁.continuousLinearEquivAt ℝ x hx_base) ∘
      fun y' ↦ gradX I₁ f x y') y η =
      (e₁.continuousLinearEquivAt ℝ x hx_base) (gradYX I₁ I₂ f x y η) := hmv
  have htriv_x : (fun y' ↦ (e₁ ⟨x, gradX I₁ f x y'⟩).2) =
      ⇑(e₁.continuousLinearEquivAt ℝ x hx_base) ∘ fun y' ↦ gradX I₁ f x y' :=
    funext fun y' ↦ triv_snd_eq hx_base (gradX I₁ f x y')
  rw [show (e₁ ⟨x, gradYX I₁ I₂ f x y η⟩).2 =
      mvfderiv I₂ (fun y' ↦ (e₁ ⟨x, gradX I₁ f x y'⟩).2) y η from by
    rw [htriv_x, hmv_eq, triv_snd_eq hx_base], hgradX_ev.mvfderiv_eq]
  have hF'_diff := ((hF_on.fderiv_of_isOpen hO_open (by norm_num)).contDiffAt
    (hO_open.mem_nhds hxy_O)).differentiableAt one_ne_zero
  have hg_fd : HasFDerivAt g (chartGradYXOp I₁ I₂ f x₀ y₀ (c₁ x, c₂ y)) (c₂ y) := by
    refine (HasFDerivAt.fun_sum fun i _ ↦ (HasFDerivAt.fun_sum fun k _ ↦
      (((ContinuousLinearMap.apply ℝ ℝ (b₁ k, 0)).hasFDerivAt.comp (c₁ x, c₂ y)
        hF'_diff.hasFDerivAt).comp (c₂ y) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (c₁ x)
        (c₂ y))).const_mul _).smul_const (b₁ i)).congr_fderiv ?_
    have hc₁_inv : (extChartAt I₁ x₀).symm (c₁ x) = x := c₁.left_inv hx_src
    ext w; simp only [chartGradYXOp, sum_apply, smul_apply, smulRight_apply, comp_apply,
      apply_apply, flip_apply, Finset.sum_smul, smul_smul, hc₁_inv]; rfl
  rw [mvfderiv_apply_eq_mfderiv_apply, (hg_fd.hasMFDerivAt.comp y (((contMDiffOn_extChartAt
      (I := I₂) (x := y₀) (n := 1)).contMDiffAt ((chartAt H₂ y₀).open_source.mem_nhds
      hy_ch)).mdifferentiableAt one_ne_zero).hasMFDerivAt).mfderiv, triv_snd_eq hy_base,
    congrFun (e₂.coe_continuousLinearEquivAt_eq (R := ℝ) hy_base) η,
    TangentBundle.continuousLinearMapAt_trivializationAt hy_ch]; rfl
/-- For a `C²` function `f : M₁ × M₂ → ℝ`, `(x, y) ↦ gradYX f x y (gradY f x y)` is continuous. -/
theorem continuous_gradYX_gradY {f : M₁ × M₂ → ℝ} (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f) :
    Continuous (fun z : M₁ × M₂ ↦ TotalSpace.mk' E₁ z.1 (gradYX I₁ I₂ f z.1 z.2 (gradY I₂ f z.1
      z.2))) := continuous_iff_continuousAt.mpr fun ⟨x₀, y₀⟩ ↦ by
  refine (FiberBundle.continuousAt_totalSpace E₁ _).mpr ⟨continuousAt_fst, ?_⟩
  have hB : ContinuousAt (fun z : M₁ × M₂ ↦ chartGradYXOp I₁ I₂ f x₀ y₀
      (extChartAt I₁ x₀ z.1, extChartAt I₂ y₀ z.2)) (x₀, y₀) := ContinuousAt.comp
    (g := chartGradYXOp I₁ I₂ f x₀ y₀) (continuousAt_chartGradYXOp I₁ I₂ _ (mem_extChartAt_target
      x₀) (contDiffAt_chartFun I₁ I₂ (hf (x₀, y₀)))) ((ContinuousAt.comp' (continuousAt_extChartAt
      (I := I₁) x₀) continuousAt_fst).prodMk (ContinuousAt.comp' (continuousAt_extChartAt (I := I₂)
      y₀) continuousAt_snd))
  exact (hB.clm_apply ((FiberBundle.continuousAt_totalSpace E₂ _).mp
    (contMDiff_gradY I₁ I₂ hf (x₀, y₀)).continuousAt).2).congr_of_eventuallyEq
    ((trivialization_gradYX_eq_chartGradYXOp I₁ I₂ (hf (x₀, y₀))).mono fun z hz ↦ hz _)
/-- For a `C²` function `f : M₁ × M₂ → ℝ`, `asympSgaVec1` is globally continuous on `M₁ × M₂`. -/
theorem continuous_asympSgaVec1 (γ θ : ℝ) {f : M₁ × M₂ → ℝ} (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f) :
    Continuous (fun z : M₁ × M₂ ↦ TotalSpace.mk' E₁ z.1 (asympSgaVec1 I₁ I₂ γ θ f z.1 z.2)) := by
  refine continuous_iff_continuousAt.mpr fun ⟨x₀, y₀⟩ ↦ ?_; let e₁ := trivAt I₁ x₀
  refine (FiberBundle.continuousAt_totalSpace E₁ _).mpr ⟨continuousAt_fst, ((continuousAt_const
    (y := -γ)).smul ((((FiberBundle.continuousAt_totalSpace E₁ _).mp (contMDiff_gradX I₁ I₂ hf
      (x₀, y₀)).continuousAt).2).add ((continuousAt_const (y := θ)).smul
      (((FiberBundle.continuousAt_totalSpace E₁ _).mp ((continuous_gradYX_gradY I₁ I₂
        hf).continuousAt (x := (x₀, y₀)))).2)))).congr_of_eventuallyEq ?_⟩
  filter_upwards [continuousAt_fst.preimage_mem_nhds (e₁.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x₀))] with z hz
  change (e₁ ⟨z.1, asympSgaVec1 I₁ I₂ γ θ f z.1 z.2⟩).2 = (-γ) • ((e₁ ⟨z.1, gradX I₁ f z.1 z.2⟩).2 +
    θ • (e₁ ⟨z.1, gradYX I₁ I₂ f z.1 z.2 (gradY I₂ f z.1 z.2)⟩).2)
  rw [triv_snd_eq hz, triv_snd_eq hz, triv_snd_eq hz, asympSgaVec1, map_smul, map_add, map_smul]
private lemma hasMFDerivAt_triv_gradYX_gradY {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (xStar, yStar)) (hgradY : gradY I₂ f xStar yStar = 0) :
    HasMFDerivAt (I₁.prod I₂) 𝓘(ℝ, E₁) (fun z ↦ (trivAt I₁ xStar ⟨z.1, gradYX I₁ I₂ f z.1 z.2
      (gradY I₂ f z.1 z.2)⟩).2) (xStar, yStar) ((gradYX I₁ I₂ f xStar yStar).comp (mvfderiv
      (I₁.prod I₂) (fun z ↦ (trivAt I₂ yStar ⟨z.2, gradY I₂ f z.1 z.2⟩).2) (xStar, yStar))) := by
  let c₁ := extChartAt I₁ xStar; let c₂ := extChartAt I₂ yStar
  let c := extChartAt (I₁.prod I₂) (xStar, yStar); let u₀ := (c₁ xStar, c₂ yStar)
  obtain ⟨_, _, hV₁, hV₂, hxV₁, hyV₂, hgradY_cd⟩ := contMDiffOn_gradY I₁ I₂ hf
  let η : M₁ × M₂ → E₂ := fun z ↦ (trivAt I₂ yStar ⟨z.2, gradY I₂ f z.1 z.2⟩).2
  have hη_md : MDifferentiableAt (I₁.prod I₂) 𝓘(ℝ, E₂) η (xStar, yStar) :=
    (((trivAt I₂ yStar).mdifferentiableAt_totalSpace_iff I₂ _ ((trivAt I₂ yStar).mem_source.mpr
      (FiberBundle.mem_baseSet_trivializationAt' yStar))).mp ((hgradY_cd.contMDiffAt
      ((hV₁.prod hV₂).mem_nhds ⟨hxV₁, hyV₂⟩)).mdifferentiableAt one_ne_zero)).2
  let B := chartGradYXOp I₁ I₂ f xStar yStar
  have hsymm : c.symm u₀ = (xStar, yStar) := c.left_inv (mem_extChartAt_source (xStar, yStar))
  have hprod_fd : HasFDerivAt (fun p ↦ B p (η (c.symm p))) ((B u₀).comp (fderiv ℝ (η ∘ c.symm) u₀))
      u₀ := hasFDerivWithinAt_univ.mp <| HasFDerivWithinAt.clm_apply_of_eq_zero (c := B)
    (continuousAt_chartGradYXOp I₁ I₂ u₀ (mem_extChartAt_target xStar)
      (contDiffAt_chartFun I₁ I₂ hf)).continuousWithinAt
    hη_md.differentiableAt_comp_extChartAt_symm.hasFDerivAt.hasFDerivWithinAt (by
      simp [η, hsymm, hgradY, triv_snd_self]; rfl)
  let φ : M₁ × M₂ → E₁ := fun z ↦
    (trivAt I₁ xStar ⟨z.1, gradYX I₁ I₂ f z.1 z.2 (gradY I₂ f z.1 z.2)⟩).2
  have hchart_fd : HasFDerivAt (φ ∘ c.symm) ((B u₀).comp (fderiv ℝ (η ∘ c.symm) u₀)) u₀ := by
    refine hprod_fd.congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_extChartAt_target xStar).prod (isOpen_extChartAt_target
        yStar)).mem_nhds ⟨mem_extChartAt_target xStar, mem_extChartAt_target yStar⟩,
      (continuousAt_extChartAt_symm (I := I₁.prod I₂) (xStar, yStar)).preimage_mem_nhds
        (hsymm ▸ trivialization_gradYX_eq_chartGradYXOp I₁ I₂ hf)] with p hp hgrad
    dsimp only [Function.comp_apply, η, φ]
    rw [(Set.mem_preimage.mp hgrad) _, show (c₁ (c.symm p).1, c₂ (c.symm p).2) = p from
      Prod.ext (c₁.right_inv hp.1) (c₂.right_inv hp.2)]
  have hmf : mfderiv (I₁.prod I₂) 𝓘(ℝ, E₁) φ (xStar, yStar) =
      (gradYX I₁ I₂ f xStar yStar).comp (mvfderiv (I₁.prod I₂) η (xStar, yStar)) := by
    ext v; let ηv : TangentSpace I₂ yStar := mvfderiv (I₁.prod I₂) η (xStar, yStar) v
    have h0 := (trivialization_gradYX_eq_chartGradYXOp I₁ I₂ hf).self_of_nhds ηv
    rw [triv_snd_self I₁ xStar, triv_snd_self I₂ yStar] at h0
    have h1 : mvfderiv (I₁.prod I₂) φ (xStar, yStar) v =
        (fderiv ℝ (φ ∘ c.symm) u₀) (tangentSpaceCastModel (I₁.prod I₂) (xStar, yStar) v) := by
      rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]; rfl
    have h2 : (ηv : E₂) =
        (fderiv ℝ (η ∘ c.symm) u₀) (tangentSpaceCastModel (I₁.prod I₂) (xStar, yStar) v) := by
      rw [show (ηv : E₂) = mvfderiv (I₁.prod I₂) η (xStar, yStar) v from rfl,
        TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]; rfl
    have h3 : (fderiv ℝ (φ ∘ c.symm) u₀) (tangentSpaceCastModel (I₁.prod I₂) (xStar, yStar) v) =
        B u₀ (fderiv ℝ (η ∘ c.symm) u₀ (tangentSpaceCastModel (I₁.prod I₂) (xStar, yStar) v)) := by
      rw [hchart_fd.fderiv]; rfl
    exact h1.trans (h3.trans ((congrArg (B u₀) h2.symm).trans h0.symm))
  exact hmf ▸ (TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.mpr
    hchart_fd.differentiableAt).hasMFDerivAt
/-- **Critical-point differentiability of `gradYX(gradY)` (`Section 3.3`, lines 749–753)**. -/
theorem mdifferentiableAt_gradYX_gradY {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (xStar, yStar)) (hgradY : gradY I₂ f xStar yStar = 0) :
    MDifferentiableAt (I₁.prod I₂) I₁.tangent (fun z : M₁ × M₂ ↦ TotalSpace.mk' E₁ z.1
      (gradYX I₁ I₂ f z.1 z.2 (gradY I₂ f z.1 z.2))) (xStar, yStar) :=
  (mdifferentiableAt_totalSpace _ _).mpr
    ⟨mdifferentiableAt_fst, (hasMFDerivAt_triv_gradYX_gradY I₁ I₂ hf hgradY).mdifferentiableAt⟩
/-- **Critical-point differentiability of Asymptotic `τ`-SGA (`Section 3.3`, lines 749–753)**. -/
theorem mdifferentiableAt_asympSgaVec1 (γ θ : ℝ) {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂}
    (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f) (hgradY : gradY I₂ f xStar yStar = 0) :
    MDifferentiableAt (I₁.prod I₂) I₁.tangent (fun z : M₁ × M₂ ↦ TotalSpace.mk' E₁ z.1
      (asympSgaVec1 I₁ I₂ γ θ f z.1 z.2)) (xStar, yStar) :=
  (mdifferentiableAt_add_smul_totalSpace (-γ) (-γ * θ) ((contMDiff_gradX I₁ I₂ hf
    (xStar, yStar)).mdifferentiableAt one_ne_zero) (mdifferentiableAt_gradYX_gradY I₁ I₂
    (hf (xStar, yStar)) hgradY)).congr_of_eventuallyEq (.of_forall fun _ ↦ by
      simp [asympSgaVec1, smul_add, smul_smul, mul_comm])
end C2Regularity

section LinearOperators
/-- Block linear operator `M_g` of `τ`-GDA on `T_{xStar} M₁ × T_{yStar} M₂` (`eq:lintransform`). -/
def mgOpBlock (τ : ℝ) (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) :
    (TangentSpace I₁ xStar × TangentSpace I₂ yStar) →L[ℝ]
      (TangentSpace I₁ xStar × TangentSpace I₂ yStar) := gdaJacobianBlock I₁ I₂ τ f xStar yStar
@[simp] theorem mgOpBlock_apply (τ : ℝ) (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) (δ :
    TangentSpace I₁ xStar) (η : TangentSpace I₂ yStar) : mgOpBlock I₁ I₂ τ f xStar yStar (δ, η) =
    (-hessX I₁ f xStar yStar δ + -gradYX I₁ I₂ f xStar yStar η, τ • gradXY I₁ I₂ f xStar yStar δ +
      τ • hessY I₂ f xStar yStar η) := rfl
/-- Intrinsic linear operator `M_g` on `TangentSpace (I₁.prod I₂) (xStar, yStar)`. -/
def mgOp (τ : ℝ) (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) : TangentSpace (I₁.prod I₂)
    (xStar, yStar) →L[ℝ] TangentSpace (I₁.prod I₂) (xStar, yStar) :=
  (tangentSpaceProdEquiv (I := I₁) (J := I₂) (xStar, yStar)).symm.toContinuousLinearMap ∘L
    mgOpBlock I₁ I₂ τ f xStar yStar ∘L
    (tangentSpaceProdEquiv (I := I₁) (J := I₂) (xStar, yStar)).toContinuousLinearMap
theorem mgOp_apply (τ : ℝ) (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) (w : TangentSpace
    (I₁.prod I₂) (xStar, yStar)) : mgOp I₁ I₂ τ f xStar yStar w = (tangentSpaceProdEquiv (I := I₁)
    (J := I₂) (xStar, yStar)).symm (mgOpBlock I₁ I₂ τ f xStar yStar (tangentSpaceProdEquiv (I := I₁)
    (J := I₂) (xStar, yStar) w)) := rfl
/-- Block operator `M_s = M_g + θ [[-B Bᵀ, B A], [0, 0]]` on `T_{xStar} M₁ × T_{yStar} M₂`. -/
def msOpBlock (τ θ : ℝ) (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) :
    (TangentSpace I₁ xStar × TangentSpace I₂ yStar) →L[ℝ]
      (TangentSpace I₁ xStar × TangentSpace I₂ yStar) := mgOpBlock I₁ I₂ τ f xStar yStar +
  θ • (((-(gradYX I₁ I₂ f xStar yStar ∘L gradXY I₁ I₂ f xStar yStar)).comp (.fst ℝ _ _) +
    (-(gradYX I₁ I₂ f xStar yStar ∘L hessY I₂ f xStar yStar)).comp (.snd ℝ _ _)).prod 0)
@[simp] theorem msOpBlock_apply (τ θ : ℝ) (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) (δ :
    TangentSpace I₁ xStar) (η : TangentSpace I₂ yStar) : msOpBlock I₁ I₂ τ θ f xStar yStar (δ, η) =
    (-hessX I₁ f xStar yStar δ - gradYX I₁ I₂ f xStar yStar η - θ • (gradYX I₁ I₂ f xStar yStar
      (gradXY I₁ I₂ f xStar yStar δ) + gradYX I₁ I₂ f xStar yStar (hessY I₂ f xStar yStar η)),
      τ • gradXY I₁ I₂ f xStar yStar δ + τ • hessY I₂ f xStar yStar η) := by
  simp only [msOpBlock, mgOpBlock_apply, add_apply, smul_apply, ContinuousLinearMap.prod_apply,
    zero_apply, comp_apply, neg_apply, coe_fst', coe_snd', Prod.smul_mk, Prod.mk_add_mk, smul_zero,
    add_zero]; ext <;> module
/-- Intrinsic linear operator `M_s` on `TangentSpace (I₁.prod I₂) (xStar, yStar)`. -/
def msOp (τ θ : ℝ) (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) : TangentSpace (I₁.prod I₂)
    (xStar, yStar) →L[ℝ] TangentSpace (I₁.prod I₂) (xStar, yStar) :=
  (tangentSpaceProdEquiv (I := I₁) (J := I₂) (xStar, yStar)).symm.toContinuousLinearMap ∘L
    msOpBlock I₁ I₂ τ θ f xStar yStar ∘L
    (tangentSpaceProdEquiv (I := I₁) (J := I₂) (xStar, yStar)).toContinuousLinearMap
theorem msOp_apply (τ θ : ℝ) (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) (w : TangentSpace
    (I₁.prod I₂) (xStar, yStar)) : msOp I₁ I₂ τ θ f xStar yStar w = (tangentSpaceProdEquiv (I := I₁)
    (J := I₂) (xStar, yStar)).symm (msOpBlock I₁ I₂ τ θ f xStar yStar (tangentSpaceProdEquiv
    (I := I₁) (J := I₂) (xStar, yStar) w)) := rfl

section DtStarFormulas
variable [I₁.Boundaryless] [I₂.Boundaryless]
omit [FiniteDimensional ℝ E₁] [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)] in
private lemma dtStar_gdaVec_p2 (τ γ : ℝ) {f : M₁ × M₂ → ℝ} (xStar : M₁) (yStar : M₂)
    (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f) : partialDerivX I₁ I₂ (gdaVec2 I₂ τ γ f) xStar yStar =
      (τ * γ) • gradXY I₁ I₂ f xStar yStar ∧ leviCivitaConnection I₂ M₂ (gdaVec2 I₂ τ γ f xStar)
      yStar = (τ * γ) • hessY I₂ f xStar yStar := ⟨by
  ext δ; rw [partialDerivX_def, smul_apply, gradXY_def, partialDerivX_def]
  exact congrArg (· δ) (TauCeti.mvfderiv_const_smul (𝕜 := ℝ) (I := I₁)
    (mdifferentiableAt_gradY I₁ I₂ (hf (xStar, yStar))) (τ * γ)), by
  ext η; exact (leviCivitaConnection_const_smul I₂ (((contMDiff_gradY I₁ I₂ hf (xStar, yStar)).comp
    yStar (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero) (τ * γ)
    η).trans (by rw [hessY_def, mhessianOp_def]; rfl)⟩
/-- **Section 3.2 (`eq:lintransform`)**: `dtStar` of `τ`-GDA equals `id + γ • mgOp`. -/
theorem dtStar_gdaVec_eq (τ γ : ℝ) {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂}
    (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f) : dtStar I₁ I₂ (gdaVec1 I₁ γ f) (gdaVec2 I₂ τ γ f)
    xStar yStar = ContinuousLinearMap.id ℝ _ + γ • mgOp I₁ I₂ τ f xStar yStar := by
  have h11 : leviCivitaConnection I₁ M₁ (fun x ↦ gdaVec1 I₁ γ f x yStar) xStar = -γ • hessX I₁ f
      xStar yStar := by
    ext δ; rw [smul_apply, neg_smul]; exact (leviCivitaConnection_const_smul I₁
      (((contMDiff_gradX I₁ I₂ hf (xStar, yStar)).comp xStar (contMDiffAt_id.prodMk
        contMDiffAt_const)).mdifferentiableAt one_ne_zero) (-γ) δ).trans
      (by rw [hessX_def, mhessianOp_def, neg_smul]; rfl)
  have h12 : partialDerivY I₁ I₂ (gdaVec1 I₁ γ f) xStar yStar = -γ • gradYX I₁ I₂ f xStar yStar
      := by
    ext η; rw [partialDerivY_def, gradYX_def, partialDerivY_def]
    change mvfderiv I₂ (fun y' ↦ (-γ) • gradX I₁ f xStar y') yStar η = _
    rw [TauCeti.mvfderiv_const_smul (𝕜 := ℝ) (I := I₂)
      (mdifferentiableAt_gradX I₁ I₂ (hf (xStar, yStar))) (-γ), smul_apply, neg_smul]
  obtain ⟨h21, h22⟩ := dtStar_gdaVec_p2 I₁ I₂ τ γ xStar yStar hf
  ext w; apply (tangentSpaceProdEquiv (I := I₁) (J := I₂) (xStar, yStar)).injective
  rw [dtStar_apply, add_apply, ContinuousLinearMap.id_apply, smul_apply, mgOp_apply, map_add,
    map_smul, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  set p := tangentSpaceProdEquiv (I := I₁) (J := I₂) (xStar, yStar) w
  have hdt : dtStarBlock I₁ I₂ (gdaVec1 I₁ γ f) (gdaVec2 I₂ τ γ f) xStar yStar p =
      dtStarBlock I₁ I₂ (gdaVec1 I₁ γ f) (gdaVec2 I₂ τ γ f) xStar yStar (p.1, p.2) := rfl
  have hmg : mgOpBlock I₁ I₂ τ f xStar yStar p =
      mgOpBlock I₁ I₂ τ f xStar yStar (p.1, p.2) := rfl
  rw [hdt, hmg, dtStarBlock_apply, mgOpBlock_apply, h11, h12, h21, h22]
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, neg_apply, smul_apply,
      neg_smul] <;> module
private lemma triv_gradYX_gradY_comp_chain {EP HP P : Type*} [NormedAddCommGroup EP]
    [NormedSpace ℝ EP] [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P]
    [ChartedSpace HP P] {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂} (hf : ContMDiff (I₁.prod I₂)
      𝓘(ℝ) 2 f) (hgradY : gradY I₂ f xStar yStar = 0) (γ : P → M₁ × M₂) {p₀ : P} (hγ :
      MDifferentiableAt IP (I₁.prod I₂) γ p₀) (hγ₀ : γ p₀ = (xStar, yStar)) (v : TangentSpace IP p₀)
    : mvfderiv IP (fun p ↦ (trivAt I₁ xStar ⟨(γ p).1, gradYX I₁ I₂ f (γ p).1 (γ p).2 (gradY I₂ f
        (γ p).1 (γ p).2)⟩).2) p₀ v = gradYX I₁ I₂ f xStar yStar (mvfderiv IP (fun p ↦ (trivAt I₂
        yStar ⟨(γ p).2, gradY I₂ f (γ p).1 (γ p).2⟩).2) p₀ v) := by
  let φ : M₁ × M₂ → E₁ := fun z ↦
    (trivAt I₁ xStar ⟨z.1, gradYX I₁ I₂ f z.1 z.2 (gradY I₂ f z.1 z.2)⟩).2
  let η : M₁ × M₂ → E₂ := fun z ↦ (trivAt I₂ yStar ⟨z.2, gradY I₂ f z.1 z.2⟩).2
  have hY_snd : MDifferentiableAt (I₁.prod I₂) 𝓘(ℝ, E₂) η (xStar, yStar) :=
    (((trivAt I₂ yStar).mdifferentiableAt_totalSpace_iff I₂ _ ((trivAt I₂ yStar).mem_source.mpr
      (FiberBundle.mem_baseSet_trivializationAt' yStar))).mp ((contMDiff_gradY I₁ I₂ hf
      (xStar, yStar)).mdifferentiableAt one_ne_zero)).2
  have htriv := hasMFDerivAt_triv_gradYX_gradY I₁ I₂ (hf (xStar, yStar)) hgradY
  have hL : ∀ z₀ : M₁ × M₂, z₀ = (xStar, yStar) → ∀ w : TangentSpace (I₁.prod I₂) z₀, mvfderiv
      (I₁.prod I₂) φ z₀ w = gradYX I₁ I₂ f xStar yStar (mvfderiv (I₁.prod I₂) η z₀ w) := by
    rintro _ rfl w; rw [mvfderiv_apply_eq_mfderiv_apply, htriv.mfderiv]; rfl
  change mvfderiv IP (φ ∘ γ) p₀ v = gradYX I₁ I₂ f xStar yStar (mvfderiv IP (η ∘ γ) p₀ v)
  rw [mvfderiv_comp_apply p₀ (hγ₀ ▸ htriv.mdifferentiableAt) hγ,
    mvfderiv_comp_apply p₀ (hγ₀ ▸ hY_snd) hγ, hL (γ p₀) hγ₀ _]
private lemma asympSga_h11 (γ θ : ℝ) {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂} (hf : ContMDiff
      (I₁.prod I₂) 𝓘(ℝ) 2 f) (hgradY : gradY I₂ f xStar yStar = 0) : leviCivitaConnection I₁ M₁
    (fun x ↦ asympSgaVec1 I₁ I₂ γ θ f x yStar) xStar = -γ • (hessX I₁ f xStar yStar + θ •
      (gradYX I₁ I₂ f xStar yStar ∘L gradXY I₁ I₂ f xStar yStar)) := by
  let g : (x : M₁) → TangentSpace I₁ x := fun x ↦ gradX I₁ f x yStar
  let W : (x : M₁) → TangentSpace I₁ x := fun x ↦ gradYX I₁ I₂ f x yStar (gradY I₂ f x yStar)
  have hX_md : MDiffAt (T% g) xStar := ((contMDiff_gradX I₁ I₂ hf (xStar, yStar)).comp xStar
    (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt one_ne_zero
  have hW_md : MDiffAt (T% W) xStar := (mdifferentiableAt_gradYX_gradY I₁ I₂ (hf (xStar, yStar))
    hgradY).comp xStar (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  ext δ; rw [smul_apply, neg_smul]
  have hW_deriv : mvfderiv I₁ (fun x ↦ (trivAt I₁ xStar ⟨x, W x⟩).2) xStar δ =
      (gradYX I₁ I₂ f xStar yStar ∘L gradXY I₁ I₂ f xStar yStar) δ :=
    (triv_gradYX_gradY_comp_chain I₁ I₂ hf hgradY (fun x ↦ (x, yStar))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const) rfl δ).trans
      (congrArg (gradYX I₁ I₂ f xStar yStar) (congrArg
        (fun fn : M₁ → TangentSpace I₂ yStar ↦ mvfderiv I₁ fn xStar δ)
        (funext fun p ↦ triv_snd_self I₂ yStar _)))
  change leviCivitaConnection I₁ M₁ (fun x ↦ (-γ) • (g x + θ • W x)) xStar δ = _
  rw [leviCivitaConnection_const_smul I₁ ((mdifferentiableAt_add_smul_totalSpace 1 θ hX_md
      hW_md).congr_of_eventuallyEq (.of_forall fun _ ↦ by simp only [one_smul])) (-γ) δ,
    show (fun x ↦ g x + θ • W x) = g + (fun x ↦ θ • W x) from rfl, congrArg (· δ)
      ((leviCivitaConnection I₁ M₁).isCovariantDerivativeOnUniv.add hX_md
      ((mdifferentiableAt_add_smul_totalSpace 0 θ hX_md hW_md).congr_of_eventuallyEq
        (.of_forall fun _ ↦ by simp only [zero_smul, zero_add])) (Set.mem_univ _)),
    add_apply, leviCivitaConnection_const_smul I₁ hW_md θ δ,
    leviCivitaConnection_apply_of_eq_zero I₁ (by simp [W, hgradY]) hW_md δ, hW_deriv]
  have hgx : (leviCivitaConnection I₁ M₁) g xStar δ = hessX I₁ f xStar yStar δ := by
    rw [hessX_def, mhessianOp_def]; rfl
  rw [hgx]; simp only [add_apply, smul_apply, neg_smul]
private lemma asympSga_h12 (γ θ : ℝ) {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂} (hf : ContMDiff
      (I₁.prod I₂) 𝓘(ℝ) 2 f) (hgradY : gradY I₂ f xStar yStar = 0) : partialDerivY I₁ I₂
    (asympSgaVec1 I₁ I₂ γ θ f) xStar yStar = -γ • (gradYX I₁ I₂ f xStar yStar + θ • (gradYX I₁ I₂
      f xStar yStar ∘L hessY I₂ f xStar yStar)) := by
  let W : M₂ → TangentSpace I₁ xStar := fun y ↦ gradYX I₁ I₂ f xStar y (gradY I₂ f xStar y)
  have hX_md := mdifferentiableAt_gradX I₁ I₂ (hf (xStar, yStar))
  have hW_eq : W = fun y ↦ (trivAt I₁ xStar ⟨xStar, W y⟩).2 := funext fun _ ↦ (triv_snd_self I₁
    xStar _).symm
  have hW_md : MDifferentiableAt I₂ 𝓘(ℝ, TangentSpace I₁ xStar) W yStar := hW_eq ▸
    (((trivAt I₁ xStar).mdifferentiableAt_totalSpace_iff I₁ _ ((trivAt I₁ xStar).mem_source.mpr
      (FiberBundle.mem_baseSet_trivializationAt' xStar))).mp ((mdifferentiableAt_gradYX_gradY I₁ I₂
      (hf (xStar, yStar)) hgradY).comp yStar (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
      ).2
  ext η; rw [partialDerivY_def, smul_apply, neg_smul]
  change mvfderiv I₂ (fun y ↦ (-γ) • (gradX I₁ f xStar y + θ • W y)) yStar η = _
  rw [show mvfderiv I₂ (fun y ↦ (-γ) • (gradX I₁ f xStar y + θ • W y)) yStar = (-γ) • (mvfderiv I₂
      (fun y ↦ gradX I₁ f xStar y) yStar + θ • mvfderiv I₂ W yStar) from by
    simpa only [Pi.smul_def, Pi.add_def] using
      (TauCeti.mvfderiv_const_smul (I := I₂) (hX_md.add (hW_md.const_smul θ)) (-γ)).trans
        (congrArg ((-γ) • ·) ((mvfderiv_fun_add (I := I₂) hX_md (hW_md.const_smul θ)).trans
          (congrArg (_ + ·) (TauCeti.mvfderiv_const_smul (I := I₂) hW_md θ)))),
    smul_apply, add_apply, smul_apply, show mvfderiv I₂ W yStar η = gradYX I₁ I₂ f xStar yStar
      (hessY I₂ f xStar yStar η) from (congrArg (fun g ↦ mvfderiv I₂ g yStar η) hW_eq).trans
      ((triv_gradYX_gradY_comp_chain I₁ I₂ hf hgradY (Prod.mk xStar)
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id) rfl η).trans (by
      rw [← leviCivitaConnection_apply_of_eq_zero I₂ hgradY (((contMDiff_gradY I₁ I₂ hf
        (xStar, yStar)).mdifferentiableAt one_ne_zero).comp yStar
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) η, hessY_def, mhessianOp_def]
      rfl)), ← partialDerivY_def, ← gradYX_def]
  simp only [add_apply, smul_apply, neg_smul, comp_apply, smul_add, smul_smul]; module
/-- **Section 3.3 (`eq:lintransformAsympSGA`, lines 755–758)**: at any `(xStar, yStar)` of a `C²`
function `f` with `grad_y f(xStar, yStar) = 0`, `dtStar` of Asymptotic `τ`-SGA equals
`id + γ • msOp`. -/
theorem dtStar_asympSgaVec_eq (τ γ θ : ℝ) {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂}
    (hf : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 2 f) (hgradY : gradY I₂ f xStar yStar = 0) :
    dtStar I₁ I₂ (asympSgaVec1 I₁ I₂ γ θ f) (gdaVec2 I₂ τ γ f) xStar yStar =
      ContinuousLinearMap.id ℝ _ + γ • msOp I₁ I₂ τ θ f xStar yStar := by
  obtain ⟨h21, h22⟩ := dtStar_gdaVec_p2 I₁ I₂ τ γ xStar yStar hf
  ext w; apply (tangentSpaceProdEquiv (I := I₁) (J := I₂) (xStar, yStar)).injective
  rw [dtStar_apply, add_apply, ContinuousLinearMap.id_apply, smul_apply, msOp_apply, map_add,
    map_smul, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  set p := tangentSpaceProdEquiv (I := I₁) (J := I₂) (xStar, yStar) w
  have hdt : dtStarBlock I₁ I₂ (asympSgaVec1 I₁ I₂ γ θ f) (gdaVec2 I₂ τ γ f) xStar yStar p =
      dtStarBlock I₁ I₂ (asympSgaVec1 I₁ I₂ γ θ f) (gdaVec2 I₂ τ γ f) xStar yStar
        (p.1, p.2) := rfl
  have hms : msOpBlock I₁ I₂ τ θ f xStar yStar p =
      msOpBlock I₁ I₂ τ θ f xStar yStar (p.1, p.2) := rfl
  rw [hdt, hms, dtStarBlock_apply, msOpBlock_apply, asympSga_h11 I₁ I₂ γ θ hf hgradY,
    asympSga_h12 I₁ I₂ γ θ hf hgradY, h21, h22]
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_apply, neg_apply,
      smul_apply, comp_apply, neg_smul] <;> module
end DtStarFormulas
end LinearOperators
end RegularityAndLinearization
end SharedProducts
end Papers.arxiv_2405_13392

/-! ### 4. Orthonormal Tangent Basis Matrices & Appendix H Metric Similarity -/
public section
namespace Papers.arxiv_2405_13392
section OrthBases
/-- Orthonormal basis of `TangentSpace I x` indexed by `Fin (Module.finrank ℝ (TangentSpace I x))`.
Placed in `public section` (not `@[expose]`) because `stdOrthonormalBasis` is `@[no_expose]`. -/
def orthTangentBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (x : M) : Basis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x) :=
  (stdOrthonormalBasis ℝ (TangentSpace I x)).toBasis
theorem orthTangentBasis_orthonormal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (x : M) : Orthonormal ℝ (orthTangentBasis I
    x) := (stdOrthonormalBasis ℝ (TangentSpace I x)).orthonormal
/-- Product basis on `TangentSpace (I₁.prod I₂) (xStar, yStar)` from `orthTangentBasis`. -/
def orthProdBasis {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) {M₁ : Type*}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)] {E₂ : Type*} [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
    (I₂ : ModelWithCorners ℝ E₂ H₂) {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    (xStar : M₁) (yStar : M₂) : Basis (Fin (Module.finrank ℝ (TangentSpace I₁ xStar)) ⊕
      Fin (Module.finrank ℝ (TangentSpace I₂ yStar))) ℝ (TangentSpace (I₁.prod I₂) (xStar, yStar))
    := ((orthTangentBasis I₁ xStar).prod (orthTangentBasis I₂ yStar)).map
  (tangentSpaceProdEquiv (I := I₁) (J := I₂) (xStar, yStar)).symm.toLinearEquiv
end OrthBases

section OrthMatrices
open LinearMap (toMatrix toMatrix_apply toMatrix_comp toMatrix_id isHermitian_toMatrix_iff)
open Matrix (fromBlocks fromBlocks_multiply fromBlocks_one posSemidefRpow
  posSemidefRpow_mul_posSemidefRpow posSemidefRpow_zero_of_posDef posSemidefRpow_one
  isSymm_posSemidefRpow transpose_mul)
private lemma posDef_toMatrix_orth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) {T : V →L[ℝ] V}
    (hT_symm : T.toLinearMap.IsSymmetric) (hT_pos : IsOperatorPosDef T) :
    (toMatrix b.toBasis b.toBasis T.toLinearMap).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ((isHermitian_toMatrix_iff b).mpr hT_symm) fun v hv
    ↦ ?_
  rw [star_trivial]; let z : V := ∑ j, v j • b j
  have hz0 : z ≠ 0 := fun hz ↦ hv <| funext fun i ↦ by
    have hc : ⟪b i, z⟫_ℝ = v i := by
      simp [z, inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    rwa [hz, inner_zero_right, eq_comm] at hc
  have hid : dotProduct v (toMatrix b.toBasis b.toBasis T.toLinearMap *ᵥ v) = ⟪z, T z⟫_ℝ := by
    simp only [dotProduct, Matrix.mulVec, toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      b.repr_apply_apply, OrthonormalBasis.coe_toBasis, Finset.mul_sum, z, sum_inner,
      real_inner_smul_left, map_sum, inner_sum, map_smul, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change v i * (⟪b i, T (b j)⟫_ℝ * v j) = v i * (v j * ⟪b j, T (b i)⟫_ℝ)
    have hsym := hT_symm (b i) (b j); change ⟪T (b i), b j⟫_ℝ = ⟪b i, T (b j)⟫_ℝ at hsym
    rw [← hsym, real_inner_comm]; ring
  exact hid ▸ hT_pos z hz0
private lemma isSymmetric_neg_hessY {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] {E₂ : Type*} [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂]
    [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂] [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)] {f : M₁ × M₂ → ℝ}
    {xStar : M₁} {yStar : M₂} (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (xStar, yStar)) :
    (-hessY I₂ f xStar yStar).toLinearMap.IsSymmetric := fun u v ↦ by
  simp only [ContinuousLinearMap.coe_coe, neg_apply, inner_neg_left, inner_neg_right, neg_inj]
  exact isSymmetric_hessY I₂ (hf.comp yStar (contMDiffAt_const.prodMk contMDiffAt_id)) u v
section
variable {M₁ : Type*} {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
/-- Matrix `A = -Hess_y f(xStar, yStar)` in `orthTangentBasis I₂ yStar`. -/
def orthAMatrix (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) : Matrix (Fin (Module.finrank ℝ
    (TangentSpace I₂ yStar))) (Fin (Module.finrank ℝ (TangentSpace I₂ yStar))) ℝ := toMatrix
  (orthTangentBasis I₂ yStar) (orthTangentBasis I₂ yStar) (-hessY I₂ f xStar yStar).toLinearMap
theorem orthAMatrix_def (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) : orthAMatrix I₂ f xStar yStar =
    toMatrix (orthTangentBasis I₂ yStar) (orthTangentBasis I₂ yStar)
      (-hessY I₂ f xStar yStar).toLinearMap := rfl
theorem orthAMatrix_isHermitian {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] {f : M₁ × M₂ → ℝ} {xStar : M₁} {yStar : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (xStar, yStar)) :
    (orthAMatrix I₂ f xStar yStar).IsHermitian :=
  (isHermitian_toMatrix_iff (stdOrthonormalBasis ℝ _)).mpr (isSymmetric_neg_hessY hf)
end
section
variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) {M₁ : Type*}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)] {M₂ : Type*}
/-- Matrix `C = Hess_x f(xStar, yStar)` in `orthTangentBasis I₁ xStar`. -/
def orthCMatrix (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) : Matrix (Fin (Module.finrank ℝ
    (TangentSpace I₁ xStar))) (Fin (Module.finrank ℝ (TangentSpace I₁ xStar))) ℝ := toMatrix
  (orthTangentBasis I₁ xStar) (orthTangentBasis I₁ xStar) (hessX I₁ f xStar yStar).toLinearMap
theorem orthCMatrix_def (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) : orthCMatrix I₁ f xStar yStar =
    toMatrix (orthTangentBasis I₁ xStar) (orthTangentBasis I₁ xStar)
      (hessX I₁ f xStar yStar).toLinearMap := rfl
theorem orthCMatrix_isHermitian {E₂ : Type*} [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] {f : M₁ × M₂ → ℝ} {xStar : M₁}
    {yStar : M₂} (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (xStar, yStar)) :
    (orthCMatrix I₁ f xStar yStar).IsHermitian := (isHermitian_toMatrix_iff
  (stdOrthonormalBasis ℝ _)).mpr (isSymmetric_hessX I₁ (hf.comp xStar (contMDiffAt_id.prodMk
    contMDiffAt_const)))
end
section
variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) {M₁ : Type*}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) {M₂ : Type*}
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
section
omit [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
omit [IsManifold I₂ 2 M₂] in
/-- Matrix `B = grad²_{yx} f(xStar, yStar)` from `orthTangentBasis I₂` to `orthTangentBasis I₁`. -/
def orthBMatrix (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) : Matrix (Fin (Module.finrank ℝ
    (TangentSpace I₁ xStar))) (Fin (Module.finrank ℝ (TangentSpace I₂ yStar))) ℝ := toMatrix
  (orthTangentBasis I₂ yStar) (orthTangentBasis I₁ xStar) (gradYX I₁ I₂ f xStar yStar).toLinearMap
omit [IsManifold I₂ 2 M₂] in
theorem orthBMatrix_def (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) : orthBMatrix I₁ I₂ f xStar
    yStar = toMatrix (orthTangentBasis I₂ yStar) (orthTangentBasis I₁ xStar) (gradYX I₁ I₂ f xStar
      yStar).toLinearMap := rfl
theorem toMatrix_gradXY_orthTangentBasis [I₁.Boundaryless] [I₂.Boundaryless] {f : M₁ × M₂ → ℝ}
    {xStar : M₁} {yStar : M₂} (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (xStar, yStar)) :
    toMatrix (orthTangentBasis I₁ xStar) (orthTangentBasis I₂ yStar) (gradXY I₁ I₂ f xStar
      yStar).toLinearMap = (orthBMatrix I₁ I₂ f xStar yStar)ᵀ := by
  ext j i; rw [Matrix.transpose_apply, orthBMatrix_def]
  let b₁ := stdOrthonormalBasis ℝ (TangentSpace I₁ xStar)
  let b₂ := stdOrthonormalBasis ℝ (TangentSpace I₂ yStar)
  change toMatrix b₁.toBasis b₂.toBasis (gradXY I₁ I₂ f xStar yStar).toLinearMap j i =
    toMatrix b₂.toBasis b₁.toBasis (gradYX I₁ I₂ f xStar yStar).toLinearMap i j
  simp only [toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, b₁.repr_apply_apply,
    b₂.repr_apply_apply, OrthonormalBasis.coe_toBasis, real_inner_comm]
  exact inner_gradXY_eq_inner_gradYX I₁ I₂ hf (b₁ i) (b₂ j)
omit [IsManifold I₁ 2 M₁] [IsManifold I₂ 2 M₂] in
private lemma toMatrix_orthProdBlock {xStar : M₁} {yStar : M₂} (T₁₁ : TangentSpace I₁ xStar →L[ℝ]
      TangentSpace I₁ xStar) (T₁₂ : TangentSpace I₂ yStar →L[ℝ] TangentSpace I₁ xStar) (T₂₁ :
      TangentSpace I₁ xStar →L[ℝ] TangentSpace I₂ yStar) (T₂₂ : TangentSpace I₂ yStar →L[ℝ]
      TangentSpace I₂ yStar) (Bblk : (TangentSpace I₁ xStar × TangentSpace I₂ yStar) →L[ℝ]
      (TangentSpace I₁ xStar × TangentSpace I₂ yStar)) (hBblk : ∀ δ η, Bblk (δ, η) = (T₁₁ δ + T₁₂ η,
      T₂₁ δ + T₂₂ η)) : let b₁ := orthTangentBasis I₁ xStar; let b₂ := orthTangentBasis I₂ yStar
    toMatrix (orthProdBasis I₁ I₂ xStar yStar) (orthProdBasis I₁ I₂ xStar yStar)
      ((tangentSpaceProdEquiv (I := I₁) (J := I₂) (xStar, yStar)).symm.toContinuousLinearMap ∘L
        Bblk ∘L (tangentSpaceProdEquiv (I := I₁) (J := I₂)
          (xStar, yStar)).toContinuousLinearMap).toLinearMap = fromBlocks
      (toMatrix b₁ b₁ T₁₁.toLinearMap) (toMatrix b₂ b₁ T₁₂.toLinearMap)
      (toMatrix b₁ b₂ T₂₁.toLinearMap) (toMatrix b₂ b₂ T₂₂.toLinearMap) := by
  ext (i | i) (j | j) <;> simp [orthProdBasis, toMatrix_apply, hBblk, map_zero, add_zero, zero_add]
end
theorem toMatrix_mgOp_orthProdBasis [I₁.Boundaryless] [I₂.Boundaryless] (τ : ℝ) {f : M₁ × M₂ → ℝ}
    {xStar : M₁} {yStar : M₂} (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (xStar, yStar)) :
    toMatrix (orthProdBasis I₁ I₂ xStar yStar) (orthProdBasis I₁ I₂ xStar yStar) (mgOp I₁ I₂ τ f
      xStar yStar).toLinearMap = gdaMatrix τ (orthAMatrix I₂ f xStar yStar) (orthBMatrix I₁ I₂ f
      xStar yStar) (orthCMatrix I₁ f xStar yStar) := by
  rw [mgOp, toMatrix_orthProdBlock I₁ I₂ (-hessX I₁ f xStar yStar) (-gradYX I₁ I₂ f xStar yStar)
    (τ • gradXY I₁ I₂ f xStar yStar) (τ • hessY I₂ f xStar yStar) _ (fun _ _ ↦ rfl), gdaMatrix_def,
    show toMatrix _ _ (τ • gradXY I₁ I₂ f xStar yStar).toLinearMap = τ • (orthBMatrix I₁ I₂ f xStar
      yStar)ᵀ from by rw [← toMatrix_gradXY_orthTangentBasis I₁ I₂ hf, ← map_smul]; rfl,
    show toMatrix _ _ (τ • hessY I₂ f xStar yStar).toLinearMap = -τ • orthAMatrix I₂ f xStar yStar
      from by rw [orthAMatrix_def, show (τ • hessY I₂ f xStar yStar).toLinearMap = (-τ) •
        (-hessY I₂ f xStar yStar).toLinearMap from by ext; simp [neg_smul], map_smul, neg_smul],
    show toMatrix _ _ (-hessX I₁ f xStar yStar).toLinearMap = -orthCMatrix I₁ f xStar yStar from by
      rw [orthCMatrix_def, ← map_neg]; rfl,
    show toMatrix _ _ (-gradYX I₁ I₂ f xStar yStar).toLinearMap = -orthBMatrix I₁ I₂ f xStar yStar
      from by rw [orthBMatrix_def, ← map_neg]; rfl]
theorem toMatrix_msOp_orthProdBasis [I₁.Boundaryless] [I₂.Boundaryless] (τ θ : ℝ) {f : M₁ × M₂ → ℝ}
    {xStar : M₁} {yStar : M₂} (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (xStar, yStar)) :
    toMatrix (orthProdBasis I₁ I₂ xStar yStar) (orthProdBasis I₁ I₂ xStar yStar) (msOp I₁ I₂ τ θ f
      xStar yStar).toLinearMap = gdaMatrix τ (orthAMatrix I₂ f xStar yStar) (orthBMatrix I₁ I₂ f
      xStar yStar) (orthCMatrix I₁ f xStar yStar) + θ • fromBlocks (-(orthBMatrix I₁ I₂ f xStar
      yStar * (orthBMatrix I₁ I₂ f xStar yStar)ᵀ)) (orthBMatrix I₁ I₂ f xStar yStar * orthAMatrix I₂
      f xStar yStar) 0 0 := by
  let b₁ := orthTangentBasis I₁ xStar; let b₂ := orthTangentBasis I₂ yStar
  let A := orthAMatrix I₂ f xStar yStar; let B := orthBMatrix I₁ I₂ f xStar yStar
  let C := orthCMatrix I₁ f xStar yStar
  let T₁₁ := -hessX I₁ f xStar yStar - θ • (gradYX I₁ I₂ f xStar yStar ∘L gradXY I₁ I₂ f xStar
    yStar)
  let T₁₂ := -gradYX I₁ I₂ f xStar yStar - θ • (gradYX I₁ I₂ f xStar yStar ∘L hessY I₂ f xStar
    yStar)
  have hT₁₁ : toMatrix b₁ b₁ T₁₁.toLinearMap = -C - θ • (B * Bᵀ) := by
    rw [show C = _ from orthCMatrix_def _ _ _ _, ← toMatrix_gradXY_orthTangentBasis I₁ I₂ hf,
      show B = _ from orthBMatrix_def _ _ _ _ _, ← toMatrix_comp b₁ b₂ b₁]
    ext i j; simp [T₁₁, toMatrix_apply, map_sub, map_neg, map_smul]; ring
  have hT₁₂ : toMatrix b₂ b₁ T₁₂.toLinearMap = -B + θ • (B * A) := by
    rw [show B = _ from orthBMatrix_def _ _ _ _ _, show A = _ from orthAMatrix_def _ _ _ _,
      ← toMatrix_comp b₂ b₂ b₁]
    ext i j; simp [T₁₂, toMatrix_apply, map_sub, map_neg, map_smul]; ring
  rw [msOp, toMatrix_orthProdBlock I₁ I₂ T₁₁ T₁₂ (τ • gradXY I₁ I₂ f xStar yStar)
    (τ • hessY I₂ f xStar yStar) (msOpBlock I₁ I₂ τ θ f xStar yStar) (fun δ η ↦ Prod.ext (by
      simp [msOpBlock_apply, T₁₁, T₁₂, sub_eq_add_neg, add_assoc, add_left_comm, add_comm])
      (by simp only [msOpBlock_apply, smul_apply])), hT₁₁, hT₁₂,
    show toMatrix b₁ b₂ (τ • gradXY I₁ I₂ f xStar yStar).toLinearMap = τ • Bᵀ from by
      rw [← toMatrix_gradXY_orthTangentBasis I₁ I₂ hf, ← map_smul]; rfl,
    show toMatrix b₂ b₂ (τ • hessY I₂ f xStar yStar).toLinearMap = -τ • A from by
      rw [show A = _ from orthAMatrix_def _ _ _ _, show (τ • hessY I₂ f xStar yStar).toLinearMap =
        (-τ) • (-hessY I₂ f xStar yStar).toLinearMap from by ext; simp [neg_smul], map_smul,
        neg_smul], gdaMatrix_def]
  ext (i | i) (j | j) <;> simp [A, B, C, sub_eq_add_neg]
/-- If `(xStar, yStar)` is a DNE of a `C²` function `f`, then `orthA` and `orthC` are p.d. -/
theorem posDef_orthAC_of_isDNE {f : M₁ × M₂ → ℝ} {xStar : M₁}
    {yStar : M₂} (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (xStar, yStar)) (hdne : IsDNE I₁ I₂ f
      xStar yStar) : (orthAMatrix I₂ f xStar yStar).PosDef ∧ (orthCMatrix I₁ f xStar yStar).PosDef
    := ⟨posDef_toMatrix_orth (stdOrthonormalBasis ℝ _) (isSymmetric_neg_hessY hf)
      hdne.neg_hessY_posDef, posDef_toMatrix_orth (stdOrthonormalBasis ℝ _) (isSymmetric_hessX I₁
      (hf.comp xStar (contMDiffAt_id.prodMk contMDiffAt_const))) hdne.hessX_posDef⟩
/-- If `(xStar, yStar)` is a DSE of `f`, `(orthA, orthB, orthC)` satisfies `AssumptionWorking`. -/
theorem assumptionWorking_orth_of_isDSE [I₁.Boundaryless] [I₂.Boundaryless] {f : M₁ × M₂ → ℝ}
    {xStar : M₁} {yStar : M₂} (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (xStar, yStar)) (hdse :
      IsDSE I₁ I₂ f xStar yStar) : AssumptionWorking (orthAMatrix I₂ f xStar yStar) (orthBMatrix I₁
      I₂ f xStar yStar) (orthCMatrix I₁ f xStar yStar) := by
  have hA_symm := isSymmetric_neg_hessY hf
  have hinv_neg : (hessY I₂ f xStar yStar).inverse = -(-hessY I₂ f xStar yStar).inverse := by
    simpa using inverse_neg_of_isInvertible hdse.neg_hessY_posDef.isInvertible
  let b₁ := orthTangentBasis I₁ xStar; let b₂ := orthTangentBasis I₂ yStar
  have hAinv : (orthAMatrix I₂ f xStar yStar)⁻¹ = toMatrix b₂ b₂ (-hessY I₂ f xStar
      yStar).inverse.toLinearMap := Matrix.inv_eq_right_inv (by
    rw [orthAMatrix_def, ← toMatrix_comp b₂ b₂ b₂, show (-hessY I₂ f xStar yStar).toLinearMap.comp
      (-hessY I₂ f xStar yStar).inverse.toLinearMap = LinearMap.id from LinearMap.ext fun v ↦
        hdse.neg_hessY_posDef.isInvertible.self_apply_inverse v, toMatrix_id])
  have hSchur_mat : orthCMatrix I₁ f xStar yStar + orthBMatrix I₁ I₂ f xStar yStar * (orthAMatrix I₂
      f xStar yStar)⁻¹ * (orthBMatrix I₁ I₂ f xStar yStar)ᵀ = toMatrix b₁ b₁ (hessX I₁ f xStar yStar
      - gradYX I₁ I₂ f xStar yStar ∘L (hessY I₂ f xStar yStar).inverse ∘L gradXY I₁ I₂ f xStar
      yStar).toLinearMap := by
    rw [hAinv, ← toMatrix_gradXY_orthTangentBasis I₁ I₂ hf, orthBMatrix_def, orthCMatrix_def,
      Matrix.mul_assoc, ← toMatrix_comp b₁ b₂ b₂, ← toMatrix_comp b₁ b₂ b₁, hinv_neg]
    ext i j; simp [toMatrix_apply]; ring
  have hSchur_symm : (hessX I₁ f xStar yStar - gradYX I₁ I₂ f xStar yStar ∘L (hessY I₂ f xStar
      yStar).inverse ∘L gradXY I₁ I₂ f xStar yStar).toLinearMap.IsSymmetric := fun u v ↦ by
    have hX := isSymmetric_hessX I₁ (hf.comp xStar (contMDiffAt_id.prodMk contMDiffAt_const)) u v
    have hinv_symm (w₁ w₂ : TangentSpace I₂ yStar) : ⟪(-hessY I₂ f xStar yStar).inverse w₁, w₂⟫_ℝ
        = ⟪w₁, (-hessY I₂ f xStar yStar).inverse w₂⟫_ℝ := by
      nth_rw 1 [← hdse.neg_hessY_posDef.isInvertible.self_apply_inverse w₂]
      exact (hA_symm _ _).symm.trans (congrArg (⟪·, _⟫_ℝ)
        (hdse.neg_hessY_posDef.isInvertible.self_apply_inverse w₁))
    simp only [ContinuousLinearMap.coe_coe, sub_apply, ContinuousLinearMap.comp_apply,
      inner_sub_left, inner_sub_right] at hX ⊢
    congr 1; simp only [hinv_neg, neg_apply, map_neg, inner_neg_left, inner_neg_right, neg_inj]
    rw [real_inner_comm, ← inner_gradXY_eq_inner_gradYX I₁ I₂ hf, ← hinv_symm, real_inner_comm,
      inner_gradXY_eq_inner_gradYX I₁ I₂ hf]
  exact ⟨posDef_toMatrix_orth (stdOrthonormalBasis ℝ _) hA_symm hdse.neg_hessY_posDef,
    hSchur_mat ▸ posDef_toMatrix_orth (stdOrthonormalBasis ℝ _) hSchur_symm hdse.schur_posDef⟩
end
end OrthMatrices

section MetricSimilarity
open Matrix (fromBlocks fromBlocks_multiply fromBlocks_one posSemidefRpow
  posSemidefRpow_mul_posSemidefRpow posSemidefRpow_zero_of_posDef posSemidefRpow_one
  isSymm_posSemidefRpow transpose_mul)
variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless] {M₁ : Type*}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless] {M₂ : Type*} [TopologicalSpace M₂]
  [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂] [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
/-- Metric-normalized matrix `Ā = G₂^{-1/2} A G₂^{-1/2}` (`eq:locMmetric`, Appendix H). -/
def metricNormAMatrix (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) : Matrix (Fin (Module.finrank ℝ
    E₂)) (Fin (Module.finrank ℝ E₂)) ℝ := let G₂m := posSemidefRpow (-1 / 2 : ℝ) (chartGramMatrix
  (I := I₂) yStar yStar); G₂m * chartNegHessYMatrix I₁ I₂ f xStar yStar * G₂m
/-- Metric-normalized matrix `B̄ = G₁^{-1/2} B G₂^{-1/2}` (`eq:locMmetric`, Appendix H). -/
def metricNormBMatrix (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) : Matrix (Fin (Module.finrank ℝ
    E₁)) (Fin (Module.finrank ℝ E₂)) ℝ := posSemidefRpow (-1 / 2 : ℝ) (chartGramMatrix (I := I₁)
  xStar xStar) * chartCrossMatrix I₁ I₂ f xStar yStar * posSemidefRpow (-1 / 2 : ℝ) (chartGramMatrix
  (I := I₂) yStar yStar)
/-- Metric-normalized matrix `C̄ = G₁^{-1/2} C G₁^{-1/2}` (`eq:locMmetric`, Appendix H). -/
def metricNormCMatrix (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) : Matrix (Fin (Module.finrank ℝ
    E₁)) (Fin (Module.finrank ℝ E₁)) ℝ := let G₁m := posSemidefRpow (-1 / 2 : ℝ) (chartGramMatrix
  (I := I₁) xStar xStar); G₁m * chartHessXMatrix I₁ I₂ f xStar yStar * G₁m
/-- Local-coordinate `τ`-GDA matrix `M_g'` (`Appendix H`, line 2055). -/
def chartMgPrimeMatrix (τ : ℝ) (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) : Matrix (Fin
    (Module.finrank ℝ E₁) ⊕ Fin (Module.finrank ℝ E₂)) (Fin (Module.finrank ℝ E₁) ⊕ Fin
    (Module.finrank ℝ E₂)) ℝ := let G₁inv := chartInvGramMatrix (I := I₁) xStar xStar
  let G₂inv := chartInvGramMatrix (I := I₂) yStar yStar
  fromBlocks (-G₁inv * chartHessXMatrix I₁ I₂ f xStar yStar) (-G₁inv * chartCrossMatrix I₁ I₂ f
    xStar yStar) (τ • (G₂inv * (chartCrossMatrix I₁ I₂ f xStar yStar)ᵀ)) (-τ • (G₂inv *
    chartNegHessYMatrix I₁ I₂ f xStar yStar))
private lemma posDef_rpow_half_id {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG : G.PosDef) : posSemidefRpow (-1 / 2 : ℝ) G * posSemidefRpow (1 / 2 : ℝ) G = 1 ∧
      posSemidefRpow (1 / 2 : ℝ) G * posSemidefRpow (-1 / 2 : ℝ) G = 1 ∧
      G⁻¹ = posSemidefRpow (-1 / 2 : ℝ) G * posSemidefRpow (-1 / 2 : ℝ) G :=
  ⟨by rw [posSemidefRpow_mul_posSemidefRpow hG.posSemidef, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring,
    posSemidefRpow_zero_of_posDef hG],
   by rw [posSemidefRpow_mul_posSemidefRpow hG.posSemidef, show (1 / 2 : ℝ) + (-1 / 2) = 0 by ring,
    posSemidefRpow_zero_of_posDef hG],
   Matrix.inv_eq_right_inv (by nth_rw 1 [← posSemidefRpow_one hG.isHermitian]; rw
    [← Matrix.mul_assoc, posSemidefRpow_mul_posSemidefRpow hG.posSemidef,
     posSemidefRpow_mul_posSemidefRpow hG.posSemidef, show (1 : ℝ) + -1 / 2 + -1 / 2 = 0 by ring,
     posSemidefRpow_zero_of_posDef hG])⟩
omit [I₁.Boundaryless] [I₂.Boundaryless] in
/-- **Appendix H (`eq:locMmetric`, lines 2074–2100)**: `chartMgPrimeMatrix` is similar to
`gdaMatrix τ metricNormA metricNormB metricNormC`, preserving complex spectrum. -/
theorem chartMgPrime_similar_metricNorm (τ : ℝ) (f : M₁ × M₂ → ℝ) (xStar : M₁) (yStar : M₂) :
    let G₁ := chartGramMatrix (I := I₁) xStar xStar; let G₂ := chartGramMatrix (I := I₂) yStar yStar
    let P := fromBlocks (posSemidefRpow (1 / 2 : ℝ) G₁) 0 0 (posSemidefRpow (1 / 2 : ℝ) G₂)
    let Q := fromBlocks (posSemidefRpow (-1 / 2 : ℝ) G₁) 0 0 (posSemidefRpow (-1 / 2 : ℝ) G₂)
    let M_g := gdaMatrix τ (metricNormAMatrix I₁ I₂ f xStar yStar)
      (metricNormBMatrix I₁ I₂ f xStar yStar) (metricNormCMatrix I₁ I₂ f xStar yStar)
    P * Q = 1 ∧ Q * P = 1 ∧ P * chartMgPrimeMatrix I₁ I₂ τ f xStar yStar * Q = M_g ∧
      spectrum ℂ ((chartMgPrimeMatrix I₁ I₂ τ f xStar yStar).map (algebraMap ℝ ℂ)) =
        spectrum ℂ (M_g.map (algebraMap ℝ ℂ)) := by
  dsimp only; let G₁ := chartGramMatrix (I := I₁) xStar xStar
  let G₂ := chartGramMatrix (I := I₂) yStar yStar
  let G₁m := posSemidefRpow (-1 / 2 : ℝ) G₁; let G₁p := posSemidefRpow (1 / 2 : ℝ) G₁
  let G₂m := posSemidefRpow (-1 / 2 : ℝ) G₂; let G₂p := posSemidefRpow (1 / 2 : ℝ) G₂
  let P := fromBlocks G₁p 0 0 G₂p; let Q := fromBlocks G₁m 0 0 G₂m
  obtain ⟨hG₁_mp, hG₁_pm, hG₁_inv⟩ := posDef_rpow_half_id (posDef_chartGramMatrix (I := I₁) xStar
    (FiberBundle.mem_baseSet_trivializationAt' xStar))
  obtain ⟨hG₂_mp, hG₂_pm, hG₂_inv⟩ := posDef_rpow_half_id (posDef_chartGramMatrix (I := I₂) yStar
    (FiberBundle.mem_baseSet_trivializationAt' yStar))
  have hG₁m_T : G₁mᵀ = G₁m := (isSymm_posSemidefRpow (-1 / 2 : ℝ) G₁).eq
  have hG₂m_T : G₂mᵀ = G₂m := (isSymm_posSemidefRpow (-1 / 2 : ℝ) G₂).eq
  have hPQ : P * Q = 1 := by
    rw [fromBlocks_multiply]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact hG₁_pm ▸ hG₂_pm ▸ fromBlocks_one
  have hQP : Q * P = 1 := by
    rw [fromBlocks_multiply]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact hG₁_mp ▸ hG₂_mp ▸ fromBlocks_one
  have hconj : P * chartMgPrimeMatrix I₁ I₂ τ f xStar yStar * Q = gdaMatrix τ
      (metricNormAMatrix I₁ I₂ f xStar yStar) (metricNormBMatrix I₁ I₂ f xStar yStar)
      (metricNormCMatrix I₁ I₂ f xStar yStar) := by
    rw [chartMgPrimeMatrix, gdaMatrix_def, metricNormAMatrix, metricNormBMatrix, metricNormCMatrix,
      fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, smul_zero, neg_zero, add_zero, zero_add,
      chartInvGramMatrix_def, hG₁_inv, hG₂_inv, Matrix.neg_mul, Matrix.mul_neg, neg_smul,
      Matrix.smul_mul, Matrix.mul_smul, transpose_mul]; congr 1
    · rw [← Matrix.mul_assoc G₁p, ← Matrix.mul_assoc G₁p, hG₁_pm, Matrix.one_mul]
    · rw [← Matrix.mul_assoc G₁p, ← Matrix.mul_assoc G₁p, hG₁_pm, Matrix.one_mul]
    · rw [← Matrix.mul_assoc G₂p, ← Matrix.mul_assoc G₂p, hG₂_pm, Matrix.one_mul, hG₁m_T, hG₂m_T,
        Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc G₂p, ← Matrix.mul_assoc G₂p, hG₂_pm, Matrix.one_mul]
  exact ⟨hPQ, hQP, hconj, (spectrum_eq_of_conj_inv _ _ _ _ hPQ hQP hconj.symm).symm⟩
end MetricSimilarity
end Papers.arxiv_2405_13392

/-! ### 5. Appendix L.2: Euclidean-`M₁` Auto-Differentiation Detach Identities -/
@[expose] public section
namespace Papers.arxiv_2405_13392
section EuclideanAutoDiff
variable {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless] {M₂ : Type*}
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
/-- **Appendix L.2 (`eq:sgaBeta`)**: detaching `η` yields
`⟪gradYX f x y η, δ⟫ = D_x ⟪gradY, η⟫[δ]`. -/
theorem euclideanX_gradYX_inner_eq_fderiv_detached {f : E₁ × M₂ → ℝ} {x : E₁} {y : M₂}
    (hf : ContMDiffAt (𝓘(ℝ, E₁).prod I₂) 𝓘(ℝ) 2 f (x, y)) (η : TangentSpace I₂ y) (δ : E₁) :
    ⟪NormedSpace.fromTangentSpace x (gradYX 𝓘(ℝ, E₁) I₂ f x y η), δ⟫_ℝ =
      fderiv ℝ (fun x' : E₁ ↦ ⟪gradY I₂ f x' y, η⟫_ℝ) x δ := by
  let δT : TangentSpace 𝓘(ℝ, E₁) x := (NormedSpace.fromTangentSpace x).symm δ
  have h1 : ⟪NormedSpace.fromTangentSpace x (gradYX 𝓘(ℝ, E₁) I₂ f x y η), δ⟫_ℝ =
      ⟪δT, gradYX 𝓘(ℝ, E₁) I₂ f x y η⟫_ℝ := by
    rw [real_inner_comm, inner_tangentSpace_vectorSpace]
    exact congrArg (⟪·, _⟫_ℝ) ((NormedSpace.fromTangentSpace x).apply_symm_apply δ).symm
  rw [h1, ← inner_gradXY_eq_inner_gradYX 𝓘(ℝ, E₁) I₂ hf δT η, gradXY_def, partialDerivX_def]
  let ℓ : TangentSpace I₂ y →L[ℝ] ℝ := (innerSL ℝ η).comp (.id ℝ _)
  rw [show ⟪mvfderiv 𝓘(ℝ, E₁) (fun x' ↦ gradY I₂ f x' y) x δT, η⟫_ℝ = ℓ (mvfderiv 𝓘(ℝ, E₁)
      (fun x' ↦ gradY I₂ f x' y) x δT) from by rw [real_inner_comm]; rfl,
    ← ContinuousLinearMap.mvfderiv_comp_apply ℓ (mdifferentiableAt_gradY 𝓘(ℝ, E₁) I₂ hf) δT,
    show ⇑ℓ ∘ (fun x' : E₁ ↦ gradY I₂ f x' y) = fun x' : E₁ ↦ ⟪gradY I₂ f x' y, η⟫_ℝ from
      funext fun x' ↦ by simp [ℓ, real_inner_comm], TauCeti.mvfderiv_eq_fderiv_apply]; rfl
/-- Orthonormal-basis coordinate version of `eq:sgaBeta`. -/
theorem euclideanX_gradYX_coord_eq_fderiv_detached {ι₁ : Type*} [Fintype ι₁]
    (b₁ : OrthonormalBasis ι₁ ℝ E₁) {f : E₁ × M₂ → ℝ} {x : E₁} {y : M₂}
    (hf : ContMDiffAt (𝓘(ℝ, E₁).prod I₂) 𝓘(ℝ) 2 f (x, y)) (η : TangentSpace I₂ y) (i : ι₁) :
    b₁.repr (NormedSpace.fromTangentSpace x (gradYX 𝓘(ℝ, E₁) I₂ f x y η)) i =
      fderiv ℝ (fun x' : E₁ ↦ ⟪gradY I₂ f x' y, η⟫_ℝ) x (b₁ i) := by
  rw [b₁.repr_apply_apply, real_inner_comm]
  exact euclideanX_gradYX_inner_eq_fderiv_detached I₂ hf η (b₁ i)
/-- **Appendix L.2 (`sec:sgacompute`, lines 2888–2900)**: detaching `δ : E₁`. -/
theorem euclideanX_gradXY_inner_eq_fderiv_detached {ι₁ : Type*} [Fintype ι₁]
    (b₁ : OrthonormalBasis ι₁ ℝ E₁) {f : E₁ × M₂ → ℝ} {x : E₁} {y : M₂}
    (hf : ContMDiffAt (𝓘(ℝ, E₁).prod I₂) 𝓘(ℝ) 2 f (x, y)) (δ : E₁) (η' : TangentSpace I₂ y) :
    ⟪gradXY 𝓘(ℝ, E₁) I₂ f x y ((NormedSpace.fromTangentSpace x).symm δ), η'⟫_ℝ =
      fderiv ℝ (fun w : TangentSpace I₂ y ↦
        ∑ i : ι₁, fderiv ℝ (fun x' : E₁ ↦ ⟪gradY I₂ f x' y, w⟫_ℝ) x (b₁ i) * ⟪b₁ i, δ⟫_ℝ) 0 η' := by
  let L : TangentSpace I₂ y →L[ℝ] ℝ :=
    (innerSL ℝ (gradXY 𝓘(ℝ, E₁) I₂ f x y ((NormedSpace.fromTangentSpace x).symm δ))).comp (.id ℝ _)
  have hfun : (fun w : TangentSpace I₂ y ↦ ∑ i : ι₁, fderiv ℝ (fun x' : E₁ ↦
      ⟪gradY I₂ f x' y, w⟫_ℝ) x (b₁ i) * ⟪b₁ i, δ⟫_ℝ) = L := by
    ext w; have hexp : (∑ i : ι₁, fderiv ℝ (fun x' : E₁ ↦ ⟪gradY I₂ f x' y, w⟫_ℝ) x (b₁ i) *
        ⟪b₁ i, δ⟫_ℝ) = ⟪NormedSpace.fromTangentSpace x (gradYX 𝓘(ℝ, E₁) I₂ f x y w), δ⟫_ℝ := by
      conv_rhs => rw [← b₁.sum_repr δ]
      rw [inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← euclideanX_gradYX_inner_eq_fderiv_detached I₂ hf w (b₁ i), b₁.repr_apply_apply,
        real_inner_smul_right, mul_comm]
    have hinn : ⟪NormedSpace.fromTangentSpace x (gradYX 𝓘(ℝ, E₁) I₂ f x y w), δ⟫_ℝ =
        ⟪(NormedSpace.fromTangentSpace x).symm δ, gradYX 𝓘(ℝ, E₁) I₂ f x y w⟫_ℝ := by
      rw [real_inner_comm, inner_tangentSpace_vectorSpace]; rfl
    rw [hexp, hinn, ← inner_gradXY_eq_inner_gradYX 𝓘(ℝ, E₁) I₂ hf]; rfl
  rw [hfun, ContinuousLinearMap.fderiv]; rfl
end EuclideanAutoDiff
end Papers.arxiv_2405_13392
