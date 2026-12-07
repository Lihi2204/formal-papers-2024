module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixin Zhang, "Local convergence of
   simultaneous min-max algorithms to differential equilibrium on Riemannian manifold",
   arXiv:2405.13392 (v3), https://arxiv.org/abs/2405.13392v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Geometry.Manifold.Riemannian.CriticalHessian
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Intrinsic Differential Equilibria and Cross-Gradient Calculus

Formalizes Section 2.1–2.2 and the cross-gradient adjoint symmetry (Proposition
`eq:symmRcrossgrad`) of `arXiv:2405.13392v3`:

* Positive definiteness of linear endomorphisms (`IsOperatorPosDef`), invertibility, and basis
  quadratic-form characterization.
* Partial Riemannian gradients `gradX`, `gradY`, partial differentials `partialDerivX`,
  `partialDerivY`, Riemannian cross-gradients `gradXY`, `gradYX`, and partial Riemannian Hessians
  `hessX`, `hessY` on a product manifold `M₁ × M₂`.
* Symmetry (adjoint duality) of the Riemannian cross-gradients (`inner_gradXY_eq_inner_gradYX` and
  `gradYX_eq_adjoint_gradXY`).
* Intrinsic Differential Stackelberg Equilibrium (`IsDSE`, Definition 2.1), intrinsic Differential
  Nash Equilibrium (`IsDNE`, Definition 2.2), and `IsDNE.isDSE`.

## Source correspondence

* Section 2.1 (`def:intrinsic`, eqs. (1)–(3)), Section 2.2 (`def:intrinsicDNE`, eqs. (8)–(9)),
  Proposition `eq:symmRcrossgrad`. Local-coordinate DSE characterization (`ChartDSE`, Appendix B)
  lives in `Papers.arxiv_2405_13392.ChartDSE`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Optimization.RiemannianNewton

open Bundle CovariantDerivative TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

/-- The Riemannian Hessian operator `Hess f (x) = ∇_(·) grad f : T_x M →L[ℝ] T_x M`. -/
def mhessianOp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  leviCivitaConnection I M (mgradient I f) x

theorem mhessianOp_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) :
    mhessianOp I f x = leviCivitaConnection I M (mgradient I f) x := rfl

theorem inner_mhessianOp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : M → ℝ) (x : M) (v w : TangentSpace I x) :
    ⟪mhessianOp I f x v, w⟫_ℝ = hessian I f x v w := by
  rw [mhessianOp_def, hessian_def]

theorem isSymmetric_mhessianOp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    (mhessianOp I f x).toLinearMap.IsSymmetric := by
  intro v w
  change ⟪mhessianOp I f x v, w⟫_ℝ = ⟪v, mhessianOp I f x w⟫_ℝ
  rw [inner_mhessianOp, real_inner_comm, inner_mhessianOp, hessian_symm x hf]

theorem inner_mhessianOp_eq_criticalHessian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hgrad : mgradient I f x = 0) (v w : TangentSpace I x) :
    ⟪mhessianOp I f x v, w⟫_ℝ = criticalHessian I f x v w := by
  have hcrit : mvfderiv I f x = 0 := by
    ext u
    rw [← inner_mgradient, hgrad, inner_zero_left, zero_apply]
  rw [inner_mhessianOp, hessian_eq_criticalHessian hf hcrit]

theorem mhessianOp_model_space_apply
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : F → ℝ} {x : F} (hgrad : DifferentiableAt ℝ (gradient f) x)
    (u : TangentSpace 𝓘(ℝ, F) x) :
    NormedSpace.fromTangentSpace x (mhessianOp 𝓘(ℝ, F) f x u) =
      fderiv ℝ (gradient f) x (NormedSpace.fromTangentSpace x u) := by
  have hm : mgradient 𝓘(ℝ, F) f = gradient f := funext fun y ↦ mgradient_eq_gradient f y
  have hmgrad : DifferentiableAt ℝ (mgradient 𝓘(ℝ, F) f) x := hm ▸ hgrad
  have hconn := leviCivitaConnection_eq_fderiv_model_space hmgrad (NormedSpace.fromTangentSpace x u)
  rw [mhessianOp_def]
  simpa only [hm, NormedSpace.fromTangentSpace, ContinuousLinearEquiv.symm_apply_apply] using hconn

end Optimization.RiemannianNewton

open Bundle FiberBundle Manifold Module Optimization.RiemannianNewton Riemannian.Tensor
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2405_13392

/-! ### 1. Positive-Definite Linear Endomorphisms -/

section OperatorPosDef

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A continuous linear operator `L : V →L[ℝ] V` on a real inner product space is positive definite
if `0 < ⟪v, L v⟫_ℝ` for every nonzero `v : V`. -/
def IsOperatorPosDef (L : V →L[ℝ] V) : Prop :=
  ∀ v : V, v ≠ 0 → 0 < ⟪v, L v⟫_ℝ

theorem isOperatorPosDef_def (L : V →L[ℝ] V) :
    IsOperatorPosDef L ↔ ∀ v : V, v ≠ 0 → 0 < ⟪v, L v⟫_ℝ := Iff.rfl

/-- Positive definiteness forces injectivity on `V`. -/
theorem IsOperatorPosDef.injective {L : V →L[ℝ] V} (hL : IsOperatorPosDef L) :
    Function.Injective L := by
  intro v₁ v₂ h
  by_contra hne
  have hpos := hL (v₁ - v₂) (sub_ne_zero.mpr hne)
  rw [map_sub, h, sub_self, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

/-- For any invertible `L`, `(-L).inverse = -L.inverse`. -/
theorem inverse_neg_of_isInvertible {L : V →L[ℝ] V} (hL : L.IsInvertible) :
    (-L).inverse = -L.inverse := by
  refine ContinuousLinearMap.inverse_eq ?_ ?_
  · ext v
    simp [hL.self_apply_inverse]
  · ext v
    simp [hL.inverse_apply_self]

/-- In any basis `b` of `V`, `L` is positive definite iff its quadratic pairing
`∑ i, ∑ j, c i * c j * ⟪b i, L (b j)⟫_ℝ` is strictly positive for all nonzero `c`. -/
theorem isOperatorPosDef_iff_basis {ι : Type*} [Fintype ι] (b : Basis ι ℝ V)
    (L : V →L[ℝ] V) :
    IsOperatorPosDef L ↔
      ∀ c : ι → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * ⟪b i, L (b j)⟫_ℝ := by
  classical
  constructor
  · intro hL c hc
    set v := ∑ i, c i • b i
    have hv : v ≠ 0 := by
      intro hv0
      apply hc
      ext i
      have hv_eq : b.equivFun.symm c = 0 := by
        simpa only [v, Basis.equivFun_symm_apply] using hv0
      have hcz : b.equivFun (b.equivFun.symm c) = 0 := by rw [hv_eq, map_zero]
      rw [b.equivFun.apply_symm_apply] at hcz
      exact congrFun hcz i
    have hpos := hL v hv
    have hid : ⟪v, L v⟫_ℝ = ∑ i, ∑ j, c i * c j * ⟪b i, L (b j)⟫_ℝ := by
      rw [show v = ∑ i, c i • b i from rfl, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, map_sum, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, real_inner_smul_right]
      ring
    rwa [← hid]
  · intro h v hv
    set c : ι → ℝ := fun i ↦ b.repr v i
    have hc : c ≠ 0 := by
      intro hc0
      apply hv
      rw [← b.sum_repr v]
      simp [c, hc0]
    have hpos := h c hc
    have hid : ∑ i, ∑ j, c i * c j * ⟪b i, L (b j)⟫_ℝ = ⟪v, L v⟫_ℝ := by
      conv_rhs => rw [← b.sum_repr v]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, map_sum, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, real_inner_smul_right]
      dsimp only [c]
      ring
    rwa [← hid]

end General

section FiniteDim

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- On a finite-dimensional real inner product space, every positive-definite continuous linear
operator is invertible. -/
theorem IsOperatorPosDef.isInvertible {L : V →L[ℝ] V} (hL : IsOperatorPosDef L) :
    L.IsInvertible := by
  have hinj : Function.Injective L.toLinearMap := hL.injective
  have hbij : Function.Bijective L.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv, by ext v; rfl⟩

/-- If `L` is positive definite on a finite-dimensional inner product space, then its inverse
`L.inverse` is also positive definite. -/
theorem IsOperatorPosDef.inverse {L : V →L[ℝ] V} (hL : IsOperatorPosDef L) :
    IsOperatorPosDef L.inverse := by
  have hinv : L.IsInvertible := hL.isInvertible
  intro w hw
  set v := L.inverse w
  have hv_eq : L v = w := hinv.self_apply_inverse w
  have hv0 : v ≠ 0 := by
    intro hvz
    rw [hvz, map_zero] at hv_eq
    exact hw hv_eq.symm
  have hpos := hL v hv0
  rwa [hv_eq, real_inner_comm] at hpos

end FiniteDim

end OperatorPosDef

/-! ### 2. Intrinsic Product-Manifold Derivatives, Cross-Gradients, and Hessians -/

section FirstOrder

section GradXDef

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  {M₂ : Type*}

/-- Partial Riemannian gradient with respect to `x ∈ M₁` of `f : M₁ × M₂ → ℝ`. -/
def gradX (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) : TangentSpace I₁ x :=
  mgradient I₁ (fun x' ↦ f (x', y)) x

theorem gradX_def (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    gradX I₁ f x y = mgradient I₁ (fun x' ↦ f (x', y)) x := rfl

end GradXDef

section GradYDef

variable
  {M₁ : Type*}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- Partial Riemannian gradient with respect to `y ∈ M₂` of `f : M₁ × M₂ → ℝ`. -/
def gradY (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) : TangentSpace I₂ y :=
  mgradient I₂ (fun y' ↦ f (x, y')) y

theorem gradY_def (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    gradY I₂ f x y = mgradient I₂ (fun y' ↦ f (x, y')) y := rfl

end GradYDef

section PartialDerivXDef

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- Partial tangent map `D_x ξ (x, y) : T_x M₁ →L[ℝ] T_y M₂` of a parameter-dependent vector field
`ξ : M₁ → (y : M₂) → T_y M₂`. -/
def partialDerivX (ξ : M₁ → (y : M₂) → TangentSpace I₂ y) (x : M₁) (y : M₂) :
    TangentSpace I₁ x →L[ℝ] TangentSpace I₂ y :=
  mvfderiv I₁ (fun x' ↦ ξ x' y) x

theorem partialDerivX_def (ξ : M₁ → (y : M₂) → TangentSpace I₂ y) (x : M₁) (y : M₂) :
    partialDerivX I₁ I₂ ξ x y = mvfderiv I₁ (fun x' ↦ ξ x' y) x := rfl

end PartialDerivXDef

section PartialDerivYDef

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- Partial tangent map `D_y ζ (x, y) : T_y M₂ →L[ℝ] T_x M₁` of a parameter-dependent vector field
`ζ : (x : M₁) → M₂ → T_x M₁`. -/
def partialDerivY (ζ : (x : M₁) → M₂ → TangentSpace I₁ x) (x : M₁) (y : M₂) :
    TangentSpace I₂ y →L[ℝ] TangentSpace I₁ x :=
  mvfderiv I₂ (fun y' ↦ ζ x y') y

theorem partialDerivY_def (ζ : (x : M₁) → M₂ → TangentSpace I₁ x) (x : M₁) (y : M₂) :
    partialDerivY I₁ I₂ ζ x y = mvfderiv I₂ (fun y' ↦ ζ x y') y := rfl

end PartialDerivYDef

section CrossGradDefs

section GradXYDef

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- Riemannian cross-gradient `grad²_{xy} f (x, y) = D_x (grad_y f)(x, y) : T_x M₁ →L[ℝ] T_y M₂`. -/
def gradXY (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    TangentSpace I₁ x →L[ℝ] TangentSpace I₂ y :=
  partialDerivX I₁ I₂ (gradY I₂ f) x y

theorem gradXY_def (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    gradXY I₁ I₂ f x y = partialDerivX I₁ I₂ (gradY I₂ f) x y := rfl

end GradXYDef

section GradYXDef

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- Riemannian cross-gradient `grad²_{yx} f (x, y) = D_y (grad_x f)(x, y) : T_y M₂ →L[ℝ] T_x M₁`. -/
def gradYX (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    TangentSpace I₂ y →L[ℝ] TangentSpace I₁ x :=
  partialDerivY I₁ I₂ (gradX I₁ f) x y

theorem gradYX_def (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    gradYX I₁ I₂ f x y = partialDerivY I₁ I₂ (gradX I₁ f) x y := rfl

end GradYXDef

end CrossGradDefs

end FirstOrder

section HessXDef

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {M₂ : Type*}

/-- Partial Riemannian Hessian `Hess_x f (x, y) : T_x M₁ →L[ℝ] T_x M₁`. -/
def hessX (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    TangentSpace I₁ x →L[ℝ] TangentSpace I₁ x :=
  mhessianOp I₁ (fun x' ↦ f (x', y)) x

theorem hessX_def (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    hessX I₁ f x y = mhessianOp I₁ (fun x' ↦ f (x', y)) x := rfl

@[simp]
theorem inner_hessX {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂} (u w : TangentSpace I₁ x) :
    ⟪hessX I₁ f x y u, w⟫_ℝ = hessian I₁ (fun x' ↦ f (x', y)) x u w :=
  inner_mhessianOp _ _ _ _

theorem isSymmetric_hessX {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt I₁ 𝓘(ℝ) 2 (fun x' ↦ f (x', y)) x) :
    (hessX I₁ f x y).toLinearMap.IsSymmetric :=
  isSymmetric_mhessianOp hf

end HessXDef

section HessYDef

variable
  {M₁ : Type*}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- Partial Riemannian Hessian `Hess_y f (x, y) : T_y M₂ →L[ℝ] T_y M₂`. -/
def hessY (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    TangentSpace I₂ y →L[ℝ] TangentSpace I₂ y :=
  mhessianOp I₂ (fun y' ↦ f (x, y')) y

theorem hessY_def (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    hessY I₂ f x y = mhessianOp I₂ (fun y' ↦ f (x, y')) y := rfl

@[simp]
theorem inner_hessY {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂} (v w : TangentSpace I₂ y) :
    ⟪hessY I₂ f x y v, w⟫_ℝ = hessian I₂ (fun y' ↦ f (x, y')) y v w :=
  inner_mhessianOp _ _ _ _

theorem isSymmetric_hessY {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt I₂ 𝓘(ℝ) 2 (fun y' ↦ f (x, y')) y) :
    (hessY I₂ f x y).toLinearMap.IsSymmetric :=
  isSymmetric_mhessianOp hf

end HessYDef

/-! ### 3. Cross-Gradient Symmetry (Proposition `eq:symmRcrossgrad`) -/

section ChartFun

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- Chart representation of a function `f : M₁ × M₂ → ℝ` around `(x, y)` in the preferred extended
charts. -/
def chartFun (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) : E₁ × E₂ → ℝ :=
  fun p ↦ f ((extChartAt I₁ x).symm p.1, (extChartAt I₂ y).symm p.2)

theorem chartFun_def (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) :
    chartFun I₁ I₂ f x y =
      fun p ↦ f ((extChartAt I₁ x).symm p.1, (extChartAt I₂ y).symm p.2) := rfl

/-- A `C^n` map on `M₁ × M₂` at `(x, y)` has `C^n` chart representation `chartFun`. -/
theorem contDiffAt_chartFun [I₁.Boundaryless] [I₂.Boundaryless]
    {n : WithTop ℕ∞} {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) n f (x, y)) :
    ContDiffAt ℝ n (chartFun I₁ I₂ f x y) (extChartAt I₁ x x, extChartAt I₂ y y) := by
  have he := hf.contDiffAt_comp_extChartAt_symm
  rw [extChartAt_prod] at he
  have hcomp : f ∘ ((extChartAt I₁ x).prod (extChartAt I₂ y)).symm = chartFun I₁ I₂ f x y := rfl
  simpa only [hcomp, PartialEquiv.prod_coe] using he

private lemma chartFun_fderiv_diff [I₁.Boundaryless] [I₂.Boundaryless]
    {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) :
    ContDiffAt ℝ 1 (fderiv ℝ (chartFun I₁ I₂ f x y))
        (extChartAt I₁ x x, extChartAt I₂ y y) ∧
      ∀ᶠ p in 𝓝 (extChartAt I₁ x x, extChartAt I₂ y y),
        DifferentiableAt ℝ (chartFun I₁ I₂ f x y) p := by
  have hF := contDiffAt_chartFun I₁ I₂ hf
  refine ⟨hF.fderiv_right (by norm_num), ?_⟩
  filter_upwards [hF.eventually (by norm_num)] with p hp
  exact hp.differentiableAt (by norm_num)

end ChartFun

section GradXYSymmetry

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- `gradY` is differentiable in `x` whenever `f` is `C²` at `(x, y)`. -/
theorem mdifferentiableAt_gradY {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) :
    MDifferentiableAt I₁ 𝓘(ℝ, TangentSpace I₂ y) (fun x' ↦ gradY I₂ f x' y) x := by
  set c₁ := extChartAt I₁ x
  set x0 := c₁ x
  set y0 := extChartAt I₂ y y
  set F := chartFun I₁ I₂ f x y
  obtain ⟨hF1, hdiff_F⟩ := chartFun_fderiv_diff I₁ I₂ hf
  let G₁ : E₁ → (E₂ →L[ℝ] ℝ) := fun u₁ ↦ (fderiv ℝ F (u₁, y0)).comp (.inr ℝ E₁ E₂)
  have hG₁_diff : DifferentiableAt ℝ G₁ x0 := by
    have hcomp : DifferentiableAt ℝ (fun u₁ ↦ fderiv ℝ F (u₁, y0)) x0 :=
      (hF1.differentiableAt one_ne_zero).comp x0
        (differentiableAt_id.prodMk (differentiableAt_const y0))
    exact ((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) ℝ).flip
      (.inr ℝ E₁ E₂)).differentiableAt.comp x0 hcomp
  let C₂ := (trivializationAt E₂ (TangentSpace I₂) y).continuousLinearMapAt ℝ y
  let hRD : (TangentSpace I₂ y →L[ℝ] ℝ) →L[ℝ] TangentSpace I₂ y :=
    (rieszDual (I := I₂) y).toContinuousLinearEquiv
  let Φ : E₁ → TangentSpace I₂ y := fun u₁ ↦ hRD ((G₁ u₁).comp C₂)
  have hΦ_diff : DifferentiableAt ℝ Φ x0 := by
    have hG₁C : DifferentiableAt ℝ (fun u₁ ↦ (G₁ u₁).comp C₂) x0 :=
      ((ContinuousLinearMap.compL ℝ (TangentSpace I₂ y) E₂ ℝ).flip C₂).differentiableAt.comp
        x0 hG₁_diff
    exact hRD.differentiableAt.comp x0 hG₁C
  refine TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.mpr ?_
  refine hΦ_diff.congr_of_eventuallyEq ?_
  have hmem_tgt : c₁.target ∈ 𝓝 x0 :=
    (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
  have hmem_F : (fun u₁ ↦ (u₁, y0)) ⁻¹' {p | DifferentiableAt ℝ F p} ∈ 𝓝 x0 :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds hdiff_F
  filter_upwards [hmem_tgt, hmem_F] with u₁ _ hFu₁
  have hFu₁' : DifferentiableAt ℝ F (u₁, y0) := hFu₁
  have hslice_eq : (fun y' ↦ f (c₁.symm u₁, y')) ∘ (extChartAt I₂ y).symm = fun u₂ ↦ F (u₁, u₂) :=
    rfl
  rw [Function.comp_apply, gradY_def, mgradient_def]
  dsimp only [Φ, hRD]
  rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  congr 1
  have hhas : HasFDerivAt (fun u₂ ↦ F (u₁, u₂)) (G₁ u₁) y0 :=
    HasFDerivAt.comp (f := fun u₂ ↦ (u₁, u₂)) (g := F) y0
      hFu₁'.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) u₁ y0)
  ext v
  rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm, hslice_eq, hhas.fderiv,
    ContinuousLinearMap.comp_apply]
  exact congrArg (G₁ u₁) (TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self y v).symm

/-- Coordinate mixed second-derivative identity for `gradXY`. -/
theorem inner_gradXY_eq_sndFDeriv_chartFun {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y))
    (u : TangentSpace I₁ x) (v : TangentSpace I₂ y) :
    ⟪gradXY I₁ I₂ f x y u, v⟫_ℝ =
      fderiv ℝ (fderiv ℝ (chartFun I₁ I₂ f x y))
        (extChartAt I₁ x x, extChartAt I₂ y y)
        (tangentSpaceCastModel I₁ x u, 0)
        (0, (trivializationAt E₂ (TangentSpace I₂) y).continuousLinearMapAt ℝ y v) := by
  set c₁ := extChartAt I₁ x
  set x0 := c₁ x
  set y0 := extChartAt I₂ y y
  set F := chartFun I₁ I₂ f x y
  set vE : E₂ := (trivializationAt E₂ (TangentSpace I₂) y).continuousLinearMapAt ℝ y v
  have hvE : v = vE := (TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self y v).symm
  obtain ⟨hF1, hdiff_F⟩ := chartFun_fderiv_diff I₁ I₂ hf
  have hdiff₁ := mdifferentiableAt_gradY I₁ I₂ hf
  let ℓ : TangentSpace I₂ y →L[ℝ] ℝ := (innerSL ℝ v).comp (.id ℝ _)
  have hℓ : ∀ w, ℓ w = ⟪v, w⟫_ℝ := fun _ ↦ rfl
  rw [real_inner_comm, ← hℓ, gradXY_def, partialDerivX_def]
  rw [← ContinuousLinearMap.mvfderiv_comp_apply ℓ hdiff₁]
  rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
  have heq : (⇑ℓ ∘ fun x' ↦ gradY I₂ f x' y) ∘ c₁.symm =ᶠ[𝓝 x0]
      fun u₁ ↦ fderiv ℝ F (u₁, y0) (0, vE) := by
    have hmem_F : (fun u₁ ↦ (u₁, y0)) ⁻¹' {p | DifferentiableAt ℝ F p} ∈ 𝓝 x0 :=
      (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds hdiff_F
    filter_upwards [hmem_F] with u₁ hFu₁
    have hFu₁' : DifferentiableAt ℝ F (u₁, y0) := hFu₁
    simp only [Function.comp_apply, hℓ, gradY_def, inner_mgradient_right]
    have hslice : (fun y' ↦ f (c₁.symm u₁, y')) ∘ (extChartAt I₂ y).symm = fun u₂ ↦ F (u₁, u₂) :=
      rfl
    have hhas : HasFDerivAt (fun u₂ ↦ F (u₁, u₂)) ((fderiv ℝ F (u₁, y0)).comp (.inr ℝ E₁ E₂)) y0 :=
      HasFDerivAt.comp (f := fun u₂ ↦ (u₁, u₂)) (g := F) y0
        hFu₁'.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) u₁ y0)
    rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm, hslice, hhas.fderiv, hvE]
    rfl
  change (fderiv ℝ ((⇑ℓ ∘ fun x' ↦ gradY I₂ f x' y) ∘ c₁.symm) x0)
    (tangentSpaceCastModel I₁ x u) = _
  rw [heq.fderiv_eq]
  have hlin : HasFDerivAt (fun p : E₁ × E₂ ↦ fderiv ℝ F p (0, vE))
      ((ContinuousLinearMap.apply ℝ ℝ (0, vE)).comp (fderiv ℝ (fderiv ℝ F) (x0, y0)))
      (x0, y0) :=
    HasFDerivAt.comp (f := fderiv ℝ F)
      (g := (ContinuousLinearMap.apply ℝ ℝ (0, vE) : ((E₁ × E₂) →L[ℝ] ℝ) →L[ℝ] ℝ))
      (x0, y0) (ContinuousLinearMap.apply ℝ ℝ (0, vE)).hasFDerivAt
      (hF1.differentiableAt one_ne_zero).hasFDerivAt
  have hchain : HasFDerivAt (fun u₁ ↦ fderiv ℝ F (u₁, y0) (0, vE))
      (((ContinuousLinearMap.apply ℝ ℝ (0, vE)).comp (fderiv ℝ (fderiv ℝ F) (x0, y0))).comp
        (.inl ℝ E₁ E₂)) x0 :=
    HasFDerivAt.comp (f := fun u₁ ↦ (u₁, y0))
      (g := fun p : E₁ × E₂ ↦ fderiv ℝ F p (0, vE)) x0
      hlin (hasFDerivAt_prodMk_left (𝕜 := ℝ) x0 y0)
  rw [hchain.fderiv]
  rfl

end GradXYSymmetry

section GradYXSymmetry

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- `gradX` is differentiable in `y` whenever `f` is `C²` at `(x, y)`. -/
theorem mdifferentiableAt_gradX {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) :
    MDifferentiableAt I₂ 𝓘(ℝ, TangentSpace I₁ x) (fun y' ↦ gradX I₁ f x y') y := by
  set c₂ := extChartAt I₂ y
  set x0 := extChartAt I₁ x x
  set y0 := c₂ y
  set F := chartFun I₁ I₂ f x y
  obtain ⟨hF1, hdiff_F⟩ := chartFun_fderiv_diff I₁ I₂ hf
  let G₂ : E₂ → (E₁ →L[ℝ] ℝ) := fun u₂ ↦ (fderiv ℝ F (x0, u₂)).comp (.inl ℝ E₁ E₂)
  have hG₂_diff : DifferentiableAt ℝ G₂ y0 := by
    have hcomp : DifferentiableAt ℝ (fun u₂ ↦ fderiv ℝ F (x0, u₂)) y0 :=
      (hF1.differentiableAt one_ne_zero).comp y0
        ((differentiableAt_const x0).prodMk differentiableAt_id)
    exact ((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) ℝ).flip
      (.inl ℝ E₁ E₂)).differentiableAt.comp y0 hcomp
  let C₁ := (trivializationAt E₁ (TangentSpace I₁) x).continuousLinearMapAt ℝ x
  let hRD : (TangentSpace I₁ x →L[ℝ] ℝ) →L[ℝ] TangentSpace I₁ x :=
    (rieszDual (I := I₁) x).toContinuousLinearEquiv
  let Ψ : E₂ → TangentSpace I₁ x := fun u₂ ↦ hRD ((G₂ u₂).comp C₁)
  have hΨ_diff : DifferentiableAt ℝ Ψ y0 := by
    have hG₂C : DifferentiableAt ℝ (fun u₂ ↦ (G₂ u₂).comp C₁) y0 :=
      ((ContinuousLinearMap.compL ℝ (TangentSpace I₁ x) E₁ ℝ).flip C₁).differentiableAt.comp
        y0 hG₂_diff
    exact hRD.differentiableAt.comp y0 hG₂C
  refine TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.mpr ?_
  refine hΨ_diff.congr_of_eventuallyEq ?_
  have hmem_tgt : c₂.target ∈ 𝓝 y0 :=
    (isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y)
  have hmem_F : (fun u₂ ↦ (x0, u₂)) ⁻¹' {p | DifferentiableAt ℝ F p} ∈ 𝓝 y0 :=
    (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds hdiff_F
  filter_upwards [hmem_tgt, hmem_F] with u₂ _ hFu₂
  have hFu₂' : DifferentiableAt ℝ F (x0, u₂) := hFu₂
  have hslice_eq : (fun x' ↦ f (x', c₂.symm u₂)) ∘ (extChartAt I₁ x).symm = fun u₁ ↦ F (u₁, u₂) :=
    rfl
  rw [Function.comp_apply, gradX_def, mgradient_def]
  dsimp only [Ψ, hRD]
  rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  congr 1
  have hhas : HasFDerivAt (fun u₁ ↦ F (u₁, u₂)) (G₂ u₂) x0 :=
    HasFDerivAt.comp (f := fun u₁ ↦ (u₁, u₂)) (g := F) x0
      hFu₂'.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) x0 u₂)
  ext u
  rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm, hslice_eq, hhas.fderiv,
    ContinuousLinearMap.comp_apply]
  exact congrArg (G₂ u₂) (TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self x u).symm

/-- Coordinate mixed second-derivative identity for `gradYX`. -/
theorem inner_gradYX_eq_sndFDeriv_chartFun {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y))
    (u : TangentSpace I₁ x) (v : TangentSpace I₂ y) :
    ⟪u, gradYX I₁ I₂ f x y v⟫_ℝ =
      fderiv ℝ (fderiv ℝ (chartFun I₁ I₂ f x y))
        (extChartAt I₁ x x, extChartAt I₂ y y)
        (0, tangentSpaceCastModel I₂ y v)
        ((trivializationAt E₁ (TangentSpace I₁) x).continuousLinearMapAt ℝ x u, 0) := by
  set c₂ := extChartAt I₂ y
  set x0 := extChartAt I₁ x x
  set y0 := c₂ y
  set F := chartFun I₁ I₂ f x y
  set uE : E₁ := (trivializationAt E₁ (TangentSpace I₁) x).continuousLinearMapAt ℝ x u
  have huE : u = uE := (TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self x u).symm
  obtain ⟨hF1, hdiff_F⟩ := chartFun_fderiv_diff I₁ I₂ hf
  have hdiff₂ := mdifferentiableAt_gradX I₁ I₂ hf
  let ℓ : TangentSpace I₁ x →L[ℝ] ℝ := (innerSL ℝ u).comp (.id ℝ _)
  have hℓ : ∀ w, ℓ w = ⟪u, w⟫_ℝ := fun _ ↦ rfl
  rw [← hℓ, gradYX_def, partialDerivY_def]
  rw [← ContinuousLinearMap.mvfderiv_comp_apply ℓ hdiff₂]
  rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
  have heq : (⇑ℓ ∘ fun y' ↦ gradX I₁ f x y') ∘ c₂.symm =ᶠ[𝓝 y0]
      fun u₂ ↦ fderiv ℝ F (x0, u₂) (uE, 0) := by
    have hmem_F : (fun u₂ ↦ (x0, u₂)) ⁻¹' {p | DifferentiableAt ℝ F p} ∈ 𝓝 y0 :=
      (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds hdiff_F
    filter_upwards [hmem_F] with u₂ hFu₂
    have hFu₂' : DifferentiableAt ℝ F (x0, u₂) := hFu₂
    simp only [Function.comp_apply, hℓ, gradX_def, inner_mgradient_right]
    have hslice : (fun x' ↦ f (x', c₂.symm u₂)) ∘ (extChartAt I₁ x).symm = fun u₁ ↦ F (u₁, u₂) :=
      rfl
    have hhas : HasFDerivAt (fun u₁ ↦ F (u₁, u₂)) ((fderiv ℝ F (x0, u₂)).comp (.inl ℝ E₁ E₂)) x0 :=
      HasFDerivAt.comp (f := fun u₁ ↦ (u₁, u₂)) (g := F) x0
        hFu₂'.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) x0 u₂)
    rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm, hslice, hhas.fderiv, huE]
    rfl
  change (fderiv ℝ ((⇑ℓ ∘ fun y' ↦ gradX I₁ f x y') ∘ c₂.symm) y0)
    (tangentSpaceCastModel I₂ y v) = _
  rw [heq.fderiv_eq]
  have hlin : HasFDerivAt (fun p : E₁ × E₂ ↦ fderiv ℝ F p (uE, 0))
      ((ContinuousLinearMap.apply ℝ ℝ (uE, 0)).comp (fderiv ℝ (fderiv ℝ F) (x0, y0)))
      (x0, y0) :=
    HasFDerivAt.comp (f := fderiv ℝ F)
      (g := (ContinuousLinearMap.apply ℝ ℝ (uE, 0) : ((E₁ × E₂) →L[ℝ] ℝ) →L[ℝ] ℝ))
      (x0, y0) (ContinuousLinearMap.apply ℝ ℝ (uE, 0)).hasFDerivAt
      (hF1.differentiableAt one_ne_zero).hasFDerivAt
  have hchain : HasFDerivAt (fun u₂ ↦ fderiv ℝ F (x0, u₂) (uE, 0))
      (((ContinuousLinearMap.apply ℝ ℝ (uE, 0)).comp (fderiv ℝ (fderiv ℝ F) (x0, y0))).comp
        (.inr ℝ E₁ E₂)) y0 :=
    HasFDerivAt.comp (f := fun u₂ ↦ (x0, u₂))
      (g := fun p : E₁ × E₂ ↦ fderiv ℝ F p (uE, 0)) y0
      hlin (hasFDerivAt_prodMk_right (𝕜 := ℝ) x0 y0)
  rw [hchain.fderiv]
  rfl

end GradYXSymmetry

section CrossGradSymmetry

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- Symmetry of Riemannian cross-gradients for `C²` functions on `M₁ × M₂`:
`⟪gradXY f x y u, v⟫ = ⟪u, gradYX f x y v⟫` for all `u : T_x M₁`, `v : T_y M₂`. -/
theorem inner_gradXY_eq_inner_gradYX {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y))
    (u : TangentSpace I₁ x) (v : TangentSpace I₂ y) :
    ⟪gradXY I₁ I₂ f x y u, v⟫_ℝ = ⟪u, gradYX I₁ I₂ f x y v⟫_ℝ := by
  have hu : (trivializationAt E₁ (TangentSpace I₁) x).continuousLinearMapAt ℝ x u =
      tangentSpaceCastModel I₁ x u := by
    rw [TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]; rfl
  have hv : (trivializationAt E₂ (TangentSpace I₂) y).continuousLinearMapAt ℝ y v =
      tangentSpaceCastModel I₂ y v := by
    rw [TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]; rfl
  rw [inner_gradXY_eq_sndFDeriv_chartFun I₁ I₂ hf u v,
    inner_gradYX_eq_sndFDeriv_chartFun I₁ I₂ hf u v, hu, hv]
  exact (contDiffAt_chartFun I₁ I₂ hf).isSymmSndFDerivAt (by simp)
    (tangentSpaceCastModel I₁ x u, 0) (0, tangentSpaceCastModel I₂ y v)

/-- `gradYX f x y` is the Hilbert-space adjoint of `gradXY f x y`. -/
theorem gradYX_eq_adjoint_gradXY {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y)) :
    gradYX I₁ I₂ f x y = ContinuousLinearMap.adjoint (gradXY I₁ I₂ f x y) := by
  ext v
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (inner_gradXY_eq_inner_gradYX I₁ I₂ hf u v).symm

end CrossGradSymmetry

/-! ### 4. Intrinsic DSE, DNE, and `DNE → DSE` -/

section Equilibria

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- Intrinsic Differential Stackelberg Equilibrium (`Definition 2.1`, Equations (1)–(3)):
1. `gradX f x y = 0` and `gradY f x y = 0`,
2. `-hessY f x y` is positive definite,
3. `hessX f x y - gradYX f x y ∘L (hessY f x y).inverse ∘L gradXY f x y` is positive definite. -/
structure IsDSE (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) : Prop where
  gradX_eq_zero : gradX I₁ f x y = 0
  gradY_eq_zero : gradY I₂ f x y = 0
  neg_hessY_posDef : IsOperatorPosDef (-hessY I₂ f x y)
  schur_posDef : IsOperatorPosDef
    (hessX I₁ f x y - gradYX I₁ I₂ f x y ∘L (hessY I₂ f x y).inverse ∘L gradXY I₁ I₂ f x y)

/-- Intrinsic Differential Nash Equilibrium (`Definition 2.2`, Equations (8)–(9)):
1. `gradX f x y = 0` and `gradY f x y = 0`,
2. `-hessY f x y` and `hessX f x y` are positive definite. -/
structure IsDNE (f : M₁ × M₂ → ℝ) (x : M₁) (y : M₂) : Prop where
  gradX_eq_zero : gradX I₁ f x y = 0
  gradY_eq_zero : gradY I₂ f x y = 0
  neg_hessY_posDef : IsOperatorPosDef (-hessY I₂ f x y)
  hessX_posDef : IsOperatorPosDef (hessX I₁ f x y)

/-- Every Differential Nash Equilibrium of a `C²` function is a Differential Stackelberg
Equilibrium. -/
theorem IsDNE.isDSE [I₁.Boundaryless] [I₂.Boundaryless] {f : M₁ × M₂ → ℝ} {x : M₁} {y : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x, y))
    (hdne : IsDNE I₁ I₂ f x y) : IsDSE I₁ I₂ f x y where
  gradX_eq_zero := hdne.gradX_eq_zero
  gradY_eq_zero := hdne.gradY_eq_zero
  neg_hessY_posDef := hdne.neg_hessY_posDef
  schur_posDef u hu := by
    have hposX := hdne.hessX_posDef u hu
    have hinv_neg : (hessY I₂ f x y).inverse = -(-hessY I₂ f x y).inverse := by
      have h := inverse_neg_of_isInvertible hdne.neg_hessY_posDef.isInvertible
      simpa using h
    have hposInv := hdne.neg_hessY_posDef.inverse
    have hadj : ⟪u, gradYX I₁ I₂ f x y ((hessY I₂ f x y).inverse (gradXY I₁ I₂ f x y u))⟫_ℝ =
        -⟪gradXY I₁ I₂ f x y u, (-hessY I₂ f x y).inverse (gradXY I₁ I₂ f x y u)⟫_ℝ := by
      rw [← inner_gradXY_eq_inner_gradYX I₁ I₂ hf, hinv_neg, neg_apply, inner_neg_right]
    rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, inner_sub_right,
      hadj, sub_neg_eq_add]
    have hnonneg : 0 ≤ ⟪gradXY I₁ I₂ f x y u,
        (-hessY I₂ f x y).inverse (gradXY I₁ I₂ f x y u)⟫_ℝ := by
      by_cases h0 : gradXY I₁ I₂ f x y u = 0
      · simp [h0]
      · exact (hposInv _ h0).le
    linarith

end Equilibria

end Papers.arxiv_2405_13392
