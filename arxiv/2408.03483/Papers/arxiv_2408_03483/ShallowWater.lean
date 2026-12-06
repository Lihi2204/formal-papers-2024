module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Engin Danis, Duc P. Truong, Derek
   DeSantis, Mark Petersen, Kim O. Rasmussen, Boian S. Alexandrov, "High-order Tensor-Train
   Finite Volume Method for Shallow Water Equations", arXiv:2408.03483 (v1),
   https://arxiv.org/abs/2408.03483v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shallow Water Equations, Flux Jacobians, Spectra, and Energy Conservation

Formalization under standard Lean axioms of the continuous governing equations for the
two-dimensional linear and nonlinear Shallow Water Equations (SWEs), their exact Fréchet flux
Jacobians and characteristic wave-speed spectra, linear SWE energy conservation, and the
nonlinear lake-at-rest equilibrium from Section 2.1 of `arXiv:2408.03483v1`.

## Main declarations

- **2D balance laws**: `sweVec`, `balanceLawResidual`, `IsClassicalBalanceSolution`,
  `isClassicalBalanceSolution_const`.
- **Linear SWEs**: `linearSWEFluxX`, `linearSWEFluxY`, `linearSWESource`, `linearSWEFluxXLin`,
  `linearSWEFluxYLin`, `linearSWESourceLin`, `linearSWEJacobianX`, `linearSWEJacobianY`,
  `hasFDerivAt_linearSWEFluxX`, `hasFDerivAt_linearSWEFluxY`, `charpoly_linearSWEJacobianX`,
  `charpoly_linearSWEJacobianY`, `isRoot_charpoly_linearSWEJacobianX_iff`,
  `isRoot_charpoly_linearSWEJacobianY_iff`, `linearSWEMaxWaveSpeed`,
  `isGreatest_abs_eigenvalue_linearSWEJacobianX`, `isGreatest_abs_eigenvalue_linearSWEJacobianY`,
  `isClassicalLinearSWESolution_iff`, `linearSWEEnergyDensity`, `linearSWEEnergyFluxX`,
  `linearSWEEnergyFluxY`, `deriv_linearSWEEnergy_conservation`.
- **Nonlinear SWEs**: `nonlinearSWEState`, `nonlinearSWEPrimFluxX`, `nonlinearSWEPrimFluxY`,
  `nonlinearSWEPrimSource`, `nonlinearSWEFluxX`, `nonlinearSWEFluxY`, `nonlinearSWESource`,
  `nonlinearSWEFluxX_state`, `nonlinearSWEFluxY_state`, `nonlinearSWESource_state`,
  `nonlinearSWEJacobianX`, `nonlinearSWEJacobianY`, `hasFDerivAt_nonlinearSWEFluxX`,
  `hasFDerivAt_nonlinearSWEFluxY`, `charpoly_nonlinearSWEJacobianX`,
  `charpoly_nonlinearSWEJacobianY`, `isRoot_charpoly_nonlinearSWEJacobianX_iff`,
  `isRoot_charpoly_nonlinearSWEJacobianY_iff`, `nonlinearSWEMaxWaveSpeed`,
  `isGreatest_abs_eigenvalue_nonlinearSWEJacobianX`,
  `isGreatest_abs_eigenvalue_nonlinearSWEJacobianY`, `isClassicalNonlinearSWESolution_iff`,
  `isClassicalNonlinearSWESolution_lakeAtRest`.

## Source correspondence

- `arXiv:2408.03483v1`, Section 2.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_03483

open Polynomial

/-! ### 1. Three-Component State Vectors and 2D Conservative Balance Laws -/

/-- Three-component vector $(a, b, c)^\top \in \mathbb{R}^3$ represented in `Fin 3 → ℝ`. -/
def sweVec (a b c : ℝ) : Fin 3 → ℝ := ![a, b, c]

theorem sweVec_def (a b c : ℝ) : sweVec a b c = ![a, b, c] := by rfl
@[simp, grind =] theorem sweVec_zero (a b c : ℝ) : sweVec a b c 0 = a := by rfl
@[simp, grind =] theorem sweVec_one (a b c : ℝ) : sweVec a b c 1 = b := by rfl
@[simp, grind =] theorem sweVec_two (a b c : ℝ) : sweVec a b c 2 = c := by rfl

@[simp, grind =]
theorem sweVec_zero_zero_zero : sweVec 0 0 0 = 0 := by ext i; fin_cases i <;> rfl

@[simp]
theorem sweVec_eta (U : Fin 3 → ℝ) : sweVec (U 0) (U 1) (U 2) = U := by
  ext i; fin_cases i <;> rfl

theorem sweVec_ext_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} :
    sweVec a₁ b₁ c₁ = sweVec a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1, congr_fun h 2⟩, fun ⟨h0, h1, h2⟩ ↦ by subst_vars; rfl⟩

theorem sweVec_eq_zero_iff {a b c : ℝ} : sweVec a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [← sweVec_zero_zero_zero, sweVec_ext_iff]

@[simp, grind =]
theorem sweVec_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    sweVec a₁ b₁ c₁ + sweVec a₂ b₂ c₂ = sweVec (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem sweVec_sub (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    sweVec a₁ b₁ c₁ - sweVec a₂ b₂ c₂ = sweVec (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem sweVec_smul (r a b c : ℝ) : r • sweVec a b c = sweVec (r * a) (r * b) (r * c) := by
  ext i; fin_cases i <;> rfl

/-- Pointwise residual of the 2D conservative balance law
$\partial_t \mathbf{U} + \partial_x \mathbf{F}(\mathbf{U}) +
\partial_y \mathbf{G}(\mathbf{U}) - \mathbf{S}(\mathbf{U})$ evaluated at $(t, x, y)$. -/
noncomputable def balanceLawResidual (F G S : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (U : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) (t x y : ℝ) : Fin 3 → ℝ :=
  fun i ↦
    deriv (fun τ ↦ U τ x y i) t + deriv (fun ξ ↦ F (U t ξ y) i) x +
      deriv (fun ζ ↦ G (U t x ζ) i) y - S (U t x y) i

theorem balanceLawResidual_def (F G S : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (U : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) (t x y : ℝ) :
    balanceLawResidual F G S U t x y = fun i ↦
      deriv (fun τ ↦ U τ x y i) t + deriv (fun ξ ↦ F (U t ξ y) i) x +
        deriv (fun ζ ↦ G (U t x ζ) i) y - S (U t x y) i := by rfl

@[simp, grind =]
theorem balanceLawResidual_apply (F G S : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (U : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) (t x y : ℝ) (i : Fin 3) :
    balanceLawResidual F G S U t x y i =
      deriv (fun τ ↦ U τ x y i) t + deriv (fun ξ ↦ F (U t ξ y) i) x +
        deriv (fun ζ ↦ G (U t x ζ) i) y - S (U t x y) i := by rfl

/-- Classical solution predicate for the 2D conservative balance law
$\partial_t \mathbf{U} + \partial_x \mathbf{F}(\mathbf{U}) +
\partial_y \mathbf{G}(\mathbf{U}) = \mathbf{S}(\mathbf{U})$. -/
def IsClassicalBalanceSolution (F G S : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (U : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) : Prop :=
  (∀ t x y i, DifferentiableAt ℝ (fun τ ↦ U τ x y i) t) ∧
  (∀ t x y i, DifferentiableAt ℝ (fun ξ ↦ U t ξ y i) x) ∧
  (∀ t x y i, DifferentiableAt ℝ (fun ζ ↦ U t x ζ i) y) ∧
  (∀ t x y i, DifferentiableAt ℝ (fun ξ ↦ F (U t ξ y) i) x) ∧
  (∀ t x y i, DifferentiableAt ℝ (fun ζ ↦ G (U t x ζ) i) y) ∧
  (∀ t x y, balanceLawResidual F G S U t x y = 0)

theorem isClassicalBalanceSolution_def (F G S : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (U : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) :
    IsClassicalBalanceSolution F G S U ↔
      (∀ t x y i, DifferentiableAt ℝ (fun τ ↦ U τ x y i) t) ∧
      (∀ t x y i, DifferentiableAt ℝ (fun ξ ↦ U t ξ y i) x) ∧
      (∀ t x y i, DifferentiableAt ℝ (fun ζ ↦ U t x ζ i) y) ∧
      (∀ t x y i, DifferentiableAt ℝ (fun ξ ↦ F (U t ξ y) i) x) ∧
      (∀ t x y i, DifferentiableAt ℝ (fun ζ ↦ G (U t x ζ) i) y) ∧
      (∀ t x y, balanceLawResidual F G S U t x y = 0) := Iff.rfl

@[simp, grind =]
theorem isClassicalBalanceSolution_iff (F G S : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (U : ℝ → ℝ → ℝ → (Fin 3 → ℝ)) :
    IsClassicalBalanceSolution F G S U ↔
      (∀ t x y i, DifferentiableAt ℝ (fun τ ↦ U τ x y i) t) ∧
      (∀ t x y i, DifferentiableAt ℝ (fun ξ ↦ U t ξ y i) x) ∧
      (∀ t x y i, DifferentiableAt ℝ (fun ζ ↦ U t x ζ i) y) ∧
      (∀ t x y i, DifferentiableAt ℝ (fun ξ ↦ F (U t ξ y) i) x) ∧
      (∀ t x y i, DifferentiableAt ℝ (fun ζ ↦ G (U t x ζ) i) y) ∧
      (∀ t x y, balanceLawResidual F G S U t x y = 0) := Iff.rfl

/-- Any constant state $\mathbf{U}_0$ with $\mathbf{S}(\mathbf{U}_0) = 0$ is an exact classical
solution of the balance law. -/
theorem isClassicalBalanceSolution_const (F G S : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (U₀ : Fin 3 → ℝ) (hS : S U₀ = 0) :
    IsClassicalBalanceSolution F G S (fun _ _ _ ↦ U₀) := by
  refine ⟨fun _ _ _ _ ↦ differentiableAt_const _, fun _ _ _ _ ↦ differentiableAt_const _,
    fun _ _ _ _ ↦ differentiableAt_const _, fun _ _ _ _ ↦ differentiableAt_const _,
    fun _ _ _ _ ↦ differentiableAt_const _, fun t x y ↦ ?_⟩
  ext i; simp [balanceLawResidual, hS]

/-! ### 2. Linear Shallow Water Equations, Jacobians, Wave Speeds & Smooth Energy Law -/

/-- Linear SWE $x$-flux $\mathbf{F}(\mathbf{U}) = (H u, g \eta, 0)^\top$. -/
def linearSWEFluxX (H g : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ := sweVec (H * U 1) (g * U 0) 0

/-- Linear SWE $y$-flux $\mathbf{G}(\mathbf{U}) = (H v, 0, g \eta)^\top$. -/
def linearSWEFluxY (H g : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ := sweVec (H * U 2) 0 (g * U 0)

/-- Linear SWE Coriolis source $\mathbf{S}(\mathbf{U}) = (0, f v, -f u)^\top$. -/
def linearSWESource (f : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ := sweVec 0 (f * U 2) (-f * U 1)

theorem linearSWEFluxX_def (H g : ℝ) (U : Fin 3 → ℝ) :
    linearSWEFluxX H g U = sweVec (H * U 1) (g * U 0) 0 := by rfl
theorem linearSWEFluxY_def (H g : ℝ) (U : Fin 3 → ℝ) :
    linearSWEFluxY H g U = sweVec (H * U 2) 0 (g * U 0) := by rfl
theorem linearSWESource_def (f : ℝ) (U : Fin 3 → ℝ) :
    linearSWESource f U = sweVec 0 (f * U 2) (-f * U 1) := by rfl

@[simp, grind =] theorem linearSWEFluxX_zero_idx (H g : ℝ) (U : Fin 3 → ℝ) :
    linearSWEFluxX H g U 0 = H * U 1 := by rfl
@[simp, grind =] theorem linearSWEFluxX_one_idx (H g : ℝ) (U : Fin 3 → ℝ) :
    linearSWEFluxX H g U 1 = g * U 0 := by rfl
@[simp, grind =] theorem linearSWEFluxX_two_idx (H g : ℝ) (U : Fin 3 → ℝ) :
    linearSWEFluxX H g U 2 = 0 := by rfl
@[simp, grind =] theorem linearSWEFluxY_zero_idx (H g : ℝ) (U : Fin 3 → ℝ) :
    linearSWEFluxY H g U 0 = H * U 2 := by rfl
@[simp, grind =] theorem linearSWEFluxY_one_idx (H g : ℝ) (U : Fin 3 → ℝ) :
    linearSWEFluxY H g U 1 = 0 := by rfl
@[simp, grind =] theorem linearSWEFluxY_two_idx (H g : ℝ) (U : Fin 3 → ℝ) :
    linearSWEFluxY H g U 2 = g * U 0 := by rfl
@[simp, grind =] theorem linearSWESource_zero_idx (f : ℝ) (U : Fin 3 → ℝ) :
    linearSWESource f U 0 = 0 := by rfl
@[simp, grind =] theorem linearSWESource_one_idx (f : ℝ) (U : Fin 3 → ℝ) :
    linearSWESource f U 1 = f * U 2 := by rfl
@[simp, grind =] theorem linearSWESource_two_idx (f : ℝ) (U : Fin 3 → ℝ) :
    linearSWESource f U 2 = -f * U 1 := by rfl

/-- Exact $3 \times 3$ Jacobian matrix $\partial \mathbf{F} / \partial \mathbf{U}$ of the linear
SWE $x$-flux. -/
def linearSWEJacobianX (H g : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, H, 0; g, 0, 0; 0, 0, 0]

/-- Exact $3 \times 3$ Jacobian matrix $\partial \mathbf{G} / \partial \mathbf{U}$ of the linear
SWE $y$-flux. -/
def linearSWEJacobianY (H g : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, H; 0, 0, 0; g, 0, 0]

theorem linearSWEJacobianX_def (H g : ℝ) :
    linearSWEJacobianX H g = !![0, H, 0; g, 0, 0; 0, 0, 0] := by rfl
theorem linearSWEJacobianY_def (H g : ℝ) :
    linearSWEJacobianY H g = !![0, 0, H; 0, 0, 0; g, 0, 0] := by rfl

@[simp, grind =]
theorem linearSWEJacobianX_mulVec (H g : ℝ) (U : Fin 3 → ℝ) :
    (linearSWEJacobianX H g).mulVec U = linearSWEFluxX H g U := by
  ext i; fin_cases i <;>
    simp [linearSWEJacobianX, linearSWEFluxX, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp, grind =]
theorem linearSWEJacobianY_mulVec (H g : ℝ) (U : Fin 3 → ℝ) :
    (linearSWEJacobianY H g).mulVec U = linearSWEFluxY H g U := by
  ext i; fin_cases i <;>
    simp [linearSWEJacobianY, linearSWEFluxY, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Linear map representation of `linearSWEFluxX H g`. -/
def linearSWEFluxXLin (H g : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  (linearSWEJacobianX H g).mulVecLin

/-- Linear map representation of `linearSWEFluxY H g`. -/
def linearSWEFluxYLin (H g : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  (linearSWEJacobianY H g).mulVecLin

/-- Linear map representation of `linearSWESource f`. -/
def linearSWESourceLin (f : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := linearSWESource f
  map_add' _ _ := by ext i; fin_cases i <;> simp [linearSWESource] <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp [linearSWESource] <;> ring

@[simp, grind =] theorem linearSWEFluxXLin_apply (H g : ℝ) (U : Fin 3 → ℝ) :
    linearSWEFluxXLin H g U = linearSWEFluxX H g U := linearSWEJacobianX_mulVec H g U
@[simp, grind =] theorem linearSWEFluxYLin_apply (H g : ℝ) (U : Fin 3 → ℝ) :
    linearSWEFluxYLin H g U = linearSWEFluxY H g U := linearSWEJacobianY_mulVec H g U
@[simp, grind =] theorem linearSWESourceLin_apply (f : ℝ) (U : Fin 3 → ℝ) :
    linearSWESourceLin f U = linearSWESource f U := by rfl

theorem isLinearMap_linearSWEFluxX (H g : ℝ) : IsLinearMap ℝ (linearSWEFluxX H g) :=
  { map_add := fun _ _ ↦ by simp [← linearSWEFluxXLin_apply]
    map_smul := fun _ _ ↦ by simp [← linearSWEFluxXLin_apply] }

theorem isLinearMap_linearSWEFluxY (H g : ℝ) : IsLinearMap ℝ (linearSWEFluxY H g) :=
  { map_add := fun _ _ ↦ by simp [← linearSWEFluxYLin_apply]
    map_smul := fun _ _ ↦ by simp [← linearSWEFluxYLin_apply] }

theorem isLinearMap_linearSWESource (f : ℝ) : IsLinearMap ℝ (linearSWESource f) :=
  (linearSWESourceLin f).isLinear

/-- Exact Fréchet derivative of `linearSWEFluxX H g` at any state `U : Fin 3 → ℝ`. -/
theorem hasFDerivAt_linearSWEFluxX (H g : ℝ) (U : Fin 3 → ℝ) :
    HasFDerivAt (linearSWEFluxX H g)
      ((linearSWEJacobianX H g).mulVecLin.toContinuousLinearMap) U := by
  have hfun : linearSWEFluxX H g =
      ⇑((linearSWEJacobianX H g).mulVecLin.toContinuousLinearMap) := by
    ext V i; simp [LinearMap.coe_toContinuousLinearMap']
  rw [hfun]; exact ((linearSWEJacobianX H g).mulVecLin.toContinuousLinearMap).hasFDerivAt

/-- Exact Fréchet derivative of `linearSWEFluxY H g` at any state `U : Fin 3 → ℝ`. -/
theorem hasFDerivAt_linearSWEFluxY (H g : ℝ) (U : Fin 3 → ℝ) :
    HasFDerivAt (linearSWEFluxY H g)
      ((linearSWEJacobianY H g).mulVecLin.toContinuousLinearMap) U := by
  have hfun : linearSWEFluxY H g =
      ⇑((linearSWEJacobianY H g).mulVecLin.toContinuousLinearMap) := by
    ext V i; simp [LinearMap.coe_toContinuousLinearMap']
  rw [hfun]; exact ((linearSWEJacobianY H g).mulVecLin.toContinuousLinearMap).hasFDerivAt

@[simp, grind =] theorem fderiv_linearSWEFluxX (H g : ℝ) (U : Fin 3 → ℝ) :
    fderiv ℝ (linearSWEFluxX H g) U =
      (linearSWEJacobianX H g).mulVecLin.toContinuousLinearMap :=
  (hasFDerivAt_linearSWEFluxX H g U).fderiv

@[simp, grind =] theorem fderiv_linearSWEFluxY (H g : ℝ) (U : Fin 3 → ℝ) :
    fderiv ℝ (linearSWEFluxY H g) U =
      (linearSWEJacobianY H g).mulVecLin.toContinuousLinearMap :=
  (hasFDerivAt_linearSWEFluxY H g U).fderiv

/-- Characteristic polynomial of the linear SWE $x$-flux Jacobian: $X^3 - g H X$. -/
theorem charpoly_linearSWEJacobianX (H g : ℝ) :
    (linearSWEJacobianX H g).charpoly = X ^ 3 - C (g * H) * X := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, linearSWEJacobianX, Matrix.scalar_apply]
  ring

/-- Characteristic polynomial of the linear SWE $y$-flux Jacobian: $X^3 - g H X$. -/
theorem charpoly_linearSWEJacobianY (H g : ℝ) :
    (linearSWEJacobianY H g).charpoly = X ^ 3 - C (g * H) * X := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, linearSWEJacobianY, Matrix.scalar_apply]
  ring

/-- For $g H \ge 0$, the characteristic roots of `linearSWEJacobianX H g` are precisely
$0$, $\sqrt{gH}$, and $-\sqrt{gH}$. -/
theorem isRoot_charpoly_linearSWEJacobianX_iff {H g : ℝ} (hgH : 0 ≤ g * H) (μ : ℝ) :
    (linearSWEJacobianX H g).charpoly.IsRoot μ ↔
      μ ∈ ({0, Real.sqrt (g * H), -Real.sqrt (g * H)} : Set ℝ) := by
  rw [Polynomial.IsRoot.def, charpoly_linearSWEJacobianX]
  simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hsq : Real.sqrt (g * H) ^ 2 = g * H := Real.sq_sqrt hgH
  have hfac : μ ^ 3 - g * H * μ =
      μ * (μ - Real.sqrt (g * H)) * (μ + Real.sqrt (g * H)) := by linear_combination μ * hsq
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

/-- For $g H \ge 0$, the characteristic roots of `linearSWEJacobianY H g` are precisely
$0$, $\sqrt{gH}$, and $-\sqrt{gH}$. -/
theorem isRoot_charpoly_linearSWEJacobianY_iff {H g : ℝ} (hgH : 0 ≤ g * H) (μ : ℝ) :
    (linearSWEJacobianY H g).charpoly.IsRoot μ ↔
      μ ∈ ({0, Real.sqrt (g * H), -Real.sqrt (g * H)} : Set ℝ) := by
  rw [Polynomial.IsRoot.def, charpoly_linearSWEJacobianY, ← charpoly_linearSWEJacobianX,
    ← Polynomial.IsRoot.def]
  exact isRoot_charpoly_linearSWEJacobianX_iff hgH μ

/-- Maximum characteristic wave speed $\lambda_F = \lambda_G = \sqrt{g H}$ of the linear SWEs. -/
noncomputable def linearSWEMaxWaveSpeed (g H : ℝ) : ℝ := Real.sqrt (g * H)

theorem linearSWEMaxWaveSpeed_def (g H : ℝ) :
    linearSWEMaxWaveSpeed g H = Real.sqrt (g * H) := by rfl

@[simp]
theorem linearSWEMaxWaveSpeed_nonneg (g H : ℝ) : 0 ≤ linearSWEMaxWaveSpeed g H :=
  Real.sqrt_nonneg _

/-- For $g H \ge 0$, `linearSWEMaxWaveSpeed g H = √(g H)` is the greatest absolute eigenvalue of
`linearSWEJacobianX H g`. -/
theorem isGreatest_abs_eigenvalue_linearSWEJacobianX {H g : ℝ} (hgH : 0 ≤ g * H) :
    IsGreatest {r : ℝ | ∃ μ, (linearSWEJacobianX H g).charpoly.IsRoot μ ∧ |μ| = r}
      (linearSWEMaxWaveSpeed g H) := by
  constructor
  · refine ⟨Real.sqrt (g * H), ?_, abs_of_nonneg (Real.sqrt_nonneg _)⟩
    rw [isRoot_charpoly_linearSWEJacobianX_iff hgH]; simp
  · rintro r ⟨μ, hμ, rfl⟩
    rw [isRoot_charpoly_linearSWEJacobianX_iff hgH] at hμ
    rcases hμ with h0 | hpos | hneg
    · subst h0; simp [linearSWEMaxWaveSpeed]
    · subst hpos; simp [linearSWEMaxWaveSpeed, abs_of_nonneg (Real.sqrt_nonneg _)]
    · subst hneg; simp [linearSWEMaxWaveSpeed, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- For $g H \ge 0$, `linearSWEMaxWaveSpeed g H = √(g H)` is the greatest absolute eigenvalue of
`linearSWEJacobianY H g`. -/
theorem isGreatest_abs_eigenvalue_linearSWEJacobianY {H g : ℝ} (hgH : 0 ≤ g * H) :
    IsGreatest {r : ℝ | ∃ μ, (linearSWEJacobianY H g).charpoly.IsRoot μ ∧ |μ| = r}
      (linearSWEMaxWaveSpeed g H) := by
  have heq : (linearSWEJacobianY H g).charpoly = (linearSWEJacobianX H g).charpoly := by
    rw [charpoly_linearSWEJacobianY, charpoly_linearSWEJacobianX]
  simpa [heq] using isGreatest_abs_eigenvalue_linearSWEJacobianX hgH

/-- Explicit scalar partial-derivative characterization of `IsClassicalBalanceSolution` for the
linear Shallow Water Equations with state $\mathbf{U}(t, x, y) = (\eta, u, v)^\top$. -/
theorem isClassicalLinearSWESolution_iff (H g f : ℝ) (η u v : ℝ → ℝ → ℝ → ℝ) :
    IsClassicalBalanceSolution (linearSWEFluxX H g) (linearSWEFluxY H g) (linearSWESource f)
      (fun t x y ↦ sweVec (η t x y) (u t x y) (v t x y)) ↔
      (∀ t x y, DifferentiableAt ℝ (fun τ ↦ η τ x y) t ∧
        DifferentiableAt ℝ (fun τ ↦ u τ x y) t ∧ DifferentiableAt ℝ (fun τ ↦ v τ x y) t) ∧
      (∀ t x y, DifferentiableAt ℝ (fun ξ ↦ η t ξ y) x ∧
        DifferentiableAt ℝ (fun ξ ↦ u t ξ y) x ∧ DifferentiableAt ℝ (fun ξ ↦ v t ξ y) x) ∧
      (∀ t x y, DifferentiableAt ℝ (fun ζ ↦ η t x ζ) y ∧
        DifferentiableAt ℝ (fun ζ ↦ u t x ζ) y ∧ DifferentiableAt ℝ (fun ζ ↦ v t x ζ) y) ∧
      (∀ t x y,
        deriv (fun τ ↦ η τ x y) t + H * deriv (fun ξ ↦ u t ξ y) x +
          H * deriv (fun ζ ↦ v t x ζ) y = 0 ∧
        deriv (fun τ ↦ u τ x y) t + g * deriv (fun ξ ↦ η t ξ y) x - f * v t x y = 0 ∧
        deriv (fun τ ↦ v τ x y) t + g * deriv (fun ζ ↦ η t x ζ) y + f * u t x y = 0) := by
  constructor
  · rintro ⟨hdt, hdx, hdy, _, _, hres⟩
    refine ⟨fun t x y ↦ ⟨hdt t x y 0, hdt t x y 1, hdt t x y 2⟩,
      fun t x y ↦ ⟨hdx t x y 0, hdx t x y 1, hdx t x y 2⟩,
      fun t x y ↦ ⟨hdy t x y 0, hdy t x y 1, hdy t x y 2⟩, fun t x y ↦ ?_⟩
    have h0 := congr_fun (hres t x y) 0
    have h1 := congr_fun (hres t x y) 1
    have h2 := congr_fun (hres t x y) 2
    simp only [balanceLawResidual_apply, Pi.zero_apply, sweVec_zero, sweVec_one, sweVec_two,
      linearSWEFluxX_zero_idx, linearSWEFluxX_one_idx, linearSWEFluxX_two_idx,
      linearSWEFluxY_zero_idx, linearSWEFluxY_one_idx, linearSWEFluxY_two_idx,
      linearSWESource_zero_idx, linearSWESource_one_idx, linearSWESource_two_idx,
      deriv_const, deriv_const_mul_field] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hdt, hdx, hdy, hpde⟩
    refine ⟨fun t x y i ↦ by fin_cases i; exacts [(hdt t x y).1, (hdt t x y).2.1, (hdt t x y).2.2],
      fun t x y i ↦ by fin_cases i; exacts [(hdx t x y).1, (hdx t x y).2.1, (hdx t x y).2.2],
      fun t x y i ↦ by fin_cases i; exacts [(hdy t x y).1, (hdy t x y).2.1, (hdy t x y).2.2],
      fun t x y i ↦ by
        fin_cases i
        · exact ((hdx t x y).2.1).const_mul H
        · exact ((hdx t x y).1).const_mul g
        · exact differentiableAt_const 0,
      fun t x y i ↦ by
        fin_cases i
        · exact ((hdy t x y).2.2).const_mul H
        · exact differentiableAt_const 0
        · exact ((hdy t x y).1).const_mul g,
      fun t x y ↦ ?_⟩
    obtain ⟨e0, e1, e2⟩ := hpde t x y
    rw [← sweVec_eta (balanceLawResidual _ _ _ _ t x y), sweVec_eq_zero_iff]
    simp only [balanceLawResidual_apply, sweVec_zero, sweVec_one, sweVec_two,
      linearSWEFluxX_zero_idx, linearSWEFluxX_one_idx, linearSWEFluxX_two_idx,
      linearSWEFluxY_zero_idx, linearSWEFluxY_one_idx, linearSWEFluxY_two_idx,
      linearSWESource_zero_idx, linearSWESource_one_idx, linearSWESource_two_idx,
      deriv_const, deriv_const_mul_field]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Quadratic mechanical energy density
$E(\eta, u, v) = \frac{1}{2}\bigl(g \eta^2 + H (u^2 + v^2)\bigr)$ of the linear SWEs. -/
noncomputable def linearSWEEnergyDensity (H g η u v : ℝ) : ℝ :=
  (1 / 2) * (g * η ^ 2 + H * (u ^ 2 + v ^ 2))

/-- Horizontal $x$-energy flux $g H \eta u$ of the linear SWEs. -/
def linearSWEEnergyFluxX (H g η u : ℝ) : ℝ := g * H * η * u

/-- Horizontal $y$-energy flux $g H \eta v$ of the linear SWEs. -/
def linearSWEEnergyFluxY (H g η v : ℝ) : ℝ := g * H * η * v

theorem linearSWEEnergyDensity_def (H g η u v : ℝ) :
    linearSWEEnergyDensity H g η u v = (1 / 2) * (g * η ^ 2 + H * (u ^ 2 + v ^ 2)) := by rfl
theorem linearSWEEnergyFluxX_def (H g η u : ℝ) :
    linearSWEEnergyFluxX H g η u = g * H * η * u := by rfl
theorem linearSWEEnergyFluxY_def (H g η v : ℝ) :
    linearSWEEnergyFluxY H g η v = g * H * η * v := by rfl

private theorem hasDerivAt_sq_of_diff {φ : ℝ → ℝ} {s : ℝ} (h : DifferentiableAt ℝ φ s) :
    HasDerivAt (fun z ↦ φ z ^ 2) (2 * φ s * deriv φ s) s := by
  have hmul : HasDerivAt (fun z ↦ φ z * φ z) (deriv φ s * φ s + φ s * deriv φ s) s :=
    h.hasDerivAt.fun_mul h.hasDerivAt
  have hfun : (fun z ↦ φ z ^ 2) = (fun z ↦ φ z * φ z) := by ext z; exact sq _
  rw [hfun]
  convert hmul using 1
  ring

/-- Exact smooth energy conservation law for the linear Shallow Water Equations: along any
classical solution $(\eta, u, v)$, the Coriolis parameter $f$ cancels identically and
$\partial_t E + \partial_x (g H \eta u) + \partial_y (g H \eta v) = 0$. -/
theorem deriv_linearSWEEnergy_conservation {H g f : ℝ} {η u v : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsClassicalBalanceSolution (linearSWEFluxX H g) (linearSWEFluxY H g)
      (linearSWESource f) (fun t x y ↦ sweVec (η t x y) (u t x y) (v t x y)))
    (t x y : ℝ) :
    deriv (fun τ ↦ linearSWEEnergyDensity H g (η τ x y) (u τ x y) (v τ x y)) t +
      deriv (fun ξ ↦ linearSWEEnergyFluxX H g (η t ξ y) (u t ξ y)) x +
      deriv (fun ζ ↦ linearSWEEnergyFluxY H g (η t x ζ) (v t x ζ)) y = 0 := by
  rw [isClassicalLinearSWESolution_iff] at hsol
  obtain ⟨hdt, hdx, hdy, hpde⟩ := hsol
  obtain ⟨dηt, dut, dvt⟩ := hdt t x y
  obtain ⟨dηx, dux, _⟩ := hdx t x y
  obtain ⟨dηy, _, dvy⟩ := hdy t x y
  obtain ⟨e0, e1, e2⟩ := hpde t x y
  have hEt : HasDerivAt
      (fun τ ↦ linearSWEEnergyDensity H g (η τ x y) (u τ x y) (v τ x y))
      ((1 / 2) * (g * (2 * η t x y * deriv (fun τ ↦ η τ x y) t) +
        H * (2 * u t x y * deriv (fun τ ↦ u τ x y) t +
          2 * v t x y * deriv (fun τ ↦ v τ x y) t))) t :=
    (((hasDerivAt_sq_of_diff dηt).const_mul g).fun_add
      (((hasDerivAt_sq_of_diff dut).fun_add (hasDerivAt_sq_of_diff dvt)).const_mul H)).const_mul
      (1 / 2)
  have hFx : HasDerivAt (fun ξ ↦ linearSWEEnergyFluxX H g (η t ξ y) (u t ξ y))
      (g * H * (deriv (fun ξ ↦ η t ξ y) x * u t x y +
        η t x y * deriv (fun ξ ↦ u t ξ y) x)) x := by
    have hmul := (dηx.hasDerivAt.fun_mul dux.hasDerivAt).const_mul (g * H)
    have hfun : (fun ξ ↦ linearSWEEnergyFluxX H g (η t ξ y) (u t ξ y)) =
        (fun ξ ↦ g * H * (η t ξ y * u t ξ y)) := by ext ξ; simp [linearSWEEnergyFluxX, mul_assoc]
    rwa [hfun]
  have hGy : HasDerivAt (fun ζ ↦ linearSWEEnergyFluxY H g (η t x ζ) (v t x ζ))
      (g * H * (deriv (fun ζ ↦ η t x ζ) y * v t x y +
        η t x y * deriv (fun ζ ↦ v t x ζ) y)) y := by
    have hmul := (dηy.hasDerivAt.fun_mul dvy.hasDerivAt).const_mul (g * H)
    have hfun : (fun ζ ↦ linearSWEEnergyFluxY H g (η t x ζ) (v t x ζ)) =
        (fun ζ ↦ g * H * (η t x ζ * v t x ζ)) := by ext ζ; simp [linearSWEEnergyFluxY, mul_assoc]
    rwa [hfun]
  rw [hEt.deriv, hFx.deriv, hGy.deriv]
  linear_combination (g * η t x y) * e0 + (H * u t x y) * e1 + (H * v t x y) * e2

/-! ### 3. Nonlinear Shallow Water Equations, Fréchet Jacobians, Wave Speeds & Equilibria -/

/-- Conserved state vector $\mathbf{U} = (h, h u, h v)^\top$ of the 2D nonlinear SWEs. -/
def nonlinearSWEState (h u v : ℝ) : Fin 3 → ℝ := sweVec h (h * u) (h * v)

/-- Primitive-variable $x$-flux $(h u, h u^2 + \frac{1}{2} g h^2, h u v)^\top$. -/
noncomputable def nonlinearSWEPrimFluxX (g h u v : ℝ) : Fin 3 → ℝ :=
  sweVec (h * u) (h * u ^ 2 + (1 / 2) * g * h ^ 2) (h * u * v)

/-- Primitive-variable $y$-flux $(h v, h u v, h v^2 + \frac{1}{2} g h^2)^\top$. -/
noncomputable def nonlinearSWEPrimFluxY (g h u v : ℝ) : Fin 3 → ℝ :=
  sweVec (h * v) (h * u * v) (h * v ^ 2 + (1 / 2) * g * h ^ 2)

/-- Primitive-variable Coriolis source $(0, f h v, -f h u)^\top$. -/
def nonlinearSWEPrimSource (f h u v : ℝ) : Fin 3 → ℝ := sweVec 0 (f * h * v) (-f * h * u)

/-- Conserved-variable $x$-flux
$\mathbf{F}(\mathbf{U}) = (U_1, U_1^2 / U_0 + \frac{1}{2} g U_0^2, U_1 U_2 / U_0)^\top$. -/
noncomputable def nonlinearSWEFluxX (g : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  sweVec (U 1) (U 1 ^ 2 / U 0 + (1 / 2) * g * U 0 ^ 2) (U 1 * U 2 / U 0)

/-- Conserved-variable $y$-flux
$\mathbf{G}(\mathbf{U}) = (U_2, U_1 U_2 / U_0, U_2^2 / U_0 + \frac{1}{2} g U_0^2)^\top$. -/
noncomputable def nonlinearSWEFluxY (g : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  sweVec (U 2) (U 1 * U 2 / U 0) (U 2 ^ 2 / U 0 + (1 / 2) * g * U 0 ^ 2)

/-- Conserved-variable Coriolis source $\mathbf{S}(\mathbf{U}) = (0, f U_2, -f U_1)^\top$. -/
def nonlinearSWESource (f : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ := sweVec 0 (f * U 2) (-f * U 1)

theorem nonlinearSWEState_def (h u v : ℝ) :
    nonlinearSWEState h u v = sweVec h (h * u) (h * v) := by rfl
theorem nonlinearSWEPrimFluxX_def (g h u v : ℝ) :
    nonlinearSWEPrimFluxX g h u v =
      sweVec (h * u) (h * u ^ 2 + (1 / 2) * g * h ^ 2) (h * u * v) := by rfl
theorem nonlinearSWEPrimFluxY_def (g h u v : ℝ) :
    nonlinearSWEPrimFluxY g h u v =
      sweVec (h * v) (h * u * v) (h * v ^ 2 + (1 / 2) * g * h ^ 2) := by rfl
theorem nonlinearSWEPrimSource_def (f h u v : ℝ) :
    nonlinearSWEPrimSource f h u v = sweVec 0 (f * h * v) (-f * h * u) := by rfl
theorem nonlinearSWEFluxX_def (g : ℝ) (U : Fin 3 → ℝ) :
    nonlinearSWEFluxX g U =
      sweVec (U 1) (U 1 ^ 2 / U 0 + (1 / 2) * g * U 0 ^ 2) (U 1 * U 2 / U 0) := by rfl
theorem nonlinearSWEFluxY_def (g : ℝ) (U : Fin 3 → ℝ) :
    nonlinearSWEFluxY g U =
      sweVec (U 2) (U 1 * U 2 / U 0) (U 2 ^ 2 / U 0 + (1 / 2) * g * U 0 ^ 2) := by rfl
theorem nonlinearSWESource_def (f : ℝ) (U : Fin 3 → ℝ) :
    nonlinearSWESource f U = sweVec 0 (f * U 2) (-f * U 1) := by rfl

@[simp, grind =] theorem nonlinearSWEState_zero_idx (h u v : ℝ) :
    nonlinearSWEState h u v 0 = h := by rfl
@[simp, grind =] theorem nonlinearSWEState_one_idx (h u v : ℝ) :
    nonlinearSWEState h u v 1 = h * u := by rfl
@[simp, grind =] theorem nonlinearSWEState_two_idx (h u v : ℝ) :
    nonlinearSWEState h u v 2 = h * v := by rfl
@[simp, grind =] theorem nonlinearSWEFluxX_zero_idx (g : ℝ) (U : Fin 3 → ℝ) :
    nonlinearSWEFluxX g U 0 = U 1 := by rfl
@[simp, grind =] theorem nonlinearSWEFluxX_one_idx (g : ℝ) (U : Fin 3 → ℝ) :
    nonlinearSWEFluxX g U 1 = U 1 ^ 2 / U 0 + (1 / 2) * g * U 0 ^ 2 := by rfl
@[simp, grind =] theorem nonlinearSWEFluxX_two_idx (g : ℝ) (U : Fin 3 → ℝ) :
    nonlinearSWEFluxX g U 2 = U 1 * U 2 / U 0 := by rfl
@[simp, grind =] theorem nonlinearSWEFluxY_zero_idx (g : ℝ) (U : Fin 3 → ℝ) :
    nonlinearSWEFluxY g U 0 = U 2 := by rfl
@[simp, grind =] theorem nonlinearSWEFluxY_one_idx (g : ℝ) (U : Fin 3 → ℝ) :
    nonlinearSWEFluxY g U 1 = U 1 * U 2 / U 0 := by rfl
@[simp, grind =] theorem nonlinearSWEFluxY_two_idx (g : ℝ) (U : Fin 3 → ℝ) :
    nonlinearSWEFluxY g U 2 = U 2 ^ 2 / U 0 + (1 / 2) * g * U 0 ^ 2 := by rfl
@[simp, grind =] theorem nonlinearSWESource_zero_idx (f : ℝ) (U : Fin 3 → ℝ) :
    nonlinearSWESource f U 0 = 0 := by rfl
@[simp, grind =] theorem nonlinearSWESource_one_idx (f : ℝ) (U : Fin 3 → ℝ) :
    nonlinearSWESource f U 1 = f * U 2 := by rfl
@[simp, grind =] theorem nonlinearSWESource_two_idx (f : ℝ) (U : Fin 3 → ℝ) :
    nonlinearSWESource f U 2 = -f * U 1 := by rfl

/-- When $h \ne 0$, evaluating `nonlinearSWEFluxX` on `nonlinearSWEState h u v` recovers
`nonlinearSWEPrimFluxX`. -/
theorem nonlinearSWEFluxX_state {g h u v : ℝ} (hh : h ≠ 0) :
    nonlinearSWEFluxX g (nonlinearSWEState h u v) = nonlinearSWEPrimFluxX g h u v := by
  rw [nonlinearSWEFluxX_def, nonlinearSWEPrimFluxX_def, sweVec_ext_iff]
  refine ⟨by simp, ?_, ?_⟩
  · simp only [nonlinearSWEState_zero_idx, nonlinearSWEState_one_idx]; field_simp [hh]
  · simp only [nonlinearSWEState_zero_idx, nonlinearSWEState_one_idx, nonlinearSWEState_two_idx]
    field_simp [hh]

/-- When $h \ne 0$, evaluating `nonlinearSWEFluxY` on `nonlinearSWEState h u v` recovers
`nonlinearSWEPrimFluxY`. -/
theorem nonlinearSWEFluxY_state {g h u v : ℝ} (hh : h ≠ 0) :
    nonlinearSWEFluxY g (nonlinearSWEState h u v) = nonlinearSWEPrimFluxY g h u v := by
  rw [nonlinearSWEFluxY_def, nonlinearSWEPrimFluxY_def, sweVec_ext_iff]
  refine ⟨by simp, ?_, ?_⟩
  · simp only [nonlinearSWEState_zero_idx, nonlinearSWEState_one_idx, nonlinearSWEState_two_idx]
    field_simp [hh]
  · simp only [nonlinearSWEState_zero_idx, nonlinearSWEState_two_idx]; field_simp [hh]

/-- Evaluating `nonlinearSWESource` on `nonlinearSWEState h u v` recovers
`nonlinearSWEPrimSource`. -/
@[simp, grind =]
theorem nonlinearSWESource_state (f h u v : ℝ) :
    nonlinearSWESource f (nonlinearSWEState h u v) = nonlinearSWEPrimSource f h u v := by
  rw [nonlinearSWESource_def, nonlinearSWEPrimSource_def, sweVec_ext_iff]
  simp only [nonlinearSWEState_one_idx, nonlinearSWEState_two_idx]
  exact ⟨trivial, by ring, by ring⟩

/-- Exact $3 \times 3$ Jacobian matrix $\partial \mathbf{F} / \partial \mathbf{U}$ of the nonlinear
SWE $x$-flux at $\mathbf{U} = (h, h u, h v)^\top$. -/
def nonlinearSWEJacobianX (g h u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; g * h - u ^ 2, 2 * u, 0; -u * v, v, u]

/-- Exact $3 \times 3$ Jacobian matrix $\partial \mathbf{G} / \partial \mathbf{U}$ of the nonlinear
SWE $y$-flux at $\mathbf{U} = (h, h u, h v)^\top$. -/
def nonlinearSWEJacobianY (g h u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; -u * v, v, u; g * h - v ^ 2, 0, 2 * v]

theorem nonlinearSWEJacobianX_def (g h u v : ℝ) :
    nonlinearSWEJacobianX g h u v = !![0, 1, 0; g * h - u ^ 2, 2 * u, 0; -u * v, v, u] := by rfl
theorem nonlinearSWEJacobianY_def (g h u v : ℝ) :
    nonlinearSWEJacobianY g h u v = !![0, 0, 1; -u * v, v, u; g * h - v ^ 2, 0, 2 * v] := by rfl

private theorem hasFDerivAt_inv_coord0 {U : Fin 3 → ℝ} (hU0 : U 0 ≠ 0) :
    HasFDerivAt (fun V : Fin 3 → ℝ ↦ (V 0)⁻¹)
      ((-(U 0 ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) U := by
  have h1 : HasFDerivAt (fun x : ℝ ↦ x⁻¹)
      (ContinuousLinearMap.toSpanSingleton ℝ (-(U 0 ^ 2)⁻¹)) (U 0) := hasFDerivAt_inv hU0
  have h2 : HasFDerivAt (fun V : Fin 3 → ℝ ↦ V 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) U := hasFDerivAt_apply 0 U
  refine (h1.comp U h2).congr_fderiv ?_
  ext W; simp [ContinuousLinearMap.toSpanSingleton_apply]; ring

private theorem hasFDerivAt_quot_coord (i j : Fin 3) {U : Fin 3 → ℝ} (hU0 : U 0 ≠ 0) :
    HasFDerivAt (fun V : Fin 3 → ℝ ↦ V i * V j / V 0)
      ((U j / U 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i +
        (U i / U 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j -
        (U i * U j / U 0 ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0)
      U := by
  have hprod : HasFDerivAt (fun V : Fin 3 → ℝ ↦ (V i * V j) * (V 0)⁻¹) _ U :=
    ((hasFDerivAt_apply (𝕜 := ℝ) i U).mul (hasFDerivAt_apply (𝕜 := ℝ) j U)).mul
      (hasFDerivAt_inv_coord0 hU0)
  have hfun : (fun V : Fin 3 → ℝ ↦ V i * V j / V 0) =
      (fun V : Fin 3 → ℝ ↦ (V i * V j) * (V 0)⁻¹) := by ext V; exact div_eq_mul_inv _ _
  rw [hfun]
  refine hprod.congr_fderiv ?_
  ext W
  simp only [add_apply, sub_apply, smul_apply, Pi.mul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  field_simp [hU0]; ring

private theorem hasFDerivAt_mom_flux_coord (i : Fin 3) (g : ℝ) {U : Fin 3 → ℝ} (hU0 : U 0 ≠ 0) :
    HasFDerivAt (fun V : Fin 3 → ℝ ↦ V i ^ 2 / V 0 + (1 / 2) * g * V 0 ^ 2)
      ((2 * (U i / U 0)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i +
        (g * U 0 - (U i / U 0) ^ 2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) U := by
  have hsq : HasFDerivAt (fun V : Fin 3 → ℝ ↦ (1 / 2) * g * (V 0 * V 0)) _ U :=
    ((hasFDerivAt_apply (𝕜 := ℝ) 0 U).mul (hasFDerivAt_apply (𝕜 := ℝ) 0 U)).const_mul
      ((1 / 2) * g)
  have hsum : HasFDerivAt
      (fun V : Fin 3 → ℝ ↦ V i * V i / V 0 + (1 / 2) * g * (V 0 * V 0)) _ U :=
    (hasFDerivAt_quot_coord i i hU0).add hsq
  have hfun : (fun V : Fin 3 → ℝ ↦ V i ^ 2 / V 0 + (1 / 2) * g * V 0 ^ 2) =
      (fun V : Fin 3 → ℝ ↦ V i * V i / V 0 + (1 / 2) * g * (V 0 * V 0)) := by ext V; simp [sq]
  rw [hfun]
  refine hsum.congr_fderiv ?_
  ext W
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  field_simp [hU0]; ring

/-- Exact Fréchet derivative of `nonlinearSWEFluxX g` at $\mathbf{U} = (h, h u, h v)^\top$ for
$h \ne 0$. -/
theorem hasFDerivAt_nonlinearSWEFluxX {g h u v : ℝ} (hh : h ≠ 0) :
    HasFDerivAt (nonlinearSWEFluxX g)
      ((nonlinearSWEJacobianX g h u v).mulVecLin.toContinuousLinearMap)
      (nonlinearSWEState h u v) := by
  set U := nonlinearSWEState h u v
  have hU0 : U 0 ≠ 0 := hh
  have hmv : ∀ W : Fin 3 → ℝ, (nonlinearSWEJacobianX g h u v).mulVec W =
      sweVec (W 1) ((g * h - u ^ 2) * W 0 + 2 * u * W 1)
        ((-u * v) * W 0 + v * W 1 + u * W 2) := fun W ↦ by
    ext k; fin_cases k <;>
      simp [nonlinearSWEJacobianX, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hasFDerivAt_pi']; intro i; fin_cases i
  · refine (hasFDerivAt_apply (𝕜 := ℝ) 1 U).congr_fderiv ?_
    ext W; simp [LinearMap.coe_toContinuousLinearMap', hmv]
  · refine (hasFDerivAt_mom_flux_coord 1 g hU0).congr_fderiv ?_
    ext W
    simp only [Fin.reduceFinMk, U, nonlinearSWEState_zero_idx, nonlinearSWEState_one_idx,
      add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, hmv, sweVec_one, smul_eq_mul]
    field_simp [hh]; ring
  · refine (hasFDerivAt_quot_coord 1 2 hU0).congr_fderiv ?_
    ext W
    simp only [Fin.reduceFinMk, U, nonlinearSWEState_zero_idx, nonlinearSWEState_one_idx,
      nonlinearSWEState_two_idx, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      hmv, sweVec_two, smul_eq_mul]
    field_simp [hh]; ring

/-- Exact Fréchet derivative of `nonlinearSWEFluxY g` at $\mathbf{U} = (h, h u, h v)^\top$ for
$h \ne 0$. -/
theorem hasFDerivAt_nonlinearSWEFluxY {g h u v : ℝ} (hh : h ≠ 0) :
    HasFDerivAt (nonlinearSWEFluxY g)
      ((nonlinearSWEJacobianY g h u v).mulVecLin.toContinuousLinearMap)
      (nonlinearSWEState h u v) := by
  set U := nonlinearSWEState h u v
  have hU0 : U 0 ≠ 0 := hh
  have hmv : ∀ W : Fin 3 → ℝ, (nonlinearSWEJacobianY g h u v).mulVec W =
      sweVec (W 2) ((-u * v) * W 0 + v * W 1 + u * W 2)
        ((g * h - v ^ 2) * W 0 + 2 * v * W 2) := fun W ↦ by
    ext k; fin_cases k <;>
      simp [nonlinearSWEJacobianY, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hasFDerivAt_pi']; intro i; fin_cases i
  · refine (hasFDerivAt_apply (𝕜 := ℝ) 2 U).congr_fderiv ?_
    ext W; simp [LinearMap.coe_toContinuousLinearMap', hmv]
  · refine (hasFDerivAt_quot_coord 1 2 hU0).congr_fderiv ?_
    ext W
    simp only [Fin.reduceFinMk, U, nonlinearSWEState_zero_idx, nonlinearSWEState_one_idx,
      nonlinearSWEState_two_idx, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      hmv, sweVec_one, smul_eq_mul]
    field_simp [hh]; ring
  · refine (hasFDerivAt_mom_flux_coord 2 g hU0).congr_fderiv ?_
    ext W
    simp only [Fin.reduceFinMk, U, nonlinearSWEState_zero_idx, nonlinearSWEState_two_idx,
      add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, hmv, sweVec_two, smul_eq_mul]
    field_simp [hh]; ring

theorem fderiv_nonlinearSWEFluxX {g h u v : ℝ} (hh : h ≠ 0) :
    fderiv ℝ (nonlinearSWEFluxX g) (nonlinearSWEState h u v) =
      (nonlinearSWEJacobianX g h u v).mulVecLin.toContinuousLinearMap :=
  (hasFDerivAt_nonlinearSWEFluxX hh).fderiv

theorem fderiv_nonlinearSWEFluxY {g h u v : ℝ} (hh : h ≠ 0) :
    fderiv ℝ (nonlinearSWEFluxY g) (nonlinearSWEState h u v) =
      (nonlinearSWEJacobianY g h u v).mulVecLin.toContinuousLinearMap :=
  (hasFDerivAt_nonlinearSWEFluxY hh).fderiv

/-- Characteristic polynomial of the nonlinear SWE $x$-flux Jacobian:
$(X - u)\bigl((X - u)^2 - g h\bigr)$. -/
theorem charpoly_nonlinearSWEJacobianX (g h u v : ℝ) :
    (nonlinearSWEJacobianX g h u v).charpoly = (X - C u) * ((X - C u) ^ 2 - C (g * h)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Fin.isValue, Matrix.charmatrix_apply_eq, ne_eq, Fin.reduceEq, not_false_eq_true,
    Matrix.charmatrix_apply_ne, nonlinearSWEJacobianX, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_zero, map_one, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  ring

/-- Characteristic polynomial of the nonlinear SWE $y$-flux Jacobian:
$(X - v)\bigl((X - v)^2 - g h\bigr)$. -/
theorem charpoly_nonlinearSWEJacobianY (g h u v : ℝ) :
    (nonlinearSWEJacobianY g h u v).charpoly = (X - C v) * ((X - C v) ^ 2 - C (g * h)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Fin.isValue, Matrix.charmatrix_apply_eq, ne_eq, Fin.reduceEq, not_false_eq_true,
    Matrix.charmatrix_apply_ne, nonlinearSWEJacobianY, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_zero, map_one, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  ring

/-- For $g h \ge 0$, the characteristic roots of `nonlinearSWEJacobianX g h u v` are precisely
$u$, $u - \sqrt{g h}$, and $u + \sqrt{g h}$. -/
theorem isRoot_charpoly_nonlinearSWEJacobianX_iff {g h : ℝ} (hgh : 0 ≤ g * h) (u v μ : ℝ) :
    (nonlinearSWEJacobianX g h u v).charpoly.IsRoot μ ↔
      μ ∈ ({u, u - Real.sqrt (g * h), u + Real.sqrt (g * h)} : Set ℝ) := by
  rw [Polynomial.IsRoot.def, charpoly_nonlinearSWEJacobianX]
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hsq : Real.sqrt (g * h) ^ 2 = g * h := Real.sq_sqrt hgh
  have hfac : (μ - u) ^ 2 - g * h =
      (μ - (u - Real.sqrt (g * h))) * (μ - (u + Real.sqrt (g * h))) := by linear_combination hsq
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

/-- For $g h \ge 0$, the characteristic roots of `nonlinearSWEJacobianY g h u v` are precisely
$v$, $v - \sqrt{g h}$, and $v + \sqrt{g h}$. -/
theorem isRoot_charpoly_nonlinearSWEJacobianY_iff {g h : ℝ} (hgh : 0 ≤ g * h) (u v μ : ℝ) :
    (nonlinearSWEJacobianY g h u v).charpoly.IsRoot μ ↔
      μ ∈ ({v, v - Real.sqrt (g * h), v + Real.sqrt (g * h)} : Set ℝ) := by
  rw [Polynomial.IsRoot.def, charpoly_nonlinearSWEJacobianY]
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hsq : Real.sqrt (g * h) ^ 2 = g * h := Real.sq_sqrt hgh
  have hfac : (μ - v) ^ 2 - g * h =
      (μ - (v - Real.sqrt (g * h))) * (μ - (v + Real.sqrt (g * h))) := by linear_combination hsq
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Directional maximum characteristic wave speed $|w| + \sqrt{g h}$ of the nonlinear SWEs. -/
noncomputable def nonlinearSWEMaxWaveSpeed (g h w : ℝ) : ℝ := |w| + Real.sqrt (g * h)

theorem nonlinearSWEMaxWaveSpeed_def (g h w : ℝ) :
    nonlinearSWEMaxWaveSpeed g h w = |w| + Real.sqrt (g * h) := by rfl

@[simp]
theorem nonlinearSWEMaxWaveSpeed_nonneg (g h w : ℝ) : 0 ≤ nonlinearSWEMaxWaveSpeed g h w :=
  add_nonneg (abs_nonneg w) (Real.sqrt_nonneg _)

private theorem isGreatest_abs_shift_sqrt (c w : ℝ) :
    IsGreatest ({|w|, |w - Real.sqrt c|, |w + Real.sqrt c|} : Set ℝ) (|w| + Real.sqrt c) := by
  have hs : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  constructor
  · by_cases hw : 0 ≤ w
    · right; right
      exact (by rw [abs_of_nonneg (add_nonneg hw hs), abs_of_nonneg hw] :
        |w + Real.sqrt c| = |w| + Real.sqrt c).symm
    · right; left; push Not at hw
      exact (by rw [abs_of_nonpos (by linarith : w - Real.sqrt c ≤ 0), abs_of_neg hw]; ring :
        |w - Real.sqrt c| = |w| + Real.sqrt c).symm
  · rintro r (rfl | rfl | rfl)
    · linarith
    · calc |w - Real.sqrt c| ≤ |w| + |Real.sqrt c| := abs_sub _ _
        _ = |w| + Real.sqrt c := by rw [abs_of_nonneg hs]
    · calc |w + Real.sqrt c| ≤ |w| + |Real.sqrt c| := abs_add_le _ _
        _ = |w| + Real.sqrt c := by rw [abs_of_nonneg hs]

/-- For $g h \ge 0$, `nonlinearSWEMaxWaveSpeed g h u = |u| + √(g h)` is the greatest absolute
eigenvalue of `nonlinearSWEJacobianX g h u v`. -/
theorem isGreatest_abs_eigenvalue_nonlinearSWEJacobianX {g h : ℝ} (hgh : 0 ≤ g * h) (u v : ℝ) :
    IsGreatest {r : ℝ | ∃ μ, (nonlinearSWEJacobianX g h u v).charpoly.IsRoot μ ∧ |μ| = r}
      (nonlinearSWEMaxWaveSpeed g h u) := by
  obtain ⟨hmem, hub⟩ := isGreatest_abs_shift_sqrt (g * h) u
  constructor
  · rcases hmem with h1 | h2 | h3
    · exact ⟨u, (isRoot_charpoly_nonlinearSWEJacobianX_iff hgh u v u).mpr (by simp), h1.symm⟩
    · exact ⟨u - Real.sqrt (g * h),
        (isRoot_charpoly_nonlinearSWEJacobianX_iff hgh u v _).mpr (by simp), h2.symm⟩
    · exact ⟨u + Real.sqrt (g * h),
        (isRoot_charpoly_nonlinearSWEJacobianX_iff hgh u v _).mpr (by simp), h3.symm⟩
  · rintro r ⟨μ, hμ, rfl⟩
    rw [isRoot_charpoly_nonlinearSWEJacobianX_iff hgh] at hμ
    rcases hμ with h0 | hm | hp
    · subst h0; exact hub (by simp)
    · subst hm; exact hub (by simp)
    · subst hp; exact hub (by simp)

/-- For $g h \ge 0$, `nonlinearSWEMaxWaveSpeed g h v = |v| + √(g h)` is the greatest absolute
eigenvalue of `nonlinearSWEJacobianY g h u v`. -/
theorem isGreatest_abs_eigenvalue_nonlinearSWEJacobianY {g h : ℝ} (hgh : 0 ≤ g * h) (u v : ℝ) :
    IsGreatest {r : ℝ | ∃ μ, (nonlinearSWEJacobianY g h u v).charpoly.IsRoot μ ∧ |μ| = r}
      (nonlinearSWEMaxWaveSpeed g h v) := by
  obtain ⟨hmem, hub⟩ := isGreatest_abs_shift_sqrt (g * h) v
  constructor
  · rcases hmem with h1 | h2 | h3
    · exact ⟨v, (isRoot_charpoly_nonlinearSWEJacobianY_iff hgh u v v).mpr (by simp), h1.symm⟩
    · exact ⟨v - Real.sqrt (g * h),
        (isRoot_charpoly_nonlinearSWEJacobianY_iff hgh u v _).mpr (by simp), h2.symm⟩
    · exact ⟨v + Real.sqrt (g * h),
        (isRoot_charpoly_nonlinearSWEJacobianY_iff hgh u v _).mpr (by simp), h3.symm⟩
  · rintro r ⟨μ, hμ, rfl⟩
    rw [isRoot_charpoly_nonlinearSWEJacobianY_iff hgh] at hμ
    rcases hμ with h0 | hm | hp
    · subst h0; exact hub (by simp)
    · subst hm; exact hub (by simp)
    · subst hp; exact hub (by simp)

/-- Explicit scalar partial-derivative criterion for a nonvanishing-depth primitive field
$(h, u, v)$ to form a classical solution of the conserved-variable nonlinear SWEs. -/
theorem isClassicalNonlinearSWESolution_iff {g f : ℝ} {h u v : ℝ → ℝ → ℝ → ℝ}
    (hh : ∀ t x y, h t x y ≠ 0)
    (hdt : ∀ t x y, DifferentiableAt ℝ (fun τ ↦ h τ x y) t ∧
      DifferentiableAt ℝ (fun τ ↦ u τ x y) t ∧ DifferentiableAt ℝ (fun τ ↦ v τ x y) t)
    (hdx : ∀ t x y, DifferentiableAt ℝ (fun ξ ↦ h t ξ y) x ∧
      DifferentiableAt ℝ (fun ξ ↦ u t ξ y) x ∧ DifferentiableAt ℝ (fun ξ ↦ v t ξ y) x)
    (hdy : ∀ t x y, DifferentiableAt ℝ (fun ζ ↦ h t x ζ) y ∧
      DifferentiableAt ℝ (fun ζ ↦ u t x ζ) y ∧ DifferentiableAt ℝ (fun ζ ↦ v t x ζ) y) :
    IsClassicalBalanceSolution (nonlinearSWEFluxX g) (nonlinearSWEFluxY g) (nonlinearSWESource f)
      (fun t x y ↦ nonlinearSWEState (h t x y) (u t x y) (v t x y)) ↔
      ∀ t x y,
        deriv (fun τ ↦ h τ x y) t + deriv (fun ξ ↦ h t ξ y * u t ξ y) x +
          deriv (fun ζ ↦ h t x ζ * v t x ζ) y = 0 ∧
        deriv (fun τ ↦ h τ x y * u τ x y) t +
          deriv (fun ξ ↦ h t ξ y * u t ξ y ^ 2 + (1 / 2) * g * h t ξ y ^ 2) x +
          deriv (fun ζ ↦ h t x ζ * u t x ζ * v t x ζ) y - f * h t x y * v t x y = 0 ∧
        deriv (fun τ ↦ h τ x y * v τ x y) t +
          deriv (fun ξ ↦ h t ξ y * u t ξ y * v t ξ y) x +
          deriv (fun ζ ↦ h t x ζ * v t x ζ ^ 2 + (1 / 2) * g * h t x ζ ^ 2) y +
          f * h t x y * u t x y = 0 := by
  have hFx_eq : ∀ t y i,
      (fun ξ ↦ nonlinearSWEFluxX g (nonlinearSWEState (h t ξ y) (u t ξ y) (v t ξ y)) i) =
      (fun ξ ↦ nonlinearSWEPrimFluxX g (h t ξ y) (u t ξ y) (v t ξ y) i) := fun t y i ↦
    funext fun ξ ↦ congr_fun (nonlinearSWEFluxX_state (hh t ξ y)) i
  have hGy_eq : ∀ t x i,
      (fun ζ ↦ nonlinearSWEFluxY g (nonlinearSWEState (h t x ζ) (u t x ζ) (v t x ζ)) i) =
      (fun ζ ↦ nonlinearSWEPrimFluxY g (h t x ζ) (u t x ζ) (v t x ζ) i) := fun t x i ↦
    funext fun ζ ↦ congr_fun (nonlinearSWEFluxY_state (hh t x ζ)) i
  constructor
  · rintro ⟨_, _, _, _, _, hres⟩ t x y
    have h0 := congr_fun (hres t x y) 0
    have h1 := congr_fun (hres t x y) 1
    have h2 := congr_fun (hres t x y) 2
    simp only [balanceLawResidual_apply, Pi.zero_apply, hFx_eq, hGy_eq,
      nonlinearSWEState_zero_idx, nonlinearSWEState_one_idx, nonlinearSWEState_two_idx,
      nonlinearSWEPrimFluxX, nonlinearSWEPrimFluxY, nonlinearSWESource_state,
      nonlinearSWEPrimSource, sweVec_zero, sweVec_one, sweVec_two] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro hpde
    refine ⟨fun t x y i ↦ by
        obtain ⟨dh, du, dv⟩ := hdt t x y
        fin_cases i; exacts [dh, dh.mul du, dh.mul dv],
      fun t x y i ↦ by
        obtain ⟨dh, du, dv⟩ := hdx t x y
        fin_cases i; exacts [dh, dh.mul du, dh.mul dv],
      fun t x y i ↦ by
        obtain ⟨dh, du, dv⟩ := hdy t x y
        fin_cases i; exacts [dh, dh.mul du, dh.mul dv],
      fun t x y i ↦ by
        rw [hFx_eq]; obtain ⟨dh, du, dv⟩ := hdx t x y
        fin_cases i
        · exact dh.mul du
        · exact (dh.mul (du.pow 2)).add ((dh.pow 2).const_mul ((1 / 2) * g))
        · exact (dh.mul du).mul dv,
      fun t x y i ↦ by
        rw [hGy_eq]; obtain ⟨dh, du, dv⟩ := hdy t x y
        fin_cases i
        · exact dh.mul dv
        · exact (dh.mul du).mul dv
        · exact (dh.mul (dv.pow 2)).add ((dh.pow 2).const_mul ((1 / 2) * g)),
      fun t x y ↦ ?_⟩
    obtain ⟨e0, e1, e2⟩ := hpde t x y
    rw [← sweVec_eta (balanceLawResidual _ _ _ _ t x y), sweVec_eq_zero_iff]
    simp only [balanceLawResidual_apply, hFx_eq, hGy_eq, nonlinearSWEState_zero_idx,
      nonlinearSWEState_one_idx, nonlinearSWEState_two_idx, nonlinearSWEPrimFluxX,
      nonlinearSWEPrimFluxY, nonlinearSWESource_state, nonlinearSWEPrimSource,
      sweVec_zero, sweVec_one, sweVec_two]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Lake-at-rest equilibrium: constant state $(h, u, v) = (H, 0, 0)$ over a flat bottom is an
exact classical solution of the nonlinear Shallow Water Equations. -/
theorem isClassicalNonlinearSWESolution_lakeAtRest (g f H : ℝ) :
    IsClassicalBalanceSolution (nonlinearSWEFluxX g) (nonlinearSWEFluxY g) (nonlinearSWESource f)
      (fun _ _ _ ↦ nonlinearSWEState H 0 0) := by
  apply isClassicalBalanceSolution_const
  ext i; fin_cases i <;> simp [nonlinearSWESource, nonlinearSWEState]

end Papers.arxiv_2408_03483
