module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Igor Kliakhandler, Alexander
   Kurganov, "On the Gelfand Problem and Viscosity Matrices for Two-Dimensional Hyperbolic
   Systems of Conservation Laws", arXiv:2405.04214 (v1), https://arxiv.org/abs/2405.04214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Convection-Diffusion PDEs, Modal Dispersion, and Spectral Stability

This module formalizes under standard Lean axioms the 1-D and 2-D constant-coefficient
convection-diffusion PDEs, spectral hyperbolicity and positive-spectrum predicates, Fourier
linear stability matrices, plane-wave dispersion equivalences, and modal instability blow-up for
Chu, Kliakhandler, and Kurganov (`arXiv:2405.04214v1`).

## Main declarations

* `Papers.«arxiv-2405.04214».partialT1D`, `Papers.«arxiv-2405.04214».partialX1D`,
  `Papers.«arxiv-2405.04214».partialXX1D`, `Papers.«arxiv-2405.04214».partialT2D`,
  `Papers.«arxiv-2405.04214».partialX2D`, `Papers.«arxiv-2405.04214».partialY2D`,
  `Papers.«arxiv-2405.04214».partialXX2D`, `Papers.«arxiv-2405.04214».partialYY2D`:
  first- and second-order partial derivatives on vector-valued space-time fields.
* `Papers.«arxiv-2405.04214».IsSolutionConvectionDiffusion1D`,
  `Papers.«arxiv-2405.04214».IsComplexSolutionConvectionDiffusion1D`,
  `Papers.«arxiv-2405.04214».IsSolutionConvectionDiffusion2D`,
  `Papers.«arxiv-2405.04214».IsComplexSolutionConvectionDiffusion2D`:
  classical differentiable solution predicates for 1-D and 2-D convection-diffusion systems.
* `Papers.«arxiv-2405.04214».HasDistinctRealEigenvalues`,
  `Papers.«arxiv-2405.04214».HasPositiveRealEigenvalues`:
  strict hyperbolicity and positive-spectrum predicates on real $N \times N$ matrices.
* `Papers.«arxiv-2405.04214».stabilityOp1D`, `Papers.«arxiv-2405.04214».stabilityOp2D`,
  `Papers.«arxiv-2405.04214».stabilityOp2DDir`, `Papers.«arxiv-2405.04214».IsModallyStable1D`,
  `Papers.«arxiv-2405.04214».IsStrictlyModallyStable1D`,
  `Papers.«arxiv-2405.04214».IsModallyStable2D`,
  `Papers.«arxiv-2405.04214».IsStrictlyModallyStable2D`:
  Fourier linear stability operators and modal stability criteria.
* `Papers.«arxiv-2405.04214».planeWave1D`, `Papers.«arxiv-2405.04214».planeWave2D`,
  `Papers.«arxiv-2405.04214».planeWave2DDir`,
  `Papers.«arxiv-2405.04214».isComplexSolutionConvectionDiffusion1D_planeWave1D_iff`,
  `Papers.«arxiv-2405.04214».isComplexSolutionConvectionDiffusion2D_planeWave2D_iff`,
  `Papers.«arxiv-2405.04214».exists_realSolution_exp_growth_of_mem_spectrum`,
  `Papers.«arxiv-2405.04214».exists_realSolution_sup_exp_growth_of_mem_spectrum`:
  exact plane-wave dispersion relations and smooth real exponentially growing solutions.

## Source correspondence

* Equation `(1.1)` and 1-D operator $\Omega(k) = -ikA - k^2 C$:
  `IsSolutionConvectionDiffusion1D`, `stabilityOp1D`,
  `isComplexSolutionConvectionDiffusion1D_planeWave1D_iff`, `isStrictlyModallyStable1D_diagonal`.
* Equation `(1.2)` and 2-D modal stability / Equation `(3.2)` directional ansatz:
  `IsSolutionConvectionDiffusion2D`, `stabilityOp2D`, `stabilityOp2DDir`,
  `isComplexSolutionConvectionDiffusion2D_planeWave2D_iff`,
  `exists_realSolution_exp_growth_of_mem_spectrum`,
  `exists_realSolution_sup_exp_growth_of_mem_spectrum`.
-/

@[expose] public section

namespace Papers.arxiv_2405_04214

open Matrix Polynomial

/-! ### Partial differential operators in 1-D and 2-D -/

section PartialDerivatives

variable {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Temporal partial derivative $\bm u_t(x, t)$ for a 1-D space-time vector field. -/
noncomputable def partialT1D (u : ℝ → ℝ → (Fin N → 𝕜)) (x t : ℝ) : Fin N → 𝕜 :=
  deriv (fun τ ↦ u x τ) t

lemma partialT1D_def (u : ℝ → ℝ → (Fin N → 𝕜)) (x t : ℝ) :
    partialT1D u x t = deriv (fun τ ↦ u x τ) t := rfl

@[simp]
lemma partialT1D_apply {u : ℝ → ℝ → (Fin N → 𝕜)} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun τ ↦ u x τ) t) (i : Fin N) :
    partialT1D u x t i = deriv (fun τ ↦ u x τ i) t := by
  rw [partialT1D_def, deriv_pi (fun j ↦ (differentiableAt_pi.mp hu) j)]

/-- First-order spatial partial derivative $\bm u_x(x, t)$ for a 1-D space-time vector field. -/
noncomputable def partialX1D (u : ℝ → ℝ → (Fin N → 𝕜)) (x t : ℝ) : Fin N → 𝕜 :=
  deriv (fun ξ ↦ u ξ t) x

lemma partialX1D_def (u : ℝ → ℝ → (Fin N → 𝕜)) (x t : ℝ) :
    partialX1D u x t = deriv (fun ξ ↦ u ξ t) x := rfl

@[simp]
lemma partialX1D_apply {u : ℝ → ℝ → (Fin N → 𝕜)} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun ξ ↦ u ξ t) x) (i : Fin N) :
    partialX1D u x t i = deriv (fun ξ ↦ u ξ t i) x := by
  rw [partialX1D_def, deriv_pi (fun j ↦ (differentiableAt_pi.mp hu) j)]

/-- Second-order spatial partial derivative $\bm u_{xx}(x, t)$ for a 1-D space-time vector field. -/
noncomputable def partialXX1D (u : ℝ → ℝ → (Fin N → 𝕜)) (x t : ℝ) : Fin N → 𝕜 :=
  deriv (fun ξ ↦ partialX1D u ξ t) x

lemma partialXX1D_def (u : ℝ → ℝ → (Fin N → 𝕜)) (x t : ℝ) :
    partialXX1D u x t = deriv (fun ξ ↦ partialX1D u ξ t) x := rfl

@[simp]
lemma partialXX1D_apply {u : ℝ → ℝ → (Fin N → 𝕜)} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun ξ ↦ partialX1D u ξ t) x) (i : Fin N) :
    partialXX1D u x t i = deriv (fun ξ ↦ partialX1D u ξ t i) x := by
  rw [partialXX1D_def, deriv_pi (fun j ↦ (differentiableAt_pi.mp hu) j)]

/-- Temporal partial derivative $\bm u_t(x, y, t)$ for a 2-D space-time vector field. -/
noncomputable def partialT2D (u : ℝ → ℝ → ℝ → (Fin N → 𝕜)) (x y t : ℝ) : Fin N → 𝕜 :=
  deriv (fun τ ↦ u x y τ) t

lemma partialT2D_def (u : ℝ → ℝ → ℝ → (Fin N → 𝕜)) (x y t : ℝ) :
    partialT2D u x y t = deriv (fun τ ↦ u x y τ) t := rfl

@[simp]
lemma partialT2D_apply {u : ℝ → ℝ → ℝ → (Fin N → 𝕜)} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (fun τ ↦ u x y τ) t) (i : Fin N) :
    partialT2D u x y t i = deriv (fun τ ↦ u x y τ i) t := by
  rw [partialT2D_def, deriv_pi (fun j ↦ (differentiableAt_pi.mp hu) j)]

/-- Spatial partial derivative $\bm u_x(x, y, t)$ for a 2-D space-time vector field. -/
noncomputable def partialX2D (u : ℝ → ℝ → ℝ → (Fin N → 𝕜)) (x y t : ℝ) : Fin N → 𝕜 :=
  deriv (fun ξ ↦ u ξ y t) x

lemma partialX2D_def (u : ℝ → ℝ → ℝ → (Fin N → 𝕜)) (x y t : ℝ) :
    partialX2D u x y t = deriv (fun ξ ↦ u ξ y t) x := rfl

@[simp]
lemma partialX2D_apply {u : ℝ → ℝ → ℝ → (Fin N → 𝕜)} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (fun ξ ↦ u ξ y t) x) (i : Fin N) :
    partialX2D u x y t i = deriv (fun ξ ↦ u ξ y t i) x := by
  rw [partialX2D_def, deriv_pi (fun j ↦ (differentiableAt_pi.mp hu) j)]

/-- Spatial partial derivative $\bm u_y(x, y, t)$ for a 2-D space-time vector field. -/
noncomputable def partialY2D (u : ℝ → ℝ → ℝ → (Fin N → 𝕜)) (x y t : ℝ) : Fin N → 𝕜 :=
  deriv (fun η ↦ u x η t) y

lemma partialY2D_def (u : ℝ → ℝ → ℝ → (Fin N → 𝕜)) (x y t : ℝ) :
    partialY2D u x y t = deriv (fun η ↦ u x η t) y := rfl

@[simp]
lemma partialY2D_apply {u : ℝ → ℝ → ℝ → (Fin N → 𝕜)} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (fun η ↦ u x η t) y) (i : Fin N) :
    partialY2D u x y t i = deriv (fun η ↦ u x η t i) y := by
  rw [partialY2D_def, deriv_pi (fun j ↦ (differentiableAt_pi.mp hu) j)]

/-- Second-order spatial partial derivative $\bm u_{xx}(x, y, t)$ in 2-D. -/
noncomputable def partialXX2D (u : ℝ → ℝ → ℝ → (Fin N → 𝕜)) (x y t : ℝ) : Fin N → 𝕜 :=
  deriv (fun ξ ↦ partialX2D u ξ y t) x

lemma partialXX2D_def (u : ℝ → ℝ → ℝ → (Fin N → 𝕜)) (x y t : ℝ) :
    partialXX2D u x y t = deriv (fun ξ ↦ partialX2D u ξ y t) x := rfl

@[simp]
lemma partialXX2D_apply {u : ℝ → ℝ → ℝ → (Fin N → 𝕜)} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (fun ξ ↦ partialX2D u ξ y t) x) (i : Fin N) :
    partialXX2D u x y t i = deriv (fun ξ ↦ partialX2D u ξ y t i) x := by
  rw [partialXX2D_def, deriv_pi (fun j ↦ (differentiableAt_pi.mp hu) j)]

/-- Second-order spatial partial derivative $\bm u_{yy}(x, y, t)$ in 2-D. -/
noncomputable def partialYY2D (u : ℝ → ℝ → ℝ → (Fin N → 𝕜)) (x y t : ℝ) : Fin N → 𝕜 :=
  deriv (fun η ↦ partialY2D u x η t) y

lemma partialYY2D_def (u : ℝ → ℝ → ℝ → (Fin N → 𝕜)) (x y t : ℝ) :
    partialYY2D u x y t = deriv (fun η ↦ partialY2D u x η t) y := rfl

@[simp]
lemma partialYY2D_apply {u : ℝ → ℝ → ℝ → (Fin N → 𝕜)} {x y t : ℝ}
    (hu : DifferentiableAt ℝ (fun η ↦ partialY2D u x η t) y) (i : Fin N) :
    partialYY2D u x y t i = deriv (fun η ↦ partialY2D u x η t i) y := by
  rw [partialYY2D_def, deriv_pi (fun j ↦ (differentiableAt_pi.mp hu) j)]

end PartialDerivatives

/-! ### 1-D and 2-D linear convection-diffusion PDEs -/

section ConvectionDiffusionPDE

variable {N : ℕ}

/-- Classical real-valued solution predicate for the 1-D constant-coefficient convection-diffusion
system $\bm u_t + A\bm u_x = C\bm u_{xx}$, guarding all partial derivatives with differentiability.
-/
def IsSolutionConvectionDiffusion1D (A C : Matrix (Fin N) (Fin N) ℝ)
    (u : ℝ → ℝ → (Fin N → ℝ)) : Prop :=
  (∀ x, Differentiable ℝ (fun τ ↦ u x τ)) ∧
  (∀ t, Differentiable ℝ (fun ξ ↦ u ξ t)) ∧
  (∀ t, Differentiable ℝ (fun ξ ↦ partialX1D u ξ t)) ∧
  ∀ x t, partialT1D u x t + A *ᵥ partialX1D u x t = C *ᵥ partialXX1D u x t

@[simp, grind =]
lemma isSolutionConvectionDiffusion1D_iff (A C : Matrix (Fin N) (Fin N) ℝ)
    (u : ℝ → ℝ → (Fin N → ℝ)) :
    IsSolutionConvectionDiffusion1D A C u ↔
      (∀ x, Differentiable ℝ (fun τ ↦ u x τ)) ∧
      (∀ t, Differentiable ℝ (fun ξ ↦ u ξ t)) ∧
      (∀ t, Differentiable ℝ (fun ξ ↦ partialX1D u ξ t)) ∧
      ∀ x t, partialT1D u x t + A *ᵥ partialX1D u x t = C *ᵥ partialXX1D u x t := Iff.rfl

/-- Classical complex-valued solution predicate for the 1-D constant-coefficient
convection-diffusion system $\bm u_t + A\bm u_x = C\bm u_{xx}$ with real matrices $A, C$. -/
def IsComplexSolutionConvectionDiffusion1D (A C : Matrix (Fin N) (Fin N) ℝ)
    (u : ℝ → ℝ → (Fin N → ℂ)) : Prop :=
  (∀ x, Differentiable ℝ (fun τ ↦ u x τ)) ∧
  (∀ t, Differentiable ℝ (fun ξ ↦ u ξ t)) ∧
  (∀ t, Differentiable ℝ (fun ξ ↦ partialX1D u ξ t)) ∧
  ∀ x t, partialT1D u x t + (A.map Complex.ofReal) *ᵥ partialX1D u x t =
    (C.map Complex.ofReal) *ᵥ partialXX1D u x t

@[simp, grind =]
lemma isComplexSolutionConvectionDiffusion1D_iff (A C : Matrix (Fin N) (Fin N) ℝ)
    (u : ℝ → ℝ → (Fin N → ℂ)) :
    IsComplexSolutionConvectionDiffusion1D A C u ↔
      (∀ x, Differentiable ℝ (fun τ ↦ u x τ)) ∧
      (∀ t, Differentiable ℝ (fun ξ ↦ u ξ t)) ∧
      (∀ t, Differentiable ℝ (fun ξ ↦ partialX1D u ξ t)) ∧
      ∀ x t, partialT1D u x t + (A.map Complex.ofReal) *ᵥ partialX1D u x t =
        (C.map Complex.ofReal) *ᵥ partialXX1D u x t := Iff.rfl

/-- Classical real-valued solution predicate for the 2-D constant-coefficient convection-diffusion
system $\bm u_t + A\bm u_x + B\bm u_y = C\bm u_{xx} + D\bm u_{yy}$, guarding all partial derivatives
with differentiability. -/
def IsSolutionConvectionDiffusion2D (A B C D : Matrix (Fin N) (Fin N) ℝ)
    (u : ℝ → ℝ → ℝ → (Fin N → ℝ)) : Prop :=
  (∀ x y, Differentiable ℝ (fun τ ↦ u x y τ)) ∧
  (∀ y t, Differentiable ℝ (fun ξ ↦ u ξ y t)) ∧
  (∀ x t, Differentiable ℝ (fun η ↦ u x η t)) ∧
  (∀ y t, Differentiable ℝ (fun ξ ↦ partialX2D u ξ y t)) ∧
  (∀ x t, Differentiable ℝ (fun η ↦ partialY2D u x η t)) ∧
  ∀ x y t, partialT2D u x y t + A *ᵥ partialX2D u x y t + B *ᵥ partialY2D u x y t =
    C *ᵥ partialXX2D u x y t + D *ᵥ partialYY2D u x y t

@[simp, grind =]
lemma isSolutionConvectionDiffusion2D_iff (A B C D : Matrix (Fin N) (Fin N) ℝ)
    (u : ℝ → ℝ → ℝ → (Fin N → ℝ)) :
    IsSolutionConvectionDiffusion2D A B C D u ↔
      (∀ x y, Differentiable ℝ (fun τ ↦ u x y τ)) ∧
      (∀ y t, Differentiable ℝ (fun ξ ↦ u ξ y t)) ∧
      (∀ x t, Differentiable ℝ (fun η ↦ u x η t)) ∧
      (∀ y t, Differentiable ℝ (fun ξ ↦ partialX2D u ξ y t)) ∧
      (∀ x t, Differentiable ℝ (fun η ↦ partialY2D u x η t)) ∧
      ∀ x y t, partialT2D u x y t + A *ᵥ partialX2D u x y t + B *ᵥ partialY2D u x y t =
        C *ᵥ partialXX2D u x y t + D *ᵥ partialYY2D u x y t := Iff.rfl

/-- Classical complex-valued solution predicate for the 2-D constant-coefficient
convection-diffusion system $\bm u_t + A\bm u_x + B\bm u_y = C\bm u_{xx} + D\bm u_{yy}$ with real
matrices $A, B, C, D$. -/
def IsComplexSolutionConvectionDiffusion2D (A B C D : Matrix (Fin N) (Fin N) ℝ)
    (u : ℝ → ℝ → ℝ → (Fin N → ℂ)) : Prop :=
  (∀ x y, Differentiable ℝ (fun τ ↦ u x y τ)) ∧
  (∀ y t, Differentiable ℝ (fun ξ ↦ u ξ y t)) ∧
  (∀ x t, Differentiable ℝ (fun η ↦ u x η t)) ∧
  (∀ y t, Differentiable ℝ (fun ξ ↦ partialX2D u ξ y t)) ∧
  (∀ x t, Differentiable ℝ (fun η ↦ partialY2D u x η t)) ∧
  ∀ x y t, partialT2D u x y t +
      (A.map Complex.ofReal) *ᵥ partialX2D u x y t +
      (B.map Complex.ofReal) *ᵥ partialY2D u x y t =
    (C.map Complex.ofReal) *ᵥ partialXX2D u x y t +
      (D.map Complex.ofReal) *ᵥ partialYY2D u x y t

@[simp, grind =]
lemma isComplexSolutionConvectionDiffusion2D_iff (A B C D : Matrix (Fin N) (Fin N) ℝ)
    (u : ℝ → ℝ → ℝ → (Fin N → ℂ)) :
    IsComplexSolutionConvectionDiffusion2D A B C D u ↔
      (∀ x y, Differentiable ℝ (fun τ ↦ u x y τ)) ∧
      (∀ y t, Differentiable ℝ (fun ξ ↦ u ξ y t)) ∧
      (∀ x t, Differentiable ℝ (fun η ↦ u x η t)) ∧
      (∀ y t, Differentiable ℝ (fun ξ ↦ partialX2D u ξ y t)) ∧
      (∀ x t, Differentiable ℝ (fun η ↦ partialY2D u x η t)) ∧
      ∀ x y t, partialT2D u x y t +
          (A.map Complex.ofReal) *ᵥ partialX2D u x y t +
          (B.map Complex.ofReal) *ᵥ partialY2D u x y t =
        (C.map Complex.ofReal) *ᵥ partialXX2D u x y t +
          (D.map Complex.ofReal) *ᵥ partialYY2D u x y t := Iff.rfl

/-- Every constant vector is a stationary solution of the 1-D convection-diffusion PDE. -/
theorem isSolutionConvectionDiffusion1D_const (A C : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    IsSolutionConvectionDiffusion1D A C (fun _ _ ↦ v) := by
  refine ⟨fun _ ↦ differentiable_const v, fun _ ↦ differentiable_const v, fun _ ↦ ?_,
    fun _ _ ↦ ?_⟩
  · simp [partialX1D_def]
  · simp [partialT1D_def, partialX1D_def, partialXX1D_def]

/-- Every constant vector is a stationary solution of the 2-D convection-diffusion PDE. -/
theorem isSolutionConvectionDiffusion2D_const (A B C D : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N → ℝ) :
    IsSolutionConvectionDiffusion2D A B C D (fun _ _ _ ↦ v) := by
  refine ⟨fun _ _ ↦ differentiable_const v, fun _ _ ↦ differentiable_const v,
    fun _ _ ↦ differentiable_const v, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩
  · simp [partialX2D_def]
  · simp [partialY2D_def]
  · simp [partialT2D_def, partialX2D_def, partialY2D_def, partialXX2D_def, partialYY2D_def]

private noncomputable def piScalarCLM (L : ℂ →L[ℝ] ℝ) : (Fin N → ℂ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ L.comp (ContinuousLinearMap.proj i)

private lemma deriv_comp_piScalarCLM (L : ℂ →L[ℝ] ℝ) {f : ℝ → (Fin N → ℂ)} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) :
    deriv (fun τ ↦ piScalarCLM L (f τ)) s = piScalarCLM L (deriv f s) :=
  ((piScalarCLM L).hasFDerivAt.comp_hasDerivAt s hf.hasDerivAt).deriv

private lemma piScalarCLM_mulVec_ofReal (L : ℂ →L[ℝ] ℝ)
    (hL : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z)
    (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℂ) :
    piScalarCLM L ((M.map Complex.ofReal) *ᵥ v) = M *ᵥ piScalarCLM L v := by
  ext i
  change L (∑ j, (M i j : ℂ) * v j) = ∑ j, M i j * L (v j)
  simp only [map_sum, hL]

private lemma isSolution1D_of_complex_clm (L : ℂ →L[ℝ] ℝ)
    (hL : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z)
    {A C : Matrix (Fin N) (Fin N) ℝ} {u : ℝ → ℝ → (Fin N → ℂ)}
    (hu : IsComplexSolutionConvectionDiffusion1D A C u) :
    IsSolutionConvectionDiffusion1D A C (fun x t ↦ piScalarCLM L (u x t)) := by
  rcases hu with ⟨ht, hx, hxx, hpde⟩
  have hX_eq : ∀ ξ t, partialX1D (fun x t ↦ piScalarCLM L (u x t)) ξ t =
      piScalarCLM L (partialX1D u ξ t) := fun ξ t ↦ deriv_comp_piScalarCLM L (hx t ξ)
  refine ⟨fun x ↦ (piScalarCLM L).differentiable.comp (ht x),
    fun t ↦ (piScalarCLM L).differentiable.comp (hx t), fun t ↦ ?_, fun x t ↦ ?_⟩
  · simp_rw [show (fun ξ ↦ partialX1D (fun x t ↦ piScalarCLM L (u x t)) ξ t) =
        fun ξ ↦ piScalarCLM L (partialX1D u ξ t) from funext fun ξ ↦ hX_eq ξ t]
    exact (piScalarCLM L).differentiable.comp (hxx t)
  · have hT : partialT1D (fun x t ↦ piScalarCLM L (u x t)) x t =
        piScalarCLM L (partialT1D u x t) := deriv_comp_piScalarCLM L (ht x t)
    have hXX : partialXX1D (fun x t ↦ piScalarCLM L (u x t)) x t =
        piScalarCLM L (partialXX1D u x t) := by
      rw [partialXX1D_def]
      simp_rw [show (fun ξ ↦ partialX1D (fun x t ↦ piScalarCLM L (u x t)) ξ t) =
          fun ξ ↦ piScalarCLM L (partialX1D u ξ t) from funext fun ξ ↦ hX_eq ξ t]
      exact deriv_comp_piScalarCLM L (hxx t x)
    rw [hT, hX_eq x t, hXX, ← piScalarCLM_mulVec_ofReal L hL A,
      ← piScalarCLM_mulVec_ofReal L hL C, ← map_add, hpde x t]

private lemma isSolution2D_of_complex_clm (L : ℂ →L[ℝ] ℝ)
    (hL : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z)
    {A B C D : Matrix (Fin N) (Fin N) ℝ} {u : ℝ → ℝ → ℝ → (Fin N → ℂ)}
    (hu : IsComplexSolutionConvectionDiffusion2D A B C D u) :
    IsSolutionConvectionDiffusion2D A B C D (fun x y t ↦ piScalarCLM L (u x y t)) := by
  rcases hu with ⟨ht, hx, hy, hxx, hyy, hpde⟩
  have hX_eq : ∀ ξ y t, partialX2D (fun x y t ↦ piScalarCLM L (u x y t)) ξ y t =
      piScalarCLM L (partialX2D u ξ y t) := fun ξ y t ↦ deriv_comp_piScalarCLM L (hx y t ξ)
  have hY_eq : ∀ x η t, partialY2D (fun x y t ↦ piScalarCLM L (u x y t)) x η t =
      piScalarCLM L (partialY2D u x η t) := fun x η t ↦ deriv_comp_piScalarCLM L (hy x t η)
  refine ⟨fun x y ↦ (piScalarCLM L).differentiable.comp (ht x y),
    fun y t ↦ (piScalarCLM L).differentiable.comp (hx y t),
    fun x t ↦ (piScalarCLM L).differentiable.comp (hy x t),
    fun y t ↦ ?_, fun x t ↦ ?_, fun x y t ↦ ?_⟩
  · simp_rw [show (fun ξ ↦ partialX2D (fun x y t ↦ piScalarCLM L (u x y t)) ξ y t) =
        fun ξ ↦ piScalarCLM L (partialX2D u ξ y t) from funext fun ξ ↦ hX_eq ξ y t]
    exact (piScalarCLM L).differentiable.comp (hxx y t)
  · simp_rw [show (fun η ↦ partialY2D (fun x y t ↦ piScalarCLM L (u x y t)) x η t) =
        fun η ↦ piScalarCLM L (partialY2D u x η t) from funext fun η ↦ hY_eq x η t]
    exact (piScalarCLM L).differentiable.comp (hyy x t)
  · have hT : partialT2D (fun x y t ↦ piScalarCLM L (u x y t)) x y t =
        piScalarCLM L (partialT2D u x y t) := deriv_comp_piScalarCLM L (ht x y t)
    have hXX : partialXX2D (fun x y t ↦ piScalarCLM L (u x y t)) x y t =
        piScalarCLM L (partialXX2D u x y t) := by
      rw [partialXX2D_def]
      simp_rw [show (fun ξ ↦ partialX2D (fun x y t ↦ piScalarCLM L (u x y t)) ξ y t) =
          fun ξ ↦ piScalarCLM L (partialX2D u ξ y t) from funext fun ξ ↦ hX_eq ξ y t]
      exact deriv_comp_piScalarCLM L (hxx y t x)
    have hYY : partialYY2D (fun x y t ↦ piScalarCLM L (u x y t)) x y t =
        piScalarCLM L (partialYY2D u x y t) := by
      rw [partialYY2D_def]
      simp_rw [show (fun η ↦ partialY2D (fun x y t ↦ piScalarCLM L (u x y t)) x η t) =
          fun η ↦ piScalarCLM L (partialY2D u x η t) from funext fun η ↦ hY_eq x η t]
      exact deriv_comp_piScalarCLM L (hyy x t y)
    rw [hT, hX_eq x y t, hY_eq x y t, hXX, hYY,
      ← piScalarCLM_mulVec_ofReal L hL A, ← piScalarCLM_mulVec_ofReal L hL B,
      ← piScalarCLM_mulVec_ofReal L hL C, ← piScalarCLM_mulVec_ofReal L hL D,
      ← map_add, ← map_add, ← map_add, hpde x y t]

/-- Taking the coordinatewise real part of a complex solution to the 1-D convection-diffusion
equation yields a genuine real solution. -/
theorem IsComplexSolutionConvectionDiffusion1D.re {A C : Matrix (Fin N) (Fin N) ℝ}
    {u : ℝ → ℝ → (Fin N → ℂ)} (hu : IsComplexSolutionConvectionDiffusion1D A C u) :
    IsSolutionConvectionDiffusion1D A C (fun x t i ↦ (u x t i).re) :=
  isSolution1D_of_complex_clm Complex.reCLM (fun _ _ ↦ by simp) hu

/-- Taking the coordinatewise imaginary part of a complex solution to the 1-D convection-diffusion
equation yields a genuine real solution. -/
theorem IsComplexSolutionConvectionDiffusion1D.im {A C : Matrix (Fin N) (Fin N) ℝ}
    {u : ℝ → ℝ → (Fin N → ℂ)} (hu : IsComplexSolutionConvectionDiffusion1D A C u) :
    IsSolutionConvectionDiffusion1D A C (fun x t i ↦ (u x t i).im) :=
  isSolution1D_of_complex_clm Complex.imCLM (fun _ _ ↦ by simp) hu

/-- Taking the coordinatewise real part of a complex solution to the 2-D convection-diffusion
equation yields a genuine real solution. -/
theorem IsComplexSolutionConvectionDiffusion2D.re {A B C D : Matrix (Fin N) (Fin N) ℝ}
    {u : ℝ → ℝ → ℝ → (Fin N → ℂ)} (hu : IsComplexSolutionConvectionDiffusion2D A B C D u) :
    IsSolutionConvectionDiffusion2D A B C D (fun x y t i ↦ (u x y t i).re) :=
  isSolution2D_of_complex_clm Complex.reCLM (fun _ _ ↦ by simp) hu

/-- Taking the coordinatewise imaginary part of a complex solution to the 2-D convection-diffusion
equation yields a genuine real solution. -/
theorem IsComplexSolutionConvectionDiffusion2D.im {A B C D : Matrix (Fin N) (Fin N) ℝ}
    {u : ℝ → ℝ → ℝ → (Fin N → ℂ)} (hu : IsComplexSolutionConvectionDiffusion2D A B C D u) :
    IsSolutionConvectionDiffusion2D A B C D (fun x y t i ↦ (u x y t i).im) :=
  isSolution2D_of_complex_clm Complex.imCLM (fun _ _ ↦ by simp) hu

end ConvectionDiffusionPDE

/-! ### Spectral predicates, linear stability operators, and plane-wave dispersion -/

section SpectralAndModalStability

variable {N : ℕ}

/-- A real $N \times N$ matrix has $N$ distinct real eigenvalues when its characteristic polynomial
splits completely over $\mathbb R$ and is separable. -/
def HasDistinctRealEigenvalues (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  A.charpoly.Splits ∧ A.charpoly.Separable

@[grind =]
lemma hasDistinctRealEigenvalues_iff (A : Matrix (Fin N) (Fin N) ℝ) :
    HasDistinctRealEigenvalues A ↔ A.charpoly.Splits ∧ A.charpoly.Separable := Iff.rfl

/-- A real $N \times N$ matrix has distinct real eigenvalues if and only if its characteristic
polynomial factors as $\prod_{i=1}^N (X - r_i)$ for an injective family $r : \mathrm{Fin}\,N \to
\mathbb R$. -/
theorem hasDistinctRealEigenvalues_iff_charpoly_eq_prod (A : Matrix (Fin N) (Fin N) ℝ) :
    HasDistinctRealEigenvalues A ↔
      ∃ r : Fin N → ℝ, Function.Injective r ∧ A.charpoly = ∏ i, (X - C (r i)) := by
  classical
  constructor
  · rintro ⟨hsplit, hsep⟩
    have hnodup : A.charpoly.roots.Nodup := Polynomial.nodup_roots hsep
    have hfinCard : A.charpoly.roots.toFinset.card = N := by
      rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    let e : Fin N ≃ A.charpoly.roots.toFinset :=
      (Fintype.equivFinOfCardEq (by simpa using hfinCard)).symm
    refine ⟨fun i ↦ (e i : ℝ), fun i j hij ↦ e.injective (Subtype.ext hij), ?_⟩
    have hval : A.charpoly.roots.toFinset.val = A.charpoly.roots :=
      Multiset.dedup_eq_self.mpr hnodup
    calc A.charpoly
        = (A.charpoly.roots.map (X - C ·)).prod :=
            hsplit.eq_prod_roots_of_monic A.charpoly_monic
      _ = (A.charpoly.roots.toFinset.val.map (X - C ·)).prod := by rw [hval]
      _ = ∏ x ∈ A.charpoly.roots.toFinset, (X - C x) :=
            (Finset.prod_eq_multiset_prod _ _).symm
      _ = ∏ x : A.charpoly.roots.toFinset, (X - C (x : ℝ)) :=
            (Finset.prod_coe_sort A.charpoly.roots.toFinset (fun x ↦ X - C x)).symm
      _ = ∏ i, (X - C (e i : ℝ)) :=
            (Equiv.prod_comp e (fun x : A.charpoly.roots.toFinset ↦ X - C (x : ℝ))).symm
  · rintro ⟨r, hinj, hchar⟩
    rw [hasDistinctRealEigenvalues_iff, hchar]
    exact ⟨Splits.prod fun i _ ↦ Splits.X_sub_C (r i),
      Polynomial.separable_prod_X_sub_C_iff.mpr hinj⟩

/-- A real $N \times N$ matrix has distinct real eigenvalues if and only if there exist $N$
pairwise distinct real roots of its characteristic polynomial. -/
theorem hasDistinctRealEigenvalues_iff_exists_injective_roots (A : Matrix (Fin N) (Fin N) ℝ) :
    HasDistinctRealEigenvalues A ↔
      ∃ r : Fin N → ℝ, Function.Injective r ∧ ∀ i, A.charpoly.IsRoot (r i) := by
  classical
  rw [hasDistinctRealEigenvalues_iff_charpoly_eq_prod]
  constructor
  · rintro ⟨r, hinj, hchar⟩
    refine ⟨r, hinj, fun i ↦ ?_⟩
    rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  · rintro ⟨r, hinj, hroots⟩
    refine ⟨r, hinj, ?_⟩
    let s : Finset ℝ := Finset.univ.image r
    have hs_card : s.card = N := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hle : s.val ≤ A.charpoly.roots := by
      rw [Multiset.le_iff_count]
      intro a
      by_cases ha : a ∈ s
      · rw [Multiset.count_eq_one_of_mem s.nodup ha, Nat.one_le_iff_ne_zero,
          Multiset.count_ne_zero, Polynomial.mem_roots A.charpoly_monic.ne_zero]
        rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
        exact hroots i
      · have hzero : Multiset.count a s.val = 0 := Multiset.count_eq_zero.mpr ha
        rw [hzero]
        exact Nat.zero_le _
    have hdeg : A.charpoly.natDegree = N := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hcard_le : A.charpoly.roots.card ≤ s.val.card := by
      simpa [hs_card] using (Polynomial.card_roots' A.charpoly).trans_eq hdeg
    have hroots_eq : A.charpoly.roots = s.val := (Multiset.eq_of_le_of_card_le hle hcard_le).symm
    have hsplit : A.charpoly.Splits := by
      rw [Polynomial.splits_iff_card_roots, hroots_eq, hdeg]; simp [hs_card]
    calc A.charpoly
        = (A.charpoly.roots.map (X - C ·)).prod :=
            hsplit.eq_prod_roots_of_monic A.charpoly_monic
      _ = (s.val.map (X - C ·)).prod := by rw [hroots_eq]
      _ = ∏ x ∈ s, (X - C x) := (Finset.prod_eq_multiset_prod _ _).symm
      _ = ∏ i, (X - C (r i)) := Finset.prod_image (fun i _ j _ hij ↦ hinj hij)

/-- A real $N \times N$ matrix has distinct real eigenvalues if and only if the finset of real
roots of its characteristic polynomial has cardinality $N$. -/
theorem hasDistinctRealEigenvalues_iff_card_roots (A : Matrix (Fin N) (Fin N) ℝ) :
    HasDistinctRealEigenvalues A ↔ A.charpoly.roots.toFinset.card = N := by
  classical
  rw [hasDistinctRealEigenvalues_iff_exists_injective_roots]
  constructor
  · rintro ⟨r, hinj, hroots⟩
    have hsub : Finset.univ.image r ⊆ A.charpoly.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots A.charpoly_monic.ne_zero]
      exact hroots i
    have hle1 : N ≤ A.charpoly.roots.toFinset.card := by
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc
    have hle2 : A.charpoly.roots.toFinset.card ≤ N :=
      (Multiset.toFinset_card_le _).trans <| (Polynomial.card_roots' _).trans_eq <|
        by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact le_antisymm hle2 hle1
  · intro hcard
    let e : Fin N ≃ A.charpoly.roots.toFinset :=
      (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    refine ⟨fun i ↦ (e i : ℝ), fun i j hij ↦ e.injective (Subtype.ext hij), fun i ↦ ?_⟩
    exact (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp
      (Multiset.mem_toFinset.mp (e i).2)

/-- A real diagonal matrix has distinct real eigenvalues if and only if its diagonal entries are
pairwise distinct. -/
@[simp, grind =]
theorem hasDistinctRealEigenvalues_diagonal_iff (d : Fin N → ℝ) :
    HasDistinctRealEigenvalues (Matrix.diagonal d) ↔ Function.Injective d := by
  rw [hasDistinctRealEigenvalues_iff, Matrix.charpoly_diagonal]
  exact ⟨fun h ↦ Polynomial.separable_prod_X_sub_C_iff.mp h.2,
    fun h ↦ ⟨Splits.prod fun i _ ↦ Splits.X_sub_C (d i),
      Polynomial.separable_prod_X_sub_C_iff.mpr h⟩⟩

/-- A real $N \times N$ matrix has positive real eigenvalues when its characteristic polynomial
splits completely over $\mathbb R$ and all of its roots are strictly positive. -/
def HasPositiveRealEigenvalues (C : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  C.charpoly.Splits ∧ ∀ μ ∈ C.charpoly.roots, 0 < μ

@[grind =]
lemma hasPositiveRealEigenvalues_iff (C : Matrix (Fin N) (Fin N) ℝ) :
    HasPositiveRealEigenvalues C ↔ C.charpoly.Splits ∧ ∀ μ ∈ C.charpoly.roots, 0 < μ := Iff.rfl

/-- A real matrix has positive real eigenvalues if and only if the complex spectrum of its
complexification lies on the strictly positive real half-axis. -/
theorem hasPositiveRealEigenvalues_iff_spectrum_complex (C : Matrix (Fin N) (Fin N) ℝ) :
    HasPositiveRealEigenvalues C ↔
      ∀ z ∈ spectrum ℂ (C.map Complex.ofReal), z.im = 0 ∧ 0 < z.re := by
  have hmap_eq : C.map Complex.ofReal = C.map (algebraMap ℝ ℂ) := rfl
  constructor
  · rintro ⟨hsplit, hpos⟩ z hz
    rw [hmap_eq, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map] at hz
    have hz_mem : z ∈ (C.charpoly.map (algebraMap ℝ ℂ)).roots :=
      (Polynomial.mem_roots (C.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero).mpr hz
    rw [hsplit.roots_map_of_injective (FaithfulSMul.algebraMap_injective ℝ ℂ)] at hz_mem
    rcases Multiset.mem_map.mp hz_mem with ⟨μ, hμ, rfl⟩
    exact ⟨Complex.ofReal_im μ, by simpa using hpos μ hμ⟩
  · intro hspec
    have hsplit_R : C.charpoly.Splits := by
      refine (IsAlgClosed.splits (C.charpoly.map (algebraMap ℝ ℂ))).of_splits_algebraMap
        fun z hz ↦ ?_
      rw [Polynomial.mem_rootSet_of_ne C.charpoly_monic.ne_zero, ← Polynomial.eval_map_algebraMap,
        ← Polynomial.IsRoot.def, ← Matrix.charpoly_map, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
        ← hmap_eq] at hz
      exact ⟨z.re, Complex.ext rfl (hspec z hz).1.symm⟩
    refine ⟨hsplit_R, fun μ hμ ↦ ?_⟩
    have hμ_root : IsRoot C.charpoly μ := (Polynomial.mem_roots C.charpoly_monic.ne_zero).mp hμ
    have hz : (μ : ℂ) ∈ spectrum ℂ (C.map Complex.ofReal) := by
      rw [hmap_eq, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map,
        Polynomial.IsRoot.def]
      change Polynomial.eval (algebraMap ℝ ℂ μ) (C.charpoly.map (algebraMap ℝ ℂ)) = 0
      rw [Polynomial.eval_map_apply, hμ_root.eq_zero, map_zero]
    simpa using (hspec (μ : ℂ) hz).2

/-- Every symmetric positive-definite real matrix has strictly positive real eigenvalues. -/
theorem hasPositiveRealEigenvalues_of_posDef {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.PosDef) :
    HasPositiveRealEigenvalues C := by
  refine ⟨hC.1.splits_charpoly, ?_⟩
  rw [hC.1.roots_charpoly_eq_eigenvalues]
  intro μ hμ
  rcases Multiset.mem_map.mp hμ with ⟨i, _, rfl⟩
  simpa using hC.eigenvalues_pos i

/-- A real diagonal matrix has positive real eigenvalues if and only if all diagonal entries are
strictly positive. -/
@[simp, grind =]
theorem hasPositiveRealEigenvalues_diagonal_iff (c : Fin N → ℝ) :
    HasPositiveRealEigenvalues (Matrix.diagonal c) ↔ ∀ i, 0 < c i := by
  rw [hasPositiveRealEigenvalues_iff, Matrix.charpoly_diagonal]
  have hsplit : (∏ i, (X - C (c i))).Splits := Splits.prod fun i _ ↦ Splits.X_sub_C (c i)
  have hroots : (∏ i, (X - C (c i))).roots = Multiset.map c Finset.univ.val := by
    rw [Polynomial.roots_prod] <;> simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [hroots]
  simp [hsplit]

/-- One-dimensional Fourier linear stability operator $\Omega(k) = -ikA - k^2 C$. -/
noncomputable def stabilityOp1D (A C : Matrix (Fin N) (Fin N) ℝ) (k : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  -((Complex.I * k) • A.map Complex.ofReal) - ((k : ℂ) ^ 2) • C.map Complex.ofReal

lemma stabilityOp1D_def (A C : Matrix (Fin N) (Fin N) ℝ) (k : ℝ) :
    stabilityOp1D A C k =
      -((Complex.I * k) • A.map Complex.ofReal) - ((k : ℂ) ^ 2) • C.map Complex.ofReal := rfl

@[simp, grind =]
lemma stabilityOp1D_apply (A C : Matrix (Fin N) (Fin N) ℝ) (k : ℝ) (i j : Fin N) :
    stabilityOp1D A C k i j = -(Complex.I * k * A i j) - (k : ℂ) ^ 2 * C i j := by
  simp [stabilityOp1D_def, mul_assoc]

@[simp, grind =]
lemma stabilityOp1D_zero (A C : Matrix (Fin N) (Fin N) ℝ) : stabilityOp1D A C 0 = 0 := by
  ext i j; simp

/-- Two-dimensional Fourier linear stability operator
$\Omega(k_x, k_y) = -ik_x A - ik_y B - k_x^2 C - k_y^2 D$. -/
noncomputable def stabilityOp2D (A B C D : Matrix (Fin N) (Fin N) ℝ) (kx ky : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  -((Complex.I * kx) • A.map Complex.ofReal) - ((Complex.I * ky) • B.map Complex.ofReal) -
    ((kx : ℂ) ^ 2) • C.map Complex.ofReal - ((ky : ℂ) ^ 2) • D.map Complex.ofReal

lemma stabilityOp2D_def (A B C D : Matrix (Fin N) (Fin N) ℝ) (kx ky : ℝ) :
    stabilityOp2D A B C D kx ky =
      -((Complex.I * kx) • A.map Complex.ofReal) - ((Complex.I * ky) • B.map Complex.ofReal) -
        ((kx : ℂ) ^ 2) • C.map Complex.ofReal - ((ky : ℂ) ^ 2) • D.map Complex.ofReal := rfl

@[simp, grind =]
lemma stabilityOp2D_apply (A B C D : Matrix (Fin N) (Fin N) ℝ) (kx ky : ℝ) (i j : Fin N) :
    stabilityOp2D A B C D kx ky i j =
      -(Complex.I * kx * A i j) - Complex.I * ky * B i j -
        (kx : ℂ) ^ 2 * C i j - (ky : ℂ) ^ 2 * D i j := by
  simp [stabilityOp2D_def, mul_assoc]

@[grind =]
lemma stabilityOp2D_zero_zero (A B C D : Matrix (Fin N) (Fin N) ℝ) :
    stabilityOp2D A B C D 0 0 = 0 := by
  ext i j; simp

@[simp, grind =]
lemma stabilityOp2D_zero_right (A B C D : Matrix (Fin N) (Fin N) ℝ) (kx : ℝ) :
    stabilityOp2D A B C D kx 0 = stabilityOp1D A C kx := by
  ext i j; simp

@[simp, grind =]
lemma stabilityOp2D_zero_left (A B C D : Matrix (Fin N) (Fin N) ℝ) (ky : ℝ) :
    stabilityOp2D A B C D 0 ky = stabilityOp1D B D ky := by
  ext i j; simp

/-- Directional 2-D linear stability operator with wavevector
$(k_x, k_y) = (k\gamma, k\sqrt{1 - \gamma^2})$. -/
noncomputable def stabilityOp2DDir (A B C D : Matrix (Fin N) (Fin N) ℝ) (k γ : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  stabilityOp2D A B C D (k * γ) (k * Real.sqrt (1 - γ ^ 2))

lemma stabilityOp2DDir_def (A B C D : Matrix (Fin N) (Fin N) ℝ) (k γ : ℝ) :
    stabilityOp2DDir A B C D k γ =
      stabilityOp2D A B C D (k * γ) (k * Real.sqrt (1 - γ ^ 2)) := rfl

@[simp, grind =]
lemma stabilityOp2DDir_zero_left (A B C D : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) :
    stabilityOp2DDir A B C D 0 γ = 0 := by simp [stabilityOp2DDir_def]

@[simp, grind =]
lemma stabilityOp2DDir_zero_right (A B C D : Matrix (Fin N) (Fin N) ℝ) (k : ℝ) :
    stabilityOp2DDir A B C D k 0 = stabilityOp1D B D k := by simp [stabilityOp2DDir_def]

@[simp, grind =]
lemma stabilityOp2DDir_one (A B C D : Matrix (Fin N) (Fin N) ℝ) (k : ℝ) :
    stabilityOp2DDir A B C D k 1 = stabilityOp1D A C k := by simp [stabilityOp2DDir_def]

@[simp, grind =]
lemma stabilityOp2DDir_neg_one (A B C D : Matrix (Fin N) (Fin N) ℝ) (k : ℝ) :
    stabilityOp2DDir A B C D k (-1) = stabilityOp1D A C (-k) := by simp [stabilityOp2DDir_def]

/-- Modal stability of the 1-D convection-diffusion system: all eigenvalues of $\Omega(k)$ have
nonpositive real part for all $k \in \mathbb R$. -/
def IsModallyStable1D (A C : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ (k : ℝ) (ω : ℂ), ω ∈ spectrum ℂ (stabilityOp1D A C k) → ω.re ≤ 0

@[simp, grind =]
lemma isModallyStable1D_iff (A C : Matrix (Fin N) (Fin N) ℝ) :
    IsModallyStable1D A C ↔
      ∀ (k : ℝ) (ω : ℂ), ω ∈ spectrum ℂ (stabilityOp1D A C k) → ω.re ≤ 0 := Iff.rfl

/-- Strict modal stability of the 1-D convection-diffusion system: for every $k \ne 0$, all
eigenvalues of $\Omega(k)$ have strictly negative real part. -/
def IsStrictlyModallyStable1D (A C : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ (k : ℝ), k ≠ 0 → ∀ ω ∈ spectrum ℂ (stabilityOp1D A C k), ω.re < 0

@[simp, grind =]
lemma isStrictlyModallyStable1D_iff (A C : Matrix (Fin N) (Fin N) ℝ) :
    IsStrictlyModallyStable1D A C ↔
      ∀ (k : ℝ), k ≠ 0 → ∀ ω ∈ spectrum ℂ (stabilityOp1D A C k), ω.re < 0 := Iff.rfl

/-- Modal stability of the 2-D convection-diffusion system: all eigenvalues of
$\Omega(k_x, k_y)$ have nonpositive real part for all $(k_x, k_y) \in \mathbb R^2$. -/
def IsModallyStable2D (A B C D : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ (kx ky : ℝ) (ω : ℂ), ω ∈ spectrum ℂ (stabilityOp2D A B C D kx ky) → ω.re ≤ 0

@[simp, grind =]
lemma isModallyStable2D_iff (A B C D : Matrix (Fin N) (Fin N) ℝ) :
    IsModallyStable2D A B C D ↔
      ∀ (kx ky : ℝ) (ω : ℂ), ω ∈ spectrum ℂ (stabilityOp2D A B C D kx ky) → ω.re ≤ 0 := Iff.rfl

/-- Strict modal stability of the 2-D convection-diffusion system: for every
$(k_x, k_y) \ne (0, 0)$, all eigenvalues of $\Omega(k_x, k_y)$ have strictly negative real part. -/
def IsStrictlyModallyStable2D (A B C D : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ (kx ky : ℝ), (kx ≠ 0 ∨ ky ≠ 0) → ∀ ω ∈ spectrum ℂ (stabilityOp2D A B C D kx ky), ω.re < 0

@[simp, grind =]
lemma isStrictlyModallyStable2D_iff (A B C D : Matrix (Fin N) (Fin N) ℝ) :
    IsStrictlyModallyStable2D A B C D ↔
      ∀ (kx ky : ℝ), (kx ≠ 0 ∨ ky ≠ 0) →
        ∀ ω ∈ spectrum ℂ (stabilityOp2D A B C D kx ky), ω.re < 0 := Iff.rfl

private lemma mem_spectrum_zero_re_le_zero {ω : ℂ}
    (hω : ω ∈ spectrum ℂ (0 : Matrix (Fin N) (Fin N) ℂ)) : ω.re ≤ 0 := by
  have hd : (0 : Matrix (Fin N) (Fin N) ℂ) = Matrix.diagonal (fun _ ↦ 0) := by ext i j; simp
  rw [hd, spectrum_diagonal] at hω
  rcases hω with ⟨_, rfl⟩
  simp

/-- Strict 1-D modal stability implies 1-D modal stability across all wavenumbers. -/
theorem IsStrictlyModallyStable1D.isModallyStable1D {A C : Matrix (Fin N) (Fin N) ℝ}
    (h : IsStrictlyModallyStable1D A C) : IsModallyStable1D A C := by
  intro k ω hω
  rcases eq_or_ne k 0 with rfl | hk
  · rw [stabilityOp1D_zero] at hω; exact mem_spectrum_zero_re_le_zero hω
  · exact (h k hk ω hω).le

/-- Strict 2-D modal stability implies 2-D modal stability across all wavevectors. -/
theorem IsStrictlyModallyStable2D.isModallyStable2D {A B C D : Matrix (Fin N) (Fin N) ℝ}
    (h : IsStrictlyModallyStable2D A B C D) : IsModallyStable2D A B C D := by
  intro kx ky ω hω
  by_cases h0 : kx = 0 ∧ ky = 0
  · rcases h0 with ⟨rfl, rfl⟩
    rw [stabilityOp2D_zero_zero] at hω; exact mem_spectrum_zero_re_le_zero hω
  · push Not at h0; exact (h kx ky (by tauto) ω hω).le

/-- Restricting 2-D modal stability to $k_y = 0$ yields 1-D modal stability in $x$. -/
theorem IsModallyStable2D.axisX {A B C D : Matrix (Fin N) (Fin N) ℝ}
    (h : IsModallyStable2D A B C D) : IsModallyStable1D A C :=
  fun k ω hω ↦ h k 0 ω (by simpa using hω)

/-- Restricting 2-D modal stability to $k_x = 0$ yields 1-D modal stability in $y$. -/
theorem IsModallyStable2D.axisY {A B C D : Matrix (Fin N) (Fin N) ℝ}
    (h : IsModallyStable2D A B C D) : IsModallyStable1D B D :=
  fun k ω hω ↦ h 0 k ω (by simpa using hω)

/-- Restricting strict 2-D modal stability to $k_y = 0$ yields strict 1-D stability in $x$. -/
theorem IsStrictlyModallyStable2D.axisX {A B C D : Matrix (Fin N) (Fin N) ℝ}
    (h : IsStrictlyModallyStable2D A B C D) : IsStrictlyModallyStable1D A C :=
  fun k hk ω hω ↦ h k 0 (Or.inl hk) ω (by simpa using hω)

/-- Restricting strict 2-D modal stability to $k_x = 0$ yields strict 1-D stability in $y$. -/
theorem IsStrictlyModallyStable2D.axisY {A B C D : Matrix (Fin N) (Fin N) ℝ}
    (h : IsStrictlyModallyStable2D A B C D) : IsStrictlyModallyStable1D B D :=
  fun k hk ω hω ↦ h 0 k (Or.inr hk) ω (by simpa using hω)

private lemma exists_dir_param (kx ky : ℝ) :
    ∃ k : ℝ, ∃ γ ∈ Set.Icc (-1 : ℝ) 1,
      kx = k * γ ∧ ky = k * Real.sqrt (1 - γ ^ 2) ∧ (k ≠ 0 ↔ (kx ≠ 0 ∨ ky ≠ 0)) := by
  by_cases h0 : kx = 0 ∧ ky = 0
  · rcases h0 with ⟨rfl, rfl⟩
    exact ⟨0, 0, ⟨by norm_num, by norm_num⟩, by simp, by simp, by simp⟩
  · have hr2_pos : 0 < kx ^ 2 + ky ^ 2 := by
      rcases not_and_or.mp h0 with hkx | hky
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hkx) (sq_nonneg ky)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg kx) (sq_pos_of_ne_zero hky)
    set r := Real.sqrt (kx ^ 2 + ky ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_sq : r ^ 2 = kx ^ 2 + ky ^ 2 := Real.sq_sqrt hr2_pos.le
    have hkx_le : |kx| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ky])
    rcases le_or_gt 0 ky with hky_nn | hky_neg
    · refine ⟨r, kx / r, ?_, (mul_div_cancel₀ kx hr_ne).symm, ?_,
        ⟨fun _ ↦ by tauto, fun _ ↦ hr_ne⟩⟩
      · rw [Set.mem_Icc, le_div_iff₀ hr_pos, div_le_iff₀ hr_pos]
        rcases abs_le.mp hkx_le with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · have h1 : 1 - (kx / r) ^ 2 = (ky / r) ^ 2 := by field_simp; linarith [hr_sq]
        rw [h1, Real.sqrt_sq (div_nonneg hky_nn hr_pos.le), mul_div_cancel₀ ky hr_ne]
    · refine ⟨-r, -kx / r, ?_, by field_simp, ?_, ⟨fun _ ↦ by tauto, fun _ ↦ neg_ne_zero.mpr hr_ne⟩⟩
      · rw [Set.mem_Icc, le_div_iff₀ hr_pos, div_le_iff₀ hr_pos]
        rcases abs_le.mp hkx_le with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · have h1 : 1 - (-kx / r) ^ 2 = ((-ky) / r) ^ 2 := by field_simp; linarith [hr_sq]
        rw [h1, Real.sqrt_sq (div_nonneg (by linarith) hr_pos.le)]; field_simp

private lemma mem_spectrum_stabilityOp2D_neg_neg_iff (A B C D : Matrix (Fin N) (Fin N) ℝ)
    (kx ky : ℝ) (ω : ℂ) :
    ω ∈ spectrum ℂ (stabilityOp2D A B C D (-kx) (-ky)) ↔
      star ω ∈ spectrum ℂ (stabilityOp2D A B C D kx ky) := by
  have hmap : stabilityOp2D A B C D (-kx) (-ky) =
      (stabilityOp2D A B C D kx ky).map (starRingEnd ℂ) := by
    ext i j; simp [stabilityOp2D_apply]
  rw [hmap]
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, Polynomial.IsRoot.def]
  have hω_star : ω = (starRingEnd ℂ) (star ω) := by simp
  conv_lhs => rw [hω_star, Polynomial.eval_map_apply]
  exact ⟨fun h ↦ (RingHom.injective (starRingEnd ℂ)) (by simpa using h),
    fun h ↦ by rw [h, map_zero]⟩

/-- Two-dimensional modal stability is equivalent to modal stability of `stabilityOp2DDir` across
all $k \in \mathbb R$ and $\gamma \in [-1, 1]$. -/
theorem isModallyStable2D_iff_dir (A B C D : Matrix (Fin N) (Fin N) ℝ) :
    IsModallyStable2D A B C D ↔
      ∀ (k : ℝ), ∀ γ ∈ Set.Icc (-1 : ℝ) 1,
        ∀ ω ∈ spectrum ℂ (stabilityOp2DDir A B C D k γ), ω.re ≤ 0 := by
  constructor
  · intro h k γ _ ω hω; exact h (k * γ) (k * Real.sqrt (1 - γ ^ 2)) ω hω
  · intro h kx ky ω hω
    rcases exists_dir_param kx ky with ⟨k, γ, hγ, rfl, rfl, _⟩; exact h k γ hγ ω hω

/-- Strict 2-D modal stability is equivalent to strict modal stability of `stabilityOp2DDir` for
all $k \ne 0$ and $\gamma \in [-1, 1]$. -/
theorem isStrictlyModallyStable2D_iff_dir (A B C D : Matrix (Fin N) (Fin N) ℝ) :
    IsStrictlyModallyStable2D A B C D ↔
      ∀ (k : ℝ), k ≠ 0 → ∀ γ ∈ Set.Icc (-1 : ℝ) 1,
        ∀ ω ∈ spectrum ℂ (stabilityOp2DDir A B C D k γ), ω.re < 0 := by
  constructor
  · intro h k hk γ hγ ω hω
    have hk_ne : k * γ ≠ 0 ∨ k * Real.sqrt (1 - γ ^ 2) ≠ 0 := by
      by_contra h0; push Not at h0; rcases h0 with ⟨h1, h2⟩
      have hγ_le : γ ^ 2 ≤ 1 := by rcases hγ with ⟨hlo, hhi⟩; nlinarith
      have hsum : (k * γ) ^ 2 + (k * Real.sqrt (1 - γ ^ 2)) ^ 2 = k ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
      rw [h1, h2] at hsum; exact hk (sq_eq_zero_iff.mp (by linarith))
    exact h (k * γ) (k * Real.sqrt (1 - γ ^ 2)) hk_ne ω hω
  · intro h kx ky hne ω hω
    rcases exists_dir_param kx ky with ⟨k, γ, hγ, hkx, hky, hkne⟩
    rw [hkx, hky] at hω; exact h k (hkne.mpr hne) γ hγ ω hω

/-- By conjugate symmetry, strict 2-D modal stability is equivalent to checking `stabilityOp2DDir`
for strictly positive wavenumbers $k > 0$ and $\gamma \in [-1, 1]$. -/
theorem isStrictlyModallyStable2D_iff_dir_pos (A B C D : Matrix (Fin N) (Fin N) ℝ) :
    IsStrictlyModallyStable2D A B C D ↔
      ∀ (k : ℝ), 0 < k → ∀ γ ∈ Set.Icc (-1 : ℝ) 1,
        ∀ ω ∈ spectrum ℂ (stabilityOp2DDir A B C D k γ), ω.re < 0 := by
  rw [isStrictlyModallyStable2D_iff_dir]
  refine ⟨fun h k hk ↦ h k hk.ne', fun h k hk γ hγ ω hω ↦ ?_⟩
  rcases lt_trichotomy 0 k with hk_pos | rfl | hk_neg
  · exact h k hk_pos γ hγ ω hω
  · exact absurd rfl hk
  · have hω' : star ω ∈ spectrum ℂ (stabilityOp2DDir A B C D (-k) γ) := by
      rw [stabilityOp2DDir_def] at hω ⊢
      rw [← mem_spectrum_stabilityOp2D_neg_neg_iff]
      simpa [neg_mul] using hω
    simpa using h (-k) (by linarith) γ hγ (star ω) hω'

/-- Complex 1-D plane-wave ansatz $\bm u(x, t) = e^{ikx + \omega t}\hat{\bm u}$. -/
noncomputable def planeWave1D (uHat : Fin N → ℂ) (k : ℝ) (ω : ℂ) (x t : ℝ) : Fin N → ℂ :=
  Complex.exp (Complex.I * k * x + ω * t) • uHat

lemma planeWave1D_def (uHat : Fin N → ℂ) (k : ℝ) (ω : ℂ) (x t : ℝ) :
    planeWave1D uHat k ω x t = Complex.exp (Complex.I * k * x + ω * t) • uHat := rfl

@[simp, grind =]
lemma planeWave1D_apply (uHat : Fin N → ℂ) (k : ℝ) (ω : ℂ) (x t : ℝ) (i : Fin N) :
    planeWave1D uHat k ω x t i = Complex.exp (Complex.I * k * x + ω * t) * uHat i := rfl

/-- Complex 2-D plane-wave ansatz $\bm u(x, y, t) = e^{\omega t + i(k_x x + k_y y)}\hat{\bm u}$. -/
noncomputable def planeWave2D (uHat : Fin N → ℂ) (kx ky : ℝ) (ω : ℂ) (x y t : ℝ) : Fin N → ℂ :=
  Complex.exp (ω * t + Complex.I * (kx * x + ky * y)) • uHat

lemma planeWave2D_def (uHat : Fin N → ℂ) (kx ky : ℝ) (ω : ℂ) (x y t : ℝ) :
    planeWave2D uHat kx ky ω x y t =
      Complex.exp (ω * t + Complex.I * (kx * x + ky * y)) • uHat := rfl

@[simp, grind =]
lemma planeWave2D_apply (uHat : Fin N → ℂ) (kx ky : ℝ) (ω : ℂ) (x y t : ℝ) (i : Fin N) :
    planeWave2D uHat kx ky ω x y t i =
      Complex.exp (ω * t + Complex.I * (kx * x + ky * y)) * uHat i := rfl

/-- Directional 2-D plane-wave ansatz
$\bm u(x, y, t) = e^{\omega t + ik(\gamma x + \sqrt{1 - \gamma^2}\,y)}\hat{\bm u}$. -/
noncomputable def planeWave2DDir (uHat : Fin N → ℂ) (k γ : ℝ) (ω : ℂ) (x y t : ℝ) : Fin N → ℂ :=
  planeWave2D uHat (k * γ) (k * Real.sqrt (1 - γ ^ 2)) ω x y t

lemma planeWave2DDir_def (uHat : Fin N → ℂ) (k γ : ℝ) (ω : ℂ) (x y t : ℝ) :
    planeWave2DDir uHat k γ ω x y t =
      planeWave2D uHat (k * γ) (k * Real.sqrt (1 - γ ^ 2)) ω x y t := rfl

private lemma hasDerivAt_exp_affine (a b : ℂ) (uHat : Fin N → ℂ) (s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (a * (τ : ℂ) + b) • uHat)
      (Complex.exp (a * (s : ℂ) + b) • (a • uHat)) s := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ a * (τ : ℂ) + b) a s := by
    simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt.const_mul a).add_const b
  have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (a * (τ : ℂ) + b))
      (a * Complex.exp (a * (s : ℂ) + b)) s :=
    (Complex.hasDerivAt_exp (a * (s : ℂ) + b)).scomp s hlin
  simpa [smul_smul, mul_comm a (Complex.exp _)] using hexp.smul_const uHat

/-- A 1-D plane wave $e^{ikx + \omega t}\hat{\bm u}$ solves the complex 1-D convection-diffusion
PDE $\bm u_t + A\bm u_x = C\bm u_{xx}$ if and only if $\Omega(k)\hat{\bm u} = \omega\hat{\bm u}$. -/
theorem isComplexSolutionConvectionDiffusion1D_planeWave1D_iff
    (A C : Matrix (Fin N) (Fin N) ℝ) (uHat : Fin N → ℂ) (k : ℝ) (ω : ℂ) :
    IsComplexSolutionConvectionDiffusion1D A C (planeWave1D uHat k ω) ↔
      stabilityOp1D A C k *ᵥ uHat = ω • uHat := by
  have hT : ∀ x t : ℝ, HasDerivAt (fun τ ↦ planeWave1D uHat k ω x τ)
      (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + ω * (t : ℂ)) • (ω • uHat)) t := fun x t ↦ by
    simpa [planeWave1D_def, add_comm] using
      hasDerivAt_exp_affine ω (Complex.I * (k : ℂ) * (x : ℂ)) uHat t
  have hX : ∀ x t : ℝ, HasDerivAt (fun ξ ↦ planeWave1D uHat k ω ξ t)
      (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + ω * (t : ℂ)) •
        ((Complex.I * (k : ℂ)) • uHat)) x := fun x t ↦ by
    simpa [planeWave1D_def, mul_assoc] using
      hasDerivAt_exp_affine (Complex.I * (k : ℂ)) (ω * (t : ℂ)) uHat x
  have hXX : ∀ x t : ℝ, HasDerivAt (fun ξ ↦ partialX1D (planeWave1D uHat k ω) ξ t)
      (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + ω * (t : ℂ)) •
        ((-(k : ℂ) ^ 2) • uHat)) x := fun x t ↦ by
    have hfun : (fun ξ ↦ partialX1D (planeWave1D uHat k ω) ξ t) =
        fun ξ : ℝ ↦ Complex.exp ((Complex.I * (k : ℂ)) * (ξ : ℂ) + ω * (t : ℂ)) •
          ((Complex.I * (k : ℂ)) • uHat) := funext fun ξ ↦ by
      rw [partialX1D_def, (hX ξ t).deriv, mul_assoc]
    rw [hfun]
    have hd := hasDerivAt_exp_affine (Complex.I * (k : ℂ)) (ω * (t : ℂ))
      ((Complex.I * (k : ℂ)) • uHat) x
    have hik : (Complex.I * (k : ℂ)) * (Complex.I * (k : ℂ)) = -(k : ℂ) ^ 2 := by
      calc (Complex.I * (k : ℂ)) * (Complex.I * (k : ℂ)) = Complex.I ^ 2 * (k : ℂ) ^ 2 := by ring
        _ = -(k : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    simpa [smul_smul, hik, mul_assoc] using hd
  rw [isComplexSolutionConvectionDiffusion1D_iff]
  constructor
  · rintro ⟨_, _, _, hpde⟩
    have h0 := hpde 0 0
    rw [partialT1D_def, (hT 0 0).deriv, partialX1D_def, (hX 0 0).deriv,
      partialXX1D_def, (hXX 0 0).deriv] at h0
    simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, one_smul,
      Matrix.mulVec_smul] at h0
    ext i
    have hi := congr_fun h0 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [stabilityOp1D_def, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -hi
  · intro heig
    refine ⟨fun x t ↦ (hT x t).differentiableAt, fun t x ↦ (hX x t).differentiableAt,
      fun t x ↦ (hXX x t).differentiableAt, fun x t ↦ ?_⟩
    rw [partialT1D_def, (hT x t).deriv, partialX1D_def, (hX x t).deriv,
      partialXX1D_def, (hXX x t).deriv]
    simp only [Matrix.mulVec_smul]
    ext i
    have hi := congr_fun heig i
    simp only [stabilityOp1D_def, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + ω * (t : ℂ)) * hi

private lemma hasDerivAt_planeWave2D_X (uHat : Fin N → ℂ) (kx ky : ℝ) (ω : ℂ) (x y t : ℝ) :
    HasDerivAt (fun ξ ↦ planeWave2D uHat kx ky ω ξ y t)
      (Complex.exp (ω * (t : ℂ) + Complex.I * ((kx : ℂ) * (x : ℂ) + (ky : ℂ) * (y : ℂ))) •
        ((Complex.I * (kx : ℂ)) • uHat)) x := by
  have heq : (fun ξ : ℝ ↦ planeWave2D uHat kx ky ω ξ y t) =
      fun ξ : ℝ ↦ Complex.exp ((Complex.I * (kx : ℂ)) * (ξ : ℂ) +
        (ω * (t : ℂ) + Complex.I * (ky : ℂ) * (y : ℂ))) • uHat := funext fun ξ ↦ by
    simp only [planeWave2D_def]; congr 2; ring
  have harg : (Complex.I * (kx : ℂ)) * (x : ℂ) + (ω * (t : ℂ) + Complex.I * (ky : ℂ) * (y : ℂ)) =
      ω * (t : ℂ) + Complex.I * ((kx : ℂ) * (x : ℂ) + (ky : ℂ) * (y : ℂ)) := by ring
  rw [heq]
  simpa only [harg] using hasDerivAt_exp_affine (Complex.I * (kx : ℂ))
    (ω * (t : ℂ) + Complex.I * (ky : ℂ) * (y : ℂ)) uHat x

private lemma hasDerivAt_planeWave2D_Y (uHat : Fin N → ℂ) (kx ky : ℝ) (ω : ℂ) (x y t : ℝ) :
    HasDerivAt (fun η ↦ planeWave2D uHat kx ky ω x η t)
      (Complex.exp (ω * (t : ℂ) + Complex.I * ((kx : ℂ) * (x : ℂ) + (ky : ℂ) * (y : ℂ))) •
        ((Complex.I * (ky : ℂ)) • uHat)) y := by
  have heq : (fun η : ℝ ↦ planeWave2D uHat kx ky ω x η t) =
      fun η : ℝ ↦ Complex.exp ((Complex.I * (ky : ℂ)) * (η : ℂ) +
        (ω * (t : ℂ) + Complex.I * (kx : ℂ) * (x : ℂ))) • uHat := funext fun η ↦ by
    simp only [planeWave2D_def]; congr 2; ring
  have harg : (Complex.I * (ky : ℂ)) * (y : ℂ) + (ω * (t : ℂ) + Complex.I * (kx : ℂ) * (x : ℂ)) =
      ω * (t : ℂ) + Complex.I * ((kx : ℂ) * (x : ℂ) + (ky : ℂ) * (y : ℂ)) := by ring
  rw [heq]
  simpa only [harg] using hasDerivAt_exp_affine (Complex.I * (ky : ℂ))
    (ω * (t : ℂ) + Complex.I * (kx : ℂ) * (x : ℂ)) uHat y

/-- A 2-D plane wave $e^{\omega t + i(k_x x + k_y y)}\hat{\bm u}$ solves the complex 2-D
convection-diffusion PDE $\bm u_t + A\bm u_x + B\bm u_y = C\bm u_{xx} + D\bm u_{yy}$ if and only if
$\Omega(k_x, k_y)\hat{\bm u} = \omega\hat{\bm u}$. -/
theorem isComplexSolutionConvectionDiffusion2D_planeWave2D_iff
    (A B C D : Matrix (Fin N) (Fin N) ℝ) (uHat : Fin N → ℂ) (kx ky : ℝ) (ω : ℂ) :
    IsComplexSolutionConvectionDiffusion2D A B C D (planeWave2D uHat kx ky ω) ↔
      stabilityOp2D A B C D kx ky *ᵥ uHat = ω • uHat := by
  have hT : ∀ x y t : ℝ, HasDerivAt (fun τ ↦ planeWave2D uHat kx ky ω x y τ)
      (Complex.exp (ω * (t : ℂ) + Complex.I * ((kx : ℂ) * (x : ℂ) + (ky : ℂ) * (y : ℂ))) •
        (ω • uHat)) t := fun x y t ↦ by
    simpa [planeWave2D_def] using
      hasDerivAt_exp_affine ω (Complex.I * ((kx : ℂ) * (x : ℂ) + (ky : ℂ) * (y : ℂ))) uHat t
  have hX := hasDerivAt_planeWave2D_X uHat kx ky ω
  have hY := hasDerivAt_planeWave2D_Y uHat kx ky ω
  have hXX : ∀ x y t : ℝ, HasDerivAt (fun ξ ↦ partialX2D (planeWave2D uHat kx ky ω) ξ y t)
      (Complex.exp (ω * (t : ℂ) + Complex.I * ((kx : ℂ) * (x : ℂ) + (ky : ℂ) * (y : ℂ))) •
        ((-(kx : ℂ) ^ 2) • uHat)) x := fun x y t ↦ by
    have hfun : (fun ξ ↦ partialX2D (planeWave2D uHat kx ky ω) ξ y t) =
        fun ξ : ℝ ↦ Complex.exp ((Complex.I * (kx : ℂ)) * (ξ : ℂ) +
          (ω * (t : ℂ) + Complex.I * (ky : ℂ) * (y : ℂ))) •
            ((Complex.I * (kx : ℂ)) • uHat) := funext fun ξ ↦ by
      rw [partialX2D_def, (hX ξ y t).deriv]; congr 2; ring
    have harg : (Complex.I * (kx : ℂ)) * (x : ℂ) + (ω * (t : ℂ) + Complex.I * (ky : ℂ) * (y : ℂ)) =
        ω * (t : ℂ) + Complex.I * ((kx : ℂ) * (x : ℂ) + (ky : ℂ) * (y : ℂ)) := by ring
    have hik : (Complex.I * (kx : ℂ)) * (Complex.I * (kx : ℂ)) = -(kx : ℂ) ^ 2 := by
      calc (Complex.I * (kx : ℂ)) * (Complex.I * (kx : ℂ))
          = Complex.I ^ 2 * (kx : ℂ) ^ 2 := by ring
        _ = -(kx : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    rw [hfun]
    simpa only [harg, smul_smul, hik] using hasDerivAt_exp_affine (Complex.I * (kx : ℂ))
      (ω * (t : ℂ) + Complex.I * (ky : ℂ) * (y : ℂ)) ((Complex.I * (kx : ℂ)) • uHat) x
  have hYY : ∀ x y t : ℝ, HasDerivAt (fun η ↦ partialY2D (planeWave2D uHat kx ky ω) x η t)
      (Complex.exp (ω * (t : ℂ) + Complex.I * ((kx : ℂ) * (x : ℂ) + (ky : ℂ) * (y : ℂ))) •
        ((-(ky : ℂ) ^ 2) • uHat)) y := fun x y t ↦ by
    have hfun : (fun η ↦ partialY2D (planeWave2D uHat kx ky ω) x η t) =
        fun η : ℝ ↦ Complex.exp ((Complex.I * (ky : ℂ)) * (η : ℂ) +
          (ω * (t : ℂ) + Complex.I * (kx : ℂ) * (x : ℂ))) •
            ((Complex.I * (ky : ℂ)) • uHat) := funext fun η ↦ by
      rw [partialY2D_def, (hY x η t).deriv]; congr 2; ring
    have harg : (Complex.I * (ky : ℂ)) * (y : ℂ) + (ω * (t : ℂ) + Complex.I * (kx : ℂ) * (x : ℂ)) =
        ω * (t : ℂ) + Complex.I * ((kx : ℂ) * (x : ℂ) + (ky : ℂ) * (y : ℂ)) := by ring
    have hik : (Complex.I * (ky : ℂ)) * (Complex.I * (ky : ℂ)) = -(ky : ℂ) ^ 2 := by
      calc (Complex.I * (ky : ℂ)) * (Complex.I * (ky : ℂ))
          = Complex.I ^ 2 * (ky : ℂ) ^ 2 := by ring
        _ = -(ky : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    rw [hfun]
    simpa only [harg, smul_smul, hik] using hasDerivAt_exp_affine (Complex.I * (ky : ℂ))
      (ω * (t : ℂ) + Complex.I * (kx : ℂ) * (x : ℂ)) ((Complex.I * (ky : ℂ)) • uHat) y
  rw [isComplexSolutionConvectionDiffusion2D_iff]
  constructor
  · rintro ⟨_, _, _, _, _, hpde⟩
    have h0 := hpde 0 0 0
    rw [partialT2D_def, (hT 0 0 0).deriv, partialX2D_def, (hX 0 0 0).deriv,
      partialY2D_def, (hY 0 0 0).deriv, partialXX2D_def, (hXX 0 0 0).deriv,
      partialYY2D_def, (hYY 0 0 0).deriv] at h0
    simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, one_smul,
      Matrix.mulVec_smul] at h0
    ext i
    have hi := congr_fun h0 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [stabilityOp2D_def, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -hi
  · intro heig
    refine ⟨fun x y t ↦ (hT x y t).differentiableAt, fun y t x ↦ (hX x y t).differentiableAt,
      fun x t y ↦ (hY x y t).differentiableAt, fun y t x ↦ (hXX x y t).differentiableAt,
      fun x t y ↦ (hYY x y t).differentiableAt, fun x y t ↦ ?_⟩
    rw [partialT2D_def, (hT x y t).deriv, partialX2D_def, (hX x y t).deriv,
      partialY2D_def, (hY x y t).deriv, partialXX2D_def, (hXX x y t).deriv,
      partialYY2D_def, (hYY x y t).deriv]
    simp only [Matrix.mulVec_smul]
    ext i
    have hi := congr_fun heig i
    simp only [stabilityOp2D_def, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -Complex.exp
      (ω * (t : ℂ) + Complex.I * ((kx : ℂ) * (x : ℂ) + (ky : ℂ) * (y : ℂ))) * hi

/-- Directional 2-D plane-wave dispersion equivalence for `planeWave2DDir` and `stabilityOp2DDir`.
-/
theorem isComplexSolutionConvectionDiffusion2D_planeWave2DDir_iff
    (A B C D : Matrix (Fin N) (Fin N) ℝ) (uHat : Fin N → ℂ) (k γ : ℝ) (ω : ℂ) :
    IsComplexSolutionConvectionDiffusion2D A B C D (planeWave2DDir uHat k γ ω) ↔
      stabilityOp2DDir A B C D k γ *ᵥ uHat = ω • uHat :=
  isComplexSolutionConvectionDiffusion2D_planeWave2D_iff A B C D uHat
    (k * γ) (k * Real.sqrt (1 - γ ^ 2)) ω

private lemma exists_real_planeWave2D_of_mem_spectrum
    {A B C D : Matrix (Fin N) (Fin N) ℝ} {kx ky : ℝ} {ω : ℂ}
    (hω : ω ∈ spectrum ℂ (stabilityOp2D A B C D kx ky)) :
    ∃ (u : ℝ → ℝ → ℝ → (Fin N → ℝ)) (i : Fin N),
      IsSolutionConvectionDiffusion2D A B C D u ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) ∧
      ∀ x y t : ℝ, u x y t i = Real.exp (ω.re * t) * Real.cos (ω.im * t + kx * x + ky * y) := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hω
  obtain ⟨v, hv⟩ := hω.exists_hasEigenvector
  obtain ⟨i, hi⟩ : ∃ i : Fin N, v i ≠ 0 := Function.ne_iff.mp hv.2
  let uHat : Fin N → ℂ := (v i)⁻¹ • v
  have heig : stabilityOp2D A B C D kx ky *ᵥ uHat = ω • uHat := by
    have hMv : stabilityOp2D A B C D kx ky *ᵥ v = ω • v := hv.apply_eq_smul
    rw [Matrix.mulVec_smul, hMv, smul_comm]
  have hui : uHat i = 1 := inv_mul_cancel₀ hi
  let u : ℝ → ℝ → ℝ → (Fin N → ℝ) := fun x y t j ↦ (planeWave2D uHat kx ky ω x y t j).re
  have hsolC := (isComplexSolutionConvectionDiffusion2D_planeWave2D_iff A B C D uHat kx ky ω).mpr
    heig
  have hcont : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) := by
    rw [contDiff_pi]; intro j
    have harg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ ω * (p.2.2 : ℂ) +
        Complex.I * ((kx : ℂ) * (p.1 : ℂ) + (ky : ℂ) * (p.2.1 : ℂ))) := by
      have hx : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ (p.1 : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp contDiff_fst
      have hy : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ (p.2.1 : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
      have ht : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ (p.2.2 : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
      exact (contDiff_const.mul ht).add
        (contDiff_const.mul ((contDiff_const.mul hx).add (contDiff_const.mul hy)))
    have hexp_C : ContDiff ℝ (⊤ : ℕ∞) Complex.exp := Complex.contDiff_exp
    exact Complex.reCLM.contDiff.comp ((hexp_C.comp harg).mul contDiff_const)
  refine ⟨u, i, hsolC.re, hcont, fun x y t ↦ ?_⟩
  change (planeWave2D uHat kx ky ω x y t i).re = _
  rw [planeWave2D_apply, hui, mul_one, Complex.exp_re]
  simp [add_assoc]

/-- If $\Omega(k_x, k_y)$ has an eigenvalue $\omega$ with $\mathrm{Re}\,\omega > 0$, then the 2-D
linear convection-diffusion PDE admits a $C^\infty$-smooth real-valued solution whose amplitude at
the origin reaches $e^{(\mathrm{Re}\,\omega)t}$ along arbitrarily large times $t$ and grows without
bound. -/
theorem exists_realSolution_exp_growth_of_mem_spectrum
    {A B C D : Matrix (Fin N) (Fin N) ℝ} {kx ky : ℝ} {ω : ℂ}
    (hω : ω ∈ spectrum ℂ (stabilityOp2D A B C D kx ky)) (hpos : 0 < ω.re) :
    ∃ (u : ℝ → ℝ → ℝ → (Fin N → ℝ)) (i : Fin N),
      IsSolutionConvectionDiffusion2D A B C D u ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) ∧
      (∀ T : ℝ, ∃ t ≥ T, Real.exp (ω.re * t) ≤ |u 0 0 t i|) ∧
      (∀ M T : ℝ, ∃ t ≥ T, M ≤ |u 0 0 t i|) := by
  obtain ⟨u, i, hsol, hcont, hform⟩ := exists_real_planeWave2D_of_mem_spectrum hω
  have hreach : ∀ T : ℝ, ∃ t ≥ T, Real.exp (ω.re * t) ≤ |u 0 0 t i| := fun T ↦ by
    rcases eq_or_ne ω.im 0 with him0 | him_ne
    · refine ⟨T, le_rfl, ?_⟩
      rw [hform 0 0 T, him0]; simp [abs_of_pos (Real.exp_pos _)]
    · have hpi : 0 < 2 * Real.pi := by positivity
      obtain ⟨m, hm⟩ := exists_nat_ge (T * |ω.im| / (2 * Real.pi))
      have hm' : T * |ω.im| ≤ (m : ℝ) * (2 * Real.pi) := (div_le_iff₀ hpi).mp hm
      rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
      · let t : ℝ := (m : ℝ) * (2 * Real.pi) / (-ω.im)
        have ht_ge : T ≤ t := (le_div_iff₀ (by linarith)).mpr (by rwa [← abs_of_neg him_neg])
        have hcos : Real.cos (ω.im * t) = 1 := by
          have harg : ω.im * t = -((m : ℝ) * (2 * Real.pi)) := by dsimp [t]; field_simp
          rw [harg, Real.cos_neg, Real.cos_nat_mul_two_pi]
        refine ⟨t, ht_ge, ?_⟩
        rw [hform 0 0 t]; simp [hcos, abs_of_pos (Real.exp_pos _)]
      · let t : ℝ := (m : ℝ) * (2 * Real.pi) / ω.im
        have ht_ge : T ≤ t := (le_div_iff₀ him_pos).mpr (by rwa [← abs_of_pos him_pos])
        have hcos : Real.cos (ω.im * t) = 1 := by
          have harg : ω.im * t = (m : ℝ) * (2 * Real.pi) := by dsimp [t]; field_simp
          rw [harg, Real.cos_nat_mul_two_pi]
        refine ⟨t, ht_ge, ?_⟩
        rw [hform 0 0 t]; simp [hcos, abs_of_pos (Real.exp_pos _)]
  refine ⟨u, i, hsol, hcont, hreach, fun M T ↦ ?_⟩
  obtain ⟨t, ht_ge, ht_exp⟩ := hreach (max T (max M 1 / ω.re))
  have hM : M ≤ Real.exp (ω.re * t) := by
    have hmul : max M 1 ≤ ω.re * t := (div_le_iff₀' hpos).mp ((le_max_right _ _).trans ht_ge)
    calc M ≤ max M 1 := le_max_left _ _
      _ ≤ ω.re * t := hmul
      _ ≤ Real.exp (ω.re * t) := by linarith [Real.add_one_le_exp (ω.re * t)]
  exact ⟨t, (le_max_left _ _).trans ht_ge, hM.trans ht_exp⟩

/-- When $(k_x, k_y) \ne (0, 0)$ and $\omega \in \sigma(\Omega(k_x, k_y))$ has
$\mathrm{Re}\,\omega > 0$, there exists a $C^\infty$-smooth real-valued solution of the 2-D
convection-diffusion PDE whose spatial supremum at every time $t$ equals
$e^{(\mathrm{Re}\,\omega)t}$ and grows strictly faster than $1$ for $t > 0$. -/
theorem exists_realSolution_sup_exp_growth_of_mem_spectrum
    {A B C D : Matrix (Fin N) (Fin N) ℝ} {kx ky : ℝ} (hne : kx ≠ 0 ∨ ky ≠ 0) {ω : ℂ}
    (hω : ω ∈ spectrum ℂ (stabilityOp2D A B C D kx ky)) (hpos : 0 < ω.re) :
    ∃ (u : ℝ → ℝ → ℝ → (Fin N → ℝ)) (i : Fin N),
      IsSolutionConvectionDiffusion2D A B C D u ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) ∧
      (∀ t : ℝ, ∃ x y : ℝ, |u x y t i| = Real.exp (ω.re * t)) ∧
      (∀ t : ℝ, BddAbove (Set.range fun p : ℝ × ℝ ↦ |u p.1 p.2 t i|)) ∧
      (∀ t : ℝ, sSup (Set.range fun p : ℝ × ℝ ↦ |u p.1 p.2 t i|) = Real.exp (ω.re * t)) ∧
      ∀ t : ℝ, 0 < t → 1 < sSup (Set.range fun p : ℝ × ℝ ↦ |u p.1 p.2 t i|) := by
  obtain ⟨u, i, hsol, hcont, hform⟩ := exists_real_planeWave2D_of_mem_spectrum hω
  have hatt : ∀ t : ℝ, ∃ x y : ℝ, |u x y t i| = Real.exp (ω.re * t) := fun t ↦ by
    rcases hne with hkx | hky
    · refine ⟨-(ω.im * t) / kx, 0, ?_⟩
      have hphase : ω.im * t + kx * (-(ω.im * t) / kx) + ky * 0 = 0 := by field_simp; ring
      rw [hform, hphase, Real.cos_zero, mul_one, abs_of_pos (Real.exp_pos _)]
    · refine ⟨0, -(ω.im * t) / ky, ?_⟩
      have hphase : ω.im * t + kx * 0 + ky * (-(ω.im * t) / ky) = 0 := by field_simp; ring
      rw [hform, hphase, Real.cos_zero, mul_one, abs_of_pos (Real.exp_pos _)]
  have hub : ∀ t x y : ℝ, |u x y t i| ≤ Real.exp (ω.re * t) := fun t x y ↦ by
    rw [hform x y t, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hbdd : ∀ t : ℝ, BddAbove (Set.range fun p : ℝ × ℝ ↦ |u p.1 p.2 t i|) := fun t ↦
    ⟨Real.exp (ω.re * t), by rintro _ ⟨⟨x, y⟩, rfl⟩; exact hub t x y⟩
  have hsup : ∀ t : ℝ, sSup (Set.range fun p : ℝ × ℝ ↦ |u p.1 p.2 t i|) =
      Real.exp (ω.re * t) := fun t ↦ by
    apply le_antisymm
    · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨⟨x, y⟩, rfl⟩; exact hub t x y)
    · obtain ⟨x, y, hxy⟩ := hatt t
      exact hxy ▸ le_csSup (hbdd t) ⟨(x, y), rfl⟩
  refine ⟨u, i, hsol, hcont, hatt, hbdd, hsup, fun t ht ↦ ?_⟩
  rw [hsup t, Real.one_lt_exp_iff]
  exact mul_pos hpos ht

/-- When both $A = \mathrm{diag}(a)$ and $C = \mathrm{diag}(c)$ are diagonal with $c_i > 0$,
the 1-D convection-diffusion system is unconditionally strictly modally stable. -/
theorem isStrictlyModallyStable1D_diagonal (a c : Fin N → ℝ) (hc : ∀ i, 0 < c i) :
    IsStrictlyModallyStable1D (Matrix.diagonal a) (Matrix.diagonal c) := by
  intro k hk ω hω
  have hdiag : stabilityOp1D (Matrix.diagonal a) (Matrix.diagonal c) k =
      Matrix.diagonal (fun i ↦ -(Complex.I * k * a i) - (k : ℂ) ^ 2 * c i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, spectrum_diagonal] at hω
  rcases hω with ⟨i, rfl⟩
  have hre : (-(Complex.I * (k : ℂ) * (a i : ℂ)) - (k : ℂ) ^ 2 * (c i : ℂ)).re =
      -(k ^ 2 * c i) := by simp [pow_two]
  rw [hre]
  exact neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hk) (hc i))

/-- When $A, B, C, D$ are diagonal with strictly positive entries in $C$ and $D$, the 2-D
convection-diffusion system is unconditionally strictly modally stable. -/
theorem isStrictlyModallyStable2D_diagonal (a b c d : Fin N → ℝ)
    (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i) :
    IsStrictlyModallyStable2D (Matrix.diagonal a) (Matrix.diagonal b)
      (Matrix.diagonal c) (Matrix.diagonal d) := by
  intro kx ky hne ω hω
  have hdiag : stabilityOp2D (Matrix.diagonal a) (Matrix.diagonal b)
      (Matrix.diagonal c) (Matrix.diagonal d) kx ky =
      Matrix.diagonal (fun i ↦ -(Complex.I * kx * a i) - Complex.I * ky * b i -
        (kx : ℂ) ^ 2 * c i - (ky : ℂ) ^ 2 * d i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, spectrum_diagonal] at hω
  rcases hω with ⟨i, rfl⟩
  have hre : (-(Complex.I * (kx : ℂ) * (a i : ℂ)) - Complex.I * (ky : ℂ) * (b i : ℂ) -
      (kx : ℂ) ^ 2 * (c i : ℂ) - (ky : ℂ) ^ 2 * (d i : ℂ)).re =
      -(kx ^ 2 * c i + ky ^ 2 * d i) := by simp [pow_two]; ring
  rw [hre]
  apply neg_lt_zero.mpr
  rcases hne with hkx | hky
  · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hkx) (hc i))
      (mul_nonneg (sq_nonneg ky) (hd i).le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg kx) (hc i).le)
      (mul_pos (sq_pos_of_ne_zero hky) (hd i))

end SpectralAndModalStability

end Papers.arxiv_2405_04214
