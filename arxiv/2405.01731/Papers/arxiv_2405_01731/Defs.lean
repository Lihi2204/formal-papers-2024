/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Reifenstein, Timothee Leleu, Yoshihisa
   Yamamoto, "Dynamic Anisotropic Smoothing for Noisy Derivative-Free Optimization",
   arXiv:2405.01731 (v1), https://arxiv.org/abs/2405.01731. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.GaussianSmoothing
public import PaperLib.Optimization.FirstOrder.GaussianSmoothing.Basic
public import PaperLib.Optimization.NonsmoothOptimization.GaussianSmoothing
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Sign.Defs

/-!
# Core Definitions for Dynamic Anisotropic Smoothing (`arXiv:2405.01731`)

This module defines the objects from *Dynamic Anisotropic Smoothing for Noisy Derivative-Free
Optimization* (Reifenstein, Leleu, Yamamoto, `arXiv:2405.01731v1`) on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers:

- Noisy oracle evaluations (`noisyEval`), general-kernel and Gaussian anisotropic smoothing
  (`kernelSmooth`, `anisotropicSmooth`, `isotropicSmooth`).
- Matrix entrywise Fréchet gradients (`matrixGrad`), smoothed gradients with respect to `x`, `w`,
  and `L`, and the continuous-time DAS drift (`dasDriftL`, `dasDriftX`, `IsDASTrajectory`,
  `IsDASFixedPoint`).
- Algorithmic window norm (`windowNorm`), batch-size schedule (`batchSchedule`), adaptive step
  sizes (`adaptiveStepSqrt`, `adaptiveStepLin`), and Frobenius norm clamping (`clampWindow`).
- Benchmark and combinatorial optimization tuning constructions (`gaussianObjective`,
  `rosenbrock`, `modifiedRosenbrock`, `symmetricQuadFitness`, `skewedQuadFitness`,
  `cimCacDriftX`, `cimCacDriftE`, `satClauseProduct`, `satClauseGrad`, `satCacDriftX`,
  `satCacDriftE`, `softSuccessRate`).
-/

namespace Papers.arxiv_2405_01731

open MeasureTheory NonsmoothOptimization ProbabilityTheory Optimization
open PaperLib.Optimization
open scoped Matrix Gradient

public section

section SmoothingModels

/-- Noisy objective evaluation `f̂(x, ζ) = f(x) + ζ(x)` from Section 1.1 (`main.tex:115`). -/
def noisyEval {E Ω : Type*} (f : E → ℝ) (noise : Ω → E → ℝ) (x : E) (ζ : Ω) : ℝ :=
  f x + noise ζ x

theorem noisyEval_def {E Ω : Type*} (f : E → ℝ) (noise : Ω → E → ℝ) :
    noisyEval f noise = fun x ζ ↦ f x + noise ζ x := by rfl

@[simp]
theorem noisyEval_apply {E Ω : Type*} (f : E → ℝ) (noise : Ω → E → ℝ) (x : E) (ζ : Ω) :
    noisyEval f noise x ζ = f x + noise ζ x := by rfl

/-- General-kernel anisotropic smoothed objective
`h_κ(L, x) = ∫ κ(v) f(L v + x) dv` from Section 2.2 (`main.tex:235`). -/
noncomputable def kernelSmooth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∫ v : EuclideanSpace ℝ ι, κ v * f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x)

theorem kernelSmooth_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    kernelSmooth κ f = fun L x ↦
      ∫ v : EuclideanSpace ℝ ι, κ v * f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x) := by rfl

@[simp]
theorem kernelSmooth_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    kernelSmooth κ f L x =
      ∫ v : EuclideanSpace ℝ ι, κ v * f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x) := by rfl

/-- Gaussian anisotropic smoothed objective `h(L, x) = E_{v ∼ N(0,I)}[f(L v + x)]`
from Section 2.2 (`main.tex:235`). -/
noncomputable def anisotropicSmooth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  kernelSmooth (stdGaussianDensity (EuclideanSpace ℝ ι)) f L x

theorem anisotropicSmooth_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) :
    anisotropicSmooth f = kernelSmooth (stdGaussianDensity (EuclideanSpace ℝ ι)) f := by rfl

@[simp]
theorem anisotropicSmooth_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    anisotropicSmooth f L x =
      ∫ v : EuclideanSpace ℝ ι, stdGaussianDensity (EuclideanSpace ℝ ι) v *
        f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x) := by rfl

/-- Isotropic Gaussian smoothed objective `h(w, x)` from Section 2.1 (`eq:smoothedf`),
equal to `Optimization.gaussianSmooth w f x` for `w ≠ 0`. -/
noncomputable def isotropicSmooth {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (w : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  gaussianSmooth w f x

theorem isotropicSmooth_def {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) :
    isotropicSmooth f = fun w x ↦ gaussianSmooth w f x := by rfl

@[simp]
theorem isotropicSmooth_apply {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (w : ℝ) (x : EuclideanSpace ℝ ι) :
    isotropicSmooth f w x = gaussianSmooth w f x := by rfl

/-- Matrix-entrywise Fréchet partial derivative `(∂F/∂M)_{ij} = Df(M)(E_{ij})` of a scalar
function `F : Matrix m n ℝ → ℝ`. -/
noncomputable def matrixGrad {m n : Type*} [DecidableEq m] [DecidableEq n]
    (F : Matrix m n ℝ → ℝ) (M : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ F M (Matrix.single i j (1 : ℝ))

theorem matrixGrad_def {m n : Type*} [DecidableEq m] [DecidableEq n]
    (F : Matrix m n ℝ → ℝ) :
    matrixGrad F = fun M ↦ Matrix.of fun i j ↦ fderiv ℝ F M (Matrix.single i j (1 : ℝ)) := by rfl

@[simp]
theorem matrixGrad_apply {m n : Type*} [DecidableEq m] [DecidableEq n]
    (F : Matrix m n ℝ → ℝ) (M : Matrix m n ℝ) (i : m) (j : n) :
    matrixGrad F M i j = fderiv ℝ F M (Matrix.single i j (1 : ℝ)) := by rfl

/-- Spatial gradient `h_x(w, x) = ∇_x h(w, x)` of isotropic smoothing (`Section 2.1`). -/
noncomputable def isotropicSmoothGradX {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (w : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∇ (fun y ↦ isotropicSmooth f w y) x

theorem isotropicSmoothGradX_def {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) :
    isotropicSmoothGradX f = fun w x ↦ ∇ (fun y ↦ isotropicSmooth f w y) x := by rfl

@[simp]
theorem isotropicSmoothGradX_apply {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (w : ℝ) (x : EuclideanSpace ℝ ι) :
    isotropicSmoothGradX f w x = ∇ (fun y ↦ isotropicSmooth f w y) x := by rfl

/-- Window-size derivative `h_w(w, x) = ∂_w h(w, x)` of isotropic smoothing (`Section 2.1`). -/
noncomputable def isotropicSmoothDerivW {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (w : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  deriv (fun t ↦ isotropicSmooth f t x) w

theorem isotropicSmoothDerivW_def {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) :
    isotropicSmoothDerivW f = fun w x ↦ deriv (fun t ↦ isotropicSmooth f t x) w := by rfl

@[simp]
theorem isotropicSmoothDerivW_apply {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (w : ℝ) (x : EuclideanSpace ℝ ι) :
    isotropicSmoothDerivW f w x = deriv (fun t ↦ isotropicSmooth f t x) w := by rfl

/-- Matrix partial derivative `∂_L h_κ(L, x)` of smoothed objective (`Section 2.2`). -/
noncomputable def anisotropicSmoothGradL {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  matrixGrad (fun M ↦ kernelSmooth κ f M x) L

theorem anisotropicSmoothGradL_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    anisotropicSmoothGradL κ f = fun L x ↦ matrixGrad (fun M ↦ kernelSmooth κ f M x) L := by rfl

@[simp]
theorem anisotropicSmoothGradL_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    anisotropicSmoothGradL κ f L x = matrixGrad (fun M ↦ kernelSmooth κ f M x) L := by rfl

/-- Spatial gradient `∂_x h_κ(L, x)` of smoothed objective (`Section 2.2`). -/
noncomputable def anisotropicSmoothGradX {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∇ (fun y ↦ kernelSmooth κ f L y) x

theorem anisotropicSmoothGradX_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    anisotropicSmoothGradX κ f = fun L x ↦ ∇ (fun y ↦ kernelSmooth κ f L y) x := by rfl

@[simp]
theorem anisotropicSmoothGradX_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    anisotropicSmoothGradX κ f L x = ∇ (fun y ↦ kernelSmooth κ f L y) x := by rfl

end SmoothingModels

section DASDynamics

/-- Deterministic drift for `L` in equation `eq: SDE` / `eq: ODE`:
`α_L (L Lᵀ ∂_L h(L, x) + λ L)`. -/
noncomputable def dasDriftL {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (αL lam : ℝ) (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  αL • (L * Lᵀ * anisotropicSmoothGradL κ f L x + lam • L)

theorem dasDriftL_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ) (αL lam : ℝ) :
    dasDriftL κ f αL lam = fun L x ↦
      αL • (L * Lᵀ * anisotropicSmoothGradL κ f L x + lam • L) := by rfl

@[simp]
theorem dasDriftL_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (αL lam : ℝ) (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    dasDriftL κ f αL lam L x =
      αL • (L * Lᵀ * anisotropicSmoothGradL κ f L x + lam • L) := by rfl

/-- Deterministic drift for `x` in equation `eq: SDE` / `eq: ODE`:
`α_x (L Lᵀ ∂_x h(L, x))`. -/
noncomputable def dasDriftX {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (αx : ℝ) (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  αx • Matrix.toEuclideanCLM (𝕜 := ℝ) (L * Lᵀ) (anisotropicSmoothGradX κ f L x)

theorem dasDriftX_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ) (αx : ℝ) :
    dasDriftX κ f αx = fun L x ↦
      αx • Matrix.toEuclideanCLM (𝕜 := ℝ) (L * Lᵀ) (anisotropicSmoothGradX κ f L x) := by rfl

@[simp]
theorem dasDriftX_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (αx : ℝ) (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    dasDriftX κ f αx L x =
      αx • Matrix.toEuclideanCLM (𝕜 := ℝ) (L * Lᵀ) (anisotropicSmoothGradX κ f L x) := by rfl

/-- A differentiable pair `(L, x)` on a set `S ⊆ ℝ` satisfies the deterministic DAS ODE
`eq: SDE` (with noise set to `0`, reducing to `eq: ODE` when `lam = 0`). -/
def IsDASTrajectory {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (αL αx lam : ℝ) (L : ℝ → Matrix ι ι ℝ) (x : ℝ → EuclideanSpace ℝ ι) (S : Set ℝ) : Prop :=
  ∀ t ∈ S,
    HasDerivAt L (dasDriftL κ f αL lam (L t) (x t)) t ∧
    HasDerivAt x (dasDriftX κ f αx (L t) (x t)) t

theorem isDASTrajectory_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (αL αx lam : ℝ) (L : ℝ → Matrix ι ι ℝ) (x : ℝ → EuclideanSpace ℝ ι) (S : Set ℝ) :
    IsDASTrajectory κ f αL αx lam L x S =
      (∀ t ∈ S, HasDerivAt L (dasDriftL κ f αL lam (L t) (x t)) t ∧
        HasDerivAt x (dasDriftX κ f αx (L t) (x t)) t) := by rfl

/-- Fixed-point condition for the noiseless DAS dynamics (`eq: SDE` with `dL/dt = 0`, `dx/dt = 0`)
at positive learning rates `αL, αx`. -/
def IsDASFixedPoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (αL αx lam : ℝ) (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : Prop :=
  dasDriftL κ f αL lam L x = 0 ∧ dasDriftX κ f αx L x = 0

theorem isDASFixedPoint_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (αL αx lam : ℝ) (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    IsDASFixedPoint κ f αL αx lam L x =
      (dasDriftL κ f αL lam L x = 0 ∧ dasDriftX κ f αx L x = 0) := by rfl

@[simp]
theorem isDASFixedPoint_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : EuclideanSpace ℝ ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (αL αx lam : ℝ) (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    IsDASFixedPoint κ f αL αx lam L x ↔
      dasDriftL κ f αL lam L x = 0 ∧ dasDriftX κ f αx L x = 0 := Iff.rfl

end DASDynamics

section AlgorithmControls

/-- Frobenius window magnitude `|L| = √(tr(L Lᵀ))` from Appendix B
(`supplimentary_material.tex:311`). -/
noncomputable def windowNorm {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt (L * Lᵀ).trace

theorem windowNorm_def {ι : Type*} [Fintype ι] :
    windowNorm (ι := ι) = fun L ↦ Real.sqrt (L * Lᵀ).trace := by rfl

@[simp]
theorem windowNorm_apply {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ) :
    windowNorm L = Real.sqrt (L * Lᵀ).trace := by rfl

/-- Batch-size schedule `B(L) = B₀ / tr(L Lᵀ)^{κ / 2}` from Algorithm 1
(`supplimentary_material.tex:287`). -/
noncomputable def batchSchedule {ι : Type*} [Fintype ι]
    (B₀ κExp : ℝ) (L : Matrix ι ι ℝ) : ℝ :=
  B₀ / (L * Lᵀ).trace ^ (κExp / 2)

theorem batchSchedule_def {ι : Type*} [Fintype ι] (B₀ κExp : ℝ) :
    batchSchedule (ι := ι) B₀ κExp = fun L ↦ B₀ / (L * Lᵀ).trace ^ (κExp / 2) := by rfl

@[simp]
theorem batchSchedule_apply {ι : Type*} [Fintype ι]
    (B₀ κExp : ℝ) (L : Matrix ι ι ℝ) :
    batchSchedule B₀ κExp L = B₀ / (L * Lᵀ).trace ^ (κExp / 2) := by rfl

/-- Adaptive step size `Δt * (|L̂| / |L|)^{1/2}` from Algorithm 1 line 293. -/
noncomputable def adaptiveStepSqrt {ι : Type*} [Fintype ι]
    (dt : ℝ) (Lhat L : Matrix ι ι ℝ) : ℝ :=
  dt * Real.sqrt (windowNorm Lhat / windowNorm L)

theorem adaptiveStepSqrt_def {ι : Type*} [Fintype ι] (dt : ℝ) :
    adaptiveStepSqrt (ι := ι) dt = fun Lhat L ↦ dt * Real.sqrt (windowNorm Lhat / windowNorm L) :=
  by rfl

@[simp]
theorem adaptiveStepSqrt_apply {ι : Type*} [Fintype ι]
    (dt : ℝ) (Lhat L : Matrix ι ι ℝ) :
    adaptiveStepSqrt dt Lhat L = dt * Real.sqrt (windowNorm Lhat / windowNorm L) := by rfl

/-- Adaptive step size `Δt * (|L̂| / |L|)` from Appendix B prose
(`supplimentary_material.tex:316`). -/
noncomputable def adaptiveStepLin {ι : Type*} [Fintype ι]
    (dt : ℝ) (Lhat L : Matrix ι ι ℝ) : ℝ :=
  dt * (windowNorm Lhat / windowNorm L)

theorem adaptiveStepLin_def {ι : Type*} [Fintype ι] (dt : ℝ) :
    adaptiveStepLin (ι := ι) dt = fun Lhat L ↦ dt * (windowNorm Lhat / windowNorm L) := by rfl

@[simp]
theorem adaptiveStepLin_apply {ι : Type*} [Fintype ι]
    (dt : ℝ) (Lhat L : Matrix ι ι ℝ) :
    adaptiveStepLin dt Lhat L = dt * (windowNorm Lhat / windowNorm L) := by rfl

/-- Window Frobenius norm clamp operator `CLAMP(L)` from Appendix B (`eq: clamp`). -/
noncomputable def clampWindow {ι : Type*} [Fintype ι]
    (wMin wMax : ℝ) (L : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let dSqrt := Real.sqrt (Fintype.card ι : ℝ)
  let r := windowNorm L / dSqrt
  if wMax < r then (wMax * dSqrt / windowNorm L) • L
  else if r < wMin then (wMin * dSqrt / windowNorm L) • L
  else L

theorem clampWindow_def {ι : Type*} [Fintype ι] (wMin wMax : ℝ) :
    clampWindow (ι := ι) wMin wMax = fun L ↦
      let dSqrt := Real.sqrt (Fintype.card ι : ℝ)
      let r := windowNorm L / dSqrt
      if wMax < r then (wMax * dSqrt / windowNorm L) • L
      else if r < wMin then (wMin * dSqrt / windowNorm L) • L
      else L := by rfl

@[simp]
theorem clampWindow_apply {ι : Type*} [Fintype ι]
    (wMin wMax : ℝ) (L : Matrix ι ι ℝ) :
    clampWindow wMin wMax L =
      let dSqrt := Real.sqrt (Fintype.card ι : ℝ)
      let r := windowNorm L / dSqrt
      if wMax < r then (wMax * dSqrt / windowNorm L) • L
      else if r < wMin then (wMin * dSqrt / windowNorm L) • L
      else L := by rfl

end AlgorithmControls

section BenchmarkObjectives

/-- Gaussian test objective `f(x) = κ(M (x - xBar))` from Appendix A.5 (`sec: fGaussian`). -/
noncomputable def gaussianObjective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (xBar x : EuclideanSpace ℝ ι) : ℝ :=
  stdGaussianDensity (EuclideanSpace ℝ ι) (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - xBar))

theorem gaussianObjective_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (xBar : EuclideanSpace ℝ ι) :
    gaussianObjective M xBar = fun x ↦
      stdGaussianDensity (EuclideanSpace ℝ ι) (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - xBar)) := by
  rfl

@[simp]
theorem gaussianObjective_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (xBar x : EuclideanSpace ℝ ι) :
    gaussianObjective M xBar x =
      stdGaussianDensity (EuclideanSpace ℝ ι) (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - xBar)) := by
  rfl

/-- Standard `D`-dimensional Rosenbrock objective from Section 3.2 (`main.tex:333`):
`∑_{i=0}^{D-2} (100 (x_{i+1} - x_i^2)^2 + (1 - x_i)^2)` (with `D - 1` consecutive pairs). -/
def rosenbrock {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ i : Fin (D - 1),
    let idx0 : Fin D := ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le D 1)⟩
    let idx1 : Fin D := ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
    100 * (x idx1 - x idx0 ^ 2) ^ 2 + (1 - x idx0) ^ 2

theorem rosenbrock_def (D : ℕ) :
    rosenbrock (D := D) = fun x ↦ ∑ i : Fin (D - 1),
      let idx0 : Fin D := ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le D 1)⟩
      let idx1 : Fin D := ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
      100 * (x idx1 - x idx0 ^ 2) ^ 2 + (1 - x idx0) ^ 2 := by rfl

@[simp]
theorem rosenbrock_apply {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    rosenbrock x = ∑ i : Fin (D - 1),
      let idx0 : Fin D := ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le D 1)⟩
      let idx1 : Fin D := ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
      100 * (x idx1 - x idx0 ^ 2) ^ 2 + (1 - x idx0) ^ 2 := by rfl

/-- Modified `[0, 1]`-valued Rosenbrock fitness `exp(-β * rosenbrock(x))` from Section 3.2
(`eq: mod_rosen`). -/
noncomputable def modifiedRosenbrock {D : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  Real.exp (-β * rosenbrock x)

theorem modifiedRosenbrock_def (D : ℕ) (β : ℝ) :
    modifiedRosenbrock (D := D) β = fun x ↦ Real.exp (-β * rosenbrock x) := by rfl

@[simp]
theorem modifiedRosenbrock_apply {D : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    modifiedRosenbrock β x = Real.exp (-β * rosenbrock x) := by rfl

/-- Symmetric quadratic fitness `1 - (1 / D) ∑_i x_i^2` from Appendix B.2 (`sec: tradeoff`). -/
noncomputable def symmetricQuadFitness {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  1 - (D : ℝ)⁻¹ * ∑ i : Fin D, (x i) ^ 2

theorem symmetricQuadFitness_def (D : ℕ) :
    symmetricQuadFitness (D := D) = fun x ↦ 1 - (D : ℝ)⁻¹ * ∑ i : Fin D, (x i) ^ 2 := by rfl

@[simp]
theorem symmetricQuadFitness_apply {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    symmetricQuadFitness x = 1 - (D : ℝ)⁻¹ * ∑ i : Fin D, (x i) ^ 2 := by rfl

/-- Skewed piecewise-quadratic fitness `1 - (1 / D) ∑_i (1 + α sign(x_i)) x_i^2`
from Appendix B.2 (`sec: tradeoff`, where the paper takes `α = 0.9`). -/
noncomputable def skewedQuadFitness {D : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  1 - (D : ℝ)⁻¹ * ∑ i : Fin D, (1 + α * (SignType.sign (x i) : ℝ)) * (x i) ^ 2

theorem skewedQuadFitness_def (D : ℕ) (α : ℝ) :
    skewedQuadFitness (D := D) α = fun x ↦
      1 - (D : ℝ)⁻¹ * ∑ i : Fin D, (1 + α * (SignType.sign (x i) : ℝ)) * (x i) ^ 2 := by rfl

@[simp]
theorem skewedQuadFitness_apply {D : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    skewedQuadFitness α x =
      1 - (D : ℝ)⁻¹ * ∑ i : Fin D, (1 + α * (SignType.sign (x i) : ℝ)) * (x i) ^ 2 := by rfl

end BenchmarkObjectives

section CombinatorialSolvers

/-- CIM-CAC amplitude ODE drift `x_i (p - 1 - x_i^2) - e_i ∑_j J_{ij} x_j`
from Appendix C (`eq: CAC1`). -/
def cimCacDriftX {N : Type*} [Fintype N]
    (J : Matrix N N ℝ) (p : ℝ) (x e : N → ℝ) (i : N) : ℝ :=
  x i * (p - 1 - x i ^ 2) - e i * ∑ j : N, J i j * x j

theorem cimCacDriftX_def {N : Type*} [Fintype N] (J : Matrix N N ℝ) (p : ℝ) :
    cimCacDriftX J p = fun x e i ↦ x i * (p - 1 - x i ^ 2) - e i * ∑ j : N, J i j * x j := by
  rfl

@[simp]
theorem cimCacDriftX_apply {N : Type*} [Fintype N]
    (J : Matrix N N ℝ) (p : ℝ) (x e : N → ℝ) (i : N) :
    cimCacDriftX J p x e i = x i * (p - 1 - x i ^ 2) - e i * ∑ j : N, J i j * x j := by rfl

/-- CIM-CAC auxiliary error-variable ODE drift `β e_i (1 - x_i^2)`
from Appendix C (`eq: CAC2` and SAT-CAC `supplimentary_material.tex:504`). -/
def cimCacDriftE {N : Type*} (β : ℝ) (x e : N → ℝ) (i : N) : ℝ :=
  β * e i * (1 - x i ^ 2)

theorem cimCacDriftE_def {N : Type*} (β : ℝ) :
    cimCacDriftE (N := N) β = fun x e i ↦ β * e i * (1 - x i ^ 2) := by rfl

@[simp]
theorem cimCacDriftE_apply {N : Type*} (β : ℝ) (x e : N → ℝ) (i : N) :
    cimCacDriftE β x e i = β * e i * (1 - x i ^ 2) := by rfl

/-- SAT-CAC clause satisfaction product `K_j = ∏_{i ∈ I_j} (1 - C_{ij} x_i) / 2`
from Appendix C (`supplimentary_material.tex:497`), where `I_j = {i | C_{ij} ≠ 0}`. -/
noncomputable def satClauseProduct {N M : Type*} [Fintype N]
    (C : Matrix N M ℝ) (x : N → ℝ) (j : M) : ℝ :=
  ∏ i : N, if C i j = 0 then 1 else (1 - C i j * x i) / 2

theorem satClauseProduct_def {N M : Type*} [Fintype N] (C : Matrix N M ℝ) :
    satClauseProduct C = fun x j ↦
      ∏ i : N, if C i j = 0 then 1 else (1 - C i j * x i) / 2 := by rfl

@[simp]
theorem satClauseProduct_apply {N M : Type*} [Fintype N]
    (C : Matrix N M ℝ) (x : N → ℝ) (j : M) :
    satClauseProduct C x j =
      ∏ i : N, if C i j = 0 then 1 else (1 - C i j * x i) / 2 := by rfl

/-- SAT-CAC clause gradient factor
`K_{ij} = (-C_{ij} / 2) ∏_{k ∈ I_j, k ≠ i} (1 - C_{kj} x_k) / 2`
from Appendix C (`supplimentary_material.tex:497`). -/
noncomputable def satClauseGrad {N M : Type*} [Fintype N] [DecidableEq N]
    (C : Matrix N M ℝ) (x : N → ℝ) (i : N) (j : M) : ℝ :=
  (-C i j / 2) *
    ∏ k : N, if C k j = 0 ∨ k = i then 1 else (1 - C k j * x k) / 2

theorem satClauseGrad_def {N M : Type*} [Fintype N] [DecidableEq N] (C : Matrix N M ℝ) :
    satClauseGrad C = fun x i j ↦
      (-C i j / 2) *
        ∏ k : N, if C k j = 0 ∨ k = i then 1 else (1 - C k j * x k) / 2 := by rfl

@[simp]
theorem satClauseGrad_apply {N M : Type*} [Fintype N] [DecidableEq N]
    (C : Matrix N M ℝ) (x : N → ℝ) (i : N) (j : M) :
    satClauseGrad C x i j =
      (-C i j / 2) *
        ∏ k : N, if C k j = 0 ∨ k = i then 1 else (1 - C k j * x k) / 2 := by rfl

/-- SAT-CAC soft-spin ODE drift `x_i (p - 1 - x_i^2) - e_i ∑_j K_{ij}`
from Appendix C (`supplimentary_material.tex:501`). -/
noncomputable def satCacDriftX {N M : Type*} [Fintype N] [Fintype M] [DecidableEq N]
    (C : Matrix N M ℝ) (p : ℝ) (x e : N → ℝ) (i : N) : ℝ :=
  x i * (p - 1 - x i ^ 2) - e i * ∑ j : M, satClauseGrad C x i j

theorem satCacDriftX_def {N M : Type*} [Fintype N] [Fintype M] [DecidableEq N]
    (C : Matrix N M ℝ) (p : ℝ) :
    satCacDriftX C p = fun x e i ↦
      x i * (p - 1 - x i ^ 2) - e i * ∑ j : M, satClauseGrad C x i j := by rfl

@[simp]
theorem satCacDriftX_apply {N M : Type*} [Fintype N] [Fintype M] [DecidableEq N]
    (C : Matrix N M ℝ) (p : ℝ) (x e : N → ℝ) (i : N) :
    satCacDriftX C p x e i =
      x i * (p - 1 - x i ^ 2) - e i * ∑ j : M, satClauseGrad C x i j := by rfl

/-- SAT-CAC auxiliary error-variable ODE drift `β e_i (1 - x_i^2)`
from Appendix C (`supplimentary_material.tex:504`). -/
def satCacDriftE {N : Type*} (β : ℝ) (x e : N → ℝ) (i : N) : ℝ :=
  cimCacDriftE β x e i

theorem satCacDriftE_def {N : Type*} (β : ℝ) :
    satCacDriftE (N := N) β = cimCacDriftE β := by rfl

@[simp]
theorem satCacDriftE_apply {N : Type*} (β : ℝ) (x e : N → ℝ) (i : N) :
    satCacDriftE β x e i = β * e i * (1 - x i ^ 2) := by rfl

/-- Soft success rate objective `E[exp(-β_E (Ê - E_thresh))]` from Appendix C
(`eq: soft_ps`). -/
noncomputable def softSuccessRate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (βE eThresh : ℝ) (energy : Ω → ℝ) : ℝ :=
  ∫ ω, Real.exp (-βE * (energy ω - eThresh)) ∂μ

theorem softSuccessRate_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (βE eThresh : ℝ) :
    softSuccessRate μ βE eThresh = fun energy ↦
      ∫ ω, Real.exp (-βE * (energy ω - eThresh)) ∂μ := by rfl

@[simp]
theorem softSuccessRate_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (βE eThresh : ℝ) (energy : Ω → ℝ) :
    softSuccessRate μ βE eThresh energy =
      ∫ ω, Real.exp (-βE * (energy ω - eThresh)) ∂μ := by rfl

end CombinatorialSolvers

end

end Papers.arxiv_2405_01731
