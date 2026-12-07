module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Grinfeld, Robin
   J. Knops, Marshall Slemrod, "On singular behaviour in a plane linear elastostatics problem",
   arXiv:2409.07954, https://arxiv.org/abs/2409.07954, DOI:
   https://doi.org/10.1177/10812865241305565. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Notation, Basic Theory, and Plane Linear Elastostatics Preliminaries

This module formalizes in Lean under standard Lean axioms the foundational kinematics, constitutive
relations, equilibrium equations, Airy stress representation, Navier equations, divergence
identities, and strong-ellipticity criteria for compressible nonhomogeneous isotropic plane linear
elastostatics on `ℝ × ℝ`.

## Main declarations

* `Papers.arxiv_2409_07954.basisVec`, `Papers.arxiv_2409_07954.vecComp`,
  `Papers.arxiv_2409_07954.deformationMap`, `Papers.arxiv_2409_07954.partialDeriv`,
  `Papers.arxiv_2409_07954.partialDeriv₁`, `Papers.arxiv_2409_07954.partialDeriv₂`,
  `Papers.arxiv_2409_07954.partialDeriv₂nd`, `Papers.arxiv_2409_07954.planarDiv`:
  Cartesian coordinate frame, deformation/displacement relation, directional partial derivatives,
  iterated partial derivatives with Schwarz symmetry `partialDeriv₂nd_comm`, and planar divergence.
* `Papers.arxiv_2409_07954.linearStrain`, `Papers.arxiv_2409_07954.dilatation`:
  infinitesimal symmetric strain tensor and volumetric dilatation `dilatation_eq_planarDiv`.
* `Papers.arxiv_2409_07954.isotropicStress`,
  `Papers.arxiv_2409_07954.isotropicDisplacementStress`,
  `Papers.arxiv_2409_07954.lameLambdaOfPoisson`, `Papers.arxiv_2409_07954.poissonOfLame`,
  `Papers.arxiv_2409_07954.strainRatioLambda`, `Papers.arxiv_2409_07954.stressRatioLambda`:
  isotropic Hooke constitutive law, Lamé–Poisson conversions, guarded inverse Lamé formulas, and
  parameter-invariance of the ratio `Λ` (`stressRatioLambda_isotropicStress`).
* `Papers.arxiv_2409_07954.stressDiv`, `Papers.arxiv_2409_07954.IsInEquilibrium`,
  `Papers.arxiv_2409_07954.airyStress`, `Papers.arxiv_2409_07954.navierOperator`,
  `Papers.arxiv_2409_07954.homogNavierOperator`:
  zero-body-force equilibrium, angular-momentum and mechanical-power divergence identities, Airy
  stress equilibrium (`isInEquilibrium_airyStress`) and compatibility
  (`airy_compatibility_eq_zero`), and inhomogeneous/homogeneous Navier operators
  (`vecComp_stressDiv_isotropicDisplacementStress`).
* `Papers.arxiv_2409_07954.IsStronglyEllipticAt`,
  `Papers.arxiv_2409_07954.IsStronglyEllipticOn`,
  `Papers.arxiv_2409_07954.strongEllipticity_iff_poisson`:
  strong ellipticity `μ(λ + 2μ) > 0` and its equivalence with `μ ≠ 0 ∧ (ν < 1/2 ∨ 1 < ν)`.

## Source correspondence

* Section 2 (`\label{not}`, lines 120–264 of `main.tex` in `arXiv:2409.07954v2`):
  displacement `u(x) = y(x) - x`, linear strain `(2.1)`, dilatation `δV = e_{ii}`, Hooke's law
  `(2.2)`, Lamé–Poisson relations `(2.3)`–`(2.4)`, inverse Lamé identities `(2.5)`–`(2.8)`,
  `Λ`-invariance `(2.9)`, equilibrium `(2.10)`, Airy stress representation `(2.11)`, inhomogeneous
  and homogeneous Navier equations `(2.12)`–`(2.13)`, and strong ellipticity `(2.14)`–`(2.15)`.
* Also includes the Airy `Λ`-compatibility equation `(5.1)` (`\eqref{airy}`) and the pointwise
  angular-momentum and mechanical-power divergence identities underlying Sections 6.2 and 7.

## Formalization Notes

None in Section 2.
-/

public section
noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2409_07954

/-! ### 1. Coordinates, Deformation, Partial Derivatives, and Planar Divergence -/

/-- Standard Cartesian basis vectors of the plane `ℝ × ℝ`, indexed by `Fin 2` (`0 ↦ (1, 0)` and
`1 ↦ (0, 1)`). -/
def basisVec : Fin 2 → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (0, 1)

@[simp, grind =] theorem basisVec_zero : basisVec 0 = (1, 0) := by rfl

@[simp, grind =] theorem basisVec_one : basisVec 1 = (0, 1) := by rfl

/-- Cartesian component extraction on `ℝ × ℝ` indexed by `Fin 2` (`0 ↦ Prod.fst`,
`1 ↦ Prod.snd`). -/
def vecComp : Fin 2 → ℝ × ℝ → ℝ
  | 0 => Prod.fst
  | 1 => Prod.snd

@[simp, grind =] theorem vecComp_zero : vecComp 0 = Prod.fst := by rfl

@[simp, grind =] theorem vecComp_one : vecComp 1 = Prod.snd := by rfl

theorem vecComp_zero_apply (x : ℝ × ℝ) : vecComp 0 x = x.1 := by rfl

theorem vecComp_one_apply (x : ℝ × ℝ) : vecComp 1 x = x.2 := by rfl

/-- Continuous linear map form of `vecComp`. -/
private def vecCompCLM : Fin 2 → (ℝ × ℝ) →L[ℝ] ℝ
  | 0 => ContinuousLinearMap.fst ℝ ℝ ℝ
  | 1 => ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem coe_vecCompCLM (α : Fin 2) : (vecCompCLM α : ℝ × ℝ → ℝ) = vecComp α := by
  fin_cases α <;> rfl

/-- Two planar vectors are equal if and only if both Cartesian components agree. -/
theorem ext_vecComp {x y : ℝ × ℝ} (h : ∀ α : Fin 2, vecComp α x = vecComp α y) : x = y :=
  Prod.ext (h 0) (h 1)

/-- Decomposition of any planar vector in the standard basis `basisVec`. -/
theorem vec_eq_sum_basisVec (x : ℝ × ℝ) : x.1 • basisVec 0 + x.2 • basisVec 1 = x := by
  ext <;> simp

/-- Component evaluation on standard basis vectors gives the Kronecker delta. -/
@[simp, grind =]
theorem vecComp_basisVec (α β : Fin 2) : vecComp α (basisVec β) = if α = β then 1 else 0 := by
  fin_cases α <;> fin_cases β <;> simp

/-- Smoothness of Cartesian coordinate projections. -/
theorem contDiff_vecComp (α : Fin 2) {n : ℕ∞ω} : ContDiff ℝ n (vecComp α) := by
  rw [← coe_vecCompCLM α]
  exact (vecCompCLM α).contDiff

/-- Smoothness of a Cartesian component of a `C^n` planar map on a set. -/
theorem contDiffOn_vecComp_comp {n : ℕ∞ω} {u : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hu : ContDiffOn ℝ n u U) (α : Fin 2) : ContDiffOn ℝ n (vecComp α ∘ u) U :=
  (contDiff_vecComp α).comp_contDiffOn hu

/-- Smoothness of a Cartesian component of a `C^n` planar map at a point. -/
theorem contDiffAt_vecComp_comp {n : ℕ∞ω} {u : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ}
    (hu : ContDiffAt ℝ n u x) (α : Fin 2) : ContDiffAt ℝ n (vecComp α ∘ u) x :=
  (contDiff_vecComp α).contDiffAt.comp x hu

/-- Differentiability of a Cartesian component of a differentiable planar map at a point. -/
theorem differentiableAt_vecComp_comp {u : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u x) (α : Fin 2) : DifferentiableAt ℝ (vecComp α ∘ u) x := by
  rw [← coe_vecCompCLM α]
  exact (vecCompCLM α).differentiableAt.comp x hu

/-- Deformation map `y(x) = x + u(x)` associated with a planar displacement field `u`. -/
def deformationMap (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  x + u x

theorem deformationMap_def (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    deformationMap u x = x + u x := by rfl

@[simp, grind =] theorem deformationMap_fst (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    (deformationMap u x).1 = x.1 + (u x).1 := by rfl

@[simp, grind =] theorem deformationMap_snd (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    (deformationMap u x).2 = x.2 + (u x).2 := by rfl

/-- Recovering the displacement vector `u(x) = y(x) - x` from the deformation map `y`. -/
@[simp, grind =] theorem displacement_eq_deformationMap_sub (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    deformationMap u x - x = u x :=
  add_sub_cancel_left x (u x)

@[simp, grind =] theorem deformationMap_sub_displacement (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    deformationMap u x - u x = x :=
  add_sub_cancel_right x (u x)

/-- Partial derivative `∂_α f(x)` of a Banach-space-valued function on `ℝ × ℝ` along the `α`-th
Cartesian coordinate axis, defined via the Fréchet derivative applied to `basisVec α`. -/
def partialDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : Fin 2) (f : ℝ × ℝ → F) (x : ℝ × ℝ) : F :=
  fderiv ℝ f x (basisVec α)

theorem partialDeriv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : Fin 2) (f : ℝ × ℝ → F) (x : ℝ × ℝ) :
    partialDeriv α f x = fderiv ℝ f x (basisVec α) := by rfl

/-- First-coordinate partial derivative `∂₁ f(x) = partialDeriv 0 f x`. -/
def partialDeriv₁ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (x : ℝ × ℝ) : F :=
  partialDeriv 0 f x

theorem partialDeriv₁_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (x : ℝ × ℝ) :
    partialDeriv₁ f x = partialDeriv 0 f x := by rfl

@[simp, grind =] theorem partialDeriv₁_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (x : ℝ × ℝ) :
    partialDeriv₁ f x = partialDeriv 0 f x := by rfl

/-- Second-coordinate partial derivative `∂₂ f(x) = partialDeriv 1 f x`. -/
def partialDeriv₂ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (x : ℝ × ℝ) : F :=
  partialDeriv 1 f x

theorem partialDeriv₂_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (x : ℝ × ℝ) :
    partialDeriv₂ f x = partialDeriv 1 f x := by rfl

@[simp, grind =] theorem partialDeriv₂_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) (x : ℝ × ℝ) :
    partialDeriv₂ f x = partialDeriv 1 f x := by rfl

/-- Second-order partial derivative `f_{,αβ}(x) = ∂_β (∂_α f)(x)` following the continuum-mechanics
subscript-comma convention. -/
def partialDeriv₂nd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α β : Fin 2) (f : ℝ × ℝ → F) (x : ℝ × ℝ) : F :=
  partialDeriv β (partialDeriv α f) x

theorem partialDeriv₂nd_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α β : Fin 2) (f : ℝ × ℝ → F) (x : ℝ × ℝ) :
    partialDeriv₂nd α β f x = partialDeriv β (partialDeriv α f) x := by rfl

section PartialDerivCalculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Evaluating `partialDeriv` from a `HasFDerivAt` certificate. -/
theorem partialDeriv_of_hasFDerivAt {f : ℝ × ℝ → F} {f' : (ℝ × ℝ) →L[ℝ] F} {x : ℝ × ℝ}
    (hf : HasFDerivAt f f' x) (α : Fin 2) :
    partialDeriv α f x = f' (basisVec α) := by
  rw [partialDeriv_def, hf.fderiv]

/-- Local congruence of `partialDeriv` under filter-eventual equality at `x`. -/
theorem partialDeriv_congr_of_eventuallyEq {f₁ f₂ : ℝ × ℝ → F} {x : ℝ × ℝ}
    (h : f₁ =ᶠ[𝓝 x] f₂) (α : Fin 2) :
    partialDeriv α f₁ x = partialDeriv α f₂ x := by
  rw [partialDeriv_def, partialDeriv_def, h.fderiv_eq]

/-- Expressing `partialDeriv 0 f x` as a one-variable derivative along the first coordinate when
`f` is Fréchet differentiable at `x`. -/
theorem partialDeriv_zero_eq_deriv {f : ℝ × ℝ → F} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv 0 f x = deriv (fun t ↦ f (t, x.2)) x.1 := by
  have hpath : HasDerivAt (fun t : ℝ ↦ (t, x.2)) (basisVec 0) x.1 :=
    (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
  exact ((hf.hasFDerivAt.comp_hasDerivAt x.1 hpath).deriv).symm

/-- Expressing `partialDeriv 1 f x` as a one-variable derivative along the second coordinate when
`f` is Fréchet differentiable at `x`. -/
theorem partialDeriv_one_eq_deriv {f : ℝ × ℝ → F} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv 1 f x = deriv (fun t ↦ f (x.1, t)) x.2 := by
  have hpath : HasDerivAt (fun t : ℝ ↦ (x.1, t)) (basisVec 1) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
  exact ((hf.hasFDerivAt.comp_hasDerivAt x.2 hpath).deriv).symm

@[simp] theorem partialDeriv_const (α : Fin 2) (c : F) (x : ℝ × ℝ) :
    partialDeriv α (fun _ ↦ c) x = 0 := by
  simp [partialDeriv_def]

@[simp, grind =] theorem partialDeriv_id (α : Fin 2) (x : ℝ × ℝ) :
    partialDeriv α (fun y : ℝ × ℝ ↦ y) x = basisVec α := by
  simp [partialDeriv_def]

@[simp, grind =] theorem partialDeriv_zero_fst (x : ℝ × ℝ) :
    partialDeriv 0 Prod.fst x = 1 :=
  partialDeriv_of_hasFDerivAt (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt 0

@[simp, grind =] theorem partialDeriv_one_fst (x : ℝ × ℝ) :
    partialDeriv 1 Prod.fst x = 0 :=
  partialDeriv_of_hasFDerivAt (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt 1

@[simp, grind =] theorem partialDeriv_zero_snd (x : ℝ × ℝ) :
    partialDeriv 0 Prod.snd x = 0 :=
  partialDeriv_of_hasFDerivAt (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt 0

@[simp, grind =] theorem partialDeriv_one_snd (x : ℝ × ℝ) :
    partialDeriv 1 Prod.snd x = 1 :=
  partialDeriv_of_hasFDerivAt (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt 1

theorem partialDeriv_vecComp (α β : Fin 2) (x : ℝ × ℝ) :
    partialDeriv α (vecComp β) x = if β = α then 1 else 0 := by
  fin_cases α <;> fin_cases β <;> simp

@[simp] theorem partialDeriv_neg (α : Fin 2) (f : ℝ × ℝ → F) (x : ℝ × ℝ) :
    partialDeriv α (fun y ↦ -f y) x = -partialDeriv α f x := by
  change fderiv ℝ (-f) x (basisVec α) = -fderiv ℝ f x (basisVec α)
  rw [fderiv_neg]
  rfl

@[simp] theorem partialDeriv_const_smul (α : Fin 2) (c : ℝ) (f : ℝ × ℝ → F) (x : ℝ × ℝ) :
    partialDeriv α (fun y ↦ c • f y) x = c • partialDeriv α f x := by
  by_cases hc : c = 0
  · subst hc
    simp [partialDeriv_def]
  · by_cases hf : DifferentiableAt ℝ f x
    · change partialDeriv α (c • f) x = c • partialDeriv α f x
      rw [partialDeriv_of_hasFDerivAt (hf.hasFDerivAt.const_smul c) α]
      rfl
    · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c • f y) x := by
        intro hd
        apply hf
        have h : DifferentiableAt ℝ (fun y ↦ c⁻¹ • c • f y) x := hd.const_smul c⁻¹
        have heq : (fun y ↦ c⁻¹ • c • f y) = f := by
          ext y; exact inv_smul_smul₀ hc (f y)
        rwa [heq] at h
      simp [partialDeriv_def, fderiv_zero_of_not_differentiableAt hf,
        fderiv_zero_of_not_differentiableAt hcf]

@[simp] theorem partialDeriv_const_mul (α : Fin 2) (c : ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialDeriv α (fun y ↦ c * f y) x = c * partialDeriv α f x :=
  partialDeriv_const_smul α c f x

theorem partialDeriv_add {f g : ℝ × ℝ → F} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (α : Fin 2) :
    partialDeriv α (fun y ↦ f y + g y) x = partialDeriv α f x + partialDeriv α g x := by
  change partialDeriv α (f + g) x = partialDeriv α f x + partialDeriv α g x
  rw [partialDeriv_of_hasFDerivAt (hf.hasFDerivAt.add hg.hasFDerivAt) α]
  rfl

theorem partialDeriv_sub {f g : ℝ × ℝ → F} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (α : Fin 2) :
    partialDeriv α (fun y ↦ f y - g y) x = partialDeriv α f x - partialDeriv α g x := by
  change partialDeriv α (f - g) x = partialDeriv α f x - partialDeriv α g x
  rw [partialDeriv_of_hasFDerivAt (hf.hasFDerivAt.sub hg.hasFDerivAt) α]
  rfl

theorem partialDeriv_mul {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (α : Fin 2) :
    partialDeriv α (fun y ↦ f y * g y) x =
      partialDeriv α f x * g x + f x * partialDeriv α g x := by
  change partialDeriv α (f * g) x = partialDeriv α f x * g x + f x * partialDeriv α g x
  rw [partialDeriv_of_hasFDerivAt (hf.hasFDerivAt.mul hg.hasFDerivAt) α]
  change f x * partialDeriv α g x + g x * partialDeriv α f x = _
  ring

theorem partialDeriv_div {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) (α : Fin 2) :
    partialDeriv α (fun y ↦ f y / g y) x =
      (partialDeriv α f x * g x - f x * partialDeriv α g x) / g x ^ 2 := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (g x)⁻¹ (g x)⁻¹).comp (fderiv ℝ g x)) x :=
    (hasFDerivAt_inv' hg0).comp x hg.hasFDerivAt
  have hdiv := partialDeriv_of_hasFDerivAt (hf.hasFDerivAt.mul hinv) α
  have hfun : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ := by
    ext y; exact div_eq_mul_inv (f y) (g y)
  rw [hfun]
  change partialDeriv α (f * fun y ↦ (g y)⁻¹) x = _
  rw [hdiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul, ← partialDeriv_def]
  field_simp [hg0]
  ring

theorem partialDeriv_pow {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (n : ℕ) (α : Fin 2) :
    partialDeriv α (fun y ↦ f y ^ n) x = (n : ℝ) * f x ^ (n - 1) * partialDeriv α f x := by
  have h := partialDeriv_of_hasFDerivAt (hf.hasFDerivAt.pow n) α
  simpa [mul_comm, mul_left_comm, mul_assoc, ← partialDeriv_def] using h

/-- Scalar chain rule for `partialDeriv` of `g ∘ f` with `f : ℝ × ℝ → ℝ` and `g : ℝ → F`. -/
theorem partialDeriv_comp_real {g : ℝ → F} {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) (α : Fin 2) :
    partialDeriv α (g ∘ f) x = partialDeriv α f x • deriv g (f x) := by
  have h := partialDeriv_of_hasFDerivAt (hg.hasDerivAt.hasFDerivAt.comp x hf.hasFDerivAt) α
  simpa [← partialDeriv_def] using h

/-- Planar chain rule for `partialDeriv` of `g ∘ Φ` with `Φ : ℝ × ℝ → ℝ × ℝ`. -/
theorem partialDeriv_comp_planar {g : ℝ × ℝ → F} {Φ : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) (α : Fin 2) :
    partialDeriv α (g ∘ Φ) x =
      partialDeriv α (Prod.fst ∘ Φ) x • partialDeriv 0 g (Φ x) +
        partialDeriv α (Prod.snd ∘ Φ) x • partialDeriv 1 g (Φ x) := by
  have hcomp := partialDeriv_of_hasFDerivAt (hg.hasFDerivAt.comp x hΦ.hasFDerivAt) α
  have hfst : partialDeriv α (Prod.fst ∘ Φ) x = (fderiv ℝ Φ x (basisVec α)).1 :=
    partialDeriv_of_hasFDerivAt
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp x hΦ.hasFDerivAt) α
  have hsnd : partialDeriv α (Prod.snd ∘ Φ) x = (fderiv ℝ Φ x (basisVec α)).2 :=
    partialDeriv_of_hasFDerivAt
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp x hΦ.hasFDerivAt) α
  rw [hcomp, ContinuousLinearMap.comp_apply, hfst, hsnd]
  conv_lhs => rw [← vec_eq_sum_basisVec (fderiv ℝ Φ x (basisVec α))]
  rw [map_add, map_smul, map_smul, partialDeriv_def, partialDeriv_def]

/-- Commutation of `partialDeriv` with Cartesian coordinate extraction `vecComp`. -/
theorem partialDeriv_vecComp_comp {u : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u x) (α i : Fin 2) :
    partialDeriv α (vecComp i ∘ u) x = vecComp i (partialDeriv α u x) := by
  rw [← coe_vecCompCLM i]
  exact partialDeriv_of_hasFDerivAt ((vecCompCLM i).hasFDerivAt.comp x hu.hasFDerivAt) α

/-- Smoothness of `partialDeriv α f` globally for `C^n` maps when `m + 1 ≤ n`. -/
theorem contDiff_partialDeriv {n m : ℕ∞ω} {f : ℝ × ℝ → F}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (α : Fin 2) :
    ContDiff ℝ m (partialDeriv α f) :=
  (ContinuousLinearMap.apply ℝ F (basisVec α)).contDiff.comp (hf.fderiv_right hmn)

/-- Smoothness of `partialDeriv α f` at a point for `C^n` germs when `m + 1 ≤ n`. -/
theorem contDiffAt_partialDeriv {n m : ℕ∞ω} {f : ℝ × ℝ → F} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ n f x) (hmn : m + 1 ≤ n) (α : Fin 2) :
    ContDiffAt ℝ m (partialDeriv α f) x :=
  (ContinuousLinearMap.apply ℝ F (basisVec α)).contDiff.contDiffAt.comp x (hf.fderiv_right hmn)

/-- Smoothness of `partialDeriv α f` on an open set `U` for `C^n` maps when `m + 1 ≤ n`. -/
theorem contDiffOn_partialDeriv_of_isOpen {n m : ℕ∞ω} {f : ℝ × ℝ → F} {U : Set (ℝ × ℝ)}
    (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) (hmn : m + 1 ≤ n) (α : Fin 2) :
    ContDiffOn ℝ m (partialDeriv α f) U :=
  (ContinuousLinearMap.apply ℝ F (basisVec α)).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hU hmn)

/-- Schwarz symmetry of second-order partial derivatives `f_{,αβ}(x) = f_{,βα}(x)` for any map
`f` that is `C^2` at `x`. -/
theorem partialDeriv₂nd_symm {f : ℝ × ℝ → F} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f x) (α β : Fin 2) :
    partialDeriv₂nd α β f x = partialDeriv₂nd β α f x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heval : ∀ γ δ : Fin 2,
      partialDeriv₂nd γ δ f x = fderiv ℝ (fderiv ℝ f) x (basisVec δ) (basisVec γ) := by
    intro γ δ
    have hcomp : HasFDerivAt (partialDeriv γ f)
        ((ContinuousLinearMap.apply ℝ F (basisVec γ)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ F (basisVec γ)).hasFDerivAt.comp x hdiff.hasFDerivAt
    simpa [partialDeriv₂nd_def] using partialDeriv_of_hasFDerivAt hcomp δ
  rw [heval α β, heval β α]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (basisVec β) (basisVec α)

/-- Schwarz symmetry `f_{,12}(x) = f_{,21}(x)` of mixed second-order partial derivatives for any
map `f` that is `C^2` at `x`. -/
theorem partialDeriv₂nd_comm {f : ℝ × ℝ → F} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    partialDeriv₂nd 0 1 f x = partialDeriv₂nd 1 0 f x :=
  partialDeriv₂nd_symm hf 0 1

end PartialDerivCalculus

/-- Planar divergence `∂₁ X₁(x) + ∂₂ X₂(x)` of a vector field `X : ℝ × ℝ → ℝ × ℝ`. -/
def planarDiv (X : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  partialDeriv 0 (Prod.fst ∘ X) x + partialDeriv 1 (Prod.snd ∘ X) x

theorem planarDiv_def (X : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    planarDiv X x = partialDeriv 0 (Prod.fst ∘ X) x + partialDeriv 1 (Prod.snd ∘ X) x := by rfl

theorem planarDiv_add {X Y : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ}
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    planarDiv (fun y ↦ X y + Y y) x = planarDiv X x + planarDiv Y x := by
  have hX1 : DifferentiableAt ℝ (Prod.fst ∘ X) x := differentiableAt_vecComp_comp hX 0
  have hX2 : DifferentiableAt ℝ (Prod.snd ∘ X) x := differentiableAt_vecComp_comp hX 1
  have hY1 : DifferentiableAt ℝ (Prod.fst ∘ Y) x := differentiableAt_vecComp_comp hY 0
  have hY2 : DifferentiableAt ℝ (Prod.snd ∘ Y) x := differentiableAt_vecComp_comp hY 1
  simp only [planarDiv_def]
  change partialDeriv 0 (fun y ↦ (Prod.fst ∘ X) y + (Prod.fst ∘ Y) y) x +
      partialDeriv 1 (fun y ↦ (Prod.snd ∘ X) y + (Prod.snd ∘ Y) y) x = _
  rw [partialDeriv_add hX1 hY1 0, partialDeriv_add hX2 hY2 1]
  ring

/-! ### 2. Infinitesimal Linear Strain Tensor and Volumetric Dilatation -/

/-- Infinitesimal planar strain tensor `e_{ij}(x) = (u_{i,j}(x) + u_{j,i}(x)) / 2` associated with
a displacement field `u : ℝ × ℝ → ℝ × ℝ`. -/
def linearStrain (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (partialDeriv j (vecComp i ∘ u) x + partialDeriv i (vecComp j ∘ u) x) / 2

theorem linearStrain_apply (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) (i j : Fin 2) :
    linearStrain u x i j =
      (partialDeriv j (vecComp i ∘ u) x + partialDeriv i (vecComp j ∘ u) x) / 2 := by rfl

@[simp, grind =] theorem linearStrain_zero_zero (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    linearStrain u x 0 0 = partialDeriv 0 (Prod.fst ∘ u) x := by
  simp [linearStrain_apply]

@[simp, grind =] theorem linearStrain_zero_one (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    linearStrain u x 0 1 =
      (partialDeriv 1 (Prod.fst ∘ u) x + partialDeriv 0 (Prod.snd ∘ u) x) / 2 := by rfl

@[simp, grind =] theorem linearStrain_one_zero (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    linearStrain u x 1 0 =
      (partialDeriv 1 (Prod.fst ∘ u) x + partialDeriv 0 (Prod.snd ∘ u) x) / 2 := by
  simp [linearStrain_apply, add_comm]

@[simp, grind =] theorem linearStrain_one_one (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    linearStrain u x 1 1 = partialDeriv 1 (Prod.snd ∘ u) x := by
  simp [linearStrain_apply]

theorem linearStrain_symm (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) (i j : Fin 2) :
    linearStrain u x i j = linearStrain u x j i := by
  simp [linearStrain_apply, add_comm]

/-- The infinitesimal strain tensor `linearStrain u x` is symmetric. -/
theorem linearStrain_isSymm (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    (linearStrain u x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ linearStrain_symm u x j i

/-- Infinitesimal areal/volumetric dilatation `δV(x) = e_{11}(x) + e_{22}(x)` of a planar
displacement field `u`. -/
def dilatation (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  linearStrain u x 0 0 + linearStrain u x 1 1

theorem dilatation_def (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    dilatation u x = linearStrain u x 0 0 + linearStrain u x 1 1 := by rfl

/-- The dilatation `e_{11} + e_{22}` coincides with the planar divergence `u_{1,1} + u_{2,2}`. -/
@[simp, grind =] theorem dilatation_eq_planarDiv (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    dilatation u x = planarDiv u x := by
  rw [dilatation_def, planarDiv_def]
  simp

/-- The dilatation equals the matrix trace of `linearStrain u x`. -/
theorem dilatation_eq_trace (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    dilatation u x = Matrix.trace (linearStrain u x) := by
  rw [dilatation_def]
  simp [Matrix.trace, Fin.sum_univ_two]

/-! ### 3. Isotropic Hooke Law, Poisson's Ratio, Inverse Lamé Relations, and `Λ`-Invariance -/

/-- Isotropic planar Hooke constitutive law `σ_{αβ} = λ (e_{11} + e_{22}) δ_{αβ} + 2 μ e_{αβ}`
with spatially varying Lamé parameters `lam` and `mu`. -/
def isotropicStress (lam mu : ℝ × ℝ → ℝ) (e : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (x : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦ lam x * (e x 0 0 + e x 1 1) * (if α = β then 1 else 0) + 2 * mu x * e x α β

theorem isotropicStress_apply (lam mu : ℝ × ℝ → ℝ) (e : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (x : ℝ × ℝ) (α β : Fin 2) :
    isotropicStress lam mu e x α β =
      lam x * (e x 0 0 + e x 1 1) * (if α = β then 1 else 0) + 2 * mu x * e x α β := by rfl

@[simp, grind =]
theorem isotropicStress_zero_zero (lam mu : ℝ × ℝ → ℝ) (e : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (x : ℝ × ℝ) :
    isotropicStress lam mu e x 0 0 = lam x * (e x 0 0 + e x 1 1) + 2 * mu x * e x 0 0 := by
  simp [isotropicStress_apply]

@[simp, grind =]
theorem isotropicStress_zero_one (lam mu : ℝ × ℝ → ℝ) (e : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (x : ℝ × ℝ) :
    isotropicStress lam mu e x 0 1 = 2 * mu x * e x 0 1 := by
  simp [isotropicStress_apply]

@[simp, grind =]
theorem isotropicStress_one_zero (lam mu : ℝ × ℝ → ℝ) (e : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (x : ℝ × ℝ) :
    isotropicStress lam mu e x 1 0 = 2 * mu x * e x 1 0 := by
  simp [isotropicStress_apply]

@[simp, grind =]
theorem isotropicStress_one_one (lam mu : ℝ × ℝ → ℝ) (e : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (x : ℝ × ℝ) :
    isotropicStress lam mu e x 1 1 = lam x * (e x 0 0 + e x 1 1) + 2 * mu x * e x 1 1 := by
  simp [isotropicStress_apply]

/-- Symmetry of the isotropic stress tensor whenever the strain tensor is symmetric. -/
theorem isotropicStress_isSymm {lam mu : ℝ × ℝ → ℝ} {e : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {x : ℝ × ℝ} (he : (e x).IsSymm) :
    (isotropicStress lam mu e x).IsSymm := by
  refine Matrix.IsSymm.ext fun α β ↦ ?_
  fin_cases α <;> fin_cases β
  · rfl
  · change isotropicStress lam mu e x 1 0 = isotropicStress lam mu e x 0 1
    rw [isotropicStress_one_zero, isotropicStress_zero_one, he.apply 0 1]
  · change isotropicStress lam mu e x 0 1 = isotropicStress lam mu e x 1 0
    rw [isotropicStress_zero_one, isotropicStress_one_zero, he.apply 0 1]
  · rfl

/-- Isotropic stress tensor generated directly by a displacement field `u` via `linearStrain u`. -/
def isotropicDisplacementStress (lam mu : ℝ × ℝ → ℝ)
    (u : ℝ × ℝ → ℝ × ℝ) : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  isotropicStress lam mu (linearStrain u)

theorem isotropicDisplacementStress_def (lam mu : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ) :
    isotropicDisplacementStress lam mu u = isotropicStress lam mu (linearStrain u) := by rfl

@[simp, grind =] theorem isotropicDisplacementStress_apply (lam mu : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ)
    (x : ℝ × ℝ) :
    isotropicDisplacementStress lam mu u x = isotropicStress lam mu (linearStrain u) x := by rfl

theorem isotropicDisplacementStress_isSymm (lam mu : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ)
    (x : ℝ × ℝ) :
    (isotropicDisplacementStress lam mu u x).IsSymm :=
  isotropicStress_isSymm (linearStrain_isSymm u x)

/-- First Lamé parameter `λ = 2 μ ν / (1 - 2 ν)` expressed in terms of shear modulus `μ` and
Poisson's ratio `ν` for compressible isotropic elasticity (`ν ≠ 1 / 2`). -/
def lameLambdaOfPoisson (mu nu : ℝ) : ℝ :=
  2 * mu * nu / (1 - 2 * nu)

theorem lameLambdaOfPoisson_def (mu nu : ℝ) :
    lameLambdaOfPoisson mu nu = 2 * mu * nu / (1 - 2 * nu) := by rfl

/-- Poisson's ratio `ν = λ / (2 (λ + μ))` expressed in terms of the Lamé parameters `λ` and `μ`. -/
def poissonOfLame (lam mu : ℝ) : ℝ :=
  lam / (2 * (lam + mu))

theorem poissonOfLame_def (lam mu : ℝ) :
    poissonOfLame lam mu = lam / (2 * (lam + mu)) := by rfl

/-- Double Poisson's ratio satisfies `2 ν = λ / (λ + μ)` when `λ + μ ≠ 0`. -/
theorem two_mul_poissonOfLame {lam mu : ℝ} (hsum : lam + mu ≠ 0) :
    2 * poissonOfLame lam mu = lam / (lam + mu) := by
  rw [eq_div_iff hsum, poissonOfLame_def]
  field_simp [hsum]

private theorem one_sub_two_mul_ne_zero {nu : ℝ} (hnu : nu ≠ 1 / 2) : 1 - 2 * nu ≠ 0 := by
  intro h
  apply hnu
  linarith

/-- Sum `λ + μ = μ / (1 - 2 ν)` when `λ = 2 μ ν / (1 - 2 ν)` and `ν ≠ 1 / 2`. -/
theorem lameLambdaOfPoisson_add_mu (mu : ℝ) {nu : ℝ} (hnu : nu ≠ 1 / 2) :
    lameLambdaOfPoisson mu nu + mu = mu / (1 - 2 * nu) := by
  have hden : 1 - 2 * nu ≠ 0 := one_sub_two_mul_ne_zero hnu
  rw [lameLambdaOfPoisson_def]
  field_simp [hden]
  ring

/-- Longitudinal modulus `λ + 2 μ = 2 μ (1 - ν) / (1 - 2 ν)` when `λ = 2 μ ν / (1 - 2 ν)` and
`ν ≠ 1 / 2`. -/
theorem lameLambdaOfPoisson_add_two_mu (mu : ℝ) {nu : ℝ} (hnu : nu ≠ 1 / 2) :
    lameLambdaOfPoisson mu nu + 2 * mu = 2 * mu * (1 - nu) / (1 - 2 * nu) := by
  have hden : 1 - 2 * nu ≠ 0 := one_sub_two_mul_ne_zero hnu
  rw [lameLambdaOfPoisson_def]
  field_simp [hden]
  ring

/-- Nonvanishing of `λ + μ` whenever `μ ≠ 0` and `ν ≠ 1 / 2`. -/
theorem lameLambdaOfPoisson_add_mu_ne_zero {mu nu : ℝ} (hmu : mu ≠ 0) (hnu : nu ≠ 1 / 2) :
    lameLambdaOfPoisson mu nu + mu ≠ 0 := by
  rw [lameLambdaOfPoisson_add_mu mu hnu]
  exact div_ne_zero hmu (one_sub_two_mul_ne_zero hnu)

/-- Round-trip recovery of Poisson's ratio `ν` from `lameLambdaOfPoisson mu nu` when `μ ≠ 0` and
`ν ≠ 1 / 2`. -/
theorem poissonOfLame_lameLambdaOfPoisson {mu nu : ℝ} (hmu : mu ≠ 0) (hnu : nu ≠ 1 / 2) :
    poissonOfLame (lameLambdaOfPoisson mu nu) mu = nu := by
  have hden : 1 - 2 * nu ≠ 0 := one_sub_two_mul_ne_zero hnu
  rw [poissonOfLame_def, lameLambdaOfPoisson_add_mu mu hnu, lameLambdaOfPoisson_def]
  field_simp [hmu, hden]

/-- Compressibility `ν ≠ 1 / 2` for `poissonOfLame lam mu` whenever `μ ≠ 0` and `λ + μ ≠ 0`. -/
theorem poissonOfLame_ne_half {lam mu : ℝ} (hmu : mu ≠ 0) (hsum : lam + mu ≠ 0) :
    poissonOfLame lam mu ≠ 1 / 2 := by
  intro h
  have h2 : 2 * poissonOfLame lam mu = 1 := by linarith
  rw [two_mul_poissonOfLame hsum, div_eq_one_iff_eq hsum] at h2
  exact hmu (by linarith)

/-- Round-trip recovery of `λ` from `poissonOfLame lam mu` whenever `μ ≠ 0` and `λ + μ ≠ 0`. -/
theorem lameLambdaOfPoisson_poissonOfLame {lam mu : ℝ} (hmu : mu ≠ 0) (hsum : lam + mu ≠ 0) :
    lameLambdaOfPoisson mu (poissonOfLame lam mu) = lam := by
  have hden : 1 - 2 * poissonOfLame lam mu ≠ 0 :=
    one_sub_two_mul_ne_zero (poissonOfLame_ne_half hmu hsum)
  rw [lameLambdaOfPoisson_def, poissonOfLame_def]
  field_simp [hmu, hsum, hden]
  ring

/-- Equivalence of the two Lamé–Poisson relations `λ = 2 μ ν / (1 - 2 ν)` and `2 ν = λ / (λ + μ)`
under `μ ≠ 0` and `ν ≠ 1 / 2`. -/
theorem lam_eq_lameLambdaOfPoisson_iff {lam mu nu : ℝ} (hmu : mu ≠ 0) (hnu : nu ≠ 1 / 2) :
    lam = lameLambdaOfPoisson mu nu ↔ lam + mu ≠ 0 ∧ 2 * nu = lam / (lam + mu) := by
  constructor
  · rintro rfl
    have hsum := lameLambdaOfPoisson_add_mu_ne_zero hmu hnu
    refine ⟨hsum, ?_⟩
    rw [← two_mul_poissonOfLame hsum, poissonOfLame_lameLambdaOfPoisson hmu hnu]
  · rintro ⟨hsum, h2nu⟩
    have hnu_eq : poissonOfLame lam mu = nu := by
      have h2 := two_mul_poissonOfLame hsum
      linarith
    rw [← hnu_eq, lameLambdaOfPoisson_poissonOfLame hmu hsum]

/-- Inverse shear-modulus formula `2 μ = σ_{12} / e_{12}` when `e_{12} ≠ 0`. -/
theorem two_mul_mu_eq_div_shear {lam mu : ℝ × ℝ → ℝ} {e : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {x : ℝ × ℝ} (h : e x 0 1 ≠ 0) :
    2 * mu x = isotropicStress lam mu e x 0 1 / e x 0 1 := by
  simp [h]

/-- Normal-stress difference formula `2 μ = (σ_{11} - σ_{22}) / (e_{11} - e_{22})` when
`e_{11} - e_{22} ≠ 0`. -/
theorem two_mul_mu_eq_sub_div_sub {lam mu : ℝ × ℝ → ℝ} {e : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {x : ℝ × ℝ} (h : e x 0 0 - e x 1 1 ≠ 0) :
    2 * mu x =
      (isotropicStress lam mu e x 0 0 - isotropicStress lam mu e x 1 1) /
        (e x 0 0 - e x 1 1) := by
  simp only [isotropicStress_zero_zero, isotropicStress_one_one]
  have hnum :
      lam x * (e x 0 0 + e x 1 1) + 2 * mu x * e x 0 0 -
          (lam x * (e x 0 0 + e x 1 1) + 2 * mu x * e x 1 1) =
        2 * mu x * (e x 0 0 - e x 1 1) := by ring
  rw [hnum, mul_div_cancel_right₀ _ h]

/-- Planar bulk-modulus formula `2 (λ + μ) = (σ_{11} + σ_{22}) / (e_{11} + e_{22})` when
`e_{11} + e_{22} ≠ 0`. -/
theorem two_mul_lam_add_mu_eq {lam mu : ℝ × ℝ → ℝ} {e : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {x : ℝ × ℝ} (h : e x 0 0 + e x 1 1 ≠ 0) :
    2 * (lam x + mu x) =
      (isotropicStress lam mu e x 0 0 + isotropicStress lam mu e x 1 1) /
        (e x 0 0 + e x 1 1) := by
  simp only [isotropicStress_zero_zero, isotropicStress_one_one]
  have hnum :
      lam x * (e x 0 0 + e x 1 1) + 2 * mu x * e x 0 0 +
          (lam x * (e x 0 0 + e x 1 1) + 2 * mu x * e x 1 1) =
        2 * (lam x + mu x) * (e x 0 0 + e x 1 1) := by ring
  rw [hnum, mul_div_cancel_right₀ _ h]

/-- Longitudinal-modulus formula `λ + 2 μ = (σ_{11} e_{11} - σ_{22} e_{22}) / (e_{11}^2 - e_{22}^2)`
when `e_{11}^2 - e_{22}^2 ≠ 0`. -/
theorem lam_add_two_mu_eq {lam mu : ℝ × ℝ → ℝ} {e : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {x : ℝ × ℝ} (h : e x 0 0 ^ 2 - e x 1 1 ^ 2 ≠ 0) :
    lam x + 2 * mu x =
      (isotropicStress lam mu e x 0 0 * e x 0 0 - isotropicStress lam mu e x 1 1 * e x 1 1) /
        (e x 0 0 ^ 2 - e x 1 1 ^ 2) := by
  simp only [isotropicStress_zero_zero, isotropicStress_one_one]
  have hnum :
      (lam x * (e x 0 0 + e x 1 1) + 2 * mu x * e x 0 0) * e x 0 0 -
          (lam x * (e x 0 0 + e x 1 1) + 2 * mu x * e x 1 1) * e x 1 1 =
        (lam x + 2 * mu x) * (e x 0 0 ^ 2 - e x 1 1 ^ 2) := by ring
  rw [hnum, mul_div_cancel_right₀ _ h]

/-- Inverse first-Lamé-parameter formula
`λ = (σ_{22} e_{11} - σ_{11} e_{22}) / (e_{11}^2 - e_{22}^2)` when `e_{11}^2 - e_{22}^2 ≠ 0`. -/
theorem lam_eq_of_isotropicStress {lam mu : ℝ × ℝ → ℝ} {e : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {x : ℝ × ℝ} (h : e x 0 0 ^ 2 - e x 1 1 ^ 2 ≠ 0) :
    lam x =
      (isotropicStress lam mu e x 1 1 * e x 0 0 - isotropicStress lam mu e x 0 0 * e x 1 1) /
        (e x 0 0 ^ 2 - e x 1 1 ^ 2) := by
  simp only [isotropicStress_zero_zero, isotropicStress_one_one]
  have hnum :
      (lam x * (e x 0 0 + e x 1 1) + 2 * mu x * e x 1 1) * e x 0 0 -
          (lam x * (e x 0 0 + e x 1 1) + 2 * mu x * e x 0 0) * e x 1 1 =
        lam x * (e x 0 0 ^ 2 - e x 1 1 ^ 2) := by ring
  rw [hnum, mul_div_cancel_right₀ _ h]

/-- Converse semi-inverse Hooke reconstruction: if symmetric `σ` and symmetric `e` satisfy the
cross-multiplied `Λ`-compatibility `(σ_{11} - σ_{22}) e_{12} = σ_{12} (e_{11} - e_{22})` and
`lam, mu` are given by the inverse Lamé formulas, then `isotropicStress lam mu e x = σ x`. -/
theorem isotropicStress_eq_of_lame_formulas {lam mu : ℝ × ℝ → ℝ}
    {e σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ × ℝ}
    (he_symm : (e x).IsSymm) (hσ_symm : (σ x).IsSymm)
    (he01 : e x 0 1 ≠ 0) (he_sq : e x 0 0 ^ 2 - e x 1 1 ^ 2 ≠ 0)
    (hcompat : (σ x 0 0 - σ x 1 1) * e x 0 1 = σ x 0 1 * (e x 0 0 - e x 1 1))
    (hmu : mu x = σ x 0 1 / (2 * e x 0 1))
    (hlam : lam x = (σ x 1 1 * e x 0 0 - σ x 0 0 * e x 1 1) / (e x 0 0 ^ 2 - e x 1 1 ^ 2)) :
    isotropicStress lam mu e x = σ x := by
  ext α β
  fin_cases α <;> fin_cases β
  · change isotropicStress lam mu e x 0 0 = σ x 0 0
    rw [isotropicStress_zero_zero, hlam, hmu]
    field_simp [he01, he_sq]
    linear_combination -e x 0 0 * (e x 0 0 + e x 1 1) * hcompat
  · change isotropicStress lam mu e x 0 1 = σ x 0 1
    rw [isotropicStress_zero_one, hmu]
    field_simp [he01]
  · change isotropicStress lam mu e x 1 0 = σ x 1 0
    rw [isotropicStress_one_zero, hmu, he_symm.apply 0 1, hσ_symm.apply 0 1]
    field_simp [he01]
  · change isotropicStress lam mu e x 1 1 = σ x 1 1
    rw [isotropicStress_one_one, hlam, hmu]
    field_simp [he01, he_sq]
    linear_combination -e x 1 1 * (e x 0 0 + e x 1 1) * hcompat

/-- Strain normal-to-shear ratio `Λ_e(x) = (e_{11}(x) - e_{22}(x)) / e_{12}(x)`. -/
def strainRatioLambda (e : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) : ℝ :=
  (e x 0 0 - e x 1 1) / e x 0 1

theorem strainRatioLambda_def (e : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) :
    strainRatioLambda e x = (e x 0 0 - e x 1 1) / e x 0 1 := by rfl

/-- Stress normal-to-shear ratio `Λ_σ(x) = (σ_{11}(x) - σ_{22}(x)) / σ_{12}(x)`. -/
def stressRatioLambda (σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) : ℝ :=
  (σ x 0 0 - σ x 1 1) / σ x 0 1

theorem stressRatioLambda_def (σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) :
    stressRatioLambda σ x = (σ x 0 0 - σ x 1 1) / σ x 0 1 := by rfl

/-- Parameter-invariance of `Λ`: for any isotropic elastic body (homogeneous or nonhomogeneous)
with `μ(x) ≠ 0` and `e_{12}(x) ≠ 0`, the stress ratio `(σ_{11} - σ_{22}) / σ_{12}` equals the
strain ratio `(e_{11} - e_{22}) / e_{12}`, explicitly independent of `λ` and `μ`. -/
theorem stressRatioLambda_isotropicStress (lam mu : ℝ × ℝ → ℝ)
    {e : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ × ℝ}
    (hmu : mu x ≠ 0) (he : e x 0 1 ≠ 0) :
    stressRatioLambda (isotropicStress lam mu e) x = strainRatioLambda e x := by
  simp only [stressRatioLambda_def, strainRatioLambda_def, isotropicStress_zero_zero,
    isotropicStress_one_one, isotropicStress_zero_one]
  have h2mu : 2 * mu x ≠ 0 := mul_ne_zero two_ne_zero hmu
  field_simp [h2mu, he]
  ring

/-- Explicit Lamé-parameter independence of `stressRatioLambda (isotropicStress lam mu e) x` across
any two pairs of Lamé fields `(lam₁, mu₁)` and `(lam₂, mu₂)` with nonvanishing shear moduli. -/
theorem stressRatioLambda_isotropicStress_indep (lam₁ mu₁ lam₂ mu₂ : ℝ × ℝ → ℝ)
    {e : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ × ℝ}
    (hmu₁ : mu₁ x ≠ 0) (hmu₂ : mu₂ x ≠ 0) (he : e x 0 1 ≠ 0) :
    stressRatioLambda (isotropicStress lam₁ mu₁ e) x =
      stressRatioLambda (isotropicStress lam₂ mu₂ e) x := by
  rw [stressRatioLambda_isotropicStress lam₁ mu₁ hmu₁ he,
    stressRatioLambda_isotropicStress lam₂ mu₂ hmu₂ he]

/-! ### 4. Stress Equilibrium, Divergence Identities, Airy Stress, and Navier Equations -/

/-- Row-wise divergence `(σ_{11,1} + σ_{12,2}, σ_{21,1} + σ_{22,2})` of a planar stress tensor
field `σ`. -/
def stressDiv (σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (partialDeriv 0 (fun y ↦ σ y 0 0) x + partialDeriv 1 (fun y ↦ σ y 0 1) x,
   partialDeriv 0 (fun y ↦ σ y 1 0) x + partialDeriv 1 (fun y ↦ σ y 1 1) x)

theorem stressDiv_def (σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) :
    stressDiv σ x =
      (partialDeriv 0 (fun y ↦ σ y 0 0) x + partialDeriv 1 (fun y ↦ σ y 0 1) x,
       partialDeriv 0 (fun y ↦ σ y 1 0) x + partialDeriv 1 (fun y ↦ σ y 1 1) x) := by rfl

@[simp, grind =] theorem stressDiv_fst (σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) :
    (stressDiv σ x).1 =
      partialDeriv 0 (fun y ↦ σ y 0 0) x + partialDeriv 1 (fun y ↦ σ y 0 1) x := by rfl

@[simp, grind =] theorem stressDiv_snd (σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) :
    (stressDiv σ x).2 =
      partialDeriv 0 (fun y ↦ σ y 1 0) x + partialDeriv 1 (fun y ↦ σ y 1 1) x := by rfl

theorem vecComp_stressDiv (σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) (α : Fin 2) :
    vecComp α (stressDiv σ x) =
      partialDeriv 0 (fun y ↦ σ y α 0) x + partialDeriv 1 (fun y ↦ σ y α 1) x := by
  fin_cases α <;> rfl

/-- Elastostatic equilibrium under zero body force on a planar region `U`: `stressDiv σ x = (0, 0)`
for every `x ∈ U`. -/
def IsInEquilibrium (σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ x ∈ U, stressDiv σ x = (0, 0)

theorem isInEquilibrium_def (σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (U : Set (ℝ × ℝ)) :
    IsInEquilibrium σ U ↔ ∀ x ∈ U, stressDiv σ x = (0, 0) := by rfl

@[simp, grind =]
theorem isInEquilibrium_iff (σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (U : Set (ℝ × ℝ)) :
    IsInEquilibrium σ U ↔ ∀ x ∈ U, stressDiv σ x = (0, 0) := by rfl

/-- Pointwise divergence of the angular-momentum flux vector field
`(y₁ σ_{21} - y₂ σ_{11}, y₁ σ_{22} - y₂ σ_{12})` for any differentiable stress tensor `σ` at `x`. -/
theorem planarDiv_moment_eq {σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ × ℝ}
    (hσ : ∀ α β : Fin 2, DifferentiableAt ℝ (fun y ↦ σ y α β) x) :
    planarDiv (fun y ↦ (y.1 * σ y 1 0 - y.2 * σ y 0 0, y.1 * σ y 1 1 - y.2 * σ y 0 1)) x =
      (σ x 1 0 - σ x 0 1) + x.1 * (stressDiv σ x).2 - x.2 * (stressDiv σ x).1 := by
  have hf1 : DifferentiableAt ℝ Prod.fst x := differentiable_fst.differentiableAt
  have hf2 : DifferentiableAt ℝ Prod.snd x := differentiable_snd.differentiableAt
  simp only [planarDiv_def, Function.comp_def, stressDiv_fst, stressDiv_snd]
  rw [partialDeriv_sub (hf1.fun_mul (hσ 1 0)) (hf2.fun_mul (hσ 0 0)) 0,
    partialDeriv_sub (hf1.fun_mul (hσ 1 1)) (hf2.fun_mul (hσ 0 1)) 1,
    partialDeriv_mul hf1 (hσ 1 0) 0, partialDeriv_mul hf2 (hσ 0 0) 0,
    partialDeriv_mul hf1 (hσ 1 1) 1, partialDeriv_mul hf2 (hσ 0 1) 1]
  simp only [partialDeriv_zero_fst, partialDeriv_zero_snd, partialDeriv_one_fst,
    partialDeriv_one_snd]
  ring

/-- Angular-momentum divergence identity: for any `C^1` symmetric stress tensor `σ` on an open set
`U` in equilibrium under zero body force, the moment vector field
`y ↦ (y₁ σ_{21}(y) - y₂ σ_{11}(y), y₁ σ_{22}(y) - y₂ σ_{12}(y))` is divergence-free on `U`. -/
theorem planarDiv_moment_eq_zero {σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {U : Set (ℝ × ℝ)}
    {x : ℝ × ℝ} (hU : IsOpen U)
    (hσ : ∀ α β : Fin 2, ContDiffOn ℝ 1 (fun y ↦ σ y α β) U)
    (hsym : ∀ y ∈ U, (σ y).IsSymm) (heq : IsInEquilibrium σ U) (hx : x ∈ U) :
    planarDiv (fun y ↦ (y.1 * σ y 1 0 - y.2 * σ y 0 0, y.1 * σ y 1 1 - y.2 * σ y 0 1)) x = 0 := by
  have hdiff : ∀ α β : Fin 2, DifferentiableAt ℝ (fun y ↦ σ y α β) x := fun α β ↦
    ((hσ α β).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  rw [planarDiv_moment_eq hdiff, heq x hx, (hsym x hx).apply 0 1]
  simp

/-- Smoothness (`C^1`) of the angular-momentum flux vector field on `U` when all stress components
are `C^1` on `U`. -/
theorem contDiffOn_moment {n : ℕ∞ω} {σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {U : Set (ℝ × ℝ)}
    (hσ : ∀ α β : Fin 2, ContDiffOn ℝ n (fun y ↦ σ y α β) U) :
    ContDiffOn ℝ n
      (fun y : ℝ × ℝ ↦ (y.1 * σ y 1 0 - y.2 * σ y 0 0, y.1 * σ y 1 1 - y.2 * σ y 0 1)) U :=
  ((contDiffOn_fst.mul (hσ 1 0)).sub (contDiffOn_snd.mul (hσ 0 0))).prodMk
    ((contDiffOn_fst.mul (hσ 1 1)).sub (contDiffOn_snd.mul (hσ 0 1)))

/-- Pointwise divergence of the mechanical-power flux vector field
`(u₁ σ_{11} + u₂ σ_{21}, u₁ σ_{12} + u₂ σ_{22})` for differentiable `σ` and `u` at `x`. -/
theorem planarDiv_mechanicalPower_eq {σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {u : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ}
    (hσ : ∀ α β : Fin 2, DifferentiableAt ℝ (fun y ↦ σ y α β) x)
    (hu : DifferentiableAt ℝ u x) :
    planarDiv (fun y ↦ ((u y).1 * σ y 0 0 + (u y).2 * σ y 1 0,
        (u y).1 * σ y 0 1 + (u y).2 * σ y 1 1)) x =
      (u x).1 * (stressDiv σ x).1 + (u x).2 * (stressDiv σ x).2 +
        (σ x 0 0 * partialDeriv 0 (Prod.fst ∘ u) x +
          σ x 0 1 * partialDeriv 1 (Prod.fst ∘ u) x +
          σ x 1 0 * partialDeriv 0 (Prod.snd ∘ u) x +
          σ x 1 1 * partialDeriv 1 (Prod.snd ∘ u) x) := by
  have hu1 : DifferentiableAt ℝ (Prod.fst ∘ u) x := differentiableAt_vecComp_comp hu 0
  have hu2 : DifferentiableAt ℝ (Prod.snd ∘ u) x := differentiableAt_vecComp_comp hu 1
  simp only [planarDiv_def, stressDiv_fst, stressDiv_snd]
  change partialDeriv 0 (fun y ↦ (Prod.fst ∘ u) y * σ y 0 0 + (Prod.snd ∘ u) y * σ y 1 0) x +
      partialDeriv 1 (fun y ↦ (Prod.fst ∘ u) y * σ y 0 1 + (Prod.snd ∘ u) y * σ y 1 1) x = _
  rw [partialDeriv_add (hu1.fun_mul (hσ 0 0)) (hu2.fun_mul (hσ 1 0)) 0,
    partialDeriv_add (hu1.fun_mul (hσ 0 1)) (hu2.fun_mul (hσ 1 1)) 1,
    partialDeriv_mul hu1 (hσ 0 0) 0, partialDeriv_mul hu2 (hσ 1 0) 0,
    partialDeriv_mul hu1 (hσ 0 1) 1, partialDeriv_mul hu2 (hσ 1 1) 1]
  simp only [Function.comp_apply]
  ring

/-- Mechanical-power divergence identity: for any `C^1` symmetric stress tensor `σ` in equilibrium
on an open set `U` and any `C^1` displacement field `u` on `U`, the planar divergence of
`y ↦ (u₁(y) σ_{11}(y) + u₂(y) σ_{21}(y), u₁(y) σ_{12}(y) + u₂(y) σ_{22}(y))` equals the double
contraction `∑ α, ∑ β, σ_{αβ} e_{αβ}`. -/
theorem planarDiv_mechanicalPower_eq_strainEnergyDensity
    {σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {u : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {x : ℝ × ℝ}
    (hU : IsOpen U) (hσ : ∀ α β : Fin 2, ContDiffOn ℝ 1 (fun y ↦ σ y α β) U)
    (hsym : ∀ y ∈ U, (σ y).IsSymm) (heq : IsInEquilibrium σ U)
    (hu : ContDiffOn ℝ 1 u U) (hx : x ∈ U) :
    planarDiv (fun y ↦ ((u y).1 * σ y 0 0 + (u y).2 * σ y 1 0,
        (u y).1 * σ y 0 1 + (u y).2 * σ y 1 1)) x =
      ∑ α : Fin 2, ∑ β : Fin 2, σ x α β * linearStrain u x α β := by
  have hσ_diff : ∀ α β : Fin 2, DifferentiableAt ℝ (fun y ↦ σ y α β) x := fun α β ↦
    ((hσ α β).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hu_diff : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  rw [planarDiv_mechanicalPower_eq hσ_diff hu_diff, heq x hx]
  have h10 : σ x 1 0 = σ x 0 1 := (hsym x hx).apply 0 1
  simp only [Fin.sum_univ_two, Fin.isValue, linearStrain_zero_zero, linearStrain_zero_one,
    linearStrain_one_zero, linearStrain_one_one, h10]
  ring

/-- Smoothness (`C^1`) of the mechanical-power flux vector field on `U` when `σ` and `u` are `C^1`
on `U`. -/
theorem contDiffOn_mechanicalPower {n : ℕ∞ω} {σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {u : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hσ : ∀ α β : Fin 2, ContDiffOn ℝ n (fun y ↦ σ y α β) U) (hu : ContDiffOn ℝ n u U) :
    ContDiffOn ℝ n
      (fun y : ℝ × ℝ ↦ ((u y).1 * σ y 0 0 + (u y).2 * σ y 1 0,
        (u y).1 * σ y 0 1 + (u y).2 * σ y 1 1)) U := by
  have hu1 : ContDiffOn ℝ n (fun y ↦ (u y).1) U := contDiffOn_vecComp_comp hu 0
  have hu2 : ContDiffOn ℝ n (fun y ↦ (u y).2) U := contDiffOn_vecComp_comp hu 1
  exact ((hu1.mul (hσ 0 0)).add (hu2.mul (hσ 1 0))).prodMk
    ((hu1.mul (hσ 0 1)).add (hu2.mul (hσ 1 1)))

/-- Stress tensor generated by a scalar Airy stress function `χ : ℝ × ℝ → ℝ`, with components
`σ_{11} = -χ_{,22}`, `σ_{12} = σ_{21} = χ_{,12}`, and `σ_{22} = -χ_{,11}`. -/
def airyStress (χ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦
    match α, β with
    | 0, 0 => -partialDeriv₂nd 1 1 χ x
    | 0, 1 => partialDeriv₂nd 0 1 χ x
    | 1, 0 => partialDeriv₂nd 0 1 χ x
    | 1, 1 => -partialDeriv₂nd 0 0 χ x

@[simp, grind =] theorem airyStress_zero_zero (χ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    airyStress χ x 0 0 = -partialDeriv₂nd 1 1 χ x := by rfl

@[simp, grind =] theorem airyStress_zero_one (χ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    airyStress χ x 0 1 = partialDeriv₂nd 0 1 χ x := by rfl

@[simp, grind =] theorem airyStress_one_zero (χ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    airyStress χ x 1 0 = partialDeriv₂nd 0 1 χ x := by rfl

@[simp, grind =] theorem airyStress_one_one (χ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    airyStress χ x 1 1 = -partialDeriv₂nd 0 0 χ x := by rfl

/-- Symmetry of the Airy stress tensor `airyStress χ x`. -/
theorem airyStress_isSymm (χ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    (airyStress χ x).IsSymm := by
  refine Matrix.IsSymm.ext fun α β ↦ ?_
  fin_cases α <;> fin_cases β <;> rfl

/-- Every `C^3` Airy stress potential `χ` on an open set `U` generates a stress field in
equilibrium under zero body force on `U`. -/
theorem isInEquilibrium_airyStress {χ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hχ : ContDiffOn ℝ 3 χ U) :
    IsInEquilibrium (airyStress χ) U := by
  intro x hx
  have hnhds : U ∈ 𝓝 x := hU.mem_nhds hx
  have hχ0 : ContDiffAt ℝ 2 (partialDeriv 0 χ) x :=
    contDiffAt_partialDeriv (hχ.contDiffAt hnhds) (by norm_num) 0
  have hχ1 : ContDiffAt ℝ 2 (partialDeriv 1 χ) x :=
    contDiffAt_partialDeriv (hχ.contDiffAt hnhds) (by norm_num) 1
  have hev : (fun y ↦ partialDeriv₂nd 0 1 χ y) =ᶠ[𝓝 x]
      (fun y ↦ partialDeriv 0 (partialDeriv 1 χ) y) := by
    filter_upwards [hnhds] with y hy
    have hχy : ContDiffAt ℝ 2 χ y :=
      (hχ.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).contDiffAt (hU.mem_nhds hy)
    exact partialDeriv₂nd_comm hχy
  ext
  · simp only [stressDiv_fst, airyStress_zero_zero, airyStress_zero_one, partialDeriv_neg]
    rw [partialDeriv_congr_of_eventuallyEq hev 1]
    change -partialDeriv₂nd 1 0 (partialDeriv 1 χ) x +
        partialDeriv₂nd 0 1 (partialDeriv 1 χ) x = 0
    rw [partialDeriv₂nd_comm hχ1]
    ring
  · simp only [stressDiv_snd, airyStress_one_zero, airyStress_one_one, partialDeriv_neg]
    change partialDeriv₂nd 1 0 (partialDeriv 0 χ) x +
        -partialDeriv₂nd 0 1 (partialDeriv 0 χ) x = 0
    rw [partialDeriv₂nd_comm hχ0]
    ring

/-- Equivalence between `stressRatioLambda (airyStress χ) x = Λ` and the hyperbolic Airy
compatibility PDE `χ_{,11} - χ_{,22} - Λ χ_{,12} = 0` wherever `χ_{,12}(x) ≠ 0`. -/
theorem stressRatioLambda_airyStress_eq_iff {χ : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {Λ : ℝ}
    (h01 : partialDeriv₂nd 0 1 χ x ≠ 0) :
    stressRatioLambda (airyStress χ) x = Λ ↔
      partialDeriv₂nd 0 0 χ x - partialDeriv₂nd 1 1 χ x - Λ * partialDeriv₂nd 0 1 χ x = 0 := by
  simp only [stressRatioLambda_def, airyStress_zero_zero, airyStress_one_one, airyStress_zero_one]
  rw [div_eq_iff h01]
  constructor <;> intro h <;> linarith

/-- Airy compatibility PDE relation: if `airyStress χ x = σ x` with `σ_{12}(x) ≠ 0` and
`stressRatioLambda σ x = Λ`, then `χ_{,11}(x) - χ_{,22}(x) - Λ χ_{,12}(x) = 0`. -/
theorem airy_compatibility_eq_zero {χ : ℝ × ℝ → ℝ} {σ : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {x : ℝ × ℝ} {Λ : ℝ}
    (hσ : airyStress χ x = σ x) (h01 : σ x 0 1 ≠ 0) (hΛ : stressRatioLambda σ x = Λ) :
    partialDeriv₂nd 0 0 χ x - partialDeriv₂nd 1 1 χ x - Λ * partialDeriv₂nd 0 1 χ x = 0 := by
  have hχ01 : partialDeriv₂nd 0 1 χ x ≠ 0 := by
    rw [← airyStress_zero_one, hσ]
    exact h01
  have hratio : stressRatioLambda (airyStress χ) x = Λ := by
    simp only [stressRatioLambda_def, hσ]
    exact hΛ
  exact (stressRatioLambda_airyStress_eq_iff hχ01).mp hratio

/-- Inhomogeneous isotropic Navier differential operator
`μ (u_{α,11} + u_{α,22}) + (λ + μ) (u_{1,1α} + u_{2,2α}) + λ_{,α} (u_{1,1} + u_{2,2}) +
  μ_{,1} (u_{α,1} + u_{1,α}) + μ_{,2} (u_{α,2} + u_{2,α})`. -/
def navierOperator (lam mu : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ)
    (x : ℝ × ℝ) (α : Fin 2) : ℝ :=
  mu x * (partialDeriv₂nd 0 0 (vecComp α ∘ u) x + partialDeriv₂nd 1 1 (vecComp α ∘ u) x) +
    (lam x + mu x) *
      (partialDeriv₂nd 0 α (Prod.fst ∘ u) x + partialDeriv₂nd 1 α (Prod.snd ∘ u) x) +
    partialDeriv α lam x * (partialDeriv 0 (Prod.fst ∘ u) x + partialDeriv 1 (Prod.snd ∘ u) x) +
    partialDeriv 0 mu x *
      (partialDeriv 0 (vecComp α ∘ u) x + partialDeriv α (Prod.fst ∘ u) x) +
    partialDeriv 1 mu x *
      (partialDeriv 1 (vecComp α ∘ u) x + partialDeriv α (Prod.snd ∘ u) x)

theorem navierOperator_def (lam mu : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) (α : Fin 2) :
    navierOperator lam mu u x α =
      mu x * (partialDeriv₂nd 0 0 (vecComp α ∘ u) x + partialDeriv₂nd 1 1 (vecComp α ∘ u) x) +
        (lam x + mu x) *
          (partialDeriv₂nd 0 α (Prod.fst ∘ u) x + partialDeriv₂nd 1 α (Prod.snd ∘ u) x) +
        partialDeriv α lam x *
          (partialDeriv 0 (Prod.fst ∘ u) x + partialDeriv 1 (Prod.snd ∘ u) x) +
        partialDeriv 0 mu x *
          (partialDeriv 0 (vecComp α ∘ u) x + partialDeriv α (Prod.fst ∘ u) x) +
        partialDeriv 1 mu x *
          (partialDeriv 1 (vecComp α ∘ u) x + partialDeriv α (Prod.snd ∘ u) x) := by rfl

/-- Homogeneous isotropic Navier differential operator
`μ₀ (u_{α,11} + u_{α,22}) + (λ₀ + μ₀) (u_{1,1α} + u_{2,2α})` for constant Lamé parameters
`lam₀` and `mu₀`. -/
def homogNavierOperator (lam₀ mu₀ : ℝ) (u : ℝ × ℝ → ℝ × ℝ)
    (x : ℝ × ℝ) (α : Fin 2) : ℝ :=
  mu₀ * (partialDeriv₂nd 0 0 (vecComp α ∘ u) x + partialDeriv₂nd 1 1 (vecComp α ∘ u) x) +
    (lam₀ + mu₀) *
      (partialDeriv₂nd 0 α (Prod.fst ∘ u) x + partialDeriv₂nd 1 α (Prod.snd ∘ u) x)

theorem homogNavierOperator_def (lam₀ mu₀ : ℝ) (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) (α : Fin 2) :
    homogNavierOperator lam₀ mu₀ u x α =
      mu₀ * (partialDeriv₂nd 0 0 (vecComp α ∘ u) x + partialDeriv₂nd 1 1 (vecComp α ∘ u) x) +
        (lam₀ + mu₀) *
          (partialDeriv₂nd 0 α (Prod.fst ∘ u) x + partialDeriv₂nd 1 α (Prod.snd ∘ u) x) := by rfl

/-- For constant Lamé parameters `lam₀` and `mu₀`, `navierOperator` reduces identically to
`homogNavierOperator`. -/
@[simp] theorem navierOperator_const (lam₀ mu₀ : ℝ) (u : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    navierOperator (fun _ ↦ lam₀) (fun _ ↦ mu₀) u x = homogNavierOperator lam₀ mu₀ u x := by
  ext α
  simp [navierOperator_def, homogNavierOperator_def]

/-- Divergence of the isotropic displacement stress tensor equals `navierOperator`: for `C^1` Lamé
fields `lam`, `mu` and a `C^2` displacement field `u` on an open set `U`, each component `α` of
`stressDiv (isotropicDisplacementStress lam mu u) x` equals `navierOperator lam mu u x α`. -/
theorem vecComp_stressDiv_isotropicDisplacementStress
    {lam mu : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {x : ℝ × ℝ}
    (hU : IsOpen U) (hlam : ContDiffOn ℝ 1 lam U) (hmu : ContDiffOn ℝ 1 mu U)
    (hu : ContDiffOn ℝ 2 u U) (hx : x ∈ U) (α : Fin 2) :
    vecComp α (stressDiv (isotropicDisplacementStress lam mu u) x) =
      navierOperator lam mu u x α := by
  have hnhds : U ∈ 𝓝 x := hU.mem_nhds hx
  have dlam : DifferentiableAt ℝ lam x := (hlam.contDiffAt hnhds).differentiableAt one_ne_zero
  have dmu : DifferentiableAt ℝ mu x := (hmu.contDiffAt hnhds).differentiableAt one_ne_zero
  have cu1 : ContDiffAt ℝ 2 (Prod.fst ∘ u) x := contDiffAt_vecComp_comp (hu.contDiffAt hnhds) 0
  have cu2 : ContDiffAt ℝ 2 (Prod.snd ∘ u) x := contDiffAt_vecComp_comp (hu.contDiffAt hnhds) 1
  have du10 : DifferentiableAt ℝ (partialDeriv 0 (Prod.fst ∘ u)) x :=
    (contDiffAt_partialDeriv cu1 (m := 1) (by norm_num) 0).differentiableAt one_ne_zero
  have du11 : DifferentiableAt ℝ (partialDeriv 1 (Prod.fst ∘ u)) x :=
    (contDiffAt_partialDeriv cu1 (m := 1) (by norm_num) 1).differentiableAt one_ne_zero
  have du20 : DifferentiableAt ℝ (partialDeriv 0 (Prod.snd ∘ u)) x :=
    (contDiffAt_partialDeriv cu2 (m := 1) (by norm_num) 0).differentiableAt one_ne_zero
  have du21 : DifferentiableAt ℝ (partialDeriv 1 (Prod.snd ∘ u)) x :=
    (contDiffAt_partialDeriv cu2 (m := 1) (by norm_num) 1).differentiableAt one_ne_zero
  fin_cases α
  · change vecComp 0 (stressDiv (isotropicDisplacementStress lam mu u) x) =
      navierOperator lam mu u x 0
    simp only [vecComp_zero_apply, stressDiv_fst, isotropicDisplacementStress_apply,
      isotropicStress_zero_zero, isotropicStress_zero_one, linearStrain_zero_zero,
      linearStrain_one_one, linearStrain_zero_one, navierOperator_def, vecComp_zero]
    have hshear : (fun y ↦ 2 * mu y *
        ((partialDeriv 1 (Prod.fst ∘ u) y + partialDeriv 0 (Prod.snd ∘ u) y) / 2)) =
        fun y ↦ mu y * (partialDeriv 1 (Prod.fst ∘ u) y + partialDeriv 0 (Prod.snd ∘ u) y) := by
      ext y; ring
    rw [hshear,
      partialDeriv_add (dlam.fun_mul (du10.fun_add du21))
        (((differentiableAt_const 2).fun_mul dmu).fun_mul du10) 0,
      partialDeriv_mul dlam (du10.fun_add du21) 0,
      partialDeriv_add du10 du21 0,
      partialDeriv_mul ((differentiableAt_const 2).fun_mul dmu) du10 0,
      partialDeriv_const_mul 0 2 mu x,
      partialDeriv_mul dmu (du11.fun_add du20) 1,
      partialDeriv_add du11 du20 1]
    simp only [← partialDeriv₂nd_def, partialDeriv₂nd_comm cu2]
    ring
  · change vecComp 1 (stressDiv (isotropicDisplacementStress lam mu u) x) =
      navierOperator lam mu u x 1
    simp only [vecComp_one_apply, stressDiv_snd, isotropicDisplacementStress_apply,
      isotropicStress_one_zero, isotropicStress_one_one, linearStrain_one_zero,
      linearStrain_zero_zero, linearStrain_one_one, navierOperator_def, vecComp_one]
    have hshear : (fun y ↦ 2 * mu y *
        ((partialDeriv 1 (Prod.fst ∘ u) y + partialDeriv 0 (Prod.snd ∘ u) y) / 2)) =
        fun y ↦ mu y * (partialDeriv 1 (Prod.fst ∘ u) y + partialDeriv 0 (Prod.snd ∘ u) y) := by
      ext y; ring
    rw [hshear,
      partialDeriv_mul dmu (du11.fun_add du20) 0,
      partialDeriv_add du11 du20 0,
      partialDeriv_add (dlam.fun_mul (du10.fun_add du21))
        (((differentiableAt_const 2).fun_mul dmu).fun_mul du21) 1,
      partialDeriv_mul dlam (du10.fun_add du21) 1,
      partialDeriv_add du10 du21 1,
      partialDeriv_mul ((differentiableAt_const 2).fun_mul dmu) du21 1,
      partialDeriv_const_mul 1 2 mu x]
    simp only [← partialDeriv₂nd_def, ← partialDeriv₂nd_comm cu1]
    ring

/-- Equilibrium of `isotropicDisplacementStress lam mu u` on an open set `U` is equivalent to the
inhomogeneous Navier equations `navierOperator lam mu u x α = 0` for `C^1` Lamé parameters and
`C^2` displacement `u`. -/
theorem isInEquilibrium_isotropicDisplacementStress_iff
    {lam mu : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hlam : ContDiffOn ℝ 1 lam U) (hmu : ContDiffOn ℝ 1 mu U)
    (hu : ContDiffOn ℝ 2 u U) :
    IsInEquilibrium (isotropicDisplacementStress lam mu u) U ↔
      ∀ x ∈ U, ∀ α : Fin 2, navierOperator lam mu u x α = 0 := by
  simp only [isInEquilibrium_iff]
  refine ⟨fun h x hx α ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [← vecComp_stressDiv_isotropicDisplacementStress hU hlam hmu hu hx α, h x hx]
    fin_cases α <;> rfl
  · refine ext_vecComp fun α ↦ ?_
    rw [vecComp_stressDiv_isotropicDisplacementStress hU hlam hmu hu hx α, h x hx α]
    fin_cases α <;> rfl

/-- Equilibrium of a homogeneous isotropic elastic displacement `u` on an open set `U` is
equivalent to the homogeneous Navier equations `homogNavierOperator lam₀ mu₀ u x α = 0`. -/
theorem isInEquilibrium_homog_isotropicDisplacementStress_iff
    (lam₀ mu₀ : ℝ) {u : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    IsInEquilibrium (isotropicDisplacementStress (fun _ ↦ lam₀) (fun _ ↦ mu₀) u) U ↔
      ∀ x ∈ U, ∀ α : Fin 2, homogNavierOperator lam₀ mu₀ u x α = 0 := by
  rw [isInEquilibrium_isotropicDisplacementStress_iff hU contDiffOn_const contDiffOn_const hu]
  simp

/-! ### 5. Strong Ellipticity and Poisson's Ratio Characterization -/

/-- Pointwise strong ellipticity `μ(x) (λ(x) + 2 μ(x)) > 0` of isotropic plane elastostatics at
`x`. -/
def IsStronglyEllipticAt (lam mu : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Prop :=
  0 < mu x * (lam x + 2 * mu x)

theorem isStronglyEllipticAt_def (lam mu : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    IsStronglyEllipticAt lam mu x ↔ 0 < mu x * (lam x + 2 * mu x) := by rfl

@[simp, grind =] theorem isStronglyEllipticAt_iff (lam mu : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    IsStronglyEllipticAt lam mu x ↔ 0 < mu x * (lam x + 2 * mu x) := by rfl

/-- Strong ellipticity on a planar region `U`: `0 < μ(x) (λ(x) + 2 μ(x))` for every `x ∈ U`. -/
def IsStronglyEllipticOn (lam mu : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ x ∈ U, IsStronglyEllipticAt lam mu x

theorem isStronglyEllipticOn_def (lam mu : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsStronglyEllipticOn lam mu U ↔ ∀ x ∈ U, IsStronglyEllipticAt lam mu x := by rfl

@[simp, grind =] theorem isStronglyEllipticOn_iff (lam mu : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsStronglyEllipticOn lam mu U ↔ ∀ x ∈ U, IsStronglyEllipticAt lam mu x := by rfl

/-- Equivalence of strong ellipticity `0 < μ (λ + 2 μ)` with the Poisson's-ratio range
`μ ≠ 0 ∧ (ν < 1 / 2 ∨ 1 < ν)` when `ν ≠ 1 / 2` and `λ = lameLambdaOfPoisson μ ν`. -/
theorem strongEllipticity_iff_poisson {lam mu nu : ℝ}
    (hnu : nu ≠ 1 / 2) (hlam : lam = lameLambdaOfPoisson mu nu) :
    0 < mu * (lam + 2 * mu) ↔ mu ≠ 0 ∧ (nu < 1 / 2 ∨ 1 < nu) := by
  subst hlam
  rw [lameLambdaOfPoisson_add_two_mu mu hnu]
  have hprod : mu * (2 * mu * (1 - nu) / (1 - 2 * nu)) =
      2 * mu ^ 2 * ((1 - nu) / (1 - 2 * nu)) := by ring
  rw [hprod]
  constructor
  · intro hpos
    have hmu : mu ≠ 0 := by
      rintro rfl
      simp at hpos
    refine ⟨hmu, ?_⟩
    have h2sq : 0 < 2 * mu ^ 2 := by positivity
    have hquot : 0 < (1 - nu) / (1 - 2 * nu) := (mul_pos_iff_of_pos_left h2sq).mp hpos
    rw [div_pos_iff] at hquot
    rcases hquot with ⟨_, h2⟩ | ⟨h1, _⟩
    · left; linarith
    · right; linarith
  · rintro ⟨hmu, hrange⟩
    have h2sq : 0 < 2 * mu ^ 2 := by positivity
    refine mul_pos h2sq ?_
    rw [div_pos_iff]
    rcases hrange with hlt | hgt
    · left; constructor <;> linarith
    · right; constructor <;> linarith

/-- Pointwise `IsStronglyEllipticAt` equivalence in terms of spatially varying shear modulus `mu`
and Poisson's ratio `nu`. -/
theorem isStronglyEllipticAt_lameLambdaOfPoisson_iff {mu nu : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hnu : nu x ≠ 1 / 2) :
    IsStronglyEllipticAt (fun y ↦ lameLambdaOfPoisson (mu y) (nu y)) mu x ↔
      mu x ≠ 0 ∧ (nu x < 1 / 2 ∨ 1 < nu x) :=
  strongEllipticity_iff_poisson hnu rfl

end Papers.arxiv_2409_07954

end
