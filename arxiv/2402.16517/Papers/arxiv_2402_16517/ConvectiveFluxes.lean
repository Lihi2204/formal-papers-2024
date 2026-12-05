module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Caldana, Paola F. Antonietti, Luca
   Dede', "Discovering Artificial Viscosity Models for Discontinuous Galerkin Approximation of
   Conservation Laws using Physics-Informed Machine Learning", arXiv:2402.16517,
   https://arxiv.org/abs/2402.16517, DOI: https://doi.org/10.1016/j.jcp.2024.113476. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_16517.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convective Flux Models, Hyperbolic Eigenstructure, and Benchmark Configurations

Formalization of Section 2.4 (`\label{eq:adv-1d}`–`\label{eq:euler-2d}`) and Section 5
(`\label{eq:ic-t34}` and Test Cases 1–9) of Matteo Caldana, Paola F. Antonietti, and Luca Dede',
*"Discovering Artificial Viscosity Models for Discontinuous Galerkin Approximation of Conservation
Laws using Physics-Informed Machine Learning"* (`arXiv:2402.16517`,
*Journal of Computational Physics*, DOI `10.1016/j.jcp.2024.113476`).

## Main declarations

* **Linear advection and Fourier decay**:
  `advectionFlux`, `advection1DFlux`, `advection2DFlux`, `advectionWaveSpeed`,
  `advectionDiffusion1DMode`, `isStrongConvectionDiffusionSol_advectionFlux_travelingWave`,
  `isStrongConvectionDiffusionSol_advectionDiffusion1DMode`.
* **1D Burgers**: `burgers1DFlux`, `hasDerivAt_burgers1DFlux`,
  `burgers1DFlux_secant`, `convexOn_burgers1DFlux`, `deriv_cubic_eq_deriv_half_sq_mul`.
* **1D compressible Euler**: `euler1DVelocity`, `euler1DPressure`,
  `euler1DFlux`, `euler1DConsOfPrim`, `eulerSoundSpeed`, `eulerTotalEnthalpy`, `euler1DJacobian`,
  `hasDerivAt_euler1DFlux_consOfPrim`, `euler1DRightEigenvectors`, `euler1DJacobian_mulVec_eig1`,
  `euler1DJacobian_mulVec_eig2`, `euler1DJacobian_mulVec_eig3`,
  `euler1DJacobian_mulVec_rightEigenvectors`, `det_euler1DRightEigenvectors`,
  `det_euler1DRightEigenvectors_pos`, `isUnit_euler1DRightEigenvectors`,
  `euler1DRightEigenvectors_inv_mul_jacobian_mul`, `euler1D_maxWaveSpeed`.
* **2D KPP**: `kpp2DFlux`, `not_convexOn_sin_univ`, `not_concaveOn_sin_univ`,
  `not_convexOn_cos_univ`, `not_concaveOn_cos_univ`, `kpp2DFlux_components_not_convexOn`,
  `deriv_sin_sq_add_deriv_cos_sq`.
* **2D compressible Euler**: `euler2DVel1`, `euler2DVel2`,
  `euler2DPressure`, `euler2DFlux`, `euler2DFluxLiteral`, `euler2DConsOfPrim`, `eulerEmbedX1`,
  `eulerEmbedX2`, `euler2DStateRot`, `euler2DFlux_stateRot`, `euler2DContactWave`,
  `isStrongConvectionDiffusionSol_euler2DContactWave`,
  `not_isStrongConvectionDiffusionSol_euler2DFluxLiteral_contactWave`.
* **Section 5 analytical benchmarks**: `testCase1Init`,
  `testCase1ExactSol`, `testCase1ExactSol_isStrongSol`, `testCase1_mass_integral`, `testCase2Init`,
  `testCase2ExactSol`, `testCase2ExactSol_isStrongSol`, `testCase34Init`, `sodInitCons`,
  `sod_pureDirichlet_boundaryPartition_and_bc`, `shuOsherInitCons`,
  `shuOsher_mixedBoundaryPartition_and_bc`, `testCase7Init`, `kppInit`, `riemann2DConfig12Cons`.

## Source correspondence

* `main.tex`, Section 2.4 (`lines 259–322`) and Section 5 (`lines 727–1278`, Test Cases 1–9).

## Formalization Notes

* **Column-2 entry transposition in Eq. (11) (`\label{eq:euler-2d}`, `main.tex:314–318`)**:
  The printed `4 × 2` flux matrix displays `ρ v_2^2 + p` in entry `(1, 1)` and `ρ v_1 v_2` in
  entry `(2, 1)`, transposing the second column of `ρ v ⊗ v + p I_2`. Both the physical
  `O(2)`-equivariant flux `euler2DFlux` and the literal matrix `euler2DFluxLiteral` are formalized;
  the smooth `(1, 1)`-periodic contact wave `euler2DContactWave` satisfies
  `IsStrongConvectionDiffusionSol` under `euler2DFlux` and refutes `euler2DFluxLiteral`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2402_16517

private lemma coordSlice_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) (s : ℝ) :
    coordSlice x j s k = x k + if k = j then s else 0 := by rw [coordSlice_def]; simp
private lemma coordSlice_apply_same {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ) :
    coordSlice x j s j = x j + s := by simp [coordSlice_apply]
private lemma coordSlice_apply_of_ne {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {j k : Fin d}
    (hkj : k ≠ j) (s : ℝ) : coordSlice x j s k = x k := by simp [coordSlice_apply, hkj]
private lemma sum_smul_euclid_single {d : ℕ} (β : Fin d → ℝ) :
    ∑ j : Fin d, β j • EuclideanSpace.single j (1 : ℝ) = WithLp.toLp 2 β := by
  ext k; simp [Pi.single_apply]
private lemma differentiable_euclid_coord {d : ℕ} (j : Fin d) :
    Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiable

private lemma hasDerivAt_sin_slice (a b x₀ c : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a + b * Real.sin (2 * Real.pi * (x₀ + s - c)))
      (2 * Real.pi * b * Real.cos (2 * Real.pi * (x₀ - c))) 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (x₀ + s - c)) (2 * Real.pi) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_add x₀).sub_const c).const_mul (2 * Real.pi)).congr_deriv
      (by ring)
  exact ((hlin.sin.const_mul b).const_add a).congr_deriv (by simp; ring)

private lemma hasDerivAt_sin_time (a b x₀ β t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a + b * Real.sin (2 * Real.pi * (x₀ - β * s)))
      (-2 * Real.pi * β * b * Real.cos (2 * Real.pi * (x₀ - β * t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (x₀ - β * s)) (-2 * Real.pi * β) t :=
    (((((hasDerivAt_id t).const_mul (-β)).const_add x₀).const_mul
      (2 * Real.pi)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only [id]; ring)).congr_deriv (by ring)
  exact ((hlin.sin.const_mul b).const_add a).congr_deriv (by ring)

/-! ### 1D and 2D Linear Advection Fluxes and Analytical Strong Solutions -/

section LinearAdvection

/-- `d`-dimensional scalar linear advection flux `f(u) = u β^⊤ ∈ ℝ^{1 × d}`. -/
def advectionFlux {d : ℕ} (β : Fin d → ℝ) (u : Fin 1 → ℝ) : Matrix (Fin 1) (Fin d) ℝ :=
  Matrix.of fun _ j ↦ β j * u 0
theorem advectionFlux_def {d : ℕ} (β : Fin d → ℝ) (u : Fin 1 → ℝ) :
    advectionFlux β u = Matrix.of fun _ j ↦ β j * u 0 := rfl
@[simp, grind =] theorem advectionFlux_apply {d : ℕ} (β : Fin d → ℝ) (u : Fin 1 → ℝ) (i : Fin 1)
    (j : Fin d) : advectionFlux β u i j = β j * u 0 := rfl
@[simp, grind =] theorem advectionFlux_zero {d : ℕ} (β : Fin d → ℝ) : advectionFlux β 0 = 0 := by
  ext; simp
/-- Additivity of `advectionFlux β` in the scalar state vector. -/
theorem advectionFlux_add {d : ℕ} (β : Fin d → ℝ) (u v : Fin 1 → ℝ) :
    advectionFlux β (u + v) = advectionFlux β u + advectionFlux β v := by ext; simp [mul_add]
/-- Homogeneity of `advectionFlux β` under scalar multiplication of the state vector. -/
theorem advectionFlux_smul {d : ℕ} (β : Fin d → ℝ) (c : ℝ) (u : Fin 1 → ℝ) :
    advectionFlux β (c • u) = c • advectionFlux β u := by ext; simp [mul_left_comm]

/-- 1D scalar linear advection flux `f(u) = β u ∈ ℝ^{1 × 1}`. -/
def advection1DFlux (β : ℝ) (u : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  advectionFlux (fun _ ↦ β) u
theorem advection1DFlux_def (β : ℝ) (u : Fin 1 → ℝ) :
    advection1DFlux β u = advectionFlux (fun _ ↦ β) u := rfl
@[simp, grind =] theorem advection1DFlux_apply (β : ℝ) (u : Fin 1 → ℝ) (i j : Fin 1) :
    advection1DFlux β u i j = β * u 0 := rfl

/-- 2D scalar linear advection flux `f(u) = u β^⊤ ∈ ℝ^{1 × 2}`. -/
def advection2DFlux (β : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 2) ℝ := advectionFlux β u
theorem advection2DFlux_def (β : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    advection2DFlux β u = advectionFlux β u := rfl
@[simp, grind =] theorem advection2DFlux_apply (β : Fin 2 → ℝ) (u : Fin 1 → ℝ) (i : Fin 1)
    (j : Fin 2) : advection2DFlux β u i j = β j * u 0 := rfl

/-- Euclidean wave-speed magnitude `√(∑_j β_j^2) = ‖WithLp.toLp 2 β‖` of transport field `β`. -/
def advectionWaveSpeed {d : ℕ} (β : Fin d → ℝ) : ℝ := Real.sqrt (∑ j : Fin d, (β j) ^ 2)
theorem advectionWaveSpeed_def {d : ℕ} (β : Fin d → ℝ) :
    advectionWaveSpeed β = Real.sqrt (∑ j : Fin d, (β j) ^ 2) := rfl
/-- Nonnegativity of the Euclidean advection wave speed `advectionWaveSpeed β`. -/
theorem advectionWaveSpeed_nonneg {d : ℕ} (β : Fin d → ℝ) : 0 ≤ advectionWaveSpeed β :=
  Real.sqrt_nonneg _
/-- Identification of `advectionWaveSpeed β` with the Euclidean norm `‖WithLp.toLp 2 β‖`. -/
theorem advectionWaveSpeed_eq_norm_toLp {d : ℕ} (β : Fin d → ℝ) :
    advectionWaveSpeed β = ‖WithLp.toLp 2 β‖ := by
  rw [advectionWaveSpeed_def, EuclideanSpace.norm_eq]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
@[simp] theorem advectionWaveSpeed_fin1 (β : ℝ) :
    advectionWaveSpeed (fun _ : Fin 1 ↦ β) = |β| := by
  rw [advectionWaveSpeed_def, Finset.univ_unique, Finset.sum_singleton, Real.sqrt_sq_eq_abs]

/-- Every Fréchet-differentiable profile `g : EuclideanSpace ℝ (Fin d) → ℝ` generates a classical
inviscid (`μ = 0`) traveling-wave strong solution `u(x, t) = g(x - t β)` of `advectionFlux β`. -/
theorem isStrongConvectionDiffusionSol_advectionFlux_travelingWave {d : ℕ} (β : Fin d → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {T : ℝ} (hT : 0 < T)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Differentiable ℝ g) :
    IsStrongConvectionDiffusionSol Ω T (fun _ ↦ 0) (advectionFlux β) (fun x _ ↦ g x)
      (fun x t _ ↦ g (x - t • WithLp.toLp 2 β)) := by
  rw [isStrongConvectionDiffusionSol_iff]
  let b : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 β
  refine ⟨hT, fun x _ ↦ by funext _; simp, fun x _ t _ r ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin d) := x - t • b
  have hshift : HasDerivAt (fun s : ℝ ↦ x - s • b) (-b) t :=
    (((hasDerivAt_id t).smul_const (-b)).const_add x).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only [id]; simp [sub_eq_add_neg]) |>.congr_deriv
      (one_smul ℝ (-b))
  have ht_deriv : HasDerivAt (fun s : ℝ ↦ g (x - s • b)) (fderiv ℝ g y (-b)) t :=
    (hg y).hasFDerivAt.comp_hasDerivAt t hshift
  have hslice_eq : ∀ j : Fin d, ∀ s : ℝ, coordSlice x j s - t • b = coordSlice y j s := fun j s ↦ by
    rw [coordSlice_def, coordSlice_def]; dsimp [y]; abel
  have hcoord : ∀ j : Fin d, HasDerivAt (fun s : ℝ ↦ β j * g (coordSlice x j s - t • b))
      (β j * fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) 0 := fun j ↦ by
    obtain ⟨hdiff_j, hpart_j⟩ := DifferentiableAt.differentiableCoordAt_and_eq (hg y) j
    rw [differentiableCoordAt_iff] at hdiff_j
    have hgy : HasDerivAt (fun s : ℝ ↦ g (coordSlice y j s))
        (fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) 0 := by
      rw [← hpart_j, coordPartial_def]; exact hdiff_j.hasDerivAt
    simpa only [hslice_eq j] using hgy.const_mul (β j)
  refine ⟨ht_deriv.differentiableAt, fun j ↦ ⟨Eventually.of_forall fun _ ↦ Or.inl rfl, ?_⟩, ?_⟩
  · rw [differentiableCoordAt_iff]
    simpa only [convectionDiffusionFlux_zero_visc, advectionFlux_apply] using
      (hcoord j).differentiableAt
  · have hsum : (∑ j : Fin d, coordPartial
        (fun z ↦ convectionDiffusionFlux (fun _ ↦ 0) (advectionFlux β)
          (fun w s _ ↦ g (w - s • b)) z t r j) j x) = fderiv ℝ g y b := calc
      _ = ∑ j : Fin d, β j * fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          simpa only [convectionDiffusionFlux_zero_visc, advectionFlux_apply] using
            coordPartial_eq_of_hasDerivAt (hcoord j)
      _ = ∑ j : Fin d, fderiv ℝ g y (β j • EuclideanSpace.single j (1 : ℝ)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [(fderiv ℝ g y).map_smul]; rfl
      _ = fderiv ℝ g y b := by rw [← map_sum, sum_smul_euclid_single]
    change deriv (fun s ↦ g (x - s • b)) t + _ = 0
    rw [ht_deriv.deriv, hsum, (fderiv ℝ g y).map_neg, neg_add_cancel]

/-- Viscous harmonic traveling-wave mode `u(x, t) = exp(-4 π^2 μ₀ t) sin(2 π (x_0 - β t))`. -/
def advectionDiffusion1DMode (μ₀ β : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ Real.exp (-4 * Real.pi ^ 2 * μ₀ * t) * Real.sin (2 * Real.pi * (x 0 - β * t))
theorem advectionDiffusion1DMode_def (μ₀ β : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    advectionDiffusion1DMode μ₀ β x t =
      fun _ ↦ Real.exp (-4 * Real.pi ^ 2 * μ₀ * t) * Real.sin (2 * Real.pi * (x 0 - β * t)) := rfl
@[simp, grind =] theorem advectionDiffusion1DMode_apply (μ₀ β : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (t : ℝ) (r : Fin 1) : advectionDiffusion1DMode μ₀ β x t r =
      Real.exp (-4 * Real.pi ^ 2 * μ₀ * t) * Real.sin (2 * Real.pi * (x 0 - β * t)) := rfl
@[grind =] theorem advectionDiffusion1DMode_zero (μ₀ β : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (r : Fin 1) : advectionDiffusion1DMode μ₀ β x 0 r = Real.sin (2 * Real.pi * x 0) := by simp

/-- Unit spatial periodicity of the viscous traveling-wave mode `advectionDiffusion1DMode μ₀ β`. -/
theorem advectionDiffusion1DMode_periodic (μ₀ β t : ℝ) :
    HasSpatialPeriod (fun _ ↦ 1) (fun x ↦ advectionDiffusion1DMode μ₀ β x t) := by
  rw [hasSpatialPeriod_iff]; intro x j; obtain rfl : j = 0 := Subsingleton.elim j 0; funext r
  rw [advectionDiffusion1DMode_apply, advectionDiffusion1DMode_apply, coordSlice_apply_same,
    show 2 * Real.pi * (x 0 + 1 - β * t) = 2 * Real.pi * (x 0 - β * t) + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

/-- Strict dissipative amplitude decay `|u(x, t)| < 1` for positive viscosity `μ₀ > 0` and time
`t > 0`. -/
theorem advectionDiffusion1DMode_abs_lt_one {μ₀ : ℝ} (hμ : 0 < μ₀) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) {t : ℝ} (ht : 0 < t) (r : Fin 1) :
    |advectionDiffusion1DMode μ₀ β x t r| < 1 := by
  rw [advectionDiffusion1DMode_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hle := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * Real.pi * (x 0 - β * t)))
    (Real.exp_pos (-4 * Real.pi ^ 2 * μ₀ * t)).le
  have hp : 0 < 4 * Real.pi ^ 2 * μ₀ * t := by positivity
  have hexp_lt : Real.exp (-4 * Real.pi ^ 2 * μ₀ * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- For every `μ₀ : ℝ` (including `μ₀ > 0`), speed `β`, domain `Ω`, and horizon `T > 0`,
`advectionDiffusion1DMode μ₀ β` is a classical strong solution of the convection–diffusion law. -/
theorem isStrongConvectionDiffusionSol_advectionDiffusion1DMode (μ₀ β : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 1))) {T : ℝ} (hT : 0 < T) :
    IsStrongConvectionDiffusionSol Ω T (fun _ ↦ μ₀) (advection1DFlux β)
      (fun x ↦ advectionDiffusion1DMode μ₀ β x 0) (advectionDiffusion1DMode μ₀ β) := by
  rw [isStrongConvectionDiffusionSol_iff]
  refine ⟨hT, fun _ _ ↦ rfl, fun x _ t _ r ↦ ?_⟩
  obtain rfl : r = 0 := Subsingleton.elim r 0
  let E : ℝ := Real.exp (-4 * Real.pi ^ 2 * μ₀ * t)
  have hux : ∀ z : EuclideanSpace ℝ (Fin 1), HasDerivAt
      (fun s : ℝ ↦ advectionDiffusion1DMode μ₀ β (coordSlice z 0 s) t 0)
      (2 * Real.pi * E * Real.cos (2 * Real.pi * (z 0 - β * t))) 0 := fun z ↦
    (hasDerivAt_sin_slice 0 E (z 0) (β * t)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      dsimp only; simp [advectionDiffusion1DMode_apply, coordSlice_apply_same, E])
  have hl : HasDerivAt (fun s : ℝ ↦ -4 * Real.pi ^ 2 * μ₀ * s) (-4 * Real.pi ^ 2 * μ₀) t :=
    ((hasDerivAt_id t).const_mul (-4 * Real.pi ^ 2 * μ₀)).congr_deriv (by ring)
  have ht_deriv : HasDerivAt (fun s : ℝ ↦ advectionDiffusion1DMode μ₀ β x s 0)
      ((-4 * Real.pi ^ 2 * μ₀ * E) * Real.sin (2 * Real.pi * (x 0 - β * t)) +
        E * (-2 * Real.pi * β * Real.cos (2 * Real.pi * (x 0 - β * t)))) t :=
    (hl.exp.congr_deriv (by dsimp [E]; ring)).mul
      (((hasDerivAt_sin_time 0 1 (x 0) β t).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only; simp)).congr_deriv (by ring))
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (x 0 + s - β * t)) (2 * Real.pi) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_add (x 0)).sub_const (β * t)).const_mul
      (2 * Real.pi)).congr_deriv (by ring)
  have hflux_deriv : HasDerivAt
      (fun s : ℝ ↦ convectionDiffusionFlux (fun _ ↦ μ₀) (advection1DFlux β)
        (advectionDiffusion1DMode μ₀ β) (coordSlice x 0 s) t 0 0)
      (4 * Real.pi ^ 2 * μ₀ * E * Real.sin (2 * Real.pi * (x 0 - β * t)) +
        2 * Real.pi * β * E * Real.cos (2 * Real.pi * (x 0 - β * t))) 0 := by
    refine (((hlin.cos.const_mul (-μ₀ * (2 * Real.pi * E))).fun_add
      (hlin.sin.const_mul (β * E))).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ ?_)).congr_deriv (by simp; ring)
    dsimp only; rw [convectionDiffusionFlux_apply,
      coordPartial_eq_of_hasDerivAt (hux (coordSlice x 0 s)), advection1DFlux_apply,
      advectionDiffusion1DMode_apply, coordSlice_apply_same]; dsimp [E]; ring
  refine ⟨ht_deriv.differentiableAt, fun j ↦ ?_, ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    exact ⟨Eventually.of_forall fun _ ↦ Or.inr (differentiableCoordAt_of_hasDerivAt (hux _)),
      differentiableCoordAt_of_hasDerivAt hflux_deriv⟩
  · rw [Finset.univ_unique, Finset.sum_singleton, show (default : Fin 1) = 0 from rfl,
      ht_deriv.deriv, coordPartial_eq_of_hasDerivAt hflux_deriv]; ring
end LinearAdvection

/-! ### 1D Inviscid Burgers' Equation -/

section Burgers1D

/-- Quadratic scalar flux `f(u) = u^2 / 2 ∈ ℝ^{1 × 1}` of 1D inviscid Burgers' equation. -/
def burgers1DFlux (u : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (u 0) ^ 2 / 2
theorem burgers1DFlux_def (u : Fin 1 → ℝ) :
    burgers1DFlux u = Matrix.of fun _ _ ↦ (u 0) ^ 2 / 2 := rfl
@[simp, grind =] theorem burgers1DFlux_apply (u : Fin 1 → ℝ) (i j : Fin 1) :
    burgers1DFlux u i j = (u 0) ^ 2 / 2 := rfl
@[simp, grind =] theorem burgers1DFlux_zero : burgers1DFlux 0 = 0 := by ext; simp

/-- Exact `HasDerivAt` characteristic speed `f'(s) = s` of `burgers1DFlux`. -/
theorem hasDerivAt_burgers1DFlux (s : ℝ) :
    HasDerivAt (fun w ↦ burgers1DFlux (fun _ ↦ w) 0 0) s s :=
  ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
@[grind =] theorem deriv_burgers1DFlux (s : ℝ) :
    deriv (fun w ↦ burgers1DFlux (fun _ ↦ w) 0 0) s = s := (hasDerivAt_burgers1DFlux s).deriv
/-- Exact Rankine–Hugoniot shock speed `(f(u_R) - f(u_L)) / (u_R - u_L) = (u_L + u_R) / 2`. -/
theorem burgers1DFlux_secant {uL uR : ℝ} (h : uR ≠ uL) :
    (burgers1DFlux (fun _ ↦ uR) 0 0 - burgers1DFlux (fun _ ↦ uL) 0 0) / (uR - uL) =
      (uL + uR) / 2 := by
  simp only [burgers1DFlux_apply]; rw [div_eq_iff (sub_ne_zero.mpr h)]; ring

/-- Global convexity of the 1D Burgers flux `w ↦ w^2 / 2` on `ℝ`. -/
theorem convexOn_burgers1DFlux : ConvexOn ℝ Set.univ (fun w ↦ burgers1DFlux (fun _ ↦ w) 0 0) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [burgers1DFlux_apply, smul_eq_mul]
  have hd : a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 = a * b * (x - y) ^ 2 / 2 :=
    by linear_combination (a * x ^ 2 + b * y ^ 2) / 2 * hab.symm
  have hnn : 0 ≤ a * b * (x - y) ^ 2 / 2 := by positivity
  linarith
/-- Quadratic-entropy compatibility `(w^3 / 3)' = (w^2 / 2)' * w` for 1D Burgers' equation. -/
theorem deriv_cubic_eq_deriv_half_sq_mul (w : ℝ) :
    deriv (fun s : ℝ ↦ s ^ 3 / 3) w = deriv (fun s : ℝ ↦ s ^ 2 / 2) w * w := by
  have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (w ^ 2) w :=
    ((hasDerivAt_pow 3 w).div_const 3).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) w w := hasDerivAt_burgers1DFlux w
  rw [h3.deriv, h2.deriv, sq]
end Burgers1D

/-! ### 1D Compressible Euler System and Hyperbolic Eigenstructure -/

section Euler1D

/-- Velocity `v = u_1 / u_0` for the 1D compressible Euler state `u = [ρ, ρ v, e]`. -/
def euler1DVelocity (u : Fin 3 → ℝ) : ℝ := u 1 / u 0
theorem euler1DVelocity_def (u : Fin 3 → ℝ) : euler1DVelocity u = u 1 / u 0 := rfl
/-- Ideal-gas pressure `p = (γ - 1) (e - (1 / 2) ρ v^2)` for the 1D compressible Euler state. -/
def euler1DPressure (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  (γ - 1) * (u 2 - (1 / 2) * u 0 * (euler1DVelocity u) ^ 2)
theorem euler1DPressure_def (γ : ℝ) (u : Fin 3 → ℝ) :
    euler1DPressure γ u = (γ - 1) * (u 2 - (1 / 2) * u 0 * (euler1DVelocity u) ^ 2) := rfl

/-- Convective flux `f(u) = [ρ v, ρ v^2 + p, v (e + p)]^⊤ ∈ ℝ^{3 × 1}` for 1D Euler. -/
def euler1DFlux (γ : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ ![u 1, u 0 * (euler1DVelocity u) ^ 2 + euler1DPressure γ u,
    euler1DVelocity u * (u 2 + euler1DPressure γ u)] i
theorem euler1DFlux_def (γ : ℝ) (u : Fin 3 → ℝ) : euler1DFlux γ u = Matrix.of fun i _ ↦
    ![u 1, u 0 * (euler1DVelocity u) ^ 2 + euler1DPressure γ u,
      euler1DVelocity u * (u 2 + euler1DPressure γ u)] i := rfl
@[simp, grind =] theorem euler1DFlux_apply_zero (γ : ℝ) (u : Fin 3 → ℝ) (j : Fin 1) :
    euler1DFlux γ u 0 j = u 1 := rfl
@[simp, grind =] theorem euler1DFlux_apply_one (γ : ℝ) (u : Fin 3 → ℝ) (j : Fin 1) :
    euler1DFlux γ u 1 j = u 0 * (euler1DVelocity u) ^ 2 + euler1DPressure γ u := rfl
@[simp, grind =] theorem euler1DFlux_apply_two (γ : ℝ) (u : Fin 3 → ℝ) (j : Fin 1) :
    euler1DFlux γ u 2 j = euler1DVelocity u * (u 2 + euler1DPressure γ u) := rfl

/-- Conserved 1D Euler state `[ρ, ρ v, p / (γ - 1) + (1 / 2) ρ v^2]^⊤` from `(ρ, v, p)`. -/
def euler1DConsOfPrim (γ ρ v p : ℝ) : Fin 3 → ℝ := ![ρ, ρ * v, p / (γ - 1) + (1 / 2) * ρ * v ^ 2]
theorem euler1DConsOfPrim_def (γ ρ v p : ℝ) :
    euler1DConsOfPrim γ ρ v p = ![ρ, ρ * v, p / (γ - 1) + (1 / 2) * ρ * v ^ 2] := rfl
@[simp, grind =] theorem euler1DConsOfPrim_zero (γ ρ v p : ℝ) :
    euler1DConsOfPrim γ ρ v p 0 = ρ := rfl
@[simp, grind =] theorem euler1DConsOfPrim_one (γ ρ v p : ℝ) :
    euler1DConsOfPrim γ ρ v p 1 = ρ * v := rfl
@[simp, grind =] theorem euler1DConsOfPrim_two (γ ρ v p : ℝ) :
    euler1DConsOfPrim γ ρ v p 2 = p / (γ - 1) + (1 / 2) * ρ * v ^ 2 := rfl
/-- Recovery of velocity `v` from conserved primitive state `euler1DConsOfPrim γ ρ v p` when
`0 < ρ`. -/
theorem euler1DVelocity_consOfPrim {ρ : ℝ} (hρ : 0 < ρ) (γ v p : ℝ) :
    euler1DVelocity (euler1DConsOfPrim γ ρ v p) = v := by
  rw [euler1DVelocity_def, euler1DConsOfPrim_zero, euler1DConsOfPrim_one,
    mul_div_cancel_left₀ v hρ.ne']
/-- Recovery of pressure `p` from conserved primitive state `euler1DConsOfPrim γ ρ v p` when
`1 < γ` and `0 < ρ`. -/
theorem euler1DPressure_consOfPrim {γ ρ : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (v p : ℝ) :
    euler1DPressure γ (euler1DConsOfPrim γ ρ v p) = p := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  rw [euler1DPressure_def, euler1DVelocity_consOfPrim hρ, euler1DConsOfPrim_zero,
    euler1DConsOfPrim_two]; field_simp; ring
/-- Evaluation of `euler1DFlux γ` on primitive state `euler1DConsOfPrim γ ρ v p` when `1 < γ`
and `0 < ρ`. -/
theorem euler1DFlux_consOfPrim {γ ρ : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (v p : ℝ) :
    (fun i ↦ euler1DFlux γ (euler1DConsOfPrim γ ρ v p) i 0) =
      ![ρ * v, ρ * v ^ 2 + p, v * (p * γ / (γ - 1) + (1 / 2) * ρ * v ^ 2)] := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  funext i; fin_cases i
  · simp
  · simp [euler1DVelocity_consOfPrim hρ, euler1DPressure_consOfPrim hγ hρ]
  · change euler1DFlux γ (euler1DConsOfPrim γ ρ v p) 2 0 =
      v * (p * γ / (γ - 1) + (1 / 2) * ρ * v ^ 2)
    rw [euler1DFlux_apply_two, euler1DVelocity_consOfPrim hρ, euler1DPressure_consOfPrim hγ hρ,
      euler1DConsOfPrim_two]; field_simp; ring

/-- Acoustic sound speed `c = √(γ p / ρ)` for 1D Euler. -/
def eulerSoundSpeed (γ ρ p : ℝ) : ℝ := Real.sqrt (γ * p / ρ)
theorem eulerSoundSpeed_def (γ ρ p : ℝ) : eulerSoundSpeed γ ρ p = Real.sqrt (γ * p / ρ) := rfl
/-- Strict positivity of sound speed `eulerSoundSpeed γ ρ p` when `1 < γ`, `0 < ρ`, `0 < p`. -/
theorem eulerSoundSpeed_pos {γ ρ p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    0 < eulerSoundSpeed γ ρ p := Real.sqrt_pos.mpr (by positivity)
/-- Identity `(eulerSoundSpeed γ ρ p)^2 = γ * p / ρ` for nonnegative `γ, ρ, p`. -/
theorem eulerSoundSpeed_sq {γ ρ p : ℝ} (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (hp : 0 ≤ p) :
    (eulerSoundSpeed γ ρ p) ^ 2 = γ * p / ρ := Real.sq_sqrt (by positivity)
/-- Total specific enthalpy `H = c^2 / (γ - 1) + v^2 / 2` for 1D Euler. -/
def eulerTotalEnthalpy (γ v c : ℝ) : ℝ := c ^ 2 / (γ - 1) + v ^ 2 / 2
theorem eulerTotalEnthalpy_def (γ v c : ℝ) :
    eulerTotalEnthalpy γ v c = c ^ 2 / (γ - 1) + v ^ 2 / 2 := rfl

/-- Conserved-variable flux Jacobian matrix `∂f / ∂u ∈ ℝ^{3 × 3}` of 1D Euler. -/
def euler1DJacobian (γ v c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let H := eulerTotalEnthalpy γ v c
  Matrix.of fun i j ↦ ![![0, 1, 0], ![(γ - 3) / 2 * v ^ 2, (3 - γ) * v, γ - 1],
    ![v * ((γ - 1) / 2 * v ^ 2 - H), H - (γ - 1) * v ^ 2, γ * v]] i j
theorem euler1DJacobian_def (γ v c : ℝ) :
    euler1DJacobian γ v c = let H := eulerTotalEnthalpy γ v c
      Matrix.of fun i j ↦ ![![0, 1, 0], ![(γ - 3) / 2 * v ^ 2, (3 - γ) * v, γ - 1],
        ![v * ((γ - 1) / 2 * v ^ 2 - H), H - (γ - 1) * v ^ 2, γ * v]] i j := rfl

/-- `euler1DJacobian γ v c` matches the exact directional derivative of `euler1DFlux γ` at every
admissible state `u = euler1DConsOfPrim γ ρ v p` (`1 < γ`, `0 < ρ`, `0 < p`). -/
theorem hasDerivAt_euler1DFlux_consOfPrim {γ ρ p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (hp : 0 < p)
    (v : ℝ) (δ : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ euler1DFlux γ (euler1DConsOfPrim γ ρ v p + s • δ) i 0)
      ((euler1DJacobian γ v (eulerSoundSpeed γ ρ p)).mulVec δ i) 0 := by
  let u := euler1DConsOfPrim γ ρ v p
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hc2 : (eulerSoundSpeed γ ρ p) ^ 2 = γ * p / ρ := eulerSoundSpeed_sq (by linarith) hρ.le hp.le
  have hwi : ∀ k : Fin 3, HasDerivAt (fun s : ℝ ↦ (u + s • δ) k) (δ k) 0 := fun k ↦
    ((((hasDerivAt_id (0 : ℝ)).const_mul (δ k)).const_add (u k)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only; simp [mul_comm])).congr_deriv (by ring)
  have hu0 : (u + (0 : ℝ) • δ) 0 = ρ := by simp [u]
  have hvel : HasDerivAt (fun s : ℝ ↦ euler1DVelocity (u + s • δ))
      ((δ 1 * ρ - ρ * v * δ 0) / ρ ^ 2) 0 :=
    ((hwi 1).fun_div (hwi 0) (by rw [hu0]; exact hρ0)).congr_deriv (by simp [u])
  have hvel_at : euler1DVelocity (u + (0 : ℝ) • δ) = v := by
    simpa [u] using euler1DVelocity_consOfPrim hρ γ v p
  have hke : HasDerivAt (fun s : ℝ ↦ (u + s • δ) 0 * (euler1DVelocity (u + s • δ)) ^ 2)
      (δ 0 * v ^ 2 + ρ * (2 * v * ((δ 1 * ρ - ρ * v * δ 0) / ρ ^ 2))) 0 :=
    ((hwi 0).mul (hvel.fun_pow 2)).congr_deriv (by rw [hu0, hvel_at]; norm_num)
  have hpres : HasDerivAt (fun s : ℝ ↦ euler1DPressure γ (u + s • δ)) ((γ - 1) * (δ 2 - (1 / 2) *
      (δ 0 * v ^ 2 + ρ * (2 * v * ((δ 1 * ρ - ρ * v * δ 0) / ρ ^ 2))))) 0 :=
    (((hwi 2).fun_sub (hke.const_mul (1 / 2))).const_mul (γ - 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only; rw [euler1DPressure_def, mul_assoc])
  fin_cases i
  · exact (hwi 1).congr_deriv
      (by simp [euler1DJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  · refine (hke.fun_add hpres).congr_deriv ?_
    simp [euler1DJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; field_simp; ring
  · refine (hvel.mul ((hwi 2).fun_add hpres)).congr_deriv ?_
    have hep : (u + (0 : ℝ) • δ) 2 + euler1DPressure γ (u + (0 : ℝ) • δ) =
        p / (γ - 1) + (1 / 2) * ρ * v ^ 2 + p := by simp [u, euler1DPressure_consOfPrim hγ hρ]
    rw [hvel_at, hep]; simp [euler1DJacobian_def, eulerTotalEnthalpy_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, hc2]; field_simp; ring

/-- Matrix of right eigenvectors `[r_1 | r_2 | r_3] ∈ ℝ^{3 × 3}` of `euler1DJacobian γ v c`. -/
def euler1DRightEigenvectors (γ v c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let H := eulerTotalEnthalpy γ v c
  Matrix.of fun i j ↦ ![![1, 1, 1], ![v - c, v, v + c], ![H - v * c, v ^ 2 / 2, H + v * c]] i j
theorem euler1DRightEigenvectors_def (γ v c : ℝ) :
    euler1DRightEigenvectors γ v c = let H := eulerTotalEnthalpy γ v c
      Matrix.of fun i j ↦
        ![![1, 1, 1], ![v - c, v, v + c], ![H - v * c, v ^ 2 / 2, H + v * c]] i j := rfl

/-- First right eigenpair of `euler1DJacobian γ v c` with wave speed `v - c` (`γ ≠ 1`). -/
theorem euler1DJacobian_mulVec_eig1 {γ : ℝ} (hγ : γ ≠ 1) (v c : ℝ) :
    (euler1DJacobian γ v c).mulVec ![1, v - c, eulerTotalEnthalpy γ v c - v * c] =
      (v - c) • ![1, v - c, eulerTotalEnthalpy γ v c - v * c] := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext i; fin_cases i <;> simp [euler1DJacobian_def, eulerTotalEnthalpy_def, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three] <;> field_simp <;> ring
/-- Second right eigenpair of `euler1DJacobian γ v c` with contact wave speed `v`. -/
theorem euler1DJacobian_mulVec_eig2 (γ v c : ℝ) :
    (euler1DJacobian γ v c).mulVec ![1, v, v ^ 2 / 2] = v • ![1, v, v ^ 2 / 2] := by
  ext i; fin_cases i <;>
    simp [euler1DJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
/-- Third right eigenpair of `euler1DJacobian γ v c` with wave speed `v + c` (`γ ≠ 1`). -/
theorem euler1DJacobian_mulVec_eig3 {γ : ℝ} (hγ : γ ≠ 1) (v c : ℝ) :
    (euler1DJacobian γ v c).mulVec ![1, v + c, eulerTotalEnthalpy γ v c + v * c] =
      (v + c) • ![1, v + c, eulerTotalEnthalpy γ v c + v * c] := by
  have hjac : euler1DJacobian γ v (-c) = euler1DJacobian γ v c := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [euler1DJacobian_def, eulerTotalEnthalpy_def]
  simpa [hjac, eulerTotalEnthalpy_def, sub_neg_eq_add] using euler1DJacobian_mulVec_eig1 hγ v (-c)

/-- Matrix right-eigenvector identity `A R = R diag(v - c, v, v + c)` for `euler1DJacobian`. -/
theorem euler1DJacobian_mulVec_rightEigenvectors {γ : ℝ} (hγ : γ ≠ 1) (v c : ℝ) :
    euler1DJacobian γ v c * euler1DRightEigenvectors γ v c =
      euler1DRightEigenvectors γ v c * Matrix.diagonal ![v - c, v, v + c] := by
  ext i j
  fin_cases j
  · have he := congr_fun (euler1DJacobian_mulVec_eig1 hγ v c) i
    fin_cases i <;> simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      euler1DRightEigenvectors_def, Matrix.mul_diagonal, mul_comm] using he
  · have he := congr_fun (euler1DJacobian_mulVec_eig2 γ v c) i
    fin_cases i <;> simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      euler1DRightEigenvectors_def, Matrix.mul_diagonal, mul_comm] using he
  · have he := congr_fun (euler1DJacobian_mulVec_eig3 hγ v c) i
    fin_cases i <;> simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      euler1DRightEigenvectors_def, Matrix.mul_diagonal, mul_comm] using he

/-- Exact determinant formula `(euler1DRightEigenvectors γ v c).det = 2 c^3 / (γ - 1)`. -/
theorem det_euler1DRightEigenvectors (γ v c : ℝ) :
    (euler1DRightEigenvectors γ v c).det = 2 * c ^ 3 / (γ - 1) := by
  rw [euler1DRightEigenvectors_def, Matrix.det_fin_three]; simp [eulerTotalEnthalpy_def]; ring
/-- Strict positivity of `det (euler1DRightEigenvectors γ v c)` when `1 < γ` and `0 < c`. -/
theorem det_euler1DRightEigenvectors_pos {γ c : ℝ} (hγ : 1 < γ) (hc : 0 < c) (v : ℝ) :
    0 < (euler1DRightEigenvectors γ v c).det := by
  rw [det_euler1DRightEigenvectors]; have : 0 < γ - 1 := sub_pos.mpr hγ; positivity
/-- Invertibility `IsUnit (euler1DRightEigenvectors γ v c)` for `1 < γ` and `0 < c`. -/
theorem isUnit_euler1DRightEigenvectors {γ c : ℝ} (hγ : 1 < γ) (hc : 0 < c) (v : ℝ) :
    IsUnit (euler1DRightEigenvectors γ v c) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (det_euler1DRightEigenvectors_pos hγ hc v).ne'.isUnit
/-- Similarity diagonalization `R⁻¹ A R = diag(v - c, v, v + c)` proving strict hyperbolicity of
1D compressible Euler (`1 < γ`, `0 < c`). -/
theorem euler1DRightEigenvectors_inv_mul_jacobian_mul {γ c : ℝ} (hγ : 1 < γ) (hc : 0 < c)
    (v : ℝ) :
    (euler1DRightEigenvectors γ v c)⁻¹ * euler1DJacobian γ v c *
        euler1DRightEigenvectors γ v c =
      Matrix.diagonal ![v - c, v, v + c] := by
  rw [Matrix.mul_assoc, euler1DJacobian_mulVec_rightEigenvectors hγ.ne' v c, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (det_euler1DRightEigenvectors_pos hγ hc v).ne'.isUnit, Matrix.one_mul]
/-- Exact maximum wave speed `max(|v - c|, |v|, |v + c|) = |v| + c` for `0 ≤ c`. -/
theorem euler1D_maxWaveSpeed (v : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    max (max |v - c| |v|) |v + c| = |v| + c := by
  refine le_antisymm (max_le (max_le ((abs_sub v c).trans_eq (by rw [abs_of_nonneg hc]))
    (by linarith)) ((abs_add_le v c).trans_eq (by rw [abs_of_nonneg hc]))) ?_
  rcases le_total 0 v with hv | hv
  · rw [show |v| + c = |v + c| by rw [abs_of_nonneg hv, abs_of_nonneg (by linarith)]]
    exact le_max_right _ _
  · rw [show |v| + c = |v - c| by rw [abs_of_nonpos hv, abs_of_nonpos (by linarith)]; ring]
    exact (le_max_left _ _).trans (le_max_left _ _)
end Euler1D

/-! ### 2D KPP Rotating-Wave Flux -/

section KPP2D

/-- 2D non-convex KPP rotating-wave flux `f(u) = [sin u, cos u] ∈ ℝ^{1 × 2}`. -/
def kpp2DFlux (u : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ Fin.cases (Real.sin (u 0)) (fun _ ↦ Real.cos (u 0)) j
theorem kpp2DFlux_def (u : Fin 1 → ℝ) :
    kpp2DFlux u = Matrix.of fun _ j ↦ Fin.cases (Real.sin (u 0)) (fun _ ↦ Real.cos (u 0)) j := rfl
@[simp, grind =] theorem kpp2DFlux_apply_zero (u : Fin 1 → ℝ) (i : Fin 1) :
    kpp2DFlux u i 0 = Real.sin (u 0) := rfl
@[simp, grind =] theorem kpp2DFlux_apply_one (u : Fin 1 → ℝ) (i : Fin 1) :
    kpp2DFlux u i 1 = Real.cos (u 0) := rfl
/-- `2π`-periodicity of `kpp2DFlux` in the scalar state variable. -/
theorem kpp2DFlux_add_two_pi (u : Fin 1 → ℝ) :
    kpp2DFlux (fun _ ↦ u 0 + 2 * Real.pi) = kpp2DFlux u := by
  ext i j; fin_cases j <;> simp [Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Non-convexity of `Real.sin` on `ℝ`. -/
theorem not_convexOn_sin_univ : ¬ ConvexOn ℝ Set.univ Real.sin := fun h ↦ by
  have hmid := h.2 (mem_univ (0 : ℝ)) (mem_univ Real.pi)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • Real.pi = Real.pi / 2 by simp [smul_eq_mul]; ring,
    Real.sin_pi_div_two, Real.sin_zero, Real.sin_pi] at hmid; norm_num at hmid
/-- Non-concavity of `Real.sin` on `ℝ`. -/
theorem not_concaveOn_sin_univ : ¬ ConcaveOn ℝ Set.univ Real.sin := fun h ↦ by
  have hmid := h.2 (mem_univ Real.pi) (mem_univ (2 * Real.pi))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • Real.pi + (1 / 2 : ℝ) • (2 * Real.pi) = Real.pi + Real.pi / 2 by
      simp [smul_eq_mul]; ring,
    Real.sin_add_pi_div_two, Real.cos_pi, Real.sin_pi, Real.sin_two_pi] at hmid; norm_num at hmid
/-- Non-convexity of `Real.cos` on `ℝ`. -/
theorem not_convexOn_cos_univ : ¬ ConvexOn ℝ Set.univ Real.cos := fun h ↦ by
  have hmid := h.2 (mem_univ (-(Real.pi / 2))) (mem_univ (Real.pi / 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (-(Real.pi / 2)) + (1 / 2 : ℝ) • (Real.pi / 2) = 0 by simp [smul_eq_mul],
    Real.cos_zero, Real.cos_neg, Real.cos_pi_div_two] at hmid; norm_num at hmid
/-- Non-concavity of `Real.cos` on `ℝ`. -/
theorem not_concaveOn_cos_univ : ¬ ConcaveOn ℝ Set.univ Real.cos := fun h ↦ by
  have hmid := h.2 (mem_univ (0 : ℝ)) (mem_univ (2 * Real.pi))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 * Real.pi) = Real.pi by simp [smul_eq_mul],
    Real.cos_pi, Real.cos_zero, Real.cos_two_pi] at hmid; norm_num at hmid
/-- Neither coordinate component of `kpp2DFlux` is convex on `ℝ`. -/
theorem kpp2DFlux_components_not_convexOn :
    ¬ ConvexOn ℝ Set.univ (fun s ↦ kpp2DFlux (fun _ ↦ s) 0 0) ∧
      ¬ ConvexOn ℝ Set.univ (fun s ↦ kpp2DFlux (fun _ ↦ s) 0 1) :=
  ⟨not_convexOn_sin_univ, not_convexOn_cos_univ⟩
/-- Unit Euclidean propagation speed `(sin' s)^2 + (cos' s)^2 = 1` of the KPP flux Jacobian. -/
theorem deriv_sin_sq_add_deriv_cos_sq (s : ℝ) :
    (deriv Real.sin s) ^ 2 + (deriv Real.cos s) ^ 2 = 1 := by
  rw [(Real.hasDerivAt_sin s).deriv, (Real.hasDerivAt_cos s).deriv, neg_sq, Real.cos_sq_add_sin_sq]
end KPP2D

/-! ### 2D Compressible Euler System, `O(2)` Equivariance, and Contact-Wave Separation -/

section Euler2D
/-- First velocity component `v_1 = u_1 / u_0` for 2D compressible Euler. -/
def euler2DVel1 (u : Fin 4 → ℝ) : ℝ := u 1 / u 0
theorem euler2DVel1_def (u : Fin 4 → ℝ) : euler2DVel1 u = u 1 / u 0 := rfl
/-- Second velocity component `v_2 = u_2 / u_0` for 2D compressible Euler. -/
def euler2DVel2 (u : Fin 4 → ℝ) : ℝ := u 2 / u 0
theorem euler2DVel2_def (u : Fin 4 → ℝ) : euler2DVel2 u = u 2 / u 0 := rfl
/-- Ideal-gas pressure `p = (γ - 1) (e - (1 / 2) ρ (v_1^2 + v_2^2))` for 2D Euler. -/
def euler2DPressure (γ : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  (γ - 1) * (u 3 - (1 / 2) * u 0 * ((euler2DVel1 u) ^ 2 + (euler2DVel2 u) ^ 2))
theorem euler2DPressure_def (γ : ℝ) (u : Fin 4 → ℝ) : euler2DPressure γ u =
    (γ - 1) * (u 3 - (1 / 2) * u 0 * ((euler2DVel1 u) ^ 2 + (euler2DVel2 u) ^ 2)) := rfl

/-- Physical 2D compressible Euler flux `f(u) ∈ ℝ^{4 × 2}` with symmetric momentum flux tensor
`ρ v ⊗ v + p I_2`. -/
def euler2DFlux (γ : ℝ) (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  let v₁ := euler2DVel1 u; let v₂ := euler2DVel2 u; let p := euler2DPressure γ u
  Matrix.of fun i j ↦ Fin.cases ![u 1, u 0 * v₁ ^ 2 + p, u 0 * v₁ * v₂, v₁ * (u 3 + p)]
    (fun _ ↦ ![u 2, u 0 * v₁ * v₂, u 0 * v₂ ^ 2 + p, v₂ * (u 3 + p)]) j i
theorem euler2DFlux_def (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DFlux γ u = let v₁ := euler2DVel1 u; let v₂ := euler2DVel2 u; let p := euler2DPressure γ u
      Matrix.of fun i j ↦ Fin.cases ![u 1, u 0 * v₁ ^ 2 + p, u 0 * v₁ * v₂, v₁ * (u 3 + p)]
        (fun _ ↦ ![u 2, u 0 * v₁ * v₂, u 0 * v₂ ^ 2 + p, v₂ * (u 3 + p)]) j i := rfl
@[simp, grind =] theorem euler2DFlux_col0 (γ : ℝ) (u : Fin 4 → ℝ) (i : Fin 4) :
    euler2DFlux γ u i 0 = ![u 1, u 0 * (euler2DVel1 u) ^ 2 + euler2DPressure γ u,
      u 0 * euler2DVel1 u * euler2DVel2 u, euler2DVel1 u * (u 3 + euler2DPressure γ u)] i := rfl
@[simp, grind =] theorem euler2DFlux_col1 (γ : ℝ) (u : Fin 4 → ℝ) (i : Fin 4) :
    euler2DFlux γ u i 1 = ![u 2, u 0 * euler2DVel1 u * euler2DVel2 u,
      u 0 * (euler2DVel2 u) ^ 2 + euler2DPressure γ u,
      euler2DVel2 u * (u 3 + euler2DPressure γ u)] i := rfl

/-- Literal `4 × 2` flux matrix with entries `(1, 1)` and `(2, 1)` transposed to `ρ v_2^2 + p` and
`ρ v_1 v_2`. -/
def euler2DFluxLiteral (γ : ℝ) (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  let v₁ := euler2DVel1 u; let v₂ := euler2DVel2 u; let p := euler2DPressure γ u
  Matrix.of fun i j ↦ Fin.cases ![u 1, u 0 * v₁ ^ 2 + p, u 0 * v₁ * v₂, v₁ * (u 3 + p)]
    (fun _ ↦ ![u 2, u 0 * v₂ ^ 2 + p, u 0 * v₁ * v₂, v₂ * (u 3 + p)]) j i
theorem euler2DFluxLiteral_def (γ : ℝ) (u : Fin 4 → ℝ) :
    euler2DFluxLiteral γ u =
      let v₁ := euler2DVel1 u; let v₂ := euler2DVel2 u; let p := euler2DPressure γ u
      Matrix.of fun i j ↦ Fin.cases ![u 1, u 0 * v₁ ^ 2 + p, u 0 * v₁ * v₂, v₁ * (u 3 + p)]
        (fun _ ↦ ![u 2, u 0 * v₂ ^ 2 + p, u 0 * v₁ * v₂, v₂ * (u 3 + p)]) j i := rfl
@[simp, grind =] theorem euler2DFluxLiteral_col0 (γ : ℝ) (u : Fin 4 → ℝ) (i : Fin 4) :
    euler2DFluxLiteral γ u i 0 = euler2DFlux γ u i 0 := rfl
@[simp, grind =] theorem euler2DFluxLiteral_col1 (γ : ℝ) (u : Fin 4 → ℝ) (i : Fin 4) :
    euler2DFluxLiteral γ u i 1 = ![u 2, u 0 * (euler2DVel2 u) ^ 2 + euler2DPressure γ u,
      u 0 * euler2DVel1 u * euler2DVel2 u, euler2DVel2 u * (u 3 + euler2DPressure γ u)] i := rfl

/-- Conserved 2D Euler state `[ρ, ρ v_1, ρ v_2, p / (γ - 1) + (1 / 2) ρ (v_1^2 + v_2^2)]^⊤`. -/
def euler2DConsOfPrim (γ ρ v₁ v₂ p : ℝ) : Fin 4 → ℝ :=
  ![ρ, ρ * v₁, ρ * v₂, p / (γ - 1) + (1 / 2) * ρ * (v₁ ^ 2 + v₂ ^ 2)]
theorem euler2DConsOfPrim_def (γ ρ v₁ v₂ p : ℝ) :
    euler2DConsOfPrim γ ρ v₁ v₂ p =
      ![ρ, ρ * v₁, ρ * v₂, p / (γ - 1) + (1 / 2) * ρ * (v₁ ^ 2 + v₂ ^ 2)] := rfl
@[simp, grind =] theorem euler2DConsOfPrim_zero (γ ρ v₁ v₂ p : ℝ) :
    euler2DConsOfPrim γ ρ v₁ v₂ p 0 = ρ := rfl
@[simp, grind =] theorem euler2DConsOfPrim_one (γ ρ v₁ v₂ p : ℝ) :
    euler2DConsOfPrim γ ρ v₁ v₂ p 1 = ρ * v₁ := rfl
@[simp, grind =] theorem euler2DConsOfPrim_two (γ ρ v₁ v₂ p : ℝ) :
    euler2DConsOfPrim γ ρ v₁ v₂ p 2 = ρ * v₂ := rfl
@[simp, grind =] theorem euler2DConsOfPrim_three (γ ρ v₁ v₂ p : ℝ) :
    euler2DConsOfPrim γ ρ v₁ v₂ p 3 = p / (γ - 1) + (1 / 2) * ρ * (v₁ ^ 2 + v₂ ^ 2) := rfl

/-- Recovery of `v_1` from conserved 2D Euler state `euler2DConsOfPrim γ ρ v₁ v₂ p` (`0 < ρ`). -/
theorem euler2DVel1_consOfPrim {ρ : ℝ} (hρ : 0 < ρ) (γ v₁ v₂ p : ℝ) :
    euler2DVel1 (euler2DConsOfPrim γ ρ v₁ v₂ p) = v₁ := by
  rw [euler2DVel1_def, euler2DConsOfPrim_zero, euler2DConsOfPrim_one,
    mul_div_cancel_left₀ v₁ hρ.ne']
/-- Recovery of `v_2` from conserved 2D Euler state `euler2DConsOfPrim γ ρ v₁ v₂ p` (`0 < ρ`). -/
theorem euler2DVel2_consOfPrim {ρ : ℝ} (hρ : 0 < ρ) (γ v₁ v₂ p : ℝ) :
    euler2DVel2 (euler2DConsOfPrim γ ρ v₁ v₂ p) = v₂ := by
  rw [euler2DVel2_def, euler2DConsOfPrim_zero, euler2DConsOfPrim_two,
    mul_div_cancel_left₀ v₂ hρ.ne']
/-- Recovery of pressure `p` from conserved 2D Euler state `euler2DConsOfPrim γ ρ v₁ v₂ p`
(`1 < γ`, `0 < ρ`). -/
theorem euler2DPressure_consOfPrim {γ ρ : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (v₁ v₂ p : ℝ) :
    euler2DPressure γ (euler2DConsOfPrim γ ρ v₁ v₂ p) = p := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  rw [euler2DPressure_def, euler2DVel1_consOfPrim hρ, euler2DVel2_consOfPrim hρ,
    euler2DConsOfPrim_zero, euler2DConsOfPrim_three]; field_simp; ring

/-- Planar embedding `[ρ, ρ v, 0, e]^⊤` of a 1D Euler state along the `x_1`-axis. -/
def eulerEmbedX1 (u : Fin 3 → ℝ) : Fin 4 → ℝ := ![u 0, u 1, 0, u 2]
theorem eulerEmbedX1_def (u : Fin 3 → ℝ) : eulerEmbedX1 u = ![u 0, u 1, 0, u 2] := rfl
/-- Planar embedding `[ρ, 0, ρ v, e]^⊤` of a 1D Euler state along the `x_2`-axis. -/
def eulerEmbedX2 (u : Fin 3 → ℝ) : Fin 4 → ℝ := ![u 0, 0, u 1, u 2]
theorem eulerEmbedX2_def (u : Fin 3 → ℝ) : eulerEmbedX2 u = ![u 0, 0, u 1, u 2] := rfl

/-- Reduction of `euler2DFlux` on `eulerEmbedX1 u` to the 1D Euler flux along `x_1`. -/
theorem euler2DFlux_embedX1 (γ : ℝ) (u : Fin 3 → ℝ) :
    (fun i ↦ euler2DFlux γ (eulerEmbedX1 u) i 0) =
        ![euler1DFlux γ u 0 0, euler1DFlux γ u 1 0, 0, euler1DFlux γ u 2 0] ∧
      (fun i ↦ euler2DFlux γ (eulerEmbedX1 u) i 1) = ![0, 0, euler1DPressure γ u, 0] := by
  constructor <;> funext i <;> fin_cases i <;> simp [eulerEmbedX1_def, euler2DPressure_def,
    euler1DPressure_def, euler2DVel1_def, euler2DVel2_def, euler1DVelocity_def]
/-- Reduction of `euler2DFlux` on `eulerEmbedX2 u` to the 1D Euler flux along `x_2`. -/
theorem euler2DFlux_embedX2 (γ : ℝ) (u : Fin 3 → ℝ) :
    (fun i ↦ euler2DFlux γ (eulerEmbedX2 u) i 1) =
        ![euler1DFlux γ u 0 0, 0, euler1DFlux γ u 1 0, euler1DFlux γ u 2 0] ∧
      (fun i ↦ euler2DFlux γ (eulerEmbedX2 u) i 0) = ![0, euler1DPressure γ u, 0, 0] := by
  constructor <;> funext i <;> fin_cases i <;> simp [eulerEmbedX2_def, euler2DPressure_def,
    euler1DPressure_def, euler2DVel1_def, euler2DVel2_def, euler1DVelocity_def]

/-- Block-diagonal state transformation `diag(1, Q, 1) ∈ ℝ^{4 × 4}` rotating planar momentum. -/
def euler2DStateRot (Q : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    ![![1, 0, 0, 0], ![0, Q 0 0, Q 0 1, 0], ![0, Q 1 0, Q 1 1, 0], ![0, 0, 0, 1]] i j
theorem euler2DStateRot_def (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    euler2DStateRot Q = Matrix.of fun i j ↦
      ![![1, 0, 0, 0], ![0, Q 0 0, Q 0 1, 0], ![0, Q 1 0, Q 1 1, 0], ![0, 0, 0, 1]] i j := rfl

private lemma orth2_col_rels {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q * Q.transpose = 1) :
    (Q 0 0) ^ 2 + (Q 0 1) ^ 2 = 1 ∧ Q 0 0 * Q 1 0 + Q 0 1 * Q 1 1 = 0 ∧
      (Q 1 0) ^ 2 + (Q 1 1) ^ 2 = 1 ∧ (Q 0 0) ^ 2 + (Q 1 0) ^ 2 = 1 ∧
      (Q 0 1) ^ 2 + (Q 1 1) ^ 2 = 1 ∧ Q 0 0 * Q 0 1 + Q 1 0 * Q 1 1 = 0 := by
  have h00 : (Q 0 0) ^ 2 + (Q 0 1) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using congr_fun (congr_fun hQ 0) 0
  have h01 : Q 0 0 * Q 1 0 + Q 0 1 * Q 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hQ 0) 1
  have h11 : (Q 1 0) ^ 2 + (Q 1 1) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using congr_fun (congr_fun hQ 1) 1
  have hlag : (((Q 0 0) ^ 2 + (Q 1 0) ^ 2) - ((Q 0 1) ^ 2 + (Q 1 1) ^ 2)) ^ 2 +
      4 * (Q 0 0 * Q 0 1 + Q 1 0 * Q 1 1) ^ 2 = 0 := by
    linear_combination ((Q 0 0 ^ 2 + Q 0 1 ^ 2) + (Q 1 0 ^ 2 + Q 1 1 ^ 2) + 2) * (h00 + h11) -
      4 * (Q 1 0 ^ 2 + Q 1 1 ^ 2) * h00 - 4 * h11 + 4 * (Q 0 0 * Q 1 0 + Q 0 1 * Q 1 1) * h01
  have hsq1 := sq_nonneg (((Q 0 0) ^ 2 + (Q 1 0) ^ 2) - ((Q 0 1) ^ 2 + (Q 1 1) ^ 2))
  have hsq2 := sq_nonneg (Q 0 0 * Q 0 1 + Q 1 0 * Q 1 1)
  have hc0 : Q 0 0 * Q 0 1 + Q 1 0 * Q 1 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hd0 : ((Q 0 0) ^ 2 + (Q 1 0) ^ 2) - ((Q 0 1) ^ 2 + (Q 1 1) ^ 2) = 0 :=
    sq_eq_zero_iff.mp (by linarith)
  exact ⟨h00, h01, h11, by linarith, by linarith, hc0⟩

/-- Full `O(2)` rotational and reflectional equivariance of `euler2DFlux` (`Q * Q^⊤ = I_2`). -/
theorem euler2DFlux_stateRot (γ : ℝ) (u : Fin 4 → ℝ) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q * Q.transpose = 1) : euler2DFlux γ ((euler2DStateRot Q).mulVec u) =
      euler2DStateRot Q * euler2DFlux γ u * Q.transpose := by
  obtain ⟨hr0, hr01, hr1, hc0, hc1, hc01⟩ := orth2_col_rels hQ
  let u' := (euler2DStateRot Q).mulVec u
  have hu' : u' 0 = u 0 ∧ u' 1 = Q 0 0 * u 1 + Q 0 1 * u 2 ∧
      u' 2 = Q 1 0 * u 1 + Q 1 1 * u 2 ∧ u' 3 = u 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [u', euler2DStateRot_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rcases hu' with ⟨hu'0, hu'1, hu'2, hu'3⟩
  have hv1 : euler2DVel1 u' = Q 0 0 * euler2DVel1 u + Q 0 1 * euler2DVel2 u := by
    rw [euler2DVel1_def, euler2DVel1_def, euler2DVel2_def, hu'0, hu'1, add_div, mul_div_assoc,
      mul_div_assoc]
  have hv2 : euler2DVel2 u' = Q 1 0 * euler2DVel1 u + Q 1 1 * euler2DVel2 u := by
    rw [euler2DVel2_def, euler2DVel1_def, euler2DVel2_def, hu'0, hu'2, add_div, mul_div_assoc,
      mul_div_assoc]
  have hke : (Q 0 0 * euler2DVel1 u + Q 0 1 * euler2DVel2 u) ^ 2 +
      (Q 1 0 * euler2DVel1 u + Q 1 1 * euler2DVel2 u) ^ 2 =
      (euler2DVel1 u) ^ 2 + (euler2DVel2 u) ^ 2 := by
    linear_combination (euler2DVel1 u) ^ 2 * hc0 + (euler2DVel2 u) ^ 2 * hc1 +
      2 * euler2DVel1 u * euler2DVel2 u * hc01
  have hp : euler2DPressure γ u' = euler2DPressure γ u := by
    rw [euler2DPressure_def, euler2DPressure_def, hu'0, hu'3, hv1, hv2, hke]
  ext i j; fin_cases j <;> fin_cases i <;>
    change euler2DFlux γ u' _ _ = (euler2DStateRot Q * euler2DFlux γ u * Q.transpose) _ _ <;>
    simp [euler2DStateRot_def, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
      hu'0, hu'1, hu'2, hu'3, hv1, hv2, hp]
  · ring
  · linear_combination -euler2DPressure γ u * hr0
  · linear_combination -euler2DPressure γ u * hr01
  · ring
  · ring
  · linear_combination -euler2DPressure γ u * hr01
  · linear_combination -euler2DPressure γ u * hr1
  · ring

/-- Smooth `(1, 1)`-periodic `x_2`-contact wave with `ρ = 2 + sin(2π(x_2 - t)) ≥ 1`, `v = (0, 1)`,
`p = 1`, and `γ = 7 / 5`. -/
def euler2DContactWave (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Fin 4 → ℝ :=
  euler2DConsOfPrim eulerHeatRatio (2 + Real.sin (2 * Real.pi * (x 1 - t))) 0 1 1
theorem euler2DContactWave_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : euler2DContactWave x t =
    euler2DConsOfPrim eulerHeatRatio (2 + Real.sin (2 * Real.pi * (x 1 - t))) 0 1 1 := rfl
private lemma euler2DContactWave_kinematics (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    euler2DVel1 (euler2DContactWave z t) = 0 ∧ euler2DVel2 (euler2DContactWave z t) = 1 ∧
      euler2DPressure eulerHeatRatio (euler2DContactWave z t) = 1 := by
  have hρ : 0 < 2 + Real.sin (2 * Real.pi * (z 1 - t)) := by
    linarith [Real.neg_one_le_sin (2 * Real.pi * (z 1 - t))]
  rw [euler2DContactWave_def]
  exact ⟨euler2DVel1_consOfPrim hρ _ 0 1 1, euler2DVel2_consOfPrim hρ _ 0 1 1,
    euler2DPressure_consOfPrim one_lt_eulerHeatRatio hρ 0 1 1⟩

/-- Positivity of density, unit pressure, and `(1, 1)`-periodicity of `euler2DContactWave`. -/
theorem euler2DContactWave_admissible_and_periodic (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    1 ≤ euler2DContactWave x t 0 ∧ euler2DPressure eulerHeatRatio (euler2DContactWave x t) = 1 ∧
      HasSpatialPeriod (fun _ ↦ 1) (fun z ↦ euler2DContactWave z t) := by
  have hρ : 1 ≤ 2 + Real.sin (2 * Real.pi * (x 1 - t)) := by
    linarith [Real.neg_one_le_sin (2 * Real.pi * (x 1 - t))]
  refine ⟨by simpa [euler2DContactWave_def] using hρ, (euler2DContactWave_kinematics x t).2.2, ?_⟩
  rw [hasSpatialPeriod_iff]; intro z j; fin_cases j
  · simp [euler2DContactWave_def, coordSlice_apply_of_ne z (by decide : (1 : Fin 2) ≠ 0) 1]
  · have harg : 2 * Real.pi * (z 1 + 1 - t) = 2 * Real.pi * (z 1 - t) + 2 * Real.pi := by ring
    simp [euler2DContactWave_def, coordSlice_apply_same z 1 1, harg, Real.sin_add_two_pi]

/-- `euler2DContactWave` is an exact classical strong solution on `(0, 1)^2 × (0, 1]` under the
physical flux `euler2DFlux eulerHeatRatio`. -/
theorem isStrongConvectionDiffusionSol_euler2DContactWave : IsStrongConvectionDiffusionSol
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1}
    1 (fun _ ↦ 0) (euler2DFlux eulerHeatRatio)
    (fun x ↦ euler2DContactWave x 0) euler2DContactWave := by
  rw [isStrongConvectionDiffusionSol_iff]; refine ⟨zero_lt_one, fun _ _ ↦ rfl, fun x _ t _ r ↦ ?_⟩
  have hcol0 : ∀ z : EuclideanSpace ℝ (Fin 2),
      euler2DFlux eulerHeatRatio (euler2DContactWave z t) r 0 = ![0, 1, 0, 0] r := fun z ↦ by
    obtain ⟨hv1, hv2, hp⟩ := euler2DContactWave_kinematics z t
    rw [euler2DFlux_col0]; dsimp; rw [hv1, hv2, hp, euler2DContactWave_def]; fin_cases r <;> simp
  have hcol1 : ∀ z : EuclideanSpace ℝ (Fin 2),
      euler2DFlux eulerHeatRatio (euler2DContactWave z t) r 1 = (![2, 0, 3, 9 / 2] r : ℝ) +
        (![1, 0, 1, 1 / 2] r : ℝ) * Real.sin (2 * Real.pi * (z 1 - t)) := fun z ↦ by
    obtain ⟨hv1, hv2, hp⟩ := euler2DContactWave_kinematics z t
    rw [euler2DFlux_col1]; dsimp; rw [hv1, hv2, hp, euler2DContactWave_def, eulerHeatRatio_def]
    (fin_cases r <;> simp) <;> ring
  have hw_eq : ∀ s : ℝ, euler2DContactWave x s r = (![2, 0, 2, 7 / 2] r : ℝ) +
      (![1, 0, 1, 1 / 2] r : ℝ) * Real.sin (2 * Real.pi * (x 1 - s)) := fun s ↦ by
    rw [euler2DContactWave_def, eulerHeatRatio_def]; (fin_cases r <;> simp); ring
  let b : ℝ := ![1, 0, 1, 1 / 2] r
  have ht_deriv : HasDerivAt (fun s : ℝ ↦ euler2DContactWave x s r)
      (-2 * Real.pi * b * Real.cos (2 * Real.pi * (x 1 - t))) t :=
    ((hasDerivAt_sin_time (![2, 0, 2, 7 / 2] r) b (x 1) 1 t).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only; rw [hw_eq]; simp [b])).congr_deriv
      (by simp only [one_mul]; ring)
  have hx0_deriv : HasDerivAt
      (fun s : ℝ ↦ convectionDiffusionFlux (fun _ ↦ 0) (euler2DFlux eulerHeatRatio)
        euler2DContactWave (coordSlice x 0 s) t r 0) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (![0, 1, 0, 0] r)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only; rw [convectionDiffusionFlux_zero_visc, hcol0])
  have hx1_deriv : HasDerivAt
      (fun s : ℝ ↦ convectionDiffusionFlux (fun _ ↦ 0) (euler2DFlux eulerHeatRatio)
        euler2DContactWave (coordSlice x 1 s) t r 1)
      (2 * Real.pi * b * Real.cos (2 * Real.pi * (x 1 - t))) 0 :=
    (hasDerivAt_sin_slice (![2, 0, 3, 9 / 2] r) b (x 1) t).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        dsimp only; rw [convectionDiffusionFlux_zero_visc, hcol1, coordSlice_apply_same])
  refine ⟨ht_deriv.differentiableAt, fun j ↦ ⟨Eventually.of_forall fun _ ↦ Or.inl rfl, ?_⟩, ?_⟩
  · fin_cases j; exacts [differentiableCoordAt_of_hasDerivAt hx0_deriv,
      differentiableCoordAt_of_hasDerivAt hx1_deriv]
  · rw [Fin.sum_univ_two, ht_deriv.deriv, coordPartial_eq_of_hasDerivAt hx0_deriv,
      coordPartial_eq_of_hasDerivAt hx1_deriv]; ring

/-- Refutation of `euler2DFluxLiteral`: the smooth admissible contact wave `euler2DContactWave`
fails `IsStrongConvectionDiffusionSol` under `euler2DFluxLiteral eulerHeatRatio` on `(0, 1)^2`. -/
theorem not_isStrongConvectionDiffusionSol_euler2DFluxLiteral_contactWave :
    ¬ IsStrongConvectionDiffusionSol
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1}
      1 (fun _ ↦ 0) (euler2DFluxLiteral eulerHeatRatio)
      (fun x ↦ euler2DContactWave x 0) euler2DContactWave := by
  rw [isStrongConvectionDiffusionSol_iff]; rintro ⟨_, _, hsol⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hx₀ : x₀ ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1} := by
    simp [x₀]; norm_num
  have hpde := (hsol x₀ hx₀ (1 / 2) (by norm_num) 1).2.2
  have hw1 : (fun s : ℝ ↦ euler2DContactWave x₀ s 1) = fun _ ↦ 0 := by
    funext s; simp [euler2DContactWave_def]
  have hcol0 : ∀ z : EuclideanSpace ℝ (Fin 2),
      convectionDiffusionFlux (fun _ ↦ 0) (euler2DFluxLiteral eulerHeatRatio)
        euler2DContactWave z (1 / 2) 1 0 = 1 := fun z ↦ by
    obtain ⟨hv1, _, hp⟩ := euler2DContactWave_kinematics z (1 / 2)
    rw [convectionDiffusionFlux_zero_visc, euler2DFluxLiteral_col0, euler2DFlux_col0]; dsimp
    rw [hv1, hp]; ring
  have hcol1 : ∀ z : EuclideanSpace ℝ (Fin 2),
      convectionDiffusionFlux (fun _ ↦ 0) (euler2DFluxLiteral eulerHeatRatio)
        euler2DContactWave z (1 / 2) 1 1 = 3 + 1 * Real.sin (2 * Real.pi * (z 1 - 1 / 2)) :=
    fun z ↦ by
      obtain ⟨_, hv2, hp⟩ := euler2DContactWave_kinematics z (1 / 2)
      rw [convectionDiffusionFlux_zero_visc, euler2DFluxLiteral_col1]; dsimp
      rw [hv2, hp, euler2DContactWave_def]; dsimp; ring
  have hx1_deriv : HasDerivAt
      (fun s : ℝ ↦ convectionDiffusionFlux (fun _ ↦ 0) (euler2DFluxLiteral eulerHeatRatio)
        euler2DContactWave (coordSlice x₀ 1 s) (1 / 2) 1 1) (2 * Real.pi) 0 :=
    ((hasDerivAt_sin_slice 3 1 (x₀ 1) (1 / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only; rw [hcol1, coordSlice_apply_same])).congr_deriv
      (by change 2 * Real.pi * 1 * Real.cos (2 * Real.pi * ((1 / 2 : ℝ) - 1 / 2)) = _; simp)
  rw [hw1, deriv_const, Fin.sum_univ_two] at hpde
  have hp0 : coordPartial (fun z ↦ convectionDiffusionFlux (fun _ ↦ 0)
      (euler2DFluxLiteral eulerHeatRatio) euler2DContactWave z (1 / 2) 1 0) 0 x₀ = 0 := by
    simp only [hcol0, coordPartial_const]
  rw [hp0, coordPartial_eq_of_hasDerivAt hx1_deriv] at hpde; linarith [Real.pi_pos]
end Euler2D

/-! ### Analytical Benchmark Configurations -/

section Benchmarks
/-- Smooth initial state `1 / 2 + sin(2π x_0)` of the 1D smooth advection benchmark. -/
def testCase1Init (x : EuclideanSpace ℝ (Fin 1)) : Fin 1 → ℝ :=
  fun _ ↦ 1 / 2 + Real.sin (2 * Real.pi * x 0)
theorem testCase1Init_def (x : EuclideanSpace ℝ (Fin 1)) :
    testCase1Init x = fun _ ↦ 1 / 2 + Real.sin (2 * Real.pi * x 0) := rfl
@[simp, grind =] theorem testCase1Init_apply (x : EuclideanSpace ℝ (Fin 1)) (r : Fin 1) :
    testCase1Init x r = 1 / 2 + Real.sin (2 * Real.pi * x 0) := rfl
/-- Exact 1-periodic traveling-wave solution `1 / 2 + sin(2π(x_0 - t))` for `testCase1Init`. -/
def testCase1ExactSol (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ 1 / 2 + Real.sin (2 * Real.pi * (x 0 - t))
theorem testCase1ExactSol_def (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    testCase1ExactSol x t = fun _ ↦ 1 / 2 + Real.sin (2 * Real.pi * (x 0 - t)) := rfl
@[simp, grind =] theorem testCase1ExactSol_apply (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ)
    (r : Fin 1) : testCase1ExactSol x t r = 1 / 2 + Real.sin (2 * Real.pi * (x 0 - t)) := rfl

/-- Strong solution property of `testCase1ExactSol` on `(0, 1) × (0, 2 / 5]` under
`advection1DFlux 1`. -/
theorem testCase1ExactSol_isStrongSol :
    IsStrongConvectionDiffusionSol {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo 0 1}
      (2 / 5) (fun _ ↦ 0) (advection1DFlux 1) testCase1Init testCase1ExactSol := by
  have hg : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦
      1 / 2 + Real.sin (2 * Real.pi * z 0)) := (differentiable_const (1 / 2)).add
    (Real.differentiable_sin.comp ((differentiable_euclid_coord 0).const_mul (2 * Real.pi)))
  have hsol := isStrongConvectionDiffusionSol_advectionFlux_travelingWave (fun _ : Fin 1 ↦ (1 : ℝ))
    {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo 0 1} (by norm_num : (0 : ℝ) < 2 / 5) hg
  have heq : (fun x t (_ : Fin 1) ↦
      1 / 2 + Real.sin (2 * Real.pi * (x - t • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) 0)) =
      testCase1ExactSol := by funext x t r; simp
  rwa [heq] at hsol
/-- Unit spatial periodicity of `testCase1ExactSol` at every time `t`. -/
theorem testCase1ExactSol_periodic (t : ℝ) :
    HasSpatialPeriod (fun _ ↦ 1) (fun x ↦ testCase1ExactSol x t) := by
  rw [hasSpatialPeriod_iff]; intro x j; obtain rfl : j = 0 := Subsingleton.elim j 0; funext r
  rw [testCase1ExactSol_apply, testCase1ExactSol_apply, coordSlice_apply_same,
    show 2 * Real.pi * (x 0 + 1 - t) = 2 * Real.pi * (x 0 - t) + 2 * Real.pi by ring,
    Real.sin_add_two_pi]
/-- Sharp uniform range bounds `[-1 / 2, 3 / 2]` attained by `testCase1ExactSol` at `3 / 4` and
`1 / 4`. -/
theorem testCase1ExactSol_bounds (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    (-1 / 2 ≤ testCase1ExactSol x t 0 ∧ testCase1ExactSol x t 0 ≤ 3 / 2) ∧
      testCase1ExactSol (WithLp.toLp 2 ![3 / 4]) 0 0 = -1 / 2 ∧
      testCase1ExactSol (WithLp.toLp 2 ![1 / 4]) 0 0 = 3 / 2 := by
  refine ⟨⟨by simp; linarith [Real.neg_one_le_sin (2 * Real.pi * (x 0 - t))],
    by simp; linarith [Real.sin_le_one (2 * Real.pi * (x 0 - t))]⟩, ?_, ?_⟩
  · simp only [testCase1ExactSol_apply, sub_zero]
    rw [show 2 * Real.pi * ((WithLp.toLp 2 ![(3 / 4 : ℝ)] : EuclideanSpace ℝ (Fin 1)) 0) =
        Real.pi + Real.pi / 2 by simp; ring, Real.sin_add_pi_div_two, Real.cos_pi]; norm_num
  · simp only [testCase1ExactSol_apply, sub_zero]
    rw [show 2 * Real.pi * ((WithLp.toLp 2 ![(1 / 4 : ℝ)] : EuclideanSpace ℝ (Fin 1)) 0) =
        Real.pi / 2 by simp; ring, Real.sin_pi_div_two]; norm_num
/-- Time-invariant total mass integral `∫_0^1 (1 / 2 + sin(2π(s - t))) ds = 1 / 2`. -/
theorem testCase1_mass_integral (t : ℝ) :
    ∫ s in (0 : ℝ)..1, (1 / 2 + Real.sin (2 * Real.pi * (s - t))) = 1 / 2 := by
  let F : ℝ → ℝ := fun s ↦ s / 2 - Real.cos (2 * Real.pi * (s - t)) / (2 * Real.pi)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (1 / 2 + Real.sin (2 * Real.pi * (s - t))) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun w : ℝ ↦ w / 2) (1 / 2) s :=
      ((hasDerivAt_id s).div_const 2).congr_deriv (by ring)
    have hlin : HasDerivAt (fun w : ℝ ↦ 2 * Real.pi * (w - t)) (2 * Real.pi) s :=
      (((hasDerivAt_id s).sub_const t).const_mul (2 * Real.pi)).congr_deriv (by ring)
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    exact (h1.fun_sub (hlin.cos.div_const (2 * Real.pi))).congr_deriv (by field_simp; ring)
  have hint : Continuous (fun s : ℝ ↦ 1 / 2 + Real.sin (2 * Real.pi * (s - t))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint.intervalIntegrable 0 1)]
  dsimp only [F]
  rw [show 2 * Real.pi * (1 - t) = 2 * Real.pi * (0 - t) + 2 * Real.pi by ring,
    Real.cos_add_two_pi]; ring

/-- Smooth 2D initial state `1 / 2 + sin(2π x_0) sin(2π x_1)` of the 2D advection benchmark. -/
def testCase2Init (x : EuclideanSpace ℝ (Fin 2)) : Fin 1 → ℝ :=
  fun _ ↦ 1 / 2 + Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1)
theorem testCase2Init_def (x : EuclideanSpace ℝ (Fin 2)) : testCase2Init x =
    fun _ ↦ 1 / 2 + Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1) := rfl
@[simp, grind =] theorem testCase2Init_apply (x : EuclideanSpace ℝ (Fin 2)) (r : Fin 1) :
    testCase2Init x r = 1 / 2 + Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1) := rfl
/-- Exact doubly 1-periodic traveling-wave solution `1 / 2 + sin(2π(x_0 - t)) sin(2π(x_1 - t))`.
-/
def testCase2ExactSol (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ 1 / 2 + Real.sin (2 * Real.pi * (x 0 - t)) * Real.sin (2 * Real.pi * (x 1 - t))
theorem testCase2ExactSol_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : testCase2ExactSol x t =
    fun _ ↦ 1 / 2 + Real.sin (2 * Real.pi * (x 0 - t)) * Real.sin (2 * Real.pi * (x 1 - t)) := rfl
@[simp, grind =] theorem testCase2ExactSol_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (r : Fin 1) : testCase2ExactSol x t r =
      1 / 2 + Real.sin (2 * Real.pi * (x 0 - t)) * Real.sin (2 * Real.pi * (x 1 - t)) := rfl
/-- Strong solution property of `testCase2ExactSol` on `(0, 1)^2 × (0, T]` under transport
`β = [1, 1]^⊤`. -/
theorem testCase2ExactSol_isStrongSol {T : ℝ} (hT : 0 < T) :
    IsStrongConvectionDiffusionSol
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1}
      T (fun _ ↦ 0) (advection2DFlux ![1, 1]) testCase2Init testCase2ExactSol := by
  have hg : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      1 / 2 + Real.sin (2 * Real.pi * z 0) * Real.sin (2 * Real.pi * z 1)) :=
    (differentiable_const (1 / 2)).add
      ((Real.differentiable_sin.comp ((differentiable_euclid_coord 0).const_mul (2 * Real.pi))).mul
        (Real.differentiable_sin.comp ((differentiable_euclid_coord 1).const_mul (2 * Real.pi))))
  have hsol := isStrongConvectionDiffusionSol_advectionFlux_travelingWave (![1, 1] : Fin 2 → ℝ)
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1} hT hg
  have heq : (fun x t (_ : Fin 1) ↦
      1 / 2 + Real.sin (2 * Real.pi * (x - t • WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)) 0) *
        Real.sin (2 * Real.pi * (x - t • WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)) 1)) =
      testCase2ExactSol := by funext x t r; simp
  rwa [heq] at hsol
/-- Doubly 1-periodic spatial invariance of `testCase2ExactSol` at every time `t`. -/
theorem testCase2ExactSol_periodic (t : ℝ) :
    HasSpatialPeriod (fun _ ↦ 1) (fun x ↦ testCase2ExactSol x t) := by
  rw [hasSpatialPeriod_iff]; intro x j; fin_cases j <;> funext r
  · have harg : 2 * Real.pi * (x 0 + 1 - t) = 2 * Real.pi * (x 0 - t) + 2 * Real.pi := by ring
    simp [testCase2ExactSol_apply, coordSlice_apply_same x 0 1,
      coordSlice_apply_of_ne x (by decide : (1 : Fin 2) ≠ 0) 1, harg, Real.sin_add_two_pi]
  · have harg : 2 * Real.pi * (x 1 + 1 - t) = 2 * Real.pi * (x 1 - t) + 2 * Real.pi := by ring
    simp [testCase2ExactSol_apply, coordSlice_apply_same x 1 1,
      coordSlice_apply_of_ne x (by decide : (0 : Fin 2) ≠ 1) 1, harg, Real.sin_add_two_pi]

/-- Piecewise discontinuous 1D initial profile on `(0, 1)` for scalar advection and Burgers
benchmarks. -/
def testCase34Init (s : ℝ) : ℝ :=
  if s ≤ 1 / 6 then 6 * s else if s ≤ 1 / 3 then 6 * (s - 1 / 3)
  else if s ≤ 1 / 2 then 2 else if s ≤ 3 / 4 then -1 / 2 else 0
theorem testCase34Init_def (s : ℝ) : testCase34Init s =
    if s ≤ 1 / 6 then 6 * s else if s ≤ 1 / 3 then 6 * (s - 1 / 3)
    else if s ≤ 1 / 2 then 2 else if s ≤ 3 / 4 then -1 / 2 else 0 := rfl
/-- Sharp range bounds `(-1, 2]` and exact infimum `sInf (testCase34Init '' (0, 1)) = -1`. -/
theorem testCase34Init_bounds_and_sInf :
    (∀ s ∈ Set.Ioo (0 : ℝ) 1, -1 < testCase34Init s ∧ testCase34Init s ≤ 2) ∧
      testCase34Init (5 / 12) = 2 ∧ sInf (testCase34Init '' Set.Ioo (0 : ℝ) 1) = -1 := by
  have hbds : ∀ s ∈ Set.Ioo (0 : ℝ) 1, -1 < testCase34Init s ∧ testCase34Init s ≤ 2 := by
    rintro s ⟨hs0, hs1⟩; rw [testCase34Init_def]; split_ifs <;> constructor <;> linarith
  refine ⟨hbds, by rw [testCase34Init_def]; norm_num, le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let s₀ : ℝ := 1 / 6 + min (ε / 12) (1 / 12)
    have hmp : 0 < min (ε / 12) (1 / 12) := by positivity
    have hml1 : min (ε / 12) (1 / 12) ≤ ε / 12 := min_le_left _ _
    have hml2 : min (ε / 12) (1 / 12) ≤ 1 / 12 := min_le_right _ _
    have hs₀_mem : s₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by dsimp [s₀]; linarith⟩
    have hn1 : ¬ s₀ ≤ 1 / 6 := by dsimp [s₀]; linarith
    have hl2 : s₀ ≤ 1 / 3 := by dsimp [s₀]; linarith
    have hs₀_val : testCase34Init s₀ < -1 + ε := by
      rw [testCase34Init_def]; simp only [hn1, hl2, ↓reduceIte]; dsimp [s₀]; linarith
    exact (csInf_le ⟨-1, by rintro _ ⟨w, hw, rfl⟩; exact (hbds w hw).1.le⟩
      (Set.mem_image_of_mem testCase34Init hs₀_mem)).trans_lt hs₀_val
  · refine le_csInf ⟨testCase34Init (1 / 2), 1 / 2, by norm_num, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩; exact (hbds s hs).1.le

/-- Conserved Sod shock-tube initial condition with `γ = 7 / 5`. -/
def sodInitCons (s : ℝ) : Fin 3 → ℝ :=
  if s ≤ 1 / 2 then euler1DConsOfPrim eulerHeatRatio 1 0 1
  else euler1DConsOfPrim eulerHeatRatio (1 / 8) 0 (1 / 10)
theorem sodInitCons_def (s : ℝ) : sodInitCons s =
    if s ≤ 1 / 2 then euler1DConsOfPrim eulerHeatRatio 1 0 1
    else euler1DConsOfPrim eulerHeatRatio (1 / 8) 0 (1 / 10) := rfl
/-- Strict positivity of density, pressure, and total energy for `sodInitCons`. -/
theorem sodInitCons_pos (s : ℝ) :
    0 < sodInitCons s 0 ∧ 0 < euler1DPressure eulerHeatRatio (sodInitCons s) ∧
      0 < sodInitCons s 2 := by
  rw [sodInitCons_def]; split_ifs
  · rw [euler1DPressure_consOfPrim one_lt_eulerHeatRatio (by norm_num) 0 1]
    simp [eulerHeatRatio_def]; norm_num
  · rw [euler1DPressure_consOfPrim one_lt_eulerHeatRatio (by norm_num) 0 (1 / 10)]
    simp [eulerHeatRatio_def]; norm_num
/-- Pure-Dirichlet boundary partition (`ΓD = {pt1D 0, pt1D 1}`, `ΓN = ∅`) and boundary
condition satisfaction on `(0, 1) × (0, 1 / 5]` for the Sod shock-tube configuration. -/
theorem sod_pureDirichlet_boundaryPartition_and_bc :
    IsMixedBoundaryPartition {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1}
      {pt1D 0, pt1D 1} ∅ ∧
    ¬ IsMixedBoundaryPartition {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1}
      (frontier {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1})
      (frontier {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1}) ∧
    HasMixedDirichletNeumannBC {pt1D 0, pt1D 1} ∅ (1 / 5) (euler1DFlux eulerHeatRatio)
      (fun x _ ↦ if x 0 ≤ 0 then -1 else 1) (fun x ↦ sodInitCons (x 0)) 0
      (fun x _ ↦ sodInitCons (x 0)) :=
  ⟨isMixedBoundaryPartition_openInterval1D_pureDirichlet zero_lt_one,
    not_isMixedBoundaryPartition_self_frontier _,
    ⟨fun _ _ _ _ ↦ rfl, fun _ hx ↦ False.elim hx⟩⟩
/-- Conserved Shu–Osher shock-entropy wave interaction initial condition with `γ = 7 / 5`. -/
def shuOsherInitCons (s : ℝ) : Fin 3 → ℝ :=
  if s ≤ -4 then
    euler1DConsOfPrim eulerHeatRatio (3857143 / 1000000) (2629369 / 1000000) (10333333 / 1000000)
  else euler1DConsOfPrim eulerHeatRatio (1 + (1 / 2) * Real.sin (5 * s)) 0 1
theorem shuOsherInitCons_def (s : ℝ) : shuOsherInitCons s =
    if s ≤ -4 then euler1DConsOfPrim eulerHeatRatio
      (3857143 / 1000000) (2629369 / 1000000) (10333333 / 1000000)
    else euler1DConsOfPrim eulerHeatRatio (1 + (1 / 2) * Real.sin (5 * s)) 0 1 := rfl
/-- Uniform admissibility bounds (`1 / 2 ≤ ρ`, `1 ≤ p`, `0 < e`) for `shuOsherInitCons`. -/
theorem shuOsherInitCons_admissible (s : ℝ) :
    1 / 2 ≤ shuOsherInitCons s 0 ∧ 1 ≤ euler1DPressure eulerHeatRatio (shuOsherInitCons s) ∧
      0 < shuOsherInitCons s 2 := by
  rw [shuOsherInitCons_def]; split_ifs
  · rw [euler1DPressure_consOfPrim one_lt_eulerHeatRatio (by norm_num)]
    simp [eulerHeatRatio_def]; norm_num
  · have hρ : 1 / 2 ≤ 1 + (1 / 2) * Real.sin (5 * s) := by linarith [Real.neg_one_le_sin (5 * s)]
    rw [euler1DPressure_consOfPrim one_lt_eulerHeatRatio (by linarith) 0 1]
    exact ⟨by simpa using hρ, le_rfl, by simp [eulerHeatRatio_def]; norm_num⟩
/-- Mixed left-Dirichlet (`ΓD = {pt1D (-5)}`) and right-Neumann (`ΓN = {pt1D 5}`) boundary
partition and boundary-condition satisfaction on `(-5, 5) × (0, 9 / 5]` for the Shu–Osher
shock-entropy configuration, where the quiescent right state (`v = 0`, `p = 1`) has outward
normal Euler flux `![0, 1, 0]`. -/
theorem shuOsher_mixedBoundaryPartition_and_bc :
    IsMixedBoundaryPartition {x : EuclideanSpace ℝ (Fin 1) | -5 < x 0 ∧ x 0 < 5}
      {pt1D (-5)} {pt1D 5} ∧
    ¬ IsMixedBoundaryPartition {x : EuclideanSpace ℝ (Fin 1) | -5 < x 0 ∧ x 0 < 5}
      (frontier {x : EuclideanSpace ℝ (Fin 1) | -5 < x 0 ∧ x 0 < 5})
      (frontier {x : EuclideanSpace ℝ (Fin 1) | -5 < x 0 ∧ x 0 < 5}) ∧
    HasMixedDirichletNeumannBC {pt1D (-5)} {pt1D 5} (9 / 5) (euler1DFlux eulerHeatRatio)
      (fun x _ ↦ if x 0 ≤ 0 then -1 else 1)
      (fun _ ↦ shuOsherInitCons (-5)) (fun _ ↦ ![0, 1, 0])
      (fun x _ ↦ shuOsherInitCons (x 0)) := by
  refine ⟨isMixedBoundaryPartition_openInterval1D_leftDirichletRightNeumann (by norm_num),
    not_isMixedBoundaryPartition_self_frontier _, ⟨fun x hx _ _ ↦ ?_, fun x hx _ _ ↦ ?_⟩⟩
  · dsimp only; rw [Set.mem_singleton_iff.mp hx, pt1D_apply_zero]
  · dsimp only; rw [Set.mem_singleton_iff.mp hx, pt1D_apply_zero]
    have hmul := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin ((5 : ℝ) * 5))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hρ : 0 < 1 + (1 / 2 : ℝ) * Real.sin ((5 : ℝ) * 5) := by linarith
    have hcons : shuOsherInitCons 5 =
        euler1DConsOfPrim eulerHeatRatio (1 + (1 / 2) * Real.sin (5 * 5)) 0 1 := by
      rw [shuOsherInitCons_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc (by norm_num)]
    have hn : (if (5 : ℝ) ≤ 0 then (-1 : ℝ) else 1) = 1 :=
      ite_eq_right_iff.mpr fun hc ↦ absurd hc (by norm_num)
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hn, mul_one, hcons,
      congrFun (euler1DFlux_consOfPrim one_lt_eulerHeatRatio hρ 0 1) i]
    fin_cases i <;> simp
/-- Discontinuous two-square indicator initial condition for 2D linear advection. -/
def testCase7Init (x : EuclideanSpace ℝ (Fin 2)) : Fin 1 → ℝ := fun _ ↦
  if x 0 ∈ Set.Ioo (1 / 5) (4 / 5) ∧ x 1 ∈ Set.Ioo (1 / 5) (4 / 5) then 2
  else if x 0 ∈ Set.Ioo 1 (3 / 2) ∧ x 1 ∈ Set.Ioo 1 (3 / 2) then 1 else 0
theorem testCase7Init_def (x : EuclideanSpace ℝ (Fin 2)) : testCase7Init x = fun _ ↦
    if x 0 ∈ Set.Ioo (1 / 5) (4 / 5) ∧ x 1 ∈ Set.Ioo (1 / 5) (4 / 5) then 2
    else if x 0 ∈ Set.Ioo 1 (3 / 2) ∧ x 1 ∈ Set.Ioo 1 (3 / 2) then 1 else 0 := rfl
/-- Diagonal reflection symmetry `(x_0, x_1) ↦ (x_1, x_0)` and `[0, 2]` range bounds for
`testCase7Init`. -/
theorem testCase7Init_symm_and_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    testCase7Init (WithLp.toLp 2 ![x 1, x 0]) = testCase7Init x ∧
      0 ≤ testCase7Init x 0 ∧ testCase7Init x 0 ≤ 2 := by
  refine ⟨funext fun _ ↦ ?_, by rw [testCase7Init_def]; split_ifs <;> norm_num⟩
  simp only [testCase7Init_def, Matrix.cons_val_zero, Matrix.cons_val_one, and_comm]
/-- Radial disk initial condition (`7π / 2` inside unit disk, `π / 4` outside) for 2D KPP. -/
def kppInit (x : EuclideanSpace ℝ (Fin 2)) : Fin 1 → ℝ := fun _ ↦
  if ‖x‖ < 1 then (7 / 2) * Real.pi else (1 / 4) * Real.pi
theorem kppInit_def (x : EuclideanSpace ℝ (Fin 2)) :
    kppInit x = fun _ ↦ if ‖x‖ < 1 then (7 / 2) * Real.pi else (1 / 4) * Real.pi := rfl
/-- Radial invariance and `[π / 4, 7π / 2]` range bounds for `kppInit`. -/
theorem kppInit_radial_and_bounds (x y : EuclideanSpace ℝ (Fin 2)) :
    (‖x‖ = ‖y‖ → kppInit x = kppInit y) ∧
      (1 / 4) * Real.pi ≤ kppInit x 0 ∧ kppInit x 0 ≤ (7 / 2) * Real.pi := by
  refine ⟨fun hxy ↦ by simp [kppInit_def, hxy], ?_⟩
  rw [kppInit_def]; have hpi := Real.pi_pos; split_ifs <;> constructor <;> linarith
/-- Conserved four-quadrant initial state for 2D Euler Riemann Configuration 12. -/
def riemann2DConfig12Cons (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  if 0 ≤ x 0 then if 0 ≤ x 1 then ![5313 / 10000, 0, 0, 4 / 10] else ![1, 0, 7276 / 10000, 1]
  else if 0 ≤ x 1 then ![1, 7276 / 10000, 0, 1] else ![8 / 10, 0, 0, 1]
theorem riemann2DConfig12Cons_def (x : EuclideanSpace ℝ (Fin 2)) :
    riemann2DConfig12Cons x = if 0 ≤ x 0 then
        if 0 ≤ x 1 then ![5313 / 10000, 0, 0, 4 / 10] else ![1, 0, 7276 / 10000, 1]
      else if 0 ≤ x 1 then ![1, 7276 / 10000, 0, 1] else ![8 / 10, 0, 0, 1] := rfl
/-- Strict positivity of density, energy, and ideal-gas pressure in all four quadrants of
`riemann2DConfig12Cons`. -/
theorem riemann2DConfig12Cons_pos (x : EuclideanSpace ℝ (Fin 2)) :
    0 < riemann2DConfig12Cons x 0 ∧ 0 < riemann2DConfig12Cons x 3 ∧
      0 < euler2DPressure eulerHeatRatio (riemann2DConfig12Cons x) := by
  rw [riemann2DConfig12Cons_def]; split_ifs <;>
    simp [euler2DPressure_def, euler2DVel1_def, euler2DVel2_def, eulerHeatRatio_def] <;> norm_num
end Benchmarks

end Papers.arxiv_2402_16517
