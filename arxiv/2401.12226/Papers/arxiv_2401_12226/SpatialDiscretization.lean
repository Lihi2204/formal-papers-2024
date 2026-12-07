module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarissa Astuto, "High order multiscale
   methods for advection-diffusion equation in highly oscillatory regimes: application to
   surfactant diffusion and generalization to arbitrary domains", arXiv:2401.12226 (v2),
   https://arxiv.org/abs/2401.12226. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Spatial Discretizations, Lennard-Jones Potential, and Taylor Consistency

This module formalizes the physical surfactant adsorption potential and the uniform-grid
second-order and fourth-order spatial discretizations for two-dimensional advection-diffusion
equations under standard Lean axioms (`arXiv:2401.12226v2`).

## Main declarations

- **Cartesian grid carriers**: `GridIdx`, `GridState`, `GridVelocity`, `gridStep`, `gridCoord`,
  `IsBoundaryIdx`, `IsDeepInteriorIdx`, `IsNearBoundaryIdx`, `gridExtendZero`,
  `gridVelExtendZeroX`, `gridVelExtendZeroY`.
- **Lennard-Jones potential and adsorption parameter**: `lennardJonesPotential`,
  `rescaledPotential`, `adsorptionParam`, `intervalIntegrable_exp_neg_rescaledPotential`,
  `adsorptionParam_pos`.
- **Second-order spatial discretization**: `secondOrderLaplacianStencil`,
  `secondOrderAdvectionStencil`, `secondOrderLaplacianOp`, `dirichletSecondOrderLaplacianOp`,
  `secondOrderAdvectionOp`, and 1D/2D `O(h^2)` Taylor consistency bounds.
- **Fourth-order spatial discretization and boundary extrapolation**:
  `fourthOrderLaplacianStencil`, `fourthOrderAdvectionConstStencil`, `fourthOrderExtrap1D`,
  `paperBoundaryExtrap1D`, `paperBoundaryExtrap1D_quadratic_counterexample`, polynomial
  exactness up to degree 5 (Laplacian) and degree 4 (advection), 1D/2D `O(h^4)` Taylor
  consistency bounds, and the near-boundary stencil reduction.
- **Variable-coefficient fourth-order operators**:
  `fourthOrderVarAdvectionStencil`, `fourthOrderLaplacianOp`,
  `dirichletFourthOrderLaplacianOp`, `fourthOrderConstAdvectionOp`, `fourthOrderAdvectionOp`,
  `fourthOrderAdvectionOp_ne_zero`.

## Source correspondence

- Section 1, `\label{eq_V_expr}` and `\label{expr_M}` (`arXiv:2401.12226v2`, lines 165–182):
  `lennardJonesPotential`, `rescaledPotential`, `adsorptionParam`, `adsorptionParam_pos`.
- Section 2.1.1, `\label{eq_2nd_space}` and `\label{eq_Lh}` (lines 250–274):
  `secondOrderLaplacianStencil`, `secondOrderAdvectionStencil`, `secondOrderLaplacianOp`,
  `dirichletSecondOrderLaplacianOp`, `secondOrderAdvectionOp`.
- Section 2.1.2, `\label{eq_4th_space}` and `\label{eq_L4th}` (lines 275–326):
  `fourthOrderLaplacianStencil`, `fourthOrderAdvectionConstStencil`, `fourthOrderExtrap1D`,
  `paperBoundaryExtrap1D`, `fourthOrderDeriv2_extrap_reduction_1D`,
  `fourthOrderLaplacianStencil_nearBoundary_reduction`.
- Section 2.1.3, `\label{eq_4th_space_variable}` and `\label{eq_Q4th}` (lines 327–356):
  `fourthOrderVarAdvectionStencil`, `fourthOrderLaplacianOp`, `fourthOrderAdvectionOp`.

## Formalization Notes

- In Section 2.1.2 (`arXiv:2401.12226v2`, lines 316 and 320), the displayed near-boundary
  extrapolation formula swaps the coefficients on `x ± h` and `x ± 2h`, writing
  `(4 c(x + 2h) + 4 c(x - 2h) - c(x + h) - c(x - h)) / 6`. Eliminating `c'`, `c''`, and `c'''`
  from the Taylor expansions on lines 299–302 yields `fourthOrderExtrap1D` with weights `4` on
  `x ± h` and `-1` on `x ± 2h`, which reproduces the eliminated 5-point stencil printed on
  line 324. Both formulas are formalized (`fourthOrderExtrap1D` and `paperBoundaryExtrap1D`),
  and `paperBoundaryExtrap1D_quadratic_counterexample` proves that `paperBoundaryExtrap1D` has
  residual `5 h^2` on `t ↦ t^2` at `0`.
-/

public section

namespace Papers.arxiv_2401_12226

/-! ### Uniform 2D Cartesian Grid Carriers -/

/-- Two-dimensional Cartesian grid index `(i, j) ∈ {0, ..., N}^2`. -/
abbrev GridIdx (N : ℕ) : Type := Fin (N + 1) × Fin (N + 1)

/-- Discrete scalar concentration field in `ℝ^{(N+1)^2}` endowed with the Euclidean `ℓ^2` norm. -/
abbrev GridState (N : ℕ) : Type := EuclideanSpace ℝ (GridIdx N)

/-- Discrete two-component velocity field `(u^x, u^y)` on the `(N+1) × (N+1)` Cartesian grid. -/
abbrev GridVelocity (N : ℕ) : Type := EuclideanSpace ℝ (GridIdx N × Fin 2)

/-- Uniform mesh spacing `h = (b - a) / N` on `[a, b]^2`. -/
noncomputable def gridStep (a b : ℝ) (N : ℕ) : ℝ := (b - a) / (N : ℝ)

theorem gridStep_def : gridStep = fun a b (N : ℕ) ↦ (b - a) / (N : ℝ) := by rfl

@[simp] theorem gridStep_apply (a b : ℝ) (N : ℕ) : gridStep a b N = (b - a) / (N : ℝ) := by rfl

/-- Physical coordinates `(a + i h, a + j h)` of a Cartesian grid node `p = (i, j)`. -/
noncomputable def gridCoord (a h : ℝ) {N : ℕ} (p : GridIdx N) : ℝ × ℝ :=
  (a + (p.1.1 : ℝ) * h, a + (p.2.1 : ℝ) * h)

theorem gridCoord_def (a h : ℝ) (N : ℕ) :
    gridCoord a h (N := N) = fun p ↦ (a + (p.1.1 : ℝ) * h, a + (p.2.1 : ℝ) * h) := by rfl

@[simp] theorem gridCoord_apply (a h : ℝ) {N : ℕ} (p : GridIdx N) :
    gridCoord a h p = (a + (p.1.1 : ℝ) * h, a + (p.2.1 : ℝ) * h) := by rfl

theorem gridCoord_fst (a h : ℝ) {N : ℕ} (p : GridIdx N) :
    (gridCoord a h p).1 = a + (p.1.1 : ℝ) * h := by rfl

theorem gridCoord_snd (a h : ℝ) {N : ℕ} (p : GridIdx N) :
    (gridCoord a h p).2 = a + (p.2.1 : ℝ) * h := by rfl

/-- Predicate identifying outer square boundary nodes `i ∈ {0, N}` or `j ∈ {0, N}`. -/
def IsBoundaryIdx {N : ℕ} (p : GridIdx N) : Prop :=
  p.1.1 = 0 ∨ p.1.1 = N ∨ p.2.1 = 0 ∨ p.2.1 = N

theorem isBoundaryIdx_def (N : ℕ) :
    IsBoundaryIdx (N := N) = fun p ↦ p.1.1 = 0 ∨ p.1.1 = N ∨ p.2.1 = 0 ∨ p.2.1 = N := by rfl

@[simp] theorem isBoundaryIdx_iff {N : ℕ} (p : GridIdx N) :
    IsBoundaryIdx p ↔ p.1.1 = 0 ∨ p.1.1 = N ∨ p.2.1 = 0 ∨ p.2.1 = N := by rfl

/-- Decidability of `IsBoundaryIdx`. -/
instance instDecidableIsBoundaryIdx {N : ℕ} (p : GridIdx N) : Decidable (IsBoundaryIdx p) := by
  rw [isBoundaryIdx_iff]; infer_instance

/-- Predicate identifying deep interior nodes `2 ≤ i ≤ N - 2` and `2 ≤ j ≤ N - 2` where the full
nine-point stencil lies inside `{0, ..., N}^2`. -/
def IsDeepInteriorIdx {N : ℕ} (p : GridIdx N) : Prop :=
  2 ≤ p.1.1 ∧ p.1.1 + 2 ≤ N ∧ 2 ≤ p.2.1 ∧ p.2.1 + 2 ≤ N

theorem isDeepInteriorIdx_def (N : ℕ) :
    IsDeepInteriorIdx (N := N) =
      fun p ↦ 2 ≤ p.1.1 ∧ p.1.1 + 2 ≤ N ∧ 2 ≤ p.2.1 ∧ p.2.1 + 2 ≤ N := by rfl

@[simp] theorem isDeepInteriorIdx_iff {N : ℕ} (p : GridIdx N) :
    IsDeepInteriorIdx p ↔ 2 ≤ p.1.1 ∧ p.1.1 + 2 ≤ N ∧ 2 ≤ p.2.1 ∧ p.2.1 + 2 ≤ N := by rfl

/-- Decidability of `IsDeepInteriorIdx`. -/
instance instDecidableIsDeepInteriorIdx {N : ℕ} (p : GridIdx N) :
    Decidable (IsDeepInteriorIdx p) := by
  rw [isDeepInteriorIdx_iff]; infer_instance

/-- Predicate identifying near-boundary interior nodes (neither boundary nor deep interior). -/
def IsNearBoundaryIdx {N : ℕ} (p : GridIdx N) : Prop :=
  ¬ IsBoundaryIdx p ∧ ¬ IsDeepInteriorIdx p

theorem isNearBoundaryIdx_def (N : ℕ) :
    IsNearBoundaryIdx (N := N) = fun p ↦ ¬ IsBoundaryIdx p ∧ ¬ IsDeepInteriorIdx p := by rfl

@[simp] theorem isNearBoundaryIdx_iff {N : ℕ} (p : GridIdx N) :
    IsNearBoundaryIdx p ↔ ¬ IsBoundaryIdx p ∧ ¬ IsDeepInteriorIdx p := by rfl

/-- Decidability of `IsNearBoundaryIdx`. -/
instance instDecidableIsNearBoundaryIdx {N : ℕ} (p : GridIdx N) :
    Decidable (IsNearBoundaryIdx p) := by
  rw [isNearBoundaryIdx_iff]; infer_instance

/-- Every deep interior node is strictly disjoint from the boundary. -/
theorem not_isBoundaryIdx_of_isDeepInteriorIdx {N : ℕ} {p : GridIdx N}
    (hp : IsDeepInteriorIdx p) : ¬ IsBoundaryIdx p := by
  rw [isDeepInteriorIdx_iff] at hp; rw [isBoundaryIdx_iff]; omega

/-- Characterization of near-boundary interior nodes as interior indices with `i ∈ {1, N - 1}`
or `j ∈ {1, N - 1}`. -/
theorem isNearBoundaryIdx_iff_layer {N : ℕ} (p : GridIdx N) :
    IsNearBoundaryIdx p ↔
      ¬ IsBoundaryIdx p ∧ (p.1.1 = 1 ∨ p.1.1 + 1 = N ∨ p.2.1 = 1 ∨ p.2.1 + 1 = N) := by
  have h1 := p.1.2; have h2 := p.2.2
  simp only [isNearBoundaryIdx_iff, isBoundaryIdx_iff, isDeepInteriorIdx_iff]; omega

/-- Zero-extension of a discrete scalar state `v : GridState N` to the integer lattice `ℤ × ℤ`. -/
def gridExtendZero {N : ℕ} (v : GridState N) (p : ℤ × ℤ) : ℝ :=
  if h : 0 ≤ p.1 ∧ p.1 ≤ (N : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ (N : ℤ) then
    v.ofLp (⟨p.1.toNat, by omega⟩, ⟨p.2.toNat, by omega⟩)
  else 0

theorem gridExtendZero_def (N : ℕ) :
    gridExtendZero (N := N) = fun (v : GridState N) (p : ℤ × ℤ) ↦
      if h : 0 ≤ p.1 ∧ p.1 ≤ (N : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ (N : ℤ) then
        v.ofLp (⟨p.1.toNat, by omega⟩, ⟨p.2.toNat, by omega⟩)
      else 0 := by rfl

@[simp] theorem gridExtendZero_coe {N : ℕ} (v : GridState N) (p : GridIdx N) :
    gridExtendZero v (p.1.1, p.2.1) = v.ofLp p := by
  have h1 := p.1.2; have h2 := p.2.2
  have hb : 0 ≤ (p.1.1 : ℤ) ∧ (p.1.1 : ℤ) ≤ N ∧ 0 ≤ (p.2.1 : ℤ) ∧ (p.2.1 : ℤ) ≤ N := by omega
  simp [gridExtendZero, hb]

@[simp] theorem gridExtendZero_zero {N : ℕ} (p : ℤ × ℤ) :
    gridExtendZero (0 : GridState N) p = 0 := by simp [gridExtendZero]

@[simp] theorem gridExtendZero_add {N : ℕ} (v w : GridState N) (p : ℤ × ℤ) :
    gridExtendZero (v + w) p = gridExtendZero v p + gridExtendZero w p := by
  by_cases h : 0 ≤ p.1 ∧ p.1 ≤ N ∧ 0 ≤ p.2 ∧ p.2 ≤ N <;> simp [gridExtendZero, h]

@[simp] theorem gridExtendZero_smul {N : ℕ} (r : ℝ) (v : GridState N) (p : ℤ × ℤ) :
    gridExtendZero (r • v) p = r * gridExtendZero v p := by
  by_cases h : 0 ≤ p.1 ∧ p.1 ≤ N ∧ 0 ≤ p.2 ∧ p.2 ≤ N <;> simp [gridExtendZero, h]

/-- Zero-extension of the horizontal component `u^x` of `u : GridVelocity N` to `ℤ × ℤ`. -/
def gridVelExtendZeroX {N : ℕ} (u : GridVelocity N) (p : ℤ × ℤ) : ℝ :=
  if h : 0 ≤ p.1 ∧ p.1 ≤ (N : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ (N : ℤ) then
    u.ofLp ((⟨p.1.toNat, by omega⟩, ⟨p.2.toNat, by omega⟩), 0)
  else 0

theorem gridVelExtendZeroX_def (N : ℕ) :
    gridVelExtendZeroX (N := N) = fun (u : GridVelocity N) (p : ℤ × ℤ) ↦
      if h : 0 ≤ p.1 ∧ p.1 ≤ (N : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ (N : ℤ) then
        u.ofLp ((⟨p.1.toNat, by omega⟩, ⟨p.2.toNat, by omega⟩), 0)
      else 0 := by rfl

@[simp] theorem gridVelExtendZeroX_coe {N : ℕ} (u : GridVelocity N) (p : GridIdx N) :
    gridVelExtendZeroX u (p.1.1, p.2.1) = u.ofLp (p, 0) := by
  have h1 := p.1.2; have h2 := p.2.2
  have hb : 0 ≤ (p.1.1 : ℤ) ∧ (p.1.1 : ℤ) ≤ N ∧ 0 ≤ (p.2.1 : ℤ) ∧ (p.2.1 : ℤ) ≤ N := by omega
  simp [gridVelExtendZeroX, hb]

@[simp] theorem gridVelExtendZeroX_add {N : ℕ} (u v : GridVelocity N) (p : ℤ × ℤ) :
    gridVelExtendZeroX (u + v) p = gridVelExtendZeroX u p + gridVelExtendZeroX v p := by
  by_cases h : 0 ≤ p.1 ∧ p.1 ≤ N ∧ 0 ≤ p.2 ∧ p.2 ≤ N <;> simp [gridVelExtendZeroX, h]

@[simp] theorem gridVelExtendZeroX_smul {N : ℕ} (r : ℝ) (u : GridVelocity N) (p : ℤ × ℤ) :
    gridVelExtendZeroX (r • u) p = r * gridVelExtendZeroX u p := by
  by_cases h : 0 ≤ p.1 ∧ p.1 ≤ N ∧ 0 ≤ p.2 ∧ p.2 ≤ N <;> simp [gridVelExtendZeroX, h]

/-- Zero-extension of the vertical component `u^y` of `u : GridVelocity N` to `ℤ × ℤ`. -/
def gridVelExtendZeroY {N : ℕ} (u : GridVelocity N) (p : ℤ × ℤ) : ℝ :=
  if h : 0 ≤ p.1 ∧ p.1 ≤ (N : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ (N : ℤ) then
    u.ofLp ((⟨p.1.toNat, by omega⟩, ⟨p.2.toNat, by omega⟩), 1)
  else 0

theorem gridVelExtendZeroY_def (N : ℕ) :
    gridVelExtendZeroY (N := N) = fun (u : GridVelocity N) (p : ℤ × ℤ) ↦
      if h : 0 ≤ p.1 ∧ p.1 ≤ (N : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ (N : ℤ) then
        u.ofLp ((⟨p.1.toNat, by omega⟩, ⟨p.2.toNat, by omega⟩), 1)
      else 0 := by rfl

@[simp] theorem gridVelExtendZeroY_coe {N : ℕ} (u : GridVelocity N) (p : GridIdx N) :
    gridVelExtendZeroY u (p.1.1, p.2.1) = u.ofLp (p, 1) := by
  have h1 := p.1.2; have h2 := p.2.2
  have hb : 0 ≤ (p.1.1 : ℤ) ∧ (p.1.1 : ℤ) ≤ N ∧ 0 ≤ (p.2.1 : ℤ) ∧ (p.2.1 : ℤ) ≤ N := by omega
  simp [gridVelExtendZeroY, hb]

@[simp] theorem gridVelExtendZeroY_add {N : ℕ} (u v : GridVelocity N) (p : ℤ × ℤ) :
    gridVelExtendZeroY (u + v) p = gridVelExtendZeroY u p + gridVelExtendZeroY v p := by
  by_cases h : 0 ≤ p.1 ∧ p.1 ≤ N ∧ 0 ≤ p.2 ∧ p.2 ≤ N <;> simp [gridVelExtendZeroY, h]

@[simp] theorem gridVelExtendZeroY_smul {N : ℕ} (r : ℝ) (u : GridVelocity N) (p : ℤ × ℤ) :
    gridVelExtendZeroY (r • u) p = r * gridVelExtendZeroY u p := by
  by_cases h : 0 ≤ p.1 ∧ p.1 ≤ N ∧ 0 ≤ p.2 ∧ p.2 ≤ N <;> simp [gridVelExtendZeroY, h]

/-! ### Lennard-Jones Potential and Adsorption Parameter -/

/-- Attractive-repulsive 12-6 Lennard-Jones potential with well depth `E` and range `δ`. -/
noncomputable def lennardJonesPotential (E δ x : ℝ) : ℝ :=
  E * (((x + δ) / δ)⁻¹ ^ 12 - 2 * ((x + δ) / δ)⁻¹ ^ 6)

theorem lennardJonesPotential_def : lennardJonesPotential =
    fun E δ x ↦ E * (((x + δ) / δ)⁻¹ ^ 12 - 2 * ((x + δ) / δ)⁻¹ ^ 6) := by rfl

@[simp] theorem lennardJonesPotential_apply (E δ x : ℝ) :
    lennardJonesPotential E δ x = E * (((x + δ) / δ)⁻¹ ^ 12 - 2 * ((x + δ) / δ)⁻¹ ^ 6) := by rfl

/-- Dimensionless rescaled Lennard-Jones potential `U(ζ) = φ (ζ^{-12} - 2 ζ^{-6})`. -/
noncomputable def rescaledPotential (φ ζ : ℝ) : ℝ := φ * (ζ⁻¹ ^ 12 - 2 * ζ⁻¹ ^ 6)

theorem rescaledPotential_def : rescaledPotential = fun φ ζ ↦ φ * (ζ⁻¹ ^ 12 - 2 * ζ⁻¹ ^ 6) := by
  rfl

@[simp] theorem rescaledPotential_apply (φ ζ : ℝ) :
    rescaledPotential φ ζ = φ * (ζ⁻¹ ^ 12 - 2 * ζ⁻¹ ^ 6) := by rfl

/-- Rescaling identity relating the physical Lennard-Jones potential to `rescaledPotential`
under `ζ = 1 + x / δ` and `φ = E / kBT`. -/
theorem lennardJonesPotential_eq_rescaledPotential {E δ kBT : ℝ} (x : ℝ)
    (hkBT : kBT ≠ 0) (hδ : δ ≠ 0) :
    lennardJonesPotential E δ x = kBT * rescaledPotential (E / kBT) (1 + x / δ) := by
  have hx : (x + δ) / δ = 1 + x / δ := by field_simp; ring
  simp only [lennardJonesPotential_apply, rescaledPotential_apply, hx]; field_simp

/-- Lower bound `rescaledPotential φ ζ ≥ -φ` for `0 ≤ φ`, attained at the well minimum `ζ = 1`. -/
theorem neg_rescaledPotential_le {φ : ℝ} (hφ : 0 ≤ φ) (ζ : ℝ) :
    -rescaledPotential φ ζ ≤ φ := by
  have h1 : -1 ≤ ζ⁻¹ ^ 12 - 2 * ζ⁻¹ ^ 6 := by
    nlinarith [sq_nonneg (ζ⁻¹ ^ 6 - 1), show (ζ⁻¹ ^ 6) ^ 2 = ζ⁻¹ ^ 12 by ring]
  rw [rescaledPotential_apply]; nlinarith

/-- Effective multiscale adsorption-desorption parameter `ℳ = δ ∫_0^{L+1} exp(-U(ζ)) dζ`. -/
noncomputable def adsorptionParam (δ L φ : ℝ) : ℝ :=
  δ * ∫ ζ in (0 : ℝ)..(L + 1), Real.exp (-rescaledPotential φ ζ)

theorem adsorptionParam_def : adsorptionParam =
    fun δ L φ ↦ δ * ∫ ζ in (0 : ℝ)..(L + 1), Real.exp (-rescaledPotential φ ζ) := by rfl

@[simp] theorem adsorptionParam_apply (δ L φ : ℝ) : adsorptionParam δ L φ =
    δ * ∫ ζ in (0 : ℝ)..(L + 1), Real.exp (-rescaledPotential φ ζ) := by rfl

/-- Interval integrability of the Boltzmann weight `ζ ↦ exp(-U(ζ))` on `[0, L + 1]` for `0 ≤ φ`. -/
theorem intervalIntegrable_exp_neg_rescaledPotential {φ : ℝ} (hφ : 0 ≤ φ) (L : ℝ) :
    IntervalIntegrable (fun ζ ↦ Real.exp (-rescaledPotential φ ζ))
      MeasureTheory.volume 0 (L + 1) := by
  have hmeas : Measurable (fun ζ : ℝ ↦ Real.exp (-rescaledPotential φ ζ)) := by
    simp only [rescaledPotential_apply]; fun_prop
  refine (intervalIntegrable_const (c := Real.exp φ)).mono_fun' hmeas.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun ζ ↦ by
    dsimp only; rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (neg_rescaledPotential_le hφ ζ)

/-- Strict positivity of the multiscale adsorption parameter `ℳ` whenever `0 < δ`, `-1 < L`,
and `0 ≤ φ`. -/
theorem adsorptionParam_pos {δ L φ : ℝ} (hδ : 0 < δ) (hL : -1 < L) (hφ : 0 ≤ φ) :
    0 < adsorptionParam δ L φ := by
  rw [adsorptionParam_apply]
  exact mul_pos hδ (intervalIntegral.intervalIntegral_pos_of_pos
    (intervalIntegrable_exp_neg_rescaledPotential hφ L) (fun ζ ↦ Real.exp_pos _) (by linarith))

/-! ### Taylor Remainder and Operator Infrastructure -/

private lemma iteratedDeriv_two (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma exists_taylor_lagrange {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (x₀ δ : ℝ) (hδ : δ ≠ 0) :
    ∃ ξ ∈ Set.Icc (x₀ - |δ|) (x₀ + |δ|),
      f (x₀ + δ) = (∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * δ ^ k) * iteratedDeriv k f x₀) +
        iteratedDeriv (n + 1) f ξ * δ ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hne : x₀ ≠ x₀ + δ := fun h ↦ hδ (by linarith)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hf.contDiffOn
  refine ⟨ξ, ?_, ?_⟩
  · have hsub := Set.Ioo_subset_Icc_self hξ_mem
    rw [Set.mem_Icc] at hsub ⊢
    exact ⟨(le_inf (by linarith [abs_nonneg δ]) (by linarith [neg_le_abs δ])).trans hsub.1,
      hsub.2.trans (sup_le (by linarith [abs_nonneg δ]) (by linarith [le_abs_self δ]))⟩
  · have hteval : taylorWithinEval f n (Set.uIcc x₀ (x₀ + δ)) x₀ (x₀ + δ) =
        ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * δ ^ k) * iteratedDeriv k f x₀ := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hcd : ContDiffAt ℝ (k : ℕ) f x₀ :=
        (hf.of_le (by have := Finset.mem_range.mp hk; norm_cast; omega)).contDiffAt
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
        hcd Set.left_mem_uIcc, add_sub_cancel_left, smul_eq_mul]
    rw [hteval, add_sub_cancel_left] at hξ_eq; linarith

private lemma iteratedDeriv_polynomial_eval (P : Polynomial ℝ) (k : ℕ) :
    iteratedDeriv k (fun t ↦ P.eval t) = fun t ↦ (Polynomial.derivative^[k] P).eval t := by
  induction k generalizing P with
  | zero => ext t; simp
  | succ k ih =>
    have hd : deriv (fun t ↦ P.eval t) = fun t ↦ P.derivative.eval t := by ext t; exact P.deriv
    rw [iteratedDeriv_succ', hd, ih P.derivative]; ext t; rw [Function.iterate_succ_apply]

private lemma contDiff_polynomial_eval (P : Polynomial ℝ) (n : ℕ) :
    ContDiff ℝ n (fun t ↦ P.eval t) := by
  refine contDiff_of_differentiable_iteratedDeriv (n := n) fun m _ ↦ ?_
  rw [iteratedDeriv_polynomial_eval]; exact (Polynomial.derivative^[m] P).differentiable

private noncomputable def mkGridStateCLM {N : ℕ} (F : GridState N → GridIdx N → ℝ)
    (hadd : ∀ c₁ c₂ p, F (c₁ + c₂) p = F c₁ p + F c₂ p)
    (hsmul : ∀ (r : ℝ) c p, F (r • c) p = r * F c p) : GridState N →L[ℝ] GridState N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ WithLp.toLp 2 (F c)
      map_add' := fun c₁ c₂ ↦ by ext p; simp only [WithLp.ofLp_add, Pi.add_apply]; exact hadd _ _ _
      map_smul' := fun r c ↦ by
        ext p; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact hsmul _ _ _ }

private lemma grid_shift_one (a h : ℝ) (i : ℤ) :
    a + ((i + 1 : ℤ) : ℝ) * h = (a + i * h) + h ∧
      a + ((i - 1 : ℤ) : ℝ) * h = (a + i * h) - h := by
  push_cast; constructor <;> ring

private lemma grid_shift_two (a h : ℝ) (i : ℤ) :
    a + ((i + 2 : ℤ) : ℝ) * h = (a + i * h) + 2 * h ∧
      a + ((i - 2 : ℤ) : ℝ) * h = (a + i * h) - 2 * h := by
  push_cast; constructor <;> ring

/-! ### Second-Order Spatial Discretization and Consistency -/

/-- Second-order five-point discrete Laplacian stencil on `ℤ × ℤ`. -/
noncomputable def secondOrderLaplacianStencil (D h : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  D * ((c (p.1, p.2 + 1) + c (p.1, p.2 - 1) + c (p.1 + 1, p.2) + c (p.1 - 1, p.2) -
    4 * c p) / h ^ 2)

theorem secondOrderLaplacianStencil_def : secondOrderLaplacianStencil = fun D h c p ↦
    D * ((c (p.1, p.2 + 1) + c (p.1, p.2 - 1) + c (p.1 + 1, p.2) + c (p.1 - 1, p.2) -
      4 * c p) / h ^ 2) := by rfl

@[simp] theorem secondOrderLaplacianStencil_apply (D h : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    secondOrderLaplacianStencil D h c p =
      D * ((c (p.1, p.2 + 1) + c (p.1, p.2 - 1) + c (p.1 + 1, p.2) + c (p.1 - 1, p.2) -
        4 * c p) / h ^ 2) := by rfl

/-- Second-order central advection stencil with constant scalar velocity `u` on `ℤ × ℤ`. -/
noncomputable def secondOrderAdvectionStencil (u h : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  u * ((c (p.1 + 1, p.2) - c (p.1 - 1, p.2) + c (p.1, p.2 + 1) - c (p.1, p.2 - 1)) / (2 * h))

theorem secondOrderAdvectionStencil_def : secondOrderAdvectionStencil = fun u h c p ↦
    u * ((c (p.1 + 1, p.2) - c (p.1 - 1, p.2) + c (p.1, p.2 + 1) -
      c (p.1, p.2 - 1)) / (2 * h)) := by rfl

@[simp] theorem secondOrderAdvectionStencil_apply (u h : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    secondOrderAdvectionStencil u h c p =
      u * ((c (p.1 + 1, p.2) - c (p.1 - 1, p.2) + c (p.1, p.2 + 1) -
        c (p.1, p.2 - 1)) / (2 * h)) := by rfl

/-- Bounded linear second-order Laplacian operator on `GridState N` with homogeneous Dirichlet
boundary closure (`0` on `IsBoundaryIdx`). -/
noncomputable def secondOrderLaplacianOp (D h : ℝ) (N : ℕ) : GridState N →L[ℝ] GridState N :=
  mkGridStateCLM
    (fun c p ↦ if IsBoundaryIdx p then 0
      else secondOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1))
    (fun c₁ c₂ p ↦ by
      split_ifs; · ring
      · simp only [secondOrderLaplacianStencil_apply, gridExtendZero_add]; ring)
    (fun r c p ↦ by
      split_ifs; · ring
      · simp only [secondOrderLaplacianStencil_apply, gridExtendZero_smul]; ring)

theorem secondOrderLaplacianOp_def (D h : ℝ) (N : ℕ) (c : GridState N) :
    secondOrderLaplacianOp D h N c = WithLp.toLp 2 fun p ↦
      if IsBoundaryIdx p then 0
      else secondOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1) := by rfl

@[simp] theorem secondOrderLaplacianOp_apply_ofLp (D h : ℝ) (N : ℕ) (c : GridState N)
    (p : GridIdx N) :
    (secondOrderLaplacianOp D h N c).ofLp p =
      if IsBoundaryIdx p then 0
      else secondOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1) := by rfl

/-- Bounded linear second-order Laplacian operator on `GridState N` with identity Dirichlet
rows (`c p` on `IsBoundaryIdx`). -/
noncomputable def dirichletSecondOrderLaplacianOp (D h : ℝ) (N : ℕ) :
    GridState N →L[ℝ] GridState N :=
  mkGridStateCLM
    (fun c p ↦ if IsBoundaryIdx p then c.ofLp p
      else secondOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1))
    (fun c₁ c₂ p ↦ by
      split_ifs; · rfl
      · simp only [secondOrderLaplacianStencil_apply, gridExtendZero_add]; ring)
    (fun r c p ↦ by
      split_ifs; · rfl
      · simp only [secondOrderLaplacianStencil_apply, gridExtendZero_smul]; ring)

theorem dirichletSecondOrderLaplacianOp_def (D h : ℝ) (N : ℕ) (c : GridState N) :
    dirichletSecondOrderLaplacianOp D h N c = WithLp.toLp 2 fun p ↦
      if IsBoundaryIdx p then c.ofLp p
      else secondOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1) := by rfl

@[simp] theorem dirichletSecondOrderLaplacianOp_apply_ofLp (D h : ℝ) (N : ℕ) (c : GridState N)
    (p : GridIdx N) :
    (dirichletSecondOrderLaplacianOp D h N c).ofLp p =
      if IsBoundaryIdx p then c.ofLp p
      else secondOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1) := by rfl

/-- Bounded linear second-order constant-velocity advection operator on `GridState N`. -/
noncomputable def secondOrderAdvectionOp (u h : ℝ) (N : ℕ) : GridState N →L[ℝ] GridState N :=
  mkGridStateCLM
    (fun c p ↦ if IsBoundaryIdx p then 0
      else secondOrderAdvectionStencil u h (gridExtendZero c) (p.1.1, p.2.1))
    (fun c₁ c₂ p ↦ by
      split_ifs; · ring
      · simp only [secondOrderAdvectionStencil_apply, gridExtendZero_add]; ring)
    (fun r c p ↦ by
      split_ifs; · ring
      · simp only [secondOrderAdvectionStencil_apply, gridExtendZero_smul]; ring)

theorem secondOrderAdvectionOp_def (u h : ℝ) (N : ℕ) (c : GridState N) :
    secondOrderAdvectionOp u h N c = WithLp.toLp 2 fun p ↦
      if IsBoundaryIdx p then 0
      else secondOrderAdvectionStencil u h (gridExtendZero c) (p.1.1, p.2.1) := by rfl

@[simp] theorem secondOrderAdvectionOp_apply_ofLp (u h : ℝ) (N : ℕ) (c : GridState N)
    (p : GridIdx N) :
    (secondOrderAdvectionOp u h N c).ofLp p =
      if IsBoundaryIdx p then 0
      else secondOrderAdvectionStencil u h (gridExtendZero c) (p.1.1, p.2.1) := by rfl

/-- One-dimensional `O(h^2)` Taylor consistency bound for the three-point second difference. -/
theorem secondOrderDeriv2_consistency_1D {f : ℝ → ℝ} {x₀ h M₄ : ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f) (hh : h ≠ 0)
    (hM : ∀ x ∈ Set.Icc (x₀ - |h|) (x₀ + |h|), ‖iteratedDeriv 4 f x‖ ≤ M₄) :
    |(f (x₀ + h) - 2 * f x₀ + f (x₀ - h)) / h ^ 2 - deriv (deriv f) x₀| ≤
      M₄ / 12 * h ^ 2 := by
  obtain ⟨ξ₁, hξ₁, heq₁⟩ := exists_taylor_lagrange (n := 3) hf x₀ h hh
  obtain ⟨ξ₂, hξ₂, heq₂⟩ := exists_taylor_lagrange (n := 3) hf x₀ (-h) (neg_ne_zero.mpr hh)
  rw [abs_neg] at hξ₂
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
    Nat.factorial_succ, iteratedDeriv_zero, iteratedDeriv_one, iteratedDeriv_two,
    Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, zero_add] at heq₁ heq₂
  rw [show x₀ + -h = x₀ - h by ring] at heq₂
  have hid : (f (x₀ + h) - 2 * f x₀ + f (x₀ - h)) / h ^ 2 - deriv (deriv f) x₀ =
      (iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂) / 24 * h ^ 2 := by
    rw [heq₁, heq₂]; field_simp; ring
  rw [hid, abs_mul, abs_of_nonneg (sq_nonneg h), abs_div, abs_of_pos (by positivity : (0 : ℝ) < 24)]
  have hb₁ : |iteratedDeriv 4 f ξ₁| ≤ M₄ := by simpa [Real.norm_eq_abs] using hM ξ₁ hξ₁
  have hb₂ : |iteratedDeriv 4 f ξ₂| ≤ M₄ := by simpa [Real.norm_eq_abs] using hM ξ₂ hξ₂
  have hsum : |iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂| ≤ 2 * M₄ :=
    (abs_add_le _ _).trans (by linarith)
  nlinarith [sq_nonneg h]

/-- One-dimensional `O(h^2)` Taylor consistency bound for the central first difference. -/
theorem secondOrderDeriv1_consistency_1D {f : ℝ → ℝ} {x₀ h M₃ : ℝ}
    (hf : ContDiff ℝ (3 : ℕ) f) (hh : h ≠ 0)
    (hM : ∀ x ∈ Set.Icc (x₀ - |h|) (x₀ + |h|), ‖iteratedDeriv 3 f x‖ ≤ M₃) :
    |(f (x₀ + h) - f (x₀ - h)) / (2 * h) - deriv f x₀| ≤ M₃ / 6 * h ^ 2 := by
  obtain ⟨ξ₁, hξ₁, heq₁⟩ := exists_taylor_lagrange (n := 2) hf x₀ h hh
  obtain ⟨ξ₂, hξ₂, heq₂⟩ := exists_taylor_lagrange (n := 2) hf x₀ (-h) (neg_ne_zero.mpr hh)
  rw [abs_neg] at hξ₂
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
    Nat.factorial_succ, iteratedDeriv_zero, iteratedDeriv_one, iteratedDeriv_two,
    Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, zero_add] at heq₁ heq₂
  rw [show x₀ + -h = x₀ - h by ring] at heq₂
  have hid : (f (x₀ + h) - f (x₀ - h)) / (2 * h) - deriv f x₀ =
      (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) / 12 * h ^ 2 := by
    rw [heq₁, heq₂]; field_simp; ring
  rw [hid, abs_mul, abs_of_nonneg (sq_nonneg h), abs_div, abs_of_pos (by positivity : (0 : ℝ) < 12)]
  have hb₁ : |iteratedDeriv 3 f ξ₁| ≤ M₃ := by simpa [Real.norm_eq_abs] using hM ξ₁ hξ₁
  have hb₂ : |iteratedDeriv 3 f ξ₂| ≤ M₃ := by simpa [Real.norm_eq_abs] using hM ξ₂ hξ₂
  have hsum : |iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂| ≤ 2 * M₃ :=
    (abs_add_le _ _).trans (by linarith)
  nlinarith [sq_nonneg h]

/-- Two-dimensional `O(h^2)` consistency bound for `secondOrderLaplacianStencil` on any `C^4`
field `F : ℝ × ℝ → ℝ` sampled on the uniform grid `(a + i h, a + j h)`. -/
theorem secondOrderLaplacianStencil_consistency_2D {F : ℝ × ℝ → ℝ} {D a h Mx₄ My₄ : ℝ}
    (i j : ℤ) (hF : ContDiff ℝ (4 : ℕ) F) (hh : h ≠ 0)
    (hMx : ∀ x ∈ Set.Icc (a + i * h - |h|) (a + i * h + |h|),
      ‖iteratedDeriv 4 (fun t ↦ F (t, a + j * h)) x‖ ≤ Mx₄)
    (hMy : ∀ y ∈ Set.Icc (a + j * h - |h|) (a + j * h + |h|),
      ‖iteratedDeriv 4 (fun t ↦ F (a + i * h, t)) y‖ ≤ My₄) :
    |secondOrderLaplacianStencil D h (fun q ↦ F (a + q.1 * h, a + q.2 * h)) (i, j) -
        D * (deriv (deriv (fun t ↦ F (t, a + j * h))) (a + i * h) +
          deriv (deriv (fun t ↦ F (a + i * h, t))) (a + j * h))| ≤
      |D| * ((Mx₄ + My₄) / 12) * h ^ 2 := by
  set x₀ := a + (i : ℝ) * h; set y₀ := a + (j : ℝ) * h
  have hcx : ContDiff ℝ (4 : ℕ) (fun t ↦ F (t, y₀)) := hF.comp (contDiff_id.prodMk contDiff_const)
  have hcy : ContDiff ℝ (4 : ℕ) (fun t ↦ F (x₀, t)) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hex := secondOrderDeriv2_consistency_1D hcx hh hMx
  have hey := secondOrderDeriv2_consistency_1D hcy hh hMy
  have hsplit : secondOrderLaplacianStencil D h (fun q ↦ F (a + q.1 * h, a + q.2 * h)) (i, j) -
      D * (deriv (deriv (fun t ↦ F (t, y₀))) x₀ + deriv (deriv (fun t ↦ F (x₀, t))) y₀) =
      D * (((F (x₀ + h, y₀) - 2 * F (x₀, y₀) + F (x₀ - h, y₀)) / h ^ 2 -
          deriv (deriv (fun t ↦ F (t, y₀))) x₀) +
        ((F (x₀, y₀ + h) - 2 * F (x₀, y₀) + F (x₀, y₀ - h)) / h ^ 2 -
          deriv (deriv (fun t ↦ F (x₀, t))) y₀)) := by
    simp only [secondOrderLaplacianStencil_apply, (grid_shift_one a h i).1,
      (grid_shift_one a h i).2, (grid_shift_one a h j).1, (grid_shift_one a h j).2]; ring
  rw [hsplit, abs_mul]
  have htri := (abs_add_le _ _).trans (add_le_add hex hey)
  nlinarith [abs_nonneg D]

/-- Two-dimensional `O(h^2)` consistency bound for `secondOrderAdvectionStencil` on any `C^3`
field `F : ℝ × ℝ → ℝ` sampled on the uniform grid `(a + i h, a + j h)`. -/
theorem secondOrderAdvectionStencil_consistency_2D {F : ℝ × ℝ → ℝ} {u a h Mx₃ My₃ : ℝ}
    (i j : ℤ) (hF : ContDiff ℝ (3 : ℕ) F) (hh : h ≠ 0)
    (hMx : ∀ x ∈ Set.Icc (a + i * h - |h|) (a + i * h + |h|),
      ‖iteratedDeriv 3 (fun t ↦ F (t, a + j * h)) x‖ ≤ Mx₃)
    (hMy : ∀ y ∈ Set.Icc (a + j * h - |h|) (a + j * h + |h|),
      ‖iteratedDeriv 3 (fun t ↦ F (a + i * h, t)) y‖ ≤ My₃) :
    |secondOrderAdvectionStencil u h (fun q ↦ F (a + q.1 * h, a + q.2 * h)) (i, j) -
        u * (deriv (fun t ↦ F (t, a + j * h)) (a + i * h) +
          deriv (fun t ↦ F (a + i * h, t)) (a + j * h))| ≤
      |u| * ((Mx₃ + My₃) / 6) * h ^ 2 := by
  set x₀ := a + (i : ℝ) * h; set y₀ := a + (j : ℝ) * h
  have hcx : ContDiff ℝ (3 : ℕ) (fun t ↦ F (t, y₀)) := hF.comp (contDiff_id.prodMk contDiff_const)
  have hcy : ContDiff ℝ (3 : ℕ) (fun t ↦ F (x₀, t)) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hex := secondOrderDeriv1_consistency_1D hcx hh hMx
  have hey := secondOrderDeriv1_consistency_1D hcy hh hMy
  have hsplit : secondOrderAdvectionStencil u h (fun q ↦ F (a + q.1 * h, a + q.2 * h)) (i, j) -
      u * (deriv (fun t ↦ F (t, y₀)) x₀ + deriv (fun t ↦ F (x₀, t)) y₀) =
      u * (((F (x₀ + h, y₀) - F (x₀ - h, y₀)) / (2 * h) - deriv (fun t ↦ F (t, y₀)) x₀) +
        ((F (x₀, y₀ + h) - F (x₀, y₀ - h)) / (2 * h) - deriv (fun t ↦ F (x₀, t)) y₀)) := by
    simp only [secondOrderAdvectionStencil_apply, (grid_shift_one a h i).1,
      (grid_shift_one a h i).2, (grid_shift_one a h j).1, (grid_shift_one a h j).2]; ring
  rw [hsplit, abs_mul]
  have htri := (abs_add_le _ _).trans (add_le_add hex hey)
  nlinarith [abs_nonneg u]

/-! ### Fourth-Order Spatial Discretization, Extrapolation, and Errata Counterexample -/

/-- Fourth-order nine-point discrete Laplacian stencil on `ℤ × ℤ` with diffusivity `D`. -/
noncomputable def fourthOrderLaplacianStencil (D h : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  D / (12 * h ^ 2) * (-c (p.1, p.2 - 2) + 16 * c (p.1, p.2 - 1) + 16 * c (p.1, p.2 + 1) -
    c (p.1, p.2 + 2) - c (p.1 - 2, p.2) + 16 * c (p.1 - 1, p.2) + 16 * c (p.1 + 1, p.2) -
    c (p.1 + 2, p.2) - 60 * c p)

theorem fourthOrderLaplacianStencil_def : fourthOrderLaplacianStencil = fun D h c p ↦
    D / (12 * h ^ 2) * (-c (p.1, p.2 - 2) + 16 * c (p.1, p.2 - 1) + 16 * c (p.1, p.2 + 1) -
      c (p.1, p.2 + 2) - c (p.1 - 2, p.2) + 16 * c (p.1 - 1, p.2) + 16 * c (p.1 + 1, p.2) -
      c (p.1 + 2, p.2) - 60 * c p) := by rfl

@[simp] theorem fourthOrderLaplacianStencil_apply (D h : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    fourthOrderLaplacianStencil D h c p =
      D / (12 * h ^ 2) * (-c (p.1, p.2 - 2) + 16 * c (p.1, p.2 - 1) + 16 * c (p.1, p.2 + 1) -
        c (p.1, p.2 + 2) - c (p.1 - 2, p.2) + 16 * c (p.1 - 1, p.2) + 16 * c (p.1 + 1, p.2) -
        c (p.1 + 2, p.2) - 60 * c p) := by rfl

/-- Unit-diffusivity (`D = 1`) form of the fourth-order nine-point Laplacian stencil. -/
theorem fourthOrderLaplacianStencil_one (h : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    fourthOrderLaplacianStencil 1 h c p =
      1 / (12 * h ^ 2) * (-c (p.1, p.2 - 2) + 16 * c (p.1, p.2 - 1) + 16 * c (p.1, p.2 + 1) -
        c (p.1, p.2 + 2) - c (p.1 - 2, p.2) + 16 * c (p.1 - 1, p.2) + 16 * c (p.1 + 1, p.2) -
        c (p.1 + 2, p.2) - 60 * c p) := by rfl

/-- Fourth-order constant-velocity advection stencil on `ℤ × ℤ`. -/
noncomputable def fourthOrderAdvectionConstStencil (u h : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  u / (12 * h) * (c (p.1, p.2 - 2) - 8 * c (p.1, p.2 - 1) + 8 * c (p.1, p.2 + 1) -
    c (p.1, p.2 + 2) + c (p.1 - 2, p.2) - 8 * c (p.1 - 1, p.2) + 8 * c (p.1 + 1, p.2) -
    c (p.1 + 2, p.2))

theorem fourthOrderAdvectionConstStencil_def : fourthOrderAdvectionConstStencil = fun u h c p ↦
    u / (12 * h) * (c (p.1, p.2 - 2) - 8 * c (p.1, p.2 - 1) + 8 * c (p.1, p.2 + 1) -
      c (p.1, p.2 + 2) + c (p.1 - 2, p.2) - 8 * c (p.1 - 1, p.2) + 8 * c (p.1 + 1, p.2) -
      c (p.1 + 2, p.2)) := by rfl

@[simp] theorem fourthOrderAdvectionConstStencil_apply (u h : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    fourthOrderAdvectionConstStencil u h c p =
      u / (12 * h) * (c (p.1, p.2 - 2) - 8 * c (p.1, p.2 - 1) + 8 * c (p.1, p.2 + 1) -
        c (p.1, p.2 + 2) + c (p.1 - 2, p.2) - 8 * c (p.1 - 1, p.2) + 8 * c (p.1 + 1, p.2) -
        c (p.1 + 2, p.2)) := by rfl

/-- One-dimensional `O(h^4)` Taylor consistency bound for the five-point second derivative
approximation `(-f(x₀ - 2h) + 16 f(x₀ - h) - 30 f(x₀) + 16 f(x₀ + h) - f(x₀ + 2h)) / (12 h^2)`. -/
theorem fourthOrderDeriv2_consistency_1D {f : ℝ → ℝ} {x₀ h M₆ : ℝ}
    (hf : ContDiff ℝ (6 : ℕ) f) (hh : h ≠ 0)
    (hM : ∀ x ∈ Set.Icc (x₀ - 2 * |h|) (x₀ + 2 * |h|), ‖iteratedDeriv 6 f x‖ ≤ M₆) :
    |(-f (x₀ - 2 * h) + 16 * f (x₀ - h) - 30 * f x₀ + 16 * f (x₀ + h) - f (x₀ + 2 * h)) /
        (12 * h ^ 2) - deriv (deriv f) x₀| ≤
      M₆ / 54 * h ^ 4 := by
  obtain ⟨ξ₁, hξ₁, heq₁⟩ := exists_taylor_lagrange (n := 5) hf x₀ (-2 * h)
    (mul_ne_zero (by norm_num) hh)
  obtain ⟨ξ₂, hξ₂, heq₂⟩ := exists_taylor_lagrange (n := 5) hf x₀ (-h) (neg_ne_zero.mpr hh)
  obtain ⟨ξ₃, hξ₃, heq₃⟩ := exists_taylor_lagrange (n := 5) hf x₀ h hh
  obtain ⟨ξ₄, hξ₄, heq₄⟩ := exists_taylor_lagrange (n := 5) hf x₀ (2 * h)
    (mul_ne_zero two_ne_zero hh)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
    Nat.factorial_succ, iteratedDeriv_zero, iteratedDeriv_one, iteratedDeriv_two,
    Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, zero_add] at heq₁ heq₂ heq₃ heq₄
  rw [show x₀ + -2 * h = x₀ - 2 * h by ring] at heq₁
  rw [show x₀ + -h = x₀ - h by ring] at heq₂
  have hid :
      (-f (x₀ - 2 * h) + 16 * f (x₀ - h) - 30 * f x₀ + 16 * f (x₀ + h) - f (x₀ + 2 * h)) /
          (12 * h ^ 2) - deriv (deriv f) x₀ =
        (-64 * iteratedDeriv 6 f ξ₁ + 16 * iteratedDeriv 6 f ξ₂ +
          16 * iteratedDeriv 6 f ξ₃ - 64 * iteratedDeriv 6 f ξ₄) / 8640 * h ^ 4 := by
    rw [heq₁, heq₂, heq₃, heq₄]; field_simp; ring
  have sub_one : Set.Icc (x₀ - |h|) (x₀ + |h|) ⊆ Set.Icc (x₀ - 2 * |h|) (x₀ + 2 * |h|) :=
    fun x hx ↦ ⟨by linarith [hx.1, abs_nonneg h], by linarith [hx.2, abs_nonneg h]⟩
  rw [show |-2 * h| = 2 * |h| by rw [abs_mul, abs_neg, abs_of_pos two_pos]] at hξ₁
  rw [abs_neg] at hξ₂
  rw [show |2 * h| = 2 * |h| by rw [abs_mul, abs_of_pos two_pos]] at hξ₄
  have hb₁ : |iteratedDeriv 6 f ξ₁| ≤ M₆ := by simpa [Real.norm_eq_abs] using hM ξ₁ hξ₁
  have hb₂ : |iteratedDeriv 6 f ξ₂| ≤ M₆ := by simpa [Real.norm_eq_abs] using hM ξ₂ (sub_one hξ₂)
  have hb₃ : |iteratedDeriv 6 f ξ₃| ≤ M₆ := by simpa [Real.norm_eq_abs] using hM ξ₃ (sub_one hξ₃)
  have hb₄ : |iteratedDeriv 6 f ξ₄| ≤ M₆ := by simpa [Real.norm_eq_abs] using hM ξ₄ hξ₄
  rw [hid, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ 4), abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 8640)]
  have hcomb : |-64 * iteratedDeriv 6 f ξ₁ + 16 * iteratedDeriv 6 f ξ₂ +
      16 * iteratedDeriv 6 f ξ₃ - 64 * iteratedDeriv 6 f ξ₄| ≤ 160 * M₆ := by
    have h12 := abs_add_le (-64 * iteratedDeriv 6 f ξ₁) (16 * iteratedDeriv 6 f ξ₂)
    have h123 := abs_add_le (-64 * iteratedDeriv 6 f ξ₁ + 16 * iteratedDeriv 6 f ξ₂)
      (16 * iteratedDeriv 6 f ξ₃)
    have h1234 := abs_sub (-64 * iteratedDeriv 6 f ξ₁ + 16 * iteratedDeriv 6 f ξ₂ +
      16 * iteratedDeriv 6 f ξ₃) (64 * iteratedDeriv 6 f ξ₄)
    simp only [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 64),
      abs_of_pos (by positivity : (0 : ℝ) < 16)] at h12 h123 h1234
    linarith
  nlinarith [ (by positivity : 0 ≤ h ^ 4) ]

/-- One-dimensional `O(h^4)` Taylor consistency bound for the four-point central first derivative
approximation `(f(x₀ - 2h) - 8 f(x₀ - h) + 8 f(x₀ + h) - f(x₀ + 2h)) / (12 h)`. -/
theorem fourthOrderDeriv1_consistency_1D {f : ℝ → ℝ} {x₀ h M₅ : ℝ}
    (hf : ContDiff ℝ (5 : ℕ) f) (hh : h ≠ 0)
    (hM : ∀ x ∈ Set.Icc (x₀ - 2 * |h|) (x₀ + 2 * |h|), ‖iteratedDeriv 5 f x‖ ≤ M₅) :
    |(f (x₀ - 2 * h) - 8 * f (x₀ - h) + 8 * f (x₀ + h) - f (x₀ + 2 * h)) / (12 * h) -
        deriv f x₀| ≤
      M₅ / 18 * h ^ 4 := by
  obtain ⟨ξ₁, hξ₁, heq₁⟩ := exists_taylor_lagrange (n := 4) hf x₀ (-2 * h)
    (mul_ne_zero (by norm_num) hh)
  obtain ⟨ξ₂, hξ₂, heq₂⟩ := exists_taylor_lagrange (n := 4) hf x₀ (-h) (neg_ne_zero.mpr hh)
  obtain ⟨ξ₃, hξ₃, heq₃⟩ := exists_taylor_lagrange (n := 4) hf x₀ h hh
  obtain ⟨ξ₄, hξ₄, heq₄⟩ := exists_taylor_lagrange (n := 4) hf x₀ (2 * h)
    (mul_ne_zero two_ne_zero hh)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
    Nat.factorial_succ, iteratedDeriv_zero, iteratedDeriv_one, iteratedDeriv_two,
    Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, zero_add] at heq₁ heq₂ heq₃ heq₄
  rw [show x₀ + -2 * h = x₀ - 2 * h by ring] at heq₁
  rw [show x₀ + -h = x₀ - h by ring] at heq₂
  have hid :
      (f (x₀ - 2 * h) - 8 * f (x₀ - h) + 8 * f (x₀ + h) - f (x₀ + 2 * h)) / (12 * h) -
          deriv f x₀ =
        (-32 * iteratedDeriv 5 f ξ₁ + 8 * iteratedDeriv 5 f ξ₂ +
          8 * iteratedDeriv 5 f ξ₃ - 32 * iteratedDeriv 5 f ξ₄) / 1440 * h ^ 4 := by
    rw [heq₁, heq₂, heq₃, heq₄]; field_simp; ring
  have sub_one : Set.Icc (x₀ - |h|) (x₀ + |h|) ⊆ Set.Icc (x₀ - 2 * |h|) (x₀ + 2 * |h|) :=
    fun x hx ↦ ⟨by linarith [hx.1, abs_nonneg h], by linarith [hx.2, abs_nonneg h]⟩
  rw [show |-2 * h| = 2 * |h| by rw [abs_mul, abs_neg, abs_of_pos two_pos]] at hξ₁
  rw [abs_neg] at hξ₂
  rw [show |2 * h| = 2 * |h| by rw [abs_mul, abs_of_pos two_pos]] at hξ₄
  have hb₁ : |iteratedDeriv 5 f ξ₁| ≤ M₅ := by simpa [Real.norm_eq_abs] using hM ξ₁ hξ₁
  have hb₂ : |iteratedDeriv 5 f ξ₂| ≤ M₅ := by simpa [Real.norm_eq_abs] using hM ξ₂ (sub_one hξ₂)
  have hb₃ : |iteratedDeriv 5 f ξ₃| ≤ M₅ := by simpa [Real.norm_eq_abs] using hM ξ₃ (sub_one hξ₃)
  have hb₄ : |iteratedDeriv 5 f ξ₄| ≤ M₅ := by simpa [Real.norm_eq_abs] using hM ξ₄ hξ₄
  rw [hid, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ 4), abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 1440)]
  have hcomb : |-32 * iteratedDeriv 5 f ξ₁ + 8 * iteratedDeriv 5 f ξ₂ +
      8 * iteratedDeriv 5 f ξ₃ - 32 * iteratedDeriv 5 f ξ₄| ≤ 80 * M₅ := by
    have h12 := abs_add_le (-32 * iteratedDeriv 5 f ξ₁) (8 * iteratedDeriv 5 f ξ₂)
    have h123 := abs_add_le (-32 * iteratedDeriv 5 f ξ₁ + 8 * iteratedDeriv 5 f ξ₂)
      (8 * iteratedDeriv 5 f ξ₃)
    have h1234 := abs_sub (-32 * iteratedDeriv 5 f ξ₁ + 8 * iteratedDeriv 5 f ξ₂ +
      8 * iteratedDeriv 5 f ξ₃) (32 * iteratedDeriv 5 f ξ₄)
    simp only [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 32),
      abs_of_pos (by positivity : (0 : ℝ) < 8)] at h12 h123 h1234
    linarith
  nlinarith [ (by positivity : 0 ≤ h ^ 4) ]

/-- Two-dimensional `O(h^4)` Taylor consistency bound for `fourthOrderLaplacianStencil` on any
`C^6` field `F : ℝ × ℝ → ℝ` sampled on `(a + i h, a + j h)`. -/
theorem fourthOrderLaplacianStencil_consistency_2D {F : ℝ × ℝ → ℝ} {D a h Mx₆ My₆ : ℝ}
    (i j : ℤ) (hF : ContDiff ℝ (6 : ℕ) F) (hh : h ≠ 0)
    (hMx : ∀ x ∈ Set.Icc (a + i * h - 2 * |h|) (a + i * h + 2 * |h|),
      ‖iteratedDeriv 6 (fun t ↦ F (t, a + j * h)) x‖ ≤ Mx₆)
    (hMy : ∀ y ∈ Set.Icc (a + j * h - 2 * |h|) (a + j * h + 2 * |h|),
      ‖iteratedDeriv 6 (fun t ↦ F (a + i * h, t)) y‖ ≤ My₆) :
    |fourthOrderLaplacianStencil D h (fun q ↦ F (a + q.1 * h, a + q.2 * h)) (i, j) -
        D * (deriv (deriv (fun t ↦ F (t, a + j * h))) (a + i * h) +
          deriv (deriv (fun t ↦ F (a + i * h, t))) (a + j * h))| ≤
      |D| * ((Mx₆ + My₆) / 54) * h ^ 4 := by
  set x₀ := a + (i : ℝ) * h; set y₀ := a + (j : ℝ) * h
  have hcx : ContDiff ℝ (6 : ℕ) (fun t ↦ F (t, y₀)) := hF.comp (contDiff_id.prodMk contDiff_const)
  have hcy : ContDiff ℝ (6 : ℕ) (fun t ↦ F (x₀, t)) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hex := fourthOrderDeriv2_consistency_1D hcx hh hMx
  have hey := fourthOrderDeriv2_consistency_1D hcy hh hMy
  have hsplit :
      fourthOrderLaplacianStencil D h (fun q ↦ F (a + q.1 * h, a + q.2 * h)) (i, j) -
        D * (deriv (deriv (fun t ↦ F (t, y₀))) x₀ + deriv (deriv (fun t ↦ F (x₀, t))) y₀) =
      D * (((-F (x₀ - 2 * h, y₀) + 16 * F (x₀ - h, y₀) - 30 * F (x₀, y₀) +
          16 * F (x₀ + h, y₀) - F (x₀ + 2 * h, y₀)) / (12 * h ^ 2) -
          deriv (deriv (fun t ↦ F (t, y₀))) x₀) +
        ((-F (x₀, y₀ - 2 * h) + 16 * F (x₀, y₀ - h) - 30 * F (x₀, y₀) +
          16 * F (x₀, y₀ + h) - F (x₀, y₀ + 2 * h)) / (12 * h ^ 2) -
          deriv (deriv (fun t ↦ F (x₀, t))) y₀)) := by
    simp only [fourthOrderLaplacianStencil_apply, (grid_shift_one a h i).1,
      (grid_shift_one a h i).2, (grid_shift_two a h i).1, (grid_shift_two a h i).2,
      (grid_shift_one a h j).1, (grid_shift_one a h j).2, (grid_shift_two a h j).1,
      (grid_shift_two a h j).2]; ring
  rw [hsplit, abs_mul]
  have htri := (abs_add_le _ _).trans (add_le_add hex hey)
  nlinarith [abs_nonneg D]

/-- Exactness of `fourthOrderLaplacianStencil` on bivariate polynomials `P(x) * Q(y)` of
coordinate degree at most `5`. -/
theorem fourthOrderLaplacianStencil_polynomial_exact {P Q : Polynomial ℝ}
    (hP : P.natDegree ≤ 5) (hQ : Q.natDegree ≤ 5) (D a h : ℝ) (hh : h ≠ 0) (i j : ℤ) :
    fourthOrderLaplacianStencil D h
        (fun q ↦ P.eval (a + q.1 * h) * Q.eval (a + q.2 * h)) (i, j) =
      D * ((Polynomial.derivative^[2] P).eval (a + i * h) * Q.eval (a + j * h) +
        P.eval (a + i * h) * (Polynomial.derivative^[2] Q).eval (a + j * h)) := by
  set x₀ := a + (i : ℝ) * h; set y₀ := a + (j : ℝ) * h
  have hP6 : Polynomial.derivative^[6] P = 0 :=
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hP)
  have hQ6 : Polynomial.derivative^[6] Q = 0 :=
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hQ)
  have hex : (-P.eval (x₀ - 2 * h) + 16 * P.eval (x₀ - h) - 30 * P.eval x₀ +
      16 * P.eval (x₀ + h) - P.eval (x₀ + 2 * h)) / (12 * h ^ 2) =
      (Polynomial.derivative^[2] P).eval x₀ := by
    have hb := fourthOrderDeriv2_consistency_1D (x₀ := x₀) (M₆ := 0)
      (contDiff_polynomial_eval P 6) hh fun x _ ↦ by
        rw [iteratedDeriv_polynomial_eval, hP6]; simp
    rw [← iteratedDeriv_two, iteratedDeriv_polynomial_eval] at hb
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hb))
  have hey : (-Q.eval (y₀ - 2 * h) + 16 * Q.eval (y₀ - h) - 30 * Q.eval y₀ +
      16 * Q.eval (y₀ + h) - Q.eval (y₀ + 2 * h)) / (12 * h ^ 2) =
      (Polynomial.derivative^[2] Q).eval y₀ := by
    have hb := fourthOrderDeriv2_consistency_1D (x₀ := y₀) (M₆ := 0)
      (contDiff_polynomial_eval Q 6) hh fun y _ ↦ by
        rw [iteratedDeriv_polynomial_eval, hQ6]; simp
    rw [← iteratedDeriv_two, iteratedDeriv_polynomial_eval] at hb
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hb))
  have hsplit : fourthOrderLaplacianStencil D h
      (fun q ↦ P.eval (a + q.1 * h) * Q.eval (a + q.2 * h)) (i, j) =
      D * (((-P.eval (x₀ - 2 * h) + 16 * P.eval (x₀ - h) - 30 * P.eval x₀ +
          16 * P.eval (x₀ + h) - P.eval (x₀ + 2 * h)) / (12 * h ^ 2)) * Q.eval y₀ +
        P.eval x₀ * ((-Q.eval (y₀ - 2 * h) + 16 * Q.eval (y₀ - h) - 30 * Q.eval y₀ +
          16 * Q.eval (y₀ + h) - Q.eval (y₀ + 2 * h)) / (12 * h ^ 2))) := by
    simp only [fourthOrderLaplacianStencil_apply, (grid_shift_one a h i).1,
      (grid_shift_one a h i).2, (grid_shift_two a h i).1, (grid_shift_two a h i).2,
      (grid_shift_one a h j).1, (grid_shift_one a h j).2, (grid_shift_two a h j).1,
      (grid_shift_two a h j).2]; ring
  rw [hsplit, hex, hey]

/-- Exactness of `fourthOrderAdvectionConstStencil` on bivariate polynomials `P(x) * Q(y)` of
coordinate degree at most `4`. -/
theorem fourthOrderAdvectionConstStencil_polynomial_exact {P Q : Polynomial ℝ}
    (hP : P.natDegree ≤ 4) (hQ : Q.natDegree ≤ 4) (u a h : ℝ) (hh : h ≠ 0) (i j : ℤ) :
    fourthOrderAdvectionConstStencil u h
        (fun q ↦ P.eval (a + q.1 * h) * Q.eval (a + q.2 * h)) (i, j) =
      u * (P.derivative.eval (a + i * h) * Q.eval (a + j * h) +
        P.eval (a + i * h) * Q.derivative.eval (a + j * h)) := by
  set x₀ := a + (i : ℝ) * h; set y₀ := a + (j : ℝ) * h
  have hP5 : Polynomial.derivative^[5] P = 0 :=
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hP)
  have hQ5 : Polynomial.derivative^[5] Q = 0 :=
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hQ)
  have hex : (P.eval (x₀ - 2 * h) - 8 * P.eval (x₀ - h) + 8 * P.eval (x₀ + h) -
      P.eval (x₀ + 2 * h)) / (12 * h) = P.derivative.eval x₀ := by
    have hb := fourthOrderDeriv1_consistency_1D (x₀ := x₀) (M₅ := 0)
      (contDiff_polynomial_eval P 5) hh fun x _ ↦ by
        rw [iteratedDeriv_polynomial_eval, hP5]; simp
    rw [P.deriv] at hb; exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hb))
  have hey : (Q.eval (y₀ - 2 * h) - 8 * Q.eval (y₀ - h) + 8 * Q.eval (y₀ + h) -
      Q.eval (y₀ + 2 * h)) / (12 * h) = Q.derivative.eval y₀ := by
    have hb := fourthOrderDeriv1_consistency_1D (x₀ := y₀) (M₅ := 0)
      (contDiff_polynomial_eval Q 5) hh fun y _ ↦ by
        rw [iteratedDeriv_polynomial_eval, hQ5]; simp
    rw [Q.deriv] at hb; exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hb))
  have hsplit : fourthOrderAdvectionConstStencil u h
      (fun q ↦ P.eval (a + q.1 * h) * Q.eval (a + q.2 * h)) (i, j) =
      u * (((P.eval (x₀ - 2 * h) - 8 * P.eval (x₀ - h) + 8 * P.eval (x₀ + h) -
          P.eval (x₀ + 2 * h)) / (12 * h)) * Q.eval y₀ +
        P.eval x₀ * ((Q.eval (y₀ - 2 * h) - 8 * Q.eval (y₀ - h) + 8 * Q.eval (y₀ + h) -
          Q.eval (y₀ + 2 * h)) / (12 * h))) := by
    simp only [fourthOrderAdvectionConstStencil_apply, (grid_shift_one a h i).1,
      (grid_shift_one a h i).2, (grid_shift_two a h i).1, (grid_shift_two a h i).2,
      (grid_shift_one a h j).1, (grid_shift_one a h j).2, (grid_shift_two a h j).1,
      (grid_shift_two a h j).2]; ring
  rw [hsplit, hex, hey]

/-- True fourth-order symmetric one-dimensional extrapolation eliminating `f'`, `f''`, and `f'''`
from `f(x ± h)` and `f(x ± 2h)`. -/
noncomputable def fourthOrderExtrap1D (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (4 * f (x + h) + 4 * f (x - h) - f (x + 2 * h) - f (x - 2 * h)) / 6

theorem fourthOrderExtrap1D_def : fourthOrderExtrap1D =
    fun f x h ↦ (4 * f (x + h) + 4 * f (x - h) - f (x + 2 * h) - f (x - 2 * h)) / 6 := by rfl

@[simp] theorem fourthOrderExtrap1D_apply (f : ℝ → ℝ) (x h : ℝ) :
    fourthOrderExtrap1D f x h =
      (4 * f (x + h) + 4 * f (x - h) - f (x + 2 * h) - f (x - 2 * h)) / 6 := by rfl

/-- Literal swapped-weight near-boundary extrapolation formula printed in the source manuscript. -/
noncomputable def paperBoundaryExtrap1D (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (4 * f (x + 2 * h) + 4 * f (x - 2 * h) - f (x + h) - f (x - h)) / 6

theorem paperBoundaryExtrap1D_def : paperBoundaryExtrap1D =
    fun f x h ↦ (4 * f (x + 2 * h) + 4 * f (x - 2 * h) - f (x + h) - f (x - h)) / 6 := by rfl

@[simp] theorem paperBoundaryExtrap1D_apply (f : ℝ → ℝ) (x h : ℝ) :
    paperBoundaryExtrap1D f x h =
      (4 * f (x + 2 * h) + 4 * f (x - 2 * h) - f (x + h) - f (x - h)) / 6 := by rfl

/-- One-dimensional `O(h^4)` error bound for `fourthOrderExtrap1D` on any `C^4` function. -/
theorem fourthOrderExtrap1D_consistency {f : ℝ → ℝ} {x₀ h M₄ : ℝ}
    (hf : ContDiff ℝ (4 : ℕ) f)
    (hM : ∀ x ∈ Set.Icc (x₀ - 2 * |h|) (x₀ + 2 * |h|), ‖iteratedDeriv 4 f x‖ ≤ M₄) :
    |fourthOrderExtrap1D f x₀ h - f x₀| ≤ 5 / 18 * M₄ * h ^ 4 := by
  by_cases hh : h = 0
  · subst hh
    have hzero : fourthOrderExtrap1D f x₀ 0 - f x₀ = 0 := by
      simp only [fourthOrderExtrap1D_apply, mul_zero, add_zero, sub_zero]; ring
    rw [hzero]; norm_num
  obtain ⟨ξ₁, hξ₁, heq₁⟩ := exists_taylor_lagrange (n := 3) hf x₀ h hh
  obtain ⟨ξ₂, hξ₂, heq₂⟩ := exists_taylor_lagrange (n := 3) hf x₀ (-h) (neg_ne_zero.mpr hh)
  obtain ⟨ξ₃, hξ₃, heq₃⟩ := exists_taylor_lagrange (n := 3) hf x₀ (2 * h)
    (mul_ne_zero two_ne_zero hh)
  obtain ⟨ξ₄, hξ₄, heq₄⟩ := exists_taylor_lagrange (n := 3) hf x₀ (-2 * h)
    (mul_ne_zero (by norm_num) hh)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
    Nat.factorial_succ, iteratedDeriv_zero, iteratedDeriv_one, iteratedDeriv_two,
    Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, zero_add] at heq₁ heq₂ heq₃ heq₄
  rw [show x₀ + -h = x₀ - h by ring] at heq₂
  rw [show x₀ + -2 * h = x₀ - 2 * h by ring] at heq₄
  have hid : fourthOrderExtrap1D f x₀ h - f x₀ =
      (4 * iteratedDeriv 4 f ξ₁ + 4 * iteratedDeriv 4 f ξ₂ -
        16 * iteratedDeriv 4 f ξ₃ - 16 * iteratedDeriv 4 f ξ₄) / 144 * h ^ 4 := by
    simp only [fourthOrderExtrap1D_apply, heq₁, heq₂, heq₃, heq₄]; ring
  have sub_one : Set.Icc (x₀ - |h|) (x₀ + |h|) ⊆ Set.Icc (x₀ - 2 * |h|) (x₀ + 2 * |h|) :=
    fun x hx ↦ ⟨by linarith [hx.1, abs_nonneg h], by linarith [hx.2, abs_nonneg h]⟩
  rw [abs_neg] at hξ₂
  rw [show |2 * h| = 2 * |h| by rw [abs_mul, abs_of_pos two_pos]] at hξ₃
  rw [show |-2 * h| = 2 * |h| by rw [abs_mul, abs_neg, abs_of_pos two_pos]] at hξ₄
  have hb₁ : |iteratedDeriv 4 f ξ₁| ≤ M₄ := by simpa [Real.norm_eq_abs] using hM ξ₁ (sub_one hξ₁)
  have hb₂ : |iteratedDeriv 4 f ξ₂| ≤ M₄ := by simpa [Real.norm_eq_abs] using hM ξ₂ (sub_one hξ₂)
  have hb₃ : |iteratedDeriv 4 f ξ₃| ≤ M₄ := by simpa [Real.norm_eq_abs] using hM ξ₃ hξ₃
  have hb₄ : |iteratedDeriv 4 f ξ₄| ≤ M₄ := by simpa [Real.norm_eq_abs] using hM ξ₄ hξ₄
  rw [hid, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ 4), abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 144)]
  have hcomb : |4 * iteratedDeriv 4 f ξ₁ + 4 * iteratedDeriv 4 f ξ₂ -
      16 * iteratedDeriv 4 f ξ₃ - 16 * iteratedDeriv 4 f ξ₄| ≤ 40 * M₄ := by
    have h12 := abs_add_le (4 * iteratedDeriv 4 f ξ₁) (4 * iteratedDeriv 4 f ξ₂)
    have h123 := abs_sub (4 * iteratedDeriv 4 f ξ₁ + 4 * iteratedDeriv 4 f ξ₂)
      (16 * iteratedDeriv 4 f ξ₃)
    have h1234 := abs_sub (4 * iteratedDeriv 4 f ξ₁ + 4 * iteratedDeriv 4 f ξ₂ -
      16 * iteratedDeriv 4 f ξ₃) (16 * iteratedDeriv 4 f ξ₄)
    simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4),
      abs_of_pos (by positivity : (0 : ℝ) < 16)] at h12 h123 h1234
    linarith
  nlinarith [ (by positivity : 0 ≤ h ^ 4) ]

/-- Exactness of `fourthOrderExtrap1D` on all cubic polynomials (`natDegree ≤ 3`). -/
theorem fourthOrderExtrap1D_polynomial_exact {P : Polynomial ℝ} (hP : P.natDegree ≤ 3)
    (x h : ℝ) : fourthOrderExtrap1D (fun t ↦ P.eval t) x h = P.eval x := by
  have hP4 : Polynomial.derivative^[4] P = 0 :=
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hP)
  have hb := fourthOrderExtrap1D_consistency (x₀ := x) (h := h) (M₄ := 0)
    (contDiff_polynomial_eval P 4) fun t _ ↦ by rw [iteratedDeriv_polynomial_eval, hP4]; simp
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hb))

/-- Counterexample showing that the swapped extrapolation formula `paperBoundaryExtrap1D` has
`Θ(h^2)` error `5 h^2 ≠ 0` on the quadratic `t ↦ t^2` at `0` for every `h ≠ 0`. -/
theorem paperBoundaryExtrap1D_quadratic_counterexample {h : ℝ} (hh : h ≠ 0) :
    paperBoundaryExtrap1D (fun t : ℝ ↦ t ^ 2) 0 h - (0 : ℝ) ^ 2 = 5 * h ^ 2 ∧
      paperBoundaryExtrap1D (fun t : ℝ ↦ t ^ 2) 0 h - (0 : ℝ) ^ 2 ≠ 0 := by
  have heq : paperBoundaryExtrap1D (fun t : ℝ ↦ t ^ 2) 0 h - (0 : ℝ) ^ 2 = 5 * h ^ 2 := by
    simp only [paperBoundaryExtrap1D_apply]; ring
  exact ⟨heq, heq ▸ mul_ne_zero (by norm_num) (pow_ne_zero 2 hh)⟩

/-- One-dimensional algebraic reduction of the five-point fourth-order second-difference stencil
to `12 c_{j-1} - 24 c_j + 12 c_{j+1}` under the fourth-order extrapolation relation. -/
theorem fourthOrderDeriv2_extrap_reduction_1D (c : ℤ → ℝ) (j : ℤ)
    (hextrap : 6 * c j = 4 * c (j + 1) + 4 * c (j - 1) - c (j + 2) - c (j - 2)) :
    -c (j - 2) + 16 * c (j - 1) - 30 * c j + 16 * c (j + 1) - c (j + 2) =
      12 * c (j - 1) - 24 * c j + 12 * c (j + 1) := by linarith

/-- Near-boundary reduction of `fourthOrderLaplacianStencil` at `(2, N - 1)` when the fourth-order
extrapolation relation holds along both coordinate axes. -/
theorem fourthOrderLaplacianStencil_nearBoundary_reduction (h : ℝ) (c : ℤ × ℤ → ℝ) (N : ℤ)
    (hx : 6 * c (2, N - 1) =
      4 * c (3, N - 1) + 4 * c (1, N - 1) - c (4, N - 1) - c (0, N - 1))
    (hy : 6 * c (2, N - 1) =
      4 * c (2, N) + 4 * c (2, N - 2) - c (2, N + 1) - c (2, N - 3)) :
    fourthOrderLaplacianStencil 1 h c (2, N - 1) =
      (12 * c (1, N - 1) + 12 * c (3, N - 1) + 12 * c (2, N - 2) + 12 * c (2, N) -
        48 * c (2, N - 1)) / (12 * h ^ 2) := by
  simp only [fourthOrderLaplacianStencil_apply, one_div]
  rw [show (2 : ℤ) - 2 = 0 by omega, show (2 : ℤ) - 1 = 1 by omega,
    show (2 : ℤ) + 1 = 3 by omega, show (2 : ℤ) + 2 = 4 by omega,
    show N - 1 - 2 = N - 3 by omega, show N - 1 - 1 = N - 2 by omega,
    show N - 1 + 1 = N by omega, show N - 1 + 2 = N + 1 by omega]
  have hnum : -c (2, N - 3) + 16 * c (2, N - 2) + 16 * c (2, N) - c (2, N + 1) -
      c (0, N - 1) + 16 * c (1, N - 1) + 16 * c (3, N - 1) - c (4, N - 1) -
      60 * c (2, N - 1) =
      12 * c (1, N - 1) + 12 * c (3, N - 1) + 12 * c (2, N - 2) + 12 * c (2, N) -
        48 * c (2, N - 1) := by linarith
  rw [hnum, inv_mul_eq_div]

/-- General equivalence between `fourthOrderLaplacianStencil` and `secondOrderLaplacianStencil`
at any lattice node where the fourth-order extrapolation identity holds along both axes. -/
theorem fourthOrderLaplacianStencil_eq_secondOrder_of_extrap (D h : ℝ) (c : ℤ × ℤ → ℝ)
    (p : ℤ × ℤ)
    (hx : 6 * c p = 4 * c (p.1 + 1, p.2) + 4 * c (p.1 - 1, p.2) -
      c (p.1 + 2, p.2) - c (p.1 - 2, p.2))
    (hy : 6 * c p = 4 * c (p.1, p.2 + 1) + 4 * c (p.1, p.2 - 1) -
      c (p.1, p.2 + 2) - c (p.1, p.2 - 2)) :
    fourthOrderLaplacianStencil D h c p = secondOrderLaplacianStencil D h c p := by
  simp only [fourthOrderLaplacianStencil_apply, secondOrderLaplacianStencil_apply]
  have hnum : -c (p.1, p.2 - 2) + 16 * c (p.1, p.2 - 1) + 16 * c (p.1, p.2 + 1) -
      c (p.1, p.2 + 2) - c (p.1 - 2, p.2) + 16 * c (p.1 - 1, p.2) +
      16 * c (p.1 + 1, p.2) - c (p.1 + 2, p.2) - 60 * c p =
      12 * (c (p.1, p.2 + 1) + c (p.1, p.2 - 1) + c (p.1 + 1, p.2) +
        c (p.1 - 1, p.2) - 4 * c p) := by linarith
  rw [hnum, div_mul_eq_mul_div, show D * (12 * (c (p.1, p.2 + 1) + c (p.1, p.2 - 1) +
      c (p.1 + 1, p.2) + c (p.1 - 1, p.2) - 4 * c p)) =
      12 * (D * (c (p.1, p.2 + 1) + c (p.1, p.2 - 1) + c (p.1 + 1, p.2) +
        c (p.1 - 1, p.2) - 4 * c p)) by ring,
    mul_div_mul_left _ _ (by norm_num : (12 : ℝ) ≠ 0), mul_div_assoc]

/-! ### Variable-Coefficient Fourth-Order Operators and Manufactured Solutions -/

/-- Fourth-order conservative variable-coefficient advection stencil approximating `∇ · (u⃗ c)`
on `ℤ × ℤ`. -/
noncomputable def fourthOrderVarAdvectionStencil (h : ℝ) (ux uy c : ℤ × ℤ → ℝ)
    (p : ℤ × ℤ) : ℝ :=
  (ux (p.1 - 2, p.2) * c (p.1 - 2, p.2) - 8 * ux (p.1 - 1, p.2) * c (p.1 - 1, p.2) +
      8 * ux (p.1 + 1, p.2) * c (p.1 + 1, p.2) - ux (p.1 + 2, p.2) * c (p.1 + 2, p.2)) /
      (12 * h) +
    (uy (p.1, p.2 - 2) * c (p.1, p.2 - 2) - 8 * uy (p.1, p.2 - 1) * c (p.1, p.2 - 1) +
      8 * uy (p.1, p.2 + 1) * c (p.1, p.2 + 1) - uy (p.1, p.2 + 2) * c (p.1, p.2 + 2)) /
      (12 * h)

theorem fourthOrderVarAdvectionStencil_def : fourthOrderVarAdvectionStencil = fun h ux uy c p ↦
    (ux (p.1 - 2, p.2) * c (p.1 - 2, p.2) - 8 * ux (p.1 - 1, p.2) * c (p.1 - 1, p.2) +
        8 * ux (p.1 + 1, p.2) * c (p.1 + 1, p.2) -
        ux (p.1 + 2, p.2) * c (p.1 + 2, p.2)) / (12 * h) +
      (uy (p.1, p.2 - 2) * c (p.1, p.2 - 2) - 8 * uy (p.1, p.2 - 1) * c (p.1, p.2 - 1) +
        8 * uy (p.1, p.2 + 1) * c (p.1, p.2 + 1) -
        uy (p.1, p.2 + 2) * c (p.1, p.2 + 2)) / (12 * h) := by rfl

@[simp] theorem fourthOrderVarAdvectionStencil_apply (h : ℝ) (ux uy c : ℤ × ℤ → ℝ)
    (p : ℤ × ℤ) : fourthOrderVarAdvectionStencil h ux uy c p =
      (ux (p.1 - 2, p.2) * c (p.1 - 2, p.2) - 8 * ux (p.1 - 1, p.2) * c (p.1 - 1, p.2) +
          8 * ux (p.1 + 1, p.2) * c (p.1 + 1, p.2) -
          ux (p.1 + 2, p.2) * c (p.1 + 2, p.2)) / (12 * h) +
        (uy (p.1, p.2 - 2) * c (p.1, p.2 - 2) - 8 * uy (p.1, p.2 - 1) * c (p.1, p.2 - 1) +
          8 * uy (p.1, p.2 + 1) * c (p.1, p.2 + 1) -
          uy (p.1, p.2 + 2) * c (p.1, p.2 + 2)) / (12 * h) := by rfl

/-- Reduction of `fourthOrderVarAdvectionStencil` to `fourthOrderAdvectionConstStencil` when
both velocity components equal a constant scalar `u`. -/
theorem fourthOrderVarAdvectionStencil_const (u h : ℝ) (c : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    fourthOrderVarAdvectionStencil h (fun _ ↦ u) (fun _ ↦ u) c p =
      fourthOrderAdvectionConstStencil u h c p := by
  simp only [fourthOrderVarAdvectionStencil_apply, fourthOrderAdvectionConstStencil_apply]; ring

/-- Two-dimensional `O(h^4)` consistency bound for `fourthOrderVarAdvectionStencil` approximating
the divergence `∂_x (u_x F) + ∂_y (u_y F)` on `C^5` fields. -/
theorem fourthOrderVarAdvectionStencil_consistency_2D {Ux Uy F : ℝ × ℝ → ℝ}
    {a h Mx₅ My₅ : ℝ} (i j : ℤ)
    (hUx : ContDiff ℝ (5 : ℕ) Ux) (hUy : ContDiff ℝ (5 : ℕ) Uy) (hF : ContDiff ℝ (5 : ℕ) F)
    (hh : h ≠ 0)
    (hMx : ∀ x ∈ Set.Icc (a + i * h - 2 * |h|) (a + i * h + 2 * |h|),
      ‖iteratedDeriv 5 (fun t ↦ Ux (t, a + j * h) * F (t, a + j * h)) x‖ ≤ Mx₅)
    (hMy : ∀ y ∈ Set.Icc (a + j * h - 2 * |h|) (a + j * h + 2 * |h|),
      ‖iteratedDeriv 5 (fun t ↦ Uy (a + i * h, t) * F (a + i * h, t)) y‖ ≤ My₅) :
    |fourthOrderVarAdvectionStencil h
        (fun q ↦ Ux (a + q.1 * h, a + q.2 * h))
        (fun q ↦ Uy (a + q.1 * h, a + q.2 * h))
        (fun q ↦ F (a + q.1 * h, a + q.2 * h)) (i, j) -
      (deriv (fun t ↦ Ux (t, a + j * h) * F (t, a + j * h)) (a + i * h) +
        deriv (fun t ↦ Uy (a + i * h, t) * F (a + i * h, t)) (a + j * h))| ≤
      (Mx₅ + My₅) / 18 * h ^ 4 := by
  set x₀ := a + (i : ℝ) * h; set y₀ := a + (j : ℝ) * h
  have hcx : ContDiff ℝ (5 : ℕ) (fun t ↦ Ux (t, y₀) * F (t, y₀)) :=
    ContDiff.mul (hUx.comp (contDiff_id.prodMk contDiff_const))
      (hF.comp (contDiff_id.prodMk contDiff_const))
  have hcy : ContDiff ℝ (5 : ℕ) (fun t ↦ Uy (x₀, t) * F (x₀, t)) :=
    ContDiff.mul (hUy.comp (contDiff_const.prodMk contDiff_id))
      (hF.comp (contDiff_const.prodMk contDiff_id))
  have hex := fourthOrderDeriv1_consistency_1D hcx hh hMx
  have hey := fourthOrderDeriv1_consistency_1D hcy hh hMy
  have hsplit : fourthOrderVarAdvectionStencil h
      (fun q ↦ Ux (a + q.1 * h, a + q.2 * h)) (fun q ↦ Uy (a + q.1 * h, a + q.2 * h))
      (fun q ↦ F (a + q.1 * h, a + q.2 * h)) (i, j) -
      (deriv (fun t ↦ Ux (t, y₀) * F (t, y₀)) x₀ + deriv (fun t ↦ Uy (x₀, t) * F (x₀, t)) y₀) =
      ((Ux (x₀ - 2 * h, y₀) * F (x₀ - 2 * h, y₀) - 8 * (Ux (x₀ - h, y₀) * F (x₀ - h, y₀)) +
          8 * (Ux (x₀ + h, y₀) * F (x₀ + h, y₀)) -
          Ux (x₀ + 2 * h, y₀) * F (x₀ + 2 * h, y₀)) / (12 * h) -
        deriv (fun t ↦ Ux (t, y₀) * F (t, y₀)) x₀) +
      ((Uy (x₀, y₀ - 2 * h) * F (x₀, y₀ - 2 * h) - 8 * (Uy (x₀, y₀ - h) * F (x₀, y₀ - h)) +
          8 * (Uy (x₀, y₀ + h) * F (x₀, y₀ + h)) -
          Uy (x₀, y₀ + 2 * h) * F (x₀, y₀ + 2 * h)) / (12 * h) -
        deriv (fun t ↦ Uy (x₀, t) * F (x₀, t)) y₀) := by
    simp only [fourthOrderVarAdvectionStencil_apply, (grid_shift_one a h i).1,
      (grid_shift_one a h i).2, (grid_shift_two a h i).1, (grid_shift_two a h i).2,
      (grid_shift_one a h j).1, (grid_shift_one a h j).2, (grid_shift_two a h j).1,
      (grid_shift_two a h j).2]; ring
  rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)

/-- Bounded linear fourth-order Laplacian operator on `GridState N`, applying the nine-point
stencil at deep interior nodes, the extrapolated five-point stencil at near-boundary interior
nodes, and `0` on `IsBoundaryIdx`. -/
noncomputable def fourthOrderLaplacianOp (D h : ℝ) (N : ℕ) : GridState N →L[ℝ] GridState N :=
  mkGridStateCLM
    (fun c p ↦ if IsBoundaryIdx p then 0
      else if IsDeepInteriorIdx p then
        fourthOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1)
      else secondOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1))
    (fun c₁ c₂ p ↦ by
      split_ifs; · ring
      · simp only [fourthOrderLaplacianStencil_apply, gridExtendZero_add]; ring
      · simp only [secondOrderLaplacianStencil_apply, gridExtendZero_add]; ring)
    (fun r c p ↦ by
      split_ifs; · ring
      · simp only [fourthOrderLaplacianStencil_apply, gridExtendZero_smul]; ring
      · simp only [secondOrderLaplacianStencil_apply, gridExtendZero_smul]; ring)

theorem fourthOrderLaplacianOp_def (D h : ℝ) (N : ℕ) (c : GridState N) :
    fourthOrderLaplacianOp D h N c = WithLp.toLp 2 fun p ↦
      if IsBoundaryIdx p then 0
      else if IsDeepInteriorIdx p then
        fourthOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1)
      else secondOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1) := by rfl

@[simp] theorem fourthOrderLaplacianOp_apply_ofLp (D h : ℝ) (N : ℕ) (c : GridState N)
    (p : GridIdx N) :
    (fourthOrderLaplacianOp D h N c).ofLp p =
      if IsBoundaryIdx p then 0
      else if IsDeepInteriorIdx p then
        fourthOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1)
      else secondOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1) := by rfl

/-- Evaluation of `fourthOrderLaplacianOp` at a deep interior node. -/
theorem fourthOrderLaplacianOp_of_isDeepInteriorIdx (D h : ℝ) {N : ℕ} (c : GridState N)
    {p : GridIdx N} (hp : IsDeepInteriorIdx p) :
    (fourthOrderLaplacianOp D h N c).ofLp p =
      fourthOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1) := by
  have hb := not_isBoundaryIdx_of_isDeepInteriorIdx hp
  rw [fourthOrderLaplacianOp_apply_ofLp, ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hb,
    ite_eq_left_iff.mpr fun h2 ↦ absurd hp h2]

/-- Evaluation of `fourthOrderLaplacianOp` at a near-boundary interior node. -/
theorem fourthOrderLaplacianOp_of_isNearBoundaryIdx (D h : ℝ) {N : ℕ} (c : GridState N)
    {p : GridIdx N} (hp : IsNearBoundaryIdx p) :
    (fourthOrderLaplacianOp D h N c).ofLp p =
      secondOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1) := by
  rw [isNearBoundaryIdx_iff] at hp
  rw [fourthOrderLaplacianOp_apply_ofLp, ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hp.1,
    ite_eq_right_iff.mpr fun h2 ↦ absurd h2 hp.2]

/-- Bounded linear fourth-order Laplacian operator on `GridState N` with identity Dirichlet
boundary rows (`c p` on `IsBoundaryIdx`). -/
noncomputable def dirichletFourthOrderLaplacianOp (D h : ℝ) (N : ℕ) :
    GridState N →L[ℝ] GridState N :=
  mkGridStateCLM
    (fun c p ↦ if IsBoundaryIdx p then c.ofLp p
      else if IsDeepInteriorIdx p then
        fourthOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1)
      else secondOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1))
    (fun c₁ c₂ p ↦ by
      split_ifs; · rfl
      · simp only [fourthOrderLaplacianStencil_apply, gridExtendZero_add]; ring
      · simp only [secondOrderLaplacianStencil_apply, gridExtendZero_add]; ring)
    (fun r c p ↦ by
      split_ifs; · rfl
      · simp only [fourthOrderLaplacianStencil_apply, gridExtendZero_smul]; ring
      · simp only [secondOrderLaplacianStencil_apply, gridExtendZero_smul]; ring)

theorem dirichletFourthOrderLaplacianOp_def (D h : ℝ) (N : ℕ) (c : GridState N) :
    dirichletFourthOrderLaplacianOp D h N c = WithLp.toLp 2 fun p ↦
      if IsBoundaryIdx p then c.ofLp p
      else if IsDeepInteriorIdx p then
        fourthOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1)
      else secondOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1) := by rfl

@[simp] theorem dirichletFourthOrderLaplacianOp_apply_ofLp (D h : ℝ) (N : ℕ) (c : GridState N)
    (p : GridIdx N) :
    (dirichletFourthOrderLaplacianOp D h N c).ofLp p =
      if IsBoundaryIdx p then c.ofLp p
      else if IsDeepInteriorIdx p then
        fourthOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1)
      else secondOrderLaplacianStencil D h (gridExtendZero c) (p.1.1, p.2.1) := by rfl

/-- Bounded linear fourth-order constant-velocity advection operator `D_h^{4th}` on
`GridState N`. -/
noncomputable def fourthOrderConstAdvectionOp (u h : ℝ) (N : ℕ) :
    GridState N →L[ℝ] GridState N :=
  mkGridStateCLM
    (fun c p ↦ if IsBoundaryIdx p then 0
      else fourthOrderAdvectionConstStencil u h (gridExtendZero c) (p.1.1, p.2.1))
    (fun c₁ c₂ p ↦ by
      split_ifs; · ring
      · simp only [fourthOrderAdvectionConstStencil_apply, gridExtendZero_add]; ring)
    (fun r c p ↦ by
      split_ifs; · ring
      · simp only [fourthOrderAdvectionConstStencil_apply, gridExtendZero_smul]; ring)

theorem fourthOrderConstAdvectionOp_def (u h : ℝ) (N : ℕ) (c : GridState N) :
    fourthOrderConstAdvectionOp u h N c = WithLp.toLp 2 fun p ↦
      if IsBoundaryIdx p then 0
      else fourthOrderAdvectionConstStencil u h (gridExtendZero c) (p.1.1, p.2.1) := by rfl

@[simp] theorem fourthOrderConstAdvectionOp_apply_ofLp (u h : ℝ) (N : ℕ) (c : GridState N)
    (p : GridIdx N) :
    (fourthOrderConstAdvectionOp u h N c).ofLp p =
      if IsBoundaryIdx p then 0
      else fourthOrderAdvectionConstStencil u h (gridExtendZero c) (p.1.1, p.2.1) := by rfl

private noncomputable def fourthOrderAdvectionForVel (h : ℝ) (N : ℕ) (u : GridVelocity N) :
    GridState N →L[ℝ] GridState N :=
  mkGridStateCLM
    (fun c p ↦ if IsBoundaryIdx p then 0
      else fourthOrderVarAdvectionStencil h
        (gridVelExtendZeroX u) (gridVelExtendZeroY u) (gridExtendZero c) (p.1.1, p.2.1))
    (fun c₁ c₂ p ↦ by
      split_ifs; · ring
      · simp only [fourthOrderVarAdvectionStencil_apply, gridExtendZero_add]; ring)
    (fun r c p ↦ by
      split_ifs; · ring
      · simp only [fourthOrderVarAdvectionStencil_apply, gridExtendZero_smul]; ring)

/-- Bounded bilinear fourth-order variable-coefficient advection operator
`u_h ↦ Q_h^{4th}(u_h)` on `GridState N`. -/
noncomputable def fourthOrderAdvectionOp (h : ℝ) (N : ℕ) :
    GridVelocity N →L[ℝ] (GridState N →L[ℝ] GridState N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fourthOrderAdvectionForVel h N
      map_add' := fun u₁ u₂ ↦ by
        ext c p
        change (fourthOrderAdvectionForVel h N (u₁ + u₂) c).ofLp p =
          (fourthOrderAdvectionForVel h N u₁ c).ofLp p +
            (fourthOrderAdvectionForVel h N u₂ c).ofLp p
        simp only [fourthOrderAdvectionForVel, mkGridStateCLM,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs; · ring
        · simp only [fourthOrderVarAdvectionStencil_apply, gridVelExtendZeroX_add,
            gridVelExtendZeroY_add]; ring
      map_smul' := fun r u ↦ by
        ext c p
        change (fourthOrderAdvectionForVel h N (r • u) c).ofLp p =
          r * (fourthOrderAdvectionForVel h N u c).ofLp p
        simp only [fourthOrderAdvectionForVel, mkGridStateCLM,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs; · ring
        · simp only [fourthOrderVarAdvectionStencil_apply, gridVelExtendZeroX_smul,
            gridVelExtendZeroY_smul]; ring }

theorem fourthOrderAdvectionOp_def (h : ℝ) (N : ℕ) (u : GridVelocity N) (c : GridState N) :
    fourthOrderAdvectionOp h N u c = WithLp.toLp 2 fun p ↦
      if IsBoundaryIdx p then 0
      else fourthOrderVarAdvectionStencil h
        (gridVelExtendZeroX u) (gridVelExtendZeroY u) (gridExtendZero c) (p.1.1, p.2.1) := by rfl

@[simp] theorem fourthOrderAdvectionOp_apply_ofLp (h : ℝ) (N : ℕ) (u : GridVelocity N)
    (c : GridState N) (p : GridIdx N) :
    ((fourthOrderAdvectionOp h N u) c).ofLp p =
      if IsBoundaryIdx p then 0
      else fourthOrderVarAdvectionStencil h
        (gridVelExtendZeroX u) (gridVelExtendZeroY u) (gridExtendZero c) (p.1.1, p.2.1) := by rfl

/-- Non-triviality of `fourthOrderAdvectionOp h N` for every mesh size `N ≥ 4` and `h ≠ 0`. -/
theorem fourthOrderAdvectionOp_ne_zero {h : ℝ} {N : ℕ} (hh : h ≠ 0) (hN : 4 ≤ N) :
    fourthOrderAdvectionOp h N ≠ 0 := by
  intro hzero
  let p₀ : GridIdx N := (⟨2, by omega⟩, ⟨2, by omega⟩)
  let p₁ : GridIdx N := (⟨3, by omega⟩, ⟨2, by omega⟩)
  let q₀ : GridIdx N := (⟨0, by omega⟩, ⟨2, by omega⟩)
  let q₁ : GridIdx N := (⟨1, by omega⟩, ⟨2, by omega⟩)
  let q₄ : GridIdx N := (⟨4, by omega⟩, ⟨2, by omega⟩)
  let u : GridVelocity N := WithLp.toLp 2 fun q ↦ if q = (p₁, 0) then 1 else 0
  let c : GridState N := WithLp.toLp 2 fun q ↦ if q = p₁ then 1 else 0
  have hnb : ¬ IsBoundaryIdx p₀ := by simp only [p₀, isBoundaryIdx_iff]; omega
  have heval : ((fourthOrderAdvectionOp h N u) c).ofLp p₀ = 0 := by rw [hzero]; rfl
  rw [fourthOrderAdvectionOp_apply_ofLp, ite_eq_right_iff.mpr fun hb ↦ absurd hb hnb] at heval
  change fourthOrderVarAdvectionStencil h
    (gridVelExtendZeroX u) (gridVelExtendZeroY u) (gridExtendZero c) (2, 2) = 0 at heval
  rw [fourthOrderVarAdvectionStencil_apply] at heval
  have hc3 : gridExtendZero c (2 + 1, 2) = 1 := by
    have hp : ((2 : ℤ) + 1, (2 : ℤ)) = ((p₁.1.1 : ℤ), (p₁.2.1 : ℤ)) := by simp [p₁]
    rw [hp, gridExtendZero_coe]; simp [c]
  have hu3 : gridVelExtendZeroX u (2 + 1, 2) = 1 := by
    have hp : ((2 : ℤ) + 1, (2 : ℤ)) = ((p₁.1.1 : ℤ), (p₁.2.1 : ℤ)) := by simp [p₁]
    rw [hp, gridVelExtendZeroX_coe]; simp [u]
  have hc0 : gridExtendZero c (2 - 2, 2) = 0 := by
    have hp : ((2 : ℤ) - 2, (2 : ℤ)) = ((q₀.1.1 : ℤ), (q₀.2.1 : ℤ)) := by simp [q₀]
    rw [hp, gridExtendZero_coe]; simp [c, q₀, p₁]
  have hc1 : gridExtendZero c (2 - 1, 2) = 0 := by
    have hp : ((2 : ℤ) - 1, (2 : ℤ)) = ((q₁.1.1 : ℤ), (q₁.2.1 : ℤ)) := by simp [q₁]
    rw [hp, gridExtendZero_coe]; simp [c, q₁, p₁]
  have hc4 : gridExtendZero c (2 + 2, 2) = 0 := by
    have hp : ((2 : ℤ) + 2, (2 : ℤ)) = ((q₄.1.1 : ℤ), (q₄.2.1 : ℤ)) := by simp [q₄]
    rw [hp, gridExtendZero_coe]; simp [c, q₄, p₁]
  have huy : ∀ k : ℤ, gridVelExtendZeroY u (2, k) = 0 := fun k ↦ by
    dsimp only [gridVelExtendZeroY]
    split_ifs with hk
    · simp [u]
    · rfl
  rw [hc0, hc1, hc3, hc4, hu3, huy (2 - 2), huy (2 - 1), huy (2 + 1), huy (2 + 2)] at heval
  have h8 : (8 : ℝ) / (12 * h) = 0 := by ring_nf at heval ⊢; exact heval
  exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hh) h8

end Papers.arxiv_2401_12226
