module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuta Tanabe, Kentaro Yaji, and Kuniharu Ushijima, "Adjoint lattice kinetic scheme for topology
optimization in fluid problems", arXiv:2411.03090 (v1), https://arxiv.org/abs/2411.03090.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_03090.LatticeBoltzmann

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# ALKS Adjoint Moments, Adjoint Equilibria, and Variational Pairing Identities

Formalizes the discrete macroscopic adjoint moments, distribution-induced macroscopic variations,
algebraic and spatial-derivative Adjoint Lattice Kinetic Scheme (ALKS) equilibrium distributions,
linearized LKS equilibrium variations, finite-sum variational pairings, and pointwise Euclidean
Fréchet integration-by-parts identities from Tanabe, Yaji, and Ushijima (`arXiv:2411.03090v1`,
§2.5 and Appendix A).

## Main declarations

* `Papers.arxiv_2411_03090.adjointDensity`, `Papers.arxiv_2411_03090.adjointVelocity`,
  `Papers.arxiv_2411_03090.adjointStress`, `Papers.arxiv_2411_03090.adjointTemp`,
  `Papers.arxiv_2411_03090.adjointHeatFlux`, `Papers.arxiv_2411_03090.adjointStress_symm`:
  discrete macroscopic adjoint moments and symmetry of the adjoint stress tensor `s̃_{αβ}`.
* `Papers.arxiv_2411_03090.deltaDensity`, `Papers.arxiv_2411_03090.deltaVelocity`,
  `Papers.arxiv_2411_03090.deltaTemp`: macroscopic variations induced by distribution variations
  `δf, δg : Fin Q → ℝ`.
* `Papers.arxiv_2411_03090.adjointHydroEqAlg`, `Papers.arxiv_2411_03090.adjointHydroEq`,
  `Papers.arxiv_2411_03090.adjointThermalEq`, `Papers.arxiv_2411_03090.lksHydroEqVariation`,
  `Papers.arxiv_2411_03090.lksThermalEqVariation`: algebraic and differential ALKS adjoint
  equilibrium distributions and linearized LKS equilibrium variations.
* `Papers.arxiv_2411_03090.sum_adjoint_mul_lksHydroEqVariation`,
  `Papers.arxiv_2411_03090.sum_adjoint_mul_lksThermalEqVariation`: exact finite-sum variational
  pairing identities for arbitrary (not necessarily isotropic) lattice stencils.
* `Papers.arxiv_2411_03090.sum_adjointStress_mul_coordPartial_eq`,
  `Papers.arxiv_2411_03090.interior_adjointStress_pairing_eq`,
  `Papers.arxiv_2411_03090.boundary_adjointStress_flux_pairing_eq`,
  `Papers.arxiv_2411_03090.thermalDiffusivity_adjointHeatFlux_product_rule`,
  `Papers.arxiv_2411_03090.thermal_adjoint_interior_pairing_eq`: pointwise Fréchet
  integration-by-parts identities and exact matching of interior ALKS derivative terms and boundary
  normal fluxes.

## Source correspondence

* `main.tex` (`arXiv:2411.03090v1`):
  * §2.5 (`\label{eq:afeq}`–`\label{eq:ageq}`): `adjointHydroEqAlg`, `adjointHydroEq`,
    `adjointThermalEq`, `adjointHydroEq_adjointMoments_eq_sub`,
    `thermal_adjoint_interior_pairing_eq`.
  * Appendix A (`\label{eq:afp}`–`\label{eq:agq}`): `adjointDensity`, `adjointVelocity`,
    `adjointStress`, `adjointTemp`, `adjointHeatFlux`.
  * Appendix A (`\label{eq:Lagrangian}`, lines 1005–1010): `deltaDensity`, `deltaVelocity`,
    `deltaTemp`, `lksHydroEqVariation`, `lksThermalEqVariation`,
    `sum_adjoint_mul_lksHydroEqVariation`, `sum_adjoint_mul_lksThermalEqVariation`,
    `sum_adjointStress_mul_coordPartial_eq`, `interior_adjointStress_pairing_eq`,
    `boundary_adjointStress_flux_pairing_eq`, `thermalDiffusivity_adjointHeatFlux_product_rule`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_03090

open NumericalAnalysis.LatticeBoltzmann
open scoped InnerProductSpace

/-! ### 1. Discrete Adjoint Macroscopic Moments and Variations -/

section AdjointMoments

variable {d Q : ℕ} (S : LatticeStencil d Q)

/-- Discrete adjoint fluid density `ρ̃(f̃) = ∑ i, w_i f̃_i` (Eq. `eq:afp`). -/
def adjointDensity (fTilde : Fin Q → ℝ) : ℝ := ∑ i : Fin Q, S.weight i * fTilde i

theorem adjointDensity_def (fTilde : Fin Q → ℝ) :
    adjointDensity S fTilde = ∑ i : Fin Q, S.weight i * fTilde i := rfl

@[simp]
theorem adjointDensity_zero : adjointDensity S (0 : Fin Q → ℝ) = 0 := by
  simp [adjointDensity]

theorem adjointDensity_add (f₁ f₂ : Fin Q → ℝ) :
    adjointDensity S (f₁ + f₂) = adjointDensity S f₁ + adjointDensity S f₂ := by
  simp [adjointDensity, mul_add, Finset.sum_add_distrib]

theorem adjointDensity_smul (c : ℝ) (fTilde : Fin Q → ℝ) :
    adjointDensity S (c • fTilde) = c * adjointDensity S fTilde := by
  simp [adjointDensity, mul_left_comm, ← Finset.mul_sum]

/-- Discrete adjoint velocity vector `ũ(f̃) = (∑ i, w_i c_{iα} f̃_i)_α` (Eq. `eq:afu`). -/
def adjointVelocity (fTilde : Fin Q → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun α ↦ ∑ i : Fin Q, S.weight i * S.vel i α * fTilde i)

theorem adjointVelocity_def (fTilde : Fin Q → ℝ) :
    adjointVelocity S fTilde =
      WithLp.toLp 2 (fun α ↦ ∑ i : Fin Q, S.weight i * S.vel i α * fTilde i) := rfl

@[simp, grind =]
theorem adjointVelocity_apply (fTilde : Fin Q → ℝ) (α : Fin d) :
    adjointVelocity S fTilde α = ∑ i : Fin Q, S.weight i * S.vel i α * fTilde i := rfl

@[simp]
theorem adjointVelocity_zero : adjointVelocity S (0 : Fin Q → ℝ) = 0 := by
  ext α
  simp

theorem adjointVelocity_add (f₁ f₂ : Fin Q → ℝ) :
    adjointVelocity S (f₁ + f₂) = adjointVelocity S f₁ + adjointVelocity S f₂ := by
  ext α
  simp [mul_add, Finset.sum_add_distrib]

theorem adjointVelocity_smul (c : ℝ) (fTilde : Fin Q → ℝ) :
    adjointVelocity S (c • fTilde) = c • adjointVelocity S fTilde := by
  ext α
  simp [mul_left_comm, ← Finset.mul_sum]

/-- Discrete adjoint stress tensor `s̃_{αβ}(f̃) = ∑ i, w_i c_{iα} c_{iβ} f̃_i` (Eq. `eq:afs`). -/
def adjointStress (fTilde : Fin Q → ℝ) (α β : Fin d) : ℝ :=
  ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * fTilde i

theorem adjointStress_def (fTilde : Fin Q → ℝ) (α β : Fin d) :
    adjointStress S fTilde α β =
      ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * fTilde i := rfl

/-- Symmetry `s̃_{αβ}(f̃) = s̃_{βα}(f̃)` of the discrete adjoint stress tensor. -/
theorem adjointStress_symm (fTilde : Fin Q → ℝ) (α β : Fin d) :
    adjointStress S fTilde α β = adjointStress S fTilde β α := by
  simp only [adjointStress_def]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem adjointStress_zero (α β : Fin d) : adjointStress S (0 : Fin Q → ℝ) α β = 0 := by
  simp [adjointStress]

theorem adjointStress_add (f₁ f₂ : Fin Q → ℝ) (α β : Fin d) :
    adjointStress S (f₁ + f₂) α β = adjointStress S f₁ α β + adjointStress S f₂ α β := by
  simp [adjointStress, mul_add, Finset.sum_add_distrib]

theorem adjointStress_smul (c : ℝ) (fTilde : Fin Q → ℝ) (α β : Fin d) :
    adjointStress S (c • fTilde) α β = c * adjointStress S fTilde α β := by
  simp [adjointStress, mul_left_comm, ← Finset.mul_sum]

/-- Discrete adjoint temperature `T̃(g̃) = ∑ i, w_i g̃_i` (Eq. `eq:agT`). -/
def adjointTemp (gTilde : Fin Q → ℝ) : ℝ := ∑ i : Fin Q, S.weight i * gTilde i

theorem adjointTemp_def (gTilde : Fin Q → ℝ) :
    adjointTemp S gTilde = ∑ i : Fin Q, S.weight i * gTilde i := rfl

@[simp]
theorem adjointTemp_zero : adjointTemp S (0 : Fin Q → ℝ) = 0 := by
  simp [adjointTemp]

theorem adjointTemp_add (g₁ g₂ : Fin Q → ℝ) :
    adjointTemp S (g₁ + g₂) = adjointTemp S g₁ + adjointTemp S g₂ := by
  simp [adjointTemp, mul_add, Finset.sum_add_distrib]

theorem adjointTemp_smul (c : ℝ) (gTilde : Fin Q → ℝ) :
    adjointTemp S (c • gTilde) = c * adjointTemp S gTilde := by
  simp [adjointTemp, mul_left_comm, ← Finset.mul_sum]

/-- Discrete adjoint heat-flux vector `q̃(g̃) = (∑ i, w_i c_{iα} g̃_i)_α` (Eq. `eq:agq`). -/
def adjointHeatFlux (gTilde : Fin Q → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun α ↦ ∑ i : Fin Q, S.weight i * S.vel i α * gTilde i)

theorem adjointHeatFlux_def (gTilde : Fin Q → ℝ) :
    adjointHeatFlux S gTilde =
      WithLp.toLp 2 (fun α ↦ ∑ i : Fin Q, S.weight i * S.vel i α * gTilde i) := rfl

@[simp, grind =]
theorem adjointHeatFlux_apply (gTilde : Fin Q → ℝ) (α : Fin d) :
    adjointHeatFlux S gTilde α = ∑ i : Fin Q, S.weight i * S.vel i α * gTilde i := rfl

@[simp]
theorem adjointHeatFlux_zero : adjointHeatFlux S (0 : Fin Q → ℝ) = 0 := by
  ext α
  simp

theorem adjointHeatFlux_add (g₁ g₂ : Fin Q → ℝ) :
    adjointHeatFlux S (g₁ + g₂) = adjointHeatFlux S g₁ + adjointHeatFlux S g₂ := by
  ext α
  simp [mul_add, Finset.sum_add_distrib]

theorem adjointHeatFlux_smul (c : ℝ) (gTilde : Fin Q → ℝ) :
    adjointHeatFlux S (c • gTilde) = c • adjointHeatFlux S gTilde := by
  ext α
  simp [mul_left_comm, ← Finset.mul_sum]

@[simp]
theorem adjointDensity_const [IsIsotropicStencil S] (c : ℝ) :
    adjointDensity S (fun _ ↦ c) = c := by
  simp [adjointDensity_def, ← Finset.sum_mul]

@[simp]
theorem adjointVelocity_const [IsIsotropicStencil S] (c : ℝ) :
    adjointVelocity S (fun _ ↦ c) = 0 := by
  ext α
  simp [← Finset.sum_mul]

@[simp]
theorem adjointStress_const [IsIsotropicStencil S] (c : ℝ) (α β : Fin d) :
    adjointStress S (fun _ ↦ c) α β = if α = β then c / 3 else 0 := by
  rw [adjointStress_def, ← Finset.sum_mul, sum_weight_mul_vel_mul_vel]
  by_cases h : α = β <;> simp [h]; ring

end AdjointMoments

section Variations

/-- Macroscopic density variation `δρ(δf) = ∑ j, δf_j` induced by `δf : Fin Q → ℝ`. -/
def deltaDensity {Q : ℕ} (δf : Fin Q → ℝ) : ℝ := ∑ j : Fin Q, δf j

theorem deltaDensity_def {Q : ℕ} (δf : Fin Q → ℝ) : deltaDensity δf = ∑ j : Fin Q, δf j := rfl

theorem deltaDensity_eq_macroDensity {Q : ℕ} (δf : Fin Q → ℝ) :
    deltaDensity δf = macroDensity δf := by
  rw [deltaDensity_def, macroDensity_def]

@[simp]
theorem deltaDensity_zero {Q : ℕ} : deltaDensity (0 : Fin Q → ℝ) = 0 := by
  simp [deltaDensity]

/-- Macroscopic velocity variation `δu(δf) = ∑ j, c_j δf_j ∈ EuclideanSpace ℝ (Fin d)` induced by
`δf : Fin Q → ℝ`. -/
def deltaVelocity {d Q : ℕ} (S : LatticeStencil d Q) (δf : Fin Q → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun α ↦ ∑ j : Fin Q, S.vel j α * δf j)

theorem deltaVelocity_def {d Q : ℕ} (S : LatticeStencil d Q) (δf : Fin Q → ℝ) :
    deltaVelocity S δf = WithLp.toLp 2 (fun α ↦ ∑ j : Fin Q, S.vel j α * δf j) := rfl

@[simp, grind =]
theorem deltaVelocity_apply {d Q : ℕ} (S : LatticeStencil d Q) (δf : Fin Q → ℝ) (α : Fin d) :
    deltaVelocity S δf α = ∑ j : Fin Q, S.vel j α * δf j := rfl

theorem deltaVelocity_eq_macroVelocity {d Q : ℕ} (S : LatticeStencil d Q) (δf : Fin Q → ℝ) :
    deltaVelocity S δf = macroVelocity S δf := by
  rw [deltaVelocity_def, macroVelocity_def]

@[simp]
theorem deltaVelocity_zero {d Q : ℕ} (S : LatticeStencil d Q) :
    deltaVelocity S (0 : Fin Q → ℝ) = 0 := by
  ext α
  simp

/-- Macroscopic temperature variation `δT(δg) = ∑ j, δg_j` induced by `δg : Fin Q → ℝ`. -/
def deltaTemp {Q : ℕ} (δg : Fin Q → ℝ) : ℝ := ∑ j : Fin Q, δg j

theorem deltaTemp_def {Q : ℕ} (δg : Fin Q → ℝ) : deltaTemp δg = ∑ j : Fin Q, δg j := rfl

theorem deltaTemp_eq_macroTemp {Q : ℕ} (δg : Fin Q → ℝ) :
    deltaTemp δg = macroTemp δg := by
  rw [deltaTemp_def, macroTemp_def]

@[simp]
theorem deltaTemp_zero {Q : ℕ} : deltaTemp (0 : Fin Q → ℝ) = 0 := by
  simp [deltaTemp]

end Variations

/-! ### 2. Adjoint Equilibrium Distributions and Linearized LKS Variations -/

section AdjointEquilibria

/-- Algebraic part of the ALKS hydrodynamic adjoint local equilibrium distribution
`f̃_j^{eq,alg} = ρ̃(f̃) + 3 ∑_α c_{jα} (ũ_α(f̃) + 3 ∑_β s̃_{αβ}(f̃) u_β - ρ̃(f̃) u_α)`. -/
def adjointHydroEqAlg {d Q : ℕ} (S : LatticeStencil d Q) (fTilde : Fin Q → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (j : Fin Q) : ℝ :=
  adjointDensity S fTilde +
    3 * ∑ α : Fin d, S.vel j α *
      (adjointVelocity S fTilde α +
        3 * ∑ β : Fin d, adjointStress S fTilde α β * u β -
        adjointDensity S fTilde * u α)

theorem adjointHydroEqAlg_def {d Q : ℕ} (S : LatticeStencil d Q) (fTilde : Fin Q → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (j : Fin Q) :
    adjointHydroEqAlg S fTilde u j =
      adjointDensity S fTilde +
        3 * ∑ α : Fin d, S.vel j α *
          (adjointVelocity S fTilde α +
            3 * ∑ β : Fin d, adjointStress S fTilde α β * u β -
            adjointDensity S fTilde * u α) := rfl

@[simp]
theorem adjointHydroEqAlg_zero_adjoint {d Q : ℕ} (S : LatticeStencil d Q)
    (u : EuclideanSpace ℝ (Fin d)) (j : Fin Q) :
    adjointHydroEqAlg S (0 : Fin Q → ℝ) u j = 0 := by
  simp [adjointHydroEqAlg]

@[simp]
theorem adjointHydroEqAlg_zero_vel {d Q : ℕ} (S : LatticeStencil d Q)
    (fTilde : Fin Q → ℝ) (j : Fin Q) :
    adjointHydroEqAlg S fTilde 0 j =
      adjointDensity S fTilde + 3 * ⟪S.vel j, adjointVelocity S fTilde⟫_ℝ := by
  rw [adjointHydroEqAlg_def, PiLp.inner_apply]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, sub_zero,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Full ALKS hydrodynamic adjoint equilibrium distribution (Eq. `eq:afeq`):
`f̃_j^{eq} = ρ̃ + 3 ∑_α c_{jα} (ũ_α + 3 ∑_β s̃_{αβ}(x) u_β - ρ̃ u_α)
  - Δx A ∑_{α,β} ∂_β(s̃_{αβ} + s̃_{βα}) c_{jα}`. -/
noncomputable def adjointHydroEq {d Q : ℕ} (S : LatticeStencil d Q) (ρTilde : ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin Q) : ℝ :=
  ρTilde +
    3 * ∑ α : Fin d, S.vel j α *
      (uTilde α + 3 * ∑ β : Fin d, sTilde x α β * u β - ρTilde * u α) -
    dx * A * ∑ α : Fin d, ∑ β : Fin d,
      coordPartial (fun y ↦ sTilde y α β + sTilde y β α) β x * S.vel j α

theorem adjointHydroEq_def {d Q : ℕ} (S : LatticeStencil d Q) (ρTilde : ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin Q) :
    adjointHydroEq S ρTilde uTilde u sTilde dx A x j =
      ρTilde +
        3 * ∑ α : Fin d, S.vel j α *
          (uTilde α + 3 * ∑ β : Fin d, sTilde x α β * u β - ρTilde * u α) -
        dx * A * ∑ α : Fin d, ∑ β : Fin d,
          coordPartial (fun y ↦ sTilde y α β + sTilde y β α) β x * S.vel j α := rfl

@[simp]
theorem adjointHydroEq_zero_dx {d Q : ℕ} (S : LatticeStencil d Q) (ρTilde : ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin Q) :
    adjointHydroEq S ρTilde uTilde u sTilde 0 A x j =
      ρTilde +
        3 * ∑ α : Fin d, S.vel j α *
          (uTilde α + 3 * ∑ β : Fin d, sTilde x α β * u β - ρTilde * u α) := by
  simp [adjointHydroEq]

@[simp]
theorem adjointHydroEq_zero_param {d Q : ℕ} (S : LatticeStencil d Q) (ρTilde : ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin Q) :
    adjointHydroEq S ρTilde uTilde u sTilde dx 0 x j =
      ρTilde +
        3 * ∑ α : Fin d, S.vel j α *
          (uTilde α + 3 * ∑ β : Fin d, sTilde x α β * u β - ρTilde * u α) := by
  simp [adjointHydroEq]

/-- Expresses `adjointHydroEq` evaluated at discrete adjoint moments of `fTilde` as
`adjointHydroEqAlg` minus the spatial divergence of `s̃_{αβ} + s̃_{βα}`. -/
theorem adjointHydroEq_adjointMoments_eq_sub {d Q : ℕ} (S : LatticeStencil d Q)
    (fTilde : EuclideanSpace ℝ (Fin d) → Fin Q → ℝ) (u : EuclideanSpace ℝ (Fin d))
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin Q) :
    adjointHydroEq S (adjointDensity S (fTilde x)) (adjointVelocity S (fTilde x)) u
        (fun y ↦ adjointStress S (fTilde y)) dx A x j =
      adjointHydroEqAlg S (fTilde x) u j -
        dx * A * ∑ α : Fin d, ∑ β : Fin d,
          coordPartial (fun y ↦ adjointStress S (fTilde y) α β +
            adjointStress S (fTilde y) β α) β x * S.vel j α := by
  rw [adjointHydroEq_def, adjointHydroEqAlg_def]

/-- Full ALKS thermal adjoint equilibrium distribution (Eq. `eq:ageq`):
`g̃^{eq} = T̃ + 3 ⟨q̃(x), u⟩ - Δx B(x) (∇ · q̃)(x) - Δx ⟨∇B(x), q̃(x)⟩`. -/
noncomputable def adjointThermalEq {d : ℕ} (TTilde : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (qTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ) (dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TTilde + 3 * ⟪qTilde x, u⟫_ℝ - dx * B x * spatialDiv qTilde x -
    dx * ⟪spatialGrad B x, qTilde x⟫_ℝ

theorem adjointThermalEq_def {d : ℕ} (TTilde : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (qTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ) (dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    adjointThermalEq TTilde u qTilde B dx x =
      TTilde + 3 * ⟪qTilde x, u⟫_ℝ - dx * B x * spatialDiv qTilde x -
        dx * ⟪spatialGrad B x, qTilde x⟫_ℝ := rfl

@[simp]
theorem adjointThermalEq_zero_dx {d : ℕ} (TTilde : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (qTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    adjointThermalEq TTilde u qTilde B 0 x = TTilde + 3 * ⟪qTilde x, u⟫_ℝ := by
  simp [adjointThermalEq]

/-- First-order variation `δf_i^{eq,LKS}` of the LKS hydrodynamic equilibrium induced by
distribution variation `δf` and velocity-gradient variation `Dδu_{αβ} = ∂_β(δu_α)`. -/
noncomputable def lksHydroEqVariation {d Q : ℕ} (S : LatticeStencil d Q)
    (u : EuclideanSpace ℝ (Fin d)) (δf : Fin Q → ℝ) (Dδu : Fin d → Fin d → ℝ)
    (dx A : ℝ) (i : Fin Q) : ℝ :=
  S.weight i *
    (deltaDensity δf + 3 * ⟪S.vel i, deltaVelocity S δf⟫_ℝ +
      9 * ∑ α : Fin d, ∑ β : Fin d,
        S.vel i α * S.vel i β * u β * deltaVelocity S δf α -
      3 * ⟪u, deltaVelocity S δf⟫_ℝ +
      dx * A * ∑ α : Fin d, ∑ β : Fin d,
        (Dδu α β + Dδu β α) * S.vel i α * S.vel i β)

theorem lksHydroEqVariation_def {d Q : ℕ} (S : LatticeStencil d Q)
    (u : EuclideanSpace ℝ (Fin d)) (δf : Fin Q → ℝ) (Dδu : Fin d → Fin d → ℝ)
    (dx A : ℝ) (i : Fin Q) :
    lksHydroEqVariation S u δf Dδu dx A i =
      S.weight i *
        (deltaDensity δf + 3 * ⟪S.vel i, deltaVelocity S δf⟫_ℝ +
          9 * ∑ α : Fin d, ∑ β : Fin d,
            S.vel i α * S.vel i β * u β * deltaVelocity S δf α -
          3 * ⟪u, deltaVelocity S δf⟫_ℝ +
          dx * A * ∑ α : Fin d, ∑ β : Fin d,
            (Dδu α β + Dδu β α) * S.vel i α * S.vel i β) := rfl

@[simp]
theorem lksHydroEqVariation_zero_var {d Q : ℕ} (S : LatticeStencil d Q)
    (u : EuclideanSpace ℝ (Fin d)) (dx A : ℝ) (i : Fin Q) :
    lksHydroEqVariation S u 0 0 dx A i = 0 := by
  simp [lksHydroEqVariation]

/-- First-order variation `δg_i^{eq,LKS}` of the LKS thermal equilibrium induced by `δT`,
`δu = deltaVelocity S δf`, `gradδT = ∇(δT)`, and `δB`. -/
noncomputable def lksThermalEqVariation {d Q : ℕ} (S : LatticeStencil d Q)
    (T δT : ℝ) (u gradT gradδT : EuclideanSpace ℝ (Fin d))
    (δf : Fin Q → ℝ) (dx B δB : ℝ) (i : Fin Q) : ℝ :=
  S.weight i *
    (δT * (1 + 3 * ⟪S.vel i, u⟫_ℝ) +
      3 * T * ⟪S.vel i, deltaVelocity S δf⟫_ℝ +
      dx * B * ⟪S.vel i, gradδT⟫_ℝ +
      dx * δB * ⟪S.vel i, gradT⟫_ℝ)

theorem lksThermalEqVariation_def {d Q : ℕ} (S : LatticeStencil d Q)
    (T δT : ℝ) (u gradT gradδT : EuclideanSpace ℝ (Fin d))
    (δf : Fin Q → ℝ) (dx B δB : ℝ) (i : Fin Q) :
    lksThermalEqVariation S T δT u gradT gradδT δf dx B δB i =
      S.weight i *
        (δT * (1 + 3 * ⟪S.vel i, u⟫_ℝ) +
          3 * T * ⟪S.vel i, deltaVelocity S δf⟫_ℝ +
          dx * B * ⟪S.vel i, gradδT⟫_ℝ +
          dx * δB * ⟪S.vel i, gradT⟫_ℝ) := rfl

@[simp]
theorem lksThermalEqVariation_zero_var {d Q : ℕ} (S : LatticeStencil d Q)
    (T : ℝ) (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) (i : Fin Q) :
    lksThermalEqVariation S T 0 u gradT 0 0 dx B 0 i = 0 := by
  simp [lksThermalEqVariation]

end AdjointEquilibria

/-! ### 3. Variational Pairing and Spatial Integration-by-Parts Identities -/

section PairingAndDifferentialIdentities

private lemma inner_eq_coord_sum {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    ⟪a, b⟫_ℝ = ∑ α : Fin d, a α * b α := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- **Pointwise hydrodynamic adjoint variational pairing** for any lattice stencil `(c, w)`
(with weights arbitrary): pairing `f̃_i` against `lksHydroEqVariation` separates cleanly into the
`δf_j` pairing against `adjointHydroEqAlg` and the velocity-gradient variation pairing against
`s̃_{αβ}(f̃) + s̃_{βα}(f̃)`. -/
theorem sum_adjoint_mul_lksHydroEqVariation {d Q : ℕ} (S : LatticeStencil d Q)
    (u : EuclideanSpace ℝ (Fin d)) (fTilde δf : Fin Q → ℝ)
    (Dδu : Fin d → Fin d → ℝ) (dx A : ℝ) :
    ∑ i : Fin Q, fTilde i * lksHydroEqVariation S u δf Dδu dx A i =
      ∑ j : Fin Q, adjointHydroEqAlg S fTilde u j * δf j +
        dx * A * ∑ α : Fin d, ∑ β : Fin d,
          (adjointStress S fTilde α β + adjointStress S fTilde β α) * Dδu α β := by
  have hsplit : ∀ i : Fin Q, fTilde i * lksHydroEqVariation S u δf Dδu dx A i =
      (S.weight i * fTilde i) * deltaDensity δf +
      3 * (S.weight i * fTilde i * ⟪S.vel i, deltaVelocity S δf⟫_ℝ) +
      9 * ∑ α : Fin d, ∑ β : Fin d,
        (S.weight i * S.vel i α * S.vel i β * fTilde i) * u β * deltaVelocity S δf α -
      3 * (S.weight i * fTilde i * ⟪u, deltaVelocity S δf⟫_ℝ) +
      dx * A * ∑ α : Fin d, ∑ β : Fin d,
        (S.weight i * S.vel i α * S.vel i β * fTilde i) * (Dδu α β + Dδu β α) := by
    intro i
    rw [lksHydroEqVariation_def]
    have h9 : fTilde i * (S.weight i * (9 * ∑ α : Fin d, ∑ β : Fin d,
          S.vel i α * S.vel i β * u β * deltaVelocity S δf α)) =
        9 * ∑ α : Fin d, ∑ β : Fin d,
          (S.weight i * S.vel i α * S.vel i β * fTilde i) * u β * deltaVelocity S δf α := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    have hdx : fTilde i * (S.weight i * (dx * A * ∑ α : Fin d, ∑ β : Fin d,
          (Dδu α β + Dδu β α) * S.vel i α * S.vel i β)) =
        dx * A * ∑ α : Fin d, ∑ β : Fin d,
          (S.weight i * S.vel i α * S.vel i β * fTilde i) * (Dδu α β + Dδu β α) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    linarith
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have t1 : (∑ i : Fin Q, (S.weight i * fTilde i) * deltaDensity δf) =
      ∑ j : Fin Q, adjointDensity S fTilde * δf j := by
    rw [← Finset.sum_mul, adjointDensity_def, deltaDensity_def, Finset.mul_sum]
  have t2 : (∑ i : Fin Q, 3 * (S.weight i * fTilde i * ⟪S.vel i, deltaVelocity S δf⟫_ℝ)) =
      ∑ j : Fin Q, (3 * ∑ α : Fin d, S.vel j α * adjointVelocity S fTilde α) * δf j := by
    have hinner : (∑ i : Fin Q, S.weight i * fTilde i * ⟪S.vel i, deltaVelocity S δf⟫_ℝ) =
        ∑ j : Fin Q, (∑ α : Fin d, S.vel j α * adjointVelocity S fTilde α) * δf j := by
      simp_rw [inner_eq_coord_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hα : ∀ α : Fin d, (∑ i : Fin Q, S.weight i * fTilde i *
          (S.vel i α * deltaVelocity S δf α)) =
          ∑ j : Fin Q, S.vel j α * adjointVelocity S fTilde α * δf j := fun α ↦ by
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        have hadj : (∑ i : Fin Q, S.weight i * fTilde i * S.vel i α) =
            adjointVelocity S fTilde α := by
          rw [adjointVelocity_apply]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hadj, deltaVelocity_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hα]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
    rw [← Finset.mul_sum, hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have t3 : (∑ i : Fin Q, 9 * ∑ α : Fin d, ∑ β : Fin d,
        (S.weight i * S.vel i α * S.vel i β * fTilde i) * u β * deltaVelocity S δf α) =
      ∑ j : Fin Q,
        (3 * ∑ α : Fin d, S.vel j α * (3 * ∑ β : Fin d, adjointStress S fTilde α β * u β)) *
          δf j := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hα : ∀ α : Fin d, (∑ i : Fin Q, ∑ β : Fin d,
        (S.weight i * S.vel i α * S.vel i β * fTilde i) * u β * deltaVelocity S δf α) =
        ∑ j : Fin Q,
          (S.vel j α * ∑ β : Fin d, adjointStress S fTilde α β * u β) * δf j := fun α ↦ by
      rw [Finset.sum_comm]
      have hβ : ∀ β : Fin d, (∑ i : Fin Q,
          (S.weight i * S.vel i α * S.vel i β * fTilde i) * u β * deltaVelocity S δf α) =
          (adjointStress S fTilde α β * u β) * deltaVelocity S δf α := fun β ↦ by
        rw [adjointStress_def, Finset.sum_mul, Finset.sum_mul]
      simp_rw [hβ, ← Finset.sum_mul]
      rw [deltaVelocity_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hα]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ by ring
  have t4 : (∑ i : Fin Q, 3 * (S.weight i * fTilde i * ⟪u, deltaVelocity S δf⟫_ℝ)) =
      ∑ j : Fin Q, (3 * ∑ α : Fin d, S.vel j α * (adjointDensity S fTilde * u α)) * δf j := by
    rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul, ← adjointDensity_def, inner_eq_coord_sum, deltaVelocity_apply]
    have hα : (∑ α : Fin d, u α * ∑ j : Fin Q, S.vel j α * δf j) =
        ∑ j : Fin Q, (∑ α : Fin d, S.vel j α * u α) * δf j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hα, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ by ring
  have t5 : (∑ i : Fin Q, dx * A * ∑ α : Fin d, ∑ β : Fin d,
        (S.weight i * S.vel i α * S.vel i β * fTilde i) * (Dδu α β + Dδu β α)) =
      dx * A * ∑ α : Fin d, ∑ β : Fin d,
        (adjointStress S fTilde α β + adjointStress S fTilde β α) * Dδu α β := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have hα : ∀ α : Fin d, (∑ i : Fin Q, ∑ β : Fin d,
        (S.weight i * S.vel i α * S.vel i β * fTilde i) * (Dδu α β + Dδu β α)) =
        ∑ β : Fin d, adjointStress S fTilde α β * Dδu α β +
          ∑ β : Fin d, adjointStress S fTilde α β * Dδu β α := fun α ↦ by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← adjointStress_def, mul_add, Finset.sum_add_distrib]
    simp_rw [hα, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun α β ↦ adjointStress S fTilde α β * Dδu β α)]
    simp_rw [← Finset.sum_add_distrib, ← add_mul]
  rw [t1, t2, t3, t4, t5]
  have hRHS : (∑ j : Fin Q, adjointHydroEqAlg S fTilde u j * δf j) =
      (∑ j : Fin Q, adjointDensity S fTilde * δf j) +
      (∑ j : Fin Q, (3 * ∑ α : Fin d, S.vel j α * adjointVelocity S fTilde α) * δf j) +
      (∑ j : Fin Q,
        (3 * ∑ α : Fin d, S.vel j α * (3 * ∑ β : Fin d, adjointStress S fTilde α β * u β)) *
          δf j) -
      (∑ j : Fin Q, (3 * ∑ α : Fin d, S.vel j α * (adjointDensity S fTilde * u α)) * δf j) := by
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [adjointHydroEqAlg_def]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hRHS]

/-- **Spatial integration-by-parts differential identity** for the adjoint stress divergence:
for pointwise differentiable fields `s̃_{αβ}` and `δu` at `x`,
`∑_{α,β} (s̃_{αβ} + s̃_{βα}) ∂_β(δu_α)` decomposes as a total spatial divergence minus the
interior pairing `∑_α (∑_β ∂_β(s̃_{αβ} + s̃_{βα})) δu_α`. -/
theorem sum_adjointStress_mul_coordPartial_eq {d : ℕ}
    {sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ}
    {δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hs : ∀ α β : Fin d, DifferentiableAt ℝ (fun y ↦ sTilde y α β) x)
    (hδu : HasCoordPartialsAt δu x) :
    ∑ α : Fin d, ∑ β : Fin d,
        (sTilde x α β + sTilde x β α) * coordPartial (fun y ↦ δu y α) β x =
      ∑ β : Fin d, coordPartial
        (fun y ↦ ∑ α : Fin d, (sTilde y α β + sTilde y β α) * δu y α) β x -
      ∑ α : Fin d,
        (∑ β : Fin d, coordPartial (fun y ↦ sTilde y α β + sTilde y β α) β x) * δu x α := by
  have hdiv : (∑ β : Fin d, coordPartial
      (fun y ↦ ∑ α : Fin d, (sTilde y α β + sTilde y β α) * δu y α) β x) =
      ∑ β : Fin d, ∑ α : Fin d,
        (coordPartial (fun y ↦ sTilde y α β + sTilde y β α) β x * δu x α +
          (sTilde x α β + sTilde x β α) * coordPartial (fun y ↦ δu y α) β x) := by
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [coordPartial_finset_sum Finset.univ
      (fun α y ↦ (sTilde y α β + sTilde y β α) * δu y α) β fun α _ ↦
        ((hs α β).add (hs β α)).mul (hδu α)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    exact coordPartial_mul (φ := fun y ↦ sTilde y α β + sTilde y β α)
      (ψ := fun y ↦ δu y α) β ((hs α β).add (hs β α)) (hδu α)
  rw [hdiv]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun β α ↦
      coordPartial (fun y ↦ sTilde y α β + sTilde y β α) β x * δu x α),
    Finset.sum_comm (f := fun β α ↦
      (sTilde x α β + sTilde x β α) * coordPartial (fun y ↦ δu y α) β x)]
  simp_rw [← Finset.sum_mul]
  ring

/-- **Interior ALKS adjoint stress derivative matching**: integrating the `-ε_f⁻¹ Δx A` stress
divergence pairing by parts matches the `-ε_f⁻¹` coefficient of
`-Δx A ∑_{α,β} ∂_β(s̃_{αβ} + s̃_{βα}) c_{jα}` in `adjointHydroEq` paired against `δf_j`. -/
theorem interior_adjointStress_pairing_eq {d Q : ℕ} (S : LatticeStencil d Q)
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (δf : Fin Q → ℝ) (dx A εf : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    -εf⁻¹ * (dx * A * (-∑ α : Fin d,
        (∑ β : Fin d, coordPartial (fun y ↦ sTilde y α β + sTilde y β α) β x) *
          deltaVelocity S δf α)) =
      -εf⁻¹ * ∑ j : Fin Q,
        (-dx * A * ∑ α : Fin d, ∑ β : Fin d,
          coordPartial (fun y ↦ sTilde y α β + sTilde y β α) β x * S.vel j α) * δf j := by
  congr 1
  have h1 : (∑ α : Fin d,
        (∑ β : Fin d, coordPartial (fun y ↦ sTilde y α β + sTilde y β α) β x) *
          deltaVelocity S δf α) =
      ∑ j : Fin Q, (∑ α : Fin d, ∑ β : Fin d,
        coordPartial (fun y ↦ sTilde y α β + sTilde y β α) β x * S.vel j α) * δf j := by
    have hα : ∀ α : Fin d,
        (∑ β : Fin d, coordPartial (fun y ↦ sTilde y α β + sTilde y β α) β x) *
          deltaVelocity S δf α =
        ∑ j : Fin Q, (∑ β : Fin d,
          coordPartial (fun y ↦ sTilde y α β + sTilde y β α) β x * S.vel j α) * δf j := by
      intro α
      rw [deltaVelocity_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ ↦ by ring
    simp_rw [hα]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
  rw [h1, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Boundary ALKS adjoint divergence flux contraction**: contracting the divergence boundary
flux against outward normal `n` yields the coefficient
`-ε_f⁻¹ Δx A ∑_{α,β} n_β (s̃_{αβ} + s̃_{βα}) c_{jα}` of `δf_j`. -/
theorem boundary_adjointStress_flux_pairing_eq {d Q : ℕ} (S : LatticeStencil d Q)
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (δf : Fin Q → ℝ)
    (dx A εf : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    -εf⁻¹ * (dx * A * ∑ β : Fin d, n β * ∑ α : Fin d,
        (sTilde x α β + sTilde x β α) * deltaVelocity S δf α) =
      ∑ j : Fin Q,
        (-εf⁻¹ * dx * A * ∑ α : Fin d, ∑ β : Fin d,
          n β * (sTilde x α β + sTilde x β α) * S.vel j α) * δf j := by
  have h1 : (∑ β : Fin d, n β * ∑ α : Fin d,
        (sTilde x α β + sTilde x β α) * deltaVelocity S δf α) =
      ∑ j : Fin Q, (∑ α : Fin d, ∑ β : Fin d,
        n β * (sTilde x α β + sTilde x β α) * S.vel j α) * δf j := by
    have hβ : ∀ β : Fin d, (n β * ∑ α : Fin d,
        (sTilde x α β + sTilde x β α) * deltaVelocity S δf α) =
        ∑ α : Fin d, ∑ j : Fin Q,
          (n β * (sTilde x α β + sTilde x β α) * S.vel j α) * δf j := fun β ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [deltaVelocity_apply, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hβ]
    rw [Finset.sum_comm]
    have hα : ∀ α : Fin d, (∑ β : Fin d, ∑ j : Fin Q,
        (n β * (sTilde x α β + sTilde x β α) * S.vel j α) * δf j) =
        ∑ j : Fin Q, (∑ β : Fin d,
          n β * (sTilde x α β + sTilde x β α) * S.vel j α) * δf j := fun α ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
    simp_rw [hα]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
  rw [h1, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Pointwise thermal adjoint variational pairing** for any lattice stencil `(c, w)`. -/
theorem sum_adjoint_mul_lksThermalEqVariation {d Q : ℕ} (S : LatticeStencil d Q)
    (T δT : ℝ) (u gradT gradδT : EuclideanSpace ℝ (Fin d))
    (gTilde δf : Fin Q → ℝ) (dx B δB : ℝ) :
    ∑ i : Fin Q, gTilde i * lksThermalEqVariation S T δT u gradT gradδT δf dx B δB i =
      (adjointTemp S gTilde + 3 * ⟪adjointHeatFlux S gTilde, u⟫_ℝ) * δT +
        3 * T * ∑ j : Fin Q, ⟪adjointHeatFlux S gTilde, S.vel j⟫_ℝ * δf j +
        dx * B * ⟪adjointHeatFlux S gTilde, gradδT⟫_ℝ +
        dx * δB * ⟪adjointHeatFlux S gTilde, gradT⟫_ℝ := by
  have hsplit : ∀ i : Fin Q,
      gTilde i * lksThermalEqVariation S T δT u gradT gradδT δf dx B δB i =
        (S.weight i * gTilde i) * δT +
        3 * δT * (S.weight i * gTilde i * ⟪S.vel i, u⟫_ℝ) +
        3 * T * (S.weight i * gTilde i * ⟪S.vel i, deltaVelocity S δf⟫_ℝ) +
        dx * B * (S.weight i * gTilde i * ⟪S.vel i, gradδT⟫_ℝ) +
        dx * δB * (S.weight i * gTilde i * ⟪S.vel i, gradT⟫_ℝ) := fun i ↦ by
    rw [lksThermalEqVariation_def]
    ring
  have hvec : ∀ v : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin Q, S.weight i * gTilde i * ⟪S.vel i, v⟫_ℝ) =
        ⟪adjointHeatFlux S gTilde, v⟫_ℝ := fun v ↦ by
    simp_rw [inner_eq_coord_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [adjointHeatFlux_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hδu : ⟪adjointHeatFlux S gTilde, deltaVelocity S δf⟫_ℝ =
      ∑ j : Fin Q, ⟪adjointHeatFlux S gTilde, S.vel j⟫_ℝ * δf j := by
    simp_rw [inner_eq_coord_sum, deltaVelocity_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← adjointTemp_def, hvec, hδu]
  ring

/-- **Thermal diffusivity–heat-flux product rule** at every pointwise differentiable point `x`:
`B(x) ⟨q̃(x), ∇(δT)(x)⟩ = ∇ · (B δT q̃)(x) - (B(x) (∇ · q̃)(x) + ⟨∇B(x), q̃(x)⟩) δT(x)`. -/
theorem thermalDiffusivity_adjointHeatFlux_product_rule {d : ℕ}
    {B δT : EuclideanSpace ℝ (Fin d) → ℝ}
    {qTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hB : DifferentiableAt ℝ B x) (hδT : DifferentiableAt ℝ δT x)
    (hq : HasCoordPartialsAt qTilde x) :
    B x * ⟪qTilde x, spatialGrad δT x⟫_ℝ =
      spatialDiv (fun y ↦ (B y * δT y) • qTilde y) x -
        (B x * spatialDiv qTilde x + ⟪spatialGrad B x, qTilde x⟫_ℝ) * δT x := by
  have hdiv : spatialDiv (fun y ↦ (B y * δT y) • qTilde y) x =
      ∑ α : Fin d,
        ((coordPartial B α x * δT x + B x * coordPartial δT α x) * qTilde x α +
          (B x * δT x) * coordPartial (fun y ↦ qTilde y α) α x) := by
    rw [spatialDiv_def]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hmul : (fun y : EuclideanSpace ℝ (Fin d) ↦ ((B y * δT y) • qTilde y) α) =
        fun y ↦ (B y * δT y) * qTilde y α := rfl
    rw [hmul, coordPartial_mul (φ := fun y ↦ B y * δT y) (ψ := fun y ↦ qTilde y α) α
      (hB.mul hδT) (hq α), coordPartial_mul (φ := B) (ψ := δT) α hB hδT]
  rw [hdiv]
  simp_rw [Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib, inner_eq_coord_sum,
    spatialGrad_apply, spatialDiv_def, Finset.mul_sum]
  have h1 : (∑ α : Fin d, coordPartial B α x * δT x * qTilde x α) =
      (∑ α : Fin d, coordPartial B α x * qTilde x α) * δT x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ by ring
  have h2 : (∑ α : Fin d, B x * coordPartial δT α x * qTilde x α) =
      ∑ α : Fin d, B x * (qTilde x α * coordPartial δT α x) :=
    Finset.sum_congr rfl fun α _ ↦ by ring
  have h3 : (∑ α : Fin d, B x * δT x * coordPartial (fun y ↦ qTilde y α) α x) =
      (∑ α : Fin d, B x * coordPartial (fun y ↦ qTilde y α) α x) * δT x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ by ring
  rw [h1, h2, h3]
  ring

/-- **Thermal interior adjoint equilibrium matching**: combining the algebraic thermal pairing
with the integrated interior product-rule coefficient yields `adjointThermalEq` (Eq. `eq:ageq`). -/
theorem thermal_adjoint_interior_pairing_eq {d : ℕ} (TTilde : ℝ)
    (u : EuclideanSpace ℝ (Fin d))
    (qTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ) (dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    TTilde + 3 * ⟪qTilde x, u⟫_ℝ -
        dx * (B x * spatialDiv qTilde x + ⟪spatialGrad B x, qTilde x⟫_ℝ) =
      adjointThermalEq TTilde u qTilde B dx x := by
  rw [adjointThermalEq_def]
  ring

end PairingAndDifferentialIdentities

end Papers.arxiv_2411_03090

end
