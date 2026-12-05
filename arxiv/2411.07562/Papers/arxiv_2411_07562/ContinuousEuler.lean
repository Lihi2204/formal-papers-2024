module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Ricardo, David Lee, Kenneth Duru,
   "Thermodynamic consistency and structure-preservation in summation by parts methods for the
   moist compressible Euler equations", arXiv:2411.07562 (v1), https://arxiv.org/abs/2411.07562v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Continuous Moist Compressible Euler Equations

This module formalizes the continuous two-dimensional moist compressible Euler equations in
thermodynamic equilibrium on a rectangular spatial domain `[xL, xR] × [zB, zT]` with horizontal
periodicity and vertical no-flux wall boundary conditions, under standard Lean axioms.

## Main declarations

- `partialX`, `partialZ`, `partialT`, `partialTVec`, `grad2D`, `div2D`, `absVorticity2D`,
  `rotationalTerm2D`: 2D vector-invariant differential operators on `Fin 2 → ℝ`.
- `dotProduct_rotationalTerm2D_self`, `div2D_smul_eq`, `smul_grad2D_eq`: orthogonality of the
  mass flux to the rotational term and the spatial product-rule identities.
- `MoistEulerState`, `IsThermodynamicallyConsistent`, `IsPressureGradEulerSolution`,
  `IsSkewSymmetricEulerSolution`, `IsSplitSkewEulerSolution`,
  `IsPeriodicHorizontalNoFluxVertical`: state representation, thermodynamic closure, boundary
  conditions, and the three continuous PDE formulations.
- `isSkewSymmetricEulerSolution_iff_isSplitSkewEulerSolution`,
  `isPressureGradEulerSolution_iff_isSkewSymmetricEulerSolution`: equivalence of the pressure-
  gradient, skew-symmetric, and skew-symmetric split-form systems for smooth positive-density
  thermodynamically consistent fields.
- `hasDerivAt_energyDensity`, `partialT_energyDensity_eq_neg_div2D`,
  `hasDerivAt_tracerVarianceDensity`, `partialT_tracerVarianceDensity_eq_neg_div2D`: pointwise
  flux-divergence conservation laws for total energy and tracer variances.
- `integral_div2D_rectDomain_eq_zero`: 2D divergence integral cancellation under horizontal
  periodicity and vertical no-flux conditions.
- `hasDerivAt_totalEnergy_eq_zero`, `totalEnergy_eq_of_nonneg`: conservation of total energy.
- `hasDerivAt_totalEntropyVariance_eq_zero`, `hasDerivAt_totalWaterVariance_eq_zero`:
  conservation of total entropy variance and total water variance.
- `hydrostaticZonalState`, `hydrostaticZonalState_conserves_energy_and_variances`: non-vacuity
  witness on the unit square.

## Source correspondence

- Section 2.1 (`eq:vec-vel`–`eq:no-flux-boundary`): vector-invariant pressure-gradient system and
  boundary conditions.
- Section 2.2 (`eq:thermo-derivs`–`eq:skew-water`, `theo:conservation_of_energy`): thermodynamic
  potential identities, skew-symmetric formulation, and total energy conservation.
- Section 2.3 (`theo:conservation_of_variance`, `eq:chain-product-rule`): mathematical entropy
  and conservation of entropy and water variances.
- Section 2.4 (`eq:product_rule_1`–`eq:wat-skew-split`): product-rule splittings and the
  skew-symmetric split-form formulation.

## Formalization Notes: None.
-/

@[expose] public section

namespace Papers.arxiv_2411_07562

open MeasureTheory Set

/-! ### 1. 2D Vector-Invariant Differential Operators & Algebraic Identities -/

/-- Horizontal spatial partial derivative `∂g/∂x` at `(x, z)`. -/
noncomputable def partialX (g : ℝ → ℝ → ℝ) (x z : ℝ) : ℝ :=
  deriv (fun a ↦ g a z) x

/-- Vertical spatial partial derivative `∂g/∂z` at `(x, z)`. -/
noncomputable def partialZ (g : ℝ → ℝ → ℝ) (x z : ℝ) : ℝ :=
  deriv (fun b ↦ g x b) z

/-- Temporal partial derivative `∂g/∂t` at `(x, z, t)`. -/
noncomputable def partialT (g : ℝ → ℝ → ℝ → ℝ) (x z t : ℝ) : ℝ :=
  deriv (fun s ↦ g x z s) t

/-- Componentwise temporal partial derivative `∂v/∂t` of a 2D vector field. -/
noncomputable def partialTVec (v : ℝ → ℝ → ℝ → Fin 2 → ℝ) (x z t : ℝ) : Fin 2 → ℝ :=
  ![partialT (fun a b s ↦ v a b s 0) x z t, partialT (fun a b s ↦ v a b s 1) x z t]

/-- Two-dimensional spatial gradient `∇g = (∂g/∂x, ∂g/∂z)` at `(x, z)`. -/
noncomputable def grad2D (g : ℝ → ℝ → ℝ) (x z : ℝ) : Fin 2 → ℝ :=
  ![partialX g x z, partialZ g x z]

/-- Two-dimensional spatial divergence `∇ · F = ∂F₀/∂x + ∂F₁/∂z` at `(x, z)`. -/
noncomputable def div2D (F : ℝ → ℝ → Fin 2 → ℝ) (x z : ℝ) : ℝ :=
  partialX (fun a b ↦ F a b 0) x z + partialZ (fun a b ↦ F a b 1) x z

/-- Scalar absolute vorticity `ω = ∂v₁/∂x - ∂v₀/∂z + f` in two dimensions. -/
noncomputable def absVorticity2D (f : ℝ → ℝ → ℝ) (v : ℝ × ℝ → Fin 2 → ℝ) (x z : ℝ) : ℝ :=
  partialX (fun a b ↦ v (a, b) 1) x z - partialZ (fun a b ↦ v (a, b) 0) x z + f x z

/-- Two-dimensional rotational Coriolis/vorticity vector `ω × v = (-ω v₁, ω v₀)`. -/
def rotationalTerm2D (ω : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-ω * v 1, ω * v 0]

@[simp, grind =]
theorem partialTVec_apply_zero (v : ℝ → ℝ → ℝ → Fin 2 → ℝ) (x z t : ℝ) :
    partialTVec v x z t 0 = partialT (fun a b s ↦ v a b s 0) x z t := rfl

@[simp, grind =]
theorem partialTVec_apply_one (v : ℝ → ℝ → ℝ → Fin 2 → ℝ) (x z t : ℝ) :
    partialTVec v x z t 1 = partialT (fun a b s ↦ v a b s 1) x z t := rfl

@[simp, grind =]
theorem grad2D_apply_zero (g : ℝ → ℝ → ℝ) (x z : ℝ) :
    grad2D g x z 0 = partialX g x z := rfl

@[simp, grind =]
theorem grad2D_apply_one (g : ℝ → ℝ → ℝ) (x z : ℝ) :
    grad2D g x z 1 = partialZ g x z := rfl

@[simp, grind =]
theorem div2D_apply (F : ℝ → ℝ → Fin 2 → ℝ) (x z : ℝ) :
    div2D F x z = partialX (fun a b ↦ F a b 0) x z + partialZ (fun a b ↦ F a b 1) x z := rfl

@[simp, grind =]
theorem rotationalTerm2D_apply_zero (ω : ℝ) (v : Fin 2 → ℝ) :
    rotationalTerm2D ω v 0 = -ω * v 1 := rfl

@[simp, grind =]
theorem rotationalTerm2D_apply_one (ω : ℝ) (v : Fin 2 → ℝ) :
    rotationalTerm2D ω v 1 = ω * v 0 := rfl

private theorem dotProduct_fin2 (u w : Fin 2 → ℝ) :
    u ⬝ᵥ w = u 0 * w 0 + u 1 * w 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- Orthogonality of the mass flux `F = ρ v` to the rotational term `ω × v`. -/
theorem dotProduct_rotationalTerm2D_self (ρ ω : ℝ) (v : Fin 2 → ℝ) :
    (ρ • v) ⬝ᵥ rotationalTerm2D ω v = 0 := by
  rw [dotProduct_fin2]
  simp only [Pi.smul_apply, smul_eq_mul, rotationalTerm2D_apply_zero, rotationalTerm2D_apply_one]
  ring

/-- Spatial divergence product rule `∇ · (γ F) = F · ∇γ + γ ∇ · F`. -/
theorem div2D_smul_eq (γ : ℝ → ℝ → ℝ) (F : ℝ → ℝ → Fin 2 → ℝ) (x z : ℝ)
    (hγx : DifferentiableAt ℝ (fun a ↦ γ a z) x)
    (hγz : DifferentiableAt ℝ (fun b ↦ γ x b) z)
    (hFx : DifferentiableAt ℝ (fun a ↦ F a z 0) x)
    (hFz : DifferentiableAt ℝ (fun b ↦ F x b 1) z) :
    div2D (fun a b ↦ γ a b • F a b) x z =
      F x z ⬝ᵥ grad2D γ x z + γ x z * div2D F x z := by
  simp only [div2D_apply, partialX, partialZ, Pi.smul_apply, smul_eq_mul]
  rw [deriv_fun_mul hγx hFx, deriv_fun_mul hγz hFz, dotProduct_fin2]
  simp only [grad2D_apply_zero, grad2D_apply_one, partialX, partialZ]
  ring

/-- Spatial gradient product rule `γ ∇T = ∇(γ T) - T ∇γ`. -/
theorem smul_grad2D_eq (γ T : ℝ → ℝ → ℝ) (x z : ℝ)
    (hγx : DifferentiableAt ℝ (fun a ↦ γ a z) x)
    (hγz : DifferentiableAt ℝ (fun b ↦ γ x b) z)
    (hTx : DifferentiableAt ℝ (fun a ↦ T a z) x)
    (hTz : DifferentiableAt ℝ (fun b ↦ T x b) z) :
    γ x z • grad2D T x z =
      grad2D (fun a b ↦ γ a b * T a b) x z - T x z • grad2D γ x z := by
  funext i
  match i with
  | 0 =>
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, grad2D_apply_zero, partialX]
    rw [deriv_fun_mul hγx hTx]
    ring
  | 1 =>
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, grad2D_apply_one, partialZ]
    rw [deriv_fun_mul hγz hTz]
    ring

/-- Spatial gradient of a sum of two scalar fields. -/
theorem grad2D_add (g₁ g₂ : ℝ → ℝ → ℝ) (x z : ℝ)
    (h₁x : DifferentiableAt ℝ (fun a ↦ g₁ a z) x)
    (h₂x : DifferentiableAt ℝ (fun a ↦ g₂ a z) x)
    (h₁z : DifferentiableAt ℝ (fun b ↦ g₁ x b) z)
    (h₂z : DifferentiableAt ℝ (fun b ↦ g₂ x b) z) :
    grad2D (fun a b ↦ g₁ a b + g₂ a b) x z = grad2D g₁ x z + grad2D g₂ x z := by
  funext i
  match i with
  | 0 => simp only [Pi.add_apply, grad2D_apply_zero, partialX, deriv_fun_add h₁x h₂x]
  | 1 => simp only [Pi.add_apply, grad2D_apply_one, partialZ, deriv_fun_add h₁z h₂z]

/-- Spatial gradient of a difference of two scalar fields. -/
theorem grad2D_sub (g₁ g₂ : ℝ → ℝ → ℝ) (x z : ℝ)
    (h₁x : DifferentiableAt ℝ (fun a ↦ g₁ a z) x)
    (h₂x : DifferentiableAt ℝ (fun a ↦ g₂ a z) x)
    (h₁z : DifferentiableAt ℝ (fun b ↦ g₁ x b) z)
    (h₂z : DifferentiableAt ℝ (fun b ↦ g₂ x b) z) :
    grad2D (fun a b ↦ g₁ a b - g₂ a b) x z = grad2D g₁ x z - grad2D g₂ x z := by
  funext i
  match i with
  | 0 => simp only [Pi.sub_apply, grad2D_apply_zero, partialX, deriv_fun_sub h₁x h₂x]
  | 1 => simp only [Pi.sub_apply, grad2D_apply_one, partialZ, deriv_fun_sub h₁z h₂z]

/-- Spatial divergence of a sum of two 2D vector fields. -/
theorem div2D_add (F₁ F₂ : ℝ → ℝ → Fin 2 → ℝ) (x z : ℝ)
    (h₁x : DifferentiableAt ℝ (fun a ↦ F₁ a z 0) x)
    (h₂x : DifferentiableAt ℝ (fun a ↦ F₂ a z 0) x)
    (h₁z : DifferentiableAt ℝ (fun b ↦ F₁ x b 1) z)
    (h₂z : DifferentiableAt ℝ (fun b ↦ F₂ x b 1) z) :
    div2D (fun a b ↦ F₁ a b + F₂ a b) x z = div2D F₁ x z + div2D F₂ x z := by
  simp only [div2D_apply, Pi.add_apply, partialX, partialZ, deriv_fun_add h₁x h₂x,
    deriv_fun_add h₁z h₂z]
  ring

/-! ### 2. Continuous Moist Compressible Euler State & Formulations -/

/-- Prognostic and thermodynamic fields of the continuous 2D moist compressible Euler system
parameterized by horizontal coordinate `x`, vertical coordinate `z`, and time `t`. -/
structure MoistEulerState where
  /-- Velocity vector `v(x, z, t) ∈ ℝ²`. -/
  v : ℝ → ℝ → ℝ → Fin 2 → ℝ
  /-- Total mass density `ρ(x, z, t)` of the moist air mixture. -/
  ρ : ℝ → ℝ → ℝ → ℝ
  /-- Specific entropy `η(x, z, t)`. -/
  η : ℝ → ℝ → ℝ → ℝ
  /-- Total water mass fraction `q_w(x, z, t)`. -/
  qw : ℝ → ℝ → ℝ → ℝ
  /-- Thermodynamic pressure `p(x, z, t)`. -/
  p : ℝ → ℝ → ℝ → ℝ
  /-- Specific internal energy `u(x, z, t)`. -/
  u : ℝ → ℝ → ℝ → ℝ
  /-- Absolute temperature `T(x, z, t)`. -/
  T : ℝ → ℝ → ℝ → ℝ
  /-- Chemical potential of water `μ_w(x, z, t)`. -/
  μw : ℝ → ℝ → ℝ → ℝ
  /-- Coriolis parameter `f(x, z)`. -/
  f : ℝ → ℝ → ℝ
  /-- Gravitational potential `Φ(x, z)`. -/
  Φ : ℝ → ℝ → ℝ

namespace MoistEulerState

/-- Mass flux vector `F = ρ v`. -/
def massFlux (s : MoistEulerState) (x z t : ℝ) : Fin 2 → ℝ :=
  s.ρ x z t • s.v x z t

/-- Specific enthalpy `h = u + p / ρ`. -/
noncomputable def enthalpy (s : MoistEulerState) (x z t : ℝ) : ℝ :=
  s.u x z t + s.p x z t / s.ρ x z t

/-- Bernoulli-like energy variational derivative `G = (1/2)|v|² + Φ + h - T η - μ_w q_w`. -/
noncomputable def bernoulliG (s : MoistEulerState) (x z t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (s.v x z t ⬝ᵥ s.v x z t) + s.Φ x z + s.enthalpy x z t -
    s.T x z t * s.η x z t - s.μw x z t * s.qw x z t

/-- Total energy density `e = (1/2) ρ |v|² + ρ Φ + ρ u`. -/
noncomputable def energyDensity (s : MoistEulerState) (x z t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * s.ρ x z t * (s.v x z t ⬝ᵥ s.v x z t) +
    s.ρ x z t * s.Φ x z + s.ρ x z t * s.u x z t

/-- Specific entropy mathematical entropy density `(1/2) ρ η²`. -/
noncomputable def entropyVarianceDensity (s : MoistEulerState) (x z t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * s.ρ x z t * (s.η x z t) ^ 2

/-- Total water mathematical entropy density `(1/2) ρ q_w²`. -/
noncomputable def waterVarianceDensity (s : MoistEulerState) (x z t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * s.ρ x z t * (s.qw x z t) ^ 2

/-- Energy flux scalar multiplier `G + η T + q_w μ_w`. -/
noncomputable def energyFluxPotential (s : MoistEulerState) (x z t : ℝ) : ℝ :=
  s.bernoulliG x z t + s.η x z t * s.T x z t + s.qw x z t * s.μw x z t

/-- Scalar absolute vorticity `ω = ∂v₁/∂x - ∂v₀/∂z + f` evaluated at time `t`. -/
noncomputable def vorticity (s : MoistEulerState) (x z t : ℝ) : ℝ :=
  absVorticity2D s.f (fun q ↦ s.v q.1 q.2 t) x z

/-- Simplification of the energy flux potential `G + η T + q_w μ_w = (1/2)|v|² + Φ + h`. -/
theorem energyFluxPotential_eq (s : MoistEulerState) (x z t : ℝ) :
    s.energyFluxPotential x z t =
      (1 / 2 : ℝ) * (s.v x z t ⬝ᵥ s.v x z t) + s.Φ x z + s.enthalpy x z t := by
  unfold energyFluxPotential bernoulliG
  ring

end MoistEulerState

/-- Rectangular spatial domain `[xL, xR] × [zB, zT]`. -/
def rectDomain (xL xR zB zT : ℝ) : Set (ℝ × ℝ) :=
  Icc (xL, zB) (xR, zT)

/-- `C¹` space-time regularity and strict positivity of density for a moist Euler state. -/
structure IsSmoothMoistState (s : MoistEulerState) : Prop where
  /-- Horizontal velocity component is `C¹` in `(x, z, t)`. -/
  v₀_contDiff : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ s.v q.1 q.2.1 q.2.2 0)
  /-- Vertical velocity component is `C¹` in `(x, z, t)`. -/
  v₁_contDiff : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ s.v q.1 q.2.1 q.2.2 1)
  /-- Density is `C¹` in `(x, z, t)`. -/
  ρ_contDiff : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ s.ρ q.1 q.2.1 q.2.2)
  /-- Specific entropy is `C¹` in `(x, z, t)`. -/
  η_contDiff : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ s.η q.1 q.2.1 q.2.2)
  /-- Water mass fraction is `C¹` in `(x, z, t)`. -/
  qw_contDiff : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ s.qw q.1 q.2.1 q.2.2)
  /-- Pressure is `C¹` in `(x, z, t)`. -/
  p_contDiff : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ s.p q.1 q.2.1 q.2.2)
  /-- Specific internal energy is `C¹` in `(x, z, t)`. -/
  u_contDiff : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ s.u q.1 q.2.1 q.2.2)
  /-- Temperature is `C¹` in `(x, z, t)`. -/
  T_contDiff : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ s.T q.1 q.2.1 q.2.2)
  /-- Water chemical potential is `C¹` in `(x, z, t)`. -/
  μw_contDiff : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ s.μw q.1 q.2.1 q.2.2)
  /-- Coriolis parameter is `C¹` in `(x, z)`. -/
  f_contDiff : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ s.f q.1 q.2)
  /-- Gravitational potential is `C¹` in `(x, z)`. -/
  Φ_contDiff : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ s.Φ q.1 q.2)
  /-- Density is strictly positive everywhere. -/
  ρ_pos : ∀ x z t, 0 < s.ρ x z t

/-- Thermodynamic consistency closure: the spatial and temporal derivatives of specific internal
energy `u(ρ, η, q_w)` obey the Gibbs relation `du = (p/ρ²) dρ + T dη + μ_w dq_w`. -/
structure IsThermodynamicallyConsistent (s : MoistEulerState)
    (Ω : Set (ℝ × ℝ)) (I : Set ℝ) : Prop where
  /-- Spatial Gibbs identity `∇u = (p/ρ²) ∇ρ + T ∇η + μ_w ∇q_w`. -/
  grad_u_eq : ∀ x z t, (x, z) ∈ Ω → t ∈ I →
    grad2D (fun a b ↦ s.u a b t) x z =
      (s.p x z t / (s.ρ x z t) ^ 2) • grad2D (fun a b ↦ s.ρ a b t) x z +
      s.T x z t • grad2D (fun a b ↦ s.η a b t) x z +
      s.μw x z t • grad2D (fun a b ↦ s.qw a b t) x z
  /-- Temporal Gibbs identity `∂_t u = (p/ρ²) ∂_t ρ + T ∂_t η + μ_w ∂_t q_w`. -/
  partialT_u_eq : ∀ x z t, (x, z) ∈ Ω → t ∈ I →
    partialT s.u x z t =
      (s.p x z t / (s.ρ x z t) ^ 2) * partialT s.ρ x z t +
      s.T x z t * partialT s.η x z t +
      s.μw x z t * partialT s.qw x z t

/-- Vector-invariant pressure-gradient formulation of the 2D moist compressible Euler equations. -/
structure IsPressureGradEulerSolution (s : MoistEulerState)
    (Ω : Set (ℝ × ℝ)) (I : Set ℝ) : Prop where
  /-- Vector-invariant velocity equation in pressure-gradient form. -/
  vel_eq : ∀ x z t, (x, z) ∈ Ω → t ∈ I →
    partialTVec s.v x z t + rotationalTerm2D (s.vorticity x z t) (s.v x z t) +
      grad2D (fun a b ↦ (1 / 2 : ℝ) * (s.v a b t ⬝ᵥ s.v a b t) + s.Φ a b) x z +
      (s.ρ x z t)⁻¹ • grad2D (fun a b ↦ s.p a b t) x z = 0
  /-- Continuity equation for total density `ρ`. -/
  density_eq : ∀ x z t, (x, z) ∈ Ω → t ∈ I →
    partialT s.ρ x z t + div2D (fun a b ↦ s.massFlux a b t) x z = 0
  /-- Conservative evolution equation for entropy density `ρ η`. -/
  entropy_eq : ∀ x z t, (x, z) ∈ Ω → t ∈ I →
    partialT (fun a b τ ↦ s.ρ a b τ * s.η a b τ) x z t +
      div2D (fun a b ↦ s.η a b t • s.massFlux a b t) x z = 0
  /-- Conservative evolution equation for water density `ρ q_w`. -/
  water_eq : ∀ x z t, (x, z) ∈ Ω → t ∈ I →
    partialT (fun a b τ ↦ s.ρ a b τ * s.qw a b τ) x z t +
      div2D (fun a b ↦ s.qw a b t • s.massFlux a b t) x z = 0

/-- Skew-symmetric formulation of the 2D moist compressible Euler equations. -/
structure IsSkewSymmetricEulerSolution (s : MoistEulerState)
    (Ω : Set (ℝ × ℝ)) (I : Set ℝ) : Prop where
  /-- Skew-symmetric velocity equation in terms of `G`, `T`, and `μ_w`. -/
  vel_eq : ∀ x z t, (x, z) ∈ Ω → t ∈ I →
    partialTVec s.v x z t + rotationalTerm2D (s.vorticity x z t) (s.v x z t) +
      grad2D (fun a b ↦ s.bernoulliG a b t) x z +
      s.η x z t • grad2D (fun a b ↦ s.T a b t) x z +
      s.qw x z t • grad2D (fun a b ↦ s.μw a b t) x z = 0
  /-- Continuity equation for total density `ρ`. -/
  density_eq : ∀ x z t, (x, z) ∈ Ω → t ∈ I →
    partialT s.ρ x z t + div2D (fun a b ↦ s.massFlux a b t) x z = 0
  /-- Conservative evolution equation for entropy density `ρ η`. -/
  entropy_eq : ∀ x z t, (x, z) ∈ Ω → t ∈ I →
    partialT (fun a b τ ↦ s.ρ a b τ * s.η a b τ) x z t +
      div2D (fun a b ↦ s.η a b t • s.massFlux a b t) x z = 0
  /-- Conservative evolution equation for water density `ρ q_w`. -/
  water_eq : ∀ x z t, (x, z) ∈ Ω → t ∈ I →
    partialT (fun a b τ ↦ s.ρ a b τ * s.qw a b τ) x z t +
      div2D (fun a b ↦ s.qw a b t • s.massFlux a b t) x z = 0

/-- Operator-split skew-symmetric formulation of the 2D moist compressible Euler equations. -/
structure IsSplitSkewEulerSolution (s : MoistEulerState)
    (Ω : Set (ℝ × ℝ)) (I : Set ℝ) : Prop where
  /-- Split-form skew-symmetric velocity equation. -/
  vel_eq : ∀ x z t, (x, z) ∈ Ω → t ∈ I →
    partialTVec s.v x z t + rotationalTerm2D (s.vorticity x z t) (s.v x z t) +
      grad2D (fun a b ↦ s.bernoulliG a b t) x z +
      (1 / 2 : ℝ) • (s.η x z t • grad2D (fun a b ↦ s.T a b t) x z +
        grad2D (fun a b ↦ s.η a b t * s.T a b t) x z -
        s.T x z t • grad2D (fun a b ↦ s.η a b t) x z) +
      (1 / 2 : ℝ) • (s.qw x z t • grad2D (fun a b ↦ s.μw a b t) x z +
        grad2D (fun a b ↦ s.qw a b t * s.μw a b t) x z -
        s.μw x z t • grad2D (fun a b ↦ s.qw a b t) x z) = 0
  /-- Continuity equation for total density `ρ`. -/
  density_eq : ∀ x z t, (x, z) ∈ Ω → t ∈ I →
    partialT s.ρ x z t + div2D (fun a b ↦ s.massFlux a b t) x z = 0
  /-- Split-form advection equation for entropy density `ρ η`. -/
  entropy_eq : ∀ x z t, (x, z) ∈ Ω → t ∈ I →
    partialT (fun a b τ ↦ s.ρ a b τ * s.η a b τ) x z t +
      (1 / 2 : ℝ) * (div2D (fun a b ↦ s.η a b t • s.massFlux a b t) x z +
        s.η x z t * div2D (fun a b ↦ s.massFlux a b t) x z +
        s.massFlux x z t ⬝ᵥ grad2D (fun a b ↦ s.η a b t) x z) = 0
  /-- Split-form advection equation for water density `ρ q_w`. -/
  water_eq : ∀ x z t, (x, z) ∈ Ω → t ∈ I →
    partialT (fun a b τ ↦ s.ρ a b τ * s.qw a b τ) x z t +
      (1 / 2 : ℝ) * (div2D (fun a b ↦ s.qw a b t • s.massFlux a b t) x z +
        s.qw x z t * div2D (fun a b ↦ s.massFlux a b t) x z +
        s.massFlux x z t ⬝ᵥ grad2D (fun a b ↦ s.qw a b t) x z) = 0

/-- Horizontal periodicity at `x = xL, xR` and vertical no-flux wall boundary conditions
`F(x, zB, t) 1 = 0` and `F(x, zT, t) 1 = 0` on `[xL, xR] × [zB, zT]`. -/
structure IsPeriodicHorizontalNoFluxVertical (s : MoistEulerState)
    (xL xR zB zT : ℝ) (I : Set ℝ) : Prop where
  /-- Horizontal periodicity of velocity at `xL` and `xR`. -/
  v_periodic : ∀ z ∈ Icc zB zT, ∀ t ∈ I, s.v xL z t = s.v xR z t
  /-- Horizontal periodicity of density at `xL` and `xR`. -/
  ρ_periodic : ∀ z ∈ Icc zB zT, ∀ t ∈ I, s.ρ xL z t = s.ρ xR z t
  /-- Horizontal periodicity of specific entropy at `xL` and `xR`. -/
  η_periodic : ∀ z ∈ Icc zB zT, ∀ t ∈ I, s.η xL z t = s.η xR z t
  /-- Horizontal periodicity of water mass fraction at `xL` and `xR`. -/
  qw_periodic : ∀ z ∈ Icc zB zT, ∀ t ∈ I, s.qw xL z t = s.qw xR z t
  /-- Horizontal periodicity of pressure at `xL` and `xR`. -/
  p_periodic : ∀ z ∈ Icc zB zT, ∀ t ∈ I, s.p xL z t = s.p xR z t
  /-- Horizontal periodicity of specific internal energy at `xL` and `xR`. -/
  u_periodic : ∀ z ∈ Icc zB zT, ∀ t ∈ I, s.u xL z t = s.u xR z t
  /-- Horizontal periodicity of temperature at `xL` and `xR`. -/
  T_periodic : ∀ z ∈ Icc zB zT, ∀ t ∈ I, s.T xL z t = s.T xR z t
  /-- Horizontal periodicity of chemical potential at `xL` and `xR`. -/
  μw_periodic : ∀ z ∈ Icc zB zT, ∀ t ∈ I, s.μw xL z t = s.μw xR z t
  /-- Horizontal periodicity of gravitational potential at `xL` and `xR`. -/
  Φ_periodic : ∀ z ∈ Icc zB zT, s.Φ xL z = s.Φ xR z
  /-- Zero normal mass flux at the bottom boundary `z = zB`. -/
  noFlux_bottom : ∀ x ∈ Icc xL xR, ∀ t ∈ I, s.massFlux x zB t 1 = 0
  /-- Zero normal mass flux at the top boundary `z = zT`. -/
  noFlux_top : ∀ x ∈ Icc xL xR, ∀ t ∈ I, s.massFlux x zT t 1 = 0

/-! ### 3. Regularity & Calculus Helpers -/

section Helpers

private theorem contDiff_spaceSlice {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (t : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g (p.1, p.2, t)) :=
  hg.comp (ContDiff.prodMk contDiff_fst (ContDiff.prodMk contDiff_snd contDiff_const))

private theorem differentiableAt_x {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x z : ℝ) :
    DifferentiableAt ℝ (fun a ↦ g (a, z)) x :=
  (hg.comp (ContDiff.prodMk contDiff_id contDiff_const)).differentiable one_ne_zero x

private theorem differentiableAt_z {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x z : ℝ) :
    DifferentiableAt ℝ (fun b ↦ g (x, b)) z :=
  (hg.comp (ContDiff.prodMk contDiff_const contDiff_id)).differentiable one_ne_zero z

private theorem differentiableAt_t {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x z t : ℝ) :
    DifferentiableAt ℝ (fun τ ↦ g (x, z, τ)) t := by
  have hc : ContDiff ℝ 1 (fun τ ↦ g (x, z, τ)) :=
    hg.comp (ContDiff.prodMk contDiff_const (ContDiff.prodMk contDiff_const contDiff_id))
  exact hc.differentiable one_ne_zero t

private theorem partialT_mul_eq {f g : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x z t : ℝ) :
    partialT (fun a b τ ↦ f (a, b, τ) * g (a, b, τ)) x z t =
      partialT (fun a b τ ↦ f (a, b, τ)) x z t * g (x, z, t) +
        f (x, z, t) * partialT (fun a b τ ↦ g (a, b, τ)) x z t := by
  simp only [partialT]
  exact deriv_fun_mul (differentiableAt_t hf x z t) (differentiableAt_t hg x z t)

private theorem continuous_partialT {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ partialT (fun a b τ ↦ g (a, b, τ)) q.1 q.2.1 q.2.2) := by
  have h1 : ∀ q : ℝ × ℝ × ℝ,
      partialT (fun a b τ ↦ g (a, b, τ)) q.1 q.2.1 q.2.2 = (fderiv ℝ g q) (0, (0, 1)) := by
    intro q
    have hf := (hg.differentiable one_ne_zero q).hasFDerivAt
    have hc : HasDerivAt (fun s : ℝ ↦ (q.1, (q.2.1, s))) (0, (0, 1)) q.2.2 :=
      (hasDerivAt_const q.2.2 q.1).prodMk
        ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2))
    exact (hf.comp_hasDerivAt q.2.2 hc).deriv
  simp_rw [h1]
  exact (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem hasFDerivAt_of_contDiff2D {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ∃ g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ,
      (∀ p, HasFDerivAt g (g' p) p) ∧
      (∀ x z, g' (x, z) (1, 0) = partialX (fun a b ↦ g (a, b)) x z) ∧
      (∀ x z, g' (x, z) (0, 1) = partialZ (fun a b ↦ g (a, b)) x z) ∧
      Continuous (fun p : ℝ × ℝ ↦ g' p (1, 0)) ∧
      Continuous (fun p : ℝ × ℝ ↦ g' p (0, 1)) := by
  refine ⟨fderiv ℝ g, fun p ↦ (hg.differentiable one_ne_zero p).hasFDerivAt, ?_, ?_,
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const,
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const⟩
  · intro x z
    have hf := (hg.differentiable one_ne_zero (x, z)).hasFDerivAt
    exact (hf.comp_hasDerivAt x (hasFDerivAt_prodMk_left x z).hasDerivAt).deriv.symm
  · intro x z
    have hf := (hg.differentiable one_ne_zero (x, z)).hasFDerivAt
    exact (hf.comp_hasDerivAt z (hasFDerivAt_prodMk_right x z).hasDerivAt).deriv.symm

private theorem smul_grad2D_split {γ T : ℝ × ℝ → ℝ}
    (hγ : ContDiff ℝ 1 γ) (hT : ContDiff ℝ 1 T) (x z : ℝ) :
    (1 / 2 : ℝ) • (γ (x, z) • grad2D (fun a b ↦ T (a, b)) x z +
      grad2D (fun a b ↦ γ (a, b) * T (a, b)) x z -
      T (x, z) • grad2D (fun a b ↦ γ (a, b)) x z) =
      γ (x, z) • grad2D (fun a b ↦ T (a, b)) x z := by
  rw [smul_grad2D_eq (fun a b ↦ γ (a, b)) (fun a b ↦ T (a, b)) x z
    (differentiableAt_x hγ x z) (differentiableAt_z hγ x z)
    (differentiableAt_x hT x z) (differentiableAt_z hT x z)]
  funext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

private theorem div2D_smul_split {γ F₀ F₁ : ℝ × ℝ → ℝ}
    (hγ : ContDiff ℝ 1 γ) (hF₀ : ContDiff ℝ 1 F₀) (hF₁ : ContDiff ℝ 1 F₁) (x z : ℝ) :
    (1 / 2 : ℝ) * (div2D (fun a b ↦ γ (a, b) • ![F₀ (a, b), F₁ (a, b)]) x z +
      γ (x, z) * div2D (fun a b ↦ ![F₀ (a, b), F₁ (a, b)]) x z +
      (![F₀ (x, z), F₁ (x, z)] : Fin 2 → ℝ) ⬝ᵥ grad2D (fun a b ↦ γ (a, b)) x z) =
      div2D (fun a b ↦ γ (a, b) • ![F₀ (a, b), F₁ (a, b)]) x z := by
  rw [div2D_smul_eq (fun a b ↦ γ (a, b)) (fun a b ↦ ![F₀ (a, b), F₁ (a, b)]) x z
    (differentiableAt_x hγ x z) (differentiableAt_z hγ x z)
    (differentiableAt_x hF₀ x z) (differentiableAt_z hF₁ x z)]
  ring

end Helpers

namespace IsSmoothMoistState

/-- Space-time `C¹` regularity of the energy density `e`. -/
theorem energyDensity_contDiff {s : MoistEulerState} (hs : IsSmoothMoistState s) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ s.energyDensity q.1 q.2.1 q.2.2) := by
  have hΦ : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ s.Φ q.1 q.2.1) :=
    hs.Φ_contDiff.comp (ContDiff.prodMk contDiff_fst (contDiff_fst.comp contDiff_snd))
  have hv2 := (hs.v₀_contDiff.mul hs.v₀_contDiff).add (hs.v₁_contDiff.mul hs.v₁_contDiff)
  have heq : (fun q : ℝ × ℝ × ℝ ↦ s.energyDensity q.1 q.2.1 q.2.2) =
      fun q : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * s.ρ q.1 q.2.1 q.2.2 *
        (s.v q.1 q.2.1 q.2.2 0 * s.v q.1 q.2.1 q.2.2 0 +
         s.v q.1 q.2.1 q.2.2 1 * s.v q.1 q.2.1 q.2.2 1) +
        s.ρ q.1 q.2.1 q.2.2 * s.Φ q.1 q.2.1 +
        s.ρ q.1 q.2.1 q.2.2 * s.u q.1 q.2.1 q.2.2 := by
    ext q; simp only [MoistEulerState.energyDensity, dotProduct_fin2]
  rw [heq]
  exact (((contDiff_const.mul hs.ρ_contDiff).mul hv2).add
    (hs.ρ_contDiff.mul hΦ)).add (hs.ρ_contDiff.mul hs.u_contDiff)

/-- Space-time `C¹` regularity of the Bernoulli potential `G`. -/
theorem bernoulliG_contDiff {s : MoistEulerState} (hs : IsSmoothMoistState s) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ s.bernoulliG q.1 q.2.1 q.2.2) := by
  have hΦ : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ s.Φ q.1 q.2.1) :=
    hs.Φ_contDiff.comp (ContDiff.prodMk contDiff_fst (contDiff_fst.comp contDiff_snd))
  have hv2 := (hs.v₀_contDiff.mul hs.v₀_contDiff).add (hs.v₁_contDiff.mul hs.v₁_contDiff)
  have hpρ := hs.p_contDiff.div hs.ρ_contDiff (fun q ↦ (hs.ρ_pos q.1 q.2.1 q.2.2).ne')
  have heq : (fun q : ℝ × ℝ × ℝ ↦ s.bernoulliG q.1 q.2.1 q.2.2) =
      fun q : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) *
        (s.v q.1 q.2.1 q.2.2 0 * s.v q.1 q.2.1 q.2.2 0 +
         s.v q.1 q.2.1 q.2.2 1 * s.v q.1 q.2.1 q.2.2 1) +
        s.Φ q.1 q.2.1 + (s.u q.1 q.2.1 q.2.2 + s.p q.1 q.2.1 q.2.2 / s.ρ q.1 q.2.1 q.2.2) -
        s.T q.1 q.2.1 q.2.2 * s.η q.1 q.2.1 q.2.2 -
        s.μw q.1 q.2.1 q.2.2 * s.qw q.1 q.2.1 q.2.2 := by
    ext q; simp only [MoistEulerState.bernoulliG, MoistEulerState.enthalpy, dotProduct_fin2]
  rw [heq]
  exact (((((contDiff_const.mul hv2).add hΦ).add (hs.u_contDiff.add hpρ)).sub
    (hs.T_contDiff.mul hs.η_contDiff)).sub (hs.μw_contDiff.mul hs.qw_contDiff))

/-- Space-time `C¹` regularity of a tracer variance density `(1/2) ρ γ²` for `C¹` `γ`. -/
theorem tracerVarianceDensity_contDiff {s : MoistEulerState} (hs : IsSmoothMoistState s)
    {γ : ℝ × ℝ × ℝ → ℝ} (hγ : ContDiff ℝ 1 γ) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * s.ρ q.1 q.2.1 q.2.2 * (γ q) ^ 2) :=
  (contDiff_const.mul hs.ρ_contDiff).mul (hγ.pow 2)

end IsSmoothMoistState

/-! ### 4. Equivalence of Pressure-Gradient, Skew-Symmetric, and Split-Form Systems -/

/-- Thermodynamic pressure-gradient identity `(1/ρ) ∇p = ∇h - T ∇η - μ_w ∇q_w`. -/
theorem inv_rho_smul_grad2D_p_eq_grad2D_enthalpy {s : MoistEulerState}
    (hs : IsSmoothMoistState s) {Ω : Set (ℝ × ℝ)} {I : Set ℝ}
    (hthermo : IsThermodynamicallyConsistent s Ω I)
    {x z t : ℝ} (hxΩ : (x, z) ∈ Ω) (htI : t ∈ I) :
    (s.ρ x z t)⁻¹ • grad2D (fun a b ↦ s.p a b t) x z =
      grad2D (fun a b ↦ s.enthalpy a b t) x z -
        s.T x z t • grad2D (fun a b ↦ s.η a b t) x z -
        s.μw x z t • grad2D (fun a b ↦ s.qw a b t) x z := by
  have hρne : s.ρ x z t ≠ 0 := (hs.ρ_pos x z t).ne'
  have hu := contDiff_spaceSlice hs.u_contDiff t
  have hp := contDiff_spaceSlice hs.p_contDiff t
  have hρ := contDiff_spaceSlice hs.ρ_contDiff t
  have hpρ : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ s.p q.1 q.2 t / s.ρ q.1 q.2 t) :=
    hp.div hρ (fun q ↦ (hs.ρ_pos q.1 q.2 t).ne')
  have hgrad_h : grad2D (fun a b ↦ s.enthalpy a b t) x z =
      grad2D (fun a b ↦ s.u a b t) x z + grad2D (fun a b ↦ s.p a b t / s.ρ a b t) x z :=
    grad2D_add _ _ x z (differentiableAt_x hu x z) (differentiableAt_x hpρ x z)
      (differentiableAt_z hu x z) (differentiableAt_z hpρ x z)
  have hgrad_pρ : grad2D (fun a b ↦ s.p a b t / s.ρ a b t) x z =
      (s.ρ x z t)⁻¹ • grad2D (fun a b ↦ s.p a b t) x z -
        (s.p x z t / (s.ρ x z t) ^ 2) • grad2D (fun a b ↦ s.ρ a b t) x z := by
    funext i
    match i with
    | 0 =>
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, grad2D_apply_zero, partialX]
      rw [deriv_fun_div (differentiableAt_x hp x z) (differentiableAt_x hρ x z) hρne]
      field_simp [hρne]
    | 1 =>
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, grad2D_apply_one, partialZ]
      rw [deriv_fun_div (differentiableAt_z hp x z) (differentiableAt_z hρ x z) hρne]
      field_simp [hρne]
  rw [hgrad_h, hgrad_pρ, hthermo.grad_u_eq x z t hxΩ htI]
  abel

/-- Equivalence between the skew-symmetric formulation and the operator-split skew-symmetric
formulation for `C¹` fields. -/
theorem isSkewSymmetricEulerSolution_iff_isSplitSkewEulerSolution
    {s : MoistEulerState} (hs : IsSmoothMoistState s) (Ω : Set (ℝ × ℝ)) (I : Set ℝ) :
    IsSkewSymmetricEulerSolution s Ω I ↔ IsSplitSkewEulerSolution s Ω I := by
  have hvel_eq : ∀ x z t,
      (1 / 2 : ℝ) • (s.η x z t • grad2D (fun a b ↦ s.T a b t) x z +
        grad2D (fun a b ↦ s.η a b t * s.T a b t) x z -
        s.T x z t • grad2D (fun a b ↦ s.η a b t) x z) +
      (1 / 2 : ℝ) • (s.qw x z t • grad2D (fun a b ↦ s.μw a b t) x z +
        grad2D (fun a b ↦ s.qw a b t * s.μw a b t) x z -
        s.μw x z t • grad2D (fun a b ↦ s.qw a b t) x z) =
      s.η x z t • grad2D (fun a b ↦ s.T a b t) x z +
        s.qw x z t • grad2D (fun a b ↦ s.μw a b t) x z := by
    intro x z t
    rw [smul_grad2D_split (contDiff_spaceSlice hs.η_contDiff t)
          (contDiff_spaceSlice hs.T_contDiff t) x z,
        smul_grad2D_split (contDiff_spaceSlice hs.qw_contDiff t)
          (contDiff_spaceSlice hs.μw_contDiff t) x z]
  have hF_vec : ∀ a b t, s.massFlux a b t = ![s.massFlux a b t 0, s.massFlux a b t 1] := by
    intro a b t; funext i; match i with | 0 => rfl | 1 => rfl
  have hF₀_cd : ∀ t, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ s.massFlux p.1 p.2 t 0) := fun t ↦
    (contDiff_spaceSlice hs.ρ_contDiff t).mul (contDiff_spaceSlice hs.v₀_contDiff t)
  have hF₁_cd : ∀ t, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ s.massFlux p.1 p.2 t 1) := fun t ↦
    (contDiff_spaceSlice hs.ρ_contDiff t).mul (contDiff_spaceSlice hs.v₁_contDiff t)
  have hent_eq : ∀ x z t,
      (1 / 2 : ℝ) * (div2D (fun a b ↦ s.η a b t • s.massFlux a b t) x z +
        s.η x z t * div2D (fun a b ↦ s.massFlux a b t) x z +
        s.massFlux x z t ⬝ᵥ grad2D (fun a b ↦ s.η a b t) x z) =
      div2D (fun a b ↦ s.η a b t • s.massFlux a b t) x z := by
    intro x z t
    have h := div2D_smul_split (contDiff_spaceSlice hs.η_contDiff t) (hF₀_cd t) (hF₁_cd t) x z
    simpa only [← hF_vec] using h
  have hwat_eq : ∀ x z t,
      (1 / 2 : ℝ) * (div2D (fun a b ↦ s.qw a b t • s.massFlux a b t) x z +
        s.qw x z t * div2D (fun a b ↦ s.massFlux a b t) x z +
        s.massFlux x z t ⬝ᵥ grad2D (fun a b ↦ s.qw a b t) x z) =
      div2D (fun a b ↦ s.qw a b t • s.massFlux a b t) x z := by
    intro x z t
    have h := div2D_smul_split (contDiff_spaceSlice hs.qw_contDiff t) (hF₀_cd t) (hF₁_cd t) x z
    simpa only [← hF_vec] using h
  constructor
  · intro h
    refine ⟨fun x z t hxΩ htI ↦ ?_, h.density_eq,
      fun x z t hxΩ htI ↦ ?_, fun x z t hxΩ htI ↦ ?_⟩
    · have hv := h.vel_eq x z t hxΩ htI
      simpa only [add_assoc, hvel_eq] using hv
    · rw [hent_eq]; exact h.entropy_eq x z t hxΩ htI
    · rw [hwat_eq]; exact h.water_eq x z t hxΩ htI
  · intro h
    refine ⟨fun x z t hxΩ htI ↦ ?_, h.density_eq,
      fun x z t hxΩ htI ↦ ?_, fun x z t hxΩ htI ↦ ?_⟩
    · have hv := h.vel_eq x z t hxΩ htI
      simpa only [add_assoc, hvel_eq] using hv
    · have he := h.entropy_eq x z t hxΩ htI; rwa [hent_eq] at he
    · have hw := h.water_eq x z t hxΩ htI; rwa [hwat_eq] at hw

/-- Equivalence between the vector-invariant pressure-gradient formulation and the skew-symmetric
formulation for `C¹` thermodynamically consistent states with positive density. -/
theorem isPressureGradEulerSolution_iff_isSkewSymmetricEulerSolution
    {s : MoistEulerState} (hs : IsSmoothMoistState s) {Ω : Set (ℝ × ℝ)} {I : Set ℝ}
    (hthermo : IsThermodynamicallyConsistent s Ω I) :
    IsPressureGradEulerSolution s Ω I ↔ IsSkewSymmetricEulerSolution s Ω I := by
  have hbridge : ∀ x z t, (x, z) ∈ Ω → t ∈ I →
      grad2D (fun a b ↦ (1 / 2 : ℝ) * (s.v a b t ⬝ᵥ s.v a b t) + s.Φ a b) x z +
        (s.ρ x z t)⁻¹ • grad2D (fun a b ↦ s.p a b t) x z =
      grad2D (fun a b ↦ s.bernoulliG a b t) x z +
        s.η x z t • grad2D (fun a b ↦ s.T a b t) x z +
        s.qw x z t • grad2D (fun a b ↦ s.μw a b t) x z := by
    intro x z t hxΩ htI
    rw [inv_rho_smul_grad2D_p_eq_grad2D_enthalpy hs hthermo hxΩ htI]
    have hv₀ := contDiff_spaceSlice hs.v₀_contDiff t
    have hv₁ := contDiff_spaceSlice hs.v₁_contDiff t
    have hk : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦
        (1 / 2 : ℝ) * (s.v q.1 q.2 t ⬝ᵥ s.v q.1 q.2 t) + s.Φ q.1 q.2) := by
      have heq : (fun q : ℝ × ℝ ↦
          (1 / 2 : ℝ) * (s.v q.1 q.2 t ⬝ᵥ s.v q.1 q.2 t) + s.Φ q.1 q.2) =
          fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) *
            (s.v q.1 q.2 t 0 * s.v q.1 q.2 t 0 + s.v q.1 q.2 t 1 * s.v q.1 q.2 t 1) +
            s.Φ q.1 q.2 := by ext q; simp
      rw [heq]
      exact (contDiff_const.mul ((hv₀.mul hv₀).add (hv₁.mul hv₁))).add hs.Φ_contDiff
    have hh : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ s.enthalpy q.1 q.2 t) :=
      (contDiff_spaceSlice hs.u_contDiff t).add
        ((contDiff_spaceSlice hs.p_contDiff t).div (contDiff_spaceSlice hs.ρ_contDiff t)
          (fun q ↦ (hs.ρ_pos q.1 q.2 t).ne'))
    have hTη := (contDiff_spaceSlice hs.T_contDiff t).mul (contDiff_spaceSlice hs.η_contDiff t)
    have hμq := (contDiff_spaceSlice hs.μw_contDiff t).mul (contDiff_spaceSlice hs.qw_contDiff t)
    have hG_decomp : grad2D (fun a b ↦ s.bernoulliG a b t) x z =
        grad2D (fun a b ↦ (1 / 2 : ℝ) * (s.v a b t ⬝ᵥ s.v a b t) + s.Φ a b) x z +
        grad2D (fun a b ↦ s.enthalpy a b t) x z -
        grad2D (fun a b ↦ s.T a b t * s.η a b t) x z -
        grad2D (fun a b ↦ s.μw a b t * s.qw a b t) x z := by
      have heq : (fun a b ↦ s.bernoulliG a b t) = fun a b ↦
          ((1 / 2 : ℝ) * (s.v a b t ⬝ᵥ s.v a b t) + s.Φ a b + s.enthalpy a b t -
            s.T a b t * s.η a b t) - s.μw a b t * s.qw a b t := rfl
      rw [heq, grad2D_sub _ _ x z
        (differentiableAt_x ((hk.add hh).sub hTη) x z) (differentiableAt_x hμq x z)
        (differentiableAt_z ((hk.add hh).sub hTη) x z) (differentiableAt_z hμq x z),
        grad2D_sub _ _ x z
        (differentiableAt_x (hk.add hh) x z) (differentiableAt_x hTη x z)
        (differentiableAt_z (hk.add hh) x z) (differentiableAt_z hTη x z),
        grad2D_add _ _ x z
        (differentiableAt_x hk x z) (differentiableAt_x hh x z)
        (differentiableAt_z hk x z) (differentiableAt_z hh x z)]
    have hcomm1 : (fun a b ↦ s.T a b t * s.η a b t) = fun a b ↦ s.η a b t * s.T a b t := by
      ext a b; ring
    have hcomm2 : (fun a b ↦ s.μw a b t * s.qw a b t) = fun a b ↦ s.qw a b t * s.μw a b t := by
      ext a b; ring
    rw [hG_decomp, hcomm1, hcomm2,
      smul_grad2D_eq (fun a b ↦ s.η a b t) (fun a b ↦ s.T a b t) x z
        (differentiableAt_x (contDiff_spaceSlice hs.η_contDiff t) x z)
        (differentiableAt_z (contDiff_spaceSlice hs.η_contDiff t) x z)
        (differentiableAt_x (contDiff_spaceSlice hs.T_contDiff t) x z)
        (differentiableAt_z (contDiff_spaceSlice hs.T_contDiff t) x z),
      smul_grad2D_eq (fun a b ↦ s.qw a b t) (fun a b ↦ s.μw a b t) x z
        (differentiableAt_x (contDiff_spaceSlice hs.qw_contDiff t) x z)
        (differentiableAt_z (contDiff_spaceSlice hs.qw_contDiff t) x z)
        (differentiableAt_x (contDiff_spaceSlice hs.μw_contDiff t) x z)
        (differentiableAt_z (contDiff_spaceSlice hs.μw_contDiff t) x z)]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro h
    refine ⟨fun x z t hxΩ htI ↦ ?_, h.density_eq, h.entropy_eq, h.water_eq⟩
    have hv := h.vel_eq x z t hxΩ htI
    rw [add_assoc, hbridge x z t hxΩ htI] at hv
    simpa only [add_assoc] using hv
  · intro h
    refine ⟨fun x z t hxΩ htI ↦ ?_, h.density_eq, h.entropy_eq, h.water_eq⟩
    have hv := h.vel_eq x z t hxΩ htI
    simpa only [add_assoc, hbridge x z t hxΩ htI] using hv

/-! ### 5. Pointwise Energy & Tracer-Variance Flux-Divergence Laws -/

/-- Pointwise time derivative of the energy density `e` in terms of the variational derivatives
`F`, `G`, `T`, and `μ_w`. -/
theorem hasDerivAt_energyDensity {s : MoistEulerState} (hs : IsSmoothMoistState s)
    {Ω : Set (ℝ × ℝ)} {I : Set ℝ} (hthermo : IsThermodynamicallyConsistent s Ω I)
    {x z t : ℝ} (hxΩ : (x, z) ∈ Ω) (htI : t ∈ I) :
    HasDerivAt (fun τ ↦ s.energyDensity x z τ)
      (s.massFlux x z t ⬝ᵥ partialTVec s.v x z t +
        s.bernoulliG x z t * partialT s.ρ x z t +
        s.T x z t * partialT (fun a b τ ↦ s.ρ a b τ * s.η a b τ) x z t +
        s.μw x z t * partialT (fun a b τ ↦ s.ρ a b τ * s.qw a b τ) x z t) t := by
  have hd := (differentiableAt_t hs.energyDensity_contDiff x z t).hasDerivAt
  convert hd using 1
  have hρne : s.ρ x z t ≠ 0 := (hs.ρ_pos x z t).ne'
  have hv₀ := (differentiableAt_t hs.v₀_contDiff x z t).hasDerivAt
  have hv₁ := (differentiableAt_t hs.v₁_contDiff x z t).hasDerivAt
  have hρ := (differentiableAt_t hs.ρ_contDiff x z t).hasDerivAt
  have hu := (differentiableAt_t hs.u_contDiff x z t).hasDerivAt
  have he : partialT s.energyDensity x z t =
      (1 / 2 : ℝ) * partialT s.ρ x z t *
        (s.v x z t 0 * s.v x z t 0 + s.v x z t 1 * s.v x z t 1) +
      s.ρ x z t * (s.v x z t 0 * partialT (fun a b τ ↦ s.v a b τ 0) x z t +
        s.v x z t 1 * partialT (fun a b τ ↦ s.v a b τ 1) x z t) +
      partialT s.ρ x z t * s.Φ x z +
      partialT s.ρ x z t * s.u x z t + s.ρ x z t * partialT s.u x z t := by
    have hcomp := (((hρ.const_mul (1 / 2 : ℝ)).mul ((hv₀.mul hv₀).add (hv₁.mul hv₁))).add
      (hρ.mul_const (s.Φ x z))).add (hρ.mul hu)
    have hderiv : deriv (fun τ ↦ s.energyDensity x z τ) t =
        (1 / 2 : ℝ) * partialT s.ρ x z t *
          (s.v x z t 0 * s.v x z t 0 + s.v x z t 1 * s.v x z t 1) +
        (1 / 2 : ℝ) * s.ρ x z t *
          (partialT (fun a b τ ↦ s.v a b τ 0) x z t * s.v x z t 0 +
           s.v x z t 0 * partialT (fun a b τ ↦ s.v a b τ 0) x z t +
           (partialT (fun a b τ ↦ s.v a b τ 1) x z t * s.v x z t 1 +
            s.v x z t 1 * partialT (fun a b τ ↦ s.v a b τ 1) x z t)) +
        partialT s.ρ x z t * s.Φ x z +
        (partialT s.ρ x z t * s.u x z t + s.ρ x z t * partialT s.u x z t) := by
      have hfn : (fun τ ↦ s.energyDensity x z τ) =
          (((fun y ↦ 1 / 2 * s.ρ x z y) *
              (((fun τ ↦ s.v x z τ 0) * fun τ ↦ s.v x z τ 0) +
                (fun τ ↦ s.v x z τ 1) * fun τ ↦ s.v x z τ 1) +
            fun y ↦ s.ρ x z y * s.Φ x z) +
          (fun τ ↦ s.ρ x z τ) * fun τ ↦ s.u x z τ) := by
        ext τ
        simp [MoistEulerState.energyDensity]
      rw [hfn, hcomp.deriv]
      simp only [Pi.add_apply, Pi.mul_apply, partialT]
    change partialT s.energyDensity x z t = _ at hderiv
    rw [hderiv]
    ring
  change _ = partialT s.energyDensity x z t
  rw [he, hthermo.partialT_u_eq x z t hxΩ htI,
    partialT_mul_eq hs.ρ_contDiff hs.η_contDiff x z t,
    partialT_mul_eq hs.ρ_contDiff hs.qw_contDiff x z t, dotProduct_fin2]
  simp only [MoistEulerState.massFlux, MoistEulerState.bernoulliG, MoistEulerState.enthalpy,
    Pi.smul_apply, smul_eq_mul, partialTVec_apply_zero, partialTVec_apply_one, dotProduct_fin2]
  field_simp [hρne]
  ring

/-- Pointwise flux-divergence conservation law `∂_t e = -∇ · ((G + η T + q_w μ_w) F)` for any
skew-symmetric solution. -/
theorem partialT_energyDensity_eq_neg_div2D {s : MoistEulerState} (hs : IsSmoothMoistState s)
    {Ω : Set (ℝ × ℝ)} {I : Set ℝ}
    (hthermo : IsThermodynamicallyConsistent s Ω I)
    (hsol : IsSkewSymmetricEulerSolution s Ω I)
    {x z t : ℝ} (hxΩ : (x, z) ∈ Ω) (htI : t ∈ I) :
    partialT s.energyDensity x z t =
      -div2D (fun a b ↦ s.energyFluxPotential a b t • s.massFlux a b t) x z := by
  have hd := (hasDerivAt_energyDensity hs hthermo hxΩ htI).deriv
  change partialT s.energyDensity x z t = _ at hd
  have hvt : partialTVec s.v x z t =
      -(rotationalTerm2D (s.vorticity x z t) (s.v x z t) +
        grad2D (fun a b ↦ s.bernoulliG a b t) x z +
        s.η x z t • grad2D (fun a b ↦ s.T a b t) x z +
        s.qw x z t • grad2D (fun a b ↦ s.μw a b t) x z) := by
    have hv := hsol.vel_eq x z t hxΩ htI
    funext i
    have hvi := congr_fun hv i
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hvi ⊢
    linarith
  have hρt : partialT s.ρ x z t = -div2D (fun a b ↦ s.massFlux a b t) x z :=
    eq_neg_of_add_eq_zero_left (hsol.density_eq x z t hxΩ htI)
  have hρηt : partialT (fun a b τ ↦ s.ρ a b τ * s.η a b τ) x z t =
      -div2D (fun a b ↦ s.η a b t • s.massFlux a b t) x z :=
    eq_neg_of_add_eq_zero_left (hsol.entropy_eq x z t hxΩ htI)
  have hrqwt : partialT (fun a b τ ↦ s.ρ a b τ * s.qw a b τ) x z t =
      -div2D (fun a b ↦ s.qw a b t • s.massFlux a b t) x z :=
    eq_neg_of_add_eq_zero_left (hsol.water_eq x z t hxΩ htI)
  have hG := contDiff_spaceSlice hs.bernoulliG_contDiff t
  have hη := contDiff_spaceSlice hs.η_contDiff t
  have hT := contDiff_spaceSlice hs.T_contDiff t
  have hqw := contDiff_spaceSlice hs.qw_contDiff t
  have hμw := contDiff_spaceSlice hs.μw_contDiff t
  have hF₀ := (contDiff_spaceSlice hs.ρ_contDiff t).mul (contDiff_spaceSlice hs.v₀_contDiff t)
  have hF₁ := (contDiff_spaceSlice hs.ρ_contDiff t).mul (contDiff_spaceSlice hs.v₁_contDiff t)
  have hdivG := div2D_smul_eq (fun a b ↦ s.bernoulliG a b t) (fun a b ↦ s.massFlux a b t) x z
    (differentiableAt_x hG x z) (differentiableAt_z hG x z)
    (differentiableAt_x hF₀ x z) (differentiableAt_z hF₁ x z)
  have hdivT := div2D_smul_eq (fun a b ↦ s.T a b t) (fun a b ↦ s.η a b t • s.massFlux a b t) x z
    (differentiableAt_x hT x z) (differentiableAt_z hT x z)
    (differentiableAt_x (hη.mul hF₀) x z) (differentiableAt_z (hη.mul hF₁) x z)
  have hdivμ := div2D_smul_eq (fun a b ↦ s.μw a b t) (fun a b ↦ s.qw a b t • s.massFlux a b t) x z
    (differentiableAt_x hμw x z) (differentiableAt_z hμw x z)
    (differentiableAt_x (hqw.mul hF₀) x z) (differentiableAt_z (hqw.mul hF₁) x z)
  have hdiv_sum : div2D (fun a b ↦ s.energyFluxPotential a b t • s.massFlux a b t) x z =
      div2D (fun a b ↦ s.bernoulliG a b t • s.massFlux a b t) x z +
      div2D (fun a b ↦ s.T a b t • (s.η a b t • s.massFlux a b t)) x z +
      div2D (fun a b ↦ s.μw a b t • (s.qw a b t • s.massFlux a b t)) x z := by
    have heq : (fun a b ↦ s.energyFluxPotential a b t • s.massFlux a b t) =
        fun a b ↦ (s.bernoulliG a b t • s.massFlux a b t +
          s.T a b t • (s.η a b t • s.massFlux a b t)) +
          s.μw a b t • (s.qw a b t • s.massFlux a b t) := by
      ext a b i
      simp only [MoistEulerState.energyFluxPotential, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq,
      div2D_add _ _ x z
        (differentiableAt_x ((hG.mul hF₀).add (hT.mul (hη.mul hF₀))) x z)
        (differentiableAt_x (hμw.mul (hqw.mul hF₀)) x z)
        (differentiableAt_z ((hG.mul hF₁).add (hT.mul (hη.mul hF₁))) x z)
        (differentiableAt_z (hμw.mul (hqw.mul hF₁)) x z),
      div2D_add _ _ x z
        (differentiableAt_x (hG.mul hF₀) x z)
        (differentiableAt_x (hT.mul (hη.mul hF₀)) x z)
        (differentiableAt_z (hG.mul hF₁) x z)
        (differentiableAt_z (hT.mul (hη.mul hF₁)) x z)]
  have hrot := dotProduct_rotationalTerm2D_self (s.ρ x z t) (s.vorticity x z t) (s.v x z t)
  change s.massFlux x z t ⬝ᵥ rotationalTerm2D (s.vorticity x z t) (s.v x z t) = 0 at hrot
  rw [hd, hvt, hρt, hρηt, hrqwt, hdiv_sum, hdivG, hdivT, hdivμ]
  simp only [dotProduct_fin2, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hrot ⊢
  linarith

/-- Pointwise time derivative of a tracer variance density `(1/2) ρ γ²`. -/
theorem hasDerivAt_tracerVarianceDensity {ρ γ : ℝ × ℝ × ℝ → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hγ : ContDiff ℝ 1 γ) (x z t : ℝ) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ρ (x, z, τ) * (γ (x, z, τ)) ^ 2)
      (γ (x, z, t) * partialT (fun a b τ ↦ ρ (a, b, τ) * γ (a, b, τ)) x z t -
        (1 / 2 : ℝ) * (γ (x, z, t)) ^ 2 * partialT (fun a b τ ↦ ρ (a, b, τ)) x z t) t := by
  have hργ2 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * ρ q * (γ q) ^ 2) :=
    (contDiff_const.mul hρ).mul (hγ.pow 2)
  have hd := (differentiableAt_t hργ2 x z t).hasDerivAt
  convert hd using 1
  have hρt := (differentiableAt_t hρ x z t).hasDerivAt
  have hγt := (differentiableAt_t hγ x z t).hasDerivAt
  have hcomp := (hρt.const_mul (1 / 2 : ℝ)).mul (hγt.mul hγt)
  have hderiv : deriv (fun τ ↦ (1 / 2 : ℝ) * ρ (x, z, τ) * (γ (x, z, τ)) ^ 2) t =
      (1 / 2 : ℝ) * partialT (fun a b τ ↦ ρ (a, b, τ)) x z t * (γ (x, z, t) * γ (x, z, t)) +
      (1 / 2 : ℝ) * ρ (x, z, t) * (partialT (fun a b τ ↦ γ (a, b, τ)) x z t * γ (x, z, t) +
        γ (x, z, t) * partialT (fun a b τ ↦ γ (a, b, τ)) x z t) := by
    have hfn : (fun τ ↦ (1 / 2 : ℝ) * ρ (x, z, τ) * (γ (x, z, τ)) ^ 2) =
        ((fun y ↦ 1 / 2 * ρ (x, z, y)) * ((fun τ ↦ γ (x, z, τ)) * fun τ ↦ γ (x, z, τ))) := by
      ext τ
      simp only [Pi.mul_apply]
      ring
    rw [hfn, hcomp.deriv]
    simp only [Pi.mul_apply, partialT]
  change partialT (fun a b τ ↦ (1 / 2 : ℝ) * ρ (a, b, τ) * (γ (a, b, τ)) ^ 2) x z t = _ at hderiv
  change _ = partialT (fun a b τ ↦ (1 / 2 : ℝ) * ρ (a, b, τ) * (γ (a, b, τ)) ^ 2) x z t
  rw [hderiv, partialT_mul_eq hρ hγ x z t]
  ring

/-- Pointwise flux-divergence conservation law `∂_t ((1/2) ρ γ²) = -∇ · ((1/2) γ² F)` for any
advected scalar tracer `γ`. -/
theorem partialT_tracerVarianceDensity_eq_neg_div2D
    {ρ γ F₀ F₁ : ℝ × ℝ × ℝ → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hγ : ContDiff ℝ 1 γ)
    (hF₀ : ContDiff ℝ 1 F₀) (hF₁ : ContDiff ℝ 1 F₁)
    {x z t : ℝ}
    (hden : partialT (fun a b τ ↦ ρ (a, b, τ)) x z t +
      div2D (fun a b ↦ ![F₀ (a, b, t), F₁ (a, b, t)]) x z = 0)
    (htr : partialT (fun a b τ ↦ ρ (a, b, τ) * γ (a, b, τ)) x z t +
      div2D (fun a b ↦ γ (a, b, t) • ![F₀ (a, b, t), F₁ (a, b, t)]) x z = 0) :
    partialT (fun a b τ ↦ (1 / 2 : ℝ) * ρ (a, b, τ) * (γ (a, b, τ)) ^ 2) x z t =
      -div2D (fun a b ↦ ((1 / 2 : ℝ) * (γ (a, b, t)) ^ 2) •
        ![F₀ (a, b, t), F₁ (a, b, t)]) x z := by
  have hd := (hasDerivAt_tracerVarianceDensity hρ hγ x z t).deriv
  change partialT (fun a b τ ↦ (1 / 2 : ℝ) * ρ (a, b, τ) * (γ (a, b, τ)) ^ 2) x z t = _ at hd
  have hγs := contDiff_spaceSlice hγ t
  have hF₀s := contDiff_spaceSlice hF₀ t
  have hF₁s := contDiff_spaceSlice hF₁ t
  have hdiv1 := div2D_smul_eq (fun a b ↦ γ (a, b, t))
    (fun a b ↦ ![F₀ (a, b, t), F₁ (a, b, t)]) x z
    (differentiableAt_x hγs x z) (differentiableAt_z hγs x z)
    (differentiableAt_x hF₀s x z) (differentiableAt_z hF₁s x z)
  have hdiv2 := div2D_smul_eq (fun a b ↦ (1 / 2 : ℝ) * (γ (a, b, t)) ^ 2)
    (fun a b ↦ ![F₀ (a, b, t), F₁ (a, b, t)]) x z
    (differentiableAt_x (contDiff_const.mul (hγs.pow 2)) x z)
    (differentiableAt_z (contDiff_const.mul (hγs.pow 2)) x z)
    (differentiableAt_x hF₀s x z) (differentiableAt_z hF₁s x z)
  have hgrad2 : grad2D (fun a b ↦ (1 / 2 : ℝ) * (γ (a, b, t)) ^ 2) x z =
      γ (x, z, t) • grad2D (fun a b ↦ γ (a, b, t)) x z := by
    funext i
    match i with
    | 0 =>
      have hγx : DifferentiableAt ℝ (fun a ↦ γ (a, z, t)) x := differentiableAt_x hγs x z
      have heq : (fun a ↦ (1 / 2 : ℝ) * (γ (a, z, t)) ^ 2) =
          fun a ↦ (1 / 2 : ℝ) * (γ (a, z, t) * γ (a, z, t)) := by ext a; ring
      simp only [grad2D_apply_zero, partialX, Pi.smul_apply, smul_eq_mul, heq]
      rw [deriv_fun_mul (c := fun _ : ℝ ↦ (1 / 2 : ℝ))
        (d := fun a ↦ γ (a, z, t) * γ (a, z, t)) (differentiableAt_const _) (hγx.mul hγx),
        deriv_fun_mul hγx hγx]
      simp only [deriv_const']; ring
    | 1 =>
      have hγz : DifferentiableAt ℝ (fun b ↦ γ (x, b, t)) z := differentiableAt_z hγs x z
      have heq : (fun b ↦ (1 / 2 : ℝ) * (γ (x, b, t)) ^ 2) =
          fun b ↦ (1 / 2 : ℝ) * (γ (x, b, t) * γ (x, b, t)) := by ext b; ring
      simp only [grad2D_apply_one, partialZ, Pi.smul_apply, smul_eq_mul, heq]
      rw [deriv_fun_mul (c := fun _ : ℝ ↦ (1 / 2 : ℝ))
        (d := fun b ↦ γ (x, b, t) * γ (x, b, t)) (differentiableAt_const _) (hγz.mul hγz),
        deriv_fun_mul hγz hγz]
      simp only [deriv_const']; ring
  rw [hd, eq_neg_of_add_eq_zero_left hden, eq_neg_of_add_eq_zero_left htr, hdiv1, hdiv2, hgrad2]
  simp only [dotProduct_fin2, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### 6. Divergence Theorem on `[xL, xR] × [zB, zT]` & Conservation Theorems -/

/-- Two-dimensional divergence integral on `rectDomain xL xR zB zT` vanishes for any `C¹` vector
field `J = (J₀, J₁)` that is periodic in `x` (`J₀(xL, z) = J₀(xR, z)`) and has zero normal
component on the horizontal walls (`J₁(x, zB) = J₁(x, zT) = 0`). -/
theorem integral_div2D_rectDomain_eq_zero {J₀ J₁ : ℝ × ℝ → ℝ}
    (hJ₀ : ContDiff ℝ 1 J₀) (hJ₁ : ContDiff ℝ 1 J₁)
    {xL xR zB zT : ℝ} (hx : xL < xR) (hz : zB < zT)
    (hper : ∀ z ∈ Icc zB zT, J₀ (xL, z) = J₀ (xR, z))
    (hbot : ∀ x ∈ Icc xL xR, J₁ (x, zB) = 0)
    (htop : ∀ x ∈ Icc xL xR, J₁ (x, zT) = 0) :
    (∫ p in rectDomain xL xR zB zT, div2D (fun a b ↦ ![J₀ (a, b), J₁ (a, b)]) p.1 p.2) = 0 := by
  obtain ⟨f', hf', hfx, _, hcfx, _⟩ := hasFDerivAt_of_contDiff2D hJ₀
  obtain ⟨g', hg', _, hgz, _, hcgz⟩ := hasFDerivAt_of_contDiff2D hJ₁
  have hdiv_eq : (fun p : ℝ × ℝ ↦ div2D (fun a b ↦ ![J₀ (a, b), J₁ (a, b)]) p.1 p.2) =
      fun p : ℝ × ℝ ↦ f' p (1, 0) + g' p (0, 1) := by
    ext p; simp only [div2D_apply, hfx, hgz]; rfl
  rw [rectDomain, hdiv_eq,
    MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_of_le
      J₀ J₁ f' g' (xL, zB) (xR, zT) ⟨le_of_lt hx, le_of_lt hz⟩
      hJ₀.continuous.continuousOn hJ₁.continuous.continuousOn
      (fun p _ ↦ hf' p) (fun p _ ↦ hg' p) (hcfx.add hcgz).integrableOn_Icc]
  have hb_top : (∫ x in xL..xR, J₁ (x, zT)) = 0 := by
    have hc : Set.EqOn (fun x ↦ J₁ (x, zT)) (fun _ ↦ (0 : ℝ)) (uIcc xL xR) := by
      intro x hxm; rw [uIcc_of_le (le_of_lt hx)] at hxm; exact htop x hxm
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
  have hb_bot : (∫ x in xL..xR, J₁ (x, zB)) = 0 := by
    have hc : Set.EqOn (fun x ↦ J₁ (x, zB)) (fun _ ↦ (0 : ℝ)) (uIcc xL xR) := by
      intro x hxm; rw [uIcc_of_le (le_of_lt hx)] at hxm; exact hbot x hxm
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
  have hb_side : (∫ z in zB..zT, J₀ (xR, z)) = ∫ z in zB..zT, J₀ (xL, z) := by
    apply intervalIntegral.integral_congr
    intro z hzm; rw [uIcc_of_le (le_of_lt hz)] at hzm; exact (hper z hzm).symm
  rw [hb_top, hb_bot, hb_side]
  ring

/-- Total energy `ℰ(t) = ∫_Ω e dΩ` on `rectDomain xL xR zB zT`. -/
noncomputable def totalEnergy (s : MoistEulerState) (xL xR zB zT t : ℝ) : ℝ :=
  ∫ p in rectDomain xL xR zB zT, s.energyDensity p.1 p.2 t

/-- Total entropy variance `𝒴(t) = ∫_Ω (1/2) ρ η² dΩ` on `rectDomain xL xR zB zT`. -/
noncomputable def totalEntropyVariance (s : MoistEulerState) (xL xR zB zT t : ℝ) : ℝ :=
  ∫ p in rectDomain xL xR zB zT, s.entropyVarianceDensity p.1 p.2 t

/-- Total water variance `𝒵(t) = ∫_Ω (1/2) ρ q_w² dΩ` on `rectDomain xL xR zB zT`. -/
noncomputable def totalWaterVariance (s : MoistEulerState) (xL xR zB zT t : ℝ) : ℝ :=
  ∫ p in rectDomain xL xR zB zT, s.waterVarianceDensity p.1 p.2 t

/-- Differentiation under the integral sign on the compact domain `rectDomain xL xR zB zT` for any
`C¹` space-time density `φ(x, z, t)`. -/
theorem hasDerivAt_integral_rectDomain {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (xL xR zB zT t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ p in rectDomain xL xR zB zT, φ (p.1, p.2, τ))
      (∫ p in rectDomain xL xR zB zT, partialT (fun a b τ ↦ φ (a, b, τ)) p.1 p.2 t) t := by
  let Ω := rectDomain xL xR zB zT
  let K : Set (ℝ × ℝ × ℝ) := Icc xL xR ×ˢ (Icc zB zT ×ˢ Icc (t - 1) (t + 1))
  have hΩ_compact : IsCompact Ω := isCompact_Icc
  have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcont_dt :
      Continuous (fun q : ℝ × ℝ × ℝ ↦ partialT (fun a b τ ↦ φ (a, b, τ)) q.1 q.2.1 q.2.2) :=
    continuous_partialT hφ
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hcont_dt.continuousOn
  let M : ℝ := max C 0
  have h_bound : ∀ᵐ p ∂(volume.restrict Ω),
      ∀ τ ∈ Ioo (t - 1) (t + 1), ‖partialT (fun a b s ↦ φ (a, b, s)) p.1 p.2 τ‖ ≤ M := by
    dsimp only [Ω, rectDomain]
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun p hp τ hτ ↦ ?_
    exact (hC (p.1, (p.2, τ)) ⟨⟨hp.1.1, hp.2.1⟩, ⟨⟨hp.1.2, hp.2.2⟩, Ioo_subset_Icc_self hτ⟩⟩).trans
      (le_max_left C 0)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun τ ↦
      (contDiff_spaceSlice hφ τ).continuous.aestronglyMeasurable)
    (contDiff_spaceSlice hφ t).continuous.integrableOn_Icc
    (hcont_dt.comp (Continuous.prodMk continuous_fst
      (Continuous.prodMk continuous_snd continuous_const))).aestronglyMeasurable
    h_bound
    (integrableOn_const (hs := hΩ_compact.measure_lt_top.ne))
    (Filter.Eventually.of_forall fun p τ _ ↦
      (differentiableAt_t hφ p.1 p.2 τ).hasDerivAt)).2

/-- Conservation of total energy for skew-symmetric solutions on `[xL, xR] × [zB, zT]`:
`dℰ/dt = 0` for all `t ≥ 0`. -/
theorem hasDerivAt_totalEnergy_eq_zero {s : MoistEulerState} (hs : IsSmoothMoistState s)
    {xL xR zB zT : ℝ} (hx : xL < xR) (hz : zB < zT)
    (hthermo : IsThermodynamicallyConsistent s (rectDomain xL xR zB zT) (Ici 0))
    (hsol : IsSkewSymmetricEulerSolution s (rectDomain xL xR zB zT) (Ici 0))
    (hbc : IsPeriodicHorizontalNoFluxVertical s xL xR zB zT (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (totalEnergy s xL xR zB zT) 0 t := by
  have hd := hasDerivAt_integral_rectDomain hs.energyDensity_contDiff xL xR zB zT t
  have hint_zero : (∫ p in rectDomain xL xR zB zT, partialT s.energyDensity p.1 p.2 t) = 0 := by
    let J₀ : ℝ × ℝ → ℝ := fun p ↦ (s.energyFluxPotential p.1 p.2 t • s.massFlux p.1 p.2 t) 0
    let J₁ : ℝ × ℝ → ℝ := fun p ↦ (s.energyFluxPotential p.1 p.2 t • s.massFlux p.1 p.2 t) 1
    have hcongr : Set.EqOn (fun p : ℝ × ℝ ↦ partialT s.energyDensity p.1 p.2 t)
        (fun p : ℝ × ℝ ↦ -div2D (fun a b ↦ ![J₀ (a, b), J₁ (a, b)]) p.1 p.2)
        (rectDomain xL xR zB zT) := by
      intro p hp
      have heq : (fun a b ↦ ![J₀ (a, b), J₁ (a, b)]) =
          fun a b ↦ s.energyFluxPotential a b t • s.massFlux a b t := by
        ext a b i; match i with | 0 => rfl | 1 => rfl
      rw [heq]
      exact partialT_energyDensity_eq_neg_div2D hs hthermo hsol hp ht
    have hmeas : MeasurableSet (rectDomain xL xR zB zT) := measurableSet_Icc
    rw [setIntegral_congr_fun hmeas hcongr, integral_neg]
    have hpot : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ s.energyFluxPotential p.1 p.2 t) :=
      (contDiff_spaceSlice hs.bernoulliG_contDiff t).add
        ((contDiff_spaceSlice hs.η_contDiff t).mul (contDiff_spaceSlice hs.T_contDiff t)) |>.add
        ((contDiff_spaceSlice hs.qw_contDiff t).mul (contDiff_spaceSlice hs.μw_contDiff t))
    have hper : ∀ z ∈ Icc zB zT, J₀ (xL, z) = J₀ (xR, z) := by
      intro z hzm
      simp only [J₀, MoistEulerState.energyFluxPotential, MoistEulerState.bernoulliG,
        MoistEulerState.enthalpy, MoistEulerState.massFlux, Pi.smul_apply, smul_eq_mul,
        hbc.v_periodic z hzm t ht, hbc.ρ_periodic z hzm t ht, hbc.η_periodic z hzm t ht,
        hbc.qw_periodic z hzm t ht, hbc.p_periodic z hzm t ht, hbc.u_periodic z hzm t ht,
        hbc.T_periodic z hzm t ht, hbc.μw_periodic z hzm t ht, hbc.Φ_periodic z hzm]
    have hbot : ∀ x ∈ Icc xL xR, J₁ (x, zB) = 0 := by
      intro x hxm
      simp only [J₁, Pi.smul_apply, smul_eq_mul, hbc.noFlux_bottom x hxm t ht, mul_zero]
    have htop : ∀ x ∈ Icc xL xR, J₁ (x, zT) = 0 := by
      intro x hxm
      simp only [J₁, Pi.smul_apply, smul_eq_mul, hbc.noFlux_top x hxm t ht, mul_zero]
    have hint0 := integral_div2D_rectDomain_eq_zero (J₀ := J₀) (J₁ := J₁)
      (hpot.mul ((contDiff_spaceSlice hs.ρ_contDiff t).mul (contDiff_spaceSlice hs.v₀_contDiff t)))
      (hpot.mul ((contDiff_spaceSlice hs.ρ_contDiff t).mul (contDiff_spaceSlice hs.v₁_contDiff t)))
      hx hz hper hbot htop
    rw [hint0, neg_zero]
  change HasDerivAt (fun τ ↦ ∫ p in rectDomain xL xR zB zT, s.energyDensity p.1 p.2 τ) 0 t
  simpa only [hint_zero] using hd

/-- Conservation of total energy for pressure-gradient solutions on `[xL, xR] × [zB, zT]`. -/
theorem hasDerivAt_totalEnergy_eq_zero_of_pressureGrad
    {s : MoistEulerState} (hs : IsSmoothMoistState s)
    {xL xR zB zT : ℝ} (hx : xL < xR) (hz : zB < zT)
    (hthermo : IsThermodynamicallyConsistent s (rectDomain xL xR zB zT) (Ici 0))
    (hsol : IsPressureGradEulerSolution s (rectDomain xL xR zB zT) (Ici 0))
    (hbc : IsPeriodicHorizontalNoFluxVertical s xL xR zB zT (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (totalEnergy s xL xR zB zT) 0 t :=
  hasDerivAt_totalEnergy_eq_zero hs hx hz hthermo
    ((isPressureGradEulerSolution_iff_isSkewSymmetricEulerSolution hs hthermo).mp hsol) hbc ht

/-- Conservation of total energy for split-form skew-symmetric solutions on
`[xL, xR] × [zB, zT]`. -/
theorem hasDerivAt_totalEnergy_eq_zero_of_splitSkew
    {s : MoistEulerState} (hs : IsSmoothMoistState s)
    {xL xR zB zT : ℝ} (hx : xL < xR) (hz : zB < zT)
    (hthermo : IsThermodynamicallyConsistent s (rectDomain xL xR zB zT) (Ici 0))
    (hsol : IsSplitSkewEulerSolution s (rectDomain xL xR zB zT) (Ici 0))
    (hbc : IsPeriodicHorizontalNoFluxVertical s xL xR zB zT (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (totalEnergy s xL xR zB zT) 0 t :=
  hasDerivAt_totalEnergy_eq_zero hs hx hz hthermo
    ((isSkewSymmetricEulerSolution_iff_isSplitSkewEulerSolution hs _ _).mpr hsol) hbc ht

/-- Constancy of total energy `ℰ(t) = ℰ(0)` for all `t ≥ 0`. -/
theorem totalEnergy_eq_of_nonneg {s : MoistEulerState} (hs : IsSmoothMoistState s)
    {xL xR zB zT : ℝ} (hx : xL < xR) (hz : zB < zT)
    (hthermo : IsThermodynamicallyConsistent s (rectDomain xL xR zB zT) (Ici 0))
    (hsol : IsSkewSymmetricEulerSolution s (rectDomain xL xR zB zT) (Ici 0))
    (hbc : IsPeriodicHorizontalNoFluxVertical s xL xR zB zT (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy s xL xR zB zT t = totalEnergy s xL xR zB zT 0 := by
  have hnorm : ‖totalEnergy s xL xR zB zT t - totalEnergy s xL xR zB zT 0‖ ≤ 0 * ‖t - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (hasDerivAt_totalEnergy_eq_zero hs hx hz hthermo hsol hbc hτ).hasDerivWithinAt)
      (fun _ _ ↦ by simp) (convex_Ici (0 : ℝ)) (le_refl 0) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm

/-- General conservation of tracer variance `d/dt ∫_Ω (1/2) ρ γ² dΩ = 0` for any `C¹` periodic
tracer `γ` satisfying the continuity and conservative tracer advection equations. -/
theorem hasDerivAt_totalTracerVariance_eq_zero {s : MoistEulerState} (hs : IsSmoothMoistState s)
    {γ : ℝ → ℝ → ℝ → ℝ} (hγ : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ γ q.1 q.2.1 q.2.2))
    {xL xR zB zT : ℝ} (hx : xL < xR) (hz : zB < zT)
    (hden : ∀ x z t, (x, z) ∈ rectDomain xL xR zB zT → t ∈ Ici (0 : ℝ) →
      partialT s.ρ x z t + div2D (fun a b ↦ s.massFlux a b t) x z = 0)
    (htr : ∀ x z t, (x, z) ∈ rectDomain xL xR zB zT → t ∈ Ici (0 : ℝ) →
      partialT (fun a b τ ↦ s.ρ a b τ * γ a b τ) x z t +
        div2D (fun a b ↦ γ a b t • s.massFlux a b t) x z = 0)
    (hγ_per : ∀ z ∈ Icc zB zT, ∀ t ∈ Ici (0 : ℝ), γ xL z t = γ xR z t)
    (hbc : IsPeriodicHorizontalNoFluxVertical s xL xR zB zT (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun τ ↦ ∫ p in rectDomain xL xR zB zT,
      (1 / 2 : ℝ) * s.ρ p.1 p.2 τ * (γ p.1 p.2 τ) ^ 2) 0 t := by
  have hd := hasDerivAt_integral_rectDomain (hs.tracerVarianceDensity_contDiff hγ) xL xR zB zT t
  have hint_zero : (∫ p in rectDomain xL xR zB zT,
      partialT (fun a b τ ↦ (1 / 2 : ℝ) * s.ρ a b τ * (γ a b τ) ^ 2) p.1 p.2 t) = 0 := by
    let J₀ : ℝ × ℝ → ℝ := fun p ↦ (((1 / 2 : ℝ) * (γ p.1 p.2 t) ^ 2) • s.massFlux p.1 p.2 t) 0
    let J₁ : ℝ × ℝ → ℝ := fun p ↦ (((1 / 2 : ℝ) * (γ p.1 p.2 t) ^ 2) • s.massFlux p.1 p.2 t) 1
    have hcongr : Set.EqOn
        (fun p : ℝ × ℝ ↦ partialT (fun a b τ ↦ (1 / 2 : ℝ) * s.ρ a b τ * (γ a b τ) ^ 2) p.1 p.2 t)
        (fun p : ℝ × ℝ ↦ -div2D (fun a b ↦ ![J₀ (a, b), J₁ (a, b)]) p.1 p.2)
        (rectDomain xL xR zB zT) := by
      intro p hp
      have heq : (fun a b ↦ ![J₀ (a, b), J₁ (a, b)]) =
          fun a b ↦ ((1 / 2 : ℝ) * (γ a b t) ^ 2) • s.massFlux a b t := by
        ext a b i; match i with | 0 => rfl | 1 => rfl
      rw [heq]
      refine partialT_tracerVarianceDensity_eq_neg_div2D hs.ρ_contDiff hγ
        (hs.ρ_contDiff.mul hs.v₀_contDiff) (hs.ρ_contDiff.mul hs.v₁_contDiff) ?_ ?_
      · exact hden p.1 p.2 t hp ht
      · exact htr p.1 p.2 t hp ht
    have hmeas : MeasurableSet (rectDomain xL xR zB zT) := measurableSet_Icc
    rw [setIntegral_congr_fun hmeas hcongr, integral_neg]
    have hsq : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * (γ p.1 p.2 t) ^ 2) :=
      contDiff_const.mul ((contDiff_spaceSlice hγ t).pow 2)
    have hper : ∀ z ∈ Icc zB zT, J₀ (xL, z) = J₀ (xR, z) := by
      intro z hzm
      simp only [J₀, MoistEulerState.massFlux, Pi.smul_apply, smul_eq_mul,
        hγ_per z hzm t ht, hbc.ρ_periodic z hzm t ht, hbc.v_periodic z hzm t ht]
    have hbot : ∀ x ∈ Icc xL xR, J₁ (x, zB) = 0 := by
      intro x hxm
      simp only [J₁, Pi.smul_apply, smul_eq_mul, hbc.noFlux_bottom x hxm t ht, mul_zero]
    have htop : ∀ x ∈ Icc xL xR, J₁ (x, zT) = 0 := by
      intro x hxm
      simp only [J₁, Pi.smul_apply, smul_eq_mul, hbc.noFlux_top x hxm t ht, mul_zero]
    have hint0 := integral_div2D_rectDomain_eq_zero (J₀ := J₀) (J₁ := J₁)
      (hsq.mul ((contDiff_spaceSlice hs.ρ_contDiff t).mul (contDiff_spaceSlice hs.v₀_contDiff t)))
      (hsq.mul ((contDiff_spaceSlice hs.ρ_contDiff t).mul (contDiff_spaceSlice hs.v₁_contDiff t)))
      hx hz hper hbot htop
    rw [hint0, neg_zero]
  simpa only [hint_zero] using hd

/-- Conservation of total entropy variance `d𝒴/dt = 0` for all `t ≥ 0`. -/
theorem hasDerivAt_totalEntropyVariance_eq_zero {s : MoistEulerState} (hs : IsSmoothMoistState s)
    {xL xR zB zT : ℝ} (hx : xL < xR) (hz : zB < zT)
    (hsol : IsSkewSymmetricEulerSolution s (rectDomain xL xR zB zT) (Ici 0))
    (hbc : IsPeriodicHorizontalNoFluxVertical s xL xR zB zT (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (totalEntropyVariance s xL xR zB zT) 0 t :=
  hasDerivAt_totalTracerVariance_eq_zero hs hs.η_contDiff hx hz
    hsol.density_eq hsol.entropy_eq hbc.η_periodic hbc ht

/-- Conservation of total water variance `d𝒵/dt = 0` for all `t ≥ 0`. -/
theorem hasDerivAt_totalWaterVariance_eq_zero {s : MoistEulerState} (hs : IsSmoothMoistState s)
    {xL xR zB zT : ℝ} (hx : xL < xR) (hz : zB < zT)
    (hsol : IsSkewSymmetricEulerSolution s (rectDomain xL xR zB zT) (Ici 0))
    (hbc : IsPeriodicHorizontalNoFluxVertical s xL xR zB zT (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (totalWaterVariance s xL xR zB zT) 0 t :=
  hasDerivAt_totalTracerVariance_eq_zero hs hs.qw_contDiff hx hz
    hsol.density_eq hsol.water_eq hbc.qw_periodic hbc ht

/-! ### 7. Non-Vacuity Witness: Steady Zonal-Hydrostatic Flow on `[0, 1] × [0, 1]` -/

/-- Nontrivial steady zonal-hydrostatic moist Euler state on `[0, 1] × [0, 1]` with horizontal
velocity `v = (2, 0)`, Coriolis parameter `f = 1`, gravitational potential `Φ(x, z) = 10 z`,
and hydrostatic-geostrophic pressure `p(x, z, t) = 20 - 12 z`. -/
noncomputable def hydrostaticZonalState : MoistEulerState where
  v _ _ _ := ![(2 : ℝ), 0]
  ρ _ _ _ := 1
  η _ _ _ := 1
  qw _ _ _ := (1 / 50 : ℝ)
  p _ z _ := 20 - 12 * z
  u _ _ _ := 50
  T _ _ _ := 300
  μw _ _ _ := -10
  f _ _ := 1
  Φ _ z := 10 * z

/-- The steady zonal-hydrostatic state satisfies all regularity, thermodynamic, PDE, and
boundary hypotheses of the continuous energy and tracer-variance conservation theorems on
`[0, 1] × [0, 1]`, with nonzero mass flux `F = (2, 0)` and vertically stratified pressure. -/
theorem hydrostaticZonalState_conserves_energy_and_variances :
    IsSmoothMoistState hydrostaticZonalState ∧
    IsThermodynamicallyConsistent hydrostaticZonalState (rectDomain 0 1 0 1) (Ici 0) ∧
    IsPressureGradEulerSolution hydrostaticZonalState (rectDomain 0 1 0 1) (Ici 0) ∧
    IsSkewSymmetricEulerSolution hydrostaticZonalState (rectDomain 0 1 0 1) (Ici 0) ∧
    IsSplitSkewEulerSolution hydrostaticZonalState (rectDomain 0 1 0 1) (Ici 0) ∧
    IsPeriodicHorizontalNoFluxVertical hydrostaticZonalState 0 1 0 1 (Ici 0) ∧
    (∀ x z t, hydrostaticZonalState.massFlux x z t = ![(2 : ℝ), 0]) ∧
    (∀ x t, hydrostaticZonalState.p x 0 t ≠ hydrostaticZonalState.p x 1 t) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (totalEnergy hydrostaticZonalState 0 1 0 1) 0 t ∧
      HasDerivAt (totalEntropyVariance hydrostaticZonalState 0 1 0 1) 0 t ∧
      HasDerivAt (totalWaterVariance hydrostaticZonalState 0 1 0 1) 0 t) := by
  have hsmooth : IsSmoothMoistState hydrostaticZonalState :=
    { v₀_contDiff := contDiff_const
      v₁_contDiff := contDiff_const
      ρ_contDiff := contDiff_const
      η_contDiff := contDiff_const
      qw_contDiff := contDiff_const
      p_contDiff := contDiff_const.sub (contDiff_const.mul (contDiff_fst.comp contDiff_snd))
      u_contDiff := contDiff_const
      T_contDiff := contDiff_const
      μw_contDiff := contDiff_const
      f_contDiff := contDiff_const
      Φ_contDiff := contDiff_const.mul contDiff_snd
      ρ_pos := fun _ _ _ ↦ zero_lt_one }
  have hgrad_const : ∀ (c : ℝ) (x z : ℝ), grad2D (fun _ _ ↦ c) x z = 0 := by
    intro c x z; funext i
    match i with
    | 0 => simp [grad2D, partialX]
    | 1 => simp [grad2D, partialZ]
  have hthermo : IsThermodynamicallyConsistent hydrostaticZonalState (rectDomain 0 1 0 1) (Ici 0) :=
    { grad_u_eq := fun x z _ _ _ ↦ by
        simp only [hydrostaticZonalState, hgrad_const, smul_zero, add_zero]
      partialT_u_eq := fun _ _ _ _ _ ↦ by simp [hydrostaticZonalState, partialT] }
  have hpgrad : IsPressureGradEulerSolution hydrostaticZonalState (rectDomain 0 1 0 1) (Ici 0) :=
    { vel_eq := fun x z t _ _ ↦ by
        funext i
        match i with
        | 0 =>
          simp [hydrostaticZonalState, partialTVec, partialT, MoistEulerState.vorticity,
            absVorticity2D, rotationalTerm2D, grad2D, partialX, partialZ]
        | 1 =>
          simp [hydrostaticZonalState, partialTVec, partialT, MoistEulerState.vorticity,
            absVorticity2D, rotationalTerm2D, grad2D, partialX, partialZ]
          norm_num
      density_eq := fun x z t _ _ ↦ by
        simp [hydrostaticZonalState, MoistEulerState.massFlux, partialT, div2D, partialX, partialZ]
      entropy_eq := fun x z t _ _ ↦ by
        simp [hydrostaticZonalState, MoistEulerState.massFlux, partialT, div2D, partialX, partialZ]
      water_eq := fun x z t _ _ ↦ by
        simp [hydrostaticZonalState, MoistEulerState.massFlux, partialT, div2D, partialX,
          partialZ] }
  have hskew :=
    (isPressureGradEulerSolution_iff_isSkewSymmetricEulerSolution
      hsmooth hthermo).mp hpgrad
  have hsplit :=
    (isSkewSymmetricEulerSolution_iff_isSplitSkewEulerSolution hsmooth _ _).mp hskew
  have hbc : IsPeriodicHorizontalNoFluxVertical hydrostaticZonalState 0 1 0 1 (Ici 0) :=
    { v_periodic := fun _ _ _ _ ↦ rfl
      ρ_periodic := fun _ _ _ _ ↦ rfl
      η_periodic := fun _ _ _ _ ↦ rfl
      qw_periodic := fun _ _ _ _ ↦ rfl
      p_periodic := fun _ _ _ _ ↦ rfl
      u_periodic := fun _ _ _ _ ↦ rfl
      T_periodic := fun _ _ _ _ ↦ rfl
      μw_periodic := fun _ _ _ _ ↦ rfl
      Φ_periodic := fun _ _ ↦ rfl
      noFlux_bottom := fun _ _ _ _ ↦ by simp [hydrostaticZonalState, MoistEulerState.massFlux]
      noFlux_top := fun _ _ _ _ ↦ by simp [hydrostaticZonalState, MoistEulerState.massFlux] }
  refine ⟨hsmooth, hthermo, hpgrad, hskew, hsplit, hbc, ?_, ?_, ?_⟩
  · intro x z t; funext i; match i with
      | 0 => simp [hydrostaticZonalState, MoistEulerState.massFlux]
      | 1 => simp [hydrostaticZonalState, MoistEulerState.massFlux]
  · intro x t; simp [hydrostaticZonalState]; norm_num
  · intro t ht
    exact ⟨hasDerivAt_totalEnergy_eq_zero hsmooth zero_lt_one zero_lt_one hthermo hskew hbc ht,
      hasDerivAt_totalEntropyVariance_eq_zero hsmooth zero_lt_one zero_lt_one hskew hbc ht,
      hasDerivAt_totalWaterVariance_eq_zero hsmooth zero_lt_one zero_lt_one hskew hbc ht⟩

end Papers.arxiv_2411_07562
