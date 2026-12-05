module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Golo A. Wimmer, Ben S. Southworth, Koki Sagiyama, Xian-Zhu Tang, "An accurate SUPG-stabilized
continuous Galerkin discretization for anisotropic heat flux in magnetic confinement fusion",
arXiv:2412.12396, https://arxiv.org/abs/2412.12396. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Order.Field

/-!
# Anisotropic Heat Flux Operators and SUPG-Modified Bilinear Forms

This module formalizes the continuous differential operators, heat-flux decompositions,
standard primal and mixed continuous Galerkin (CG) spatial weak formulations, streamline upwind
Petrov--Galerkin (SUPG) modified bilinear forms (`M^a`, `M^f`, `G^f_∥`), and SUPG stabilization
parameter `τ` introduced in Sections 2 and 3 of arXiv:2412.12396.

## Main declarations

- Magnetic direction and anisotropic heat flux: `unitMagneticField`, `parallelGrad`, `perpGrad`,
  `anisotropicHeatFluxOrig`, `anisotropicHeatFlux`, `anisotropicHeatFluxOrig_eq`,
  `IsStrongAnisotropicHeatSol`.
- $L^2(\Omega)$ pairings and existing CG weak formulations: `l2Inner`, `l2VecInner`,
  `IsPrimalCGWeakSol`, `IsMixedGunterWeakSol`.
- SUPG upwind velocity and bilinear forms: `upwindVelocity`, `supgMassAdv`, `supgMassFlux`,
  `supgGradPar`, `supgMassAdv_zero`, `supgMassFlux_zero`, `supgGradPar_zero`.
- SUPG stabilization parameter and asymptotic refinement limits: `supgTau`, `supgTauCellLength`,
  `supgTau_pos`, `supgTau_le_half_sqrt_dt`, `supgTau_le_dx_div`, `tendsto_supgTau_dt_zero`,
  `tendsto_supgTau_dx_zero`.

## Source correspondence

Corresponds to `Anisotropic_CG_SUPG.tex` (arXiv:2412.12396):
- `\label{T_eqn_orig}`, `\label{q_orig}`: `unitMagneticField`, `parallelGrad`, `perpGrad`,
  `anisotropicHeatFluxOrig`, `anisotropicHeatFlux`, `anisotropicHeatFluxOrig_eq`,
  `IsStrongAnisotropicHeatSol`.
- `\label{CG_straight}`: `IsPrimalCGWeakSol`.
- `\label{CG_mixed_Gunter}`, `\label{CG_mixed_Gunter_T}`: `IsMixedGunterWeakSol`.
- `\label{def_cg_SUPG_ops}`, `\label{def_Mf}`: `upwindVelocity`,
  `supgMassAdv`, `supgMassFlux`, `supgGradPar`.
- `\label{def_tau}`: `supgTau`, `supgTauCellLength`, `supgTau_pos`, `supgTau_le_half_sqrt_dt`,
  `supgTau_le_dx_div`, `tendsto_supgTau_dt_zero`, `tendsto_supgTau_dx_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2412_12396

/-! ### 1. Magnetic Field Direction and Anisotropic Heat Flux -/

section HeatFlux

variable {n : ℕ}

/-- The normalized magnetic vector field `b = B / ‖B‖` at `x` (equal to `0` when `B x = 0`). -/
def unitMagneticField (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖B x‖⁻¹ • B x

/-- Pointwise evaluation of `unitMagneticField`. -/
@[simp, grind =]
theorem unitMagneticField_apply (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    unitMagneticField B x = ‖B x‖⁻¹ • B x := by rfl

/-- When `B x ≠ 0`, `unitMagneticField B x` has unit Euclidean norm. -/
theorem norm_unitMagneticField {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hB : B x ≠ 0) :
    ‖unitMagneticField B x‖ = 1 := by
  rw [unitMagneticField_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hB)]

/-- When `B x ≠ 0`, `⟪unitMagneticField B x, unitMagneticField B x⟫_ℝ = 1`. -/
theorem inner_unitMagneticField_self {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hB : B x ≠ 0) :
    ⟪unitMagneticField B x, unitMagneticField B x⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitMagneticField hB, one_pow]

/-- The parallel directional gradient `∇_∥ T = b (b · ∇T)` along the magnetic field `B`. -/
def parallelGrad (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ⟪unitMagneticField B x, gradient T x⟫_ℝ • unitMagneticField B x

/-- Pointwise evaluation of `parallelGrad`. -/
@[simp, grind =]
theorem parallelGrad_apply (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    parallelGrad B T x = ⟪unitMagneticField B x, gradient T x⟫_ℝ • unitMagneticField B x := by rfl

/-- The perpendicular gradient `∇_⊥ T = ∇T - ∇_∥ T` orthogonal to the magnetic field `B`. -/
def perpGrad (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  gradient T x - parallelGrad B T x

/-- Pointwise evaluation of `perpGrad`. -/
@[simp, grind =]
theorem perpGrad_apply (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    perpGrad B T x = gradient T x - parallelGrad B T x := by rfl

/-- When `B x ≠ 0`, `parallelGrad B T x` and `perpGrad B T x` are orthogonal. -/
theorem inner_parallelGrad_perpGrad {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hB : B x ≠ 0) (T : EuclideanSpace ℝ (Fin n) → ℝ) :
    ⟪parallelGrad B T x, perpGrad B T x⟫_ℝ = 0 := by
  rw [parallelGrad_apply, perpGrad_apply, parallelGrad_apply, inner_sub_right, inner_smul_left,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_unitMagneticField_self hB,
    mul_one, sub_self]

/-- The original anisotropic heat flux `q = κ_∥ ∇_∥ T + κ_⊥ ∇_⊥ T`. -/
def anisotropicHeatFluxOrig (κPar κPerp : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  κPar x • parallelGrad B T x + κPerp x • perpGrad B T x

/-- Pointwise evaluation of `anisotropicHeatFluxOrig`. -/
@[simp, grind =]
theorem anisotropicHeatFluxOrig_apply (κPar κPerp : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    anisotropicHeatFluxOrig κPar κPerp B T x =
      κPar x • parallelGrad B T x + κPerp x • perpGrad B T x := by rfl

/-- The reformulated anisotropic heat flux `q = κ_Δ b (b · ∇T) + κ_⊥ ∇T` splitting the flux into
a purely anisotropic part along `b` with conductivity difference `κ_Δ = κ_∥ - κ_⊥` and an
isotropic part with conductivity `κ_⊥`. -/
def anisotropicHeatFlux (κDelta κPerp : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (κDelta x * ⟪unitMagneticField B x, gradient T x⟫_ℝ) • unitMagneticField B x +
    κPerp x • gradient T x

/-- Pointwise evaluation of `anisotropicHeatFlux`. -/
@[simp, grind =]
theorem anisotropicHeatFlux_apply (κDelta κPerp : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    anisotropicHeatFlux κDelta κPerp B T x =
      (κDelta x * ⟪unitMagneticField B x, gradient T x⟫_ℝ) • unitMagneticField B x +
        κPerp x • gradient T x := by rfl

/-- Algebraic equivalence between `anisotropicHeatFluxOrig` and `anisotropicHeatFlux` with
`κDelta = fun x ↦ κPar x - κPerp x`. -/
theorem anisotropicHeatFluxOrig_eq (κPar κPerp : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) → ℝ) :
    anisotropicHeatFluxOrig κPar κPerp B T =
      anisotropicHeatFlux (fun x ↦ κPar x - κPerp x) κPerp B T := by
  ext x i
  simp only [anisotropicHeatFluxOrig_apply, anisotropicHeatFlux_apply, parallelGrad_apply,
    perpGrad_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Strong form of the anisotropic heat conduction PDE `∂_t T - ∇ · q = S` on `Ω`. -/
def IsStrongAnisotropicHeatSol (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (κDelta κPerp : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S dTdt T : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ Ω, dTdt x - fderivDivergence (anisotropicHeatFlux κDelta κPerp B T) x = S x

/-- Pointwise characterization of `IsStrongAnisotropicHeatSol`. -/
@[simp, grind =]
theorem isStrongAnisotropicHeatSol_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {κDelta κPerp : EuclideanSpace ℝ (Fin n) → ℝ}
    {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S dTdt T : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStrongAnisotropicHeatSol Ω κDelta κPerp B S dTdt T ↔
      ∀ x ∈ Ω, dTdt x - fderivDivergence (anisotropicHeatFlux κDelta κPerp B T) x = S x := by rfl

end HeatFlux

/-! ### 2. $L^2(\Omega)$ Pairings and Existing Continuous Galerkin Formulations -/

section StandardCG

variable {n : ℕ}

/-- Scalar $L^2(\Omega)$ inner product pairing `⟨u, v⟩ = ∫_{x ∈ Ω} u(x) v(x) dx`. -/
def l2Inner (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x in Ω, u x * v x

/-- Definitional unfolding of `l2Inner`. -/
theorem l2Inner_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    l2Inner Ω u v = ∫ x in Ω, u x * v x := by rfl

/-- Vector $L^2(\Omega)$ inner product pairing `⟨U, V⟩ = ∫_{x ∈ Ω} ⟪U(x), V(x)⟫_ℝ dx`. -/
def l2VecInner (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (U V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x in Ω, ⟪U x, V x⟫_ℝ

/-- Definitional unfolding of `l2VecInner`. -/
theorem l2VecInner_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (U V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    l2VecInner Ω U V = ∫ x in Ω, ⟪U x, V x⟫_ℝ := by rfl

/-- Standard primal continuous Galerkin spatial weak formulation of the anisotropic heat flux
equation: `⟨γ, ∂_t T_h⟩ + ⟨b · ∇γ, κ_Δ b · ∇T_h⟩ + ⟨∇γ, κ_⊥ ∇T_h⟩ = ⟨γ, S⟩` for all `γ ∈ V0`. -/
def IsPrimalCGWeakSol (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (V0 : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ))
    (κDelta κPerp : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S dTdt Th : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ γ ∈ V0,
    l2Inner Ω γ dTdt +
      l2Inner Ω (fun x ↦ ⟪unitMagneticField B x, gradient γ x⟫_ℝ)
        (fun x ↦ κDelta x * ⟪unitMagneticField B x, gradient Th x⟫_ℝ) +
      l2VecInner Ω (gradient γ) (fun x ↦ κPerp x • gradient Th x) =
    l2Inner Ω γ S

/-- Unfolding characterization of `IsPrimalCGWeakSol`. -/
theorem isPrimalCGWeakSol_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {V0 : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ)}
    {κDelta κPerp : EuclideanSpace ℝ (Fin n) → ℝ}
    {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S dTdt Th : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsPrimalCGWeakSol Ω V0 κDelta κPerp B S dTdt Th ↔
      ∀ γ ∈ V0,
        l2Inner Ω γ dTdt +
          l2Inner Ω (fun x ↦ ⟪unitMagneticField B x, gradient γ x⟫_ℝ)
            (fun x ↦ κDelta x * ⟪unitMagneticField B x, gradient Th x⟫_ℝ) +
          l2VecInner Ω (gradient γ) (fun x ↦ κPerp x • gradient Th x) =
        l2Inner Ω γ S := by rfl

/-- Gunter's mixed continuous/discontinuous Galerkin weak formulation of the anisotropic heat
flux equation introducing the auxiliary directional gradient variable `ζ_h ≈ √κ_Δ b · ∇T_h`. -/
def IsMixedGunterWeakSol (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (V0 W : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ))
    (κDelta κPerp : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S dTdt Th ζh : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ γ ∈ V0,
    l2Inner Ω γ dTdt +
      l2Inner Ω (fun x ↦ ⟪unitMagneticField B x, gradient γ x⟫_ℝ)
        (fun x ↦ Real.sqrt (κDelta x) * ζh x) +
      l2VecInner Ω (gradient γ) (fun x ↦ κPerp x • gradient Th x) =
    l2Inner Ω γ S) ∧
  (∀ φ ∈ W,
    l2Inner Ω φ
      (fun x ↦ ζh x - Real.sqrt (κDelta x) * ⟪unitMagneticField B x, gradient Th x⟫_ℝ) = 0)

/-- Unfolding characterization of `IsMixedGunterWeakSol`. -/
theorem isMixedGunterWeakSol_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {V0 W : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ)}
    {κDelta κPerp : EuclideanSpace ℝ (Fin n) → ℝ}
    {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S dTdt Th ζh : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsMixedGunterWeakSol Ω V0 W κDelta κPerp B S dTdt Th ζh ↔
      (∀ γ ∈ V0,
        l2Inner Ω γ dTdt +
          l2Inner Ω (fun x ↦ ⟪unitMagneticField B x, gradient γ x⟫_ℝ)
            (fun x ↦ Real.sqrt (κDelta x) * ζh x) +
          l2VecInner Ω (gradient γ) (fun x ↦ κPerp x • gradient Th x) =
        l2Inner Ω γ S) ∧
      (∀ φ ∈ W,
        l2Inner Ω φ
          (fun x ↦ ζh x - Real.sqrt (κDelta x) * ⟪unitMagneticField B x, gradient Th x⟫_ℝ) =
        0) := by
  rfl

end StandardCG

/-! ### 3. SUPG Upwind Velocity and Modified Bilinear Forms -/

section SUPGOperators

variable {n : ℕ}

/-- The upwind velocity vector field `s = √κ_Δ B / ‖B‖`. -/
def upwindVelocity (κDelta : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Real.sqrt (κDelta x) • unitMagneticField B x

/-- Pointwise evaluation of `upwindVelocity`. -/
@[simp, grind =]
theorem upwindVelocity_apply (κDelta : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    upwindVelocity κDelta B x = Real.sqrt (κDelta x) • unitMagneticField B x := by rfl

/-- When `0 ≤ κDelta x`, `(s(x) · v) • s(x) = (κ_Δ(x) (b(x) · v)) • b(x)`. -/
theorem inner_upwindVelocity_smul_self {κDelta : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hκ : 0 ≤ κDelta x)
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪upwindVelocity κDelta B x, v⟫_ℝ • upwindVelocity κDelta B x =
      (κDelta x * ⟪unitMagneticField B x, v⟫_ℝ) • unitMagneticField B x := by
  rw [upwindVelocity_apply, inner_smul_left, RCLike.conj_to_real, smul_smul]
  congr 1
  calc
    Real.sqrt (κDelta x) * ⟪unitMagneticField B x, v⟫_ℝ * Real.sqrt (κDelta x) =
      (Real.sqrt (κDelta x) * Real.sqrt (κDelta x)) * ⟪unitMagneticField B x, v⟫_ℝ := by ring
    _ = κDelta x * ⟪unitMagneticField B x, v⟫_ℝ := by rw [Real.mul_self_sqrt hκ]

/-- When `0 ≤ κDelta x`, `(s(x) · w) * (s(x) · v) = κ_Δ(x) * (b(x) · w) * (b(x) · v)`. -/
theorem inner_upwindVelocity_mul {κDelta : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hκ : 0 ≤ κDelta x)
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w v : EuclideanSpace ℝ (Fin n)) :
    ⟪upwindVelocity κDelta B x, w⟫_ℝ * ⟪upwindVelocity κDelta B x, v⟫_ℝ =
      κDelta x * ⟪unitMagneticField B x, w⟫_ℝ * ⟪unitMagneticField B x, v⟫_ℝ := by
  rw [upwindVelocity_apply, inner_smul_left, inner_smul_left, RCLike.conj_to_real]
  calc
    Real.sqrt (κDelta x) * ⟪unitMagneticField B x, w⟫_ℝ *
        (Real.sqrt (κDelta x) * ⟪unitMagneticField B x, v⟫_ℝ) =
      (Real.sqrt (κDelta x) * Real.sqrt (κDelta x)) *
        ⟪unitMagneticField B x, w⟫_ℝ * ⟪unitMagneticField B x, v⟫_ℝ := by ring
    _ = κDelta x * ⟪unitMagneticField B x, w⟫_ℝ * ⟪unitMagneticField B x, v⟫_ℝ := by
      rw [Real.mul_self_sqrt hκ]

/-- Advective SUPG-modified mass bilinear form `M^a(χ, υ) = ⟨χ + τ s · ∇χ, υ⟩`. -/
def supgMassAdv (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ χ υ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  l2Inner Ω (fun x ↦ χ x + τ x * ⟪s x, gradient χ x⟫_ℝ) υ

/-- Definitional unfolding of `supgMassAdv`. -/
theorem supgMassAdv_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ χ υ : EuclideanSpace ℝ (Fin n) → ℝ) :
    supgMassAdv Ω s τ χ υ =
      l2Inner Ω (fun x ↦ χ x + τ x * ⟪s x, gradient χ x⟫_ℝ) υ := by rfl

/-- Flux-based SUPG-modified mass bilinear form `M^f(χ, υ) = ⟨χ, υ + s · ∇(τ υ)⟩`. -/
def supgMassFlux (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ χ υ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  l2Inner Ω χ (fun x ↦ υ x + ⟪s x, gradient (fun y ↦ τ y * υ y) x⟫_ℝ)

/-- Definitional unfolding of `supgMassFlux`. -/
theorem supgMassFlux_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ χ υ : EuclideanSpace ℝ (Fin n) → ℝ) :
    supgMassFlux Ω s τ χ υ =
      l2Inner Ω χ (fun x ↦ υ x + ⟪s x, gradient (fun y ↦ τ y * υ y) x⟫_ℝ) := by rfl

/-- SUPG-modified directional gradient bilinear form `G^f_∥(ω, υ) = M^f(s · ∇ω, υ)`. -/
def supgGradPar (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ ω υ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  supgMassFlux Ω s τ (fun x ↦ ⟪s x, gradient ω x⟫_ℝ) υ

/-- Definitional unfolding of `supgGradPar`. -/
theorem supgGradPar_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ ω υ : EuclideanSpace ℝ (Fin n) → ℝ) :
    supgGradPar Ω s τ ω υ =
      supgMassFlux Ω s τ (fun x ↦ ⟪s x, gradient ω x⟫_ℝ) υ := by rfl

/-- When `τ = 0`, `supgMassAdv` reduces to the standard $L^2(\Omega)$ mass inner product. -/
@[simp]
theorem supgMassAdv_zero (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (χ υ : EuclideanSpace ℝ (Fin n) → ℝ) :
    supgMassAdv Ω s 0 χ υ = l2Inner Ω χ υ := by
  simp [supgMassAdv_def]

/-- When `τ = 0`, `supgMassFlux` reduces to the standard $L^2(\Omega)$ mass inner product. -/
@[simp]
theorem supgMassFlux_zero (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (χ υ : EuclideanSpace ℝ (Fin n) → ℝ) :
    supgMassFlux Ω s 0 χ υ = l2Inner Ω χ υ := by
  have hgrad : ∀ x, gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x = 0 := by
    intro x
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ (Function.const _ (0 : ℝ)) x) = 0
    rw [fderiv_const]
    simp
  simp [supgMassFlux_def, hgrad]

/-- When `τ = 0`, `supgGradPar` reduces to the standard directional gradient pairing
`⟨s · ∇ω, υ⟩`. -/
@[simp]
theorem supgGradPar_zero (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ω υ : EuclideanSpace ℝ (Fin n) → ℝ) :
    supgGradPar Ω s 0 ω υ = l2Inner Ω (fun x ↦ ⟪s x, gradient ω x⟫_ℝ) υ := by
  rw [supgGradPar_def, supgMassFlux_zero]

end SUPGOperators

/-! ### 4. SUPG Stabilization Parameter `τ` -/

section StabilizationParameter

/-- The SUPG stabilization parameter `τ = (2 / √(δt) + k √(κ_Δ) / δx)⁻¹` for time step `dt`,
local mesh cell length scale `dx`, polynomial degree `k`, and conductivity difference
`κDelta`. -/
def supgTau (dt dx : ℝ) (k : ℕ) (κDelta : ℝ) : ℝ :=
  (2 / Real.sqrt dt + (k : ℝ) * Real.sqrt κDelta / dx)⁻¹

/-- Definitional unfolding of `supgTau`. -/
theorem supgTau_def (dt dx : ℝ) (k : ℕ) (κDelta : ℝ) :
    supgTau dt dx k κDelta = (2 / Real.sqrt dt + (k : ℝ) * Real.sqrt κDelta / dx)⁻¹ := by rfl

/-- Anisotropic-cell variant of `supgTau` obtained by replacing the isotropic cell size `dx` with
the average distance `lB` traveled by magnetic field lines passing through the cell. -/
def supgTauCellLength (dt lB : ℝ) (k : ℕ) (κDelta : ℝ) : ℝ :=
  supgTau dt lB k κDelta

/-- Definitional unfolding of `supgTauCellLength`. -/
theorem supgTauCellLength_def (dt lB : ℝ) (k : ℕ) (κDelta : ℝ) :
    supgTauCellLength dt lB k κDelta = supgTau dt lB k κDelta := by rfl

/-- Positivity of `supgTau` when `0 < dt` and `0 < dx`. -/
theorem supgTau_pos {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (k : ℕ) (κDelta : ℝ) :
    0 < supgTau dt dx k κDelta := by
  rw [supgTau_def]
  have h1 : 0 < 2 / Real.sqrt dt := div_pos (by norm_num) (Real.sqrt_pos.mpr hdt)
  have h2 : 0 ≤ (k : ℝ) * Real.sqrt κDelta / dx :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg κDelta)) hdx.le
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg h1 h2)

/-- Time-step upper bound `supgTau dt dx k κDelta ≤ √(dt) / 2`. -/
theorem supgTau_le_half_sqrt_dt {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (k : ℕ) (κDelta : ℝ) :
    supgTau dt dx k κDelta ≤ Real.sqrt dt / 2 := by
  rw [supgTau_def]
  have h1 : 0 < 2 / Real.sqrt dt := div_pos (by norm_num) (Real.sqrt_pos.mpr hdt)
  have h2 : 0 ≤ (k : ℝ) * Real.sqrt κDelta / dx :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg κDelta)) hdx.le
  have hle : 2 / Real.sqrt dt ≤ 2 / Real.sqrt dt + (k : ℝ) * Real.sqrt κDelta / dx :=
    le_add_of_nonneg_right h2
  calc
    (2 / Real.sqrt dt + (k : ℝ) * Real.sqrt κDelta / dx)⁻¹ ≤ (2 / Real.sqrt dt)⁻¹ :=
      inv_anti₀ h1 hle
    _ = Real.sqrt dt / 2 := inv_div 2 (Real.sqrt dt)

/-- Spatial mesh upper bound `supgTau dt dx k κDelta ≤ dx / (k √(κ_Δ))` when `0 < k` and
`0 < κDelta`. -/
theorem supgTau_le_dx_div {dx κDelta : ℝ} (hdx : 0 < dx) {k : ℕ} (hk : 0 < k) (hκ : 0 < κDelta)
    (dt : ℝ) :
    supgTau dt dx k κDelta ≤ dx / ((k : ℝ) * Real.sqrt κDelta) := by
  rw [supgTau_def]
  have h1 : 0 ≤ 2 / Real.sqrt dt := div_nonneg (by norm_num) (Real.sqrt_nonneg dt)
  have hk_pos : (0 : ℝ) < (k : ℝ) * Real.sqrt κDelta :=
    mul_pos (Nat.cast_pos.mpr hk) (Real.sqrt_pos.mpr hκ)
  have h2 : 0 < (k : ℝ) * Real.sqrt κDelta / dx := div_pos hk_pos hdx
  have hle : (k : ℝ) * Real.sqrt κDelta / dx ≤
      2 / Real.sqrt dt + (k : ℝ) * Real.sqrt κDelta / dx :=
    le_add_of_nonneg_left h1
  calc
    (2 / Real.sqrt dt + (k : ℝ) * Real.sqrt κDelta / dx)⁻¹ ≤
        ((k : ℝ) * Real.sqrt κDelta / dx)⁻¹ :=
      inv_anti₀ h2 hle
    _ = dx / ((k : ℝ) * Real.sqrt κDelta) := inv_div ((k : ℝ) * Real.sqrt κDelta) dx

/-- Time-step refinement limit: `supgTau dt dx k κDelta → 0` as `dt → 0⁺`. -/
theorem tendsto_supgTau_dt_zero {dx : ℝ} (hdx : 0 < dx) (k : ℕ) (κDelta : ℝ) :
    Tendsto (fun dt ↦ supgTau dt dx k κDelta) (𝓝[>] 0) (𝓝 0) := by
  have h_lower : ∀ᶠ dt in 𝓝[>] (0 : ℝ), 0 ≤ supgTau dt dx k κDelta := by
    filter_upwards [self_mem_nhdsWithin] with dt hdt
    exact (supgTau_pos hdt hdx k κDelta).le
  have h_upper : ∀ᶠ dt in 𝓝[>] (0 : ℝ), supgTau dt dx k κDelta ≤ Real.sqrt dt / 2 := by
    filter_upwards [self_mem_nhdsWithin] with dt hdt
    exact supgTau_le_half_sqrt_dt hdt hdx k κDelta
  have h_lim : Tendsto (fun dt : ℝ ↦ Real.sqrt dt / 2) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun dt : ℝ ↦ Real.sqrt dt / 2) := Real.continuous_sqrt.div_const 2
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim h_lower h_upper

/-- Spatial mesh refinement limit: `supgTau dt dx k κDelta → 0` as `dx → 0⁺` for `0 < k` and
`0 < κDelta`. -/
theorem tendsto_supgTau_dx_zero {κDelta : ℝ} {k : ℕ} (hk : 0 < k) (hκ : 0 < κDelta) (dt : ℝ) :
    Tendsto (fun dx ↦ supgTau dt dx k κDelta) (𝓝[>] 0) (𝓝 0) := by
  have h_lower : ∀ᶠ dx in 𝓝[>] (0 : ℝ), 0 ≤ supgTau dt dx k κDelta := by
    filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
    rw [supgTau_def]
    exact inv_nonneg.mpr (by positivity)
  have h_upper : ∀ᶠ dx in 𝓝[>] (0 : ℝ),
      supgTau dt dx k κDelta ≤ dx / ((k : ℝ) * Real.sqrt κDelta) := by
    filter_upwards [self_mem_nhdsWithin] with dx hdx
    exact supgTau_le_dx_div hdx hk hκ dt
  have h_lim : Tendsto (fun dx : ℝ ↦ dx / ((k : ℝ) * Real.sqrt κDelta)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun dx : ℝ ↦ dx / ((k : ℝ) * Real.sqrt κDelta)) :=
      continuous_id.div_const _
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim h_lower h_upper

end StabilizationParameter

end Papers.arxiv_2412_12396
