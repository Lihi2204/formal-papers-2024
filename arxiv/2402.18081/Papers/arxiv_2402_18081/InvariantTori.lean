module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Luke T. Peterson, Gavin Brown, Àngel Jorba, Daniel Scheeres,
   "Dynamics Around the Earth-Moon Triangular Points in the Hill Restricted 4-Body Problem",
   arXiv:2402.18081, https://arxiv.org/abs/2402.18081.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical models, symmetries, normal-form equations, and theorems formalized
   in Lean 4; no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Dynamics.Flow.TimeDependent

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Invariant Tori, Normal Stability, and Hyperbolic Manifolds (`arXiv:2402.18081`)

Lean 4 formalization of the invariant-torus, stroboscopic-curve, linearized-stability,
fundamental-cylinder, and planar codimension arguments from Sections 3.2–3.4, 4.2.3, and 4.2.5 of:
Luke T. Peterson, Gavin Brown, Àngel Jorba, Daniel Scheeres,
*Dynamics Around the Earth-Moon Triangular Points in the Hill Restricted 4-Body Problem*,
`arXiv:2402.18081` (`main.tex`).

## Main declarations

- **Time-periodic cocycles, invariant tori, and stroboscopic curves**:
  - `Papers.arxiv_2402_18081.timeDependentFlow_add_period`: periodicity of
    `TauCeti.timeDependentFlow` for a `T`-periodic globally Lipschitz time-dependent vector field.
  - `Papers.arxiv_2402_18081.IsTwoTimeCocycle`: two-time cocycle laws (`Φ s s = id`,
    `Φ s t ∘ Φ r s = Φ r t`, and `T`-periodicity `Φ (s + T) (t + T) = Φ s t`).
  - `Papers.arxiv_2402_18081.IsQuasiPeriodicTorus`, `Papers.arxiv_2402_18081.IsInvariantCurve`,
    `Papers.arxiv_2402_18081.torusOfInvariantCurve`: parameterization of a 2-torus invariant
    under a two-time cocycle and stroboscopic invariant curves (`φT (u θ) = u (θ + ρ)`).
  - `Papers.arxiv_2402_18081.isInvariantCurve_of_isQuasiPeriodicTorus`,
    `Papers.arxiv_2402_18081.isQuasiPeriodicTorus_of_isInvariantCurve`,
    `Papers.arxiv_2402_18081.isQuasiPeriodicTorus_timeDependentFlow_of_isInvariantCurve`,
    `Papers.arxiv_2402_18081.isInvariantCurve_phaseShift`,
    `Papers.arxiv_2402_18081.isInvariantCurve_twoStep_symm`.
- **Normal behavior and generalized eigenvalue problem**:
  - `Papers.arxiv_2402_18081.curveRotOp`, `Papers.arxiv_2402_18081.IsCurveEigenpair`,
    `Papers.arxiv_2402_18081.IsRealCurveEigenpair`.
  - `Papers.arxiv_2402_18081.isCurveEigenpair_cexp_shift`: spectral circle symmetry
    `λ ↦ e^{-i k ρ} λ`.
  - `Papers.arxiv_2402_18081.curveFourierCoeff`,
    `Papers.arxiv_2402_18081.curveFourierCoeff_cexp_shift`,
    `Papers.arxiv_2402_18081.curveFourierCoeff_curveRotOp`,
    `Papers.arxiv_2402_18081.curveTruncationError`.
  - `Papers.arxiv_2402_18081.isRealCurveEigenpair_one_deriv`,
    `Papers.arxiv_2402_18081.isRealCurveEigenpair_one_family_deriv`: unity tangent eigenpairs
    along the invariant curve and along a one-parameter family.
- **Hyperbolic invariant manifolds and fundamental cylinder**:
  - `Papers.arxiv_2402_18081.fundamentalCylinder_hasDerivAt`,
    `Papers.arxiv_2402_18081.fundamentalCylinder_isLittleO`: first-order expansion of
    `φT (u θ + h • ψ θ)` around `h = 0`.
  - `Papers.arxiv_2402_18081.fundamentalCylinder_partition`,
    `Papers.arxiv_2402_18081.fundamentalCylinder_partition_stable`: unique decomposition of
    `(0, ∞)` into multiplicative fundamental domains `[h₀, λᵤ h₀)` and `[h₀, h₀ / λₛ)`.
- **Planar codimension dimension count**:
  - `Papers.arxiv_2402_18081.transverse_subspace_codim_one`: `dim(W_cs ∩ W_cu) = 1` for
    transverse 3-dimensional center-stable and center-unstable subspaces in a 5-dimensional phase
    space.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.18081`):
- Section 3.2 (`\label{sec:InvariantTori}`, lines 353–379) and
  Section 4.2.5 (line 596): `IsTwoTimeCocycle`, `timeDependentFlow_add_period`,
  `IsQuasiPeriodicTorus`, `IsInvariantCurve`, `torusOfInvariantCurve`,
  `isInvariantCurve_of_isQuasiPeriodicTorus`, `isQuasiPeriodicTorus_of_isInvariantCurve`,
  `isQuasiPeriodicTorus_timeDependentFlow_of_isInvariantCurve`, `isInvariantCurve_phaseShift`,
  `isInvariantCurve_twoStep_symm`.
- Section 3.3 (`\label{sec:Stability}`, lines 380–405):
  `curveRotOp`, `IsCurveEigenpair`, `IsRealCurveEigenpair`, `isCurveEigenpair_cexp_shift`,
  `curveFourierCoeff`, `curveFourierCoeff_cexp_shift`, `curveFourierCoeff_curveRotOp`,
  `curveTruncationError`, `isRealCurveEigenpair_one_deriv`,
  `isRealCurveEigenpair_one_family_deriv`.
- Section 3.4 (`\label{sec:InvariantManifolds}`, lines 406–417):
  `fundamentalCylinder_hasDerivAt`, `fundamentalCylinder_isLittleO`,
  `fundamentalCylinder_partition`, `fundamentalCylinder_partition_stable`.
- Section 4.2.3 (line 522): `transverse_subspace_codim_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2402_18081

/-! ### 1. Time-Periodic Flows, Invariant Tori, and Stroboscopic Invariant Curves -/

section TimeDependentFlowPeriodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If a time-dependent vector field `v` is `T`-periodic in time (`∀ t x, v (t + T) x = v t x`)
and its autonomous suspension is globally Lipschitz, then its `TauCeti.timeDependentFlow`
satisfies the period shift law `Φ (s + T) (t + T) x = Φ s t x`. -/
theorem timeDependentFlow_add_period (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    {T : ℝ} (hper : ∀ t x, v (t + T) x = v t x) (s t : ℝ) (x : E) :
    TauCeti.timeDependentFlow v hv (s + T) (t + T) x =
      TauCeti.timeDependentFlow v hv s t x := by
  let y : ℝ → E := fun u ↦ TauCeti.timeDependentFlow v hv (s + T) (u + T) x
  have hy : ∀ u, HasDerivAt y (v u (y u)) u := by
    intro u
    have hderiv := TauCeti.hasDerivAt_timeDependentFlow v hv (s + T) (u + T) x
    have hcomp : HasDerivAt y (v (u + T) (y u)) u := by
      simpa [y] using hderiv.comp_add_const u T
    rwa [hper u (y u)] at hcomp
  have heq : y t = TauCeti.timeDependentFlow v hv s t (y s) :=
    TauCeti.eq_timeDependentFlow v hv hy s t
  have hy0 : y s = x := by
    simp [y, TauCeti.timeDependentFlow_self]
  rw [hy0] at heq
  exact heq

end TimeDependentFlowPeriodicity

section ToriAndCurves

variable {E : Type*}

/-- A `T`-periodic two-time cocycle `Φ : ℝ → ℝ → E → E`: identity at equal times,
two-time composition (`Φ s t (Φ r s x) = Φ r t x`), and `T`-periodicity in time. -/
def IsTwoTimeCocycle (Φ : ℝ → ℝ → E → E) (T : ℝ) : Prop :=
  (∀ s x, Φ s s x = x) ∧
  (∀ r s t x, Φ s t (Φ r s x) = Φ r t x) ∧
  (∀ s t x, Φ (s + T) (t + T) x = Φ s t x)

/-- Defining equality for `IsTwoTimeCocycle`. -/
theorem isTwoTimeCocycle_def (Φ : ℝ → ℝ → E → E) (T : ℝ) :
    IsTwoTimeCocycle Φ T =
      ((∀ s x, Φ s s x = x) ∧
       (∀ r s t x, Φ s t (Φ r s x) = Φ r t x) ∧
       (∀ s t x, Φ (s + T) (t + T) x = Φ s t x)) :=
  rfl

@[simp, grind =]
theorem isTwoTimeCocycle_iff (Φ : ℝ → ℝ → E → E) (T : ℝ) :
    IsTwoTimeCocycle Φ T ↔
      (∀ s x, Φ s s x = x) ∧
      (∀ r s t x, Φ s t (Φ r s x) = Φ r t x) ∧
      (∀ s t x, Φ (s + T) (t + T) x = Φ s t x) :=
  Iff.rfl

/-- Any `T`-periodic globally Lipschitz time-dependent vector field induces a `T`-periodic
two-time cocycle via `TauCeti.timeDependentFlow`. -/
theorem isTwoTimeCocycle_timeDependentFlow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (v : ℝ → F → F) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    {T : ℝ} (hper : ∀ t x, v (t + T) x = v t x) :
    IsTwoTimeCocycle (TauCeti.timeDependentFlow v hv) T :=
  ⟨TauCeti.timeDependentFlow_self v hv,
   TauCeti.timeDependentFlow_trans v hv,
   fun s t x ↦ timeDependentFlow_add_period v hv hper s t x⟩

/-- A `2π`-periodic two-torus parameterization `v : ℝ → ℝ → E` that is invariant under a
two-time cocycle `Φ` with linear frequency vector `(ω₀, ω₁)`: evolving from initial phase
`θ₀ = ω₀ * s` at initial time `s` over elapsed time `t` carries `v (ω₀ * s) θ₁` to
`v (ω₀ * (s + t)) (θ₁ + ω₁ * t)`. When `ω₀ ≠ 0`, this is equivalent to
`Φ (θ₀ / ω₀) (θ₀ / ω₀ + t) (v θ₀ θ₁) = v (θ₀ + ω₀ * t) (θ₁ + ω₁ * t)` for all `θ₀, θ₁, t`;
when `Φ` is autonomous (`Φ s (s + t) = Φ 0 t`), taking `s = 0` recovers
`Φ 0 t (v 0 θ₁) = v (ω₀ * t) (θ₁ + ω₁ * t)`. -/
def IsQuasiPeriodicTorus (Φ : ℝ → ℝ → E → E) (v : ℝ → ℝ → E) (ω₀ ω₁ : ℝ) : Prop :=
  (∀ θ₁, Function.Periodic (fun θ₀ ↦ v θ₀ θ₁) (2 * Real.pi)) ∧
  (∀ θ₀, Function.Periodic (fun θ₁ ↦ v θ₀ θ₁) (2 * Real.pi)) ∧
  (∀ s t θ₁, Φ s (s + t) (v (ω₀ * s) θ₁) = v (ω₀ * (s + t)) (θ₁ + ω₁ * t))

/-- Defining equality for `IsQuasiPeriodicTorus`. -/
theorem isQuasiPeriodicTorus_def (Φ : ℝ → ℝ → E → E) (v : ℝ → ℝ → E) (ω₀ ω₁ : ℝ) :
    IsQuasiPeriodicTorus Φ v ω₀ ω₁ =
      ((∀ θ₁, Function.Periodic (fun θ₀ ↦ v θ₀ θ₁) (2 * Real.pi)) ∧
       (∀ θ₀, Function.Periodic (fun θ₁ ↦ v θ₀ θ₁) (2 * Real.pi)) ∧
       (∀ s t θ₁, Φ s (s + t) (v (ω₀ * s) θ₁) = v (ω₀ * (s + t)) (θ₁ + ω₁ * t))) :=
  rfl

@[simp, grind =]
theorem isQuasiPeriodicTorus_iff (Φ : ℝ → ℝ → E → E) (v : ℝ → ℝ → E) (ω₀ ω₁ : ℝ) :
    IsQuasiPeriodicTorus Φ v ω₀ ω₁ ↔
      (∀ θ₁, Function.Periodic (fun θ₀ ↦ v θ₀ θ₁) (2 * Real.pi)) ∧
      (∀ θ₀, Function.Periodic (fun θ₁ ↦ v θ₀ θ₁) (2 * Real.pi)) ∧
      (∀ s t θ₁, Φ s (s + t) (v (ω₀ * s) θ₁) = v (ω₀ * (s + t)) (θ₁ + ω₁ * t)) :=
  Iff.rfl

/-- For `ω₀ ≠ 0`, `IsQuasiPeriodicTorus` is equivalent to invariance starting from every angle pair
`(θ₀, θ₁)` at initial time `θ₀ / ω₀`. -/
theorem isQuasiPeriodicTorus_iff_div {Φ : ℝ → ℝ → E → E} {v : ℝ → ℝ → E} {ω₀ ω₁ : ℝ}
    (hω₀ : ω₀ ≠ 0) :
    IsQuasiPeriodicTorus Φ v ω₀ ω₁ ↔
      (∀ θ₁, Function.Periodic (fun θ₀ ↦ v θ₀ θ₁) (2 * Real.pi)) ∧
      (∀ θ₀, Function.Periodic (fun θ₁ ↦ v θ₀ θ₁) (2 * Real.pi)) ∧
      (∀ t θ₀ θ₁, Φ (θ₀ / ω₀) (θ₀ / ω₀ + t) (v θ₀ θ₁) = v (θ₀ + ω₀ * t) (θ₁ + ω₁ * t)) := by
  refine ⟨fun ⟨h₀, h₁, hinv⟩ ↦ ⟨h₀, h₁, fun t θ₀ θ₁ ↦ ?_⟩,
    fun ⟨h₀, h₁, hinv⟩ ↦ ⟨h₀, h₁, fun s t θ₁ ↦ ?_⟩⟩
  · have h := hinv (θ₀ / ω₀) t θ₁
    rwa [mul_div_cancel₀ _ hω₀, mul_add, mul_div_cancel₀ _ hω₀] at h
  · have h := hinv t (ω₀ * s) θ₁
    rwa [mul_div_cancel_left₀ _ hω₀, ← mul_add] at h

/-- If `Φ` is autonomous (`∀ s t x, Φ s (s + t) x = Φ 0 t x`) and `v` is a quasi-periodic torus
for `Φ`, then `Φ 0 t (v θ₀ θ₁) = v (θ₀ + ω₀ * t) (θ₁ + ω₁ * t)` when `ω₀ ≠ 0`. -/
theorem IsQuasiPeriodicTorus.autonomous_apply {Φ : ℝ → ℝ → E → E} {v : ℝ → ℝ → E} {ω₀ ω₁ : ℝ}
    (hv : IsQuasiPeriodicTorus Φ v ω₀ ω₁) (hω₀ : ω₀ ≠ 0)
    (hauto : ∀ s t x, Φ s (s + t) x = Φ 0 t x) (t θ₀ θ₁ : ℝ) :
    Φ 0 t (v θ₀ θ₁) = v (θ₀ + ω₀ * t) (θ₁ + ω₁ * t) := by
  rw [← hauto (θ₀ / ω₀) t (v θ₀ θ₁)]
  exact ((isQuasiPeriodicTorus_iff_div hω₀).mp hv).2.2 t θ₀ θ₁

/-- A `2π`-periodic curve `u : ℝ → E` is an invariant curve of `φT : E → E` with rotation number
`ρ : ℝ` if `φT (u θ) = u (θ + ρ)` for every `θ : ℝ`. -/
def IsInvariantCurve (φT : E → E) (ρ : ℝ) (u : ℝ → E) : Prop :=
  Function.Periodic u (2 * Real.pi) ∧ ∀ θ, φT (u θ) = u (θ + ρ)

/-- Defining equality for `IsInvariantCurve`. -/
theorem isInvariantCurve_def (φT : E → E) (ρ : ℝ) (u : ℝ → E) :
    IsInvariantCurve φT ρ u =
      (Function.Periodic u (2 * Real.pi) ∧ ∀ θ, φT (u θ) = u (θ + ρ)) :=
  rfl

@[simp, grind =]
theorem isInvariantCurve_iff (φT : E → E) (ρ : ℝ) (u : ℝ → E) :
    IsInvariantCurve φT ρ u ↔
      Function.Periodic u (2 * Real.pi) ∧ ∀ θ, φT (u θ) = u (θ + ρ) :=
  Iff.rfl

/-- Time-`0` section of a quasi-periodic torus `v` is an invariant curve of the stroboscopic map
`Φ 0 T` with `T = 2 * π / ω₀` and rotation number `ρ = 2 * π * ω₁ / ω₀`. -/
theorem isInvariantCurve_of_isQuasiPeriodicTorus {Φ : ℝ → ℝ → E → E} {v : ℝ → ℝ → E}
    {ω₀ ω₁ : ℝ} (hv : IsQuasiPeriodicTorus Φ v ω₀ ω₁) (hω₀ : ω₀ ≠ 0) :
    IsInvariantCurve (Φ 0 (2 * Real.pi / ω₀)) (2 * Real.pi * ω₁ / ω₀) (fun θ₁ ↦ v 0 θ₁) := by
  refine ⟨hv.2.1 0, fun θ₁ ↦ ?_⟩
  have hinv := hv.2.2 0 (2 * Real.pi / ω₀) θ₁
  rw [mul_zero, zero_add] at hinv
  have harg₀ : ω₀ * (2 * Real.pi / ω₀) = 2 * Real.pi := mul_div_cancel₀ _ hω₀
  have harg₁ : ω₁ * (2 * Real.pi / ω₀) = 2 * Real.pi * ω₁ / ω₀ := by ring
  rw [hinv, harg₀, harg₁]
  exact (hv.1 (θ₁ + 2 * Real.pi * ω₁ / ω₀)).eq

/-- Canonical torus parameterization suspended from a stroboscopic invariant curve `u` of `Φ 0 T`
under a `T`-periodic cocycle `Φ` with `T = 2π / ω₀`:
`v(θ₀, θ₁) = Φ 0 (θ₀ / ω₀) (u (θ₁ - (ρ / (2π)) * θ₀))`. -/
noncomputable def torusOfInvariantCurve (Φ : ℝ → ℝ → E → E) (ω₀ ρ : ℝ) (u : ℝ → E)
    (θ₀ θ₁ : ℝ) : E :=
  Φ 0 (θ₀ / ω₀) (u (θ₁ - ρ / (2 * Real.pi) * θ₀))

/-- Defining equality for `torusOfInvariantCurve`. -/
theorem torusOfInvariantCurve_def (Φ : ℝ → ℝ → E → E) (ω₀ ρ : ℝ) (u : ℝ → E) :
    torusOfInvariantCurve Φ ω₀ ρ u =
      fun θ₀ θ₁ ↦ Φ 0 (θ₀ / ω₀) (u (θ₁ - ρ / (2 * Real.pi) * θ₀)) :=
  rfl

@[simp, grind =]
theorem torusOfInvariantCurve_apply (Φ : ℝ → ℝ → E → E) (ω₀ ρ : ℝ) (u : ℝ → E) (θ₀ θ₁ : ℝ) :
    torusOfInvariantCurve Φ ω₀ ρ u θ₀ θ₁ =
      Φ 0 (θ₀ / ω₀) (u (θ₁ - ρ / (2 * Real.pi) * θ₀)) :=
  rfl

/-- Lifting a stroboscopic invariant curve `u` of `Φ 0 (2π / ω₀)` with rotation number `ρ` yields
a `2π`-periodic quasi-periodic torus `torusOfInvariantCurve Φ ω₀ ρ u` with frequencies
`(ω₀, ρ * ω₀ / (2π))`. -/
theorem isQuasiPeriodicTorus_of_isInvariantCurve {Φ : ℝ → ℝ → E → E} {ω₀ ρ : ℝ} {u : ℝ → E}
    (hω₀ : ω₀ ≠ 0) (hΦ : IsTwoTimeCocycle Φ (2 * Real.pi / ω₀))
    (hu : IsInvariantCurve (Φ 0 (2 * Real.pi / ω₀)) ρ u) :
    IsQuasiPeriodicTorus Φ (torusOfInvariantCurve Φ ω₀ ρ u) ω₀ (ρ * ω₀ / (2 * Real.pi)) := by
  set T : ℝ := 2 * Real.pi / ω₀
  refine ⟨fun θ₁ θ₀ ↦ ?_, fun θ₀ θ₁ ↦ ?_, fun s t θ₁ ↦ ?_⟩
  · simp only [torusOfInvariantCurve_apply]
    have hdiv : (θ₀ + 2 * Real.pi) / ω₀ = θ₀ / ω₀ + T := by
      simp [T, add_div]
    have harg : θ₁ - ρ / (2 * Real.pi) * (θ₀ + 2 * Real.pi) =
        θ₁ - ρ / (2 * Real.pi) * θ₀ - ρ := by
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      field_simp [hpi]
      ring
    rw [hdiv, harg]
    set z : E := u (θ₁ - ρ / (2 * Real.pi) * θ₀ - ρ)
    have hinv : u (θ₁ - ρ / (2 * Real.pi) * θ₀) = Φ 0 T z := by
      simpa [z, T, sub_add_cancel] using (hu.2 (θ₁ - ρ / (2 * Real.pi) * θ₀ - ρ)).symm
    have hper : Φ 0 (θ₀ / ω₀) (Φ 0 T z) = Φ T (θ₀ / ω₀ + T) (Φ 0 T z) := by
      simpa [zero_add] using (hΦ.2.2 0 (θ₀ / ω₀) (Φ 0 T z)).symm
    have hcomp : Φ T (θ₀ / ω₀ + T) (Φ 0 T z) = Φ 0 (θ₀ / ω₀ + T) z :=
      hΦ.2.1 0 T (θ₀ / ω₀ + T) z
    rw [hinv, hper, hcomp]
  · simp only [torusOfInvariantCurve_apply]
    have harg : θ₁ + 2 * Real.pi - ρ / (2 * Real.pi) * θ₀ =
        (θ₁ - ρ / (2 * Real.pi) * θ₀) + 2 * Real.pi := by ring
    rw [harg, hu.1]
  · simp only [torusOfInvariantCurve_apply]
    rw [mul_div_cancel_left₀ _ hω₀, mul_div_cancel_left₀ _ hω₀, hΦ.2.1 0 s (s + t)]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have harg :
        θ₁ + ρ * ω₀ / (2 * Real.pi) * t - ρ / (2 * Real.pi) * (ω₀ * (s + t)) =
          θ₁ - ρ / (2 * Real.pi) * (ω₀ * s) := by
      field_simp [hpi]
      ring
    rw [harg]

/-- Specialization of `isQuasiPeriodicTorus_of_isInvariantCurve` to `TauCeti.timeDependentFlow`
of a `(2π / ω₀)`-periodic globally Lipschitz vector field. -/
theorem isQuasiPeriodicTorus_timeDependentFlow_of_isInvariantCurve
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (v : ℝ → F → F) {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    {ω₀ ρ : ℝ} (hω₀ : ω₀ ≠ 0)
    (hper : ∀ t x, v (t + 2 * Real.pi / ω₀) x = v t x)
    {u : ℝ → F} (hu : IsInvariantCurve (TauCeti.timeDependentFlow v hv 0 (2 * Real.pi / ω₀)) ρ u) :
    IsQuasiPeriodicTorus (TauCeti.timeDependentFlow v hv)
      (torusOfInvariantCurve (TauCeti.timeDependentFlow v hv) ω₀ ρ u)
      ω₀ (ρ * ω₀ / (2 * Real.pi)) :=
  isQuasiPeriodicTorus_of_isInvariantCurve hω₀
    (isTwoTimeCocycle_timeDependentFlow v hv (fun t x ↦ by
      simpa [add_div] using hper t x))
    hu

/-- Any phase shift `θ ↦ u (θ + δ)` of an invariant curve is again an invariant curve with the
same rotation number. -/
theorem isInvariantCurve_phaseShift {φT : E → E} {ρ : ℝ} {u : ℝ → E}
    (hu : IsInvariantCurve φT ρ u) (δ : ℝ) :
    IsInvariantCurve φT ρ (fun θ ↦ u (θ + δ)) := by
  refine ⟨hu.1.add_const δ, fun θ ↦ ?_⟩
  rw [hu.2 (θ + δ), add_right_comm]

/-- 2:1 resonant symmetry: if `u` is an invariant curve of the two-step iterate `φT ∘ φT` at
rotation number `ρ`, then its image `φT ∘ u` is also an invariant curve of `φT ∘ φT` at `ρ`. -/
theorem isInvariantCurve_twoStep_symm {φT : E → E} {ρ : ℝ} {u : ℝ → E}
    (hu : IsInvariantCurve (φT ∘ φT) ρ u) :
    IsInvariantCurve (φT ∘ φT) ρ (φT ∘ u) := by
  refine ⟨hu.1.comp φT, fun θ ↦ ?_⟩
  simpa [Function.comp_apply] using congrArg φT (hu.2 θ)

end ToriAndCurves

/-! ### 2. Normal Behavior, Generalized Eigenvalue Problem, and Fourier Modes -/

section EigenvalueProblem

/-- Rotation operator on periodic curves: `(curveRotOp ρ ψ) θ = ψ (θ + ρ)`. -/
def curveRotOp {F : Type*} (ρ : ℝ) (ψ : ℝ → F) (θ : ℝ) : F :=
  ψ (θ + ρ)

/-- Defining equality for `curveRotOp`. -/
theorem curveRotOp_def {F : Type*} (ρ : ℝ) (ψ : ℝ → F) :
    curveRotOp ρ ψ = fun θ ↦ ψ (θ + ρ) :=
  rfl

@[simp, grind =]
theorem curveRotOp_apply {F : Type*} (ρ : ℝ) (ψ : ℝ → F) (θ : ℝ) :
    curveRotOp ρ ψ θ = ψ (θ + ρ) :=
  rfl

/-- Generalized eigenvalue problem `A(θ) ψ(θ) = λ R_ρ ψ(θ)` over `ℂ`, where `ψ : ℝ → F` is
nonzero and `2π`-periodic. -/
def IsCurveEigenpair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : ℝ → (F →L[ℂ] F)) (ρ : ℝ) (lam : ℂ) (ψ : ℝ → F) : Prop :=
  Function.Periodic ψ (2 * Real.pi) ∧ ψ ≠ 0 ∧ ∀ θ, A θ (ψ θ) = lam • curveRotOp ρ ψ θ

/-- Defining equality for `IsCurveEigenpair`. -/
theorem isCurveEigenpair_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : ℝ → (F →L[ℂ] F)) (ρ : ℝ) (lam : ℂ) (ψ : ℝ → F) :
    IsCurveEigenpair A ρ lam ψ =
      (Function.Periodic ψ (2 * Real.pi) ∧ ψ ≠ 0 ∧ ∀ θ, A θ (ψ θ) = lam • curveRotOp ρ ψ θ) :=
  rfl

@[simp, grind =]
theorem isCurveEigenpair_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : ℝ → (F →L[ℂ] F)) (ρ : ℝ) (lam : ℂ) (ψ : ℝ → F) :
    IsCurveEigenpair A ρ lam ψ ↔
      Function.Periodic ψ (2 * Real.pi) ∧ ψ ≠ 0 ∧ ∀ θ, A θ (ψ θ) = lam • curveRotOp ρ ψ θ :=
  Iff.rfl

/-- Real generalized eigenvalue problem `A(θ) ψ(θ) = λ R_ρ ψ(θ)` over `ℝ`, where `ψ : ℝ → E` is
nonzero and `2π`-periodic. -/
def IsRealCurveEigenpair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → (E →L[ℝ] E)) (ρ : ℝ) (lam : ℝ) (ψ : ℝ → E) : Prop :=
  Function.Periodic ψ (2 * Real.pi) ∧ ψ ≠ 0 ∧ ∀ θ, A θ (ψ θ) = lam • curveRotOp ρ ψ θ

/-- Defining equality for `IsRealCurveEigenpair`. -/
theorem isRealCurveEigenpair_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → (E →L[ℝ] E)) (ρ : ℝ) (lam : ℝ) (ψ : ℝ → E) :
    IsRealCurveEigenpair A ρ lam ψ =
      (Function.Periodic ψ (2 * Real.pi) ∧ ψ ≠ 0 ∧ ∀ θ, A θ (ψ θ) = lam • curveRotOp ρ ψ θ) :=
  rfl

@[simp, grind =]
theorem isRealCurveEigenpair_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → (E →L[ℝ] E)) (ρ : ℝ) (lam : ℝ) (ψ : ℝ → E) :
    IsRealCurveEigenpair A ρ lam ψ ↔
      Function.Periodic ψ (2 * Real.pi) ∧ ψ ≠ 0 ∧ ∀ θ, A θ (ψ θ) = lam • curveRotOp ρ ψ θ :=
  Iff.rfl

/-- Spectral circle invariance: if `(λ, ψ)` is a generalized eigenpair of `(A, ρ)`, then for
every integer `k : ℤ`, `(e^{-i k ρ} λ, θ ↦ e^{i k θ} • ψ(θ))` is also a generalized eigenpair
of `(A, ρ)`. -/
theorem isCurveEigenpair_cexp_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : ℝ → (F →L[ℂ] F)} {ρ : ℝ} {lam : ℂ} {ψ : ℝ → F}
    (hψ : IsCurveEigenpair A ρ lam ψ) (k : ℤ) :
    IsCurveEigenpair A ρ (Complex.exp (-(k : ℂ) * Complex.I * ρ) * lam)
      (fun θ ↦ Complex.exp ((k : ℂ) * Complex.I * θ) • ψ θ) := by
  refine ⟨fun θ ↦ ?_, ?_, fun θ ↦ ?_⟩
  · dsimp only
    have hexp : Complex.exp ((k : ℂ) * Complex.I * ↑(θ + 2 * Real.pi)) =
        Complex.exp ((k : ℂ) * Complex.I * θ) := by
      have hmul : (k : ℂ) * Complex.I * ↑(θ + 2 * Real.pi) =
          (k : ℂ) * Complex.I * θ + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [hmul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, hψ.1 θ]
  · intro hzero
    apply hψ.2.1
    funext θ
    have hθ : Complex.exp ((k : ℂ) * Complex.I * θ) • ψ θ = 0 := congrFun hzero θ
    exact (smul_eq_zero.mp hθ).resolve_left (Complex.exp_ne_zero _)
  · rw [map_smul, hψ.2.2 θ, curveRotOp_apply, curveRotOp_apply, smul_smul, smul_smul]
    congr 1
    have hadd : Complex.exp (-(k : ℂ) * Complex.I * ρ) *
        Complex.exp ((k : ℂ) * Complex.I * ↑(θ + ρ)) =
        Complex.exp ((k : ℂ) * Complex.I * θ) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      Complex.exp ((k : ℂ) * Complex.I * θ) * lam =
          (Complex.exp (-(k : ℂ) * Complex.I * ρ) *
            Complex.exp ((k : ℂ) * Complex.I * ↑(θ + ρ))) * lam := by rw [hadd]
      _ = (Complex.exp (-(k : ℂ) * Complex.I * ρ) * lam) *
          Complex.exp ((k : ℂ) * Complex.I * ↑(θ + ρ)) := by ring

/-- The `j`-th Fourier coefficient of a `2π`-periodic curve `ψ : ℝ → F`:
`(2π)⁻¹ • ∫ θ in 0..2π, e^{-i j θ} • ψ θ`. -/
noncomputable def curveFourierCoeff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ψ : ℝ → F) (j : ℤ) : F :=
  (2 * Real.pi)⁻¹ •
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(j : ℂ) * Complex.I * θ) • ψ θ

/-- Defining equality for `curveFourierCoeff`. -/
theorem curveFourierCoeff_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ψ : ℝ → F) (j : ℤ) :
    curveFourierCoeff ψ j = (2 * Real.pi)⁻¹ •
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(j : ℂ) * Complex.I * θ) • ψ θ :=
  rfl

/-- Multiplying `ψ` by the Fourier mode `θ ↦ e^{i k θ}` shifts Fourier coefficients by `k`. -/
theorem curveFourierCoeff_cexp_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ψ : ℝ → F) (k j : ℤ) :
    curveFourierCoeff (fun θ ↦ Complex.exp ((k : ℂ) * Complex.I * θ) • ψ θ) j =
      curveFourierCoeff ψ (j - k) := by
  simp only [curveFourierCoeff_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Applying the rotation operator `curveRotOp ρ` to a `2π`-periodic curve multiplies the `j`-th
Fourier coefficient by `e^{i j ρ}`. -/
theorem curveFourierCoeff_curveRotOp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ψ : ℝ → F) (hψ : Function.Periodic ψ (2 * Real.pi)) (ρ : ℝ) (j : ℤ) :
    curveFourierCoeff (curveRotOp ρ ψ) j =
      Complex.exp ((j : ℂ) * Complex.I * ρ) • curveFourierCoeff ψ j := by
  simp only [curveFourierCoeff_def, curveRotOp_apply]
  have hint :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(j : ℂ) * Complex.I * θ) • ψ (θ + ρ)) =
        Complex.exp ((j : ℂ) * Complex.I * ρ) •
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(j : ℂ) * Complex.I * θ) • ψ θ := by
    have hrewrite :
        (fun θ : ℝ ↦ Complex.exp (-(j : ℂ) * Complex.I * θ) • ψ (θ + ρ)) =
          fun θ : ℝ ↦ Complex.exp ((j : ℂ) * Complex.I * ρ) •
            (Complex.exp (-(j : ℂ) * Complex.I * ↑(θ + ρ)) • ψ (θ + ρ)) := by
      funext θ
      rw [smul_smul, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hrewrite, intervalIntegral.integral_smul]
    congr 1
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u : ℝ ↦ Complex.exp (-(j : ℂ) * Complex.I * u) • ψ u) ρ
      (a := 0) (b := 2 * Real.pi)
    rw [hcomp]
    have hper : Function.Periodic (fun u : ℝ ↦ Complex.exp (-(j : ℂ) * Complex.I * u) • ψ u)
        (2 * Real.pi) := by
      intro u
      dsimp only
      have hexp : Complex.exp (-(j : ℂ) * Complex.I * ↑(u + 2 * Real.pi)) =
          Complex.exp (-(j : ℂ) * Complex.I * u) := by
        have hmul : -(j : ℂ) * Complex.I * ↑(u + 2 * Real.pi) =
            -(j : ℂ) * Complex.I * u + (-(j : ℂ)) * (2 * Real.pi * Complex.I) := by
          push_cast
          ring
        rw [hmul, Complex.exp_add]
        have hperexp : Complex.exp ((-(j : ℂ)) * (2 * Real.pi * Complex.I)) = 1 := by
          simpa using Complex.exp_int_mul_two_pi_mul_I (-j)
        rw [hperexp, mul_one]
      rw [hexp, hψ u]
    have hperint := hper.intervalIntegral_add_eq ρ 0
    rw [zero_add, add_comm ρ (2 * Real.pi)] at hperint
    simpa [zero_add, neg_mul] using hperint
  rw [hint, smul_comm]

/-- Weighted tail truncation error `TE(c, N) = ∑_{|j| > N} ‖c_j‖ |j|`. -/
noncomputable def curveTruncationError {F : Type*} [NormedAddCommGroup F]
    (c : ℤ → F) (N : ℕ) : ℝ :=
  ∑' j : {j : ℤ // N < j.natAbs}, ‖c j.1‖ * (j.1.natAbs : ℝ)

/-- Defining equality for `curveTruncationError`. -/
theorem curveTruncationError_def {F : Type*} [NormedAddCommGroup F]
    (c : ℤ → F) (N : ℕ) :
    curveTruncationError c N =
      ∑' j : {j : ℤ // N < j.natAbs}, ‖c j.1‖ * (j.1.natAbs : ℝ) :=
  rfl

/-- Every term in `curveTruncationError` is nonnegative, so `curveTruncationError c N ≥ 0`. -/
theorem curveTruncationError_nonneg {F : Type*} [NormedAddCommGroup F]
    (c : ℤ → F) (N : ℕ) : 0 ≤ curveTruncationError c N :=
  tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)

/-- Increasing the truncation cutoff decreases `curveTruncationError`, provided the series is
summable at the smaller cutoff. -/
theorem curveTruncationError_anti {F : Type*} [NormedAddCommGroup F]
    {c : ℤ → F} {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (hs : Summable fun j : {j : ℤ // N₁ < j.natAbs} ↦ ‖c j.1‖ * (j.1.natAbs : ℝ)) :
    curveTruncationError c N₂ ≤ curveTruncationError c N₁ := by
  let f : {j : ℤ // N₁ < j.natAbs} → ℝ := fun j ↦ ‖c j.1‖ * (j.1.natAbs : ℝ)
  let inc : {j : ℤ // N₂ < j.natAbs} → {j : ℤ // N₁ < j.natAbs} :=
    fun j ↦ ⟨j.1, hN.trans_lt j.2⟩
  have hinc : Injective inc := fun a b h ↦ by
    cases a
    cases b
    simp only [inc, Subtype.mk.injEq] at h
    subst h
    rfl
  have hle : ∀ j : {j : ℤ // N₁ < j.natAbs}, 0 ≤ f j := fun j ↦
    mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  have hsub : Summable (f ∘ inc) := hs.comp_injective hinc
  simpa [curveTruncationError, f, inc] using
    hsub.tsum_le_tsum_of_inj inc hinc (fun j _ ↦ hle j) (fun _ ↦ le_rfl) hs

/-- Unity tangent eigenpair along the curve: if `u` is a differentiable `2π`-periodic invariant
curve of `φT` at rotation number `ρ` with `deriv u ≠ 0`, and `φT` is differentiable at every
`u θ`, then `(1, deriv u)` is a real generalized eigenpair of `θ ↦ fderiv ℝ φT (u θ)`. -/
theorem isRealCurveEigenpair_one_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φT : E → E} {ρ : ℝ} {u : ℝ → E}
    (hu : IsInvariantCurve φT ρ u)
    (hudiff : Differentiable ℝ u)
    (hφdiff : ∀ θ, DifferentiableAt ℝ φT (u θ))
    (hne : deriv u ≠ 0) :
    IsRealCurveEigenpair (fun θ ↦ fderiv ℝ φT (u θ)) ρ 1 (deriv u) := by
  refine ⟨fun θ ↦ ?_, hne, fun θ ↦ ?_⟩
  · have heq : (fun t ↦ u (t + 2 * Real.pi)) = u := funext hu.1
    calc
      deriv u (θ + 2 * Real.pi) = deriv (fun t ↦ u (t + 2 * Real.pi)) θ :=
        (deriv_comp_add_const (f := u) (a := 2 * Real.pi) (x := θ)).symm
      _ = deriv u θ := by rw [heq]
  · have hcomp : HasDerivAt (fun t ↦ φT (u t)) (fderiv ℝ φT (u θ) (deriv u θ)) θ :=
      (hφdiff θ).hasFDerivAt.comp_hasDerivAt θ (hudiff θ).hasDerivAt
    have hshift : HasDerivAt (fun t ↦ u (t + ρ)) (deriv u (θ + ρ)) θ := by
      simpa using (hudiff (θ + ρ)).hasDerivAt.comp_add_const θ ρ
    have heq : (fun t ↦ φT (u t)) = fun t ↦ u (t + ρ) := funext hu.2
    rw [heq] at hcomp
    simpa [curveRotOp_apply] using hcomp.unique hshift

/-- Unity tangent eigenpair along a one-parameter family: if `s ↦ u s` is a family of
`2π`-periodic invariant curves of `φT` at fixed rotation number `ρ`, and at `s₀` the derivative
`∂_s u(s₀, θ) = v θ` exists for all `θ` with `v ≠ 0`, then `(1, v)` is a real generalized
eigenpair of `θ ↦ fderiv ℝ φT (u s₀ θ)`. -/
theorem isRealCurveEigenpair_one_family_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φT : E → E} {ρ s₀ : ℝ} {u : ℝ → ℝ → E} {v : ℝ → E}
    (hu : ∀ s, IsInvariantCurve φT ρ (u s))
    (hφdiff : ∀ θ, DifferentiableAt ℝ φT (u s₀ θ))
    (hv : ∀ θ, HasDerivAt (fun s ↦ u s θ) (v θ) s₀)
    (hne : v ≠ 0) :
    IsRealCurveEigenpair (fun θ ↦ fderiv ℝ φT (u s₀ θ)) ρ 1 v := by
  refine ⟨fun θ ↦ ?_, hne, fun θ ↦ ?_⟩
  · have h1 := hv (θ + 2 * Real.pi)
    have h2 : HasDerivAt (fun s ↦ u s (θ + 2 * Real.pi)) (v θ) s₀ := by
      simpa only [(hu · |>.1 θ)] using hv θ
    exact h1.unique h2
  · have hcomp : HasDerivAt (fun s ↦ φT (u s θ)) (fderiv ℝ φT (u s₀ θ) (v θ)) s₀ :=
      (hφdiff θ).hasFDerivAt.comp_hasDerivAt s₀ (hv θ)
    have hshift : HasDerivAt (fun s ↦ φT (u s θ)) (v (θ + ρ)) s₀ := by
      simpa only [(hu · |>.2 θ)] using hv (θ + ρ)
    simpa [curveRotOp_apply] using hcomp.unique hshift

end EigenvalueProblem

/-! ### 3. Hyperbolic Invariant Manifolds and Fundamental Cylinder -/

section FundamentalCylinder

/-- First-order derivative of the normal perturbation `h ↦ φT (u θ + h • ψ θ)` at `h = 0`,
given an eigenfunction `ψ` satisfying `DφT(u θ)(ψ θ) = λ ψ(θ + ρ)`. -/
theorem fundamentalCylinder_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φT : E → E} {ρ lam : ℝ} {u ψ : ℝ → E} {θ : ℝ}
    (hφdiff : DifferentiableAt ℝ φT (u θ))
    (heig : fderiv ℝ φT (u θ) (ψ θ) = lam • ψ (θ + ρ)) :
    HasDerivAt (fun h : ℝ ↦ φT (u θ + h • ψ θ)) (lam • ψ (θ + ρ)) 0 := by
  have hline : HasDerivAt (fun h : ℝ ↦ u θ + h • ψ θ) (ψ θ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ψ θ) |>.const_add (u θ)
  have hcomp : HasDerivAt (fun h : ℝ ↦ φT (u θ + h • ψ θ))
      (fderiv ℝ φT (u θ) (ψ θ)) 0 :=
    hφdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  simpa [heig] using hcomp

/-- Linearization error bound on the fundamental cylinder along an invariant curve:
`φT (u θ + h • ψ θ) - (u (θ + ρ) + (h * λ) • ψ (θ + ρ)) = o(h)` as `h → 0`. -/
theorem fundamentalCylinder_isLittleO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φT : E → E} {ρ lam : ℝ} {u ψ : ℝ → E} {θ : ℝ}
    (hu : IsInvariantCurve φT ρ u)
    (hφdiff : DifferentiableAt ℝ φT (u θ))
    (heig : fderiv ℝ φT (u θ) (ψ θ) = lam • ψ (θ + ρ)) :
    (fun h : ℝ ↦ φT (u θ + h • ψ θ) - (u (θ + ρ) + (h * lam) • ψ (θ + ρ))) =o[𝓝 (0 : ℝ)]
      (fun h : ℝ ↦ h) := by
  have hderiv := fundamentalCylinder_hasDerivAt hφdiff heig
  have ho := hasDerivAt_iff_isLittleO_nhds_zero.mp hderiv
  refine ho.congr_left fun h ↦ ?_
  simp [hu.2 θ, mul_smul, sub_add_eq_sub_sub]

/-- Unstable fundamental-cylinder partition: for `λ > 1` and `h₀ > 0`, every `x > 0` has a
unique integer `k` and fundamental-domain coordinate `h ∈ [h₀, λ * h₀)` with `x = λ ^ k * h`. -/
theorem fundamentalCylinder_partition {lam h₀ x : ℝ}
    (hlam : 1 < lam) (hh₀ : 0 < h₀) (hx : 0 < x) :
    ∃! p : ℤ × ℝ, p.2 ∈ Set.Ico h₀ (lam * h₀) ∧ x = lam ^ p.1 * p.2 := by
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_mem_Ico_zpow (div_pos hx hh₀) hlam
  have hk_lo' : h₀ ≤ x / lam ^ k := by
    rwa [le_div_iff₀ (zpow_pos hlam_pos k), mul_comm, ← le_div_iff₀ hh₀]
  have hk_hi' : x / lam ^ k < lam * h₀ := by
    rw [div_lt_iff₀ (zpow_pos hlam_pos k)]
    have := (div_lt_iff₀ hh₀).mp (by
      simpa [zpow_add_one₀ hlam_pos.ne'] using hk_hi)
    nlinarith [zpow_pos hlam_pos k]
  refine ⟨(k, x / lam ^ k), ⟨⟨hk_lo', hk_hi'⟩, ?_⟩, ?_⟩
  · rw [mul_div_cancel₀ _ (zpow_ne_zero k hlam_pos.ne')]
  · rintro ⟨k', h'⟩ ⟨⟨hh'_lo, hh'_hi⟩, hx_eq⟩
    have hlt_pow : lam ^ k' < lam ^ (k + 1) := by
      have h1 : lam ^ k' * h₀ ≤ x := by
        rw [hx_eq]
        exact mul_le_mul_of_nonneg_left hh'_lo (zpow_nonneg hlam_pos.le k')
      have h2 : x < lam ^ (k + 1) * h₀ := (div_lt_iff₀ hh₀).mp hk_hi
      exact (mul_lt_mul_iff_left₀ hh₀).mp (h1.trans_lt h2)
    have hlt_pow' : lam ^ k < lam ^ (k' + 1) := by
      have h1 : lam ^ k * h₀ ≤ x := (le_div_iff₀ hh₀).mp hk_lo
      have h2 : x < lam ^ (k' + 1) * h₀ := by
        rw [hx_eq, zpow_add_one₀ hlam_pos.ne']
        have hmul : lam ^ k' * h' < lam ^ k' * (lam * h₀) :=
          mul_lt_mul_of_pos_left hh'_hi (zpow_pos hlam_pos k')
        linarith
      exact (mul_lt_mul_iff_left₀ hh₀).mp (h1.trans_lt h2)
    have hk_le : k' ≤ k := Int.lt_add_one_iff.mp ((zpow_lt_zpow_iff_right₀ hlam).mp hlt_pow)
    have hk_ge : k ≤ k' := Int.lt_add_one_iff.mp ((zpow_lt_zpow_iff_right₀ hlam).mp hlt_pow')
    have hk_eq : k' = k := le_antisymm hk_le hk_ge
    subst hk_eq
    have hh_eq : h' = x / lam ^ k' := by
      rw [hx_eq, mul_comm (lam ^ k') h', mul_div_cancel_right₀ h' (zpow_ne_zero k' hlam_pos.ne')]
    exact Prod.ext rfl hh_eq

/-- Stable fundamental-cylinder partition: for `0 < λₛ < 1` and `h₀ > 0`, every `x > 0` has a
unique integer `k` and fundamental-domain coordinate `h ∈ [h₀, h₀ / λₛ)` with `x = λₛ ^ k * h`. -/
theorem fundamentalCylinder_partition_stable {lam_s h₀ x : ℝ}
    (hlam_pos : 0 < lam_s) (hlam_lt : lam_s < 1) (hh₀ : 0 < h₀) (hx : 0 < x) :
    ∃! p : ℤ × ℝ, p.2 ∈ Set.Ico h₀ (h₀ / lam_s) ∧ x = lam_s ^ p.1 * p.2 := by
  have hinv_gt : 1 < lam_s⁻¹ := one_lt_inv_iff₀.mpr ⟨hlam_pos, hlam_lt⟩
  obtain ⟨⟨k, h⟩, ⟨hh_mem, hx_eq⟩, huniq⟩ := fundamentalCylinder_partition hinv_gt hh₀ hx
  have hh_mem' : h ∈ Set.Ico h₀ (h₀ / lam_s) := by
    simpa [div_eq_mul_inv, mul_comm] using hh_mem
  have hx_eq' : x = lam_s ^ (-k) * h := by
    simpa [inv_zpow, zpow_neg] using hx_eq
  refine ⟨(-k, h), ⟨hh_mem', hx_eq'⟩, ?_⟩
  rintro ⟨k', h'⟩ ⟨hh'_mem, hx'_eq⟩
  have hpair := huniq (-k', h') ⟨by simpa [div_eq_mul_inv, mul_comm] using hh'_mem,
    by simpa [inv_zpow, zpow_neg] using hx'_eq⟩
  have hk' : (-k' : ℤ) = k := congrArg Prod.fst hpair
  have hh' : h' = h := congrArg Prod.snd hpair
  exact Prod.ext (neg_eq_iff_eq_neg.mp hk') hh'

end FundamentalCylinder

/-! ### 4. Planar Codimension Dimension Count -/

section Codimension

/-- In a 5-dimensional real vector space `V` (representing a planar 4D spatial + 1D temporal
extended phase space), two transverse 3-dimensional subspaces `W_cs` and `W_cu` (`W_cs ⊔ W_cu = ⊤`)
intersect in a 1-dimensional subspace (`dim(W_cs ∩ W_cu) = 1`). -/
theorem transverse_subspace_codim_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hV : Module.finrank ℝ V = 5)
    {W_cs W_cu : Submodule ℝ V}
    (hcs : Module.finrank ℝ W_cs = 3)
    (hcu : Module.finrank ℝ W_cu = 3)
    (htrans : W_cs ⊔ W_cu = ⊤) :
    Module.finrank ℝ (W_cs ⊓ W_cu : Submodule ℝ V) = 1 := by
  have hfin_cs : FiniteDimensional ℝ W_cs := .of_finrank_eq_succ hcs
  have hfin_cu : FiniteDimensional ℝ W_cu := .of_finrank_eq_succ hcu
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W_cs W_cu
  rw [htrans, finrank_top, hV, hcs, hcu] at hsum
  omega

end Codimension

end Papers.arxiv_2402_18081
