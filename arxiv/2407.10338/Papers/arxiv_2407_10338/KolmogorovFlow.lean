module

/- Source paper provenance (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiazhong Mei and J. Nathan Kutz,
   "Long Sequence Decoder Network for Mobile Sensing", arXiv:2407.10338 (v1),
   https://arxiv.org/abs/2407.10338v1. Dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   definitions, statements, and proofs formalized in Lean 4; no endorsement by the original
   authors is implied.
-/

public import PaperLib.Analysis.PDE.PlanarBiotSavart

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Two-Dimensional Kolmogorov Flow and Passive Mobile Sensor Trajectories (`arXiv:2407.10338`)

Formalization of the two-dimensional periodic Kolmogorov flow system, passive mobile sensor
kinematics, exact laminar shear-flow solutions, vorticity calculus, sharpness witnesses, and
discretization setup parameters from Jiazhong Mei and J. Nathan Kutz, *Long Sequence Decoder
Network for Mobile Sensing* (`3-results.tex`, Section 3.3,
`arXiv:2407.10338v1`, CC0 1.0).

Built directly on `EuclideanSpace ℝ (Fin 2)` using `TauCeti.PDE.IsClassicalNavierStokesOn`,
`TauCeti.PDE.IsClassicalDivergenceFreeOn`, `TauCeti.PDE.pointwiseDiv`,
`TauCeti.PDE.directionalConvection`, `TauCeti.PDE.planarShearVelocity` from
`PaperLib.Analysis.PDE.IncompressibleFluid`, and `TauCeti.PDE.scalarCurl2D` from
`PaperLib.Analysis.PDE.PlanarBiotSavart`.

## Main declarations

* `MobileSensing.IsDoublyPeriodic`: spatial double periodicity on $\mathbb{R}^2$ in both
  coordinate directions, with integer-lattice wrapping (`int_mul`, `shift_int_pair`).
* `MobileSensing.kolmogorovForce`: sinusoidal Kolmogorov body force
  $(t, x) \mapsto (\mathrm{amp}\,\sin(k x_1), 0)$, with smoothness, divergence-freeness, and
  double periodicity for $k \neq 0$.
* `MobileSensing.IsClassicalKolmogorovFlow`: classical doubly periodic 2D Navier–Stokes solutions
  driven by `MobileSensing.kolmogorovForce` on $I \times \mathbb{R}^2$.
* `MobileSensing.kolmogorovLaminarVelocity`, `MobileSensing.isClassicalKolmogorovFlow_laminar`,
  `MobileSensing.isClassicalKolmogorovFlow_laminar_int_mul`: exact steady-state laminar Kolmogorov
  shear solution $u(x) = (\frac{\mathrm{amp}}{\nu k^2} \sin(k x_1), 0)$ with zero pressure on
  extended periodic domains $L = m \cdot (2\pi / k)$ ($\nu \neq 0$, $k \neq 0$).
* `MobileSensing.kolmogorovLaminarVorticity`,
  `MobileSensing.kolmogorovLaminarVorticity_eq_deriv_sub`,
  `MobileSensing.scalarCurl2D_kolmogorovLaminarVelocity`: exact 2D vorticity
  $\omega(x) = -\frac{\mathrm{amp}}{\nu k}\cos(k x_1)$ verified via `HasDerivAt` and
  `TauCeti.PDE.scalarCurl2D`.
* `MobileSensing.kolmogorovLaminarTrajectory`,
  `MobileSensing.hasDerivAt_kolmogorovLaminarTrajectory`,
  `MobileSensing.kolmogorovLaminarVorticity_kolmogorovLaminarTrajectory`: exact passive mobile
  sensor trajectories solving $\dot{q}(t) = u(q(t))$ and conserving vorticity.
* `MobileSensing.not_isClassicalKolmogorovFlow_zero`,
  `MobileSensing.not_isClassicalKolmogorovFlow_zero_viscosity_shear`,
  `MobileSensing.not_isDoublyPeriodic_half_period_kolmogorovLaminarVelocity`: sharpness witnesses.
* `MobileSensing.kolmogorovGridSize`, `MobileSensing.kolmogorovDuration`,
  `MobileSensing.kolmogorovDt`, `MobileSensing.kolmogorovSteps`,
  `MobileSensing.kolmogorovEvalSteps`, `MobileSensing.kolmogorovTrainSamples`,
  `MobileSensing.kolmogorovValSamples`, `MobileSensing.kolmogorovTestSamples`: Section 3.3
  discretization and dataset split constants with consistency identities.

## Source correspondence

- Source file: `3-results.tex`, Section 3.3 (`\subsection{Kolmogorov
  flow}`, lines 254–280).
- Governing 2D periodic Navier–Stokes equations (lines 256–262): `MobileSensing.kolmogorovForce`,
  `MobileSensing.IsDoublyPeriodic`, `MobileSensing.IsClassicalKolmogorovFlow`,
  `MobileSensing.isClassicalKolmogorovFlow_laminar`,
  `MobileSensing.isClassicalKolmogorovFlow_laminar_int_mul`, and
  `MobileSensing.not_isClassicalKolmogorovFlow_zero`.
- Vorticity modeling and passive mobile sensor trajectory with bidirectional wrapping (lines
  263–267): `MobileSensing.kolmogorovLaminarVorticity`,
  `MobileSensing.kolmogorovLaminarTrajectory`,
  `MobileSensing.hasDerivAt_kolmogorovLaminarTrajectory`, and
  `MobileSensing.kolmogorovLaminarVorticity_kolmogorovLaminarTrajectory`.
- Discretization, sampling schedule, and dataset split (lines 263–271):
  `MobileSensing.kolmogorovGridSize`, `MobileSensing.kolmogorovDuration`,
  `MobileSensing.kolmogorovDt`, `MobileSensing.kolmogorovSteps`,
  `MobileSensing.kolmogorovEvalSteps`, `MobileSensing.kolmogorovTrainSamples`,
  `MobileSensing.kolmogorovValSamples`, `MobileSensing.kolmogorovTestSamples`, and
  `MobileSensing.kolmogorovSampleTime`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace MobileSensing

open InnerProductSpace Laplacian Set
open scoped ContDiff Gradient

/-! ### Double periodicity and planar wrapping -/

/-- A map $g : \mathbb{R}^2 \to \alpha$ is doubly periodic with period $L$ if translating by $L$
along either standard coordinate vector leaves $g$ invariant everywhere. -/
def IsDoublyPeriodic {α : Type*} (L : ℝ) (g : EuclideanSpace ℝ (Fin 2) → α) : Prop :=
  ∀ x, g (x + L • EuclideanSpace.single 0 1) = g x ∧
    g (x + L • EuclideanSpace.single 1 1) = g x

/-- Definitional expansion of `IsDoublyPeriodic`. -/
theorem isDoublyPeriodic_def {α : Type*} (L : ℝ) (g : EuclideanSpace ℝ (Fin 2) → α) :
    IsDoublyPeriodic L g ↔
      ∀ x, g (x + L • EuclideanSpace.single 0 1) = g x ∧
        g (x + L • EuclideanSpace.single 1 1) = g x := Iff.rfl

/-- Characterization of double periodicity on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem isDoublyPeriodic_iff {α : Type*} {L : ℝ} {g : EuclideanSpace ℝ (Fin 2) → α} :
    IsDoublyPeriodic L g ↔
      ∀ x, g (x + L • EuclideanSpace.single 0 1) = g x ∧
        g (x + L • EuclideanSpace.single 1 1) = g x := Iff.rfl

/-- Translation invariance along the first coordinate axis for a doubly periodic map. -/
theorem IsDoublyPeriodic.shift_zero {α : Type*} {L : ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → α} (hg : IsDoublyPeriodic L g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    g (x + L • EuclideanSpace.single 0 1) = g x := (hg x).1

/-- Translation invariance along the second coordinate axis for a doubly periodic map. -/
theorem IsDoublyPeriodic.shift_one {α : Type*} {L : ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → α} (hg : IsDoublyPeriodic L g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    g (x + L • EuclideanSpace.single 1 1) = g x := (hg x).2

/-- Every constant function on $\mathbb{R}^2$ is doubly periodic with any period $L$. -/
theorem isDoublyPeriodic_const {α : Type*} (L : ℝ) (c : α) :
    IsDoublyPeriodic L (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) :=
  fun _ ↦ ⟨rfl, rfl⟩

private lemma shift_int_eq {α : Type*} {g : EuclideanSpace ℝ (Fin 2) → α}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ∀ x, g (x + v) = g x) (m : ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    g (x + (m : ℝ) • v) = g x := by
  have hneg : ∀ y, g (y - v) = g y := fun y ↦ by
    rw [← hv (y - v), sub_add_cancel]
  induction m using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    have hstep : x + ((↑k + 1 : ℤ) : ℝ) • v = (x + ((k : ℤ) : ℝ) • v) + v := by
      push_cast
      rw [add_smul, one_smul, add_assoc]
    rw [hstep, hv, ih]
  | pred k ih =>
    have hstep : x + ((-↑k - 1 : ℤ) : ℝ) • v = (x + ((-↑k : ℤ) : ℝ) • v) - v := by
      push_cast
      rw [sub_smul, one_smul, ← add_sub_assoc]
    rw [hstep, hneg, ih]

/-- Double periodicity passes to every integer multiple $m L$ ($m \in \mathbb{Z}$) of $L$. -/
theorem IsDoublyPeriodic.int_mul {α : Type*} {L : ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → α} (hg : IsDoublyPeriodic L g) (m : ℤ) :
    IsDoublyPeriodic ((m : ℝ) * L) g := by
  intro x
  simp_rw [mul_smul]
  exact ⟨shift_int_eq hg.shift_zero m x, shift_int_eq hg.shift_one m x⟩

/-- Invariance of a doubly periodic map under simultaneous integer-lattice shifts in both
coordinate directions. -/
theorem IsDoublyPeriodic.shift_int_pair {α : Type*} {L : ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → α} (hg : IsDoublyPeriodic L g) (m₀ m₁ : ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    g (x + ((m₀ : ℝ) * L) • EuclideanSpace.single 0 1 +
      ((m₁ : ℝ) * L) • EuclideanSpace.single 1 1) = g x := by
  rw [(hg.int_mul m₁).shift_one, (hg.int_mul m₀).shift_zero]

private lemma isDoublyPeriodic_planarShearVelocity_sin_aux (c k : ℝ) (hk : k ≠ 0) :
    IsDoublyPeriodic (2 * Real.pi / k)
      (TauCeti.PDE.planarShearVelocity (fun y ↦ c * Real.sin (k * y))) := by
  intro x
  have hcoord0 :
      (x + (2 * Real.pi / k) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = x 1 := by
    simp
  have hcoord1 :
      (x + (2 * Real.pi / k) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 =
        x 1 + 2 * Real.pi / k := by
    simp
  constructor
  · rw [TauCeti.PDE.planarShearVelocity_def, TauCeti.PDE.planarShearVelocity_def, hcoord0]
  · rw [TauCeti.PDE.planarShearVelocity_def, TauCeti.PDE.planarShearVelocity_def, hcoord1]
    have harg : k * (x 1 + 2 * Real.pi / k) = k * x 1 + 2 * Real.pi := by field_simp
    rw [harg, Real.sin_add_two_pi]

/-! ### Kolmogorov sinusoidal body force -/

/-- Two-dimensional Kolmogorov sinusoidal body force
$(t, x) \mapsto (\mathrm{amp}\,\sin(k x_1), 0)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def kolmogorovForce (amp k : ℝ) (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  TauCeti.PDE.planarShearVelocity (fun y ↦ amp * Real.sin (k * y)) x

/-- Definitional expansion of `kolmogorovForce`. -/
theorem kolmogorovForce_def (amp k t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovForce amp k t x =
      TauCeti.PDE.planarShearVelocity (fun y ↦ amp * Real.sin (k * y)) x := rfl

/-- First coordinate of `kolmogorovForce`: $f(t, x)_0 = \mathrm{amp}\,\sin(k x_1)$. -/
@[simp, grind =]
theorem kolmogorovForce_apply_zero (amp k t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovForce amp k t x 0 = amp * Real.sin (k * x 1) := by
  simp [kolmogorovForce_def]

/-- Second coordinate of `kolmogorovForce`: $f(t, x)_1 = 0$. -/
@[simp, grind =]
theorem kolmogorovForce_apply_one (amp k t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovForce amp k t x 1 = 0 := by
  simp [kolmogorovForce_def]

/-- Spatial $C^n$ smoothness (including $C^\infty$) of `kolmogorovForce` at any order `n`. -/
theorem contDiff_kolmogorovForce {n : WithTop ℕ∞} (amp k t : ℝ) :
    ContDiff ℝ n (kolmogorovForce amp k t) := by
  have hψ : ContDiff ℝ ⊤ (fun y : ℝ ↦ amp * Real.sin (k * y)) :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  exact (TauCeti.PDE.contDiff_planarShearVelocity hψ).of_le le_top

/-- Joint space-time $C^n$ smoothness of `kolmogorovForce`. -/
theorem contDiff_kolmogorovForce_uncurry {n : WithTop ℕ∞} (amp k : ℝ) :
    ContDiff ℝ n (fun tx : ℝ × EuclideanSpace ℝ (Fin 2) ↦ kolmogorovForce amp k tx.1 tx.2) :=
  (contDiff_kolmogorovForce amp k 0).comp contDiff_snd

/-- Pointwise divergence of `kolmogorovForce` vanishes everywhere on $\mathbb{R}^2$. -/
theorem pointwiseDiv_kolmogorovForce (amp k t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.pointwiseDiv (kolmogorovForce amp k t) x = 0 := by
  have hdiff : DifferentiableAt ℝ (fun y : ℝ ↦ amp * Real.sin (k * y)) (x 1) :=
    ((Real.hasDerivAt_sin (k * x 1)).comp (x 1)
      ((hasDerivAt_id (x 1)).const_mul k)).const_mul amp |>.differentiableAt
  exact TauCeti.PDE.pointwiseDiv_planarShearVelocity hdiff

/-- `kolmogorovForce` is classically divergence-free on any $\Omega \subseteq \mathbb{R}^2$. -/
theorem isClassicalDivergenceFreeOn_kolmogorovForce (amp k t : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (kolmogorovForce amp k t) :=
  ⟨((contDiff_kolmogorovForce (n := ⊤) amp k t).differentiable (by simp)).differentiableOn,
    fun x _ ↦ pointwiseDiv_kolmogorovForce amp k t x⟩

/-- For $k \neq 0$, `kolmogorovForce` is doubly periodic with base period $2\pi / k$. -/
theorem isDoublyPeriodic_kolmogorovForce (amp k t : ℝ) (hk : k ≠ 0) :
    IsDoublyPeriodic (2 * Real.pi / k) (kolmogorovForce amp k t) :=
  isDoublyPeriodic_planarShearVelocity_sin_aux amp k hk

/-- For $k \neq 0$ and $m \in \mathbb{Z}$, `kolmogorovForce` is doubly periodic with extended
period $m \cdot (2\pi / k)$. -/
theorem isDoublyPeriodic_kolmogorovForce_int_mul (amp k t : ℝ) (m : ℤ) (hk : k ≠ 0) :
    IsDoublyPeriodic ((m : ℝ) * (2 * Real.pi / k)) (kolmogorovForce amp k t) :=
  (isDoublyPeriodic_kolmogorovForce amp k t hk).int_mul m

/-! ### Periodic 2D Kolmogorov flow predicate -/

/-- Classical doubly periodic 2D Kolmogorov flow solutions $(u, p)$ of the incompressible
Navier–Stokes equations with viscosity $\nu$, sinusoidal body force amplitude $\mathrm{amp}$,
wavenumber $k$, and spatial period $L$ on time interval $I \subseteq \mathbb{R}$. -/
def IsClassicalKolmogorovFlow (ν amp k L : ℝ) (I : Set ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  TauCeti.PDE.IsClassicalNavierStokesOn ν
      (fun tx ↦ kolmogorovForce amp k tx.1 tx.2) I Set.univ u p ∧
    ∀ t ∈ I, IsDoublyPeriodic L (fun x ↦ u (t, x)) ∧ IsDoublyPeriodic L (fun x ↦ p (t, x))

/-- Definitional expansion of `IsClassicalKolmogorovFlow`. -/
theorem isClassicalKolmogorovFlow_def (ν amp k L : ℝ) (I : Set ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsClassicalKolmogorovFlow ν amp k L I u p ↔
      TauCeti.PDE.IsClassicalNavierStokesOn ν
          (fun tx ↦ kolmogorovForce amp k tx.1 tx.2) I Set.univ u p ∧
        ∀ t ∈ I, IsDoublyPeriodic L (fun x ↦ u (t, x)) ∧
          IsDoublyPeriodic L (fun x ↦ p (t, x)) := Iff.rfl

/-- Characterization of classical doubly periodic 2D Kolmogorov flow solutions. -/
@[grind =]
theorem isClassicalKolmogorovFlow_iff {ν amp k L : ℝ} {I : Set ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsClassicalKolmogorovFlow ν amp k L I u p ↔
      TauCeti.PDE.IsClassicalNavierStokesOn ν
          (fun tx ↦ kolmogorovForce amp k tx.1 tx.2) I Set.univ u p ∧
        ∀ t ∈ I, IsDoublyPeriodic L (fun x ↦ u (t, x)) ∧
          IsDoublyPeriodic L (fun x ↦ p (t, x)) := Iff.rfl

/-- Extracting the classical Navier–Stokes solution predicate from a Kolmogorov flow. -/
theorem IsClassicalKolmogorovFlow.isClassicalNavierStokesOn {ν amp k L : ℝ} {I : Set ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsClassicalKolmogorovFlow ν amp k L I u p) :
    TauCeti.PDE.IsClassicalNavierStokesOn ν
      (fun tx ↦ kolmogorovForce amp k tx.1 tx.2) I Set.univ u p := h.1

/-- Spatial double periodicity of the velocity slice at any $t \in I$ for a Kolmogorov flow. -/
theorem IsClassicalKolmogorovFlow.isDoublyPeriodic_velocity {ν amp k L : ℝ} {I : Set ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsClassicalKolmogorovFlow ν amp k L I u p) {t : ℝ} (ht : t ∈ I) :
    IsDoublyPeriodic L (fun x ↦ u (t, x)) := (h.2 t ht).1

/-- Spatial double periodicity of the pressure slice at any $t \in I$ for a Kolmogorov flow. -/
theorem IsClassicalKolmogorovFlow.isDoublyPeriodic_pressure {ν amp k L : ℝ} {I : Set ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsClassicalKolmogorovFlow ν amp k L I u p) {t : ℝ} (ht : t ∈ I) :
    IsDoublyPeriodic L (fun x ↦ p (t, x)) := (h.2 t ht).2

/-- Time-interval restriction preserves `IsClassicalKolmogorovFlow`. -/
theorem IsClassicalKolmogorovFlow.mono_time {ν amp k L : ℝ} {I₁ I₂ : Set ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsClassicalKolmogorovFlow ν amp k L I₂ u p) (hsub : I₁ ⊆ I₂) :
    IsClassicalKolmogorovFlow ν amp k L I₁ u p :=
  ⟨fun t ht ↦ h.1 t (hsub ht), fun t ht ↦ h.2 t (hsub ht)⟩

/-! ### Exact laminar Kolmogorov steady-state solution and vorticity calculus -/

/-- Spatial Laplacian of a $C^2$ planar shear velocity field:
$\Delta (\mathrm{planarShearVelocity}\,\psi)(x) = (\psi''(x_1), 0)$. -/
theorem laplacian_planarShearVelocity {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (TauCeti.PDE.planarShearVelocity ψ) x =
      deriv (deriv ψ) (x 1) • EuclideanSpace.single 0 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ (TauCeti.PDE.planarShearVelocity ψ)) x :=
    ((TauCeti.PDE.contDiff_planarShearVelocity hψ).fderiv_right (m := 1) le_rfl).differentiable
      one_ne_zero x
  have hψ_diff : ∀ y : ℝ, DifferentiableAt ℝ ψ y :=
    fun y ↦ (hψ.differentiable (by norm_num)).differentiableAt
  have hψ'_diff : DifferentiableAt ℝ (deriv ψ) (x 1) := by
    have hderiv_eq : deriv ψ = fun y ↦ fderiv ℝ ψ y 1 := funext fun y ↦ by simp
    rw [hderiv_eq]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      (hψ.fderiv_right le_rfl)).differentiable one_ne_zero (x 1)
  have hslice0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (TauCeti.PDE.planarShearVelocity ψ) y (b 0)) = fun _ ↦ 0 := by
    ext y i
    rw [TauCeti.PDE.fderiv_planarShearVelocity (hψ_diff (y 1))]
    simp [b, EuclideanSpace.basisFun_apply]
  have hslice1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (TauCeti.PDE.planarShearVelocity ψ) y (b 1)) =
      TauCeti.PDE.planarShearVelocity (deriv ψ) := by
    ext y i
    rw [TauCeti.PDE.fderiv_planarShearVelocity (hψ_diff (y 1))]
    simp [b, EuclideanSpace.basisFun_apply, TauCeti.PDE.planarShearVelocity_def]
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf_diff, Fin.sum_univ_two, hslice0, hslice1]
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_add]
  rw [TauCeti.PDE.fderiv_planarShearVelocity hψ'_diff]
  simp [b, EuclideanSpace.basisFun_apply]

/-- Exact laminar steady-state velocity field of 2D Kolmogorov flow:
$u_{\mathrm{lam}}(x) = \left(\frac{\mathrm{amp}}{\nu k^2} \sin(k x_1), 0\right)$. -/
def kolmogorovLaminarVelocity (ν amp k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  TauCeti.PDE.planarShearVelocity (fun y ↦ (amp / (ν * k ^ 2)) * Real.sin (k * y)) x

/-- Definitional expansion of `kolmogorovLaminarVelocity`. -/
theorem kolmogorovLaminarVelocity_def (ν amp k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovLaminarVelocity ν amp k x =
      TauCeti.PDE.planarShearVelocity (fun y ↦ (amp / (ν * k ^ 2)) * Real.sin (k * y)) x := rfl

/-- First coordinate of `kolmogorovLaminarVelocity`:
$u_{\mathrm{lam}}(x)_0 = \frac{\mathrm{amp}}{\nu k^2}\sin(k x_1)$. -/
@[simp, grind =]
theorem kolmogorovLaminarVelocity_apply_zero (ν amp k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovLaminarVelocity ν amp k x 0 = (amp / (ν * k ^ 2)) * Real.sin (k * x 1) := by
  simp [kolmogorovLaminarVelocity_def]

/-- Second coordinate of `kolmogorovLaminarVelocity`: $u_{\mathrm{lam}}(x)_1 = 0$. -/
@[simp, grind =]
theorem kolmogorovLaminarVelocity_apply_one (ν amp k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovLaminarVelocity ν amp k x 1 = 0 := by
  simp [kolmogorovLaminarVelocity_def]

/-- $C^n$ smoothness (including $C^\infty$) of `kolmogorovLaminarVelocity` at any order `n`. -/
theorem contDiff_kolmogorovLaminarVelocity {n : WithTop ℕ∞} (ν amp k : ℝ) :
    ContDiff ℝ n (kolmogorovLaminarVelocity ν amp k) := by
  have hψ : ContDiff ℝ ⊤ (fun y : ℝ ↦ (amp / (ν * k ^ 2)) * Real.sin (k * y)) :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  exact (TauCeti.PDE.contDiff_planarShearVelocity hψ).of_le le_top

/-- `kolmogorovLaminarVelocity` is classically divergence-free on any
$\Omega \subseteq \mathbb{R}^2$. -/
theorem isClassicalDivergenceFreeOn_kolmogorovLaminarVelocity (ν amp k : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (kolmogorovLaminarVelocity ν amp k) := by
  have hψ : ContDiff ℝ ∞ (fun y : ℝ ↦ (amp / (ν * k ^ 2)) * Real.sin (k * y)) :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  exact TauCeti.PDE.isClassicalDivergenceFreeOn_planarShearVelocity hψ Ω

/-- For $k \neq 0$, `kolmogorovLaminarVelocity` is doubly periodic with base period $2\pi/k$. -/
theorem isDoublyPeriodic_kolmogorovLaminarVelocity (ν amp k : ℝ) (hk : k ≠ 0) :
    IsDoublyPeriodic (2 * Real.pi / k) (kolmogorovLaminarVelocity ν amp k) :=
  isDoublyPeriodic_planarShearVelocity_sin_aux (amp / (ν * k ^ 2)) k hk

/-- For $k \neq 0$ and $m \in \mathbb{Z}$, `kolmogorovLaminarVelocity` is doubly periodic with
extended period $m \cdot (2\pi/k)$. -/
theorem isDoublyPeriodic_kolmogorovLaminarVelocity_int_mul (ν amp k : ℝ) (m : ℤ) (hk : k ≠ 0) :
    IsDoublyPeriodic ((m : ℝ) * (2 * Real.pi / k)) (kolmogorovLaminarVelocity ν amp k) :=
  (isDoublyPeriodic_kolmogorovLaminarVelocity ν amp k hk).int_mul m

private lemma hasDerivAt_laminar_profile (ν amp k y : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (amp / (ν * k ^ 2)) * Real.sin (k * r))
      ((amp / (ν * k ^ 2)) * (Real.cos (k * y) * k)) y := by
  have hinner : HasDerivAt (fun r : ℝ ↦ k * r) k y := by simpa using (hasDerivAt_id y).const_mul k
  simpa [Function.comp_def] using ((Real.hasDerivAt_sin (k * y)).comp y hinner).const_mul
    (amp / (ν * k ^ 2))

/-- Spatial Laplacian of `kolmogorovLaminarVelocity`:
$\Delta u_{\mathrm{lam}}(x) = \left(-\frac{\mathrm{amp}}{\nu}\sin(k x_1), 0\right)$ for
$\nu \neq 0$ and $k \neq 0$. -/
theorem laplacian_kolmogorovLaminarVelocity {ν amp k : ℝ} (hν : ν ≠ 0) (hk : k ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (kolmogorovLaminarVelocity ν amp k) x =
      (-(amp / ν) * Real.sin (k * x 1)) • EuclideanSpace.single 0 1 := by
  let ψ : ℝ → ℝ := fun y ↦ (amp / (ν * k ^ 2)) * Real.sin (k * y)
  have hψ_cd : ContDiff ℝ 2 ψ :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).of_le le_top
  have hd1 : deriv ψ = fun y ↦ (amp / (ν * k ^ 2) * k) * Real.cos (k * y) := by
    ext y
    rw [(hasDerivAt_laminar_profile ν amp k y).deriv]
    ring
  have hd2 : HasDerivAt (deriv ψ) (-(amp / (ν * k ^ 2) * k) * (Real.sin (k * x 1) * k)) (x 1) := by
    rw [hd1]
    have hinner : HasDerivAt (fun r : ℝ ↦ k * r) k (x 1) := by
      simpa using (hasDerivAt_id (x 1)).const_mul k
    have hcos := ((Real.hasDerivAt_cos (k * x 1)).comp (x 1) hinner).const_mul
      (amp / (ν * k ^ 2) * k)
    simpa [Function.comp_def, mul_neg, neg_mul] using hcos
  rw [show kolmogorovLaminarVelocity ν amp k = TauCeti.PDE.planarShearVelocity ψ from rfl,
    laplacian_planarShearVelocity hψ_cd x, hd2.deriv]
  congr 1
  field_simp

/-- **Exact laminar steady-state Kolmogorov flow on extended periodic domains.** For $\nu \neq 0$,
$k \neq 0$, and $m \in \mathbb{Z}$, $(t, x) \mapsto (\frac{\mathrm{amp}}{\nu k^2}\sin(k x_1), 0)$
with zero pressure solves `IsClassicalKolmogorovFlow` on $\mathbb{R} \times \mathbb{R}^2$ with
period $L = m \cdot (2\pi / k)$. -/
theorem isClassicalKolmogorovFlow_laminar_int_mul {ν amp k : ℝ} (m : ℤ)
    (hν : ν ≠ 0) (hk : k ≠ 0) :
    IsClassicalKolmogorovFlow ν amp k ((m : ℝ) * (2 * Real.pi / k)) Set.univ
      (fun tx ↦ kolmogorovLaminarVelocity ν amp k tx.2) (fun _ ↦ 0) := by
  refine ⟨fun t _ ↦ ?_, fun _ _ ↦
    ⟨isDoublyPeriodic_kolmogorovLaminarVelocity_int_mul ν amp k m hk,
      isDoublyPeriodic_const _ 0⟩⟩
  refine ⟨(contDiff_kolmogorovLaminarVelocity (n := 2) ν amp k).contDiffOn,
    isClassicalDivergenceFreeOn_kolmogorovLaminarVelocity ν amp k Set.univ,
    differentiableOn_const 0,
    fun x _ ↦ ⟨differentiableAt_const (kolmogorovLaminarVelocity ν amp k x), ?_⟩⟩
  have hconv : TauCeti.PDE.directionalConvection (kolmogorovLaminarVelocity ν amp k)
      (kolmogorovLaminarVelocity ν amp k) x = 0 :=
    TauCeti.PDE.directionalConvection_planarShearVelocity_self
      (hasDerivAt_laminar_profile ν amp k (x 1)).differentiableAt
  have hdt : deriv (fun _ : ℝ ↦ kolmogorovLaminarVelocity ν amp k x) t = 0 := deriv_const t _
  have hgp : ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x = 0 := by simp [gradient]
  change deriv (fun _ : ℝ ↦ kolmogorovLaminarVelocity ν amp k x) t +
      TauCeti.PDE.directionalConvection (kolmogorovLaminarVelocity ν amp k)
        (kolmogorovLaminarVelocity ν amp k) x -
      ν • Δ (kolmogorovLaminarVelocity ν amp k) x +
      ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x = kolmogorovForce amp k t x
  rw [hdt, hconv, laplacian_kolmogorovLaminarVelocity hν hk x, hgp, zero_add, add_zero, smul_smul,
    zero_sub, ← neg_smul, kolmogorovForce_def, TauCeti.PDE.planarShearVelocity_def]
  congr 1
  field_simp

/-- **Exact laminar steady-state Kolmogorov flow on the fundamental periodic box.** For $\nu \neq 0$
and $k \neq 0$, the stationary laminar velocity field with zero pressure solves
`IsClassicalKolmogorovFlow ν amp k (2 * Real.pi / k) Set.univ`. -/
theorem isClassicalKolmogorovFlow_laminar {ν amp k : ℝ} (hν : ν ≠ 0) (hk : k ≠ 0) :
    IsClassicalKolmogorovFlow ν amp k (2 * Real.pi / k) Set.univ
      (fun tx ↦ kolmogorovLaminarVelocity ν amp k tx.2) (fun _ ↦ 0) := by
  simpa using isClassicalKolmogorovFlow_laminar_int_mul (amp := amp) 1 hν hk

/-- Exact 2D scalar vorticity of the laminar Kolmogorov steady-state solution:
$\omega_{\mathrm{lam}}(x) = -\frac{\mathrm{amp}}{\nu k}\cos(k x_1)$. -/
def kolmogorovLaminarVorticity (ν amp k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(amp / (ν * k)) * Real.cos (k * x 1)

/-- Definitional expansion of `kolmogorovLaminarVorticity`. -/
theorem kolmogorovLaminarVorticity_def (ν amp k : ℝ) :
    kolmogorovLaminarVorticity ν amp k = fun x ↦ -(amp / (ν * k)) * Real.cos (k * x 1) := rfl

/-- Pointwise evaluation formula for `kolmogorovLaminarVorticity`. -/
@[simp, grind =]
theorem kolmogorovLaminarVorticity_apply (ν amp k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovLaminarVorticity ν amp k x = -(amp / (ν * k)) * Real.cos (k * x 1) := rfl

/-- $C^n$ smoothness (including $C^\infty$) of `kolmogorovLaminarVorticity` at any order `n`. -/
theorem contDiff_kolmogorovLaminarVorticity {n : WithTop ℕ∞} (ν amp k : ℝ) :
    ContDiff ℝ n (kolmogorovLaminarVorticity ν amp k) := by
  have h1 : ContDiff ℝ ⊤ (fun y : ℝ ↦ -(amp / (ν * k)) * Real.cos (k * y)) :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  exact (h1.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).of_le le_top

/-- For $k \neq 0$, `kolmogorovLaminarVorticity` is doubly periodic with base period $2\pi/k$. -/
theorem isDoublyPeriodic_kolmogorovLaminarVorticity (ν amp k : ℝ) (hk : k ≠ 0) :
    IsDoublyPeriodic (2 * Real.pi / k) (kolmogorovLaminarVorticity ν amp k) := by
  intro x
  constructor
  · simp [kolmogorovLaminarVorticity_apply]
  · have hcoord :
        (x + (2 * Real.pi / k) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 =
          x 1 + 2 * Real.pi / k := by
      simp
    rw [kolmogorovLaminarVorticity_apply, kolmogorovLaminarVorticity_apply, hcoord]
    have harg : k * (x 1 + 2 * Real.pi / k) = k * x 1 + 2 * Real.pi := by field_simp
    rw [harg, Real.cos_add_two_pi]

/-- For $k \neq 0$ and $m \in \mathbb{Z}$, `kolmogorovLaminarVorticity` is doubly periodic with
extended period $m \cdot (2\pi/k)$. -/
theorem isDoublyPeriodic_kolmogorovLaminarVorticity_int_mul (ν amp k : ℝ) (m : ℤ) (hk : k ≠ 0) :
    IsDoublyPeriodic ((m : ℝ) * (2 * Real.pi / k)) (kolmogorovLaminarVorticity ν amp k) :=
  (isDoublyPeriodic_kolmogorovLaminarVorticity ν amp k hk).int_mul m

/-- Coordinate `HasDerivAt` for the second component $u_1$ along $e_0$: $\partial_0 u_1 = 0$. -/
theorem hasDerivAt_kolmogorovLaminarVelocity_coord_zero (ν amp k : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s : ℝ ↦ kolmogorovLaminarVelocity ν amp k (x + s • EuclideanSpace.single 0 1) 1)
      0 0 := by
  simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- Coordinate `HasDerivAt` for the first component $u_0$ along $e_1$:
$\partial_1 u_0(x) = \frac{\mathrm{amp}}{\nu k}\cos(k x_1)$ for $\nu \neq 0$ and $k \neq 0$. -/
theorem hasDerivAt_kolmogorovLaminarVelocity_coord_one {ν amp k : ℝ} (hν : ν ≠ 0) (hk : k ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s : ℝ ↦ kolmogorovLaminarVelocity ν amp k (x + s • EuclideanSpace.single 1 1) 0)
      ((amp / (ν * k)) * Real.cos (k * x 1)) 0 := by
  have hfn : (fun s : ℝ ↦
      kolmogorovLaminarVelocity ν amp k (x + s • EuclideanSpace.single 1 1) 0) =
      fun s ↦ (amp / (ν * k ^ 2)) * Real.sin (k * (x 1 + s)) := by
    ext s
    simp
  rw [hfn]
  have hinner : HasDerivAt (fun s : ℝ ↦ k * (x 1 + s)) k 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 1)).const_mul k
  have hd := ((Real.hasDerivAt_sin (k * (x 1 + 0))).comp (0 : ℝ) hinner).const_mul
    (amp / (ν * k ^ 2))
  simp only [Function.comp_def, add_zero] at hd
  rw [show (amp / (ν * k ^ 2)) * (Real.cos (k * x 1) * k) =
      (amp / (ν * k)) * Real.cos (k * x 1) by field_simp] at hd
  exact hd

/-- Verification via `HasDerivAt` that `kolmogorovLaminarVorticity` equals
$\partial_0 u_1 - \partial_1 u_0$. -/
theorem kolmogorovLaminarVorticity_eq_deriv_sub {ν amp k : ℝ} (hν : ν ≠ 0) (hk : k ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun s : ℝ ↦
        kolmogorovLaminarVelocity ν amp k (x + s • EuclideanSpace.single 0 1) 1) 0 -
      deriv (fun s : ℝ ↦
        kolmogorovLaminarVelocity ν amp k (x + s • EuclideanSpace.single 1 1) 0) 0 =
      kolmogorovLaminarVorticity ν amp k x := by
  rw [(hasDerivAt_kolmogorovLaminarVelocity_coord_zero ν amp k x).deriv,
    (hasDerivAt_kolmogorovLaminarVelocity_coord_one hν hk x).deriv,
    kolmogorovLaminarVorticity_apply]
  ring

/-- Identification of `TauCeti.PDE.scalarCurl2D` of `kolmogorovLaminarVelocity` with
`kolmogorovLaminarVorticity`. -/
theorem scalarCurl2D_kolmogorovLaminarVelocity {ν amp k : ℝ} (hν : ν ≠ 0) (hk : k ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.scalarCurl2D (kolmogorovLaminarVelocity ν amp k) x =
      kolmogorovLaminarVorticity ν amp k x := by
  have hψ_diff := (hasDerivAt_laminar_profile ν amp k (x 1)).differentiableAt
  rw [TauCeti.PDE.scalarCurl2D_def,
    show kolmogorovLaminarVelocity ν amp k =
      TauCeti.PDE.planarShearVelocity (fun y ↦ (amp / (ν * k ^ 2)) * Real.sin (k * y)) from rfl,
    TauCeti.PDE.fderiv_planarShearVelocity hψ_diff]
  simp [(hasDerivAt_laminar_profile ν amp k (x 1)).deriv, kolmogorovLaminarVorticity_apply]
  field_simp

/-! ### Passive mobile sensor trajectories, vorticity conservation, and sharpness witnesses -/

/-- Exact Lagrangian trajectory of a passive mobile sensor advected by `kolmogorovLaminarVelocity`
from initial position $q_0 \in \mathbb{R}^2$:
$q(t) = q_0 + \left(t\,\frac{\mathrm{amp}}{\nu k^2}\sin(k (q_0)_1)\right) e_0$. -/
def kolmogorovLaminarTrajectory (ν amp k : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  q₀ + (t * (amp / (ν * k ^ 2)) * Real.sin (k * q₀ 1)) • EuclideanSpace.single 0 1

/-- Definitional expansion of `kolmogorovLaminarTrajectory`. -/
theorem kolmogorovLaminarTrajectory_def (ν amp k : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovLaminarTrajectory ν amp k q₀ = fun t ↦
      q₀ + (t * (amp / (ν * k ^ 2)) * Real.sin (k * q₀ 1)) • EuclideanSpace.single 0 1 := rfl

/-- Initial condition for the passive mobile sensor trajectory: $q(0) = q_0$. -/
@[simp]
theorem kolmogorovLaminarTrajectory_zero (ν amp k : ℝ) (q₀ : EuclideanSpace ℝ (Fin 2)) :
    kolmogorovLaminarTrajectory ν amp k q₀ 0 = q₀ := by
  simp [kolmogorovLaminarTrajectory_def]

/-- First coordinate of `kolmogorovLaminarTrajectory` at time $t$. -/
@[simp, grind =]
theorem kolmogorovLaminarTrajectory_apply_zero (ν amp k : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    kolmogorovLaminarTrajectory ν amp k q₀ t 0 =
      q₀ 0 + t * (amp / (ν * k ^ 2)) * Real.sin (k * q₀ 1) := by
  simp [kolmogorovLaminarTrajectory_def]

/-- Second coordinate of `kolmogorovLaminarTrajectory` at time $t$ stays at $(q_0)_1$. -/
@[simp, grind =]
theorem kolmogorovLaminarTrajectory_apply_one (ν amp k : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    kolmogorovLaminarTrajectory ν amp k q₀ t 1 = q₀ 1 := by
  simp [kolmogorovLaminarTrajectory_def]

/-- Flow semigroup property of `kolmogorovLaminarTrajectory`. -/
theorem kolmogorovLaminarTrajectory_add (ν amp k : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    kolmogorovLaminarTrajectory ν amp k (kolmogorovLaminarTrajectory ν amp k q₀ s) t =
      kolmogorovLaminarTrajectory ν amp k q₀ (s + t) := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, kolmogorovLaminarTrajectory_apply_zero,
      kolmogorovLaminarTrajectory_apply_one]
    ring
  · simp

/-- Along a passive laminar sensor trajectory, the Eulerian velocity stays constant. -/
theorem kolmogorovLaminarVelocity_kolmogorovLaminarTrajectory (ν amp k : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    kolmogorovLaminarVelocity ν amp k (kolmogorovLaminarTrajectory ν amp k q₀ t) =
      kolmogorovLaminarVelocity ν amp k q₀ := by
  ext i
  fin_cases i <;> simp

/-- **Passive sensor ODE verification.** At every $t \in \mathbb{R}$, $q$ is differentiable with
time derivative matching `kolmogorovLaminarVelocity ν amp k (q t)`. -/
theorem hasDerivAt_kolmogorovLaminarTrajectory (ν amp k : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (kolmogorovLaminarTrajectory ν amp k q₀)
      (kolmogorovLaminarVelocity ν amp k (kolmogorovLaminarTrajectory ν amp k q₀ t)) t := by
  have hcoef : HasDerivAt (fun s : ℝ ↦ s * (amp / (ν * k ^ 2)) * Real.sin (k * q₀ 1))
      ((amp / (ν * k ^ 2)) * Real.sin (k * q₀ 1)) t := by
    have h1 := ((hasDerivAt_id t).mul_const (amp / (ν * k ^ 2))).mul_const (Real.sin (k * q₀ 1))
    simpa [one_mul] using h1
  have hd := (hcoef.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add q₀
  have hvel : ((amp / (ν * k ^ 2)) * Real.sin (k * q₀ 1)) • EuclideanSpace.single (0 : Fin 2) 1 =
      kolmogorovLaminarVelocity ν amp k (kolmogorovLaminarTrajectory ν amp k q₀ t) := by
    ext i
    fin_cases i <;> simp
  rwa [← hvel]

/-- **Lagrangian vorticity conservation** along every passive laminar sensor trajectory. -/
theorem kolmogorovLaminarVorticity_kolmogorovLaminarTrajectory (ν amp k : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    kolmogorovLaminarVorticity ν amp k (kolmogorovLaminarTrajectory ν amp k q₀ t) =
      kolmogorovLaminarVorticity ν amp k q₀ := by
  simp

/-- Conservation of `TauCeti.PDE.scalarCurl2D` along every passive laminar sensor trajectory. -/
theorem scalarCurl2D_kolmogorovLaminarTrajectory {ν amp k : ℝ} (hν : ν ≠ 0) (hk : k ≠ 0)
    (q₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    TauCeti.PDE.scalarCurl2D (kolmogorovLaminarVelocity ν amp k)
        (kolmogorovLaminarTrajectory ν amp k q₀ t) =
      TauCeti.PDE.scalarCurl2D (kolmogorovLaminarVelocity ν amp k) q₀ := by
  rw [scalarCurl2D_kolmogorovLaminarVelocity hν hk, scalarCurl2D_kolmogorovLaminarVelocity hν hk,
    kolmogorovLaminarVorticity_kolmogorovLaminarTrajectory]

private lemma kolmogorovForce_at_quarter_period_ne_zero {amp k : ℝ} (hamp : amp ≠ 0) (hk : k ≠ 0) :
    kolmogorovForce amp k 0 ((Real.pi / (2 * k)) • EuclideanSpace.single 1 1) 0 ≠ 0 := by
  have harg : k * ((Real.pi / (2 * k)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 =
      Real.pi / 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    have h11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp
    rw [h11, mul_one]
    field_simp
  rw [kolmogorovForce_apply_zero, harg, Real.sin_pi_div_two, mul_one]
  exact hamp

/-- **Sharpness / non-solution witness.** For $\mathrm{amp} \neq 0$ and $k \neq 0$, $(0, 0)$ does
not solve `IsClassicalKolmogorovFlow ν amp k (2 * Real.pi / k) Set.univ`. -/
theorem not_isClassicalKolmogorovFlow_zero {ν amp k : ℝ} (hamp : amp ≠ 0) (hk : k ≠ 0) :
    ¬ IsClassicalKolmogorovFlow ν amp k (2 * Real.pi / k) Set.univ
        (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro hsol
  let x₀ : EuclideanSpace ℝ (Fin 2) := (Real.pi / (2 * k)) • EuclideanSpace.single 1 1
  have hmom := ((hsol.1 0 (Set.mem_univ 0)).2.2.2 x₀ (Set.mem_univ x₀)).2
  have hdt : deriv (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) 0 = 0 := deriv_const 0 _
  have hconv : TauCeti.PDE.directionalConvection
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2)))
      (fun _ ↦ 0) x₀ = 0 :=
    TauCeti.PDE.directionalConvection_zero_left _ x₀
  have hlap : Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) x₀ = 0 := by
    rw [TauCeti.laplacian_eq_traceL, fderiv_fun_const]
    simp
  have hgp : ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x₀ = 0 := by simp [gradient]
  change deriv (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) 0 +
      TauCeti.PDE.directionalConvection (fun _ ↦ 0) (fun _ ↦ 0) x₀ -
      ν • Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) x₀ +
      ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x₀ = kolmogorovForce amp k 0 x₀ at hmom
  rw [hdt, hconv, hlap, smul_zero, hgp, add_zero, sub_zero, add_zero] at hmom
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmom
  simp only [PiLp.zero_apply] at h0
  exact kolmogorovForce_at_quarter_period_ne_zero hamp hk h0.symm

/-- **Viscosity sharpness witness.** At $\nu = 0$, if $\mathrm{amp} \neq 0$ and $k \neq 0$, no
stationary planar shear velocity with zero pressure solves `IsClassicalKolmogorovFlow`. -/
theorem not_isClassicalKolmogorovFlow_zero_viscosity_shear {amp k L : ℝ}
    (hamp : amp ≠ 0) (hk : k ≠ 0) (ψ : ℝ → ℝ) :
    ¬ IsClassicalKolmogorovFlow 0 amp k L Set.univ
        (fun tx ↦ TauCeti.PDE.planarShearVelocity ψ tx.2) (fun _ ↦ 0) := by
  intro hsol
  let x₀ : EuclideanSpace ℝ (Fin 2) := (Real.pi / (2 * k)) • EuclideanSpace.single 1 1
  have hψ_diff : DifferentiableAt ℝ ψ (x₀ 1) := by
    have hx₀ : (x₀ 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = x₀ := by
      ext i
      fin_cases i <;> simp [x₀]
    have hdiff_u : DifferentiableAt ℝ (TauCeti.PDE.planarShearVelocity ψ)
        ((x₀ 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
      rw [hx₀]
      exact ((hsol.1 0 (Set.mem_univ 0)).1.differentiableOn (by norm_num)).differentiableAt
        (isOpen_univ.mem_nhds (Set.mem_univ _))
    have hslice := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.comp _
      hdiff_u).comp (x₀ 1) ((hasDerivAt_id (x₀ 1)).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).differentiableAt
    have heq : (fun y : ℝ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
        (TauCeti.PDE.planarShearVelocity ψ (y • EuclideanSpace.single 1 1))) = ψ := by
      ext y
      simp
    simpa [Function.comp_def, heq] using hslice
  have hmom := ((hsol.1 0 (Set.mem_univ 0)).2.2.2 x₀ (Set.mem_univ x₀)).2
  have hconv := TauCeti.PDE.directionalConvection_planarShearVelocity_self hψ_diff
  have hdt : deriv (fun _ : ℝ ↦ TauCeti.PDE.planarShearVelocity ψ x₀) 0 = 0 := deriv_const 0 _
  have hgp : ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x₀ = 0 := by simp [gradient]
  change deriv (fun _ : ℝ ↦ TauCeti.PDE.planarShearVelocity ψ x₀) 0 +
      TauCeti.PDE.directionalConvection (TauCeti.PDE.planarShearVelocity ψ)
        (TauCeti.PDE.planarShearVelocity ψ) x₀ -
      (0 : ℝ) • Δ (TauCeti.PDE.planarShearVelocity ψ) x₀ +
      ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x₀ = kolmogorovForce amp k 0 x₀ at hmom
  rw [hdt, hconv, zero_smul, hgp, add_zero, sub_zero, add_zero] at hmom
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmom
  simp only [PiLp.zero_apply] at h0
  exact kolmogorovForce_at_quarter_period_ne_zero hamp hk h0.symm

/-- **Period sharpness witness.** For $\nu \neq 0$, $\mathrm{amp} \neq 0$, and $k \neq 0$,
`kolmogorovLaminarVelocity ν amp k` is not doubly periodic with half-period $\pi / k$. -/
theorem not_isDoublyPeriodic_half_period_kolmogorovLaminarVelocity {ν amp k : ℝ}
    (hν : ν ≠ 0) (hamp : amp ≠ 0) (hk : k ≠ 0) :
    ¬ IsDoublyPeriodic (Real.pi / k) (kolmogorovLaminarVelocity ν amp k) := by
  intro hper
  let x₀ : EuclideanSpace ℝ (Fin 2) := (Real.pi / (2 * k)) • EuclideanSpace.single 1 1
  have heq := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hper.shift_one x₀)
  have h11 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp
  have harg1 : k * (x₀ + (Real.pi / k) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 =
      Real.pi / 2 + Real.pi := by
    simp only [x₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h11, mul_one]
    field_simp
  have harg0 : k * x₀ 1 = Real.pi / 2 := by
    simp only [x₀, PiLp.smul_apply, smul_eq_mul, h11, mul_one]
    field_simp
  rw [kolmogorovLaminarVelocity_apply_zero, kolmogorovLaminarVelocity_apply_zero,
    harg1, harg0, Real.sin_add_pi, Real.sin_pi_div_two, mul_neg, mul_one] at heq
  have hzero : amp / (ν * k ^ 2) = 0 := by linarith
  exact hamp ((div_eq_zero_iff.mp hzero).resolve_right (mul_ne_zero hν (pow_ne_zero 2 hk)))

/-! ### Discretization setup and sampling schedule -/

/-- Spatial grid dimension $128$ per axis for the $128 \times 128$ vorticity discretization. -/
def kolmogorovGridSize : ℕ := 128

/-- Total number of spatial grid points ($128 \times 128 = 16384$). -/
def kolmogorovGridPoints : ℕ := kolmogorovGridSize * kolmogorovGridSize

/-- Total passive mobile sensor simulation duration ($200$ seconds). -/
def kolmogorovDuration : ℝ := 200

/-- Discrete mobile sensor sampling interval ($0.1$ seconds). -/
def kolmogorovDt : ℝ := 1 / 10

/-- Total number of discrete sampling steps ($2000$) over $200$ seconds at interval $0.1$ s. -/
def kolmogorovSteps : ℕ := 2000

/-- Number of trailing time steps ($100$) used for MSE reconstruction loss evaluation. -/
def kolmogorovEvalSteps : ℕ := 100

/-- Number of randomly initialized training samples ($4000$). -/
def kolmogorovTrainSamples : ℕ := 4000

/-- Number of randomly initialized validation samples ($1000$). -/
def kolmogorovValSamples : ℕ := 1000

/-- Number of temporally partitioned testing samples ($1000$). -/
def kolmogorovTestSamples : ℕ := 1000

/-- Total number of generated trajectory samples ($4000 + 1000 + 1000 = 6000$). -/
def kolmogorovTotalSamples : ℕ :=
  kolmogorovTrainSamples + kolmogorovValSamples + kolmogorovTestSamples

/-- Discrete sampling timestamp $t_n = n \cdot \Delta t$ in seconds. -/
def kolmogorovSampleTime (n : ℕ) : ℝ := (n : ℝ) * kolmogorovDt

/-- Definitional evaluation formula for `kolmogorovSampleTime`. -/
@[simp, grind =]
theorem kolmogorovSampleTime_apply (n : ℕ) :
    kolmogorovSampleTime n = (n : ℝ) * kolmogorovDt := rfl

/-- Total spatial grid points equal $16384$. -/
theorem kolmogorovGridPoints_eq : kolmogorovGridPoints = 16384 := by
  norm_num [kolmogorovGridPoints, kolmogorovGridSize]

/-- Positivity of the discrete sampling interval $\Delta t = 1/10 > 0$. -/
theorem kolmogorovDt_pos : 0 < kolmogorovDt := by norm_num [kolmogorovDt]

/-- Positivity of the trajectory duration $T = 200 > 0$. -/
theorem kolmogorovDuration_pos : 0 < kolmogorovDuration := by norm_num [kolmogorovDuration]

/-- Consistency between total steps, sampling interval, and duration: $2000 \cdot 0.1 = 200$. -/
theorem kolmogorovSteps_mul_dt :
    (kolmogorovSteps : ℝ) * kolmogorovDt = kolmogorovDuration := by
  norm_num [kolmogorovSteps, kolmogorovDt, kolmogorovDuration]

/-- The $100$-step evaluation window lies within the $2000$-step trajectory horizon. -/
theorem kolmogorovEvalSteps_le_steps : kolmogorovEvalSteps ≤ kolmogorovSteps := by
  norm_num [kolmogorovEvalSteps, kolmogorovSteps]

/-- Evaluation window duration equals $10$ seconds ($100 \cdot 0.1 = 10$). -/
theorem kolmogorovEvalSteps_mul_dt : (kolmogorovEvalSteps : ℝ) * kolmogorovDt = 10 := by
  norm_num [kolmogorovEvalSteps, kolmogorovDt]

/-- Total generated dataset size across training, validation, and testing splits equals $6000$. -/
theorem kolmogorovTotalSamples_eq : kolmogorovTotalSamples = 6000 := by
  norm_num [kolmogorovTotalSamples, kolmogorovTrainSamples, kolmogorovValSamples,
    kolmogorovTestSamples]

/-- Initial sampling timestamp is $t_0 = 0$. -/
theorem kolmogorovSampleTime_zero : kolmogorovSampleTime 0 = 0 := by simp

/-- Final sampling timestamp matches the total simulation duration: $t_{2000} = 200$. -/
theorem kolmogorovSampleTime_steps :
    kolmogorovSampleTime kolmogorovSteps = kolmogorovDuration :=
  kolmogorovSteps_mul_dt

/-- Every discrete step $n \le 2000$ samples within $[0, 200]$. -/
theorem kolmogorovSampleTime_mem_Icc {n : ℕ} (hn : n ≤ kolmogorovSteps) :
    kolmogorovSampleTime n ∈ Set.Icc 0 kolmogorovDuration := by
  refine ⟨mul_nonneg (Nat.cast_nonneg n) kolmogorovDt_pos.le, ?_⟩
  calc (n : ℝ) * kolmogorovDt
      ≤ (kolmogorovSteps : ℝ) * kolmogorovDt :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) kolmogorovDt_pos.le
    _ = kolmogorovDuration := kolmogorovSteps_mul_dt

/-- Vorticity conservation along the discrete mobile sensor sampling schedule. -/
theorem kolmogorovLaminarVorticity_sampleTime (ν amp k : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    kolmogorovLaminarVorticity ν amp k
        (kolmogorovLaminarTrajectory ν amp k q₀ (kolmogorovSampleTime n)) =
      kolmogorovLaminarVorticity ν amp k q₀ :=
  kolmogorovLaminarVorticity_kolmogorovLaminarTrajectory ν amp k q₀ (kolmogorovSampleTime n)

end MobileSensing

end
