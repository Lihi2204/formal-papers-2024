module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Stańczy, Dorota Bors, "Dynamical
   system describing cloud of particles in relativistic and non-relativistic framework",
   arXiv:2412.20791 (v1), https://arxiv.org/abs/2412.20791. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.ODE.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions and Astrophysical Models for Cloud-of-Particles Planar Systems

Core planar vector fields, Lyapunov functionals, heteroclinic trajectory predicates, astrophysical
coefficient families, and the Tolman--Oppenheimer--Volkoff logarithmic-radius reduction for
self-gravitating particle clouds in non-relativistic and relativistic regimes.

## Main declarations

* `Papers.arxiv_2412_20791.cloudField`: planar ODE vector field
  `(x, y) ↦ (y - x, a x * y - b x * y ^ 2)`.
* `Papers.arxiv_2412_20791.IsHeteroclinicTrajectory`: global integral curve in domain `I`
  converging to `(0, 0)` at `-∞` and `(z, z)` at `+∞`.
* `Papers.arxiv_2412_20791.lyapunovPotential`, `Papers.arxiv_2412_20791.lyapunovFun`:
  potential `H(x) = z * B(x) - A(x)` and Lyapunov function
  `V(x, y) = z * B(x) - A(x) + y - z - z * log(y / z)`.
* `Papers.arxiv_2412_20791.heteroclinicEnergy`,
  `Papers.arxiv_2412_20791.heteroclinicUpperBound`: target Lyapunov level
  `(a₀ + 1) * w - z - z * log((a₀ + 1) * w / z)` and inverse bound `H⁻¹(...)` on `I ∩ [z, ∞)`.
* `Papers.arxiv_2412_20791.nonrelA`, `Papers.arxiv_2412_20791.relA`,
  `Papers.arxiv_2412_20791.rescaledRelA`, `Papers.arxiv_2412_20791.kappaA`:
  Smoluchowski--Poisson and Tolman--Oppenheimer--Volkoff coefficient families and primitives.
* `Papers.arxiv_2412_20791.tov_change_of_variables`,
  `Papers.arxiv_2412_20791.tov_change_of_variables_stiff`: reduction of the radial TOV mass-and-
  pressure ODE system in logarithmic radius `t = log r` to `cloudField`.

## Source correspondence

* `pde04-arxiv.tex` (`arXiv:2412.20791v1`), Sections 1--4
  (lines 40--71), Section 5 (lines 72--88), Section 6 (lines 95--129), Section 7 (lines 132--145,
  166--239), and Section 10 (lines 286--292).
-/

public section

namespace Papers.arxiv_2412_20791

open Filter Set Topology

/-! ## 1. General Planar Cloud Dynamical System and Lyapunov Functional -/

/-- Planar vector field `(x, y) ↦ (y - x, a(x) y - b(x) y²)` governing integrated mass and density
variables of a self-gravitating particle cloud. -/
def cloudField (a b : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 - p.1, a p.1 * p.2 - b p.1 * p.2 ^ 2)

theorem cloudField_def (a b : ℝ → ℝ) :
    cloudField a b = fun p ↦ (p.2 - p.1, a p.1 * p.2 - b p.1 * p.2 ^ 2) := by rfl

@[simp]
theorem cloudField_apply (a b : ℝ → ℝ) (p : ℝ × ℝ) :
    cloudField a b p = (p.2 - p.1, a p.1 * p.2 - b p.1 * p.2 ^ 2) := by rfl

/-- First component `(cloudField a b p).1 = p.2 - p.1` of the planar cloud vector field. -/
theorem cloudField_fst (a b : ℝ → ℝ) (p : ℝ × ℝ) :
    (cloudField a b p).1 = p.2 - p.1 := by rfl

/-- Second component `(cloudField a b p).2 = a p.1 * p.2 - b p.1 * p.2 ^ 2` of the planar cloud
vector field. -/
theorem cloudField_snd (a b : ℝ → ℝ) (p : ℝ × ℝ) :
    (cloudField a b p).2 = a p.1 * p.2 - b p.1 * p.2 ^ 2 := by rfl

/-- The origin `(0, 0)` is an equilibrium of `cloudField a b`. -/
theorem cloudField_zero (a b : ℝ → ℝ) : cloudField a b (0, 0) = (0, 0) := by
  simp [cloudField]

/-- A global integral curve `γ : ℝ → ℝ × ℝ` of `cloudField a b` with first coordinate in `I`,
converging to `(0, 0)` as `t → -∞` and to `(z, z)` as `t → +∞`. -/
def IsHeteroclinicTrajectory (a b : ℝ → ℝ) (I : Set ℝ) (z : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  IsIntegralCurve γ (fun _ ↦ cloudField a b) ∧
    (∀ t : ℝ, (γ t).1 ∈ I) ∧
    Tendsto γ atBot (𝓝 (0, 0)) ∧
    Tendsto γ atTop (𝓝 (z, z))

theorem isHeteroclinicTrajectory_def (a b : ℝ → ℝ) (I : Set ℝ) (z : ℝ) (γ : ℝ → ℝ × ℝ) :
    IsHeteroclinicTrajectory a b I z γ =
      (IsIntegralCurve γ (fun _ ↦ cloudField a b) ∧
        (∀ t : ℝ, (γ t).1 ∈ I) ∧
        Tendsto γ atBot (𝓝 (0, 0)) ∧
        Tendsto γ atTop (𝓝 (z, z))) := by rfl

@[simp]
theorem isHeteroclinicTrajectory_iff {a b : ℝ → ℝ} {I : Set ℝ} {z : ℝ} {γ : ℝ → ℝ × ℝ} :
    IsHeteroclinicTrajectory a b I z γ ↔
      IsIntegralCurve γ (fun _ ↦ cloudField a b) ∧
        (∀ t : ℝ, (γ t).1 ∈ I) ∧
        Tendsto γ atBot (𝓝 (0, 0)) ∧
        Tendsto γ atTop (𝓝 (z, z)) := by rfl

/-- Spatial part `H(x) = z * B(x) - A(x)` of the Lyapunov functional built from primitives `A, B`
of `a, b` normalized at `z`. -/
def lyapunovPotential (A B : ℝ → ℝ) (z x : ℝ) : ℝ :=
  z * B x - A x

theorem lyapunovPotential_def (A B : ℝ → ℝ) (z : ℝ) :
    lyapunovPotential A B z = fun x ↦ z * B x - A x := by rfl

@[simp]
theorem lyapunovPotential_apply (A B : ℝ → ℝ) (z x : ℝ) :
    lyapunovPotential A B z x = z * B x - A x := by rfl

/-- Lyapunov function `V(x, y) = z * B(x) - A(x) + y - z - z * log(y / z)` on `I × (0, ∞)`. -/
noncomputable def lyapunovFun (A B : ℝ → ℝ) (z : ℝ) (p : ℝ × ℝ) : ℝ :=
  lyapunovPotential A B z p.1 + p.2 - z - z * Real.log (p.2 / z)

theorem lyapunovFun_def (A B : ℝ → ℝ) (z : ℝ) :
    lyapunovFun A B z = fun p ↦ lyapunovPotential A B z p.1 + p.2 - z - z * Real.log (p.2 / z) := by
  rfl

@[simp]
theorem lyapunovFun_apply (A B : ℝ → ℝ) (z : ℝ) (p : ℝ × ℝ) :
    lyapunovFun A B z p = z * B p.1 - A p.1 + p.2 - z - z * Real.log (p.2 / z) := by
  rfl

/-- Critical Lyapunov level `E = (a₀ + 1) * w - z - z * log((a₀ + 1) * w / z)` evaluated at
`(z, (a₀ + 1) * w)`. -/
noncomputable def heteroclinicEnergy (a₀ w z : ℝ) : ℝ :=
  (a₀ + 1) * w - z - z * Real.log ((a₀ + 1) * w / z)

theorem heteroclinicEnergy_def (a₀ w z : ℝ) :
    heteroclinicEnergy a₀ w z = (a₀ + 1) * w - z - z * Real.log ((a₀ + 1) * w / z) := by rfl

@[simp]
theorem heteroclinicEnergy_apply (a₀ w z : ℝ) :
    heteroclinicEnergy a₀ w z = (a₀ + 1) * w - z - z * Real.log ((a₀ + 1) * w / z) := by rfl

/-- Upper bound `X = H⁻¹((a₀ + 1) * w - z - z * log((a₀ + 1) * w / z))` on `I ∩ [z, ∞)` for the
first coordinate of a heteroclinic trajectory. -/
noncomputable def heteroclinicUpperBound (A B : ℝ → ℝ) (I : Set ℝ) (a₀ w z : ℝ) : ℝ :=
  Function.invFunOn (lyapunovPotential A B z) (I ∩ Ici z) (heteroclinicEnergy a₀ w z)

theorem heteroclinicUpperBound_def (A B : ℝ → ℝ) (I : Set ℝ) (a₀ w z : ℝ) :
    heteroclinicUpperBound A B I a₀ w z =
      Function.invFunOn (lyapunovPotential A B z) (I ∩ Ici z) (heteroclinicEnergy a₀ w z) := by rfl

/-! ## 2. Astrophysical Coefficient Families and Primitives -/

/-- Non-relativistic Smoluchowski--Poisson drift coefficient `a(x) = 2 - x`. -/
def nonrelA (x : ℝ) : ℝ := 2 - x

/-- Non-relativistic Smoluchowski--Poisson quadratic coefficient `b(x) = 0`. -/
def nonrelB (_ : ℝ) : ℝ := 0

/-- Primitive `A(x) = 2x - x²/2 - 2` of `nonrelA` vanishing at `z = 2`. -/
noncomputable def nonrelPrimA (x : ℝ) : ℝ := 2 * x - x ^ 2 / 2 - 2

/-- Primitive `B(x) = 0` of `nonrelB` vanishing at `z = 2`. -/
def nonrelPrimB (_ : ℝ) : ℝ := 0

theorem nonrelA_def : nonrelA = fun x ↦ 2 - x := by rfl
theorem nonrelB_def : nonrelB = fun _ ↦ 0 := by rfl
theorem nonrelPrimA_def : nonrelPrimA = fun x ↦ 2 * x - x ^ 2 / 2 - 2 := by rfl
theorem nonrelPrimB_def : nonrelPrimB = fun _ ↦ 0 := by rfl

@[simp] theorem nonrelA_apply (x : ℝ) : nonrelA x = 2 - x := by rfl
@[simp] theorem nonrelB_apply (x : ℝ) : nonrelB x = 0 := by rfl
@[simp] theorem nonrelPrimA_apply (x : ℝ) : nonrelPrimA x = 2 * x - x ^ 2 / 2 - 2 := by rfl
@[simp] theorem nonrelPrimB_apply (x : ℝ) : nonrelPrimB x = 0 := by rfl

/-- Stiff relativistic TOV (`p = c² ϱ`) linear coefficient `a(x) = (2 - 3x) / (1 - x)`. -/
noncomputable def relA (x : ℝ) : ℝ := (2 - 3 * x) / (1 - x)

/-- Stiff relativistic TOV (`p = c² ϱ`) quadratic coefficient `b(x) = 1 / (1 - x)`. -/
noncomputable def relB (x : ℝ) : ℝ := 1 / (1 - x)

/-- Primitive `A(x) = 3x + log(1 - x) - 3/2 + log 2` of `relA` on `(-∞, 1)` vanishing at `1/2`. -/
noncomputable def relPrimA (x : ℝ) : ℝ := 3 * x + Real.log (1 - x) - 3 / 2 + Real.log 2

/-- Primitive `B(x) = -log 2 - log(1 - x)` of `relB` on `(-∞, 1)` vanishing at `1/2`. -/
noncomputable def relPrimB (x : ℝ) : ℝ := -Real.log 2 - Real.log (1 - x)

theorem relA_def : relA = fun x ↦ (2 - 3 * x) / (1 - x) := by rfl
theorem relB_def : relB = fun x ↦ 1 / (1 - x) := by rfl
theorem relPrimA_def : relPrimA = fun x ↦ 3 * x + Real.log (1 - x) - 3 / 2 + Real.log 2 := by rfl
theorem relPrimB_def : relPrimB = fun x ↦ -Real.log 2 - Real.log (1 - x) := by rfl

@[simp] theorem relA_apply (x : ℝ) : relA x = (2 - 3 * x) / (1 - x) := by rfl
@[simp] theorem relB_apply (x : ℝ) : relB x = 1 / (1 - x) := by rfl

@[simp]
theorem relPrimA_apply (x : ℝ) :
    relPrimA x = 3 * x + Real.log (1 - x) - 3 / 2 + Real.log 2 := by rfl

@[simp]
theorem relPrimB_apply (x : ℝ) :
    relPrimB x = -Real.log 2 - Real.log (1 - x) := by rfl

/-- `8π`-rescaled relativistic TOV coefficient `a(x) = (2 - 24πx) / (1 - 8πx)`. -/
noncomputable def rescaledRelA (x : ℝ) : ℝ :=
  (2 - 24 * Real.pi * x) / (1 - 8 * Real.pi * x)

/-- `8π`-rescaled relativistic TOV coefficient `b(x) = 8π / (1 - 8πx)` (repaired from `8πx/...`). -/
noncomputable def rescaledRelB (x : ℝ) : ℝ :=
  8 * Real.pi / (1 - 8 * Real.pi * x)

/-- Primitive `A(x)` of `rescaledRelA` on `(-∞, 1/(8π))` vanishing at `z = 1/(16π)`. -/
noncomputable def rescaledRelPrimA (x : ℝ) : ℝ :=
  3 * x + (1 / (8 * Real.pi)) * Real.log (1 - 8 * Real.pi * x) -
    3 / (16 * Real.pi) + (1 / (8 * Real.pi)) * Real.log 2

/-- Primitive `B(x)` of `rescaledRelB` on `(-∞, 1/(8π))` vanishing at `z = 1/(16π)`. -/
noncomputable def rescaledRelPrimB (x : ℝ) : ℝ :=
  -Real.log (1 - 8 * Real.pi * x) - Real.log 2

theorem rescaledRelA_def :
    rescaledRelA = fun x ↦ (2 - 24 * Real.pi * x) / (1 - 8 * Real.pi * x) := by rfl

theorem rescaledRelB_def :
    rescaledRelB = fun x ↦ 8 * Real.pi / (1 - 8 * Real.pi * x) := by rfl

theorem rescaledRelPrimA_def :
    rescaledRelPrimA = fun x ↦ 3 * x + (1 / (8 * Real.pi)) * Real.log (1 - 8 * Real.pi * x) -
      3 / (16 * Real.pi) + (1 / (8 * Real.pi)) * Real.log 2 := by rfl

theorem rescaledRelPrimB_def :
    rescaledRelPrimB = fun x ↦ -Real.log (1 - 8 * Real.pi * x) - Real.log 2 := by rfl

@[simp]
theorem rescaledRelA_apply (x : ℝ) :
    rescaledRelA x = (2 - 24 * Real.pi * x) / (1 - 8 * Real.pi * x) := by rfl

@[simp]
theorem rescaledRelB_apply (x : ℝ) :
    rescaledRelB x = 8 * Real.pi / (1 - 8 * Real.pi * x) := by rfl

@[simp]
theorem rescaledRelPrimA_apply (x : ℝ) :
    rescaledRelPrimA x = 3 * x + (1 / (8 * Real.pi)) * Real.log (1 - 8 * Real.pi * x) -
      3 / (16 * Real.pi) + (1 / (8 * Real.pi)) * Real.log 2 := by rfl

@[simp]
theorem rescaledRelPrimB_apply (x : ℝ) :
    rescaledRelPrimB x = -Real.log (1 - 8 * Real.pi * x) - Real.log 2 := by rfl

/-- Linear equation-of-state (`p = κ c² ϱ`) TOV drift coefficient
`a_κ(x) = (4κ - (1 + 5κ)x) / (2κ(1 - x))`. -/
noncomputable def kappaA (κ x : ℝ) : ℝ :=
  (4 * κ - (1 + 5 * κ) * x) / (2 * κ * (1 - x))

/-- Linear equation-of-state (`p = κ c² ϱ`) TOV quadratic coefficient
`b_κ(x) = ((1 + κ) / 2) / (1 - x)`. -/
noncomputable def kappaB (κ x : ℝ) : ℝ :=
  ((1 + κ) / 2) * (1 / (1 - x))

/-- Stationary point coordinate `z_κ = 4κ / ((κ + 1)² + 4κ)` of the linear-EOS TOV system. -/
noncomputable def kappaZ (κ : ℝ) : ℝ :=
  4 * κ / ((κ + 1) ^ 2 + 4 * κ)

/-- Isocline-intersection parameter `w_κ = 4κ / (3κ² + 8κ + 1)` of the linear-EOS TOV system. -/
noncomputable def kappaW (κ : ℝ) : ℝ :=
  4 * κ / (3 * κ ^ 2 + 8 * κ + 1)

/-- Exponent `δ_κ = (5κ + 1)(κ + 1)² / (8κ²)` in the Section 6 linear-EOS Lyapunov formula. -/
noncomputable def deltaKappa (κ : ℝ) : ℝ :=
  (5 * κ + 1) * (κ + 1) ^ 2 / (8 * κ ^ 2)

/-- Normalization constant `C_κ` in the Section 6 linear-EOS Lyapunov formula. -/
noncomputable def constCKappa (κ : ℝ) : ℝ :=
  (3 + 1 / κ) * kappaZ κ + 2 * kappaZ κ * Real.log (kappaZ κ * (1 - kappaZ κ) ^ deltaKappa κ)

/-- Primitive `A_κ(x)` of `kappaA κ` on `(-∞, 1)` vanishing at `kappaZ κ`. -/
noncomputable def kappaPrimA (κ x : ℝ) : ℝ :=
  ((1 + 5 * κ) / (2 * κ)) * (x - kappaZ κ) +
    ((1 + κ) / (2 * κ)) * (Real.log (1 - x) - Real.log (1 - kappaZ κ))

/-- Primitive `B_κ(x)` of `kappaB κ` on `(-∞, 1)` vanishing at `kappaZ κ`. -/
noncomputable def kappaPrimB (κ x : ℝ) : ℝ :=
  -((1 + κ) / 2) * (Real.log (1 - x) - Real.log (1 - kappaZ κ))

/-- Exact logarithmic coefficient `c_κ = (5κ + 1)(1 + κ)² / (2κ(4κ + (1 + κ)²))` in
`z_κ B_κ(x) - A_κ(x)`. -/
noncomputable def cKappa (κ : ℝ) : ℝ :=
  (5 * κ + 1) * (1 + κ) ^ 2 / (2 * κ * (4 * κ + (1 + κ) ^ 2))

/-- Normalization constant `D_κ` such that `z_κ B_κ(z_κ) - A_κ(z_κ) = 0`. -/
noncomputable def constDKappa (κ : ℝ) : ℝ :=
  ((1 + 5 * κ) / (2 * κ)) * kappaZ κ + cKappa κ * Real.log (1 - kappaZ κ)

/-- Critical Lyapunov level `E_κ = 3 w_κ - z_κ - z_κ log(3 w_κ / z_κ)` for the linear-EOS TOV
system. -/
noncomputable def constEKappa (κ : ℝ) : ℝ :=
  heteroclinicEnergy 2 (kappaW κ) (kappaZ κ)

/-- Exact Lambert-W scaling parameter `α_κ = (4κ + (1 + κ)²) / (1 + κ)²` for the repaired
Corollary 3 upper bound. -/
noncomputable def alphaKappa (κ : ℝ) : ℝ :=
  (4 * κ + (1 + κ) ^ 2) / (1 + κ) ^ 2

@[simp]
theorem kappaA_apply (κ x : ℝ) :
    kappaA κ x = (4 * κ - (1 + 5 * κ) * x) / (2 * κ * (1 - x)) := by rfl

@[simp]
theorem kappaB_apply (κ x : ℝ) :
    kappaB κ x = ((1 + κ) / 2) * (1 / (1 - x)) := by rfl

@[simp]
theorem kappaZ_apply (κ : ℝ) :
    kappaZ κ = 4 * κ / ((κ + 1) ^ 2 + 4 * κ) := by rfl

@[simp]
theorem kappaW_apply (κ : ℝ) :
    kappaW κ = 4 * κ / (3 * κ ^ 2 + 8 * κ + 1) := by rfl

@[simp]
theorem deltaKappa_apply (κ : ℝ) :
    deltaKappa κ = (5 * κ + 1) * (κ + 1) ^ 2 / (8 * κ ^ 2) := by rfl

@[simp]
theorem constCKappa_apply (κ : ℝ) :
    constCKappa κ =
      (3 + 1 / κ) * kappaZ κ +
        2 * kappaZ κ * Real.log (kappaZ κ * (1 - kappaZ κ) ^ deltaKappa κ) := by rfl

@[simp]
theorem kappaPrimA_apply (κ x : ℝ) :
    kappaPrimA κ x = ((1 + 5 * κ) / (2 * κ)) * (x - kappaZ κ) +
      ((1 + κ) / (2 * κ)) * (Real.log (1 - x) - Real.log (1 - kappaZ κ)) := by rfl

@[simp]
theorem kappaPrimB_apply (κ x : ℝ) :
    kappaPrimB κ x = -((1 + κ) / 2) * (Real.log (1 - x) - Real.log (1 - kappaZ κ)) := by rfl

@[simp]
theorem cKappa_apply (κ : ℝ) :
    cKappa κ = (5 * κ + 1) * (1 + κ) ^ 2 / (2 * κ * (4 * κ + (1 + κ) ^ 2)) := by rfl

@[simp]
theorem constDKappa_apply (κ : ℝ) :
    constDKappa κ = ((1 + 5 * κ) / (2 * κ)) * kappaZ κ + cKappa κ * Real.log (1 - kappaZ κ) := by
  rfl

@[simp]
theorem constEKappa_apply (κ : ℝ) :
    constEKappa κ = heteroclinicEnergy 2 (kappaW κ) (kappaZ κ) := by rfl

@[simp]
theorem alphaKappa_apply (κ : ℝ) :
    alphaKappa κ = (4 * κ + (1 + κ) ^ 2) / (1 + κ) ^ 2 := by rfl

/-! ## 3. Tolman--Oppenheimer--Volkoff Logarithmic-Radius Change of Variables -/

/-- Under the dimensionless logarithmic-radius variables
`x(t) = 2 G m(eᵗ) / (eᵗ c²)` and `y(t) = 8 G π e^{2t} ϱ(eᵗ) / c²` with accumulated mass equation
`m'(r) = 4 π r² ϱ(r)` and linear equation of state `p(r) = κ c² ϱ(r)` (`κ ≠ 0`), the
Tolman--Oppenheimer--Volkoff equation reduces to `(x'(t), y'(t)) = cloudField (kappaA κ) (kappaB κ)
(x(t), y(t))`. -/
theorem tov_change_of_variables {G c κ : ℝ} {m ϱ p : ℝ → ℝ} {t ϱ' p' : ℝ}
    (hc : c ≠ 0) (hκ : κ ≠ 0)
    (hsub : Real.exp t * c ^ 2 - 2 * G * m (Real.exp t) ≠ 0)
    (hm : HasDerivAt m (4 * Real.pi * (Real.exp t) ^ 2 * ϱ (Real.exp t)) (Real.exp t))
    (hϱ : HasDerivAt ϱ ϱ' (Real.exp t))
    (hp_eos : ∀ r : ℝ, p r = κ * c ^ 2 * ϱ r)
    (hp_deriv : HasDerivAt p p' (Real.exp t))
    (htov : p' =
      -(G * (ϱ (Real.exp t) * c ^ 2 + p (Real.exp t)) *
          (m (Real.exp t) * c ^ 2 + 4 * Real.pi * (Real.exp t) ^ 3 * p (Real.exp t))) /
        (Real.exp t * c ^ 2 * (Real.exp t * c ^ 2 - 2 * G * m (Real.exp t)))) :
    let x : ℝ → ℝ := fun s ↦ 2 * G * m (Real.exp s) / (Real.exp s * c ^ 2)
    let y : ℝ → ℝ := fun s ↦ 8 * G * Real.pi * (Real.exp s) ^ 2 * ϱ (Real.exp s) / c ^ 2
    HasDerivAt (fun s ↦ (x s, y s)) (cloudField (kappaA κ) (kappaB κ) (x t, y t)) t := by
  intro x y
  set r : ℝ := Real.exp t with hr_def
  have hr_pos : 0 < r := Real.exp_pos t
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hrc2_ne : r * c ^ 2 ≠ 0 := mul_ne_zero hr_ne hc2_ne
  have hp'_eq : p' = κ * c ^ 2 * ϱ' := by
    have hp_from_ϱ : HasDerivAt p (κ * c ^ 2 * ϱ') r := by
      have h1 : HasDerivAt (fun u ↦ κ * c ^ 2 * ϱ u) (κ * c ^ 2 * ϱ') r :=
        hϱ.const_mul (κ * c ^ 2)
      exact h1.congr_of_eventuallyEq (Eventually.of_forall hp_eos)
    exact hp_deriv.unique hp_from_ϱ
  have hϱ'_eq :
      ϱ' = -(G * (1 + κ) * ϱ r * (m r + 4 * Real.pi * r ^ 3 * κ * ϱ r)) /
        (κ * r * (r * c ^ 2 - 2 * G * m r)) := by
    have hstep : κ * c ^ 2 * ϱ' =
        -(G * (ϱ r * c ^ 2 + κ * c ^ 2 * ϱ r) *
          (m r * c ^ 2 + 4 * Real.pi * r ^ 3 * (κ * c ^ 2 * ϱ r))) /
          (r * c ^ 2 * (r * c ^ 2 - 2 * G * m r)) := by
      rw [← hp'_eq, htov, hp_eos r]
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hκ hr_ne) hsub)]
    have hclear :
        (κ * c ^ 2 * ϱ') * (r * c ^ 2 * (r * c ^ 2 - 2 * G * m r)) =
          -(G * (ϱ r * c ^ 2 + κ * c ^ 2 * ϱ r) *
            (m r * c ^ 2 + 4 * Real.pi * r ^ 3 * (κ * c ^ 2 * ϱ r))) :=
      (eq_div_iff (mul_ne_zero hrc2_ne hsub)).mp hstep
    apply mul_left_cancel₀ (pow_ne_zero 2 hc2_ne)
    linear_combination hclear
  have hexp : HasDerivAt Real.exp r t := Real.hasDerivAt_exp t
  have hm_comp : HasDerivAt (fun s ↦ m (Real.exp s)) (4 * Real.pi * r ^ 2 * ϱ r * r) t :=
    hm.comp t hexp
  have hϱ_comp : HasDerivAt (fun s ↦ ϱ (Real.exp s)) (ϱ' * r) t :=
    hϱ.comp t hexp
  have hx_deriv : HasDerivAt x (y t - x t) t := by
    have hnum : HasDerivAt (fun s ↦ 2 * G * m (Real.exp s))
        (2 * G * (4 * Real.pi * r ^ 2 * ϱ r * r)) t := hm_comp.const_mul (2 * G)
    have hden : HasDerivAt (fun s ↦ Real.exp s * c ^ 2) (r * c ^ 2) t := hexp.mul_const (c ^ 2)
    have hquot := hnum.div hden hrc2_ne
    refine hquot.congr_deriv ?_
    dsimp [x, y]
    rw [← hr_def]
    field_simp [hr_ne, hc2_ne]
    ring
  have hy_deriv :
      HasDerivAt y (kappaA κ (x t) * y t - kappaB κ (x t) * (y t) ^ 2) t := by
    have hexp2 : HasDerivAt (fun s ↦ (Real.exp s) ^ 2) (2 * r ^ 2) t :=
      (hexp.fun_pow 2).congr_deriv (by rw [← hr_def]; ring)
    have hprod : HasDerivAt (fun s ↦ (Real.exp s) ^ 2 * ϱ (Real.exp s))
        (2 * r ^ 2 * ϱ r + r ^ 2 * (ϱ' * r)) t := hexp2.mul hϱ_comp
    have hscaled : HasDerivAt y
        (8 * G * Real.pi * (2 * r ^ 2 * ϱ r + r ^ 2 * (ϱ' * r)) / c ^ 2) t := by
      simpa [y, mul_div_assoc, mul_assoc] using
        (hprod.const_mul (8 * G * Real.pi)).div_const (c ^ 2)
    refine hscaled.congr_deriv ?_
    dsimp [kappaA, kappaB, x, y]
    rw [← hr_def, hϱ'_eq]
    set d : ℝ := r * c ^ 2 - 2 * G * m r with hd_def
    have h1mx_eq : 1 - 2 * G * m r / (r * c ^ 2) = d / (r * c ^ 2) := by
      rw [hd_def]; field_simp [hrc2_ne]
    rw [h1mx_eq]
    field_simp [hr_ne, hc2_ne, hκ, hsub]
    rw [hd_def]
    ring
  exact hx_deriv.prodMk hy_deriv

/-- Specialization of `tov_change_of_variables` to the stiff relativistic equation of state
`p = c² ϱ` (`κ = 1`), yielding `x' = y - x` and `y' = 2y - y(x + y)/(1 - x) = relA(x)y - relB(x)y²`
from Section 4 of the paper. -/
theorem tov_change_of_variables_stiff {G c : ℝ} {m ϱ p : ℝ → ℝ} {t ϱ' p' : ℝ}
    (hc : c ≠ 0)
    (hsub : Real.exp t * c ^ 2 - 2 * G * m (Real.exp t) ≠ 0)
    (hm : HasDerivAt m (4 * Real.pi * (Real.exp t) ^ 2 * ϱ (Real.exp t)) (Real.exp t))
    (hϱ : HasDerivAt ϱ ϱ' (Real.exp t))
    (hp_eos : ∀ r : ℝ, p r = c ^ 2 * ϱ r)
    (hp_deriv : HasDerivAt p p' (Real.exp t))
    (htov : p' =
      -(G * (ϱ (Real.exp t) * c ^ 2 + p (Real.exp t)) *
          (m (Real.exp t) * c ^ 2 + 4 * Real.pi * (Real.exp t) ^ 3 * p (Real.exp t))) /
        (Real.exp t * c ^ 2 * (Real.exp t * c ^ 2 - 2 * G * m (Real.exp t)))) :
    let x : ℝ → ℝ := fun s ↦ 2 * G * m (Real.exp s) / (Real.exp s * c ^ 2)
    let y : ℝ → ℝ := fun s ↦ 8 * G * Real.pi * (Real.exp s) ^ 2 * ϱ (Real.exp s) / c ^ 2
    HasDerivAt (fun s ↦ (x s, y s)) (cloudField relA relB (x t, y t)) t ∧
      (cloudField relA relB (x t, y t)).2 = 2 * y t - y t * (x t + y t) / (1 - x t) := by
  intro x y
  have hp_one : ∀ r : ℝ, p r = 1 * c ^ 2 * ϱ r := fun r ↦ by simp [hp_eos r]
  have hmain := tov_change_of_variables hc one_ne_zero hsub hm hϱ hp_one hp_deriv htov
  have h1mx_ne : 1 - x t ≠ 0 := by
    intro hzero
    apply hsub
    have hrc2 : Real.exp t * c ^ 2 ≠ 0 := mul_ne_zero (Real.exp_pos t).ne' (pow_ne_zero 2 hc)
    have hcalc : (1 - x t) * (Real.exp t * c ^ 2) =
        Real.exp t * c ^ 2 - 2 * G * m (Real.exp t) := by
      dsimp [x]
      field_simp [hrc2]
    rw [hzero, zero_mul] at hcalc
    exact hcalc.symm
  have heq : cloudField (kappaA 1) (kappaB 1) (x t, y t) = cloudField relA relB (x t, y t) := by
    have h2_ne : 2 * (1 : ℝ) * (1 - x t) ≠ 0 := mul_ne_zero (by norm_num) h1mx_ne
    ext
    · rfl
    · simp only [cloudField_snd, kappaA_apply, kappaB_apply, relA_apply, relB_apply]
      field_simp [h1mx_ne, h2_ne]
      ring
  refine ⟨heq ▸ hmain, ?_⟩
  simp only [cloudField_snd, relA_apply, relB_apply]
  field_simp [h1mx_ne]
  ring

end Papers.arxiv_2412_20791
