module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makrina Agaoglou, Michal Feckan, Michal
   Pospisil, Vassilis M. Rothos, Alexander F. Vakakis, "Periodically Forced Nonlinear
   Oscillatory Acoustic Vacuum", arXiv:2401.14227 (v1), https://arxiv.org/abs/2401.14227v1, DOI:
   https://doi.org/10.3390/axioms7040069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_14227/README.md.
-/

public import PaperLib.Analysis.ODE.PeriodicPoincare
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Shared Definitions for the Periodically Forced Nonlinear Oscillatory Acoustic Vacuum

Defines all mathematical objects used in the formalization of `arXiv:2401.14227v1`:
the discrete acoustic-vacuum lattice matrix and modal basis (Section 2), the two-mode
periodically perturbed system (`eq.29`), unperturbed slow system (`eq.32`), exact unperturbed
periodic solutions (`sol1`, `eq.34c`), action-angle coordinate map, asymptotic limits (`eq.34d`),
perturbation components, and Melnikov functions (`m1`, `m2`, `m4`, `con1`).

## Main declarations

* `latticeMatrix`, `modeFreq`, `modeVec`: discrete Laplacian and its sine eigenbasis.
* `twoModeVectorField`, `unpertSlowField`, `firstIntegral`: ODE vector fields and first integral.
* `slowTheta`, `slowDelta`, `unpertTheta`, `unpertDelta`, `unpertOrbit`: exact unperturbed orbits.
* `aaTheta`, `aaDelta`: action-angle coordinates on `(0, 1) × ℝ`.
* `asympTheta`, `asympDelta`: `ρ → ∞` limiting profiles.
* `g11`, `g12`, `g21`, `g22`, `g31`, `g32`, `g1`, `g2`, `g3`: perturbation terms.
* `melnikovM1`, `melnikovM2`, `melnikovBar11`, `melnikovBar12`, `melnikovBar21`, `melnikovBar22`,
  `melnikovBar1`, `melnikovBar2`, `melnikovTilde`, `melnikovJacobianDet`: Melnikov functions and
  Jacobian determinant.
* `asympMelnikovBar11`, `asympMelnikovBar12`, `asympMelnikovBar21`, `asympMelnikovBar22`,
  `asympMelnikovTilde`: closed-form asymptotic Melnikov formulas.

## Source correspondence

* `P7.tex` (`arXiv:2401.14227v1`), Sections 2–4:
  `eq.6`, `eq.6b`, `eq.6c`, `eq.29`, `eq.29a`, `eq.32`, `sol1`, `eq.34c`, `m1`, `m2`, `m4`,
  `con1`, `eq.34d`.

## Formalization notes

See `Papers/arxiv_2401_14227/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14227

open Real MeasureTheory

/-! ### Section 2: Acoustic Vacuum Lattice and Modal Basis -/

/-- The `N × N` symmetric tridiagonal discrete Laplacian matrix `M` with `2` on the diagonal and
`-1` on the first super- and sub-diagonals (`P7.tex:164-169`). -/
def latticeMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (2 : ℝ)
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then (-1 : ℝ)
    else 0

theorem latticeMatrix_def (N : ℕ) :
    latticeMatrix N = Matrix.of fun (i j : Fin N) ↦
      if i = j then (2 : ℝ)
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then (-1 : ℝ)
      else 0 := by rfl

@[simp]
theorem latticeMatrix_apply (N : ℕ) (i j : Fin N) :
    latticeMatrix N i j =
      if i = j then (2 : ℝ)
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then (-1 : ℝ)
      else 0 := by rfl

/-- The `(p + 1)`-th natural linear frequency `ω_{p+1} = 2 sin(π (p + 1) / (2 (N + 1)))`
(`P7.tex:148`). -/
def modeFreq (N : ℕ) (p : Fin N) : ℝ :=
  2 * Real.sin (Real.pi * ((p : ℕ) + 1 : ℝ) / (2 * ((N : ℝ) + 1)))

theorem modeFreq_def (N : ℕ) (p : Fin N) :
    modeFreq N p = 2 * Real.sin (Real.pi * ((p : ℕ) + 1 : ℝ) / (2 * ((N : ℝ) + 1))) := by rfl

/-- The `(p + 1)`-th eigenvector `φ_{p+1}` of `latticeMatrix N` in `EuclideanSpace ℝ (Fin N)`,
with `(i + 1)`-th entry `sin(π (p + 1) (i + 1) / (N + 1))` (`P7.tex:171`). -/
def modeVec (N : ℕ) (p : Fin N) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦
    Real.sin (Real.pi * ((p : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) / ((N : ℝ) + 1))

theorem modeVec_def (N : ℕ) (p : Fin N) :
    modeVec N p = WithLp.toLp 2 fun i : Fin N ↦
      Real.sin (Real.pi * ((p : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) / ((N : ℝ) + 1)) := by rfl

@[simp]
theorem modeVec_apply (N : ℕ) (p i : Fin N) :
    modeVec N p i =
      Real.sin (Real.pi * ((p : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) / ((N : ℝ) + 1)) := by rfl

/-- Zero-boundary extension of a lattice displacement vector `w : Fin N → ℝ` to `q ∈ Fin (N + 2)`,
setting `w₀ = 0` and `w_{N+1} = 0`. -/
def padBoundary {N : ℕ} (w : Fin N → ℝ) (q : ℕ) : ℝ :=
  if h : 1 ≤ q ∧ q ≤ N then w ⟨q - 1, by omega⟩ else 0

theorem padBoundary_def {N : ℕ} (w : Fin N → ℝ) (q : ℕ) :
    padBoundary w q = if h : 1 ≤ q ∧ q ≤ N then w ⟨q - 1, by omega⟩ else 0 := by rfl

@[simp]
theorem padBoundary_zero {N : ℕ} (w : Fin N → ℝ) : padBoundary w 0 = 0 := by
  simp [padBoundary]

@[simp]
theorem padBoundary_succ_self {N : ℕ} (w : Fin N → ℝ) : padBoundary w (N + 1) = 0 := by
  simp [padBoundary]

@[simp]
theorem padBoundary_succ_fin {N : ℕ} (w : Fin N → ℝ) (i : Fin N) :
    padBoundary w ((i : ℕ) + 1) = w i := by
  have hi : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ N := ⟨by omega, i.isLt⟩
  simp [padBoundary, hi]

/-! ### Section 3: Two-Mode Periodically Perturbed System and Unperturbed Flow -/

/-- The time period `T = 2π / P` of the resonant forcing in `eq.29` (`P7.tex:365`). -/
def forcingPeriod (P : ℝ) : ℝ := 2 * Real.pi / P

theorem forcingPeriod_def (P : ℝ) : forcingPeriod P = 2 * Real.pi / P := by rfl

/-- The threshold `ρ_min = 2 k P² √k` above which `K(ρ) = 4 k³ P⁴ / ρ² ∈ (0, 1)`
(`P7.tex:359`). -/
def rhoThreshold (k : ℕ) (P : ℝ) : ℝ := 2 * (k : ℝ) * P ^ 2 * Real.sqrt (k : ℝ)

theorem rhoThreshold_def (k : ℕ) (P : ℝ) :
    rhoThreshold k P = 2 * (k : ℝ) * P ^ 2 * Real.sqrt (k : ℝ) := by rfl

/-- The resonant first-integral value `K(ρ) = 4 k³ P⁴ / ρ²` yielding a `2π / P`-periodic
unperturbed orbit (`P7.tex:363`). -/
def resonantK (k : ℕ) (P ρ : ℝ) : ℝ := 4 * (k : ℝ) ^ 3 * P ^ 4 / ρ ^ 2

theorem resonantK_def (k : ℕ) (P ρ : ℝ) :
    resonantK k P ρ = 4 * (k : ℝ) ^ 3 * P ^ 4 / ρ ^ 2 := by rfl

/-- First integral `I(θ, Δ) = sin(2θ) sin(Δ)` of the unperturbed slow system (`P7.tex:280`). -/
def firstIntegral (θ Δ : ℝ) : ℝ := Real.sin (2 * θ) * Real.sin Δ

theorem firstIntegral_def (θ Δ : ℝ) : firstIntegral θ Δ = Real.sin (2 * θ) * Real.sin Δ := by rfl

/-- Partial derivative `∂I/∂θ = 2 cos(2θ) sin(Δ)` of `firstIntegral`. -/
def dFirstIntegral_dTheta (θ Δ : ℝ) : ℝ := 2 * Real.cos (2 * θ) * Real.sin Δ

theorem dFirstIntegral_dTheta_def (θ Δ : ℝ) :
    dFirstIntegral_dTheta θ Δ = 2 * Real.cos (2 * θ) * Real.sin Δ := by rfl

/-- Partial derivative `∂I/∂Δ = sin(2θ) cos(Δ)` of `firstIntegral`. -/
def dFirstIntegral_dDelta (θ Δ : ℝ) : ℝ := Real.sin (2 * θ) * Real.cos Δ

theorem dFirstIntegral_dDelta_def (θ Δ : ℝ) :
    dFirstIntegral_dDelta θ Δ = Real.sin (2 * θ) * Real.cos Δ := by rfl

/-- Perturbation components `g11, g12, g21, g22, g31, g32` from Section 4 (`P7.tex:424-429`). -/
def g11 (k : ℕ) (P β₁ θ _Δ τ : ℝ) : ℝ :=
  -Real.cos θ * Real.cos (P * τ) * Real.cos ((k : ℝ) * P * τ + β₁)

theorem g11_def (k : ℕ) (P β₁ θ Δ τ : ℝ) :
    g11 k P β₁ θ Δ τ = -Real.cos θ * Real.cos (P * τ) * Real.cos ((k : ℝ) * P * τ + β₁) := by rfl

/-- Perturbation component `g12` (`P7.tex:425`). -/
def g12 (k : ℕ) (P β₁ θ Δ τ : ℝ) : ℝ :=
  Real.sin θ * Real.cos (P * τ) * Real.cos ((k : ℝ) * P * τ + Δ + β₁)

theorem g12_def (k : ℕ) (P β₁ θ Δ τ : ℝ) :
    g12 k P β₁ θ Δ τ =
      Real.sin θ * Real.cos (P * τ) * Real.cos ((k : ℝ) * P * τ + Δ + β₁) := by rfl

/-- Perturbation component `g21` (`P7.tex:426`). -/
def g21 (k : ℕ) (P β₁ θ _Δ τ : ℝ) : ℝ :=
  -(Real.cos (P * τ) / Real.sin θ) * Real.sin ((k : ℝ) * P * τ + β₁)

theorem g21_def (k : ℕ) (P β₁ θ Δ τ : ℝ) :
    g21 k P β₁ θ Δ τ =
      -(Real.cos (P * τ) / Real.sin θ) * Real.sin ((k : ℝ) * P * τ + β₁) := by rfl

/-- Perturbation component `g22` (`P7.tex:427`). -/
def g22 (k : ℕ) (P β₁ θ Δ τ : ℝ) : ℝ :=
  (Real.cos (P * τ) / Real.cos θ) * Real.sin ((k : ℝ) * P * τ + Δ + β₁)

theorem g22_def (k : ℕ) (P β₁ θ Δ τ : ℝ) :
    g22 k P β₁ θ Δ τ =
      (Real.cos (P * τ) / Real.cos θ) * Real.sin ((k : ℝ) * P * τ + Δ + β₁) := by rfl

/-- Perturbation component `g31` (`P7.tex:428`). -/
def g31 (k : ℕ) (P β₁ θ _Δ τ : ℝ) : ℝ :=
  -Real.sin θ * Real.cos (P * τ) * Real.cos ((k : ℝ) * P * τ + β₁)

theorem g31_def (k : ℕ) (P β₁ θ Δ τ : ℝ) :
    g31 k P β₁ θ Δ τ = -Real.sin θ * Real.cos (P * τ) * Real.cos ((k : ℝ) * P * τ + β₁) := by rfl

/-- Perturbation component `g32` (`P7.tex:429`). -/
def g32 (k : ℕ) (P β₁ θ Δ τ : ℝ) : ℝ :=
  -Real.cos θ * Real.cos (P * τ) * Real.cos ((k : ℝ) * P * τ + Δ + β₁)

theorem g32_def (k : ℕ) (P β₁ θ Δ τ : ℝ) :
    g32 k P β₁ θ Δ τ =
      -Real.cos θ * Real.cos (P * τ) * Real.cos ((k : ℝ) * P * τ + Δ + β₁) := by rfl

/-- Combined perturbation `g1 = μ₁ g11 + μ₂ g12` (`P7.tex:419`). -/
def g1 (k : ℕ) (P μ₁ μ₂ β₁ θ Δ τ : ℝ) : ℝ :=
  μ₁ * g11 k P β₁ θ Δ τ + μ₂ * g12 k P β₁ θ Δ τ

theorem g1_def (k : ℕ) (P μ₁ μ₂ β₁ θ Δ τ : ℝ) :
    g1 k P μ₁ μ₂ β₁ θ Δ τ = μ₁ * g11 k P β₁ θ Δ τ + μ₂ * g12 k P β₁ θ Δ τ := by rfl

/-- Combined perturbation `g2 = μ₁ g21 + μ₂ g22` (`P7.tex:419`). -/
def g2 (k : ℕ) (P μ₁ μ₂ β₁ θ Δ τ : ℝ) : ℝ :=
  μ₁ * g21 k P β₁ θ Δ τ + μ₂ * g22 k P β₁ θ Δ τ

theorem g2_def (k : ℕ) (P μ₁ μ₂ β₁ θ Δ τ : ℝ) :
    g2 k P μ₁ μ₂ β₁ θ Δ τ = μ₁ * g21 k P β₁ θ Δ τ + μ₂ * g22 k P β₁ θ Δ τ := by rfl

/-- Combined perturbation `g3 = μ₁ g31 + μ₂ g32` (`P7.tex:419`). -/
def g3 (k : ℕ) (P μ₁ μ₂ β₁ θ Δ τ : ℝ) : ℝ :=
  μ₁ * g31 k P β₁ θ Δ τ + μ₂ * g32 k P β₁ θ Δ τ

theorem g3_def (k : ℕ) (P μ₁ μ₂ β₁ θ Δ τ : ℝ) :
    g3 k P μ₁ μ₂ β₁ θ Δ τ = μ₁ * g31 k P β₁ θ Δ τ + μ₂ * g32 k P β₁ θ Δ τ := by rfl

/-- The right-hand side vector field of the periodically perturbed two-mode ODE `eq.29`
for state `x = (θ, Δ, ρ) : ℝ × ℝ × ℝ` (`P7.tex:250-258`, `380-382`). -/
def twoModeVectorField (k : ℕ) (P μ₁ μ₂ β₁ ε : ℝ) (τ : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let θ := x.1
  let Δ := x.2.1
  let ρ := x.2.2
  ( -(ρ ^ 2 / (16 * (k : ℝ) ^ 3 * P ^ 3)) * Real.sin (2 * θ) * Real.sin (2 * Δ) +
      ε * ρ⁻¹ * g1 k P μ₁ μ₂ β₁ θ Δ τ,
    (ρ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3)) * Real.cos (2 * θ) * Real.sin Δ ^ 2 +
      ε * ρ⁻¹ * g2 k P μ₁ μ₂ β₁ θ Δ τ,
    ε * g3 k P μ₁ μ₂ β₁ θ Δ τ )

theorem twoModeVectorField_def (k : ℕ) (P μ₁ μ₂ β₁ ε : ℝ) (τ : ℝ) (x : ℝ × ℝ × ℝ) :
    twoModeVectorField k P μ₁ μ₂ β₁ ε τ x =
      ( -(x.2.2 ^ 2 / (16 * (k : ℝ) ^ 3 * P ^ 3)) * Real.sin (2 * x.1) * Real.sin (2 * x.2.1) +
          ε * x.2.2⁻¹ * g1 k P μ₁ μ₂ β₁ x.1 x.2.1 τ,
        (x.2.2 ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3)) * Real.cos (2 * x.1) * Real.sin x.2.1 ^ 2 +
          ε * x.2.2⁻¹ * g2 k P μ₁ μ₂ β₁ x.1 x.2.1 τ,
        ε * g3 k P μ₁ μ₂ β₁ x.1 x.2.1 τ ) := by rfl

/-- The right-hand side of the autonomous rescaled slow system `eq.32` for `(θ, Δ)`
(`P7.tex:276-277`). -/
def unpertSlowField (x : ℝ × ℝ) : ℝ × ℝ :=
  (-(1 / 2 : ℝ) * Real.sin (2 * x.1) * Real.sin (2 * x.2),
   2 * Real.cos (2 * x.1) * Real.sin x.2 ^ 2)

theorem unpertSlowField_def (x : ℝ × ℝ) :
    unpertSlowField x =
      (-(1 / 2 : ℝ) * Real.sin (2 * x.1) * Real.sin (2 * x.2),
       2 * Real.cos (2 * x.1) * Real.sin x.2 ^ 2) := by rfl

/-- Action-angle `θ`-coordinate on `(0, 1) × ℝ`:
`aaTheta I φ = (1 / 2) arccos(√(1 - I²) cos φ)`. -/
def aaTheta (I φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.arccos (Real.sqrt (1 - I ^ 2) * Real.cos φ)

theorem aaTheta_def (I φ : ℝ) :
    aaTheta I φ = (1 / 2 : ℝ) * Real.arccos (Real.sqrt (1 - I ^ 2) * Real.cos φ) := by rfl

/-- Action-angle `Δ`-coordinate on `(0, 1) × ℝ`, using the standard continuous branch
`arccot u = π / 2 - arctan u`, so `π - arccot u = π / 2 + arctan u`:
`aaDelta I φ = π / 2 + arctan((√(1 - I²) / I) sin φ)`. -/
def aaDelta (I φ : ℝ) : ℝ :=
  Real.pi / 2 + Real.arctan ((Real.sqrt (1 - I ^ 2) / I) * Real.sin φ)

theorem aaDelta_def (I φ : ℝ) :
    aaDelta I φ = Real.pi / 2 + Real.arctan ((Real.sqrt (1 - I ^ 2) / I) * Real.sin φ) := by rfl

/-- Exact `θ`-solution of the unperturbed slow system `eq.32` (`sol1`, `P7.tex:298`). -/
def slowTheta (K τ₂ : ℝ) : ℝ := aaTheta K (2 * K * τ₂)

theorem slowTheta_def (K τ₂ : ℝ) :
    slowTheta K τ₂ = (1 / 2 : ℝ) * Real.arccos (Real.sqrt (1 - K ^ 2) * Real.cos (2 * K * τ₂)) :=
  by rfl

theorem slowTheta_eq_aaTheta (K τ₂ : ℝ) : slowTheta K τ₂ = aaTheta K (2 * K * τ₂) := by rfl

/-- Exact `Δ`-solution of the unperturbed slow system `eq.32` (`P7.tex:306, 322`). -/
def slowDelta (K τ₂ : ℝ) : ℝ := aaDelta K (2 * K * τ₂)

theorem slowDelta_def (K τ₂ : ℝ) :
    slowDelta K τ₂ =
      Real.pi / 2 + Real.arctan ((Real.sqrt (1 - K ^ 2) / K) * Real.sin (2 * K * τ₂)) := by rfl

theorem slowDelta_eq_aaDelta (K τ₂ : ℝ) : slowDelta K τ₂ = aaDelta K (2 * K * τ₂) := by rfl

/-- Exact `2π / P`-periodic `θ`-profile of the resonant unperturbed solution `eq.34c`
(`P7.tex:369`). -/
def unpertTheta (k : ℕ) (P ρ τ : ℝ) : ℝ :=
  aaTheta (resonantK k P ρ) (P * τ)

theorem unpertTheta_def (k : ℕ) (P ρ τ : ℝ) :
    unpertTheta k P ρ τ = aaTheta (resonantK k P ρ) (P * τ) := by rfl

/-- Exact `2π / P`-periodic `Δ`-profile of the resonant unperturbed solution `eq.34c`
(`P7.tex:370`). -/
def unpertDelta (k : ℕ) (P ρ τ : ℝ) : ℝ :=
  aaDelta (resonantK k P ρ) (P * τ)

theorem unpertDelta_def (k : ℕ) (P ρ τ : ℝ) :
    unpertDelta k P ρ τ = aaDelta (resonantK k P ρ) (P * τ) := by rfl

/-- The resonant `2π / P`-periodic unperturbed orbit `(θ(ρ, τ), Δ(ρ, τ), ρ)` of `eq.29a`
(`eq.34c`, `P7.tex:367-372`). -/
def unpertOrbit (k : ℕ) (P ρ τ : ℝ) : ℝ × ℝ × ℝ :=
  (unpertTheta k P ρ τ, unpertDelta k P ρ τ, ρ)

theorem unpertOrbit_def (k : ℕ) (P ρ τ : ℝ) :
    unpertOrbit k P ρ τ = (unpertTheta k P ρ τ, unpertDelta k P ρ τ, ρ) := by rfl

/-- The `ρ → ∞` asymptotic profile `θ(∞, τ)` on `[0, 2π / P]` (`eq.34d`, `P7.tex:477-478`). -/
def asympTheta (P τ : ℝ) : ℝ :=
  if τ ≤ Real.pi / P then P * τ / 2 else Real.pi - P * τ / 2

theorem asympTheta_def (P τ : ℝ) :
    asympTheta P τ = if τ ≤ Real.pi / P then P * τ / 2 else Real.pi - P * τ / 2 := by rfl

/-- The `ρ → ∞` asymptotic profile `Δ(∞, τ)` on `[0, 2π / P]` (`eq.34d`, `P7.tex:479-481`). -/
def asympDelta (P τ : ℝ) : ℝ :=
  if 0 < τ ∧ τ < Real.pi / P then Real.pi
  else if Real.pi / P < τ ∧ τ < 2 * Real.pi / P then 0
  else Real.pi / 2

theorem asympDelta_def (P τ : ℝ) :
    asympDelta P τ =
      if 0 < τ ∧ τ < Real.pi / P then Real.pi
      else if Real.pi / P < τ ∧ τ < 2 * Real.pi / P then 0
      else Real.pi / 2 := by rfl

/-! ### Section 4: Melnikov Functions and Asymptotic Limits -/

/-- Melnikov component `\bar M_{11}(β₁, ρ)` (`P7.tex:438, 465-466`). -/
def melnikovBar11 (k : ℕ) (P β₁ ρ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..(forcingPeriod P),
    (dFirstIntegral_dTheta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
        g11 k P β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ +
      dFirstIntegral_dDelta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
        g21 k P β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ)

theorem melnikovBar11_def (k : ℕ) (P β₁ ρ : ℝ) :
    melnikovBar11 k P β₁ ρ =
      ∫ τ in (0 : ℝ)..(forcingPeriod P),
        (dFirstIntegral_dTheta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
            g11 k P β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ +
          dFirstIntegral_dDelta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
            g21 k P β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ) := by rfl

/-- Melnikov component `\bar M_{12}(β₁, ρ)` (`P7.tex:438, 467-468`). -/
def melnikovBar12 (k : ℕ) (P β₁ ρ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..(forcingPeriod P),
    (dFirstIntegral_dTheta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
        g12 k P β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ +
      dFirstIntegral_dDelta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
        g22 k P β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ)

theorem melnikovBar12_def (k : ℕ) (P β₁ ρ : ℝ) :
    melnikovBar12 k P β₁ ρ =
      ∫ τ in (0 : ℝ)..(forcingPeriod P),
        (dFirstIntegral_dTheta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
            g12 k P β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ +
          dFirstIntegral_dDelta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
            g22 k P β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ) := by rfl

/-- Melnikov component `\bar M_{21}(β₁, ρ)` (`P7.tex:438, 469`). -/
def melnikovBar21 (k : ℕ) (P β₁ ρ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..(forcingPeriod P),
    g31 k P β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ

theorem melnikovBar21_def (k : ℕ) (P β₁ ρ : ℝ) :
    melnikovBar21 k P β₁ ρ =
      ∫ τ in (0 : ℝ)..(forcingPeriod P),
        g31 k P β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ := by rfl

/-- Melnikov component `\bar M_{22}(β₁, ρ)` (`P7.tex:438, 470`). -/
def melnikovBar22 (k : ℕ) (P β₁ ρ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..(forcingPeriod P),
    g32 k P β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ

theorem melnikovBar22_def (k : ℕ) (P β₁ ρ : ℝ) :
    melnikovBar22 k P β₁ ρ =
      ∫ τ in (0 : ℝ)..(forcingPeriod P),
        g32 k P β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ := by rfl

/-- Reduced first Melnikov component `\bar M₁(β₁, ρ)` (`P7.tex:413`). -/
def melnikovBar1 (k : ℕ) (P μ₁ μ₂ β₁ ρ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..(forcingPeriod P),
    (dFirstIntegral_dTheta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
        g1 k P μ₁ μ₂ β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ +
      dFirstIntegral_dDelta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
        g2 k P μ₁ μ₂ β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ)

theorem melnikovBar1_def (k : ℕ) (P μ₁ μ₂ β₁ ρ : ℝ) :
    melnikovBar1 k P μ₁ μ₂ β₁ ρ =
      ∫ τ in (0 : ℝ)..(forcingPeriod P),
        (dFirstIntegral_dTheta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
            g1 k P μ₁ μ₂ β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ +
          dFirstIntegral_dDelta (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) *
            g2 k P μ₁ μ₂ β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ) := by rfl

/-- Reduced second Melnikov component `\bar M₂(β₁, ρ)` (`P7.tex:413`). -/
def melnikovBar2 (k : ℕ) (P μ₁ μ₂ β₁ ρ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..(forcingPeriod P),
    g3 k P μ₁ μ₂ β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ

theorem melnikovBar2_def (k : ℕ) (P μ₁ μ₂ β₁ ρ : ℝ) :
    melnikovBar2 k P μ₁ μ₂ β₁ ρ =
      ∫ τ in (0 : ℝ)..(forcingPeriod P),
        g3 k P μ₁ μ₂ β₁ (unpertTheta k P ρ τ) (unpertDelta k P ρ τ) τ := by rfl

/-- First Melnikov component `M₁(β₁, ρ) = ρ⁻¹ \bar M₁(β₁, ρ) - K'(ρ) \bar M₂(β₁, ρ)`
(`m1`, `P7.tex:392-393`). -/
def melnikovM1 (k : ℕ) (P μ₁ μ₂ β₁ ρ : ℝ) : ℝ :=
  ρ⁻¹ * melnikovBar1 k P μ₁ μ₂ β₁ ρ -
    deriv (resonantK k P) ρ * melnikovBar2 k P μ₁ μ₂ β₁ ρ

theorem melnikovM1_def (k : ℕ) (P μ₁ μ₂ β₁ ρ : ℝ) :
    melnikovM1 k P μ₁ μ₂ β₁ ρ =
      ρ⁻¹ * melnikovBar1 k P μ₁ μ₂ β₁ ρ -
        deriv (resonantK k P) ρ * melnikovBar2 k P μ₁ μ₂ β₁ ρ := by rfl

/-- Second Melnikov component `M₂(β₁, ρ) = \bar M₂(β₁, ρ)` (`m2`, `P7.tex:406`). -/
def melnikovM2 (k : ℕ) (P μ₁ μ₂ β₁ ρ : ℝ) : ℝ :=
  melnikovBar2 k P μ₁ μ₂ β₁ ρ

theorem melnikovM2_def (k : ℕ) (P μ₁ μ₂ β₁ ρ : ℝ) :
    melnikovM2 k P μ₁ μ₂ β₁ ρ = melnikovBar2 k P μ₁ μ₂ β₁ ρ := by rfl

/-- Scalar Melnikov determinant `\tilde M(β₁, ρ) = \bar M₁₁ \bar M₂₂ - \bar M₁₂ \bar M₂₁`
(`m4`, `P7.tex:447`). -/
def melnikovTilde (k : ℕ) (P β₁ ρ : ℝ) : ℝ :=
  melnikovBar11 k P β₁ ρ * melnikovBar22 k P β₁ ρ -
    melnikovBar12 k P β₁ ρ * melnikovBar21 k P β₁ ρ

theorem melnikovTilde_def (k : ℕ) (P β₁ ρ : ℝ) :
    melnikovTilde k P β₁ ρ =
      melnikovBar11 k P β₁ ρ * melnikovBar22 k P β₁ ρ -
        melnikovBar12 k P β₁ ρ * melnikovBar21 k P β₁ ρ := by rfl

/-- The `2 × 2` Jacobian determinant of `(β₁, ρ) ↦ (\bar M₁(β₁, ρ), \bar M₂(β₁, ρ))` in `con1`
(`P7.tex:453-454`). -/
def melnikovJacobianDet (k : ℕ) (P μ₁ μ₂ β₁ ρ : ℝ) : ℝ :=
  let F₁ : ℝ × ℝ → ℝ := fun q ↦ melnikovBar1 k P μ₁ μ₂ q.1 q.2
  let F₂ : ℝ × ℝ → ℝ := fun q ↦ melnikovBar2 k P μ₁ μ₂ q.1 q.2
  fderiv ℝ F₁ (β₁, ρ) (1, 0) * fderiv ℝ F₂ (β₁, ρ) (0, 1) -
    fderiv ℝ F₁ (β₁, ρ) (0, 1) * fderiv ℝ F₂ (β₁, ρ) (1, 0)

theorem melnikovJacobianDet_def (k : ℕ) (P μ₁ μ₂ β₁ ρ : ℝ) :
    melnikovJacobianDet k P μ₁ μ₂ β₁ ρ =
      fderiv ℝ (fun q : ℝ × ℝ ↦ melnikovBar1 k P μ₁ μ₂ q.1 q.2) (β₁, ρ) (1, 0) *
        fderiv ℝ (fun q : ℝ × ℝ ↦ melnikovBar2 k P μ₁ μ₂ q.1 q.2) (β₁, ρ) (0, 1) -
      fderiv ℝ (fun q : ℝ × ℝ ↦ melnikovBar1 k P μ₁ μ₂ q.1 q.2) (β₁, ρ) (0, 1) *
        fderiv ℝ (fun q : ℝ × ℝ ↦ melnikovBar2 k P μ₁ μ₂ q.1 q.2) (β₁, ρ) (1, 0) := by rfl

/-- Closed-form asymptotic Melnikov component `\bar M_{11}(β₁, ∞)` (`P7.tex:490`). -/
def asympMelnikovBar11 (k : ℕ) (P β₁ : ℝ) : ℝ :=
  16 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 5) * Real.cos β₁ /
    ((16 * (k : ℝ) ^ 4 - 40 * (k : ℝ) ^ 2 + 9) * P)

theorem asympMelnikovBar11_def (k : ℕ) (P β₁ : ℝ) :
    asympMelnikovBar11 k P β₁ =
      16 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 5) * Real.cos β₁ /
        ((16 * (k : ℝ) ^ 4 - 40 * (k : ℝ) ^ 2 + 9) * P) := by rfl

/-- Closed-form asymptotic Melnikov component `\bar M_{12}(β₁, ∞)` (`P7.tex:492`). -/
def asympMelnikovBar12 (k : ℕ) (P β₁ : ℝ) : ℝ :=
  -(8 * (4 * (k : ℝ) ^ 2 + 3) * Real.sin β₁) /
    ((16 * (k : ℝ) ^ 4 - 40 * (k : ℝ) ^ 2 + 9) * P)

theorem asympMelnikovBar12_def (k : ℕ) (P β₁ : ℝ) :
    asympMelnikovBar12 k P β₁ =
      -(8 * (4 * (k : ℝ) ^ 2 + 3) * Real.sin β₁) /
        ((16 * (k : ℝ) ^ 4 - 40 * (k : ℝ) ^ 2 + 9) * P) := by rfl

/-- Closed-form asymptotic Melnikov component `\bar M_{21}(β₁, ∞)` (`P7.tex:494`). -/
def asympMelnikovBar21 (k : ℕ) (P β₁ : ℝ) : ℝ :=
  4 * (4 * (k : ℝ) ^ 2 + 3) * Real.cos β₁ /
    ((16 * (k : ℝ) ^ 4 - 40 * (k : ℝ) ^ 2 + 9) * P)

theorem asympMelnikovBar21_def (k : ℕ) (P β₁ : ℝ) :
    asympMelnikovBar21 k P β₁ =
      4 * (4 * (k : ℝ) ^ 2 + 3) * Real.cos β₁ /
        ((16 * (k : ℝ) ^ 4 - 40 * (k : ℝ) ^ 2 + 9) * P) := by rfl

/-- Closed-form asymptotic Melnikov component `\bar M_{22}(β₁, ∞)` (`P7.tex:496`). -/
def asympMelnikovBar22 (k : ℕ) (P β₁ : ℝ) : ℝ :=
  -(8 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 5) * Real.sin β₁) /
    ((16 * (k : ℝ) ^ 4 - 40 * (k : ℝ) ^ 2 + 9) * P)

theorem asympMelnikovBar22_def (k : ℕ) (P β₁ : ℝ) :
    asympMelnikovBar22 k P β₁ =
      -(8 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 5) * Real.sin β₁) /
        ((16 * (k : ℝ) ^ 4 - 40 * (k : ℝ) ^ 2 + 9) * P) := by rfl

/-- Closed-form asymptotic scalar determinant `\tilde M(β₁, ∞)` (`P7.tex:502`). -/
def asympMelnikovTilde (k : ℕ) (P β₁ : ℝ) : ℝ :=
  -(16 * Real.sin (2 * β₁)) / ((4 * (k : ℝ) ^ 2 - 9) * P ^ 2)

theorem asympMelnikovTilde_def (k : ℕ) (P β₁ : ℝ) :
    asympMelnikovTilde k P β₁ =
      -(16 * Real.sin (2 * β₁)) / ((4 * (k : ℝ) ^ 2 - 9) * P ^ 2) := by rfl

/-! ### Basic Positivity, Bounds, and Periodicity Lemmas -/

/-- For `0 < P`, the forcing period `2π / P` is strictly positive. -/
theorem forcingPeriod_pos {P : ℝ} (hP : 0 < P) : 0 < forcingPeriod P :=
  div_pos (by positivity) hP

/-- For `0 < k` and `0 < P`, the threshold `2 k P² √k` is strictly positive. -/
theorem rhoThreshold_pos {k : ℕ} {P : ℝ} (hk : 0 < k) (hP : 0 < P) : 0 < rhoThreshold k P := by
  rw [rhoThreshold_def]
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  positivity

/-- The square of `rhoThreshold k P` equals `4 k³ P⁴`. -/
theorem rhoThreshold_sq (k : ℕ) (P : ℝ) :
    rhoThreshold k P ^ 2 = 4 * (k : ℝ) ^ 3 * P ^ 4 := by
  rw [rhoThreshold_def]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  calc
    (2 * (k : ℝ) * P ^ 2 * Real.sqrt (k : ℝ)) ^ 2
        = 4 * (k : ℝ) ^ 2 * P ^ 4 * (Real.sqrt (k : ℝ)) ^ 2 := by ring
    _ = 4 * (k : ℝ) ^ 2 * P ^ 4 * (k : ℝ) := by rw [Real.sq_sqrt hk]
    _ = 4 * (k : ℝ) ^ 3 * P ^ 4 := by ring

/-- Above the threshold `rhoThreshold k P < ρ`, the resonant integral `K(ρ)` lies in `(0, 1)`. -/
theorem resonantK_mem_Ioo {k : ℕ} {P ρ : ℝ} (hk : 0 < k) (hP : 0 < P)
    (hρ : rhoThreshold k P < ρ) : resonantK k P ρ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hρ_pos : 0 < ρ := (rhoThreshold_pos hk hP).trans hρ
  have hsq : 4 * (k : ℝ) ^ 3 * P ^ 4 < ρ ^ 2 := by
    rw [← rhoThreshold_sq]
    nlinarith [rhoThreshold_pos hk hP]
  refine ⟨?_, ?_⟩
  · rw [resonantK_def]
    positivity
  · rw [resonantK_def, div_lt_one (sq_pos_of_pos hρ_pos)]
    exact hsq

/-- For any natural number `k`, `4 k² - 9 ≠ 0`. -/
theorem four_mul_sq_sub_nine_ne_zero (k : ℕ) : (4 * (k : ℝ) ^ 2 - 9 : ℝ) ≠ 0 := by
  intro h
  have h1 : (2 * (k : ℝ)) ^ 2 = (3 : ℝ) ^ 2 := by linarith
  have h2 : (2 * k : ℕ) ^ 2 = 3 ^ 2 := by exact_mod_cast h1
  have h3 : 2 * k = 3 := Nat.pow_left_injective (by norm_num) h2
  omega

/-- For any natural number `k`, `16 k⁴ - 40 k² + 9 ≠ 0`. -/
theorem denom_poly_ne_zero (k : ℕ) : (16 * (k : ℝ) ^ 4 - 40 * (k : ℝ) ^ 2 + 9 : ℝ) ≠ 0 := by
  have hfac : (16 * (k : ℝ) ^ 4 - 40 * (k : ℝ) ^ 2 + 9 : ℝ) =
      (4 * (k : ℝ) ^ 2 - 1) * (4 * (k : ℝ) ^ 2 - 9) := by ring
  rw [hfac]
  refine mul_ne_zero ?_ (four_mul_sq_sub_nine_ne_zero k)
  intro h
  have h1 : (2 * (k : ℝ)) ^ 2 = (1 : ℝ) ^ 2 := by linarith
  have h2 : (2 * k : ℕ) ^ 2 = 1 ^ 2 := by exact_mod_cast h1
  have h3 : 2 * k = 1 := Nat.pow_left_injective (by norm_num) h2
  omega

/-- The vector field of `eq.29` is `2π / P`-periodic in time `τ`. -/
theorem twoModeVectorField_periodic (k : ℕ) {P : ℝ} (hP : P ≠ 0) (μ₁ μ₂ β₁ ε : ℝ) :
    ∀ τ x, twoModeVectorField k P μ₁ μ₂ β₁ ε (τ + forcingPeriod P) x =
      twoModeVectorField k P μ₁ μ₂ β₁ ε τ x := by
  intro τ x
  have hPτ : P * (τ + forcingPeriod P) = P * τ + 2 * Real.pi := by
    rw [forcingPeriod_def]; field_simp [hP]
  have hkPτ : (k : ℝ) * P * (τ + forcingPeriod P) =
      (k : ℝ) * P * τ + (k : ℕ) * (2 * Real.pi) := by
    rw [forcingPeriod_def]; field_simp [hP]
  have hcosP : Real.cos (P * (τ + forcingPeriod P)) = Real.cos (P * τ) := by
    rw [hPτ, Real.cos_add_two_pi]
  have hcosk : ∀ c : ℝ,
      Real.cos ((k : ℝ) * P * (τ + forcingPeriod P) + c) = Real.cos ((k : ℝ) * P * τ + c) := by
    intro c
    have : (k : ℝ) * P * (τ + forcingPeriod P) + c =
        ((k : ℝ) * P * τ + c) + (k : ℕ) * (2 * Real.pi) := by rw [hkPτ]; ring
    rw [this, Real.cos_add_nat_mul_two_pi]
  have hsink : ∀ c : ℝ,
      Real.sin ((k : ℝ) * P * (τ + forcingPeriod P) + c) = Real.sin ((k : ℝ) * P * τ + c) := by
    intro c
    have : (k : ℝ) * P * (τ + forcingPeriod P) + c =
        ((k : ℝ) * P * τ + c) + (k : ℕ) * (2 * Real.pi) := by rw [hkPτ]; ring
    rw [this, Real.sin_add_nat_mul_two_pi]
  simp only [twoModeVectorField_def, g1_def, g2_def, g3_def,
    g11_def, g12_def, g21_def, g22_def, g31_def, g32_def, hcosP]
  have hcosk2 : Real.cos ((k : ℝ) * P * (τ + forcingPeriod P) + x.2.1 + β₁) =
      Real.cos ((k : ℝ) * P * τ + x.2.1 + β₁) := by
    simpa [add_assoc] using hcosk (x.2.1 + β₁)
  have hsink2 : Real.sin ((k : ℝ) * P * (τ + forcingPeriod P) + x.2.1 + β₁) =
      Real.sin ((k : ℝ) * P * τ + x.2.1 + β₁) := by
    simpa [add_assoc] using hsink (x.2.1 + β₁)
  rw [hcosk β₁, hsink β₁, hcosk2, hsink2]

end Papers.arxiv_2401_14227

end
