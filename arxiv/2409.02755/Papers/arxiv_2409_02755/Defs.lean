module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikun Cui, Dmitry E. Pelinovsky,
   "Stability of standing periodic waves in the massive Thirring model", arXiv:2409.02755 (v1),
   https://arxiv.org/abs/2409.02755. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Massive Thirring Model and Standing Periodic Waves

This module defines the fundamental mathematical objects for the massive Thirring model (MTM) in
laboratory coordinates, its Lax pair, symmetries, standing-wave reduction, spatial Hamiltonian
and momentum invariants, parameter-plane classification regions, characteristic Laurent function
$P(\lambda)$, linearized MTM spectral stability problem, and Lax spectral problem.

## Main declarations

- `IsMTMSolution`: classical $C^1$-in-coordinate solution predicate for the MTM PDE system.
- `pauliSigma3`, `laxMatrixL`, `laxMatrixM`, `laxMatrixMTilde`: the $2 \times 2$ MTM Lax pair.
- `lorentzTransform`, `translateRotateTransform`, `diracSolitonU`, `diracSolitonV`: symmetries and
  exact Dirac gap soliton profiles.
- `standingWaveField`, `IsStandingWaveODE`: standing-wave ansatz and spatial Hamiltonian ODE.
- `spatialHamiltonian`, `spatialMomentum`, `polarProfileU`, `polarProfileV`, `IsPolarODE`,
  `IsXiThetaODE`, `levelFunction`: spatial conserved quantities and polar/cylinder variables.
- `RegionI`, `RegionIIA`, `RegionIIB`, `RegionII`, `RegionIII`, `RegionIV`: parameter-plane
  existence regions on `(b, \omega) \in \mathbb{R}^2` with partition and disjointness lemmas.
- `characteristicP`, `IsLinearizedMTMSolution`, `IsInStabilitySpectrum`, `IsSpectrallyStable`,
  `IsSpectrallyUnstable`, `IsLaxSpectralSolution`, `IsInLaxSpectrum`: spectral stability
  definitions.
- `RootsOnImagAxis`, `RootsOnDiagonals`, `RootsOnImagOrDiagonals`, `RootsGlobalDisjunction`:
  root-locus predicates for $P(\lambda)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_02755

open Complex

/-! ### Core MTM PDE and Lax Pair -/

/-- A pair `(u, v)` of spacetime fields `(x, t) ↦ \mathbb{C}` is a solution of the massive Thirring
model (MTM) in laboratory coordinates if both fields are differentiable in `x` and `t` and satisfy
`i (u_t + u_x) + v + |v|^2 u = 0` and `i (v_t - v_x) + u + |u|^2 v = 0` everywhere on
`\mathbb{R}^2`. -/
def IsMTMSolution (u v : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ,
    DifferentiableAt ℝ (fun x' ↦ u x' t) x ∧
    DifferentiableAt ℝ (fun t' ↦ u x t') t ∧
    DifferentiableAt ℝ (fun x' ↦ v x' t) x ∧
    DifferentiableAt ℝ (fun t' ↦ v x t') t ∧
    I * (deriv (fun t' ↦ u x t') t + deriv (fun x' ↦ u x' t) x) +
      v x t + (Complex.normSq (v x t) : ℂ) * u x t = 0 ∧
    I * (deriv (fun t' ↦ v x t') t - deriv (fun x' ↦ v x' t) x) +
      u x t + (Complex.normSq (u x t) : ℂ) * v x t = 0

theorem isMTMSolution_def (u v : ℝ → ℝ → ℂ) :
    IsMTMSolution u v ↔
      ∀ x t : ℝ,
        DifferentiableAt ℝ (fun x' ↦ u x' t) x ∧
        DifferentiableAt ℝ (fun t' ↦ u x t') t ∧
        DifferentiableAt ℝ (fun x' ↦ v x' t) x ∧
        DifferentiableAt ℝ (fun t' ↦ v x t') t ∧
        I * (deriv (fun t' ↦ u x t') t + deriv (fun x' ↦ u x' t) x) +
          v x t + (Complex.normSq (v x t) : ℂ) * u x t = 0 ∧
        I * (deriv (fun t' ↦ v x t') t - deriv (fun x' ↦ v x' t) x) +
          u x t + (Complex.normSq (u x t) : ℂ) * v x t = 0 :=
  Iff.rfl

/-- The third Pauli matrix `\sigma_3 = \mathrm{diag}(1, -1)`. -/
def pauliSigma3 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 1, 1 => -1
    | _, _ => 0

@[simp]
theorem pauliSigma3_00 : pauliSigma3 0 0 = 1 :=
  rfl

@[simp]
theorem pauliSigma3_01 : pauliSigma3 0 1 = 0 :=
  rfl

@[simp]
theorem pauliSigma3_10 : pauliSigma3 1 0 = 0 :=
  rfl

@[simp]
theorem pauliSigma3_11 : pauliSigma3 1 1 = -1 :=
  rfl

/-- The spatial Lax matrix `L(u, v, \lambda)` of the massive Thirring model. -/
def laxMatrixL (u v lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (I / 4) * (lam ^ 2 - 1 / lam ^ 2) +
        (I / 4) * ((Complex.normSq u : ℂ) - (Complex.normSq v : ℂ))
    | 0, 1 => -(I * lam / 2) * starRingEnd ℂ v + (I / (2 * lam)) * starRingEnd ℂ u
    | 1, 0 => -(I * lam / 2) * v + (I / (2 * lam)) * u
    | 1, 1 => -(I / 4) * (lam ^ 2 - 1 / lam ^ 2) -
        (I / 4) * ((Complex.normSq u : ℂ) - (Complex.normSq v : ℂ))

@[simp]
theorem laxMatrixL_00 (u v lam : ℂ) :
    laxMatrixL u v lam 0 0 =
      (I / 4) * (lam ^ 2 - 1 / lam ^ 2) +
        (I / 4) * ((Complex.normSq u : ℂ) - (Complex.normSq v : ℂ)) :=
  rfl

@[simp]
theorem laxMatrixL_01 (u v lam : ℂ) :
    laxMatrixL u v lam 0 1 =
      -(I * lam / 2) * starRingEnd ℂ v + (I / (2 * lam)) * starRingEnd ℂ u :=
  rfl

@[simp]
theorem laxMatrixL_10 (u v lam : ℂ) :
    laxMatrixL u v lam 1 0 = -(I * lam / 2) * v + (I / (2 * lam)) * u :=
  rfl

@[simp]
theorem laxMatrixL_11 (u v lam : ℂ) :
    laxMatrixL u v lam 1 1 =
      -(I / 4) * (lam ^ 2 - 1 / lam ^ 2) -
        (I / 4) * ((Complex.normSq u : ℂ) - (Complex.normSq v : ℂ)) :=
  rfl

/-- The temporal Lax matrix `M(u, v, \lambda)` of the massive Thirring model. -/
def laxMatrixM (u v lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (I / 4) * (lam ^ 2 + 1 / lam ^ 2) -
        (I / 4) * ((Complex.normSq u : ℂ) + (Complex.normSq v : ℂ))
    | 0, 1 => -(I * lam / 2) * starRingEnd ℂ v - (I / (2 * lam)) * starRingEnd ℂ u
    | 1, 0 => -(I * lam / 2) * v - (I / (2 * lam)) * u
    | 1, 1 => -(I / 4) * (lam ^ 2 + 1 / lam ^ 2) +
        (I / 4) * ((Complex.normSq u : ℂ) + (Complex.normSq v : ℂ))

@[simp]
theorem laxMatrixM_00 (u v lam : ℂ) :
    laxMatrixM u v lam 0 0 =
      (I / 4) * (lam ^ 2 + 1 / lam ^ 2) -
        (I / 4) * ((Complex.normSq u : ℂ) + (Complex.normSq v : ℂ)) :=
  rfl

@[simp]
theorem laxMatrixM_01 (u v lam : ℂ) :
    laxMatrixM u v lam 0 1 =
      -(I * lam / 2) * starRingEnd ℂ v - (I / (2 * lam)) * starRingEnd ℂ u :=
  rfl

@[simp]
theorem laxMatrixM_10 (u v lam : ℂ) :
    laxMatrixM u v lam 1 0 = -(I * lam / 2) * v - (I / (2 * lam)) * u :=
  rfl

@[simp]
theorem laxMatrixM_11 (u v lam : ℂ) :
    laxMatrixM u v lam 1 1 =
      -(I / 4) * (lam ^ 2 + 1 / lam ^ 2) +
        (I / 4) * ((Complex.normSq u : ℂ) + (Complex.normSq v : ℂ)) :=
  rfl

/-- The shifted temporal matrix `\widetilde{M}(U, V, \lambda) = M(U, V, \lambda) -
\frac{i}{2}\omega \sigma_3` arising after gauge separation of `\omega`. -/
def laxMatrixMTilde (omega : ℝ) (U V lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  laxMatrixM U V lam - (I / 2 * (omega : ℂ)) • pauliSigma3

@[simp]
theorem laxMatrixMTilde_00 (omega : ℝ) (U V lam : ℂ) :
    laxMatrixMTilde omega U V lam 0 0 =
      (I / 4) * (lam ^ 2 + 1 / lam ^ 2 - 2 * (omega : ℂ) -
        ((Complex.normSq U : ℂ) + (Complex.normSq V : ℂ))) := by
  simp only [laxMatrixMTilde, Matrix.sub_apply, laxMatrixM_00, Matrix.smul_apply,
    pauliSigma3_00, smul_eq_mul]
  ring

@[simp]
theorem laxMatrixMTilde_01 (omega : ℝ) (U V lam : ℂ) :
    laxMatrixMTilde omega U V lam 0 1 =
      -(I * lam / 2) * starRingEnd ℂ V - (I / (2 * lam)) * starRingEnd ℂ U := by
  simp [laxMatrixMTilde]

@[simp]
theorem laxMatrixMTilde_10 (omega : ℝ) (U V lam : ℂ) :
    laxMatrixMTilde omega U V lam 1 0 = -(I * lam / 2) * V - (I / (2 * lam)) * U := by
  simp [laxMatrixMTilde]

@[simp]
theorem laxMatrixMTilde_11 (omega : ℝ) (U V lam : ℂ) :
    laxMatrixMTilde omega U V lam 1 1 =
      -(I / 4) * (lam ^ 2 + 1 / lam ^ 2 - 2 * (omega : ℂ) -
        ((Complex.normSq U : ℂ) + (Complex.normSq V : ℂ))) := by
  simp only [laxMatrixMTilde, Matrix.sub_apply, laxMatrixM_11, Matrix.smul_apply,
    pauliSigma3_11, smul_eq_mul]
  ring

/-! ### Symmetries and Dirac Gap Soliton -/

/-- The relativistic Lorentz boost transformation for velocity `c \in (-1, 1)` mapping a solution
`(u, v)` of the MTM PDE to a boosted solution. -/
def lorentzTransform (c : ℝ) (u v : ℝ → ℝ → ℂ) : (ℝ → ℝ → ℂ) × (ℝ → ℝ → ℂ) :=
  (fun x t ↦
    ((((1 - c) / (1 + c) : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      u ((x + c * t) / Real.sqrt (1 - c ^ 2)) ((t + c * x) / Real.sqrt (1 - c ^ 2)),
   fun x t ↦
    ((((1 + c) / (1 - c) : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      v ((x + c * t) / Real.sqrt (1 - c ^ 2)) ((t + c * x) / Real.sqrt (1 - c ^ 2)))

@[simp]
theorem lorentzTransform_fst (c : ℝ) (u v : ℝ → ℝ → ℂ) (x t : ℝ) :
    (lorentzTransform c u v).1 x t =
      ((((1 - c) / (1 + c) : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        u ((x + c * t) / Real.sqrt (1 - c ^ 2)) ((t + c * x) / Real.sqrt (1 - c ^ 2)) :=
  rfl

@[simp]
theorem lorentzTransform_snd (c : ℝ) (u v : ℝ → ℝ → ℂ) (x t : ℝ) :
    (lorentzTransform c u v).2 x t =
      ((((1 + c) / (1 - c) : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
        v ((x + c * t) / Real.sqrt (1 - c ^ 2)) ((t + c * x) / Real.sqrt (1 - c ^ 2)) :=
  rfl

/-- Space-time translation and phase rotation symmetry `(x_0, t_0, \theta_0) \in \mathbb{R}^3`. -/
def translateRotateTransform (x0 t0 theta0 : ℝ) (u v : ℝ → ℝ → ℂ) :
    (ℝ → ℝ → ℂ) × (ℝ → ℝ → ℂ) :=
  (fun x t ↦ u (x + x0) (t + t0) * Complex.exp (I * (theta0 : ℂ)),
   fun x t ↦ v (x + x0) (t + t0) * Complex.exp (I * (theta0 : ℂ)))

@[simp]
theorem translateRotateTransform_fst (x0 t0 theta0 : ℝ) (u v : ℝ → ℝ → ℂ) (x t : ℝ) :
    (translateRotateTransform x0 t0 theta0 u v).1 x t =
      u (x + x0) (t + t0) * Complex.exp (I * (theta0 : ℂ)) :=
  rfl

@[simp]
theorem translateRotateTransform_snd (x0 t0 theta0 : ℝ) (u v : ℝ → ℝ → ℂ) (x t : ℝ) :
    (translateRotateTransform x0 t0 theta0 u v).2 x t =
      v (x + x0) (t + t0) * Complex.exp (I * (theta0 : ℂ)) :=
  rfl

/-- The `u`-component of the Dirac gap soliton with parameter `\gamma \in (0, \pi)`:
`u(x, t) = i \alpha\,\mathrm{sech}(\alpha x - i \gamma / 2) e^{-i \beta t}` where
`\alpha = \sin \gamma` and `\beta = \cos \gamma`. -/
def diracSolitonU (gamma x t : ℝ) : ℂ :=
  I * (Real.sin gamma : ℂ) /
    Complex.cosh ((Real.sin gamma : ℂ) * (x : ℂ) - I * ((gamma : ℂ) / 2)) *
    Complex.exp (-I * (Real.cos gamma : ℂ) * (t : ℂ))

/-- The `v`-component of the Dirac gap soliton with parameter `\gamma \in (0, \pi)`:
`v(x, t) = -i \alpha\,\mathrm{sech}(\alpha x + i \gamma / 2) e^{-i \beta t}` where
`\alpha = \sin \gamma` and `\beta = \cos \gamma`. -/
def diracSolitonV (gamma x t : ℝ) : ℂ :=
  -I * (Real.sin gamma : ℂ) /
    Complex.cosh ((Real.sin gamma : ℂ) * (x : ℂ) + I * ((gamma : ℂ) / 2)) *
    Complex.exp (-I * (Real.cos gamma : ℂ) * (t : ℂ))

theorem diracSolitonU_def (gamma x t : ℝ) :
    diracSolitonU gamma x t =
      I * (Real.sin gamma : ℂ) /
        Complex.cosh ((Real.sin gamma : ℂ) * (x : ℂ) - I * ((gamma : ℂ) / 2)) *
        Complex.exp (-I * (Real.cos gamma : ℂ) * (t : ℂ)) :=
  rfl

theorem diracSolitonV_def (gamma x t : ℝ) :
    diracSolitonV gamma x t =
      -I * (Real.sin gamma : ℂ) /
        Complex.cosh ((Real.sin gamma : ℂ) * (x : ℂ) + I * ((gamma : ℂ) / 2)) *
        Complex.exp (-I * (Real.cos gamma : ℂ) * (t : ℂ)) :=
  rfl

/-! ### Standing-Wave Reduction, Spatial Hamiltonian, and Polar Variables -/

/-- Time-harmonic standing-wave lift `u(x, t) = U(x) e^{-i \omega t}`. -/
def standingWaveField (omega : ℝ) (U : ℝ → ℂ) (x t : ℝ) : ℂ :=
  U x * Complex.exp (-I * (omega : ℂ) * (t : ℂ))

@[simp]
theorem standingWaveField_apply (omega : ℝ) (U : ℝ → ℂ) (x t : ℝ) :
    standingWaveField omega U x t = U x * Complex.exp (-I * (omega : ℂ) * (t : ℂ)) :=
  rfl

/-- A pair `(U, V)` of spatial profiles is a solution of the standing-wave spatial ODE system
at frequency `\omega \in \mathbb{R}` if `U` and `V` are differentiable on `\mathbb{R}` and satisfy
`i U' + \omega U + V + |V|^2 U = 0` and `-i V' + \omega V + U + |U|^2 V = 0`. -/
def IsStandingWaveODE (omega : ℝ) (U V : ℝ → ℂ) : Prop :=
  ∀ x : ℝ,
    DifferentiableAt ℝ U x ∧
    DifferentiableAt ℝ V x ∧
    I * deriv U x + (omega : ℂ) * U x + V x + (Complex.normSq (V x) : ℂ) * U x = 0 ∧
    -I * deriv V x + (omega : ℂ) * V x + U x + (Complex.normSq (U x) : ℂ) * V x = 0

theorem isStandingWaveODE_def (omega : ℝ) (U V : ℝ → ℂ) :
    IsStandingWaveODE omega U V ↔
      ∀ x : ℝ,
        DifferentiableAt ℝ U x ∧
        DifferentiableAt ℝ V x ∧
        I * deriv U x + (omega : ℂ) * U x + V x + (Complex.normSq (V x) : ℂ) * U x = 0 ∧
        -I * deriv V x + (omega : ℂ) * V x + U x + (Complex.normSq (U x) : ℂ) * V x = 0 :=
  Iff.rfl

/-- Real-valued spatial Hamiltonian invariant
`H(U, V) = -\omega (|U|^2 + |V|^2) - |U|^2 |V|^2 - (\bar{U} V + \bar{V} U)`. -/
def spatialHamiltonian (omega : ℝ) (U V : ℂ) : ℝ :=
  -omega * (Complex.normSq U + Complex.normSq V) -
    Complex.normSq U * Complex.normSq V - 2 * (starRingEnd ℂ U * V).re

theorem spatialHamiltonian_def (omega : ℝ) (U V : ℂ) :
    spatialHamiltonian omega U V =
      -omega * (Complex.normSq U + Complex.normSq V) -
        Complex.normSq U * Complex.normSq V - 2 * (starRingEnd ℂ U * V).re :=
  rfl

/-- Complex-valued identity for the spatial Hamiltonian invariant. -/
theorem spatialHamiltonian_eq_complex (omega : ℝ) (U V : ℂ) :
    (spatialHamiltonian omega U V : ℂ) =
      -(omega : ℂ) * ((Complex.normSq U : ℂ) + (Complex.normSq V : ℂ)) -
        (Complex.normSq U : ℂ) * (Complex.normSq V : ℂ) -
        (starRingEnd ℂ U * V + starRingEnd ℂ V * U) := by
  have hconj : starRingEnd ℂ (starRingEnd ℂ U * V) = starRingEnd ℂ V * U := by
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hsum : starRingEnd ℂ U * V + starRingEnd ℂ V * U =
      ((2 * (starRingEnd ℂ U * V).re : ℝ) : ℂ) := by
    rw [← hconj, Complex.add_conj]
  rw [hsum, spatialHamiltonian_def]
  push_cast
  ring

/-- Real-valued spatial momentum (norm-difference) invariant `F(U, V) = |U|^2 - |V|^2`. -/
def spatialMomentum (U V : ℂ) : ℝ :=
  Complex.normSq U - Complex.normSq V

theorem spatialMomentum_def (U V : ℂ) :
    spatialMomentum U V = Complex.normSq U - Complex.normSq V :=
  rfl

/-- When `V = \bar{U}`, the spatial momentum vanishes identically. -/
@[simp]
theorem spatialMomentum_conj (U : ℂ) : spatialMomentum U (starRingEnd ℂ U) = 0 := by
  simp [spatialMomentum]

/-- When `V = \bar{U}`, the spatial Hamiltonian specializes to
`-2 \omega |U|^2 - |U|^4 - 2 \mathrm{Re}(U^2)`. -/
theorem spatialHamiltonian_conj (omega : ℝ) (U : ℂ) :
    spatialHamiltonian omega U (starRingEnd ℂ U) =
      -2 * omega * Complex.normSq U - Complex.normSq U ^ 2 - 2 * (U ^ 2).re := by
  rw [spatialHamiltonian_def, Complex.normSq_conj]
  have hsq : starRingEnd ℂ U * starRingEnd ℂ U = starRingEnd ℂ (U ^ 2) := by
    rw [← sq, ← map_pow]
  rw [hsq, Complex.conj_re]
  ring

/-- Polar profile `U(x) = \zeta(x) e^{\frac{i}{2}\theta(x)}`. -/
def polarProfileU (zeta theta : ℝ → ℝ) (x : ℝ) : ℂ :=
  (zeta x : ℂ) * Complex.exp (I * ((theta x : ℂ) / 2))

/-- Polar profile `V(x) = \zeta(x) e^{-\frac{i}{2}\theta(x)}`. -/
def polarProfileV (zeta theta : ℝ → ℝ) (x : ℝ) : ℂ :=
  (zeta x : ℂ) * Complex.exp (-I * ((theta x : ℂ) / 2))

@[simp]
theorem polarProfileU_apply (zeta theta : ℝ → ℝ) (x : ℝ) :
    polarProfileU zeta theta x = (zeta x : ℂ) * Complex.exp (I * ((theta x : ℂ) / 2)) :=
  rfl

@[simp]
theorem polarProfileV_apply (zeta theta : ℝ → ℝ) (x : ℝ) :
    polarProfileV zeta theta x = (zeta x : ℂ) * Complex.exp (-I * ((theta x : ℂ) / 2)) :=
  rfl

/-- Polar ODE system
`\zeta' = \zeta \sin \theta`, `\theta' = 2 \cos \theta + 2 \zeta^2 + 2\omega`. -/
def IsPolarODE (omega : ℝ) (zeta theta : ℝ → ℝ) : Prop :=
  ∀ x : ℝ,
    DifferentiableAt ℝ zeta x ∧
    DifferentiableAt ℝ theta x ∧
    deriv zeta x = zeta x * Real.sin (theta x) ∧
    deriv theta x = 2 * Real.cos (theta x) + 2 * zeta x ^ 2 + 2 * omega

theorem isPolarODE_def (omega : ℝ) (zeta theta : ℝ → ℝ) :
    IsPolarODE omega zeta theta ↔
      ∀ x : ℝ,
        DifferentiableAt ℝ zeta x ∧
        DifferentiableAt ℝ theta x ∧
        deriv zeta x = zeta x * Real.sin (theta x) ∧
        deriv theta x = 2 * Real.cos (theta x) + 2 * zeta x ^ 2 + 2 * omega :=
  Iff.rfl

/-- Cylinder ODE system `\xi' = 2 \xi \sin \theta`, `\theta' = 2\omega + 2\xi + 2\cos\theta`. -/
def IsXiThetaODE (omega : ℝ) (xi theta : ℝ → ℝ) : Prop :=
  ∀ x : ℝ,
    DifferentiableAt ℝ xi x ∧
    DifferentiableAt ℝ theta x ∧
    deriv xi x = 2 * xi x * Real.sin (theta x) ∧
    deriv theta x = 2 * omega + 2 * xi x + 2 * Real.cos (theta x)

theorem isXiThetaODE_def (omega : ℝ) (xi theta : ℝ → ℝ) :
    IsXiThetaODE omega xi theta ↔
      ∀ x : ℝ,
        DifferentiableAt ℝ xi x ∧
        DifferentiableAt ℝ theta x ∧
        deriv xi x = 2 * xi x * Real.sin (theta x) ∧
        deriv theta x = 2 * omega + 2 * xi x + 2 * Real.cos (theta x) :=
  Iff.rfl

/-- Spatial Hamiltonian level function `B(\theta, \xi) = -2\omega\xi - \xi^2 - 2\xi\cos\theta`. -/
def levelFunction (omega theta xi : ℝ) : ℝ :=
  -2 * omega * xi - xi ^ 2 - 2 * xi * Real.cos theta

theorem levelFunction_def (omega theta xi : ℝ) :
    levelFunction omega theta xi = -2 * omega * xi - xi ^ 2 - 2 * xi * Real.cos theta :=
  rfl

/-! ### Parameter-Plane Existence Regions -/

/-- Existence region `\mathrm{I}`: `b < 0` for any `\omega \in \mathbb{R}`. -/
def RegionI (b _omega : ℝ) : Prop :=
  b < 0

/-- Existence region `\mathrm{II}_A`: `0 < b < \min\{(1 - \omega)^2, (1 + \omega)^2\}` for
`\omega \in (-1, 1)`. -/
def RegionIIA (b omega : ℝ) : Prop :=
  0 < b ∧ -1 < omega ∧ omega < 1 ∧ b < (1 - omega) ^ 2 ∧ b < (1 + omega) ^ 2

/-- Existence region `\mathrm{II}_B`: `(1 + \omega)^2 < b < (1 - \omega)^2` for
`\omega < 0`. -/
def RegionIIB (b omega : ℝ) : Prop :=
  (1 + omega) ^ 2 < b ∧ b < (1 - omega) ^ 2 ∧ omega < 0

/-- Full existence region `\mathrm{II}`: either `b \in (0, (1 - \omega)^2)` with
`\omega \in (-1, 1)`, or `b \in ((1 + \omega)^2, (1 - \omega)^2)` with `\omega \le -1`. -/
def RegionII (b omega : ℝ) : Prop :=
  (0 < b ∧ -1 < omega ∧ omega < 1 ∧ b < (1 - omega) ^ 2) ∨
  (omega ≤ -1 ∧ (1 + omega) ^ 2 < b ∧ b < (1 - omega) ^ 2)

/-- Existence region `\mathrm{III}`: `0 < b < (1 + \omega)^2` with `\omega < -1`. -/
def RegionIII (b omega : ℝ) : Prop :=
  0 < b ∧ b < (1 + omega) ^ 2 ∧ omega < -1

/-- Non-existence region `\mathrm{IV}`: `b > 0` with either `\omega > 1` or
`\omega \le 1` and `b > (1 - \omega)^2`. -/
def RegionIV (b omega : ℝ) : Prop :=
  0 < b ∧ (1 < omega ∨ (omega ≤ 1 ∧ (1 - omega) ^ 2 < b))

theorem regionI_def (b omega : ℝ) : RegionI b omega ↔ b < 0 :=
  Iff.rfl

theorem regionIIA_def (b omega : ℝ) :
    RegionIIA b omega ↔
      0 < b ∧ -1 < omega ∧ omega < 1 ∧ b < (1 - omega) ^ 2 ∧ b < (1 + omega) ^ 2 :=
  Iff.rfl

theorem regionIIB_def (b omega : ℝ) :
    RegionIIB b omega ↔ (1 + omega) ^ 2 < b ∧ b < (1 - omega) ^ 2 ∧ omega < 0 :=
  Iff.rfl

theorem regionIII_def (b omega : ℝ) :
    RegionIII b omega ↔ 0 < b ∧ b < (1 + omega) ^ 2 ∧ omega < -1 :=
  Iff.rfl

theorem regionIV_def (b omega : ℝ) :
    RegionIV b omega ↔ 0 < b ∧ (1 < omega ∨ (omega ≤ 1 ∧ (1 - omega) ^ 2 < b)) :=
  Iff.rfl

/-- Region `\mathrm{II}` decomposes into `\mathrm{II}_A`, `\mathrm{II}_B`, and the separatrix
curve `b = (1 + \omega)^2` for `\omega \in (-1, 0)`. -/
theorem regionII_iff (b omega : ℝ) :
    RegionII b omega ↔
      RegionIIA b omega ∨ RegionIIB b omega ∨
        (b = (1 + omega) ^ 2 ∧ -1 < omega ∧ omega < 0) := by
  simp only [RegionII, RegionIIA, RegionIIB]
  constructor
  · rintro (⟨hb0, hm1, h1, hplus⟩ | ⟨hm1, hminus, hplus⟩)
    · rcases lt_trichotomy b ((1 + omega) ^ 2) with hlt | heq | hgt
      · exact Or.inl ⟨hb0, hm1, h1, hplus, hlt⟩
      · have hw0 : omega < 0 := by nlinarith
        exact Or.inr (Or.inr ⟨heq, hm1, hw0⟩)
      · have hw0 : omega < 0 := by nlinarith
        exact Or.inr (Or.inl ⟨hgt, hplus, hw0⟩)
    · exact Or.inr (Or.inl ⟨hminus, hplus, by linarith⟩)
  · rintro (⟨hb0, hm1, h1, hplus, _⟩ | ⟨hminus, hplus, hw0⟩ | ⟨heq, hm1, hw0⟩)
    · exact Or.inl ⟨hb0, hm1, h1, hplus⟩
    · rcases lt_or_ge omega (-1) with hlt | hge
      · exact Or.inr ⟨hlt.le, hminus, hplus⟩
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · exact Or.inr ⟨le_rfl, hminus, hplus⟩
        · have hb0 : 0 < b := lt_of_le_of_lt (sq_nonneg _) hminus
          exact Or.inl ⟨hb0, hgt, by linarith, hplus⟩
    · have hb0 : 0 < b := by rw [heq]; exact sq_pos_of_pos (by linarith)
      have hplus : b < (1 - omega) ^ 2 := by rw [heq]; nlinarith
      exact Or.inl ⟨hb0, hm1, by linarith, hplus⟩

/-- The five parameter-plane regions `\mathrm{I}`, `\mathrm{II}_A`, `\mathrm{II}_B`,
`\mathrm{III}`, and `\mathrm{IV}` are pairwise disjoint. -/
theorem regions_pairwise_disjoint (b omega : ℝ) :
    (RegionI b omega → ¬ RegionIIA b omega) ∧
    (RegionI b omega → ¬ RegionIIB b omega) ∧
    (RegionI b omega → ¬ RegionIII b omega) ∧
    (RegionI b omega → ¬ RegionIV b omega) ∧
    (RegionIIA b omega → ¬ RegionIIB b omega) ∧
    (RegionIIA b omega → ¬ RegionIII b omega) ∧
    (RegionIIA b omega → ¬ RegionIV b omega) ∧
    (RegionIIB b omega → ¬ RegionIII b omega) ∧
    (RegionIIB b omega → ¬ RegionIV b omega) ∧
    (RegionIII b omega → ¬ RegionIV b omega) := by
  simp only [RegionI, RegionIIA, RegionIIB, RegionIII, RegionIV]
  refine ⟨fun h1 h2 ↦ by linarith, fun h1 h2 ↦ ?_, fun h1 h2 ↦ by linarith,
    fun h1 h2 ↦ by linarith, fun h1 h2 ↦ by linarith, fun h1 h2 ↦ by linarith,
    fun h1 h2 ↦ ?_, fun h1 h2 ↦ by linarith, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
  · have := sq_nonneg (1 + omega)
    linarith
  · rcases h2.2 with hlt | ⟨_, hgt⟩ <;> linarith
  · rcases h2.2 with hlt | ⟨_, hgt⟩ <;> linarith
  · rcases h2.2 with hlt | ⟨_, hgt⟩
    · linarith
    · have h1m : (1 + omega) ^ 2 < (1 - omega) ^ 2 := by nlinarith
      linarith

/-- Exhaustive partition of the `(b, \omega)` parameter plane into the open regions
`\mathrm{I}`, `\mathrm{II}_A`, `\mathrm{II}_B`, `\mathrm{III}`, `\mathrm{IV}` and their
four boundary curves. -/
theorem parameterPlane_partition (b omega : ℝ) :
    RegionI b omega ∨
    RegionIIA b omega ∨
    RegionIIB b omega ∨
    RegionIII b omega ∨
    RegionIV b omega ∨
    b = 0 ∨
    (b = (1 - omega) ^ 2 ∧ omega ≤ 1) ∨
    (b = (1 + omega) ^ 2 ∧ -1 ≤ omega ∧ omega < 0) ∨
    (b = (1 + omega) ^ 2 ∧ omega < -1) := by
  rcases lt_trichotomy b 0 with hb0 | rfl | hbpos
  · exact Or.inl hb0
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · rcases lt_trichotomy omega 1 with hw1 | rfl | hw1
    · rcases lt_trichotomy b ((1 - omega) ^ 2) with hlt1m | heq1m | hgt1m
      · rcases lt_trichotomy b ((1 + omega) ^ 2) with hlt1p | heq1p | hgt1p
        · rcases lt_trichotomy omega (-1) with hwm1 | rfl | hwm1
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hbpos, hlt1p, hwm1⟩)))
          · simp only [add_neg_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow] at hlt1p
            linarith
          · exact Or.inr (Or.inl ⟨hbpos, hwm1, hw1, hlt1m, hlt1p⟩)
        · rcases lt_trichotomy omega (-1) with hwm1 | rfl | hwm1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr ⟨heq1p, hwm1⟩)))))))
          · simp only [add_neg_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow] at heq1p
            linarith
          · have hw0 : omega < 0 := by nlinarith
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨heq1p, hwm1.le, hw0⟩)))))))
        · have hw0 : omega < 0 := by nlinarith
          exact Or.inr (Or.inr (Or.inl ⟨hgt1p, hlt1m, hw0⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨heq1m, hw1.le⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbpos, Or.inr ⟨hw1.le, hgt1m⟩⟩))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbpos, Or.inr ⟨le_rfl, ?_⟩⟩))))
      simpa using hbpos
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbpos, Or.inl hw1⟩))))

/-! ### Characteristic Laurent Function and Spectral Problems -/

/-- Characteristic Laurent function
`P(\lambda) = \frac{1}{4}\left(\lambda^2 + \frac{1}{\lambda^2} - 2\omega\right)^2 - b`. -/
def characteristicP (omega b : ℝ) (lam : ℂ) : ℂ :=
  (1 / 4 : ℂ) * (lam ^ 2 + 1 / lam ^ 2 - 2 * (omega : ℂ)) ^ 2 - (b : ℂ)

theorem characteristicP_def (omega b : ℝ) (lam : ℂ) :
    characteristicP omega b lam =
      (1 / 4 : ℂ) * (lam ^ 2 + 1 / lam ^ 2 - 2 * (omega : ℂ)) ^ 2 - (b : ℂ) :=
  rfl

/-- Unreduced characteristic determinant expression `P_{U,V}(\lambda)` prior to substituting
`H(U, V) = b` and `F(U, V) = 0`. -/
def characteristicPRaw (omega : ℝ) (U V lam : ℂ) : ℂ :=
  (1 / 4 : ℂ) *
    (lam ^ 2 + 1 / lam ^ 2 - (Complex.normSq U : ℂ) - (Complex.normSq V : ℂ) -
      2 * (omega : ℂ)) ^ 2 +
    (starRingEnd ℂ U / lam + lam * starRingEnd ℂ V) * (U / lam + lam * V)

theorem characteristicPRaw_def (omega : ℝ) (U V lam : ℂ) :
    characteristicPRaw omega U V lam =
      (1 / 4 : ℂ) *
        (lam ^ 2 + 1 / lam ^ 2 - (Complex.normSq U : ℂ) - (Complex.normSq V : ℂ) -
          2 * (omega : ℂ)) ^ 2 +
        (starRingEnd ℂ U / lam + lam * starRingEnd ℂ V) * (U / lam + lam * V) :=
  rfl

/-- When `H(U, V) = b` and `F(U, V) = 0` with `\lambda \neq 0`, `characteristicPRaw` reduces
identically to `characteristicP`. -/
theorem characteristicPRaw_eq_characteristicP {omega b : ℝ} {U V lam : ℂ}
    (hlam : lam ≠ 0) (hH : spatialHamiltonian omega U V = b)
    (hF : spatialMomentum U V = 0) :
    characteristicPRaw omega U V lam = characteristicP omega b lam := by
  have hnorm : Complex.normSq U = Complex.normSq V := by
    rw [spatialMomentum_def] at hF
    linarith
  have hHC : (b : ℂ) =
      -(omega : ℂ) * ((Complex.normSq U : ℂ) + (Complex.normSq V : ℂ)) -
        (Complex.normSq U : ℂ) * (Complex.normSq V : ℂ) -
        (starRingEnd ℂ U * V + starRingEnd ℂ V * U) := by
    rw [← hH, spatialHamiltonian_eq_complex]
  have hUV : (starRingEnd ℂ U * U : ℂ) = (Complex.normSq U : ℂ) := by
    simpa [mul_comm] using Complex.mul_conj U
  have hVV : (starRingEnd ℂ V * V : ℂ) = (Complex.normSq V : ℂ) := by
    simpa [mul_comm] using Complex.mul_conj V
  have hU_V : (Complex.normSq U : ℂ) = (Complex.normSq V : ℂ) := by exact_mod_cast hnorm
  rw [characteristicPRaw_def, characteristicP_def, hHC]
  field_simp [hlam]
  ring_nf
  rw [mul_assoc _ (starRingEnd ℂ U) U, mul_assoc _ (starRingEnd ℂ V) V, hUV, hVV, hU_V]
  ring

/-- A 4-tuple `(u_1, u_2, v_1, v_2)` solves the linearized MTM spectral stability system at
eigenvalue `\Lambda \in \mathbb{C}` around `(U, V)` at frequency `\omega` if all four components are
differentiable on `\mathbb{R}` and satisfy the four coupled first-order ODEs. -/
def IsLinearizedMTMSolution (omega : ℝ) (U V : ℝ → ℂ) (Lambda : ℂ)
    (u1 u2 v1 v2 : ℝ → ℂ) : Prop :=
  ∀ x : ℝ,
    DifferentiableAt ℝ u1 x ∧
    DifferentiableAt ℝ u2 x ∧
    DifferentiableAt ℝ v1 x ∧
    DifferentiableAt ℝ v2 x ∧
    I * deriv u1 x + ((omega : ℂ) + (Complex.normSq (V x) : ℂ)) * u1 x +
      (1 + U x * starRingEnd ℂ (V x)) * v1 x + U x * V x * v2 x = -I * Lambda * u1 x ∧
    -I * deriv u2 x + ((omega : ℂ) + (Complex.normSq (V x) : ℂ)) * u2 x +
      (1 + starRingEnd ℂ (U x) * V x) * v2 x +
      starRingEnd ℂ (U x) * starRingEnd ℂ (V x) * v1 x = I * Lambda * u2 x ∧
    -I * deriv v1 x + ((omega : ℂ) + (Complex.normSq (U x) : ℂ)) * v1 x +
      (1 + starRingEnd ℂ (U x) * V x) * u1 x + U x * V x * u2 x = -I * Lambda * v1 x ∧
    I * deriv v2 x + ((omega : ℂ) + (Complex.normSq (U x) : ℂ)) * v2 x +
      (1 + U x * starRingEnd ℂ (V x)) * u2 x +
      starRingEnd ℂ (U x) * starRingEnd ℂ (V x) * u1 x = I * Lambda * v2 x

theorem isLinearizedMTMSolution_def (omega : ℝ) (U V : ℝ → ℂ) (Lambda : ℂ)
    (u1 u2 v1 v2 : ℝ → ℂ) :
    IsLinearizedMTMSolution omega U V Lambda u1 u2 v1 v2 ↔
      ∀ x : ℝ,
        DifferentiableAt ℝ u1 x ∧
        DifferentiableAt ℝ u2 x ∧
        DifferentiableAt ℝ v1 x ∧
        DifferentiableAt ℝ v2 x ∧
        I * deriv u1 x + ((omega : ℂ) + (Complex.normSq (V x) : ℂ)) * u1 x +
          (1 + U x * starRingEnd ℂ (V x)) * v1 x + U x * V x * v2 x = -I * Lambda * u1 x ∧
        -I * deriv u2 x + ((omega : ℂ) + (Complex.normSq (V x) : ℂ)) * u2 x +
          (1 + starRingEnd ℂ (U x) * V x) * v2 x +
          starRingEnd ℂ (U x) * starRingEnd ℂ (V x) * v1 x = I * Lambda * u2 x ∧
        -I * deriv v1 x + ((omega : ℂ) + (Complex.normSq (U x) : ℂ)) * v1 x +
          (1 + starRingEnd ℂ (U x) * V x) * u1 x + U x * V x * u2 x = -I * Lambda * v1 x ∧
        I * deriv v2 x + ((omega : ℂ) + (Complex.normSq (U x) : ℂ)) * v2 x +
          (1 + U x * starRingEnd ℂ (V x)) * u2 x +
          starRingEnd ℂ (U x) * starRingEnd ℂ (V x) * u1 x = I * Lambda * v2 x :=
  Iff.rfl

/-- Boundedness in `L^\infty(\mathbb{R}, \mathbb{C}^4)` of a 4-component perturbation profile. -/
def IsBoundedPerturbation (u1 u2 v1 v2 : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, ‖u1 x‖ ≤ C ∧ ‖u2 x‖ ≤ C ∧ ‖v1 x‖ ≤ C ∧ ‖v2 x‖ ≤ C

theorem isBoundedPerturbation_def (u1 u2 v1 v2 : ℝ → ℂ) :
    IsBoundedPerturbation u1 u2 v1 v2 ↔
      ∃ C : ℝ, ∀ x : ℝ, ‖u1 x‖ ≤ C ∧ ‖u2 x‖ ≤ C ∧ ‖v1 x‖ ≤ C ∧ ‖v2 x‖ ≤ C :=
  Iff.rfl

/-- `\Lambda \in \mathbb{C}` belongs to the stability spectrum of `(U, V)` at frequency `\omega`
if the linearized MTM system admits a nontrivial globally bounded solution at `\Lambda`. -/
def IsInStabilitySpectrum (omega : ℝ) (U V : ℝ → ℂ) (Lambda : ℂ) : Prop :=
  ∃ u1 u2 v1 v2 : ℝ → ℂ,
    IsLinearizedMTMSolution omega U V Lambda u1 u2 v1 v2 ∧
    IsBoundedPerturbation u1 u2 v1 v2 ∧
    (∃ x0 : ℝ, u1 x0 ≠ 0 ∨ u2 x0 ≠ 0 ∨ v1 x0 ≠ 0 ∨ v2 x0 ≠ 0)

theorem isInStabilitySpectrum_def (omega : ℝ) (U V : ℝ → ℂ) (Lambda : ℂ) :
    IsInStabilitySpectrum omega U V Lambda ↔
      ∃ u1 u2 v1 v2 : ℝ → ℂ,
        IsLinearizedMTMSolution omega U V Lambda u1 u2 v1 v2 ∧
        IsBoundedPerturbation u1 u2 v1 v2 ∧
        (∃ x0 : ℝ, u1 x0 ≠ 0 ∨ u2 x0 ≠ 0 ∨ v1 x0 ≠ 0 ∨ v2 x0 ≠ 0) :=
  Iff.rfl

/-- Spectral stability of a standing wave `(U, V)`: every point `\Lambda` in the stability
spectrum satisfies `\mathrm{Re}(\Lambda) \le 0`. -/
def IsSpectrallyStable (omega : ℝ) (U V : ℝ → ℂ) : Prop :=
  ∀ Lambda : ℂ, IsInStabilitySpectrum omega U V Lambda → Lambda.re ≤ 0

/-- Spectral instability of a standing wave `(U, V)`: the stability spectrum contains at least
one eigenvalue `\Lambda` with `\mathrm{Re}(\Lambda) > 0`. -/
def IsSpectrallyUnstable (omega : ℝ) (U V : ℝ → ℂ) : Prop :=
  ∃ Lambda : ℂ, IsInStabilitySpectrum omega U V Lambda ∧ 0 < Lambda.re

theorem not_isSpectrallyStable_iff_unstable (omega : ℝ) (U V : ℝ → ℂ) :
    ¬ IsSpectrallyStable omega U V ↔ IsSpectrallyUnstable omega U V := by
  simp [IsSpectrallyStable, IsSpectrallyUnstable]

/-- A pair `(p, q) : \mathbb{R} \to \mathbb{C}^2` solves the spatial Lax spectral system at
spectral parameter `\lambda \in \mathbb{C}` if `p` and `q` are differentiable on `\mathbb{R}` and
satisfy `\Psi'(x) = L(U(x), V(x), \lambda)\Psi(x)`. -/
def IsLaxSpectralSolution (U V : ℝ → ℂ) (lam : ℂ) (p q : ℝ → ℂ) : Prop :=
  ∀ x : ℝ,
    DifferentiableAt ℝ p x ∧
    DifferentiableAt ℝ q x ∧
    deriv p x =
      laxMatrixL (U x) (V x) lam 0 0 * p x + laxMatrixL (U x) (V x) lam 0 1 * q x ∧
    deriv q x =
      laxMatrixL (U x) (V x) lam 1 0 * p x + laxMatrixL (U x) (V x) lam 1 1 * q x

theorem isLaxSpectralSolution_def (U V : ℝ → ℂ) (lam : ℂ) (p q : ℝ → ℂ) :
    IsLaxSpectralSolution U V lam p q ↔
      ∀ x : ℝ,
        DifferentiableAt ℝ p x ∧
        DifferentiableAt ℝ q x ∧
        deriv p x = laxMatrixL (U x) (V x) lam 0 0 * p x +
          laxMatrixL (U x) (V x) lam 0 1 * q x ∧
        deriv q x = laxMatrixL (U x) (V x) lam 1 0 * p x +
          laxMatrixL (U x) (V x) lam 1 1 * q x :=
  Iff.rfl

/-- Global boundedness in `L^\infty(\mathbb{R}, \mathbb{C}^2)` of a Lax spinor `(p, q)`. -/
def IsBoundedSpinor (p q : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, ‖p x‖ ≤ C ∧ ‖q x‖ ≤ C

theorem isBoundedSpinor_def (p q : ℝ → ℂ) :
    IsBoundedSpinor p q ↔ ∃ C : ℝ, ∀ x : ℝ, ‖p x‖ ≤ C ∧ ‖q x‖ ≤ C :=
  Iff.rfl

/-- `\lambda \in \mathbb{C}^\times` belongs to the Lax spectrum of `(U, V)` if the spatial Lax
spectral system admits a nontrivial globally bounded solution `(p, q)` at `\lambda`. -/
def IsInLaxSpectrum (U V : ℝ → ℂ) (lam : ℂ) : Prop :=
  lam ≠ 0 ∧
  ∃ p q : ℝ → ℂ,
    IsLaxSpectralSolution U V lam p q ∧
    IsBoundedSpinor p q ∧
    (∃ x0 : ℝ, p x0 ≠ 0 ∨ q x0 ≠ 0)

theorem isInLaxSpectrum_def (U V : ℝ → ℂ) (lam : ℂ) :
    IsInLaxSpectrum U V lam ↔
      lam ≠ 0 ∧
      ∃ p q : ℝ → ℂ,
        IsLaxSpectralSolution U V lam p q ∧
        IsBoundedSpinor p q ∧
        (∃ x0 : ℝ, p x0 ≠ 0 ∨ q x0 ≠ 0) :=
  Iff.rfl

/-! ### Root-Locus Predicates for `P(\lambda)` -/

/-- All nonzero roots of `P(\lambda)` lie on the imaginary axis `i \mathbb{R}`. -/
def RootsOnImagAxis (omega b : ℝ) : Prop :=
  ∀ lam : ℂ, lam ≠ 0 → characteristicP omega b lam = 0 → lam.re = 0

/-- All nonzero roots of `P(\lambda)` lie along the diagonals `\mathrm{Re}(\lambda)^2 =
\mathrm{Im}(\lambda)^2` of the complex plane. -/
def RootsOnDiagonals (omega b : ℝ) : Prop :=
  ∀ lam : ℂ, lam ≠ 0 → characteristicP omega b lam = 0 → lam.re ^ 2 = lam.im ^ 2

/-- Pointwise union condition: every nonzero root of `P(\lambda)` lies in
`i \mathbb{R} \cup \{ \lambda \in \mathbb{C} : \mathrm{Re}(\lambda)^2 =
\mathrm{Im}(\lambda)^2 \}`. -/
def RootsOnImagOrDiagonals (omega b : ℝ) : Prop :=
  ∀ lam : ℂ, lam ≠ 0 → characteristicP omega b lam = 0 →
    lam.re = 0 ∨ lam.re ^ 2 = lam.im ^ 2

/-- Global disjunction condition: all nonzero roots of `P(\lambda)` lie either all on `i \mathbb{R}`
or all along the diagonals `\mathrm{Re}(\lambda)^2 = \mathrm{Im}(\lambda)^2`. -/
def RootsGlobalDisjunction (omega b : ℝ) : Prop :=
  RootsOnImagAxis omega b ∨ RootsOnDiagonals omega b

end Papers.arxiv_2409_02755

end
