module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. G. Edge, E. Paul, K. H. Madine, D. J.
   Colquitt, T. A. Starkey, G. J. Chaplain, "Discrete Euler-Bernoulli Beam Lattices with Beyond
   Nearest Connections", arXiv:2409.07173 (v1), https://arxiv.org/abs/2409.07173. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FieldSimp

/-!
# Euler-Bernoulli Beam Hermite Interpolation and Stiffness Matrices

This module formalizes the local Euler-Bernoulli beam kinematics and nodal stiffness matrices for
a 1D discrete mass-beam lattice with beyond-nearest-neighbour connections of integer order
`p ≥ 1`.

## Main declarations

- `Papers.«arxiv-2409.07173».beamProfile`: cubic polynomial profile `C₀ x³ + C₁ x² + C₂ x + C₃`
  in local coordinate `x = y - n`.
- `Papers.«arxiv-2409.07173».beamProfilePlus`, `Papers.«arxiv-2409.07173».beamProfileMinus`:
  unique cubic Hermite interpolants connecting node `n` to `n + p` and `n - p`.
- `Papers.«arxiv-2409.07173».stiffnessAPlus`, `Papers.«arxiv-2409.07173».stiffnessBPlus`,
  `Papers.«arxiv-2409.07173».stiffnessAMinus`, `Papers.«arxiv-2409.07173».stiffnessBMinus`:
  `2 × 2` nodal stiffness matrices relating generalised displacements `[W, Θ]ᵀ` to shear force
  `F_S = ∓w'''(0)` and flexural bending moment `M_F = ±w''(0)`.
- `Papers.«arxiv-2409.07173».inertiaMatrix`: normalised `2 × 2` nodal inertia matrix
  `diag(1, μ)`.

## Source correspondence

- `ArXiv.tex` (`arXiv:2409.07173v1`), Section II
  (`\label{Sec: Theory}`), Eqs. (1)–(10) (`\label{eq: Forth order}`,
  `\label{eq: Governing forth order}`, `\label{Eq: Boundary Conditions}`, Eq. (4),
  `\label{Eq: Coefficients}`, `\label{Eq: Shear Force}`, `\label{Eq: Flex Moment}`,
  Eq. (8) stiffness matrices, and `\label{EQ: Mass Matrix}`).

## Formalization notes

- In Eq. (5) (`\label{Eq: Coefficients}`, `ArXiv.tex:125–126`), the printed formulas for `C₀,±p`
  and `C₁,±p` include extra prefactors (`6` and `2`, corresponding to `w'''(n)` and `w''(n)`
  rather than the polynomial coefficients of `w(y)`). `hermiteCoeff0Plus`, `hermiteCoeff1Plus`,
  `hermiteCoeff0Minus`, and `hermiteCoeff1Minus` implement the exact cubic Hermite coefficients
  satisfying Eq. (3) and yielding Eq. (8); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2409_07173

open Polynomial Matrix

/-- Cubic beam profile `C₀ x³ + C₁ x² + C₂ x + C₃` in shifted coordinate `x = y - n`. -/
noncomputable def beamProfile (c0 c1 c2 c3 : ℝ) : Polynomial ℝ :=
  C c0 * X ^ 3 + C c1 * X ^ 2 + C c2 * X + C c3

theorem beamProfile_def (c0 c1 c2 c3 : ℝ) :
    beamProfile c0 c1 c2 c3 = C c0 * X ^ 3 + C c1 * X ^ 2 + C c2 * X + C c3 := by
  rw [beamProfile]

@[simp]
theorem beamProfile_eval (c0 c1 c2 c3 x : ℝ) :
    (beamProfile c0 c1 c2 c3).eval x = c0 * x ^ 3 + c1 * x ^ 2 + c2 * x + c3 := by
  simp [beamProfile_def]

@[simp]
theorem derivative_beamProfile (c0 c1 c2 c3 : ℝ) :
    derivative (beamProfile c0 c1 c2 c3) =
      C (3 * c0) * X ^ 2 + C (2 * c1) * X + C c2 := by
  simp only [beamProfile_def, derivative_add, derivative_mul, derivative_C, zero_mul,
    zero_add, derivative_X_pow, Nat.cast_ofNat, derivative_X, mul_one, map_mul, map_ofNat]
  ring

@[simp]
theorem derivative_two_beamProfile (c0 c1 c2 c3 : ℝ) :
    (derivative^[2]) (beamProfile c0 c1 c2 c3) = C (6 * c0) * X + C (2 * c1) := by
  have h2 : (derivative^[2]) (beamProfile c0 c1 c2 c3) =
      derivative (derivative (beamProfile c0 c1 c2 c3)) := by
    simp [Function.iterate_succ]
  rw [h2, derivative_beamProfile]
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one, derivative_X, mul_one]
  rw [← mul_assoc, ← C_mul]
  have h6 : 3 * c0 * 2 = 6 * c0 := by ring
  rw [h6, add_zero]

@[simp]
theorem derivative_three_beamProfile (c0 c1 c2 c3 : ℝ) :
    (derivative^[3]) (beamProfile c0 c1 c2 c3) = C (6 * c0) := by
  have h3 : (derivative^[3]) (beamProfile c0 c1 c2 c3) =
      derivative ((derivative^[2]) (beamProfile c0 c1 c2 c3)) := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [h3, derivative_two_beamProfile, derivative_add, derivative_mul, derivative_C, zero_mul,
    zero_add, derivative_X, mul_one, derivative_C, add_zero]

/-- A cubic beam profile satisfies the static massless Euler-Bernoulli equation `w'''' = 0`. -/
theorem derivative_four_beamProfile (c0 c1 c2 c3 : ℝ) :
    (derivative^[4]) (beamProfile c0 c1 c2 c3) = 0 := by
  have h4 : (derivative^[4]) (beamProfile c0 c1 c2 c3) =
      derivative ((derivative^[3]) (beamProfile c0 c1 c2 c3)) := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [h4, derivative_three_beamProfile, derivative_C]

/-- Cubic Hermite coefficient `C₀,+p` for a beam connecting node `n` to `n + p`. -/
noncomputable def hermiteCoeff0Plus (p : ℕ) (w0 wp θ0 θp : ℝ) : ℝ :=
  2 * (p : ℝ)⁻¹ ^ 3 * (w0 - wp) + (p : ℝ)⁻¹ ^ 2 * (θ0 + θp)

theorem hermiteCoeff0Plus_def (p : ℕ) (w0 wp θ0 θp : ℝ) :
    hermiteCoeff0Plus p w0 wp θ0 θp =
      2 * (p : ℝ)⁻¹ ^ 3 * (w0 - wp) + (p : ℝ)⁻¹ ^ 2 * (θ0 + θp) := by
  rw [hermiteCoeff0Plus]

/-- Cubic Hermite coefficient `C₁,+p` for a beam connecting node `n` to `n + p`. -/
noncomputable def hermiteCoeff1Plus (p : ℕ) (w0 wp θ0 θp : ℝ) : ℝ :=
  3 * (p : ℝ)⁻¹ ^ 2 * (wp - w0) - (p : ℝ)⁻¹ * (2 * θ0 + θp)

theorem hermiteCoeff1Plus_def (p : ℕ) (w0 wp θ0 θp : ℝ) :
    hermiteCoeff1Plus p w0 wp θ0 θp =
      3 * (p : ℝ)⁻¹ ^ 2 * (wp - w0) - (p : ℝ)⁻¹ * (2 * θ0 + θp) := by
  rw [hermiteCoeff1Plus]

/-- Cubic Hermite coefficient `C₀,-p` for a beam connecting node `n` to `n - p`. -/
noncomputable def hermiteCoeff0Minus (p : ℕ) (w0 wm θ0 θm : ℝ) : ℝ :=
  -2 * (p : ℝ)⁻¹ ^ 3 * (w0 - wm) + (p : ℝ)⁻¹ ^ 2 * (θ0 + θm)

theorem hermiteCoeff0Minus_def (p : ℕ) (w0 wm θ0 θm : ℝ) :
    hermiteCoeff0Minus p w0 wm θ0 θm =
      -2 * (p : ℝ)⁻¹ ^ 3 * (w0 - wm) + (p : ℝ)⁻¹ ^ 2 * (θ0 + θm) := by
  rw [hermiteCoeff0Minus]

/-- Cubic Hermite coefficient `C₁,-p` for a beam connecting node `n` to `n - p`. -/
noncomputable def hermiteCoeff1Minus (p : ℕ) (w0 wm θ0 θm : ℝ) : ℝ :=
  3 * (p : ℝ)⁻¹ ^ 2 * (wm - w0) + (p : ℝ)⁻¹ * (2 * θ0 + θm)

theorem hermiteCoeff1Minus_def (p : ℕ) (w0 wm θ0 θm : ℝ) :
    hermiteCoeff1Minus p w0 wm θ0 θm =
      3 * (p : ℝ)⁻¹ ^ 2 * (wm - w0) + (p : ℝ)⁻¹ * (2 * θ0 + θm) := by
  rw [hermiteCoeff1Minus]

/-- Cubic Hermite interpolant for a beam spanning from `n` to `n + p` in local coordinate
`y - n`. -/
noncomputable def beamProfilePlus (p : ℕ) (w0 wp θ0 θp : ℝ) : Polynomial ℝ :=
  beamProfile (hermiteCoeff0Plus p w0 wp θ0 θp) (hermiteCoeff1Plus p w0 wp θ0 θp) θ0 w0

theorem beamProfilePlus_def (p : ℕ) (w0 wp θ0 θp : ℝ) :
    beamProfilePlus p w0 wp θ0 θp =
      beamProfile (hermiteCoeff0Plus p w0 wp θ0 θp) (hermiteCoeff1Plus p w0 wp θ0 θp) θ0 w0 := by
  rw [beamProfilePlus]

/-- Cubic Hermite interpolant for a beam spanning from `n` to `n - p` in local coordinate
`y - n`. -/
noncomputable def beamProfileMinus (p : ℕ) (w0 wm θ0 θm : ℝ) : Polynomial ℝ :=
  beamProfile (hermiteCoeff0Minus p w0 wm θ0 θm) (hermiteCoeff1Minus p w0 wm θ0 θm) θ0 w0

theorem beamProfileMinus_def (p : ℕ) (w0 wm θ0 θm : ℝ) :
    beamProfileMinus p w0 wm θ0 θm =
      beamProfile (hermiteCoeff0Minus p w0 wm θ0 θm) (hermiteCoeff1Minus p w0 wm θ0 θm) θ0 w0 := by
  rw [beamProfileMinus]

@[simp]
theorem beamProfilePlus_eval_zero (p : ℕ) (w0 wp θ0 θp : ℝ) :
    (beamProfilePlus p w0 wp θ0 θp).eval 0 = w0 := by
  simp [beamProfilePlus_def]

@[simp]
theorem beamProfilePlus_deriv_eval_zero (p : ℕ) (w0 wp θ0 θp : ℝ) :
    (derivative (beamProfilePlus p w0 wp θ0 θp)).eval 0 = θ0 := by
  simp [beamProfilePlus_def]

theorem beamProfilePlus_eval_pos {p : ℕ} (hp : 0 < p) (w0 wp θ0 θp : ℝ) :
    (beamProfilePlus p w0 wp θ0 θp).eval (p : ℝ) = wp := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  simp only [beamProfilePlus_def, beamProfile_eval, hermiteCoeff0Plus_def, hermiteCoeff1Plus_def]
  field_simp
  ring

theorem beamProfilePlus_deriv_eval_pos {p : ℕ} (hp : 0 < p) (w0 wp θ0 θp : ℝ) :
    (derivative (beamProfilePlus p w0 wp θ0 θp)).eval (p : ℝ) = θp := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  simp only [beamProfilePlus_def, derivative_beamProfile, eval_add, eval_mul, eval_C, eval_pow,
    eval_X, hermiteCoeff0Plus_def, hermiteCoeff1Plus_def]
  field_simp
  ring

@[simp]
theorem beamProfileMinus_eval_zero (p : ℕ) (w0 wm θ0 θm : ℝ) :
    (beamProfileMinus p w0 wm θ0 θm).eval 0 = w0 := by
  simp [beamProfileMinus_def]

@[simp]
theorem beamProfileMinus_deriv_eval_zero (p : ℕ) (w0 wm θ0 θm : ℝ) :
    (derivative (beamProfileMinus p w0 wm θ0 θm)).eval 0 = θ0 := by
  simp [beamProfileMinus_def]

theorem beamProfileMinus_eval_neg {p : ℕ} (hp : 0 < p) (w0 wm θ0 θm : ℝ) :
    (beamProfileMinus p w0 wm θ0 θm).eval (-(p : ℝ)) = wm := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  simp only [beamProfileMinus_def, beamProfile_eval, hermiteCoeff0Minus_def, hermiteCoeff1Minus_def]
  field_simp
  ring

theorem beamProfileMinus_deriv_eval_neg {p : ℕ} (hp : 0 < p) (w0 wm θ0 θm : ℝ) :
    (derivative (beamProfileMinus p w0 wm θ0 θm)).eval (-(p : ℝ)) = θm := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  simp only [beamProfileMinus_def, derivative_beamProfile, eval_add, eval_mul, eval_C, eval_pow,
    eval_X, hermiteCoeff0Minus_def, hermiteCoeff1Minus_def]
  field_simp
  ring

/-- Uniqueness of the cubic Hermite interpolant on `[0, p]`. -/
theorem beamProfilePlus_unique {p : ℕ} (hp : 0 < p) {c0 c1 c2 c3 w0 wp θ0 θp : ℝ}
    (hw0 : (beamProfile c0 c1 c2 c3).eval 0 = w0)
    (hθ0 : (derivative (beamProfile c0 c1 c2 c3)).eval 0 = θ0)
    (hwp : (beamProfile c0 c1 c2 c3).eval (p : ℝ) = wp)
    (hθp : (derivative (beamProfile c0 c1 c2 c3)).eval (p : ℝ) = θp) :
    beamProfile c0 c1 c2 c3 = beamProfilePlus p w0 wp θ0 θp := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  simp only [beamProfile_eval, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, zero_add] at hw0
  simp only [derivative_beamProfile, eval_add, eval_mul, eval_C, eval_pow, eval_X, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hθ0
  simp only [beamProfile_eval] at hwp
  simp only [derivative_beamProfile, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hθp
  subst hw0 hθ0
  have hc0 : c0 = hermiteCoeff0Plus p c3 wp c2 θp := by
    rw [hermiteCoeff0Plus_def, ← hwp, ← hθp]
    field_simp
    ring
  have hc1 : c1 = hermiteCoeff1Plus p c3 wp c2 θp := by
    rw [hermiteCoeff1Plus_def, ← hwp, ← hθp]
    field_simp
    ring
  rw [beamProfilePlus_def, hc0, hc1]

/-- Uniqueness of the cubic Hermite interpolant on `[-p, 0]`. -/
theorem beamProfileMinus_unique {p : ℕ} (hp : 0 < p) {c0 c1 c2 c3 w0 wm θ0 θm : ℝ}
    (hw0 : (beamProfile c0 c1 c2 c3).eval 0 = w0)
    (hθ0 : (derivative (beamProfile c0 c1 c2 c3)).eval 0 = θ0)
    (hwm : (beamProfile c0 c1 c2 c3).eval (-(p : ℝ)) = wm)
    (hθm : (derivative (beamProfile c0 c1 c2 c3)).eval (-(p : ℝ)) = θm) :
    beamProfile c0 c1 c2 c3 = beamProfileMinus p w0 wm θ0 θm := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  simp only [beamProfile_eval, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, zero_add] at hw0
  simp only [derivative_beamProfile, eval_add, eval_mul, eval_C, eval_pow, eval_X, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hθ0
  simp only [beamProfile_eval] at hwm
  simp only [derivative_beamProfile, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hθm
  subst hw0 hθ0
  have hc0 : c0 = hermiteCoeff0Minus p c3 wm c2 θm := by
    rw [hermiteCoeff0Minus_def, ← hwm, ← hθm]
    field_simp
    ring
  have hc1 : c1 = hermiteCoeff1Minus p c3 wm c2 θm := by
    rw [hermiteCoeff1Minus_def, ← hwm, ← hθm]
    field_simp
    ring
  rw [beamProfileMinus_def, hc0, hc1]

/-- Non-dimensionalised shear force `F_S(n) = -w'''(n)` at the reference node `x = 0`. -/
noncomputable def shearForceAtZero (q : Polynomial ℝ) : ℝ :=
  -((derivative^[3]) q).eval 0

theorem shearForceAtZero_def (q : Polynomial ℝ) :
    shearForceAtZero q = -((derivative^[3]) q).eval 0 := by
  rw [shearForceAtZero]

/-- Non-dimensionalised flexural bending moment `M_F(n) = w''(n)` at the reference node `x = 0`. -/
noncomputable def bendingMomentAtZero (q : Polynomial ℝ) : ℝ :=
  ((derivative^[2]) q).eval 0

theorem bendingMomentAtZero_def (q : Polynomial ℝ) :
    bendingMomentAtZero q = ((derivative^[2]) q).eval 0 := by
  rw [bendingMomentAtZero]

@[simp]
theorem shearForceAtZero_beamProfile (c0 c1 c2 c3 : ℝ) :
    shearForceAtZero (beamProfile c0 c1 c2 c3) = -6 * c0 := by
  simp [shearForceAtZero_def]

@[simp]
theorem bendingMomentAtZero_beamProfile (c0 c1 c2 c3 : ℝ) :
    bendingMomentAtZero (beamProfile c0 c1 c2 c3) = 2 * c1 := by
  simp [bendingMomentAtZero_def]

/-- Self-node stiffness matrix `A_p⁺` for a beam connecting node `n` to `n + p`. -/
noncomputable def stiffnessAPlus (p : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then -12 * ((p : ℂ)⁻¹ ^ 3) else -6 * ((p : ℂ)⁻¹ ^ 2))
    else
      (if j = 0 then -6 * ((p : ℂ)⁻¹ ^ 2) else -4 * (p : ℂ)⁻¹)

@[simp]
theorem stiffnessAPlus_apply (p : ℕ) (i j : Fin 2) :
    stiffnessAPlus p i j =
      if i = 0 then
        (if j = 0 then -12 * ((p : ℂ)⁻¹ ^ 3) else -6 * ((p : ℂ)⁻¹ ^ 2))
      else
        (if j = 0 then -6 * ((p : ℂ)⁻¹ ^ 2) else -4 * (p : ℂ)⁻¹) := by
  rw [stiffnessAPlus, Matrix.of_apply]

/-- Coupling stiffness matrix `B_p⁺` for a beam connecting node `n` to `n + p`. -/
noncomputable def stiffnessBPlus (p : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then 12 * ((p : ℂ)⁻¹ ^ 3) else -6 * ((p : ℂ)⁻¹ ^ 2))
    else
      (if j = 0 then 6 * ((p : ℂ)⁻¹ ^ 2) else -2 * (p : ℂ)⁻¹)

@[simp]
theorem stiffnessBPlus_apply (p : ℕ) (i j : Fin 2) :
    stiffnessBPlus p i j =
      if i = 0 then
        (if j = 0 then 12 * ((p : ℂ)⁻¹ ^ 3) else -6 * ((p : ℂ)⁻¹ ^ 2))
      else
        (if j = 0 then 6 * ((p : ℂ)⁻¹ ^ 2) else -2 * (p : ℂ)⁻¹) := by
  rw [stiffnessBPlus, Matrix.of_apply]

/-- Self-node stiffness matrix `A_p⁻` for a beam connecting node `n` to `n - p`. -/
noncomputable def stiffnessAMinus (p : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then -12 * ((p : ℂ)⁻¹ ^ 3) else 6 * ((p : ℂ)⁻¹ ^ 2))
    else
      (if j = 0 then 6 * ((p : ℂ)⁻¹ ^ 2) else -4 * (p : ℂ)⁻¹)

@[simp]
theorem stiffnessAMinus_apply (p : ℕ) (i j : Fin 2) :
    stiffnessAMinus p i j =
      if i = 0 then
        (if j = 0 then -12 * ((p : ℂ)⁻¹ ^ 3) else 6 * ((p : ℂ)⁻¹ ^ 2))
      else
        (if j = 0 then 6 * ((p : ℂ)⁻¹ ^ 2) else -4 * (p : ℂ)⁻¹) := by
  rw [stiffnessAMinus, Matrix.of_apply]

/-- Coupling stiffness matrix `B_p⁻` for a beam connecting node `n` to `n - p`. -/
noncomputable def stiffnessBMinus (p : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then 12 * ((p : ℂ)⁻¹ ^ 3) else 6 * ((p : ℂ)⁻¹ ^ 2))
    else
      (if j = 0 then -6 * ((p : ℂ)⁻¹ ^ 2) else -2 * (p : ℂ)⁻¹)

@[simp]
theorem stiffnessBMinus_apply (p : ℕ) (i j : Fin 2) :
    stiffnessBMinus p i j =
      if i = 0 then
        (if j = 0 then 12 * ((p : ℂ)⁻¹ ^ 3) else 6 * ((p : ℂ)⁻¹ ^ 2))
      else
        (if j = 0 then -6 * ((p : ℂ)⁻¹ ^ 2) else -2 * (p : ℂ)⁻¹) := by
  rw [stiffnessBMinus, Matrix.of_apply]

/-- Normalised `2 × 2` nodal inertia matrix `M = diag(1, μ)`. -/
def inertiaMatrix (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else (μ : ℂ))

@[simp]
theorem inertiaMatrix_apply (μ : ℝ) (i j : Fin 2) :
    inertiaMatrix μ i j =
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else (μ : ℂ)) := by
  rw [inertiaMatrix, Matrix.of_apply]

/-- Exact matrix representation of the generalised force vector `[F_S, M_F]ᵀ` from `n + p`. -/
theorem nodalForcePlus_eq (p : ℕ) (w0 wp θ0 θp : ℝ) :
    (![((shearForceAtZero (beamProfilePlus p w0 wp θ0 θp) : ℂ)),
       ((bendingMomentAtZero (beamProfilePlus p w0 wp θ0 θp) : ℂ))] : Fin 2 → ℂ) =
      stiffnessAPlus p *ᵥ (![(w0 : ℂ), (θ0 : ℂ)]) +
        stiffnessBPlus p *ᵥ (![(wp : ℂ), (θp : ℂ)]) := by
  ext i
  fin_cases i <;>
    · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        stiffnessAPlus_apply, stiffnessBPlus_apply, beamProfilePlus_def,
        shearForceAtZero_beamProfile, bendingMomentAtZero_beamProfile,
        hermiteCoeff0Plus_def, hermiteCoeff1Plus_def, Matrix.cons_val]
      push_cast
      ring

/-- Exact matrix representation of the generalised force vector `[w'''(0), -w''(0)]ᵀ` exerted on
node `n` by the left-hand beam connecting `n - p` to `n`. -/
theorem nodalForceMinus_eq (p : ℕ) (w0 wm θ0 θm : ℝ) :
    (![((-shearForceAtZero (beamProfileMinus p w0 wm θ0 θm) : ℂ)),
       ((-bendingMomentAtZero (beamProfileMinus p w0 wm θ0 θm) : ℂ))] : Fin 2 → ℂ) =
      stiffnessAMinus p *ᵥ (![(w0 : ℂ), (θ0 : ℂ)]) +
        stiffnessBMinus p *ᵥ (![(wm : ℂ), (θm : ℂ)]) := by
  ext i
  fin_cases i <;>
    · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        stiffnessAMinus_apply, stiffnessBMinus_apply, beamProfileMinus_def,
        shearForceAtZero_beamProfile, bendingMomentAtZero_beamProfile,
        hermiteCoeff0Minus_def, hermiteCoeff1Minus_def, Matrix.cons_val]
      push_cast
      ring

/-- `A_p⁺` is Hermitian (`(A_p⁺)ᴴ = A_p⁺`). -/
theorem stiffnessAPlus_conjTranspose (p : ℕ) :
    Matrix.conjTranspose (stiffnessAPlus p) = stiffnessAPlus p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- `A_p⁻` is Hermitian (`(A_p⁻)ᴴ = A_p⁻`). -/
theorem stiffnessAMinus_conjTranspose (p : ℕ) :
    Matrix.conjTranspose (stiffnessAMinus p) = stiffnessAMinus p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- The Hermitian adjoint of `B_p⁺` is `B_p⁻` (`(B_p⁺)ᴴ = B_p⁻`). -/
theorem stiffnessBPlus_conjTranspose_eq_stiffnessBMinus (p : ℕ) :
    Matrix.conjTranspose (stiffnessBPlus p) = stiffnessBMinus p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- The Hermitian adjoint of `B_p⁻` is `B_p⁺` (`(B_p⁻)ᴴ = B_p⁺`). -/
theorem stiffnessBMinus_conjTranspose_eq_stiffnessBPlus (p : ℕ) :
    Matrix.conjTranspose (stiffnessBMinus p) = stiffnessBPlus p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

end Papers.arxiv_2409_07173
