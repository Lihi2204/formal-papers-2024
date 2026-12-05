module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongle Liu, Wasilij Barsukow, "An
   Arbitrarily High-Order Fully Well-balanced Hybrid Finite Element-Finite Volume Method for a
   One-dimensional Blood Flow Model", arXiv:2404.18124, https://arxiv.org/abs/2404.18124.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18124.BloodFlowPDE
public import PaperLib.NumericalAnalysis.FiniteVolume.ActiveFlux.GaussLobattoInterp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equilibrium-Variable Interpolation and Well-Balanced Point-Value Update

This module formalizes the equilibrium-variable Gauss–Lobatto polynomial reconstruction, the
primitive-variable Jacobian and eigenvector decomposition, the upwind Jacobian sign splitting,
the biased Gauss–Lobatto interface derivative stencils, and the well-balanced semi-discrete
point-value update for the one-dimensional blood flow model, together with its
constant-equilibrium vanishing, polynomial exactness, and quantitative high-order consistency.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_18124

open scoped Matrix Polynomial
open PaperLib.NumericalAnalysis.ActiveFlux NumericalAnalysis.FiniteVolume

/-! ## Equilibrium-Variable Gauss–Lobatto Interpolant -/

/-- Equilibrium-variable polynomial interpolant of degree `r` on cell `K_j` constructed from nodal
values `Evals` at the Gauss–Lobatto points. -/
def equilInterpolant (dx : ℝ) (j : ℤ) (r : ℕ) (Evals : Fin (r + 1) → Fin 2 → ℝ) (x : ℝ) :
    Fin 2 → ℝ :=
  cellGLLReconstruct dx j r Evals x

/-- Reference-cell equilibrium-variable interpolant of degree `r` on `[-1/2, 1/2]` constructed
from nodal values `Evals` at the symmetric Gauss–Lobatto points. -/
def equilInterpolantRef (r : ℕ) (Evals : Fin (r + 1) → Fin 2 → ℝ) (ξ : ℝ) : Fin 2 → ℝ :=
  symmGLLReconstruct r Evals ξ

/-- Definitional expansion of `equilInterpolant`. -/
theorem equilInterpolant_def (dx : ℝ) (j : ℤ) (r : ℕ) (Evals : Fin (r + 1) → Fin 2 → ℝ) (x : ℝ) :
    equilInterpolant dx j r Evals x = cellGLLReconstruct dx j r Evals x := by rfl

/-- Definitional expansion of `equilInterpolantRef`. -/
theorem equilInterpolantRef_def (r : ℕ) (Evals : Fin (r + 1) → Fin 2 → ℝ) (ξ : ℝ) :
    equilInterpolantRef r Evals ξ = symmGLLReconstruct r Evals ξ := by rfl

/-- Physical-cell equilibrium interpolation expressed via the reference-cell interpolant. -/
theorem equilInterpolant_eq_ref (dx : ℝ) (j : ℤ) (r : ℕ) (Evals : Fin (r + 1) → Fin 2 → ℝ)
    (x : ℝ) :
    equilInterpolant dx j r Evals x =
      equilInterpolantRef r Evals ((x - cellCenter dx j) / dx) := by
  rw [equilInterpolant_def, cellGLLReconstruct_def, equilInterpolantRef_def]

/-- The reference-cell equilibrium interpolant reproduces its nodal values at every symmetric
Gauss–Lobatto node. -/
@[simp, grind =] theorem equilInterpolantRef_node (r : ℕ) (Evals : Fin (r + 1) → Fin 2 → ℝ)
    (k : Fin (r + 1)) :
    equilInterpolantRef r Evals (symmGLLNode r k) = Evals k := by
  rw [equilInterpolantRef_def, symmGLLReconstruct_node]

/-- The reference-cell equilibrium interpolant reproduces constant equilibrium states. -/
@[simp] theorem equilInterpolantRef_const (r : ℕ) (c : Fin 2 → ℝ) (ξ : ℝ) :
    equilInterpolantRef r (fun _ ↦ c) ξ = c := by
  rw [equilInterpolantRef_def, symmGLLReconstruct_const]

/-- The physical-cell equilibrium interpolant reproduces its nodal values at every cell
Gauss–Lobatto node when `dx ≠ 0`. -/
theorem equilInterpolant_node {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) (r : ℕ)
    (Evals : Fin (r + 1) → Fin 2 → ℝ) (k : Fin (r + 1)) :
    equilInterpolant dx j r Evals (cellGLLNode dx j r k) = Evals k := by
  rw [equilInterpolant_def, cellGLLReconstruct_node hdx]

/-- Evaluation of the equilibrium interpolant at the left cell interface `x_{j-1/2}`. -/
theorem equilInterpolant_leftEdge {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) (r : ℕ)
    (Evals : Fin (r + 1) → Fin 2 → ℝ) :
    equilInterpolant dx j r Evals (cellLeftEdge dx j) = Evals 0 := by
  rw [equilInterpolant_def, cellGLLReconstruct_leftEdge hdx]

/-- Evaluation of the equilibrium interpolant at the right cell interface `x_{j+1/2}`. -/
theorem equilInterpolant_rightEdge {dx : ℝ} (hdx : dx ≠ 0) {r : ℕ} (hr : 1 ≤ r) (j : ℤ)
    (Evals : Fin (r + 1) → Fin 2 → ℝ) :
    equilInterpolant dx j r Evals (cellRightEdge dx j) = Evals (Fin.last r) := by
  rw [equilInterpolant_def, cellGLLReconstruct_rightEdge hdx hr]

/-- The physical-cell equilibrium interpolant reproduces constant equilibrium states
identically. -/
@[simp] theorem equilInterpolant_const (dx : ℝ) (j : ℤ) (r : ℕ) (c : Fin 2 → ℝ) (x : ℝ) :
    equilInterpolant dx j r (fun _ ↦ c) x = c := by
  rw [equilInterpolant_def, cellGLLReconstruct_const]

/-- Explicit quadratic equilibrium-variable interpolant for the third-order scheme (`r = 2`). -/
theorem equilInterpolantRef_two (Evals : Fin 3 → Fin 2 → ℝ) (ξ : ℝ) :
    equilInterpolantRef 2 Evals ξ =
      (ξ * (2 * ξ - 1)) • Evals 0 +
      ((1 + 2 * ξ) * (1 - 2 * ξ)) • Evals 1 +
      (ξ * (2 * ξ + 1)) • Evals 2 := by
  rw [equilInterpolantRef_def, symmGLLReconstruct_def, Fin.sum_univ_three,
    symmGLLBasis_two_eq_gllLagrange3, gllLagrange3_zero, gllLagrange3_one, gllLagrange3_two]
  simp [add_assoc]

/-- Explicit cubic equilibrium-variable interpolant for the fourth-order scheme (`r = 3`). -/
theorem equilInterpolantRef_three (Evals : Fin 4 → Fin 2 → ℝ) (ξ : ℝ) :
    equilInterpolantRef 3 Evals ξ =
      (-5 * ξ ^ 3 + 5 / 2 * ξ ^ 2 + 1 / 4 * ξ - 1 / 8) • Evals 0 +
      (5 * Real.sqrt 5 * ξ ^ 3 - 5 / 2 * ξ ^ 2 - 5 * Real.sqrt 5 / 4 * ξ + 5 / 8) • Evals 1 +
      (-5 * Real.sqrt 5 * ξ ^ 3 - 5 / 2 * ξ ^ 2 + 5 * Real.sqrt 5 / 4 * ξ + 5 / 8) • Evals 2 +
      (5 * ξ ^ 3 + 5 / 2 * ξ ^ 2 - 1 / 4 * ξ - 1 / 8) • Evals 3 := by
  rw [equilInterpolantRef_def, symmGLLReconstruct_def, Fin.sum_univ_four,
    symmGLLBasis_three_eq_gllLagrange4, gllLagrange4_zero, gllLagrange4_one,
    gllLagrange4_two, gllLagrange4_three]
  simp [add_assoc]

/-- Explicit quartic equilibrium-variable interpolant for the fifth-order scheme (`r = 4`). -/
theorem equilInterpolantRef_four (Evals : Fin 5 → Fin 2 → ℝ) (ξ : ℝ) :
    equilInterpolantRef 4 Evals ξ =
      (ξ * (3 / 4 - 3 / 2 * ξ - 7 * ξ ^ 2 + 14 * ξ ^ 3)) • Evals 0 +
      (7 / 3 * ξ * (-Real.sqrt 21 / 4 + 7 / 2 * ξ + Real.sqrt 21 * ξ ^ 2 - 14 * ξ ^ 3)) •
        Evals 1 +
      (1 - 40 / 3 * ξ ^ 2 + 112 / 3 * ξ ^ 4) • Evals 2 +
      (7 / 3 * ξ * (Real.sqrt 21 / 4 + 7 / 2 * ξ - Real.sqrt 21 * ξ ^ 2 - 14 * ξ ^ 3)) •
        Evals 3 +
      (ξ * (-3 / 4 - 3 / 2 * ξ + 7 * ξ ^ 2 + 14 * ξ ^ 3)) • Evals 4 := by
  rw [equilInterpolantRef_def, symmGLLReconstruct_def, Fin.sum_univ_five,
    symmGLLBasis_four_eq_gllLagrange5, gllLagrange5_zero, gllLagrange5_one,
    gllLagrange5_two, gllLagrange5_three, gllLagrange5_four]
  simp [add_assoc, neg_div]

/-! ## Primitive Jacobian, Eigenvector Decomposition, and Jacobian Sign Splitting -/

/-- Primitive-variable Jacobian `J_V = ∂E / ∂V` of the equilibrium variables with respect to
`V = (A, u)`. -/
def primJacobian (tl : TubeLaw) (K A₀ A u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![u, A], ![waveSpeedSq tl K A₀ A / A, u]]

/-- Definitional expansion of `primJacobian`. -/
theorem primJacobian_def (tl : TubeLaw) (K A₀ A u : ℝ) :
    primJacobian tl K A₀ A u = Matrix.of ![![u, A], ![waveSpeedSq tl K A₀ A / A, u]] := by rfl

/-- `(0, 0)` entry of `primJacobian`. -/
@[simp, grind =] theorem primJacobian_00 (tl : TubeLaw) (K A₀ A u : ℝ) :
    primJacobian tl K A₀ A u 0 0 = u := by rfl

/-- `(0, 1)` entry of `primJacobian`. -/
@[simp, grind =] theorem primJacobian_01 (tl : TubeLaw) (K A₀ A u : ℝ) :
    primJacobian tl K A₀ A u 0 1 = A := by rfl

/-- `(1, 0)` entry of `primJacobian`. -/
@[simp, grind =] theorem primJacobian_10 (tl : TubeLaw) (K A₀ A u : ℝ) :
    primJacobian tl K A₀ A u 1 0 = waveSpeedSq tl K A₀ A / A := by rfl

/-- `(1, 1)` entry of `primJacobian`. -/
@[simp, grind =] theorem primJacobian_11 (tl : TubeLaw) (K A₀ A u : ℝ) :
    primJacobian tl K A₀ A u 1 1 = u := by rfl

/-- Partial derivative of the discharge equilibrium variable with respect to area matches
`primJacobian 0 0`. -/
theorem hasDerivAt_equilibriumVars_zero_area (tl : TubeLaw) (K A₀ pExt A u : ℝ) :
    HasDerivAt (fun a ↦ equilibriumVars tl K A₀ pExt ![a, u] 0)
      (primJacobian tl K A₀ A u 0 0) A := by
  convert (hasDerivAt_id A).mul_const u using 1
  · funext a; simp
  · simp

/-- Partial derivative of the discharge equilibrium variable with respect to velocity matches
`primJacobian 0 1`. -/
theorem hasDerivAt_equilibriumVars_zero_vel (tl : TubeLaw) (K A₀ pExt A u : ℝ) :
    HasDerivAt (fun v ↦ equilibriumVars tl K A₀ pExt ![A, v] 0)
      (primJacobian tl K A₀ A u 0 1) u := by
  convert (hasDerivAt_id u).const_mul A using 1
  · funext v; simp
  · simp

/-- Partial derivative of the total-energy equilibrium variable with respect to area matches
`primJacobian 1 0`. -/
theorem hasDerivAt_equilibriumVars_one_area (tl : TubeLaw) {K A₀ pExt A u : ℝ}
    (hA₀ : 0 < A₀) (hA : 0 < A) :
    HasDerivAt (fun a ↦ equilibriumVars tl K A₀ pExt ![a, u] 1)
      (primJacobian tl K A₀ A u 1 0) A := by
  have hϕ := (hasDerivAt_transmuralPressure tl (div_pos hA hA₀)).comp A
    ((hasDerivAt_id A).div_const A₀)
  have hpress := ((hϕ.const_mul K).add_const pExt).div_const tl.ρ
  convert (hasDerivAt_const A (u ^ 2 / 2)).add hpress using 1
  · funext a; simp
  · rw [primJacobian_10, waveSpeedSq_def]
    have hA₀0 : A₀ ≠ 0 := hA₀.ne'
    have hA0 : A ≠ 0 := hA.ne'
    have hρ0 : tl.ρ ≠ 0 := tl.ρ_ne_zero
    field_simp; ring

/-- Partial derivative of the total-energy equilibrium variable with respect to velocity matches
`primJacobian 1 1`. -/
theorem hasDerivAt_equilibriumVars_one_vel (tl : TubeLaw) (K A₀ pExt A u : ℝ) :
    HasDerivAt (fun v ↦ equilibriumVars tl K A₀ pExt ![A, v] 1)
      (primJacobian tl K A₀ A u 1 1) u := by
  have hkin : HasDerivAt (fun v ↦ v ^ 2 / 2) u u := by
    convert (hasDerivAt_pow 2 u).div_const 2 using 1; ring
  convert hkin.add_const ((K * tl.transmuralPressure (A / A₀) + pExt) / tl.ρ) using 1
  · funext v; simp
  · simp

/-- Eigenvector ratio `r = √(ρ A A₀ / (K ϕ'(A / A₀)))` appearing in the right eigenvector matrix
of `primJacobian`. -/
def primEigenvectorRatio (tl : TubeLaw) (K A₀ A : ℝ) : ℝ :=
  Real.sqrt (tl.ρ * A * A₀ / (K * tl.transmuralPressureDeriv (A / A₀)))

/-- Definitional expansion of `primEigenvectorRatio`. -/
theorem primEigenvectorRatio_def (tl : TubeLaw) (K A₀ A : ℝ) :
    primEigenvectorRatio tl K A₀ A =
      Real.sqrt (tl.ρ * A * A₀ / (K * tl.transmuralPressureDeriv (A / A₀))) := by rfl

/-- For positive parameters and positive area, `primEigenvectorRatio` equals `A / c`. -/
theorem primEigenvectorRatio_eq_div_waveSpeed (tl : TubeLaw) {K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    primEigenvectorRatio tl K A₀ A = A / waveSpeed tl K A₀ A := by
  have hrhs : A / waveSpeed tl K A₀ A = Real.sqrt (A ^ 2 / waveSpeedSq tl K A₀ A) := by
    rw [waveSpeed_def, Real.sqrt_div (sq_nonneg A), Real.sqrt_sq hA.le]
  rw [primEigenvectorRatio_def, hrhs]
  congr 1
  rw [waveSpeedSq_def]
  have hK0 : K ≠ 0 := hK.ne'
  have hA₀0 : A₀ ≠ 0 := hA₀.ne'
  have hA0 : A ≠ 0 := hA.ne'
  have hρ0 : tl.ρ ≠ 0 := tl.ρ_ne_zero
  have hϕ0 : tl.transmuralPressureDeriv (A / A₀) ≠ 0 :=
    (transmuralPressureDeriv_pos tl (div_pos hA hA₀)).ne'
  field_simp

/-- Positivity of `primEigenvectorRatio` for positive parameters and positive area. -/
theorem primEigenvectorRatio_pos (tl : TubeLaw) {K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    0 < primEigenvectorRatio tl K A₀ A := by
  rw [primEigenvectorRatio_eq_div_waveSpeed tl hK hA₀ hA]
  exact div_pos hA (waveSpeed_pos tl hK hA₀ hA)

/-- Product of `primEigenvectorRatio` and `waveSpeed` equals the cross-sectional area `A`. -/
theorem primEigenvectorRatio_mul_waveSpeed (tl : TubeLaw) {K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    primEigenvectorRatio tl K A₀ A * waveSpeed tl K A₀ A = A := by
  rw [primEigenvectorRatio_eq_div_waveSpeed tl hK hA₀ hA,
    div_mul_cancel₀ _ (waveSpeed_pos tl hK hA₀ hA).ne']

/-- Right eigenvector matrix `Υ = [[-r, r], [1, 1]]` of `primJacobian` with columns ordered by
eigenvalues `u - c` and `u + c`. -/
def primEigenvectorMatrix (tl : TubeLaw) (K A₀ A : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-primEigenvectorRatio tl K A₀ A, primEigenvectorRatio tl K A₀ A], ![1, 1]]

/-- Inverse eigenvector matrix `Υ⁻¹ = [[-1/(2r), 1/2], [1/(2r), 1/2]]` of `primJacobian`. -/
def primEigenvectorMatrixInv (tl : TubeLaw) (K A₀ A : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![-(1 / (2 * primEigenvectorRatio tl K A₀ A)), 1 / 2],
      ![1 / (2 * primEigenvectorRatio tl K A₀ A), 1 / 2]]

/-- Definitional expansion of `primEigenvectorMatrix`. -/
theorem primEigenvectorMatrix_def (tl : TubeLaw) (K A₀ A : ℝ) :
    primEigenvectorMatrix tl K A₀ A =
      Matrix.of
        ![![-primEigenvectorRatio tl K A₀ A, primEigenvectorRatio tl K A₀ A], ![1, 1]] := by
  rfl

/-- Definitional expansion of `primEigenvectorMatrixInv`. -/
theorem primEigenvectorMatrixInv_def (tl : TubeLaw) (K A₀ A : ℝ) :
    primEigenvectorMatrixInv tl K A₀ A =
      Matrix.of
        ![![-(1 / (2 * primEigenvectorRatio tl K A₀ A)), 1 / 2],
          ![1 / (2 * primEigenvectorRatio tl K A₀ A), 1 / 2]] := by rfl

/-- `(0, 0)` entry of `primEigenvectorMatrix`. -/
@[simp, grind =] theorem primEigenvectorMatrix_00 (tl : TubeLaw) (K A₀ A : ℝ) :
    primEigenvectorMatrix tl K A₀ A 0 0 = -primEigenvectorRatio tl K A₀ A := by rfl

/-- `(0, 1)` entry of `primEigenvectorMatrix`. -/
@[simp, grind =] theorem primEigenvectorMatrix_01 (tl : TubeLaw) (K A₀ A : ℝ) :
    primEigenvectorMatrix tl K A₀ A 0 1 = primEigenvectorRatio tl K A₀ A := by rfl

/-- `(1, 0)` entry of `primEigenvectorMatrix`. -/
@[simp, grind =] theorem primEigenvectorMatrix_10 (tl : TubeLaw) (K A₀ A : ℝ) :
    primEigenvectorMatrix tl K A₀ A 1 0 = 1 := by rfl

/-- `(1, 1)` entry of `primEigenvectorMatrix`. -/
@[simp, grind =] theorem primEigenvectorMatrix_11 (tl : TubeLaw) (K A₀ A : ℝ) :
    primEigenvectorMatrix tl K A₀ A 1 1 = 1 := by rfl

/-- `(0, 0)` entry of `primEigenvectorMatrixInv`. -/
@[simp, grind =] theorem primEigenvectorMatrixInv_00 (tl : TubeLaw) (K A₀ A : ℝ) :
    primEigenvectorMatrixInv tl K A₀ A 0 0 = -(1 / (2 * primEigenvectorRatio tl K A₀ A)) := by rfl

/-- `(0, 1)` entry of `primEigenvectorMatrixInv`. -/
@[simp, grind =] theorem primEigenvectorMatrixInv_01 (tl : TubeLaw) (K A₀ A : ℝ) :
    primEigenvectorMatrixInv tl K A₀ A 0 1 = 1 / 2 := by rfl

/-- `(1, 0)` entry of `primEigenvectorMatrixInv`. -/
@[simp, grind =] theorem primEigenvectorMatrixInv_10 (tl : TubeLaw) (K A₀ A : ℝ) :
    primEigenvectorMatrixInv tl K A₀ A 1 0 = 1 / (2 * primEigenvectorRatio tl K A₀ A) := by rfl

/-- `(1, 1)` entry of `primEigenvectorMatrixInv`. -/
@[simp, grind =] theorem primEigenvectorMatrixInv_11 (tl : TubeLaw) (K A₀ A : ℝ) :
    primEigenvectorMatrixInv tl K A₀ A 1 1 = 1 / 2 := by rfl

/-- Right-inverse identity `Υ * Υ⁻¹ = 1`. -/
theorem primEigenvectorMatrix_mul_inv (tl : TubeLaw) {K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    primEigenvectorMatrix tl K A₀ A * primEigenvectorMatrixInv tl K A₀ A = 1 := by
  have hr : primEigenvectorRatio tl K A₀ A ≠ 0 := (primEigenvectorRatio_pos tl hK hA₀ hA).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Left-inverse identity `Υ⁻¹ * Υ = 1`. -/
theorem primEigenvectorMatrix_inv_mul (tl : TubeLaw) {K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    primEigenvectorMatrixInv tl K A₀ A * primEigenvectorMatrix tl K A₀ A = 1 := by
  have hr : primEigenvectorRatio tl K A₀ A ≠ 0 := (primEigenvectorRatio_pos tl hK hA₀ hA).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Explicit formula for similarity conjugation `Υ * diag(d₁, d₂) * Υ⁻¹`. -/
theorem primEigenvectorMatrix_mul_diagonal_mul_inv (tl : TubeLaw) {K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) (d₁ d₂ : ℝ) :
    primEigenvectorMatrix tl K A₀ A * Matrix.diagonal ![d₁, d₂] *
        primEigenvectorMatrixInv tl K A₀ A =
      Matrix.of
        ![![(d₁ + d₂) / 2, primEigenvectorRatio tl K A₀ A * (d₂ - d₁) / 2],
          ![(d₂ - d₁) / (2 * primEigenvectorRatio tl K A₀ A), (d₁ + d₂) / 2]] := by
  have hr : primEigenvectorRatio tl K A₀ A ≠ 0 := (primEigenvectorRatio_pos tl hK hA₀ hA).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

private theorem conj_diag_mul (tl : TubeLaw) {K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) (a₁ a₂ b₁ b₂ : ℝ) :
    (primEigenvectorMatrix tl K A₀ A * Matrix.diagonal ![a₁, a₂] *
        primEigenvectorMatrixInv tl K A₀ A) *
      (primEigenvectorMatrix tl K A₀ A * Matrix.diagonal ![b₁, b₂] *
        primEigenvectorMatrixInv tl K A₀ A) =
      primEigenvectorMatrix tl K A₀ A * Matrix.diagonal ![a₁ * b₁, a₂ * b₂] *
        primEigenvectorMatrixInv tl K A₀ A := by
  calc _ = primEigenvectorMatrix tl K A₀ A *
        (Matrix.diagonal ![a₁, a₂] *
          (primEigenvectorMatrixInv tl K A₀ A * primEigenvectorMatrix tl K A₀ A) *
          Matrix.diagonal ![b₁, b₂]) * primEigenvectorMatrixInv tl K A₀ A := by
        simp [Matrix.mul_assoc]
    _ = _ := by
        rw [primEigenvectorMatrix_inv_mul tl hK hA₀ hA, mul_one, Matrix.diagonal_mul_diagonal]
        congr 2; ext i; fin_cases i <;> rfl

/-- First column `[-r, 1]` of `Υ` is a right eigenvector of `primJacobian` with eigenvalue
`u - c`. -/
theorem primJacobian_mulVec_col0 (tl : TubeLaw) {K A₀ A : ℝ} (u : ℝ)
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    primJacobian tl K A₀ A u *ᵥ ![-primEigenvectorRatio tl K A₀ A, 1] =
      eigenvalueMinus tl K A₀ A u • ![-primEigenvectorRatio tl K A₀ A, 1] := by
  have hr := primEigenvectorRatio_eq_div_waveSpeed tl hK hA₀ hA
  have hc : waveSpeed tl K A₀ A ≠ 0 := (waveSpeed_pos tl hK hA₀ hA).ne'
  have hc2 : (waveSpeed tl K A₀ A) ^ 2 = waveSpeedSq tl K A₀ A := waveSpeed_sq tl hK hA₀ hA
  have hA0 : A ≠ 0 := hA.ne'
  ext i; fin_cases i <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      primJacobian_00, primJacobian_01, primJacobian_10, primJacobian_11,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      eigenvalueMinus_def, hr] <;>
    (try rw [← hc2]) <;> field_simp <;> ring

/-- Second column `[r, 1]` of `Υ` is a right eigenvector of `primJacobian` with eigenvalue
`u + c`. -/
theorem primJacobian_mulVec_col1 (tl : TubeLaw) {K A₀ A : ℝ} (u : ℝ)
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    primJacobian tl K A₀ A u *ᵥ ![primEigenvectorRatio tl K A₀ A, 1] =
      eigenvaluePlus tl K A₀ A u • ![primEigenvectorRatio tl K A₀ A, 1] := by
  have hr := primEigenvectorRatio_eq_div_waveSpeed tl hK hA₀ hA
  have hc : waveSpeed tl K A₀ A ≠ 0 := (waveSpeed_pos tl hK hA₀ hA).ne'
  have hc2 : (waveSpeed tl K A₀ A) ^ 2 = waveSpeedSq tl K A₀ A := waveSpeed_sq tl hK hA₀ hA
  have hA0 : A ≠ 0 := hA.ne'
  ext i; fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      primJacobian_00, primJacobian_01, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, eigenvaluePlus_def, hr]
    field_simp
  · simp only [Fin.isValue, Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      primJacobian_10, primJacobian_11, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, eigenvaluePlus_def, hr]
    rw [← hc2]; field_simp; ring

/-- Explicit diagonalization `J_V = Υ * diag(u - c, u + c) * Υ⁻¹` of the primitive Jacobian. -/
theorem primJacobian_eq_conj_diag (tl : TubeLaw) {K A₀ A : ℝ} (u : ℝ)
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    primJacobian tl K A₀ A u =
      primEigenvectorMatrix tl K A₀ A *
        Matrix.diagonal ![eigenvalueMinus tl K A₀ A u, eigenvaluePlus tl K A₀ A u] *
        primEigenvectorMatrixInv tl K A₀ A := by
  rw [primEigenvectorMatrix_mul_diagonal_mul_inv tl hK hA₀ hA]
  have hr := primEigenvectorRatio_eq_div_waveSpeed tl hK hA₀ hA
  have hc : waveSpeed tl K A₀ A ≠ 0 := (waveSpeed_pos tl hK hA₀ hA).ne'
  have hc2 : (waveSpeed tl K A₀ A) ^ 2 = waveSpeedSq tl K A₀ A := waveSpeed_sq tl hK hA₀ hA
  have hA0 : A ≠ 0 := hA.ne'
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, primJacobian_00, Matrix.of_apply,
      Matrix.cons_val_zero, eigenvalueMinus_def, eigenvaluePlus_def]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, primJacobian_01, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, eigenvalueMinus_def, eigenvaluePlus_def, hr]
    field_simp; ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, primJacobian_10, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, eigenvalueMinus_def, eigenvaluePlus_def, hr]
    rw [← hc2]; field_simp; ring
  · simp only [Fin.mk_one, Fin.isValue, primJacobian_11, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, eigenvalueMinus_def, eigenvaluePlus_def]
    ring

/-- In the simplified arterial tube law, the slower eigenvalue `u - c` recovers
`u - √(β / 2) * A ^ (1 / 4)` with `β = κ / (ρ * √π)`. -/
theorem artery_eigenvalueMinus_eq {ρ κ A₀ A : ℝ} (u : ℝ)
    (hρ : 0 < ρ) (hκ : 0 < κ) (hA₀ : 0 < A₀) (hA : 0 < A) :
    eigenvalueMinus (arteryTubeLaw ρ hρ) (κ / Real.sqrt Real.pi * Real.sqrt A₀) A₀ A u =
      u - Real.sqrt (κ / (ρ * Real.sqrt Real.pi) / 2) * A ^ (1 / 4 : ℝ) := by
  rw [eigenvalueMinus_def, artery_waveSpeed_eq hρ hκ hA₀ hA]

/-- In the simplified arterial tube law, the faster eigenvalue `u + c` recovers
`u + √(β / 2) * A ^ (1 / 4)` with `β = κ / (ρ * √π)`. -/
theorem artery_eigenvaluePlus_eq {ρ κ A₀ A : ℝ} (u : ℝ)
    (hρ : 0 < ρ) (hκ : 0 < κ) (hA₀ : 0 < A₀) (hA : 0 < A) :
    eigenvaluePlus (arteryTubeLaw ρ hρ) (κ / Real.sqrt Real.pi * Real.sqrt A₀) A₀ A u =
      u + Real.sqrt (κ / (ρ * Real.sqrt Real.pi) / 2) * A ^ (1 / 4 : ℝ) := by
  rw [eigenvaluePlus_def, artery_waveSpeed_eq hρ hκ hA₀ hA]

/-- For the venous tube law at unit parameters `(ρ, K, A₀, A, u) = (1, 1, 1, 1, 0)`, the true
pulse-wave speed is `√(23 / 2)`, so the true characteristic speeds disagree with the simplified
arterial formula `u ± √(β / 2) * A ^ (1 / 4)` at `β = 1`. -/
theorem vein_primEigenvalue_ne_arterial_formula :
    waveSpeed (veinTubeLaw 1 zero_lt_one) 1 1 1 = Real.sqrt (23 / 2) ∧
    eigenvalueMinus (veinTubeLaw 1 zero_lt_one) 1 1 1 0 ≠
      0 - Real.sqrt (1 / 2) * (1 : ℝ) ^ (1 / 4 : ℝ) ∧
    eigenvaluePlus (veinTubeLaw 1 zero_lt_one) 1 1 1 0 ≠
      0 + Real.sqrt (1 / 2) * (1 : ℝ) ^ (1 / 4 : ℝ) := by
  have hc : waveSpeed (veinTubeLaw 1 zero_lt_one) 1 1 1 = Real.sqrt (23 / 2) := by
    rw [waveSpeed_def, waveSpeedSq_def, transmuralPressureDeriv_def, veinTubeLaw_ρ,
      veinTubeLaw_m, veinTubeLaw_n]
    norm_num
  have hne : Real.sqrt (23 / 2 : ℝ) ≠ Real.sqrt (1 / 2 : ℝ) := by
    intro h
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  refine ⟨hc, ?_, ?_⟩
  · rw [eigenvalueMinus_def, hc, Real.one_rpow, mul_one]
    intro h; exact hne (by linarith)
  · rw [eigenvaluePlus_def, hc, Real.one_rpow, mul_one]
    intro h; exact hne (by linarith)

/-- No constant `β : ℝ` makes the simplified arterial power law `√(β / 2) * A ^ (1 / 4)` match
the venous pulse-wave speed for all positive areas `A > 0`. -/
theorem vein_waveSpeed_not_arterial_powerLaw :
    ¬ ∃ β : ℝ, ∀ A : ℝ, 0 < A →
      waveSpeed (veinTubeLaw 1 zero_lt_one) 1 1 A = Real.sqrt (β / 2) * A ^ (1 / 4 : ℝ) := by
  rintro ⟨β, hβ⟩
  have h1 := hβ 1 zero_lt_one
  rw [vein_primEigenvalue_ne_arterial_formula.1, Real.one_rpow, mul_one] at h1
  have h16 := hβ 16 (by norm_num)
  have h16_rpow : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    have h16_eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [h16_eq, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [← h1, h16_rpow] at h16
  have hsq : waveSpeedSq (veinTubeLaw 1 zero_lt_one) 1 1 16 = 46 := by
    have h := congrArg (· ^ 2) h16
    rw [waveSpeed_sq (veinTubeLaw 1 zero_lt_one) zero_lt_one zero_lt_one (by norm_num),
      mul_pow, Real.sq_sqrt (by norm_num)] at h
    linarith
  have hgt : 46 < waveSpeedSq (veinTubeLaw 1 zero_lt_one) 1 1 16 := by
    rw [waveSpeedSq_def, transmuralPressureDeriv_def, veinTubeLaw_ρ, veinTubeLaw_m, veinTubeLaw_n]
    have hpos : 0 < (16 : ℝ) ^ ((-3 / 2 : ℝ) - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have h9 : (16 : ℝ) ^ ((10 : ℝ) - 1) = (16 : ℝ) ^ (9 : ℕ) := by
      rw [show (10 : ℝ) - 1 = (9 : ℕ) by norm_num, Real.rpow_natCast]
    rw [div_one, div_one, h9]
    nlinarith
  linarith

/-- Upwind positive sign indicator `l⁺ / l` extended symmetrically by `1 / 2` at the sonic
point `l = 0`. -/
def signIndicatorPlus (l : ℝ) : ℝ :=
  if 0 < l then 1 else if l < 0 then 0 else 1 / 2

/-- Upwind negative sign indicator `l⁻ / l` extended symmetrically by `1 / 2` at the sonic
point `l = 0`. -/
def signIndicatorMinus (l : ℝ) : ℝ :=
  if l < 0 then 1 else if 0 < l then 0 else 1 / 2

/-- Definitional expansion of `signIndicatorPlus`. -/
theorem signIndicatorPlus_def (l : ℝ) :
    signIndicatorPlus l = if 0 < l then 1 else if l < 0 then 0 else 1 / 2 := by rfl

/-- Definitional expansion of `signIndicatorMinus`. -/
theorem signIndicatorMinus_def (l : ℝ) :
    signIndicatorMinus l = if l < 0 then 1 else if 0 < l then 0 else 1 / 2 := by rfl

/-- Positive branch of `signIndicatorPlus`. -/
@[simp, grind =] theorem signIndicatorPlus_of_pos {l : ℝ} (h : 0 < l) :
    signIndicatorPlus l = 1 := by
  rw [signIndicatorPlus_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

/-- Negative branch of `signIndicatorPlus`. -/
@[simp, grind =] theorem signIndicatorPlus_of_neg {l : ℝ} (h : l < 0) :
    signIndicatorPlus l = 0 := by
  rw [signIndicatorPlus_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp (not_lt.mpr h.le)),
    ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

/-- Sonic value of `signIndicatorPlus`. -/
@[simp, grind =] theorem signIndicatorPlus_zero : signIndicatorPlus 0 = 1 / 2 := by
  rw [signIndicatorPlus_def]; norm_num

/-- Negative branch of `signIndicatorMinus`. -/
@[simp, grind =] theorem signIndicatorMinus_of_neg {l : ℝ} (h : l < 0) :
    signIndicatorMinus l = 1 := by
  rw [signIndicatorMinus_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

/-- Positive branch of `signIndicatorMinus`. -/
@[simp, grind =] theorem signIndicatorMinus_of_pos {l : ℝ} (h : 0 < l) :
    signIndicatorMinus l = 0 := by
  rw [signIndicatorMinus_def, ite_eq_right_iff.mpr (fun hn ↦ absurd hn (not_lt.mpr h.le)),
    ite_eq_left_iff.mpr (fun hp ↦ absurd h hp)]

/-- Sonic value of `signIndicatorMinus`. -/
@[simp, grind =] theorem signIndicatorMinus_zero : signIndicatorMinus 0 = 1 / 2 := by
  rw [signIndicatorMinus_def]; norm_num

/-- For nonzero eigenvalues, `signIndicatorPlus l` agrees with `max l 0 / l`. -/
theorem signIndicatorPlus_eq_posPart_div {l : ℝ} (hl : l ≠ 0) :
    signIndicatorPlus l = max l 0 / l := by
  rcases lt_or_gt_of_ne hl with h | h
  · rw [signIndicatorPlus_of_neg h, max_eq_right h.le, zero_div]
  · rw [signIndicatorPlus_of_pos h, max_eq_left h.le, div_self h.ne']

/-- For nonzero eigenvalues, `signIndicatorMinus l` agrees with `min l 0 / l`. -/
theorem signIndicatorMinus_eq_negPart_div {l : ℝ} (hl : l ≠ 0) :
    signIndicatorMinus l = min l 0 / l := by
  rcases lt_or_gt_of_ne hl with h | h
  · rw [signIndicatorMinus_of_neg h, min_eq_left h.le, div_self h.ne]
  · rw [signIndicatorMinus_of_pos h, min_eq_right h.le, zero_div]

/-- Partition of unity `signIndicatorPlus l + signIndicatorMinus l = 1` for all `l : ℝ`,
including the sonic point `l = 0`. -/
@[simp, grind =] theorem signIndicatorPlus_add_signIndicatorMinus (l : ℝ) :
    signIndicatorPlus l + signIndicatorMinus l = 1 := by
  rcases lt_trichotomy l 0 with h | rfl | h
  · simp [h]
  · norm_num
  · simp [h]

/-- Multiplying `signIndicatorPlus l` by `l` recovers the positive part `max l 0` for all
`l : ℝ`. -/
@[simp, grind =] theorem signIndicatorPlus_mul_self (l : ℝ) :
    signIndicatorPlus l * l = max l 0 := by
  rcases lt_trichotomy l 0 with h | rfl | h
  · simp [h, max_eq_right h.le]
  · simp
  · simp [h, max_eq_left h.le]

/-- Multiplying `signIndicatorMinus l` by `l` recovers the negative part `min l 0` for all
`l : ℝ`. -/
@[simp, grind =] theorem signIndicatorMinus_mul_self (l : ℝ) :
    signIndicatorMinus l * l = min l 0 := by
  rcases lt_trichotomy l 0 with h | rfl | h
  · simp [h, min_eq_left h.le]
  · simp
  · simp [h, min_eq_right h.le]

/-- Positive Jacobian sign matrix `J̃⁺(V) = Υ * diag(s⁺(u - c), s⁺(u + c)) * Υ⁻¹` selecting
right-going characteristic waves. -/
def jacobianSignPlus (tl : TubeLaw) (K A₀ A u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  primEigenvectorMatrix tl K A₀ A *
    Matrix.diagonal
      ![signIndicatorPlus (eigenvalueMinus tl K A₀ A u),
        signIndicatorPlus (eigenvaluePlus tl K A₀ A u)] *
    primEigenvectorMatrixInv tl K A₀ A

/-- Negative Jacobian sign matrix `J̃⁻(V) = Υ * diag(s⁻(u - c), s⁻(u + c)) * Υ⁻¹` selecting
left-going characteristic waves. -/
def jacobianSignMinus (tl : TubeLaw) (K A₀ A u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  primEigenvectorMatrix tl K A₀ A *
    Matrix.diagonal
      ![signIndicatorMinus (eigenvalueMinus tl K A₀ A u),
        signIndicatorMinus (eigenvaluePlus tl K A₀ A u)] *
    primEigenvectorMatrixInv tl K A₀ A

/-- Definitional expansion of `jacobianSignPlus`. -/
theorem jacobianSignPlus_def (tl : TubeLaw) (K A₀ A u : ℝ) :
    jacobianSignPlus tl K A₀ A u =
      primEigenvectorMatrix tl K A₀ A *
        Matrix.diagonal
          ![signIndicatorPlus (eigenvalueMinus tl K A₀ A u),
            signIndicatorPlus (eigenvaluePlus tl K A₀ A u)] *
        primEigenvectorMatrixInv tl K A₀ A := by rfl

/-- Definitional expansion of `jacobianSignMinus`. -/
theorem jacobianSignMinus_def (tl : TubeLaw) (K A₀ A u : ℝ) :
    jacobianSignMinus tl K A₀ A u =
      primEigenvectorMatrix tl K A₀ A *
        Matrix.diagonal
          ![signIndicatorMinus (eigenvalueMinus tl K A₀ A u),
            signIndicatorMinus (eigenvaluePlus tl K A₀ A u)] *
        primEigenvectorMatrixInv tl K A₀ A := by rfl

/-- Exact partition of unity `J̃⁺ + J̃⁻ = 1` across all flow regimes including sonic points. -/
theorem jacobianSignPlus_add_jacobianSignMinus (tl : TubeLaw) {K A₀ A : ℝ} (u : ℝ)
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    jacobianSignPlus tl K A₀ A u + jacobianSignMinus tl K A₀ A u = 1 := by
  rw [jacobianSignPlus_def, jacobianSignMinus_def, ← add_mul, ← mul_add]
  have hdiag :
      Matrix.diagonal
          ![signIndicatorPlus (eigenvalueMinus tl K A₀ A u),
            signIndicatorPlus (eigenvaluePlus tl K A₀ A u)] +
        Matrix.diagonal
          ![signIndicatorMinus (eigenvalueMinus tl K A₀ A u),
            signIndicatorMinus (eigenvaluePlus tl K A₀ A u)] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, mul_one, primEigenvectorMatrix_mul_inv tl hK hA₀ hA]

/-- Commutative partition of unity `J̃⁻ + J̃⁺ = 1`. -/
theorem jacobianSignMinus_add_jacobianSignPlus (tl : TubeLaw) {K A₀ A : ℝ} (u : ℝ)
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    jacobianSignMinus tl K A₀ A u + jacobianSignPlus tl K A₀ A u = 1 := by
  rw [add_comm, jacobianSignPlus_add_jacobianSignMinus tl u hK hA₀ hA]

/-- Positive flux-splitting identity
`J̃⁺ * J_V = Υ * diag(max(u - c, 0), max(u + c, 0)) * Υ⁻¹`. -/
theorem jacobianSignPlus_mul_primJacobian (tl : TubeLaw) {K A₀ A : ℝ} (u : ℝ)
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    jacobianSignPlus tl K A₀ A u * primJacobian tl K A₀ A u =
      primEigenvectorMatrix tl K A₀ A *
        Matrix.diagonal
          ![max (eigenvalueMinus tl K A₀ A u) 0, max (eigenvaluePlus tl K A₀ A u) 0] *
        primEigenvectorMatrixInv tl K A₀ A := by
  rw [jacobianSignPlus_def, primJacobian_eq_conj_diag tl u hK hA₀ hA,
    conj_diag_mul tl hK hA₀ hA, signIndicatorPlus_mul_self, signIndicatorPlus_mul_self]

/-- Negative flux-splitting identity
`J̃⁻ * J_V = Υ * diag(min(u - c, 0), min(u + c, 0)) * Υ⁻¹`. -/
theorem jacobianSignMinus_mul_primJacobian (tl : TubeLaw) {K A₀ A : ℝ} (u : ℝ)
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    jacobianSignMinus tl K A₀ A u * primJacobian tl K A₀ A u =
      primEigenvectorMatrix tl K A₀ A *
        Matrix.diagonal
          ![min (eigenvalueMinus tl K A₀ A u) 0, min (eigenvaluePlus tl K A₀ A u) 0] *
        primEigenvectorMatrixInv tl K A₀ A := by
  rw [jacobianSignMinus_def, primJacobian_eq_conj_diag tl u hK hA₀ hA,
    conj_diag_mul tl hK hA₀ hA, signIndicatorMinus_mul_self, signIndicatorMinus_mul_self]

/-- For right-going supercritical flow `c < u`, all waves travel right:
`J̃⁺ = 1` and `J̃⁻ = 0`. -/
theorem jacobianSignPlus_eq_one_of_supercritical_pos (tl : TubeLaw) {K A₀ A u : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) (hsup : waveSpeed tl K A₀ A < u) :
    jacobianSignPlus tl K A₀ A u = 1 ∧ jacobianSignMinus tl K A₀ A u = 0 := by
  have hc : 0 < waveSpeed tl K A₀ A := waveSpeed_pos tl hK hA₀ hA
  have h1 : 0 < eigenvalueMinus tl K A₀ A u := by rw [eigenvalueMinus_def]; linarith
  have h2 : 0 < eigenvaluePlus tl K A₀ A u := by rw [eigenvaluePlus_def]; linarith
  constructor
  · rw [jacobianSignPlus_def, signIndicatorPlus_of_pos h1, signIndicatorPlus_of_pos h2]
    have hdiag : Matrix.diagonal ![(1 : ℝ), 1] = 1 := by
      rw [← Matrix.diagonal_one]; congr 1; ext i; fin_cases i <;> rfl
    rw [hdiag, mul_one, primEigenvectorMatrix_mul_inv tl hK hA₀ hA]
  · rw [jacobianSignMinus_def, signIndicatorMinus_of_pos h1, signIndicatorMinus_of_pos h2]
    have hdiag : Matrix.diagonal ![(0 : ℝ), 0] = 0 := by
      rw [← Matrix.diagonal_zero]; congr 1; ext i; fin_cases i <;> rfl
    rw [hdiag, mul_zero, zero_mul]

/-- For left-going supercritical flow `u < -c`, all waves travel left: `J̃⁺ = 0` and `J̃⁻ = 1`. -/
theorem jacobianSignMinus_eq_one_of_supercritical_neg (tl : TubeLaw) {K A₀ A u : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) (hsup : u < -waveSpeed tl K A₀ A) :
    jacobianSignPlus tl K A₀ A u = 0 ∧ jacobianSignMinus tl K A₀ A u = 1 := by
  have hc : 0 < waveSpeed tl K A₀ A := waveSpeed_pos tl hK hA₀ hA
  have h1 : eigenvalueMinus tl K A₀ A u < 0 := by rw [eigenvalueMinus_def]; linarith
  have h2 : eigenvaluePlus tl K A₀ A u < 0 := by rw [eigenvaluePlus_def]; linarith
  constructor
  · rw [jacobianSignPlus_def, signIndicatorPlus_of_neg h1, signIndicatorPlus_of_neg h2]
    have hdiag : Matrix.diagonal ![(0 : ℝ), 0] = 0 := by
      rw [← Matrix.diagonal_zero]; congr 1; ext i; fin_cases i <;> rfl
    rw [hdiag, mul_zero, zero_mul]
  · rw [jacobianSignMinus_def, signIndicatorMinus_of_neg h1, signIndicatorMinus_of_neg h2]
    have hdiag : Matrix.diagonal ![(1 : ℝ), 1] = 1 := by
      rw [← Matrix.diagonal_one]; congr 1; ext i; fin_cases i <;> rfl
    rw [hdiag, mul_one, primEigenvectorMatrix_mul_inv tl hK hA₀ hA]

/-- Subcriticality `S_h < 1` is equivalent to `|u| < c` for positive parameters and area. -/
theorem isSubcritical_iff_abs_lt (tl : TubeLaw) {K A₀ A : ℝ} (u : ℝ)
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    IsSubcritical tl K A₀ A u ↔ |u| < waveSpeed tl K A₀ A := by
  rw [isSubcritical_iff, shapiroNumber_def, div_lt_one (waveSpeed_pos tl hK hA₀ hA)]

/-- Closed form of `J̃⁺` in the subcritical regime `|u| < c`. -/
theorem jacobianSignPlus_of_subcritical (tl : TubeLaw) {K A₀ A u : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) (hsub : |u| < waveSpeed tl K A₀ A) :
    jacobianSignPlus tl K A₀ A u =
      (1 / 2 : ℝ) • Matrix.of
        ![![1, primEigenvectorRatio tl K A₀ A],
          ![1 / primEigenvectorRatio tl K A₀ A, 1]] := by
  have hub := abs_lt.mp hsub
  have h1 : eigenvalueMinus tl K A₀ A u < 0 := by rw [eigenvalueMinus_def]; linarith
  have h2 : 0 < eigenvaluePlus tl K A₀ A u := by rw [eigenvaluePlus_def]; linarith
  rw [jacobianSignPlus_def, signIndicatorPlus_of_neg h1, signIndicatorPlus_of_pos h2,
    primEigenvectorMatrix_mul_diagonal_mul_inv tl hK hA₀ hA]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Closed form of `J̃⁻` in the subcritical regime `|u| < c`. -/
theorem jacobianSignMinus_of_subcritical (tl : TubeLaw) {K A₀ A u : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) (hsub : |u| < waveSpeed tl K A₀ A) :
    jacobianSignMinus tl K A₀ A u =
      (1 / 2 : ℝ) • Matrix.of
        ![![1, -primEigenvectorRatio tl K A₀ A],
          ![-(1 / primEigenvectorRatio tl K A₀ A), 1]] := by
  have hub := abs_lt.mp hsub
  have h1 : eigenvalueMinus tl K A₀ A u < 0 := by rw [eigenvalueMinus_def]; linarith
  have h2 : 0 < eigenvaluePlus tl K A₀ A u := by rw [eigenvaluePlus_def]; linarith
  rw [jacobianSignMinus_def, signIndicatorMinus_of_neg h1, signIndicatorMinus_of_pos h2,
    primEigenvectorMatrix_mul_diagonal_mul_inv tl hK hA₀ hA]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-! ## Biased Interface Derivatives, Fluctuations, and Point-Value Semi-Discrete RHS -/

/-- Left-biased Gauss–Lobatto interface derivative evaluated at `x_{j+1/2}` from cell `K_j`. -/
def leftBiasedEquilDiff (dx : ℝ) (r : ℕ) (eLeft : Fin (r + 1) → Fin 2 → ℝ) : Fin 2 → ℝ :=
  leftBiasedGLLDiff dx r eLeft

/-- Right-biased Gauss–Lobatto interface derivative evaluated at `x_{j+1/2}` from cell
`K_{j+1}`. -/
def rightBiasedEquilDiff (dx : ℝ) (r : ℕ) (eRight : Fin (r + 1) → Fin 2 → ℝ) : Fin 2 → ℝ :=
  rightBiasedGLLDiff dx r eRight

/-- Definitional expansion of `leftBiasedEquilDiff`. -/
theorem leftBiasedEquilDiff_def (dx : ℝ) (r : ℕ) (eLeft : Fin (r + 1) → Fin 2 → ℝ) :
    leftBiasedEquilDiff dx r eLeft = leftBiasedGLLDiff dx r eLeft := by rfl

/-- Definitional expansion of `rightBiasedEquilDiff`. -/
theorem rightBiasedEquilDiff_def (dx : ℝ) (r : ℕ) (eRight : Fin (r + 1) → Fin 2 → ℝ) :
    rightBiasedEquilDiff dx r eRight = rightBiasedGLLDiff dx r eRight := by rfl

/-- Componentwise evaluation of `leftBiasedEquilDiff`. -/
theorem leftBiasedEquilDiff_apply (dx : ℝ) (r : ℕ) (eLeft : Fin (r + 1) → Fin 2 → ℝ) (i : Fin 2) :
    leftBiasedEquilDiff dx r eLeft i = leftBiasedGLLDiff dx r (fun k ↦ eLeft k i) := by
  rw [leftBiasedEquilDiff_def, leftBiasedGLLDiff_def, leftBiasedGLLDiff_def]
  simp [Finset.sum_apply]

/-- Componentwise evaluation of `rightBiasedEquilDiff`. -/
theorem rightBiasedEquilDiff_apply (dx : ℝ) (r : ℕ) (eRight : Fin (r + 1) → Fin 2 → ℝ)
    (i : Fin 2) :
    rightBiasedEquilDiff dx r eRight i = rightBiasedGLLDiff dx r (fun k ↦ eRight k i) := by
  rw [rightBiasedEquilDiff_def, rightBiasedGLLDiff_def, rightBiasedGLLDiff_def]
  simp [Finset.sum_apply]

/-- `leftBiasedEquilDiff` vanishes on constant equilibrium nodal data. -/
@[simp] theorem leftBiasedEquilDiff_const (dx : ℝ) (r : ℕ) (c : Fin 2 → ℝ) :
    leftBiasedEquilDiff dx r (fun _ ↦ c) = 0 := by
  rw [leftBiasedEquilDiff_def, leftBiasedGLLDiff_const]

/-- `rightBiasedEquilDiff` vanishes on constant equilibrium nodal data. -/
@[simp] theorem rightBiasedEquilDiff_const (dx : ℝ) (r : ℕ) (c : Fin 2 → ℝ) :
    rightBiasedEquilDiff dx r (fun _ ↦ c) = 0 := by
  rw [rightBiasedEquilDiff_def, rightBiasedGLLDiff_const]

/-- `leftBiasedEquilDiff` equals the exact derivative of `equilInterpolant` at the right cell
interface `x_{j+1/2}`. -/
theorem hasDerivAt_equilInterpolant_rightEdge {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) (r : ℕ)
    (eLeft : Fin (r + 1) → Fin 2 → ℝ) :
    HasDerivAt (equilInterpolant dx j r eLeft) (leftBiasedEquilDiff dx r eLeft)
      (cellRightEdge dx j) := by
  rw [hasDerivAt_pi]
  intro i
  convert hasDerivAt_cellGLLReconstruct_rightEdge hdx j r (fun k ↦ eLeft k i) using 1
  · funext x
    rw [equilInterpolant_def, cellGLLReconstruct_def, cellGLLReconstruct_def,
      symmGLLReconstruct_def, symmGLLReconstruct_def]
    simp [Finset.sum_apply]
  · exact leftBiasedEquilDiff_apply dx r eLeft i

/-- `rightBiasedEquilDiff` equals the exact derivative of the right-cell `equilInterpolant` at
the shared interface `x_{j+1/2}`. -/
theorem hasDerivAt_equilInterpolant_succ_leftEdge {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) (r : ℕ)
    (eRight : Fin (r + 1) → Fin 2 → ℝ) :
    HasDerivAt (equilInterpolant dx (j + 1) r eRight) (rightBiasedEquilDiff dx r eRight)
      (cellRightEdge dx j) := by
  rw [hasDerivAt_pi]
  intro i
  convert hasDerivAt_cellGLLReconstruct_succ_leftEdge hdx j r (fun k ↦ eRight k i) using 1
  · funext x
    rw [equilInterpolant_def, cellGLLReconstruct_def, cellGLLReconstruct_def,
      symmGLLReconstruct_def, symmGLLReconstruct_def]
    simp [Finset.sum_apply]
  · exact rightBiasedEquilDiff_apply dx r eRight i

/-- Explicit left-biased third-order (`r = 2`) equilibrium derivative stencil. -/
theorem leftBiasedEquilDiff_two (dx : ℝ) (e : Fin 3 → Fin 2 → ℝ) :
    leftBiasedEquilDiff dx 2 e = dx⁻¹ • (e 0 - (4 : ℝ) • e 1 + (3 : ℝ) • e 2) := by
  rw [leftBiasedEquilDiff_def, leftBiasedGLLDiff_two]

/-- Explicit right-biased third-order (`r = 2`) equilibrium derivative stencil. -/
theorem rightBiasedEquilDiff_two (dx : ℝ) (e : Fin 3 → Fin 2 → ℝ) :
    rightBiasedEquilDiff dx 2 e = dx⁻¹ • (-(3 : ℝ) • e 0 + (4 : ℝ) • e 1 - e 2) := by
  rw [rightBiasedEquilDiff_def, rightBiasedGLLDiff_two]

/-- Explicit left-biased fourth-order (`r = 3`) equilibrium derivative stencil. -/
theorem leftBiasedEquilDiff_three (dx : ℝ) (e : Fin 4 → Fin 2 → ℝ) :
    leftBiasedEquilDiff dx 3 e =
      dx⁻¹ • (-e 0 + gllDiff4Coeff1 • e 1 - gllDiff4Coeff2 • e 2 + (6 : ℝ) • e 3) := by
  rw [leftBiasedEquilDiff_def, leftBiasedGLLDiff_three]

/-- Explicit right-biased fourth-order (`r = 3`) equilibrium derivative stencil. -/
theorem rightBiasedEquilDiff_three (dx : ℝ) (e : Fin 4 → Fin 2 → ℝ) :
    rightBiasedEquilDiff dx 3 e =
      dx⁻¹ • (-(6 : ℝ) • e 0 + gllDiff4Coeff2 • e 1 - gllDiff4Coeff1 • e 2 + e 3) := by
  rw [rightBiasedEquilDiff_def, rightBiasedGLLDiff_three]

/-- Explicit left-biased fifth-order (`r = 4`) equilibrium derivative stencil. -/
theorem leftBiasedEquilDiff_four (dx : ℝ) (e : Fin 5 → Fin 2 → ℝ) :
    leftBiasedEquilDiff dx 4 e =
      dx⁻¹ • (e 0 + gllDiff5Coeff3 • e 1 + (16 / 3 : ℝ) • e 2 - gllDiff5Coeff4 • e 3 +
        (10 : ℝ) • e 4) := by
  rw [leftBiasedEquilDiff_def, leftBiasedGLLDiff_four]

/-- Explicit right-biased fifth-order (`r = 4`) equilibrium derivative stencil. -/
theorem rightBiasedEquilDiff_four (dx : ℝ) (e : Fin 5 → Fin 2 → ℝ) :
    rightBiasedEquilDiff dx 4 e =
      dx⁻¹ • (-(10 : ℝ) • e 0 + gllDiff5Coeff4 • e 1 - (16 / 3 : ℝ) • e 2 -
        gllDiff5Coeff3 • e 3 - e 4) := by
  rw [rightBiasedEquilDiff_def, rightBiasedGLLDiff_four]

/-- Right-going upwind fluctuation `J̃⁺(V_{j+1/2}) δ⁺_{j+1/2} E` entering interface `x_{j+1/2}`
from cell `K_j`. -/
def rightGoingFluct (tl : TubeLaw) (dx : ℝ) (r : ℕ) (K A₀ A u : ℝ)
    (eLeft : Fin (r + 1) → Fin 2 → ℝ) : Fin 2 → ℝ :=
  (jacobianSignPlus tl K A₀ A u).mulVec (leftBiasedEquilDiff dx r eLeft)

/-- Left-going upwind fluctuation `J̃⁻(V_{j+1/2}) δ⁻_{j+1/2} E` entering interface `x_{j+1/2}`
from cell `K_{j+1}`. -/
def leftGoingFluct (tl : TubeLaw) (dx : ℝ) (r : ℕ) (K A₀ A u : ℝ)
    (eRight : Fin (r + 1) → Fin 2 → ℝ) : Fin 2 → ℝ :=
  (jacobianSignMinus tl K A₀ A u).mulVec (rightBiasedEquilDiff dx r eRight)

/-- Semi-discrete point-value update right-hand side `-(Φ⃖_{j+1}^V + Φ⃗_j^V)` at interface
`x_{j+1/2}`. -/
def pointValueRHS (tl : TubeLaw) (dx : ℝ) (r : ℕ) (K A₀ A u : ℝ)
    (eLeft eRight : Fin (r + 1) → Fin 2 → ℝ) : Fin 2 → ℝ :=
  -(leftGoingFluct tl dx r K A₀ A u eRight + rightGoingFluct tl dx r K A₀ A u eLeft)

/-- Definitional expansion of `rightGoingFluct`. -/
theorem rightGoingFluct_def (tl : TubeLaw) (dx : ℝ) (r : ℕ) (K A₀ A u : ℝ)
    (eLeft : Fin (r + 1) → Fin 2 → ℝ) :
    rightGoingFluct tl dx r K A₀ A u eLeft =
      (jacobianSignPlus tl K A₀ A u).mulVec (leftBiasedEquilDiff dx r eLeft) := by rfl

/-- Definitional expansion of `leftGoingFluct`. -/
theorem leftGoingFluct_def (tl : TubeLaw) (dx : ℝ) (r : ℕ) (K A₀ A u : ℝ)
    (eRight : Fin (r + 1) → Fin 2 → ℝ) :
    leftGoingFluct tl dx r K A₀ A u eRight =
      (jacobianSignMinus tl K A₀ A u).mulVec (rightBiasedEquilDiff dx r eRight) := by rfl

/-- Definitional expansion of `pointValueRHS`. -/
theorem pointValueRHS_def (tl : TubeLaw) (dx : ℝ) (r : ℕ) (K A₀ A u : ℝ)
    (eLeft eRight : Fin (r + 1) → Fin 2 → ℝ) :
    pointValueRHS tl dx r K A₀ A u eLeft eRight =
      -(leftGoingFluct tl dx r K A₀ A u eRight + rightGoingFluct tl dx r K A₀ A u eLeft) := by rfl

/-- The right-going fluctuation vanishes identically on constant left-cell equilibrium states. -/
@[simp] theorem rightGoingFluct_const (tl : TubeLaw) (dx : ℝ) (r : ℕ) (K A₀ A u : ℝ)
    (c : Fin 2 → ℝ) :
    rightGoingFluct tl dx r K A₀ A u (fun _ ↦ c) = 0 := by
  rw [rightGoingFluct_def, leftBiasedEquilDiff_const, Matrix.mulVec_zero]

/-- The left-going fluctuation vanishes identically on constant right-cell equilibrium states. -/
@[simp] theorem leftGoingFluct_const (tl : TubeLaw) (dx : ℝ) (r : ℕ) (K A₀ A u : ℝ)
    (c : Fin 2 → ℝ) :
    leftGoingFluct tl dx r K A₀ A u (fun _ ↦ c) = 0 := by
  rw [leftGoingFluct_def, rightBiasedEquilDiff_const, Matrix.mulVec_zero]

/-- Well-balanced vanishing of the point-value update on cellwise constant equilibrium states. -/
@[simp] theorem pointValueRHS_const (tl : TubeLaw) (dx : ℝ) (r : ℕ) (K A₀ A u : ℝ)
    (cL cR : Fin 2 → ℝ) :
    pointValueRHS tl dx r K A₀ A u (fun _ ↦ cL) (fun _ ↦ cR) = 0 := by
  rw [pointValueRHS_def, leftGoingFluct_const, rightGoingFluct_const, add_zero, neg_zero]

/-- Exact derivative recovery of the fluctuation sum `Φ⃖_{j+1}^V + Φ⃗_j^V` on any degree-`≤ r`
polynomial equilibrium profile. -/
theorem fluct_sum_eval_poly (tl : TubeLaw) {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) {r : ℕ}
    {K A₀ A : ℝ} (u : ℝ) (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A)
    {p : Fin 2 → ℝ[X]} (hp : ∀ i, (p i).natDegree ≤ r) :
    leftGoingFluct tl dx r K A₀ A u (fun k i ↦ (p i).eval (cellGLLNode dx (j + 1) r k)) +
      rightGoingFluct tl dx r K A₀ A u (fun k i ↦ (p i).eval (cellGLLNode dx j r k)) =
      fun i ↦ (p i).derivative.eval (cellRightEdge dx j) := by
  have hL : leftBiasedEquilDiff dx r (fun k i ↦ (p i).eval (cellGLLNode dx j r k)) =
      fun i ↦ (p i).derivative.eval (cellRightEdge dx j) := by
    ext i
    rw [leftBiasedEquilDiff_apply, leftBiasedGLLDiff_eval_poly hdx j (hp i)]
  have hR : rightBiasedEquilDiff dx r (fun k i ↦ (p i).eval (cellGLLNode dx (j + 1) r k)) =
      fun i ↦ (p i).derivative.eval (cellRightEdge dx j) := by
    ext i
    rw [rightBiasedEquilDiff_apply, rightBiasedGLLDiff_eval_poly hdx j (hp i)]
  rw [leftGoingFluct_def, rightGoingFluct_def, hL, hR, ← Matrix.add_mulVec,
    jacobianSignMinus_add_jacobianSignPlus tl u hK hA₀ hA, Matrix.one_mulVec]

/-- Exact recovery of `-∂_x E` by `pointValueRHS` on any degree-`≤ r` polynomial equilibrium
profile. -/
theorem pointValueRHS_eval_poly (tl : TubeLaw) {dx : ℝ} (hdx : dx ≠ 0) (j : ℤ) {r : ℕ}
    {K A₀ A : ℝ} (u : ℝ) (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A)
    {p : Fin 2 → ℝ[X]} (hp : ∀ i, (p i).natDegree ≤ r) :
    pointValueRHS tl dx r K A₀ A u
        (fun k i ↦ (p i).eval (cellGLLNode dx j r k))
        (fun k i ↦ (p i).eval (cellGLLNode dx (j + 1) r k)) =
      -fun i ↦ (p i).derivative.eval (cellRightEdge dx j) := by
  rw [pointValueRHS_def, fluct_sum_eval_poly tl hdx j u hK hA₀ hA hp]

private theorem sum_abs_derivative_symmGLLBasis_neg_half {r : ℕ} (hr : 1 ≤ r) :
    ∑ k : Fin (r + 1), |(symmGLLBasis r k).derivative.eval (-1 / 2)| =
      ∑ k : Fin (r + 1), |(symmGLLBasis r k).derivative.eval (1 / 2)| := by
  have hperm := Equiv.sum_comp (Fin.revPerm (n := r + 1))
    (fun k : Fin (r + 1) ↦ |(symmGLLBasis r k).derivative.eval (-1 / 2)|)
  rw [← hperm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrev := eval_derivative_symmGLLBasis_rev hr k (1 / 2)
  simpa only [Fin.revPerm_apply, neg_div, abs_neg] using congrArg abs hrev

/-- Quantitative `O(Δx^r)` consistency of the upwind fluctuation sum `Φ⃖_{j+1}^V + Φ⃗_j^V`
approximating `∂_x E(x_{j+1/2})` for smooth equilibrium profiles `E : ℝ → Fin 2 → ℝ`. -/
theorem abs_fluct_sum_sub_deriv_le (tl : TubeLaw) {r : ℕ} (hr : 1 ≤ r)
    {dx M K A₀ A : ℝ} (u : ℝ) (hdx : 0 < dx) (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A)
    (j : ℤ) {E : ℝ → Fin 2 → ℝ}
    (hEL : ∀ m : Fin 2, ContDiffOn ℝ (r + 1) (fun x ↦ E x m)
      (Set.Icc (cellLeftEdge dx j) (cellRightEdge dx j)))
    (hER : ∀ m : Fin 2, ContDiffOn ℝ (r + 1) (fun x ↦ E x m)
      (Set.Icc (cellLeftEdge dx (j + 1)) (cellRightEdge dx (j + 1))))
    (hdE : ∀ m : Fin 2, DifferentiableAt ℝ (fun x ↦ E x m) (cellRightEdge dx j))
    (hML : ∀ m : Fin 2, ∀ x ∈ Set.Icc (cellLeftEdge dx j) (cellRightEdge dx j),
      |iteratedDerivWithin (r + 1) (fun y ↦ E y m)
        (Set.Icc (cellLeftEdge dx j) (cellRightEdge dx j)) x| ≤ M)
    (hMR : ∀ m : Fin 2, ∀ x ∈ Set.Icc (cellLeftEdge dx (j + 1)) (cellRightEdge dx (j + 1)),
      |iteratedDerivWithin (r + 1) (fun y ↦ E y m)
        (Set.Icc (cellLeftEdge dx (j + 1)) (cellRightEdge dx (j + 1))) x| ≤ M)
    (i : Fin 2) :
    |(leftGoingFluct tl dx r K A₀ A u (fun k ↦ E (cellGLLNode dx (j + 1) r k)) +
        rightGoingFluct tl dx r K A₀ A u (fun k ↦ E (cellGLLNode dx j r k))) i -
      deriv (fun x ↦ E x i) (cellRightEdge dx j)| ≤
      (∑ m : Fin 2,
          (|jacobianSignMinus tl K A₀ A u i m| + |jacobianSignPlus tl K A₀ A u i m|)) *
        ((∑ k : Fin (r + 1), |(symmGLLBasis r k).derivative.eval (1 / 2)|) * M /
          ((r + 1).factorial : ℝ) * dx ^ r) := by
  set d : Fin 2 → ℝ := fun m ↦ deriv (fun x ↦ E x m) (cellRightEdge dx j)
  set δL : Fin 2 → ℝ := leftBiasedEquilDiff dx r (fun k ↦ E (cellGLLNode dx j r k))
  set δR : Fin 2 → ℝ := rightBiasedEquilDiff dx r (fun k ↦ E (cellGLLNode dx (j + 1) r k))
  set B : ℝ := (∑ k : Fin (r + 1), |(symmGLLBasis r k).derivative.eval (1 / 2)|) * M /
    ((r + 1).factorial : ℝ) * dx ^ r
  have hsplit :
      (leftGoingFluct tl dx r K A₀ A u (fun k ↦ E (cellGLLNode dx (j + 1) r k)) +
        rightGoingFluct tl dx r K A₀ A u (fun k ↦ E (cellGLLNode dx j r k))) - d =
      (jacobianSignMinus tl K A₀ A u).mulVec (δR - d) +
        (jacobianSignPlus tl K A₀ A u).mulVec (δL - d) := by
    have hd : d = (jacobianSignMinus tl K A₀ A u).mulVec d +
        (jacobianSignPlus tl K A₀ A u).mulVec d := by
      rw [← Matrix.add_mulVec, jacobianSignMinus_add_jacobianSignPlus tl u hK hA₀ hA,
        Matrix.one_mulVec]
    rw [leftGoingFluct_def, rightGoingFluct_def, Matrix.mulVec_sub, Matrix.mulVec_sub]
    conv_lhs => rw [hd]
    abel
  have hboundL : ∀ m : Fin 2, |δL m - d m| ≤ B := fun m ↦ by
    simpa only [δL, d, B, leftBiasedEquilDiff_apply] using
      abs_leftBiasedGLLDiff_sub_deriv_le hr hdx j (hEL m) (hdE m) (hML m)
  have hboundR : ∀ m : Fin 2, |δR m - d m| ≤ B := fun m ↦ by
    have h := abs_rightBiasedGLLDiff_sub_deriv_le hr hdx j (hER m) (hdE m) (hMR m)
    rw [sum_abs_derivative_symmGLLBasis_neg_half hr] at h
    simpa only [δR, d, B, rightBiasedEquilDiff_apply] using h
  have hterm :
      |(leftGoingFluct tl dx r K A₀ A u (fun k ↦ E (cellGLLNode dx (j + 1) r k)) +
          rightGoingFluct tl dx r K A₀ A u (fun k ↦ E (cellGLLNode dx j r k))) i - d i| =
      |((jacobianSignMinus tl K A₀ A u).mulVec (δR - d) +
          (jacobianSignPlus tl K A₀ A u).mulVec (δL - d)) i| := by
    simpa only [Pi.sub_apply] using congrArg (fun v : Fin 2 → ℝ ↦ |v i|) hsplit
  rw [hterm]
  calc
    |((jacobianSignMinus tl K A₀ A u).mulVec (δR - d) +
        (jacobianSignPlus tl K A₀ A u).mulVec (δL - d)) i|
      ≤ |(jacobianSignMinus tl K A₀ A u).mulVec (δR - d) i| +
          |(jacobianSignPlus tl K A₀ A u).mulVec (δL - d) i| := abs_add_le _ _
    _ ≤ (∑ m : Fin 2, |jacobianSignMinus tl K A₀ A u i m * (δR m - d m)|) +
          (∑ m : Fin 2, |jacobianSignPlus tl K A₀ A u i m * (δL m - d m)|) := by
        simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
        gcongr <;> exact Finset.abs_sum_le_sum_abs _ _
    _ = (∑ m : Fin 2, |jacobianSignMinus tl K A₀ A u i m| * |δR m - d m|) +
          (∑ m : Fin 2, |jacobianSignPlus tl K A₀ A u i m| * |δL m - d m|) := by
        simp only [abs_mul]
    _ ≤ (∑ m : Fin 2, |jacobianSignMinus tl K A₀ A u i m| * B) +
          (∑ m : Fin 2, |jacobianSignPlus tl K A₀ A u i m| * B) := by
        gcongr with m _ m _
        · exact hboundR m
        · exact hboundL m
    _ = (∑ m : Fin 2,
          (|jacobianSignMinus tl K A₀ A u i m| + |jacobianSignPlus tl K A₀ A u i m|)) * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ← Finset.sum_add_distrib]

/-- Global `C^{r+1}` specialization of `abs_fluct_sum_sub_deriv_le` on the two-cell stencil
`[x_{j-1/2}, x_{j+3/2}]`. -/
theorem abs_fluct_sum_sub_deriv_le_of_contDiff (tl : TubeLaw) {r : ℕ} (hr : 1 ≤ r)
    {dx M K A₀ A : ℝ} (u : ℝ) (hdx : 0 < dx) (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A)
    (j : ℤ) {E : ℝ → Fin 2 → ℝ}
    (hE : ∀ m : Fin 2, ContDiff ℝ (r + 1) (fun x ↦ E x m))
    (hM : ∀ m : Fin 2, ∀ x ∈ Set.Icc (cellLeftEdge dx j) (cellRightEdge dx (j + 1)),
      |iteratedDeriv (r + 1) (fun y ↦ E y m) x| ≤ M)
    (i : Fin 2) :
    |(leftGoingFluct tl dx r K A₀ A u (fun k ↦ E (cellGLLNode dx (j + 1) r k)) +
        rightGoingFluct tl dx r K A₀ A u (fun k ↦ E (cellGLLNode dx j r k))) i -
      deriv (fun x ↦ E x i) (cellRightEdge dx j)| ≤
      (∑ m : Fin 2,
          (|jacobianSignMinus tl K A₀ A u i m| + |jacobianSignPlus tl K A₀ A u i m|)) *
        ((∑ k : Fin (r + 1), |(symmGLLBasis r k).derivative.eval (1 / 2)|) * M /
          ((r + 1).factorial : ℝ) * dx ^ r) := by
  have hLlt := cellLeftEdge_lt_cellRightEdge hdx j
  have hRlt := cellLeftEdge_lt_cellRightEdge hdx (j + 1)
  have hLR : cellRightEdge dx j = cellLeftEdge dx (j + 1) :=
    cellRightEdge_eq_succ_cellLeftEdge dx j
  have hsubL : Set.Icc (cellLeftEdge dx j) (cellRightEdge dx j) ⊆
      Set.Icc (cellLeftEdge dx j) (cellRightEdge dx (j + 1)) :=
    Set.Icc_subset_Icc_right (hLR ▸ hRlt.le)
  have hsubR : Set.Icc (cellLeftEdge dx (j + 1)) (cellRightEdge dx (j + 1)) ⊆
      Set.Icc (cellLeftEdge dx j) (cellRightEdge dx (j + 1)) :=
    Set.Icc_subset_Icc_left (hLR ▸ hLlt.le)
  refine abs_fluct_sum_sub_deriv_le tl hr u hdx hK hA₀ hA j
    (fun m ↦ (hE m).contDiffOn) (fun m ↦ (hE m).contDiffOn)
    (fun m ↦ ((hE m).differentiable (by norm_cast)).differentiableAt) ?_ ?_ i
  · intro m x hx
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hLlt) (hE m).contDiffAt hx]
    exact hM m x (hsubL hx)
  · intro m x hx
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hRlt) (hE m).contDiffAt hx]
    exact hM m x (hsubR hx)

/-- Quantitative `O(Δx^r)` consistency of the point-value semi-discrete right-hand side
approximating `-∂_x E(x_{j+1/2})`. -/
theorem abs_pointValueRHS_add_deriv_le (tl : TubeLaw) {r : ℕ} (hr : 1 ≤ r)
    {dx M K A₀ A : ℝ} (u : ℝ) (hdx : 0 < dx) (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A)
    (j : ℤ) {E : ℝ → Fin 2 → ℝ}
    (hE : ∀ m : Fin 2, ContDiff ℝ (r + 1) (fun x ↦ E x m))
    (hM : ∀ m : Fin 2, ∀ x ∈ Set.Icc (cellLeftEdge dx j) (cellRightEdge dx (j + 1)),
      |iteratedDeriv (r + 1) (fun y ↦ E y m) x| ≤ M)
    (i : Fin 2) :
    |pointValueRHS tl dx r K A₀ A u
        (fun k ↦ E (cellGLLNode dx j r k))
        (fun k ↦ E (cellGLLNode dx (j + 1) r k)) i +
      deriv (fun x ↦ E x i) (cellRightEdge dx j)| ≤
      (∑ m : Fin 2,
          (|jacobianSignMinus tl K A₀ A u i m| + |jacobianSignPlus tl K A₀ A u i m|)) *
        ((∑ k : Fin (r + 1), |(symmGLLBasis r k).derivative.eval (1 / 2)|) * M /
          ((r + 1).factorial : ℝ) * dx ^ r) := by
  rw [pointValueRHS_def, Pi.neg_apply, neg_add_eq_sub, abs_sub_comm]
  exact abs_fluct_sum_sub_deriv_le_of_contDiff tl hr u hdx hK hA₀ hA j hE hM i

end Papers.arxiv_2404_18124

end

end
