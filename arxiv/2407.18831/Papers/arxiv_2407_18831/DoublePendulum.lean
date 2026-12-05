module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Javier Jiménez López and Víctor José García Garrido, "Learning the Chaotic and Regular Nature of
Trajectories in Hamiltonian Systems with Lagrangian descriptors", arXiv:2407.18831 (2024),
https://arxiv.org/abs/2407.18831. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/
public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Symplectic.Hamiltonian.Stability

/-!
# The Double Pendulum Hamiltonian System

This module formalizes the two-degree-of-freedom dimensionless double pendulum Hamiltonian system
from Appendix A of Javier Jiménez López and Víctor José García Garrido, *Learning the Chaotic
and Regular Nature of Trajectories in Hamiltonian Systems with Lagrangian descriptors*
(`arXiv:2407.18831`, `manuscript.tex`, lines 466–500).

With dimensionless parameters `α = l₁ / l₂ > 0` and `σ = m₁ / m₂ > 0` on the phase space
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` with coordinates `(θ, p)` (`Δθ = θ₁ - θ₀`),
we formalize:

1. **Mass matrix, inverse mass matrix, and matrix calculus**:
   `dpendMassMatrix`, `dpendInvMassMatrix`, `dpendMassDeriv`, `dpendCMatrix`, matrix inversion
   identities, symmetry, strict positive definiteness (`Matrix.PosDef`), uniform quadratic
   coercivity bounds (`dpendInvMassLowerBound`, `dpendInvMassUpperBound`), and the entrywise
   derivative `(M⁻¹)'(x) = C(x) := -M⁻¹(x) (dM/dx) M⁻¹(x)`.
2. **Potential energy surface, Hamiltonian, and repaired Hamilton's equations**:
   `dpendPotential`, `dpendHamiltonian`, `ContDiff ℝ ⊤` smoothness, the repaired Hamiltonian vector
   field `dpendVectorField` matching `TauCeti.stdSymplecticForm.hamiltonianVectorField`, energy
   conservation, Lagrange–Dirichlet Lyapunov stability of the equilibrium `(0, 0)`, complete
   nondegenerate critical-point classification of `dpendPotential` (minimum `(0, 0)`, index-1
   saddles `(0, π)` and `(π, 0)`, index-2 saddle `(π, π)`), and global forward completeness and
   uniqueness on `[0, ∞)`.
3. **Printed sign discrepancy and `9 × 9` parameter grid**:
   `dpendPrintedVectorField` and `erratum_dpend_ham_eqs_printed` demonstrating at the `(0, 0)` grid
   parameter `(α, σ) = (1, 1)` and phase point `(θ, p) = ((0, π / 2), (1, 1))` that the printed
   `[1, -1]` kinetic-gradient sign fails Hamilton's equations and breaks energy conservation
   (`dH(X_printed) = 1 / 2 ≠ 0`), together with the `81`-point parameter grid `dpendParameterGrid`.

## Main declarations

* `dpendMassMatrix`, `dpendInvMassMatrix`, `dpendMassDeriv`,
  `dpendCMatrix`: the mass matrix `M(x)`, inverse `M⁻¹(x)`, derivative `dM/dx`, and
  `C(x) = -M⁻¹(x) (dM/dx) M⁻¹(x)`.
* `dpendMassMatrix_mul_dpendInvMassMatrix`,
  `dpendInvMassMatrix_mul_dpendMassMatrix`, `posDef_dpendMassMatrix`,
  `posDef_dpendInvMassMatrix`, `dpendInvMassLowerBound_mul_norm_sq_le`,
  `dotProduct_mulVec_dpendInvMassMatrix_le`,
  `hasDerivAt_dpendInvMassMatrix_apply`: invertibility, `Matrix.PosDef`, uniform quadratic
  coercivity, and entrywise derivative identity.
* `dpendPotential`, `dpendHamiltonian`, `contDiff_dpendHamiltonian`:
  the potential energy surface and smooth Hamiltonian.
* `dpendVectorField`, `dpendPrintedVectorField`,
  `stdSymplecticForm_hamiltonianVectorField_dpendHamiltonian`:
  the repaired and printed equations of motion and symplectic correspondence.
* `dpendHamiltonian_eq_of_hasDerivWithinAt`,
  `dpend_lagrangeDirichlet_stability`,
  `dpendPotential_criticalPoint_classification`,
  `dpend_existsUnique_globalForward`:
  energy conservation, Lagrange–Dirichlet stability at `(0, 0)`, complete critical-point and Morse
  index classification of `dpendPotential`, and global forward existence and uniqueness on `[0, ∞)`.
* `erratum_dpend_ham_eqs_printed`, `dpendParameterGrid`,
  `dpendParameterGrid_card`, `dpendParameterGrid_pos`:
  formal counterexample to the printed sign in `\label{ham_eqs}` and validation of the `9 × 9`
  parameter grid.

## Source correspondence

* `manuscript.tex` (`arXiv:2407.18831`), Appendix A, lines 466–500:
  - `\label{Ham_dpend}`: `dpendHamiltonian`, `dpendInvMassMatrix`.
  - `\label{pes_dpend}`: `dpendPotential`,
    `dpendPotential_criticalPoint_classification`.
  - `\label{ham_eqs}`: `dpendVectorField`, `dpendPrintedVectorField`,
    `dpendCMatrix`, `stdSymplecticForm_hamiltonianVectorField_dpendHamiltonian`,
    `dpendParameterGrid`.

## Formalization Notes

* In `manuscript.tex` (`arXiv:2407.18831`), `\label{ham_eqs}`
  (lines 489–492) writes `+(sin Δθ / 2) (p^T C(cos Δθ) p) [1, -1]^T` instead of
  `-(sin Δθ / 2) (p^T C(cos Δθ) p) [1, -1]^T = +(sin Δθ / 2) (p^T C(cos Δθ) p) [-1, 1]^T`
  in the momentum equation `dp/dt = -∇_θ H`. `erratum_dpend_ham_eqs_printed` records an
  explicit counterexample at `(α, σ) = (1, 1)`, `θ = (0, π / 2)`, `p = (1, 1)`, where the printed
  field differs from the Hamiltonian vector field and gives `dH(X_printed) = 1 / 2 ≠ 0`.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2407_18831

/-! ### 1. Mass Matrix, Inverse Mass Matrix, and Matrix Calculus -/

/-- The `2 × 2` mass matrix `M(x) = [[α²(1 + σ), α x], [α x, 1]]` of the dimensionless double
pendulum, evaluated at `x = cos (θ₂ - θ₁)` in the kinetic energy. -/
noncomputable def dpendMassMatrix (α σ x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then α ^ 2 * (1 + σ) else α * x)
    else (if j = 0 then α * x else 1)

theorem dpendMassMatrix_def (α σ x : ℝ) :
    dpendMassMatrix α σ x = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then α ^ 2 * (1 + σ) else α * x)
      else (if j = 0 then α * x else 1) := rfl

@[simp, grind =] theorem dpendMassMatrix_apply_zero_zero (α σ x : ℝ) :
    dpendMassMatrix α σ x 0 0 = α ^ 2 * (1 + σ) := by simp [dpendMassMatrix]

@[simp, grind =] theorem dpendMassMatrix_apply_zero_one (α σ x : ℝ) :
    dpendMassMatrix α σ x 0 1 = α * x := by simp [dpendMassMatrix]

@[simp, grind =] theorem dpendMassMatrix_apply_one_zero (α σ x : ℝ) :
    dpendMassMatrix α σ x 1 0 = α * x := by simp [dpendMassMatrix]

@[simp, grind =] theorem dpendMassMatrix_apply_one_one (α σ x : ℝ) :
    dpendMassMatrix α σ x 1 1 = 1 := by simp [dpendMassMatrix]

/-- The mass matrix `dpendMassMatrix α σ x` is symmetric. -/
theorem isSymm_dpendMassMatrix (α σ x : ℝ) : (dpendMassMatrix α σ x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The inverse mass matrix `M⁻¹(x) = (1 + σ - x²)⁻¹ [[1 / α², -x / α], [-x / α, 1 + σ]]`
of the dimensionless double pendulum. -/
noncomputable def dpendInvMassMatrix (α σ x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 + σ - x ^ 2)⁻¹ • Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 / α ^ 2 else -x / α)
    else (if j = 0 then -x / α else 1 + σ)

theorem dpendInvMassMatrix_def (α σ x : ℝ) :
    dpendInvMassMatrix α σ x = (1 + σ - x ^ 2)⁻¹ • Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 / α ^ 2 else -x / α)
      else (if j = 0 then -x / α else 1 + σ) := rfl

@[simp, grind =] theorem dpendInvMassMatrix_apply_zero_zero (α σ x : ℝ) :
    dpendInvMassMatrix α σ x 0 0 = (1 + σ - x ^ 2)⁻¹ * (1 / α ^ 2) := by simp [dpendInvMassMatrix]

@[simp, grind =] theorem dpendInvMassMatrix_apply_zero_one (α σ x : ℝ) :
    dpendInvMassMatrix α σ x 0 1 = (1 + σ - x ^ 2)⁻¹ * (-x / α) := by simp [dpendInvMassMatrix]

@[simp, grind =] theorem dpendInvMassMatrix_apply_one_zero (α σ x : ℝ) :
    dpendInvMassMatrix α σ x 1 0 = (1 + σ - x ^ 2)⁻¹ * (-x / α) := by simp [dpendInvMassMatrix]

@[simp, grind =] theorem dpendInvMassMatrix_apply_one_one (α σ x : ℝ) :
    dpendInvMassMatrix α σ x 1 1 = (1 + σ - x ^ 2)⁻¹ * (1 + σ) := by simp [dpendInvMassMatrix]

/-- The inverse mass matrix `dpendInvMassMatrix α σ x` is symmetric. -/
theorem isSymm_dpendInvMassMatrix (α σ x : ℝ) : (dpendInvMassMatrix α σ x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The constant derivative `dM/dx = [[0, α], [α, 0]]` of `dpendMassMatrix α σ x` with respect
to `x`. -/
def dpendMassDeriv (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else α)
    else (if j = 0 then α else 0)

theorem dpendMassDeriv_def (α : ℝ) :
    dpendMassDeriv α = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else α)
      else (if j = 0 then α else 0) := rfl

@[simp, grind =] theorem dpendMassDeriv_apply_zero_zero (α : ℝ) :
    dpendMassDeriv α 0 0 = 0 := by simp [dpendMassDeriv]

@[simp, grind =] theorem dpendMassDeriv_apply_zero_one (α : ℝ) :
    dpendMassDeriv α 0 1 = α := by simp [dpendMassDeriv]

@[simp, grind =] theorem dpendMassDeriv_apply_one_zero (α : ℝ) :
    dpendMassDeriv α 1 0 = α := by simp [dpendMassDeriv]

@[simp, grind =] theorem dpendMassDeriv_apply_one_one (α : ℝ) :
    dpendMassDeriv α 1 1 = 0 := by simp [dpendMassDeriv]

/-- The matrix `C(x) = -M⁻¹(x) (dM/dx) M⁻¹(x)` appearing in the kinetic-gradient term of
Hamilton's equations. -/
noncomputable def dpendCMatrix (α σ x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -(dpendInvMassMatrix α σ x) * dpendMassDeriv α * dpendInvMassMatrix α σ x

theorem dpendCMatrix_def (α σ x : ℝ) :
    dpendCMatrix α σ x =
      -(dpendInvMassMatrix α σ x) * dpendMassDeriv α * dpendInvMassMatrix α σ x := rfl

/-- The matrix `C(x)` is symmetric. -/
theorem isSymm_dpendCMatrix (α σ x : ℝ) : (dpendCMatrix α σ x).IsSymm := by
  have hM := isSymm_dpendInvMassMatrix α σ x
  have hD : (dpendMassDeriv α).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [dpendCMatrix_def, IsSymm, transpose_mul, transpose_mul, transpose_neg, hM.eq, hD.eq,
    neg_mul, mul_neg, neg_mul, mul_neg, mul_assoc]

/-- For `|x| ≤ 1`, the denominator factor `1 + σ - x²` is at least `σ`. -/
theorem le_one_add_sub_sq {σ x : ℝ} (hx : |x| ≤ 1) : σ ≤ 1 + σ - x ^ 2 := by
  have hx2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).mpr hx
  linarith

/-- For `0 < σ` and `|x| ≤ 1`, the denominator factor `1 + σ - x²` is strictly positive. -/
theorem one_add_sub_sq_pos {σ x : ℝ} (hσ : 0 < σ) (hx : |x| ≤ 1) : 0 < 1 + σ - x ^ 2 :=
  lt_of_lt_of_le hσ (le_one_add_sub_sq hx)

/-- Right inverse identity `M(x) M⁻¹(x) = I` whenever `α ≠ 0` and `1 + σ - x² ≠ 0`. -/
theorem dpendMassMatrix_mul_dpendInvMassMatrix_of_ne {α σ x : ℝ} (hα : α ≠ 0)
    (hΔ : 1 + σ - x ^ 2 ≠ 0) :
    dpendMassMatrix α σ x * dpendInvMassMatrix α σ x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Right inverse identity `M(x) M⁻¹(x) = I` for `0 < α`, `0 < σ`, and `|x| ≤ 1`. -/
theorem dpendMassMatrix_mul_dpendInvMassMatrix {α σ x : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hx : |x| ≤ 1) :
    dpendMassMatrix α σ x * dpendInvMassMatrix α σ x = 1 :=
  dpendMassMatrix_mul_dpendInvMassMatrix_of_ne hα.ne' (one_add_sub_sq_pos hσ hx).ne'

/-- Left inverse identity `M⁻¹(x) M(x) = I` whenever `α ≠ 0` and `1 + σ - x² ≠ 0`. -/
theorem dpendInvMassMatrix_mul_dpendMassMatrix_of_ne {α σ x : ℝ} (hα : α ≠ 0)
    (hΔ : 1 + σ - x ^ 2 ≠ 0) :
    dpendInvMassMatrix α σ x * dpendMassMatrix α σ x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Left inverse identity `M⁻¹(x) M(x) = I` for `0 < α`, `0 < σ`, and `|x| ≤ 1`. -/
theorem dpendInvMassMatrix_mul_dpendMassMatrix {α σ x : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hx : |x| ≤ 1) :
    dpendInvMassMatrix α σ x * dpendMassMatrix α σ x = 1 :=
  dpendInvMassMatrix_mul_dpendMassMatrix_of_ne hα.ne' (one_add_sub_sq_pos hσ hx).ne'

/-- Explicit formula for the matrix inverse `(M(x))⁻¹ = M⁻¹(x)`. -/
theorem dpendInvMassMatrix_eq_inv {α σ x : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hx : |x| ≤ 1) :
    dpendInvMassMatrix α σ x = (dpendMassMatrix α σ x)⁻¹ :=
  Matrix.inv_eq_right_inv (dpendMassMatrix_mul_dpendInvMassMatrix hα hσ hx) |>.symm

/-- Explicit uniform positive lower bound `σ / ((1 + σ) (1 + α²(1 + σ)))` for the quadratic form
`p ↦ pᵀ M⁻¹(x) p` when `|x| ≤ 1`. -/
noncomputable def dpendInvMassLowerBound (α σ : ℝ) : ℝ :=
  σ / ((1 + σ) * (1 + α ^ 2 * (1 + σ)))

theorem dpendInvMassLowerBound_def (α σ : ℝ) :
    dpendInvMassLowerBound α σ = σ / ((1 + σ) * (1 + α ^ 2 * (1 + σ))) :=
  rfl

/-- Positivity of `dpendInvMassLowerBound α σ` for `0 < α` and `0 < σ`. -/
theorem dpendInvMassLowerBound_pos {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    0 < dpendInvMassLowerBound α σ := by
  rw [dpendInvMassLowerBound_def]
  have h1 : 0 < 1 + σ := by linarith
  have h2 : 0 < 1 + α ^ 2 * (1 + σ) := by positivity
  positivity

/-- Explicit uniform upper bound `(1 / α² + 1 + σ) / σ` for the quadratic form `p ↦ pᵀ M⁻¹(x) p`
and operator norm of `M⁻¹(x)` when `|x| ≤ 1`. -/
noncomputable def dpendInvMassUpperBound (α σ : ℝ) : ℝ := (1 / α ^ 2 + 1 + σ) / σ

theorem dpendInvMassUpperBound_def (α σ : ℝ) :
    dpendInvMassUpperBound α σ = (1 / α ^ 2 + 1 + σ) / σ := rfl

/-- Positivity of `dpendInvMassUpperBound α σ` for `0 < α` and `0 < σ`. -/
theorem dpendInvMassUpperBound_pos {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    0 < dpendInvMassUpperBound α σ := by rw [dpendInvMassUpperBound_def]; positivity

private lemma quadForm_inv_num_lower {α σ x q₀ q₁ : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hx : |x| ≤ 1) :
    σ / (1 + α ^ 2 * (1 + σ)) * (q₀ ^ 2 + q₁ ^ 2) ≤
      1 / α ^ 2 * q₀ ^ 2 + 2 * (-x / α) * q₀ * q₁ + (1 + σ) * q₁ ^ 2 := by
  set c : ℝ := σ / (1 + α ^ 2 * (1 + σ))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hden_gt : 1 < 1 + α ^ 2 * (1 + σ) := by
    have : 0 < α ^ 2 * (1 + σ) := by positivity
    linarith
  have hc_lt_σ : c < σ := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
  have hdc_pos : 0 < 1 + σ - c := by linarith
  have hx2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).mpr hx
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'
  have hdisc : (1 / α ^ 2 - c) * (1 + σ - c) - x ^ 2 / α ^ 2 = (1 - x ^ 2) / α ^ 2 + c ^ 2 := by
    have hc_mul : c * (1 + α ^ 2 * (1 + σ)) = σ := div_mul_cancel₀ σ (by linarith)
    field_simp; nlinarith [hc_mul]
  have hident :
      (1 + σ - c) * ((1 / α ^ 2 - c) * q₀ ^ 2 + 2 * (-x / α) * q₀ * q₁ + (1 + σ - c) * q₁ ^ 2) =
        ((1 + σ - c) * q₁ - (x / α) * q₀) ^ 2 +
          ((1 / α ^ 2 - c) * (1 + σ - c) - x ^ 2 / α ^ 2) * q₀ ^ 2 := by field_simp; ring
  have hrhs_nn : 0 ≤ ((1 + σ - c) * q₁ - (x / α) * q₀) ^ 2 +
      ((1 / α ^ 2 - c) * (1 + σ - c) - x ^ 2 / α ^ 2) * q₀ ^ 2 := by
    rw [hdisc]
    exact add_nonneg (sq_nonneg _)
      (mul_nonneg (add_nonneg (div_nonneg (by linarith) (sq_nonneg α)) (sq_nonneg c))
        (sq_nonneg q₀))
  have hform_nn : 0 ≤ (1 / α ^ 2 - c) * q₀ ^ 2 + 2 * (-x / α) * q₀ * q₁ +
      (1 + σ - c) * q₁ ^ 2 := nonneg_of_mul_nonneg_right (hident ▸ hrhs_nn) hdc_pos
  linarith

private lemma quadForm_inv_num_upper {α σ x q₀ q₁ : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hx : |x| ≤ 1) :
    1 / α ^ 2 * q₀ ^ 2 + 2 * (-x / α) * q₀ * q₁ + (1 + σ) * q₁ ^ 2 ≤
      (1 / α ^ 2 + 1 + σ) * (q₀ ^ 2 + q₁ ^ 2) := by
  have hx2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).mpr hx
  have hident :
      (1 / α ^ 2 + 1 + σ) * (q₀ ^ 2 + q₁ ^ 2) -
          (1 / α ^ 2 * q₀ ^ 2 + 2 * (-x / α) * q₀ * q₁ + (1 + σ) * q₁ ^ 2) =
        (q₁ / α + x * q₀) ^ 2 + (1 + σ - x ^ 2) * q₀ ^ 2 := by
    have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'
    field_simp; ring
  have hrhs : 0 ≤ (q₁ / α + x * q₀) ^ 2 + (1 + σ - x ^ 2) * q₀ ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg q₀))
  linarith

private lemma dotProduct_mulVec_dpendInvMassMatrix_eq (α σ x : ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (dpendInvMassMatrix α σ x *ᵥ v) =
      (1 + σ - x ^ 2)⁻¹ *
        (1 / α ^ 2 * v 0 ^ 2 + 2 * (-x / α) * v 0 * v 1 + (1 + σ) * v 1 ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, dpendInvMassMatrix_apply_zero_zero,
    dpendInvMassMatrix_apply_zero_one, dpendInvMassMatrix_apply_one_zero,
    dpendInvMassMatrix_apply_one_one]; ring

/-- Uniform quadratic lower bound: `λ_min(α, σ) ‖p‖² ≤ pᵀ M⁻¹(x) p` for all `|x| ≤ 1` and
`p : EuclideanSpace ℝ (Fin 2)`. -/
theorem dpendInvMassLowerBound_mul_norm_sq_le {α σ x : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hx : |x| ≤ 1) (p : EuclideanSpace ℝ (Fin 2)) :
    dpendInvMassLowerBound α σ * ‖p‖ ^ 2 ≤ p.ofLp ⬝ᵥ (dpendInvMassMatrix α σ x *ᵥ p.ofLp) := by
  have hΔ_pos : 0 < 1 + σ - x ^ 2 := one_add_sub_sq_pos hσ hx
  have hΔ_le : 1 + σ - x ^ 2 ≤ 1 + σ := by linarith [sq_nonneg x]
  have hnorm_sq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq, dotProduct_mulVec_dpendInvMassMatrix_eq]
  have hnum := quadForm_inv_num_lower (q₀ := p 0) (q₁ := p 1) hα hσ hx
  have hnum_nn : 0 ≤ σ / (1 + α ^ 2 * (1 + σ)) * (p 0 ^ 2 + p 1 ^ 2) := by positivity
  have hinv_le : (1 + σ)⁻¹ ≤ (1 + σ - x ^ 2)⁻¹ := (inv_le_inv₀ (by linarith) hΔ_pos).mpr hΔ_le
  have hsplit : dpendInvMassLowerBound α σ * (p 0 ^ 2 + p 1 ^ 2) =
      (1 + σ)⁻¹ * (σ / (1 + α ^ 2 * (1 + σ)) * (p 0 ^ 2 + p 1 ^ 2)) := by
    rw [dpendInvMassLowerBound_def, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  calc
    dpendInvMassLowerBound α σ * (p 0 ^ 2 + p 1 ^ 2)
        = (1 + σ)⁻¹ * (σ / (1 + α ^ 2 * (1 + σ)) * (p 0 ^ 2 + p 1 ^ 2)) := hsplit
    _ ≤ (1 + σ - x ^ 2)⁻¹ * (σ / (1 + α ^ 2 * (1 + σ)) * (p 0 ^ 2 + p 1 ^ 2)) :=
          mul_le_mul_of_nonneg_right hinv_le hnum_nn
    _ ≤ (1 + σ - x ^ 2)⁻¹ *
          (1 / α ^ 2 * p 0 ^ 2 + 2 * (-x / α) * p 0 * p 1 + (1 + σ) * p 1 ^ 2) :=
          mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hΔ_pos.le)

/-- Uniform quadratic upper bound: `pᵀ M⁻¹(x) p ≤ λ_max(α, σ) ‖p‖²` for all `|x| ≤ 1` and
`p : EuclideanSpace ℝ (Fin 2)`. -/
theorem dotProduct_mulVec_dpendInvMassMatrix_le {α σ x : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hx : |x| ≤ 1) (p : EuclideanSpace ℝ (Fin 2)) :
    p.ofLp ⬝ᵥ (dpendInvMassMatrix α σ x *ᵥ p.ofLp) ≤ dpendInvMassUpperBound α σ * ‖p‖ ^ 2 := by
  have hΔ_ge : σ ≤ 1 + σ - x ^ 2 := le_one_add_sub_sq hx
  have hΔ_pos : 0 < 1 + σ - x ^ 2 := lt_of_lt_of_le hσ hΔ_ge
  have hnorm_sq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq, dotProduct_mulVec_dpendInvMassMatrix_eq]
  have hnum := quadForm_inv_num_upper (q₀ := p 0) (q₁ := p 1) hα hσ hx
  have hbound_nn : 0 ≤ (1 / α ^ 2 + 1 + σ) * (p 0 ^ 2 + p 1 ^ 2) := by positivity
  have hinv_le : (1 + σ - x ^ 2)⁻¹ ≤ σ⁻¹ := (inv_le_inv₀ hΔ_pos hσ).mpr hΔ_ge
  calc
    (1 + σ - x ^ 2)⁻¹ * (1 / α ^ 2 * p 0 ^ 2 + 2 * (-x / α) * p 0 * p 1 + (1 + σ) * p 1 ^ 2)
        ≤ (1 + σ - x ^ 2)⁻¹ * ((1 / α ^ 2 + 1 + σ) * (p 0 ^ 2 + p 1 ^ 2)) :=
          mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hΔ_pos.le)
    _ ≤ σ⁻¹ * ((1 / α ^ 2 + 1 + σ) * (p 0 ^ 2 + p 1 ^ 2)) :=
          mul_le_mul_of_nonneg_right hinv_le hbound_nn
    _ = dpendInvMassUpperBound α σ * (p 0 ^ 2 + p 1 ^ 2) := by rw [dpendInvMassUpperBound_def]; ring

/-- Uniform Euclidean norm bound `‖M⁻¹(x) p‖ ≤ λ_max(α, σ) ‖p‖` for `0 < α`, `0 < σ`, and
`|x| ≤ 1`. -/
theorem norm_toLp_dpendInvMassMatrix_mulVec_le {α σ x : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hx : |x| ≤ 1) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖WithLp.toLp 2 (dpendInvMassMatrix α σ x *ᵥ p.ofLp)‖ ≤ dpendInvMassUpperBound α σ * ‖p‖ := by
  have hΔ_ge : σ ≤ 1 + σ - x ^ 2 := le_one_add_sub_sq hx
  have hΔ_pos : 0 < 1 + σ - x ^ 2 := lt_of_lt_of_le hσ hΔ_ge
  have hx2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).mpr hx
  have hup_nn : 0 ≤ dpendInvMassUpperBound α σ * ‖p‖ :=
    mul_nonneg (dpendInvMassUpperBound_pos hα hσ).le (norm_nonneg p)
  refine (sq_le_sq₀ (norm_nonneg _) hup_nn).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct,
    dpendInvMassMatrix_apply_zero_zero, dpendInvMassMatrix_apply_zero_one,
    dpendInvMassMatrix_apply_one_zero, dpendInvMassMatrix_apply_one_one]
  set r00 := (1 + σ - x ^ 2)⁻¹ * (1 / α ^ 2)
  set r01 := (1 + σ - x ^ 2)⁻¹ * (-x / α)
  set r11 := (1 + σ - x ^ 2)⁻¹ * (1 + σ)
  have hcs0 : (r00 * p 0 + r01 * p 1) ^ 2 ≤ (r00 ^ 2 + r01 ^ 2) * (p 0 ^ 2 + p 1 ^ 2) := by
    nlinarith [sq_nonneg (r00 * p 1 - r01 * p 0)]
  have hcs1 : (r01 * p 0 + r11 * p 1) ^ 2 ≤ (r01 ^ 2 + r11 ^ 2) * (p 0 ^ 2 + p 1 ^ 2) := by
    nlinarith [sq_nonneg (r01 * p 1 - r11 * p 0)]
  have hfrob : r00 ^ 2 + r01 ^ 2 + (r01 ^ 2 + r11 ^ 2) ≤ dpendInvMassUpperBound α σ ^ 2 := by
    have hnum_le : (1 / α ^ 2) ^ 2 + 2 * (x ^ 2 / α ^ 2) + (1 + σ) ^ 2 ≤
        (1 / α ^ 2 + 1 + σ) ^ 2 := by
      have h1 : x ^ 2 / α ^ 2 ≤ 1 / α ^ 2 := div_le_div_of_nonneg_right hx2 (sq_nonneg α)
      have h2 : 0 ≤ (1 + σ) / α ^ 2 := by positivity
      have h3 : (1 / α ^ 2 + 1 + σ) ^ 2 =
          (1 / α ^ 2) ^ 2 + 2 * ((1 + σ) / α ^ 2) + (1 + σ) ^ 2 := by ring
      have h4 : 1 / α ^ 2 ≤ (1 + σ) / α ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg α)
      linarith
    have hinv_sq : ((1 + σ - x ^ 2)⁻¹) ^ 2 ≤ (σ⁻¹) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hΔ_pos.le) ((inv_le_inv₀ hΔ_pos hσ).mpr hΔ_ge) 2
    have hsum_eq : r00 ^ 2 + r01 ^ 2 + (r01 ^ 2 + r11 ^ 2) =
        ((1 + σ - x ^ 2)⁻¹) ^ 2 * ((1 / α ^ 2) ^ 2 + 2 * (x ^ 2 / α ^ 2) + (1 + σ) ^ 2) := by
      dsimp [r00, r01, r11]; ring
    have hup_eq : dpendInvMassUpperBound α σ ^ 2 = (σ⁻¹) ^ 2 * (1 / α ^ 2 + 1 + σ) ^ 2 := by
      rw [dpendInvMassUpperBound_def]; ring
    rw [hsum_eq, hup_eq]
    exact mul_le_mul hinv_sq hnum_le (by positivity) (by positivity)
  have hp_nn : 0 ≤ p 0 ^ 2 + p 1 ^ 2 := by positivity
  calc
    (r00 * p 0 + r01 * p 1) ^ 2 + (r01 * p 0 + r11 * p 1) ^ 2
        ≤ (r00 ^ 2 + r01 ^ 2 + (r01 ^ 2 + r11 ^ 2)) * (p 0 ^ 2 + p 1 ^ 2) := by linarith
    _ ≤ dpendInvMassUpperBound α σ ^ 2 * (p 0 ^ 2 + p 1 ^ 2) :=
          mul_le_mul_of_nonneg_right hfrob hp_nn

/-- Positive definiteness of the mass matrix `dpendMassMatrix α σ x` for `0 < α`, `0 < σ`, and
`|x| ≤ 1`. -/
theorem posDef_dpendMassMatrix {α σ x : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hx : |x| ≤ 1) :
    (dpendMassMatrix α σ x).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · simpa [isHermitian_iff_isSymm] using isSymm_dpendMassMatrix α σ x
  · have hΔ : 0 < 1 + σ - x ^ 2 := one_add_sub_sq_pos hσ hx
    have hid : star v ⬝ᵥ (dpendMassMatrix α σ x *ᵥ v) =
        (α * x * v 0 + v 1) ^ 2 + α ^ 2 * (1 + σ - x ^ 2) * v 0 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        dpendMassMatrix_apply_zero_zero, dpendMassMatrix_apply_zero_one,
        dpendMassMatrix_apply_one_zero, dpendMassMatrix_apply_one_one]; ring
    rw [hid]
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> simp [hv0, h1])
      simp [hv0, sq_pos_iff.mpr hv1]
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (mul_pos (sq_pos_iff.mpr hα.ne') hΔ) (sq_pos_iff.mpr hv0))

/-- Positive definiteness of the inverse mass matrix `dpendInvMassMatrix α σ x` for `0 < α`,
`0 < σ`, and `|x| ≤ 1`. -/
theorem posDef_dpendInvMassMatrix {α σ x : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hx : |x| ≤ 1) :
    (dpendInvMassMatrix α σ x).PosDef := by
  rw [dpendInvMassMatrix_eq_inv hα hσ hx]
  exact (posDef_dpendMassMatrix hα hσ hx).inv

/-- Entrywise derivative of the mass matrix: `(d/dt)(M(t) i j) = (dM/dx) i j`. -/
theorem hasDerivAt_dpendMassMatrix_apply (α σ x : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t ↦ dpendMassMatrix α σ t i j) (dpendMassDeriv α i j) x := by
  fin_cases i <;> fin_cases j
  · simpa using hasDerivAt_const x (α ^ 2 * (1 + σ))
  · simpa using (hasDerivAt_id' x).const_mul α
  · simpa using (hasDerivAt_id' x).const_mul α
  · simpa using hasDerivAt_const x 1

private lemma differentiableAt_dpendInvMassMatrix_apply {α σ x : ℝ}
    (hΔ : 1 + σ - x ^ 2 ≠ 0) (i j : Fin 2) :
    DifferentiableAt ℝ (fun t ↦ dpendInvMassMatrix α σ t i j) x := by
  have hden : DifferentiableAt ℝ (fun t : ℝ ↦ 1 + σ - t ^ 2) x := by
    fun_prop
  fin_cases i <;> fin_cases j <;> simp only []
  · exact (hden.inv hΔ).mul (differentiableAt_const _)
  · exact (hden.inv hΔ).mul ((differentiableAt_id (𝕜 := ℝ)).neg.div_const α)
  · exact (hden.inv hΔ).mul ((differentiableAt_id (𝕜 := ℝ)).neg.div_const α)
  · exact (hden.inv hΔ).mul (differentiableAt_const _)

/-- Matrix calculus identity: every entry of `dpendInvMassMatrix α σ` has derivative equal to the
corresponding entry of `dpendCMatrix α σ x = -M⁻¹(x) (dM/dx) M⁻¹(x)` whenever `α ≠ 0` and
`1 + σ - x² ≠ 0`. -/
theorem hasDerivAt_dpendInvMassMatrix_apply_of_ne {α σ x : ℝ} (hα : α ≠ 0)
    (hΔ : 1 + σ - x ^ 2 ≠ 0) (i j : Fin 2) :
    HasDerivAt (fun t ↦ dpendInvMassMatrix α σ t i j) (dpendCMatrix α σ x i j) x := by
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun k l ↦ deriv (fun t ↦ dpendInvMassMatrix α σ t k l) x
  have hD_at : ∀ k l, HasDerivAt (fun t ↦ dpendInvMassMatrix α σ t k l) (D k l) x := fun k l ↦
    (differentiableAt_dpendInvMassMatrix_apply hΔ k l).hasDerivAt
  have hcont_den : ContinuousAt (fun t : ℝ ↦ 1 + σ - t ^ 2) x :=
    (continuous_const.sub (continuous_id.pow 2)).continuousAt
  have hev : ∀ᶠ t in 𝓝 x, 1 + σ - t ^ 2 ≠ 0 := hcont_den.eventually_ne hΔ
  have hprod_deriv : ∀ r s : Fin 2,
      HasDerivAt (fun t ↦ (dpendMassMatrix α σ t * dpendInvMassMatrix α σ t) r s)
        ((dpendMassDeriv α * dpendInvMassMatrix α σ x +
          dpendMassMatrix α σ x * D) r s) x := by
    intro r s
    have hsum : HasDerivAt
        (fun t ↦ ∑ k : Fin 2, dpendMassMatrix α σ t r k * dpendInvMassMatrix α σ t k s)
        (∑ k : Fin 2, (dpendMassDeriv α r k * dpendInvMassMatrix α σ x k s +
          dpendMassMatrix α σ x r k * D k s)) x := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      exact (hasDerivAt_dpendMassMatrix_apply α σ x r k).mul (hD_at k s)
    refine hsum.congr_deriv ?_
    simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  have hev_const : ∀ r s : Fin 2,
      (fun t ↦ (dpendMassMatrix α σ t * dpendInvMassMatrix α σ t) r s) =ᶠ[𝓝 x]
        fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) r s := fun r s ↦
    hev.mono fun t ht ↦ by
      have hmul := dpendMassMatrix_mul_dpendInvMassMatrix_of_ne (α := α) (σ := σ) hα ht
      exact congrFun (congrFun hmul r) s
  have hmat_zero : dpendMassDeriv α * dpendInvMassMatrix α σ x + dpendMassMatrix α σ x * D = 0 := by
    ext r s
    exact ((hprod_deriv r s).congr_of_eventuallyEq (hev_const r s).symm).unique
      (hasDerivAt_const x _)
  have hD_eq : D = dpendCMatrix α σ x := by
    have hleft := congrArg (fun A ↦ dpendInvMassMatrix α σ x * A) hmat_zero
    rw [mul_add, ← mul_assoc, ← mul_assoc (dpendInvMassMatrix α σ x),
      dpendInvMassMatrix_mul_dpendMassMatrix_of_ne hα hΔ, one_mul, mul_zero,
      add_eq_zero_iff_eq_neg'] at hleft
    rw [hleft, dpendCMatrix_def, neg_mul, neg_mul, mul_assoc]
  simpa only [← hD_eq] using hD_at i j

/-- Matrix calculus identity under parameter positivity `0 < α`, `0 < σ`, and `|x| ≤ 1`. -/
theorem hasDerivAt_dpendInvMassMatrix_apply {α σ x : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hx : |x| ≤ 1) (i j : Fin 2) :
    HasDerivAt (fun t ↦ dpendInvMassMatrix α σ t i j) (dpendCMatrix α σ x i j) x :=
  hasDerivAt_dpendInvMassMatrix_apply_of_ne hα.ne' (one_add_sub_sq_pos hσ hx).ne' i j

/-! ### 2. Potential Energy Surface, Hamiltonian, and Repaired Hamilton's Equations -/

/-- The potential energy surface `V(θ₁, θ₂) = -α(1 + σ) cos θ₁ - cos θ₂` of the double pendulum. -/
noncomputable def dpendPotential (α σ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -α * (1 + σ) * Real.cos (θ 0) - Real.cos (θ 1)

theorem dpendPotential_def (α σ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    dpendPotential α σ θ = -α * (1 + σ) * Real.cos (θ 0) - Real.cos (θ 1) := rfl

@[simp, grind =] theorem dpendPotential_apply (α σ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    dpendPotential α σ θ = -α * (1 + σ) * Real.cos (θ 0) - Real.cos (θ 1) := rfl

/-- Lower bound `V(θ) ≥ -α(1 + σ) - 1` when `0 < α` and `0 < σ`. -/
theorem le_dpendPotential {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    -α * (1 + σ) - 1 ≤ dpendPotential α σ θ := by
  rw [dpendPotential_apply]
  have hc0 : Real.cos (θ 0) ≤ 1 := Real.cos_le_one _
  have hc1 : Real.cos (θ 1) ≤ 1 := Real.cos_le_one _
  have hαs : 0 ≤ α * (1 + σ) := by positivity
  nlinarith

/-- Smoothness of `dpendPotential α σ`. -/
theorem contDiff_dpendPotential (α σ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (dpendPotential α σ) := by
  unfold dpendPotential
  have h0 : ContDiff ℝ n (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ n (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  exact ((contDiff_const.mul (Real.contDiff_cos.comp h0)).sub (Real.contDiff_cos.comp h1))

/-- The double pendulum Hamiltonian `H(θ, p) = ½ pᵀ M⁻¹(cos(θ₂ - θ₁)) p + V(θ)`. -/
noncomputable def dpendHamiltonian (α σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * (z.2.ofLp ⬝ᵥ (dpendInvMassMatrix α σ (Real.cos (z.1 1 - z.1 0)) *ᵥ z.2.ofLp)) +
    dpendPotential α σ z.1

theorem dpendHamiltonian_def (α σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    dpendHamiltonian α σ z =
      (1 / 2) * (z.2.ofLp ⬝ᵥ (dpendInvMassMatrix α σ (Real.cos (z.1 1 - z.1 0)) *ᵥ z.2.ofLp)) +
        dpendPotential α σ z.1 := rfl

@[simp, grind =] theorem dpendHamiltonian_apply (α σ : ℝ) (θ p : EuclideanSpace ℝ (Fin 2)) :
    dpendHamiltonian α σ (θ, p) =
      (1 / 2) * (p.ofLp ⬝ᵥ (dpendInvMassMatrix α σ (Real.cos (θ 1 - θ 0)) *ᵥ p.ofLp)) +
        dpendPotential α σ θ := rfl

/-- Global `C^∞` smoothness of `dpendHamiltonian α σ` for `0 < σ` (since
`1 + σ - cos²(θ₂ - θ₁) ≥ σ > 0` everywhere on phase space). -/
theorem contDiff_dpendHamiltonian (α : ℝ) {σ : ℝ} (hσ : 0 < σ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (dpendHamiltonian α σ) := by
  let θ₀ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
  let θ₁ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
  let p₀ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ _ _)
  let p₁ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ _ _)
  let c : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun z ↦ Real.cos (θ₁ z - θ₀ z)
  have hc : ContDiff ℝ n c := Real.contDiff_cos.comp (θ₁.contDiff.sub θ₀.contDiff)
  have hden : ContDiff ℝ n (fun z ↦ (1 + σ - c z ^ 2)⁻¹) :=
    (contDiff_const.sub (hc.pow 2)).inv fun z ↦
      (one_add_sub_sq_pos hσ (Real.abs_cos_le_one _)).ne'
  have hkin : ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2) * ((1 + σ - c z ^ 2)⁻¹ *
        (1 / α ^ 2 * p₀ z ^ 2 + 2 * (-c z / α) * p₀ z * p₁ z + (1 + σ) * p₁ z ^ 2))) :=
    contDiff_const.mul (hden.mul
      ((((contDiff_const.mul (p₀.contDiff.pow 2)).add
        (((contDiff_const.mul ((hc.neg.div_const α))).mul p₀.contDiff).mul p₁.contDiff)).add
        (contDiff_const.mul (p₁.contDiff.pow 2)))))
  have hpot : ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      dpendPotential α σ z.1) :=
    (contDiff_dpendPotential α σ).comp contDiff_fst
  have heq : dpendHamiltonian α σ = fun z ↦
      (1 / 2) * ((1 + σ - c z ^ 2)⁻¹ *
        (1 / α ^ 2 * p₀ z ^ 2 + 2 * (-c z / α) * p₀ z * p₁ z + (1 + σ) * p₁ z ^ 2)) +
        dpendPotential α σ z.1 := funext fun z ↦ by
    rw [dpendHamiltonian_def, dotProduct_mulVec_dpendInvMassMatrix_eq]; rfl
  rw [heq]; exact hkin.add hpot

/-- The repaired Hamilton equations vector field (`\label{ham_eqs}` with the corrected `[-1, 1]`
sign in the kinetic-gradient momentum term):
`θ' = M⁻¹(cos Δθ) p`, `p' = (sin Δθ / 2) (pᵀ C(cos Δθ) p) (-1, 1) - (α(1+σ) sin θ₁, sin θ₂)`. -/
noncomputable def dpendVectorField (α σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  let Δθ := z.1 1 - z.1 0
  let x := Real.cos Δθ
  let quadC := z.2.ofLp ⬝ᵥ (dpendCMatrix α σ x *ᵥ z.2.ofLp)
  (WithLp.toLp 2 (dpendInvMassMatrix α σ x *ᵥ z.2.ofLp),
    ((Real.sin Δθ / 2) * quadC) • WithLp.toLp 2 ![-1, 1] -
      WithLp.toLp 2 ![α * (1 + σ) * Real.sin (z.1 0), Real.sin (z.1 1)])

theorem dpendVectorField_def (α σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    dpendVectorField α σ z =
      let Δθ := z.1 1 - z.1 0
      let x := Real.cos Δθ
      let quadC := z.2.ofLp ⬝ᵥ (dpendCMatrix α σ x *ᵥ z.2.ofLp)
      (WithLp.toLp 2 (dpendInvMassMatrix α σ x *ᵥ z.2.ofLp),
        ((Real.sin Δθ / 2) * quadC) • WithLp.toLp 2 ![-1, 1] -
          WithLp.toLp 2 ![α * (1 + σ) * Real.sin (z.1 0), Real.sin (z.1 1)]) := rfl

@[simp, grind =] theorem dpendVectorField_fst (α σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (dpendVectorField α σ z).1 =
      WithLp.toLp 2 (dpendInvMassMatrix α σ (Real.cos (z.1 1 - z.1 0)) *ᵥ z.2.ofLp) := rfl

@[simp, grind =] theorem dpendVectorField_snd (α σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (dpendVectorField α σ z).2 =
      ((Real.sin (z.1 1 - z.1 0) / 2) *
          (z.2.ofLp ⬝ᵥ (dpendCMatrix α σ (Real.cos (z.1 1 - z.1 0)) *ᵥ z.2.ofLp))) •
        WithLp.toLp 2 ![-1, 1] -
        WithLp.toLp 2 ![α * (1 + σ) * Real.sin (z.1 0), Real.sin (z.1 1)] := rfl

/-- The literally printed vector field from `\label{ham_eqs}` (with `[1, -1]` instead of
`[-1, 1]` in the kinetic-gradient momentum term). -/
noncomputable def dpendPrintedVectorField (α σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  let Δθ := z.1 1 - z.1 0
  let x := Real.cos Δθ
  let quadC := z.2.ofLp ⬝ᵥ (dpendCMatrix α σ x *ᵥ z.2.ofLp)
  (WithLp.toLp 2 (dpendInvMassMatrix α σ x *ᵥ z.2.ofLp),
    ((Real.sin Δθ / 2) * quadC) • WithLp.toLp 2 ![1, -1] -
      WithLp.toLp 2 ![α * (1 + σ) * Real.sin (z.1 0), Real.sin (z.1 1)])

theorem dpendPrintedVectorField_def (α σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    dpendPrintedVectorField α σ z =
      let Δθ := z.1 1 - z.1 0
      let x := Real.cos Δθ
      let quadC := z.2.ofLp ⬝ᵥ (dpendCMatrix α σ x *ᵥ z.2.ofLp)
      (WithLp.toLp 2 (dpendInvMassMatrix α σ x *ᵥ z.2.ofLp),
        ((Real.sin Δθ / 2) * quadC) • WithLp.toLp 2 ![1, -1] -
          WithLp.toLp 2 ![α * (1 + σ) * Real.sin (z.1 0), Real.sin (z.1 1)]) := rfl

@[simp, grind =] theorem dpendPrintedVectorField_fst (α σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (dpendPrintedVectorField α σ z).1 =
      WithLp.toLp 2 (dpendInvMassMatrix α σ (Real.cos (z.1 1 - z.1 0)) *ᵥ z.2.ofLp) := rfl

@[simp, grind =] theorem dpendPrintedVectorField_snd (α σ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (dpendPrintedVectorField α σ z).2 =
      ((Real.sin (z.1 1 - z.1 0) / 2) *
          (z.2.ofLp ⬝ᵥ (dpendCMatrix α σ (Real.cos (z.1 1 - z.1 0)) *ᵥ z.2.ofLp))) •
        WithLp.toLp 2 ![1, -1] -
        WithLp.toLp 2 ![α * (1 + σ) * Real.sin (z.1 0), Real.sin (z.1 1)] := rfl

private theorem hasFDerivAt_dpendPotential (α σ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (dpendPotential α σ)
      (innerSL ℝ (WithLp.toLp 2 ![α * (1 + σ) * Real.sin (θ 0), Real.sin (θ 1)])) θ := by
  let θ₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let θ₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h0 : HasFDerivAt (Real.cos ∘ θ₀) ((-Real.sin (θ 0)) • θ₀) θ :=
    (Real.hasDerivAt_cos (θ 0)).comp_hasFDerivAt θ θ₀.hasFDerivAt
  have h1 : HasFDerivAt (Real.cos ∘ θ₁) ((-Real.sin (θ 1)) • θ₁) θ :=
    (Real.hasDerivAt_cos (θ 1)).comp_hasFDerivAt θ θ₁.hasFDerivAt
  have he : dpendPotential α σ = fun w ↦
      (-α * (1 + σ)) * (Real.cos ∘ θ₀) w - (Real.cos ∘ θ₁) w := by
    funext w; simp [dpendPotential, θ₀, θ₁]
  rw [he]
  refine ((h0.const_mul (-α * (1 + σ))).sub h1).congr_fderiv ?_
  ext v; simp [θ₀, θ₁, PiLp.inner_apply, Fin.sum_univ_two]; ring

private theorem hasFDerivAt_dpendHamiltonian {α σ : ℝ} (hα : α ≠ 0) (hσ : 0 < σ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (dpendHamiltonian α σ)
      ((innerSL ℝ (-(dpendVectorField α σ z).2)).coprod
        (innerSL ℝ (dpendVectorField α σ z).1)) z := by
  let θ₀ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
  let θ₁ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
  let pProj : Fin 2 → (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    fun i ↦ (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  let Δθ : ℝ := z.1 1 - z.1 0
  let x : ℝ := Real.cos Δθ
  have hΔ : 1 + σ - x ^ 2 ≠ 0 := (one_add_sub_sq_pos hσ (Real.abs_cos_le_one Δθ)).ne'
  have hc_deriv : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.cos (w.1 1 - w.1 0)) ((-Real.sin Δθ) • (θ₁ - θ₀)) z := by
    have hdiff : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        w.1 1 - w.1 0) (θ₁ - θ₀) z := θ₁.hasFDerivAt.sub θ₀.hasFDerivAt
    exact (Real.hasDerivAt_cos Δθ).comp_hasFDerivAt z hdiff
  have hM_deriv : ∀ i j : Fin 2,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        dpendInvMassMatrix α σ (Real.cos (w.1 1 - w.1 0)) i j)
        ((dpendCMatrix α σ x i j * (-Real.sin Δθ)) • (θ₁ - θ₀)) z := fun i j ↦ by
    have h1 := (hasDerivAt_dpendInvMassMatrix_apply_of_ne hα hΔ i j).comp_hasFDerivAt z hc_deriv
    refine h1.congr_fderiv ?_; rw [smul_smul, mul_comm]
  have hterm : ∀ i j : Fin 2,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        pProj i w * (dpendInvMassMatrix α σ (Real.cos (w.1 1 - w.1 0)) i j * pProj j w))
        ((pProj i z • (dpendInvMassMatrix α σ x i j • pProj j +
            z.2 j • ((dpendCMatrix α σ x i j * (-Real.sin Δθ)) • (θ₁ - θ₀)))) +
          (dpendInvMassMatrix α σ x i j * z.2 j) • pProj i) z := fun i j ↦
    (pProj i).hasFDerivAt.mul ((hM_deriv i j).mul (pProj j).hasFDerivAt)
  have hkin : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
          pProj i w * (dpendInvMassMatrix α σ (Real.cos (w.1 1 - w.1 0)) i j * pProj j w))
      ((1 / 2 : ℝ) • ∑ i : Fin 2, ∑ j : Fin 2,
        ((pProj i z • (dpendInvMassMatrix α σ x i j • pProj j +
            z.2 j • ((dpendCMatrix α σ x i j * (-Real.sin Δθ)) • (θ₁ - θ₀)))) +
          (dpendInvMassMatrix α σ x i j * z.2 j) • pProj i)) z :=
    (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun i _ ↦
      HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun j _ ↦ hterm i j).const_mul _
  have hpot : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      dpendPotential α σ w.1)
      ((innerSL ℝ (WithLp.toLp 2 ![α * (1 + σ) * Real.sin (z.1 0), Real.sin (z.1 1)])).comp
        (ContinuousLinearMap.fst ℝ _ _)) z :=
    (hasFDerivAt_dpendPotential α σ z.1).comp z hasFDerivAt_fst
  have hH_eq : dpendHamiltonian α σ = fun w ↦
      (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
        pProj i w * (dpendInvMassMatrix α σ (Real.cos (w.1 1 - w.1 0)) i j * pProj j w) +
      dpendPotential α σ w.1 := funext fun w ↦ by
    rw [dpendHamiltonian_def]; congr 2
    simp [dotProduct, Matrix.mulVec, pProj, mul_assoc, Fin.sum_univ_two]; ring
  rw [hH_eq]
  refine (hkin.add hpot).congr_fderiv ?_
  ext v
  · have hsymM : dpendInvMassMatrix α σ x 1 0 = dpendInvMassMatrix α σ x 0 1 := by simp
    have hsymC : dpendCMatrix α σ x 1 0 = dpendCMatrix α σ x 0 1 :=
      (isSymm_dpendCMatrix α σ x).apply 1 0 |>.symm
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coprod_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, dpendVectorField_fst,
      dpendVectorField_snd, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, Matrix.mulVec,
      dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, θ₀, θ₁, pProj,
      PiLp.proj_apply, x, Δθ]
    rw [hsymM, hsymC]; ring
  · have hsymM : dpendInvMassMatrix α σ x 1 0 = dpendInvMassMatrix α σ x 0 1 := by simp
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coprod_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, dpendVectorField_fst,
      dpendVectorField_snd, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, Matrix.mulVec,
      dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, θ₀, θ₁, pProj,
      PiLp.proj_apply, x, Δθ]
    rw [hsymM]; ring

/-- **Hamilton's equations for the double pendulum**: the Hamiltonian vector
field of `dpendHamiltonian α σ` with respect to `TauCeti.stdSymplecticForm` coincides everywhere
with the repaired vector field `dpendVectorField α σ`. -/
theorem stdSymplecticForm_hamiltonianVectorField_dpendHamiltonian {α σ : ℝ} (hα : α ≠ 0)
    (hσ : 0 < σ) (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (dpendHamiltonian α σ) z = dpendVectorField α σ z := by
  have h := TauCeti.stdSymplecticForm_hamiltonianVectorField
    (hasFDerivAt_dpendHamiltonian hα hσ z)
  rw [h, dpendVectorField_def]
  ext i <;> fin_cases i <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]

/-- Smoothness (`C^n` for every `n : WithTop ℕ∞`, including `⊤`) of the repaired Hamiltonian vector
field `dpendVectorField α σ` for `α ≠ 0` and `0 < σ`. -/
theorem contDiff_dpendVectorField {α σ : ℝ} (hα : α ≠ 0) (hσ : 0 < σ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (dpendVectorField α σ) := by
  have htop : ContDiff ℝ ⊤ (dpendVectorField α σ) := by
    have heq : dpendVectorField α σ =
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
          (dpendHamiltonian α σ) :=
      funext fun z ↦ (stdSymplecticForm_hamiltonianVectorField_dpendHamiltonian hα hσ z).symm
    rw [heq]
    exact (TauCeti.stdSymplecticForm
      (V := EuclideanSpace ℝ (Fin 2))).contDiff_hamiltonianVectorField
      (n := ⊤) (contDiff_dpendHamiltonian α hσ)
  exact htop.of_le le_top

/-! ### 3. Energy Conservation, Stability, Critical-Point Classification, and Global Existence -/

/-- The directional derivative of `dpendHamiltonian α σ` along `dpendVectorField α σ` vanishes
identically. -/
theorem fderiv_dpendHamiltonian_apply_dpendVectorField {α σ : ℝ} (hα : α ≠ 0) (hσ : 0 < σ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (dpendHamiltonian α σ) z (dpendVectorField α σ z) = 0 := by
  rw [← stdSymplecticForm_hamiltonianVectorField_dpendHamiltonian hα hσ z]
  exact TauCeti.SymplecticForm.fderiv_apply_hamiltonianVectorField _ _ _

/-- **Conservation of energy**: `dpendHamiltonian α σ` is constant along any integral curve of
`dpendVectorField α σ` on a preconnected time set `s`. -/
theorem dpendHamiltonian_eq_of_hasDerivWithinAt {α σ : ℝ} (hα : α ≠ 0) (hσ : 0 < σ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (dpendVectorField α σ (γ t)) s t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    dpendHamiltonian α σ (γ t) = dpendHamiltonian α σ (γ t₀) := by
  have hγ' : ∀ t ∈ s, HasDerivWithinAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (dpendHamiltonian α σ) (γ t)) s t := fun t ht ↦ by
    rw [stdSymplecticForm_hamiltonianVectorField_dpendHamiltonian hα hσ]
    exact hγ t ht
  have hdiff : ∀ t ∈ s, DifferentiableAt ℝ (dpendHamiltonian α σ) (γ t) := fun t _ ↦
    (contDiff_dpendHamiltonian α hσ (n := 1)).differentiable one_ne_zero (γ t)
  exact TauCeti.SymplecticForm.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
    (TauCeti.stdSymplecticForm) hs hγ' hdiff ht₀ ht

private lemma cos_lt_one_of_ne_zero_of_abs_lt_pi {t : ℝ} (ht0 : t ≠ 0) (htπ : |t| < Real.pi) :
    Real.cos t < 1 := by
  refine lt_of_le_of_ne (Real.cos_le_one t) fun hcos ↦ ht0 ?_
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff t).mp hcos
  have hk0 : k = 0 := by
    have habs : |(k : ℝ) * (2 * Real.pi)| < Real.pi := hk.symm ▸ htπ
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at habs
    have hlt1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hkz : |k| < 1 := by exact_mod_cast hlt1
    have hkz1 : -(1 : ℤ) < k ∧ k < 1 := abs_lt.mp hkz
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk
  exact hk.symm

/-- The origin `0` is a strict local minimum of `dpendPotential α σ` for `0 < α` and `0 < σ`. -/
theorem strictLocalMin_dpendPotential_zero {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    ∀ᶠ θ in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)),
      dpendPotential α σ 0 < dpendPotential α σ θ := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) Real.pi_pos]
    with θ hθ hθ0
  rw [Metric.mem_ball, dist_zero_right] at hθ
  have h0_le : |θ 0| < Real.pi :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ 0) hθ
  have h1_le : |θ 1| < Real.pi :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ 1) hθ
  have hne : θ 0 ≠ 0 ∨ θ 1 ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hθ0 (by ext i; fin_cases i <;> simp [h.1, h.2])
  have hc0 : Real.cos (θ 0) ≤ 1 := Real.cos_le_one _
  have hc1 : Real.cos (θ 1) ≤ 1 := Real.cos_le_one _
  have hαs : 0 < α * (1 + σ) := by positivity
  simp only [dpendPotential_apply, PiLp.zero_apply, Real.cos_zero, mul_one]
  rcases hne with h0 | h1
  · have hlt := cos_lt_one_of_ne_zero_of_abs_lt_pi h0 h0_le
    nlinarith
  · have hlt := cos_lt_one_of_ne_zero_of_abs_lt_pi h1 h1_le
    nlinarith

/-- The origin `(0, 0)` is a strict local minimum of `dpendHamiltonian α σ` for `0 < α` and
`0 < σ`. -/
theorem strictLocalMin_dpendHamiltonian_zero {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    ∀ᶠ z in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      dpendHamiltonian α σ 0 < dpendHamiltonian α σ z := by
  rw [eventually_nhdsWithin_iff]
  have hpot := eventually_nhdsWithin_iff.mp (strictLocalMin_dpendPotential_zero hα hσ)
  filter_upwards [continuousAt_fst.eventually hpot] with ⟨θ, p⟩ hθ hz0
  have hzero : dpendHamiltonian α σ 0 = dpendPotential α σ 0 := by
    rw [dpendHamiltonian_def]
    simp
  rw [hzero, dpendHamiltonian_apply]
  have hkin : dpendInvMassLowerBound α σ * ‖p‖ ^ 2 ≤
      p.ofLp ⬝ᵥ (dpendInvMassMatrix α σ (Real.cos (θ 1 - θ 0)) *ᵥ p.ofLp) :=
    dpendInvMassLowerBound_mul_norm_sq_le hα hσ (Real.abs_cos_le_one _) p
  have hlb := dpendInvMassLowerBound_pos hα hσ
  by_cases hθ0 : θ = 0
  · have hp0 : p ≠ 0 := fun hp ↦ hz0 (Prod.ext hθ0 hp)
    have hp_pos : 0 < ‖p‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hp0)
    have hkin_pos : 0 < (1 / 2) * (p.ofLp ⬝ᵥ (dpendInvMassMatrix α σ (Real.cos (θ 1 - θ 0)) *ᵥ
        p.ofLp)) := by
      nlinarith
    have hpot_eq : dpendPotential α σ θ = dpendPotential α σ 0 := by rw [hθ0]
    linarith
  · have hkin_nn : 0 ≤ (1 / 2) * (p.ofLp ⬝ᵥ (dpendInvMassMatrix α σ (Real.cos (θ 1 - θ 0)) *ᵥ
        p.ofLp)) := by
      nlinarith [sq_nonneg ‖p‖]
    have hpot_lt : dpendPotential α σ 0 < dpendPotential α σ θ := hθ hθ0
    linarith

/-- **Lagrange–Dirichlet stability of `(0, 0)`**: for every neighborhood `U` of `(0, 0)`, every
trajectory of `dpendVectorField α σ` on an open preconnected time set `T` passing sufficiently
close to `(0, 0)` remains in `U` for all `t ∈ T`. -/
theorem dpend_lagrangeDirichlet_stability {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    {U : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))} (hU : U ∈ 𝓝 0) :
    ∀ᶠ z₀ in 𝓝 0, ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
      (T : Set ℝ), IsOpen T → IsPreconnected T →
      (∀ t ∈ T, HasDerivAt γ (dpendVectorField α σ (γ t)) t) →
      ∀ t₀ ∈ T, γ t₀ = z₀ → ∀ t ∈ T, γ t ∈ U := by
  have hcont : ContinuousOn (dpendHamiltonian α σ) Set.univ :=
    (contDiff_dpendHamiltonian α hσ (n := 0)).continuous.continuousOn
  have hstab := (TauCeti.stdSymplecticForm
      (V := EuclideanSpace ℝ (Fin 2))).eventually_forall_mem_of_strictLocalMin
    (s := Set.univ) Filter.univ_mem hcont (strictLocalMin_dpendHamiltonian_zero hα hσ) hU
  filter_upwards [hstab] with z₀ hz₀ γ T hT hT' hγ t₀ ht₀ hγ0 t ht
  have hγ' : ∀ s ∈ T, HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (dpendHamiltonian α σ) (γ s)) s := fun s hs ↦ by
    rw [stdSymplecticForm_hamiltonianVectorField_dpendHamiltonian hα.ne' hσ]
    exact hγ s hs
  have hdiff : ∀ s ∈ T, DifferentiableAt ℝ (dpendHamiltonian α σ) (γ s) := fun s _ ↦
    (contDiff_dpendHamiltonian α hσ (n := 1)).differentiable one_ne_zero (γ s)
  exact hz₀ γ T hT hT' hγ' hdiff t₀ ht₀ hγ0 t ht

/-- Critical points of `dpendPotential α σ`: `Df(θ) = 0` iff `sin θ₁ = 0 ∧ sin θ₂ = 0`. -/
theorem fderiv_dpendPotential_eq_zero_iff {α σ : ℝ} (hα : α ≠ 0) (hσ : 0 < σ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (dpendPotential α σ) θ = 0 ↔ Real.sin (θ 0) = 0 ∧ Real.sin (θ 1) = 0 := by
  rw [(hasFDerivAt_dpendPotential α σ θ).fderiv]
  have hαs : α * (1 + σ) ≠ 0 := mul_ne_zero hα (by linarith)
  constructor
  · intro h
    have h0 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L (EuclideanSpace.single 0 1)) h
    have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L (EuclideanSpace.single 1 1)) h
    simp only [innerSL_apply_apply, zero_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_two, PiLp.single_apply] at h0 h1
    norm_num at h0 h1
    have hs0 : α * (1 + σ) * Real.sin (θ 0) = 0 := by
      rcases h0 with (rfl | h1s) | hs <;> simp [*]
    exact ⟨(mul_eq_zero.mp hs0).resolve_left hαs, h1⟩
  · rintro ⟨h0, h1⟩; ext v; simp [PiLp.inner_apply, Fin.sum_univ_two, h0, h1]

/-- Equilibria of the double pendulum vector field: `dpendVectorField α σ (θ, p) = 0` iff
`sin θ₁ = 0 ∧ sin θ₂ = 0 ∧ p = 0`. -/
theorem dpendVectorField_eq_zero_iff {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (θ p : EuclideanSpace ℝ (Fin 2)) :
    dpendVectorField α σ (θ, p) = 0 ↔
      Real.sin (θ 0) = 0 ∧ Real.sin (θ 1) = 0 ∧ p = 0 := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [dpendVectorField_fst, Prod.fst_zero] at h1
    have hp0 : p = 0 := by
      have hmul : dpendInvMassMatrix α σ (Real.cos (θ 1 - θ 0)) *ᵥ p.ofLp = 0 := by
        simpa using congrArg WithLp.ofLp h1
      have hquad : p.ofLp ⬝ᵥ (dpendInvMassMatrix α σ (Real.cos (θ 1 - θ 0)) *ᵥ p.ofLp) = 0 := by
        rw [hmul, dotProduct_zero]
      have hle := dpendInvMassLowerBound_mul_norm_sq_le hα hσ
        (Real.abs_cos_le_one (θ 1 - θ 0)) p
      rw [hquad] at hle
      have hlb := dpendInvMassLowerBound_pos hα hσ
      have hnsq : ‖p‖ ^ 2 ≤ 0 := by nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnsq (sq_nonneg _)))
    subst hp0
    simp only [dpendVectorField_snd, Prod.snd_zero] at h2
    have hαs : α * (1 + σ) ≠ 0 := mul_ne_zero hα.ne' (by linarith)
    have c0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h2
    have c1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h2
    have hmul0 : Real.sin (θ 0) = 0 := by
      have hz : -(α * (1 + σ) * Real.sin (θ 0)) = 0 := by
        simpa [Matrix.mulVec, dotProduct] using c0
      exact (mul_eq_zero.mp (neg_eq_zero.mp hz)).resolve_left hαs
    have hmul1 : Real.sin (θ 1) = 0 := by
      have hz : -Real.sin (θ 1) = 0 := by
        simpa [Matrix.mulVec, dotProduct] using c1
      exact neg_eq_zero.mp hz
    exact ⟨hmul0, hmul1, rfl⟩
  · rintro ⟨h0, h1, rfl⟩; ext i <;> fin_cases i <;> simp [h0, h1]

/-- Exact second derivative formula for `dpendPotential α σ`. -/
theorem fderiv_fderiv_dpendPotential_apply (α σ : ℝ) (θ u v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (dpendPotential α σ)) θ u v =
      α * (1 + σ) * Real.cos (θ 0) * (u 0 * v 0) + Real.cos (θ 1) * (u 1 * v 1) := by
  let θ₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let θ₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hfd : fderiv ℝ (dpendPotential α σ) = fun w ↦
      innerSL ℝ (WithLp.toLp 2 ![α * (1 + σ) * Real.sin (w 0), Real.sin (w 1)]) :=
    funext fun w ↦ (hasFDerivAt_dpendPotential α σ w).fderiv
  have hs0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ α * (1 + σ) * Real.sin (w 0))
      ((α * (1 + σ) * Real.cos (θ 0)) • θ₀) θ := by
    have h := ((Real.hasDerivAt_sin (θ 0)).comp_hasFDerivAt θ θ₀.hasFDerivAt).const_mul
      (α * (1 + σ))
    refine h.congr_fderiv ?_; ext w; simp [mul_assoc]
  have hs1 : HasFDerivAt (Real.sin ∘ θ₁) (Real.cos (θ 1) • θ₁) θ :=
    (Real.hasDerivAt_sin (θ 1)).comp_hasFDerivAt θ θ₁.hasFDerivAt
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![α * (1 + σ) * Real.sin (w 0), Real.sin (w 1)]) =
      fun w ↦ (α * (1 + σ) * Real.sin (w 0)) • e₀ + (Real.sin (w 1)) • e₁ := by
    funext w; ext i; fin_cases i <;> simp [e₀, e₁]
  have hvec : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![α * (1 + σ) * Real.sin (w 0), Real.sin (w 1)])
      (((α * (1 + σ) * Real.cos (θ 0)) • θ₀).smulRight e₀ +
       (Real.cos (θ 1) • θ₁).smulRight e₁) θ := by
    rw [heq]; exact (hs0.smul_const e₀).add (hs1.smul_const e₁)
  have hclm := (innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp θ hvec
  rw [hfd]
  have hcomp : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦
      innerSL ℝ (WithLp.toLp 2 ![α * (1 + σ) * Real.sin (w 0), Real.sin (w 1)])) θ =
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))).comp
        (((α * (1 + σ) * Real.cos (θ 0)) • θ₀).smulRight e₀ +
         (Real.cos (θ 1) • θ₁).smulRight e₁) := hclm.fderiv
  rw [hcomp]; simp [e₀, e₁, θ₀, θ₁, PiLp.inner_apply]; ring

/-- Hessian quadratic form of `dpendPotential α σ`. -/
theorem hessianQuadraticForm_dpendPotential (α σ : ℝ) (θ u : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.hessianQuadraticForm (dpendPotential α σ) θ u =
      α * (1 + σ) * Real.cos (θ 0) * u 0 ^ 2 + Real.cos (θ 1) * u 1 ^ 2 := by
  rw [TauCeti.hessianQuadraticForm_apply, fderiv_fderiv_dpendPotential_apply]
  ring

private lemma isNondegenerateCriticalPoint_dpendPotential {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hcrit : fderiv ℝ (dpendPotential α σ) θ = 0) :
    TauCeti.IsNondegenerateCriticalPoint (dpendPotential α σ) θ := by
  obtain ⟨hs0, hs1⟩ := (fderiv_dpendPotential_eq_zero_iff hα.ne' hσ θ).mp hcrit
  have hc0 : Real.cos (θ 0) ≠ 0 := by
    rcases Real.sin_eq_zero_iff_cos_eq.mp hs0 with h | h <;> rw [h] <;> norm_num
  have hc1 : Real.cos (θ 1) ≠ 0 := by
    rcases Real.sin_eq_zero_iff_cos_eq.mp hs1 with h | h <;> rw [h] <;> norm_num
  have hαs : α * (1 + σ) ≠ 0 := mul_ne_zero hα.ne' (by linarith)
  refine TauCeti.isNondegenerateCriticalPoint_iff_separatingLeft.mpr
    ⟨(contDiff_dpendPotential α σ).contDiffAt, hcrit,
      (ContinuousLinearMap.separatingLeft_toBilinForm_iff_injective _).mpr fun u v huv ↦ ?_⟩
  rw [← sub_eq_zero]
  have hzero : fderiv ℝ (fderiv ℝ (dpendPotential α σ)) θ (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have h0 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single 0 1)) hzero
  have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single 1 1)) hzero
  rw [fderiv_fderiv_dpendPotential_apply] at h0 h1
  simp only [zero_apply, PiLp.single_apply] at h0 h1
  norm_num at h0 h1
  have hz0 : α * (1 + σ) * Real.cos (θ 0) * (u 0 - v 0) = 0 := by
    rcases h0 with ((rfl | h1s) | hc) | huv0 <;> simp [*]
  have hz1 : Real.cos (θ 1) * (u 1 - v 1) = 0 := by
    rcases h1 with hc | huv1 <;> simp [*]
  ext i; fin_cases i
  · exact (mul_eq_zero.mp hz0).resolve_left (mul_ne_zero hαs hc0)
  · exact (mul_eq_zero.mp hz1).resolve_left hc1

private lemma morseIndex_dpendPotential_of_cos {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hcrit : fderiv ℝ (dpendPotential α σ) θ = 0)
    (c₀ c₁ : ℝ) (hc₀ : Real.cos (θ 0) = c₀) (hc₁ : Real.cos (θ 1) = c₁)
    (hc : (c₀ = 1 ∧ c₁ = 1) ∨ (c₀ = 1 ∧ c₁ = -1) ∨ (c₀ = -1 ∧ c₁ = 1) ∨
      (c₀ = -1 ∧ c₁ = -1)) :
    TauCeti.morseIndex (dpendPotential α σ) θ =
      (if c₀ = 1 then 0 else 1) + (if c₁ = 1 then 0 else 1) := by
  have hnd := isNondegenerateCriticalPoint_dpendPotential hα hσ hcrit
  have hαs : 0 < α * (1 + σ) := by positivity
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he0_ne : e₀ ≠ 0 := by simp [e₀]
  have he1_ne : e₁ ≠ 0 := by simp [e₁]
  have hle : TauCeti.morseIndex (dpendPotential α σ) θ ≤ 2 := by
    simpa using TauCeti.morseIndex_le_finrank (f := dpendPotential α σ) (x := θ)
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [↓reduceIte, add_zero]
    refine TauCeti.morseIndex_eq_zero_of_posDef fun u hu ↦ ?_
    rw [hessianQuadraticForm_dpendPotential, hc₀, hc₁, mul_one, one_mul]
    have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h; rw [not_or, not_not, not_not] at h
      exact hu (by ext i; fin_cases i <;> simp [h.1, h.2])
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos hαs (sq_pos_iff.mpr h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hαs.le (sq_nonneg _)) (sq_pos_iff.mpr h)
  · norm_num
    have h0 : TauCeti.morseIndex (dpendPotential α σ) θ ≠ 0 := fun h ↦ by
      have hp := (hnd.hessianQuadraticForm_posDef_iff_morseIndex_eq_zero.mpr h) e₁ he1_ne
      rw [hessianQuadraticForm_dpendPotential, hc₀, hc₁] at hp
      simp only [e₁, PiLp.single_apply] at hp; norm_num at hp
    have h2 : TauCeti.morseIndex (dpendPotential α σ) θ ≠ 2 := fun h ↦ by
      have hn := ((TauCeti.neg_hessianQuadraticForm_posDef_iff_morseIndex_eq_finrank
        (f := dpendPotential α σ) (x := θ)).mpr (by rw [h, finrank_euclideanSpace_fin])) e₀ he0_ne
      rw [neg_apply, hessianQuadraticForm_dpendPotential, hc₀, hc₁] at hn
      simp only [e₀, PiLp.single_apply] at hn; norm_num at hn; linarith
    omega
  · norm_num
    have h0 : TauCeti.morseIndex (dpendPotential α σ) θ ≠ 0 := fun h ↦ by
      have hp := (hnd.hessianQuadraticForm_posDef_iff_morseIndex_eq_zero.mpr h) e₀ he0_ne
      rw [hessianQuadraticForm_dpendPotential, hc₀, hc₁] at hp
      simp only [e₀, PiLp.single_apply] at hp; norm_num at hp; linarith
    have h2 : TauCeti.morseIndex (dpendPotential α σ) θ ≠ 2 := fun h ↦ by
      have hn := ((TauCeti.neg_hessianQuadraticForm_posDef_iff_morseIndex_eq_finrank
        (f := dpendPotential α σ) (x := θ)).mpr (by rw [h, finrank_euclideanSpace_fin])) e₁ he1_ne
      rw [neg_apply, hessianQuadraticForm_dpendPotential, hc₀, hc₁] at hn
      simp only [e₁, PiLp.single_apply] at hn; norm_num at hn
    omega
  · norm_num
    have hneg : (-TauCeti.hessianQuadraticForm (dpendPotential α σ) θ).PosDef := fun u hu ↦ by
      rw [neg_apply, hessianQuadraticForm_dpendPotential, hc₀, hc₁]
      have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
        by_contra h; rw [not_or, not_not, not_not] at h
        exact hu (by ext i; fin_cases i <;> simp [h.1, h.2])
      rcases hne with h | h
      · have hp : 0 < α * (1 + σ) * u 0 ^ 2 := mul_pos hαs (sq_pos_iff.mpr h)
        nlinarith [sq_nonneg (u 1)]
      · have hp : 0 < u 1 ^ 2 := sq_pos_iff.mpr h
        nlinarith [mul_nonneg hαs.le (sq_nonneg (u 0))]
    simpa [finrank_euclideanSpace_fin] using
      (TauCeti.neg_hessianQuadraticForm_posDef_iff_morseIndex_eq_finrank
        (f := dpendPotential α σ) (x := θ)).mp hneg

/-- **Complete critical-point classification of `dpendPotential α σ`**:
every critical point satisfies `sin θ₁ = 0 ∧ sin θ₂ = 0`, is nondegenerate, and falls into one of
the four Morse classes (`morseIndex = 0` minimum, `morseIndex = 1` saddles of both orientations
with explicit opposite Hessian signs along the coordinate axes, and `morseIndex = 2` saddle /
local maximum). -/
theorem dpendPotential_criticalPoint_classification {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (dpendPotential α σ) θ = 0 ↔
      Real.sin (θ 0) = 0 ∧ Real.sin (θ 1) = 0 ∧
        TauCeti.IsNondegenerateCriticalPoint (dpendPotential α σ) θ ∧
        ((Real.cos (θ 0) = 1 ∧ Real.cos (θ 1) = 1 ∧
            TauCeti.morseIndex (dpendPotential α σ) θ = 0 ∧
            ∀ u ≠ 0, 0 < TauCeti.hessianQuadraticForm (dpendPotential α σ) θ u) ∨
          (Real.cos (θ 0) = 1 ∧ Real.cos (θ 1) = -1 ∧
            TauCeti.morseIndex (dpendPotential α σ) θ = 1 ∧
            0 < TauCeti.hessianQuadraticForm (dpendPotential α σ) θ (EuclideanSpace.single 0 1) ∧
            TauCeti.hessianQuadraticForm (dpendPotential α σ) θ (EuclideanSpace.single 1 1) < 0) ∨
          (Real.cos (θ 0) = -1 ∧ Real.cos (θ 1) = 1 ∧
            TauCeti.morseIndex (dpendPotential α σ) θ = 1 ∧
            TauCeti.hessianQuadraticForm (dpendPotential α σ) θ (EuclideanSpace.single 0 1) < 0 ∧
            0 < TauCeti.hessianQuadraticForm (dpendPotential α σ) θ (EuclideanSpace.single 1 1)) ∨
          (Real.cos (θ 0) = -1 ∧ Real.cos (θ 1) = -1 ∧
            TauCeti.morseIndex (dpendPotential α σ) θ = 2 ∧
            ∀ u ≠ 0, TauCeti.hessianQuadraticForm (dpendPotential α σ) θ u < 0)) := by
  constructor
  · intro hcrit
    obtain ⟨hs0, hs1⟩ := (fderiv_dpendPotential_eq_zero_iff hα.ne' hσ θ).mp hcrit
    refine ⟨hs0, hs1, isNondegenerateCriticalPoint_dpendPotential hα hσ hcrit, ?_⟩
    have hαs : 0 < α * (1 + σ) := by positivity
    rcases Real.sin_eq_zero_iff_cos_eq.mp hs0 with hc0 | hc0 <;>
      rcases Real.sin_eq_zero_iff_cos_eq.mp hs1 with hc1 | hc1
    · left
      have hidx := morseIndex_dpendPotential_of_cos hα hσ hcrit 1 1 hc0 hc1 (Or.inl ⟨rfl, rfl⟩)
      refine ⟨hc0, hc1, by simpa using hidx, fun u hu ↦ ?_⟩
      rw [hessianQuadraticForm_dpendPotential, hc0, hc1, mul_one, one_mul]
      have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
        by_contra h; rw [not_or, not_not, not_not] at h
        exact hu (by ext i; fin_cases i <;> simp [h.1, h.2])
      rcases hne with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos hαs (sq_pos_iff.mpr h)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hαs.le (sq_nonneg _)) (sq_pos_iff.mpr h)
    · right; left
      have hidx := morseIndex_dpendPotential_of_cos hα hσ hcrit 1 (-1) hc0 hc1
        (Or.inr (Or.inl ⟨rfl, rfl⟩))
      norm_num at hidx
      exact ⟨hc0, hc1, hidx, by rw [hessianQuadraticForm_dpendPotential, hc0, hc1]; simpa using hαs,
        by rw [hessianQuadraticForm_dpendPotential, hc0, hc1]; simp⟩
    · right; right; left
      have hidx := morseIndex_dpendPotential_of_cos hα hσ hcrit (-1) 1 hc0 hc1
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      norm_num at hidx
      exact ⟨hc0, hc1, hidx, by rw [hessianQuadraticForm_dpendPotential, hc0, hc1]; simpa using hαs,
        by rw [hessianQuadraticForm_dpendPotential, hc0, hc1]; simp⟩
    · right; right; right
      have hidx := morseIndex_dpendPotential_of_cos hα hσ hcrit (-1) (-1) hc0 hc1
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      norm_num at hidx
      refine ⟨hc0, hc1, hidx, fun u hu ↦ ?_⟩
      rw [hessianQuadraticForm_dpendPotential, hc0, hc1]
      have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
        by_contra h; rw [not_or, not_not, not_not] at h
        exact hu (by ext i; fin_cases i <;> simp [h.1, h.2])
      rcases hne with h | h
      · have hp : 0 < α * (1 + σ) * u 0 ^ 2 := mul_pos hαs (sq_pos_iff.mpr h)
        nlinarith [sq_nonneg (u 1)]
      · have hp : 0 < u 1 ^ 2 := sq_pos_iff.mpr h
        nlinarith [mul_nonneg hαs.le (sq_nonneg (u 0))]
  · rintro ⟨hs0, hs1, -⟩
    exact (fderiv_dpendPotential_eq_zero_iff hα.ne' hσ θ).mpr ⟨hs0, hs1⟩

/-- The canonical critical points `(0, 0)`, `(0, π)`, `(π, 0)`, and `(π, π)` of
`dpendPotential α σ` have Morse indices `0`, `1`, `1`, and `2`, respectively. -/
theorem dpendPotential_canonical_critical_points {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    let θ₀₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let θ₀π : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.pi]
    let θπ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi, 0]
    let θππ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi, Real.pi]
    (fderiv ℝ (dpendPotential α σ) θ₀₀ = 0 ∧ TauCeti.morseIndex (dpendPotential α σ) θ₀₀ = 0) ∧
    (fderiv ℝ (dpendPotential α σ) θ₀π = 0 ∧ TauCeti.morseIndex (dpendPotential α σ) θ₀π = 1) ∧
    (fderiv ℝ (dpendPotential α σ) θπ₀ = 0 ∧ TauCeti.morseIndex (dpendPotential α σ) θπ₀ = 1) ∧
    (fderiv ℝ (dpendPotential α σ) θππ = 0 ∧ TauCeti.morseIndex (dpendPotential α σ) θππ = 2) := by
  intro θ₀₀ θ₀π θπ₀ θππ
  have c00 : fderiv ℝ (dpendPotential α σ) θ₀₀ = 0 :=
    (fderiv_dpendPotential_eq_zero_iff hα.ne' hσ θ₀₀).mpr ⟨by simp [θ₀₀], by simp [θ₀₀]⟩
  have c01 : fderiv ℝ (dpendPotential α σ) θ₀π = 0 :=
    (fderiv_dpendPotential_eq_zero_iff hα.ne' hσ θ₀π).mpr ⟨by simp [θ₀π], by simp [θ₀π]⟩
  have c10 : fderiv ℝ (dpendPotential α σ) θπ₀ = 0 :=
    (fderiv_dpendPotential_eq_zero_iff hα.ne' hσ θπ₀).mpr ⟨by simp [θπ₀], by simp [θπ₀]⟩
  have c11 : fderiv ℝ (dpendPotential α σ) θππ = 0 :=
    (fderiv_dpendPotential_eq_zero_iff hα.ne' hσ θππ).mpr ⟨by simp [θππ], by simp [θππ]⟩
  have m00 :=
    morseIndex_dpendPotential_of_cos hα hσ c00 1 1 (by simp [θ₀₀]) (by simp [θ₀₀]) (.inl ⟨rfl, rfl⟩)
  have m01 := morseIndex_dpendPotential_of_cos hα hσ c01 1 (-1)
    (by simp [θ₀π]) (by simp [θ₀π]) (.inr (.inl ⟨rfl, rfl⟩))
  have m10 := morseIndex_dpendPotential_of_cos hα hσ c10 (-1) 1
    (by simp [θπ₀]) (by simp [θπ₀]) (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  have m11 := morseIndex_dpendPotential_of_cos hα hσ c11 (-1) (-1)
    (by simp [θππ]) (by simp [θππ]) (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  norm_num at m00 m01 m10 m11
  exact ⟨⟨c00, m00⟩, ⟨c01, m01⟩, ⟨c10, m10⟩, ⟨c11, m11⟩⟩

/-- **Global forward existence, uniqueness, and energy conservation on `[0, ∞)`** for the
repaired double pendulum Hamiltonian flow (`ODE.exists_maximalSolutionOn_open` combined with the
a priori energy bound on `‖p(t)‖` and bounded velocity `‖θ'(t)‖`). -/
theorem dpend_existsUnique_globalForward {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      γ 0 = z₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivAt γ (dpendVectorField α σ (γ t)) t ∧
        dpendHamiltonian α σ (γ t) = dpendHamiltonian α σ z₀) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        δ 0 = z₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (dpendVectorField α σ (δ t)) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  have hv_c1 : ContDiffOn ℝ 1 (dpendVectorField α σ) univ :=
    (contDiff_dpendVectorField hα.ne' hσ).contDiffOn
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv_c1 (mem_univ z₀)
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      have hT_pos : 0 < sSup J :=
        lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
      have hIco_sub : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      have hH_const : ∀ t ∈ Ico 0 (sSup J), dpendHamiltonian α σ (γ t) = dpendHamiltonian α σ z₀ :=
        fun t ht ↦ by
          rw [← hγ0]
          exact dpendHamiltonian_eq_of_hasDerivWithinAt hα.ne' hσ isPreconnected_Ico
            (fun s hs ↦ (hγ_sol s (hIco_sub hs)).2.hasDerivWithinAt) ⟨le_rfl, hT_pos⟩ ht
      let lmin : ℝ := dpendInvMassLowerBound α σ
      have hlmin_pos : 0 < lmin := dpendInvMassLowerBound_pos hα hσ
      have hE_nn : 0 ≤ dpendHamiltonian α σ z₀ + α * (1 + σ) + 1 := by
        have hkin0 : 0 ≤ (1 / 2) * (z₀.2.ofLp ⬝ᵥ
            (dpendInvMassMatrix α σ (Real.cos (z₀.1 1 - z₀.1 0)) *ᵥ z₀.2.ofLp)) := by
          have := dpendInvMassLowerBound_mul_norm_sq_le hα hσ
            (Real.abs_cos_le_one (z₀.1 1 - z₀.1 0)) z₀.2
          nlinarith [sq_nonneg ‖z₀.2‖]
        have hpot0 := le_dpendPotential hα hσ z₀.1
        have hz0 : dpendHamiltonian α σ z₀ = (1 / 2) * (z₀.2.ofLp ⬝ᵥ
            (dpendInvMassMatrix α σ (Real.cos (z₀.1 1 - z₀.1 0)) *ᵥ z₀.2.ofLp)) +
            dpendPotential α σ z₀.1 := rfl
        linarith
      let Rp : ℝ := Real.sqrt (2 * (dpendHamiltonian α σ z₀ + α * (1 + σ) + 1) / lmin)
      have hRp_nn : 0 ≤ Rp := Real.sqrt_nonneg _
      have hp_bound : ∀ t ∈ Ico 0 (sSup J), ‖(γ t).2‖ ≤ Rp := fun t ht ↦ by
        have hH := hH_const t ht
        have hpot := le_dpendPotential hα hσ (γ t).1
        have hkin_lb := dpendInvMassLowerBound_mul_norm_sq_le hα hσ
          (Real.abs_cos_le_one ((γ t).1 1 - (γ t).1 0)) (γ t).2
        have hγt_eq : dpendHamiltonian α σ (γ t) = (1 / 2) * ((γ t).2.ofLp ⬝ᵥ
            (dpendInvMassMatrix α σ (Real.cos ((γ t).1 1 - (γ t).1 0)) *ᵥ (γ t).2.ofLp)) +
            dpendPotential α σ (γ t).1 := rfl
        exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hlmin_pos).mpr (by nlinarith))
      let Cθ : ℝ := dpendInvMassUpperBound α σ * Rp
      have hCθ_nn : 0 ≤ Cθ := mul_nonneg (dpendInvMassUpperBound_pos hα hσ).le hRp_nn
      have hθ_bound : ∀ t ∈ Ico 0 (sSup J), ‖(γ t).1‖ ≤ ‖z₀.1‖ + Cθ * sSup J := fun t ht ↦ by
        have hsub_Icc : Icc 0 t ⊆ Ico 0 (sSup J) := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
        have hfst_d : ∀ s ∈ Icc 0 t,
            HasDerivWithinAt (fun r ↦ (γ r).1) ((dpendVectorField α σ (γ s)).1) (Icc 0 t) s :=
          fun s hs ↦ ((hasFDerivAt_fst (𝕜 := ℝ) (p := γ s)).comp_hasDerivAt s
            (hγ_sol s (hIco_sub (hsub_Icc hs))).2).hasDerivWithinAt
        have hfst_bd : ∀ s ∈ Icc 0 t, ‖(dpendVectorField α σ (γ s)).1‖ ≤ Cθ := fun s hs ↦ by
          rw [dpendVectorField_fst]
          exact (norm_toLp_dpendInvMassMatrix_mulVec_le hα hσ (Real.abs_cos_le_one _)
            (γ s).2).trans (mul_le_mul_of_nonneg_left (hp_bound s (hsub_Icc hs))
              (dpendInvMassUpperBound_pos hα hσ).le)
        have hmv := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
          hfst_d hfst_bd ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
        rw [sub_zero, hγ0, Real.norm_of_nonneg ht.1] at hmv
        have hnorm_t : ‖(γ t).1‖ - ‖z₀.1‖ ≤ ‖(γ t).1 - z₀.1‖ := norm_sub_norm_le _ _
        have hmul_t : Cθ * t ≤ Cθ * sSup J := mul_le_mul_of_nonneg_left ht.2.le hCθ_nn
        linarith
      let R : ℝ := max (‖z₀.1‖ + Cθ * sSup J) Rp
      let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) R
      have htrap : ∀ t ∈ Ico 0 (sSup J), γ t ∈ K := fun t ht ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        exact max_le ((hθ_bound t ht).trans (le_max_left _ _))
          ((hp_bound t ht).trans (le_max_right _ _))
      obtain ⟨t, ht_Ioo, ht_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hT_pos)
        (hescape hbdd K (isCompact_closedBall _ _) (subset_univ _))).exists
      exact ht_notK (htrap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
    intro t ht
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  refine ⟨γ, hγ0, fun t ht ↦ ⟨(hγ_sol t (hIci_sub ht)).2, ?_⟩, fun δ hδ0 hδ ↦ ?_⟩
  · rw [← hγ0]
    exact dpendHamiltonian_eq_of_hasDerivWithinAt hα.ne' hσ isPreconnected_Ici
      (fun s hs ↦ (hγ_sol s (hIci_sub hs)).2.hasDerivWithinAt) le_rfl ht
  · exact ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv_c1 (fun s hs ↦ ⟨mem_univ _, hδ s hs⟩)
      (fun s hs ↦ ⟨mem_univ _, (hγ_sol s (hIci_sub hs)).2.hasDerivWithinAt⟩)
      (hδ0.trans hγ0.symm)

/-! ### 4. Source Erratum Counterexample and `9 × 9` Parameter Grid -/

/-- **Erratum 3 counterexample**: at the `(0, 0)` grid parameters `α = 1`,
`σ = 1` and phase point `θ = (0, π / 2)`, `p = (1, 1)`, the literally printed vector field
`dpendPrintedVectorField 1 1` (using `[1, -1]` in the momentum kinetic-gradient term) does not
agree with the Hamiltonian vector field of `dpendHamiltonian 1 1`, yields
`dH(X_printed) = 1 / 2 ≠ 0`, and admits an integral curve along which energy fails to be conserved
(`d/dt H(γ t)|_{t=0} = 1 / 2` for every curve passing through `(θ, p)` with velocity
`dpendPrintedVectorField 1 1`). -/
theorem erratum_dpend_ham_eqs_printed :
    let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.pi / 2]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    dpendPrintedVectorField 1 1 (θ, p) ≠
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
          (dpendHamiltonian 1 1) (θ, p) ∧
      fderiv ℝ (dpendHamiltonian 1 1) (θ, p) (dpendPrintedVectorField 1 1 (θ, p)) = 1 / 2 ∧
      (∀ γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        γ 0 = (θ, p) →
        HasDerivAt γ (dpendPrintedVectorField 1 1 (γ 0)) 0 →
        HasDerivAt (fun t ↦ dpendHamiltonian 1 1 (γ t)) (1 / 2) 0) ∧
      ∃ (J : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        IsOpen J ∧ (0 : ℝ) ∈ J ∧ γ 0 = (θ, p) ∧
        (∀ t ∈ J, HasDerivAt γ (dpendPrintedVectorField 1 1 (γ t)) t) ∧
        HasDerivAt (fun t ↦ dpendHamiltonian 1 1 (γ t)) (1 / 2) 0 ∧
        ∃ t ∈ J, dpendHamiltonian 1 1 (γ t) ≠ dpendHamiltonian 1 1 (θ, p) := by
  intro θ p
  have hΔθ : θ 1 - θ 0 = Real.pi / 2 := by simp [θ]
  have hx0 : Real.cos (θ 1 - θ 0) = 0 := by rw [hΔθ, Real.cos_pi_div_two]
  have hs0 : Real.sin (θ 1 - θ 0) = 1 := by rw [hΔθ, Real.sin_pi_div_two]
  have hC0 : dpendCMatrix 1 1 0 =
      Matrix.of fun i j ↦ if i = j then (0 : ℝ) else -(1 / 2 : ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dpendCMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hquadC : p.ofLp ⬝ᵥ (dpendCMatrix 1 1 0 *ᵥ p.ofLp) = -1 := by
    rw [hC0]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, p]
    norm_num
  have hpr_snd : (dpendPrintedVectorField 1 1 (θ, p)).2 = WithLp.toLp 2 ![-(1 / 2), -(1 / 2)] := by
    ext i
    fin_cases i
    · simp [dpendPrintedVectorField_snd, hquadC, θ]
    · simp [dpendPrintedVectorField_snd, hquadC, θ]; norm_num
  have hrep_snd : (dpendVectorField 1 1 (θ, p)).2 = WithLp.toLp 2 ![1 / 2, -(3 / 2)] := by
    ext i
    fin_cases i
    · simp [dpendVectorField_snd, hquadC, θ]
    · simp [dpendVectorField_snd, hquadC, θ]; norm_num
  have hne : dpendPrintedVectorField 1 1 (θ, p) ≠
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (dpendHamiltonian 1 1) (θ, p) := by
    rw [stdSymplecticForm_hamiltonianVectorField_dpendHamiltonian one_ne_zero zero_lt_one]
    intro heq
    have hsnd := congrArg (fun z ↦ z.2 0) heq
    rw [hpr_snd, hrep_snd] at hsnd
    norm_num at hsnd
  have hfderiv : fderiv ℝ (dpendHamiltonian 1 1) (θ, p) (dpendPrintedVectorField 1 1 (θ, p)) =
      1 / 2 := by
    have hf := hasFDerivAt_dpendHamiltonian (α := 1) (σ := 1) one_ne_zero zero_lt_one (θ, p)
    rw [hf.fderiv]
    have hM0 : WithLp.toLp 2 (dpendInvMassMatrix 1 1 0 *ᵥ p.ofLp) =
        WithLp.toLp 2 ![1 / 2, 1] := by
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p]; norm_num
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p]
    simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, dpendPrintedVectorField_fst,
      dpendVectorField_fst, hx0, hM0, hpr_snd, hrep_snd, PiLp.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hcurve : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      γ 0 = (θ, p) →
      HasDerivAt γ (dpendPrintedVectorField 1 1 (γ 0)) 0 →
      HasDerivAt (fun t ↦ dpendHamiltonian 1 1 (γ t)) (1 / 2) 0 := by
    intro γ hγ0 hγd
    have hH_fd := hasFDerivAt_dpendHamiltonian (α := 1) (σ := 1) one_ne_zero zero_lt_one (γ 0)
    have hcomp := hH_fd.comp_hasDerivAt 0 hγd
    rw [← hH_fd.fderiv, hγ0, hfderiv] at hcomp
    exact hcomp
  have hpr_c1 : ContDiffOn ℝ 1 (dpendPrintedVectorField 1 1) univ := by
    let θ₀ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
    let θ₁ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
    let p₀ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ _ _)
    let p₁ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ _ _)
    have hc : ContDiff ℝ 1 (fun z ↦ Real.cos (θ₁ z - θ₀ z)) :=
      Real.contDiff_cos.comp (θ₁.contDiff.sub θ₀.contDiff)
    have hden : ContDiff ℝ 1 (fun z ↦ (1 + (1 : ℝ) - Real.cos (θ₁ z - θ₀ z) ^ 2)⁻¹) :=
      (contDiff_const.sub (hc.pow 2)).inv fun z ↦
        (one_add_sub_sq_pos zero_lt_one (Real.abs_cos_le_one _)).ne'
    have hinv : ∀ i j : Fin 2, ContDiff ℝ 1 (fun z ↦
        dpendInvMassMatrix 1 1 (Real.cos (θ₁ z - θ₀ z)) i j) := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp only []
      · exact hden.mul contDiff_const
      · exact hden.mul (hc.neg.div_const 1)
      · exact hden.mul (hc.neg.div_const 1)
      · exact hden.mul contDiff_const
    have hC : ∀ i j : Fin 2, ContDiff ℝ 1 (fun z ↦
        dpendCMatrix 1 1 (Real.cos (θ₁ z - θ₀ z)) i j) := fun i j ↦ by
      have hexp : (fun z ↦ dpendCMatrix 1 1 (Real.cos (θ₁ z - θ₀ z)) i j) = fun z ↦
          ∑ k : Fin 2, ∑ l : Fin 2,
            (-(dpendInvMassMatrix 1 1 (Real.cos (θ₁ z - θ₀ z)) i k)) * dpendMassDeriv 1 k l *
              dpendInvMassMatrix 1 1 (Real.cos (θ₁ z - θ₀ z)) l j := funext fun z ↦ by
        simp only [dpendCMatrix_def, Matrix.mul_apply, Matrix.neg_apply, Finset.sum_mul]
        exact Finset.sum_comm
      rw [hexp]
      exact ContDiff.sum fun k _ ↦ ContDiff.sum fun l _ ↦
        ((hinv i k).neg.mul contDiff_const).mul (hinv l j)
    have hquad_c1 : ContDiff ℝ 1 (fun z ↦
        z.2.ofLp ⬝ᵥ (dpendCMatrix 1 1 (Real.cos (θ₁ z - θ₀ z)) *ᵥ z.2.ofLp)) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      exact (p₀.contDiff.mul (((hC 0 0).mul p₀.contDiff).add ((hC 0 1).mul p₁.contDiff))).add
        (p₁.contDiff.mul (((hC 1 0).mul p₀.contDiff).add ((hC 1 1).mul p₁.contDiff)))
    have hdiff_c1 : ContDiff ℝ 1 (fun z ↦
        dpendPrintedVectorField 1 1 z - dpendVectorField 1 1 z) := by
      have hsub : (fun z ↦ dpendPrintedVectorField 1 1 z - dpendVectorField 1 1 z) =
          fun z ↦ ((0 : EuclideanSpace ℝ (Fin 2)),
            (Real.sin (θ₁ z - θ₀ z) *
              (z.2.ofLp ⬝ᵥ (dpendCMatrix 1 1 (Real.cos (θ₁ z - θ₀ z)) *ᵥ z.2.ofLp))) •
              WithLp.toLp 2 ![1, -1]) := funext fun z ↦ by
        ext i <;> fin_cases i <;> simp [dpendPrintedVectorField, dpendVectorField, θ₀, θ₁] <;> ring
      rw [hsub]
      refine contDiff_const.prodMk (((Real.contDiff_sin.comp (θ₁.contDiff.sub θ₀.contDiff)).mul
        hquad_c1).smul contDiff_const)
    have hpr_eq : dpendPrintedVectorField 1 1 =
        fun z ↦ (dpendPrintedVectorField 1 1 z - dpendVectorField 1 1 z) +
          dpendVectorField 1 1 z := funext fun z ↦ by simp
    rw [hpr_eq]
    exact (hdiff_c1.add (contDiff_dpendVectorField one_ne_zero zero_lt_one)).contDiffOn
  obtain ⟨J, γ, hJ_open, -, h0J, hγ0, hγ_sol, -⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hpr_c1 (mem_univ (θ, p))
  have hγ_deriv0 : HasDerivAt (fun t ↦ dpendHamiltonian 1 1 (γ t)) (1 / 2) 0 :=
    hcurve γ hγ0 (by simpa [hγ0] using (hγ_sol 0 h0J).2)
  have hnot_const : ∃ t ∈ J, dpendHamiltonian 1 1 (γ t) ≠ dpendHamiltonian 1 1 (θ, p) := by
    by_contra hconst; push Not at hconst
    have hev : (fun t ↦ dpendHamiltonian 1 1 (γ t)) =ᶠ[𝓝 0]
        fun _ ↦ dpendHamiltonian 1 1 (θ, p) :=
      Filter.eventually_of_mem (hJ_open.mem_nhds h0J) hconst
    have h0eq : (0 : ℝ) = 1 / 2 :=
      ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev).unique hγ_deriv0
    norm_num at h0eq
  exact ⟨hne, hfderiv, hcurve, J, γ, hJ_open, h0J, hγ0, fun t ht ↦ (hγ_sol t ht).2,
    hγ_deriv0, hnot_const⟩

/-- Exponent range `{-4, -3, -2, -1, 0, 1, 2, 3, 4}` for the `9 × 9` parameter grid of
`\label{ham_eqs}` (`manuscript.tex`, line 496). -/
def dpendGridExponents : Finset ℤ := Finset.Icc (-4 : ℤ) 4

theorem dpendGridExponents_def : dpendGridExponents = Finset.Icc (-4 : ℤ) 4 := rfl

theorem dpendGridExponents_card : dpendGridExponents.card = 9 := by decide

/-- The `9 × 9` parameter grid `{(2^i, 2^j) | i, j ∈ {-4, …, 4}}` of dimensionless double
pendulum configurations used in `arXiv:2407.18831` (`manuscript.tex`, line 496). -/
noncomputable def dpendParameterGrid : Finset (ℝ × ℝ) :=
  (dpendGridExponents ×ˢ dpendGridExponents).image fun k ↦ ((2 : ℝ) ^ k.1, (2 : ℝ) ^ k.2)

theorem dpendParameterGrid_def :
    dpendParameterGrid =
      (dpendGridExponents ×ˢ dpendGridExponents).image fun k ↦ ((2 : ℝ) ^ k.1, (2 : ℝ) ^ k.2) :=
  rfl

/-- All `81` parameter pairs are distinct, so `dpendParameterGrid.card = 81`. -/
theorem dpendParameterGrid_card : dpendParameterGrid.card = 81 := by
  rw [dpendParameterGrid_def, Finset.card_image_of_injective]
  · rw [Finset.card_product, dpendGridExponents_card]
  · intro a b hab
    rw [Prod.mk.injEq] at hab
    exact Prod.ext
      (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hab.1)
      (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hab.2)

/-- Every `(α, σ)` in the `81`-point parameter grid satisfies `0 < α` and `0 < σ`. -/
theorem dpendParameterGrid_pos {α σ : ℝ} (h : (α, σ) ∈ dpendParameterGrid) :
    0 < α ∧ 0 < σ := by
  rw [dpendParameterGrid_def, Finset.mem_image] at h
  obtain ⟨⟨i, j⟩, _, hij⟩ := h; rw [Prod.mk.injEq] at hij; rw [← hij.1, ← hij.2]
  exact ⟨zpow_pos zero_lt_two i, zpow_pos zero_lt_two j⟩

/-- The `(0, 0)` grid configuration `(α, σ) = (1, 1)` belongs to `dpendParameterGrid`. -/
theorem one_one_mem_dpendParameterGrid : ((1 : ℝ), (1 : ℝ)) ∈ dpendParameterGrid := by
  rw [dpendParameterGrid_def, Finset.mem_image]
  refine ⟨(0, 0), Finset.mem_product.mpr ⟨?_, ?_⟩, by simp⟩ <;> simp [dpendGridExponents_def]
end Papers.arxiv_2407_18831
