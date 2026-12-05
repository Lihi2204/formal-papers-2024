module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimia Kazemian, Yahya Sattar, Sarah Dean,
   "Random Features Approximation for Control-Affine Systems", arXiv:2406.06514 (v1),
   https://arxiv.org/abs/2406.06514v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2406_06514.CertificateControl
public import Papers.arxiv_2406_06514.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Planar Two-Link Double Inverted Pendulum Euler–Lagrange Dynamics and Quadratic CLF

Formalization of Sections 3.3, 4 (simulation setup), and Appendix E (E.1–E.4:
, , ,
) of `arXiv:2406.06514v1` (*Random Features Approximation for
Control-Affine Systems*, Kazemian–Sattar–Dean, L4DC 2024) under standard Lean axioms:

1. **Manipulator inertia matrix symmetry, determinant, and positive definiteness**:
   `dipInertiaMatrix_isSymm`, `dipInertiaMatrix_det_eq`, `dipInertiaMatrix_det_pos`,
   `dipInertiaMatrix_posDef`.
2. **Euler–Lagrange derivation from kinetic and potential energy to manipulator and control-affine
   equations**:
   `dipKineticEnergy_eq_quad`, `dipEulerLagrange_eq_manipulator`, `dipEulerLagrange_trajectory`,
   `dipDynamics`, `dipResidualDynamics`, `dipResidualDynamics_rhs`, `dipResidual_lieDeriv_eq`,
   `isAffineInControl_dipResidual_lieDeriv`, `dipManipulator_equiv_dipDynamics`,
   `dipNominalFeedbackLinearizing`, `dipFeedbackLinearizingLaw`,
   `dipDynamics_eq_of_feedbackLinearizing`, `dipDynamics_eq_of_feedbackLinearizing_state`,
   `dipDynamics_eq_of_feedbackLinearizingLaw`.
3. **Input-matrix actuation rank-one counterexample**:
   `erratum_dip_input_matrix_counterexample`.
4. **Quadratic control Lyapunov function positive definiteness, gradient, global CLF validity,
   intended-domain inhabitation, and slack-relaxed CCF-QP uniqueness**:
   `dipClfMatrix_isSymm`, `dipClfMatrix_posDef`, `dipQuadClf_eq`, `hasGradientAt_dipQuadClf`,
   `dipQuadClf_zero`, `dipQuadClf_pos`, `dipQuadClf_isValidClf`,
   `dip_joint_domain_inhabited`, `dip_benchmark_domain_witness`,
   `dipNominalSlackQp_existsUnique`, `dipResidualSlackQp_existsUnique`.

## Main declarations

* `Papers.arxiv_2406_06514.dipInertiaMatrix_isSymm`,
  `Papers.arxiv_2406_06514.dipInertiaMatrix_det_eq`,
  `Papers.arxiv_2406_06514.dipInertiaMatrix_det_pos`,
  `Papers.arxiv_2406_06514.dipInertiaMatrix_posDef`.
* `Papers.arxiv_2406_06514.dipKineticEnergy_eq_quad`,
  `Papers.arxiv_2406_06514.dipEulerLagrange_eq_manipulator`,
  `Papers.arxiv_2406_06514.dipEulerLagrange_trajectory`,
  `Papers.arxiv_2406_06514.dipDynamics`,
  `Papers.arxiv_2406_06514.dipResidualDynamics`,
  `Papers.arxiv_2406_06514.dipResidualDynamics_rhs`,
  `Papers.arxiv_2406_06514.dipResidual_lieDeriv_eq`,
  `Papers.arxiv_2406_06514.isAffineInControl_dipResidual_lieDeriv`,
  `Papers.arxiv_2406_06514.dipManipulator_equiv_dipDynamics`,
  `Papers.arxiv_2406_06514.dipNominalFeedbackLinearizing`,
  `Papers.arxiv_2406_06514.dipFeedbackLinearizingLaw`,
  `Papers.arxiv_2406_06514.dipDynamics_eq_of_feedbackLinearizing`,
  `Papers.arxiv_2406_06514.dipDynamics_eq_of_feedbackLinearizing_state`,
  `Papers.arxiv_2406_06514.dipDynamics_eq_of_feedbackLinearizingLaw`,
  `Papers.arxiv_2406_06514.erratum_dip_input_matrix_counterexample`.
* `Papers.arxiv_2406_06514.dipClfMatrix_isSymm`,
  `Papers.arxiv_2406_06514.dipClfMatrix_posDef`,
  `Papers.arxiv_2406_06514.dipQuadClf_eq`,
  `Papers.arxiv_2406_06514.hasGradientAt_dipQuadClf`,
  `Papers.arxiv_2406_06514.dipQuadClf_zero`,
  `Papers.arxiv_2406_06514.dipQuadClf_pos`,
  `Papers.arxiv_2406_06514.dipQuadClf_isValidClf`,
  `Papers.arxiv_2406_06514.dip_joint_domain_inhabited`,
  `Papers.arxiv_2406_06514.dip_benchmark_domain_witness`,
  `Papers.arxiv_2406_06514.dipNominalSlackQp_existsUnique`,
  `Papers.arxiv_2406_06514.dipResidualSlackQp_existsUnique`.

## Source correspondence

* `root.tex` (`arXiv:2406.06514v1`), Section 3.3, Section 4, and
  Appendix E (E.1–E.4: `sec:dipderivation`, `sec:ccf_modeling`, `sec:data_collection`,
  `sec:closed_loop`; Eqs. (15)–(18), the unnumbered Lagrange equations following Eq. (18), and
  Eqs. (19)–(24), including Eq. (23)).

## Formalization notes

See `Papers/arxiv_2406_06514/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2406_06514

open Finset InnerProductSpace Matrix Real
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Manipulator Inertia Matrix Properties -/

private lemma dipInertiaMatrix_eq_matrix (p : DoublePendulum) (θ₂ : ℝ) :
    dipInertiaMatrix p θ₂ =
      !![(p.m₁ + p.m₂) * p.l₁ ^ 2 + 2 * p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2,
          p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2;
        p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2,
          p.m₂ * p.l₂ ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma dipPaperInputVec_eq_matrix : dipPaperInputVec = !![(1 : ℝ); 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma dipClfMatrix_eq_matrix :
    dipClfMatrix =
      !![12, 0, 79 / 25, 0;
        0, 12, 0, 79 / 25;
        79 / 25, 0, 101 / 25, 0;
        0, 79 / 25, 0, 101 / 25] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma trueDoublePendulum_m₁ : trueDoublePendulum.m₁ = 1 :=
  rfl

private lemma nominalDoublePendulum_m₁ : nominalDoublePendulum.m₁ = 3 / 5 :=
  rfl

/-- The manipulator inertia matrix `dipInertiaMatrix p θ₂` is symmetric for all parameters and
joint angles. -/
theorem dipInertiaMatrix_isSymm (p : DoublePendulum) (θ₂ : ℝ) :
    (dipInertiaMatrix p θ₂).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Exact determinant formula
`det M(θ₂) = m₂ * l₁ ^ 2 * l₂ ^ 2 * (m₁ + m₂ * sin(θ₂) ^ 2)` for the double pendulum inertia
matrix. -/
theorem dipInertiaMatrix_det_eq (p : DoublePendulum) (θ₂ : ℝ) :
    Matrix.det (dipInertiaMatrix p θ₂) =
      p.m₂ * p.l₁ ^ 2 * p.l₂ ^ 2 * (p.m₁ + p.m₂ * (Real.sin θ₂) ^ 2) := by
  rw [dipInertiaMatrix_eq_matrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one]
  have hsc : Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ₂
  calc
    ((p.m₁ + p.m₂) * p.l₁ ^ 2 + 2 * p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2) *
          (p.m₂ * p.l₂ ^ 2) -
        (p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2) *
          (p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2)
      = p.m₂ * p.l₁ ^ 2 * p.l₂ ^ 2 * (p.m₁ + p.m₂ * (1 - Real.cos θ₂ ^ 2)) := by ring
    _ = p.m₂ * p.l₁ ^ 2 * p.l₂ ^ 2 * (p.m₁ + p.m₂ * (Real.sin θ₂) ^ 2) := by
        rw [← hsc]
        ring

/-- The determinant of `dipInertiaMatrix p θ₂` is strictly positive for all physical parameters
and joint angles. -/
theorem dipInertiaMatrix_det_pos (p : DoublePendulum) (θ₂ : ℝ) :
    0 < Matrix.det (dipInertiaMatrix p θ₂) := by
  rw [dipInertiaMatrix_det_eq]
  have hm₁ := p.hm₁
  have hm₂ := p.hm₂
  have hl₁ := p.hl₁
  have hl₂ := p.hl₂
  positivity

/-- The manipulator inertia matrix `dipInertiaMatrix p θ₂` is positive definite for all physical
parameters and joint angles. -/
theorem dipInertiaMatrix_posDef (p : DoublePendulum) (θ₂ : ℝ) :
    (dipInertiaMatrix p θ₂).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (dipInertiaMatrix_isSymm p θ₂)) ?_
  intro x hx
  have hquad : star x ⬝ᵥ (dipInertiaMatrix p θ₂ *ᵥ x) =
      p.m₁ * p.l₁ ^ 2 * (x 0) ^ 2 +
        p.m₂ * (p.l₁ * Real.cos θ₂ * x 0 + p.l₂ * (x 0 + x 1)) ^ 2 +
        p.m₂ * p.l₁ ^ 2 * (Real.sin θ₂) ^ 2 * (x 0) ^ 2 := by
    have hsc : Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ₂
    rw [dipInertiaMatrix_eq_matrix]
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
    calc
      x 0 * (((p.m₁ + p.m₂) * p.l₁ ^ 2 + 2 * p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ +
            p.m₂ * p.l₂ ^ 2) * x 0 +
          (p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2) * x 1) +
        x 1 * ((p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2) * x 0 +
          (p.m₂ * p.l₂ ^ 2) * x 1)
        = p.m₁ * p.l₁ ^ 2 * (x 0) ^ 2 +
            p.m₂ * (p.l₁ * Real.cos θ₂ * x 0 + p.l₂ * (x 0 + x 1)) ^ 2 +
            p.m₂ * p.l₁ ^ 2 * (1 - Real.cos θ₂ ^ 2) * (x 0) ^ 2 := by ring
      _ = p.m₁ * p.l₁ ^ 2 * (x 0) ^ 2 +
            p.m₂ * (p.l₁ * Real.cos θ₂ * x 0 + p.l₂ * (x 0 + x 1)) ^ 2 +
            p.m₂ * p.l₁ ^ 2 * (Real.sin θ₂) ^ 2 * (x 0) ^ 2 := by
          rw [← hsc]
          ring
  rw [hquad]
  have hm₁ := p.hm₁
  have hm₂ := p.hm₂
  have hl₁ := p.hl₁
  have hl₂ := p.hl₂
  have h1 : 0 ≤ p.m₁ * p.l₁ ^ 2 * (x 0) ^ 2 := by positivity
  have h2 : 0 ≤ p.m₂ * (p.l₁ * Real.cos θ₂ * x 0 + p.l₂ * (x 0 + x 1)) ^ 2 := by positivity
  have h3 : 0 ≤ p.m₂ * p.l₁ ^ 2 * (Real.sin θ₂) ^ 2 * (x 0) ^ 2 := by positivity
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := by
      intro h
      apply hx
      ext i
      fin_cases i <;> simp [hx0, h]
    have h2_pos : 0 < p.m₂ * (p.l₁ * Real.cos θ₂ * x 0 + p.l₂ * (x 0 + x 1)) ^ 2 := by
      rw [hx0, mul_zero, zero_add, zero_add]
      positivity
    linarith
  · have h1_pos : 0 < p.m₁ * p.l₁ ^ 2 * (x 0) ^ 2 := by positivity
    linarith

/-! ### 2. Euler–Lagrange Equations and Control-Affine State-Space Equivalence -/

/-- Quadratic form identity `dipKineticEnergy p θ₂ (dq 0) (dq 1) = (1 / 2) * dq ⬝ᵥ (M(θ₂) *ᵥ dq)`
for the double pendulum kinetic energy. -/
theorem dipKineticEnergy_eq_quad (p : DoublePendulum) (θ₂ : ℝ) (dq : Fin 2 → ℝ) :
    dipKineticEnergy p θ₂ (dq 0) (dq 1) =
      (1 / 2 : ℝ) * dotProduct dq (dipInertiaMatrix p θ₂ *ᵥ dq) := by
  rw [dipKineticEnergy_def, dotProduct, Fin.sum_univ_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, dipInertiaMatrix_apply, Fin.isValue,
    one_ne_zero, ↓reduceIte]
  ring

private lemma deriv_dipLagrangian_θ₁ (p : DoublePendulum) (θ₁ θ₂ dθ₁ dθ₂ : ℝ) :
    deriv (fun a ↦ dipLagrangian p a θ₂ dθ₁ dθ₂) θ₁ =
      (p.m₁ + p.m₂) * p.g * p.l₁ * Real.sin θ₁ + p.m₂ * p.g * p.l₂ * Real.sin (θ₁ + θ₂) := by
  have hcos1 : HasDerivAt (fun a ↦ Real.cos a) (-Real.sin θ₁) θ₁ := Real.hasDerivAt_cos θ₁
  have hcos12 : HasDerivAt (fun a ↦ Real.cos (a + θ₂)) (-Real.sin (θ₁ + θ₂)) θ₁ := by
    have hadd : HasDerivAt (fun a ↦ a + θ₂) 1 θ₁ := (hasDerivAt_id θ₁).add_const θ₂
    have hcomp := (Real.hasDerivAt_cos (θ₁ + θ₂)).comp θ₁ hadd
    simpa only [Function.comp_def, mul_one] using hcomp
  have hpot : HasDerivAt (fun a ↦ dipPotentialEnergy p a θ₂)
      (-((p.m₁ + p.m₂) * p.g * p.l₁ * Real.sin θ₁ +
        p.m₂ * p.g * p.l₂ * Real.sin (θ₁ + θ₂))) θ₁ := by
    simp only [dipPotentialEnergy_def]
    convert (hcos1.const_mul ((p.m₁ + p.m₂) * p.g * p.l₁)).add
      (hcos12.const_mul (p.m₂ * p.g * p.l₂)) using 1
    ring
  have hlag : HasDerivAt (fun a ↦ dipLagrangian p a θ₂ dθ₁ dθ₂)
      ((p.m₁ + p.m₂) * p.g * p.l₁ * Real.sin θ₁ + p.m₂ * p.g * p.l₂ * Real.sin (θ₁ + θ₂)) θ₁ := by
    simp only [dipLagrangian_def]
    convert (hasDerivAt_const θ₁ (dipKineticEnergy p θ₂ dθ₁ dθ₂)).sub hpot using 1
    ring
  exact hlag.deriv

private lemma deriv_dipLagrangian_θ₂ (p : DoublePendulum) (θ₁ θ₂ dθ₁ dθ₂ : ℝ) :
    deriv (fun b ↦ dipLagrangian p θ₁ b dθ₁ dθ₂) θ₂ =
      -p.m₂ * p.l₁ * p.l₂ * Real.sin θ₂ * dθ₁ ^ 2 -
        p.m₂ * p.l₁ * p.l₂ * Real.sin θ₂ * dθ₁ * dθ₂ +
        p.m₂ * p.g * p.l₂ * Real.sin (θ₁ + θ₂) := by
  have hcos2 : HasDerivAt (fun b ↦ Real.cos b) (-Real.sin θ₂) θ₂ := Real.hasDerivAt_cos θ₂
  have hcos12 : HasDerivAt (fun b ↦ Real.cos (θ₁ + b)) (-Real.sin (θ₁ + θ₂)) θ₂ := by
    have hadd : HasDerivAt (fun b ↦ θ₁ + b) 1 θ₂ := (hasDerivAt_id θ₂).const_add θ₁
    have hcomp := (Real.hasDerivAt_cos (θ₁ + θ₂)).comp θ₂ hadd
    simpa only [Function.comp_def, mul_one] using hcomp
  have hkin : HasDerivAt (fun b ↦ dipKineticEnergy p b dθ₁ dθ₂)
      (-p.m₂ * p.l₁ * p.l₂ * Real.sin θ₂ * dθ₁ ^ 2 -
        p.m₂ * p.l₁ * p.l₂ * Real.sin θ₂ * dθ₁ * dθ₂) θ₂ := by
    simp only [dipKineticEnergy_def]
    have ht1 := (((((hasDerivAt_const θ₂ ((p.m₁ + p.m₂) * p.l₁ ^ 2)).add
      (hcos2.const_mul (2 * p.m₂ * p.l₁ * p.l₂))).add
      (hasDerivAt_const θ₂ (p.m₂ * p.l₂ ^ 2))).const_mul (1 / 2 : ℝ)).mul_const (dθ₁ ^ 2))
    have ht2 := (((hcos2.const_mul (p.m₂ * p.l₁ * p.l₂)).add
      (hasDerivAt_const θ₂ (p.m₂ * p.l₂ ^ 2))).mul_const dθ₁).mul_const dθ₂
    convert (ht1.add ht2).add (hasDerivAt_const θ₂ ((1 / 2 : ℝ) * p.m₂ * p.l₂ ^ 2 * dθ₂ ^ 2))
      using 1
    ring
  have hpot : HasDerivAt (fun b ↦ dipPotentialEnergy p θ₁ b)
      (-(p.m₂ * p.g * p.l₂ * Real.sin (θ₁ + θ₂))) θ₂ := by
    simp only [dipPotentialEnergy_def]
    convert (hasDerivAt_const θ₂ ((p.m₁ + p.m₂) * p.g * p.l₁ * Real.cos θ₁)).add
      (hcos12.const_mul (p.m₂ * p.g * p.l₂)) using 1
    ring
  have hlag : HasDerivAt (fun b ↦ dipLagrangian p θ₁ b dθ₁ dθ₂)
      (-p.m₂ * p.l₁ * p.l₂ * Real.sin θ₂ * dθ₁ ^ 2 -
        p.m₂ * p.l₁ * p.l₂ * Real.sin θ₂ * dθ₁ * dθ₂ +
        p.m₂ * p.g * p.l₂ * Real.sin (θ₁ + θ₂)) θ₂ := by
    simp only [dipLagrangian_def]
    convert hkin.sub hpot using 1
    ring
  exact hlag.deriv

private lemma deriv_dipLagrangian_dθ₁ (p : DoublePendulum) (θ₁ θ₂ dθ₁ dθ₂ : ℝ) :
    deriv (fun v ↦ dipLagrangian p θ₁ θ₂ v dθ₂) dθ₁ =
      ((p.m₁ + p.m₂) * p.l₁ ^ 2 + 2 * p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2) * dθ₁ +
        (p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2) * dθ₂ := by
  simp only [dipLagrangian_def, dipKineticEnergy_def]
  have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * dθ₁) dθ₁ := by
    simpa using hasDerivAt_pow 2 dθ₁
  have hid : HasDerivAt (fun v : ℝ ↦ v) 1 dθ₁ := hasDerivAt_id dθ₁
  have hder :=
    (((hsq.const_mul ((1 / 2 : ℝ) * ((p.m₁ + p.m₂) * p.l₁ ^ 2 +
        2 * p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2))).add
      ((hid.const_mul (p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2)).mul_const dθ₂)).add
      (hasDerivAt_const dθ₁ ((1 / 2 : ℝ) * p.m₂ * p.l₂ ^ 2 * dθ₂ ^ 2))).sub
      (hasDerivAt_const dθ₁ (dipPotentialEnergy p θ₁ θ₂))
  convert hder.deriv using 1
  ring

private lemma deriv_dipLagrangian_dθ₂ (p : DoublePendulum) (θ₁ θ₂ dθ₁ dθ₂ : ℝ) :
    deriv (fun w ↦ dipLagrangian p θ₁ θ₂ dθ₁ w) dθ₂ =
      (p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2) * dθ₁ + p.m₂ * p.l₂ ^ 2 * dθ₂ := by
  simp only [dipLagrangian_def, dipKineticEnergy_def]
  have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * dθ₂) dθ₂ := by
    simpa using hasDerivAt_pow 2 dθ₂
  have hid : HasDerivAt (fun w : ℝ ↦ w) 1 dθ₂ := hasDerivAt_id dθ₂
  have hder :=
    (((hasDerivAt_const dθ₂ ((1 / 2 : ℝ) * ((p.m₁ + p.m₂) * p.l₁ ^ 2 +
        2 * p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2) * dθ₁ ^ 2)).add
      (hid.const_mul ((p.m₂ * p.l₁ * p.l₂ * Real.cos θ₂ + p.m₂ * p.l₂ ^ 2) * dθ₁))).add
      (hsq.const_mul ((1 / 2 : ℝ) * p.m₂ * p.l₂ ^ 2))).sub
      (hasDerivAt_const dθ₂ (dipPotentialEnergy p θ₁ θ₂))
  convert hder.deriv using 1
  ring

/-- Exact Euler–Lagrange equations for the planar two-link inverted pendulum: along any smooth
joint trajectory `q(t) = (θ₁(t), θ₂(t))` with velocity `(dθ₁, dθ₂)` and acceleration `(ddθ₁, ddθ₂)`,
`(d/dt)(∂L/∂q̇) - ∂L/∂q = M(q) q̈ + C(q, q̇) q̇ - τ_g(q)` in both joint coordinates.
Because `θ₁` is cyclic in the kinetic energy `T`, `∂L/∂θ̇₁` is independent of `θ₁`, so the
scalar coordinate identity only requires differentiability `hθ₂` of `θ₂`. -/
theorem dipEulerLagrange_eq_manipulator (p : DoublePendulum)
    (θ₁ θ₂ dθ₁ dθ₂ ddθ₁ ddθ₂ : ℝ → ℝ) (t : ℝ)
    (hθ₂ : ∀ s, HasDerivAt θ₂ (dθ₂ s) s)
    (hdθ₁ : HasDerivAt dθ₁ (ddθ₁ t) t)
    (hdθ₂ : HasDerivAt dθ₂ (ddθ₂ t) t) :
    let q : Fin 2 → ℝ := ![θ₁ t, θ₂ t]
    let dq : Fin 2 → ℝ := ![dθ₁ t, dθ₂ t]
    let ddq : Fin 2 → ℝ := ![ddθ₁ t, ddθ₂ t]
    let lhs := dipInertiaMatrix p (q 1) *ᵥ ddq +
      dipCoriolisMatrix p (q 1) (dq 0) (dq 1) *ᵥ dq - dipGravityVec p (q 0) (q 1)
    deriv (fun s ↦ deriv (fun v ↦ dipLagrangian p (θ₁ s) (θ₂ s) v (dθ₂ s)) (dθ₁ s)) t -
        deriv (fun a ↦ dipLagrangian p a (θ₂ t) (dθ₁ t) (dθ₂ t)) (θ₁ t) = lhs 0 ∧
      deriv (fun s ↦ deriv (fun w ↦ dipLagrangian p (θ₁ s) (θ₂ s) (dθ₁ s) w) (dθ₂ s)) t -
        deriv (fun b ↦ dipLagrangian p (θ₁ t) b (dθ₁ t) (dθ₂ t)) (θ₂ t) = lhs 1 := by
  have hcos_deriv : HasDerivAt (fun s ↦ Real.cos (θ₂ s)) (-Real.sin (θ₂ t) * dθ₂ t) t := by
    have hcomp := (Real.hasDerivAt_cos (θ₂ t)).comp t (hθ₂ t)
    simpa only [Function.comp_def] using hcomp
  have hfun1 : (fun s ↦ deriv (fun v ↦ dipLagrangian p (θ₁ s) (θ₂ s) v (dθ₂ s)) (dθ₁ s)) =
      fun s ↦ ((p.m₁ + p.m₂) * p.l₁ ^ 2 + 2 * p.m₂ * p.l₁ * p.l₂ * Real.cos (θ₂ s) +
        p.m₂ * p.l₂ ^ 2) * dθ₁ s +
        (p.m₂ * p.l₁ * p.l₂ * Real.cos (θ₂ s) + p.m₂ * p.l₂ ^ 2) * dθ₂ s := by
    ext s
    exact deriv_dipLagrangian_dθ₁ p (θ₁ s) (θ₂ s) (dθ₁ s) (dθ₂ s)
  have hfun2 : (fun s ↦ deriv (fun w ↦ dipLagrangian p (θ₁ s) (θ₂ s) (dθ₁ s) w) (dθ₂ s)) =
      fun s ↦ (p.m₂ * p.l₁ * p.l₂ * Real.cos (θ₂ s) + p.m₂ * p.l₂ ^ 2) * dθ₁ s +
        p.m₂ * p.l₂ ^ 2 * dθ₂ s := by
    ext s
    exact deriv_dipLagrangian_dθ₂ p (θ₁ s) (θ₂ s) (dθ₁ s) (dθ₂ s)
  have hdt1 : HasDerivAt
      (fun s ↦ deriv (fun v ↦ dipLagrangian p (θ₁ s) (θ₂ s) v (dθ₂ s)) (dθ₁ s))
      (((p.m₁ + p.m₂) * p.l₁ ^ 2 + 2 * p.m₂ * p.l₁ * p.l₂ * Real.cos (θ₂ t) +
          p.m₂ * p.l₂ ^ 2) * ddθ₁ t +
        (p.m₂ * p.l₁ * p.l₂ * Real.cos (θ₂ t) + p.m₂ * p.l₂ ^ 2) * ddθ₂ t -
        2 * p.m₂ * p.l₁ * p.l₂ * Real.sin (θ₂ t) * dθ₁ t * dθ₂ t -
        p.m₂ * p.l₁ * p.l₂ * Real.sin (θ₂ t) * dθ₂ t ^ 2) t := by
    rw [hfun1]
    have hA1 : HasDerivAt (fun s ↦ (p.m₁ + p.m₂) * p.l₁ ^ 2 +
        2 * p.m₂ * p.l₁ * p.l₂ * Real.cos (θ₂ s) + p.m₂ * p.l₂ ^ 2)
        (2 * p.m₂ * p.l₁ * p.l₂ * (-Real.sin (θ₂ t) * dθ₂ t)) t := by
      convert ((hasDerivAt_const t ((p.m₁ + p.m₂) * p.l₁ ^ 2)).add
        (hcos_deriv.const_mul (2 * p.m₂ * p.l₁ * p.l₂))).add
        (hasDerivAt_const t (p.m₂ * p.l₂ ^ 2)) using 1
      ring
    have hA2 : HasDerivAt (fun s ↦ p.m₂ * p.l₁ * p.l₂ * Real.cos (θ₂ s) + p.m₂ * p.l₂ ^ 2)
        (p.m₂ * p.l₁ * p.l₂ * (-Real.sin (θ₂ t) * dθ₂ t)) t := by
      convert (hcos_deriv.const_mul (p.m₂ * p.l₁ * p.l₂)).add
        (hasDerivAt_const t (p.m₂ * p.l₂ ^ 2)) using 1
      ring
    convert (hA1.mul hdθ₁).add (hA2.mul hdθ₂) using 1
    ring
  have hdt2 : HasDerivAt
      (fun s ↦ deriv (fun w ↦ dipLagrangian p (θ₁ s) (θ₂ s) (dθ₁ s) w) (dθ₂ s))
      ((p.m₂ * p.l₁ * p.l₂ * Real.cos (θ₂ t) + p.m₂ * p.l₂ ^ 2) * ddθ₁ t +
        p.m₂ * p.l₂ ^ 2 * ddθ₂ t -
        p.m₂ * p.l₁ * p.l₂ * Real.sin (θ₂ t) * dθ₁ t * dθ₂ t) t := by
    rw [hfun2]
    have hA2 : HasDerivAt (fun s ↦ p.m₂ * p.l₁ * p.l₂ * Real.cos (θ₂ s) + p.m₂ * p.l₂ ^ 2)
        (p.m₂ * p.l₁ * p.l₂ * (-Real.sin (θ₂ t) * dθ₂ t)) t := by
      convert (hcos_deriv.const_mul (p.m₂ * p.l₁ * p.l₂)).add
        (hasDerivAt_const t (p.m₂ * p.l₂ ^ 2)) using 1
      ring
    convert (hA2.mul hdθ₁).add (hdθ₂.const_mul (p.m₂ * p.l₂ ^ 2)) using 1
    ring
  refine ⟨?_, ?_⟩
  · rw [hdt1.deriv, deriv_dipLagrangian_θ₁]
    simp only [Pi.sub_apply, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two,
      dipInertiaMatrix_apply, dipCoriolisMatrix_apply, dipGravityVec_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_ne_zero, ↓reduceIte]
    ring
  · rw [hdt2.deriv, deriv_dipLagrangian_θ₂]
    simp only [Pi.sub_apply, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two,
      dipInertiaMatrix_apply, dipCoriolisMatrix_apply, dipGravityVec_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_ne_zero, ↓reduceIte]
    ring

/-- Vector-trajectory corollary of `dipEulerLagrange_eq_manipulator`: along any joint trajectory
`q, dq : ℝ → Fin 2 → ℝ` with `∀ s, HasDerivAt q (dq s) s` and `HasDerivAt dq ddq t`, projecting
`hq` onto the second joint coordinate `θ₂(s) = q s 1` yields both Euler–Lagrange equations. -/
theorem dipEulerLagrange_trajectory (p : DoublePendulum)
    (q dq : ℝ → Fin 2 → ℝ) (ddq : Fin 2 → ℝ) (t : ℝ)
    (hq : ∀ s, HasDerivAt q (dq s) s) (hdq : HasDerivAt dq ddq t) :
    let lhs := dipInertiaMatrix p (q t 1) *ᵥ ddq +
      dipCoriolisMatrix p (q t 1) (dq t 0) (dq t 1) *ᵥ dq t -
      dipGravityVec p (q t 0) (q t 1)
    deriv (fun s ↦ deriv (fun v ↦ dipLagrangian p (q s 0) (q s 1) v (dq s 1)) (dq s 0)) t -
        deriv (fun a ↦ dipLagrangian p a (q t 1) (dq t 0) (dq t 1)) (q t 0) = lhs 0 ∧
      deriv (fun s ↦ deriv (fun w ↦ dipLagrangian p (q s 0) (q s 1) (dq s 0) w) (dq s 1)) t -
        deriv (fun b ↦ dipLagrangian p (q t 0) b (dq t 0) (dq t 1)) (q t 1) = lhs 1 := by
  have hθ₂ : ∀ s, HasDerivAt (fun r ↦ q r 1) (dq s 1) s :=
    fun s ↦ (hasDerivAt_pi.mp (hq s)) 1
  have hdθ₁ : HasDerivAt (fun r ↦ dq r 0) (ddq 0) t := (hasDerivAt_pi.mp hdq) 0
  have hdθ₂ : HasDerivAt (fun r ↦ dq r 1) (ddq 1) t := (hasDerivAt_pi.mp hdq) 1
  have hel := dipEulerLagrange_eq_manipulator p (fun s ↦ q s 0) (fun s ↦ q s 1)
    (fun s ↦ dq s 0) (fun s ↦ dq s 1) (fun _ ↦ ddq 0) (fun _ ↦ ddq 1) t hθ₂ hdθ₁ hdθ₂
  have hq_eq : ![q t 0, q t 1] = q t := by
    ext i
    fin_cases i <;> rfl
  have hdq_eq : ![dq t 0, dq t 1] = dq t := by
    ext i
    fin_cases i <;> rfl
  have hddq_eq : ![ddq 0, ddq 1] = ddq := by
    ext i
    fin_cases i <;> rfl
  simpa only [hq_eq, hdq_eq, hddq_eq] using hel

/-- Full Euler–Lagrange control-affine state-space model `ẋ = f(x) + g(x) u` on `ℝ⁴ × ℝ²` for
the two-link double inverted pendulum with state `x = (θ₁, θ₂, θ̇₁, θ̇₂)`. -/
noncomputable def dipDynamics (p : DoublePendulum) : ControlAffineDynamics 4 2 where
  drift x :=
    let θ₁ := x.ofLp 0
    let θ₂ := x.ofLp 1
    let dθ₁ := x.ofLp 2
    let dθ₂ := x.ofLp 3
    let dq : Fin 2 → ℝ := ![dθ₁, dθ₂]
    let acc := (dipInertiaMatrix p θ₂)⁻¹ *ᵥ
      (-(dipCoriolisMatrix p θ₂ dθ₁ dθ₂ *ᵥ dq) + dipGravityVec p θ₁ θ₂)
    WithLp.toLp 2 ![dθ₁, dθ₂, acc 0, acc 1]
  actuation x :=
    let invMB := (dipInertiaMatrix p (x.ofLp 1))⁻¹ * dipInputMatrix
    Matrix.of fun i j ↦
      if i = 0 then 0
      else if i = 1 then 0
      else if i = 2 then invMB 0 j
      else invMB 1 j

/-- Residual control-affine dynamics `(true - nom)` between true double pendulum parameters `trueP`
and nominal parameters `nomP`. -/
noncomputable def dipResidualDynamics (trueP nomP : DoublePendulum) :
    ControlAffineDynamics 4 2 where
  drift x := (dipDynamics trueP).drift x - (dipDynamics nomP).drift x
  actuation x := (dipDynamics trueP).actuation x - (dipDynamics nomP).actuation x

/-- Right-hand side of `dipResidualDynamics` equals the difference of true and nominal right-hand
sides. -/
theorem dipResidualDynamics_rhs (trueP nomP : DoublePendulum)
    (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 2)) :
    (dipResidualDynamics trueP nomP).rhs x u =
      (dipDynamics trueP).rhs x u - (dipDynamics nomP).rhs x u := by
  ext i
  simp [dipResidualDynamics, ControlAffineDynamics.rhs_apply, sub_mulVec]
  ring

/-- The true-minus-nominal residual certificate Lie derivative equals the Lie derivative along
`dipResidualDynamics trueP nomP`. -/
theorem dipResidual_lieDeriv_eq (trueP nomP : DoublePendulum)
    (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 2)) :
    lieDeriv dipQuadClf (dipDynamics trueP) x u -
        lieDeriv dipQuadClf (dipDynamics nomP) x u =
      lieDeriv dipQuadClf (dipResidualDynamics trueP nomP) x u := by
  rw [lieDeriv_def, lieDeriv_def, lieDeriv_def, dipResidualDynamics_rhs, inner_sub_right]

/-- The true-minus-nominal residual certificate Lie derivative
`fun x u ↦ lieDeriv dipQuadClf (dipDynamics trueP) x u - lieDeriv dipQuadClf (dipDynamics nomP) x u`
is affine in `u`. -/
theorem isAffineInControl_dipResidual_lieDeriv (trueP nomP : DoublePendulum) :
    IsAffineInControl (fun x u ↦
      lieDeriv dipQuadClf (dipDynamics trueP) x u -
        lieDeriv dipQuadClf (dipDynamics nomP) x u) := by
  have heq : (fun x u ↦
      lieDeriv dipQuadClf (dipDynamics trueP) x u -
        lieDeriv dipQuadClf (dipDynamics nomP) x u) =
      lieDeriv dipQuadClf (dipResidualDynamics trueP nomP) := by
    ext x u
    exact dipResidual_lieDeriv_eq trueP nomP x u
  rw [heq]
  exact isAffineInControl_lieDeriv dipQuadClf (dipResidualDynamics trueP nomP)

/-- Equivalence between the second-order Euler–Lagrange manipulator equation
`M(q) q̈ + C(q, q̇) q̇ = τ_g(q) + B τ` and the first-order control-affine state-space dynamics
`ẋ = (dipDynamics p).rhs x u` at `x = [q₀, q₁, q̇₀, q̇₁]ᵀ` and `u = τ`. -/
theorem dipManipulator_equiv_dipDynamics (p : DoublePendulum) (q dq ddq τ : Fin 2 → ℝ) :
    dipInertiaMatrix p (q 1) *ᵥ ddq +
        dipCoriolisMatrix p (q 1) (dq 0) (dq 1) *ᵥ dq =
      dipGravityVec p (q 0) (q 1) + dipInputMatrix *ᵥ τ ↔
    (dipDynamics p).rhs (WithLp.toLp 2 ![q 0, q 1, dq 0, dq 1]) (WithLp.toLp 2 τ) =
      WithLp.toLp 2 ![dq 0, dq 1, ddq 0, ddq 1] := by
  set M := dipInertiaMatrix p (q 1)
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (dipInertiaMatrix_posDef p (q 1)).isUnit
  have hinvL : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hinvR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hdq : (![dq 0, dq 1] : Fin 2 → ℝ) = dq := by
    ext i
    fin_cases i <;> rfl
  let rhsVec : Fin 2 → ℝ :=
    -(dipCoriolisMatrix p (q 1) (dq 0) (dq 1) *ᵥ dq) +
      dipGravityVec p (q 0) (q 1) + dipInputMatrix *ᵥ τ
  have hrhs_eq :
      (dipDynamics p).rhs (WithLp.toLp 2 ![q 0, q 1, dq 0, dq 1]) (WithLp.toLp 2 τ) =
        WithLp.toLp 2 ![dq 0, dq 1, (M⁻¹ *ᵥ rhsVec) 0, (M⁻¹ *ᵥ rhsVec) 1] := by
    ext i
    have hmul_comp :
        ((M⁻¹ * dipInputMatrix) *ᵥ τ) = M⁻¹ *ᵥ (dipInputMatrix *ᵥ τ) :=
      (Matrix.mulVec_mulVec τ M⁻¹ dipInputMatrix).symm
    have hadd_comp :
        M⁻¹ *ᵥ (-(dipCoriolisMatrix p (q 1) (dq 0) (dq 1) *ᵥ dq) +
            dipGravityVec p (q 0) (q 1)) +
          M⁻¹ *ᵥ (dipInputMatrix *ᵥ τ) =
        M⁻¹ *ᵥ rhsVec := by
      rw [← Matrix.mulVec_add]
    fin_cases i
    · simp [dipDynamics, Matrix.mulVec, dotProduct]
    · simp [dipDynamics, Matrix.mulVec, dotProduct]
    · simp only [ControlAffineDynamics.rhs_apply, dipDynamics, M, hdq]
      change (M⁻¹ *ᵥ (-(dipCoriolisMatrix p (q 1) (dq 0) (dq 1) *ᵥ dq) +
        dipGravityVec p (q 0) (q 1))) 0 + ((M⁻¹ * dipInputMatrix) *ᵥ τ) 0 = (M⁻¹ *ᵥ rhsVec) 0
      rw [hmul_comp, ← Pi.add_apply, hadd_comp]
    · simp only [ControlAffineDynamics.rhs_apply, dipDynamics, M, hdq]
      change (M⁻¹ *ᵥ (-(dipCoriolisMatrix p (q 1) (dq 0) (dq 1) *ᵥ dq) +
        dipGravityVec p (q 0) (q 1))) 1 + ((M⁻¹ * dipInputMatrix) *ᵥ τ) 1 = (M⁻¹ *ᵥ rhsVec) 1
      rw [hmul_comp, ← Pi.add_apply, hadd_comp]
  rw [hrhs_eq]
  have hvec_iff :
      (WithLp.toLp 2 ![dq 0, dq 1, (M⁻¹ *ᵥ rhsVec) 0, (M⁻¹ *ᵥ rhsVec) 1] :
          EuclideanSpace ℝ (Fin 4)) =
        WithLp.toLp 2 ![dq 0, dq 1, ddq 0, ddq 1] ↔
      M⁻¹ *ᵥ rhsVec = ddq := by
    constructor
    · intro h
      ext j
      have hj := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp ⟨j.1 + 2, by omega⟩) h
      fin_cases j
      · simpa using hj
      · simpa using hj
    · intro h
      ext i
      fin_cases i <;> simp [h]
  rw [hvec_iff]
  constructor
  · intro h
    have h1 : M *ᵥ ddq = rhsVec := by
      dsimp only [rhsVec]
      rw [add_assoc, ← h]
      abel
    calc
      M⁻¹ *ᵥ rhsVec = M⁻¹ *ᵥ (M *ᵥ ddq) := by rw [h1]
      _ = (M⁻¹ * M) *ᵥ ddq := Matrix.mulVec_mulVec ddq M⁻¹ M
      _ = ddq := by rw [hinvL, Matrix.one_mulVec]
  · intro h
    have h1 : M *ᵥ ddq = rhsVec := by
      calc
        M *ᵥ ddq = M *ᵥ (M⁻¹ *ᵥ rhsVec) := by rw [h]
        _ = (M * M⁻¹) *ᵥ rhsVec := Matrix.mulVec_mulVec rhsVec M M⁻¹
        _ = rhsVec := by rw [hinvR, Matrix.one_mulVec]
    dsimp only [rhsVec] at h1
    rw [h1]
    abel

/-- Feedback-linearizing inverse-dynamics controller `u_d(x)` for the double pendulum model `p`
with desired joint acceleration `vCtrl : Fin 2 → ℝ`:
`τ(q, q̇) = M(q) vCtrl + C(q, q̇) q̇ - τ_g(q)` where `q = (x₀, x₁)` and `q̇ = (x₂, x₃)`. -/
noncomputable def dipNominalFeedbackLinearizing (p : DoublePendulum)
    (vCtrl : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  let q : Fin 2 → ℝ := ![x.ofLp 0, x.ofLp 1]
  let dq : Fin 2 → ℝ := ![x.ofLp 2, x.ofLp 3]
  WithLp.toLp 2
    (dipInertiaMatrix p (q 1) *ᵥ vCtrl +
      dipCoriolisMatrix p (q 1) (dq 0) (dq 1) *ᵥ dq -
      dipGravityVec p (q 0) (q 1))

/-- Unfolding equation for `dipNominalFeedbackLinearizing`. -/
lemma dipNominalFeedbackLinearizing_def (p : DoublePendulum)
    (vCtrl : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    dipNominalFeedbackLinearizing p vCtrl x =
      let q : Fin 2 → ℝ := ![x.ofLp 0, x.ofLp 1]
      let dq : Fin 2 → ℝ := ![x.ofLp 2, x.ofLp 3]
      WithLp.toLp 2
        (dipInertiaMatrix p (q 1) *ᵥ vCtrl +
          dipCoriolisMatrix p (q 1) (dq 0) (dq 1) *ᵥ dq -
          dipGravityVec p (q 0) (q 1)) :=
  rfl

/-- Exact feedback linearization of `(dipDynamics p).rhs` under `dipNominalFeedbackLinearizing`:
at state `x = [q₀, q₁, q̇₀, q̇₁]ᵀ`, applying `dipNominalFeedbackLinearizing p vCtrl x` yields
`(dipDynamics p).rhs x (dipNominalFeedbackLinearizing p vCtrl x) = [q̇₀, q̇₁, vCtrl₀, vCtrl₁]ᵀ`. -/
theorem dipDynamics_eq_of_feedbackLinearizing (p : DoublePendulum)
    (q dq vCtrl : Fin 2 → ℝ) :
    let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![q 0, q 1, dq 0, dq 1]
    (dipDynamics p).rhs x (dipNominalFeedbackLinearizing p vCtrl x) =
      WithLp.toLp 2 ![dq 0, dq 1, vCtrl 0, vCtrl 1] := by
  intro x
  have hq : ![x.ofLp 0, x.ofLp 1] = q := by
    ext i
    fin_cases i <;> rfl
  have hdq : ![x.ofLp 2, x.ofLp 3] = dq := by
    ext i
    fin_cases i <;> rfl
  let τ : Fin 2 → ℝ :=
    dipInertiaMatrix p (q 1) *ᵥ vCtrl +
      dipCoriolisMatrix p (q 1) (dq 0) (dq 1) *ᵥ dq -
      dipGravityVec p (q 0) (q 1)
  have hu : dipNominalFeedbackLinearizing p vCtrl x = WithLp.toLp 2 τ := by
    simp only [dipNominalFeedbackLinearizing_def, hq, hdq, τ]
  have hmanip :
      dipInertiaMatrix p (q 1) *ᵥ vCtrl +
          dipCoriolisMatrix p (q 1) (dq 0) (dq 1) *ᵥ dq =
        dipGravityVec p (q 0) (q 1) + dipInputMatrix *ᵥ τ := by
    rw [dipInputMatrix_eq_one, Matrix.one_mulVec]
    simp only [τ]
    abel
  rw [hu]
  exact (dipManipulator_equiv_dipDynamics p q dq vCtrl τ).mp hmanip

/-- State-indexed form of `dipDynamics_eq_of_feedbackLinearizing` for any
`x : EuclideanSpace ℝ (Fin 4)`. -/
theorem dipDynamics_eq_of_feedbackLinearizing_state (p : DoublePendulum)
    (vCtrl : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (dipDynamics p).rhs x (dipNominalFeedbackLinearizing p vCtrl x) =
      WithLp.toLp 2 ![x.ofLp 2, x.ofLp 3, vCtrl 0, vCtrl 1] := by
  let q : Fin 2 → ℝ := ![x.ofLp 0, x.ofLp 1]
  let dq : Fin 2 → ℝ := ![x.ofLp 2, x.ofLp 3]
  have hx : x = WithLp.toLp 2 ![q 0, q 1, dq 0, dq 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hx]
  exact dipDynamics_eq_of_feedbackLinearizing p q dq vCtrl

/-- State-dependent feedback-linearizing control law `u_d(x)` for the double pendulum model `p`
with desired state-dependent joint acceleration `vCtrl : EuclideanSpace ℝ (Fin 4) → Fin 2 → ℝ`. -/
noncomputable def dipFeedbackLinearizingLaw (p : DoublePendulum)
    (vCtrl : EuclideanSpace ℝ (Fin 4) → Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  dipNominalFeedbackLinearizing p (vCtrl x) x

/-- Unfolding equation for `dipFeedbackLinearizingLaw`. -/
lemma dipFeedbackLinearizingLaw_def (p : DoublePendulum)
    (vCtrl : EuclideanSpace ℝ (Fin 4) → Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    dipFeedbackLinearizingLaw p vCtrl x = dipNominalFeedbackLinearizing p (vCtrl x) x :=
  rfl

/-- Exact feedback linearization of `(dipDynamics p).rhs` under the state-dependent law
`dipFeedbackLinearizingLaw p vCtrl`. -/
theorem dipDynamics_eq_of_feedbackLinearizingLaw (p : DoublePendulum)
    (vCtrl : EuclideanSpace ℝ (Fin 4) → Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (dipDynamics p).rhs x (dipFeedbackLinearizingLaw p vCtrl x) =
      WithLp.toLp 2 ![x.ofLp 2, x.ofLp 3, vCtrl x 0, vCtrl x 1] :=
  dipDynamics_eq_of_feedbackLinearizing_state p (vCtrl x) x

/-- Counterexample demonstrating that neither the `2 × 1` column matrix `dipPaperInputVec = [1, 1]ᵀ`
nor a `2 × 2` all-ones matrix can reproduce independent joint actuation `dipInputMatrix *ᵥ τ` at
`τ = ![1, 0]`, whereas the repaired `dipInputMatrix = 1` satisfies `dipInputMatrix *ᵥ τ = τ`. -/
theorem erratum_dip_input_matrix_counterexample :
    let τ : Fin 2 → ℝ := ![1, 0]
    (Matrix.of (fun _ _ ↦ (1 : ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ τ ≠
        dipInputMatrix *ᵥ τ ∧
      (∀ w : Fin 1 → ℝ, dipPaperInputVec *ᵥ w ≠ dipInputMatrix *ᵥ τ) ∧
      dipInputMatrix *ᵥ τ = τ := by
  intro τ
  have hτ : dipInputMatrix *ᵥ τ = τ := by
    rw [dipInputMatrix_eq_one, Matrix.one_mulVec]
  refine ⟨?_, ?_, hτ⟩
  · intro h
    have h1 := congr_fun (h.trans hτ) 1
    simp [τ, Matrix.mulVec, dotProduct] at h1
  · intro w h
    have hw := h.trans hτ
    rw [dipPaperInputVec_eq_matrix] at hw
    have h0 := congr_fun hw 0
    have h1 := congr_fun hw 1
    simp [τ, Matrix.mulVec, dotProduct] at h0 h1
    linarith

/-! ### 3. Quadratic CLF Positive Definiteness, Gradient, and Joint Domain Inhabitation -/

/-- The quadratic CLF matrix `dipClfMatrix` is symmetric. -/
theorem dipClfMatrix_isSymm : dipClfMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The quadratic CLF matrix `dipClfMatrix` is positive definite on `ℝ⁴`. -/
theorem dipClfMatrix_posDef : dipClfMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr dipClfMatrix_isSymm) ?_
  intro x hx
  have hquad : star x ⬝ᵥ (dipClfMatrix *ᵥ x) =
      12 * (x 0 + (79 / 300 : ℝ) * x 2) ^ 2 + (24059 / 7500 : ℝ) * (x 2) ^ 2 +
        (12 * (x 1 + (79 / 300 : ℝ) * x 3) ^ 2 + (24059 / 7500 : ℝ) * (x 3) ^ 2) := by
    rw [dipClfMatrix_eq_matrix]
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_four, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
    ring
  rw [hquad]
  have hsq0 : 0 ≤ (x 0 + (79 / 300 : ℝ) * x 2) ^ 2 := sq_nonneg _
  have hsq1 : 0 ≤ (x 1 + (79 / 300 : ℝ) * x 3) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (x 2) ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ (x 3) ^ 2 := sq_nonneg _
  have hex : ∃ i : Fin 4, x i ≠ 0 := by
    by_contra h
    apply hx
    ext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  fin_cases i
  · by_cases hx2 : x 2 = 0
    · have hpos : 0 < (x 0 + (79 / 300 : ℝ) * x 2) ^ 2 := by
        rw [hx2, mul_zero, add_zero]
        exact sq_pos_of_ne_zero hi
      linarith
    · have hpos : 0 < (x 2) ^ 2 := sq_pos_of_ne_zero hx2
      linarith
  · by_cases hx3 : x 3 = 0
    · have hpos : 0 < (x 1 + (79 / 300 : ℝ) * x 3) ^ 2 := by
        rw [hx3, mul_zero, add_zero]
        exact sq_pos_of_ne_zero hi
      linarith
    · have hpos : 0 < (x 3) ^ 2 := sq_pos_of_ne_zero hx3
      linarith
  · have hpos : 0 < (x 2) ^ 2 := sq_pos_of_ne_zero hi
    linarith
  · have hpos : 0 < (x 3) ^ 2 := sq_pos_of_ne_zero hi
    linarith

/-- Expanded polynomial expression for the quadratic control Lyapunov function `dipQuadClf`. -/
theorem dipQuadClf_eq (x : EuclideanSpace ℝ (Fin 4)) :
    dipQuadClf x =
      12 * (x.ofLp 0) ^ 2 + (158 / 25) * x.ofLp 0 * x.ofLp 2 + (101 / 25) * (x.ofLp 2) ^ 2 +
        (12 * (x.ofLp 1) ^ 2 + (158 / 25) * x.ofLp 1 * x.ofLp 3 + (101 / 25) * (x.ofLp 3) ^ 2) := by
  rw [dipQuadClf_def, dipClfMatrix_eq_matrix]
  simp only [dotProduct, mulVec, Fin.sum_univ_four, Matrix.of_apply, Fin.isValue,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num
  ring

/-- Exact gradient `2 • P x` of the quadratic control Lyapunov function `dipQuadClf` on
`EuclideanSpace ℝ (Fin 4)`. -/
theorem hasGradientAt_dipQuadClf (x : EuclideanSpace ℝ (Fin 4)) :
    HasGradientAt dipQuadClf (2 • WithLp.toLp 2 (dipClfMatrix *ᵥ x.ofLp)) x := by
  let L₀ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun v ↦ WithLp.toLp 2 (dipClfMatrix *ᵥ v.ofLp)
      map_add' := fun u v ↦ by
        ext i
        simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by
        ext i
        simp [Matrix.mulVec_smul] }
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    L₀.toContinuousLinearMap
  have hL_apply : ∀ v, L v = WithLp.toLp 2 (dipClfMatrix *ᵥ v.ofLp) := fun _ ↦ rfl
  have hclf_eq : ∀ v, dipQuadClf v = ⟪L v, v⟫_ℝ := by
    intro v
    rw [dipQuadClf_def, hL_apply, PiLp.inner_apply]
    simp [RCLike.inner_apply, dotProduct, mul_comm]
  have hsymm : ∀ u v, ⟪L u, v⟫_ℝ = ⟪u, L v⟫_ℝ := by
    intro u v
    rw [hL_apply, hL_apply, PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hdot : (dipClfMatrix *ᵥ u.ofLp) ⬝ᵥ v.ofLp = u.ofLp ⬝ᵥ (dipClfMatrix *ᵥ v.ofLp) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dipClfMatrix_isSymm.eq]
    simpa [dotProduct, mul_comm] using hdot
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hrem : (fun h ↦ dipQuadClf (x + h) - dipQuadClf x -
      ⟪2 • WithLp.toLp 2 (dipClfMatrix *ᵥ x.ofLp), h⟫_ℝ) = fun h ↦ ⟪L h, h⟫_ℝ := by
    ext h
    rw [hclf_eq (x + h), hclf_eq x, ← hL_apply x, two_smul, map_add, inner_add_left,
      inner_add_left, inner_add_right, inner_add_right, hsymm h x, real_inner_comm h (L x)]
    ring
  rw [hrem, Asymptotics.isLittleO_iff]
  intro c hc
  by_cases hL0 : ‖L‖ = 0
  · refine Filter.Eventually.of_forall fun h ↦ ?_
    have hLh : L h = 0 := by
      rw [← norm_le_zero_iff]
      simpa [hL0] using L.le_opNorm h
    simp [hLh, mul_nonneg hc.le (norm_nonneg h)]
  · have hL_pos : 0 < ‖L‖ := lt_of_le_of_ne (norm_nonneg L) (Ne.symm hL0)
    rw [Metric.eventually_nhds_iff]
    refine ⟨c / ‖L‖, div_pos hc hL_pos, fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    have h1 : ‖⟪L h, h⟫_ℝ‖ ≤ ‖L h‖ * ‖h‖ := abs_real_inner_le_norm (L h) h
    have h2 : ‖L h‖ ≤ ‖L‖ * ‖h‖ := L.le_opNorm h
    have h3 : ‖L‖ * ‖h‖ ≤ c := (lt_div_iff₀' hL_pos).mp hh |>.le
    calc
      ‖⟪L h, h⟫_ℝ‖ ≤ ‖L h‖ * ‖h‖ := h1
      _ ≤ (‖L‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg h)
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg h)

/-- Non-degenerate joint intended-domain inhabitation on the double pendulum benchmark:
`trueDoublePendulum` and `nominalDoublePendulum` are distinct, `dipClfMatrix` and
`dipInertiaMatrix` are positive definite, `lieDeriv dipQuadClf (dipDynamics ...)` is affine in
control, and at the nontrivial state `x = WithLp.toLp 2 ![2, 0, 0, 0]` the CCF-QP feasible set
with comparison rate `29 / 40` is nonempty. -/
theorem dip_joint_domain_inhabited :
    let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 0, 0, 0]
    trueDoublePendulum ≠ nominalDoublePendulum ∧
      x ≠ 0 ∧
      dipClfMatrix.PosDef ∧
      (∀ θ₂ : ℝ, (dipInertiaMatrix trueDoublePendulum θ₂).PosDef) ∧
      (∀ θ₂ : ℝ, (dipInertiaMatrix nominalDoublePendulum θ₂).PosDef) ∧
      IsAffineInControl (lieDeriv dipQuadClf (dipDynamics trueDoublePendulum)) ∧
      IsAffineInControl (lieDeriv dipQuadClf (dipDynamics nominalDoublePendulum)) ∧
      (ccfQpFeasible dipQuadClf (fun r ↦ (29 / 40 : ℝ) * r)
        (dipDynamics trueDoublePendulum) x).Nonempty := by
  intro x
  have hp_ne : trueDoublePendulum ≠ nominalDoublePendulum := by
    intro h
    have hm := congr_arg DoublePendulum.m₁ h
    rw [trueDoublePendulum_m₁, nominalDoublePendulum_m₁] at hm
    norm_num at hm
  have hx_ne : x ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 0) h
    norm_num [x] at h0
  have hfeas : (ccfQpFeasible dipQuadClf (fun r ↦ (29 / 40 : ℝ) * r)
      (dipDynamics trueDoublePendulum) x).Nonempty := by
    let q : Fin 2 → ℝ := ![2, 0]
    let dq : Fin 2 → ℝ := ![0, 0]
    let ddq : Fin 2 → ℝ := ![-10, 0]
    let τ : Fin 2 → ℝ :=
      dipInertiaMatrix trueDoublePendulum (q 1) *ᵥ ddq +
        dipCoriolisMatrix trueDoublePendulum (q 1) (dq 0) (dq 1) *ᵥ dq -
        dipGravityVec trueDoublePendulum (q 0) (q 1)
    have hmanip :
        dipInertiaMatrix trueDoublePendulum (q 1) *ᵥ ddq +
            dipCoriolisMatrix trueDoublePendulum (q 1) (dq 0) (dq 1) *ᵥ dq =
          dipGravityVec trueDoublePendulum (q 0) (q 1) + dipInputMatrix *ᵥ τ := by
      rw [dipInputMatrix_eq_one, Matrix.one_mulVec]
      simp only [τ]
      abel
    have hx_eq : x = WithLp.toLp 2 ![q 0, q 1, dq 0, dq 1] := by
      ext i
      fin_cases i <;> rfl
    have hrhs := (dipManipulator_equiv_dipDynamics trueDoublePendulum q dq ddq τ).mp hmanip
    rw [← hx_eq] at hrhs
    have hgrad : gradient dipQuadClf x = 2 • WithLp.toLp 2 (dipClfMatrix *ᵥ x.ofLp) :=
      (hasGradientAt_dipQuadClf x).gradient
    have hlie :
        lieDeriv dipQuadClf (dipDynamics trueDoublePendulum) x (WithLp.toLp 2 τ) = -632 / 5 := by
      rw [lieDeriv_def, hrhs, hgrad, PiLp.inner_apply, dipClfMatrix_eq_matrix]
      simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_four, x, ddq, dq,
        PiLp.smul_apply, mulVec, dotProduct, Matrix.of_apply, Fin.isValue,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three]
      norm_num
    have hclf : dipQuadClf x = 48 := by
      rw [dipQuadClf_eq]
      simp only [x]
      norm_num
    refine ⟨WithLp.toLp 2 τ, ?_⟩
    rw [mem_ccfQpFeasible_iff, hlie, hclf]
    norm_num
  exact ⟨hp_ne, hx_ne, dipClfMatrix_posDef,
    fun θ₂ ↦ dipInertiaMatrix_posDef trueDoublePendulum θ₂,
    fun θ₂ ↦ dipInertiaMatrix_posDef nominalDoublePendulum θ₂,
    isAffineInControl_lieDeriv dipQuadClf (dipDynamics trueDoublePendulum),
    isAffineInControl_lieDeriv dipQuadClf (dipDynamics nominalDoublePendulum),
    hfeas⟩

private lemma dip_x0_drift_lieDeriv (p : DoublePendulum) (hm : p.m₁ = p.m₂) (hl : p.l₁ = p.l₂) :
    let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 0, 0, 0]
    lieDeriv dipQuadClf (dipDynamics p) x₀ 0 = (316 / 25 : ℝ) * (p.g * Real.sin 2 / p.l₁) := by
  intro x₀
  let acc₀ : Fin 2 → ℝ := ![p.g * Real.sin 2 / p.l₁, -(p.g * Real.sin 2 / p.l₁)]
  have hl1 : p.l₁ ≠ 0 := p.hl₁.ne'
  have hmul : dipInertiaMatrix p 0 *ᵥ acc₀ =
      -(dipCoriolisMatrix p 0 0 0 *ᵥ ![0, 0]) + dipGravityVec p 2 0 := by
    ext i
    fin_cases i <;>
    · simp [mulVec, dotProduct, Fin.sum_univ_two, acc₀, hm, hl]
      field_simp
      ring
  have hdet : IsUnit (dipInertiaMatrix p 0).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (dipInertiaMatrix_posDef p 0).isUnit
  have hinv : (dipInertiaMatrix p 0)⁻¹ * dipInertiaMatrix p 0 = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have hacc : (dipInertiaMatrix p 0)⁻¹ *ᵥ
      (-(dipCoriolisMatrix p 0 0 0 *ᵥ ![0, 0]) + dipGravityVec p 2 0) = acc₀ := by
    rw [← hmul, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hrhs : (dipDynamics p).rhs x₀ 0 = WithLp.toLp 2 ![0, 0, acc₀ 0, acc₀ 1] := by
    ext i
    simp only [ControlAffineDynamics.rhs_apply, dipDynamics, x₀]
    fin_cases i <;> simp [hacc]
  have hgrad : gradient dipQuadClf x₀ = 2 • WithLp.toLp 2 (dipClfMatrix *ᵥ x₀.ofLp) :=
    (hasGradientAt_dipQuadClf x₀).gradient
  rw [lieDeriv_def, hrhs, hgrad, PiLp.inner_apply, dipClfMatrix_eq_matrix]
  simp [x₀, acc₀, Fin.sum_univ_four]
  ring

/-- Benchmark intended-domain witness at the initial state `x₀ = [2, 0, 0, 0]ᵀ`:
`x₀` lies in the joint-angle domain `[0, π] × [0, π]`, satisfies `dipQuadClf x₀ = 48 > 0`, exhibits
a strictly nonzero true-minus-nominal residual Lie derivative at `(x₀, 0)`, and has a nonempty
exact CCF-QP feasible set (`α(c) = (29 / 40) * c`) with a unique `ccfQpObjective 25 u_d`
minimizer for the nominal feedback-linearizing law `u_d`. -/
theorem dip_benchmark_domain_witness :
    let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 0, 0, 0]
    let α : ℝ → ℝ := fun r ↦ (29 / 40 : ℝ) * r
    x₀.ofLp 0 ∈ Set.Icc 0 Real.pi ∧
      x₀.ofLp 1 ∈ Set.Icc 0 Real.pi ∧
      dipQuadClf x₀ = 48 ∧
      0 < dipQuadClf x₀ ∧
      lieDeriv dipQuadClf (dipDynamics trueDoublePendulum) x₀ 0 -
          lieDeriv dipQuadClf (dipDynamics nominalDoublePendulum) x₀ 0 ≠ 0 ∧
      lieDeriv dipQuadClf (dipResidualDynamics trueDoublePendulum nominalDoublePendulum) x₀ 0 ≠ 0 ∧
      (ccfQpFeasible dipQuadClf α (dipDynamics trueDoublePendulum) x₀).Nonempty ∧
      ∀ vCtrl : EuclideanSpace ℝ (Fin 4) → Fin 2 → ℝ,
        let u_d := dipFeedbackLinearizingLaw nominalDoublePendulum vCtrl x₀
        ∃! uStar, uStar ∈ ccfQpFeasible dipQuadClf α (dipDynamics trueDoublePendulum) x₀ ∧
          IsMinOn (ccfQpObjective 25 u_d)
            (ccfQpFeasible dipQuadClf α (dipDynamics trueDoublePendulum) x₀) uStar := by
  intro x₀ α
  have hx0_0 : x₀.ofLp 0 ∈ Set.Icc 0 Real.pi := by
    change (2 : ℝ) ∈ Set.Icc 0 Real.pi
    exact ⟨by norm_num, Real.two_le_pi⟩
  have hx0_1 : x₀.ofLp 1 ∈ Set.Icc 0 Real.pi := by
    change (0 : ℝ) ∈ Set.Icc 0 Real.pi
    exact ⟨le_rfl, Real.pi_pos.le⟩
  have hclf : dipQuadClf x₀ = 48 := by
    rw [dipQuadClf_eq]
    simp only [x₀]
    norm_num
  have hclf_pos : 0 < dipQuadClf x₀ := by
    rw [hclf]
    norm_num
  have htrue_lie :
      lieDeriv dipQuadClf (dipDynamics trueDoublePendulum) x₀ 0 =
        (316 / 25 : ℝ) * ((981 / 100 : ℝ) * Real.sin 2 / 1) :=
    dip_x0_drift_lieDeriv trueDoublePendulum rfl rfl
  have hnom_lie :
      lieDeriv dipQuadClf (dipDynamics nominalDoublePendulum) x₀ 0 =
        (316 / 25 : ℝ) * ((981 / 100 : ℝ) * Real.sin 2 / (3 / 5 : ℝ)) :=
    dip_x0_drift_lieDeriv nominalDoublePendulum rfl rfl
  have hsin2 : 0 < Real.sin 2 :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hres_ne :
      lieDeriv dipQuadClf (dipDynamics trueDoublePendulum) x₀ 0 -
        lieDeriv dipQuadClf (dipDynamics nominalDoublePendulum) x₀ 0 ≠ 0 := by
    rw [htrue_lie, hnom_lie]
    have hneg : (316 / 25 : ℝ) * ((981 / 100 : ℝ) * Real.sin 2 / 1) -
        (316 / 25 : ℝ) * ((981 / 100 : ℝ) * Real.sin 2 / (3 / 5 : ℝ)) < 0 := by
      have hfactor : (316 / 25 : ℝ) * ((981 / 100 : ℝ) * Real.sin 2 / 1) -
          (316 / 25 : ℝ) * ((981 / 100 : ℝ) * Real.sin 2 / (3 / 5 : ℝ)) =
          -(2 / 3 : ℝ) * (316 / 25 : ℝ) * (981 / 100 : ℝ) * Real.sin 2 := by ring
      rw [hfactor]
      nlinarith
    exact hneg.ne
  have hres_dyn_ne :
      lieDeriv dipQuadClf (dipResidualDynamics trueDoublePendulum nominalDoublePendulum) x₀ 0 ≠
        0 := by
    rwa [← dipResidual_lieDeriv_eq]
  have hfeas : (ccfQpFeasible dipQuadClf α (dipDynamics trueDoublePendulum) x₀).Nonempty :=
    dip_joint_domain_inhabited.2.2.2.2.2.2.2
  refine ⟨hx0_0, hx0_1, hclf, hclf_pos, hres_ne, hres_dyn_ne, hfeas, fun vCtrl ↦ ?_⟩
  exact existsUnique_isMinOn_ccfQpObjective dipQuadClf α (dipDynamics trueDoublePendulum) x₀
    (by norm_num) (dipFeedbackLinearizingLaw nominalDoublePendulum vCtrl x₀) hfeas

/-- Existence and uniqueness of the slack-relaxed nominal CCF-QP minimizer for the double
pendulum, with `c₁ = 25`, `α(c) = (725 / 1000) * c`, and any positive slack penalty `pen > 0`
(covering `10^6`). -/
theorem dipNominalSlackQp_existsUnique (p : DoublePendulum)
    (x : EuclideanSpace ℝ (Fin 4)) (u_d : EuclideanSpace ℝ (Fin 2))
    (pen : ℝ) (hpen : 0 < pen) :
    ∃! udStar,
      udStar ∈ slackCcfQpFeasible (lieDeriv dipQuadClf (dipDynamics p) x)
        ((725 / 1000 : ℝ) * dipQuadClf x) ∧
      IsMinOn (slackCcfQpObjective 25 pen u_d)
        (slackCcfQpFeasible (lieDeriv dipQuadClf (dipDynamics p) x)
          ((725 / 1000 : ℝ) * dipQuadClf x)) udStar := by
  obtain ⟨a_u, b_u, hh⟩ := isAffineInControl_lieDeriv dipQuadClf (dipDynamics p) x
  exact existsUnique_isMinOn_slackCcfQpObjective
    (lieDeriv dipQuadClf (dipDynamics p) x) hh ((725 / 1000 : ℝ) * dipQuadClf x)
    (by norm_num) hpen u_d

/-- Existence and uniqueness of the slack-relaxed residual data-driven CCF-QP minimizer for the
double pendulum with control-affine residual model `hHat`, `c₁ = 25`, `α(c) = (725 / 1000) * c`,
and time-dependent slack penalty `1000000 * (t + 1)` for `0 ≤ t`. -/
theorem dipResidualSlackQp_existsUnique (p : DoublePendulum)
    (hHat : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hh : IsAffineInControl hHat)
    (x : EuclideanSpace ℝ (Fin 4)) (u_d : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (ht : 0 ≤ t) :
    ∃! udStar,
      udStar ∈ slackCcfQpFeasible
        (fun u ↦ lieDeriv dipQuadClf (dipDynamics p) x u + hHat x u)
        ((725 / 1000 : ℝ) * dipQuadClf x) ∧
      IsMinOn (slackCcfQpObjective 25 ((1000000 : ℝ) * (t + 1)) u_d)
        (slackCcfQpFeasible
          (fun u ↦ lieDeriv dipQuadClf (dipDynamics p) x u + hHat x u)
          ((725 / 1000 : ℝ) * dipQuadClf x)) udStar := by
  obtain ⟨a_h, b_h, hab⟩ := hh x
  have htot : ∀ u, lieDeriv dipQuadClf (dipDynamics p) x u + hHat x u =
      ⟪WithLp.toLp 2 (((dipDynamics p).actuation x)ᵀ *ᵥ (gradient dipQuadClf x).ofLp) + a_h,
        u⟫_ℝ + (⟪gradient dipQuadClf x, (dipDynamics p).drift x⟫_ℝ + b_h) := fun u ↦ by
    rw [lieDeriv_eq_inner_add, hab u, inner_add_left]
    ring
  exact existsUnique_isMinOn_slackCcfQpObjective
    (fun u ↦ lieDeriv dipQuadClf (dipDynamics p) x u + hHat x u) htot
    ((725 / 1000 : ℝ) * dipQuadClf x) (by norm_num) (by positivity) u_d

/-- The quadratic control Lyapunov function `dipQuadClf` vanishes at the origin. -/
theorem dipQuadClf_zero : dipQuadClf 0 = 0 := by
  rw [dipQuadClf_eq]
  norm_num

/-- The quadratic control Lyapunov function `dipQuadClf` is strictly positive away from the
origin. -/
theorem dipQuadClf_pos {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) : 0 < dipQuadClf x := by
  have hv : (x.ofLp : Fin 4 → ℝ) ≠ 0 := by
    intro h
    apply hx
    ext i
    exact congr_fun h i
  have hpos := dipClfMatrix_posDef.dotProduct_mulVec_pos hv
  simpa only [dipQuadClf_def, star_trivial] using hpos

/-- Global control Lyapunov function feasibility for `dipQuadClf`: for every double pendulum
parameter set `p` and every state `x ∈ ℝ⁴`, the feedback-linearizing control with desired
acceleration `vCtrl = (-3 x₀ - 3 x₂, -3 x₁ - 3 x₃)` witnesses nonemptiness of the exact
CCF-QP feasible set with linear comparison rate `r ↦ (725 / 1000) * r`. -/
theorem dipQuadClf_isValidClf (p : DoublePendulum) (x : EuclideanSpace ℝ (Fin 4)) :
    (ccfQpFeasible dipQuadClf (fun r ↦ (725 / 1000 : ℝ) * r) (dipDynamics p) x).Nonempty := by
  let vCtrl : Fin 2 → ℝ := ![-3 * x.ofLp 0 - 3 * x.ofLp 2, -3 * x.ofLp 1 - 3 * x.ofLp 3]
  let u : EuclideanSpace ℝ (Fin 2) := dipNominalFeedbackLinearizing p vCtrl x
  refine ⟨u, ?_⟩
  rw [mem_ccfQpFeasible_iff]
  have hrhs : (dipDynamics p).rhs x u =
      WithLp.toLp 2 ![x.ofLp 2, x.ofLp 3, vCtrl 0, vCtrl 1] :=
    dipDynamics_eq_of_feedbackLinearizing_state p vCtrl x
  have hgrad : gradient dipQuadClf x = 2 • WithLp.toLp 2 (dipClfMatrix *ᵥ x.ofLp) :=
    (hasGradientAt_dipQuadClf x).gradient
  have hcomb :
      lieDeriv dipQuadClf (dipDynamics p) x u + (725 / 1000 : ℝ) * dipQuadClf x =
        -((513 / 50 : ℝ) * (x.ofLp 0 + (7309 / 10260 : ℝ) * x.ofLp 2) ^ 2 +
          (100386179 / 10260000 : ℝ) * (x.ofLp 2) ^ 2 +
          (513 / 50 : ℝ) * (x.ofLp 1 + (7309 / 10260 : ℝ) * x.ofLp 3) ^ 2 +
          (100386179 / 10260000 : ℝ) * (x.ofLp 3) ^ 2) := by
    rw [lieDeriv_def, hrhs, hgrad, PiLp.inner_apply, dipClfMatrix_eq_matrix, dipQuadClf_eq]
    simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_four, vCtrl, PiLp.smul_apply,
      mulVec, dotProduct, Matrix.of_apply, Fin.isValue, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
    ring
  rw [hcomb]
  have hnonneg :
      0 ≤ (513 / 50 : ℝ) * (x.ofLp 0 + (7309 / 10260 : ℝ) * x.ofLp 2) ^ 2 +
        (100386179 / 10260000 : ℝ) * (x.ofLp 2) ^ 2 +
        (513 / 50 : ℝ) * (x.ofLp 1 + (7309 / 10260 : ℝ) * x.ofLp 3) ^ 2 +
        (100386179 / 10260000 : ℝ) * (x.ofLp 3) ^ 2 := by
    positivity
  linarith

end Papers.arxiv_2406_06514
