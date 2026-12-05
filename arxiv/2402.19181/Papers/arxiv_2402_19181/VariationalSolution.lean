module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin M. Brown, Luke T. Peterson, Damennick
   B. Henry, Daniel J. Scheeres, "Structure of Periodic Orbit Families in the Hill Restricted
   4-Body Problem", arXiv:2402.19181, https://arxiv.org/abs/2402.19181, DOI:
   https://doi.org/10.1137/24m1637301. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19181.VariationalEquations
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Global Existence, Uniqueness, and Invertibility of the HR4BP Variational System

This module proves global existence, uniqueness, semigroup composition, invertibility, and a
non-degenerate positive-`m` witness for the coupled HR4BP variational system
`IsHr4bpVariationalSolution` along any collision-free trajectory `IsHr4bpSolution` via the
operator Dyson series `TauCeti.dysonSeriesLeft` and `TauCeti.dysonSeries`, under standard Lean
axioms (`arXiv:2402.19181`, Section 2.1 and Appendix A).

## Main declarations

- **Continuity along HR4BP solutions**: `continuous_hr4bpJacobianA_along_solution`,
  `continuous_hr4bpParamMatrixC_along_solution`, `hr4bpJacobianOp`,
  `continuous_hr4bpJacobianOp_along_solution`.
- **Canonical variational constructors**: `hr4bpStateTransition`, `hr4bpParamSensitivity`,
  `hr4bpStateTransition_mulVec`, `hr4bpStateTransition_init`, `hr4bpStateTransition_mul`,
  `isUnit_hr4bpStateTransition`, `hasDerivAt_hr4bpStateTransition`,
  `hr4bpParamSensitivity_init`, `hasDerivAt_hr4bpParamSensitivity`.
- **Global existence, uniqueness, and witness**: `isHr4bpVariationalSolution_constructed`,
  `IsHr4bpSolution.exists_variationalSolution`,
  `IsHr4bpVariationalSolution.eq_hr4bpStateTransition`,
  `IsHr4bpVariationalSolution.eq_hr4bpParamSensitivity`, `IsHr4bpVariationalSolution.unique`,
  `IsHr4bpSolution.existsUnique_variationalSolution`, `exists_pos_m_isHr4bpVariationalSolution`.

## Source correspondence

- `2_1_H4EM.tex`: `\label{eqn:HR4BPEOM}`.
- `A1_HEOM.tex`: `\label{eqn:EOMD2}`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_19181

open scoped Matrix

/-! ### 1. Continuity of the Variational Matrices Along HR4BP Solutions -/

private lemma continuous_hillVariationOrbit_left (m : ℝ) :
    Continuous fun τ ↦ hillVariationOrbit τ m := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simp only [Fin.zero_eta, hillVariationOrbit_apply_zero]; fun_prop
  · simp only [Fin.mk_one, hillVariationOrbit_apply_one]; fun_prop
  · simp only [Fin.reduceFinMk, hillVariationOrbit_apply_two]; fun_prop

private lemma continuous_hillVariationOrbitDerivM_left (m : ℝ) :
    Continuous fun τ ↦ hillVariationOrbitDerivM τ m := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simp only [Fin.zero_eta, hillVariationOrbitDerivM_apply_zero]; fun_prop
  · simp only [Fin.mk_one, hillVariationOrbitDerivM_apply_one]; fun_prop
  · simp only [Fin.reduceFinMk, hillVariationOrbitDerivM_apply_two]; fun_prop

private lemma continuous_hr4bpPrimaryVec1_along_solution {μ m : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsHr4bpSolution μ m r v) :
    Continuous fun τ ↦ hr4bpPrimaryVec1 μ m τ (r τ) := by
  simp only [hr4bpPrimaryVec1_def]
  exact hsol.continuous_pos.add
    ((continuous_const.add (continuous_hillVariationOrbit_left m)).const_smul μ)

private lemma continuous_hr4bpPrimaryVec2_along_solution {μ m : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsHr4bpSolution μ m r v) :
    Continuous fun τ ↦ hr4bpPrimaryVec2 μ m τ (r τ) := by
  simp only [hr4bpPrimaryVec2_def]
  exact hsol.continuous_pos.sub
    ((continuous_const.add (continuous_hillVariationOrbit_left m)).const_smul (1 - μ))

private lemma continuous_hr4bpHessianPotential_along_solution {μ m : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsHr4bpSolution μ m r v) :
    ∀ i j : Fin 3, Continuous fun τ ↦ hr4bpHessianPotential μ m τ (r τ) i j := by
  have hR1_cont := continuous_hr4bpPrimaryVec1_along_solution hsol
  have hR2_cont := continuous_hr4bpPrimaryVec2_along_solution hsol
  have hR1_ne : ∀ τ, ‖hr4bpPrimaryVec1 μ m τ (r τ)‖ ≠ 0 :=
    fun τ ↦ norm_ne_zero_iff.mpr (hsol.primaryVec1_ne_zero τ)
  have hR2_ne : ∀ τ, ‖hr4bpPrimaryVec2 μ m τ (r τ)‖ ≠ 0 :=
    fun τ ↦ norm_ne_zero_iff.mpr (hsol.primaryVec2_ne_zero τ)
  have hR1_c : ∀ k : Fin 3, Continuous fun τ ↦ hr4bpPrimaryVec1 μ m τ (r τ) k :=
    fun k ↦ (PiLp.continuous_apply 2 _ k).comp hR1_cont
  have hR2_c : ∀ k : Fin 3, Continuous fun τ ↦ hr4bpPrimaryVec2 μ m τ (r τ) k :=
    fun k ↦ (PiLp.continuous_apply 2 _ k).comp hR2_cont
  let Mq : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun τ ↦
    Matrix.of ![![1 + 2 * m + (3 / 2 : ℝ) * m ^ 2 * (1 + Real.cos (2 * τ)),
        -(3 / 2 : ℝ) * m ^ 2 * Real.sin (2 * τ), 0],
      ![-(3 / 2 : ℝ) * m ^ 2 * Real.sin (2 * τ),
        1 + 2 * m + (3 / 2 : ℝ) * m ^ 2 * (1 - Real.cos (2 * τ)), 0], ![0, 0, -(m ^ 2)]]
  intro i j
  have hgrav1 : Continuous fun τ ↦ (1 - μ) / ‖hr4bpPrimaryVec1 μ m τ (r τ)‖ ^ 3 :=
    continuous_const.div (hR1_cont.norm.pow 3) fun τ ↦ pow_ne_zero 3 (hR1_ne τ)
  have hgrav2 : Continuous fun τ ↦ μ / ‖hr4bpPrimaryVec2 μ m τ (r τ)‖ ^ 3 :=
    continuous_const.div (hR2_cont.norm.pow 3) fun τ ↦ pow_ne_zero 3 (hR2_ne τ)
  have hout1 : Continuous fun τ ↦ ((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ (r τ)‖ ^ 5) *
      (hr4bpPrimaryVec1 μ m τ (r τ) i * hr4bpPrimaryVec1 μ m τ (r τ) j) :=
    (continuous_const.div (hR1_cont.norm.pow 5) fun τ ↦ pow_ne_zero 5 (hR1_ne τ)).mul
      ((hR1_c i).mul (hR1_c j))
  have hout2 : Continuous fun τ ↦ (μ / ‖hr4bpPrimaryVec2 μ m τ (r τ)‖ ^ 5) *
      (hr4bpPrimaryVec2 μ m τ (r τ) i * hr4bpPrimaryVec2 μ m τ (r τ) j) :=
    (continuous_const.div (hR2_cont.norm.pow 5) fun τ ↦ pow_ne_zero 5 (hR2_ne τ)).mul
      ((hR2_c i).mul (hR2_c j))
  have hquad : Continuous fun τ ↦ Mq τ i j := by
    fin_cases i <;> fin_cases j <;> (dsimp [Mq]; fun_prop)
  have hcomb : Continuous fun τ ↦ Mq τ i j -
      hvoMassScaleRatio m * ((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ (r τ)‖ ^ 3 +
        μ / ‖hr4bpPrimaryVec2 μ m τ (r τ)‖ ^ 3) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
      3 * hvoMassScaleRatio m * (((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ (r τ)‖ ^ 5) *
        (hr4bpPrimaryVec1 μ m τ (r τ) i * hr4bpPrimaryVec1 μ m τ (r τ) j)) +
      3 * hvoMassScaleRatio m * ((μ / ‖hr4bpPrimaryVec2 μ m τ (r τ)‖ ^ 5) *
        (hr4bpPrimaryVec2 μ m τ (r τ) i * hr4bpPrimaryVec2 μ m τ (r τ) j)) :=
    ((hquad.sub (((hgrav1.add hgrav2).const_mul _).mul continuous_const)).add
      (hout1.const_mul _)).add (hout2.const_mul _)
  refine hcomb.congr fun τ ↦ ?_
  simp only [Mq, hr4bpHessianPotential_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    vecOuterProd_apply, smul_eq_mul]; ring

/-- Entrywise continuity of the `6 × 6` HR4BP state Jacobian `[A(τ, r(τ))]` along any
collision-free HR4BP solution. -/
theorem continuous_hr4bpJacobianA_along_solution {μ m : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) :
    ∀ i j : Fin 6, Continuous fun τ ↦ hr4bpJacobianA μ m τ (r τ) i j := by
  have hV := continuous_hr4bpHessianPotential_along_solution hsol
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hr4bpJacobianA_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    first | exact continuous_const | exact hV _ _

private lemma continuous_hr4bpGradPotentialDerivM_along_solution {μ m : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsHr4bpSolution μ m r v) :
    Continuous fun τ ↦ hr4bpGradPotentialDerivM μ m τ (r τ) := by
  have hr_c : ∀ k : Fin 3, Continuous fun τ ↦ r τ k :=
    fun k ↦ (PiLp.continuous_apply 2 _ k).comp hsol.continuous_pos
  have hR1 := continuous_hr4bpPrimaryVec1_along_solution hsol
  have hR2 := continuous_hr4bpPrimaryVec2_along_solution hsol
  have hρm := continuous_hillVariationOrbitDerivM_left m
  have hR1_ne : ∀ τ, ‖hr4bpPrimaryVec1 μ m τ (r τ)‖ ≠ 0 :=
    fun τ ↦ norm_ne_zero_iff.mpr (hsol.primaryVec1_ne_zero τ)
  have hR2_ne : ∀ τ, ‖hr4bpPrimaryVec2 μ m τ (r τ)‖ ≠ 0 :=
    fun τ ↦ norm_ne_zero_iff.mpr (hsol.primaryVec2_ne_zero τ)
  have hn1m : Continuous fun τ ↦ hr4bpPrimaryNorm1DerivM μ m τ (r τ) := by
    simp only [hr4bpPrimaryNorm1DerivM_def]
    exact (continuous_const.div hR1.norm hR1_ne).mul (hR1.inner hρm)
  have hn2m : Continuous fun τ ↦ hr4bpPrimaryNorm2DerivM μ m τ (r τ) := by
    simp only [hr4bpPrimaryNorm2DerivM_def]
    exact ((continuous_const.div hR2.norm hR2_ne).neg).mul (hR2.inner hρm)
  have hquad : Continuous fun τ ↦ (!₂[(2 + 3 * m) * r τ 0 +
        3 * m * (r τ 0 * Real.cos (2 * τ) - r τ 1 * Real.sin (2 * τ)),
      (2 + 3 * m) * r τ 1 -
        3 * m * (r τ 1 * Real.cos (2 * τ) + r τ 0 * Real.sin (2 * τ)),
      -2 * m * r τ 2] : EuclideanSpace ℝ (Fin 3)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · have h0 := hr_c 0; have h1 := hr_c 1
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact (continuous_const.mul h0).add (continuous_const.mul
        ((h0.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
          (h1.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))))
    · have h0 := hr_c 0; have h1 := hr_c 1
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact (continuous_const.mul h1).sub (continuous_const.mul
        ((h1.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
          (h0.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))))
    · have h2 := hr_c 2
      simp only [Fin.reduceFinMk, Matrix.cons_val]
      exact continuous_const.mul h2
  have ht1 : Continuous fun τ ↦
      ((m ^ 2 / (hvoScaleA0 m) ^ 3) *
        ((1 - μ) * μ / (‖hr4bpPrimaryVec1 μ m τ (r τ)‖ ^ 3 * ‖hr4bpPrimaryVec2 μ m τ (r τ)‖ ^ 3)) *
        (‖hr4bpPrimaryVec1 μ m τ (r τ)‖ ^ 3 - ‖hr4bpPrimaryVec2 μ m τ (r τ)‖ ^ 3)) •
        hillVariationOrbitDerivM τ m :=
    ((continuous_const.mul (continuous_const.div
      ((hR1.norm.pow 3).mul (hR2.norm.pow 3))
      fun τ ↦ mul_ne_zero (pow_ne_zero 3 (hR1_ne τ)) (pow_ne_zero 3 (hR2_ne τ)))).mul
      ((hR1.norm.pow 3).sub (hR2.norm.pow 3))).smul hρm
  have ht2 : Continuous fun τ ↦
      ((m / (hvoScaleA0 m) ^ 4) * ((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ (r τ)‖ ^ 4) *
        (3 * m * hvoScaleA0 m * hr4bpPrimaryNorm1DerivM μ m τ (r τ) -
          2 * hvoScaleA0 m * ‖hr4bpPrimaryVec1 μ m τ (r τ)‖ +
          3 * m * ‖hr4bpPrimaryVec1 μ m τ (r τ)‖ * hvoScaleA0Deriv m)) •
        hr4bpPrimaryVec1 μ m τ (r τ) :=
    ((continuous_const.mul (continuous_const.div (hR1.norm.pow 4)
      fun τ ↦ pow_ne_zero 4 (hR1_ne τ))).mul
      (((continuous_const.mul hn1m).sub (continuous_const.mul hR1.norm)).add
        ((continuous_const.mul hR1.norm).mul continuous_const))).smul hR1
  have ht3 : Continuous fun τ ↦
      ((m / (hvoScaleA0 m) ^ 4) * (μ / ‖hr4bpPrimaryVec2 μ m τ (r τ)‖ ^ 4) *
        (3 * m * hvoScaleA0 m * hr4bpPrimaryNorm2DerivM μ m τ (r τ) -
          2 * hvoScaleA0 m * ‖hr4bpPrimaryVec2 μ m τ (r τ)‖ +
          3 * m * ‖hr4bpPrimaryVec2 μ m τ (r τ)‖ * hvoScaleA0Deriv m)) •
        hr4bpPrimaryVec2 μ m τ (r τ) :=
    ((continuous_const.mul (continuous_const.div (hR2.norm.pow 4)
      fun τ ↦ pow_ne_zero 4 (hR2_ne τ))).mul
      (((continuous_const.mul hn2m).sub (continuous_const.mul hR2.norm)).add
        ((continuous_const.mul hR2.norm).mul continuous_const))).smul hR2
  exact (((hquad.add ht1).add ht2).add ht3).congr fun τ ↦ by
    simp only [hr4bpGradPotentialDerivM_def, Pi.add_apply]

private lemma continuous_hr4bpGradPotentialDerivMu_along_solution {μ m : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsHr4bpSolution μ m r v) :
    Continuous fun τ ↦ hr4bpGradPotentialDerivMu μ m τ (r τ) := by
  have hR1 := continuous_hr4bpPrimaryVec1_along_solution hsol
  have hR2 := continuous_hr4bpPrimaryVec2_along_solution hsol
  have hρ := continuous_hillVariationOrbit_left m
  have hR1_ne : ∀ τ, ‖hr4bpPrimaryVec1 μ m τ (r τ)‖ ≠ 0 :=
    fun τ ↦ norm_ne_zero_iff.mpr (hsol.primaryVec1_ne_zero τ)
  have hR2_ne : ∀ τ, ‖hr4bpPrimaryVec2 μ m τ (r τ)‖ ≠ 0 :=
    fun τ ↦ norm_ne_zero_iff.mpr (hsol.primaryVec2_ne_zero τ)
  have hn1mu : Continuous fun τ ↦ hr4bpPrimaryNorm1DerivMu μ m τ (r τ) := by
    simp only [hr4bpPrimaryNorm1DerivMu_def]
    exact (continuous_const.div hR1.norm hR1_ne).mul (hR1.inner (continuous_const.add hρ))
  have hn2mu : Continuous fun τ ↦ hr4bpPrimaryNorm2DerivMu μ m τ (r τ) := by
    simp only [hr4bpPrimaryNorm2DerivMu_def]
    exact (continuous_const.div hR2.norm hR2_ne).mul (hR2.inner (continuous_const.add hρ))
  have ht1 : Continuous fun τ ↦
      (hvoMassScaleRatio m / ‖hr4bpPrimaryVec1 μ m τ (r τ)‖ ^ 4 *
        (‖hr4bpPrimaryVec1 μ m τ (r τ)‖ + 3 * (1 - μ) * hr4bpPrimaryNorm1DerivMu μ m τ (r τ))) •
        hr4bpPrimaryVec1 μ m τ (r τ) :=
    ((continuous_const.div (hR1.norm.pow 4) fun τ ↦ pow_ne_zero 4 (hR1_ne τ)).mul
      (hR1.norm.add (continuous_const.mul hn1mu))).smul hR1
  have ht2 : Continuous fun τ ↦
      (hvoMassScaleRatio m / ‖hr4bpPrimaryVec2 μ m τ (r τ)‖ ^ 4 *
        (-‖hr4bpPrimaryVec2 μ m τ (r τ)‖ + 3 * μ * hr4bpPrimaryNorm2DerivMu μ m τ (r τ))) •
        hr4bpPrimaryVec2 μ m τ (r τ) :=
    ((continuous_const.div (hR2.norm.pow 4) fun τ ↦ pow_ne_zero 4 (hR2_ne τ)).mul
      (hR2.norm.neg.add (continuous_const.mul hn2mu))).smul hR2
  have ht3 : Continuous fun τ ↦
      (hvoMassScaleRatio m *
        ((1 - μ) / ‖hr4bpPrimaryVec1 μ m τ (r τ)‖ ^ 3 +
          μ / ‖hr4bpPrimaryVec2 μ m τ (r τ)‖ ^ 3)) •
        (hillVariationOrbit τ m + iHat) :=
    (continuous_const.mul
      ((continuous_const.div (hR1.norm.pow 3) fun τ ↦ pow_ne_zero 3 (hR1_ne τ)).add
        (continuous_const.div (hR2.norm.pow 3) fun τ ↦ pow_ne_zero 3 (hR2_ne τ)))).smul
      (hρ.add continuous_const)
  exact ((ht1.add ht2).sub ht3).congr fun τ ↦ by
    simp only [hr4bpGradPotentialDerivMu_def, Pi.add_apply, Pi.sub_apply]

/-- Entrywise continuity of the `6 × 2` HR4BP parameter-sensitivity matrix `[C(τ, r(τ), v(τ))]`
along any collision-free HR4BP solution. -/
theorem continuous_hr4bpParamMatrixC_along_solution {μ m : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsHr4bpSolution μ m r v) :
    ∀ (i : Fin 6) (j : Fin 2), Continuous fun τ ↦ hr4bpParamMatrixC μ m τ (r τ, v τ) i j := by
  have hcor : Continuous fun τ ↦ euclidCross omegaVec (v τ) :=
    (euclidCross omegaVec).continuous_of_finiteDimensional.comp hsol.continuous_vel
  have hcm : Continuous fun τ ↦
      -(2 : ℝ) • euclidCross omegaVec (v τ) + hr4bpGradPotentialDerivM μ m τ (r τ) :=
    (hcor.const_smul (-2 : ℝ)).add (continuous_hr4bpGradPotentialDerivM_along_solution hsol)
  have hcmu : Continuous fun τ ↦ hr4bpGradPotentialDerivMu μ m τ (r τ) :=
    continuous_hr4bpGradPotentialDerivMu_along_solution hsol
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hr4bpParamMatrixC_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    first
    | exact continuous_const
    | exact (PiLp.continuous_apply 2 _ _).comp hcm
    | exact (PiLp.continuous_apply 2 _ _).comp hcmu

/-! ### 2. Continuous Linear Operator Lift and Canonical Variational Constructors -/

/-- Continuous linear operator lift of the `6 × 6` HR4BP state Jacobian `[A(τ, r(τ))]` acting on
`Fin 6 → ℝ`. -/
def hr4bpJacobianOp (μ m : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
  (Matrix.mulVecLin (hr4bpJacobianA μ m τ (r τ))).toContinuousLinearMap

lemma hr4bpJacobianOp_def (μ m : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    hr4bpJacobianOp μ m r τ =
      (Matrix.mulVecLin (hr4bpJacobianA μ m τ (r τ))).toContinuousLinearMap := by rfl

@[simp]
lemma hr4bpJacobianOp_apply (μ m : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin 3)) (τ : ℝ)
    (x : Fin 6 → ℝ) :
    hr4bpJacobianOp μ m r τ x = hr4bpJacobianA μ m τ (r τ) *ᵥ x := by rfl

/-- Continuity of the operator-valued Jacobian `τ ↦ hr4bpJacobianOp μ m r τ` along any
collision-free HR4BP solution. -/
theorem continuous_hr4bpJacobianOp_along_solution {μ m : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) : Continuous (hr4bpJacobianOp μ m r) := by
  let toOp : Matrix (Fin 6) (Fin 6) ℝ →ₗ[ℝ] ((Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ)) :=
    { toFun := fun M ↦ (Matrix.mulVecLin M).toContinuousLinearMap
      map_add' := fun M N ↦ by ext x i; simp
      map_smul' := fun c M ↦ by ext x i; simp }
  have hA : Continuous fun τ ↦ hr4bpJacobianA μ m τ (r τ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_hr4bpJacobianA_along_solution hsol i j
  exact toOp.continuous_of_finiteDimensional.comp hA

/-- Canonical `6 × 6` state transition matrix `Φ(τ, τ₀)` constructed via the operator Dyson series
of `hr4bpJacobianOp μ m r`. -/
def hr4bpStateTransition (μ m τ₀ : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    (TauCeti.dysonSeriesLeft (hr4bpJacobianOp μ m r) τ
      (TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) τ₀ (Pi.single j 1))) i

lemma hr4bpStateTransition_def (μ m τ₀ : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    hr4bpStateTransition μ m τ₀ r τ =
      Matrix.of fun i j ↦
        (TauCeti.dysonSeriesLeft (hr4bpJacobianOp μ m r) τ
          (TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) τ₀ (Pi.single j 1))) i := by rfl

/-- Canonical `6 × 2` parameter-sensitivity matrix `Ψ(τ, τ₀)` constructed by variation of
constants from the Dyson series of `hr4bpJacobianOp μ m r` and `hr4bpParamMatrixC`. -/
def hr4bpParamSensitivity (μ m τ₀ : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    (TauCeti.dysonSeriesLeft (hr4bpJacobianOp μ m r) τ
      (∫ s in τ₀..τ,
        TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) s
          (fun k ↦ hr4bpParamMatrixC μ m s (r s, v s) k j))) i

lemma hr4bpParamSensitivity_def (μ m τ₀ : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    hr4bpParamSensitivity μ m τ₀ r v τ =
      Matrix.of fun i j ↦
        (TauCeti.dysonSeriesLeft (hr4bpJacobianOp μ m r) τ
          (∫ s in τ₀..τ,
            TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) s
              (fun k ↦ hr4bpParamMatrixC μ m s (r s, v s) k j))) i := by rfl

/-! ### 3. Core Properties of `hr4bpStateTransition` and `hr4bpParamSensitivity` -/

/-- Matrix-vector action of `hr4bpStateTransition μ m τ₀ r τ` coincides with the operator
propagator `dysonSeriesLeft M τ ∘ dysonSeries (-M) τ₀`. -/
theorem hr4bpStateTransition_mulVec (μ m τ₀ : ℝ) (r : ℝ → EuclideanSpace ℝ (Fin 3)) (τ : ℝ)
    (x : Fin 6 → ℝ) :
    hr4bpStateTransition μ m τ₀ r τ *ᵥ x =
      TauCeti.dysonSeriesLeft (hr4bpJacobianOp μ m r) τ
        (TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) τ₀ x) := by
  let T : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
    (TauCeti.dysonSeriesLeft (hr4bpJacobianOp μ m r) τ).comp
      (TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) τ₀)
  have hx : x = ∑ j : Fin 6, x j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hT : T x = ∑ j : Fin 6, x j • T (Pi.single j 1) := by
    conv_lhs => rw [hx]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul T (x j) (Pi.single j 1)
  ext i
  have hTi := congr_fun hT i
  simp only [T, ContinuousLinearMap.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hTi
  rw [hTi, hr4bpStateTransition_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm]

/-- Initial condition `hr4bpStateTransition μ m τ₀ r τ₀ = 1` at the base epoch `τ₀`. -/
theorem hr4bpStateTransition_init {μ m τ₀ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) :
    hr4bpStateTransition μ m τ₀ r τ₀ = 1 := by
  have hM := continuous_hr4bpJacobianOp_along_solution hsol
  have hid := TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hM τ₀
  ext i j
  have hcomp :
      TauCeti.dysonSeriesLeft (hr4bpJacobianOp μ m r) τ₀
        (TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) τ₀ (Pi.single j (1 : ℝ))) =
      Pi.single j 1 := by
    have := congr_arg (fun L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) ↦ L (Pi.single j (1 : ℝ))) hid
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using this
  rw [hr4bpStateTransition_def, Matrix.of_apply, hcomp, Pi.single_apply, Matrix.one_apply]

/-- Semigroup cocycle law `Φ(τ₂, τ₁) * Φ(τ₁, τ₀) = Φ(τ₂, τ₀)` for the HR4BP state transition
matrix. -/
theorem hr4bpStateTransition_mul {μ m : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) (τ₂ τ₁ τ₀ : ℝ) :
    hr4bpStateTransition μ m τ₁ r τ₂ * hr4bpStateTransition μ m τ₀ r τ₁ =
      hr4bpStateTransition μ m τ₀ r τ₂ := by
  have hM := continuous_hr4bpJacobianOp_along_solution hsol
  have hid := TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hM τ₁
  ext i j
  have hvec :
      (hr4bpStateTransition μ m τ₁ r τ₂ * hr4bpStateTransition μ m τ₀ r τ₁) *ᵥ Pi.single j 1 =
        hr4bpStateTransition μ m τ₀ r τ₂ *ᵥ Pi.single j 1 := by
    rw [← Matrix.mulVec_mulVec, hr4bpStateTransition_mulVec, hr4bpStateTransition_mulVec,
      hr4bpStateTransition_mulVec]
    have hmid :
        TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) τ₁
          (TauCeti.dysonSeriesLeft (hr4bpJacobianOp μ m r) τ₁
            (TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) τ₀ (Pi.single j 1))) =
        TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) τ₀ (Pi.single j 1) := by
      have := congr_arg
        (fun L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) ↦
          L (TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) τ₀ (Pi.single j 1))) hid
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using this
    rw [hmid]
  simpa [Matrix.mulVec_single_one] using congr_fun hvec i

/-- Invertibility of the state transition matrix `hr4bpStateTransition μ m τ₀ r τ` for all `τ`. -/
theorem isUnit_hr4bpStateTransition {μ m τ₀ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) (τ : ℝ) :
    IsUnit (hr4bpStateTransition μ m τ₀ r τ) := by
  refine isUnit_iff_exists.mpr ⟨hr4bpStateTransition μ m τ r τ₀, ?_, ?_⟩
  · rw [hr4bpStateTransition_mul hsol, hr4bpStateTransition_init hsol]
  · rw [hr4bpStateTransition_mul hsol, hr4bpStateTransition_init hsol]

/-- Entrywise variational ODE `Φ'(τ) = [A(τ, r(τ))] Φ(τ)` for `hr4bpStateTransition`. -/
theorem hasDerivAt_hr4bpStateTransition {μ m τ₀ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) (τ : ℝ) (i j : Fin 6) :
    HasDerivAt (fun t ↦ hr4bpStateTransition μ m τ₀ r t i j)
      ((hr4bpJacobianA μ m τ (r τ) * hr4bpStateTransition μ m τ₀ r τ) i j) τ := by
  have hM := continuous_hr4bpJacobianOp_along_solution hsol
  let x₀ : Fin 6 → ℝ := TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) τ₀ (Pi.single j 1)
  have hvec := TauCeti.hasDerivAt_dysonSeriesLeft_apply hM x₀ τ
  have hi := (hasDerivAt_pi.mp hvec) i
  refine (hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    rw [hr4bpStateTransition_def, Matrix.of_apply])).congr_deriv ?_
  have hcol : TauCeti.dysonSeriesLeft (hr4bpJacobianOp μ m r) τ x₀ =
      hr4bpStateTransition μ m τ₀ r τ *ᵥ Pi.single j 1 :=
    (hr4bpStateTransition_mulVec μ m τ₀ r τ (Pi.single j 1)).symm
  rw [hcol, hr4bpJacobianOp_apply, Matrix.mulVec_mulVec]
  simp

/-- Initial condition `hr4bpParamSensitivity μ m τ₀ r v τ₀ = 0` at the base epoch `τ₀`. -/
theorem hr4bpParamSensitivity_init (μ m τ₀ : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) :
    hr4bpParamSensitivity μ m τ₀ r v τ₀ = 0 := by
  ext i j
  simp [hr4bpParamSensitivity_def, intervalIntegral.integral_same]

/-- Entrywise inhomogeneous variational ODE `Ψ'(τ) = [A(τ, r(τ))] Ψ(τ) + [C(τ, r(τ), v(τ))]` for
`hr4bpParamSensitivity`. -/
theorem hasDerivAt_hr4bpParamSensitivity {μ m τ₀ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) (τ : ℝ) (i : Fin 6) (j : Fin 2) :
    HasDerivAt (fun t ↦ hr4bpParamSensitivity μ m τ₀ r v t i j)
      ((hr4bpJacobianA μ m τ (r τ) * hr4bpParamSensitivity μ m τ₀ r v τ +
        hr4bpParamMatrixC μ m τ (r τ, v τ)) i j) τ := by
  have hM := continuous_hr4bpJacobianOp_along_solution hsol
  let c : ℝ → Fin 6 → ℝ := fun s k ↦ hr4bpParamMatrixC μ m s (r s, v s) k j
  have hc : Continuous c :=
    continuous_pi fun k ↦ continuous_hr4bpParamMatrixC_along_solution hsol k j
  have hg : Continuous fun s ↦ TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) s (c s) :=
    (TauCeti.continuous_dysonSeries hM.neg).clm_apply hc
  let x₀ : Fin 6 → ℝ := ∫ s in τ₀..0, TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) s (c s)
  have hsplit : ∀ t : ℝ,
      x₀ + ∫ s in 0..t, TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) s (c s) =
        ∫ s in τ₀..t, TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) s (c s) := fun t ↦
    intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable τ₀ 0) (hg.intervalIntegrable 0 t)
  have hvec := TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hM hc x₀ τ
  have hi := (hasDerivAt_pi.mp hvec) i
  refine (hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    simp only [hr4bpParamSensitivity_def, Matrix.of_apply, c, hsplit t])).congr_deriv ?_
  rw [hsplit τ]
  have hcol :
      TauCeti.dysonSeriesLeft (hr4bpJacobianOp μ m r) τ
        (∫ s in τ₀..τ, TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) s (c s)) =
      fun k ↦ hr4bpParamSensitivity μ m τ₀ r v τ k j := by
    ext k; simp [hr4bpParamSensitivity_def, c]
  rw [Pi.add_apply, hcol, hr4bpJacobianOp_apply]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, c]

/-! ### 4. Global Existence, Uniqueness, and Non-Degenerate Witness -/

/-- The constructed matrices `(hr4bpStateTransition, hr4bpParamSensitivity)` solve the coupled
HR4BP variational system along any collision-free HR4BP trajectory. -/
theorem isHr4bpVariationalSolution_constructed {μ m τ₀ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) :
    IsHr4bpVariationalSolution μ m τ₀ r v
      (hr4bpStateTransition μ m τ₀ r) (hr4bpParamSensitivity μ m τ₀ r v) := by
  rw [isHr4bpVariationalSolution_def]
  exact ⟨hsol, hr4bpStateTransition_init hsol, hr4bpParamSensitivity_init μ m τ₀ r v,
    hasDerivAt_hr4bpStateTransition hsol, hasDerivAt_hr4bpParamSensitivity hsol⟩

/-- Every collision-free HR4BP solution admits a global variational solution `(Φ, Ψ)` for any
initial epoch `τ₀`. -/
theorem IsHr4bpSolution.exists_variationalSolution {μ m : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsHr4bpSolution μ m r v) (τ₀ : ℝ) :
    ∃ Φ Ψ, IsHr4bpVariationalSolution μ m τ₀ r v Φ Ψ :=
  ⟨hr4bpStateTransition μ m τ₀ r, hr4bpParamSensitivity μ m τ₀ r v,
    isHr4bpVariationalSolution_constructed hsol⟩

/-- Any variational state transition matrix `Φ` equals the canonical Dyson-series constructor
`hr4bpStateTransition μ m τ₀ r`. -/
theorem IsHr4bpVariationalSolution.eq_hr4bpStateTransition {μ m τ₀ : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {Φ : ℝ → Matrix (Fin 6) (Fin 6) ℝ}
    {Ψ : ℝ → Matrix (Fin 6) (Fin 2) ℝ} (hvar : IsHr4bpVariationalSolution μ m τ₀ r v Φ Ψ) :
    Φ = hr4bpStateTransition μ m τ₀ r := by
  have hM := continuous_hr4bpJacobianOp_along_solution hvar.solution
  funext τ
  ext i j
  let w : ℝ → Fin 6 → ℝ := fun t k ↦ Φ t k j
  have hw : ∀ t, HasDerivAt w (hr4bpJacobianOp μ m r t (w t)) t := fun t ↦
    hasDerivAt_pi.mpr fun k ↦ by
      simpa only [hr4bpJacobianOp_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, w] using
        hvar.hasDerivAt_phi t k j
  have heq : ∀ t, w t = TauCeti.dysonSeriesLeft (hr4bpJacobianOp μ m r) t (w 0) :=
    fun t ↦ TauCeti.eq_dysonSeriesLeft_apply hM hw t
  have hwτ₀ : w τ₀ = Pi.single j (1 : ℝ) := by
    ext k
    simp [w, hvar.phi_init, Matrix.one_apply, Pi.single_apply]
  have hw0 : w 0 = TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) τ₀ (Pi.single j 1) := by
    have hid := TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hM τ₀
    have h1 := congr_arg
      (fun v : Fin 6 → ℝ ↦ TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) τ₀ v)
      (hwτ₀.symm.trans (heq τ₀))
    have h2 := congr_arg (fun L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) ↦ L (w 0)) hid
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      one_apply_eq_self] at h2
    exact h2.symm.trans h1.symm
  have hτ := congr_fun (heq τ) i
  rw [hw0] at hτ
  simpa [w, hr4bpStateTransition_def] using hτ

/-- Any variational parameter-sensitivity matrix `Ψ` equals the canonical variation-of-constants
constructor `hr4bpParamSensitivity μ m τ₀ r v`. -/
theorem IsHr4bpVariationalSolution.eq_hr4bpParamSensitivity {μ m τ₀ : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {Φ : ℝ → Matrix (Fin 6) (Fin 6) ℝ}
    {Ψ : ℝ → Matrix (Fin 6) (Fin 2) ℝ} (hvar : IsHr4bpVariationalSolution μ m τ₀ r v Φ Ψ) :
    Ψ = hr4bpParamSensitivity μ m τ₀ r v := by
  have hM := continuous_hr4bpJacobianOp_along_solution hvar.solution
  funext τ
  ext i j
  let w : ℝ → Fin 6 → ℝ := fun t k ↦ Ψ t k j
  let c : ℝ → Fin 6 → ℝ := fun t k ↦ hr4bpParamMatrixC μ m t (r t, v t) k j
  have hc : Continuous c :=
    continuous_pi fun k ↦ continuous_hr4bpParamMatrixC_along_solution hvar.solution k j
  have hg : Continuous fun s ↦ TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) s (c s) :=
    (TauCeti.continuous_dysonSeries hM.neg).clm_apply hc
  have hw : ∀ t, HasDerivAt w (hr4bpJacobianOp μ m r t (w t) + c t) t := fun t ↦
    hasDerivAt_pi.mpr fun k ↦ by
      simpa only [Pi.add_apply, hr4bpJacobianOp_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
        Matrix.mul_apply, w, c] using hvar.hasDerivAt_psi t k j
  have heq : ∀ t, w t =
      TauCeti.dysonSeriesLeft (hr4bpJacobianOp μ m r) t
        (w 0 + ∫ s in 0..t, TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) s (c s)) :=
    fun t ↦ TauCeti.eq_dysonSeriesLeft_apply_add_integral hM hc hw t
  have hwτ₀ : w τ₀ = 0 := by ext k; simp [w, hvar.psi_init]
  have hw0 : w 0 = ∫ s in τ₀..0, TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) s (c s) := by
    have hid := TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hM τ₀
    have h1 := congr_arg
      (fun v : Fin 6 → ℝ ↦ TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) τ₀ v)
      (hwτ₀.symm.trans (heq τ₀))
    have h2 := congr_arg
      (fun L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) ↦
        L (w 0 + ∫ s in 0..τ₀, TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) s (c s))) hid
    simp only [map_zero] at h1
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      one_apply_eq_self] at h2
    have hsum0 :
        w 0 + ∫ s in 0..τ₀, TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) s (c s) = 0 :=
      (h1.trans h2).symm
    calc w 0
        = -(∫ s in 0..τ₀, TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) s (c s)) :=
          eq_neg_of_add_eq_zero_left hsum0
      _ = ∫ s in τ₀..0, TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) s (c s) :=
          (intervalIntegral.integral_symm 0 τ₀).symm
  have hcomb :
      w 0 + ∫ s in 0..τ, TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) s (c s) =
        ∫ s in τ₀..τ, TauCeti.dysonSeries (-hr4bpJacobianOp μ m r) s (c s) := by
    rw [hw0]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable τ₀ 0) (hg.intervalIntegrable 0 τ)
  have hτ := congr_fun (heq τ) i
  rw [hcomb] at hτ
  simpa [w, c, hr4bpParamSensitivity_def] using hτ

/-- Global uniqueness of the coupled HR4BP variational solution `(Φ, Ψ)`. -/
theorem IsHr4bpVariationalSolution.unique {μ m τ₀ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {Φ₁ Φ₂ : ℝ → Matrix (Fin 6) (Fin 6) ℝ} {Ψ₁ Ψ₂ : ℝ → Matrix (Fin 6) (Fin 2) ℝ}
    (h₁ : IsHr4bpVariationalSolution μ m τ₀ r v Φ₁ Ψ₁)
    (h₂ : IsHr4bpVariationalSolution μ m τ₀ r v Φ₂ Ψ₂) :
    Φ₁ = Φ₂ ∧ Ψ₁ = Ψ₂ :=
  ⟨h₁.eq_hr4bpStateTransition.trans h₂.eq_hr4bpStateTransition.symm,
    h₁.eq_hr4bpParamSensitivity.trans h₂.eq_hr4bpParamSensitivity.symm⟩

/-- Global existence and uniqueness of the coupled HR4BP variational solution `(Φ, Ψ)` along any
collision-free HR4BP trajectory. -/
theorem IsHr4bpSolution.existsUnique_variationalSolution {μ m : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsHr4bpSolution μ m r v) (τ₀ : ℝ) :
    ∃! p : (ℝ → Matrix (Fin 6) (Fin 6) ℝ) × (ℝ → Matrix (Fin 6) (Fin 2) ℝ),
      IsHr4bpVariationalSolution μ m τ₀ r v p.1 p.2 := by
  refine ⟨(hr4bpStateTransition μ m τ₀ r, hr4bpParamSensitivity μ m τ₀ r v),
    isHr4bpVariationalSolution_constructed hsol, ?_⟩
  rintro ⟨Φ, Ψ⟩ hvar
  exact Prod.ext hvar.eq_hr4bpStateTransition hvar.eq_hr4bpParamSensitivity

/-- Non-degenerate positive-`m` witness: there exists `0 < m ≤ 1 / 2` admitting a global HR4BP
variational solution `(Φ, Ψ)` along the barycentric equilibrium at `μ = 1 / 2` whose state
transition matrix `Φ(τ)` is everywhere invertible and non-constant (`∃ τ, Φ τ ≠ 1`). -/
theorem exists_pos_m_isHr4bpVariationalSolution :
    ∃ m > 0, m ≤ 1 / 2 ∧
      ∃ Φ Ψ, IsHr4bpVariationalSolution (1 / 2) m 0 (fun _ ↦ 0) (fun _ ↦ 0) Φ Ψ ∧
        (∀ τ, IsUnit (Φ τ)) ∧ (∃ τ, Φ τ ≠ 1) := by
  obtain ⟨m, hm0, hm_half, hsol⟩ := exists_pos_m_isHr4bpSolution
  let Φ := hr4bpStateTransition (1 / 2) m 0 (fun _ ↦ 0)
  let Ψ := hr4bpParamSensitivity (1 / 2) m 0 (fun _ ↦ 0) (fun _ ↦ 0)
  have hvar := isHr4bpVariationalSolution_constructed (τ₀ := 0) hsol
  refine ⟨m, hm0, hm_half, Φ, Ψ, hvar, isUnit_hr4bpStateTransition hsol, ?_⟩
  by_contra hconst
  push Not at hconst
  have hfun : (fun t ↦ Φ t 0 3) = fun _ ↦ (0 : ℝ) := by
    funext t; simp [hconst t]
  have hd0 : HasDerivAt (fun t ↦ Φ t 0 3) 0 0 := by
    rw [hfun]; exact hasDerivAt_const 0 (0 : ℝ)
  have hd1 : HasDerivAt (fun t ↦ Φ t 0 3) 1 0 := by
    have h := hvar.hasDerivAt_phi 0 0 3
    have hval : (hr4bpJacobianA (1 / 2) m 0 0 * Φ 0) 0 3 = 1 := by
      dsimp only [Φ]
      rw [hvar.phi_init, Matrix.mul_one, hr4bpJacobianA_def]
      norm_num [Matrix.of_apply]
    rwa [hval] at h
  exact zero_ne_one (hd0.unique hd1)

end Papers.arxiv_2402_19181

end
end
