module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Guy Caputo, Adel Hamdi, "Tracking
   disturbances in transmission networks", arXiv:2411.05462 (v1),
   https://arxiv.org/abs/2411.05462, DOI: https://doi.org/10.1088/1361-6420/ade4f8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Equiv.Defs
public import PaperLib.Analysis.ODE.LinearScalar
public import PaperLib.Analysis.ODE.Wronskian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar Modal ODE Basis, Abel Wronskian, Iterated Operator, and Block Mode Indexing

This module formalizes the scalar damped modal oscillator theory and mode indexing from
Jean-Guy Caputo and Adel Hamdi, *"Tracking disturbances in transmission networks"*
(`arXiv:2411.05462v1`, Proposition on the modal decomposition of `X⁰` and Appendices on the
proof of initial-condition identifiability and gradient matrix indexing), under standard Lean
axioms.

## Main declarations

* Discriminant and characteristic roots: `modeDiscriminant`, `modeRootPos`, `modeRootNeg`.
* Canonical normalized fundamental solutions at `t = 0`: `modalBasisA` and `modalBasisB`,
  handling all three regimes (`D > 0`, `D = 0`, `D < 0`) for arbitrary `η, ωSq : ℝ`.
* Regularity, initial values, ODE satisfaction, and exact solution classifications:
  `contDiff_modalBasisA`, `contDiff_modalBasisB`, `modalBasisA_zero`, `deriv_modalBasisA_zero`,
  `modalBasisB_zero`, `deriv_modalBasisB_zero`, `isSecondOrderLinearSol_modalBasisA`,
  `isSecondOrderLinearSol_modalBasisB`, `modalBasis_sol_iff`, `modalBasis_sol_iff_exists`,
  `eq_modalBasis_of_isSecondOrderLinearSolOn`, and
  `eq_modalBasis_of_isSecondOrderLinearSolOn_Ioo`.
* Abel Wronskian and pointwise linear independence: `scalarWronskian_modalBasis`,
  `scalarWronskian_modalBasis_ne_zero`, and `modalBasis_linearIndependent_at`.
* Damped second-order scalar operator and its iterates: `dampedSecondOrderScalarOp`, linearity
  and `ContDiff ℝ ⊤` preservation lemmas, `dampedSecondOrderScalarOp_modalBasisA`,
  `dampedSecondOrderScalarOp_modalBasisB`, and `iterate_dampedSecondOrderScalarOp_eq`.
* Bijective block offset mode indexing vs. the paper's `k + ℓ - 1` formula:
  `naivePaperModeIndex`, `naivePaperModeIndex_collision`, `modeBlockOffset`, `modeBlockIndex`,
  `modeBlockIndex_bijective`, and `modeBlockEquiv`.

## Source correspondence

* Modal basis functions `𝒜_k`, `ℬ_k`, discriminant `D_k = η² - 4 ω_k²`, and characteristic
  roots `r_k`, `\bar r_k`: Section on determination of the healthy network state and the
  appendix proving the closed-form modal representation.
* Iterated damped scalar operator `d²/dt² + η d/dt`: supporting algebra for the appendix proof
  of initial-condition uniqueness.
* Mode indexing `Y_{k + ℓ - 1}` and `Y_{N + k + ℓ - 1}`: gradient vectorization in the
  section on healthy-state reconstruction and the appendix on the gradient `∇J`.

## Formalization Notes

* The paper's 1-based flat index formula `k + ℓ - 1` (`naivePaperModeIndex`) collides whenever
  eigenvalue multiplicities allow distinct pairs `(k, ℓ)` with equal sum `k + ℓ` (for instance,
  `naivePaperModeIndex 1 2 = 2 = naivePaperModeIndex 2 1`); `modeBlockIndex` and
  `modeBlockEquiv` provide the canonical bijective block-offset indexing of `(k, ℓ)` into
  `Fin (∑ k, m k)`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2411_05462

/-! ### 1. Discriminant and Characteristic Roots -/

section DiscriminantRoots

/-- Characteristic discriminant `D = η² - 4 ω²` of the damped scalar oscillator
`y'' + η y' + ω² y = 0`. -/
def modeDiscriminant (η ωSq : ℝ) : ℝ := η ^ 2 - 4 * ωSq

/-- Unfolding lemma for `modeDiscriminant`. -/
theorem modeDiscriminant_def (η ωSq : ℝ) : modeDiscriminant η ωSq = η ^ 2 - 4 * ωSq := rfl

/-- Pointwise evaluation lemma for `modeDiscriminant`. -/
@[simp, grind =]
theorem modeDiscriminant_apply (η ωSq : ℝ) : modeDiscriminant η ωSq = η ^ 2 - 4 * ωSq := rfl

/-- Larger characteristic root `(-η + √D) / 2` of `r² + η r + ω² = 0`. -/
noncomputable def modeRootPos (η ωSq : ℝ) : ℝ :=
  (-η + Real.sqrt (modeDiscriminant η ωSq)) / 2

/-- Unfolding lemma for `modeRootPos`. -/
theorem modeRootPos_def (η ωSq : ℝ) :
    modeRootPos η ωSq = (-η + Real.sqrt (modeDiscriminant η ωSq)) / 2 := rfl

/-- Pointwise evaluation lemma for `modeRootPos`. -/
@[simp, grind =]
theorem modeRootPos_apply (η ωSq : ℝ) :
    modeRootPos η ωSq = (-η + Real.sqrt (modeDiscriminant η ωSq)) / 2 := rfl

/-- Smaller characteristic root `-(η + √D) / 2` of `r² + η r + ω² = 0`. -/
noncomputable def modeRootNeg (η ωSq : ℝ) : ℝ :=
  -(η + Real.sqrt (modeDiscriminant η ωSq)) / 2

/-- Unfolding lemma for `modeRootNeg`. -/
theorem modeRootNeg_def (η ωSq : ℝ) :
    modeRootNeg η ωSq = -(η + Real.sqrt (modeDiscriminant η ωSq)) / 2 := rfl

/-- Pointwise evaluation lemma for `modeRootNeg`. -/
@[simp, grind =]
theorem modeRootNeg_apply (η ωSq : ℝ) :
    modeRootNeg η ωSq = -(η + Real.sqrt (modeDiscriminant η ωSq)) / 2 := rfl

/-- The sum of the two characteristic roots equals `-η`. -/
theorem modeRootPos_add_modeRootNeg (η ωSq : ℝ) :
    modeRootPos η ωSq + modeRootNeg η ωSq = -η := by
  simp only [modeRootPos_apply, modeRootNeg_apply]; ring

/-- The difference `modeRootNeg - modeRootPos` equals `-√D`. -/
theorem modeRootNeg_sub_modeRootPos (η ωSq : ℝ) :
    modeRootNeg η ωSq - modeRootPos η ωSq = -Real.sqrt (modeDiscriminant η ωSq) := by
  simp only [modeRootPos_apply, modeRootNeg_apply]; ring

/-- When `0 ≤ modeDiscriminant η ωSq`, the product of the characteristic roots equals `ωSq`. -/
theorem modeRootPos_mul_modeRootNeg {η ωSq : ℝ} (hD : 0 ≤ modeDiscriminant η ωSq) :
    modeRootPos η ωSq * modeRootNeg η ωSq = ωSq := by
  have hsq : Real.sqrt (modeDiscriminant η ωSq) ^ 2 = modeDiscriminant η ωSq := Real.sq_sqrt hD
  simp only [modeRootPos_apply, modeRootNeg_apply, modeDiscriminant_apply] at hsq ⊢
  linear_combination (-hsq) / 4

/-- When `0 < modeDiscriminant η ωSq`, the two characteristic roots are distinct. -/
theorem modeRootPos_ne_modeRootNeg {η ωSq : ℝ} (hD : 0 < modeDiscriminant η ωSq) :
    modeRootPos η ωSq ≠ modeRootNeg η ωSq := by
  intro h
  have hdiff : modeRootNeg η ωSq - modeRootPos η ωSq = 0 := sub_eq_zero.mpr h.symm
  rw [modeRootNeg_sub_modeRootPos, neg_eq_zero, Real.sqrt_eq_zero hD.le] at hdiff
  linarith

/-- When `0 < modeDiscriminant η ωSq`, `modeRootNeg η ωSq - modeRootPos η ωSq ≠ 0`. -/
theorem modeRootNeg_sub_modeRootPos_ne_zero {η ωSq : ℝ} (hD : 0 < modeDiscriminant η ωSq) :
    modeRootNeg η ωSq - modeRootPos η ωSq ≠ 0 :=
  sub_ne_zero.mpr (modeRootPos_ne_modeRootNeg hD).symm

end DiscriminantRoots

/-! ### 2. Modal Fundamental Solutions `modalBasisA` and `modalBasisB` -/

section ModalBasisDefs

/-- First canonical modal basis solution `𝒜(t)` of `y'' + η y' + ωSq y = 0` normalized by
`𝒜(0) = 1` and `𝒜'(0) = 0`, across overdamped (`D > 0`), critically damped (`D = 0`), and
underdamped (`D < 0`) discriminant regimes. -/
noncomputable def modalBasisA (η ωSq t : ℝ) : ℝ :=
  if 0 < modeDiscriminant η ωSq then
    (modeRootNeg η ωSq * Real.exp (modeRootPos η ωSq * t) -
      modeRootPos η ωSq * Real.exp (modeRootNeg η ωSq * t)) /
      (modeRootNeg η ωSq - modeRootPos η ωSq)
  else if modeDiscriminant η ωSq = 0 then
    (1 + η / 2 * t) * Real.exp (-(η / 2) * t)
  else
    Real.exp (-(η / 2) * t) *
      (Real.cos (Real.sqrt (-modeDiscriminant η ωSq) / 2 * t) +
        (η / Real.sqrt (-modeDiscriminant η ωSq)) *
          Real.sin (Real.sqrt (-modeDiscriminant η ωSq) / 2 * t))

/-- Function-level unfolding lemma for `modalBasisA`. -/
theorem modalBasisA_def (η ωSq : ℝ) :
    modalBasisA η ωSq = fun t ↦
      if 0 < modeDiscriminant η ωSq then
        (modeRootNeg η ωSq * Real.exp (modeRootPos η ωSq * t) -
          modeRootPos η ωSq * Real.exp (modeRootNeg η ωSq * t)) /
          (modeRootNeg η ωSq - modeRootPos η ωSq)
      else if modeDiscriminant η ωSq = 0 then
        (1 + η / 2 * t) * Real.exp (-(η / 2) * t)
      else
        Real.exp (-(η / 2) * t) *
          (Real.cos (Real.sqrt (-modeDiscriminant η ωSq) / 2 * t) +
            (η / Real.sqrt (-modeDiscriminant η ωSq)) *
              Real.sin (Real.sqrt (-modeDiscriminant η ωSq) / 2 * t)) := rfl

/-- Overdamped (`0 < modeDiscriminant η ωSq`) evaluation formula for `modalBasisA`. -/
theorem modalBasisA_of_pos {η ωSq : ℝ} (hD : 0 < modeDiscriminant η ωSq) (t : ℝ) :
    modalBasisA η ωSq t =
      (modeRootNeg η ωSq * Real.exp (modeRootPos η ωSq * t) -
        modeRootPos η ωSq * Real.exp (modeRootNeg η ωSq * t)) /
        (modeRootNeg η ωSq - modeRootPos η ωSq) := by
  rw [modalBasisA_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hD).elim

/-- Critically damped (`modeDiscriminant η ωSq = 0`) evaluation formula for `modalBasisA`. -/
theorem modalBasisA_of_zero {η ωSq : ℝ} (hD : modeDiscriminant η ωSq = 0) (t : ℝ) :
    modalBasisA η ωSq t = (1 + η / 2 * t) * Real.exp (-(η / 2) * t) := by
  rw [modalBasisA_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_left_iff.mpr fun h ↦ (h hD).elim]

/-- Underdamped (`modeDiscriminant η ωSq < 0`) evaluation formula for `modalBasisA`. -/
theorem modalBasisA_of_neg {η ωSq : ℝ} (hD : modeDiscriminant η ωSq < 0) (t : ℝ) :
    modalBasisA η ωSq t =
      Real.exp (-(η / 2) * t) *
        (Real.cos (Real.sqrt (-modeDiscriminant η ωSq) / 2 * t) +
          (η / Real.sqrt (-modeDiscriminant η ωSq)) *
            Real.sin (Real.sqrt (-modeDiscriminant η ωSq) / 2 * t)) := by
  rw [modalBasisA_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ (hD.not_gt h).elim, ite_eq_right_iff.mpr fun h ↦ (hD.ne h).elim]

/-- Second canonical modal basis solution `ℬ(t)` of `y'' + η y' + ωSq y = 0` normalized by
`ℬ(0) = 0` and `ℬ'(0) = 1`, across overdamped (`D > 0`), critically damped (`D = 0`), and
underdamped (`D < 0`) discriminant regimes. -/
noncomputable def modalBasisB (η ωSq t : ℝ) : ℝ :=
  if 0 < modeDiscriminant η ωSq then
    (Real.exp (modeRootNeg η ωSq * t) - Real.exp (modeRootPos η ωSq * t)) /
      (modeRootNeg η ωSq - modeRootPos η ωSq)
  else if modeDiscriminant η ωSq = 0 then
    t * Real.exp (-(η / 2) * t)
  else
    2 * Real.exp (-(η / 2) * t) / Real.sqrt (-modeDiscriminant η ωSq) *
      Real.sin (Real.sqrt (-modeDiscriminant η ωSq) / 2 * t)

/-- Function-level unfolding lemma for `modalBasisB`. -/
theorem modalBasisB_def (η ωSq : ℝ) :
    modalBasisB η ωSq = fun t ↦
      if 0 < modeDiscriminant η ωSq then
        (Real.exp (modeRootNeg η ωSq * t) - Real.exp (modeRootPos η ωSq * t)) /
          (modeRootNeg η ωSq - modeRootPos η ωSq)
      else if modeDiscriminant η ωSq = 0 then
        t * Real.exp (-(η / 2) * t)
      else
        2 * Real.exp (-(η / 2) * t) / Real.sqrt (-modeDiscriminant η ωSq) *
          Real.sin (Real.sqrt (-modeDiscriminant η ωSq) / 2 * t) := rfl

/-- Overdamped (`0 < modeDiscriminant η ωSq`) evaluation formula for `modalBasisB`. -/
theorem modalBasisB_of_pos {η ωSq : ℝ} (hD : 0 < modeDiscriminant η ωSq) (t : ℝ) :
    modalBasisB η ωSq t =
      (Real.exp (modeRootNeg η ωSq * t) - Real.exp (modeRootPos η ωSq * t)) /
        (modeRootNeg η ωSq - modeRootPos η ωSq) := by
  rw [modalBasisB_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hD).elim

/-- Critically damped (`modeDiscriminant η ωSq = 0`) evaluation formula for `modalBasisB`. -/
theorem modalBasisB_of_zero {η ωSq : ℝ} (hD : modeDiscriminant η ωSq = 0) (t : ℝ) :
    modalBasisB η ωSq t = t * Real.exp (-(η / 2) * t) := by
  rw [modalBasisB_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_left_iff.mpr fun h ↦ (h hD).elim]

/-- Underdamped (`modeDiscriminant η ωSq < 0`) evaluation formula for `modalBasisB`. -/
theorem modalBasisB_of_neg {η ωSq : ℝ} (hD : modeDiscriminant η ωSq < 0) (t : ℝ) :
    modalBasisB η ωSq t =
      2 * Real.exp (-(η / 2) * t) / Real.sqrt (-modeDiscriminant η ωSq) *
        Real.sin (Real.sqrt (-modeDiscriminant η ωSq) / 2 * t) := by
  rw [modalBasisB_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ (hD.not_gt h).elim, ite_eq_right_iff.mpr fun h ↦ (hD.ne h).elim]

end ModalBasisDefs

/-! ### 3. Smoothness, Initial Conditions, and ODE Solutions -/

section ModalBasisProperties

private lemma contDiff_exp_mul (c : ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp (c * t)) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (c * τ)) (c * Real.exp (c * t)) t := by
  simpa only [mul_one, mul_comm] using ((hasDerivAt_id' t).const_mul c).exp

private lemma hasDerivAt_cos_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.cos (c * τ)) (-c * Real.sin (c * t)) t := by
  simpa only [mul_one] using (((hasDerivAt_id' t).const_mul c).cos).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.sin (c * τ)) (c * Real.cos (c * t)) t := by
  simpa only [mul_one] using (((hasDerivAt_id' t).const_mul c).sin).congr_deriv (by ring)

/-- Smoothness (`C^ω`, `ContDiff ℝ ⊤`) of `modalBasisA η ωSq` on `ℝ` for every `η, ωSq : ℝ`. -/
theorem contDiff_modalBasisA (η ωSq : ℝ) : ContDiff ℝ ⊤ (modalBasisA η ωSq) := by
  rcases lt_trichotomy (modeDiscriminant η ωSq) 0 with hD | hD | hD
  · rw [show modalBasisA η ωSq = fun t ↦ Real.exp (-(η / 2) * t) *
        (Real.cos (Real.sqrt (-modeDiscriminant η ωSq) / 2 * t) +
          (η / Real.sqrt (-modeDiscriminant η ωSq)) *
            Real.sin (Real.sqrt (-modeDiscriminant η ωSq) / 2 * t))
      from funext (modalBasisA_of_neg hD)]
    exact (contDiff_exp_mul _).mul
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).add
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
  · rw [show modalBasisA η ωSq = fun t ↦ (1 + η / 2 * t) * Real.exp (-(η / 2) * t)
      from funext (modalBasisA_of_zero hD)]
    exact (contDiff_const.add (contDiff_const.mul contDiff_id)).mul (contDiff_exp_mul _)
  · rw [show modalBasisA η ωSq = fun t ↦
        (modeRootNeg η ωSq * Real.exp (modeRootPos η ωSq * t) -
          modeRootPos η ωSq * Real.exp (modeRootNeg η ωSq * t)) /
          (modeRootNeg η ωSq - modeRootPos η ωSq) from funext (modalBasisA_of_pos hD)]
    exact ((contDiff_const.mul (contDiff_exp_mul _)).sub
      (contDiff_const.mul (contDiff_exp_mul _))).div_const _

/-- Smoothness (`C^ω`, `ContDiff ℝ ⊤`) of `modalBasisB η ωSq` on `ℝ` for every `η, ωSq : ℝ`. -/
theorem contDiff_modalBasisB (η ωSq : ℝ) : ContDiff ℝ ⊤ (modalBasisB η ωSq) := by
  rcases lt_trichotomy (modeDiscriminant η ωSq) 0 with hD | hD | hD
  · rw [show modalBasisB η ωSq = fun t ↦
        2 * Real.exp (-(η / 2) * t) / Real.sqrt (-modeDiscriminant η ωSq) *
          Real.sin (Real.sqrt (-modeDiscriminant η ωSq) / 2 * t)
      from funext (modalBasisB_of_neg hD)]
    exact (((contDiff_const.mul (contDiff_exp_mul _)).div_const _).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  · rw [show modalBasisB η ωSq = fun t ↦ t * Real.exp (-(η / 2) * t)
      from funext (modalBasisB_of_zero hD)]
    exact contDiff_id.mul (contDiff_exp_mul _)
  · rw [show modalBasisB η ωSq = fun t ↦
        (Real.exp (modeRootNeg η ωSq * t) - Real.exp (modeRootPos η ωSq * t)) /
          (modeRootNeg η ωSq - modeRootPos η ωSq) from funext (modalBasisB_of_pos hD)]
    exact ((contDiff_exp_mul _).sub (contDiff_exp_mul _)).div_const _

/-- Initial value `modalBasisA η ωSq 0 = 1`. -/
@[simp]
theorem modalBasisA_zero (η ωSq : ℝ) : modalBasisA η ωSq 0 = 1 := by
  rcases lt_trichotomy (modeDiscriminant η ωSq) 0 with hD | hD | hD
  · rw [modalBasisA_of_neg hD]; simp
  · rw [modalBasisA_of_zero hD]; simp
  · rw [modalBasisA_of_pos hD]
    simp only [mul_zero, Real.exp_zero, mul_one]
    exact div_self (modeRootNeg_sub_modeRootPos_ne_zero hD)

/-- Initial value `modalBasisB η ωSq 0 = 0`. -/
@[simp]
theorem modalBasisB_zero (η ωSq : ℝ) : modalBasisB η ωSq 0 = 0 := by
  rcases lt_trichotomy (modeDiscriminant η ωSq) 0 with hD | hD | hD
  · rw [modalBasisB_of_neg hD]; simp
  · rw [modalBasisB_of_zero hD]; simp
  · rw [modalBasisB_of_pos hD]; simp

/-- Initial derivative `deriv (modalBasisA η ωSq) 0 = 0`. -/
@[simp]
theorem deriv_modalBasisA_zero (η ωSq : ℝ) : deriv (modalBasisA η ωSq) 0 = 0 := by
  rcases lt_trichotomy (modeDiscriminant η ωSq) 0 with hD | hD | hD
  · set s := Real.sqrt (-modeDiscriminant η ωSq)
    have hs : s ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hD)).ne'
    rw [show modalBasisA η ωSq = fun t ↦ Real.exp (-(η / 2) * t) *
        (Real.cos (s / 2 * t) + (η / s) * Real.sin (s / 2 * t))
      from funext (modalBasisA_of_neg hD)]
    have h1 := hasDerivAt_exp_mul (-(η / 2)) 0
    have h2 := (hasDerivAt_cos_mul (s / 2) 0).fun_add
      ((hasDerivAt_sin_mul (s / 2) 0).const_mul (η / s))
    refine ((h1.fun_mul h2).congr_deriv ?_).deriv
    simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero, one_mul]
    field_simp [hs]; ring
  · rw [show modalBasisA η ωSq = fun t ↦ (1 + η / 2 * t) * Real.exp (-(η / 2) * t)
      from funext (modalBasisA_of_zero hD)]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + η / 2 * t) (η / 2) 0 := by
      simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul (η / 2)).const_add 1
    refine ((h1.fun_mul (hasDerivAt_exp_mul (-(η / 2)) 0)).congr_deriv ?_).deriv
    simp only [mul_zero, add_zero, Real.exp_zero]; ring
  · rw [show modalBasisA η ωSq = fun t ↦
        (modeRootNeg η ωSq * Real.exp (modeRootPos η ωSq * t) -
          modeRootPos η ωSq * Real.exp (modeRootNeg η ωSq * t)) /
          (modeRootNeg η ωSq - modeRootPos η ωSq) from funext (modalBasisA_of_pos hD)]
    have h1 := (hasDerivAt_exp_mul (modeRootPos η ωSq) 0).const_mul (modeRootNeg η ωSq)
    have h2 := (hasDerivAt_exp_mul (modeRootNeg η ωSq) 0).const_mul (modeRootPos η ωSq)
    refine (((h1.fun_sub h2).div_const _).congr_deriv ?_).deriv
    simp only [mul_zero, Real.exp_zero, mul_one]; ring

/-- Initial derivative `deriv (modalBasisB η ωSq) 0 = 1`. -/
@[simp]
theorem deriv_modalBasisB_zero (η ωSq : ℝ) : deriv (modalBasisB η ωSq) 0 = 1 := by
  rcases lt_trichotomy (modeDiscriminant η ωSq) 0 with hD | hD | hD
  · set s := Real.sqrt (-modeDiscriminant η ωSq)
    have hs : s ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hD)).ne'
    rw [show modalBasisB η ωSq = fun t ↦ 2 * Real.exp (-(η / 2) * t) / s * Real.sin (s / 2 * t)
      from funext (modalBasisB_of_neg hD)]
    have h1 := ((hasDerivAt_exp_mul (-(η / 2)) 0).const_mul 2).div_const s
    refine ((h1.fun_mul (hasDerivAt_sin_mul (s / 2) 0)).congr_deriv ?_).deriv
    simp only [mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_add]
    field_simp [hs]
  · rw [show modalBasisB η ωSq = fun t ↦ t * Real.exp (-(η / 2) * t)
      from funext (modalBasisB_of_zero hD)]
    refine (((hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_exp_mul (-(η / 2)) 0)).congr_deriv
      (by simp)).deriv
  · rw [show modalBasisB η ωSq = fun t ↦
        (Real.exp (modeRootNeg η ωSq * t) - Real.exp (modeRootPos η ωSq * t)) /
          (modeRootNeg η ωSq - modeRootPos η ωSq) from funext (modalBasisB_of_pos hD)]
    have h1 := hasDerivAt_exp_mul (modeRootNeg η ωSq) 0
    have h2 := hasDerivAt_exp_mul (modeRootPos η ωSq) 0
    refine (((h1.fun_sub h2).div_const _).congr_deriv ?_).deriv
    simp only [mul_zero, Real.exp_zero, mul_one]
    exact div_self (modeRootNeg_sub_modeRootPos_ne_zero hD)

private lemma ode_coeff_eq_distinctRoots {η ωSq : ℝ} (hD : 0 < modeDiscriminant η ωSq) :
    (fun _ : ℝ ↦ η) = (fun _ : ℝ ↦ -(modeRootPos η ωSq + modeRootNeg η ωSq)) ∧
      (fun _ : ℝ ↦ ωSq) = (fun _ : ℝ ↦ modeRootPos η ωSq * modeRootNeg η ωSq) :=
  ⟨funext fun _ ↦ by rw [modeRootPos_add_modeRootNeg, neg_neg],
   funext fun _ ↦ (modeRootPos_mul_modeRootNeg hD.le).symm⟩

private lemma ode_coeff_eq_doubleRoot {η ωSq : ℝ} (hD : modeDiscriminant η ωSq = 0) :
    (fun _ : ℝ ↦ η) = (fun _ : ℝ ↦ -(2 * (-(η / 2)))) ∧
      (fun _ : ℝ ↦ ωSq) = (fun _ : ℝ ↦ (-(η / 2)) ^ 2) := by
  rw [modeDiscriminant_apply] at hD
  exact ⟨funext fun _ ↦ by ring, funext fun _ ↦ by linarith⟩

private lemma ode_coeff_eq_complexRoots {η ωSq : ℝ} (hD : modeDiscriminant η ωSq < 0) :
    (fun _ : ℝ ↦ η) = (fun _ : ℝ ↦ -(2 * (-(η / 2)))) ∧
      (fun _ : ℝ ↦ ωSq) =
        (fun _ : ℝ ↦ (-(η / 2)) ^ 2 + (Real.sqrt (-modeDiscriminant η ωSq) / 2) ^ 2) := by
  have hsq : Real.sqrt (-modeDiscriminant η ωSq) ^ 2 = -modeDiscriminant η ωSq :=
    Real.sq_sqrt (neg_pos.mpr hD).le
  refine ⟨funext fun _ ↦ by ring, funext fun _ ↦ ?_⟩
  rw [div_pow, hsq, modeDiscriminant_apply]; ring

/-- `modalBasisA η ωSq` is a global `C²` solution of `y'' + η y' + ωSq y = 0`. -/
theorem isSecondOrderLinearSol_modalBasisA (η ωSq : ℝ) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ η) (fun _ ↦ ωSq) 0 (modalBasisA η ωSq) := by
  rcases lt_trichotomy (modeDiscriminant η ωSq) 0 with hD | hD | hD
  · obtain ⟨h1, h2⟩ := ode_coeff_eq_complexRoots hD
    have hω : Real.sqrt (-modeDiscriminant η ωSq) / 2 ≠ 0 :=
      div_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr hD)).ne' (by norm_num)
    rw [h1, h2, ODE.isSecondOrderLinearSol_const_complexRoots_iff (-(η / 2)) hω]
    exact ⟨1, η / Real.sqrt (-modeDiscriminant η ωSq),
      fun t ↦ by rw [modalBasisA_of_neg hD, one_mul]⟩
  · obtain ⟨h1, h2⟩ := ode_coeff_eq_doubleRoot hD
    rw [h1, h2, ODE.isSecondOrderLinearSol_const_doubleRoot_iff (-(η / 2))]
    exact ⟨1, η / 2, fun t ↦ modalBasisA_of_zero hD t⟩
  · obtain ⟨h1, h2⟩ := ode_coeff_eq_distinctRoots hD
    rw [h1, h2, ODE.isSecondOrderLinearSol_const_distinctRoots_iff (modeRootPos_ne_modeRootNeg hD)]
    refine ⟨modeRootNeg η ωSq / (modeRootNeg η ωSq - modeRootPos η ωSq),
      -(modeRootPos η ωSq / (modeRootNeg η ωSq - modeRootPos η ωSq)), fun t ↦ ?_⟩
    rw [modalBasisA_of_pos hD]; ring

/-- `modalBasisB η ωSq` is a global `C²` solution of `y'' + η y' + ωSq y = 0`. -/
theorem isSecondOrderLinearSol_modalBasisB (η ωSq : ℝ) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ η) (fun _ ↦ ωSq) 0 (modalBasisB η ωSq) := by
  rcases lt_trichotomy (modeDiscriminant η ωSq) 0 with hD | hD | hD
  · obtain ⟨h1, h2⟩ := ode_coeff_eq_complexRoots hD
    have hω : Real.sqrt (-modeDiscriminant η ωSq) / 2 ≠ 0 :=
      div_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr hD)).ne' (by norm_num)
    rw [h1, h2, ODE.isSecondOrderLinearSol_const_complexRoots_iff (-(η / 2)) hω]
    refine ⟨0, 2 / Real.sqrt (-modeDiscriminant η ωSq), fun t ↦ ?_⟩
    rw [modalBasisB_of_neg hD, zero_mul, zero_add]; ring
  · obtain ⟨h1, h2⟩ := ode_coeff_eq_doubleRoot hD
    rw [h1, h2, ODE.isSecondOrderLinearSol_const_doubleRoot_iff (-(η / 2))]
    exact ⟨0, 1, fun t ↦ by rw [modalBasisB_of_zero hD]; ring⟩
  · obtain ⟨h1, h2⟩ := ode_coeff_eq_distinctRoots hD
    rw [h1, h2, ODE.isSecondOrderLinearSol_const_distinctRoots_iff (modeRootPos_ne_modeRootNeg hD)]
    refine ⟨-(1 / (modeRootNeg η ωSq - modeRootPos η ωSq)),
      1 / (modeRootNeg η ωSq - modeRootPos η ωSq), fun t ↦ ?_⟩
    rw [modalBasisB_of_pos hD]; ring

/-- **Exact initial-value modal basis classification on `ℝ`**: `y` is a global `C²` solution of
`y'' + η y' + ωSq y = 0` iff `y(t) = y(0) 𝒜(t) + y'(0) ℬ(t)` for all `t : ℝ`. -/
theorem modalBasis_sol_iff (η ωSq : ℝ) (y : ℝ → ℝ) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ η) (fun _ ↦ ωSq) 0 y ↔
      ∀ t : ℝ, y t = y 0 * modalBasisA η ωSq t + deriv y 0 * modalBasisB η ωSq t := by
  constructor
  · intro hy
    rcases lt_trichotomy (modeDiscriminant η ωSq) 0 with hD | hD | hD
    · obtain ⟨h1, h2⟩ := ode_coeff_eq_complexRoots hD
      have hω : Real.sqrt (-modeDiscriminant η ωSq) / 2 ≠ 0 :=
        div_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr hD)).ne' (by norm_num)
      rw [h1, h2, ODE.isSecondOrderLinearSol_const_complexRoots_iff (-(η / 2)) hω] at hy
      rcases hy with ⟨c₁, c₂, hc⟩
      set s := Real.sqrt (-modeDiscriminant η ωSq)
      have hs : s ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hD)).ne'
      have hy0 : y 0 = c₁ := by
        simpa only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero,
          one_mul] using hc 0
      have hdy0 : deriv y 0 = -(η / 2) * c₁ + c₂ * (s / 2) := by
        rw [show y = fun t ↦ Real.exp (-(η / 2) * t) *
            (c₁ * Real.cos (s / 2 * t) + c₂ * Real.sin (s / 2 * t)) from funext hc]
        have h1d := hasDerivAt_exp_mul (-(η / 2)) 0
        have h2d := ((hasDerivAt_cos_mul (s / 2) 0).const_mul c₁).fun_add
          ((hasDerivAt_sin_mul (s / 2) 0).const_mul c₂)
        have hd := (h1d.fun_mul h2d).deriv
        simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one, one_mul] at hd
        linarith
      intro t
      rw [hc t, modalBasisA_of_neg hD t, modalBasisB_of_neg hD t, hy0, hdy0]
      change Real.exp (-(η / 2) * t) * (c₁ * Real.cos (s / 2 * t) + c₂ * Real.sin (s / 2 * t)) =
        c₁ * (Real.exp (-(η / 2) * t) * (Real.cos (s / 2 * t) + η / s * Real.sin (s / 2 * t))) +
          (-(η / 2) * c₁ + c₂ * (s / 2)) *
            (2 * Real.exp (-(η / 2) * t) / s * Real.sin (s / 2 * t))
      field_simp [hs]; ring
    · obtain ⟨h1, h2⟩ := ode_coeff_eq_doubleRoot hD
      rw [h1, h2, ODE.isSecondOrderLinearSol_const_doubleRoot_iff (-(η / 2))] at hy
      rcases hy with ⟨c₁, c₂, hc⟩
      have hy0 : y 0 = c₁ := by simpa only [mul_zero, add_zero, Real.exp_zero, mul_one] using hc 0
      have hdy0 : deriv y 0 = c₂ - η / 2 * c₁ := by
        rw [show y = fun t ↦ (c₁ + c₂ * t) * Real.exp (-(η / 2) * t) from funext hc]
        have h1d : HasDerivAt (fun t : ℝ ↦ c₁ + c₂ * t) c₂ 0 := by
          simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul c₂).const_add c₁
        have hd := (h1d.fun_mul (hasDerivAt_exp_mul (-(η / 2)) 0)).deriv
        simp only [mul_zero, add_zero, Real.exp_zero, mul_one] at hd; linarith
      intro t; rw [hc t, modalBasisA_of_zero hD t, modalBasisB_of_zero hD t, hy0, hdy0]; ring
    · obtain ⟨h1, h2⟩ := ode_coeff_eq_distinctRoots hD
      rw [h1, h2, ODE.isSecondOrderLinearSol_const_distinctRoots_iff
        (modeRootPos_ne_modeRootNeg hD)] at hy
      rcases hy with ⟨c₁, c₂, hc⟩
      have hne := modeRootNeg_sub_modeRootPos_ne_zero hD
      have hy0 : y 0 = c₁ + c₂ := by simpa only [mul_zero, Real.exp_zero, mul_one] using hc 0
      have hdy0 : deriv y 0 = c₁ * modeRootPos η ωSq + c₂ * modeRootNeg η ωSq := by
        rw [show y = fun t ↦ c₁ * Real.exp (modeRootPos η ωSq * t) +
            c₂ * Real.exp (modeRootNeg η ωSq * t) from funext hc]
        have h1d := (hasDerivAt_exp_mul (modeRootPos η ωSq) 0).const_mul c₁
        have h2d := (hasDerivAt_exp_mul (modeRootNeg η ωSq) 0).const_mul c₂
        have hd := (h1d.fun_add h2d).deriv
        simp only [mul_zero, Real.exp_zero, mul_one] at hd; linarith
      intro t
      rw [hc t, modalBasisA_of_pos hD t, modalBasisB_of_pos hD t, hy0, hdy0]
      field_simp [hne]; ring
  · intro hy
    rw [show y = y 0 • modalBasisA η ωSq + deriv y 0 • modalBasisB η ωSq from
      funext fun t ↦ by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hy t]
    exact (ODE.secondOrderHomSolSubmodule (fun _ ↦ 1) (fun _ ↦ η) (fun _ ↦ ωSq)).add_mem
      ((ODE.secondOrderHomSolSubmodule ..).smul_mem (y 0)
        (isSecondOrderLinearSol_modalBasisA η ωSq))
      ((ODE.secondOrderHomSolSubmodule ..).smul_mem (deriv y 0)
        (isSecondOrderLinearSol_modalBasisB η ωSq))

/-- **Existential modal basis classification on `ℝ`**: `y` is a global `C²` solution of
`y'' + η y' + ωSq y = 0` iff `y(t) = c₁ 𝒜(t) + c₂ ℬ(t)` for some `c₁, c₂ : ℝ`. -/
theorem modalBasis_sol_iff_exists (η ωSq : ℝ) (y : ℝ → ℝ) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ η) (fun _ ↦ ωSq) 0 y ↔
      ∃ c₁ c₂ : ℝ, ∀ t : ℝ, y t = c₁ * modalBasisA η ωSq t + c₂ * modalBasisB η ωSq t := by
  constructor
  · intro hy; exact ⟨y 0, deriv y 0, (modalBasis_sol_iff η ωSq y).mp hy⟩
  · rintro ⟨c₁, c₂, hy⟩
    rw [show y = c₁ • modalBasisA η ωSq + c₂ • modalBasisB η ωSq from
      funext fun t ↦ by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hy t]
    exact (ODE.secondOrderHomSolSubmodule (fun _ ↦ 1) (fun _ ↦ η) (fun _ ↦ ωSq)).add_mem
      ((ODE.secondOrderHomSolSubmodule ..).smul_mem c₁ (isSecondOrderLinearSol_modalBasisA η ωSq))
      ((ODE.secondOrderHomSolSubmodule ..).smul_mem c₂ (isSecondOrderLinearSol_modalBasisB η ωSq))

end ModalBasisProperties

/-! ### 4. Abel Wronskian, Linear Independence, and Local-Interval Uniqueness -/

section WronskianAndUniqueness

private lemma contDiffAt_deriv_of_two {y : ℝ → ℝ} {t : ℝ} (hy : ContDiffAt ℝ 2 y t) :
    ContDiffAt ℝ 1 (deriv y) t := by
  obtain ⟨f', ⟨u, hu, hff'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hy
  exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt).comp t hf'
    ).congr_of_eventuallyEq (eventually_of_mem hu fun τ hτ ↦ (hff' τ hτ).hasDerivAt.deriv)

private lemma hasDerivAt_deriv_of_contDiffAt_two {y : ℝ → ℝ} {t : ℝ} (hy : ContDiffAt ℝ 2 y t) :
    HasDerivAt (deriv y) (iteratedDeriv 2 y t) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((contDiffAt_deriv_of_two hy).differentiableAt (by decide)).hasDerivAt

private lemma hasDerivWithinAt_of_solOn {η ωSq : ℝ} {J : Set ℝ} {y : ℝ → ℝ}
    (hy : ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) (fun _ ↦ η) (fun _ ↦ ωSq) 0 J y) :
    (∀ t ∈ J, HasDerivWithinAt y (deriv y t / 1) J t) ∧
      ∀ t ∈ J, HasDerivWithinAt (deriv y) (-(η / 1) * deriv y t - ωSq * y t) J t := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [div_one]; exact ((hy.1 t ht).differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt
  · have heq := hy.2 t ht
    simp only [ODE.secondOrderLinearOp_apply, one_mul, Pi.zero_apply] at heq
    rw [div_one, show -η * deriv y t - ωSq * y t = iteratedDeriv 2 y t by linarith]
    exact (hasDerivAt_deriv_of_contDiffAt_two (hy.1 t ht)).hasDerivWithinAt

/-- **Abel Wronskian identity** for the canonical modal basis:
`W(𝒜, ℬ)(t) = exp (-η t)` for all `t : ℝ`. -/
theorem scalarWronskian_modalBasis (η ωSq t : ℝ) :
    TauCeti.scalarWronskian (modalBasisA η ωSq) (deriv (modalBasisA η ωSq))
      (modalBasisB η ωSq) (deriv (modalBasisB η ωSq)) t = Real.exp (-η * t) := by
  obtain ⟨hA, hA'⟩ := hasDerivWithinAt_of_solOn ((isSecondOrderLinearSol_modalBasisA η ωSq).on univ)
  obtain ⟨hB, hB'⟩ := hasDerivWithinAt_of_solOn ((isSecondOrderLinearSol_modalBasisB η ωSq).on univ)
  have hW := TauCeti.scalarWronskian_eq_exp_neg_integral_mul ordConnected_univ
    (p := fun _ ↦ (1 : ℝ)) (r := fun _ ↦ η) (q := fun _ ↦ ωSq)
    (fun _ _ ↦ one_ne_zero) continuousOn_const hA hA' hB hB' (mem_univ 0) (mem_univ t)
  have hW0 : TauCeti.scalarWronskian (modalBasisA η ωSq) (deriv (modalBasisA η ωSq))
      (modalBasisB η ωSq) (deriv (modalBasisB η ωSq)) 0 = 1 := by
    simp [TauCeti.scalarWronskian_apply]
  rw [hW0, mul_one] at hW
  simpa only [div_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    ← neg_mul, mul_comm t η] using hW

/-- The Abel Wronskian of `modalBasisA` and `modalBasisB` never vanishes. -/
theorem scalarWronskian_modalBasis_ne_zero (η ωSq t : ℝ) :
    TauCeti.scalarWronskian (modalBasisA η ωSq) (deriv (modalBasisA η ωSq))
      (modalBasisB η ωSq) (deriv (modalBasisB η ωSq)) t ≠ 0 := by
  rw [scalarWronskian_modalBasis]; exact Real.exp_ne_zero _

/-- Pointwise linear independence of `(modalBasisA, modalBasisB)` and their derivatives at any
`t₀ : ℝ` via nonvanishing Wronskian. -/
theorem modalBasis_linearIndependent_at (η ωSq t₀ : ℝ) {c₁ c₂ : ℝ}
    (h0 : c₁ * modalBasisA η ωSq t₀ + c₂ * modalBasisB η ωSq t₀ = 0)
    (h1 : c₁ * deriv (modalBasisA η ωSq) t₀ + c₂ * deriv (modalBasisB η ωSq) t₀ = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hW := scalarWronskian_modalBasis_ne_zero η ωSq t₀
  rw [TauCeti.scalarWronskian_apply] at hW
  have hc1 : (modalBasisA η ωSq t₀ * deriv (modalBasisB η ωSq) t₀ -
      deriv (modalBasisA η ωSq) t₀ * modalBasisB η ωSq t₀) * c₁ = 0 := by
    linear_combination deriv (modalBasisB η ωSq) t₀ * h0 - modalBasisB η ωSq t₀ * h1
  have hc2 : (modalBasisA η ωSq t₀ * deriv (modalBasisB η ωSq) t₀ -
      deriv (modalBasisA η ωSq) t₀ * modalBasisB η ωSq t₀) * c₂ = 0 := by
    linear_combination modalBasisA η ωSq t₀ * h1 - deriv (modalBasisA η ωSq) t₀ * h0
  exact ⟨(mul_eq_zero.mp hc1).resolve_left hW, (mul_eq_zero.mp hc2).resolve_left hW⟩

/-- **Representation on any nonempty order-connected interval `J ⊆ ℝ`**: every `C²` solution of
`y'' + η y' + ωSq y = 0` on `J` coincides on `J` with a linear combination of `modalBasisA` and
`modalBasisB`. -/
theorem eq_modalBasis_of_isSecondOrderLinearSolOn {η ωSq : ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected) (hJne : J.Nonempty) {y : ℝ → ℝ}
    (hy : ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) (fun _ ↦ η) (fun _ ↦ ωSq) 0 J y) :
    ∃ c₁ c₂ : ℝ, ∀ t ∈ J, y t = c₁ * modalBasisA η ωSq t + c₂ * modalBasisB η ωSq t := by
  obtain ⟨t₀, ht₀⟩ := hJne
  set A := modalBasisA η ωSq; set B := modalBasisB η ωSq
  set W := TauCeti.scalarWronskian A (deriv A) B (deriv B) t₀
  have hW : W ≠ 0 := scalarWronskian_modalBasis_ne_zero η ωSq t₀
  have hWdef : A t₀ * deriv B t₀ - deriv A t₀ * B t₀ = W :=
    (TauCeti.scalarWronskian_apply A (deriv A) B (deriv B) t₀).symm
  set c₁ : ℝ := (y t₀ * deriv B t₀ - deriv y t₀ * B t₀) / W
  set c₂ : ℝ := (A t₀ * deriv y t₀ - deriv A t₀ * y t₀) / W
  set u : ℝ → ℝ := y - (c₁ • A + c₂ • B)
  have hlin : ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) (fun _ ↦ η) (fun _ ↦ ωSq) 0 J
      (c₁ • A + c₂ • B) := by
    have hsum := (ODE.IsNthOrderLinearSolOn.smul ((ODE.isSecondOrderLinearSolOn_iff_nthOrder ..).mp
      ((isSecondOrderLinearSol_modalBasisA η ωSq).on J)) c₁).add (ODE.IsNthOrderLinearSolOn.smul
      ((ODE.isSecondOrderLinearSolOn_iff_nthOrder ..).mp
        ((isSecondOrderLinearSol_modalBasisB η ωSq).on J)) c₂)
    rw [show c₁ • (0 : ℝ → ℝ) + c₂ • (0 : ℝ → ℝ) = 0 by simp] at hsum
    exact (ODE.isSecondOrderLinearSolOn_iff_nthOrder ..).mpr hsum
  have hu : ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) (fun _ ↦ η) (fun _ ↦ ωSq) 0 J u := by
    have hsub := ((ODE.isSecondOrderLinearSolOn_iff_nthOrder ..).mp hy).sub
      ((ODE.isSecondOrderLinearSolOn_iff_nthOrder ..).mp hlin)
    rw [sub_self] at hsub
    exact (ODE.isSecondOrderLinearSolOn_iff_nthOrder ..).mpr hsub
  have hu0 : u t₀ = 0 := by
    simp only [u, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show c₁ = (y t₀ * deriv B t₀ - deriv y t₀ * B t₀) / W from rfl,
      show c₂ = (A t₀ * deriv y t₀ - deriv A t₀ * y t₀) / W from rfl]
    field_simp [hW]; rw [← hWdef]; ring
  have hdu0 : deriv u t₀ = 0 := by
    have hdiff_c : DifferentiableAt ℝ (c₁ • A + c₂ • B) t₀ :=
      (hlin.1 t₀ ht₀).differentiableAt (by decide)
    have hdiff_y : DifferentiableAt ℝ y t₀ := (hy.1 t₀ ht₀).differentiableAt (by decide)
    have hdiffA : DifferentiableAt ℝ A t₀ :=
      (contDiff_modalBasisA η ωSq).differentiable (by decide) _
    have hdiffB : DifferentiableAt ℝ B t₀ :=
      (contDiff_modalBasisB η ωSq).differentiable (by decide) _
    have hdu : deriv u t₀ = deriv y t₀ - (c₁ * deriv A t₀ + c₂ * deriv B t₀) := by
      change deriv (y - (c₁ • A + c₂ • B)) t₀ = _
      rw [deriv_sub hdiff_y hdiff_c, deriv_add (hdiffA.const_smul c₁) (hdiffB.const_smul c₂),
        deriv_const_smul c₁ hdiffA, deriv_const_smul c₂ hdiffB, smul_eq_mul, smul_eq_mul]
    rw [hdu, show c₁ = (y t₀ * deriv B t₀ - deriv y t₀ * B t₀) / W from rfl,
      show c₂ = (A t₀ * deriv y t₀ - deriv A t₀ * y t₀) / W from rfl]
    field_simp [hW]; rw [← hWdef]; ring
  obtain ⟨hA_d, hA'_d⟩ :=
    hasDerivWithinAt_of_solOn ((isSecondOrderLinearSol_modalBasisA η ωSq).on J)
  obtain ⟨hB_d, hB'_d⟩ :=
    hasDerivWithinAt_of_solOn ((isSecondOrderLinearSol_modalBasisB η ωSq).on J)
  obtain ⟨hu_d, hu'_d⟩ := hasDerivWithinAt_of_solOn hu
  refine ⟨c₁, c₂, fun t ht ↦ ?_⟩
  have hWA := TauCeti.scalarWronskian_eq_exp_neg_integral_mul hJ (p := fun _ ↦ (1 : ℝ))
    (r := fun _ ↦ η) (q := fun _ ↦ ωSq) (fun _ _ ↦ one_ne_zero) continuousOn_const
    hA_d hA'_d hu_d hu'_d ht₀ ht
  have hWB := TauCeti.scalarWronskian_eq_exp_neg_integral_mul hJ (p := fun _ ↦ (1 : ℝ))
    (r := fun _ ↦ η) (q := fun _ ↦ ωSq) (fun _ _ ↦ one_ne_zero) continuousOn_const
    hB_d hB'_d hu_d hu'_d ht₀ ht
  rw [show TauCeti.scalarWronskian A (deriv A) u (deriv u) t₀ = 0 by
    simp [TauCeti.scalarWronskian_apply, hu0, hdu0], mul_zero] at hWA
  rw [show TauCeti.scalarWronskian B (deriv B) u (deriv u) t₀ = 0 by
    simp [TauCeti.scalarWronskian_apply, hu0, hdu0], mul_zero] at hWB
  simp only [TauCeti.scalarWronskian_apply] at hWA hWB
  have hWt : TauCeti.scalarWronskian A (deriv A) B (deriv B) t ≠ 0 :=
    scalarWronskian_modalBasis_ne_zero η ωSq t
  rw [TauCeti.scalarWronskian_apply] at hWt
  have hut : u t = 0 :=
    (mul_eq_zero.mp (by linear_combination B t * hWA - A t * hWB :
      (A t * deriv B t - deriv A t * B t) * u t = 0)).resolve_left hWt
  simpa only [u, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] using hut

/-- **Initial-value uniqueness on `(0, T₀)`**: if `0 < T₀` and `y` is a `C²` solution of
`y'' + η y' + ωSq y = 0` on `Ioo 0 T₀`, continuous on `Ico 0 T₀`, with right derivative `ybar0` at
`0`, then `y(t) = y(0) 𝒜(t) + ybar0 ℬ(t)` for all `t ∈ Ico 0 T₀`. -/
theorem eq_modalBasis_of_isSecondOrderLinearSolOn_Ioo {η ωSq T₀ ybar0 : ℝ} (hT₀ : 0 < T₀)
    {y : ℝ → ℝ}
    (hy : ODE.IsSecondOrderLinearSolOn (fun _ ↦ 1) (fun _ ↦ η) (fun _ ↦ ωSq) 0 (Set.Ioo 0 T₀) y)
    (hyc : ContinuousOn y (Set.Ico 0 T₀))
    (hyd : HasDerivWithinAt y ybar0 (Set.Ici 0) 0) :
    ∀ t ∈ Set.Ico 0 T₀, y t = y 0 * modalBasisA η ωSq t + ybar0 * modalBasisB η ωSq t := by
  obtain ⟨c₁, c₂, hc⟩ := eq_modalBasis_of_isSecondOrderLinearSolOn ordConnected_Ioo
    ⟨T₀ / 2, by constructor <;> linarith⟩ hy
  set g : ℝ → ℝ := fun t ↦ c₁ * modalBasisA η ωSq t + c₂ * modalBasisB η ωSq t
  have hgC : Continuous g :=
    (continuous_const.mul (contDiff_modalBasisA η ωSq).continuous).add
      (continuous_const.mul (contDiff_modalBasisB η ωSq).continuous)
  have hy_eq_g0 : y 0 = g 0 :=
    (Set.EqOn.of_subset_closure (fun t ht ↦ hc t ht) hyc hgC.continuousOn
      Set.Ioo_subset_Ico_self fun x hx ↦ by rw [closure_Ioo hT₀.ne]; exact ⟨hx.1, hx.2.le⟩)
      ⟨le_rfl, hT₀⟩
  have hc₁ : c₁ = y 0 := by rw [hy_eq_g0]; simp [g]
  have hy_eq_g_Ico : ∀ t ∈ Set.Ico 0 T₀, y t = g t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · exact hy_eq_g0
    · exact hc t ⟨htpos, ht.2⟩
  have hg_deriv : HasDerivWithinAt g c₂ (Set.Ici 0) 0 := by
    have hAd := ((contDiff_modalBasisA η ωSq).differentiable (by decide) 0).hasDerivAt
    have hBd := ((contDiff_modalBasisB η ωSq).differentiable (by decide) 0).hasDerivAt
    rw [deriv_modalBasisA_zero] at hAd; rw [deriv_modalBasisB_zero] at hBd
    simpa only [g, mul_zero, mul_one, zero_add] using
      ((hAd.const_mul c₁).fun_add (hBd.const_mul c₂)).hasDerivWithinAt (s := Set.Ici 0)
  have hy_deriv_c₂ : HasDerivWithinAt y c₂ (Set.Ico 0 T₀) 0 :=
    (hg_deriv.mono Set.Ico_subset_Ici_self).congr (fun t ht ↦ hy_eq_g_Ico t ht) hy_eq_g0
  have hc₂ : c₂ = ybar0 := by
    have hclm := ((uniqueDiffOn_Ico 0 T₀) 0 ⟨le_rfl, hT₀⟩).eq
      hy_deriv_c₂ (hyd.mono Set.Ico_subset_Ici_self)
    simpa using ContinuousLinearMap.ext_iff.mp hclm 1
  intro t ht; rw [hy_eq_g_Ico t ht, ← hc₁, ← hc₂]

end WronskianAndUniqueness

/-! ### 5. Damped Second-Order Scalar Operator and Its Iterates -/

section DampedOperator

/-- Damped scalar second-order differential operator `L_η(y)(t) = y''(t) + η y'(t)`. -/
noncomputable def dampedSecondOrderScalarOp (η : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv 2 y t + η * deriv y t

/-- Function-level unfolding lemma for `dampedSecondOrderScalarOp`. -/
theorem dampedSecondOrderScalarOp_def (η : ℝ) (y : ℝ → ℝ) :
    dampedSecondOrderScalarOp η y = fun t ↦ iteratedDeriv 2 y t + η * deriv y t := rfl

/-- Pointwise evaluation lemma for `dampedSecondOrderScalarOp`. -/
@[simp, grind =]
theorem dampedSecondOrderScalarOp_apply (η : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    dampedSecondOrderScalarOp η y t = iteratedDeriv 2 y t + η * deriv y t := rfl

/-- Bridge expressing `dampedSecondOrderScalarOp η` as `ODE.secondOrderLinearOp 1 η 0`. -/
theorem dampedSecondOrderScalarOp_eq_secondOrderLinearOp (η : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    dampedSecondOrderScalarOp η y t =
      ODE.secondOrderLinearOp (fun _ ↦ 1) (fun _ ↦ η) 0 y t := by
  simp [dampedSecondOrderScalarOp_apply, ODE.secondOrderLinearOp_apply]

/-- `dampedSecondOrderScalarOp` vanishes on the zero function. -/
theorem dampedSecondOrderScalarOp_zero_fun (η t : ℝ) :
    dampedSecondOrderScalarOp η 0 t = 0 := by
  rw [dampedSecondOrderScalarOp_eq_secondOrderLinearOp, ODE.secondOrderLinearOp_zero_fun]

/-- Pointwise additivity of `dampedSecondOrderScalarOp` for `C²` functions at `t`. -/
theorem dampedSecondOrderScalarOp_add (η : ℝ) {y₁ y₂ : ℝ → ℝ} {t : ℝ}
    (hy₁ : ContDiffAt ℝ 2 y₁ t) (hy₂ : ContDiffAt ℝ 2 y₂ t) :
    dampedSecondOrderScalarOp η (y₁ + y₂) t =
      dampedSecondOrderScalarOp η y₁ t + dampedSecondOrderScalarOp η y₂ t := by
  simp only [dampedSecondOrderScalarOp_eq_secondOrderLinearOp]
  exact ODE.secondOrderLinearOp_add (fun _ ↦ 1) (fun _ ↦ η) 0 hy₁ hy₂

/-- Pointwise scalar homogeneity of `dampedSecondOrderScalarOp`. -/
theorem dampedSecondOrderScalarOp_smul (η c : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    dampedSecondOrderScalarOp η (c • y) t = c * dampedSecondOrderScalarOp η y t := by
  simp only [dampedSecondOrderScalarOp_eq_secondOrderLinearOp]
  exact ODE.secondOrderLinearOp_smul (fun _ ↦ 1) (fun _ ↦ η) 0 c y t

/-- Pointwise subtractivity of `dampedSecondOrderScalarOp` for `C²` functions at `t`. -/
theorem dampedSecondOrderScalarOp_sub (η : ℝ) {y₁ y₂ : ℝ → ℝ} {t : ℝ}
    (hy₁ : ContDiffAt ℝ 2 y₁ t) (hy₂ : ContDiffAt ℝ 2 y₂ t) :
    dampedSecondOrderScalarOp η (y₁ - y₂) t =
      dampedSecondOrderScalarOp η y₁ t - dampedSecondOrderScalarOp η y₂ t := by
  simp only [dampedSecondOrderScalarOp_eq_secondOrderLinearOp]
  exact ODE.secondOrderLinearOp_sub (fun _ ↦ 1) (fun _ ↦ η) 0 hy₁ hy₂

/-- Pointwise finite-sum additivity of `dampedSecondOrderScalarOp` for `C²` functions at `t`. -/
theorem dampedSecondOrderScalarOp_sum {ι : Type*} (η : ℝ) (s : Finset ι) {y : ι → ℝ → ℝ} {t : ℝ}
    (hy : ∀ i ∈ s, ContDiffAt ℝ 2 (y i) t) :
    dampedSecondOrderScalarOp η (∑ i ∈ s, y i) t =
      ∑ i ∈ s, dampedSecondOrderScalarOp η (y i) t := by
  simp only [dampedSecondOrderScalarOp_eq_secondOrderLinearOp]
  exact ODE.secondOrderLinearOp_sum (fun _ ↦ 1) (fun _ ↦ η) 0 s hy

/-- Smoothness (`C^ω`, `ContDiff ℝ ⊤`) preservation under `dampedSecondOrderScalarOp`. -/
theorem contDiff_dampedSecondOrderScalarOp (η : ℝ) {y : ℝ → ℝ} (hy : ContDiff ℝ ⊤ y) :
    ContDiff ℝ ⊤ (dampedSecondOrderScalarOp η y) := by
  rw [dampedSecondOrderScalarOp_def]
  have hy1 : ContDiff ℝ ⊤ (deriv y) :=
    (contDiff_succ_iff_deriv.mp (by simpa using hy : ContDiff ℝ (⊤ + 1 : WithTop ℕ∞) y)).2.2
  have hy2 : ContDiff ℝ ⊤ (deriv (deriv y)) :=
    (contDiff_succ_iff_deriv.mp
      (by simpa using hy1 : ContDiff ℝ (⊤ + 1 : WithTop ℕ∞) (deriv y))).2.2
  rw [show iteratedDeriv 2 y = deriv (deriv y) from
    funext fun t ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  exact hy2.add (contDiff_const.mul hy1)

/-- Smoothness (`C^ω`, `ContDiff ℝ ⊤`) preservation under all iterates
`(dampedSecondOrderScalarOp η)^[k]`. -/
theorem contDiff_iterate_dampedSecondOrderScalarOp (η : ℝ) (k : ℕ) {y : ℝ → ℝ}
    (hy : ContDiff ℝ ⊤ y) :
    ContDiff ℝ ⊤ ((dampedSecondOrderScalarOp η)^[k] y) := by
  induction k with
  | zero => simpa using hy
  | succ k ih => rw [Function.iterate_succ_apply']; exact contDiff_dampedSecondOrderScalarOp η ih

/-- Eigenfunction identity `L_η(𝒜)(t) = -ωSq * 𝒜(t)`. -/
theorem dampedSecondOrderScalarOp_modalBasisA (η ωSq t : ℝ) :
    dampedSecondOrderScalarOp η (modalBasisA η ωSq) t = -ωSq * modalBasisA η ωSq t := by
  have h := (isSecondOrderLinearSol_modalBasisA η ωSq).2 t
  simp only [ODE.secondOrderLinearOp_apply, one_mul, Pi.zero_apply] at h
  rw [dampedSecondOrderScalarOp_apply]; linarith

/-- Eigenfunction identity `L_η(ℬ)(t) = -ωSq * ℬ(t)`. -/
theorem dampedSecondOrderScalarOp_modalBasisB (η ωSq t : ℝ) :
    dampedSecondOrderScalarOp η (modalBasisB η ωSq) t = -ωSq * modalBasisB η ωSq t := by
  have h := (isSecondOrderLinearSol_modalBasisB η ωSq).2 t
  simp only [ODE.secondOrderLinearOp_apply, one_mul, Pi.zero_apply] at h
  rw [dampedSecondOrderScalarOp_apply]; linarith

/-- **Iterated operator identity** on finite linear combinations of modal basis functions:
`(d²/dt² + η d/dt)^[k]` acts by multiplying each `i`-th mode by `(-μ i) ^ k`. -/
theorem iterate_dampedSecondOrderScalarOp_eq {ι : Type*} (s : Finset ι) (η : ℝ)
    (μ c d : ι → ℝ) (k : ℕ) (t : ℝ) :
    (dampedSecondOrderScalarOp η)^[k]
        (fun τ ↦ ∑ i ∈ s, (c i * modalBasisA η (μ i) τ + d i * modalBasisB η (μ i) τ)) t =
      ∑ i ∈ s, (-μ i) ^ k * (c i * modalBasisA η (μ i) t + d i * modalBasisB η (μ i) t) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hfun : (dampedSecondOrderScalarOp η)^[k]
        (fun τ ↦ ∑ i ∈ s, (c i * modalBasisA η (μ i) τ + d i * modalBasisB η (μ i) τ)) =
        ∑ i ∈ s, ((-μ i) ^ k • (c i • modalBasisA η (μ i) + d i • modalBasisB η (μ i))) := by
      ext τ; rw [ih τ, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]
    rw [hfun, dampedSecondOrderScalarOp_sum η s]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsm := dampedSecondOrderScalarOp_smul η ((-μ i) ^ k)
        (c i • modalBasisA η (μ i) + d i • modalBasisB η (μ i)) t
      have hadd := dampedSecondOrderScalarOp_add η
        (y₁ := c i • modalBasisA η (μ i)) (y₂ := d i • modalBasisB η (μ i)) (t := t)
        (((contDiff_modalBasisA η (μ i)).const_smul (c i)).contDiffAt.of_le (by simp))
        (((contDiff_modalBasisB η (μ i)).const_smul (d i)).contDiffAt.of_le (by simp))
      rw [hsm, hadd, dampedSecondOrderScalarOp_smul, dampedSecondOrderScalarOp_smul,
        dampedSecondOrderScalarOp_modalBasisA, dampedSecondOrderScalarOp_modalBasisB]
      ring
    · intro i _
      exact ((((contDiff_modalBasisA η (μ i)).const_smul (c i)).add
        ((contDiff_modalBasisB η (μ i)).const_smul (d i))).const_smul ((-μ i) ^ k)
        ).contDiffAt.of_le (by simp)

end DampedOperator

/-! ### 6. Bijective Block Indexing vs. Paper Multiplicity Formula -/

section ModeIndexing

/-- The paper's 1-based flat mode index formula `k + ℓ - 1` used in `Y_{k + ℓ - 1}`. -/
def naivePaperModeIndex (k ℓ : ℕ) : ℕ := k + ℓ - 1

/-- Unfolding lemma for `naivePaperModeIndex`. -/
theorem naivePaperModeIndex_def (k ℓ : ℕ) : naivePaperModeIndex k ℓ = k + ℓ - 1 := rfl

/-- Pointwise evaluation lemma for `naivePaperModeIndex`. -/
@[simp, grind =]
theorem naivePaperModeIndex_apply (k ℓ : ℕ) : naivePaperModeIndex k ℓ = k + ℓ - 1 := rfl

/-- Explicit collision showing `naivePaperModeIndex` is non-injective across distinct mode pairs
`(1, 2)` and `(2, 1)`. -/
theorem naivePaperModeIndex_collision :
    naivePaperModeIndex 1 2 = naivePaperModeIndex 2 1 := rfl

/-- Canonical starting offset `∑_{j < k} m_j` of the `k`-th eigenvalue block for multiplicities
`m : Fin K → ℕ`. -/
def modeBlockOffset {K : ℕ} (m : Fin K → ℕ) (k : Fin K) : ℕ :=
  ∑ j : Fin K, if j < k then m j else 0

/-- Unfolding lemma for `modeBlockOffset`. -/
theorem modeBlockOffset_def {K : ℕ} (m : Fin K → ℕ) (k : Fin K) :
    modeBlockOffset m k = ∑ j : Fin K, if j < k then m j else 0 := rfl

/-- Pointwise evaluation lemma for `modeBlockOffset`. -/
@[simp, grind =]
theorem modeBlockOffset_apply {K : ℕ} (m : Fin K → ℕ) (k : Fin K) :
    modeBlockOffset m k = ∑ j : Fin K, if j < k then m j else 0 := rfl

/-- The initial block `0` starts at offset `0`. -/
theorem modeBlockOffset_zero {K : ℕ} (m : Fin (K + 1) → ℕ) :
    modeBlockOffset m 0 = 0 := by simp [modeBlockOffset_apply]

private lemma modeBlockOffset_add_le_of_lt {K : ℕ} (m : Fin K → ℕ) {j k : Fin K} (hjk : j < k) :
    modeBlockOffset m j + m j ≤ modeBlockOffset m k := by
  simp only [modeBlockOffset_apply]
  have hsub : (∑ i : Fin K, if i < j then m i else 0) + m j =
      ∑ i : Fin K, ((if i < j then m i else 0) + (if i = j then m i else 0)) := by
    rw [Finset.sum_add_distrib]; simp
  rw [hsub]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hij : i < j
  · simp [hij, hij.trans hjk, hij.ne]
  · by_cases hieq : i = j
    · subst hieq; simp [hjk]
    · simp [hij, hieq]

/-- Every block index `modeBlockOffset m k + ℓ.1` lies strictly below `∑ k, m k`. -/
theorem modeBlockIndex_lt {K : ℕ} (m : Fin K → ℕ) (p : Σ k : Fin K, Fin (m k)) :
    modeBlockOffset m p.1 + p.2.1 < ∑ k : Fin K, m k := by
  have hsum : modeBlockOffset m p.1 + m p.1 ≤ ∑ k : Fin K, m k := by
    simp only [modeBlockOffset_apply]
    have hadd : (∑ j : Fin K, if j < p.1 then m j else 0) + m p.1 =
        ∑ j : Fin K, ((if j < p.1 then m j else 0) + (if j = p.1 then m j else 0)) := by
      rw [Finset.sum_add_distrib]; simp
    rw [hadd]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hjp : j < p.1
    · simp [hjp, hjp.ne]
    · by_cases hjeq : j = p.1
      · subst hjeq; simp
      · simp [hjp, hjeq]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left p.2.isLt _) hsum

/-- Canonical bijective flat index mapping `(k, ℓ) : Σ k : Fin K, Fin (m k)` into
`Fin (∑ k, m k)`. -/
def modeBlockIndex {K : ℕ} (m : Fin K → ℕ) (p : Σ k : Fin K, Fin (m k)) :
    Fin (∑ k : Fin K, m k) :=
  ⟨modeBlockOffset m p.1 + p.2.1, modeBlockIndex_lt m p⟩

/-- Unfolding lemma for the underlying natural-number value of `modeBlockIndex`. -/
@[simp, grind =]
theorem modeBlockIndex_val {K : ℕ} (m : Fin K → ℕ) (p : Σ k : Fin K, Fin (m k)) :
    (modeBlockIndex m p : ℕ) = modeBlockOffset m p.1 + p.2.1 := rfl

/-- Injectivity of `modeBlockIndex`. -/
theorem modeBlockIndex_injective {K : ℕ} (m : Fin K → ℕ) :
    Function.Injective (modeBlockIndex m) := by
  rintro ⟨k₁, ℓ₁⟩ ⟨k₂, ℓ₂⟩ h
  have hval : modeBlockOffset m k₁ + ℓ₁.1 = modeBlockOffset m k₂ + ℓ₂.1 := congrArg Fin.val h
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hle := modeBlockOffset_add_le_of_lt m hlt
    have hlt1 := Nat.add_lt_add_left ℓ₁.isLt (modeBlockOffset m k₁)
    omega
  · have : ℓ₁ = ℓ₂ := Fin.ext (Nat.add_left_cancel hval)
    subst this; rfl
  · have hle := modeBlockOffset_add_le_of_lt m hgt
    have hlt2 := Nat.add_lt_add_left ℓ₂.isLt (modeBlockOffset m k₂)
    omega

/-- **Bijectivity of `modeBlockIndex`** between `(Σ k : Fin K, Fin (m k))` and
`Fin (∑ k : Fin K, m k)`. -/
theorem modeBlockIndex_bijective {K : ℕ} (m : Fin K → ℕ) :
    Function.Bijective (modeBlockIndex m) := by
  refine (Fintype.bijective_iff_injective_and_card (modeBlockIndex m)).mpr
    ⟨modeBlockIndex_injective m, ?_⟩
  simp

/-- Canonical equivalence `(Σ k : Fin K, Fin (m k)) ≃ Fin (∑ k, m k)` induced by
`modeBlockIndex`. -/
noncomputable def modeBlockEquiv {K : ℕ} (m : Fin K → ℕ) :
    (Σ k : Fin K, Fin (m k)) ≃ Fin (∑ k : Fin K, m k) :=
  Equiv.ofBijective (modeBlockIndex m) (modeBlockIndex_bijective m)

/-- Evaluation of `modeBlockEquiv` equals `modeBlockIndex`. -/
@[simp, grind =]
theorem modeBlockEquiv_apply {K : ℕ} (m : Fin K → ℕ) (p : Σ k : Fin K, Fin (m k)) :
    modeBlockEquiv m p = modeBlockIndex m p := rfl

/-- Sum over `Fin (∑ k, m k)` via `modeBlockEquiv` equals the nested double sum over `k` and
`ℓ : Fin (m k)`. -/
theorem sum_modeBlockEquiv {K : ℕ} {M : Type*} [AddCommMonoid M] (m : Fin K → ℕ)
    (f : Fin (∑ k : Fin K, m k) → M) :
    ∑ idx : Fin (∑ k : Fin K, m k), f idx =
      ∑ k : Fin K, ∑ ℓ : Fin (m k), f (modeBlockEquiv m ⟨k, ℓ⟩) := by
  rw [← Equiv.sum_comp (modeBlockEquiv m) f, Fintype.sum_sigma]

end ModeIndexing

end Papers.arxiv_2411_05462
