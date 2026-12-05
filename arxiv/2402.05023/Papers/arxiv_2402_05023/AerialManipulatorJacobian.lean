module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Hartl, Conrad Gstöttner, Bernd Kolar,
   Markus Schöberl, "On the Exact Linearization of Minimally Underactuated Configuration Flat
   Lagrangian Systems in Generalized State Representation", arXiv:2402.05023,
   https://arxiv.org/abs/2402.05023, DOI: https://doi.org/10.1016/j.ifacol.2024.10.176. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05023.AerialManipulatorModel
public import Papers.arxiv_2402_05023.ClassicalLagrangian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Section 6.1 Equilibrium Jacobians and Singularity Analysis of the Planar Aerial Manipulator

This module formalizes the equilibrium Jacobian and rank/singularity analysis in Section 6.1
(`\label{jacobian_case_4}`–line 499) of `arXiv:2402.05023`:
1. The exact `3 × 12` equilibrium Jacobian `∂_{y_{[0,3]}} F_{q̃}|_{y_s}`
   with `α(y^3_s) = r_e / g` and `β(y^3_s) = r_e cgOffset sin(y^3_s) / g`, together with the
   `6 × 12` equilibrium state Jacobian `∂_{y_{[0,3]}} (F_{q̃}, F_{ṽ})|_{y_s}`.
2. Case i) `κ̃₁ = (2, 2, 2)`: unconditional regularity (`det = 1`, `IsUnit`, `rank = 6`) for all
   equilibrium output values `y_s`.
3. Case ii) `κ̃₂ = (0, 2, 4)`: exact regularity equivalence `IsUnit ↔ Real.sin (y_s 2) ≠ 0`,
   together with horizontal-gripper singularity counterexamples (`y_s 2 = 0` and `y_s 2 = Real.pi`
   yielding `3 × 3` rank `2 < 3` and `6 × 6` rank `4 < 6`).
4. Smoothness (`ContDiffOn ℝ ∞`) of `aerialManipulatorFvTilde` and `aerialManipulatorFuTilde` on
   the open equilibrium jet neighborhoods `aerialManipulatorFlatDom3` and
   `aerialManipulatorFlatDom4`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Equilibrium Jacobian**:
  `Papers.arxiv_2402_05023.aerialManipulatorAlpha`,
  `Papers.arxiv_2402_05023.aerialManipulatorBeta`,
  `Papers.arxiv_2402_05023.aerialManipulatorFqTildeEqJac`,
  `Papers.arxiv_2402_05023.aerialManipulatorFqTildeEqJac_eq_case4`,
  `Papers.arxiv_2402_05023.aerialManipulatorStateEqJac`,
  `Papers.arxiv_2402_05023.aerialManipulatorStateEqJac_eq_case4`.
* **Case i) (`κ̃₁ = (2, 2, 2)`)**:
  `Papers.arxiv_2402_05023.aerialManipulatorKappa1`,
  `Papers.arxiv_2402_05023.aerialManipulatorJac0_eq_one`,
  `Papers.arxiv_2402_05023.aerialManipulatorKappa1StateJac_eq_one`,
  `Papers.arxiv_2402_05023.aerialManipulatorKappa1StateJac_isUnit`,
  `Papers.arxiv_2402_05023.aerialManipulatorKappa1StateJac_rank`.
* **Case ii) (`κ̃₂ = (0, 2, 4)`) and singularity counterexamples**:
  `Papers.arxiv_2402_05023.aerialManipulatorKappa2`,
  `Papers.arxiv_2402_05023.aerialManipulatorKappa2Matrix_det`,
  `Papers.arxiv_2402_05023.aerialManipulator_kappa2_regular_iff`,
  `Papers.arxiv_2402_05023.aerialManipulator_kappa2_state_regular_iff`,
  `Papers.arxiv_2402_05023.aerialManipulator_kappa2_singular_of_sin_eq_zero`,
  `Papers.arxiv_2402_05023.aerialManipulator_kappa2_singular_at_zero`,
  `Papers.arxiv_2402_05023.aerialManipulator_kappa2_singular_at_pi`.
* **Smoothness on flat jet domains**:
  `Papers.arxiv_2402_05023.aerialManipulatorFlatDom3`,
  `Papers.arxiv_2402_05023.aerialManipulatorFlatDom4`,
  `Papers.arxiv_2402_05023.smooth_aerialManipulatorFvTilde`,
  `Papers.arxiv_2402_05023.smooth_aerialManipulatorFuTilde`.

## Source correspondence

Corresponds to `main.tex`, Section 6.1 (lines 474–500):
* Equation: `aerialManipulatorFqTildeEqJac_eq_case4`.
* Case i) `κ̃₁ = (2, 2, 2)`: `aerialManipulatorJac0_eq_one`,
  `aerialManipulatorKappa1StateJac_isUnit`, `aerialManipulatorKappa1StateJac_rank`.
* Case ii) `κ̃₂ = (0, 2, 4)`: `aerialManipulator_kappa2_regular_iff`,
  `aerialManipulator_kappa2_state_regular_iff`.

## Formalization Notes

* Line 499 of `main.tex` asserts unconditionally that
  `rank([∂_{ȳ} F_{q̃}|_{y_s}, ∂_{y^3_{[2]}} F_{q̃}|_{y_s}]) = 3` for `κ̃₂ = (0, 2, 4)`. This omits
  the horizontal-gripper regularity hypothesis `sin(y^3_s) ≠ 0`: when `y^3_s ∈ πℤ` (for example
  `y^3_s = 0` or `y^3_s = π`), `β(y^3_s) = 0`, reducing the `3 × 3` rank to `2 < 3` and the
  `6 × 6` equilibrium state Jacobian rank to `4 < 6` (`aerialManipulator_kappa2_singular_at_zero`,
  `aerialManipulator_kappa2_singular_at_pi`).
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Equilibrium Jacobian of the Planar Aerial Manipulator -/

section EquilibriumJacobian

/-- Equilibrium Jacobian entry `α(θ_s) = r_e / g` in `\label{jacobian_case_4}`. -/
@[expose] noncomputable def aerialManipulatorAlpha (P : AerialManipulatorParams) (_θs : ℝ) : ℝ :=
  P.re / P.grav

lemma aerialManipulatorAlpha_def (P : AerialManipulatorParams) (θs : ℝ) :
    aerialManipulatorAlpha P θs = P.re / P.grav := rfl

@[simp, grind =] lemma aerialManipulatorAlpha_apply (P : AerialManipulatorParams) (θs : ℝ) :
    aerialManipulatorAlpha P θs = P.re / P.grav := rfl

/-- Equilibrium Jacobian entry `β(θ_s) = r_e cgOffset sin(θ_s) / g` in `\label{jacobian_case_4}`. -/
@[expose] noncomputable def aerialManipulatorBeta (P : AerialManipulatorParams) (θs : ℝ) : ℝ :=
  P.re * P.cgOffset * Real.sin θs / P.grav

lemma aerialManipulatorBeta_def (P : AerialManipulatorParams) (θs : ℝ) :
    aerialManipulatorBeta P θs = P.re * P.cgOffset * Real.sin θs / P.grav := rfl

@[simp, grind =] lemma aerialManipulatorBeta_apply (P : AerialManipulatorParams) (θs : ℝ) :
    aerialManipulatorBeta P θs = P.re * P.cgOffset * Real.sin θs / P.grav := rfl

/-- `aerialManipulatorBeta P θs = 0` holds if and only if `Real.sin θs = 0`. -/
theorem aerialManipulatorBeta_eq_zero_iff (P : AerialManipulatorParams) (θs : ℝ) :
    aerialManipulatorBeta P θs = 0 ↔ Real.sin θs = 0 := by
  rw [aerialManipulatorBeta_apply, div_eq_zero_iff, or_iff_left P.grav_pos.ne',
    mul_eq_zero, or_iff_right (mul_ne_zero P.re_pos.ne' P.cgOffset_pos.ne')]

/-- Explicit `3 × 12` matrix from eq., indexed by `Fin 4 × Fin 3`
columns `(order α, component j)`. -/
@[expose] noncomputable def aerialManipulatorFqTildeCase4Matrix (P : AerialManipulatorParams)
    (θs : ℝ) : Matrix (Fin 3) (Fin 4 × Fin 3) ℝ :=
  Matrix.of fun i c ↦
    if c.1 = 0 then (if i = c.2 then 1 else 0)
    else if c.1 = 2 ∧ i = 0 then
      if c.2 = 0 then aerialManipulatorAlpha P θs
      else if c.2 = 2 then aerialManipulatorBeta P θs
      else 0
    else 0

lemma aerialManipulatorFqTildeCase4Matrix_def (P : AerialManipulatorParams) (θs : ℝ) :
    aerialManipulatorFqTildeCase4Matrix P θs = Matrix.of fun i c ↦
      if c.1 = 0 then (if i = c.2 then 1 else 0)
      else if c.1 = 2 ∧ i = 0 then
        if c.2 = 0 then aerialManipulatorAlpha P θs
        else if c.2 = 2 then aerialManipulatorBeta P θs
        else 0
      else 0 := rfl

@[simp, grind =] lemma aerialManipulatorFqTildeCase4Matrix_apply (P : AerialManipulatorParams)
    (θs : ℝ) (i : Fin 3) (c : Fin 4 × Fin 3) :
    aerialManipulatorFqTildeCase4Matrix P θs i c =
      if c.1 = 0 then (if i = c.2 then 1 else 0)
      else if c.1 = 2 ∧ i = 0 then
        if c.2 = 0 then aerialManipulatorAlpha P θs
        else if c.2 = 2 then aerialManipulatorBeta P θs
        else 0
      else 0 := rfl

/-- Explicit `6 × 12` block Jacobian matrix for `(F_{q̃}, F_{ṽ})` at equilibrium `θ_s`. -/
@[expose] noncomputable def aerialManipulatorStateCase4Matrix (P : AerialManipulatorParams)
    (θs : ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 4 × Fin 3) ℝ :=
  Matrix.of fun r c ↦
    Sum.elim
      (fun i ↦ aerialManipulatorFqTildeCase4Matrix P θs i c)
      (fun i ↦
        if c.1 = 1 then (if i = c.2 then 1 else 0)
        else if c.1 = 3 ∧ i = 0 then
          if c.2 = 0 then aerialManipulatorAlpha P θs
          else if c.2 = 2 then aerialManipulatorBeta P θs
          else 0
        else 0)
      r

lemma aerialManipulatorStateCase4Matrix_def (P : AerialManipulatorParams) (θs : ℝ) :
    aerialManipulatorStateCase4Matrix P θs = Matrix.of fun r c ↦
      Sum.elim
        (fun i ↦ aerialManipulatorFqTildeCase4Matrix P θs i c)
        (fun i ↦
          if c.1 = 1 then (if i = c.2 then 1 else 0)
          else if c.1 = 3 ∧ i = 0 then
            if c.2 = 0 then aerialManipulatorAlpha P θs
            else if c.2 = 2 then aerialManipulatorBeta P θs
            else 0
          else 0)
        r := rfl

@[simp, grind =] lemma aerialManipulatorStateCase4Matrix_apply_inl (P : AerialManipulatorParams)
    (θs : ℝ) (i : Fin 3) (c : Fin 4 × Fin 3) :
    aerialManipulatorStateCase4Matrix P θs (Sum.inl i) c =
      aerialManipulatorFqTildeCase4Matrix P θs i c := rfl

@[simp, grind =] lemma aerialManipulatorStateCase4Matrix_apply_inr (P : AerialManipulatorParams)
    (θs : ℝ) (i : Fin 3) (c : Fin 4 × Fin 3) :
    aerialManipulatorStateCase4Matrix P θs (Sum.inr i) c =
      if c.1 = 1 then (if i = c.2 then 1 else 0)
      else if c.1 = 3 ∧ i = 0 then
        if c.2 = 0 then aerialManipulatorAlpha P θs
        else if c.2 = 2 then aerialManipulatorBeta P θs
        else 0
      else 0 := rfl

private lemma le_three_of_mem {j : Fin 3} : (![3, 3, 3] : MultiIndex 3) j = 3 := by
  fin_cases j <;> rfl

private lemma le_two_of_mem {j : Fin 3} : (![2, 2, 2] : MultiIndex 3) j = 2 := by
  fin_cases j <;> rfl

private lemma le_four_of_mem {j : Fin 3} : (![4, 4, 4] : MultiIndex 3) j = 4 := by
  fin_cases j <;> rfl

/-- Multi-index bound `![2, 2, 2] ≤ ![3, 3, 3]`. -/
lemma two_le_three_idx : (![2, 2, 2] : MultiIndex 3) ≤ ![3, 3, 3] := by
  intro j; fin_cases j <;> decide

/-- Multi-index bound `![3, 3, 3] ≤ ![4, 4, 4]`. -/
lemma three_le_four_idx : (![3, 3, 3] : MultiIndex 3) ≤ ![4, 4, 4] := by
  intro j; fin_cases j <;> decide

/-- Multi-index bound `![2, 2, 2] ≤ ![4, 4, 4]`. -/
lemma two_le_four_idx : (![2, 2, 2] : MultiIndex 3) ≤ ![4, 4, 4] := by
  intro j; fin_cases j <;> decide

/-- Multi-index bound `![3, 3, 3] + 1 ≤ ![4, 4, 4]`. -/
lemma three_add_one_le_four : ![3, 3, 3] + MultiIndex.const 3 1 ≤ ![4, 4, 4] := by
  intro j; fin_cases j <;> decide

/-- Canonical bijection between `(Fin 4 × Fin 3)` and `JetIdx 0 ![3, 3, 3]`. -/
@[expose] def jetIdx3Equiv : (Fin 4 × Fin 3) ≃ JetIdx 0 ![3, 3, 3] where
  toFun c := ⟨c.2, ⟨c.1.1, Nat.cast_nonneg _, by
    have h3 : (![3, 3, 3] : MultiIndex 3) c.2 = 3 := le_three_of_mem; omega⟩⟩
  invFun idx := (⟨idx.2.1, by
    have h := idx.2.2.2; have h3 : (![3, 3, 3] : MultiIndex 3) idx.1 = 3 := le_three_of_mem
    omega⟩, idx.1)
  left_inv c := by ext <;> rfl
  right_inv idx := by
    rcases idx with ⟨j, ⟨α, h0, h3⟩⟩
    refine Sigma.ext rfl (heq_of_eq (JetOrderRange.ext rfl))

lemma jetIdx3Equiv_def (c : Fin 4 × Fin 3) :
    jetIdx3Equiv c = ⟨c.2, ⟨c.1.1, Nat.cast_nonneg _, by
      have h3 : (![3, 3, 3] : MultiIndex 3) c.2 = 3 := le_three_of_mem; omega⟩⟩ := rfl

@[simp, grind =] lemma jetIdx3Equiv_apply (c : Fin 4 × Fin 3) :
    jetIdx3Equiv c = ⟨c.2, ⟨c.1.1, Nat.cast_nonneg _, by
      have h3 : (![3, 3, 3] : MultiIndex 3) c.2 = 3 := le_three_of_mem; omega⟩⟩ := rfl

@[simp, grind =] lemma jetIdx3Equiv_symm_apply (idx : JetIdx 0 ![3, 3, 3]) :
    jetIdx3Equiv.symm idx = (⟨idx.2.1, by
      have h := idx.2.2.2; have h3 : (![3, 3, 3] : MultiIndex 3) idx.1 = 3 := le_three_of_mem
      omega⟩, idx.1) := rfl

/-- Configuration flat parameterization `F_{q̃}` lifted to `JetSpace 0 ![3, 3, 3]`. -/
@[expose] noncomputable def aerialManipulatorFqTilde3 (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![3, 3, 3]) : Fin 3 → ℝ :=
  aerialManipulatorFqTilde P (jetRestrict le_rfl two_le_three_idx Y)

lemma aerialManipulatorFqTilde3_def (P : AerialManipulatorParams) (Y : JetSpace 0 ![3, 3, 3]) :
    aerialManipulatorFqTilde3 P Y =
      aerialManipulatorFqTilde P (jetRestrict le_rfl two_le_three_idx Y) := rfl

@[simp, grind =] lemma aerialManipulatorFqTilde3_apply (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![3, 3, 3]) :
    aerialManipulatorFqTilde3 P Y =
      aerialManipulatorFqTilde P (jetRestrict le_rfl two_le_three_idx Y) := rfl

/-- Joint state parameterization `(F_{q̃}, F_{ṽ})` on `JetSpace 0 ![3, 3, 3]`. -/
@[expose] noncomputable def aerialManipulatorStateParam (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![3, 3, 3]) : Fin 3 ⊕ Fin 3 → ℝ :=
  Sum.elim (aerialManipulatorFqTilde3 P Y) (aerialManipulatorFvTilde P Y)

lemma aerialManipulatorStateParam_def (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![3, 3, 3]) :
    aerialManipulatorStateParam P Y =
      Sum.elim (aerialManipulatorFqTilde3 P Y) (aerialManipulatorFvTilde P Y) := rfl

@[simp, grind =] lemma aerialManipulatorStateParam_apply_inl (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![3, 3, 3]) (i : Fin 3) :
    aerialManipulatorStateParam P Y (Sum.inl i) = aerialManipulatorFqTilde3 P Y i := rfl

@[simp, grind =] lemma aerialManipulatorStateParam_apply_inr (P : AerialManipulatorParams)
    (Y : JetSpace 0 ![3, 3, 3]) (i : Fin 3) :
    aerialManipulatorStateParam P Y (Sum.inr i) = aerialManipulatorFvTilde P Y i := rfl

private noncomputable def proj2 (j : Fin 3) (α : ℕ) (hα : α ≤ 2) :
    JetSpace 0 ![2, 2, 2] →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx 0 ![2, 2, 2] ↦ ℝ)
    ⟨j, ⟨α, Nat.cast_nonneg _, by
      have h2 : (![2, 2, 2] : MultiIndex 3) j = 2 := le_two_of_mem; omega⟩⟩

private lemma proj2_eqJet (j : Fin 3) (α : ℕ) (hα : α ≤ 2) (ys : Fin 3 → ℝ) :
    proj2 j α hα (eqJet 0 ![2, 2, 2] ys) = if α = 0 then ys j else 0 := rfl

private lemma hasFDerivAt_phiNum_eqJet (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    HasFDerivAt (aerialManipulatorPhiNum P)
      (proj2 0 2 le_rfl + (P.cgOffset * Real.sin (ys 2)) • proj2 2 2 le_rfl)
      (eqJet 0 ![2, 2, 2] ys) := by
  let Ys := eqJet 0 ![2, 2, 2] ys
  let p02 := proj2 0 2 le_rfl
  let p20 := proj2 2 0 (by decide)
  let p21 := proj2 2 1 (by decide)
  let p22 := proj2 2 2 le_rfl
  have hp20 : p20 Ys = ys 2 := proj2_eqJet 2 0 (by decide) ys
  have hp21 : p21 Ys = 0 := proj2_eqJet 2 1 (by decide) ys
  have hp22 : p22 Ys = 0 := proj2_eqJet 2 2 le_rfl ys
  have hsin0 : HasFDerivAt (fun Y ↦ Real.sin (p20 Y)) (Real.cos (ys 2) • p20) Ys := by
    have h := (Real.hasDerivAt_sin (p20 Ys)).comp_hasFDerivAt Ys p20.hasFDerivAt
    rw [hp20] at h
    exact h
  have h2 : HasFDerivAt (fun Y ↦ (P.cgOffset * Real.sin (p20 Y)) * p22 Y)
      ((P.cgOffset * Real.sin (ys 2)) • p22) Ys := by
    have hm := (hsin0.const_mul P.cgOffset).mul p22.hasFDerivAt
    rw [hp22, hp20, zero_smul, add_zero] at hm
    exact hm
  have hcos0 : HasFDerivAt (fun Y ↦ Real.cos (p20 Y)) ((-Real.sin (ys 2)) • p20) Ys := by
    have h := (Real.hasDerivAt_cos (p20 Ys)).comp_hasFDerivAt Ys p20.hasFDerivAt
    rw [hp20] at h
    exact h
  have hsq : HasFDerivAt (fun Y ↦ (p21 Y) ^ 2) (0 : JetSpace 0 ![2, 2, 2] →L[ℝ] ℝ) Ys := by
    have hp := (p21.hasFDerivAt (x := Ys)).pow 2
    rw [hp21] at hp
    simpa using hp
  have h3 : HasFDerivAt (fun Y ↦ (P.cgOffset * Real.cos (p20 Y)) * (p21 Y) ^ 2)
      (0 : JetSpace 0 ![2, 2, 2] →L[ℝ] ℝ) Ys := by
    have hm := (hcos0.const_mul P.cgOffset).mul hsq
    rw [hp21, sq, mul_zero, zero_smul, smul_zero, add_zero] at hm
    exact hm
  have hsum := (p02.hasFDerivAt.add h2).add h3
  rw [add_zero] at hsum
  exact hsum

private lemma hasFDerivAt_phiDiv_eqJet (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    HasFDerivAt (fun Y ↦ aerialManipulatorPhiNum P Y / aerialManipulatorPhiDen P Y)
      ((1 / P.grav) • proj2 0 2 le_rfl +
        (P.cgOffset * Real.sin (ys 2) / P.grav) • proj2 2 2 le_rfl)
      (eqJet 0 ![2, 2, 2] ys) := by
  let Ys := eqJet 0 ![2, 2, 2] ys
  have hnum := hasFDerivAt_phiNum_eqJet P ys
  have hnum0 : aerialManipulatorPhiNum P Ys = 0 := by
    change (0 : ℝ) + P.cgOffset * Real.sin (ys 2) * 0 + P.cgOffset * Real.cos (ys 2) * 0 ^ 2 = 0
    ring
  have hden_diff : DifferentiableAt ℝ (aerialManipulatorPhiDen P) Ys := by
    change DifferentiableAt ℝ (fun Y : JetSpace 0 ![2, 2, 2] ↦
      Y ⟨1, ⟨2, by decide, by decide⟩⟩ -
        P.cgOffset * Real.cos (Y ⟨2, ⟨0, by decide, by decide⟩⟩) *
          Y ⟨2, ⟨2, by decide, by decide⟩⟩ +
        P.cgOffset * Real.sin (Y ⟨2, ⟨0, by decide, by decide⟩⟩) *
          (Y ⟨2, ⟨1, by decide, by decide⟩⟩) ^ 2 + P.grav) Ys
    fun_prop
  have hden0 : aerialManipulatorPhiDen P Ys = P.grav := by
    change (0 : ℝ) - P.cgOffset * Real.cos (ys 2) * 0 +
      P.cgOffset * Real.sin (ys 2) * 0 ^ 2 + P.grav = P.grav
    ring
  have hinv0 : HasFDerivAt (fun Y ↦ (aerialManipulatorPhiDen P Y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((aerialManipulatorPhiDen P Ys) ^ 2)⁻¹)).comp
        (fderiv ℝ (aerialManipulatorPhiDen P) Ys)) Ys :=
    (hasFDerivAt_inv (by rw [hden0]; exact P.grav_pos.ne')).comp Ys hden_diff.hasFDerivAt
  have hmul := hnum.mul hinv0
  have hfn : (aerialManipulatorPhiNum P * fun Y ↦ (aerialManipulatorPhiDen P Y)⁻¹) =
      fun Y ↦ aerialManipulatorPhiNum P Y / aerialManipulatorPhiDen P Y := by
    ext Y; exact (div_eq_mul_inv _ _).symm
  rw [hfn] at hmul
  refine hmul.congr_fderiv ?_
  ext V
  have hnumYs : aerialManipulatorPhiNum P (eqJet 0 ![2, 2, 2] ys) = 0 := hnum0
  have hdenYs : aerialManipulatorPhiDen P (eqJet 0 ![2, 2, 2] ys) = P.grav := hden0
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    hnumYs, hdenYs, zero_mul, zero_add, one_div]
  ring

private lemma hasFDerivAt_phiAddTheta_eqJet (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    HasFDerivAt (fun Y ↦ aerialManipulatorPhi P Y + Y ⟨2, ⟨0, by decide, by decide⟩⟩)
      (-((1 / P.grav) • proj2 0 2 le_rfl +
        (P.cgOffset * Real.sin (ys 2) / P.grav) • proj2 2 2 le_rfl))
      (eqJet 0 ![2, 2, 2] ys) := by
  let Ys := eqJet 0 ![2, 2, 2] ys
  have hdiv := hasFDerivAt_phiDiv_eqJet P ys
  have hdiv0 : aerialManipulatorPhiNum P Ys / aerialManipulatorPhiDen P Ys = 0 := by
    have hnum0 : aerialManipulatorPhiNum P Ys = 0 := by
      change (0 : ℝ) + P.cgOffset * Real.sin (ys 2) * 0 + P.cgOffset * Real.cos (ys 2) * 0 ^ 2 = 0
      ring
    rw [hnum0, zero_div]
  have harc0 : HasFDerivAt
      (fun Y ↦ Real.arctan (aerialManipulatorPhiNum P Y / aerialManipulatorPhiDen P Y))
      ((1 / (1 + (aerialManipulatorPhiNum P Ys / aerialManipulatorPhiDen P Ys) ^ 2)) •
        ((1 / P.grav) • proj2 0 2 le_rfl +
          (P.cgOffset * Real.sin (ys 2) / P.grav) • proj2 2 2 le_rfl)) Ys :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Real.arctan) Ys (Real.hasDerivAt_arctan
      (aerialManipulatorPhiNum P Ys / aerialManipulatorPhiDen P Ys)) hdiv
  have hsub := (hasFDerivAt_const (Real.pi / 2) Ys).sub harc0
  have heq : (fun Y ↦ aerialManipulatorPhi P Y + Y ⟨2, ⟨0, by decide, by decide⟩⟩) =
      fun Y ↦ Real.pi / 2 - Real.arctan
        (aerialManipulatorPhiNum P Y / aerialManipulatorPhiDen P Y) := by
    ext Y; simp only [aerialManipulatorPhi_def]; ring
  rw [heq]
  refine hsub.congr_fderiv ?_
  ext V
  simp [hdiv0]

/-- Exact Fréchet derivative of `aerialManipulatorFqTilde P` at the equilibrium jet
`eqJet 0 ![2, 2, 2] ys`. -/
theorem hasFDerivAt_aerialManipulatorFqTilde_eqJet (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    HasFDerivAt (aerialManipulatorFqTilde P)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        match i with
        | 0 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx 0 ![2, 2, 2] ↦ ℝ)
              ⟨0, ⟨0, by decide, by decide⟩⟩ +
            aerialManipulatorAlpha P (ys 2) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx 0 ![2, 2, 2] ↦ ℝ)
                ⟨0, ⟨2, by decide, by decide⟩⟩ +
            aerialManipulatorBeta P (ys 2) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx 0 ![2, 2, 2] ↦ ℝ)
                ⟨2, ⟨2, by decide, by decide⟩⟩
        | 1 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx 0 ![2, 2, 2] ↦ ℝ)
              ⟨1, ⟨0, by decide, by decide⟩⟩
        | 2 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIdx 0 ![2, 2, 2] ↦ ℝ)
              ⟨2, ⟨0, by decide, by decide⟩⟩)
      (eqJet 0 ![2, 2, 2] ys) := by
  let Ys := eqJet 0 ![2, 2, 2] ys
  have hang := hasFDerivAt_phiAddTheta_eqJet P ys
  have hang0 : aerialManipulatorPhi P Ys + Ys ⟨2, ⟨0, by decide, by decide⟩⟩ = Real.pi / 2 := by
    rw [aerialManipulatorPhi_eqJet]; have h2 : Ys ⟨2, ⟨0, by decide, by decide⟩⟩ = ys 2 := rfl
    rw [h2]; ring
  have hcos0 : HasFDerivAt
      (fun Y ↦ Real.cos (aerialManipulatorPhi P Y + Y ⟨2, ⟨0, by decide, by decide⟩⟩))
      ((-Real.sin (aerialManipulatorPhi P Ys + Ys ⟨2, ⟨0, by decide, by decide⟩⟩)) •
        (-((1 / P.grav) • proj2 0 2 le_rfl +
          (P.cgOffset * Real.sin (ys 2) / P.grav) • proj2 2 2 le_rfl))) Ys :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Real.cos) Ys (Real.hasDerivAt_cos
      (aerialManipulatorPhi P Ys + Ys ⟨2, ⟨0, by decide, by decide⟩⟩)) hang
  have hsin0 : HasFDerivAt
      (fun Y ↦ Real.sin (aerialManipulatorPhi P Y + Y ⟨2, ⟨0, by decide, by decide⟩⟩))
      (Real.cos (aerialManipulatorPhi P Ys + Ys ⟨2, ⟨0, by decide, by decide⟩⟩) •
        (-((1 / P.grav) • proj2 0 2 le_rfl +
          (P.cgOffset * Real.sin (ys 2) / P.grav) • proj2 2 2 le_rfl))) Ys :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) Ys (Real.hasDerivAt_sin
      (aerialManipulatorPhi P Ys + Ys ⟨2, ⟨0, by decide, by decide⟩⟩)) hang
  rw [hasFDerivAt_pi]
  intro i; fin_cases i
  · have h0 := (proj2 0 0 (by decide)).hasFDerivAt.add (hcos0.const_mul P.re)
    refine h0.congr_fderiv ?_
    ext V
    simp only [aerialManipulatorAlpha_apply, aerialManipulatorBeta_apply, proj2,
      add_apply, smul_apply, neg_apply, ContinuousLinearMap.proj_apply, hang0,
      Real.sin_pi_div_two, smul_eq_mul, neg_mul, one_mul]
    ring
  · have h1 := (proj2 1 0 (by decide)).hasFDerivAt.add (hsin0.const_mul P.re)
    refine h1.congr_fderiv ?_
    ext V
    simp only [proj2, add_apply, smul_apply, ContinuousLinearMap.proj_apply, hang0,
      Real.cos_pi_div_two, smul_eq_mul]
    ring
  · exact (proj2 2 0 (by decide)).hasFDerivAt

/-- Exact coordinate Jacobian of `aerialManipulatorFqTilde P` at `eqJet 0 ![2, 2, 2] ys`. -/
theorem coordJacobian_aerialManipulatorFqTilde_eqJet (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (i : Fin 3) (idx : JetIdx 0 ![2, 2, 2]) :
    AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P)
        (eqJet 0 ![2, 2, 2] ys) i idx =
      if idx.2.1 = 0 then (if i = idx.1 then 1 else 0)
      else if idx.2.1 = 2 ∧ i = 0 then
        if idx.1 = 0 then aerialManipulatorAlpha P (ys 2)
        else if idx.1 = 2 then aerialManipulatorBeta P (ys 2)
        else 0
      else 0 := by
  have hf := hasFDerivAt_aerialManipulatorFqTilde_eqJet P ys
  rw [AdjointSensitivity.coordJacobian_apply_eq_fderiv hf.differentiableAt, hf.fderiv,
    ContinuousLinearMap.pi_apply]
  rcases idx with ⟨j, ⟨α, h0, h2⟩⟩
  have hle : α = 0 ∨ α = 1 ∨ α = 2 := by
    have h2' : (![2, 2, 2] : MultiIndex 3) j = 2 := le_two_of_mem; omega
  fin_cases i <;> fin_cases j <;> rcases hle with rfl | rfl | rfl <;>
    simp [JetOrderRange.ext_iff, Sigma.ext_iff]

/-- The `3 × 12` equilibrium Jacobian `∂_{y_{[0,3]}} F_{q̃}|_{y_s}` extracted from
`aerialManipulatorFqTilde3`. -/
@[expose] noncomputable def aerialManipulatorFqTildeEqJac (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 4 × Fin 3) ℝ :=
  Matrix.of fun i c ↦
    AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde3 P)
      (eqJet 0 ![3, 3, 3] ys) i (jetIdx3Equiv c)

lemma aerialManipulatorFqTildeEqJac_def (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    aerialManipulatorFqTildeEqJac P ys = Matrix.of fun i c ↦
      AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde3 P)
        (eqJet 0 ![3, 3, 3] ys) i (jetIdx3Equiv c) := rfl

@[simp, grind =] lemma aerialManipulatorFqTildeEqJac_apply (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (i : Fin 3) (c : Fin 4 × Fin 3) :
    aerialManipulatorFqTildeEqJac P ys i c =
      AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde3 P)
        (eqJet 0 ![3, 3, 3] ys) i (jetIdx3Equiv c) := rfl

/-- Equation: the equilibrium Jacobian `∂_{y_{[0,3]}} F_{q̃}|_{y_s}`
equals `aerialManipulatorFqTildeCase4Matrix P (ys 2)`. -/
theorem aerialManipulatorFqTildeEqJac_eq_case4 (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    aerialManipulatorFqTildeEqJac P ys = aerialManipulatorFqTildeCase4Matrix P (ys 2) := by
  let π₃₂ : JetSpace 0 ![3, 3, 3] →L[ℝ] JetSpace 0 ![2, 2, 2] :=
    { toFun := jetRestrict le_rfl two_le_three_idx
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (contDiff_jetRestrict le_rfl two_le_three_idx).continuous }
  have hf2 := hasFDerivAt_aerialManipulatorFqTilde_eqJet P ys
  have hf3 : HasFDerivAt (aerialManipulatorFqTilde3 P)
      ((fderiv ℝ (aerialManipulatorFqTilde P) (eqJet 0 ![2, 2, 2] ys)).comp π₃₂)
      (eqJet 0 ![3, 3, 3] ys) := by
    have hcomp : aerialManipulatorFqTilde3 P = (aerialManipulatorFqTilde P) ∘ π₃₂ := rfl
    rw [hcomp]
    exact hf2.differentiableAt.hasFDerivAt.comp (eqJet 0 ![3, 3, 3] ys) π₃₂.hasFDerivAt
  ext i ⟨⟨α, hα4⟩, j⟩
  rw [aerialManipulatorFqTildeEqJac_apply,
    AdjointSensitivity.coordJacobian_apply_eq_fderiv hf3.differentiableAt,
    hf3.fderiv, ContinuousLinearMap.comp_apply,
    aerialManipulatorFqTildeCase4Matrix_apply]
  by_cases hα3 : α ≤ 2
  · let idx₂ : JetIdx 0 ![2, 2, 2] := ⟨j, ⟨α, Nat.cast_nonneg _, by
      have h2' : (![2, 2, 2] : MultiIndex 3) j = 2 := le_two_of_mem; omega⟩⟩
    have hπ : π₃₂ (Pi.single (jetIdx3Equiv (⟨α, hα4⟩, j)) (1 : ℝ)) = Pi.single idx₂ (1 : ℝ) := by
      ext ⟨k, ⟨β, hβ0, hβ2⟩⟩
      change jetRestrict le_rfl two_le_three_idx
        (Pi.single (jetIdx3Equiv (⟨α, hα4⟩, j)) (1 : ℝ)) ⟨k, ⟨β, hβ0, hβ2⟩⟩ =
        (Pi.single idx₂ (1 : ℝ) : JetSpace 0 ![2, 2, 2]) ⟨k, ⟨β, hβ0, hβ2⟩⟩
      rw [jetRestrict_apply (hαA := hβ0) (hαB := hβ2), Pi.single_apply, Pi.single_apply]
      by_cases hk : k = j <;> by_cases hβα : β = α
      · subst hk; subst hβα
        have heq1 : (⟨k, ⟨β, hβ0, le_trans hβ2 (two_le_three_idx k)⟩⟩ : JetIdx 0 ![3, 3, 3]) =
            jetIdx3Equiv (⟨β, hα4⟩, k) := rfl
        have heq2 : (⟨k, ⟨β, hβ0, hβ2⟩⟩ : JetIdx 0 ![2, 2, 2]) = idx₂ := rfl
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq1)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq2))]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hβα (congrArg (fun z ↦ z.2.1) h))),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hβα (congrArg (fun z ↦ z.2.1) h)))]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk (congrArg Sigma.fst h))),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hk (congrArg Sigma.fst h)))]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk (congrArg Sigma.fst h))),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hk (congrArg Sigma.fst h)))]
    rw [hπ, ← AdjointSensitivity.coordJacobian_apply_eq_fderiv hf2.differentiableAt,
      coordJacobian_aerialManipulatorFqTilde_eqJet]
    simp only [idx₂, Fin.ext_iff, Fin.val_zero, Fin.val_two]
  · have hα_eq : α = 3 := by omega
    have hπ : π₃₂ (Pi.single (jetIdx3Equiv (⟨α, hα4⟩, j)) (1 : ℝ)) = 0 := by
      ext ⟨k, ⟨β, hβ0, hβ2⟩⟩
      change jetRestrict le_rfl two_le_three_idx
        (Pi.single (jetIdx3Equiv (⟨α, hα4⟩, j)) (1 : ℝ)) ⟨k, ⟨β, hβ0, hβ2⟩⟩ = 0
      rw [jetRestrict_apply (hαA := hβ0) (hαB := hβ2), Pi.single_apply, ite_eq_right_iff]
      intro h
      have hβα : β = α := congrArg (fun z ↦ z.2.1) h
      have h2' : (![2, 2, 2] : MultiIndex 3) k = 2 := le_two_of_mem
      omega
    rw [hπ, map_zero, Pi.zero_apply]
    simp [hα_eq]

/-- Shift jet index `(j, α) ↦ (j, α + 1)` from `[0, 2]` into `[0, 3]`. -/
@[expose] def stepIdx23 (idx : JetIdx 0 ![2, 2, 2]) : JetIdx 0 ![3, 3, 3] :=
  ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega, by
    have h2 := idx.2.2.2
    have h2' : (![2, 2, 2] : MultiIndex 3) idx.1 = 2 := le_two_of_mem
    have h3' : (![3, 3, 3] : MultiIndex 3) idx.1 = 3 := le_three_of_mem
    omega⟩⟩

/-- Directional Fréchet derivative of `aerialManipulatorFvTilde P` at `eqJet 0 ![3, 3, 3] ys`. -/
theorem fderiv_aerialManipulatorFvTilde_eqJet (P : AerialManipulatorParams) (ys : Fin 3 → ℝ)
    (i : Fin 3) (V : JetSpace 0 ![3, 3, 3]) :
    fderiv ℝ (fun Y ↦ aerialManipulatorFvTilde P Y i) (eqJet 0 ![3, 3, 3] ys) V =
      ∑ idx : JetIdx 0 ![2, 2, 2],
        AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P)
          (eqJet 0 ![2, 2, 2] ys) i idx * V (stepIdx23 idx) := by
  let Y3s := eqJet 0 ![3, 3, 3] ys
  let Y2s := eqJet 0 ![2, 2, 2] ys
  let π : JetSpace 0 ![3, 3, 3] →L[ℝ] JetSpace 0 ![2, 2, 2] :=
    { toFun := jetRestrict le_rfl two_le_three_idx
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (contDiff_jetRestrict le_rfl two_le_three_idx).continuous }
  have hπ_eq : π Y3s = Y2s := rfl
  have hFq_cont : ContDiffAt ℝ ∞ (fun Z ↦ aerialManipulatorFqTilde P Z i) Y2s :=
    (contDiffOn_pi.mp (smooth_aerialManipulatorFqTilde P) i).contDiffAt
      ((isOpen_aerialManipulatorFlatDom2 P).mem_nhds (eqJet_mem_aerialManipulatorFlatDom2 P ys))
  have hterm : ∀ idx : JetIdx 0 ![2, 2, 2],
      HasFDerivAt (fun Y : JetSpace 0 ![3, 3, 3] ↦
        AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P) (π Y) i idx *
          Y (stepIdx23 idx))
        (AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P) Y2s i idx •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (stepIdx23 idx)) Y3s := by
    intro idx
    have hA_cont : ContDiffAt ℝ ∞
        (fun Z ↦ fderiv ℝ (fun Z' ↦ aerialManipulatorFqTilde P Z' i) Z (Pi.single idx 1))
        Y2s :=
      (hFq_cont.fderiv_right (by simp)).clm_apply contDiffAt_const
    have hA_diff : DifferentiableAt ℝ
        (fun Y ↦ AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P) (π Y) i idx)
        Y3s := by
      change DifferentiableAt ℝ
        ((fun Z ↦ fderiv ℝ (fun Z' ↦ aerialManipulatorFqTilde P Z' i) Z (Pi.single idx 1)) ∘ π)
        Y3s
      exact (hA_cont.differentiableAt (by simp)).comp Y3s π.differentiableAt
    let projIdx : JetSpace 0 ![3, 3, 3] →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (stepIdx23 idx)
    have hprod := hA_diff.hasFDerivAt.mul projIdx.hasFDerivAt
    have hproj0 : projIdx Y3s = 0 := rfl
    rw [hproj0, zero_smul, add_zero, hπ_eq] at hprod
    exact hprod
  have hsum : HasFDerivAt (fun Y : JetSpace 0 ![3, 3, 3] ↦
      ∑ idx : JetIdx 0 ![2, 2, 2],
        AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P) (π Y) i idx *
          Y (stepIdx23 idx))
      (∑ idx : JetIdx 0 ![2, 2, 2],
        AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P) Y2s i idx •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (stepIdx23 idx)) Y3s :=
    HasFDerivAt.fun_sum fun idx _ ↦ hterm idx
  have hfv_eq : (fun Y ↦ aerialManipulatorFvTilde P Y i) =
      fun Y ↦ ∑ idx : JetIdx 0 ![2, 2, 2],
        AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P) (π Y) i idx *
          Y (stepIdx23 idx) := by
    ext Y
    rw [aerialManipulatorFvTilde_def, jetTotalDeriv_def, jetRestrict_comp, Matrix.mulVec,
      dotProduct]
    rfl
  rw [hfv_eq, hsum.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  simp only [smul_apply, smul_eq_mul]
  rfl

/-- Exact `6 × 12` equilibrium state Jacobian `∂_{y_{[0,3]}} (F_{q̃}, F_{ṽ})|_{y_s}`. -/
@[expose] noncomputable def aerialManipulatorStateEqJac (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 4 × Fin 3) ℝ :=
  Matrix.of fun r c ↦
    AdjointSensitivity.coordJacobian (aerialManipulatorStateParam P)
      (eqJet 0 ![3, 3, 3] ys) r (jetIdx3Equiv c)

lemma aerialManipulatorStateEqJac_def (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    aerialManipulatorStateEqJac P ys = Matrix.of fun r c ↦
      AdjointSensitivity.coordJacobian (aerialManipulatorStateParam P)
        (eqJet 0 ![3, 3, 3] ys) r (jetIdx3Equiv c) := rfl

@[simp, grind =] lemma aerialManipulatorStateEqJac_apply (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (r : Fin 3 ⊕ Fin 3) (c : Fin 4 × Fin 3) :
    aerialManipulatorStateEqJac P ys r c =
      AdjointSensitivity.coordJacobian (aerialManipulatorStateParam P)
        (eqJet 0 ![3, 3, 3] ys) r (jetIdx3Equiv c) := rfl

/-- Exact `6 × 12` equilibrium state Jacobian formula for `(F_{q̃}, F_{ṽ})`. -/
theorem aerialManipulatorStateEqJac_eq_case4 (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    aerialManipulatorStateEqJac P ys = aerialManipulatorStateCase4Matrix P (ys 2) := by
  ext r c
  rcases r with i | i
  · have hrow : aerialManipulatorStateEqJac P ys (Sum.inl i) c =
        aerialManipulatorFqTildeEqJac P ys i c := rfl
    rw [hrow, aerialManipulatorFqTildeEqJac_eq_case4, aerialManipulatorStateCase4Matrix_apply_inl]
  · rcases c with ⟨⟨α, hα4⟩, j⟩
    rw [aerialManipulatorStateEqJac_apply, AdjointSensitivity.coordJacobian_apply,
      aerialManipulatorStateCase4Matrix_apply_inr]
    change fderiv ℝ (fun Y ↦ aerialManipulatorFvTilde P Y i) (eqJet 0 ![3, 3, 3] ys)
        (Pi.single (jetIdx3Equiv (⟨α, hα4⟩, j)) 1) = _
    rw [fderiv_aerialManipulatorFvTilde_eqJet]
    rcases α with _ | α
    · simp only [Fin.isValue, Fin.zero_eta, zero_ne_one, ↓reduceIte]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      have hne : stepIdx23 idx ≠ jetIdx3Equiv (⟨0, hα4⟩, j) := by
        intro heq; have h0 : idx.2.1 + 1 = 0 := congrArg (fun z ↦ z.2.1) heq; omega
      change AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P) (eqJet 0 ![2, 2, 2] ys)
        i idx * (Pi.single (jetIdx3Equiv (⟨0, hα4⟩, j)) (1 : ℝ) : JetSpace 0 ![3, 3, 3])
          (stepIdx23 idx) = 0
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · let idx₀ : JetIdx 0 ![2, 2, 2] := ⟨j, ⟨α, Nat.cast_nonneg _, by
        have h2' : (![2, 2, 2] : MultiIndex 3) j = 2 := le_two_of_mem; omega⟩⟩
      rw [Finset.sum_eq_single idx₀]
      · have heq : stepIdx23 idx₀ = jetIdx3Equiv (⟨α + 1, hα4⟩, j) := by
          simp [stepIdx23, jetIdx3Equiv, idx₀]
        have hs : (Pi.single (jetIdx3Equiv (⟨α + 1, hα4⟩, j)) (1 : ℝ) : JetSpace 0 ![3, 3, 3])
            (stepIdx23 idx₀) = 1 := by
          rw [heq]; exact Pi.single_eq_same (M := fun _ : JetIdx 0 ![3, 3, 3] ↦ ℝ) _ _
        rw [hs, mul_one, coordJacobian_aerialManipulatorFqTilde_eqJet]
        rcases α with _ | _ | _ | _
        · simp [idx₀]
        · simp [idx₀]
        · simp [idx₀]
        · omega
      · intro idx _ hne
        have hne' : stepIdx23 idx ≠ jetIdx3Equiv (⟨α + 1, hα4⟩, j) := by
          intro heq; apply hne
          rcases idx with ⟨k, ⟨β, _, _⟩⟩
          have hk : k = j := congrArg Sigma.fst heq; subst hk
          have hβ : β = α := by
            have hval := congrArg (fun z ↦ z.2.1) heq; change β + 1 = α + 1 at hval; omega
          subst hβ; rfl
        change AdjointSensitivity.coordJacobian (aerialManipulatorFqTilde P) (eqJet 0 ![2, 2, 2] ys)
          i idx * (Pi.single (jetIdx3Equiv (⟨α + 1, hα4⟩, j)) (1 : ℝ) : JetSpace 0 ![3, 3, 3])
            (stepIdx23 idx) = 0
        rw [Pi.single_eq_of_ne hne', mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ idx₀)).elim

end EquilibriumJacobian

/-! ### 2. Case i): Unconditional Regularity for `κ̃₁ = (2, 2, 2)` -/

section CaseI

/-- First feasible multi-index `κ̃₁ = (2, 2, 2)` for exact linearization of the planar aerial
manipulator. -/
@[expose] def aerialManipulatorKappa1 : MultiIndex 3 := ![2, 2, 2]

lemma aerialManipulatorKappa1_def : aerialManipulatorKappa1 = ![2, 2, 2] := rfl

@[simp, grind =] lemma aerialManipulatorKappa1_apply (j : Fin 3) :
    aerialManipulatorKappa1 j = 2 := by fin_cases j <;> rfl

theorem aerialManipulatorKappa1_weight : MultiIndex.weight aerialManipulatorKappa1 = 6 := by
  simp [MultiIndex.weight_def]

theorem aerialManipulatorKappa1_le_R : aerialManipulatorKappa1 ≤ ![4, 4, 4] := by
  intro j; fin_cases j <;> decide

/-- Zero-order `3 × 3` Jacobian block `∂_y F_{q̃}|_{y_s}`. -/
@[expose] noncomputable def aerialManipulatorJac0 (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ aerialManipulatorFqTildeEqJac P ys i (0, j)

lemma aerialManipulatorJac0_def (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    aerialManipulatorJac0 P ys = Matrix.of fun i j ↦
      aerialManipulatorFqTildeEqJac P ys i (0, j) := rfl

@[simp, grind =] lemma aerialManipulatorJac0_apply (P : AerialManipulatorParams) (ys : Fin 3 → ℝ)
    (i j : Fin 3) :
    aerialManipulatorJac0 P ys i j = aerialManipulatorFqTildeEqJac P ys i (0, j) := rfl

/-- `∂_y F_{q̃}|_{y_s} = I₃` unconditionally for every equilibrium `y_s`. -/
theorem aerialManipulatorJac0_eq_one (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    aerialManipulatorJac0 P ys = 1 := by
  ext i j
  rw [aerialManipulatorJac0_apply, aerialManipulatorFqTildeEqJac_eq_case4,
    aerialManipulatorFqTildeCase4Matrix_apply]
  simp [Matrix.one_apply]

theorem aerialManipulatorJac0_det (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorJac0 P ys).det = 1 := by
  rw [aerialManipulatorJac0_eq_one, Matrix.det_one]

theorem aerialManipulatorJac0_isUnit (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    IsUnit (aerialManipulatorJac0 P ys) := by
  rw [aerialManipulatorJac0_eq_one]; exact isUnit_one

theorem aerialManipulatorJac0_rank (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorJac0 P ys).rank = 3 := by
  rw [aerialManipulatorJac0_eq_one, Matrix.rank_one, Fintype.card_fin]

/-- Bijection between `Fin 3 ⊕ Fin 3` and `JetIdx 0 (κ̃₁ - 1)`. -/
@[expose] def kappa1JetEquiv :
    (Fin 3 ⊕ Fin 3) ≃ JetIdx 0 (aerialManipulatorKappa1 - MultiIndex.const 3 1) where
  toFun := Sum.elim
    (fun j ↦ ⟨j, ⟨0, le_rfl, by fin_cases j <;> decide⟩⟩)
    (fun j ↦ ⟨j, ⟨1, Nat.cast_nonneg _, by fin_cases j <;> decide⟩⟩)
  invFun idx := if idx.2.1 = 0 then Sum.inl idx.1 else Sum.inr idx.1
  left_inv c := by rcases c with j | j <;> fin_cases j <;> rfl
  right_inv idx := by
    rcases idx with ⟨j, ⟨α, h0, h1⟩⟩
    have h1' : (aerialManipulatorKappa1 - MultiIndex.const 3 1) j = 1 := by
      fin_cases j <;> rfl
    have hle : α = 0 ∨ α = 1 := by omega
    rcases hle with rfl | rfl <;> rfl

/-- The `6 × 6` equilibrium state Jacobian `∂_{y_{[0, κ̃₁ - 1]}} (F_{q̃}, F_{ṽ})|_{y_s}`. -/
@[expose] noncomputable def aerialManipulatorKappa1StateJac (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.of fun r c ↦
    aerialManipulatorStateEqJac P ys r (Sum.elim (fun j ↦ (0, j)) (fun j ↦ (1, j)) c)

lemma aerialManipulatorKappa1StateJac_def (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    aerialManipulatorKappa1StateJac P ys = Matrix.of fun r c ↦
      aerialManipulatorStateEqJac P ys r (Sum.elim (fun j ↦ (0, j)) (fun j ↦ (1, j)) c) := rfl

@[simp, grind =] lemma aerialManipulatorKappa1StateJac_apply (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (r c : Fin 3 ⊕ Fin 3) :
    aerialManipulatorKappa1StateJac P ys r c =
      aerialManipulatorStateEqJac P ys r (Sum.elim (fun j ↦ (0, j)) (fun j ↦ (1, j)) c) := rfl

/-- For `κ̃₁ = (2, 2, 2)`, the `6 × 6` equilibrium Jacobian equals `I₆` for every `y_s`. -/
theorem aerialManipulatorKappa1StateJac_eq_one (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    aerialManipulatorKappa1StateJac P ys = 1 := by
  ext r c
  rw [aerialManipulatorKappa1StateJac_apply, aerialManipulatorStateEqJac_eq_case4]
  rcases r with i | i <;> rcases c with j | j <;> simp [Matrix.one_apply]

theorem aerialManipulatorKappa1StateJac_det (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorKappa1StateJac P ys).det = 1 := by
  rw [aerialManipulatorKappa1StateJac_eq_one, Matrix.det_one]

theorem aerialManipulatorKappa1StateJac_isUnit (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    IsUnit (aerialManipulatorKappa1StateJac P ys) := by
  rw [aerialManipulatorKappa1StateJac_eq_one]; exact isUnit_one

theorem aerialManipulatorKappa1StateJac_rank (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorKappa1StateJac P ys).rank = 6 := by
  rw [aerialManipulatorKappa1StateJac_eq_one, Matrix.rank_one, Fintype.card_sum,
    Fintype.card_fin]

end CaseI

/-! ### 3. Case ii): Regularity Equivalence and Horizontal-Gripper Singularity -/

section CaseII

/-- Second multi-index `κ̃₂ = (0, 2, 4)` from Section 6.1. -/
@[expose] def aerialManipulatorKappa2 : MultiIndex 3 := ![0, 2, 4]

lemma aerialManipulatorKappa2_def : aerialManipulatorKappa2 = ![0, 2, 4] := rfl

@[simp, grind =] lemma aerialManipulatorKappa2_apply_0 : aerialManipulatorKappa2 0 = 0 := rfl
@[simp, grind =] lemma aerialManipulatorKappa2_apply_1 : aerialManipulatorKappa2 1 = 2 := rfl
@[simp, grind =] lemma aerialManipulatorKappa2_apply_2 : aerialManipulatorKappa2 2 = 4 := rfl

theorem aerialManipulatorKappa2_nonneg : 0 ≤ aerialManipulatorKappa2 := by
  intro j; fin_cases j <;> decide

theorem aerialManipulatorKappa2_weight : MultiIndex.weight aerialManipulatorKappa2 = 6 := by
  simp [MultiIndex.weight_def, Fin.sum_univ_three]

theorem aerialManipulatorKappa2_le_R : aerialManipulatorKappa2 ≤ ![4, 4, 4] := by
  intro j; fin_cases j <;> decide

/-- The `3 × 2` Jacobian block `∂_{ȳ} F_{q̃}|_{y_s}` for `ȳ = (y^2, y^3)`. -/
@[expose] noncomputable def aerialManipulatorYBarJac (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ aerialManipulatorFqTildeEqJac P ys i (0, j.succ)

lemma aerialManipulatorYBarJac_def (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    aerialManipulatorYBarJac P ys = Matrix.of fun i j ↦
      aerialManipulatorFqTildeEqJac P ys i (0, j.succ) := rfl

@[simp, grind =] lemma aerialManipulatorYBarJac_apply (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (i : Fin 3) (j : Fin 2) :
    aerialManipulatorYBarJac P ys i j = aerialManipulatorFqTildeEqJac P ys i (0, j.succ) := rfl

/-- `rank(∂_{(y^2, y^3)} F_{q̃}|_{y_s}) = 2` unconditionally for every `y_s`. -/
theorem aerialManipulatorYBarJac_rank (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorYBarJac P ys).rank = 2 := by
  let L : Matrix (Fin 2) (Fin 3) ℝ := ![![0, 1, 0], ![0, 0, 1]]
  have hprod : L * aerialManipulatorYBarJac P ys = 1 := by
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [aerialManipulatorYBarJac_apply, aerialManipulatorFqTildeEqJac_eq_case4]
    fin_cases a <;> fin_cases b <;> simp [L]
  have hle : (aerialManipulatorYBarJac P ys).rank ≤ 2 := by
    simpa using Matrix.rank_le_width (aerialManipulatorYBarJac P ys)
  have hge : 2 ≤ (aerialManipulatorYBarJac P ys).rank := by
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp
      _ = (L * aerialManipulatorYBarJac P ys).rank := by rw [hprod]
      _ ≤ (aerialManipulatorYBarJac P ys).rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm hle hge

/-- The `3 × 3` matrix `[∂_{(y^2, y^3)} F_{q̃}|_{y_s}, ∂_{y^3_{[2]}} F_{q̃}|_{y_s}]`. -/
@[expose] noncomputable def aerialManipulatorKappa2Matrix (P : AerialManipulatorParams) (θs : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 0, aerialManipulatorBeta P θs],
    ![1, 0, 0],
    ![0, 1, 0]]

lemma aerialManipulatorKappa2Matrix_def (P : AerialManipulatorParams) (θs : ℝ) :
    aerialManipulatorKappa2Matrix P θs =
      ![![0, 0, aerialManipulatorBeta P θs],
        ![1, 0, 0],
        ![0, 1, 0]] := rfl

@[simp, grind =] lemma aerialManipulatorKappa2Matrix_apply (P : AerialManipulatorParams) (θs : ℝ)
    (i j : Fin 3) :
    aerialManipulatorKappa2Matrix P θs i j =
      ![![0, 0, aerialManipulatorBeta P θs], ![1, 0, 0], ![0, 1, 0]] i j := rfl

/-- `aerialManipulatorKappa2Matrix P (ys 2)` equals columns `(y^2, y^3, y^3_{[2]})` of
`aerialManipulatorFqTildeEqJac P ys`. -/
theorem aerialManipulatorKappa2Matrix_eq_cols (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    aerialManipulatorKappa2Matrix P (ys 2) =
      Matrix.of fun i j ↦
        aerialManipulatorFqTildeEqJac P ys i (![(0, 1), (0, 2), (2, 2)] j) := by
  ext i j
  rw [Matrix.of_apply, aerialManipulatorFqTildeEqJac_eq_case4,
    aerialManipulatorFqTildeCase4Matrix_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Exact determinant `det M_{κ̃₂} = β(θ_s)`. -/
theorem aerialManipulatorKappa2Matrix_det (P : AerialManipulatorParams) (θs : ℝ) :
    (aerialManipulatorKappa2Matrix P θs).det = aerialManipulatorBeta P θs := by
  rw [aerialManipulatorKappa2Matrix_def,
    Matrix.det_fin_three (![![0, 0, aerialManipulatorBeta P θs], ![1, 0, 0], ![0, 1, 0]])]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The `6 × 6` equilibrium state Jacobian `∂_{y_{[0, κ̃₂ - 1]}} (F_{q̃}, F_{ṽ})|_{y_s}` with
columns ordered `(y^2, y^3, y^3_{[2]}, y^2_{[1]}, y^3_{[1]}, y^3_{[3]})`. -/
@[expose] noncomputable def aerialManipulatorKappa2StateJac (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.of fun r c ↦
    aerialManipulatorStateEqJac P ys r
      (Sum.elim ![(0, 1), (0, 2), (2, 2)] ![(1, 1), (1, 2), (3, 2)] c)

lemma aerialManipulatorKappa2StateJac_def (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    aerialManipulatorKappa2StateJac P ys = Matrix.of fun r c ↦
      aerialManipulatorStateEqJac P ys r
        (Sum.elim ![(0, 1), (0, 2), (2, 2)] ![(1, 1), (1, 2), (3, 2)] c) := rfl

@[simp, grind =] lemma aerialManipulatorKappa2StateJac_apply (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (r c : Fin 3 ⊕ Fin 3) :
    aerialManipulatorKappa2StateJac P ys r c =
      aerialManipulatorStateEqJac P ys r
        (Sum.elim ![(0, 1), (0, 2), (2, 2)] ![(1, 1), (1, 2), (3, 2)] c) := rfl

/-- Block-diagonal decomposition `diag(M_{κ̃₂}, M_{κ̃₂})` of the `6 × 6` Case ii) Jacobian. -/
theorem aerialManipulatorKappa2StateJac_eq_fromBlocks (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    aerialManipulatorKappa2StateJac P ys =
      Matrix.fromBlocks (aerialManipulatorKappa2Matrix P (ys 2)) 0 0
        (aerialManipulatorKappa2Matrix P (ys 2)) := by
  ext r c
  rw [aerialManipulatorKappa2StateJac_apply, aerialManipulatorStateEqJac_eq_case4]
  rcases r with i | i <;> rcases c with j | j <;> fin_cases i <;> fin_cases j <;> simp

theorem aerialManipulatorKappa2StateJac_det (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorKappa2StateJac P ys).det = (aerialManipulatorBeta P (ys 2)) ^ 2 := by
  rw [aerialManipulatorKappa2StateJac_eq_fromBlocks, Matrix.det_fromBlocks_zero₁₂,
    aerialManipulatorKappa2Matrix_det, sq]

/-- Exact Case ii) `3 × 3` regularity equivalence: `IsUnit M_{κ̃₂} ↔ Real.sin (ys 2) ≠ 0`. -/
theorem aerialManipulator_kappa2_regular_iff (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    IsUnit (aerialManipulatorKappa2Matrix P (ys 2)) ↔ Real.sin (ys 2) ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, aerialManipulatorKappa2Matrix_det,
    ne_eq, aerialManipulatorBeta_eq_zero_iff]

/-- Exact Case ii) `6 × 6` regularity equivalence:
`IsUnit (aerialManipulatorKappa2StateJac P ys) ↔ Real.sin (ys 2) ≠ 0`. -/
theorem aerialManipulator_kappa2_state_regular_iff (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    IsUnit (aerialManipulatorKappa2StateJac P ys) ↔ Real.sin (ys 2) ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, aerialManipulatorKappa2StateJac_det,
    ne_eq, sq_eq_zero_iff, aerialManipulatorBeta_eq_zero_iff]

private lemma rank_eq_card_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hu : IsUnit A) : A.rank = Fintype.card n := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
  refine le_antisymm (Matrix.rank_le_card_width A) ?_
  calc Fintype.card n = (1 : Matrix n n ℝ).rank := by simp
    _ = (A * A⁻¹).rank := by rw [Matrix.mul_nonsing_inv A hdet]
    _ ≤ A.rank := Matrix.rank_mul_le_left A A⁻¹

/-- Under `Real.sin (ys 2) ≠ 0`, Case ii) has full `3 × 3` rank `3` and `6 × 6` rank `6`. -/
theorem aerialManipulator_kappa2_rank_of_sin_ne_zero (P : AerialManipulatorParams)
    {ys : Fin 3 → ℝ} (hsin : Real.sin (ys 2) ≠ 0) :
    (aerialManipulatorKappa2Matrix P (ys 2)).rank = 3 ∧
      (aerialManipulatorKappa2StateJac P ys).rank = 6 := by
  have hu3 := (aerialManipulator_kappa2_regular_iff P ys).mpr hsin
  have hu6 := (aerialManipulator_kappa2_state_regular_iff P ys).mpr hsin
  exact ⟨by simpa using rank_eq_card_of_isUnit hu3, by simpa using rank_eq_card_of_isUnit hu6⟩

/-- Horizontal-gripper singularity theorem: whenever `Real.sin (ys 2) = 0`, `M_{κ̃₂}` is singular
with rank `2 < 3`, and the `6 × 6` Case ii) Jacobian is singular with rank `4 < 6`. -/
theorem aerialManipulator_kappa2_singular_of_sin_eq_zero (P : AerialManipulatorParams)
    {ys : Fin 3 → ℝ} (hsin : Real.sin (ys 2) = 0) :
    (aerialManipulatorKappa2Matrix P (ys 2)).det = 0 ∧
      ¬ IsUnit (aerialManipulatorKappa2Matrix P (ys 2)) ∧
      (aerialManipulatorKappa2Matrix P (ys 2)).rank = 2 ∧
      (aerialManipulatorKappa2StateJac P ys).det = 0 ∧
      ¬ IsUnit (aerialManipulatorKappa2StateJac P ys) ∧
      (aerialManipulatorKappa2StateJac P ys).rank = 4 := by
  have hbeta : aerialManipulatorBeta P (ys 2) = 0 :=
    (aerialManipulatorBeta_eq_zero_iff P (ys 2)).mpr hsin
  have hnu3 : ¬ IsUnit (aerialManipulatorKappa2Matrix P (ys 2)) := by
    rw [aerialManipulator_kappa2_regular_iff]; exact not_not.mpr hsin
  have hnu6 : ¬ IsUnit (aerialManipulatorKappa2StateJac P ys) := by
    rw [aerialManipulator_kappa2_state_regular_iff]; exact not_not.mpr hsin
  have hrk3 : (aerialManipulatorKappa2Matrix P (ys 2)).rank = 2 := by
    have hsup : Function.support (aerialManipulatorKappa2Matrix P (ys 2)).row ⊆ ({1, 2} :
        Finset (Fin 3)) := by
      intro i hi; fin_cases i
      · exfalso; apply hi; ext j; fin_cases j <;>
          simp [aerialManipulatorKappa2Matrix_apply, hsin]
      · simp
      · simp
    have hle : (aerialManipulatorKappa2Matrix P (ys 2)).rank ≤ 2 :=
      (Matrix.rank_le_card_of_support_subset _ {1, 2} hsup).trans (by decide)
    let L : Matrix (Fin 2) (Fin 3) ℝ := ![![0, 1, 0], ![0, 0, 1]]
    let R : Matrix (Fin 3) (Fin 2) ℝ := ![![1, 0], ![0, 1], ![0, 0]]
    have hprod : L * aerialManipulatorKappa2Matrix P (ys 2) * R = 1 := by
      ext a b; simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
      fin_cases a <;> fin_cases b <;> simp [L, R]
    have hge : 2 ≤ (aerialManipulatorKappa2Matrix P (ys 2)).rank := by
      calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp
        _ = (L * aerialManipulatorKappa2Matrix P (ys 2) * R).rank := by rw [hprod]
        _ ≤ (L * aerialManipulatorKappa2Matrix P (ys 2)).rank := Matrix.rank_mul_le_left _ _
        _ ≤ (aerialManipulatorKappa2Matrix P (ys 2)).rank := Matrix.rank_mul_le_right _ _
    exact le_antisymm hle hge
  have hrk6 : (aerialManipulatorKappa2StateJac P ys).rank = 4 := by
    let s4 : Finset (Fin 3 ⊕ Fin 3) := {Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2}
    have hsup : Function.support (aerialManipulatorKappa2StateJac P ys).row ⊆ s4 := by
      intro r hr; rcases r with i | i <;> fin_cases i
      · exfalso; apply hr; ext c; rcases c with j | j <;> fin_cases j <;>
          simp [aerialManipulatorKappa2StateJac_eq_fromBlocks, hsin]
      · simp [s4]
      · simp [s4]
      · exfalso; apply hr; ext c; rcases c with j | j <;> fin_cases j <;>
          simp [aerialManipulatorKappa2StateJac_eq_fromBlocks, hsin]
      · simp [s4]
      · simp [s4]
    have hle : (aerialManipulatorKappa2StateJac P ys).rank ≤ 4 :=
      (Matrix.rank_le_card_of_support_subset _ s4 hsup).trans (by decide)
    let L4 : Matrix (Fin 4) (Fin 3 ⊕ Fin 3) ℝ :=
      Matrix.of fun a r ↦ match a with
        | 0 => if r = Sum.inl 1 then 1 else 0
        | 1 => if r = Sum.inl 2 then 1 else 0
        | 2 => if r = Sum.inr 1 then 1 else 0
        | 3 => if r = Sum.inr 2 then 1 else 0
    let R4 : Matrix (Fin 3 ⊕ Fin 3) (Fin 4) ℝ :=
      Matrix.of fun c b ↦ match b with
        | 0 => if c = Sum.inl 0 then 1 else 0
        | 1 => if c = Sum.inl 1 then 1 else 0
        | 2 => if c = Sum.inr 0 then 1 else 0
        | 3 => if c = Sum.inr 1 then 1 else 0
    have hprod : L4 * aerialManipulatorKappa2StateJac P ys * R4 = 1 := by
      ext a b; rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three,
        aerialManipulatorKappa2StateJac_eq_fromBlocks, Matrix.one_apply]
      fin_cases a <;> fin_cases b <;> simp [L4, R4]
    have hge : 4 ≤ (aerialManipulatorKappa2StateJac P ys).rank := by
      calc 4 = (1 : Matrix (Fin 4) (Fin 4) ℝ).rank := by simp
        _ = (L4 * aerialManipulatorKappa2StateJac P ys * R4).rank := by rw [hprod]
        _ ≤ (L4 * aerialManipulatorKappa2StateJac P ys).rank := Matrix.rank_mul_le_left _ _
        _ ≤ (aerialManipulatorKappa2StateJac P ys).rank := Matrix.rank_mul_le_right _ _
    exact le_antisymm hle hge
  refine ⟨?_, hnu3, hrk3, ?_, hnu6, hrk6⟩
  · rw [aerialManipulatorKappa2Matrix_det, hbeta]
  · rw [aerialManipulatorKappa2StateJac_det, hbeta, sq, mul_zero]

/-- Concrete erratum counterexample at horizontal equilibrium `θ_s = 0` (`y_s = 0`). -/
theorem aerialManipulator_kappa2_singular_at_zero (P : AerialManipulatorParams) :
    (aerialManipulatorKappa2Matrix P 0).rank < 3 ∧
      (aerialManipulatorKappa2StateJac P 0).rank < 6 ∧
      ¬ IsUnit (aerialManipulatorKappa2Matrix P 0) ∧
      ¬ IsUnit (aerialManipulatorKappa2StateJac P 0) := by
  have h := aerialManipulator_kappa2_singular_of_sin_eq_zero P (ys := 0) (by simp)
  have h02 : (0 : Fin 3 → ℝ) 2 = 0 := rfl
  rw [h02] at h
  exact ⟨by rw [h.2.2.1]; decide, by rw [h.2.2.2.2.2]; decide, h.2.1, h.2.2.2.2.1⟩

/-- Concrete erratum counterexample at horizontal equilibrium `θ_s = π` (`y_s = ![0, 0, π]`). -/
theorem aerialManipulator_kappa2_singular_at_pi (P : AerialManipulatorParams) :
    (aerialManipulatorKappa2Matrix P Real.pi).rank < 3 ∧
      (aerialManipulatorKappa2StateJac P ![0, 0, Real.pi]).rank < 6 ∧
      ¬ IsUnit (aerialManipulatorKappa2Matrix P Real.pi) ∧
      ¬ IsUnit (aerialManipulatorKappa2StateJac P ![0, 0, Real.pi]) := by
  have h := aerialManipulator_kappa2_singular_of_sin_eq_zero P
    (ys := ![0, 0, Real.pi]) (by simp)
  have hpi : (![0, 0, Real.pi] : Fin 3 → ℝ) 2 = Real.pi := rfl
  rw [hpi] at h
  exact ⟨by rw [h.2.2.1]; decide, by rw [h.2.2.2.2.2]; decide, h.2.1, h.2.2.2.2.1⟩

end CaseII

/-! ### 4. Smoothness of `F_{ṽ}` and `F_{ũ}` on Open Flat Jet Neighborhoods -/

section FlatDomainsSmooth

private theorem idx32 :
    (![2, 2, 2] : MultiIndex 3) + MultiIndex.const 3 1 ≤ (![3, 3, 3] : MultiIndex 3) := by
  intro j; fin_cases j <;> decide

private theorem idx42 : (![2, 2, 2] : MultiIndex 3) ≤ (![4, 4, 4] : MultiIndex 3) := by
  intro j; fin_cases j <;> decide

private theorem idx43 : (![3, 3, 3] : MultiIndex 3) ≤ (![4, 4, 4] : MultiIndex 3) := by
  intro j; fin_cases j <;> decide

private theorem idx432 :
    (![2, 2, 2] : MultiIndex 3) + MultiIndex.const 3 1 ≤ (![4, 4, 4] : MultiIndex 3) := by
  intro j; fin_cases j <;> decide

private theorem idx442 :
    (![2, 2, 2] : MultiIndex 3) + MultiIndex.const 3 ((1 + 1 : ℕ) : ℤ) ≤
      (![4, 4, 4] : MultiIndex 3) := by
  intro j; fin_cases j <;> decide

private theorem idx443 :
    (![3, 3, 3] : MultiIndex 3) + MultiIndex.const 3 1 ≤ (![4, 4, 4] : MultiIndex 3) := by
  intro j; fin_cases j <;> decide

/-- Open order-3 jet domain `{Y | 0 < z̈_com(Y|_{[0,2]}) + g}` on which `aerialManipulatorFvTilde`
is smooth. -/
@[expose] def aerialManipulatorFlatDom3 (P : AerialManipulatorParams) :
    Set (JetSpace 0 ![3, 3, 3]) :=
  {Y | jetRestrict le_rfl two_le_three_idx Y ∈ aerialManipulatorFlatDom2 P}

/-- Open order-4 jet domain `{Y | 0 < z̈_com(Y|_{[0,2]}) + g}` on which `aerialManipulatorFuTilde`
is smooth. -/
@[expose] def aerialManipulatorFlatDom4 (P : AerialManipulatorParams) :
    Set (JetSpace 0 ![4, 4, 4]) :=
  {Y | jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Y ∈
    aerialManipulatorFlatDom2 P}

theorem isOpen_aerialManipulatorFlatDom3 (P : AerialManipulatorParams) :
    IsOpen (aerialManipulatorFlatDom3 P) :=
  (isOpen_aerialManipulatorFlatDom2 P).preimage
    (contDiff_jetRestrict le_rfl two_le_three_idx).continuous

theorem isOpen_aerialManipulatorFlatDom4 (P : AerialManipulatorParams) :
    IsOpen (aerialManipulatorFlatDom4 P) :=
  (isOpen_aerialManipulatorFlatDom2 P).preimage
    (contDiff_jetRestrict le_rfl idx42).continuous

theorem eqJet_mem_aerialManipulatorFlatDom3 (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    eqJet 0 ![3, 3, 3] ys ∈ aerialManipulatorFlatDom3 P := by
  change jetRestrict le_rfl two_le_three_idx (eqJet 0 ![3, 3, 3] ys) ∈
    aerialManipulatorFlatDom2 P
  rw [jetRestrict_eqJet]
  exact eqJet_mem_aerialManipulatorFlatDom2 P ys

theorem eqJet_mem_aerialManipulatorFlatDom4 (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    eqJet 0 ![4, 4, 4] ys ∈ aerialManipulatorFlatDom4 P := by
  change jetRestrict le_rfl idx42 (eqJet 0 ![4, 4, 4] ys) ∈ aerialManipulatorFlatDom2 P
  rw [jetRestrict_eqJet]
  exact eqJet_mem_aerialManipulatorFlatDom2 P ys

private lemma contDiffOn_fderiv_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (v : E) :
    ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ g x v) U := by
  have hun : ContDiffOn ℝ (∞ + 1) (Function.uncurry fun (_ : Unit) z ↦ g z) (Set.univ ×ˢ U) :=
    hg.comp contDiffOn_snd fun _ h ↦ h.2
  have hfd : ContDiffOn ℝ ∞ (fun p : Unit × E ↦ fderiv ℝ g p.2) (Set.univ ×ˢ U) :=
    hun.fderiv_right hU
  have hpair : ContDiffOn ℝ ∞ (fun x : E ↦ ((), x)) U := contDiffOn_const.prodMk contDiffOn_id
  exact (hfd.clm_apply contDiffOn_const).comp hpair fun x hx ↦ ⟨Set.mem_univ (), hx⟩

private lemma contDiffOn_jetTotalDeriv {m : ℕ} {ι : Type*} [Fintype ι]
    {B B' : MultiIndex m} (hBB' : B + MultiIndex.const m 1 ≤ B')
    {F : JetSpace 0 B → ι → ℝ}
    {U : Set (JetSpace 0 B)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞
      (fun Y : JetSpace 0 B' ↦
        jetTotalDeriv F (jetRestrict le_rfl hBB' Y))
      {Y : JetSpace 0 B' |
        jetRestrict le_rfl
          (fun j ↦ le_trans (le_add_of_nonneg_right zero_le_one) (hBB' j)) Y ∈ U} := by
  let hB : B ≤ B' := fun j ↦ le_trans (le_add_of_nonneg_right zero_le_one) (hBB' j)
  let π : JetSpace 0 B' →L[ℝ] JetSpace 0 B :=
    { toFun := jetRestrict le_rfl hB
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (contDiff_jetRestrict le_rfl hB).continuous }
  rw [contDiffOn_pi]
  intro i
  have hFi : ContDiffOn ℝ ∞ (fun Z ↦ F Z i) U := contDiffOn_pi.mp hF i
  have hsum : ContDiffOn ℝ ∞ (fun Y : JetSpace 0 B' ↦
      ∑ idx : JetIdx 0 B,
        fderiv ℝ (fun Z ↦ F Z i) (π Y) (Pi.single idx 1) *
          Y ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega, by
            have := idx.2.2.2; have h := hBB' idx.1; change B idx.1 + 1 ≤ B' idx.1 at h
            omega⟩⟩) {Y | π Y ∈ U} := by
    refine ContDiffOn.sum fun idx _ ↦ ?_
    have hjac : ContDiffOn ℝ ∞
        (fun Y : JetSpace 0 B' ↦
          fderiv ℝ (fun Z ↦ F Z i) (π Y) (Pi.single idx 1)) {Y | π Y ∈ U} :=
      (contDiffOn_fderiv_eval hU hFi (Pi.single idx 1)).comp π.contDiff.contDiffOn
        fun _ hY ↦ hY
    have hcoord : ContDiffOn ℝ ∞
        (fun Y : JetSpace 0 B' ↦
          Y ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega, by
            have := idx.2.2.2; have h := hBB' idx.1; change B idx.1 + 1 ≤ B' idx.1 at h
            omega⟩⟩) {Y | π Y ∈ U} := by
      fun_prop
    exact hjac.mul hcoord
  refine hsum.congr fun Y _ ↦ ?_
  rw [jetTotalDeriv_def, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [AdjointSensitivity.coordJacobian_apply]
  rfl

/-- `aerialManipulatorFvTilde P` is `C^∞` on `aerialManipulatorFlatDom3 P`. -/
theorem smooth_aerialManipulatorFvTilde (P : AerialManipulatorParams) :
    ContDiffOn ℝ ∞ (aerialManipulatorFvTilde P) (aerialManipulatorFlatDom3 P) :=
  contDiffOn_jetTotalDeriv idx32 (isOpen_aerialManipulatorFlatDom2 P)
    (smooth_aerialManipulatorFqTilde P)

/-- `aerialManipulatorFuTilde P` is `C^∞` on `aerialManipulatorFlatDom4 P`. -/
theorem smooth_aerialManipulatorFuTilde (P : AerialManipulatorParams) :
    ContDiffOn ℝ ∞ (aerialManipulatorFuTilde P) (aerialManipulatorFlatDom4 P) := by
  let D4 := aerialManipulatorFlatDom4 P
  let r42 : JetSpace 0 ![4, 4, 4] → JetSpace 0 ![2, 2, 2] := jetRestrict le_rfl idx42
  let r43 : JetSpace 0 ![4, 4, 4] → JetSpace 0 ![3, 3, 3] := jetRestrict le_rfl idx43
  let r432 : JetSpace 0 ![4, 4, 4] → JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 1) :=
    jetRestrict le_rfl idx432
  let r442 : JetSpace 0 ![4, 4, 4] →
      JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 ((1 + 1 : ℕ) : ℤ)) :=
    jetRestrict le_rfl idx442
  let r443 : JetSpace 0 ![4, 4, 4] → JetSpace 0 (![3, 3, 3] + MultiIndex.const 3 1) :=
    jetRestrict le_rfl idx443
  let phiVec : JetSpace 0 ![2, 2, 2] → Fin 1 → ℝ := fun Y' ↦ ![aerialManipulatorPhi P Y']
  have hphiVec : ContDiffOn ℝ ∞ phiVec (aerialManipulatorFlatDom2 P) :=
    contDiffOn_pi.mpr fun i ↦ by fin_cases i; exact smooth_aerialManipulatorPhi P
  have hφ : ContDiffOn ℝ ∞ (fun Y ↦ aerialManipulatorPhi P (r42 Y)) D4 :=
    (smooth_aerialManipulatorPhi P).comp (contDiff_jetRestrict le_rfl idx42).contDiffOn
      fun _ hY ↦ hY
  have hdφ0 : ContDiffOn ℝ ∞ (jetIterTotalDeriv 0 phiVec)
      {W : JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 ((0 : ℕ) : ℤ)) |
        jetRestrict le_rfl (by intro j; fin_cases j <;> decide) W ∈
          aerialManipulatorFlatDom2 P} :=
    hphiVec.comp (contDiff_jetRestrict le_rfl (by intro j; fin_cases j <;> decide)).contDiffOn
      fun _ hW ↦ hW
  have hdφ_base : ContDiffOn ℝ ∞ (jetIterTotalDeriv 1 phiVec)
      {Z : JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 1) |
        jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Z ∈
          aerialManipulatorFlatDom2 P} :=
    contDiffOn_jetTotalDeriv (B := ![2, 2, 2] + MultiIndex.const 3 ((0 : ℕ) : ℤ))
      (by intro j; fin_cases j <;> decide)
      ((isOpen_aerialManipulatorFlatDom2 P).preimage
        (contDiff_jetRestrict le_rfl (by intro j; fin_cases j <;> decide)).continuous) hdφ0
  have hdφ_direct : ContDiffOn ℝ ∞ (jetTotalDeriv phiVec)
      {Z : JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 1) |
        jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Z ∈
          aerialManipulatorFlatDom2 P} :=
    contDiffOn_jetTotalDeriv le_rfl (isOpen_aerialManipulatorFlatDom2 P) hphiVec
  have hdφ : ContDiffOn ℝ ∞ (fun Y ↦ jetTotalDeriv phiVec (r432 Y) 0) D4 :=
    (contDiffOn_pi.mp hdφ_direct 0).comp (contDiff_jetRestrict le_rfl idx432).contDiffOn
      fun _ hY ↦ hY
  have hddφ_base : ContDiffOn ℝ ∞ (jetIterTotalDeriv 2 phiVec)
      {Z : JetSpace 0 (![2, 2, 2] + MultiIndex.const 3 ((1 + 1 : ℕ) : ℤ)) |
        jetRestrict le_rfl (by intro j; fin_cases j <;> decide) Z ∈
          aerialManipulatorFlatDom2 P} :=
    contDiffOn_jetTotalDeriv (B := ![2, 2, 2] + MultiIndex.const 3 1)
      (by intro j; fin_cases j <;> decide)
      ((isOpen_aerialManipulatorFlatDom2 P).preimage
        (contDiff_jetRestrict le_rfl (by intro j; fin_cases j <;> decide)).continuous) hdφ_base
  have hddφ : ContDiffOn ℝ ∞ (fun Y ↦ jetIterTotalDeriv 2 phiVec (r442 Y) 0) D4 :=
    (contDiffOn_pi.mp hddφ_base 0).comp (contDiff_jetRestrict le_rfl idx442).contDiffOn
      fun _ hY ↦ hY
  have hfq : ContDiffOn ℝ ∞ (fun Y ↦ aerialManipulatorFqTilde P (r42 Y)) D4 :=
    (smooth_aerialManipulatorFqTilde P).comp (contDiff_jetRestrict le_rfl idx42).contDiffOn
      fun _ hY ↦ hY
  have hfv : ContDiffOn ℝ ∞ (fun Y ↦ aerialManipulatorFvTilde P (r43 Y)) D4 :=
    (smooth_aerialManipulatorFvTilde P).comp (contDiff_jetRestrict le_rfl idx43).contDiffOn
      fun _ hY ↦ hY
  have haVec : ContDiffOn ℝ ∞ (fun Y ↦ jetTotalDeriv (aerialManipulatorFvTilde P) (r443 Y)) D4 :=
    contDiffOn_jetTotalDeriv idx443 (isOpen_aerialManipulatorFlatDom3 P)
      (smooth_aerialManipulatorFvTilde P)
  let qFn : JetSpace 0 ![4, 4, 4] → Fin 4 → ℝ := fun Y ↦
    ![aerialManipulatorFqTilde P (r42 Y) 0, aerialManipulatorFqTilde P (r42 Y) 1,
      Y ⟨2, ⟨0, by decide, by decide⟩⟩, aerialManipulatorPhi P (r42 Y)]
  let vFn : JetSpace 0 ![4, 4, 4] → Fin 4 → ℝ := fun Y ↦
    ![aerialManipulatorFvTilde P (r43 Y) 0, aerialManipulatorFvTilde P (r43 Y) 1,
      Y ⟨2, ⟨1, by decide, by decide⟩⟩, jetTotalDeriv phiVec (r432 Y) 0]
  have hq : ContDiffOn ℝ ∞ qFn D4 := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact contDiffOn_pi.mp hfq 0
    · exact contDiffOn_pi.mp hfq 1
    · change ContDiffOn ℝ ∞ (fun Y : JetSpace 0 ![4, 4, 4] ↦ Y ⟨2, ⟨0, by decide, by decide⟩⟩) D4
      fun_prop
    · exact hφ
  have hv : ContDiffOn ℝ ∞ vFn D4 := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact contDiffOn_pi.mp hfv 0
    · exact contDiffOn_pi.mp hfv 1
    · change ContDiffOn ℝ ∞ (fun Y : JetSpace 0 ![4, 4, 4] ↦ Y ⟨2, ⟨1, by decide, by decide⟩⟩) D4
      fun_prop
    · exact hdφ
  have hfSum : ContDiffOn ℝ ∞ (fun Y ↦ P.totalMass *
      Real.sqrt ((aerialManipulatorPhiNum P (r42 Y)) ^ 2 +
        (aerialManipulatorPhiDen P (r42 Y)) ^ 2)) D4 := by
    refine contDiffOn_const.mul (ContDiffOn.sqrt ?_ fun Y hY ↦ ?_)
    · have hnum0 : ContDiffOn ℝ ∞ (aerialManipulatorPhiNum P) Set.univ := by
        rw [funext (aerialManipulatorPhiNum_def P)]; fun_prop
      have hden0 : ContDiffOn ℝ ∞ (aerialManipulatorPhiDen P) Set.univ := by
        rw [funext (aerialManipulatorPhiDen_def P)]; fun_prop
      have hnum : ContDiffOn ℝ ∞ (fun Y ↦ aerialManipulatorPhiNum P (r42 Y)) D4 :=
        hnum0.comp (contDiff_jetRestrict le_rfl idx42).contDiffOn fun _ _ ↦ Set.mem_univ _
      have hden : ContDiffOn ℝ ∞ (fun Y ↦ aerialManipulatorPhiDen P (r42 Y)) D4 :=
        hden0.comp (contDiff_jetRestrict le_rfl idx42).contDiffOn fun _ _ ↦ Set.mem_univ _
      exact (hnum.pow 2).add (hden.pow 2)
    · have hb : 0 < aerialManipulatorPhiDen P (r42 Y) := hY
      positivity
  have hcor : ContDiffOn ℝ ∞
      (fun Y : JetSpace 0 ![4, 4, 4] ↦
        (aerialManipulatorClassicalMech P).coriolisVec (qFn Y) (vFn Y) 2) D4 := by
    have hcor_eq : (fun Y : JetSpace 0 ![4, 4, 4] ↦
        (aerialManipulatorClassicalMech P).coriolisVec (qFn Y) (vFn Y) 2) =
        fun Y ↦ ∑ k : Fin 4, ∑ l : Fin 4,
          (fderiv ℝ (fun q' ↦ aerialManipulatorMetric P q' 2 k) (qFn Y) (Pi.single l 1) -
            1 / 2 * fderiv ℝ (fun q' ↦ aerialManipulatorMetric P q' k l) (qFn Y)
              (Pi.single 2 1)) * vFn Y k * vFn Y l := by
      ext Y
      rw [MechanicalLagrangian.coriolisVec_def, aerialManipulatorClassicalMech_metric]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [AdjointSensitivity.coordGrad_apply, AdjointSensitivity.coordGrad_apply]
    rw [hcor_eq]
    refine ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun l _ ↦ ?_
    have hd1 := (contDiffOn_fderiv_eval isOpen_univ (smooth_aerialManipulatorMetric P 2 k)
      (Pi.single l 1)).comp hq fun _ _ ↦ Set.mem_univ _
    have hd2 := (contDiffOn_fderiv_eval isOpen_univ (smooth_aerialManipulatorMetric P k l)
      (Pi.single 2 1)).comp hq fun _ _ ↦ Set.mem_univ _
    exact ((hd1.sub (contDiffOn_const.mul hd2)).mul (contDiffOn_pi.mp hv k)).mul
      (contDiffOn_pi.mp hv l)
  have hpot : ContDiffOn ℝ ∞
      (fun Y : JetSpace 0 ![4, 4, 4] ↦
        AdjointSensitivity.coordGrad (aerialManipulatorPotential P) (qFn Y) 2) D4 := by
    refine ((contDiffOn_fderiv_eval isOpen_univ (smooth_aerialManipulatorPotential P)
      (Pi.single 2 1)).comp hq fun _ _ ↦ Set.mem_univ _).congr fun Y _ ↦ ?_
    rw [AdjointSensitivity.coordGrad_apply]; rfl
  have hm20 := (smooth_aerialManipulatorMetric P 2 0).comp hq fun _ _ ↦ Set.mem_univ _
  have hm21 := (smooth_aerialManipulatorMetric P 2 1).comp hq fun _ _ ↦ Set.mem_univ _
  have hm22 := (smooth_aerialManipulatorMetric P 2 2).comp hq fun _ _ ↦ Set.mem_univ _
  have hm23 := (smooth_aerialManipulatorMetric P 2 3).comp hq fun _ _ ↦ Set.mem_univ _
  have hy22 : ContDiffOn ℝ ∞ (fun Y : JetSpace 0 ![4, 4, 4] ↦
      Y ⟨2, ⟨2, by decide, by decide⟩⟩) D4 := by fun_prop
  have hfDiff : ContDiffOn ℝ ∞
      (fun Y : JetSpace 0 ![4, 4, 4] ↦
        (aerialManipulatorMetric P (qFn Y) 2 0 *
            jetTotalDeriv (aerialManipulatorFvTilde P) (r443 Y) 0 +
          aerialManipulatorMetric P (qFn Y) 2 1 *
            jetTotalDeriv (aerialManipulatorFvTilde P) (r443 Y) 1 +
          aerialManipulatorMetric P (qFn Y) 2 2 * Y ⟨2, ⟨2, by decide, by decide⟩⟩ +
          aerialManipulatorMetric P (qFn Y) 2 3 * jetIterTotalDeriv 2 phiVec (r442 Y) 0 +
          (aerialManipulatorClassicalMech P).coriolisVec (qFn Y) (vFn Y) 2 +
          AdjointSensitivity.coordGrad (aerialManipulatorPotential P) (qFn Y) 2 +
          P.lg * Real.sin (aerialManipulatorPhi P (r42 Y)) *
            (P.totalMass * Real.sqrt ((aerialManipulatorPhiNum P (r42 Y)) ^ 2 +
              (aerialManipulatorPhiDen P (r42 Y)) ^ 2))) / P.lr) D4 :=
    (((((((hm20.mul (contDiffOn_pi.mp haVec 0)).add
      (hm21.mul (contDiffOn_pi.mp haVec 1))).add
      (hm22.mul hy22)).add
      (hm23.mul hddφ)).add hcor).add hpot).add
      ((contDiffOn_const.mul (Real.contDiff_sin.comp_contDiffOn hφ)).mul hfSum)).div_const P.lr
  rw [contDiffOn_pi]; intro i; fin_cases i
  · exact hφ
  · exact (hfSum.sub hfDiff).div_const 2
  · exact (hfSum.add hfDiff).div_const 2

end FlatDomainsSmooth

end Papers.arxiv_2402_05023
