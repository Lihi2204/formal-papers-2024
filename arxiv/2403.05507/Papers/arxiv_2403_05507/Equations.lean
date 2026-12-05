/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Justin Eilertsen, Santiago Schnell, and Sebastian Walcher, "The Michaelis--Menten reaction at low
substrate concentrations: Pseudo-first-order kinetics and conditions for timescale separation",
arXiv:2403.05507 (2024-03-08), https://arxiv.org/abs/2403.05507. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.KamkeComparison
public import PaperLib.Analysis.ODE.MassAction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Monotone
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Irreversible and Linearized Michaelis--Menten Reaction Equations

Canonical ODE formulation of the irreversible Michaelis--Menten reaction mechanism and its
low-substrate linear comparison equations on `Fin 2 → ℝ` (with coordinates `x 0 = s` for substrate
and `x 1 = c` for enzyme-substrate complex):

1. **Kinetic constants (`\eqref{constants}`)**: `dissociationConst` ($K_S = k_{-1}/k_1$),
   `michaelisConst` ($K_M = (k_{-1}+k_2)/k_1$), and `vanSlykeCullenConst` ($K = k_2/k_1$), with
   positivity and ordering identities.
2. **Irreversible Michaelis--Menten vector field (`\eqref{eqmmirrev}`)**: `mmField`, smoothness,
   explicit Jacobian `mmJac`, `HasFDerivAt`, and exact correspondence with the 4-species mass-action
   network `ODE.michaelisMentenNetwork` (`PaperLib.Analysis.ODE.MassAction`).
3. **Linearized and comparison matrices (`\eqref{eqmmlin}`, `\eqref{star}`, Lemma `\ref{estlem}`)**:
   `mmLinMatrix` ($Df(0)$), `mmLowerMatrix` ($G$), and `mmUpperMatrix` ($H$), Metzler property, and
   rescaled parameter factorizations.
4. **Physical domain invariance and global well-posedness**: `mmDomain` ($D$), convexity,
   compactness, forward invariance, and global existence/uniqueness of `mmIrrevSol` and linear flow
   solutions `matrixMulVecSol` on `[0, ∞)`.

## Main declarations

- `Papers.arxiv_2403_05507.dissociationConst`, `Papers.arxiv_2403_05507.michaelisConst`,
  `Papers.arxiv_2403_05507.vanSlykeCullenConst`
- `Papers.arxiv_2403_05507.mmField`, `Papers.arxiv_2403_05507.mmJac`,
  `Papers.arxiv_2403_05507.hasFDerivAt_mmField`,
  `Papers.arxiv_2403_05507.mmField_eq_michaelisMentenNetwork`
- `Papers.arxiv_2403_05507.mmLinMatrix`, `Papers.arxiv_2403_05507.mmLowerMatrix`,
  `Papers.arxiv_2403_05507.mmUpperMatrix`
- `Papers.arxiv_2403_05507.mmDomain`, `Papers.arxiv_2403_05507.mmDomain_invariant_of_local`,
  `Papers.arxiv_2403_05507.existsUnique_mmIrrevSol`, `Papers.arxiv_2403_05507.mmIrrevSol`,
  `Papers.arxiv_2403_05507.existsUnique_matrixMulVecSol`,
  `Papers.arxiv_2403_05507.matrixMulVecSol`

## Source correspondence

- Source: `sm_5.tex` (`arXiv:2403.05507`, 2024-03-08).
- Section 1 (`\eqref{eqmmirrev}`, `\eqref{eqmmlin}`) and Section 2.1 (`\eqref{constants}`,
  `\eqref{star}`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level statement notes.
-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2403_05507

open ODE

/-! ### 1. Derived Kinetic Constants -/

section Constants

/-- Complex equilibrium (dissociation) constant `K_S := k_{-1} / k_1`. -/
def dissociationConst (k₁ km₁ : ℝ) : ℝ := km₁ / k₁

/-- Defining equality for `Papers.arxiv_2403_05507.dissociationConst`. -/
theorem dissociationConst_def (k₁ km₁ : ℝ) : dissociationConst k₁ km₁ = km₁ / k₁ := rfl

/-- Positivity of `K_S` for positive rate constants. -/
theorem dissociationConst_pos {k₁ km₁ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) :
    0 < dissociationConst k₁ km₁ := div_pos hkm₁ hk₁

/-- Michaelis constant `K_M := (k_{-1} + k_2) / k_1`. -/
def michaelisConst (k₁ km₁ k₂ : ℝ) : ℝ := (km₁ + k₂) / k₁

/-- Defining equality for `Papers.arxiv_2403_05507.michaelisConst`. -/
theorem michaelisConst_def (k₁ km₁ k₂ : ℝ) :
    michaelisConst k₁ km₁ k₂ = (km₁ + k₂) / k₁ := rfl

/-- Positivity of `K_M` for positive rate constants. -/
theorem michaelisConst_pos {k₁ km₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 < k₂) :
    0 < michaelisConst k₁ km₁ k₂ := div_pos (add_pos hkm₁ hk₂) hk₁

/-- Van Slyke--Cullen constant `K := k_2 / k_1`. -/
def vanSlykeCullenConst (k₁ k₂ : ℝ) : ℝ := k₂ / k₁

/-- Defining equality for `Papers.arxiv_2403_05507.vanSlykeCullenConst`. -/
theorem vanSlykeCullenConst_def (k₁ k₂ : ℝ) : vanSlykeCullenConst k₁ k₂ = k₂ / k₁ := rfl

/-- Positivity of `K` for positive rate constants. -/
theorem vanSlykeCullenConst_pos {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    0 < vanSlykeCullenConst k₁ k₂ := div_pos hk₂ hk₁

/-- Identity `K = K_M - K_S`. -/
theorem vanSlykeCullenConst_eq_sub (k₁ km₁ k₂ : ℝ) :
    vanSlykeCullenConst k₁ k₂ = michaelisConst k₁ km₁ k₂ - dissociationConst k₁ km₁ := by
  simp only [vanSlykeCullenConst_def, michaelisConst_def, dissociationConst_def]; ring

/-- Strict inequality `K_S < K_M` for positive `k_1, k_2`. -/
theorem dissociationConst_lt_michaelisConst {k₁ km₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    dissociationConst k₁ km₁ < michaelisConst k₁ km₁ k₂ := by
  rw [dissociationConst_def, michaelisConst_def]
  exact div_lt_div_of_pos_right (lt_add_of_pos_right km₁ hk₂) hk₁

/-- Strict inequality `K < K_M` for positive `k_1, k_{-1}`. -/
theorem vanSlykeCullenConst_lt_michaelisConst {k₁ km₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) :
    vanSlykeCullenConst k₁ k₂ < michaelisConst k₁ km₁ k₂ := by
  rw [vanSlykeCullenConst_def, michaelisConst_def]
  exact div_lt_div_of_pos_right (lt_add_of_pos_left k₂ hkm₁) hk₁

end Constants

/-! ### 2. Irreversible Michaelis--Menten Vector Field and Jacobian -/

section VectorFields

/-- The irreversible Michaelis--Menten vector field `\eqref{eqmmirrev}` on `Fin 2 → ℝ`, where
`x 0 = s` is substrate concentration and `x 1 = c` is complex concentration. -/
def mmField (k₁ km₁ k₂ e₀ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-k₁ * e₀ * x 0 + (k₁ * x 0 + km₁) * x 1,
    k₁ * e₀ * x 0 - (k₁ * x 0 + km₁ + k₂) * x 1]

/-- Defining equality for `Papers.arxiv_2403_05507.mmField`. -/
theorem mmField_def (k₁ km₁ k₂ e₀ : ℝ) (x : Fin 2 → ℝ) :
    mmField k₁ km₁ k₂ e₀ x =
      ![-k₁ * e₀ * x 0 + (k₁ * x 0 + km₁) * x 1,
        k₁ * e₀ * x 0 - (k₁ * x 0 + km₁ + k₂) * x 1] := rfl

/-- Zeroth coordinate (`ds/dt`) of `Papers.arxiv_2403_05507.mmField`. -/
@[simp, grind =]
theorem mmField_apply_zero (k₁ km₁ k₂ e₀ : ℝ) (x : Fin 2 → ℝ) :
    mmField k₁ km₁ k₂ e₀ x 0 = -k₁ * e₀ * x 0 + (k₁ * x 0 + km₁) * x 1 := rfl

/-- First coordinate (`dc/dt`) of `Papers.arxiv_2403_05507.mmField`. -/
@[simp, grind =]
theorem mmField_apply_one (k₁ km₁ k₂ e₀ : ℝ) (x : Fin 2 → ℝ) :
    mmField k₁ km₁ k₂ e₀ x 1 = k₁ * e₀ * x 0 - (k₁ * x 0 + km₁ + k₂) * x 1 := rfl

/-- Smoothness (`C^∞`) of `Papers.arxiv_2403_05507.mmField` on `Fin 2 → ℝ`. -/
theorem contDiff_mmField (k₁ km₁ k₂ e₀ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (mmField k₁ km₁ k₂ e₀) := by
  rw [contDiff_pi]; intro i; fin_cases i
  · change ContDiff ℝ (⊤ : WithTop ℕ∞) fun x : Fin 2 → ℝ ↦
      -k₁ * e₀ * x 0 + (k₁ * x 0 + km₁) * x 1
    fun_prop
  · change ContDiff ℝ (⊤ : WithTop ℕ∞) fun x : Fin 2 → ℝ ↦
      k₁ * e₀ * x 0 - (k₁ * x 0 + km₁ + k₂) * x 1
    fun_prop

/-- Local Lipschitz continuity of `Papers.arxiv_2403_05507.mmField` on `Fin 2 → ℝ`. -/
theorem locallyLipschitz_mmField (k₁ km₁ k₂ e₀ : ℝ) :
    LocallyLipschitz (mmField k₁ km₁ k₂ e₀) :=
  ((contDiff_mmField k₁ km₁ k₂ e₀).of_le (by simp)).locallyLipschitz

/-- Explicit `2 × 2` Jacobian matrix of `Papers.arxiv_2403_05507.mmField` at `x = (s, c)`. -/
def mmJac (k₁ km₁ k₂ e₀ : ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -k₁ * e₀ + k₁ * x 1
    | 0, 1 => k₁ * x 0 + km₁
    | 1, 0 => k₁ * (e₀ - x 1)
    | 1, 1 => -(k₁ * x 0 + km₁ + k₂)

/-- Defining equality for `Papers.arxiv_2403_05507.mmJac`. -/
theorem mmJac_def (k₁ km₁ k₂ e₀ : ℝ) (x : Fin 2 → ℝ) :
    mmJac k₁ km₁ k₂ e₀ x = Matrix.of (fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => -k₁ * e₀ + k₁ * x 1
      | 0, 1 => k₁ * x 0 + km₁
      | 1, 0 => k₁ * (e₀ - x 1)
      | 1, 1 => -(k₁ * x 0 + km₁ + k₂)) := rfl

@[simp, grind =]
theorem mmJac_apply_zero_zero (k₁ km₁ k₂ e₀ : ℝ) (x : Fin 2 → ℝ) :
    mmJac k₁ km₁ k₂ e₀ x 0 0 = -k₁ * e₀ + k₁ * x 1 := rfl

@[simp, grind =]
theorem mmJac_apply_zero_one (k₁ km₁ k₂ e₀ : ℝ) (x : Fin 2 → ℝ) :
    mmJac k₁ km₁ k₂ e₀ x 0 1 = k₁ * x 0 + km₁ := rfl

@[simp, grind =]
theorem mmJac_apply_one_zero (k₁ km₁ k₂ e₀ : ℝ) (x : Fin 2 → ℝ) :
    mmJac k₁ km₁ k₂ e₀ x 1 0 = k₁ * (e₀ - x 1) := rfl

@[simp, grind =]
theorem mmJac_apply_one_one (k₁ km₁ k₂ e₀ : ℝ) (x : Fin 2 → ℝ) :
    mmJac k₁ km₁ k₂ e₀ x 1 1 = -(k₁ * x 0 + km₁ + k₂) := rfl

/-- Fréchet differentiability of `Papers.arxiv_2403_05507.mmField` with derivative
`Matrix.mulVecLin (mmJac k₁ km₁ k₂ e₀ x)`. -/
theorem hasFDerivAt_mmField (k₁ km₁ k₂ e₀ : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (mmField k₁ km₁ k₂ e₀)
      (Matrix.mulVecLin (mmJac k₁ km₁ k₂ e₀ x)).toContinuousLinearMap x := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (Matrix.mulVecLin (mmJac k₁ km₁ k₂ e₀ x)).toContinuousLinearMap
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hp0 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 1) p1 x := p1.hasFDerivAt
  have hpi : ∀ i : Fin 2, HasFDerivAt (fun v : Fin 2 → ℝ ↦ mmField k₁ km₁ k₂ e₀ v i)
      ((ContinuousLinearMap.proj i).comp L) x := by
    intro i
    fin_cases i
    · have h_mul : HasFDerivAt (fun v : Fin 2 → ℝ ↦ (k₁ * v 0 + km₁) * v 1)
          ((k₁ * x 0 + km₁) • p1 + x 1 • (k₁ • p0)) x :=
        ((hp0.const_mul k₁).add_const km₁).mul hp1
      have h_lin : HasFDerivAt (fun v : Fin 2 → ℝ ↦ -k₁ * e₀ * v 0) ((-k₁ * e₀) • p0) x :=
        hp0.const_mul (-k₁ * e₀)
      change HasFDerivAt (fun v : Fin 2 → ℝ ↦ -k₁ * e₀ * v 0 + (k₁ * v 0 + km₁) * v 1) _ x
      refine (h_lin.add h_mul).congr_fderiv ?_
      ext v
      dsimp only [L, p0, p1]
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp,
        LinearMap.coe_toContinuousLinearMap', Function.comp_apply, ContinuousLinearMap.proj_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul,
        Fin.zero_eta, mmJac_apply_zero_zero, mmJac_apply_zero_one]
      ring
    · have h_mul : HasFDerivAt (fun v : Fin 2 → ℝ ↦ (k₁ * v 0 + km₁ + k₂) * v 1)
          ((k₁ * x 0 + km₁ + k₂) • p1 + x 1 • (k₁ • p0)) x :=
        (((hp0.const_mul k₁).add_const km₁).add_const k₂).mul hp1
      have h_lin : HasFDerivAt (fun v : Fin 2 → ℝ ↦ k₁ * e₀ * v 0) ((k₁ * e₀) • p0) x :=
        hp0.const_mul (k₁ * e₀)
      change HasFDerivAt (fun v : Fin 2 → ℝ ↦ k₁ * e₀ * v 0 - (k₁ * v 0 + km₁ + k₂) * v 1) _ x
      refine (h_lin.sub h_mul).congr_fderiv ?_
      ext v
      dsimp only [L, p0, p1]
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
        LinearMap.coe_toContinuousLinearMap', Function.comp_apply, ContinuousLinearMap.proj_apply,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul,
        Fin.mk_one, mmJac_apply_one_zero, mmJac_apply_one_one]
      ring
  have hL_eq : (ContinuousLinearMap.pi fun i : Fin 2 ↦ (ContinuousLinearMap.proj i).comp L) = L :=
    by ext v i; simp
  change HasFDerivAt (mmField k₁ km₁ k₂ e₀) L x
  rw [← hL_eq]
  exact hasFDerivAt_pi.mpr hpi

/-- Connection to the full 4-species mass-action reaction network `ODE.michaelisMentenNetwork`
from `PaperLib.Analysis.ODE.MassAction`: along the total-enzyme slice
`X = ![e₀ - x 1, x 0, x 1, 0]` (`k_{-2} = 0`), the substrate and complex drift equations match
`Papers.arxiv_2403_05507.mmField` identically. -/
theorem mmField_eq_michaelisMentenNetwork (k₁ km₁ k₂ e₀ : ℝ) (x : Fin 2 → ℝ) :
    let X : Fin 4 → ℝ := ![e₀ - x 1, x 0, x 1, 0]
    (ODE.michaelisMentenNetwork k₁ km₁ k₂ 0).massActionDrift X 1 = mmField k₁ km₁ k₂ e₀ x 0 ∧
      (ODE.michaelisMentenNetwork k₁ km₁ k₂ 0).massActionDrift X 2 = mmField k₁ km₁ k₂ e₀ x 1 ∧
      (ODE.michaelisMentenNetwork k₁ km₁ k₂ 0).massActionDrift X 0 +
        (ODE.michaelisMentenNetwork k₁ km₁ k₂ 0).massActionDrift X 2 = 0 := by
  intro X
  rw [ODE.massActionDrift_michaelisMentenNetwork]
  simp only [X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mmField_apply_zero, mmField_apply_one]
  refine ⟨?_, ?_, ?_⟩ <;> ring

end VectorFields

/-! ### 3. Linearized System and Comparison Matrices -/

section LinearMatrices

/-- Coefficient matrix of the linearized Michaelis--Menten system `\eqref{eqmmlin}` (`= Df(0)`). -/
def mmLinMatrix (k₁ km₁ k₂ e₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -k₁ * e₀
    | 0, 1 => km₁
    | 1, 0 => k₁ * e₀
    | 1, 1 => -(km₁ + k₂)

@[simp, grind =]
theorem mmLinMatrix_apply_zero_zero (k₁ km₁ k₂ e₀ : ℝ) :
    mmLinMatrix k₁ km₁ k₂ e₀ 0 0 = -k₁ * e₀ := rfl

@[simp, grind =]
theorem mmLinMatrix_apply_zero_one (k₁ km₁ k₂ e₀ : ℝ) :
    mmLinMatrix k₁ km₁ k₂ e₀ 0 1 = km₁ := rfl

@[simp, grind =]
theorem mmLinMatrix_apply_one_zero (k₁ km₁ k₂ e₀ : ℝ) :
    mmLinMatrix k₁ km₁ k₂ e₀ 1 0 = k₁ * e₀ := rfl

@[simp, grind =]
theorem mmLinMatrix_apply_one_one (k₁ km₁ k₂ e₀ : ℝ) :
    mmLinMatrix k₁ km₁ k₂ e₀ 1 1 = -(km₁ + k₂) := rfl

/-- The Jacobian `mmJac` at `0` coincides with `mmLinMatrix` (`\eqref{star}`). -/
theorem mmJac_zero_eq_mmLinMatrix (k₁ km₁ k₂ e₀ : ℝ) :
    mmJac k₁ km₁ k₂ e₀ 0 = mmLinMatrix k₁ km₁ k₂ e₀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Scaled derived-constant representation of `mmLinMatrix` (`\eqref{star}`). -/
theorem mmLinMatrix_eq_smul {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (km₁ k₂ e₀ : ℝ) :
    mmLinMatrix k₁ km₁ k₂ e₀ =
      k₁ • Matrix.of (fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => -e₀
        | 0, 1 => dissociationConst k₁ km₁
        | 1, 0 => e₀
        | 1, 1 => -michaelisConst k₁ km₁ k₂) := by
  ext i j; fin_cases i <;> fin_cases j
  · change -k₁ * e₀ = k₁ * -e₀; ring
  · change km₁ = k₁ * (km₁ / k₁); exact (mul_div_cancel₀ _ hk₁).symm
  · change k₁ * e₀ = k₁ * e₀; rfl
  · change -(km₁ + k₂) = k₁ * -((km₁ + k₂) / k₁)
    rw [mul_neg, mul_div_cancel₀ _ hk₁]

/-- Lower comparison matrix `G` from Lemma `\ref{estlem}`(b). -/
def mmLowerMatrix (k₁ km₁ k₂ e₀ s₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -k₁ * e₀
    | 0, 1 => km₁
    | 1, 0 => k₁ * e₀
    | 1, 1 => -(k₁ * s₀ + km₁ + k₂)

@[simp, grind =]
theorem mmLowerMatrix_apply_zero_zero (k₁ km₁ k₂ e₀ s₀ : ℝ) :
    mmLowerMatrix k₁ km₁ k₂ e₀ s₀ 0 0 = -k₁ * e₀ := rfl

@[simp, grind =]
theorem mmLowerMatrix_apply_zero_one (k₁ km₁ k₂ e₀ s₀ : ℝ) :
    mmLowerMatrix k₁ km₁ k₂ e₀ s₀ 0 1 = km₁ := rfl

@[simp, grind =]
theorem mmLowerMatrix_apply_one_zero (k₁ km₁ k₂ e₀ s₀ : ℝ) :
    mmLowerMatrix k₁ km₁ k₂ e₀ s₀ 1 0 = k₁ * e₀ := rfl

@[simp, grind =]
theorem mmLowerMatrix_apply_one_one (k₁ km₁ k₂ e₀ s₀ : ℝ) :
    mmLowerMatrix k₁ km₁ k₂ e₀ s₀ 1 1 = -(k₁ * s₀ + km₁ + k₂) := rfl

/-- Scaled derived-constant representation of `mmLowerMatrix` (`G`). -/
theorem mmLowerMatrix_eq_smul {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (km₁ k₂ e₀ s₀ : ℝ) :
    mmLowerMatrix k₁ km₁ k₂ e₀ s₀ =
      k₁ • Matrix.of (fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => -e₀
        | 0, 1 => dissociationConst k₁ km₁
        | 1, 0 => e₀
        | 1, 1 => -(michaelisConst k₁ km₁ k₂ + s₀)) := by
  ext i j; fin_cases i <;> fin_cases j
  · change -k₁ * e₀ = k₁ * -e₀; ring
  · change km₁ = k₁ * (km₁ / k₁); exact (mul_div_cancel₀ _ hk₁).symm
  · change k₁ * e₀ = k₁ * e₀; rfl
  · change -(k₁ * s₀ + km₁ + k₂) = k₁ * -((km₁ + k₂) / k₁ + s₀)
    rw [mul_neg, mul_add, mul_div_cancel₀ _ hk₁]; ring

/-- Upper comparison matrix `H` from Lemma `\ref{estlem}`(c). -/
def mmUpperMatrix (k₁ km₁ k₂ e₀ s₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -k₁ * e₀
    | 0, 1 => k₁ * s₀ + km₁
    | 1, 0 => k₁ * e₀
    | 1, 1 => -(km₁ + k₂)

@[simp, grind =]
theorem mmUpperMatrix_apply_zero_zero (k₁ km₁ k₂ e₀ s₀ : ℝ) :
    mmUpperMatrix k₁ km₁ k₂ e₀ s₀ 0 0 = -k₁ * e₀ := rfl

@[simp, grind =]
theorem mmUpperMatrix_apply_zero_one (k₁ km₁ k₂ e₀ s₀ : ℝ) :
    mmUpperMatrix k₁ km₁ k₂ e₀ s₀ 0 1 = k₁ * s₀ + km₁ := rfl

@[simp, grind =]
theorem mmUpperMatrix_apply_one_zero (k₁ km₁ k₂ e₀ s₀ : ℝ) :
    mmUpperMatrix k₁ km₁ k₂ e₀ s₀ 1 0 = k₁ * e₀ := rfl

@[simp, grind =]
theorem mmUpperMatrix_apply_one_one (k₁ km₁ k₂ e₀ s₀ : ℝ) :
    mmUpperMatrix k₁ km₁ k₂ e₀ s₀ 1 1 = -(km₁ + k₂) := rfl

/-- Scaled derived-constant representation of `mmUpperMatrix` (`H`). -/
theorem mmUpperMatrix_eq_smul {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (km₁ k₂ e₀ s₀ : ℝ) :
    mmUpperMatrix k₁ km₁ k₂ e₀ s₀ =
      k₁ • Matrix.of (fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => -e₀
        | 0, 1 => dissociationConst k₁ km₁ + s₀
        | 1, 0 => e₀
        | 1, 1 => -michaelisConst k₁ km₁ k₂) := by
  ext i j; fin_cases i <;> fin_cases j
  · change -k₁ * e₀ = k₁ * -e₀; ring
  · change k₁ * s₀ + km₁ = k₁ * (km₁ / k₁ + s₀)
    rw [mul_add, mul_div_cancel₀ _ hk₁]; ring
  · change k₁ * e₀ = k₁ * e₀; rfl
  · change -(km₁ + k₂) = k₁ * -((km₁ + k₂) / k₁)
    rw [mul_neg, mul_div_cancel₀ _ hk₁]

/-- `mmLinMatrix` is a Metzler matrix for nonnegative parameters. -/
theorem isMetzlerMatrix_mmLinMatrix {k₁ km₁ k₂ e₀ : ℝ} (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁)
    (he₀ : 0 ≤ e₀) : IsMetzlerMatrix (mmLinMatrix k₁ km₁ k₂ e₀) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · change 0 ≤ km₁; exact hkm₁
  · change 0 ≤ k₁ * e₀; exact mul_nonneg hk₁ he₀
  · exact absurd rfl hij

/-- `mmLowerMatrix` is a Metzler matrix for nonnegative parameters. -/
theorem isMetzlerMatrix_mmLowerMatrix {k₁ km₁ k₂ e₀ s₀ : ℝ} (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁)
    (he₀ : 0 ≤ e₀) : IsMetzlerMatrix (mmLowerMatrix k₁ km₁ k₂ e₀ s₀) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · change 0 ≤ km₁; exact hkm₁
  · change 0 ≤ k₁ * e₀; exact mul_nonneg hk₁ he₀
  · exact absurd rfl hij

/-- `mmUpperMatrix` is a Metzler matrix for nonnegative parameters. -/
theorem isMetzlerMatrix_mmUpperMatrix {k₁ km₁ k₂ e₀ s₀ : ℝ} (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁)
    (he₀ : 0 ≤ e₀) (hs₀ : 0 ≤ s₀) : IsMetzlerMatrix (mmUpperMatrix k₁ km₁ k₂ e₀ s₀) :=
  fun i j hij ↦ by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · change 0 ≤ k₁ * s₀ + km₁; positivity
  · change 0 ≤ k₁ * e₀; exact mul_nonneg hk₁ he₀
  · exact absurd rfl hij

end LinearMatrices

/-! ### 4. Physical Domain, Positive Invariance, and Global Well-Posedness -/

section DomainAndWellPosedness

/-- Physically relevant phase-space domain
`D = { (s, c) | s ≥ 0, 0 ≤ c ≤ e₀, s + c ≤ s₀ }` from Lemma `\ref{estlem}`(a). -/
def mmDomain (e₀ s₀ : ℝ) : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ e₀ ∧ x 0 + x 1 ≤ s₀}

/-- Defining equality for `Papers.arxiv_2403_05507.mmDomain`. -/
theorem mmDomain_def (e₀ s₀ : ℝ) :
    mmDomain e₀ s₀ = {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ e₀ ∧ x 0 + x 1 ≤ s₀} := rfl

/-- Membership characterization for `Papers.arxiv_2403_05507.mmDomain`. -/
@[simp, grind =]
theorem mem_mmDomain_iff {e₀ s₀ : ℝ} {x : Fin 2 → ℝ} :
    x ∈ mmDomain e₀ s₀ ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ e₀ ∧ x 0 + x 1 ≤ s₀ := Iff.rfl

/-- `mmDomain e₀ s₀` is convex. -/
theorem convex_mmDomain (e₀ s₀ : ℝ) : Convex ℝ (mmDomain e₀ s₀) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_mmDomain_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_, ?_⟩
  · calc a * x 1 + b * y 1 ≤ a * e₀ + b * e₀ :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.2.1 hb)
      _ = e₀ := by linear_combination e₀ * hab
  · calc a * x 0 + b * y 0 + (a * x 1 + b * y 1) = a * (x 0 + x 1) + b * (y 0 + y 1) := by ring
      _ ≤ a * s₀ + b * s₀ :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2.2 hb)
      _ = s₀ := by linear_combination s₀ * hab

/-- `mmDomain e₀ s₀` is closed in `Fin 2 → ℝ`. -/
theorem isClosed_mmDomain (e₀ s₀ : ℝ) : IsClosed (mmDomain e₀ s₀) := by
  have heq : mmDomain e₀ s₀ =
      ((fun x : Fin 2 → ℝ ↦ x 0) ⁻¹' Ici 0) ∩
      ((fun x : Fin 2 → ℝ ↦ x 1) ⁻¹' Icc 0 e₀) ∩
      ((fun x : Fin 2 → ℝ ↦ x 0 + x 1) ⁻¹' Iic s₀) := by
    ext x; simp [mem_mmDomain_iff, and_assoc]
  rw [heq]
  exact ((isClosed_Ici.preimage (continuous_apply 0)).inter
    (isClosed_Icc.preimage (continuous_apply 1))).inter
    (isClosed_Iic.preimage ((continuous_apply 0).add (continuous_apply 1)))

/-- `mmDomain e₀ s₀` is compact in `Fin 2 → ℝ`. -/
theorem isCompact_mmDomain (e₀ s₀ : ℝ) : IsCompact (mmDomain e₀ s₀) := by
  refine isCompact_of_isClosed_isBounded (isClosed_mmDomain e₀ s₀) ?_
  refine isBounded_iff_forall_norm_le.mpr ⟨max 0 (max e₀ s₀), fun x hx ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (le_max_left _ _)]
  intro i; fin_cases i
  · change |x 0| ≤ max 0 (max e₀ s₀)
    rw [abs_of_nonneg hx.1]
    exact le_trans (by linarith [hx.2.1, hx.2.2.2]) (le_trans (le_max_right _ _) (le_max_right _ _))
  · change |x 1| ≤ max 0 (max e₀ s₀)
    rw [abs_of_nonneg hx.2.1]
    exact le_trans hx.2.2.1 (le_trans (le_max_left _ _) (le_max_right _ _))

/-- The typical initial point `![s₀, 0]` belongs to `mmDomain e₀ s₀` when `0 ≤ e₀` and `0 ≤ s₀`. -/
theorem init_mem_mmDomain {e₀ s₀ : ℝ} (he₀ : 0 ≤ e₀) (hs₀ : 0 ≤ s₀) :
    ![s₀, 0] ∈ mmDomain e₀ s₀ := ⟨hs₀, le_rfl, he₀, by simp⟩

private lemma hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le]
    rw [min_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq h_ev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
      continuous_abs.continuousAt.tendsto
    rw [abs_zero] at h0
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ (h0.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]; exact abs_nonneg h
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin hmin (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev

private lemma hasDerivAt_sq_max_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h_ev : (fun s : ℝ ↦ (max s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; simp [max_eq_right hs.le]
    rw [max_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
      continuous_abs.continuousAt.tendsto
    rw [abs_zero] at h0
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ (h0.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, max_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmax : |max h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [max_eq_right h0, abs_zero]; exact abs_nonneg h
      · rw [max_eq_left h0]
    calc |h|⁻¹ * (|max h 0| * |max h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmax hmax (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have h_ev : (fun s : ℝ ↦ (max s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [max_eq_left hs.le]
    rw [max_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq h_ev

private lemma nonneg_on_Icc_of_inward_finTwo {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {T : ℝ}
    {x : ℝ → (Fin 2 → ℝ)} (hf_lip : LocallyLipschitz f)
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt x (f (x t)) t)
    (hx0 : 0 ≤ x 0 0 ∧ 0 ≤ x 0 1)
    (h_in0 : ∀ c : ℝ, 0 ≤ c → 0 ≤ f ![0, c] 0)
    (h_in1 : ∀ s : ℝ, 0 ≤ s → 0 ≤ f ![s, 0] 1) :
    ∀ t ∈ Icc 0 T, 0 ≤ x t 0 ∧ 0 ≤ x t 1 := by
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hx_cont).isBounded.subset_closedBall
    (0 : Fin 2 → ℝ)
  let R₀ : ℝ := max R 0
  have hx_mem : ∀ t ∈ Icc 0 T, x t ∈ Metric.closedBall (0 : Fin 2 → ℝ) R₀ := fun t ht ↦
    Metric.closedBall_subset_closedBall (le_max_left R 0) (hR (mem_image_of_mem x ht))
  obtain ⟨L, hL⟩ := hf_lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Fin 2 → ℝ) R₀)
  let E : ℝ → ℝ := fun t ↦ (min (x t 0) 0) ^ 2 + (min (x t 1) 0) ^ 2
  have hE_cont : ContinuousOn E (Icc 0 T) := by
    have h0 : ContinuousOn (fun t ↦ x t 0) (Icc 0 T) :=
      (continuous_apply 0).comp_continuousOn hx_cont
    have h1 : ContinuousOn (fun t ↦ x t 1) (Icc 0 T) :=
      (continuous_apply 1).comp_continuousOn hx_cont
    fun_prop
  have hE_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt E (2 * (min (x t 0) 0 * f (x t) 0 + min (x t 1) 0 * f (x t) 1)) t := by
    intro t ht
    have hd0 := (hasDerivAt_sq_min_zero (x t 0)).comp t (hasDerivAt_pi.mp (hx_deriv t ht) 0)
    have hd1 := (hasDerivAt_sq_min_zero (x t 1)).comp t (hasDerivAt_pi.mp (hx_deriv t ht) 1)
    exact (hd0.add hd1).congr_deriv (by ring)
  have hE_a : E 0 = 0 := by
    simp [E, min_eq_right hx0.1, min_eq_right hx0.2]
  have hE_ineq : ∀ t ∈ Ioo 0 T, deriv E t ≤ (4 * (L : ℝ)) * E t := by
    intro t ht; rw [(hE_deriv t ht).deriv]
    let y : Fin 2 → ℝ := ![max (x t 0) 0, max (x t 1) 0]
    have hy_mem : y ∈ Metric.closedBall (0 : Fin 2 → ℝ) R₀ := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
      intro i
      have hi_mem := hx_mem t (Ioo_subset_Icc_self ht)
      rw [Metric.mem_closedBall, dist_zero_right] at hi_mem
      fin_cases i
      · change |max (x t 0) 0| ≤ R₀
        rw [abs_of_nonneg (le_max_right _ _)]
        rcases le_total (x t 0) 0 with h | h
        · rw [max_eq_right h]; exact le_max_right R 0
        · rw [max_eq_left h]
          exact calc x t 0 ≤ |x t 0| := le_abs_self _
            _ = ‖x t 0‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖x t‖ := norm_le_pi_norm _ 0
            _ ≤ R₀ := hi_mem
      · change |max (x t 1) 0| ≤ R₀
        rw [abs_of_nonneg (le_max_right _ _)]
        rcases le_total (x t 1) 0 with h | h
        · rw [max_eq_right h]; exact le_max_right R 0
        · rw [max_eq_left h]
          exact calc x t 1 ≤ |x t 1| := le_abs_self _
            _ = ‖x t 1‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖x t‖ := norm_le_pi_norm _ 1
            _ ≤ R₀ := hi_mem
    have hnorm_xy : ‖x t - y‖ ≤ Real.sqrt (E t) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      have hdiff_i : (x t - y) i = min (x t i) 0 := by
        fin_cases i
        · change x t 0 - max (x t 0) 0 = min (x t 0) 0
          rcases le_total (x t 0) 0 with h | h
          · rw [max_eq_right h, min_eq_left h, sub_zero]
          · rw [max_eq_left h, min_eq_right h, sub_self]
        · change x t 1 - max (x t 1) 0 = min (x t 1) 0
          rcases le_total (x t 1) 0 with h | h
          · rw [max_eq_right h, min_eq_left h, sub_zero]
          · rw [max_eq_left h, min_eq_right h, sub_self]
      rw [hdiff_i, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      fin_cases i
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    have hlip_xy : ‖f (x t) - f y‖ ≤ (L : ℝ) * Real.sqrt (E t) := by
      have h1 := hL.dist_le_mul (x t) (hx_mem t (Ioo_subset_Icc_self ht)) y hy_mem
      rw [dist_eq_norm, dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hnorm_xy L.coe_nonneg)
    have hterm0 : min (x t 0) 0 * f (x t) 0 ≤ (L : ℝ) * E t := by
      have hbd : min (x t 0) 0 * f y 0 ≤ 0 := by
        rcases lt_or_ge (x t 0) 0 with h | h
        · have hy0 : y = ![0, max (x t 1) 0] := by
            ext k; fin_cases k <;> simp [y, max_eq_right h.le]
          rw [hy0]
          exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (h_in0 _ (le_max_right _ _))
        · rw [min_eq_right h, zero_mul]
      have ha1 : |min (x t 0) 0| ≤ Real.sqrt (E t) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      have ha2 : |f (x t) 0 - f y 0| ≤ (L : ℝ) * Real.sqrt (E t) := by
        simpa [Pi.sub_apply, Real.norm_eq_abs] using
          (norm_le_pi_norm (f (x t) - f y) 0).trans hlip_xy
      calc min (x t 0) 0 * f (x t) 0
        _ ≤ min (x t 0) 0 * (f (x t) 0 - f y 0) := by linarith
        _ ≤ |min (x t 0) 0| * |f (x t) 0 - f y 0| := (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ Real.sqrt (E t) * ((L : ℝ) * Real.sqrt (E t)) :=
            mul_le_mul ha1 ha2 (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = (L : ℝ) * (Real.sqrt (E t) * Real.sqrt (E t)) := by ring
        _ = (L : ℝ) * E t := by
            rw [Real.mul_self_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hterm1 : min (x t 1) 0 * f (x t) 1 ≤ (L : ℝ) * E t := by
      have hbd : min (x t 1) 0 * f y 1 ≤ 0 := by
        rcases lt_or_ge (x t 1) 0 with h | h
        · have hy1 : y = ![max (x t 0) 0, 0] := by
            ext k; fin_cases k <;> simp [y, max_eq_right h.le]
          rw [hy1]
          exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (h_in1 _ (le_max_right _ _))
        · rw [min_eq_right h, zero_mul]
      have ha1 : |min (x t 1) 0| ≤ Real.sqrt (E t) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
      have ha2 : |f (x t) 1 - f y 1| ≤ (L : ℝ) * Real.sqrt (E t) := by
        simpa [Pi.sub_apply, Real.norm_eq_abs] using
          (norm_le_pi_norm (f (x t) - f y) 1).trans hlip_xy
      calc min (x t 1) 0 * f (x t) 1
        _ ≤ min (x t 1) 0 * (f (x t) 1 - f y 1) := by linarith
        _ ≤ |min (x t 1) 0| * |f (x t) 1 - f y 1| := (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ Real.sqrt (E t) * ((L : ℝ) * Real.sqrt (E t)) :=
            mul_le_mul ha1 ha2 (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = (L : ℝ) * (Real.sqrt (E t) * Real.sqrt (E t)) := by ring
        _ = (L : ℝ) * E t := by
            rw [Real.mul_self_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    linarith
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun t ht ↦ (hE_deriv t ht).differentiableAt) hE_a
    (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hE_ineq
  intro t ht
  have hEt := hE_zero ht
  dsimp only [E] at hEt
  constructor
  · exact min_eq_right_iff.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (min (x t 1) 0)]))
  · exact min_eq_right_iff.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (min (x t 0) 0)]))

private lemma le_upper_and_sum_le_of_nonneg (e₀ s₀ : ℝ) {T : ℝ} {x : ℝ → (Fin 2 → ℝ)} {k₂ : ℝ}
    (hk₂ : 0 ≤ k₂) (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_nn : ∀ t ∈ Icc 0 T, 0 ≤ x t 0 ∧ 0 ≤ x t 1)
    (hx0_e : x 0 1 ≤ e₀) (hx0_s : x 0 0 + x 0 1 ≤ s₀)
    (hc_deriv : ∀ t ∈ Ioo 0 T, ∃ c' : ℝ,
      HasDerivAt (fun r ↦ x r 1) c' t ∧ (e₀ < x t 1 → c' ≤ 0))
    (hsum_deriv : ∀ t ∈ Ioo 0 T, ∃ sum' : ℝ,
      HasDerivAt (fun r ↦ x r 0 + x r 1) sum' t ∧ sum' ≤ -k₂ * x t 1) :
    ∀ t ∈ Icc 0 T, x t 1 ≤ e₀ ∧ x t 0 + x t 1 ≤ s₀ := by
  let F : ℝ → ℝ := fun t ↦ (max (x t 1 - e₀) 0) ^ 2
  have h1_cont : ContinuousOn (fun t ↦ x t 1) (Icc 0 T) :=
    (continuous_apply 1).comp_continuousOn hx_cont
  have h0_cont : ContinuousOn (fun t ↦ x t 0) (Icc 0 T) :=
    (continuous_apply 0).comp_continuousOn hx_cont
  have hF_cont : ContinuousOn F (Icc 0 T) := by
    have hsub : ContinuousOn (fun t ↦ x t 1 - e₀) (Icc 0 T) := h1_cont.sub continuousOn_const
    fun_prop
  have hF_anti : AntitoneOn F (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hF_cont
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      obtain ⟨c', hc', _⟩ := hc_deriv t ht
      exact ((hasDerivAt_sq_max_zero (x t 1 - e₀)).comp t
        (hc'.sub_const e₀)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      obtain ⟨c', hc', hneg⟩ := hc_deriv t ht
      have hF' := (hasDerivAt_sq_max_zero (x t 1 - e₀)).comp t (hc'.sub_const e₀)
      change HasDerivAt F (2 * max (x t 1 - e₀) 0 * c') t at hF'
      rw [hF'.deriv]
      rcases le_or_gt (x t 1) e₀ with hle | hgt
      · simp [max_eq_right (sub_nonpos.mpr hle)]
      · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg two_pos.le (le_max_right _ _)) (hneg hgt)
  have hF0 : F 0 = 0 := by simp [F, max_eq_right (sub_nonpos.mpr hx0_e)]
  have hsum_anti : AntitoneOn (fun t ↦ x t 0 + x t 1) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) (h0_cont.add h1_cont)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        obtain ⟨s', hs', _⟩ := hsum_deriv t ht
        exact hs'.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        obtain ⟨s', hs', hle⟩ := hsum_deriv t ht
        rw [hs'.deriv]
        have hx1_nn : 0 ≤ x t 1 := (hx_nn t (Ioo_subset_Icc_self ht)).2
        exact hle.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk₂) hx1_nn))
  intro t ht
  have hFt_le : F t ≤ F 0 := hF_anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  rw [hF0] at hFt_le
  have hFt0 : (max (x t 1 - e₀) 0) ^ 2 = 0 := le_antisymm hFt_le (sq_nonneg _)
  have hx1_le : x t 1 ≤ e₀ := sub_nonpos.mp (max_eq_right_iff.mp (sq_eq_zero_iff.mp hFt0))
  have hst_le : x t 0 + x t 1 ≤ x 0 0 + x 0 1 :=
    hsum_anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  exact ⟨hx1_le, hst_le.trans hx0_s⟩

/-- **Positive invariance of `mmDomain e₀ s₀` for `mmField`** on any `[0, T]`. -/
theorem mmDomain_invariant_of_local {k₁ km₁ k₂ e₀ s₀ T : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (he₀ : 0 ≤ e₀)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ mmDomain e₀ s₀) {x : ℝ → (Fin 2 → ℝ)}
    (hx : IsLocalForwardODESol (mmField k₁ km₁ k₂ e₀) univ x₀ T x) :
    ∀ t ∈ Icc 0 T, x t ∈ mmDomain e₀ s₀ := by
  have hx_cont : ContinuousOn x (Icc 0 T) := hx.continuousOn
  have hx_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt x (mmField k₁ km₁ k₂ e₀ (x t)) t :=
    fun t ht ↦ hx.hasDerivAt ht
  have hx_nn := nonneg_on_Icc_of_inward_finTwo (locallyLipschitz_mmField k₁ km₁ k₂ e₀) hx_cont
    hx_deriv (by rw [hx.apply_zero]; exact ⟨hx₀.1, hx₀.2.1⟩)
    (fun c hc ↦ by simpa [mmField_apply_zero] using mul_nonneg hkm₁ hc)
    (fun s hs ↦ by simpa [mmField_apply_one] using mul_nonneg (mul_nonneg hk₁ he₀) hs)
  have hx_up := le_upper_and_sum_le_of_nonneg e₀ s₀ hk₂ hx_cont hx_nn
    (by rw [hx.apply_zero]; exact hx₀.2.2.1) (by rw [hx.apply_zero]; exact hx₀.2.2.2)
    (fun t ht ↦ ⟨mmField k₁ km₁ k₂ e₀ (x t) 1, hasDerivAt_pi.mp (hx_deriv t ht) 1, fun hgt ↦ by
      simp only [mmField_apply_one]
      have hx0_nn := (hx_nn t (Ioo_subset_Icc_self ht)).1
      nlinarith [mul_nonneg hk₁ hx0_nn, mul_nonneg (add_nonneg hkm₁ hk₂) (he₀.trans hgt.le)]⟩)
    (fun t ht ↦ ⟨mmField k₁ km₁ k₂ e₀ (x t) 0 + mmField k₁ km₁ k₂ e₀ (x t) 1,
      (hasDerivAt_pi.mp (hx_deriv t ht) 0).add (hasDerivAt_pi.mp (hx_deriv t ht) 1), by
      simp only [mmField_apply_zero, mmField_apply_one]; linarith⟩)
  exact fun t ht ↦ ⟨(hx_nn t ht).1, (hx_nn t ht).2, (hx_up t ht).1, (hx_up t ht).2⟩

/-- **Global existence and uniqueness for `\eqref{eqmmirrev}`**: for nonnegative rate constants
`k₁, km₁, k₂, e₀` and any initial point `x₀ ∈ mmDomain e₀ s₀`, there exists a unique global forward
solution `x : ℝ → Fin 2 → ℝ` on `[0, ∞)` staying in `mmDomain e₀ s₀`. -/
theorem existsUnique_mmIrrevSol {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (he₀ : 0 ≤ e₀)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ mmDomain e₀ s₀) :
    ∃ x : ℝ → (Fin 2 → ℝ),
      IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ x₀ x ∧
      (∀ t ∈ Ici 0, x t ∈ mmDomain e₀ s₀) ∧
      ∀ y : ℝ → (Fin 2 → ℝ), IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ x₀ y →
        EqOn y x (Ici 0) := by
  obtain ⟨x, hx_sol, hx_mem, hx_uniq⟩ := existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitz_mmField k₁ km₁ k₂ e₀).locallyLipschitzOn
    (isCompact_mmDomain e₀ s₀) (subset_univ _) hx₀
    fun T _ x hx t ht ↦ mmDomain_invariant_of_local hk₁ hkm₁ hk₂ he₀ hx₀ hx t ht
  exact ⟨x, hx_sol, hx_mem, hx_uniq⟩

/-- Canonical global forward solution of the irreversible Michaelis--Menten system
`\eqref{eqmmirrev}` starting at `x₀ ∈ mmDomain e₀ s₀`. -/
def mmIrrevSol (k₁ km₁ k₂ e₀ s₀ : ℝ)
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (he₀ : 0 ≤ e₀)
    (x₀ : Fin 2 → ℝ) (hx₀ : x₀ ∈ mmDomain e₀ s₀) : ℝ → (Fin 2 → ℝ) :=
  (existsUnique_mmIrrevSol hk₁ hkm₁ hk₂ he₀ hx₀).choose

/-- `Papers.arxiv_2403_05507.mmIrrevSol` is a global forward ODE solution on `[0, ∞)`. -/
theorem isGlobalForwardODESol_mmIrrevSol {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (he₀ : 0 ≤ e₀)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ mmDomain e₀ s₀) :
    IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ x₀
      (mmIrrevSol k₁ km₁ k₂ e₀ s₀ hk₁ hkm₁ hk₂ he₀ x₀ hx₀) :=
  (existsUnique_mmIrrevSol hk₁ hkm₁ hk₂ he₀ hx₀).choose_spec.1

/-- `Papers.arxiv_2403_05507.mmIrrevSol` remains in `mmDomain e₀ s₀` for all `t ≥ 0`. -/
theorem mmIrrevSol_mem_mmDomain {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (he₀ : 0 ≤ e₀)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ mmDomain e₀ s₀) {t : ℝ} (ht : 0 ≤ t) :
    mmIrrevSol k₁ km₁ k₂ e₀ s₀ hk₁ hkm₁ hk₂ he₀ x₀ hx₀ t ∈ mmDomain e₀ s₀ :=
  (existsUnique_mmIrrevSol hk₁ hkm₁ hk₂ he₀ hx₀).choose_spec.2.1 t ht

/-- Uniqueness of `Papers.arxiv_2403_05507.mmIrrevSol` among all global forward solutions on
`[0, ∞)`. -/
theorem eqOn_mmIrrevSol {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (he₀ : 0 ≤ e₀)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ mmDomain e₀ s₀) {y : ℝ → (Fin 2 → ℝ)}
    (hy : IsGlobalForwardODESol (mmField k₁ km₁ k₂ e₀) univ x₀ y) :
    EqOn y (mmIrrevSol k₁ km₁ k₂ e₀ s₀ hk₁ hkm₁ hk₂ he₀ x₀ hx₀) (Ici 0) :=
  (existsUnique_mmIrrevSol hk₁ hkm₁ hk₂ he₀ hx₀).choose_spec.2.2 y hy

/-- Global existence and uniqueness on `[0, ∞)` for any linear ODE `y' = A *ᵥ y` on `Fin 2 → ℝ`. -/
theorem existsUnique_matrixMulVecSol (A : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : Fin 2 → ℝ) :
    ∃ y : ℝ → (Fin 2 → ℝ),
      ContinuousOn y (Ici 0) ∧ y 0 = x₀ ∧ (∀ t : ℝ, HasDerivAt y (A *ᵥ y t) t) ∧
      ∀ z : ℝ → (Fin 2 → ℝ), ContinuousOn z (Ici 0) → z 0 = x₀ →
        (∀ t ∈ Ioi (0 : ℝ), HasDerivAt z (A *ᵥ z t) t) → EqOn z y (Ici 0) := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (Matrix.mulVecLin A).toContinuousLinearMap
  let y : ℝ → (Fin 2 → ℝ) := fun t ↦ NormedSpace.exp (t • L) x₀
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (A *ᵥ y t) t := fun t ↦ by
    have hd := (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t x₀)
    simpa only [y, L, ContinuousLinearMap.apply_apply, mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      map_zero, add_zero] using hd
  have hy_cont : ContinuousOn y (Ici 0) :=
    fun t _ ↦ (hy_deriv t).continuousAt.continuousWithinAt
  have hy0 : y 0 = x₀ := by simp [y]
  refine ⟨y, hy_cont, hy0, hy_deriv, fun z hz_cont hz0 hz_deriv t ht ↦ ?_⟩
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := fun s ↦ z s - y s)
    (f' := fun s ↦ A *ᵥ z s - A *ᵥ y s) (t₀ := 0) (δ := 0) (K := ‖L‖) (ε := 0) ⟨le_rfl, ht⟩
    ((hz_cont.sub hy_cont).mono Icc_subset_Ici_self)
    (fun s hs ↦ (hz_deriv s hs.1).sub (hy_deriv s)) (by simp [hz0, hy0])
    (fun s _ ↦ by
      rw [add_zero]
      change ‖L (z s) - L (y s)‖ ≤ ‖L‖ * ‖z s - y s‖
      rw [← map_sub]
      exact L.le_opNorm (z s - y s))
    t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- Canonical global solution of `y' = A *ᵥ y` on `ℝ` with `y 0 = x₀`. -/
def matrixMulVecSol (A : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : Fin 2 → ℝ) :
    ℝ → (Fin 2 → ℝ) :=
  (existsUnique_matrixMulVecSol A x₀).choose

theorem continuousOn_matrixMulVecSol (A : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : Fin 2 → ℝ) :
    ContinuousOn (matrixMulVecSol A x₀) (Ici 0) :=
  (existsUnique_matrixMulVecSol A x₀).choose_spec.1

@[simp]
theorem matrixMulVecSol_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : Fin 2 → ℝ) :
    matrixMulVecSol A x₀ 0 = x₀ :=
  (existsUnique_matrixMulVecSol A x₀).choose_spec.2.1

theorem hasDerivAt_matrixMulVecSol (A : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (matrixMulVecSol A x₀) (A *ᵥ matrixMulVecSol A x₀ t) t :=
  (existsUnique_matrixMulVecSol A x₀).choose_spec.2.2.1 t

theorem eqOn_matrixMulVecSol {A : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : Fin 2 → ℝ} {z : ℝ → (Fin 2 → ℝ)}
    (hz_cont : ContinuousOn z (Ici 0)) (hz0 : z 0 = x₀)
    (hz_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt z (A *ᵥ z t) t) :
    EqOn z (matrixMulVecSol A x₀) (Ici 0) :=
  (existsUnique_matrixMulVecSol A x₀).choose_spec.2.2.2 z hz_cont hz0 hz_deriv

/-- Helper lemma: forward invariance of `mmDomain e₀ s₀` for any `2 × 2` matrix `A` satisfying
nonnegative off-diagonal / inward boundary conditions on `mmDomain`. -/
theorem mmDomain_invariant_matrixMulVec {A : Matrix (Fin 2) (Fin 2) ℝ} {e₀ s₀ T : ℝ}
    (he₀ : 0 ≤ e₀) (hA01 : 0 ≤ A 0 1) (hA10 : 0 ≤ A 1 0)
    (h_top : ∀ s : ℝ, 0 ≤ s → s ≤ s₀ → A 1 0 * s + A 1 1 * e₀ ≤ 0)
    (h_sum : ∀ s c : ℝ, 0 ≤ s → 0 ≤ c → A 0 0 * s + A 0 1 * c + (A 1 0 * s + A 1 1 * c) ≤ 0)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ mmDomain e₀ s₀) {y : ℝ → (Fin 2 → ℝ)}
    (hy_cont : ContinuousOn y (Icc 0 T)) (hy0 : y 0 = x₀)
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (A *ᵥ y t) t) :
    ∀ t ∈ Icc 0 T, y t ∈ mmDomain e₀ s₀ := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (Matrix.mulVecLin A).toContinuousLinearMap
  have hL_lip : LocallyLipschitz (fun v : Fin 2 → ℝ ↦ A *ᵥ v) :=
    L.lipschitzWith.locallyLipschitz
  have hy_nn := nonneg_on_Icc_of_inward_finTwo hL_lip hy_cont hy_deriv
    (by rw [hy0]; exact ⟨hx₀.1, hx₀.2.1⟩)
    (fun c hc ↦ by
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_add] using mul_nonneg hA01 hc)
    (fun s hs ↦ by
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, add_zero] using mul_nonneg hA10 hs)
  have hsum_anti : AntitoneOn (fun t ↦ y t 0 + y t 1) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (((continuous_apply 0).comp_continuousOn hy_cont).add
        ((continuous_apply 1).comp_continuousOn hy_cont))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hd : HasDerivAt (fun r ↦ y r 0 + y r 1) ((A *ᵥ y t) 0 + (A *ᵥ y t) 1) t :=
          (hasDerivAt_pi.mp (hy_deriv t ht) 0).add (hasDerivAt_pi.mp (hy_deriv t ht) 1)
        exact hd.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hd : HasDerivAt (fun r ↦ y r 0 + y r 1) ((A *ᵥ y t) 0 + (A *ᵥ y t) 1) t :=
          (hasDerivAt_pi.mp (hy_deriv t ht) 0).add (hasDerivAt_pi.mp (hy_deriv t ht) 1)
        rw [hd.deriv]
        have hnn := hy_nn t (Ioo_subset_Icc_self ht)
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          h_sum (y t 0) (y t 1) hnn.1 hnn.2)
  have hy_sum_le : ∀ t ∈ Icc 0 T, y t 0 + y t 1 ≤ s₀ := fun t ht ↦ by
    have hle := hsum_anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    linarith [show y 0 0 + y 0 1 ≤ s₀ from by rw [hy0]; exact hx₀.2.2.2]
  let F : ℝ → ℝ := fun t ↦ (max (y t 1 - e₀) 0) ^ 2
  have hF_cont : ContinuousOn F (Icc 0 T) := by
    have h1 : ContinuousOn (fun t ↦ y t 1 - e₀) (Icc 0 T) :=
      ((continuous_apply 1).comp_continuousOn hy_cont).sub continuousOn_const
    fun_prop
  have hF_anti : AntitoneOn F (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hF_cont
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hd := (hasDerivAt_sq_max_zero (y t 1 - e₀)).comp t
          ((hasDerivAt_pi.mp (hy_deriv t ht) 1).sub_const e₀)
        exact hd.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hF' := (hasDerivAt_sq_max_zero (y t 1 - e₀)).comp t
          ((hasDerivAt_pi.mp (hy_deriv t ht) 1).sub_const e₀)
        change HasDerivAt F (2 * max (y t 1 - e₀) 0 * (A *ᵥ y t) 1) t at hF'
        rw [hF'.deriv]
        rcases le_or_gt (y t 1) e₀ with hle | hgt
        · simp [max_eq_right (sub_nonpos.mpr hle)]
        · have ht_icc := Ioo_subset_Icc_self ht
          have hnn := hy_nn t ht_icc
          have hsum := hy_sum_le t ht_icc
          have hy0_le : y t 0 ≤ s₀ := by linarith [hnn.2]
          have hA11_le : A 1 1 ≤ 0 := by
            have := h_sum 0 1 le_rfl zero_le_one
            linarith [hA01]
          have htop_val : (A *ᵥ y t) 1 ≤ 0 := by
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            have h1 := h_top (y t 0) hnn.1 hy0_le
            nlinarith [hgt.le]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg two_pos.le (le_max_right _ _)) htop_val)
  intro t ht
  have hFt : F t ≤ F 0 := hF_anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hF0 : F 0 = 0 := by simp [F, hy0, max_eq_right (sub_nonpos.mpr hx₀.2.2.1)]
  rw [hF0] at hFt
  have hFt0 : (max (y t 1 - e₀) 0) ^ 2 = 0 := le_antisymm hFt (sq_nonneg _)
  exact ⟨(hy_nn t ht).1, (hy_nn t ht).2,
    sub_nonpos.mp (max_eq_right_iff.mp (sq_eq_zero_iff.mp hFt0)), hy_sum_le t ht⟩

/-- Forward invariance of `mmDomain e₀ s₀` for `mmLowerMatrix`. -/
theorem mmLower_mem_mmDomain {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (he₀ : 0 ≤ e₀) (hs₀ : 0 ≤ s₀)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ mmDomain e₀ s₀) {t : ℝ} (ht : 0 ≤ t) :
    matrixMulVecSol (mmLowerMatrix k₁ km₁ k₂ e₀ s₀) x₀ t ∈ mmDomain e₀ s₀ :=
  mmDomain_invariant_matrixMulVec he₀ (by simp [hkm₁])
    (by simp only [mmLowerMatrix_apply_one_zero]; exact mul_nonneg hk₁ he₀)
    (fun s _ hss₀ ↦ by simp; nlinarith [mul_nonneg hk₁ he₀, mul_nonneg (add_nonneg hkm₁ hk₂) he₀])
    (fun s c _ hc ↦ by simp; nlinarith [mul_nonneg (add_nonneg (mul_nonneg hk₁ hs₀) hk₂) hc])
    hx₀ ((continuousOn_matrixMulVecSol _ _).mono Icc_subset_Ici_self)
    (matrixMulVecSol_zero _ _) (fun r _ ↦ hasDerivAt_matrixMulVecSol _ _ r) t ⟨ht, le_rfl⟩

/-- Forward invariance of `mmDomain e₀ s₀` for `mmLinMatrix` when `s₀ ≤ K` (in particular
`s₀ < K`). -/
theorem mmLin_mem_mmDomain {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (he₀ : 0 ≤ e₀)
    (hs₀_le : s₀ ≤ vanSlykeCullenConst k₁ k₂)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ mmDomain e₀ s₀) {t : ℝ} (ht : 0 ≤ t) :
    matrixMulVecSol (mmLinMatrix k₁ km₁ k₂ e₀) x₀ t ∈ mmDomain e₀ s₀ := by
  have hk₁s₀ : k₁ * s₀ ≤ k₂ := by
    rw [vanSlykeCullenConst_def, le_div_iff₀ hk₁] at hs₀_le; linarith
  exact mmDomain_invariant_matrixMulVec he₀ (by simp [hkm₁])
    (by simp only [mmLinMatrix_apply_one_zero]; exact mul_nonneg hk₁.le he₀)
    (fun s _ hss₀ ↦ by simp; nlinarith [mul_nonneg hk₁.le he₀, mul_nonneg hkm₁ he₀])
    (fun s c _ hc ↦ by simp; nlinarith)
    hx₀ ((continuousOn_matrixMulVecSol _ _).mono Icc_subset_Ici_self)
    (matrixMulVecSol_zero _ _) (fun r _ ↦ hasDerivAt_matrixMulVecSol _ _ r) t ⟨ht, le_rfl⟩

/-- Forward invariance of `mmDomain e₀ s₀` for `mmUpperMatrix` when `s₀ ≤ K` (in particular
`s₀ < K`). -/
theorem mmUpper_mem_mmDomain {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (he₀ : 0 ≤ e₀) (hs₀ : 0 ≤ s₀)
    (hs₀_le : s₀ ≤ vanSlykeCullenConst k₁ k₂)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ mmDomain e₀ s₀) {t : ℝ} (ht : 0 ≤ t) :
    matrixMulVecSol (mmUpperMatrix k₁ km₁ k₂ e₀ s₀) x₀ t ∈ mmDomain e₀ s₀ := by
  have hk₁s₀ : k₁ * s₀ ≤ k₂ := by
    rw [vanSlykeCullenConst_def, le_div_iff₀ hk₁] at hs₀_le; linarith
  exact mmDomain_invariant_matrixMulVec he₀
    (by simp only [mmUpperMatrix_apply_zero_one]; positivity)
    (by simp only [mmUpperMatrix_apply_one_zero]; exact mul_nonneg hk₁.le he₀)
    (fun s _ hss₀ ↦ by simp; nlinarith [mul_nonneg hk₁.le he₀, mul_nonneg hkm₁ he₀])
    (fun s c _ hc ↦ by simp; nlinarith)
    hx₀ ((continuousOn_matrixMulVecSol _ _).mono Icc_subset_Ici_self)
    (matrixMulVecSol_zero _ _) (fun r _ ↦ hasDerivAt_matrixMulVecSol _ _ r) t ⟨ht, le_rfl⟩

end DomainAndWellPosedness

end Papers.arxiv_2403_05507

end
