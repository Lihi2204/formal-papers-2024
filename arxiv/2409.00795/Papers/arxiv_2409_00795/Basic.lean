/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adithya Rajnarayanan, Manoj Kumar,
   Abdessamad Tridane, "Analysis of a mathematical model for malaria using data-driven
   approach", arXiv:2409.00795 (v2), https://arxiv.org/abs/2409.00795. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Five-Compartment SIR–SI Malaria Model and Basic Reproduction Number

This module formalizes the five-compartment human SIR / mosquito SI ordinary differential
equation system, its population-normalized form, the basic reproduction number `R₀`, total
population balance identities, and the Fréchet derivative (Jacobian matrix) of the vector field.

## Main declarations

* `Papers.«arxiv-2409.00795».basicReproductionNumber`: the basic reproduction number
  `R₀ = (β_h * β_m * Γ_h * Γ_m) / (μ_h * μ_m ^ 2 * (μ_h + γ_h))`.
* `Papers.«arxiv-2409.00795».sirSiField`: the unnormalized five-compartment vector field on
  `Fin 5 → ℝ` for `(S_h, I_h, R_h, S_m, I_m)`.
* `Papers.«arxiv-2409.00795».normSirSiField`: the population-normalized five-compartment vector
  field parameterized by mosquito-to-human population ratio `m`.
* `Papers.«arxiv-2409.00795».scaleCompartments`: scaling map `(s_h, i_h, r_h, s_m, i_m) ↦
  (N_h * s_h, N_h * i_h, N_h * r_h, N_m * s_m, N_m * i_m)` conjugating `normSirSiField` to
  `sirSiField` when `m = N_m / N_h`.
* `Papers.«arxiv-2409.00795».sirSiJacobian`: the `5 × 5` Jacobian matrix of `sirSiField` at any
  state `x : Fin 5 → ℝ`.
* `Papers.«arxiv-2409.00795».hasFDerivAt_sirSiField`: Fréchet differentiability of `sirSiField`
  at every `x : Fin 5 → ℝ` with derivative
  `LinearMap.toContinuousLinearMap (sirSiJacobian ... x).mulVecLin`.

## Source correspondence

- Source: `new1.tex` (`arXiv:2409.00795v2`), Section 2:
  - System `(2.1)` (`new1.tex:135-141`): `sirSiField`.
  - Basic reproduction number (`new1.tex:202`): `basicReproductionNumber`.
  - Normalized system `(2.2)` (`new1.tex:216-222`): `normSirSiField`,
    `sirSiField_scaleCompartments`.
-/

public section

namespace Papers.arxiv_2409_00795

/-- Basic reproduction number `R₀ = (β_h * β_m * Γ_h * Γ_m) / (μ_h * μ_m ^ 2 * (μ_h + γ_h))`
of the five-compartment SIR–SI malaria transmission model. -/
noncomputable def basicReproductionNumber (Γ_h β_h μ_h γ_h Γ_m β_m μ_m : ℝ) : ℝ :=
  β_h * β_m * Γ_h * Γ_m / (μ_h * μ_m ^ 2 * (μ_h + γ_h))

/-- Definitional unfolding of `basicReproductionNumber`. -/
theorem basicReproductionNumber_def (Γ_h β_h μ_h γ_h Γ_m β_m μ_m : ℝ) :
    basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m =
      β_h * β_m * Γ_h * Γ_m / (μ_h * μ_m ^ 2 * (μ_h + γ_h)) := by
  rw [basicReproductionNumber]

/-- Positivity of `basicReproductionNumber` when all epidemiological rates are positive. -/
theorem basicReproductionNumber_pos {Γ_h β_h μ_h γ_h Γ_m β_m μ_m : ℝ}
    (hΓh : 0 < Γ_h) (hβh : 0 < β_h) (hμh : 0 < μ_h) (hγh : 0 < γ_h)
    (hΓm : 0 < Γ_m) (hβm : 0 < β_m) (hμm : 0 < μ_m) :
    0 < basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m := by
  rw [basicReproductionNumber_def]
  positivity

/-- Nonnegativity of `basicReproductionNumber` when all epidemiological rates are nonnegative. -/
theorem basicReproductionNumber_nonneg {Γ_h β_h μ_h γ_h Γ_m β_m : ℝ} (μ_m : ℝ)
    (hΓh : 0 ≤ Γ_h) (hβh : 0 ≤ β_h) (hμh : 0 ≤ μ_h) (hγh : 0 ≤ γ_h)
    (hΓm : 0 ≤ Γ_m) (hβm : 0 ≤ β_m) :
    0 ≤ basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m := by
  rw [basicReproductionNumber_def]
  positivity

/-- Equivalence `R₀ < 1 ↔ β_h * β_m * Γ_h * Γ_m < μ_h * μ_m ^ 2 * (μ_h + γ_h)` for positive
mortality and recovery rates. -/
theorem basicReproductionNumber_lt_one_iff {Γ_h β_h μ_h γ_h Γ_m β_m μ_m : ℝ}
    (hμh : 0 < μ_h) (hγh : 0 < γ_h) (hμm : 0 < μ_m) :
    basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m < 1 ↔
      β_h * β_m * Γ_h * Γ_m < μ_h * μ_m ^ 2 * (μ_h + γ_h) := by
  rw [basicReproductionNumber_def, div_lt_one (by positivity)]

/-- Equivalence `1 < R₀ ↔ μ_h * μ_m ^ 2 * (μ_h + γ_h) < β_h * β_m * Γ_h * Γ_m` for positive
mortality and recovery rates. -/
theorem basicReproductionNumber_gt_one_iff {Γ_h β_h μ_h γ_h Γ_m β_m μ_m : ℝ}
    (hμh : 0 < μ_h) (hγh : 0 < γ_h) (hμm : 0 < μ_m) :
    1 < basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m ↔
      μ_h * μ_m ^ 2 * (μ_h + γ_h) < β_h * β_m * Γ_h * Γ_m := by
  rw [basicReproductionNumber_def, one_lt_div (by positivity)]

/-- Unnormalized five-compartment SIR–SI malaria vector field on `Fin 5 → ℝ`, where
`x = (S_h, I_h, R_h, S_m, I_m)`. -/
noncomputable def sirSiField (Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ) (x : Fin 5 → ℝ) :
    Fin 5 → ℝ :=
  ![Γ_h * N_h - β_h * x 0 * x 4 / N_h - μ_h * x 0,
    β_h * x 0 * x 4 / N_h - (γ_h + μ_h) * x 1,
    γ_h * x 1 - μ_h * x 2,
    Γ_m * N_m - β_m * x 3 * x 1 / N_m - μ_m * x 3,
    β_m * x 3 * x 1 / N_m - μ_m * x 4]

/-- Definitional unfolding of `sirSiField`. -/
theorem sirSiField_def (Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ) (x : Fin 5 → ℝ) :
    sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m x =
      ![Γ_h * N_h - β_h * x 0 * x 4 / N_h - μ_h * x 0,
        β_h * x 0 * x 4 / N_h - (γ_h + μ_h) * x 1,
        γ_h * x 1 - μ_h * x 2,
        Γ_m * N_m - β_m * x 3 * x 1 / N_m - μ_m * x 3,
        β_m * x 3 * x 1 / N_m - μ_m * x 4] := by
  rw [sirSiField]

/-- Evaluation of `sirSiField` at compartment `0` (`S_h`). -/
@[simp]
theorem sirSiField_zero (Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ) (x : Fin 5 → ℝ) :
    sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m x 0 =
      Γ_h * N_h - β_h * x 0 * x 4 / N_h - μ_h * x 0 := by
  rw [sirSiField]; rfl

/-- Evaluation of `sirSiField` at compartment `1` (`I_h`). -/
@[simp]
theorem sirSiField_one (Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ) (x : Fin 5 → ℝ) :
    sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m x 1 =
      β_h * x 0 * x 4 / N_h - (γ_h + μ_h) * x 1 := by
  rw [sirSiField]; rfl

/-- Evaluation of `sirSiField` at compartment `2` (`R_h`). -/
@[simp]
theorem sirSiField_two (Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ) (x : Fin 5 → ℝ) :
    sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m x 2 =
      γ_h * x 1 - μ_h * x 2 := by
  rw [sirSiField]; rfl

/-- Evaluation of `sirSiField` at compartment `3` (`S_m`). -/
@[simp]
theorem sirSiField_three (Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ) (x : Fin 5 → ℝ) :
    sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m x 3 =
      Γ_m * N_m - β_m * x 3 * x 1 / N_m - μ_m * x 3 := by
  rw [sirSiField]; rfl

/-- Evaluation of `sirSiField` at compartment `4` (`I_m`). -/
@[simp]
theorem sirSiField_four (Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ) (x : Fin 5 → ℝ) :
    sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m x 4 =
      β_m * x 3 * x 1 / N_m - μ_m * x 4 := by
  rw [sirSiField]; rfl

/-- Total human compartment drift `d(S_h + I_h + R_h)/dt = Γ_h * N_h - μ_h * (S_h + I_h + R_h)`. -/
theorem sirSiField_human_total (Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ) (x : Fin 5 → ℝ) :
    sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m x 0 +
      sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m x 1 +
      sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m x 2 =
      Γ_h * N_h - μ_h * (x 0 + x 1 + x 2) := by
  simp only [sirSiField_zero, sirSiField_one, sirSiField_two]
  ring

/-- Total mosquito compartment drift `d(S_m + I_m)/dt = Γ_m * N_m - μ_m * (S_m + I_m)`. -/
theorem sirSiField_mosquito_total (Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ) (x : Fin 5 → ℝ) :
    sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m x 3 +
      sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m x 4 =
      Γ_m * N_m - μ_m * (x 3 + x 4) := by
  simp only [sirSiField_three, sirSiField_four]
  ring

/-- Population-normalized five-compartment SIR–SI malaria vector field parameterized by
mosquito-to-human population ratio `m`. -/
noncomputable def normSirSiField (Γ_h β_h μ_h γ_h Γ_m β_m μ_m m : ℝ) (y : Fin 5 → ℝ) :
    Fin 5 → ℝ :=
  ![Γ_h - m * β_h * y 0 * y 4 - μ_h * y 0,
    m * β_h * y 0 * y 4 - (γ_h + μ_h) * y 1,
    γ_h * y 1 - μ_h * y 2,
    Γ_m - β_m * y 3 * y 1 / m - μ_m * y 3,
    β_m * y 3 * y 1 / m - μ_m * y 4]

/-- Evaluation of `normSirSiField` at compartment `0`. -/
@[simp]
theorem normSirSiField_zero (Γ_h β_h μ_h γ_h Γ_m β_m μ_m m : ℝ) (y : Fin 5 → ℝ) :
    normSirSiField Γ_h β_h μ_h γ_h Γ_m β_m μ_m m y 0 =
      Γ_h - m * β_h * y 0 * y 4 - μ_h * y 0 := by
  rw [normSirSiField]; rfl

/-- Evaluation of `normSirSiField` at compartment `1`. -/
@[simp]
theorem normSirSiField_one (Γ_h β_h μ_h γ_h Γ_m β_m μ_m m : ℝ) (y : Fin 5 → ℝ) :
    normSirSiField Γ_h β_h μ_h γ_h Γ_m β_m μ_m m y 1 =
      m * β_h * y 0 * y 4 - (γ_h + μ_h) * y 1 := by
  rw [normSirSiField]; rfl

/-- Evaluation of `normSirSiField` at compartment `2`. -/
@[simp]
theorem normSirSiField_two (Γ_h β_h μ_h γ_h Γ_m β_m μ_m m : ℝ) (y : Fin 5 → ℝ) :
    normSirSiField Γ_h β_h μ_h γ_h Γ_m β_m μ_m m y 2 =
      γ_h * y 1 - μ_h * y 2 := by
  rw [normSirSiField]; rfl

/-- Evaluation of `normSirSiField` at compartment `3`. -/
@[simp]
theorem normSirSiField_three (Γ_h β_h μ_h γ_h Γ_m β_m μ_m m : ℝ) (y : Fin 5 → ℝ) :
    normSirSiField Γ_h β_h μ_h γ_h Γ_m β_m μ_m m y 3 =
      Γ_m - β_m * y 3 * y 1 / m - μ_m * y 3 := by
  rw [normSirSiField]; rfl

/-- Evaluation of `normSirSiField` at compartment `4`. -/
@[simp]
theorem normSirSiField_four (Γ_h β_h μ_h γ_h Γ_m β_m μ_m m : ℝ) (y : Fin 5 → ℝ) :
    normSirSiField Γ_h β_h μ_h γ_h Γ_m β_m μ_m m y 4 =
      β_m * y 3 * y 1 / m - μ_m * y 4 := by
  rw [normSirSiField]; rfl

/-- Diagonal compartment scaling map `(s_h, i_h, r_h, s_m, i_m) ↦
(N_h * s_h, N_h * i_h, N_h * r_h, N_m * s_m, N_m * i_m)` relating normalized and unnormalized
compartments. -/
def scaleCompartments (N_h N_m : ℝ) (y : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![N_h * y 0, N_h * y 1, N_h * y 2, N_m * y 3, N_m * y 4]

/-- Evaluation of `scaleCompartments` at each index. -/
@[simp]
theorem scaleCompartments_apply (N_h N_m : ℝ) (y : Fin 5 → ℝ) (i : Fin 5) :
    scaleCompartments N_h N_m y i =
      (![N_h * y 0, N_h * y 1, N_h * y 2, N_m * y 3, N_m * y 4] : Fin 5 → ℝ) i := by
  rw [scaleCompartments]

/-- Conjugacy between `normSirSiField` with `m = N_m / N_h` and `sirSiField` under
`scaleCompartments N_h N_m`. -/
theorem sirSiField_scaleCompartments {Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ}
    (hNh : N_h ≠ 0) (hNm : N_m ≠ 0) (y : Fin 5 → ℝ) :
    sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m (scaleCompartments N_h N_m y) =
      scaleCompartments N_h N_m (normSirSiField Γ_h β_h μ_h γ_h Γ_m β_m μ_m (N_m / N_h) y) := by
  ext i
  fin_cases i <;> simp <;> field_simp [hNh, hNm]

/-- Exact `5 × 5` Jacobian matrix of `sirSiField` at an arbitrary state `x : Fin 5 → ℝ`. -/
noncomputable def sirSiJacobian (N_h β_h μ_h γ_h β_m μ_m N_m : ℝ) (x : Fin 5 → ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(β_h * x 4 / N_h + μ_h)
    | 0, 4 => -(β_h * x 0 / N_h)
    | 1, 0 => β_h * x 4 / N_h
    | 1, 1 => -(γ_h + μ_h)
    | 1, 4 => β_h * x 0 / N_h
    | 2, 1 => γ_h
    | 2, 2 => -μ_h
    | 3, 1 => -(β_m * x 3 / N_m)
    | 3, 3 => -(β_m * x 1 / N_m + μ_m)
    | 4, 1 => β_m * x 3 / N_m
    | 4, 3 => β_m * x 1 / N_m
    | 4, 4 => -μ_m
    | _, _ => 0

/-- Entrywise evaluation of `sirSiJacobian`. -/
@[simp]
theorem sirSiJacobian_apply (N_h β_h μ_h γ_h β_m μ_m N_m : ℝ) (x : Fin 5 → ℝ) (i j : Fin 5) :
    sirSiJacobian N_h β_h μ_h γ_h β_m μ_m N_m x i j =
      match i, j with
      | 0, 0 => -(β_h * x 4 / N_h + μ_h)
      | 0, 4 => -(β_h * x 0 / N_h)
      | 1, 0 => β_h * x 4 / N_h
      | 1, 1 => -(γ_h + μ_h)
      | 1, 4 => β_h * x 0 / N_h
      | 2, 1 => γ_h
      | 2, 2 => -μ_h
      | 3, 1 => -(β_m * x 3 / N_m)
      | 3, 3 => -(β_m * x 1 / N_m + μ_m)
      | 4, 1 => β_m * x 3 / N_m
      | 4, 3 => β_m * x 1 / N_m
      | 4, 4 => -μ_m
      | _, _ => 0 := by
  rw [sirSiJacobian]; rfl

private lemma hasFDerivAt_coord (x : Fin 5 → ℝ) (k : Fin 5) :
    HasFDerivAt (fun z : Fin 5 → ℝ ↦ z k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k).hasFDerivAt

private lemma hasFDerivAt_prod_coords (c : ℝ) (x : Fin 5 → ℝ) (j k : Fin 5) :
    HasFDerivAt (fun z : Fin 5 → ℝ ↦ c * z j * z k)
      ((c * x k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) j +
        (c * x j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k) x := by
  have h1 : HasFDerivAt (fun z : Fin 5 → ℝ ↦ c * z j)
      (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) j) x :=
    (hasFDerivAt_coord x j).const_mul c
  have h2 := h1.mul (hasFDerivAt_coord x k)
  convert h2 using 1
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private noncomputable def sirSiRowDeriv (N_h β_h μ_h γ_h β_m μ_m N_m : ℝ) (x : Fin 5 → ℝ) :
    Fin 5 → ((Fin 5 → ℝ) →L[ℝ] ℝ)
  | 0 => -(β_h * x 4 / N_h + μ_h) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0 -
      (β_h * x 0 / N_h) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 4
  | 1 => (β_h * x 4 / N_h) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0 -
      (γ_h + μ_h) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 1 +
      (β_h * x 0 / N_h) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 4
  | 2 => γ_h • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 1 -
      μ_h • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2
  | 3 => -(β_m * x 3 / N_m) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 1 -
      (β_m * x 1 / N_m + μ_m) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 3
  | 4 => (β_m * x 3 / N_m) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 1 +
      (β_m * x 1 / N_m) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 3 -
      μ_m • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 4

/-- Fréchet differentiability of `sirSiField` at every state `x : Fin 5 → ℝ` with derivative
given by the `5 × 5` matrix `sirSiJacobian`. -/
theorem hasFDerivAt_sirSiField (Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ) (x : Fin 5 → ℝ) :
    HasFDerivAt (sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m)
      (LinearMap.toContinuousLinearMap
        (sirSiJacobian N_h β_h μ_h γ_h β_m μ_m N_m x).mulVecLin) x := by
  have hlin : LinearMap.toContinuousLinearMap
      (sirSiJacobian N_h β_h μ_h γ_h β_m μ_m N_m x).mulVecLin =
      ContinuousLinearMap.pi (sirSiRowDeriv N_h β_h μ_h γ_h β_m μ_m N_m x) := by
    ext v i
    fin_cases i <;>
      simp [sirSiRowDeriv, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring
  rw [hlin]
  change HasFDerivAt (fun z i ↦ sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m z i)
    (ContinuousLinearMap.pi (sirSiRowDeriv N_h β_h μ_h γ_h β_m μ_m N_m x)) x
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i
  · have h := ((hasFDerivAt_const (Γ_h * N_h) x).sub
        (hasFDerivAt_prod_coords (β_h / N_h) x 0 4)).sub
      ((hasFDerivAt_coord x 0).const_mul μ_h)
    convert h using 1
    · ext z; rw [sirSiField_def]; dsimp; ring
    · ext v
      dsimp [sirSiRowDeriv]
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        zero_apply, smul_eq_mul]
      ring
  · have h := (hasFDerivAt_prod_coords (β_h / N_h) x 0 4).sub
      ((hasFDerivAt_coord x 1).const_mul (γ_h + μ_h))
    convert h using 1
    · ext z; rw [sirSiField_def]; dsimp; ring
    · ext v
      dsimp [sirSiRowDeriv]
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
  · have h := ((hasFDerivAt_coord x 1).const_mul γ_h).sub ((hasFDerivAt_coord x 2).const_mul μ_h)
    convert h using 1
    · ext z; rw [sirSiField_def]; rfl
    · rfl
  · have h := ((hasFDerivAt_const (Γ_m * N_m) x).sub
        (hasFDerivAt_prod_coords (β_m / N_m) x 3 1)).sub
      ((hasFDerivAt_coord x 3).const_mul μ_m)
    convert h using 1
    · ext z; rw [sirSiField_def]; dsimp; ring
    · ext v
      dsimp [sirSiRowDeriv]
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        zero_apply, smul_eq_mul]
      ring
  · have h := (hasFDerivAt_prod_coords (β_m / N_m) x 3 1).sub
      ((hasFDerivAt_coord x 4).const_mul μ_m)
    convert h using 1
    · ext z; rw [sirSiField_def]; dsimp; ring
    · ext v
      dsimp [sirSiRowDeriv]
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring

end Papers.arxiv_2409_00795
