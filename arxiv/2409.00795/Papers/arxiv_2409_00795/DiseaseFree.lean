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

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2409_00795.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disease-Free Steady State Analysis (Theorem 2.1)

This module formalizes Subsection 2.1 of the paper: the disease-free equilibrium (DFE) of the
five-compartment SIR–SI malaria model, its Jacobian matrices in both population-normalized and
unnormalized coordinates, the explicit factorization of the DFE characteristic polynomial,
Hurwitz stability of the DFE Jacobian when `R₀ < 1`, and local exponential asymptotic stability
of trajectories of the nonlinear SIR–SI ODE system near the DFE.

## Main declarations

* `Papers.«arxiv-2409.00795».normDfeState`: normalized disease-free equilibrium
  `(Γ_h / μ_h, 0, 0, Γ_m / μ_m, 0)`.
* `Papers.«arxiv-2409.00795».dfeState`: unnormalized disease-free equilibrium
  `(Γ_h * N_h / μ_h, 0, 0, Γ_m * N_m / μ_m, 0)`.
* `Papers.«arxiv-2409.00795».normDfeJacobian`: `5 × 5` Jacobian matrix of the normalized system
  at `normDfeState`.
* `Papers.«arxiv-2409.00795».dfeJacobian`: `5 × 5` Jacobian matrix of the unnormalized system at
  `dfeState`.
* `Papers.«arxiv-2409.00795».aeval_charpoly_dfeJacobian`: exact characteristic polynomial
  factorization `(z + μ_h) ^ 2 * (z + μ_m) * ((z + μ_m) * (z + μ_h + γ_h) -
  (β_h * β_m * Γ_h * Γ_m) / (μ_m * μ_h))`.
* `Papers.«arxiv-2409.00795».dfeJacobian_isHurwitzStable_iff_R0_lt_one`: exact spectral criterion
  `dfeJacobian.IsHurwitzStable ↔ R₀ < 1` for positive epidemiological parameters.
* `Papers.«arxiv-2409.00795».dfe_locally_stable_of_R0_lt_one`: Theorem 2.1 — local exponential
  asymptotic stability of the disease-free equilibrium of `(2.1)` when `R₀ < 1`.

## Source correspondence

- Source: `new1.tex` (`arXiv:2409.00795v2`), Subsection 2.1:
  - Disease-free steady state (`new1.tex:209-213`): `normDfeState`, `dfeState`,
    `sirSiField_dfeState`.
  - DFE Jacobian matrix (`new1.tex:233-240`): `normDfeJacobian`, `dfeJacobian`.
  - DFE characteristic polynomial (`new1.tex:244`): `aeval_charpoly_dfeJacobian`,
    `aeval_charpoly_normDfeJacobian`.
  - Theorem 2.1 (`new1.tex:204-206`): `dfeJacobian_isHurwitzStable_of_R0_lt_one`,
    `dfe_locally_stable_of_R0_lt_one`.
-/

public section

namespace Papers.arxiv_2409_00795

open Polynomial

/-- Population-normalized disease-free equilibrium `(Γ_h / μ_h, 0, 0, Γ_m / μ_m, 0)`. -/
noncomputable def normDfeState (Γ_h μ_h Γ_m μ_m : ℝ) : Fin 5 → ℝ :=
  ![Γ_h / μ_h, 0, 0, Γ_m / μ_m, 0]

/-- Unnormalized disease-free equilibrium `(Γ_h * N_h / μ_h, 0, 0, Γ_m * N_m / μ_m, 0)`. -/
noncomputable def dfeState (Γ_h N_h μ_h Γ_m μ_m N_m : ℝ) : Fin 5 → ℝ :=
  ![Γ_h * N_h / μ_h, 0, 0, Γ_m * N_m / μ_m, 0]

private lemma fin5_eq_of_entries {u v : Fin 5 → ℝ}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) (h4 : u 4 = v 4) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- Scaling `normDfeState` by `(N_h, N_m)` yields `dfeState`. -/
theorem scaleCompartments_normDfeState (Γ_h N_h μ_h Γ_m μ_m N_m : ℝ) :
    scaleCompartments N_h N_m (normDfeState Γ_h μ_h Γ_m μ_m) =
      dfeState Γ_h N_h μ_h Γ_m μ_m N_m := by
  refine fin5_eq_of_entries ?_ ?_ ?_ ?_ ?_ <;>
    simp only [scaleCompartments_apply, normDfeState, dfeState, Matrix.cons_val, mul_zero] <;> ring

/-- `dfeState` is an equilibrium of `sirSiField` whenever `N_h, μ_h, N_m, μ_m ≠ 0`. -/
theorem sirSiField_dfeState {Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ}
    (hNh : N_h ≠ 0) (hμh : μ_h ≠ 0) (hNm : N_m ≠ 0) (hμm : μ_m ≠ 0) :
    sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m (dfeState Γ_h N_h μ_h Γ_m μ_m N_m) = 0 := by
  refine fin5_eq_of_entries ?_ ?_ ?_ ?_ ?_
  · rw [dfeState, sirSiField_zero]; simp only [Matrix.cons_val, Pi.zero_apply]
    field_simp [hNh, hμh]; ring
  · rw [dfeState, sirSiField_one]; simp only [Matrix.cons_val, Pi.zero_apply]; ring
  · rw [dfeState, sirSiField_two]; simp only [Matrix.cons_val, Pi.zero_apply]; ring
  · rw [dfeState, sirSiField_three]; simp only [Matrix.cons_val, Pi.zero_apply]
    field_simp [hNm, hμm]; ring
  · rw [dfeState, sirSiField_four]; simp only [Matrix.cons_val, Pi.zero_apply]; ring

/-- `normDfeState` is an equilibrium of `normSirSiField` whenever `μ_h, m, μ_m ≠ 0`. -/
theorem normSirSiField_normDfeState {Γ_h β_h μ_h γ_h Γ_m β_m μ_m m : ℝ}
    (hμh : μ_h ≠ 0) (hm : m ≠ 0) (hμm : μ_m ≠ 0) :
    normSirSiField Γ_h β_h μ_h γ_h Γ_m β_m μ_m m (normDfeState Γ_h μ_h Γ_m μ_m) = 0 := by
  refine fin5_eq_of_entries ?_ ?_ ?_ ?_ ?_
  · rw [normDfeState, normSirSiField_zero]; simp only [Matrix.cons_val, Pi.zero_apply]
    field_simp [hμh]; ring
  · rw [normDfeState, normSirSiField_one]; simp only [Matrix.cons_val, Pi.zero_apply]; ring
  · rw [normDfeState, normSirSiField_two]; simp only [Matrix.cons_val, Pi.zero_apply]; ring
  · rw [normDfeState, normSirSiField_three]; simp only [Matrix.cons_val, Pi.zero_apply]
    field_simp [hm, hμm]; ring
  · rw [normDfeState, normSirSiField_four]; simp only [Matrix.cons_val, Pi.zero_apply]; ring

/-- Jacobian matrix of the normalized system `(2.2)` at the disease-free equilibrium. -/
noncomputable def normDfeJacobian (Γ_h β_h μ_h γ_h Γ_m β_m μ_m m : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -μ_h
    | 0, 4 => -(m * β_h * Γ_h / μ_h)
    | 1, 1 => -(γ_h + μ_h)
    | 1, 4 => m * β_h * Γ_h / μ_h
    | 2, 1 => γ_h
    | 2, 2 => -μ_h
    | 3, 1 => -(β_m * Γ_m / (m * μ_m))
    | 3, 3 => -μ_m
    | 4, 1 => β_m * Γ_m / (m * μ_m)
    | 4, 4 => -μ_m
    | _, _ => 0

/-- Jacobian matrix of the unnormalized system `(2.1)` at the disease-free equilibrium. -/
noncomputable def dfeJacobian (Γ_h β_h μ_h γ_h Γ_m β_m μ_m : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -μ_h
    | 0, 4 => -(β_h * Γ_h / μ_h)
    | 1, 1 => -(γ_h + μ_h)
    | 1, 4 => β_h * Γ_h / μ_h
    | 2, 1 => γ_h
    | 2, 2 => -μ_h
    | 3, 1 => -(β_m * Γ_m / μ_m)
    | 3, 3 => -μ_m
    | 4, 1 => β_m * Γ_m / μ_m
    | 4, 4 => -μ_m
    | _, _ => 0

/-- `sirSiJacobian` evaluated at `dfeState` equals `dfeJacobian` when `N_h, N_m ≠ 0`. -/
theorem sirSiJacobian_dfeState {Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ}
    (hNh : N_h ≠ 0) (hNm : N_m ≠ 0) :
    sirSiJacobian N_h β_h μ_h γ_h β_m μ_m N_m (dfeState Γ_h N_h μ_h Γ_m μ_m N_m) =
      dfeJacobian Γ_h β_h μ_h γ_h Γ_m β_m μ_m := by
  ext i j
  rw [sirSiJacobian_apply, dfeJacobian, dfeState, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    solve | rfl | field_simp [hNh, hNm] | (field_simp [hNh, hNm]; simp [hNh, hNm])

private def permDrop2 : Fin 4 ⊕ Fin 1 ≃ Fin 5 where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inl 2 => 3
    | Sum.inl 3 => 4
    | Sum.inr 0 => 2
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inr 0
    | 3 => Sum.inl 2
    | 4 => Sum.inl 3
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def permDfe4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 2
    | Sum.inr 0 => 1
    | Sum.inr 1 => 3
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inr 0
    | 2 => Sum.inl 1
    | 3 => Sum.inr 1
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma fin2_cases (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  fin_cases i
  · exact h0
  · exact h1

private lemma det_five_block_dfe (M : Matrix (Fin 5) (Fin 5) ℂ)
    (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) (h32 : M 3 2 = 0) (h42 : M 4 2 = 0)
    (h10 : M 1 0 = 0) (h13 : M 1 3 = 0) (h40 : M 4 0 = 0) (h43 : M 4 3 = 0) :
    M.det = (M.submatrix ![0, 3] ![0, 3]).det * (M.submatrix ![1, 4] ![1, 4]).det * M 2 2 := by
  let A4 : Matrix (Fin 4) (Fin 4) ℂ := M.submatrix ![0, 1, 3, 4] ![0, 1, 3, 4]
  let C1 : Matrix (Fin 1) (Fin 4) ℂ := M.submatrix ![2] ![0, 1, 3, 4]
  let D1 : Matrix (Fin 1) (Fin 1) ℂ := M.submatrix ![2] ![2]
  have h5 : Matrix.reindex permDrop2.symm permDrop2.symm M = Matrix.fromBlocks A4 0 C1 D1 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      dsimp only [Matrix.reindex_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        A4, C1, D1, permDrop2, Matrix.submatrix_apply, Matrix.cons_val, Equiv.symm_symm,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] <;>
      first | rfl | exact h02 | exact h12 | exact h32 | exact h42
  have hdet5 : M.det = A4.det * M 2 2 := by
    rw [← Matrix.det_reindex_self permDrop2.symm M, h5, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_eq_elem_of_subsingleton D1 0]
    rfl
  let B11 : Matrix (Fin 2) (Fin 2) ℂ := M.submatrix ![0, 3] ![0, 3]
  let B12 : Matrix (Fin 2) (Fin 2) ℂ := M.submatrix ![0, 3] ![1, 4]
  let B22 : Matrix (Fin 2) (Fin 2) ℂ := M.submatrix ![1, 4] ![1, 4]
  have h4 : Matrix.reindex permDfe4.symm permDfe4.symm A4 = Matrix.fromBlocks B11 B12 0 B22 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      revert i j <;> refine fin2_cases _ ?_ ?_ <;> refine fin2_cases _ ?_ ?_ <;>
      simp only [Matrix.reindex_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        A4, B11, B12, B22, permDfe4, Matrix.submatrix_apply, Matrix.cons_val, Equiv.symm_symm,
        Equiv.coe_fn_mk] <;>
      first | exact h10 | exact h13 | exact h40 | exact h43
  have hdet4 : A4.det = B11.det * B22.det := by
    rw [← Matrix.det_reindex_self permDfe4.symm A4, h4, Matrix.det_fromBlocks_zero₂₁]
  rw [hdet5, hdet4]

/-- Exact characteristic polynomial of `dfeJacobian` evaluated at `z : ℂ`:
`aeval z (dfeJacobian ...).charpoly = (z + μ_h)^2 * (z + μ_m) *
((z + μ_m) * (z + μ_h + γ_h) - (β_h * β_m * Γ_h * Γ_m) / (μ_m * μ_h))`. -/
theorem aeval_charpoly_dfeJacobian {Γ_h β_h μ_h γ_h Γ_m β_m μ_m : ℝ}
    (hμh : μ_h ≠ 0) (hμm : μ_m ≠ 0) (z : ℂ) :
    aeval z (dfeJacobian Γ_h β_h μ_h γ_h Γ_m β_m μ_m).charpoly =
      (z + (μ_h : ℂ)) ^ 2 * (z + (μ_m : ℂ)) *
        ((z + (μ_m : ℂ)) * (z + (μ_h : ℂ) + (γ_h : ℂ)) -
          ((β_h * β_m * Γ_h * Γ_m / (μ_m * μ_h) : ℝ) : ℂ)) := by
  have haeval : aeval z (dfeJacobian Γ_h β_h μ_h γ_h Γ_m β_m μ_m).charpoly =
      ((Matrix.scalar (Fin 5) z) -
        (dfeJacobian Γ_h β_h μ_h γ_h Γ_m β_m μ_m).map (algebraMap ℝ ℂ)).det := by
    rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  rw [haeval, det_five_block_dfe]
  · simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply, dfeJacobian,
      Matrix.of_apply, Matrix.cons_val, ↓reduceIte, Fin.reduceEq, Complex.coe_algebraMap]
    push_cast
    have hμhC : (μ_h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμh
    have hμmC : (μ_m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμm
    field_simp [hμhC, hμmC]
    ring
  all_goals simp [dfeJacobian]

/-- Exact characteristic polynomial of `normDfeJacobian` when `m ≠ 0` (matching `dfeJacobian`). -/
theorem aeval_charpoly_normDfeJacobian {Γ_h β_h μ_h γ_h Γ_m β_m μ_m m : ℝ}
    (hμh : μ_h ≠ 0) (hμm : μ_m ≠ 0) (hm : m ≠ 0) (z : ℂ) :
    aeval z (normDfeJacobian Γ_h β_h μ_h γ_h Γ_m β_m μ_m m).charpoly =
      (z + (μ_h : ℂ)) ^ 2 * (z + (μ_m : ℂ)) *
        ((z + (μ_m : ℂ)) * (z + (μ_h : ℂ) + (γ_h : ℂ)) -
          ((β_h * β_m * Γ_h * Γ_m / (μ_m * μ_h) : ℝ) : ℂ)) := by
  have haeval : aeval z (normDfeJacobian Γ_h β_h μ_h γ_h Γ_m β_m μ_m m).charpoly =
      ((Matrix.scalar (Fin 5) z) -
        (normDfeJacobian Γ_h β_h μ_h γ_h Γ_m β_m μ_m m).map (algebraMap ℝ ℂ)).det := by
    rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  rw [haeval, det_five_block_dfe]
  · simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply, normDfeJacobian,
      Matrix.of_apply, Matrix.cons_val, ↓reduceIte, Fin.reduceEq, Complex.coe_algebraMap]
    push_cast
    have hμhC : (μ_h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμh
    have hμmC : (μ_m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμm
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
    field_simp [hμhC, hμmC, hmC]
    ring
  all_goals simp [normDfeJacobian]

private lemma quadratic_roots_re_neg {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    {z : ℂ} (hz : z ^ 2 + (B : ℂ) * z + (C : ℂ) = 0) : z.re < 0 := by
  have hre : z.re ^ 2 - z.im ^ 2 + B * z.re + C = 0 := by
    have h := congr_arg Complex.re hz
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, zero_mul, sub_zero] at h
    linarith
  have him : (2 * z.re + B) * z.im = 0 := by
    have h := congr_arg Complex.im hz
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, add_zero] at h
    linarith
  rcases mul_eq_zero.mp him with hlin | him0
  · linarith
  · rw [him0] at hre
    nlinarith [sq_nonneg z.re]

/-- For positive epidemiological parameters, `dfeJacobian` is Hurwitz stable if and only if
`R₀ < 1`. -/
theorem dfeJacobian_isHurwitzStable_iff_R0_lt_one {Γ_h β_h μ_h γ_h Γ_m β_m μ_m : ℝ}
    (hΓh : 0 < Γ_h) (hβh : 0 < β_h) (hμh : 0 < μ_h) (hγh : 0 < γ_h)
    (hΓm : 0 < Γ_m) (hβm : 0 < β_m) (hμm : 0 < μ_m) :
    (dfeJacobian Γ_h β_h μ_h γ_h Γ_m β_m μ_m).IsHurwitzStable ↔
      basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m < 1 := by
  have hnum_pos : 0 < β_h * β_m * Γ_h * Γ_m := by positivity
  rw [Matrix.isHurwitzStable_iff]
  constructor
  · intro hhurw
    by_contra hnot
    push Not at hnot
    rw [basicReproductionNumber_def, le_div_iff₀ (by positivity)] at hnot
    let B : ℝ := μ_m + μ_h + γ_h
    let C : ℝ := μ_m * (μ_h + γ_h) - β_h * β_m * Γ_h * Γ_m / (μ_m * μ_h)
    have hC_le : C ≤ 0 := by
      dsimp [C]
      rw [sub_nonpos, le_div_iff₀ (by positivity)]
      nlinarith [hnum_pos]
    have hdisc : 0 ≤ B ^ 2 - 4 * C := by
      have : 0 ≤ B ^ 2 := sq_nonneg B
      linarith
    let r : ℝ := (-B + Real.sqrt (B ^ 2 - 4 * C)) / 2
    have hr_nonneg : 0 ≤ r := by
      dsimp [r]
      have hB0 : 0 ≤ B := by dsimp [B]; positivity
      have hsqB : Real.sqrt (B ^ 2) = B := Real.sqrt_sq hB0
      have hle : Real.sqrt (B ^ 2) ≤ Real.sqrt (B ^ 2 - 4 * C) :=
        Real.sqrt_le_sqrt (by linarith)
      linarith [hsqB, hle]
    have hroot : aeval (r : ℂ) (dfeJacobian Γ_h β_h μ_h γ_h Γ_m β_m μ_m).charpoly = 0 := by
      rw [aeval_charpoly_dfeJacobian hμh.ne' hμm.ne']
      suffices hq : ((r : ℂ) + (μ_m : ℂ)) * ((r : ℂ) + (μ_h : ℂ) + (γ_h : ℂ)) -
          ((β_h * β_m * Γ_h * Γ_m / (μ_m * μ_h) : ℝ) : ℂ) = 0 by
        rw [hq, mul_zero]
      have hreal : (r + μ_m) * (r + μ_h + γ_h) - β_h * β_m * Γ_h * Γ_m / (μ_m * μ_h) = 0 := by
        have hsq : Real.sqrt (B ^ 2 - 4 * C) ^ 2 = B ^ 2 - 4 * C := Real.sq_sqrt hdisc
        dsimp [r, B, C] at hsq ⊢
        linarith [show (r + μ_m) * (r + μ_h + γ_h) - β_h * β_m * Γ_h * Γ_m / (μ_m * μ_h) =
          r ^ 2 + B * r + C by dsimp [B, C]; ring,
          show r ^ 2 + B * r + C =
            (Real.sqrt (B ^ 2 - 4 * C) ^ 2 - (B ^ 2 - 4 * C)) / 4 by dsimp [r]; ring]
      exact_mod_cast hreal
    have hneg := hhurw (r : ℂ) hroot
    simp only [Complex.ofReal_re] at hneg
    linarith
  · intro hR0 z hz
    rw [aeval_charpoly_dfeJacobian hμh.ne' hμm.ne'] at hz
    rcases mul_eq_zero.mp hz with h1 | hquad
    · rcases mul_eq_zero.mp h1 with h2 | hm
      · have hlin : z + (μ_h : ℂ) = 0 := by simpa using h2
        have hre : z.re + μ_h = 0 := by
          simpa using congr_arg Complex.re hlin
        linarith
      · have hre : z.re + μ_m = 0 := by
          simpa using congr_arg Complex.re hm
        linarith
    · rw [basicReproductionNumber_lt_one_iff hμh hγh hμm] at hR0
      let B : ℝ := μ_m + μ_h + γ_h
      let C : ℝ := μ_m * (μ_h + γ_h) - β_h * β_m * Γ_h * Γ_m / (μ_m * μ_h)
      have hB : 0 < B := by dsimp [B]; linarith
      have hC : 0 < C := by
        dsimp [C]
        rw [sub_pos, div_lt_iff₀ (by positivity)]
        nlinarith
      refine quadratic_roots_re_neg hB hC ?_
      convert hquad using 1
      dsimp [B, C]
      push_cast
      ring

/-- **Theorem 2.1 (Hurwitz form)**: If `R₀ < 1` and all epidemiological parameters are positive,
then the disease-free Jacobian `dfeJacobian` is Hurwitz stable. -/
theorem dfeJacobian_isHurwitzStable_of_R0_lt_one {Γ_h β_h μ_h γ_h Γ_m β_m μ_m : ℝ}
    (hΓh : 0 < Γ_h) (hβh : 0 < β_h) (hμh : 0 < μ_h) (hγh : 0 < γ_h)
    (hΓm : 0 < Γ_m) (hβm : 0 < β_m) (hμm : 0 < μ_m)
    (hR0 : basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m < 1) :
    (dfeJacobian Γ_h β_h μ_h γ_h Γ_m β_m μ_m).IsHurwitzStable :=
  (dfeJacobian_isHurwitzStable_iff_R0_lt_one hΓh hβh hμh hγh hΓm hβm hμm).mpr hR0

/-- **Theorem 2.1 (Local asymptotic stability of the disease-free equilibrium)**:
For positive epidemiological parameters, if `R₀ < 1`, then for every prescribed radius `r > 0`
there exist `δ ∈ (0, r)`, `K ≥ 1`, and `α > 0` such that every trajectory `x : ℝ → Fin 5 → ℝ` of
the five-compartment SIR–SI system `(2.1)` starting within `δ` of `dfeState` remains in the open
`r`-ball around `dfeState` and decays exponentially to `dfeState` for all `t ≥ 0`. -/
theorem dfe_locally_stable_of_R0_lt_one {Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m r : ℝ}
    (hΓh : 0 < Γ_h) (hNh : 0 < N_h) (hβh : 0 < β_h) (hμh : 0 < μ_h) (hγh : 0 < γ_h)
    (hΓm : 0 < Γ_m) (hβm : 0 < β_m) (hμm : 0 < μ_m) (hNm : 0 < N_m) (hr : 0 < r)
    (hR0 : basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m < 1) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 5 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m (x t))
            (Set.Ici 0) t) →
        ‖x 0 - dfeState Γ_h N_h μ_h Γ_m μ_m N_m‖ < δ →
        ∀ t ≥ (0 : ℝ),
          ‖x t - dfeState Γ_h N_h μ_h Γ_m μ_m N_m‖ < r ∧
            ‖x t - dfeState Γ_h N_h μ_h Γ_m μ_m N_m‖ ≤
              K * Real.exp (-α * t) * ‖x 0 - dfeState Γ_h N_h μ_h Γ_m μ_m N_m‖ := by
  have hf0 : sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m
      (dfeState Γ_h N_h μ_h Γ_m μ_m N_m) = 0 :=
    sirSiField_dfeState hNh.ne' hμh.ne' hNm.ne' hμm.ne'
  have hfderiv : HasFDerivAt (sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m)
      (LinearMap.toContinuousLinearMap (dfeJacobian Γ_h β_h μ_h γ_h Γ_m β_m μ_m).mulVecLin)
      (dfeState Γ_h N_h μ_h Γ_m μ_m N_m) := by
    rw [← sirSiJacobian_dfeState hNh.ne' hNm.ne']
    exact hasFDerivAt_sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m
      (dfeState Γ_h N_h μ_h Γ_m μ_m N_m)
  have hJ : (dfeJacobian Γ_h β_h μ_h γ_h Γ_m β_m μ_m).IsHurwitzStable :=
    dfeJacobian_isHurwitzStable_of_R0_lt_one hΓh hβh hμh hγh hΓm hβm hμm hR0
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr hf0 hfderiv hJ

end Papers.arxiv_2409_00795
