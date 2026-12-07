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
# Endemic Steady State Analysis and Cubic Routh–Hurwitz Criterion (Lemma 2.3 & Theorem 2.2)

This module formalizes Subsection 2.2 of the paper: the unique positive endemic equilibrium
`(S_h*, I_h*, R_h*, S_m*, I_m*)` when `R₀ > 1`, the factorization of the `5 × 5` Jacobian
characteristic polynomial into two stable linear factors and a cubic polynomial, the cubic
Routh–Hurwitz criterion (Lemma 2.3), automatic satisfaction of the Routh–Hurwitz inequalities
at the endemic equilibrium when `R₀ > 1`, local exponential asymptotic stability of trajectories
of the nonlinear SIR–SI ODE system near the endemic equilibrium (Theorem 2.2), and concrete
parameter witnesses (including the benchmark parameter set from Table 5 of the paper).

## Main declarations

* `Papers.«arxiv-2409.00795».endemicState`: the endemic equilibrium
  `(S_h*, I_h*, R_h*, S_m*, I_m*)`.
* `Papers.«arxiv-2409.00795».endemicState_pos`: strict positivity of all five endemic compartments
  when `R₀ > 1` and all parameters are positive.
* `Papers.«arxiv-2409.00795».sirSiField_endemicState`: verification that `sirSiField` vanishes at
  `endemicState`.
* `Papers.«arxiv-2409.00795».endemicCubicB`, `endemicCubicC`, `endemicCubicD`: cubic coefficients
  of the characteristic polynomial of the Jacobian at any state `x`.
* `Papers.«arxiv-2409.00795».aeval_charpoly_sirSiJacobian`: exact factorization of the `5 × 5`
  Jacobian characteristic polynomial into `(z + μ_h) * (z + μ_m)` and the cubic factor.
* `Papers.«arxiv-2409.00795».cubic_routhHurwitz_iff`: Lemma 2.3 (repaired with `a > 0` hypothesis
  and full bidirectional equivalence).
* `Papers.«arxiv-2409.00795».cubic_routhHurwitz_neg_leading_counterexample`: counterexample to the
  necessity of `a > 0` when the sign of the leading cubic coefficient `a` is unrestricted.
* `Papers.«arxiv-2409.00795».endemicCubic_routhHurwitz_of_R0_gt_one`: automatic satisfaction of
  `b > 0`, `c > 0`, `d > 0`, and `b * c - d > 0` at `endemicState` whenever `R₀ > 1`.
* `Papers.«arxiv-2409.00795».endemic_locally_stable_of_R0_gt_one`: Theorem 2.2 — local exponential
  asymptotic stability of the endemic equilibrium of `(2.1)` when `R₀ > 1`.

## Source correspondence

- Source: `new1.tex` (`arXiv:2409.00795v2`), Subsection 2.2 &
  Section 3.1:
  - Endemic steady state (`new1.tex:291-295`): `endemicState`, `sirSiField_endemicState`.
  - Cubic coefficients (`new1.tex:276-280`): `endemicCubicB`, `endemicCubicC`, `endemicCubicD`.
  - Characteristic polynomial (`new1.tex:318`): `aeval_charpoly_sirSiJacobian`.
  - Lemma 2.3 (`new1.tex:321-324`): `cubic_routhHurwitz_iff`,
    `cubic_routhHurwitz_necessary_of_pos`, `cubic_routhHurwitz_sufficient_of_pos`.
  - Theorem 2.2 (`new1.tex:284-286`): `endemicJacobian_isHurwitzStable_of_R0_gt_one_routhHurwitz`,
    `endemicJacobian_isHurwitzStable_of_R0_gt_one`, `endemic_locally_stable_of_R0_gt_one`.
  - Benchmark parameter table (`new1.tex:872-878`, Table `pinn`): `endemic_benchmark_witness`.
-/

public section

namespace Papers.arxiv_2409_00795

open Polynomial

/-- Endemic equilibrium `(S_h*, I_h*, R_h*, S_m*, I_m*)` of the five-compartment SIR–SI system
`(2.1)`. -/
noncomputable def endemicState (Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ) : Fin 5 → ℝ :=
  let R0 := basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m
  let denomH := β_m * (μ_h * N_h + Γ_m * N_m * β_h / μ_m)
  let denomM := β_h * (μ_m * N_m + Γ_h * N_h * β_m / (γ_h + μ_h))
  ![N_h * (γ_h + μ_h) * (μ_m * N_m + Γ_h * N_h * β_m / (γ_h + μ_h)) / denomH,
    N_h * N_m * μ_m * μ_h * (R0 - 1) / denomH,
    N_h * N_m * μ_m * γ_h * (R0 - 1) / denomH,
    N_m * μ_m * (μ_h * N_h + Γ_m * N_m * β_h / μ_m) / denomM,
    N_h * N_m * μ_m * μ_h * (R0 - 1) / denomM]

/-- Evaluation of `endemicState` at compartment `0` (`S_h*`). -/
theorem endemicState_zero (Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ) :
    endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m 0 =
      N_h * (γ_h + μ_h) * (μ_m * N_m + Γ_h * N_h * β_m / (γ_h + μ_h)) /
        (β_m * (μ_h * N_h + Γ_m * N_m * β_h / μ_m)) := by
  rw [endemicState]; rfl

/-- Evaluation of `endemicState` at compartment `1` (`I_h*`). -/
theorem endemicState_one (Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ) :
    endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m 1 =
      N_h * N_m * μ_m * μ_h *
        (basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m - 1) /
        (β_m * (μ_h * N_h + Γ_m * N_m * β_h / μ_m)) := by
  rw [endemicState]; rfl

/-- Evaluation of `endemicState` at compartment `2` (`R_h*`). -/
theorem endemicState_two (Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ) :
    endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m 2 =
      N_h * N_m * μ_m * γ_h *
        (basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m - 1) /
        (β_m * (μ_h * N_h + Γ_m * N_m * β_h / μ_m)) := by
  rw [endemicState]; rfl

/-- Evaluation of `endemicState` at compartment `3` (`S_m*`). -/
theorem endemicState_three (Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ) :
    endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m 3 =
      N_m * μ_m * (μ_h * N_h + Γ_m * N_m * β_h / μ_m) /
        (β_h * (μ_m * N_m + Γ_h * N_h * β_m / (γ_h + μ_h))) := by
  rw [endemicState]; rfl

/-- Evaluation of `endemicState` at compartment `4` (`I_m*`). -/
theorem endemicState_four (Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ) :
    endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m 4 =
      N_h * N_m * μ_m * μ_h *
        (basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m - 1) /
        (β_h * (μ_m * N_m + Γ_h * N_h * β_m / (γ_h + μ_h))) := by
  rw [endemicState]; rfl

private lemma fin5_eq_of_entries_endemic {u v : Fin 5 → ℝ}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) (h4 : u 4 = v 4) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- Strict positivity of all five coordinates of `endemicState` when `R₀ > 1` and all
epidemiological parameters and population scales are positive. -/
theorem endemicState_pos {Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ}
    (hΓh : 0 < Γ_h) (hNh : 0 < N_h) (hβh : 0 < β_h) (hμh : 0 < μ_h) (hγh : 0 < γ_h)
    (hΓm : 0 < Γ_m) (hβm : 0 < β_m) (hμm : 0 < μ_m) (hNm : 0 < N_m)
    (hR0 : 1 < basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m) (i : Fin 5) :
    0 < endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m i := by
  have hR0_sub : 0 < basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m - 1 := sub_pos.mpr hR0
  fin_cases i
  · change 0 < endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m 0
    rw [endemicState_zero]; positivity
  · change 0 < endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m 1
    rw [endemicState_one]; positivity
  · change 0 < endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m 2
    rw [endemicState_two]; positivity
  · change 0 < endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m 3
    rw [endemicState_three]; positivity
  · change 0 < endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m 4
    rw [endemicState_four]; positivity

/-- `endemicState` is an equilibrium of `sirSiField` for all positive parameters. -/
theorem sirSiField_endemicState {Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ}
    (hΓh : 0 < Γ_h) (hNh : 0 < N_h) (hβh : 0 < β_h) (hμh : 0 < μ_h) (hγh : 0 < γ_h)
    (hΓm : 0 < Γ_m) (hβm : 0 < β_m) (hμm : 0 < μ_m) (hNm : 0 < N_m) :
    sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m
      (endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m) = 0 := by
  have hγμ : γ_h + μ_h ≠ 0 := by positivity
  have hμhγ : μ_h + γ_h ≠ 0 := by positivity
  have hdH : μ_h * N_h + Γ_m * N_m * β_h / μ_m ≠ 0 := by positivity
  have hdM : μ_m * N_m + Γ_h * N_h * β_m / (γ_h + μ_h) ≠ 0 := by positivity
  refine fin5_eq_of_entries_endemic ?_ ?_ ?_ ?_ ?_
  · simp only [sirSiField_zero, endemicState_zero, endemicState_four,
      basicReproductionNumber_def, Pi.zero_apply]
    field_simp [hNh.ne', hβh.ne', hμh.ne', hγμ, hμhγ, hβm.ne', hμm.ne', hNm.ne', hdH, hdM]
    ring
  · simp only [sirSiField_one, endemicState_zero, endemicState_one, endemicState_four,
      basicReproductionNumber_def, Pi.zero_apply]
    field_simp [hNh.ne', hβh.ne', hμh.ne', hγμ, hμhγ, hβm.ne', hμm.ne', hNm.ne', hdH, hdM]
    ring
  · simp only [sirSiField_two, endemicState_one, endemicState_two, Pi.zero_apply]
    field_simp [hμh.ne', hβm.ne', hdH]
    ring
  · simp only [sirSiField_three, endemicState_one, endemicState_three,
      basicReproductionNumber_def, Pi.zero_apply]
    field_simp [hNh.ne', hβh.ne', hμh.ne', hγμ, hμhγ, hβm.ne', hμm.ne', hNm.ne', hdH, hdM]
    ring
  · simp only [sirSiField_four, endemicState_one, endemicState_three, endemicState_four,
      basicReproductionNumber_def, Pi.zero_apply]
    field_simp [hNh.ne', hβh.ne', hμh.ne', hγμ, hμhγ, hβm.ne', hμm.ne', hNm.ne', hdH, hdM]
    ring

/-- Endemic equilibrium balance `β_h * S_h* * I_m* / N_h = (γ_h + μ_h) * I_h*`. -/
theorem endemic_force_of_infection_human {Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ}
    (hΓh : 0 < Γ_h) (hNh : 0 < N_h) (hβh : 0 < β_h) (hμh : 0 < μ_h) (hγh : 0 < γ_h)
    (hΓm : 0 < Γ_m) (hβm : 0 < β_m) (hμm : 0 < μ_m) (hNm : 0 < N_m) :
    let x := endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m
    β_h * x 0 * x 4 / N_h = (γ_h + μ_h) * x 1 := by
  have h1 := congr_fun (sirSiField_endemicState hΓh hNh hβh hμh hγh hΓm hβm hμm hNm) 1
  simp only [sirSiField_one, Pi.zero_apply, sub_eq_zero] at h1
  exact h1

/-- Endemic equilibrium balance `β_m * S_m* * I_h* / N_m = μ_m * I_m*`. -/
theorem endemic_force_of_infection_mosquito {Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ}
    (hΓh : 0 < Γ_h) (hNh : 0 < N_h) (hβh : 0 < β_h) (hμh : 0 < μ_h) (hγh : 0 < γ_h)
    (hΓm : 0 < Γ_m) (hβm : 0 < β_m) (hμm : 0 < μ_m) (hNm : 0 < N_m) :
    let x := endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m
    β_m * x 3 * x 1 / N_m = μ_m * x 4 := by
  have h4 := congr_fun (sirSiField_endemicState hΓh hNh hβh hμh hγh hΓm hβm hμm hNm) 4
  simp only [sirSiField_four, Pi.zero_apply, sub_eq_zero] at h4
  exact h4

/-- Key endemic equilibrium product identity
`β_m * β_h * S_m* * S_h* / (N_m * N_h) = μ_m * (γ_h + μ_h)`. -/
theorem endemic_product_identity {Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ}
    (hΓh : 0 < Γ_h) (hNh : 0 < N_h) (hβh : 0 < β_h) (hμh : 0 < μ_h) (hγh : 0 < γ_h)
    (hΓm : 0 < Γ_m) (hβm : 0 < β_m) (hμm : 0 < μ_m) (hNm : 0 < N_m) :
    let x := endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m
    β_m * β_h * x 3 * x 0 / (N_m * N_h) = μ_m * (γ_h + μ_h) := by
  have hγμ : γ_h + μ_h ≠ 0 := by positivity
  have hdH : μ_h * N_h + Γ_m * N_m * β_h / μ_m ≠ 0 := by positivity
  have hdM : μ_m * N_m + Γ_h * N_h * β_m / (γ_h + μ_h) ≠ 0 := by positivity
  dsimp only
  rw [endemicState_zero, endemicState_three]
  field_simp [hNh.ne', hβh.ne', hμh.ne', hγμ, hβm.ne', hμm.ne', hNm.ne', hdH, hdM]

/-- Quadratic coefficient `b` of the cubic factor of the Jacobian characteristic polynomial at
state `x : Fin 5 → ℝ`. -/
noncomputable def endemicCubicB (N_h β_h μ_h γ_h β_m μ_m N_m : ℝ) (x : Fin 5 → ℝ) : ℝ :=
  (μ_h + β_h * x 4 / N_h) + (γ_h + μ_h) + (μ_m + β_m * x 1 / N_m)

/-- Linear coefficient `c` of the cubic factor of the Jacobian characteristic polynomial at
state `x : Fin 5 → ℝ`. -/
noncomputable def endemicCubicC (N_h β_h μ_h γ_h β_m μ_m N_m : ℝ) (x : Fin 5 → ℝ) : ℝ :=
  (μ_h + β_h * x 4 / N_h) * (γ_h + μ_h) +
    (γ_h + μ_h) * (μ_m + β_m * x 1 / N_m) +
    (μ_m + β_m * x 1 / N_m) * (μ_h + β_h * x 4 / N_h) -
    β_m * β_h * x 3 * x 0 / (N_m * N_h)

/-- Constant coefficient `d` of the cubic factor of the Jacobian characteristic polynomial at
state `x : Fin 5 → ℝ`. -/
noncomputable def endemicCubicD (N_h β_h μ_h γ_h β_m μ_m N_m : ℝ) (x : Fin 5 → ℝ) : ℝ :=
  (μ_h + β_h * x 4 / N_h) *
    ((γ_h + μ_h) * (μ_m + β_m * x 1 / N_m) - β_m * β_h * x 3 * x 0 / (N_m * N_h)) +
    β_h ^ 2 * β_m * x 0 * x 4 * x 3 / (N_h ^ 2 * N_m)

private def permDrop2Endemic : Fin 4 ⊕ Fin 1 ≃ Fin 5 where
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

private def permBlock31 : Fin 3 ⊕ Fin 1 ≃ Fin 4 where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inl 2 => 2
    | Sum.inr 0 => 3
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inl 2
    | 3 => Sum.inr 0
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma fin1_cases (P : Fin 1 → Prop) (h0 : P 0) (i : Fin 1) : P i := by
  fin_cases i
  exact h0

private lemma fin3_cases (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma det_five_block_endemic (M : Matrix (Fin 5) (Fin 5) ℂ)
    (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) (h32 : M 3 2 = 0) (h42 : M 4 2 = 0)
    (h03 : M 0 3 = 0) (h13 : M 1 3 = 0) (h34 : M 3 4 = 0)
    (h40 : M 4 0 = 0) (h30 : M 3 0 = 0)
    (h3141 : M 4 1 + M 3 1 = 0) (h3343 : M 4 3 + M 3 3 = M 4 4) :
    M.det = (Matrix.of ![![M 0 0, M 0 1, -M 0 4], ![M 1 0, M 1 1, -M 1 4], ![0, M 3 1, M 3 3]] :
      Matrix (Fin 3) (Fin 3) ℂ).det * M 4 4 * M 2 2 := by
  let A4 : Matrix (Fin 4) (Fin 4) ℂ := M.submatrix ![0, 1, 3, 4] ![0, 1, 3, 4]
  let C1 : Matrix (Fin 1) (Fin 4) ℂ := M.submatrix ![2] ![0, 1, 3, 4]
  let D1 : Matrix (Fin 1) (Fin 1) ℂ := M.submatrix ![2] ![2]
  have h5 : Matrix.reindex permDrop2Endemic.symm permDrop2Endemic.symm M =
      Matrix.fromBlocks A4 0 C1 D1 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      dsimp only [Matrix.reindex_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        A4, C1, D1, permDrop2Endemic, Matrix.submatrix_apply, Matrix.cons_val, Equiv.symm_symm,
        Equiv.coe_fn_symm_mk] <;>
      first | rfl | exact h02 | exact h12 | exact h32 | exact h42
  have hdet5 : M.det = A4.det * M 2 2 := by
    rw [← Matrix.det_reindex_self permDrop2Endemic.symm M, h5, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_eq_elem_of_subsingleton D1 0]
    rfl
  let A4' : Matrix (Fin 4) (Fin 4) ℂ := A4.updateRow 3 (A4 3 + A4 2)
  have hdet4' : A4'.det = A4.det :=
    Matrix.det_updateRow_add_self A4 (by decide : (3 : Fin 4) ≠ 2)
  let A4'' : Matrix (Fin 4) (Fin 4) ℂ :=
    A4'.updateCol 2 fun k ↦ A4' k 2 + (-1 : ℂ) * A4' k 3
  have hdet4'' : A4''.det = A4'.det :=
    Matrix.det_updateCol_add_smul_self A4' (by decide : (2 : Fin 4) ≠ 3) (-1)
  let B11 : Matrix (Fin 3) (Fin 3) ℂ := A4''.submatrix ![0, 1, 2] ![0, 1, 2]
  let B12 : Matrix (Fin 3) (Fin 1) ℂ := A4''.submatrix ![0, 1, 2] ![3]
  let B22 : Matrix (Fin 1) (Fin 1) ℂ := A4''.submatrix ![3] ![3]
  have h4 : Matrix.reindex permBlock31.symm permBlock31.symm A4'' =
      Matrix.fromBlocks B11 B12 0 B22 := by
    have h02' : (0 : Fin 4) ≠ 2 := by decide
    have h12' : (1 : Fin 4) ≠ 2 := by decide
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      revert i j <;>
      (try refine fin3_cases _ ?_ ?_ ?_) <;> (try refine fin1_cases _ ?_) <;>
      (try refine fin3_cases _ ?_ ?_ ?_) <;> (try refine fin1_cases _ ?_) <;>
      simp only [Matrix.reindex_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        A4'', A4', A4, B11, B12, B22, permBlock31, Matrix.submatrix_apply, Matrix.cons_val,
        Equiv.symm_symm, Equiv.coe_fn_mk, Matrix.updateRow_apply, Matrix.updateCol_apply,
        Pi.add_apply, h02', h12', ↓reduceIte] <;>
      first | solve | linear_combination h40 + h30 | solve | linear_combination h3141 |
        solve | (rw [h34]; linear_combination h3343)
  have hdet4 : A4.det = B11.det * M 4 4 := by
    have h32' : (3 : Fin 4) ≠ 2 := by decide
    rw [← hdet4', ← hdet4'', ← Matrix.det_reindex_self permBlock31.symm A4'', h4,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_eq_elem_of_subsingleton B22 0]
    simp only [B22, A4'', A4', A4, Matrix.submatrix_apply, Matrix.cons_val,
      Matrix.updateRow_apply, Matrix.updateCol_apply, Pi.add_apply, h32', ↓reduceIte,
      h34, add_zero]
  have hB11 :
      B11 = Matrix.of ![![M 0 0, M 0 1, -M 0 4], ![M 1 0, M 1 1, -M 1 4], ![0, M 3 1, M 3 3]] := by
    have h02' : (0 : Fin 4) ≠ 2 := by decide
    have h12' : (1 : Fin 4) ≠ 2 := by decide
    have h03' : (0 : Fin 4) ≠ 3 := by decide
    have h13' : (1 : Fin 4) ≠ 3 := by decide
    have h23' : (2 : Fin 4) ≠ 3 := by decide
    ext i j
    revert i j
    refine fin3_cases _ ?_ ?_ ?_ <;> refine fin3_cases _ ?_ ?_ ?_ <;>
      simp only [B11, A4'', A4', A4, Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val,
        Matrix.updateRow_apply, Matrix.updateCol_apply, Pi.add_apply,
        h02', h12', h03', h13', h23', ↓reduceIte, h03, h13, h34, h30] <;>
      ring
  rw [hdet5, hdet4, hB11]

private lemma det_three_lit (a b c d e f g h i : ℂ) :
    (Matrix.of ![![a, b, c], ![d, e, f], ![g, h, i]] : Matrix (Fin 3) (Fin 3) ℂ).det =
      a * e * i + b * f * g + c * d * h - c * e * g - b * d * i - a * f * h := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]
  ring

/-- Exact factorization of the `5 × 5` Jacobian characteristic polynomial at any state
`x : Fin 5 → ℝ`:
`aeval z (sirSiJacobian ... x).charpoly = (z + μ_h) * (z + μ_m) * (z^3 + b z^2 + c z + d)`. -/
theorem aeval_charpoly_sirSiJacobian (N_h β_h μ_h γ_h β_m μ_m N_m : ℝ) (x : Fin 5 → ℝ) (z : ℂ) :
    aeval z (sirSiJacobian N_h β_h μ_h γ_h β_m μ_m N_m x).charpoly =
      (z + (μ_h : ℂ)) * (z + (μ_m : ℂ)) *
        (z ^ 3 + (endemicCubicB N_h β_h μ_h γ_h β_m μ_m N_m x : ℂ) * z ^ 2 +
          (endemicCubicC N_h β_h μ_h γ_h β_m μ_m N_m x : ℂ) * z +
          (endemicCubicD N_h β_h μ_h γ_h β_m μ_m N_m x : ℂ)) := by
  have haeval : aeval z (sirSiJacobian N_h β_h μ_h γ_h β_m μ_m N_m x).charpoly =
      ((Matrix.scalar (Fin 5) z) -
        (sirSiJacobian N_h β_h μ_h γ_h β_m μ_m N_m x).map (algebraMap ℝ ℂ)).det := by
    rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  rw [haeval, det_five_block_endemic]
  · rw [endemicCubicB, endemicCubicC, endemicCubicD, det_three_lit]
    simp only [Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Matrix.map_apply, sirSiJacobian_apply,
      ↓reduceIte, Complex.coe_algebraMap]
    push_cast
    ring
  all_goals
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
      sirSiJacobian_apply, ↓reduceIte, Fin.reduceEq, Complex.coe_algebraMap]
    push_cast
    ring

/-- **Lemma 2.3 (Cubic Routh–Hurwitz criterion under `0 < a`)**:
For a real cubic polynomial `a z^3 + b z^2 + c z + d` with `0 < a`, every complex root `z`
satisfies `z.re < 0` if and only if `0 < b`, `0 < c`, `0 < d`, and `a * d < b * c`. -/
theorem cubic_routhHurwitz_iff {a b c d : ℝ} (ha : 0 < a) :
    (∀ z : ℂ, (a : ℂ) * z ^ 3 + (b : ℂ) * z ^ 2 + (c : ℂ) * z + (d : ℂ) = 0 → z.re < 0) ↔
      0 < b ∧ 0 < c ∧ 0 < d ∧ a * d < b * c := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hroot_eq :
      (∀ z : ℂ, (a : ℂ) * z ^ 3 + (b : ℂ) * z ^ 2 + (c : ℂ) * z + (d : ℂ) = 0 → z.re < 0) ↔
        ∀ z : ℂ, z ^ 3 + ((b / a : ℝ) : ℂ) * z ^ 2 + ((c / a : ℝ) : ℂ) * z +
          ((d / a : ℝ) : ℂ) = 0 → z.re < 0 := by
    refine forall_congr' fun z ↦ imp_congr_left ?_
    push_cast
    constructor
    · intro h
      calc z ^ 3 + (b : ℂ) / (a : ℂ) * z ^ 2 + (c : ℂ) / (a : ℂ) * z + (d : ℂ) / (a : ℂ)
          = ((a : ℂ) * z ^ 3 + (b : ℂ) * z ^ 2 + (c : ℂ) * z + (d : ℂ)) / (a : ℂ) := by
            field_simp [haC]
        _ = 0 := by rw [h, zero_div]
    · intro h
      calc (a : ℂ) * z ^ 3 + (b : ℂ) * z ^ 2 + (c : ℂ) * z + (d : ℂ)
          = (a : ℂ) * (z ^ 3 + (b : ℂ) / (a : ℂ) * z ^ 2 + (c : ℂ) / (a : ℂ) * z +
              (d : ℂ) / (a : ℂ)) := by
            field_simp [haC]
        _ = 0 := by rw [h, mul_zero]
  rw [hroot_eq, Polynomial.forall_re_neg_of_cubic_iff]
  simp only [div_pos_iff_of_pos_right ha]
  refine and_congr_right fun hb ↦ and_congr_right fun hc ↦ and_congr_right fun _ ↦ ?_
  rw [div_mul_div_comm, div_lt_div_iff₀ ha (mul_pos ha ha)]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Necessity direction of Lemma 2.3 when `0 < a`. -/
theorem cubic_routhHurwitz_necessary_of_pos {a b c d : ℝ} (ha : 0 < a)
    (hroots : ∀ z : ℂ,
      (a : ℂ) * z ^ 3 + (b : ℂ) * z ^ 2 + (c : ℂ) * z + (d : ℂ) = 0 → z.re < 0) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < b * c - a * d := by
  obtain ⟨hb, hc, hd, hbc⟩ := (cubic_routhHurwitz_iff ha).mp hroots
  exact ⟨ha, hb, hc, hd, sub_pos.mpr hbc⟩

/-- Sufficiency direction of Lemma 2.3 when `0 < a`. -/
theorem cubic_routhHurwitz_sufficient_of_pos {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hbc : 0 < b * c - a * d) :
    ∀ z : ℂ, (a : ℂ) * z ^ 3 + (b : ℂ) * z ^ 2 + (c : ℂ) * z + (d : ℂ) = 0 → z.re < 0 :=
  (cubic_routhHurwitz_iff ha).mpr ⟨hb, hc, hd, sub_pos.mp hbc⟩

/-- Counterexample showing `0 < a` is not necessary in Lemma 2.3 without normalizing the sign
of the leading coefficient: `f(z) = -z^3 - 3 z^2 - 3 z - 1 = -(z + 1)^3` has all roots equal to
`-1` (strictly negative real part), while `a = -1 < 0`. -/
theorem cubic_routhHurwitz_neg_leading_counterexample :
    (∀ z : ℂ, (-1 : ℂ) * z ^ 3 + (-3 : ℂ) * z ^ 2 + (-3 : ℂ) * z + (-1 : ℂ) = 0 → z.re < 0) ∧
      ¬ (0 < (-1 : ℝ)) := by
  refine ⟨fun z hz ↦ ?_, by norm_num⟩
  have hfac : -(z + 1) ^ 3 = 0 := by
    linear_combination hz
  have hcube : (z + 1) ^ 3 = 0 := neg_eq_zero.mp hfac
  have hlin : z + 1 = 0 := by simpa using hcube
  have hre : z.re + 1 = 0 := by
    simpa using congr_arg Complex.re hlin
  linarith

/-- At the endemic equilibrium `x* = endemicState ...`, whenever `R₀ > 1` and all parameters are
positive, the cubic Routh–Hurwitz inequalities `b > 0`, `c > 0`, `d > 0`, and `b * c - d > 0`
hold automatically. -/
theorem endemicCubic_routhHurwitz_of_R0_gt_one {Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ}
    (hΓh : 0 < Γ_h) (hNh : 0 < N_h) (hβh : 0 < β_h) (hμh : 0 < μ_h) (hγh : 0 < γ_h)
    (hΓm : 0 < Γ_m) (hβm : 0 < β_m) (hμm : 0 < μ_m) (hNm : 0 < N_m)
    (hR0 : 1 < basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m) :
    let x := endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m
    0 < endemicCubicB N_h β_h μ_h γ_h β_m μ_m N_m x ∧
      0 < endemicCubicC N_h β_h μ_h γ_h β_m μ_m N_m x ∧
      0 < endemicCubicD N_h β_h μ_h γ_h β_m μ_m N_m x ∧
      0 < endemicCubicB N_h β_h μ_h γ_h β_m μ_m N_m x *
        endemicCubicC N_h β_h μ_h γ_h β_m μ_m N_m x -
        endemicCubicD N_h β_h μ_h γ_h β_m μ_m N_m x := by
  intro x
  have hx0 : 0 < x 0 := endemicState_pos hΓh hNh hβh hμh hγh hΓm hβm hμm hNm hR0 0
  have hx1 : 0 < x 1 := endemicState_pos hΓh hNh hβh hμh hγh hΓm hβm hμm hNm hR0 1
  have hx3 : 0 < x 3 := endemicState_pos hΓh hNh hβh hμh hγh hΓm hβm hμm hNm hR0 3
  have hx4 : 0 < x 4 := endemicState_pos hΓh hNh hβh hμh hγh hΓm hβm hμm hNm hR0 4
  have hK : β_m * β_h * x 3 * x 0 / (N_m * N_h) = μ_m * (γ_h + μ_h) :=
    endemic_product_identity hΓh hNh hβh hμh hγh hΓm hβm hμm hNm
  let αH : ℝ := β_h * x 4 / N_h
  let αM : ℝ := β_m * x 1 / N_m
  let A : ℝ := μ_h + αH
  let B : ℝ := γ_h + μ_h
  let C : ℝ := μ_m + αM
  let K : ℝ := μ_m * B
  have hαH : 0 < αH := by dsimp [αH]; positivity
  have hαM : 0 < αM := by dsimp [αM]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hBCK : B * C - K = B * αM := by dsimp [C, K]; ring
  have hBCK_pos : 0 < B * C - K := by rw [hBCK]; positivity
  have hlast_pos : 0 < β_h ^ 2 * β_m * x 0 * x 4 * x 3 / (N_h ^ 2 * N_m) := by positivity
  have hb_eq : endemicCubicB N_h β_h μ_h γ_h β_m μ_m N_m x = A + B + C := rfl
  have hc_eq : endemicCubicC N_h β_h μ_h γ_h β_m μ_m N_m x = A * B + C * A + (B * C - K) := by
    rw [endemicCubicC, hK]
    dsimp [A, B, C, K, αH, αM]
    ring
  have hd_eq : endemicCubicD N_h β_h μ_h γ_h β_m μ_m N_m x =
      A * (B * C - K) + β_h ^ 2 * β_m * x 0 * x 4 * x 3 / (N_h ^ 2 * N_m) := by
    rw [endemicCubicD, hK]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hb_eq]; positivity
  · rw [hc_eq]; positivity
  · rw [hd_eq]; positivity
  · have hlast_eq : β_h ^ 2 * β_m * x 0 * x 4 * x 3 / (N_h ^ 2 * N_m) = αH * K := by
      have hNh2 : N_h ^ 2 * N_m ≠ 0 := by positivity
      have hNmNh : N_m * N_h ≠ 0 := by positivity
      calc β_h ^ 2 * β_m * x 0 * x 4 * x 3 / (N_h ^ 2 * N_m)
          = (β_h * x 4 / N_h) * (β_m * β_h * x 3 * x 0 / (N_m * N_h)) := by
            field_simp [hNh2, hNmNh]
        _ = αH * K := by rw [hK]
    rw [hb_eq, hc_eq, hd_eq, hlast_eq]
    have hdom : αH * K < C * (A * B) := by
      have h1 : αH < A := by dsimp [A]; linarith
      have h2 : μ_m < C := by dsimp [C]; linarith
      calc αH * K = αH * (μ_m * B) := rfl
        _ < A * (C * B) := mul_lt_mul'' h1 (mul_lt_mul_of_pos_right h2 hB) hαH.le hKpos.le
        _ = C * (A * B) := by ring
    nlinarith [mul_pos hA (mul_pos hA hB), mul_pos hB (mul_pos hA hB),
      mul_pos (add_pos hA (add_pos hB hC)) (mul_pos hC hA),
      mul_pos (add_pos hB hC) hBCK_pos]

/-- **Theorem 2.2 (Hurwitz stability with explicit Routh–Hurwitz hypotheses)**:
If `R₀ > 1` and `b, c, d, b * c - d > 0` at `endemicState`, then the Jacobian of `(2.1)` at
`endemicState` is Hurwitz stable. -/
theorem endemicJacobian_isHurwitzStable_of_R0_gt_one_routhHurwitz
    {Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ}
    (hμh : 0 < μ_h) (hμm : 0 < μ_m)
    (hb : 0 < endemicCubicB N_h β_h μ_h γ_h β_m μ_m N_m
      (endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m))
    (hc : 0 < endemicCubicC N_h β_h μ_h γ_h β_m μ_m N_m
      (endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m))
    (hd : 0 < endemicCubicD N_h β_h μ_h γ_h β_m μ_m N_m
      (endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m))
    (hbc : 0 < endemicCubicB N_h β_h μ_h γ_h β_m μ_m N_m
        (endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m) *
      endemicCubicC N_h β_h μ_h γ_h β_m μ_m N_m
        (endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m) -
      endemicCubicD N_h β_h μ_h γ_h β_m μ_m N_m
        (endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m)) :
    (sirSiJacobian N_h β_h μ_h γ_h β_m μ_m N_m
      (endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [aeval_charpoly_sirSiJacobian] at hz
  rcases mul_eq_zero.mp hz with hlin | hcub
  · rcases mul_eq_zero.mp hlin with hh | hm
    · have hre : z.re + μ_h = 0 := by
        simpa using congr_arg Complex.re hh
      linarith
    · have hre : z.re + μ_m = 0 := by
        simpa using congr_arg Complex.re hm
      linarith
  · refine cubic_routhHurwitz_sufficient_of_pos zero_lt_one hb hc hd (by simpa using hbc) z ?_
    simpa using hcub

/-- **Theorem 2.2 (Unconditional Hurwitz stability for `R₀ > 1`)**:
For positive epidemiological parameters, `R₀ > 1` implies that the Jacobian of `(2.1)` at
`endemicState` is Hurwitz stable. -/
theorem endemicJacobian_isHurwitzStable_of_R0_gt_one {Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m : ℝ}
    (hΓh : 0 < Γ_h) (hNh : 0 < N_h) (hβh : 0 < β_h) (hμh : 0 < μ_h) (hγh : 0 < γ_h)
    (hΓm : 0 < Γ_m) (hβm : 0 < β_m) (hμm : 0 < μ_m) (hNm : 0 < N_m)
    (hR0 : 1 < basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m) :
    (sirSiJacobian N_h β_h μ_h γ_h β_m μ_m N_m
      (endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m)).IsHurwitzStable := by
  obtain ⟨hb, hc, hd, hbc⟩ :=
    endemicCubic_routhHurwitz_of_R0_gt_one hΓh hNh hβh hμh hγh hΓm hβm hμm hNm hR0
  exact endemicJacobian_isHurwitzStable_of_R0_gt_one_routhHurwitz hμh hμm hb hc hd hbc

/-- **Theorem 2.2 (Local asymptotic stability of the endemic equilibrium)**:
For positive epidemiological parameters, if `R₀ > 1` (and `b, c, d, b * c - d > 0`, which holds
automatically), then for every prescribed radius `r > 0` there exist `δ ∈ (0, r)`, `K ≥ 1`, and
`α > 0` such that every trajectory `x : ℝ → Fin 5 → ℝ` of the five-compartment SIR–SI system
`(2.1)` starting within `δ` of `endemicState` remains in the open `r`-ball around `endemicState`
and decays exponentially to `endemicState` for all `t ≥ 0`. -/
theorem endemic_locally_stable_of_R0_gt_one {Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m r : ℝ}
    (hΓh : 0 < Γ_h) (hNh : 0 < N_h) (hβh : 0 < β_h) (hμh : 0 < μ_h) (hγh : 0 < γ_h)
    (hΓm : 0 < Γ_m) (hβm : 0 < β_m) (hμm : 0 < μ_m) (hNm : 0 < N_m) (hr : 0 < r)
    (hR0 : 1 < basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 5 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m (x t))
            (Set.Ici 0) t) →
        ‖x 0 - endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m‖ < δ →
        ∀ t ≥ (0 : ℝ),
          ‖x t - endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m‖ < r ∧
            ‖x t - endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m‖ ≤
              K * Real.exp (-α * t) *
                ‖x 0 - endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m‖ := by
  have hf0 : sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m
      (endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m) = 0 :=
    sirSiField_endemicState hΓh hNh hβh hμh hγh hΓm hβm hμm hNm
  have hfderiv := hasFDerivAt_sirSiField Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m
    (endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m)
  have hJ := endemicJacobian_isHurwitzStable_of_R0_gt_one hΓh hNh hβh hμh hγh hΓm hβm hμm hNm hR0
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr hf0 hfderiv hJ

/-- Concrete intended-domain witness using the paper's benchmark parameter set
`(Γ_h, β_h, μ_h, γ_h, Γ_m, β_m, μ_m) = (0.4, 0.3, 0.1, 0.01, 0.05, 0.02, 0.04)` (Table 5),
where `R₀ = 75 / 11 > 1`, `endemicState` has strictly positive compartments, and the endemic
Jacobian is Hurwitz stable. -/
theorem endemic_benchmark_witness :
    let Γ_h : ℝ := 2 / 5
    let N_h : ℝ := 1000
    let β_h : ℝ := 3 / 10
    let μ_h : ℝ := 1 / 10
    let γ_h : ℝ := 1 / 100
    let Γ_m : ℝ := 1 / 20
    let β_m : ℝ := 1 / 50
    let μ_m : ℝ := 1 / 25
    let N_m : ℝ := 2000
    basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m = 75 / 11 ∧
      1 < basicReproductionNumber Γ_h β_h μ_h γ_h Γ_m β_m μ_m ∧
      (∀ i : Fin 5, 0 < endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m i) ∧
      (sirSiJacobian N_h β_h μ_h γ_h β_m μ_m N_m
        (endemicState Γ_h N_h β_h μ_h γ_h Γ_m β_m μ_m N_m)).IsHurwitzStable := by
  dsimp only
  have hR0 : basicReproductionNumber (2 / 5) (3 / 10) (1 / 10) (1 / 100) (1 / 20) (1 / 50)
      (1 / 25) = 75 / 11 := by
    rw [basicReproductionNumber_def]
    norm_num
  have hR0_gt : 1 < basicReproductionNumber (2 / 5) (3 / 10) (1 / 10) (1 / 100) (1 / 20) (1 / 50)
      (1 / 25) := by
    rw [hR0]
    norm_num
  exact ⟨hR0, hR0_gt,
    endemicState_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR0_gt,
    endemicJacobian_isHurwitzStable_of_R0_gt_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR0_gt⟩

end Papers.arxiv_2409_00795
