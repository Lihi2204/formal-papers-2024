module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Liang, Jingyu Lu, Manolis C. Tsakiris,
   Lihong Zhi, "Unlabeled Sensing Using Rank-One Moment Matrix Completion", arXiv:2405.16407,
   https://arxiv.org/abs/2405.16407. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Power Sum Polynomial System for Unlabeled Sensing

This file formalizes the power sum polynomial system formulation of the unlabeled sensing problem
and the concrete running example from `arXiv:2405.16407v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.16407».powerSumPoly`: the `k`-th power sum symmetric polynomial `p_k` in
  `m` variables.
* `Papers.«arxiv-2405.16407».permuteVec`: the left permutation action `σ(y) = (y_{σ⁻¹(i)})` on
  vectors in `Fin m → α`.
* `Papers.«arxiv-2405.16407».IsUSPSolution`: the unlabeled sensing condition `A *ᵥ ξ = π(y)` for
  some permutation `π`.
* `Papers.«arxiv-2405.16407».uspLinearForm`, `Papers.«arxiv-2405.16407».uspPoly`,
  `Papers.«arxiv-2405.16407».IsPowerSumSolution`: the polynomials `q_k(x) = p_k(A *ᵥ x) - p_k(y)`
  and the truncated polynomial system `Q_r = {q_1 = 0, ..., q_r = 0}`.
* `Papers.«arxiv-2405.16407».isPowerSumSolution_of_isUSPSolution`: every unlabeled sensing
  solution solves `Q_r` for every `r`.
* `Papers.«arxiv-2405.16407».ex1A`, `Papers.«arxiv-2405.16407».ex1y`, and `ex1_*`: the
  4-by-2 real running example, exact formulas for `q_1, q_2, q_3, q_4`, and exact solution sets
  for `Q_2`, `Q_3`, and `Q_4`.

## Source correspondence

* Section 1 (`\label{sec:introduction}`, `\label{problem}`, `\label{eqn:m}`, `\label{eqn:3}`,
  `\label{eqn:2}`) and Section 2.1 (`\label{permute_Cm}`) of
  `arxiv.tex` (`arXiv:2405.16407v1`): definitions of `powerSumPoly`,
  `permuteVec`, `IsUSPSolution`, `uspPoly`, `IsPowerSumSolution`, and
  `isPowerSumSolution_of_isUSPSolution`.
* Section 1 (`\label{running_example_1}`): `ex1A`, `ex1y`, `ex1_q1_eq`, `ex1_q2_eq`, `ex1_q3_eq`,
  `ex1_q4_eq`, `ex1_xi_isUSPSolution`, `ex1_Q3_unique`, `ex1_Q4_unique`, `ex1_Q2_sols`, and
  `ex1_eta_not_isUSPSolution`.

## Formalization notes

* In `\label{running_example_1}` of `arXiv:2405.16407v1`, the printed expression for `q_4(x)`
  (`16 x_1^3 x_2 + 44 x_1^2 x_2^2 + 24 x_1 x_2^3 - 400`, formalized as `ex1PaperQ4`) is the
  fourth elementary symmetric difference `e_4(A x) - e_4(y)` rather than the fourth power sum
  difference `p_4(A x) - p_4(y)`. Lemma `ex1_q4_paper_formula_ne` exhibits the discrepancy at
  `x = (1, 0)`, while `ex1_q4_eq` proves the true formula for `q_4` and `ex1_Q4_unique`
  confirms that `Q_4` still has the unique solution `(-1, -2)`.
-/

@[expose] public section

namespace Papers.arxiv_2405_16407

open MvPolynomial
open scoped Matrix

section PowerSumAndPermute

/-- The `k`-th power sum symmetric polynomial `p_k(y) = ∑ i : Fin m, y_i ^ k` in `m` variables. -/
noncomputable def powerSumPoly (m : ℕ) (R : Type*) [CommSemiring R] (k : ℕ) :
    MvPolynomial (Fin m) R :=
  MvPolynomial.psum (Fin m) R k

theorem powerSumPoly_def (m : ℕ) (R : Type*) [CommSemiring R] (k : ℕ) :
    powerSumPoly m R k = MvPolynomial.psum (Fin m) R k :=
  rfl

@[simp]
theorem eval_powerSumPoly {m : ℕ} {R : Type*} [CommSemiring R] (y : Fin m → R) (k : ℕ) :
    eval y (powerSumPoly m R k) = ∑ i : Fin m, y i ^ k := by
  simp [powerSumPoly, MvPolynomial.psum]

/-- Left action of `Equiv.Perm (Fin m)` on vectors in `Fin m → α`, sending `y` to
`fun i ↦ y (σ⁻¹ i)`. -/
def permuteVec {m : ℕ} {α : Type*} (σ : Equiv.Perm (Fin m)) (y : Fin m → α) : Fin m → α :=
  fun i ↦ y (σ⁻¹ i)

@[simp]
theorem permuteVec_apply {m : ℕ} {α : Type*} (σ : Equiv.Perm (Fin m)) (y : Fin m → α)
    (i : Fin m) : permuteVec σ y i = y (σ⁻¹ i) :=
  rfl

@[simp]
theorem permuteVec_one {m : ℕ} {α : Type*} (y : Fin m → α) :
    permuteVec (1 : Equiv.Perm (Fin m)) y = y :=
  rfl

@[simp]
theorem permuteVec_mul {m : ℕ} {α : Type*} (σ τ : Equiv.Perm (Fin m)) (y : Fin m → α) :
    permuteVec (σ * τ) y = permuteVec σ (permuteVec τ y) := by
  ext i
  simp [permuteVec, Equiv.Perm.mul_apply]

@[simp]
theorem permuteVec_inj {m : ℕ} {α : Type*} (σ : Equiv.Perm (Fin m)) {y₁ y₂ : Fin m → α} :
    permuteVec σ y₁ = permuteVec σ y₂ ↔ y₁ = y₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext i
  have hi := congr_fun h (σ i)
  simpa [permuteVec] using hi

/-- Power sum evaluation is invariant under permuting the coordinates of `y`. -/
theorem eval_powerSumPoly_permuteVec {m : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin m)) (y : Fin m → R) (k : ℕ) :
    eval (permuteVec σ y) (powerSumPoly m R k) = eval y (powerSumPoly m R k) := by
  simp only [eval_powerSumPoly, permuteVec_apply]
  exact Equiv.sum_comp σ⁻¹ (fun i ↦ y i ^ k)

end PowerSumAndPermute

section UnlabeledSensing

/-- A vector `ξ` solves the unlabeled sensing problem for `(A, y)` if `A *ᵥ ξ = permuteVec π y`
for some permutation `π` of `Fin m`. -/
def IsUSPSolution {m n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (y : Fin m → R) (ξ : Fin n → R) : Prop :=
  ∃ π : Equiv.Perm (Fin m), A *ᵥ ξ = permuteVec π y

theorem isUSPSolution_def {m n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (y : Fin m → R) (ξ : Fin n → R) :
    IsUSPSolution A y ξ ↔ ∃ π : Equiv.Perm (Fin m), A *ᵥ ξ = permuteVec π y :=
  Iff.rfl

theorem isUSPSolution_iff {m n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (y : Fin m → R) (ξ : Fin n → R) :
    IsUSPSolution A y ξ ↔ ∃ π : Equiv.Perm (Fin m), ∀ i : Fin m, (A *ᵥ ξ) i = y (π⁻¹ i) := by
  simp [IsUSPSolution, funext_iff, permuteVec_apply]

/-- The `i`-th linear form `∑ j, A_{i,j} X_j` corresponding to the `i`-th row of `A`. -/
noncomputable def uspLinearForm {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) : MvPolynomial (Fin n) R :=
  ∑ j : Fin n, C (A i j) * X j

theorem uspLinearForm_def {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) :
    uspLinearForm A i = ∑ j : Fin n, C (A i j) * X j := rfl

@[simp]
theorem eval_uspLinearForm {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (x : Fin n → R) :
    eval x (uspLinearForm A i) = (A *ᵥ x) i := by
  simp [uspLinearForm, Matrix.mulVec, dotProduct]

/-- The `k`-th polynomial `q_k(x) = p_k(A *ᵥ x) - p_k(y)` of the power sum system. -/
noncomputable def uspPoly {m n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (y : Fin m → R) (k : ℕ) : MvPolynomial (Fin n) R :=
  (∑ i : Fin m, uspLinearForm A i ^ k) - C (∑ i : Fin m, y i ^ k)

theorem uspPoly_def {m n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (y : Fin m → R) (k : ℕ) :
    uspPoly A y k = (∑ i : Fin m, uspLinearForm A i ^ k) - C (∑ i : Fin m, y i ^ k) :=
  rfl

@[simp]
theorem eval_uspPoly {m n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (y : Fin m → R) (k : ℕ) (x : Fin n → R) :
    eval x (uspPoly A y k) = (∑ i : Fin m, (A *ᵥ x) i ^ k) - ∑ i : Fin m, y i ^ k := by
  simp [uspPoly]

/-- A vector `x` solves the truncated power sum system `Q_r = {q_1 = 0, ..., q_r = 0}` when
`eval x (uspPoly A y k) = 0` for all `1 ≤ k ≤ r`. -/
def IsPowerSumSolution {m n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (y : Fin m → R) (r : ℕ) (x : Fin n → R) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ r → eval x (uspPoly A y k) = 0

theorem isPowerSumSolution_def {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (y : Fin m → R) (r : ℕ) (x : Fin n → R) :
    IsPowerSumSolution A y r x ↔ ∀ k : ℕ, 1 ≤ k → k ≤ r → eval x (uspPoly A y k) = 0 :=
  Iff.rfl

theorem isPowerSumSolution_iff {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (y : Fin m → R) (r : ℕ) (x : Fin n → R) :
    IsPowerSumSolution A y r x ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ r → (∑ i : Fin m, (A *ᵥ x) i ^ k) = ∑ i : Fin m, y i ^ k := by
  simp [IsPowerSumSolution, sub_eq_zero]

theorem isPowerSumSolution_mono {m n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin m) (Fin n) R} {y : Fin m → R} {r₁ r₂ : ℕ} {x : Fin n → R}
    (hr : r₁ ≤ r₂) (hx : IsPowerSumSolution A y r₂ x) : IsPowerSumSolution A y r₁ x :=
  fun k hk1 hk2 ↦ hx k hk1 (hk2.trans hr)

/-- Every solution to the unlabeled sensing problem `A *ᵥ ξ = π(y)` solves the power sum
polynomial system `Q_r` for every order `r`. -/
theorem isPowerSumSolution_of_isUSPSolution {m n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin m) (Fin n) R} {y : Fin m → R} {ξ : Fin n → R}
    (h : IsUSPSolution A y ξ) (r : ℕ) : IsPowerSumSolution A y r ξ := by
  rcases h with ⟨π, hπ⟩
  intro k _ _
  rw [eval_uspPoly, hπ]
  have hp := eval_powerSumPoly_permuteVec (R := R) π y k
  simp only [eval_powerSumPoly] at hp
  rw [hp, sub_self]

end UnlabeledSensing

section RunningExample1

/-- The `4 × 2` sensing matrix `A*` from the first running example. -/
def ex1A : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![ ![1, 2], ![4, 3], ![0, -2], ![-2, 0] ]

/-- The observed vector `y* = (-5, -10, 2, 4)` from the first running example. -/
def ex1y : Fin 4 → ℝ :=
  ![-5, -10, 2, 4]

private lemma uspPoly_ex1_expand (k : ℕ) :
    uspPoly ex1A ex1y k =
      (X 0 + 2 * X 1) ^ k + (4 * X 0 + 3 * X 1) ^ k + (-2 * X 1) ^ k + (-2 * X 0) ^ k -
        C ((-5 : ℝ) ^ k + (-10) ^ k + 2 ^ k + 4 ^ k) := by
  simp only [uspPoly, uspLinearForm, ex1A, ex1y, Matrix.of_apply, Fin.sum_univ_four,
    Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_neg, map_zero, map_one, map_ofNat]
  ring

private lemma fin2_eq_iff (x : Fin 2 → ℝ) (a b : ℝ) :
    x = ![a, b] ↔ x 0 = a ∧ x 1 = b := by
  refine ⟨fun h ↦ by subst h; simp, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext i
  fin_cases i <;> simp [h0, h1]

/-- Exact formula for `q_1(x)` in the running example. -/
theorem ex1_q1_eq :
    uspPoly ex1A ex1y 1 = 3 * X 0 + 3 * X 1 + C 9 := by
  rw [uspPoly_ex1_expand]
  have hc : ((-5 : ℝ) ^ 1 + (-10) ^ 1 + 2 ^ 1 + 4 ^ 1) = -9 := by norm_num
  rw [hc]
  simp only [map_neg, map_ofNat]
  ring

/-- Evaluation of `q_1(x)` in the running example. -/
theorem ex1_eval_q1 (x : Fin 2 → ℝ) :
    eval x (uspPoly ex1A ex1y 1) = 3 * x 0 + 3 * x 1 + 9 := by
  rw [ex1_q1_eq]
  simp only [map_add, map_mul, map_ofNat, eval_X]

/-- Exact formula for `q_2(x)` in the running example. -/
theorem ex1_q2_eq :
    uspPoly ex1A ex1y 2 = 21 * X 0 ^ 2 + 28 * X 0 * X 1 + 17 * X 1 ^ 2 - C 145 := by
  rw [uspPoly_ex1_expand]
  have hc : ((-5 : ℝ) ^ 2 + (-10) ^ 2 + 2 ^ 2 + 4 ^ 2) = 145 := by norm_num
  rw [hc]
  simp only [map_ofNat]
  ring

/-- Evaluation of `q_2(x)` in the running example. -/
theorem ex1_eval_q2 (x : Fin 2 → ℝ) :
    eval x (uspPoly ex1A ex1y 2) = 21 * x 0 ^ 2 + 28 * x 0 * x 1 + 17 * x 1 ^ 2 - 145 := by
  rw [ex1_q2_eq]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, eval_X]

/-- Exact formula for `q_3(x)` in the running example. -/
theorem ex1_q3_eq :
    uspPoly ex1A ex1y 3 =
      57 * X 0 ^ 3 + 150 * X 0 ^ 2 * X 1 + 120 * X 0 * X 1 ^ 2 + 27 * X 1 ^ 3 + C 1053 := by
  rw [uspPoly_ex1_expand]
  have hc : ((-5 : ℝ) ^ 3 + (-10) ^ 3 + 2 ^ 3 + 4 ^ 3) = -1053 := by norm_num
  rw [hc]
  simp only [map_neg, map_ofNat]
  ring

/-- Evaluation of `q_3(x)` in the running example. -/
theorem ex1_eval_q3 (x : Fin 2 → ℝ) :
    eval x (uspPoly ex1A ex1y 3) =
      57 * x 0 ^ 3 + 150 * x 0 ^ 2 * x 1 + 120 * x 0 * x 1 ^ 2 + 27 * x 1 ^ 3 + 1053 := by
  rw [ex1_q3_eq]
  simp only [map_add, map_mul, map_pow, map_ofNat, eval_X]

/-- Exact formula for `q_4(x) = p_4(A *ᵥ x) - p_4(y)` in the running example. -/
theorem ex1_q4_eq :
    uspPoly ex1A ex1y 4 =
      273 * X 0 ^ 4 + 776 * X 0 ^ 3 * X 1 + 888 * X 0 ^ 2 * X 1 ^ 2 +
        464 * X 0 * X 1 ^ 3 + 113 * X 1 ^ 4 - C 10897 := by
  rw [uspPoly_ex1_expand]
  have hc : ((-5 : ℝ) ^ 4 + (-10) ^ 4 + 2 ^ 4 + 4 ^ 4) = 10897 := by norm_num
  rw [hc]
  simp only [map_ofNat]
  ring

/-- Evaluation of `q_4(x)` in the running example. -/
theorem ex1_eval_q4 (x : Fin 2 → ℝ) :
    eval x (uspPoly ex1A ex1y 4) =
      273 * x 0 ^ 4 + 776 * x 0 ^ 3 * x 1 + 888 * x 0 ^ 2 * x 1 ^ 2 +
        464 * x 0 * x 1 ^ 3 + 113 * x 1 ^ 4 - 10897 := by
  rw [ex1_q4_eq]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, eval_X]

/-- The fourth-degree polynomial printed for `q_4(x)` in the four-by-two running example,
which equals `e_4(A *ᵥ x) - e_4(y)` rather than `p_4(A *ᵥ x) - p_4(y)`. -/
noncomputable def ex1PaperQ4 : MvPolynomial (Fin 2) ℝ :=
  16 * X 0 ^ 3 * X 1 + 44 * X 0 ^ 2 * X 1 ^ 2 + 24 * X 0 * X 1 ^ 3 - C 400

/-- Witness showing that the true fourth power sum difference `uspPoly ex1A ex1y 4` differs
from `ex1PaperQ4` at `x = (1, 0)`. -/
theorem ex1_q4_paper_formula_ne :
    eval ![1, 0] (uspPoly ex1A ex1y 4) ≠ eval ![1, 0] ex1PaperQ4 := by
  rw [ex1_eval_q4]
  simp only [ex1PaperQ4, map_sub, map_add, map_mul, map_pow, map_ofNat, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  norm_num

/-- In the running example, `A* *ᵥ (-1, -2)` equals `y*` permuted by swapping indices `2` and
`3`. -/
theorem ex1_xi_mulVec :
    ex1A *ᵥ ![-1, -2] = permuteVec (Equiv.swap (2 : Fin 4) 3) ex1y := by
  ext i
  fin_cases i <;>
    simp [ex1A, ex1y, permuteVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Equiv.swap_apply_def] <;>
    norm_num

/-- The vector `ξ* = (-1, -2)` is a solution to the unlabeled sensing problem in the running
example. -/
theorem ex1_xi_isUSPSolution : IsUSPSolution ex1A ex1y ![-1, -2] :=
  ⟨Equiv.swap (2 : Fin 4) 3, ex1_xi_mulVec⟩

/-- The polynomial system `Q_2 = {q_1 = 0, q_2 = 0}` in the running example has exactly two
real solutions, `(-1, -2)` and `(-4/5, -11/5)`. -/
theorem ex1_Q2_sols :
    ∀ x : Fin 2 → ℝ, IsPowerSumSolution ex1A ex1y 2 x ↔ x = ![-1, -2] ∨ x = ![-4 / 5, -11 / 5] := by
  intro x
  constructor
  · intro hx
    have h1 : eval x (uspPoly ex1A ex1y 1) = 0 := hx 1 (by decide) (by decide)
    have h2 : eval x (uspPoly ex1A ex1y 2) = 0 := hx 2 (by decide) (by decide)
    rw [ex1_eval_q1] at h1
    rw [ex1_eval_q2] at h2
    have hsub : x 1 = -3 - x 0 := by linarith
    have hfac : 2 * (x 0 + 1) * (5 * x 0 + 4) = 0 := by
      calc
        2 * (x 0 + 1) * (5 * x 0 + 4) =
            21 * x 0 ^ 2 + 28 * x 0 * (-3 - x 0) + 17 * (-3 - x 0) ^ 2 - 145 := by ring
        _ = 21 * x 0 ^ 2 + 28 * x 0 * x 1 + 17 * x 1 ^ 2 - 145 := by rw [← hsub]
        _ = 0 := h2
    rcases mul_eq_zero.mp hfac with h0 | h0
    · left
      have hx0 : x 0 = -1 := by linarith [mul_eq_zero.mp h0]
      exact (fin2_eq_iff x (-1) (-2)).2 ⟨hx0, by linarith⟩
    · right
      have hx0 : x 0 = -4 / 5 := by linarith
      exact (fin2_eq_iff x (-4 / 5) (-11 / 5)).2 ⟨hx0, by linarith⟩
  · intro hx k hk1 hk2
    have hk : k = 1 ∨ k = 2 := by omega
    rcases hx with rfl | rfl <;> rcases hk with rfl | rfl
    · rw [ex1_eval_q1]; norm_num
    · rw [ex1_eval_q2]; norm_num
    · rw [ex1_eval_q1]; norm_num
    · rw [ex1_eval_q2]; norm_num

/-- The polynomial system `Q_3 = {q_1 = 0, q_2 = 0, q_3 = 0}` in the running example has the
unique real solution `(-1, -2)`. -/
theorem ex1_Q3_unique :
    ∀ x : Fin 2 → ℝ, IsPowerSumSolution ex1A ex1y 3 x ↔ x = ![-1, -2] := by
  intro x
  constructor
  · intro hx
    have h2 : IsPowerSumSolution ex1A ex1y 2 x := isPowerSumSolution_mono (by decide) hx
    rcases (ex1_Q2_sols x).1 h2 with rfl | rfl
    · rfl
    · have h3 : eval ![-4 / 5, -11 / 5] (uspPoly ex1A ex1y 3) = 0 :=
        hx 3 (by decide) (by decide)
      rw [ex1_eval_q3] at h3
      norm_num at h3
  · rintro rfl
    exact isPowerSumSolution_of_isUSPSolution ex1_xi_isUSPSolution 3

/-- The polynomial system `Q_4 = {q_1 = 0, q_2 = 0, q_3 = 0, q_4 = 0}` in the running example
has the unique real solution `(-1, -2)`. -/
theorem ex1_Q4_unique :
    ∀ x : Fin 2 → ℝ, IsPowerSumSolution ex1A ex1y 4 x ↔ x = ![-1, -2] := by
  intro x
  constructor
  · intro hx
    exact (ex1_Q3_unique x).1 (isPowerSumSolution_mono (by decide) hx)
  · rintro rfl
    exact isPowerSumSolution_of_isUSPSolution ex1_xi_isUSPSolution 4

/-- Substituting `ex1PaperQ4` for `q_4` in `Q_4` also yields the unique real solution
`(-1, -2)`. -/
theorem ex1_Q4_paper_unique :
    ∀ x : Fin 2 → ℝ,
      (IsPowerSumSolution ex1A ex1y 3 x ∧ eval x ex1PaperQ4 = 0) ↔ x = ![-1, -2] := by
  intro x
  constructor
  · intro ⟨hx3, _⟩
    exact (ex1_Q3_unique x).1 hx3
  · rintro rfl
    refine ⟨(ex1_Q3_unique ![-1, -2]).2 rfl, ?_⟩
    simp only [ex1PaperQ4, map_sub, map_add, map_mul, map_pow, map_ofNat, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    norm_num

/-- The spurious `Q_2` solution `η* = (-4/5, -11/5)` is not a solution to the unlabeled sensing
problem for `(A*, y*)`. -/
theorem ex1_eta_not_isUSPSolution : ¬ IsUSPSolution ex1A ex1y ![-4 / 5, -11 / 5] := by
  rintro ⟨π, hπ⟩
  have h0 := congr_fun hπ 0
  simp only [ex1A, ex1y, permuteVec_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  generalize hi : π⁻¹ 0 = i at h0
  fin_cases i <;> simp at h0 <;> norm_num at h0

end RunningExample1

end Papers.arxiv_2405_16407
