module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Luthfi Shahab, Hadi Susanto,
   "Neural networks for bifurcation and linear stability analysis of steady states in partial
   differential equations", arXiv:2407.19707, https://arxiv.org/abs/2407.19707. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Difference Discretizations for the Bratu and Viscous Burgers Equations

This module formalizes the uniform-grid finite difference discretizations, nonlinear residual
systems, exact Fréchet Jacobians, and truncation error consistency bounds for the steady-state
one- and two-dimensional Bratu equations and the one-dimensional viscous Burgers equation.

## Main declarations

* `Papers.arxiv_2407_19707.fdStep`, `Papers.arxiv_2407_19707.fdNode`,
  `Papers.arxiv_2407_19707.centeredSecondDiff`, `Papers.arxiv_2407_19707.centeredFirstDiff`:
  uniform grid spacing `h = 1 / n`, nodal coordinates `x_i = i / n`, and second-order centered
  second and first finite differences, bridged directly to `Matrix.dirichletLaplacian1D` and
  `NumericalAnalysis.dirichletLaplacian2DApply`.
* `Papers.arxiv_2407_19707.bratuFD1DResidual`, `Papers.arxiv_2407_19707.bratuFD1DInteriorMap`,
  `Papers.arxiv_2407_19707.bratuFD1DJacobian`,
  `Papers.arxiv_2407_19707.hasFDerivAt_bratuFD1DInteriorMap`,
  `Papers.arxiv_2407_19707.card_bratuFD1D_unknowns`,
  `Papers.arxiv_2407_19707.bratuFD1D_consistency`:
  1D Bratu finite difference system on `n + 1` nodes, equivalence with the `(n - 1)`-dimensional
  interior map under homogeneous Dirichlet boundary values, symmetric exact Fréchet Jacobian,
  unknown/Jacobian dimension count, and `O(h²)` truncation consistency.
* `Papers.arxiv_2407_19707.bratuFD2DResidual`, `Papers.arxiv_2407_19707.bratuFD2DInteriorMap`,
  `Papers.arxiv_2407_19707.bratuFD2DJacobian`,
  `Papers.arxiv_2407_19707.hasFDerivAt_bratuFD2DInteriorMap`,
  `Papers.arxiv_2407_19707.card_bratuFD2D_unknowns`,
  `Papers.arxiv_2407_19707.bratuFD2D_consistency`:
  2D Bratu finite difference system on `(n + 1) × (n + 1)` nodes, equivalence with the
  `(n - 1)²`-dimensional interior map, symmetric exact Fréchet Jacobian, unknown/Jacobian dimension
  count, and `O(h²)` truncation consistency `(M₄ / 6) * (1 / n)²`.
* `Papers.arxiv_2407_19707.burgersFDResidual`, `Papers.arxiv_2407_19707.IsBurgersFDDirichletBC`,
  `Papers.arxiv_2407_19707.IsBurgersFDMixedBC`,
  `Papers.arxiv_2407_19707.centeredFirstDiff_sub_deriv_le`,
  `Papers.arxiv_2407_19707.burgersFD_interior_consistency`,
  `Papers.arxiv_2407_19707.burgersFD_mixedBC_consistency`,
  `Papers.arxiv_2407_19707.bratuFD1D_card_100`, `Papers.arxiv_2407_19707.bratuFD2D_card_100`:
  1D viscous Burgers finite difference system, Dirichlet and mixed Neumann–Dirichlet discrete
  boundary conditions, `O(h²)` centered first-difference error bound, `O(h²)` interior truncation
  consistency, `O(h)` forward-difference boundary consistency, and `n = 100` dimension witnesses.

## Source correspondence

* `main.tex`:
  * `\label{second_derivative}`, `\label{nlsfd1}`: 1D Bratu finite difference discretization,
    homogeneously constrained `(n - 1)`-variable system, and Jacobian dimensions (`99 × 99` at
    `n = 100`).
  * `\label{nlsfd2}`: 2D Bratu five-point finite difference discretization, `(n - 1)²`-variable
    interior system, and Jacobian dimensions (`9801 × 9801` at `n = 100`).
  * `\label{finite_difference_burgers}`, `\label{system_burgers}`: 1D viscous Burgers centered
    finite difference system with Dirichlet and forward-difference mixed boundary conditions.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2407_19707

/-! ### 1. Uniform Grid, Centered Stencils, and Discrete Laplacian Bridges -/

section GridAndStencils

/-- Uniform grid step size `h = 1 / n` partitioning `[0, 1]` into `n` subintervals. -/
noncomputable def fdStep (n : ℕ) : ℝ :=
  1 / (n : ℝ)

/-- Definitional unfolding of `fdStep`. -/
theorem fdStep_def (n : ℕ) : fdStep n = 1 / (n : ℝ) :=
  rfl

/-- Evaluation formula for `fdStep`. -/
@[simp, grind =]
theorem fdStep_apply (n : ℕ) : fdStep n = 1 / (n : ℝ) :=
  rfl

/-- Positivity of `fdStep n` when `1 ≤ n`. -/
theorem fdStep_pos {n : ℕ} (hn : 1 ≤ n) : 0 < fdStep n := by
  rw [fdStep_def]
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

/-- Uniform grid coordinate `x_i = i / n`. -/
noncomputable def fdNode (n i : ℕ) : ℝ :=
  (i : ℝ) / (n : ℝ)

/-- Definitional unfolding of `fdNode`. -/
theorem fdNode_def (n i : ℕ) : fdNode n i = (i : ℝ) / (n : ℝ) :=
  rfl

/-- Evaluation formula for `fdNode`. -/
@[simp, grind =]
theorem fdNode_apply (n i : ℕ) : fdNode n i = (i : ℝ) / (n : ℝ) :=
  rfl

/-- Left endpoint `fdNode n 0 = 0`. -/
theorem fdNode_zero (n : ℕ) : fdNode n 0 = 0 := by
  simp

/-- Right endpoint `fdNode n n = 1` whenever `1 ≤ n`. -/
theorem fdNode_self {n : ℕ} (hn : 1 ≤ n) : fdNode n n = 1 := by
  rw [fdNode_def]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
  exact div_self hn_ne

/-- Grid node shifted forward by one step: `fdNode n (i + 1) = fdNode n i + fdStep n`. -/
theorem fdNode_succ (n i : ℕ) : fdNode n (i + 1) = fdNode n i + fdStep n := by
  simp only [fdNode_def, fdStep_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Grid node at `i` expressed as `fdNode n (i + 1) - fdStep n`. -/
theorem fdNode_eq_succ_sub_fdStep (n i : ℕ) : fdNode n i = fdNode n (i + 1) - fdStep n := by
  rw [fdNode_succ]
  ring

/-- Relation to the interior grid convention `((i : ℝ) + 1) * (1 / ((n - 1 : ℕ) + 1))` from
`NumericalAnalysis.DirichletLaplacian2D`. -/
theorem fdStep_eq_interiorStep {n : ℕ} (hn : 1 ≤ n) :
    fdStep n = 1 / (((n - 1 : ℕ) : ℝ) + 1) := by
  rw [fdStep_def]
  congr 1
  have : n - 1 + 1 = n := Nat.sub_add_cancel hn
  exact_mod_cast this.symm

/-- Every grid node `fdNode n k` with `k ≤ n` lies in `[0, 1]`. -/
theorem fdNode_mem_unitInterval {n k : ℕ} (hk : k ≤ n) : fdNode n k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [fdNode_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : k = 0 := by omega
    subst this
    simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hn_pos]
    exact_mod_cast hk

/-- Second-order centered finite difference approximation of `u''(x)` with step size `h`. -/
noncomputable def centeredSecondDiff (u : ℝ → ℝ) (h x : ℝ) : ℝ :=
  (u (x + h) - 2 * u x + u (x - h)) / h ^ 2

/-- Definitional unfolding of `centeredSecondDiff`. -/
theorem centeredSecondDiff_def (u : ℝ → ℝ) (h x : ℝ) :
    centeredSecondDiff u h x = (u (x + h) - 2 * u x + u (x - h)) / h ^ 2 :=
  rfl

/-- Evaluation formula for `centeredSecondDiff`. -/
@[simp, grind =]
theorem centeredSecondDiff_apply (u : ℝ → ℝ) (h x : ℝ) :
    centeredSecondDiff u h x = (u (x + h) - 2 * u x + u (x - h)) / h ^ 2 :=
  rfl

/-- Second-order centered finite difference approximation of `u'(x)` with step size `h`. -/
noncomputable def centeredFirstDiff (u : ℝ → ℝ) (h x : ℝ) : ℝ :=
  (u (x + h) - u (x - h)) / (2 * h)

/-- Definitional unfolding of `centeredFirstDiff`. -/
theorem centeredFirstDiff_def (u : ℝ → ℝ) (h x : ℝ) :
    centeredFirstDiff u h x = (u (x + h) - u (x - h)) / (2 * h) :=
  rfl

/-- Evaluation formula for `centeredFirstDiff`. -/
@[simp, grind =]
theorem centeredFirstDiff_apply (u : ℝ → ℝ) (h x : ℝ) :
    centeredFirstDiff u h x = (u (x + h) - u (x - h)) / (2 * h) :=
  rfl

/-- `centeredFirstDiff` is exact on any affine function `t ↦ a * t + b` for `h ≠ 0`. -/
theorem centeredFirstDiff_affine (a b : ℝ) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    centeredFirstDiff (fun t ↦ a * t + b) h x = a := by
  rw [centeredFirstDiff_def]
  field_simp
  ring

/-- `centeredFirstDiff` is exact on any quadratic function `t ↦ a * t ^ 2 + b * t + c` for
`h ≠ 0`. -/
theorem centeredFirstDiff_quadratic (a b c : ℝ) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    centeredFirstDiff (fun t ↦ a * t ^ 2 + b * t + c) h x = 2 * a * x + b := by
  rw [centeredFirstDiff_def]
  field_simp
  ring

/-- `centeredSecondDiff` is exact on any quadratic function `t ↦ a * t ^ 2 + b * t + c` for
`h ≠ 0`. -/
theorem centeredSecondDiff_quadratic (a b c : ℝ) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    centeredSecondDiff (fun t ↦ a * t ^ 2 + b * t + c) h x = 2 * a := by
  rw [centeredSecondDiff_def]
  field_simp
  ring

/-- Restriction of a 1D full-grid nodal vector `u : Fin (n + 1) → ℝ` to the `n - 1` interior
nodes `1, ..., n - 1`. -/
def interior1D (n : ℕ) (u : Fin (n + 1) → ℝ) : Fin (n - 1) → ℝ :=
  fun i ↦ u ⟨i.1 + 1, by omega⟩

/-- Definitional unfolding of `interior1D`. -/
theorem interior1D_def (n : ℕ) (u : Fin (n + 1) → ℝ) :
    interior1D n u = fun i ↦ u ⟨i.1 + 1, by omega⟩ :=
  rfl

/-- Evaluation formula for `interior1D`. -/
@[simp, grind =]
theorem interior1D_apply (n : ℕ) (u : Fin (n + 1) → ℝ) (i : Fin (n - 1)) :
    interior1D n u i = u ⟨i.1 + 1, by omega⟩ :=
  rfl

/-- Zero-boundary extension of an interior 1D vector `v : Fin (n - 1) → ℝ` to `Fin (n + 1) → ℝ`. -/
def extendZero1D (n : ℕ) (v : Fin (n - 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun k ↦ if hk0 : k.1 = 0 then 0 else if hkn : k.1 < n then v ⟨k.1 - 1, by omega⟩ else 0

/-- Definitional unfolding of `extendZero1D`. -/
theorem extendZero1D_def (n : ℕ) (v : Fin (n - 1) → ℝ) :
    extendZero1D n v =
      fun k ↦ if hk0 : k.1 = 0 then 0 else if hkn : k.1 < n then v ⟨k.1 - 1, by omega⟩ else 0 :=
  rfl

@[simp, grind =]
theorem extendZero1D_zero (n : ℕ) (v : Fin (n - 1) → ℝ) : extendZero1D n v 0 = 0 := by
  simp [extendZero1D_def]

@[simp, grind =]
theorem extendZero1D_last (n : ℕ) (v : Fin (n - 1) → ℝ) :
    extendZero1D n v ⟨n, Nat.lt_succ_self n⟩ = 0 := by
  change (if hk0 : n = 0 then 0 else if hkn : n < n then v ⟨n - 1, by omega⟩ else 0) = 0
  split_ifs with h0 hn
  · rfl
  · exact absurd hn (Nat.lt_irrefl n)
  · rfl

@[simp, grind =]
theorem extendZero1D_interior (n : ℕ) (v : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    extendZero1D n v ⟨i.1 + 1, by omega⟩ = v i := by
  rw [extendZero1D_def]
  have h2 : i.1 + 1 < n := by omega
  simp [h2]

@[simp]
theorem interior1D_extendZero1D (n : ℕ) (v : Fin (n - 1) → ℝ) :
    interior1D n (extendZero1D n v) = v := by
  ext i
  exact extendZero1D_interior n v i

/-- Homogeneous Dirichlet boundary condition `u 0 = 0 ∧ u n = 0` on a 1D nodal grid. -/
def IsDirichletZeroGrid1D {n : ℕ} (u : Fin (n + 1) → ℝ) : Prop :=
  u 0 = 0 ∧ u ⟨n, Nat.lt_succ_self n⟩ = 0

/-- Definitional unfolding of `IsDirichletZeroGrid1D`. -/
theorem isDirichletZeroGrid1D_def {n : ℕ} (u : Fin (n + 1) → ℝ) :
    IsDirichletZeroGrid1D u ↔ u 0 = 0 ∧ u ⟨n, Nat.lt_succ_self n⟩ = 0 :=
  Iff.rfl

/-- `extendZero1D n v` satisfies `IsDirichletZeroGrid1D`. -/
theorem isDirichletZeroGrid1D_extendZero1D (n : ℕ) (v : Fin (n - 1) → ℝ) :
    IsDirichletZeroGrid1D (extendZero1D n v) :=
  ⟨extendZero1D_zero n v, extendZero1D_last n v⟩

/-- Any grid vector satisfying `IsDirichletZeroGrid1D` equals `extendZero1D n (interior1D n u)`. -/
theorem extendZero1D_interior1D {n : ℕ} {u : Fin (n + 1) → ℝ} (hbc : IsDirichletZeroGrid1D u) :
    extendZero1D n (interior1D n u) = u := by
  ext k
  rw [extendZero1D_def]
  by_cases hk0 : k.1 = 0
  · have hk : k = 0 := Fin.ext hk0
    subst hk
    simpa [hk0] using hbc.1.symm
  · by_cases hkn : k.1 < n
    · simp [hk0, hkn, interior1D_apply, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
    · have hk_eq : k.1 = n := Nat.le_antisymm (Nat.lt_succ_iff.mp k.isLt) (Nat.le_of_not_lt hkn)
      have hk : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk_eq
      subst hk
      simpa [hk0, hkn] using hbc.2.symm

private lemma dirichletLaplacian1D_mulVec_stencil (m : ℕ) (h : ℝ) (v : Fin m → ℝ) (i : Fin m) :
    (Matrix.dirichletLaplacian1D m h *ᵥ v) i =
      -((if hi : i.1 + 1 < m then v ⟨i.1 + 1, hi⟩ else 0) - 2 * v i +
          (if hi : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0)) / h ^ 2 := by
  let vR : ℝ := if hi : i.1 + 1 < m then v ⟨i.1 + 1, hi⟩ else 0
  let vL : ℝ := if hi : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0
  have h1 : (∑ j : Fin m, (if i.1 = j.1 then (2 : ℝ) else 0) * v j) = 2 * v i := by
    have hpt : ∀ j : Fin m, (if i.1 = j.1 then (2 : ℝ) else 0) * v j =
        if j = i then 2 * v j else 0 := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, show i.1 ≠ j.1 from fun he ↦ hj (Fin.ext he.symm)]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : (∑ j : Fin m, (if i.1 + 1 = j.1 then (-1 : ℝ) else 0) * v j) = -vR := by
    by_cases hi : i.1 + 1 < m
    · let jR : Fin m := ⟨i.1 + 1, hi⟩
      have hjR : vR = v jR := by dsimp [vR]; rw [dite_eq_left_of_eq_true (eq_true hi)]
      have hpt : ∀ j : Fin m, (if i.1 + 1 = j.1 then (-1 : ℝ) else 0) * v j =
          if j = jR then -v j else 0 := fun j ↦ by
        by_cases hj : j = jR
        · subst hj; simp [jR]
        · simp [hj, show i.1 + 1 ≠ j.1 from fun he ↦ hj (Fin.ext he.symm)]
      rw [hjR]
      simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have hvR : vR = 0 := by dsimp [vR]; rw [dite_eq_right_of_eq_false (eq_false hi)]
      have hpt : ∀ j : Fin m, (if i.1 + 1 = j.1 then (-1 : ℝ) else 0) * v j = 0 := fun j ↦ by
        simp [show i.1 + 1 ≠ j.1 from fun he ↦ hi (he ▸ j.isLt)]
      rw [hvR, neg_zero]
      simp [hpt]
  have h3 : (∑ j : Fin m, (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) * v j) = -vL := by
    by_cases hi : 0 < i.1
    · let jL : Fin m := ⟨i.1 - 1, by omega⟩
      have hjL : vL = v jL := by dsimp [vL]; rw [dite_eq_left_of_eq_true (eq_true hi)]
      have hpt : ∀ j : Fin m, (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) * v j =
          if j = jL then -v j else 0 := fun j ↦ by
        by_cases hj : j = jL
        · subst hj; simp [jL, Nat.sub_add_cancel hi]
        · simp [hj, show j.1 + 1 ≠ i.1 from fun he ↦ hj (Fin.ext (by dsimp [jL]; omega))]
      rw [hjL]
      simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have hvL : vL = 0 := by dsimp [vL]; rw [dite_eq_right_of_eq_false (eq_false hi)]
      have hpt : ∀ j : Fin m, (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) * v j = 0 := fun j ↦ by
        simp [show j.1 + 1 ≠ i.1 from by omega]
      rw [hvL, neg_zero]
      simp [hpt]
  have hpt : ∀ j : Fin m, Matrix.poissonTridiag m i j * v j =
      (if i.1 = j.1 then (2 : ℝ) else 0) * v j +
        (if i.1 + 1 = j.1 then (-1 : ℝ) else 0) * v j +
        (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) * v j := fun j ↦ by
    rw [Matrix.poissonTridiag_apply]
    by_cases ha : i.1 = j.1
    · simp [ha]
    · by_cases hb : i.1 + 1 = j.1
      · simp [ha, hb, show j.1 + 1 ≠ i.1 from by omega]
      · by_cases hc : j.1 + 1 = i.1 <;> simp [ha, hb, hc]
  have hsum : (∑ j : Fin m, Matrix.poissonTridiag m i j * v j) = 2 * v i - vR - vL := by
    simp_rw [hpt, Finset.sum_add_distrib, h1, h2, h3]
    ring
  simp only [Matrix.mulVec, dotProduct, Matrix.dirichletLaplacian1D_apply, mul_assoc,
    ← Finset.mul_sum, hsum]
  change (1 / h ^ 2) * (2 * v i - vR - vL) = -(vR - 2 * v i + vL) / h ^ 2
  ring

/-- Bridge between `Matrix.dirichletLaplacian1D` and the 3-point second-difference stencil on the
zero-extended full grid `extendZero1D n v`. -/
theorem neg_dirichletLaplacian1D_mulVec_eq_stencil (n : ℕ) (h : ℝ) (v : Fin (n - 1) → ℝ)
    (i : Fin (n - 1)) :
    -(Matrix.dirichletLaplacian1D (n - 1) h *ᵥ v) i =
      (extendZero1D n v ⟨i.1 + 2, by omega⟩ - 2 * extendZero1D n v ⟨i.1 + 1, by omega⟩ +
        extendZero1D n v ⟨i.1, by omega⟩) / h ^ 2 := by
  rw [dirichletLaplacian1D_mulVec_stencil, neg_div, neg_neg, extendZero1D_interior]
  have hR : (if hi : i.1 + 1 < n - 1 then v ⟨i.1 + 1, hi⟩ else 0) =
      extendZero1D n v ⟨i.1 + 2, by omega⟩ := by
    by_cases hi : i.1 + 1 < n - 1
    · rw [dite_eq_left_of_eq_true (eq_true hi)]
      exact (extendZero1D_interior n v ⟨i.1 + 1, hi⟩).symm
    · rw [dite_eq_right_of_eq_false (eq_false hi)]
      have hn : i.1 + 2 = n := by omega
      have hidx : (⟨i.1 + 2, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hn
      rw [hidx, extendZero1D_last]
  have hL : (if hi : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0) =
      extendZero1D n v ⟨i.1, by omega⟩ := by
    by_cases hi : 0 < i.1
    · rw [dite_eq_left_of_eq_true (eq_true hi)]
      have hidx : (⟨i.1, by omega⟩ : Fin (n + 1)) = ⟨(i.1 - 1) + 1, by omega⟩ :=
        Fin.ext (Nat.sub_add_cancel hi).symm
      rw [hidx]
      exact (extendZero1D_interior n v ⟨i.1 - 1, by omega⟩).symm
    · rw [dite_eq_right_of_eq_false (eq_false hi)]
      have hi0 : i.1 = 0 := by omega
      have hidx : (⟨i.1, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext hi0
      rw [hidx, extendZero1D_zero]
  rw [hR, hL]

/-- Bridge between `Matrix.dirichletLaplacian1D` and `centeredSecondDiff` for a function `u : ℝ → ℝ`
vanishing at `0` and `1`. -/
theorem neg_dirichletLaplacian1D_mulVec_eq_centeredSecondDiff (n : ℕ) (u : ℝ → ℝ)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (i : Fin (n - 1)) :
    -(Matrix.dirichletLaplacian1D (n - 1) (fdStep n) *ᵥ
        (fun j : Fin (n - 1) ↦ u (fdNode n (j.1 + 1)))) i =
      centeredSecondDiff u (fdStep n) (fdNode n (i.1 + 1)) := by
  have hn : 1 ≤ n := Nat.one_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt |>.trans_le
    (Nat.sub_le n 1))
  rw [neg_dirichletLaplacian1D_mulVec_eq_stencil, centeredSecondDiff_def]
  have hC : extendZero1D n (fun j ↦ u (fdNode n (j.1 + 1))) ⟨i.1 + 1, by omega⟩ =
      u (fdNode n (i.1 + 1)) :=
    extendZero1D_interior n _ i
  have hR : extendZero1D n (fun j ↦ u (fdNode n (j.1 + 1))) ⟨i.1 + 2, by omega⟩ =
      u (fdNode n (i.1 + 1) + fdStep n) := by
    rw [← fdNode_succ]
    by_cases hi : i.1 + 1 < n - 1
    · have hidx : (⟨i.1 + 2, by omega⟩ : Fin (n + 1)) =
          ⟨(⟨i.1 + 1, hi⟩ : Fin (n - 1)).1 + 1, by omega⟩ := rfl
      rw [hidx, extendZero1D_interior]
    · have him : i.1 + 2 = n := by omega
      have hidx : (⟨i.1 + 2, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext him
      rw [hidx, extendZero1D_last, him, fdNode_self hn, hu1]
  have hL : extendZero1D n (fun j ↦ u (fdNode n (j.1 + 1))) ⟨i.1, by omega⟩ =
      u (fdNode n (i.1 + 1) - fdStep n) := by
    rw [← fdNode_eq_succ_sub_fdStep]
    by_cases hi : 0 < i.1
    · have hidx : (⟨i.1, by omega⟩ : Fin (n + 1)) =
          ⟨(⟨i.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ :=
        Fin.ext (Nat.sub_add_cancel hi).symm
      rw [hidx, extendZero1D_interior]
      simp [Nat.sub_add_cancel hi]
    · have hi0 : i.1 = 0 := by omega
      have hidx : (⟨i.1, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext hi0
      rw [hidx, extendZero1D_zero, hi0, fdNode_zero, hu0]
  rw [hC, hR, hL]

/-- Restriction of a 2D full-grid vector `u : Fin (n + 1) × Fin (n + 1) → ℝ` to the
`(n - 1) × (n - 1)` interior grid. -/
def interior2D (n : ℕ) (u : Fin (n + 1) × Fin (n + 1) → ℝ) :
    Fin (n - 1) × Fin (n - 1) → ℝ :=
  fun p ↦ u (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩)

/-- Definitional unfolding of `interior2D`. -/
theorem interior2D_def (n : ℕ) (u : Fin (n + 1) × Fin (n + 1) → ℝ) :
    interior2D n u = fun p ↦ u (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) :=
  rfl

/-- Evaluation formula for `interior2D`. -/
@[simp, grind =]
theorem interior2D_apply (n : ℕ) (u : Fin (n + 1) × Fin (n + 1) → ℝ)
    (p : Fin (n - 1) × Fin (n - 1)) :
    interior2D n u p = u (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) :=
  rfl

/-- Zero-boundary extension of an interior 2D grid vector `v : Fin (n - 1) × Fin (n - 1) → ℝ`
to `Fin (n + 1) × Fin (n + 1) → ℝ`. -/
def extendZero2D (n : ℕ) (v : Fin (n - 1) × Fin (n - 1) → ℝ) :
    Fin (n + 1) × Fin (n + 1) → ℝ :=
  fun q ↦
    if h10 : q.1.1 = 0 then 0
    else if h1n : q.1.1 < n then
      if h20 : q.2.1 = 0 then 0
      else if h2n : q.2.1 < n then v (⟨q.1.1 - 1, by omega⟩, ⟨q.2.1 - 1, by omega⟩)
      else 0
    else 0

/-- Definitional unfolding of `extendZero2D`. -/
theorem extendZero2D_def (n : ℕ) (v : Fin (n - 1) × Fin (n - 1) → ℝ) :
    extendZero2D n v =
      fun q ↦
        if h10 : q.1.1 = 0 then 0
        else if h1n : q.1.1 < n then
          if h20 : q.2.1 = 0 then 0
          else if h2n : q.2.1 < n then v (⟨q.1.1 - 1, by omega⟩, ⟨q.2.1 - 1, by omega⟩)
          else 0
        else 0 :=
  rfl

@[simp, grind =]
theorem extendZero2D_interior (n : ℕ) (v : Fin (n - 1) × Fin (n - 1) → ℝ)
    (p : Fin (n - 1) × Fin (n - 1)) :
    extendZero2D n v (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) = v p := by
  rw [extendZero2D_def]
  have h1n : p.1.1 + 1 < n := by omega
  have h2n : p.2.1 + 1 < n := by omega
  simp [h1n, h2n]

@[simp]
theorem interior2D_extendZero2D (n : ℕ) (v : Fin (n - 1) × Fin (n - 1) → ℝ) :
    interior2D n (extendZero2D n v) = v := by
  ext p
  exact extendZero2D_interior n v p

/-- Homogeneous Dirichlet boundary condition on the 2D grid `[0, n] × [0, n]`. -/
def IsDirichletZeroGrid2D {n : ℕ} (u : Fin (n + 1) × Fin (n + 1) → ℝ) : Prop :=
  ∀ q : Fin (n + 1) × Fin (n + 1),
    (q.1.1 = 0 ∨ q.1.1 = n ∨ q.2.1 = 0 ∨ q.2.1 = n) → u q = 0

/-- Definitional unfolding of `IsDirichletZeroGrid2D`. -/
theorem isDirichletZeroGrid2D_def {n : ℕ} (u : Fin (n + 1) × Fin (n + 1) → ℝ) :
    IsDirichletZeroGrid2D u ↔
      ∀ q : Fin (n + 1) × Fin (n + 1),
        (q.1.1 = 0 ∨ q.1.1 = n ∨ q.2.1 = 0 ∨ q.2.1 = n) → u q = 0 :=
  Iff.rfl

/-- `extendZero2D n v` satisfies `IsDirichletZeroGrid2D`. -/
theorem isDirichletZeroGrid2D_extendZero2D (n : ℕ) (v : Fin (n - 1) × Fin (n - 1) → ℝ) :
    IsDirichletZeroGrid2D (extendZero2D n v) := by
  intro q hq
  rw [extendZero2D_def]
  rcases hq with h | h | h | h
  · simp [h]
  · simp [h]
  · by_cases h10 : q.1.1 = 0 <;> by_cases h1n : q.1.1 < n <;> simp [h10, h1n, h]
  · by_cases h10 : q.1.1 = 0 <;> by_cases h1n : q.1.1 < n <;> by_cases h20 : q.2.1 = 0 <;>
      simp [h10, h1n, h20, h]

/-- Any 2D grid function satisfying `IsDirichletZeroGrid2D` equals
`extendZero2D n (interior2D n u)`. -/
theorem extendZero2D_interior2D {n : ℕ} {u : Fin (n + 1) × Fin (n + 1) → ℝ}
    (hbc : IsDirichletZeroGrid2D u) :
    extendZero2D n (interior2D n u) = u := by
  ext q
  rw [extendZero2D_def]
  by_cases h10 : q.1.1 = 0
  · simp [h10, hbc q (Or.inl h10)]
  · by_cases h1n : q.1.1 < n
    · by_cases h20 : q.2.1 = 0
      · simp [h10, h1n, h20, hbc q (Or.inr (Or.inr (Or.inl h20)))]
      · by_cases h2n : q.2.1 < n
        · simp [h10, h1n, h20, h2n, interior2D_apply,
            Nat.sub_add_cancel (Nat.pos_of_ne_zero h10),
            Nat.sub_add_cancel (Nat.pos_of_ne_zero h20)]
        · have h2eq : q.2.1 = n := by omega
          simp [h10, h1n, h20, h2n, hbc q (Or.inr (Or.inr (Or.inr h2eq)))]
    · have h1eq : q.1.1 = n := by omega
      simp [h10, h1n, hbc q (Or.inr (Or.inl h1eq))]

/-- Bridge between `NumericalAnalysis.dirichletLaplacian2DApply` and the 2D five-point stencil on
`extendZero2D n v`. -/
theorem neg_dirichletLaplacian2DApply_eq_stencil (n : ℕ) (h₁ h₂ : ℝ)
    (v : Fin (n - 1) × Fin (n - 1) → ℝ) (p : Fin (n - 1) × Fin (n - 1)) :
    -NumericalAnalysis.dirichletLaplacian2DApply (n - 1) (n - 1) h₁ h₂ v p =
      (extendZero2D n v (⟨p.1.1 + 2, by omega⟩, ⟨p.2.1 + 1, by omega⟩) -
          2 * extendZero2D n v (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) +
          extendZero2D n v (⟨p.1.1, by omega⟩, ⟨p.2.1 + 1, by omega⟩)) / h₁ ^ 2 +
        (extendZero2D n v (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 2, by omega⟩) -
          2 * extendZero2D n v (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) +
          extendZero2D n v (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1, by omega⟩)) / h₂ ^ 2 := by
  rw [NumericalAnalysis.dirichletLaplacian2DApply_def, extendZero2D_interior]
  have hXp : (if h : p.1.1 + 1 < n - 1 then v (⟨p.1.1 + 1, h⟩, p.2) else 0) =
      extendZero2D n v (⟨p.1.1 + 2, by omega⟩, ⟨p.2.1 + 1, by omega⟩) := by
    by_cases h : p.1.1 + 1 < n - 1
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      exact (extendZero2D_interior n v (⟨p.1.1 + 1, h⟩, p.2)).symm
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      have hn : p.1.1 + 2 = n := by omega
      exact (isDirichletZeroGrid2D_extendZero2D n v _ (Or.inr (Or.inl hn))).symm
  have hXm : (if h : 0 < p.1.1 then v (⟨p.1.1 - 1, by omega⟩, p.2) else 0) =
      extendZero2D n v (⟨p.1.1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) := by
    by_cases h : 0 < p.1.1
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      have hidx : (⟨p.1.1, by omega⟩ : Fin (n + 1)) =
          ⟨(⟨p.1.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ :=
        Fin.ext (Nat.sub_add_cancel h).symm
      rw [hidx]
      exact (extendZero2D_interior n v (⟨p.1.1 - 1, by omega⟩, p.2)).symm
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      have hp0 : p.1.1 = 0 := by omega
      exact (isDirichletZeroGrid2D_extendZero2D n v _ (Or.inl hp0)).symm
  have hYp : (if h : p.2.1 + 1 < n - 1 then v (p.1, ⟨p.2.1 + 1, h⟩) else 0) =
      extendZero2D n v (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 2, by omega⟩) := by
    by_cases h : p.2.1 + 1 < n - 1
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      exact (extendZero2D_interior n v (p.1, ⟨p.2.1 + 1, h⟩)).symm
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      have hn : p.2.1 + 2 = n := by omega
      exact (isDirichletZeroGrid2D_extendZero2D n v _ (Or.inr (Or.inr (Or.inr hn)))).symm
  have hYm : (if h : 0 < p.2.1 then v (p.1, ⟨p.2.1 - 1, by omega⟩) else 0) =
      extendZero2D n v (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1, by omega⟩) := by
    by_cases h : 0 < p.2.1
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      have hidx : (⟨p.2.1, by omega⟩ : Fin (n + 1)) =
          ⟨(⟨p.2.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ :=
        Fin.ext (Nat.sub_add_cancel h).symm
      rw [hidx]
      exact (extendZero2D_interior n v (p.1, ⟨p.2.1 - 1, by omega⟩)).symm
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      have hp0 : p.2.1 = 0 := by omega
      exact (isDirichletZeroGrid2D_extendZero2D n v _ (Or.inr (Or.inr (Or.inl hp0)))).symm
  rw [hXp, hXm, hYp, hYm]
  ring

/-- Bridge between `NumericalAnalysis.dirichletLaplacian2DApply` and the sum of 1D
`centeredSecondDiff` operators in `x` and `y` for a function `u : ℝ × ℝ → ℝ` vanishing on
`∂([0, 1]²)`. -/
theorem neg_dirichletLaplacian2DApply_eq_centeredSecondDiff (n : ℕ) (u : ℝ × ℝ → ℝ)
    (hbc_left : ∀ y ∈ Set.Icc (0 : ℝ) 1, u (0, y) = 0)
    (hbc_right : ∀ y ∈ Set.Icc (0 : ℝ) 1, u (1, y) = 0)
    (hbc_bot : ∀ x ∈ Set.Icc (0 : ℝ) 1, u (x, 0) = 0)
    (hbc_top : ∀ x ∈ Set.Icc (0 : ℝ) 1, u (x, 1) = 0)
    (p : Fin (n - 1) × Fin (n - 1)) :
    let h := fdStep n
    let x := fdNode n (p.1.1 + 1)
    let y := fdNode n (p.2.1 + 1)
    (-NumericalAnalysis.dirichletLaplacian2DApply (n - 1) (n - 1) h h
        (fun q : Fin (n - 1) × Fin (n - 1) ↦
          u (fdNode n (q.1.1 + 1), fdNode n (q.2.1 + 1))) p) =
      centeredSecondDiff (fun s ↦ u (s, y)) h x +
        centeredSecondDiff (fun t ↦ u (x, t)) h y := by
  intro h x y
  have hn : 1 ≤ n := Nat.one_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt |>.trans_le
    (Nat.sub_le n 1))
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := fdNode_mem_unitInterval (by omega)
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := fdNode_mem_unitInterval (by omega)
  rw [neg_dirichletLaplacian2DApply_eq_stencil, centeredSecondDiff_def, centeredSecondDiff_def]
  let g : Fin (n - 1) × Fin (n - 1) → ℝ :=
    fun q ↦ u (fdNode n (q.1.1 + 1), fdNode n (q.2.1 + 1))
  have hC : extendZero2D n g (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) = u (x, y) :=
    extendZero2D_interior n g p
  have hXp : extendZero2D n g (⟨p.1.1 + 2, by omega⟩, ⟨p.2.1 + 1, by omega⟩) = u (x + h, y) := by
    change _ = u (fdNode n (p.1.1 + 1) + fdStep n, y)
    rw [← fdNode_succ]
    by_cases hi : p.1.1 + 1 < n - 1
    · exact extendZero2D_interior n g (⟨p.1.1 + 1, hi⟩, p.2)
    · have him : p.1.1 + 2 = n := by omega
      rw [isDirichletZeroGrid2D_extendZero2D n g _ (Or.inr (Or.inl him)), him, fdNode_self hn,
        hbc_right y hy_mem]
  have hXm : extendZero2D n g (⟨p.1.1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) = u (x - h, y) := by
    change _ = u (fdNode n (p.1.1 + 1) - fdStep n, y)
    rw [← fdNode_eq_succ_sub_fdStep]
    by_cases hi : 0 < p.1.1
    · have hidx : (⟨p.1.1, by omega⟩ : Fin (n + 1)) =
          ⟨(⟨p.1.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ :=
        Fin.ext (Nat.sub_add_cancel hi).symm
      rw [hidx, extendZero2D_interior n g (⟨p.1.1 - 1, by omega⟩, p.2)]
      change u (fdNode n (p.1.1 - 1 + 1), y) = u (fdNode n p.1.1, y)
      rw [Nat.sub_add_cancel hi]
    · have hi0 : p.1.1 = 0 := by omega
      rw [isDirichletZeroGrid2D_extendZero2D n g _ (Or.inl hi0), hi0, fdNode_zero,
        hbc_left y hy_mem]
  have hYp : extendZero2D n g (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 2, by omega⟩) = u (x, y + h) := by
    change _ = u (x, fdNode n (p.2.1 + 1) + fdStep n)
    rw [← fdNode_succ]
    by_cases hj : p.2.1 + 1 < n - 1
    · exact extendZero2D_interior n g (p.1, ⟨p.2.1 + 1, hj⟩)
    · have hjm : p.2.1 + 2 = n := by omega
      rw [isDirichletZeroGrid2D_extendZero2D n g _ (Or.inr (Or.inr (Or.inr hjm))), hjm,
        fdNode_self hn, hbc_top x hx_mem]
  have hYm : extendZero2D n g (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1, by omega⟩) = u (x, y - h) := by
    change _ = u (x, fdNode n (p.2.1 + 1) - fdStep n)
    rw [← fdNode_eq_succ_sub_fdStep]
    by_cases hj : 0 < p.2.1
    · have hidx : (⟨p.2.1, by omega⟩ : Fin (n + 1)) =
          ⟨(⟨p.2.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ :=
        Fin.ext (Nat.sub_add_cancel hj).symm
      rw [hidx, extendZero2D_interior n g (p.1, ⟨p.2.1 - 1, by omega⟩)]
      change u (x, fdNode n (p.2.1 - 1 + 1)) = u (x, fdNode n p.2.1)
      rw [Nat.sub_add_cancel hj]
    · have hj0 : p.2.1 = 0 := by omega
      rw [isDirichletZeroGrid2D_extendZero2D n g _ (Or.inr (Or.inr (Or.inl hj0))), hj0,
        fdNode_zero, hbc_bot x hx_mem]
  rw [hC, hXp, hXm, hYp, hYm]

end GridAndStencils

/-! ### 2. General Fréchet Derivative Helper for Diagonal Nonlinearities -/

section FDerivHelpers

private lemma hasFDerivAt_exp_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ℝ) (u : ι → ℝ) :
    HasFDerivAt (fun v : ι → ℝ ↦ fun i : ι ↦ C * Real.exp (v i))
      (Matrix.toLin' (Matrix.diagonal (fun i ↦ C * Real.exp (u i)))).toContinuousLinearMap u := by
  rw [hasFDerivAt_pi']
  intro i
  have h1 : HasDerivAt (fun t : ℝ ↦ C * Real.exp t) (C * Real.exp (u i)) (u i) :=
    (Real.hasDerivAt_exp (u i)).const_mul C
  have hproj : HasFDerivAt (fun v : ι → ℝ ↦ v i) (ContinuousLinearMap.proj i) u :=
    hasFDerivAt_apply (𝕜 := ℝ) i u
  have hcomp : HasFDerivAt (fun v : ι → ℝ ↦ C * Real.exp (v i))
      ((ContinuousLinearMap.toSpanSingleton ℝ (C * Real.exp (u i))).comp
        (ContinuousLinearMap.proj i)) u :=
    HasFDerivAt.comp (g := fun t : ℝ ↦ C * Real.exp t) u h1.hasFDerivAt hproj
  refine hcomp.congr_fderiv ?_
  ext v
  simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal, mul_comm]

private lemma hasFDerivAt_linearSubDiagExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (C : ℝ) (u : ι → ℝ) :
    HasFDerivAt (fun v : ι → ℝ ↦ -(L *ᵥ v) + fun i : ι ↦ C * Real.exp (v i))
      (Matrix.toLin' (-L + Matrix.diagonal (fun i ↦ C * Real.exp (u i)))).toContinuousLinearMap
      u := by
  have hL : HasFDerivAt (fun v : ι → ℝ ↦ -(L *ᵥ v))
      (Matrix.toLin' (-L)).toContinuousLinearMap u := by
    have hlin : (fun v : ι → ℝ ↦ -(L *ᵥ v)) = (Matrix.toLin' (-L)).toContinuousLinearMap := by
      ext v i
      simp [Matrix.toLin'_apply]
    rw [hlin]
    exact (Matrix.toLin' (-L)).toContinuousLinearMap.hasFDerivAt
  have hsum := hL.add (hasFDerivAt_exp_pi C u)
  refine hsum.congr_fderiv ?_
  ext v i
  simp [Matrix.toLin'_apply]

end FDerivHelpers

/-! ### 3. One-Dimensional Bratu Finite Difference System -/

section Bratu1D

/-- Full-grid residual of the 1D Bratu finite difference system at interior index `i : Fin (n - 1)`
(representing grid node `k = i + 1 ∈ {1, ..., n - 1}`):
`(u_{i+2} - 2 u_{i+1} + u_i) / h^2 + C * exp(u_{i+1})`, where `h = 1 / n`. -/
noncomputable def bratuFD1DResidual (n : ℕ) (C : ℝ) (u : Fin (n + 1) → ℝ)
    (i : Fin (n - 1)) : ℝ :=
  (u ⟨i.1 + 2, by omega⟩ - 2 * u ⟨i.1 + 1, by omega⟩ + u ⟨i.1, by omega⟩) / (fdStep n) ^ 2 +
    C * Real.exp (u ⟨i.1 + 1, by omega⟩)

/-- Definitional unfolding of `bratuFD1DResidual`. -/
theorem bratuFD1DResidual_def (n : ℕ) (C : ℝ) (u : Fin (n + 1) → ℝ) (i : Fin (n - 1)) :
    bratuFD1DResidual n C u i =
      (u ⟨i.1 + 2, by omega⟩ - 2 * u ⟨i.1 + 1, by omega⟩ + u ⟨i.1, by omega⟩) / (fdStep n) ^ 2 +
        C * Real.exp (u ⟨i.1 + 1, by omega⟩) :=
  rfl

/-- Evaluation formula for `bratuFD1DResidual`. -/
@[simp, grind =]
theorem bratuFD1DResidual_apply (n : ℕ) (C : ℝ) (u : Fin (n + 1) → ℝ) (i : Fin (n - 1)) :
    bratuFD1DResidual n C u i =
      (u ⟨i.1 + 2, by omega⟩ - 2 * u ⟨i.1 + 1, by omega⟩ + u ⟨i.1, by omega⟩) / (fdStep n) ^ 2 +
        C * Real.exp (u ⟨i.1 + 1, by omega⟩) :=
  rfl

/-- Reduced `(n - 1)`-variable interior nonlinear map of the 1D Bratu finite difference system,
incorporating homogeneous Dirichlet boundary values via `Matrix.dirichletLaplacian1D`. -/
noncomputable def bratuFD1DInteriorMap (n : ℕ) (C : ℝ) (u : Fin (n - 1) → ℝ) :
    Fin (n - 1) → ℝ :=
  -(Matrix.dirichletLaplacian1D (n - 1) (fdStep n) *ᵥ u) + fun i ↦ C * Real.exp (u i)

/-- Definitional unfolding of `bratuFD1DInteriorMap`. -/
theorem bratuFD1DInteriorMap_def (n : ℕ) (C : ℝ) (u : Fin (n - 1) → ℝ) :
    bratuFD1DInteriorMap n C u =
      -(Matrix.dirichletLaplacian1D (n - 1) (fdStep n) *ᵥ u) + fun i ↦ C * Real.exp (u i) :=
  rfl

/-- Component formula for `bratuFD1DInteriorMap`. -/
@[simp, grind =]
theorem bratuFD1DInteriorMap_apply (n : ℕ) (C : ℝ) (u : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    bratuFD1DInteriorMap n C u i =
      -(Matrix.dirichletLaplacian1D (n - 1) (fdStep n) *ᵥ u) i + C * Real.exp (u i) :=
  rfl

/-- Exact equivalence between `bratuFD1DInteriorMap n C v` and `bratuFD1DResidual n C` on the
zero-boundary extension `extendZero1D n v`. -/
theorem bratuFD1DInteriorMap_eq_bratuFD1DResidual_extendZero (n : ℕ) (C : ℝ)
    (v : Fin (n - 1) → ℝ) :
    bratuFD1DInteriorMap n C v = bratuFD1DResidual n C (extendZero1D n v) := by
  ext i
  rw [bratuFD1DInteriorMap_apply, neg_dirichletLaplacian1D_mulVec_eq_stencil,
    bratuFD1DResidual_apply, extendZero1D_interior]

/-- Exact equivalence between `bratuFD1DResidual n C u` and
`bratuFD1DInteriorMap n C (interior1D n u)` under `IsDirichletZeroGrid1D u`. -/
theorem bratuFD1DResidual_eq_bratuFD1DInteriorMap {n : ℕ} (C : ℝ) {u : Fin (n + 1) → ℝ}
    (hbc : IsDirichletZeroGrid1D u) :
    bratuFD1DResidual n C u = bratuFD1DInteriorMap n C (interior1D n u) := by
  rw [bratuFD1DInteriorMap_eq_bratuFD1DResidual_extendZero, extendZero1D_interior1D hbc]

/-- Exact `(n - 1) × (n - 1)` Jacobian matrix of `bratuFD1DInteriorMap n C` at `u`:
`J(u) = -L_{n-1, h} + diag(C * exp(u_i))`. -/
noncomputable def bratuFD1DJacobian (n : ℕ) (C : ℝ) (u : Fin (n - 1) → ℝ) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  -Matrix.dirichletLaplacian1D (n - 1) (fdStep n) +
    Matrix.diagonal (fun i ↦ C * Real.exp (u i))

/-- Definitional unfolding of `bratuFD1DJacobian`. -/
theorem bratuFD1DJacobian_def (n : ℕ) (C : ℝ) (u : Fin (n - 1) → ℝ) :
    bratuFD1DJacobian n C u =
      -Matrix.dirichletLaplacian1D (n - 1) (fdStep n) +
        Matrix.diagonal (fun i ↦ C * Real.exp (u i)) :=
  rfl

/-- Entry formula for `bratuFD1DJacobian`. -/
@[simp, grind =]
theorem bratuFD1DJacobian_apply (n : ℕ) (C : ℝ) (u : Fin (n - 1) → ℝ) (i j : Fin (n - 1)) :
    bratuFD1DJacobian n C u i j =
      -Matrix.dirichletLaplacian1D (n - 1) (fdStep n) i j +
        Matrix.diagonal (fun k ↦ C * Real.exp (u k)) i j :=
  rfl

/-- `bratuFD1DJacobian n C u` is symmetric for every `n`, `C`, and `u`. -/
theorem isSymm_bratuFD1DJacobian (n : ℕ) (C : ℝ) (u : Fin (n - 1) → ℝ) :
    (bratuFD1DJacobian n C u).IsSymm :=
  (Matrix.isSymm_dirichletLaplacian1D (n - 1) (fdStep n)).neg.add
    (Matrix.isSymm_diagonal _)

/-- Exact Fréchet derivative of `bratuFD1DInteriorMap n C` at `u`, realized by the continuous
linear map associated to `bratuFD1DJacobian n C u`. -/
theorem hasFDerivAt_bratuFD1DInteriorMap (n : ℕ) (C : ℝ) (u : Fin (n - 1) → ℝ) :
    HasFDerivAt (bratuFD1DInteriorMap n C)
      (Matrix.toLin' (bratuFD1DJacobian n C u)).toContinuousLinearMap u := by
  have hfun : bratuFD1DInteriorMap n C =
      fun v ↦ -(Matrix.dirichletLaplacian1D (n - 1) (fdStep n) *ᵥ v) +
        fun i ↦ C * Real.exp (v i) :=
    funext (bratuFD1DInteriorMap_def n C)
  rw [hfun, bratuFD1DJacobian_def]
  exact hasFDerivAt_linearSubDiagExp (Matrix.dirichletLaplacian1D (n - 1) (fdStep n)) C u

/-- Number of unknown interior values and Jacobian dimension for the 1D Bratu FD system. -/
theorem card_bratuFD1D_unknowns (n : ℕ) : Fintype.card (Fin (n - 1)) = n - 1 :=
  Fintype.card_fin (n - 1)

/-- Second-order `O(h²)` truncation consistency of `bratuFD1DResidual` on any `C⁴` function `u`
on `[0, 1]` with `|u⁽⁴⁾| ≤ M₄`: at each interior node `x_k = fdNode n (i + 1)`, the finite
difference residual approximates `u''(x_k) + C * exp(u(x_k))` within `(M₄ / 12) * (1 / n)²`. -/
theorem bratuFD1DResidual_consistency (n : ℕ) (C : ℝ) {u : ℝ → ℝ} {M₄ : ℝ}
    (hu : ContDiffOn ℝ 4 u (Set.Icc 0 1))
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 4 u t| ≤ M₄) (i : Fin (n - 1)) :
    let x := fdNode n (i.1 + 1)
    |bratuFD1DResidual n C (fun k ↦ u (fdNode n k)) i -
        (iteratedDeriv 2 u x + C * Real.exp (u x))| ≤
      (M₄ / 12) * (1 / (n : ℝ)) ^ 2 := by
  intro x
  have hn : 1 ≤ n := Nat.one_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt |>.trans_le
    (Nat.sub_le n 1))
  have hh_pos : 0 < fdStep n := fdStep_pos hn
  have hx_lo : 0 ≤ x - fdStep n := by
    rw [← fdNode_eq_succ_sub_fdStep]
    exact (fdNode_mem_unitInterval (by omega)).1
  have hx_hi : x + fdStep n ≤ 1 := by
    rw [← fdNode_succ]
    exact (fdNode_mem_unitInterval (by omega)).2
  have hsub : Set.Icc (x - fdStep n) (x + fdStep n) ⊆ Set.Icc 0 1 :=
    Set.Icc_subset_Icc hx_lo hx_hi
  have hdiff : bratuFD1DResidual n C (fun k ↦ u (fdNode n k)) i -
      (iteratedDeriv 2 u x + C * Real.exp (u x)) =
      (u (x + fdStep n) - 2 * u x + u (x - fdStep n)) / (fdStep n) ^ 2 -
        iteratedDeriv 2 u x := by
    rw [bratuFD1DResidual_apply]
    have hp : (⟨i.1 + 2, by omega⟩ : Fin (n + 1)).1 = i.1 + 2 := rfl
    have hc : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)).1 = i.1 + 1 := rfl
    have hm : (⟨i.1, by omega⟩ : Fin (n + 1)).1 = i.1 := rfl
    have hL : fdNode n i.1 = x - fdStep n := fdNode_eq_succ_sub_fdStep n i.1
    have hR : fdNode n (i.1 + 2) = x + fdStep n := fdNode_succ n (i.1 + 1)
    rw [hp, hc, hm, hL, hR]
    change (u (x + fdStep n) - 2 * u x + u (x - fdStep n)) / (fdStep n) ^ 2 +
        C * Real.exp (u x) - (iteratedDeriv 2 u x + C * Real.exp (u x)) = _
    ring
  rw [hdiff, ← fdStep_def]
  exact NumericalAnalysis.centeredSecondDiff_sub_iteratedDeriv_two_le hh_pos (hu.mono hsub)
    fun t ht ↦ hM t (hsub ht)

/-- Second-order `O(h²)` truncation consistency of `bratuFD1DInteriorMap` on any `C⁴` function
`u` on `[0, 1]` satisfying homogeneous Dirichlet boundary conditions `u 0 = 0 ∧ u 1 = 0`. -/
theorem bratuFD1D_consistency (n : ℕ) (C : ℝ) {u : ℝ → ℝ} {M₄ : ℝ}
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (hu : ContDiffOn ℝ 4 u (Set.Icc 0 1))
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 4 u t| ≤ M₄) (i : Fin (n - 1)) :
    let x := fdNode n (i.1 + 1)
    |bratuFD1DInteriorMap n C (fun j ↦ u (fdNode n (j.1 + 1))) i -
        (iteratedDeriv 2 u x + C * Real.exp (u x))| ≤
      (M₄ / 12) * (1 / (n : ℝ)) ^ 2 := by
  intro x
  have hn : 1 ≤ n := Nat.one_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt |>.trans_le
    (Nat.sub_le n 1))
  have hbc : IsDirichletZeroGrid1D (fun k : Fin (n + 1) ↦ u (fdNode n k.1)) := by
    refine ⟨?_, ?_⟩
    · simp [hu0]
    · change u (fdNode n n) = 0
      rw [fdNode_self hn, hu1]
  have heq :
      bratuFD1DInteriorMap n C (fun j ↦ u (fdNode n (j.1 + 1))) i =
        bratuFD1DResidual n C (fun k ↦ u (fdNode n k)) i := by
    have hres := congr_fun (bratuFD1DResidual_eq_bratuFD1DInteriorMap C hbc) i
    change bratuFD1DResidual n C (fun k ↦ u (fdNode n k.1)) i =
      bratuFD1DInteriorMap n C (fun j ↦ u (fdNode n (j.1 + 1))) i at hres
    exact hres.symm
  rw [heq]
  exact bratuFD1DResidual_consistency n C hu hM i

end Bratu1D

/-! ### 4. Two-Dimensional Bratu Finite Difference System -/

section Bratu2D

/-- Full-grid residual of the 2D Bratu five-point finite difference system at interior index
`p = (i, j) : Fin (n - 1) × Fin (n - 1)`:
`(u_{i+2,j+1} - 2 u_{i+1,j+1} + u_{i,j+1}) / h^2`
`+ (u_{i+1,j+2} - 2 u_{i+1,j+1} + u_{i+1,j}) / h^2 + C * exp(u_{i+1,j+1})`. -/
noncomputable def bratuFD2DResidual (n : ℕ) (C : ℝ) (u : Fin (n + 1) × Fin (n + 1) → ℝ)
    (p : Fin (n - 1) × Fin (n - 1)) : ℝ :=
  (u (⟨p.1.1 + 2, by omega⟩, ⟨p.2.1 + 1, by omega⟩) -
      2 * u (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) +
      u (⟨p.1.1, by omega⟩, ⟨p.2.1 + 1, by omega⟩)) / (fdStep n) ^ 2 +
    (u (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 2, by omega⟩) -
      2 * u (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) +
      u (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1, by omega⟩)) / (fdStep n) ^ 2 +
    C * Real.exp (u (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩))

/-- Definitional unfolding of `bratuFD2DResidual`. -/
theorem bratuFD2DResidual_def (n : ℕ) (C : ℝ) (u : Fin (n + 1) × Fin (n + 1) → ℝ)
    (p : Fin (n - 1) × Fin (n - 1)) :
    bratuFD2DResidual n C u p =
      (u (⟨p.1.1 + 2, by omega⟩, ⟨p.2.1 + 1, by omega⟩) -
          2 * u (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) +
          u (⟨p.1.1, by omega⟩, ⟨p.2.1 + 1, by omega⟩)) / (fdStep n) ^ 2 +
        (u (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 2, by omega⟩) -
          2 * u (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) +
          u (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1, by omega⟩)) / (fdStep n) ^ 2 +
        C * Real.exp (u (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩)) :=
  rfl

/-- Evaluation formula for `bratuFD2DResidual`. -/
@[simp, grind =]
theorem bratuFD2DResidual_apply (n : ℕ) (C : ℝ) (u : Fin (n + 1) × Fin (n + 1) → ℝ)
    (p : Fin (n - 1) × Fin (n - 1)) :
    bratuFD2DResidual n C u p =
      (u (⟨p.1.1 + 2, by omega⟩, ⟨p.2.1 + 1, by omega⟩) -
          2 * u (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) +
          u (⟨p.1.1, by omega⟩, ⟨p.2.1 + 1, by omega⟩)) / (fdStep n) ^ 2 +
        (u (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 2, by omega⟩) -
          2 * u (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) +
          u (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1, by omega⟩)) / (fdStep n) ^ 2 +
        C * Real.exp (u (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩)) :=
  rfl

/-- Reduced `(n - 1)²`-variable interior nonlinear map of the 2D Bratu finite difference system,
using `NumericalAnalysis.dirichletLaplacian2DApply`. -/
noncomputable def bratuFD2DInteriorMap (n : ℕ) (C : ℝ) (u : Fin (n - 1) × Fin (n - 1) → ℝ) :
    Fin (n - 1) × Fin (n - 1) → ℝ :=
  -NumericalAnalysis.dirichletLaplacian2DApply (n - 1) (n - 1) (fdStep n) (fdStep n) u +
    fun p ↦ C * Real.exp (u p)

/-- Definitional unfolding of `bratuFD2DInteriorMap`. -/
theorem bratuFD2DInteriorMap_def (n : ℕ) (C : ℝ) (u : Fin (n - 1) × Fin (n - 1) → ℝ) :
    bratuFD2DInteriorMap n C u =
      -NumericalAnalysis.dirichletLaplacian2DApply (n - 1) (n - 1) (fdStep n) (fdStep n) u +
        fun p ↦ C * Real.exp (u p) :=
  rfl

/-- Component formula for `bratuFD2DInteriorMap`. -/
@[simp, grind =]
theorem bratuFD2DInteriorMap_apply (n : ℕ) (C : ℝ) (u : Fin (n - 1) × Fin (n - 1) → ℝ)
    (p : Fin (n - 1) × Fin (n - 1)) :
    bratuFD2DInteriorMap n C u p =
      -NumericalAnalysis.dirichletLaplacian2DApply (n - 1) (n - 1) (fdStep n) (fdStep n) u p +
        C * Real.exp (u p) :=
  rfl

/-- Matrix-vector form of `bratuFD2DInteriorMap` via `dirichletLaplacian2DMatrix`. -/
theorem bratuFD2DInteriorMap_eq_matrix (n : ℕ) (C : ℝ) (u : Fin (n - 1) × Fin (n - 1) → ℝ) :
    bratuFD2DInteriorMap n C u =
      -(NumericalAnalysis.dirichletLaplacian2DMatrix (n - 1) (n - 1) (fdStep n) (fdStep n) *ᵥ u) +
        fun p ↦ C * Real.exp (u p) := by
  rw [bratuFD2DInteriorMap_def,
    NumericalAnalysis.mulVec_dirichletLaplacian2DMatrix_eq_dirichletLaplacian2DApply]

/-- Exact equivalence between `bratuFD2DInteriorMap n C v` and `bratuFD2DResidual n C` on the
zero-boundary extension `extendZero2D n v`. -/
theorem bratuFD2DInteriorMap_eq_bratuFD2DResidual_extendZero (n : ℕ) (C : ℝ)
    (v : Fin (n - 1) × Fin (n - 1) → ℝ) :
    bratuFD2DInteriorMap n C v = bratuFD2DResidual n C (extendZero2D n v) := by
  ext p
  rw [bratuFD2DInteriorMap_apply, neg_dirichletLaplacian2DApply_eq_stencil,
    bratuFD2DResidual_apply, extendZero2D_interior]

/-- Exact equivalence between `bratuFD2DResidual n C u` and
`bratuFD2DInteriorMap n C (interior2D n u)` under `IsDirichletZeroGrid2D u`. -/
theorem bratuFD2DResidual_eq_bratuFD2DInteriorMap {n : ℕ} (C : ℝ)
    {u : Fin (n + 1) × Fin (n + 1) → ℝ} (hbc : IsDirichletZeroGrid2D u) :
    bratuFD2DResidual n C u = bratuFD2DInteriorMap n C (interior2D n u) := by
  rw [bratuFD2DInteriorMap_eq_bratuFD2DResidual_extendZero, extendZero2D_interior2D hbc]

/-- Exact `(n - 1)² × (n - 1)²` Jacobian matrix of `bratuFD2DInteriorMap n C` at `u`:
`J(u) = -L_{n-1,n-1,h,h} + diag(C * exp(u_p))`. -/
noncomputable def bratuFD2DJacobian (n : ℕ) (C : ℝ) (u : Fin (n - 1) × Fin (n - 1) → ℝ) :
    Matrix (Fin (n - 1) × Fin (n - 1)) (Fin (n - 1) × Fin (n - 1)) ℝ :=
  -NumericalAnalysis.dirichletLaplacian2DMatrix (n - 1) (n - 1) (fdStep n) (fdStep n) +
    Matrix.diagonal (fun p ↦ C * Real.exp (u p))

/-- Definitional unfolding of `bratuFD2DJacobian`. -/
theorem bratuFD2DJacobian_def (n : ℕ) (C : ℝ) (u : Fin (n - 1) × Fin (n - 1) → ℝ) :
    bratuFD2DJacobian n C u =
      -NumericalAnalysis.dirichletLaplacian2DMatrix (n - 1) (n - 1) (fdStep n) (fdStep n) +
        Matrix.diagonal (fun p ↦ C * Real.exp (u p)) :=
  rfl

/-- Entry formula for `bratuFD2DJacobian`. -/
@[simp, grind =]
theorem bratuFD2DJacobian_apply (n : ℕ) (C : ℝ) (u : Fin (n - 1) × Fin (n - 1) → ℝ)
    (p q : Fin (n - 1) × Fin (n - 1)) :
    bratuFD2DJacobian n C u p q =
      -NumericalAnalysis.dirichletLaplacian2DMatrix (n - 1) (n - 1) (fdStep n) (fdStep n) p q +
        Matrix.diagonal (fun r ↦ C * Real.exp (u r)) p q :=
  rfl

/-- `bratuFD2DJacobian n C u` is symmetric for every `n`, `C`, and `u`. -/
theorem isSymm_bratuFD2DJacobian (n : ℕ) (C : ℝ) (u : Fin (n - 1) × Fin (n - 1) → ℝ) :
    (bratuFD2DJacobian n C u).IsSymm :=
  (NumericalAnalysis.isSymm_dirichletLaplacian2DMatrix (n - 1) (n - 1) (fdStep n)
    (fdStep n)).neg.add (Matrix.isSymm_diagonal _)

/-- Exact Fréchet derivative of `bratuFD2DInteriorMap n C` at `u`, realized by the continuous
linear map associated to `bratuFD2DJacobian n C u`. -/
theorem hasFDerivAt_bratuFD2DInteriorMap (n : ℕ) (C : ℝ) (u : Fin (n - 1) × Fin (n - 1) → ℝ) :
    HasFDerivAt (bratuFD2DInteriorMap n C)
      (Matrix.toLin' (bratuFD2DJacobian n C u)).toContinuousLinearMap u := by
  have hfun : bratuFD2DInteriorMap n C =
      fun v ↦ -(NumericalAnalysis.dirichletLaplacian2DMatrix (n - 1) (n - 1)
        (fdStep n) (fdStep n) *ᵥ v) + fun p ↦ C * Real.exp (v p) := by
    ext v p
    exact congr_fun (bratuFD2DInteriorMap_eq_matrix n C v) p
  rw [hfun, bratuFD2DJacobian_def]
  exact hasFDerivAt_linearSubDiagExp
    (NumericalAnalysis.dirichletLaplacian2DMatrix (n - 1) (n - 1) (fdStep n) (fdStep n)) C u

/-- Number of unknown interior values and Jacobian dimension for the 2D Bratu FD system. -/
theorem card_bratuFD2D_unknowns (n : ℕ) :
    Fintype.card (Fin (n - 1) × Fin (n - 1)) = (n - 1) ^ 2 := by
  simp [sq]

/-- Second-order `O(h²)` truncation consistency of `bratuFD2DInteriorMap` on `[0, 1]²`:
if `u : ℝ × ℝ → ℝ` vanishes on `∂([0, 1]²)` and is `C⁴` along coordinate lines with fourth
partial derivatives bounded by `M₄`, then `bratuFD2DInteriorMap` approximates
`∂ₓ² u + ∂ᵧ² u + C * exp(u)` at every interior grid point `(x_i, y_j)` within `(M₄ / 6) * (1 / n)²`.
-/
theorem bratuFD2D_consistency (n : ℕ) (C : ℝ) (u : ℝ × ℝ → ℝ) (M₄ : ℝ)
    (hbc_left : ∀ y ∈ Set.Icc (0 : ℝ) 1, u (0, y) = 0)
    (hbc_right : ∀ y ∈ Set.Icc (0 : ℝ) 1, u (1, y) = 0)
    (hbc_bot : ∀ x ∈ Set.Icc (0 : ℝ) 1, u (x, 0) = 0)
    (hbc_top : ∀ x ∈ Set.Icc (0 : ℝ) 1, u (x, 1) = 0)
    (hux : ∀ y ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 4 (fun x ↦ u (x, y)) (Set.Icc 0 1))
    (huy : ∀ x ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 4 (fun y ↦ u (x, y)) (Set.Icc 0 1))
    (hM_x : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv 4 (fun t ↦ u (t, y)) x| ≤ M₄)
    (hM_y : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv 4 (fun t ↦ u (x, t)) y| ≤ M₄)
    (p : Fin (n - 1) × Fin (n - 1)) :
    let x := fdNode n (p.1.1 + 1)
    let y := fdNode n (p.2.1 + 1)
    let uGrid : Fin (n - 1) × Fin (n - 1) → ℝ :=
      fun q ↦ u (fdNode n (q.1.1 + 1), fdNode n (q.2.1 + 1))
    |bratuFD2DInteriorMap n C uGrid p -
        (iteratedDeriv 2 (fun s ↦ u (s, y)) x + iteratedDeriv 2 (fun t ↦ u (x, t)) y +
          C * Real.exp (u (x, y)))| ≤
      (M₄ / 6) * (1 / (n : ℝ)) ^ 2 := by
  intro x y uGrid
  have hn : 1 ≤ n := Nat.one_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt |>.trans_le
    (Nat.sub_le n 1))
  have hstep : fdStep n = 1 / (((n - 1 : ℕ) : ℝ) + 1) := fdStep_eq_interiorStep hn
  have hcoord : ∀ k : ℕ, fdNode n (k + 1) = ((k : ℝ) + 1) * (1 / (((n - 1 : ℕ) : ℝ) + 1)) := by
    intro k
    rw [fdNode_def, ← hstep, fdStep_def]
    push_cast
    ring
  have hx_eq : x = ((p.1 : ℝ) + 1) * (1 / (((n - 1 : ℕ) : ℝ) + 1)) := hcoord p.1.1
  have hy_eq : y = ((p.2 : ℝ) + 1) * (1 / (((n - 1 : ℕ) : ℝ) + 1)) := hcoord p.2.1
  have hgrid_eq : uGrid = fun q : Fin (n - 1) × Fin (n - 1) ↦
      u (((q.1 : ℝ) + 1) * (1 / (((n - 1 : ℕ) : ℝ) + 1)),
         ((q.2 : ℝ) + 1) * (1 / (((n - 1 : ℕ) : ℝ) + 1))) := by
    ext q
    change u (fdNode n (q.1.1 + 1), fdNode n (q.2.1 + 1)) = _
    rw [hcoord q.1.1, hcoord q.2.1]
  have hcons := NumericalAnalysis.dirichletLaplacian2DApply_consistency (n - 1) (n - 1) u M₄
    hbc_left hbc_right hbc_bot hbc_top hux huy hM_x hM_y p.1 p.2
  dsimp only at hcons
  rw [← hx_eq, ← hy_eq, ← hgrid_eq, ← hstep] at hcons
  have hcancel :
      bratuFD2DInteriorMap n C uGrid p -
          (iteratedDeriv 2 (fun s ↦ u (s, y)) x + iteratedDeriv 2 (fun t ↦ u (x, t)) y +
            C * Real.exp (u (x, y))) =
        -(NumericalAnalysis.dirichletLaplacian2DApply (n - 1) (n - 1) (fdStep n) (fdStep n)
            uGrid (p.1, p.2) -
          (-(iteratedDeriv 2 (fun s ↦ u (s, y)) x + iteratedDeriv 2 (fun t ↦ u (x, t)) y))) := by
    rw [bratuFD2DInteriorMap_apply]
    change _ + C * Real.exp (u (x, y)) - _ = _
    ring
  rw [hcancel, abs_neg]
  calc |NumericalAnalysis.dirichletLaplacian2DApply (n - 1) (n - 1) (fdStep n) (fdStep n)
          uGrid (p.1, p.2) -
        (-(iteratedDeriv 2 (fun s ↦ u (s, y)) x + iteratedDeriv 2 (fun t ↦ u (x, t)) y))|
      ≤ (M₄ / 12) * (fdStep n ^ 2 + fdStep n ^ 2) := hcons
    _ = (M₄ / 6) * (1 / (n : ℝ)) ^ 2 := by rw [fdStep_def]; ring

end Bratu2D

/-! ### 5. One-Dimensional Viscous Burgers Finite Difference System -/

section Burgers1D

/-- Full-grid interior residual of the 1D steady-state viscous Burgers finite difference system
at interior index `i : Fin (n - 1)` (grid node `k = i + 1 ∈ {1, ..., n - 1}`):
`ν * (u_{i+2} - 2 u_{i+1} + u_i) / h^2 - u_{i+1} * (u_{i+2} - u_i) / (2 h)`. -/
noncomputable def burgersFDResidual (n : ℕ) (ν : ℝ) (u : Fin (n + 1) → ℝ)
    (i : Fin (n - 1)) : ℝ :=
  let h := fdStep n
  let uL := u ⟨i.1, by omega⟩
  let uC := u ⟨i.1 + 1, by omega⟩
  let uR := u ⟨i.1 + 2, by omega⟩
  ν * (uR - 2 * uC + uL) / h ^ 2 - uC * ((uR - uL) / (2 * h))

/-- Definitional unfolding of `burgersFDResidual`. -/
theorem burgersFDResidual_def (n : ℕ) (ν : ℝ) (u : Fin (n + 1) → ℝ) (i : Fin (n - 1)) :
    burgersFDResidual n ν u i =
      ν * (u ⟨i.1 + 2, by omega⟩ - 2 * u ⟨i.1 + 1, by omega⟩ + u ⟨i.1, by omega⟩) /
          (fdStep n) ^ 2 -
        u ⟨i.1 + 1, by omega⟩ *
          ((u ⟨i.1 + 2, by omega⟩ - u ⟨i.1, by omega⟩) / (2 * fdStep n)) :=
  rfl

/-- Component formula for `burgersFDResidual`. -/
@[simp, grind =]
theorem burgersFDResidual_apply (n : ℕ) (ν : ℝ) (u : Fin (n + 1) → ℝ) (i : Fin (n - 1)) :
    burgersFDResidual n ν u i =
      ν * (u ⟨i.1 + 2, by omega⟩ - 2 * u ⟨i.1 + 1, by omega⟩ + u ⟨i.1, by omega⟩) /
          (fdStep n) ^ 2 -
        u ⟨i.1 + 1, by omega⟩ *
          ((u ⟨i.1 + 2, by omega⟩ - u ⟨i.1, by omega⟩) / (2 * fdStep n)) :=
  rfl

/-- Discrete Dirichlet boundary condition for the 1D Burgers FD system:
`u_0 = ρ` and `u_n = 0`. -/
def IsBurgersFDDirichletBC (n : ℕ) (ρ : ℝ) (u : Fin (n + 1) → ℝ) : Prop :=
  u 0 = ρ ∧ u ⟨n, Nat.lt_succ_self n⟩ = 0

/-- Definitional unfolding of `IsBurgersFDDirichletBC`. -/
theorem isBurgersFDDirichletBC_def (n : ℕ) (ρ : ℝ) (u : Fin (n + 1) → ℝ) :
    IsBurgersFDDirichletBC n ρ u ↔ u 0 = ρ ∧ u ⟨n, Nat.lt_succ_self n⟩ = 0 :=
  Iff.rfl

/-- Discrete mixed Neumann–Dirichlet boundary condition for the 1D Burgers FD system:
`u_0 = u_1 + (1 / n) * φ` and `u_n = 0` (from the forward-difference boundary condition
`(u_1 - u_0) / h = -φ`). -/
def IsBurgersFDMixedBC (n : ℕ) (φ : ℝ) (u : Fin (n + 1) → ℝ) : Prop :=
  u 0 = u ⟨1 % (n + 1), Nat.mod_lt 1 (Nat.succ_pos n)⟩ + fdStep n * φ ∧
    u ⟨n, Nat.lt_succ_self n⟩ = 0

/-- Definitional unfolding of `IsBurgersFDMixedBC`. -/
theorem isBurgersFDMixedBC_def (n : ℕ) (φ : ℝ) (u : Fin (n + 1) → ℝ) :
    IsBurgersFDMixedBC n φ u ↔
      u 0 = u ⟨1 % (n + 1), Nat.mod_lt 1 (Nat.succ_pos n)⟩ + fdStep n * φ ∧
        u ⟨n, Nat.lt_succ_self n⟩ = 0 :=
  Iff.rfl

/-- For `1 ≤ n`, `IsBurgersFDMixedBC n φ u` is equivalent to the forward-difference condition
`(u_1 - u_0) / fdStep n = -φ` together with `u_n = 0`. -/
theorem isBurgersFDMixedBC_iff_forwardDiff {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) (u : Fin (n + 1) → ℝ) :
    IsBurgersFDMixedBC n φ u ↔
      (u ⟨1, by omega⟩ - u 0) / fdStep n = -φ ∧ u ⟨n, Nat.lt_succ_self n⟩ = 0 := by
  have hmod : (⟨1 % (n + 1), Nat.mod_lt 1 (Nat.succ_pos n)⟩ : Fin (n + 1)) = ⟨1, by omega⟩ := by
    ext
    exact Nat.mod_eq_of_lt (by omega)
  have hh_ne : fdStep n ≠ 0 := (fdStep_pos hn).ne'
  rw [isBurgersFDMixedBC_def, hmod]
  constructor
  · rintro ⟨h0, hn0⟩
    refine ⟨?_, hn0⟩
    rw [h0]
    have : u ⟨1, by omega⟩ - (u ⟨1, by omega⟩ + fdStep n * φ) = -(fdStep n * φ) := by ring
    rw [this, neg_div, mul_div_cancel_left₀ φ hh_ne]
  · rintro ⟨hfd, hn0⟩
    refine ⟨?_, hn0⟩
    have hmul : u ⟨1, by omega⟩ - u 0 = -φ * fdStep n := (div_eq_iff hh_ne).mp hfd
    linarith

private lemma taylorWithinEval_two_eq_sum {f : ℝ → ℝ} {a x : ℝ} (hx : a ≠ x)
    (hf : ContDiffAt ℝ 3 f a) :
    taylorWithinEval f 2 (Set.uIcc a x) a x =
      f a + iteratedDeriv 1 f a * (x - a) +
        (1 / 2 : ℝ) * iteratedDeriv 2 f a * (x - a) ^ 2 := by
  have hu : UniqueDiffOn ℝ (Set.uIcc a x) := uniqueDiffOn_uIcc hx
  have hmem : a ∈ Set.uIcc a x := Set.left_mem_uIcc
  have hid : ∀ k ≤ 2, iteratedDerivWithin k f (Set.uIcc a x) a = iteratedDeriv k f a := by
    intro k hk
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu
        (hf.of_le (by exact_mod_cast Nat.le_succ_of_le hk)) hmem]
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  simp only [smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, inv_one, mul_one,
    hid 0 (by omega), hid 1 (by omega), hid 2 (by omega), iteratedDeriv_zero]
  ring

/-- Second-order centered first-difference truncation error bound via second-order Lagrange Taylor
remainder: if `f` is `C³` on `[a - h, a + h]` with `0 < h` and `|f⁽³⁾| ≤ M₃` on `[a - h, a + h]`,
then `|(f(a + h) - f(a - h)) / (2 h) - f'(a)| ≤ (M₃ / 6) * h²`. -/
theorem centeredFirstDiff_sub_deriv_le {f : ℝ → ℝ} {a h M₃ : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (a - h) (a + h)))
    (hM : ∀ t ∈ Set.Icc (a - h) (a + h), |iteratedDeriv 3 f t| ≤ M₃) :
    |centeredFirstDiff f h a - deriv f a| ≤ (M₃ / 6) * h ^ 2 := by
  have hfa : ContDiffAt ℝ 3 f a :=
    hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hsub_p : Set.uIcc a (a + h) ⊆ Set.Icc (a - h) (a + h) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc (by linarith) le_rfl
  have hsub_m : Set.uIcc a (a - h) ⊆ Set.Icc (a - h) (a + h) := by
    rw [Set.uIcc_of_ge (by linarith)]
    exact Set.Icc_subset_Icc le_rfl (by linarith)
  have hne_p : a ≠ a + h := by linarith
  have hne_m : a ≠ a - h := by linarith
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne_p
    (hf.mono hsub_p)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne_m
    (hf.mono hsub_m)
  rw [taylorWithinEval_two_eq_sum hne_p hfa] at hξ₁
  rw [taylorWithinEval_two_eq_sum hne_m hfa] at hξ₂
  have hξ₁_bound : |iteratedDeriv 3 f ξ₁| ≤ M₃ :=
    hM ξ₁ (hsub_p (Set.Ioo_subset_Icc_self hξ₁_mem))
  have hξ₂_bound : |iteratedDeriv 3 f ξ₂| ≤ M₃ :=
    hM ξ₂ (hsub_m (Set.Ioo_subset_Icc_self hξ₂_mem))
  have hh_ne : h ≠ 0 := hh.ne'
  have hrem1 :
      f (a + h) - (f a + iteratedDeriv 1 f a * h + (1 / 2 : ℝ) * iteratedDeriv 2 f a * h ^ 2) =
        iteratedDeriv 3 f ξ₁ * h ^ 3 / 6 := by
    have hfac : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    simpa only [add_sub_cancel_left, hfac] using hξ₁
  have hrem2 :
      f (a - h) - (f a - iteratedDeriv 1 f a * h + (1 / 2 : ℝ) * iteratedDeriv 2 f a * h ^ 2) =
        -(iteratedDeriv 3 f ξ₂ * h ^ 3 / 6) := by
    have hfac : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    have hsub : (a - h) - a = -h := by ring
    rw [hsub] at hξ₂
    calc f (a - h) - (f a - iteratedDeriv 1 f a * h + (1 / 2 : ℝ) * iteratedDeriv 2 f a * h ^ 2)
        = f (a - h) - (f a + iteratedDeriv 1 f a * (-h) +
            (1 / 2 : ℝ) * iteratedDeriv 2 f a * (-h) ^ 2) := by ring
      _ = iteratedDeriv 3 f ξ₂ * (-h) ^ (2 + 1) / ((2 + 1 : ℕ).factorial : ℝ) := hξ₂
      _ = -(iteratedDeriv 3 f ξ₂ * h ^ 3 / 6) := by rw [hfac]; ring
  have hdiff_eq :
      centeredFirstDiff f h a - deriv f a =
        (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) * h ^ 2 / 12 := by
    rw [centeredFirstDiff_def, ← iteratedDeriv_one (f := f)]
    have hsub :
        f (a + h) - f (a - h) - 2 * h * iteratedDeriv 1 f a =
          (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) * h ^ 3 / 6 := by
      linarith
    field_simp
    linarith
  rw [hdiff_eq, abs_div, abs_mul, abs_pow, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  calc |iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂| * h ^ 2 / 12
      ≤ (|iteratedDeriv 3 f ξ₁| + |iteratedDeriv 3 f ξ₂|) * h ^ 2 / 12 := by
        gcongr
        exact abs_add_le _ _
    _ ≤ (M₃ + M₃) * h ^ 2 / 12 := by gcongr
    _ = (M₃ / 6) * h ^ 2 := by ring

/-- Pointwise `O(h²)` interior truncation error bound for the 1D viscous Burgers finite difference
residual `burgersFDResidual` on any `C⁴` function `u` on `[0, 1]`. -/
theorem burgersFD_interior_consistency (n : ℕ) (ν : ℝ) {u : ℝ → ℝ} {M₃ M₄ : ℝ}
    (hu : ContDiffOn ℝ 4 u (Set.Icc 0 1))
    (hM₃ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 3 u t| ≤ M₃)
    (hM₄ : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 4 u t| ≤ M₄)
    (i : Fin (n - 1)) :
    let x := fdNode n (i.1 + 1)
    |burgersFDResidual n ν (fun k ↦ u (fdNode n k)) i -
        (ν * iteratedDeriv 2 u x - u x * deriv u x)| ≤
      (|ν| * (M₄ / 12) + |u x| * (M₃ / 6)) * (1 / (n : ℝ)) ^ 2 := by
  intro x
  have hn : 1 ≤ n := Nat.one_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt |>.trans_le
    (Nat.sub_le n 1))
  have hh_pos : 0 < fdStep n := fdStep_pos hn
  have hx_lo : 0 ≤ x - fdStep n := by
    rw [← fdNode_eq_succ_sub_fdStep]
    exact (fdNode_mem_unitInterval (by omega)).1
  have hx_hi : x + fdStep n ≤ 1 := by
    rw [← fdNode_succ]
    exact (fdNode_mem_unitInterval (by omega)).2
  have hsub : Set.Icc (x - fdStep n) (x + fdStep n) ⊆ Set.Icc 0 1 :=
    Set.Icc_subset_Icc hx_lo hx_hi
  have h2 := NumericalAnalysis.centeredSecondDiff_sub_iteratedDeriv_two_le hh_pos (hu.mono hsub)
    fun t ht ↦ hM₄ t (hsub ht)
  have h1 := centeredFirstDiff_sub_deriv_le hh_pos ((hu.of_le (by norm_num)).mono hsub)
    fun t ht ↦ hM₃ t (hsub ht)
  have hdecomp :
      burgersFDResidual n ν (fun k ↦ u (fdNode n k)) i -
          (ν * iteratedDeriv 2 u x - u x * deriv u x) =
        ν * ((u (x + fdStep n) - 2 * u x + u (x - fdStep n)) / (fdStep n) ^ 2 -
            iteratedDeriv 2 u x) -
          u x * (centeredFirstDiff u (fdStep n) x - deriv u x) := by
    rw [burgersFDResidual_apply, centeredFirstDiff_def]
    have hp : (⟨i.1 + 2, by omega⟩ : Fin (n + 1)).1 = i.1 + 2 := rfl
    have hc : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)).1 = i.1 + 1 := rfl
    have hm : (⟨i.1, by omega⟩ : Fin (n + 1)).1 = i.1 := rfl
    have hL : fdNode n i.1 = x - fdStep n := fdNode_eq_succ_sub_fdStep n i.1
    have hR : fdNode n (i.1 + 2) = x + fdStep n := fdNode_succ n (i.1 + 1)
    rw [hp, hc, hm, hL, hR]
    change ν * (u (x + fdStep n) - 2 * u x + u (x - fdStep n)) / (fdStep n) ^ 2 -
        u x * ((u (x + fdStep n) - u (x - fdStep n)) / (2 * fdStep n)) -
        (ν * iteratedDeriv 2 u x - u x * deriv u x) = _
    ring
  rw [hdecomp, ← fdStep_def]
  calc |ν * ((u (x + fdStep n) - 2 * u x + u (x - fdStep n)) / (fdStep n) ^ 2 -
            iteratedDeriv 2 u x) -
          u x * (centeredFirstDiff u (fdStep n) x - deriv u x)|
      ≤ |ν * ((u (x + fdStep n) - 2 * u x + u (x - fdStep n)) / (fdStep n) ^ 2 -
            iteratedDeriv 2 u x)| +
          |u x * (centeredFirstDiff u (fdStep n) x - deriv u x)| := abs_sub _ _
    _ = |ν| * |(u (x + fdStep n) - 2 * u x + u (x - fdStep n)) / (fdStep n) ^ 2 -
            iteratedDeriv 2 u x| +
          |u x| * |centeredFirstDiff u (fdStep n) x - deriv u x| := by
        rw [abs_mul, abs_mul]
    _ ≤ |ν| * ((M₄ / 12) * (fdStep n) ^ 2) + |u x| * ((M₃ / 6) * (fdStep n) ^ 2) := by
        gcongr
    _ = (|ν| * (M₄ / 12) + |u x| * (M₃ / 6)) * (fdStep n) ^ 2 := by ring

/-- First-order `O(h)` truncation consistency of the forward-difference approximation at `x = 0`
used in the Burgers mixed boundary condition `IsBurgersFDMixedBC`. -/
theorem burgersFD_mixedBC_consistency {u : ℝ → ℝ} {h M₂ : ℝ} (hh : 0 < h)
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 h)) (hu_diff : DifferentiableAt ℝ u 0)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) h, |iteratedDeriv 2 u t| ≤ M₂) :
    |(u h - u 0) / h - deriv u 0| ≤ (M₂ / 2) * h := by
  have hne : (0 : ℝ) ≠ h := hh.ne
  have hsub : Set.uIcc (0 : ℝ) h = Set.Icc 0 h := Set.uIcc_of_le hh.le
  obtain ⟨ξ, hξ_mem, hξ⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne
    (hsub ▸ hu)
  have hξ_mem' : ξ ∈ Set.Icc (0 : ℝ) h := hsub ▸ Set.Ioo_subset_Icc_self hξ_mem
  have hξ_bound : |iteratedDeriv 2 u ξ| ≤ M₂ := hM ξ hξ_mem'
  have htay : taylorWithinEval u 1 (Set.uIcc 0 h) 0 h = u 0 + deriv u 0 * h := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 h := Set.left_mem_Icc.mpr hh.le
    have hid0 : iteratedDerivWithin 0 u (Set.Icc 0 h) 0 = u 0 := by simp
    have hid1 : iteratedDerivWithin 1 u (Set.Icc 0 h) 0 = deriv u 0 := by
      rw [iteratedDerivWithin_one, (hu_diff.hasDerivAt.hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc hh 0 (Set.left_mem_Icc.mpr hh.le))]
    rw [hsub, taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    simp only [smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero,
      pow_one, inv_one, mul_one, sub_zero, hid0, hid1]
    ring
  rw [htay] at hξ
  have hfac : ((1 + 1 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [sub_zero, hfac] at hξ
  have hh_ne : h ≠ 0 := hh.ne'
  have hdiff_eq : (u h - u 0) / h - deriv u 0 = iteratedDeriv 2 u ξ * h / 2 := by
    have hrem : u h - (u 0 + deriv u 0 * h) = iteratedDeriv 2 u ξ * h ^ 2 / 2 := hξ
    field_simp
    linarith
  rw [hdiff_eq, abs_div, abs_mul, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc |iteratedDeriv 2 u ξ| * h / 2 ≤ M₂ * h / 2 := by gcongr
    _ = (M₂ / 2) * h := by ring

end Burgers1D

/-! ### 6. Concrete Dimensions, Exactness, and Non-Vacuity Witnesses -/

section Witnesses

/-- Grid dimension witness for `n = 100` in the 1D Bratu and Burgers systems: `99` unknowns and a
`99 × 99` Jacobian matrix. -/
theorem bratuFD1D_card_100 : Fintype.card (Fin (100 - 1)) = 99 :=
  Fintype.card_fin 99

/-- Grid dimension witness for `n = 100` in the 2D Bratu system: `9801` unknowns and a
`9801 × 9801` Jacobian matrix. -/
theorem bratuFD2D_card_100 : Fintype.card (Fin (100 - 1) × Fin (100 - 1)) = 9801 := by
  simp

/-- Exactness witness for 1D Bratu consistency on the quadratic bubble `u(x) = x(1 - x)`: the
fourth derivative vanishes identically (`M₄ = 0`), so the truncation error is zero at every interior
grid point. -/
theorem bratuFD1D_quadratic_exact (n : ℕ) (C : ℝ) (i : Fin (n - 1)) :
    let u : ℝ → ℝ := fun x ↦ x * (1 - x)
    let x := fdNode n (i.1 + 1)
    bratuFD1DInteriorMap n C (fun j ↦ u (fdNode n (j.1 + 1))) i =
      iteratedDeriv 2 u x + C * Real.exp (u x) := by
  intro u x
  have hu : ContDiffOn ℝ 4 u (Set.Icc 0 1) := by dsimp [u]; fun_prop
  have hd4 : ∀ t : ℝ, iteratedDeriv 4 u t = 0 := fun t ↦ by
    have hd1 : iteratedDeriv 1 u = fun s ↦ 1 - 2 * s := by
      ext s
      rw [iteratedDeriv_one]
      have h : HasDerivAt (fun r : ℝ ↦ r * (1 - r)) (1 * (1 - s) + s * (0 - 1)) s :=
        (hasDerivAt_id s).mul ((hasDerivAt_const s 1).sub (hasDerivAt_id s))
      have h' : HasDerivAt u (1 - 2 * s) s := by
        simpa [u, show 1 * (1 - s) + s * (0 - 1) = 1 - 2 * s by ring] using
          h.congr_deriv (show 1 * (1 - s) + s * (0 - 1) = 1 - 2 * s by ring)
      exact h'.deriv
    have hd2 : iteratedDeriv 2 u = fun _ ↦ -2 := by
      ext s
      rw [iteratedDeriv_succ, hd1]
      have h : HasDerivAt (fun r : ℝ ↦ 1 - 2 * r) (0 - 2 * 1) s :=
        (hasDerivAt_const s 1).sub ((hasDerivAt_id s).const_mul 2)
      simp [h.deriv]
    have hd3 : iteratedDeriv 3 u = fun _ ↦ 0 := by
      ext s
      rw [iteratedDeriv_succ, hd2, deriv_const]
    rw [iteratedDeriv_succ, hd3, deriv_const]
  have hcons := bratuFD1D_consistency n C (u := u) (M₄ := 0) (by dsimp [u]; ring)
    (by dsimp [u]; ring) hu (fun t _ ↦ by rw [hd4 t]; simp) i
  simp only [zero_div, zero_mul, abs_nonpos_iff, sub_eq_zero] at hcons
  exact hcons

/-- Exactness witness for the 1D Burgers centered first difference and mixed boundary residual on
an affine profile `u(x) = a * x + b`: both `burgersFD_interior_consistency` (`M₃ = M₄ = 0`) and
`burgersFD_mixedBC_consistency` (`M₂ = 0`) have zero error. -/
theorem burgersFD_affine_exact (n : ℕ) (ν a b : ℝ) (hn : 1 ≤ n) (i : Fin (n - 1)) :
    let u : ℝ → ℝ := fun x ↦ a * x + b
    let x := fdNode n (i.1 + 1)
    burgersFDResidual n ν (fun k ↦ u (fdNode n k)) i =
        ν * iteratedDeriv 2 u x - u x * deriv u x ∧
      (u (fdStep n) - u 0) / fdStep n = deriv u 0 := by
  intro u x
  have hu : ContDiffOn ℝ 4 u (Set.Icc 0 1) := by dsimp [u]; fun_prop
  have hd2 : ∀ t : ℝ, iteratedDeriv 2 u t = 0 := fun t ↦ by
    have hd1 : iteratedDeriv 1 u = fun _ ↦ a := by
      ext s
      rw [iteratedDeriv_one]
      have h : HasDerivAt u a s := by
        simpa [u] using ((hasDerivAt_id s).const_mul a).add_const b
      exact h.deriv
    rw [iteratedDeriv_succ, hd1, deriv_const]
  have hd3 : ∀ t : ℝ, iteratedDeriv 3 u t = 0 := fun t ↦ by
    have hfn : iteratedDeriv 2 u = fun _ ↦ 0 := funext hd2
    rw [iteratedDeriv_succ, hfn, deriv_const]
  have hd4 : ∀ t : ℝ, iteratedDeriv 4 u t = 0 := fun t ↦ by
    have hfn : iteratedDeriv 3 u = fun _ ↦ 0 := funext hd3
    rw [iteratedDeriv_succ, hfn, deriv_const]
  have hint := burgersFD_interior_consistency n ν (u := u) (M₃ := 0) (M₄ := 0) hu
    (fun t _ ↦ by rw [hd3 t]; simp) (fun t _ ↦ by rw [hd4 t]; simp) i
  simp only [zero_div, mul_zero, add_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at hint
  have hdiff0 : DifferentiableAt ℝ u 0 := by dsimp [u]; fun_prop
  have hu2 : ContDiffOn ℝ 2 u (Set.Icc 0 (fdStep n)) := hu.of_le (by norm_num) |>.mono
    (Set.Icc_subset_Icc_right (by
      rw [fdStep_def]
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_le_one_of_le₀ hn' (by positivity)))
  have hbc := burgersFD_mixedBC_consistency (u := u) (h := fdStep n) (M₂ := 0)
    (fdStep_pos hn) hu2 hdiff0 (fun t _ ↦ by rw [hd2 t]; simp)
  simp only [zero_div, zero_mul, abs_nonpos_iff, sub_eq_zero] at hbc
  exact ⟨hint, hbc⟩

/-- Non-trivial `n = 2` witness for the 1D Burgers FD system satisfying both
`IsBurgersFDDirichletBC` (with `ρ = 8 / 3`) and `IsBurgersFDMixedBC` (with `φ = 4 / 3`) at `ν = 1`.
-/
theorem burgersFD_n2_solution_witness :
    let u : Fin 3 → ℝ := ![8 / 3, 2, 0]
    burgersFDResidual 2 1 u 0 = 0 ∧
      IsBurgersFDDirichletBC 2 (8 / 3) u ∧
      IsBurgersFDMixedBC 2 (4 / 3) u := by
  intro u
  refine ⟨?_, ⟨rfl, rfl⟩, ⟨?_, rfl⟩⟩
  · simp [burgersFDResidual_apply, u]
    norm_num
  · simp [u]
    norm_num

end Witnesses

end Papers.arxiv_2407_19707
