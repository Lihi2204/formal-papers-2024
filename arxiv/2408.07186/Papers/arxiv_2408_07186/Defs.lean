module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Analysis of error
   propagation in the RK3GL2 method", arXiv:2408.07186, https://arxiv.org/abs/2408.07186.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions and Canonical Carriers for RK3GL2 Error Propagation

Core definitions and same-file `@[simp]` API for J. S. C. Prentice,
*Analysis of error propagation in the RK3GL2 method* (`arXiv:2408.07186`):
Ralston's 3-stage explicit Runge–Kutta tableau, nonautonomous RK3 stages and increment,
one-step local and global errors, 2-point Gauss–Legendre quadrature nodes and weights,
the hybrid RK3GL2 mesh and trajectory, and MVT linearization coefficients.

## Main declarations
- `ralstonRK3Tableau`, `ralstonRK3Tableau_isExplicit`, `ralstonRK3Tableau_isNodeConsistent`,
  `ralstonRK3Tableau_isOrderThree`.
- `rk3Stage1`, `rk3Stage2`, `rk3Stage3`, `rk3Increment`, `rk3IncrementDerivY`,
  `ralstonRK3Tableau_explicitStep_eq_add_mul_rk3Increment`.
- `oneStepUpdate`, `oneStepGlobalError`, `oneStepLocalError`,
  `oneStepGlobalError_succ_eq_sub_add_mul`.
- `gl2RefNode`, `gl2Node`, `gl2Step`, `gl2Weight`, `gl2RefNode_is_legendre2_root`,
  `gl2Node_eq_affine_gaussLegendreUnitNodes`, `gl2Step_mul_gl2Weight_eq`, `gl2_exact_on_cubics`.
- `rk3gl2Grid`, `rk3gl2Step`, `rk3gl2Trajectory`, `rk3gl2LocalError`.
- `rk3gl2Alpha`, `rk3gl2Gamma`, `rk3gl2A`, `rk3gl2B`, `rk3gl2GreenCoeff`.

## Source correspondence
- `arXiv:2408.07186v1`:
  - Section 2.1 (Eq. (1)): `ralstonRK3Tableau`, `rk3Stage1`, `rk3Stage2`, `rk3Stage3`,
    `rk3Increment`, `oneStepUpdate`.
  - Appendix: `rk3IncrementDerivY`.
  - Section 2.2 (Eq. (2)): `oneStepGlobalError`, `oneStepLocalError`.
  - Section 2.4: `gl2RefNode`, `gl2Node`, `gl2Step`, `gl2Weight`, `gl2_exact_on_cubics`.
  - Sections 2.5–2.6: `rk3gl2Grid`, `rk3gl2Step`, `rk3gl2Trajectory`, `rk3gl2LocalError`.
  - Section 3.1 (Eqs. (5)–(7)): `rk3gl2Alpha`, `rk3gl2Gamma`, `rk3gl2A`, `rk3gl2B`,
    `rk3gl2GreenCoeff`.
-/

public section

namespace Papers.arxiv_2408_07186

open ButcherTableau Quadrature
open scoped Polynomial

/-! ### Ralston's 3-Stage Explicit Runge–Kutta Tableau -/

/-- Ralston's 3-stage explicit Runge–Kutta Butcher tableau with nodes `c = (0, 1/2, 3/4)`,
subdiagonal entries `a_{1,0} = 1/2`, `a_{2,1} = 3/4`, and weights `b = (2/9, 3/9, 4/9)`. -/
@[expose] noncomputable def ralstonRK3Tableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1 / 2
    | 2, 1 => 3 / 4
    | _, _ => 0
  weights := fun i ↦
    match i.1 with
    | 0 => 2 / 9
    | 1 => 3 / 9
    | _ => 4 / 9
  nodes := fun i ↦
    match i.1 with
    | 0 => 0
    | 1 => 1 / 2
    | _ => 3 / 4

/-- Definitional unfolding of `ralstonRK3Tableau`. -/
lemma ralstonRK3Tableau_def :
    ralstonRK3Tableau =
      ⟨Matrix.of fun i j ↦
          match i.1, j.1 with
          | 1, 0 => 1 / 2
          | 2, 1 => 3 / 4
          | _, _ => 0,
        fun i ↦
          match i.1 with
          | 0 => 2 / 9
          | 1 => 3 / 9
          | _ => 4 / 9,
        fun i ↦
          match i.1 with
          | 0 => 0
          | 1 => 1 / 2
          | _ => 3 / 4⟩ := rfl

/-- Upper-triangular entries `i ≤ j` of `ralstonRK3Tableau.matrix` vanish. -/
@[simp, grind =] lemma ralstonRK3Tableau_matrix_of_le {i j : Fin 3} (hij : i ≤ j) :
    ralstonRK3Tableau.matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [ralstonRK3Tableau]

/-- Subdiagonal matrix entry `a_{1,0} = 1 / 2` of `ralstonRK3Tableau`. -/
@[simp, grind =] lemma ralstonRK3Tableau_matrix_one_zero :
    ralstonRK3Tableau.matrix 1 0 = 1 / 2 := rfl

/-- Subdiagonal matrix entry `a_{2,0} = 0` of `ralstonRK3Tableau`. -/
@[simp, grind =] lemma ralstonRK3Tableau_matrix_two_zero :
    ralstonRK3Tableau.matrix 2 0 = 0 := rfl

/-- Subdiagonal matrix entry `a_{2,1} = 3 / 4` of `ralstonRK3Tableau`. -/
@[simp, grind =] lemma ralstonRK3Tableau_matrix_two_one :
    ralstonRK3Tableau.matrix 2 1 = 3 / 4 := rfl

/-- First quadrature weight `b_0 = 2 / 9` of `ralstonRK3Tableau`. -/
@[simp, grind =] lemma ralstonRK3Tableau_weights_zero :
    ralstonRK3Tableau.weights 0 = 2 / 9 := rfl

/-- Second quadrature weight `b_1 = 3 / 9` of `ralstonRK3Tableau`. -/
@[simp, grind =] lemma ralstonRK3Tableau_weights_one :
    ralstonRK3Tableau.weights 1 = 3 / 9 := rfl

/-- Third quadrature weight `b_2 = 4 / 9` of `ralstonRK3Tableau`. -/
@[simp, grind =] lemma ralstonRK3Tableau_weights_two :
    ralstonRK3Tableau.weights 2 = 4 / 9 := rfl

/-- First stage node `c_0 = 0` of `ralstonRK3Tableau`. -/
@[simp, grind =] lemma ralstonRK3Tableau_nodes_zero :
    ralstonRK3Tableau.nodes 0 = 0 := rfl

/-- Second stage node `c_1 = 1 / 2` of `ralstonRK3Tableau`. -/
@[simp, grind =] lemma ralstonRK3Tableau_nodes_one :
    ralstonRK3Tableau.nodes 1 = 1 / 2 := rfl

/-- Third stage node `c_2 = 3 / 4` of `ralstonRK3Tableau`. -/
@[simp, grind =] lemma ralstonRK3Tableau_nodes_two :
    ralstonRK3Tableau.nodes 2 = 3 / 4 := rfl

/-- Ralston's 3-stage Runge–Kutta tableau is explicit. -/
theorem ralstonRK3Tableau_isExplicit : ralstonRK3Tableau.IsExplicit :=
  fun _ _ hij ↦ ralstonRK3Tableau_matrix_of_le hij

/-- Ralston's 3-stage Runge–Kutta tableau is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem ralstonRK3Tableau_isNodeConsistent : ralstonRK3Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  rw [Fin.sum_univ_three]
  fin_cases i <;> norm_num [ralstonRK3Tableau]

/-- Ralston's 3-stage Runge–Kutta tableau satisfies all four order-3 Butcher conditions. -/
theorem ralstonRK3Tableau_isOrderThree : ralstonRK3Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_three]
  norm_num [ralstonRK3Tableau]

/-! ### Nonautonomous RK3 Stages, Increment, and Partial Derivative -/

/-- First slope evaluation `f(x, y)` (corresponding to `k_1 / h`) for Ralston's RK3 method. -/
@[expose] def rk3Stage1 (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := f x y

/-- Unfolding lemma for `rk3Stage1`. -/
lemma rk3Stage1_def (f : ℝ → ℝ → ℝ) : rk3Stage1 f = f := rfl

/-- Evaluation lemma for `rk3Stage1`. -/
@[simp, grind =] lemma rk3Stage1_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) : rk3Stage1 f x y = f x y := rfl

/-- Second slope evaluation `f(x + h / 2, y + (h / 2) * f(x, y))` (corresponding to `k_2 / h`). -/
@[expose] noncomputable def rk3Stage2 (f : ℝ → ℝ → ℝ) (h x y : ℝ) : ℝ :=
  f (x + h / 2) (y + (h / 2) * f x y)

/-- Unfolding lemma for `rk3Stage2`. -/
lemma rk3Stage2_def (f : ℝ → ℝ → ℝ) (h x y : ℝ) :
    rk3Stage2 f h x y = f (x + h / 2) (y + (h / 2) * f x y) := rfl

/-- Evaluation lemma for `rk3Stage2`. -/
@[simp, grind =] lemma rk3Stage2_apply (f : ℝ → ℝ → ℝ) (h x y : ℝ) :
    rk3Stage2 f h x y = f (x + h / 2) (y + (h / 2) * f x y) := rfl

/-- Third slope evaluation `f(x + 3h / 4, y + (3h / 4) * rk3Stage2 f h x y)` (`k_3 / h`). -/
@[expose] noncomputable def rk3Stage3 (f : ℝ → ℝ → ℝ) (h x y : ℝ) : ℝ :=
  f (x + 3 * h / 4) (y + (3 * h / 4) * rk3Stage2 f h x y)

/-- Unfolding lemma for `rk3Stage3`. -/
lemma rk3Stage3_def (f : ℝ → ℝ → ℝ) (h x y : ℝ) :
    rk3Stage3 f h x y = f (x + 3 * h / 4) (y + (3 * h / 4) * rk3Stage2 f h x y) := rfl

/-- Evaluation lemma for `rk3Stage3`. -/
@[simp, grind =] lemma rk3Stage3_apply (f : ℝ → ℝ → ℝ) (h x y : ℝ) :
    rk3Stage3 f h x y = f (x + 3 * h / 4) (y + (3 * h / 4) * rk3Stage2 f h x y) := rfl

/-- Increment function `F(x, y)` of Ralston's 3-stage explicit Runge–Kutta method with step `h`:
`F(x, y) = (2/9) f(x, y) + (3/9) f(x + h/2, y + k_1/2) + (4/9) f(x + 3h/4, y + 3k_2/4)`. -/
@[expose] noncomputable def rk3Increment (f : ℝ → ℝ → ℝ) (h x y : ℝ) : ℝ :=
  (2 / 9) * rk3Stage1 f x y + (3 / 9) * rk3Stage2 f h x y + (4 / 9) * rk3Stage3 f h x y

/-- Unfolding lemma for `rk3Increment`. -/
lemma rk3Increment_def (f : ℝ → ℝ → ℝ) (h x y : ℝ) :
    rk3Increment f h x y =
      (2 / 9) * rk3Stage1 f x y + (3 / 9) * rk3Stage2 f h x y + (4 / 9) * rk3Stage3 f h x y := rfl

/-- Evaluation lemma for `rk3Increment`. -/
@[simp, grind =] lemma rk3Increment_apply (f : ℝ → ℝ → ℝ) (h x y : ℝ) :
    rk3Increment f h x y =
      (2 / 9) * rk3Stage1 f x y + (3 / 9) * rk3Stage2 f h x y + (4 / 9) * rk3Stage3 f h x y := rfl

/-- Exact partial derivative `∂F(x, y) / ∂y` of Ralston's RK3 increment function with respect to
the state variable `y`, given `fy = ∂f / ∂y`. -/
@[expose] noncomputable def rk3IncrementDerivY (f fy : ℝ → ℝ → ℝ) (h x y : ℝ) : ℝ :=
  (2 / 9) * fy x y +
    (3 / 9) * fy (x + h / 2) (y + (h / 2) * rk3Stage1 f x y) * (1 + (h / 2) * fy x y) +
    (4 / 9) * fy (x + 3 * h / 4) (y + (3 * h / 4) * rk3Stage2 f h x y) *
      (1 + (3 * h / 4) * fy (x + h / 2) (y + (h / 2) * rk3Stage1 f x y) *
        (1 + (h / 2) * fy x y))

/-- Unfolding lemma for `rk3IncrementDerivY`. -/
lemma rk3IncrementDerivY_def (f fy : ℝ → ℝ → ℝ) (h x y : ℝ) :
    rk3IncrementDerivY f fy h x y =
      (2 / 9) * fy x y +
        (3 / 9) * fy (x + h / 2) (y + (h / 2) * rk3Stage1 f x y) * (1 + (h / 2) * fy x y) +
        (4 / 9) * fy (x + 3 * h / 4) (y + (3 * h / 4) * rk3Stage2 f h x y) *
          (1 + (3 * h / 4) * fy (x + h / 2) (y + (h / 2) * rk3Stage1 f x y) *
            (1 + (h / 2) * fy x y)) := rfl

/-- Evaluation lemma for `rk3IncrementDerivY`. -/
@[simp, grind =] lemma rk3IncrementDerivY_apply (f fy : ℝ → ℝ → ℝ) (h x y : ℝ) :
    rk3IncrementDerivY f fy h x y =
      (2 / 9) * fy x y +
        (3 / 9) * fy (x + h / 2) (y + (h / 2) * rk3Stage1 f x y) * (1 + (h / 2) * fy x y) +
        (4 / 9) * fy (x + 3 * h / 4) (y + (3 * h / 4) * rk3Stage2 f h x y) *
          (1 + (3 * h / 4) * fy (x + h / 2) (y + (h / 2) * rk3Stage1 f x y) *
            (1 + (h / 2) * fy x y)) := rfl

/-- In the autonomous case `f(x, y) = g(y)`, the explicit Butcher-tableau step of
`ralstonRK3Tableau` coincides with `y + h * rk3Increment (fun _ z ↦ g z) h x y`. -/
theorem ralstonRK3Tableau_explicitStep_eq_add_mul_rk3Increment (g : ℝ → ℝ) (h x y : ℝ) :
    ralstonRK3Tableau.explicitStep g h y = y + h * rk3Increment (fun _ z ↦ g z) h x y := by
  have hs0 : ralstonRK3Tableau.explicitStages g h y 0 = y := by
    rw [ButcherTableau.explicitStages_apply]
    simp
  have hs1 : ralstonRK3Tableau.explicitStages g h y 1 = y + (h / 2) * g y := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_three]
    simp [hs0, smul_eq_mul]
    ring
  have hs2 :
      ralstonRK3Tableau.explicitStages g h y 2 = y + (3 * h / 4) * g (y + (h / 2) * g y) := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_three]
    simp [hs1, smul_eq_mul]
    ring
  simp only [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_three, Fin.isValue,
    ralstonRK3Tableau_weights_zero, ralstonRK3Tableau_weights_one, ralstonRK3Tableau_weights_two,
    hs0, hs1, hs2, rk3Increment_apply, rk3Stage1_apply, rk3Stage2_apply, rk3Stage3_apply,
    smul_eq_mul]

/-! ### One-Step Numerical Update, Global Error, and Local Error -/

/-- One-step method update `w_{i+1} = w_i + h_i * F(x_i, h_i, w_i)`. -/
@[expose] def oneStepUpdate (F : ℝ → ℝ → ℝ → ℝ) (x h w : ℝ) : ℝ :=
  w + h * F x h w

/-- Unfolding lemma for `oneStepUpdate`. -/
lemma oneStepUpdate_def (F : ℝ → ℝ → ℝ → ℝ) (x h w : ℝ) :
    oneStepUpdate F x h w = w + h * F x h w := rfl

/-- Evaluation lemma for `oneStepUpdate`. -/
@[simp, grind =] lemma oneStepUpdate_apply (F : ℝ → ℝ → ℝ → ℝ) (x h w : ℝ) :
    oneStepUpdate F x h w = w + h * F x h w := rfl

/-- Global error `Δ_i ≡ w_i - y_i` between the numerical approximation `w_i` and exact solution
values `y_i`. -/
@[expose] def oneStepGlobalError (w y : ℕ → ℝ) (i : ℕ) : ℝ :=
  w i - y i

/-- Unfolding lemma for `oneStepGlobalError`. -/
lemma oneStepGlobalError_def (w y : ℕ → ℝ) (i : ℕ) :
    oneStepGlobalError w y i = w i - y i := rfl

/-- Evaluation lemma for `oneStepGlobalError`. -/
@[simp, grind =] lemma oneStepGlobalError_apply (w y : ℕ → ℝ) (i : ℕ) :
    oneStepGlobalError w y i = w i - y i := rfl

/-- Local error `ε_{i+1} ≡ [y_i + h_i * F(x_i, h_i, y_i)] - y_{i+1}` of a one-step method at
grid index `i`, where `h_i = x_{i+1} - x_i`. -/
@[expose] def oneStepLocalError (F : ℝ → ℝ → ℝ → ℝ) (x y : ℕ → ℝ) (i : ℕ) : ℝ :=
  (y i + (x (i + 1) - x i) * F (x i) (x (i + 1) - x i) (y i)) - y (i + 1)

/-- Unfolding lemma for `oneStepLocalError`. -/
lemma oneStepLocalError_def (F : ℝ → ℝ → ℝ → ℝ) (x y : ℕ → ℝ) (i : ℕ) :
    oneStepLocalError F x y i =
      (y i + (x (i + 1) - x i) * F (x i) (x (i + 1) - x i) (y i)) - y (i + 1) := rfl

/-- Evaluation lemma for `oneStepLocalError`. -/
@[simp, grind =] lemma oneStepLocalError_apply (F : ℝ → ℝ → ℝ → ℝ) (x y : ℕ → ℝ) (i : ℕ) :
    oneStepLocalError F x y i =
      (y i + (x (i + 1) - x i) * F (x i) (x (i + 1) - x i) (y i)) - y (i + 1) := rfl

/-- Exact decomposition of `Δ_{k+1}` into the local error `ε_{k+1}`, the previous global error
`Δ_k`, and the increment difference `h_k * (F(x_k, h_k, w_k) - F(x_k, h_k, y_k))`. -/
theorem oneStepGlobalError_succ_eq_sub_add_mul {F : ℝ → ℝ → ℝ → ℝ} {x w y : ℕ → ℝ} {k : ℕ}
    (hw : w (k + 1) = oneStepUpdate F (x k) (x (k + 1) - x k) (w k)) :
    oneStepGlobalError w y (k + 1) =
      oneStepLocalError F x y k + oneStepGlobalError w y k +
        (x (k + 1) - x k) *
          (F (x k) (x (k + 1) - x k) (w k) - F (x k) (x (k + 1) - x k) (y k)) := by
  simp only [oneStepGlobalError_apply, oneStepLocalError_apply, oneStepUpdate_apply] at hw ⊢
  rw [hw]
  ring

/-! ### Two-Point Gauss–Legendre Quadrature on `[u, v]` -/

/-- Reference 2-point Gauss–Legendre nodes on `[-1, 1]`: `x̃_1 = -√3 / 3` and `x̃_2 = √3 / 3`. -/
@[expose] noncomputable def gl2RefNode (i : Fin 2) : ℝ :=
  match i.1 with
  | 0 => -(Real.sqrt 3 / 3)
  | _ => Real.sqrt 3 / 3

/-- Unfolding lemma for `gl2RefNode`. -/
lemma gl2RefNode_def (i : Fin 2) :
    gl2RefNode i =
      match i.1 with
      | 0 => -(Real.sqrt 3 / 3)
      | _ => Real.sqrt 3 / 3 := rfl

/-- First reference 2-point Gauss–Legendre node `x̃_0 = -√3 / 3`. -/
@[simp, grind =] lemma gl2RefNode_zero : gl2RefNode 0 = -(Real.sqrt 3 / 3) := rfl

/-- Second reference 2-point Gauss–Legendre node `x̃_1 = √3 / 3`. -/
@[simp, grind =] lemma gl2RefNode_one : gl2RefNode 1 = Real.sqrt 3 / 3 := rfl

/-- Both reference nodes `±√3 / 3` are roots of the 2nd Legendre polynomial `(3 t^2 - 1) / 2`. -/
theorem gl2RefNode_is_legendre2_root (i : Fin 2) : 3 * (gl2RefNode i) ^ 2 - 1 = 0 := by
  fin_cases i
  · simp only [Fin.zero_eta, gl2RefNode_zero, even_two, Even.neg_pow, div_pow]
    norm_num
  · simp only [Fin.mk_one, gl2RefNode_one, div_pow]
    norm_num

/-- 2-point Gauss–Legendre nodes mapped to `[u, v]` via `x_i = ((v - u) * x̃_i + u + v) / 2`. -/
@[expose] noncomputable def gl2Node (u v : ℝ) (i : Fin 2) : ℝ :=
  ((v - u) * gl2RefNode i + u + v) / 2

/-- Unfolding lemma for `gl2Node`. -/
lemma gl2Node_def (u v : ℝ) (i : Fin 2) :
    gl2Node u v i = ((v - u) * gl2RefNode i + u + v) / 2 := rfl

/-- Evaluation lemma for `gl2Node`. -/
@[simp, grind =] lemma gl2Node_apply (u v : ℝ) (i : Fin 2) :
    gl2Node u v i = ((v - u) * gl2RefNode i + u + v) / 2 := rfl

/-- Average node separation `h = (v - u) / 3` on `[u, v]`. -/
@[expose] noncomputable def gl2Step (u v : ℝ) : ℝ := (v - u) / 3

/-- Unfolding lemma for `gl2Step`. -/
lemma gl2Step_def (u v : ℝ) : gl2Step u v = (v - u) / 3 := rfl

/-- Evaluation lemma for `gl2Step`. -/
@[simp, grind =] lemma gl2Step_apply (u v : ℝ) : gl2Step u v = (v - u) / 3 := rfl

/-- Constant quadrature weight `C_i = 3 / 2` used with `h = (v - u) / 3` in RK3GL2. -/
@[expose] noncomputable def gl2Weight : ℝ := 3 / 2

/-- Unfolding lemma for `gl2Weight`. -/
lemma gl2Weight_def : gl2Weight = 3 / 2 := rfl

/-- `gl2Node u v i` agrees with the affine image of `Quadrature.gaussLegendreUnitNodes 1 i`. -/
theorem gl2Node_eq_affine_gaussLegendreUnitNodes (u v : ℝ) (i : Fin 2) :
    gl2Node u v i = u + (v - u) * Quadrature.gaussLegendreUnitNodes 1 i := by
  have hsq : Real.sqrt 3 ≠ 0 := by positivity
  fin_cases i
  · simp only [Fin.zero_eta, gl2Node_apply, gl2RefNode_zero,
      Quadrature.gaussLegendreUnitNodes_one_zero]
    field_simp [hsq]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  · simp only [Fin.mk_one, gl2Node_apply, gl2RefNode_one,
      Quadrature.gaussLegendreUnitNodes_one_one]
    field_simp [hsq]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring

/-- The scaled weight `gl2Step u v * gl2Weight = (v - u) / 2` equals
`(v - u) * (Quadrature.gaussLegendreUnitRule 1).weights i`. -/
theorem gl2Step_mul_gl2Weight_eq (u v : ℝ) (i : Fin 2) :
    gl2Step u v * gl2Weight = (v - u) * (Quadrature.gaussLegendreUnitRule 1).weights i := by
  fin_cases i
  · change gl2Step u v * gl2Weight = (v - u) * (Quadrature.gaussLegendreUnitRule 1).weights 0
    rw [gl2Step_apply, gl2Weight_def, Quadrature.gaussLegendreUnitRule_one_weights_zero]
    ring
  · change gl2Step u v * gl2Weight = (v - u) * (Quadrature.gaussLegendreUnitRule 1).weights 1
    rw [gl2Step_apply, gl2Weight_def, Quadrature.gaussLegendreUnitRule_one_weights_one]
    ring

/-- 2-point Gauss–Legendre quadrature with `h = (v - u) / 3` and `C_1 = C_2 = 3 / 2` integrates
every polynomial of degree `≤ 3` on `[u, v]` without error. -/
theorem gl2_exact_on_cubics (u v : ℝ) (p : ℝ[X]) (hp : p.natDegree ≤ 3) :
    ∫ x in u..v, p.eval x =
      gl2Step u v * (gl2Weight * p.eval (gl2Node u v 0) + gl2Weight * p.eval (gl2Node u v 1)) := by
  by_cases huv : v - u = 0
  · have hvu : v = u := sub_eq_zero.mp huv
    subst hvu
    simp [gl2Step_apply]
  · let q : ℝ[X] := p.comp (Polynomial.C (v - u) * Polynomial.X + Polynomial.C u)
    have hq_deg : q.natDegree ≤ 3 := by
      calc
        q.natDegree ≤
            p.natDegree * (Polynomial.C (v - u) * Polynomial.X + Polynomial.C u).natDegree :=
          Polynomial.natDegree_comp_le
        _ ≤ 3 * 1 := by
          refine Nat.mul_le_mul hp ?_
          calc
            (Polynomial.C (v - u) * Polynomial.X + Polynomial.C u).natDegree
                ≤ max (Polynomial.C (v - u) * Polynomial.X).natDegree
                    (Polynomial.C u).natDegree :=
                  Polynomial.natDegree_add_le _ _
            _ ≤ 1 := by
              rw [Polynomial.natDegree_C]
              exact max_le (Polynomial.natDegree_mul_le.trans (by simp)) (Nat.zero_le 1)
        _ = 3 := Nat.mul_one 3
    have hexact := Quadrature.isExactOfDegree_gaussLegendreUnitRule 1 q hq_deg
    have hq_eval : ∀ t : ℝ, q.eval t = p.eval (u + (v - u) * t) := fun t ↦ by
      simp [q, Polynomial.eval_comp, add_comm, mul_comm]
    have hint :
        ∫ x in u..v, p.eval x = (v - u) * ∫ t in (0 : ℝ)..1, p.eval (u + (v - u) * t) := by
      have hsub := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) (fun x ↦ p.eval x) huv u
      simp only [smul_eq_mul] at hsub
      have hconv : (v - u)⁻¹ * ∫ x in u..v, p.eval x =
          ∫ t in (0 : ℝ)..1, p.eval (u + (v - u) * t) := by
        simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at hsub
        have heq :
            (fun t : ℝ ↦ p.eval ((v - u) * t + u)) =
              fun t : ℝ ↦ p.eval (u + (v - u) * t) :=
          funext fun t ↦ by rw [add_comm]
        rw [heq] at hsub
        exact hsub.symm
      calc
        ∫ x in u..v, p.eval x = (v - u) * ((v - u)⁻¹ * ∫ x in u..v, p.eval x) := by
          field_simp [huv]
        _ = (v - u) * ∫ t in (0 : ℝ)..1, p.eval (u + (v - u) * t) := by rw [hconv]
    rw [hint]
    have hquad :
        ∫ t in (0 : ℝ)..1, p.eval (u + (v - u) * t) =
          (Quadrature.gaussLegendreUnitRule 1).weights 0 *
              p.eval (u + (v - u) * Quadrature.gaussLegendreUnitNodes 1 0) +
            (Quadrature.gaussLegendreUnitRule 1).weights 1 *
              p.eval (u + (v - u) * Quadrature.gaussLegendreUnitNodes 1 1) := by
      simp only [Quadrature.UnitRule.eval_apply, Quadrature.gaussLegendreUnitRule_nodes,
        hq_eval] at hexact
      rw [Fin.sum_univ_two] at hexact
      simp only [Fin.isValue, smul_eq_mul] at hexact
      exact hexact.symm
    rw [hquad, ← gl2Node_eq_affine_gaussLegendreUnitNodes u v 0,
      ← gl2Node_eq_affine_gaussLegendreUnitNodes u v 1,
      mul_add, ← mul_assoc, ← mul_assoc,
      ← gl2Step_mul_gl2Weight_eq u v 0, ← gl2Step_mul_gl2Weight_eq u v 1]
    ring

/-! ### RK3GL2 Mesh, Numerical Trajectory, Local Errors, and MVT Coefficients -/

/-- Grid points `x_n` of the RK3GL2 method starting at `x_0 = a` with average node separation `h`.
On block `q` (`[a + 3qh, a + 3(q+1)h]`), `x_{3q} = a + 3qh` and `x_{3q+1}, x_{3q+2}` are the
2-point Gauss–Legendre nodes on `[x_{3q}, x_{3q+3}]`. -/
@[expose] noncomputable def rk3gl2Grid (a h : ℝ) (n : ℕ) : ℝ :=
  let q : ℕ := n / 3
  let u : ℝ := a + 3 * (q : ℝ) * h
  let v : ℝ := a + 3 * ((q + 1 : ℕ) : ℝ) * h
  match n % 3 with
  | 0 => u
  | 1 => gl2Node u v 0
  | _ => gl2Node u v 1

/-- Unfolding lemma for `rk3gl2Grid`. -/
lemma rk3gl2Grid_def (a h : ℝ) (n : ℕ) :
    rk3gl2Grid a h n =
      let q : ℕ := n / 3
      let u : ℝ := a + 3 * (q : ℝ) * h
      let v : ℝ := a + 3 * ((q + 1 : ℕ) : ℝ) * h
      match n % 3 with
      | 0 => u
      | 1 => gl2Node u v 0
      | _ => gl2Node u v 1 := rfl

/-- Endpoint grid coordinate `x_{3q} = a + 3 q h`. -/
@[simp, grind =] lemma rk3gl2Grid_three_mul (a h : ℝ) (q : ℕ) :
    rk3gl2Grid a h (3 * q) = a + 3 * (q : ℝ) * h := by
  simp [rk3gl2Grid_def]

/-- Initial grid coordinate `x_0 = a`. -/
@[simp, grind =] lemma rk3gl2Grid_zero (a h : ℝ) : rk3gl2Grid a h 0 = a := by
  simpa using rk3gl2Grid_three_mul a h 0

/-- First interior Gauss–Legendre node `x_{3q+1} = a + (3q + (3 - √3) / 2) h` in block `q`. -/
@[simp, grind =] lemma rk3gl2Grid_three_mul_add_one (a h : ℝ) (q : ℕ) :
    rk3gl2Grid a h (3 * q + 1) = a + (3 * (q : ℝ) + (3 - Real.sqrt 3) / 2) * h := by
  have hdiv : (3 * q + 1) / 3 = q := by omega
  have hmod : (3 * q + 1) % 3 = 1 := by omega
  simp only [rk3gl2Grid_def, hdiv, hmod, gl2Node_apply, gl2RefNode_zero, Nat.cast_add, Nat.cast_one]
  ring

/-- Second interior Gauss–Legendre node `x_{3q+2} = a + (3q + (3 + √3) / 2) h` in block `q`. -/
@[simp, grind =] lemma rk3gl2Grid_three_mul_add_two (a h : ℝ) (q : ℕ) :
    rk3gl2Grid a h (3 * q + 2) = a + (3 * (q : ℝ) + (3 + Real.sqrt 3) / 2) * h := by
  have hdiv : (3 * q + 2) / 3 = q := by omega
  have hmod : (3 * q + 2) % 3 = 2 := by omega
  simp only [rk3gl2Grid_def, hdiv, hmod, gl2Node_apply, gl2RefNode_one, Nat.cast_add, Nat.cast_one]
  ring

/-- With `h = (b - a) / (3N)` (`N ≠ 0`), the right endpoint `x_{3N}` equals `b`. -/
theorem rk3gl2Grid_three_mul_right_endpoint (a b : ℝ) (N : ℕ) (hN : N ≠ 0) :
    rk3gl2Grid a ((b - a) / (3 * (N : ℝ))) (3 * N) = b := by
  have hN_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [rk3gl2Grid_three_mul]
  field_simp [hN_real]
  ring

/-- Step size `h_n = x_{n+1} - x_n` between consecutive RK3GL2 grid points. -/
@[expose] noncomputable def rk3gl2Step (a h : ℝ) (n : ℕ) : ℝ :=
  rk3gl2Grid a h (n + 1) - rk3gl2Grid a h n

/-- Unfolding lemma for `rk3gl2Step`. -/
lemma rk3gl2Step_def (a h : ℝ) (n : ℕ) :
    rk3gl2Step a h n = rk3gl2Grid a h (n + 1) - rk3gl2Grid a h n := rfl

/-- First RK step size `h_{3q} = ((3 - √3) / 2) h` in block `q`. -/
@[simp, grind =] lemma rk3gl2Step_three_mul (a h : ℝ) (q : ℕ) :
    rk3gl2Step a h (3 * q) = ((3 - Real.sqrt 3) / 2) * h := by
  rw [rk3gl2Step_def, rk3gl2Grid_three_mul_add_one, rk3gl2Grid_three_mul]
  ring

/-- Second RK step size `h_{3q+1} = √3 h` in block `q`. -/
@[simp, grind =] lemma rk3gl2Step_three_mul_add_one (a h : ℝ) (q : ℕ) :
    rk3gl2Step a h (3 * q + 1) = Real.sqrt 3 * h := by
  rw [rk3gl2Step_def, rk3gl2Grid_three_mul_add_two, rk3gl2Grid_three_mul_add_one]
  ring

/-- Trailing subinterval distance `x_{3(q+1)} - x_{3q+2} = ((3 - √3) / 2) h` in block `q`. -/
@[simp, grind =] lemma rk3gl2Step_three_mul_add_two (a h : ℝ) (q : ℕ) :
    rk3gl2Step a h (3 * q + 2) = ((3 - Real.sqrt 3) / 2) * h := by
  have hidx : 3 * q + 2 + 1 = 3 * (q + 1) := by omega
  rw [rk3gl2Step_def, hidx, rk3gl2Grid_three_mul, rk3gl2Grid_three_mul_add_two,
    Nat.cast_add, Nat.cast_one]
  ring

/-- Numerical approximations `w_n` produced by the RK3GL2 algorithm starting from `w_0 = y_0`:
- `w_{3q+1} = w_{3q} + h_{3q} F(x_{3q}, h_{3q}, w_{3q})` (RK3 step),
- `w_{3q+2} = w_{3q+1} + h_{3q+1} F(x_{3q+1}, h_{3q+1}, w_{3q+1})` (RK3 step),
- `w_{3q+3} = w_{3q} + h (C_{3q+1} f(x_{3q+1}, w_{3q+1}) + C_{3q+2} f(x_{3q+2}, w_{3q+2}))`
  (2-point Gauss–Legendre quadrature step with `C_j = 3 / 2`). -/
noncomputable def rk3gl2Trajectory (f : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (a h y₀ : ℝ) : ℕ → ℝ
  | 0 => y₀
  | n + 1 =>
    if (n + 1) % 3 = 0 then
      rk3gl2Trajectory f F a h y₀ (n - 2) +
        h * (gl2Weight * f (rk3gl2Grid a h (n - 1)) (rk3gl2Trajectory f F a h y₀ (n - 1)) +
          gl2Weight * f (rk3gl2Grid a h n) (rk3gl2Trajectory f F a h y₀ n))
    else
      oneStepUpdate F (rk3gl2Grid a h n) (rk3gl2Step a h n)
        (rk3gl2Trajectory f F a h y₀ n)

/-- Initial value `w_0 = y_0` of `rk3gl2Trajectory`. -/
@[simp, grind =] lemma rk3gl2Trajectory_zero (f : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (a h y₀ : ℝ) :
    rk3gl2Trajectory f F a h y₀ 0 = y₀ := by
  simp [rk3gl2Trajectory]

/-- First RK3 step `w_{3q+1} = w_{3q} + h_{3q} F(x_{3q}, h_{3q}, w_{3q})` in block `q`. -/
@[simp, grind =] lemma rk3gl2Trajectory_three_mul_add_one (f : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (a h y₀ : ℝ) (q : ℕ) :
    rk3gl2Trajectory f F a h y₀ (3 * q + 1) =
      oneStepUpdate F (rk3gl2Grid a h (3 * q)) (rk3gl2Step a h (3 * q))
        (rk3gl2Trajectory f F a h y₀ (3 * q)) := by
  simp [rk3gl2Trajectory]

/-- Second RK3 step `w_{3q+2} = w_{3q+1} + h_{3q+1} F(x_{3q+1}, h_{3q+1}, w_{3q+1})`
in block `q`. -/
@[simp, grind =] lemma rk3gl2Trajectory_three_mul_add_two (f : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (a h y₀ : ℝ) (q : ℕ) :
    rk3gl2Trajectory f F a h y₀ (3 * q + 2) =
      oneStepUpdate F (rk3gl2Grid a h (3 * q + 1)) (rk3gl2Step a h (3 * q + 1))
        (rk3gl2Trajectory f F a h y₀ (3 * q + 1)) := by
  have hmod : (3 * q + 1 + 1) % 3 ≠ 0 := by omega
  rw [rk3gl2Trajectory]
  split_ifs with hcond
  · exact (hmod hcond).elim
  · rfl

/-- 2-point Gauss–Legendre quadrature step
`w_{3(q+1)} = w_{3q} + h (C_{3q+1} f(x_{3q+1}, w_{3q+1}) + C_{3q+2} f(x_{3q+2}, w_{3q+2}))`. -/
@[simp, grind =] lemma rk3gl2Trajectory_three_mul_add_three (f : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (a h y₀ : ℝ) (q : ℕ) :
    rk3gl2Trajectory f F a h y₀ (3 * (q + 1)) =
      rk3gl2Trajectory f F a h y₀ (3 * q) +
        h *
          (gl2Weight * f (rk3gl2Grid a h (3 * q + 1)) (rk3gl2Trajectory f F a h y₀ (3 * q + 1)) +
            gl2Weight * f (rk3gl2Grid a h (3 * q + 2))
              (rk3gl2Trajectory f F a h y₀ (3 * q + 2))) := by
  have hidx : 3 * (q + 1) = (3 * q + 2) + 1 := by omega
  have hmod : ((3 * q + 2) + 1) % 3 = 0 := by omega
  have hsub1 : (3 * q + 2) - 2 = 3 * q := by omega
  have hsub2 : (3 * q + 2) - 1 = 3 * q + 1 := by omega
  rw [hidx, rk3gl2Trajectory]
  split_ifs
  rw [hsub1, hsub2]

/-- Local error `ε_n` (`n ≥ 1`, and `0` at `n = 0`) of the RK3GL2 algorithm along exact solution
values `y_n`:
- at RK nodes (`n = 3q + 1, 3q + 2`), `ε_{k+1} = [y_k + h_k F(x_k, h_k, y_k)] - y_{k+1}`,
- at GL nodes (`n = 3(q + 1)`),
  `ε_{3(q+1)} = [y_{3q} + h (C f(x_{3q+1}, y_{3q+1}) + C f(x_{3q+2}, y_{3q+2}))] - y_{3(q+1)}`. -/
noncomputable def rk3gl2LocalError (f : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 3 = 0 then
      (y (n - 2) +
        h * (gl2Weight * f (rk3gl2Grid a h (n - 1)) (y (n - 1)) +
          gl2Weight * f (rk3gl2Grid a h n) (y n))) - y (n + 1)
    else
      oneStepLocalError F (rk3gl2Grid a h) y n

/-- At `n = 0`, `rk3gl2LocalError` is `0`. -/
@[simp, grind =] lemma rk3gl2LocalError_zero (f : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (y : ℕ → ℝ) :
    rk3gl2LocalError f F a h y 0 = 0 := by
  simp [rk3gl2LocalError]

/-- RK local error `ε_{3q+1} = oneStepLocalError F (rk3gl2Grid a h) y (3 * q)`. -/
@[simp, grind =] lemma rk3gl2LocalError_three_mul_add_one (f : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (y : ℕ → ℝ) (q : ℕ) :
    rk3gl2LocalError f F a h y (3 * q + 1) =
      oneStepLocalError F (rk3gl2Grid a h) y (3 * q) := by
  simp [rk3gl2LocalError]

/-- RK local error `ε_{3q+2} = oneStepLocalError F (rk3gl2Grid a h) y (3 * q + 1)`. -/
@[simp, grind =] lemma rk3gl2LocalError_three_mul_add_two (f : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (y : ℕ → ℝ) (q : ℕ) :
    rk3gl2LocalError f F a h y (3 * q + 2) =
      oneStepLocalError F (rk3gl2Grid a h) y (3 * q + 1) := by
  have hmod : (3 * q + 1 + 1) % 3 ≠ 0 := by omega
  rw [rk3gl2LocalError]
  split_ifs with hcond
  · exact (hmod hcond).elim
  · rfl

/-- Gauss–Legendre local error
`ε_{3(q+1)} = [y_{3q} + h (C f(x_{3q+1}, y_{3q+1}) + C f(x_{3q+2}, y_{3q+2}))] - y_{3(q+1)}`. -/
@[simp, grind =] lemma rk3gl2LocalError_three_mul_add_three (f : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (y : ℕ → ℝ) (q : ℕ) :
    rk3gl2LocalError f F a h y (3 * (q + 1)) =
      (y (3 * q) +
        h * (gl2Weight * f (rk3gl2Grid a h (3 * q + 1)) (y (3 * q + 1)) +
          gl2Weight * f (rk3gl2Grid a h (3 * q + 2)) (y (3 * q + 2)))) - y (3 * (q + 1)) := by
  have hidx : 3 * (q + 1) = (3 * q + 2) + 1 := by omega
  have hmod : ((3 * q + 2) + 1) % 3 = 0 := by omega
  have hsub1 : (3 * q + 2) - 2 = 3 * q := by omega
  have hsub2 : (3 * q + 2) - 1 = 3 * q + 1 := by omega
  rw [hidx, rk3gl2LocalError]
  split_ifs
  rw [hsub1, hsub2]

/-! ### Mean-Value Linearization Coefficients `α_k`, `γ_j`, `A_{3m-2,3m-1}`, `B_{3m}`, `G_{N,i}` -/

/-- One-step amplification factor `α_k = 1 + h_k * F_y(x_k, h_k, ξ_k)`. -/
@[expose] noncomputable def rk3gl2Alpha (Fy : ℝ → ℝ → ℝ → ℝ) (a h : ℝ) (ξ : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 + rk3gl2Step a h k * Fy (rk3gl2Grid a h k) (rk3gl2Step a h k) (ξ k)

/-- Unfolding lemma for `rk3gl2Alpha`. -/
lemma rk3gl2Alpha_def (Fy : ℝ → ℝ → ℝ → ℝ) (a h : ℝ) (ξ : ℕ → ℝ) (k : ℕ) :
    rk3gl2Alpha Fy a h ξ k =
      1 + rk3gl2Step a h k * Fy (rk3gl2Grid a h k) (rk3gl2Step a h k) (ξ k) := rfl

/-- Evaluation lemma for `rk3gl2Alpha`. -/
@[simp, grind =] lemma rk3gl2Alpha_apply (Fy : ℝ → ℝ → ℝ → ℝ) (a h : ℝ) (ξ : ℕ → ℝ) (k : ℕ) :
    rk3gl2Alpha Fy a h ξ k =
      1 + rk3gl2Step a h k * Fy (rk3gl2Grid a h k) (rk3gl2Step a h k) (ξ k) := rfl

/-- Gauss–Legendre error sensitivity coefficients `γ_j`:
- for `j = 3q + 1`, `γ_{3q+1} = C f_y(x_{3q+1}, ζ_{3q+1}) + α_{3q+1} C f_y(x_{3q+2}, ζ_{3q+2})`,
- for `j = 3q + 2`, `γ_{3q+2} = C f_y(x_{3q+2}, ζ_{3q+2})`. -/
@[expose] noncomputable def rk3gl2Gamma (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j % 3 = 1 then
    gl2Weight * fy (rk3gl2Grid a h j) (ζ j) +
      rk3gl2Alpha Fy a h ξ j * (gl2Weight * fy (rk3gl2Grid a h (j + 1)) (ζ (j + 1)))
  else
    gl2Weight * fy (rk3gl2Grid a h j) (ζ j)

/-- Unfolding lemma for `rk3gl2Gamma`. -/
lemma rk3gl2Gamma_def (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) (j : ℕ) :
    rk3gl2Gamma fy Fy a h ξ ζ j =
      if j % 3 = 1 then
        gl2Weight * fy (rk3gl2Grid a h j) (ζ j) +
          rk3gl2Alpha Fy a h ξ j * (gl2Weight * fy (rk3gl2Grid a h (j + 1)) (ζ (j + 1)))
      else
        gl2Weight * fy (rk3gl2Grid a h j) (ζ j) := rfl

/-- Evaluation of `γ_{3q+1}`. -/
@[simp, grind =] lemma rk3gl2Gamma_three_mul_add_one (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) (q : ℕ) :
    rk3gl2Gamma fy Fy a h ξ ζ (3 * q + 1) =
      gl2Weight * fy (rk3gl2Grid a h (3 * q + 1)) (ζ (3 * q + 1)) +
        rk3gl2Alpha Fy a h ξ (3 * q + 1) *
          (gl2Weight * fy (rk3gl2Grid a h (3 * q + 2)) (ζ (3 * q + 2))) := by
  simp [rk3gl2Gamma_def]

/-- Evaluation of `γ_{3q+2}`. -/
@[simp, grind =] lemma rk3gl2Gamma_three_mul_add_two (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) (q : ℕ) :
    rk3gl2Gamma fy Fy a h ξ ζ (3 * q + 2) =
      gl2Weight * fy (rk3gl2Grid a h (3 * q + 2)) (ζ (3 * q + 2)) := by
  have hmod : (3 * q + 2) % 3 ≠ 1 := by omega
  rw [rk3gl2Gamma_def]
  split_ifs with hcond
  · exact (hmod hcond).elim
  · rfl

/-- Block local-error combination `A_{3q+1, 3q+2} = γ_{3q+1} ε_{3q+1} + γ_{3q+2} ε_{3q+2}`
(corresponding to `A_{3m-2, 3m-1}` for 1-based block index `m = q + 1`). -/
@[expose] noncomputable def rk3gl2A (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ε ξ ζ : ℕ → ℝ) (q : ℕ) : ℝ :=
  rk3gl2Gamma fy Fy a h ξ ζ (3 * q + 1) * ε (3 * q + 1) +
    rk3gl2Gamma fy Fy a h ξ ζ (3 * q + 2) * ε (3 * q + 2)

/-- Unfolding lemma for `rk3gl2A`. -/
lemma rk3gl2A_def (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ε ξ ζ : ℕ → ℝ) (q : ℕ) :
    rk3gl2A fy Fy a h ε ξ ζ q =
      rk3gl2Gamma fy Fy a h ξ ζ (3 * q + 1) * ε (3 * q + 1) +
        rk3gl2Gamma fy Fy a h ξ ζ (3 * q + 2) * ε (3 * q + 2) := rfl

/-- Evaluation lemma for `rk3gl2A`. -/
@[simp, grind =] lemma rk3gl2A_apply (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ε ξ ζ : ℕ → ℝ) (q : ℕ) :
    rk3gl2A fy Fy a h ε ξ ζ q =
      rk3gl2Gamma fy Fy a h ξ ζ (3 * q + 1) * ε (3 * q + 1) +
        rk3gl2Gamma fy Fy a h ξ ζ (3 * q + 2) * ε (3 * q + 2) := rfl

/-- Inter-block GL feedback coefficient `B_{3m}` for 1-based block index `m ≥ 1`:
for `m = q + 1`,
`B_{3(q+1)} = C f_y(x_{3q+1}, ζ_{3q+1}) α_{3q} + C f_y(x_{3q+2}, ζ_{3q+2}) α_{3q} α_{3q+1}`. -/
@[expose] noncomputable def rk3gl2B (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) (m : ℕ) : ℝ :=
  gl2Weight * fy (rk3gl2Grid a h (3 * m - 2)) (ζ (3 * m - 2)) *
      rk3gl2Alpha Fy a h ξ (3 * m - 3) +
    gl2Weight * fy (rk3gl2Grid a h (3 * m - 1)) (ζ (3 * m - 1)) *
      rk3gl2Alpha Fy a h ξ (3 * m - 3) * rk3gl2Alpha Fy a h ξ (3 * m - 2)

/-- Unfolding lemma for `rk3gl2B`. -/
lemma rk3gl2B_def (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) (m : ℕ) :
    rk3gl2B fy Fy a h ξ ζ m =
      gl2Weight * fy (rk3gl2Grid a h (3 * m - 2)) (ζ (3 * m - 2)) *
          rk3gl2Alpha Fy a h ξ (3 * m - 3) +
        gl2Weight * fy (rk3gl2Grid a h (3 * m - 1)) (ζ (3 * m - 1)) *
          rk3gl2Alpha Fy a h ξ (3 * m - 3) * rk3gl2Alpha Fy a h ξ (3 * m - 2) := rfl

/-- Evaluation of `B_{3(q+1)}` at 1-based block index `m = q + 1`. -/
@[simp, grind =] lemma rk3gl2B_succ (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) (q : ℕ) :
    rk3gl2B fy Fy a h ξ ζ (q + 1) =
      gl2Weight * fy (rk3gl2Grid a h (3 * q + 1)) (ζ (3 * q + 1)) *
          rk3gl2Alpha Fy a h ξ (3 * q) +
        gl2Weight * fy (rk3gl2Grid a h (3 * q + 2)) (ζ (3 * q + 2)) *
          rk3gl2Alpha Fy a h ξ (3 * q) * rk3gl2Alpha Fy a h ξ (3 * q + 1) := by
  have h1 : 3 * (q + 1) - 2 = 3 * q + 1 := by omega
  have h2 : 3 * (q + 1) - 1 = 3 * q + 2 := by omega
  have h3 : 3 * (q + 1) - 3 = 3 * q := by omega
  simp [rk3gl2B_def, h1, h2, h3]

/-- Closed-form Green's-function coefficient `G_{N, i}` in `Δ_{3N} = ∑_{i=1}^{3N} G_{N, i} ε_i`:
for node `i ≥ 1` in 1-based block `m = (i - 1) / 3 + 1`,
`G_{N, 3m} = ∏_{k = m + 1}^N (1 + B_{3k} h)` and
`G_{N, 3m - 2} = γ_{3m - 2} h G_{N, 3m}`, `G_{N, 3m - 1} = γ_{3m - 1} h G_{N, 3m}`. -/
@[expose] noncomputable def rk3gl2GreenCoeff (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) (N i : ℕ) : ℝ :=
  let m : ℕ := (i - 1) / 3 + 1
  let tail : ℝ := ∏ k ∈ Finset.Icc (m + 1) N, (1 + rk3gl2B fy Fy a h ξ ζ k * h)
  if i % 3 = 0 then tail else rk3gl2Gamma fy Fy a h ξ ζ i * h * tail

/-- Unfolding lemma for `rk3gl2GreenCoeff`. -/
lemma rk3gl2GreenCoeff_def (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) (N i : ℕ) :
    rk3gl2GreenCoeff fy Fy a h ξ ζ N i =
      let m : ℕ := (i - 1) / 3 + 1
      let tail : ℝ := ∏ k ∈ Finset.Icc (m + 1) N, (1 + rk3gl2B fy Fy a h ξ ζ k * h)
      if i % 3 = 0 then tail else rk3gl2Gamma fy Fy a h ξ ζ i * h * tail := rfl

/-- Evaluation of `G_{N, 3(q+1)}` at the GL node of 0-based block `q`. -/
@[simp, grind =] lemma rk3gl2GreenCoeff_three_mul_succ (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) (N q : ℕ) :
    rk3gl2GreenCoeff fy Fy a h ξ ζ N (3 * (q + 1)) =
      ∏ k ∈ Finset.Icc (q + 2) N, (1 + rk3gl2B fy Fy a h ξ ζ k * h) := by
  have hmod : (3 * (q + 1)) % 3 = 0 := by omega
  have hdiv : (3 * (q + 1) - 1) / 3 + 1 = q + 1 := by omega
  rw [rk3gl2GreenCoeff_def]
  dsimp only
  split_ifs
  rw [hdiv]

/-- Evaluation of `G_{N, 3q + 1}` at the first interior node of 0-based block `q`. -/
@[simp, grind =] lemma rk3gl2GreenCoeff_three_mul_add_one (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) (N q : ℕ) :
    rk3gl2GreenCoeff fy Fy a h ξ ζ N (3 * q + 1) =
      rk3gl2Gamma fy Fy a h ξ ζ (3 * q + 1) * h *
        ∏ k ∈ Finset.Icc (q + 2) N, (1 + rk3gl2B fy Fy a h ξ ζ k * h) := by
  have hmod : (3 * q + 1) % 3 ≠ 0 := by omega
  have hdiv : ((3 * q + 1) - 1) / 3 + 1 = q + 1 := by omega
  rw [rk3gl2GreenCoeff_def]
  dsimp only
  split_ifs with hcond
  · exact (hmod hcond).elim
  · rw [hdiv]

/-- Evaluation of `G_{N, 3q + 2}` at the second interior node of 0-based block `q`. -/
@[simp, grind =] lemma rk3gl2GreenCoeff_three_mul_add_two (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) (N q : ℕ) :
    rk3gl2GreenCoeff fy Fy a h ξ ζ N (3 * q + 2) =
      rk3gl2Gamma fy Fy a h ξ ζ (3 * q + 2) * h *
        ∏ k ∈ Finset.Icc (q + 2) N, (1 + rk3gl2B fy Fy a h ξ ζ k * h) := by
  have hmod : (3 * q + 2) % 3 ≠ 0 := by omega
  have hdiv : ((3 * q + 2) - 1) / 3 + 1 = q + 1 := by omega
  rw [rk3gl2GreenCoeff_def]
  dsimp only
  split_ifs with hcond
  · exact (hmod hcond).elim
  · rw [hdiv]

end Papers.arxiv_2408_07186
