module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Ma, Jin Zhang, Xinyi Feng, Chunxiao
   Zhang, "Supercloseness of the DDG method for a singularly perturbed convection diffusion
   problem on Shishkin mesh", arXiv:2402.08912 (v1), https://arxiv.org/abs/2402.08912. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLobattoLebesgue
public import PaperLib.NumericalAnalysis.Quadrature.GaussLobattoStability
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2402_08912.BrokenSpace

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.Analysis.MvPolynomial.MarkovBernstein.Univariate
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Cellwise Gauss–Lobatto Interpolation, Approximation Bounds, and Superconvergence

This module formalizes cellwise Gauss–Lobatto–Legendre Lagrange interpolation `gaussLobattoProj`
in `dgSpace P k` on `Partition1D a b N` for `arXiv:2402.08912v1`, proving nodal/endpoint trace
exactness, jump vanishing, `L^∞` stability, `L^∞`/`L^2`/`W^{l, q}` error bounds (`l = 0, 1, 2`),
and order-`(k + 1)` diffusive inner-product superconvergence (`\eqref{eq:z v}`).

## Main declarations

- `Papers.arxiv_2402_08912.cellAffineFromRef`, `cellAffineToRef`, `cellGaussLobattoNode`:
  reference-cell affine maps and cell Gauss–Lobatto nodes `x_{j-1} = z_0 < ⋯ < z_k = x_j`.
- `Papers.arxiv_2402_08912.cellGaussLobattoPoly`, `gaussLobattoProj`: cellwise and global
  Gauss–Lobatto interpolant `G_k w : dgSpace P k`, with linearity, polynomial reproduction, and
  vanishing jumps `nodeJump`.
- `Papers.arxiv_2402_08912.abs_eval_cellGaussLobattoPoly_le`,
  `abs_sub_cellGaussLobattoPoly_le`, `abs_deriv_sub_cellGaussLobattoPoly_le`,
  `abs_deriv_deriv_sub_cellGaussLobattoPoly_le`, `cellNorm_sub_gaussLobattoProj_le`,
  `cellNorm_deriv_sub_gaussLobattoProj_le`, `eLpNorm_iteratedDeriv_sub_gaussLobattoProj_le`,
  `abs_cellInner_deriv_sub_gaussLobattoProj_le`: stability, interpolation error
  (`\eqref{eq:interpolation-theory}`), and superconvergence (`\eqref{eq:z v}`).

## Source correspondence

- Section 4.1 (`\label{eq:z v}`, `lines 513–526`): cellwise Gauss–Lobatto
  Lagrange interpolation $G_k w$, endpoint trace exactness, and diffusive inner-product
  superconvergence.
- Section 4.2 (`\label{eq:interpolation-theory}`, `lines 638–642`): $W^{l, q}(I_j)$ interpolation
  error bounds (`l = 0, 1`, `1 ≤ p, q ≤ ∞`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08912

open MeasureTheory Set Filter Polynomial Quadrature
open scoped Topology ENNReal

/-! ### 1. Reference-to-Cell Affine Maps and Cell Gauss–Lobatto Nodes -/

section AffineAndNodes

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

/-- Affine map `t ↦ x_{j - 1/2} + (h_j / 2) t` sending `[-1, 1]` onto `P.closedCell j`. -/
noncomputable def cellAffineFromRef (j : Fin N) (t : ℝ) : ℝ :=
  P.cellMid j + (P.cellLen j / 2) * t
/-- Unfolded definition of `cellAffineFromRef`. -/
theorem cellAffineFromRef_def (j : Fin N) :
    cellAffineFromRef P j = fun t ↦ P.cellMid j + (P.cellLen j / 2) * t := by rfl
@[grind =] theorem cellAffineFromRef_apply (j : Fin N) (t : ℝ) :
    cellAffineFromRef P j t = P.cellMid j + (P.cellLen j / 2) * t := by rfl

/-- Inverse affine map `x ↦ 2 (x - x_{j - 1/2}) / h_j` sending `P.closedCell j` onto `[-1, 1]`. -/
noncomputable def cellAffineToRef (j : Fin N) (x : ℝ) : ℝ := 2 * (x - P.cellMid j) / P.cellLen j
/-- Unfolded definition of `cellAffineToRef`. -/
theorem cellAffineToRef_def (j : Fin N) :
    cellAffineToRef P j = fun x ↦ 2 * (x - P.cellMid j) / P.cellLen j := by rfl
@[grind =] theorem cellAffineToRef_apply (j : Fin N) (x : ℝ) :
    cellAffineToRef P j x = 2 * (x - P.cellMid j) / P.cellLen j := by rfl

@[simp, grind =] theorem cellAffineToRef_fromRef (j : Fin N) (t : ℝ) :
    cellAffineToRef P j (cellAffineFromRef P j t) = t := by
  simp only [cellAffineToRef_apply, cellAffineFromRef_apply]; field_simp [P.cellLen_ne_zero j]; ring
@[simp, grind =] theorem cellAffineFromRef_toRef (j : Fin N) (x : ℝ) :
    cellAffineFromRef P j (cellAffineToRef P j x) = x := by
  simp only [cellAffineFromRef_apply, cellAffineToRef_apply]; field_simp [P.cellLen_ne_zero j]; ring
@[simp, grind =] theorem cellAffineFromRef_neg_one (j : Fin N) :
    cellAffineFromRef P j (-1) = P.node j.castSucc := by
  rw [cellAffineFromRef_apply, Partition1D.cellMid_def, Partition1D.cellLen_def]; ring
@[simp, grind =] theorem cellAffineFromRef_one (j : Fin N) :
    cellAffineFromRef P j 1 = P.node j.succ := by
  rw [cellAffineFromRef_apply, Partition1D.cellMid_def, Partition1D.cellLen_def]; ring
@[simp, grind =] theorem cellAffineToRef_castSucc (j : Fin N) :
    cellAffineToRef P j (P.node j.castSucc) = -1 := by
  rw [← cellAffineFromRef_neg_one P j, cellAffineToRef_fromRef]
@[simp, grind =] theorem cellAffineToRef_succ (j : Fin N) :
    cellAffineToRef P j (P.node j.succ) = 1 := by
  rw [← cellAffineFromRef_one P j, cellAffineToRef_fromRef]

/-- Strict monotonicity of `cellAffineFromRef P j`. -/
theorem strictMono_cellAffineFromRef (j : Fin N) : StrictMono (cellAffineFromRef P j) :=
  fun _ _ h ↦ by
    simp only [cellAffineFromRef_apply]
    linarith [mul_lt_mul_of_pos_left h (half_pos (P.cellLen_pos j))]
/-- `cellAffineFromRef P j` maps `[-1, 1]` into `P.closedCell j`. -/
theorem cellAffineFromRef_mem_closedCell (j : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    cellAffineFromRef P j t ∈ P.closedCell j := by
  rw [Partition1D.mem_closedCell, ← cellAffineFromRef_neg_one P j, ← cellAffineFromRef_one P j]
  exact ⟨(strictMono_cellAffineFromRef P j).monotone ht.1,
    (strictMono_cellAffineFromRef P j).monotone ht.2⟩
/-- `cellAffineFromRef P j` maps `(-1, 1)` into `P.cell j`. -/
theorem cellAffineFromRef_mem_cell (j : Fin N) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    cellAffineFromRef P j t ∈ P.cell j := by
  rw [Partition1D.mem_cell, ← cellAffineFromRef_neg_one P j, ← cellAffineFromRef_one P j]
  exact ⟨strictMono_cellAffineFromRef P j ht.1, strictMono_cellAffineFromRef P j ht.2⟩
/-- `cellAffineToRef P j` maps `P.closedCell j` into `[-1, 1]`. -/
theorem cellAffineToRef_mem_Icc (j : Fin N) {x : ℝ} (hx : x ∈ P.closedCell j) :
    cellAffineToRef P j x ∈ Set.Icc (-1 : ℝ) 1 := by
  have habs := P.abs_sub_cellMid_le_half_cellLen j hx; have hpos := P.cellLen_pos j
  rw [Set.mem_Icc, ← abs_le, cellAffineToRef_apply, abs_div, abs_mul,
    abs_of_pos (zero_lt_two' ℝ), abs_of_pos hpos, div_le_one hpos]; linarith
/-- `cellAffineToRef P j` maps `P.cell j` into `(-1, 1)`. -/
theorem cellAffineToRef_mem_Ioo (j : Fin N) {x : ℝ} (hx : x ∈ P.cell j) :
    cellAffineToRef P j x ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [Partition1D.mem_cell] at hx
  have hpos : 0 < P.node j.succ - P.node j.castSucc := sub_pos.mpr (P.node_castSucc_lt_succ j)
  rw [Set.mem_Ioo, cellAffineToRef_apply, Partition1D.cellMid_def, Partition1D.cellLen_def,
    lt_div_iff₀ hpos, div_lt_iff₀ hpos]; constructor <;> linarith
/-- The `s`-th Gauss–Lobatto–Legendre node on `P.closedCell j` (`0 ≤ s ≤ k`). -/
noncomputable def cellGaussLobattoNode (k : ℕ) (j : Fin N) (s : Fin (k + 1)) : ℝ :=
  cellAffineFromRef P j (Quadrature.gaussLobattoNodes k s)
/-- Unfolded definition of `cellGaussLobattoNode`. -/
theorem cellGaussLobattoNode_def (k : ℕ) (j : Fin N) :
    cellGaussLobattoNode P k j =
      fun s ↦ cellAffineFromRef P j (Quadrature.gaussLobattoNodes k s) := by rfl
@[grind =] theorem cellGaussLobattoNode_apply (k : ℕ) (j : Fin N) (s : Fin (k + 1)) :
    cellGaussLobattoNode P k j s =
      cellAffineFromRef P j (Quadrature.gaussLobattoNodes k s) := by rfl
@[simp, grind =] theorem cellGaussLobattoNode_zero (k : ℕ) (j : Fin N) :
    cellGaussLobattoNode P k j 0 = P.node j.castSucc := by
  rw [cellGaussLobattoNode_apply, Quadrature.gaussLobattoNodes_zero, cellAffineFromRef_neg_one]
/-- For `1 ≤ k`, the final Gauss–Lobatto node on cell `j` is `P.node j.succ`. -/
theorem cellGaussLobattoNode_last {k : ℕ} (hk : 1 ≤ k) (j : Fin N) :
    cellGaussLobattoNode P k j (Fin.last k) = P.node j.succ := by
  rw [cellGaussLobattoNode_apply, Quadrature.gaussLobattoNodes_last hk, cellAffineFromRef_one]
/-- Strict monotonicity of `cellGaussLobattoNode P k j` for `1 ≤ k`. -/
theorem strictMono_cellGaussLobattoNode {k : ℕ} (hk : 1 ≤ k) (j : Fin N) :
    StrictMono (cellGaussLobattoNode P k j) :=
  (strictMono_cellAffineFromRef P j).comp (Quadrature.strictMono_gaussLobattoNodes hk)
/-- Injectivity of `cellGaussLobattoNode P k j`. -/
theorem injective_cellGaussLobattoNode (k : ℕ) (j : Fin N) :
    Function.Injective (cellGaussLobattoNode P k j) :=
  (strictMono_cellAffineFromRef P j).injective.comp (Quadrature.injective_gaussLobattoNodes k)
/-- Every cell Gauss–Lobatto node belongs to `P.closedCell j`. -/
theorem cellGaussLobattoNode_mem_closedCell (k : ℕ) (j : Fin N) (s : Fin (k + 1)) :
    cellGaussLobattoNode P k j s ∈ P.closedCell j :=
  cellAffineFromRef_mem_closedCell P j (Quadrature.gaussLobattoNodes_mem_Icc k s)
/-- Interior cell Gauss–Lobatto nodes (`0 < s < k`, `1 ≤ k`) lie in the open cell `P.cell j`. -/
theorem cellGaussLobattoNode_interior_mem_cell {k : ℕ} (hk : 1 ≤ k) (j : Fin N)
    {s : Fin (k + 1)} (hs0 : 0 < s.val) (hsk : s.val < k) :
    cellGaussLobattoNode P k j s ∈ P.cell j :=
  cellAffineFromRef_mem_cell P j
    (Quadrature.gaussLobattoNodes_interior_mem_Ioo hk (by omega) (by omega))
/-- Interior cell Gauss–Lobatto nodes (`0 < s < k`, `1 ≤ k`) map under `cellAffineToRef` to zeros
of `(Polynomial.legendre k).derivative`. -/
theorem eval_derivative_legendre_cellGaussLobattoNode {k : ℕ} (hk : 1 ≤ k) (j : Fin N)
    {s : Fin (k + 1)} (hs0 : 0 < s.val) (hsk : s.val < k) :
    (Polynomial.legendre k).derivative.eval
      (cellAffineToRef P j (cellGaussLobattoNode P k j s)) = 0 := by
  rw [cellGaussLobattoNode_apply, cellAffineToRef_fromRef]
  exact Quadrature.eval_derivative_legendre_gaussLobattoNodes hk (by omega) (by omega)
end AffineAndNodes
/-! ### 2. Cellwise Gauss–Lobatto Polynomial and Global Projection `gaussLobattoProj` -/
section OperatorAndTraces
variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
/-- Affine linear polynomial `(2 / h_j) * (X - x_{j - 1/2})` representing `cellAffineToRef P j`. -/
noncomputable def cellToRefPoly (j : Fin N) : ℝ[X] :=
  Polynomial.C (2 / P.cellLen j) * (Polynomial.X - Polynomial.C (P.cellMid j))
/-- Unfolded definition of `cellToRefPoly`. -/
theorem cellToRefPoly_def (j : Fin N) :
    cellToRefPoly P j =
      Polynomial.C (2 / P.cellLen j) * (Polynomial.X - Polynomial.C (P.cellMid j)) := by rfl
@[simp, grind =] theorem eval_cellToRefPoly (j : Fin N) (x : ℝ) :
    (cellToRefPoly P j).eval x = cellAffineToRef P j x := by
  simp only [cellToRefPoly_def, cellAffineToRef_apply, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X]; ring
@[simp] theorem derivative_cellToRefPoly (j : Fin N) :
    (cellToRefPoly P j).derivative = Polynomial.C (2 / P.cellLen j) := by simp [cellToRefPoly_def]
/-- Degree bound `(cellToRefPoly P j).natDegree ≤ 1`. -/
theorem natDegree_cellToRefPoly_le (j : Fin N) : (cellToRefPoly P j).natDegree ≤ 1 :=
  (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C _).le
/-- Affine linear polynomial `x_{j-1/2} + (h_j / 2) * X` representing `cellAffineFromRef P j`. -/
noncomputable def cellFromRefPoly (j : Fin N) : ℝ[X] :=
  Polynomial.C (P.cellMid j) + Polynomial.C (P.cellLen j / 2) * Polynomial.X
/-- Unfolded definition of `cellFromRefPoly`. -/
theorem cellFromRefPoly_def (j : Fin N) :
    cellFromRefPoly P j =
      Polynomial.C (P.cellMid j) + Polynomial.C (P.cellLen j / 2) * Polynomial.X := by rfl
@[simp, grind =] theorem eval_cellFromRefPoly (j : Fin N) (t : ℝ) :
    (cellFromRefPoly P j).eval t = cellAffineFromRef P j t := by
  simp [cellFromRefPoly_def, cellAffineFromRef_apply]
@[simp] theorem derivative_cellFromRefPoly (j : Fin N) :
    (cellFromRefPoly P j).derivative = Polynomial.C (P.cellLen j / 2) := by
  simp [cellFromRefPoly_def]
/-- Degree bound `(cellFromRefPoly P j).natDegree ≤ 1`. -/
theorem natDegree_cellFromRefPoly_le (j : Fin N) : (cellFromRefPoly P j).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))

/-- Cellwise degree-`≤ k` Gauss–Lobatto–Legendre interpolating polynomial of `w` on cell `j`. -/
noncomputable def cellGaussLobattoPoly (k : ℕ) (w : ℝ → ℝ) (j : Fin N) : ℝ[X] :=
  (Quadrature.gaussLobattoInterp k (fun t ↦ w (cellAffineFromRef P j t))).comp (cellToRefPoly P j)
/-- Unfolded definition of `cellGaussLobattoPoly`. -/
theorem cellGaussLobattoPoly_def (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    cellGaussLobattoPoly P k w j =
      (Quadrature.gaussLobattoInterp k (fun t ↦ w (cellAffineFromRef P j t))).comp
        (Polynomial.C (2 / P.cellLen j) * (Polynomial.X - Polynomial.C (P.cellMid j))) := by rfl
/-- Pointwise evaluation formula for `cellGaussLobattoPoly`. -/
@[grind =] theorem eval_cellGaussLobattoPoly (k : ℕ) (w : ℝ → ℝ) (j : Fin N) (x : ℝ) :
    (cellGaussLobattoPoly P k w j).eval x =
      (Quadrature.gaussLobattoInterp k (fun t ↦ w (cellAffineFromRef P j t))).eval
        (cellAffineToRef P j x) := by
  rw [cellGaussLobattoPoly, Polynomial.eval_comp, eval_cellToRefPoly]
/-- First derivative evaluation formula for `cellGaussLobattoPoly`. -/
theorem eval_derivative_cellGaussLobattoPoly (k : ℕ) (w : ℝ → ℝ) (j : Fin N) (x : ℝ) :
    (cellGaussLobattoPoly P k w j).derivative.eval x =
      (2 / P.cellLen j) *
        (Quadrature.gaussLobattoInterp k
          (fun t ↦ w (cellAffineFromRef P j t))).derivative.eval (cellAffineToRef P j x) := by
  rw [cellGaussLobattoPoly, Polynomial.derivative_comp, derivative_cellToRefPoly,
    Polynomial.eval_mul, Polynomial.eval_comp, eval_cellToRefPoly, Polynomial.eval_C, mul_comm]

/-- Second derivative evaluation formula for `cellGaussLobattoPoly`. -/
theorem eval_derivative_derivative_cellGaussLobattoPoly (k : ℕ) (w : ℝ → ℝ) (j : Fin N) (x : ℝ) :
    (cellGaussLobattoPoly P k w j).derivative.derivative.eval x =
      (2 / P.cellLen j) ^ 2 *
        (Quadrature.gaussLobattoInterp k
          (fun t ↦ w (cellAffineFromRef P j t))).derivative.derivative.eval
          (cellAffineToRef P j x) := by
  have hd1 : (cellGaussLobattoPoly P k w j).derivative =
      Polynomial.C (2 / P.cellLen j) *
        (Quadrature.gaussLobattoInterp k
          (fun t ↦ w (cellAffineFromRef P j t))).derivative.comp (cellToRefPoly P j) := by
    rw [cellGaussLobattoPoly, Polynomial.derivative_comp, derivative_cellToRefPoly, mul_comm]
  rw [hd1, Polynomial.derivative_C_mul, Polynomial.derivative_comp, derivative_cellToRefPoly,
    Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_comp, eval_cellToRefPoly,
    Polynomial.eval_C]; ring

/-- Natural-degree bound `(cellGaussLobattoPoly P k w j).natDegree ≤ k`. -/
theorem natDegree_cellGaussLobattoPoly_le (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    (cellGaussLobattoPoly P k w j).natDegree ≤ k :=
  Polynomial.natDegree_comp_le.trans <|
    (Nat.mul_le_mul_right _ (Quadrature.natDegree_gaussLobattoInterp_le k _)).trans
      ((Nat.mul_le_mul_left _ (natDegree_cellToRefPoly_le P j)).trans (Nat.mul_one k).le)

/-- Membership `cellGaussLobattoPoly P k w j ∈ Polynomial.degreeLE ℝ k`. -/
theorem cellGaussLobattoPoly_mem_degreeLE (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    cellGaussLobattoPoly P k w j ∈ Polynomial.degreeLE ℝ k :=
  Polynomial.mem_degreeLE.mpr <| Polynomial.degree_le_natDegree.trans
    (WithBot.coe_le_coe.mpr (natDegree_cellGaussLobattoPoly_le P k w j))

/-- Nodal interpolation property at every `cellGaussLobattoNode P k j s`. -/
@[simp, grind =] theorem eval_cellGaussLobattoPoly_node (k : ℕ) (w : ℝ → ℝ) (j : Fin N)
    (s : Fin (k + 1)) :
    (cellGaussLobattoPoly P k w j).eval (cellGaussLobattoNode P k j s) =
      w (cellGaussLobattoNode P k j s) := by
  rw [eval_cellGaussLobattoPoly, cellGaussLobattoNode_apply, cellAffineToRef_fromRef,
    Quadrature.eval_gaussLobattoInterp_node]
/-- Left cell-endpoint exactness of `cellGaussLobattoPoly`. -/
@[simp, grind =] theorem eval_cellGaussLobattoPoly_castSucc (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    (cellGaussLobattoPoly P k w j).eval (P.node j.castSucc) = w (P.node j.castSucc) := by
  rw [← cellGaussLobattoNode_zero P k j, eval_cellGaussLobattoPoly_node]
/-- Right cell-endpoint exactness of `cellGaussLobattoPoly` for `1 ≤ k`. -/
theorem eval_cellGaussLobattoPoly_succ {k : ℕ} (hk : 1 ≤ k) (w : ℝ → ℝ) (j : Fin N) :
    (cellGaussLobattoPoly P k w j).eval (P.node j.succ) = w (P.node j.succ) := by
  rw [← cellGaussLobattoNode_last P hk j, eval_cellGaussLobattoPoly_node]

/-- Exact polynomial reproduction of `cellGaussLobattoPoly` for `q.natDegree ≤ k`. -/
theorem cellGaussLobattoPoly_poly {k : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ k) (j : Fin N) :
    cellGaussLobattoPoly P k (fun x ↦ q.eval x) j = q := by
  let qRef : ℝ[X] := q.comp (cellFromRefPoly P j)
  have hqRef_deg : qRef.natDegree ≤ k := Polynomial.natDegree_comp_le.trans <|
    (Nat.mul_le_mul_right _ hq).trans
      ((Nat.mul_le_mul_left _ (natDegree_cellFromRefPoly_le P j)).trans (Nat.mul_one k).le)
  have hfun : (fun t ↦ q.eval (cellAffineFromRef P j t)) = fun t ↦ qRef.eval t :=
    funext fun t ↦ by simp [qRef, Polynomial.eval_comp]
  apply Polynomial.funext; intro x
  rw [eval_cellGaussLobattoPoly, hfun, Quadrature.gaussLobattoInterp_poly hqRef_deg]
  simp only [qRef, Polynomial.eval_comp, eval_cellFromRefPoly, cellAffineFromRef_toRef]

@[simp, grind =] theorem cellGaussLobattoPoly_zero (k : ℕ) (j : Fin N) :
    cellGaussLobattoPoly P k 0 j = 0 := by
  simpa [Pi.zero_def] using cellGaussLobattoPoly_poly P (k := k) (q := 0) (by simp) j
/-- Additivity of `cellGaussLobattoPoly`. -/
theorem cellGaussLobattoPoly_add (k : ℕ) (u v : ℝ → ℝ) (j : Fin N) :
    cellGaussLobattoPoly P k (u + v) j =
      cellGaussLobattoPoly P k u j + cellGaussLobattoPoly P k v j :=
  Polynomial.funext fun _ ↦ by simp [eval_cellGaussLobattoPoly, Quadrature.gaussLobattoInterp_add]
/-- Subtraction linearity of `cellGaussLobattoPoly`. -/
theorem cellGaussLobattoPoly_sub (k : ℕ) (u v : ℝ → ℝ) (j : Fin N) :
    cellGaussLobattoPoly P k (u - v) j =
      cellGaussLobattoPoly P k u j - cellGaussLobattoPoly P k v j :=
  Polynomial.funext fun _ ↦ by simp [eval_cellGaussLobattoPoly, Quadrature.gaussLobattoInterp_sub]
/-- Scalar homogeneity of `cellGaussLobattoPoly`. -/
theorem cellGaussLobattoPoly_smul (k : ℕ) (c : ℝ) (u : ℝ → ℝ) (j : Fin N) :
    cellGaussLobattoPoly P k (c • u) j = c • cellGaussLobattoPoly P k u j :=
  Polynomial.funext fun _ ↦ by simp [eval_cellGaussLobattoPoly, Quadrature.gaussLobattoInterp_smul]

/-- Global cellwise Gauss–Lobatto projection `G_k w : dgSpace P k`. -/
noncomputable def gaussLobattoProj (k : ℕ) (w : ℝ → ℝ) : dgSpace P k :=
  ⟨piecewisePoly P (cellGaussLobattoPoly P k w),
    piecewisePoly_mem_dgSpace P (cellGaussLobattoPoly_mem_degreeLE P k w)⟩
/-- Unfolded function-level definition of `gaussLobattoProj`. -/
theorem gaussLobattoProj_coe_def (k : ℕ) (w : ℝ → ℝ) :
    (gaussLobattoProj P k w : ℝ → ℝ) = piecewisePoly P (cellGaussLobattoPoly P k w) := by rfl
@[simp, grind =] theorem dgCellPoly_gaussLobattoProj (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    dgCellPoly P (gaussLobattoProj P k w) j = cellGaussLobattoPoly P k w j :=
  congr_fun (piecewisePoly_injective P (piecewisePoly_dgCellPoly P (gaussLobattoProj P k w))) j
/-- On `P.cell j`, `(gaussLobattoProj P k w).1` equals `(cellGaussLobattoPoly P k w j).eval`. -/
theorem eqOn_gaussLobattoProj_cell (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    Set.EqOn (gaussLobattoProj P k w).1 (fun x ↦ (cellGaussLobattoPoly P k w j).eval x)
      (P.cell j) :=
  eqOn_piecewisePoly_cell P (cellGaussLobattoPoly P k w) j

@[simp, grind =] theorem gaussLobattoProj_zero (k : ℕ) : gaussLobattoProj P k 0 = 0 :=
  Subtype.ext <| by
    rw [gaussLobattoProj_coe_def,
      show cellGaussLobattoPoly P k 0 = 0 from funext (cellGaussLobattoPoly_zero P k),
      piecewisePoly_zero, Submodule.coe_zero]
/-- Additivity of `gaussLobattoProj`. -/
theorem gaussLobattoProj_add (k : ℕ) (u v : ℝ → ℝ) :
    gaussLobattoProj P k (u + v) = gaussLobattoProj P k u + gaussLobattoProj P k v :=
  Subtype.ext <| by
    rw [Submodule.coe_add, gaussLobattoProj_coe_def, gaussLobattoProj_coe_def,
      gaussLobattoProj_coe_def, ← piecewisePoly_add]
    exact congrArg (piecewisePoly P) (funext (cellGaussLobattoPoly_add P k u v))
/-- Subtraction linearity of `gaussLobattoProj`. -/
theorem gaussLobattoProj_sub (k : ℕ) (u v : ℝ → ℝ) :
    gaussLobattoProj P k (u - v) = gaussLobattoProj P k u - gaussLobattoProj P k v :=
  Subtype.ext <| by
    rw [Submodule.coe_sub, gaussLobattoProj_coe_def, gaussLobattoProj_coe_def,
      gaussLobattoProj_coe_def, ← piecewisePoly_sub]
    exact congrArg (piecewisePoly P) (funext (cellGaussLobattoPoly_sub P k u v))
/-- Scalar homogeneity of `gaussLobattoProj`. -/
theorem gaussLobattoProj_smul (k : ℕ) (c : ℝ) (u : ℝ → ℝ) :
    gaussLobattoProj P k (c • u) = c • gaussLobattoProj P k u :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, gaussLobattoProj_coe_def, gaussLobattoProj_coe_def,
      ← piecewisePoly_smul]
    exact congrArg (piecewisePoly P) (funext (cellGaussLobattoPoly_smul P k c u))

/-- Exact reproduction of global polynomials of degree `≤ k` by `gaussLobattoProj P k`. -/
theorem gaussLobattoProj_poly {k : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ k) :
    (gaussLobattoProj P k (fun x ↦ q.eval x) : ℝ → ℝ) = piecewisePoly P (fun _ ↦ q) := by
  rw [gaussLobattoProj_coe_def]
  exact congrArg (piecewisePoly P) (funext (cellGaussLobattoPoly_poly P hq))

/-- Right-hand trace exactness at every cell left endpoint `P.node j.castSucc`. -/
@[simp, grind =] theorem rightLim_gaussLobattoProj_castSucc (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    rightLim (gaussLobattoProj P k w).1 (P.node j.castSucc) = w (P.node j.castSucc) := by
  rw [gaussLobattoProj_coe_def, rightLim_piecewisePoly_castSucc, eval_cellGaussLobattoPoly_castSucc]

/-- Left-hand trace exactness at every cell right endpoint `P.node j.succ` (`1 ≤ k`). -/
theorem leftLim_gaussLobattoProj_succ {k : ℕ} (hk : 1 ≤ k) (w : ℝ → ℝ) (j : Fin N) :
    leftLim (gaussLobattoProj P k w).1 (P.node j.succ) = w (P.node j.succ) := by
  rw [gaussLobattoProj_coe_def, leftLim_piecewisePoly_succ, eval_cellGaussLobattoPoly_succ P hk]

/-- Right-hand trace of `gaussLobattoProj P k w` at any node `P.node j` (`j < N`). -/
theorem rightLim_gaussLobattoProj_node (k : ℕ) (w : ℝ → ℝ) {j : Fin (N + 1)} (hj : j.val < N) :
    rightLim (gaussLobattoProj P k w).1 (P.node j) = w (P.node j) := by
  rw [show j = (⟨j.val, hj⟩ : Fin N).castSucc from Fin.ext rfl, rightLim_gaussLobattoProj_castSucc]

/-- Left-hand trace of `gaussLobattoProj P k w` at any node `P.node j` (`0 < j`, `1 ≤ k`). -/
theorem leftLim_gaussLobattoProj_node {k : ℕ} (hk : 1 ≤ k) (w : ℝ → ℝ) {j : Fin (N + 1)}
    (hj : 0 < j.val) :
    leftLim (gaussLobattoProj P k w).1 (P.node j) = w (P.node j) := by
  rw [show j = (⟨j.val - 1, by omega⟩ : Fin N).succ from Fin.ext (by simp; omega),
    leftLim_gaussLobattoProj_succ P hk]

/-- Right-hand residual vanishes at `P.node j` (`j < N`) when `w` is continuous on `[a, b]`. -/
theorem rightLim_sub_gaussLobattoProj_eq_zero (k : ℕ) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) {j : Fin (N + 1)} (hj : j.val < N) :
    rightLim (w - (gaussLobattoProj P k w).1) (P.node j) = 0 := by
  have hw_tr := hasCellTraces_of_continuousOn_Icc P hw
  have hg_tr := hasCellTraces_dgSpace P (gaussLobattoProj P k w)
  have hlt_b : P.node j < b := (P.strictMono_node (Fin.lt_def.mpr hj)).trans_eq P.node_last
  rw [sub_eq_add_neg, hw_tr.rightLim_add hg_tr.neg hj,
    show -(gaussLobattoProj P k w).1 = (-1 : ℝ) • (gaussLobattoProj P k w).1 by ext; simp,
    hg_tr.rightLim_smul (-1 : ℝ) hj,
    rightLim_eq_of_continuousOn_Icc hlt_b (hw.mono (Set.Icc_subset_Icc_left (P.left_le_node j))),
    rightLim_gaussLobattoProj_node P k w hj]; ring

/-- Left-hand residual vanishes at `P.node j` (`0 < j`, `1 ≤ k`) for continuous `w` on `[a, b]`. -/
theorem leftLim_sub_gaussLobattoProj_eq_zero {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) {j : Fin (N + 1)} (hj : 0 < j.val) :
    leftLim (w - (gaussLobattoProj P k w).1) (P.node j) = 0 := by
  have hw_tr := hasCellTraces_of_continuousOn_Icc P hw
  have hg_tr := hasCellTraces_dgSpace P (gaussLobattoProj P k w)
  have hlt_a := P.node_zero.symm.trans_lt (P.strictMono_node (Fin.lt_def.mpr hj))
  rw [sub_eq_add_neg, hw_tr.leftLim_add hg_tr.neg hj,
    show -(gaussLobattoProj P k w).1 = (-1 : ℝ) • (gaussLobattoProj P k w).1 by ext; simp,
    hg_tr.leftLim_smul (-1 : ℝ) hj,
    leftLim_eq_of_continuousOn_Icc hlt_a (hw.mono (Set.Icc_subset_Icc_right (P.node_le_right j))),
    leftLim_gaussLobattoProj_node P hk w hj]; ring

/-- For `1 ≤ k`, every interior jump of `gaussLobattoProj P k w` vanishes. -/
theorem nodeJump_gaussLobattoProj_interior {k : ℕ} (hk : 1 ≤ k) (w : ℝ → ℝ) {j : Fin (N + 1)}
    (hj0 : 0 < j.val) (hjN : j.val < N) : nodeJump P (gaussLobattoProj P k w).1 j = 0 := by
  rw [nodeJump_interior P _ hj0 hjN, rightLim_gaussLobattoProj_node P k w hjN,
    leftLim_gaussLobattoProj_node P hk w hj0, sub_self]
/-- For `1 ≤ k` and `w` continuous on `[a, b]`, every interior jump of `w - G_k w` vanishes. -/
theorem nodeJump_sub_gaussLobattoProj_interior {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) {j : Fin (N + 1)} (hj0 : 0 < j.val) (hjN : j.val < N) :
    nodeJump P (w - (gaussLobattoProj P k w).1) j = 0 := by
  rw [nodeJump_interior P _ hj0 hjN, rightLim_sub_gaussLobattoProj_eq_zero P k hw hjN,
    leftLim_sub_gaussLobattoProj_eq_zero P hk hw hj0, sub_self]
/-- At `j = 0`, `nodeJump P (w - G_k w) 0 = 0` for `w` continuous on `[a, b]`. -/
theorem nodeJump_sub_gaussLobattoProj_zero (k : ℕ) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) : nodeJump P (w - (gaussLobattoProj P k w).1) 0 = 0 := by
  have h := rightLim_sub_gaussLobattoProj_eq_zero P k hw P.pos_N (j := 0)
  rw [P.node_zero_eq] at h; rwa [nodeJump_zero]
/-- At `j = N` (`1 ≤ k`), `nodeJump P (w - G_k w) (Fin.last N) = 0` for continuous `w`. -/
theorem nodeJump_sub_gaussLobattoProj_last {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) :
    nodeJump P (w - (gaussLobattoProj P k w).1) (Fin.last N) = 0 := by
  have h := leftLim_sub_gaussLobattoProj_eq_zero P hk hw (j := Fin.last N) (by simp [P.pos_N])
  rw [P.node_last_eq] at h; rw [nodeJump_last, h, neg_zero]
/-- For `1 ≤ k` and `w` continuous on `[a, b]`, all jumps `nodeJump P (w - G_k w) j` vanish. -/
theorem nodeJump_sub_gaussLobattoProj {k : ℕ} (hk : 1 ≤ k) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) (j : Fin (N + 1)) :
    nodeJump P (w - (gaussLobattoProj P k w).1) j = 0 := by
  by_cases hj0 : j.val = 0
  · rw [(Fin.ext hj0 : j = 0)]; exact nodeJump_sub_gaussLobattoProj_zero P k hw
  · by_cases hjN : j.val = N
    · rw [(Fin.ext hjN : j = Fin.last N)]; exact nodeJump_sub_gaussLobattoProj_last P hk hw
    · exact nodeJump_sub_gaussLobattoProj_interior P hk hw (by omega) (by omega)

/-- Subpartition compatibility on `coarseSubpartition`: `cellGaussLobattoPoly` agrees on `Fin M`. -/
theorem cellGaussLobattoPoly_coarseSubpartition (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N)
    (k : ℕ) (w : ℝ → ℝ) (j : Fin M) :
    cellGaussLobattoPoly (P.coarseSubpartition M hM₁ hMN) k w j =
      cellGaussLobattoPoly P k w ⟨j.val, Nat.lt_trans j.isLt hMN⟩ :=
  Polynomial.funext fun _ ↦ by
    simp [eval_cellGaussLobattoPoly, cellAffineFromRef_apply, cellAffineToRef_apply]
/-- Subpartition compatibility on `fineSubpartition`:
`cellGaussLobattoPoly` agrees on `Fin (N - M)`. -/
theorem cellGaussLobattoPoly_fineSubpartition (M : ℕ) (hMN : M < N)
    (k : ℕ) (w : ℝ → ℝ) (j : Fin (N - M)) :
    cellGaussLobattoPoly (P.fineSubpartition M hMN) k w j =
      cellGaussLobattoPoly P k w ⟨M + j.val, by omega⟩ :=
  Polynomial.funext fun _ ↦ by
    simp [eval_cellGaussLobattoPoly, cellAffineFromRef_apply, cellAffineToRef_apply]

end OperatorAndTraces

/-! ### 3. Stability, Error Estimates (`\eqref{eq:interpolation-theory}`), and Superconvergence -/

section ErrorEstimatesAndSuperconvergence

/-- `L^∞` stability constant `Λ_k = gaussLobattoLebesgueConst * (1 + log k)`. -/
noncomputable def gaussLobattoStabConst (k : ℕ) : ℝ :=
  Quadrature.gaussLobattoLebesgueConst * (1 + Real.log k)
/-- Unfolded definition of `gaussLobattoStabConst`. -/
theorem gaussLobattoStabConst_def (k : ℕ) :
    gaussLobattoStabConst k = Quadrature.gaussLobattoLebesgueConst * (1 + Real.log k) := by rfl
/-- Positivity `0 < gaussLobattoStabConst k` for `1 ≤ k`. -/
theorem gaussLobattoStabConst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < gaussLobattoStabConst k :=
  mul_pos Quadrature.gaussLobattoLebesgueConst_pos
    (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk)])
/-- `L^2` error constant for `l = 0`: `C_0^{L²}(k) = (1 + Λ_k) / k!`. -/
noncomputable def gaussLobattoErrL2Const0 (k : ℕ) : ℝ :=
  (1 + gaussLobattoStabConst k) / (k.factorial : ℝ)
/-- Unfolded definition of `gaussLobattoErrL2Const0`. -/
theorem gaussLobattoErrL2Const0_def (k : ℕ) :
    gaussLobattoErrL2Const0 k = (1 + gaussLobattoStabConst k) / (k.factorial : ℝ) := by rfl
/-- Positivity `0 < gaussLobattoErrL2Const0 k` for `1 ≤ k`. -/
theorem gaussLobattoErrL2Const0_pos {k : ℕ} (hk : 1 ≤ k) : 0 < gaussLobattoErrL2Const0 k :=
  div_pos (by linarith [gaussLobattoStabConst_pos hk]) (Nat.cast_pos.mpr (Nat.factorial_pos _))
/-- `H^1` seminorm error constant for `l = 1`: `C_1^{L²}(k) = 1 / (k - 1)! + 2 k² Λ_k / k!`. -/
noncomputable def gaussLobattoErrL2Const1 (k : ℕ) : ℝ :=
  1 / ((k - 1).factorial : ℝ) + 2 * (k : ℝ) ^ 2 * gaussLobattoStabConst k / (k.factorial : ℝ)
/-- Unfolded definition of `gaussLobattoErrL2Const1`. -/
theorem gaussLobattoErrL2Const1_def (k : ℕ) :
    gaussLobattoErrL2Const1 k = 1 / ((k - 1).factorial : ℝ) +
      2 * (k : ℝ) ^ 2 * gaussLobattoStabConst k / (k.factorial : ℝ) := by rfl
/-- Positivity `0 < gaussLobattoErrL2Const1 k` for `1 ≤ k`. -/
theorem gaussLobattoErrL2Const1_pos {k : ℕ} (hk : 1 ≤ k) : 0 < gaussLobattoErrL2Const1 k := by
  rw [gaussLobattoErrL2Const1_def]; have := (gaussLobattoStabConst_pos hk).le; positivity
/-- `L^∞` error constant for `l = 0`: `C_0(k) = (1 + Λ_k) / k!`. -/
noncomputable def gaussLobattoErrInfConst0 (k : ℕ) : ℝ := gaussLobattoErrL2Const0 k
/-- Unfolded definition of `gaussLobattoErrInfConst0`. -/
theorem gaussLobattoErrInfConst0_def (k : ℕ) :
    gaussLobattoErrInfConst0 k = gaussLobattoErrL2Const0 k := by rfl
/-- Positivity `0 < gaussLobattoErrInfConst0 k` for `1 ≤ k`. -/
theorem gaussLobattoErrInfConst0_pos {k : ℕ} (hk : 1 ≤ k) : 0 < gaussLobattoErrInfConst0 k :=
  gaussLobattoErrL2Const0_pos hk
/-- `W^{1, ∞}` error constant for `l = 1`: `C_1(k) = 1 / (k - 1)! + 2 k² Λ_k / k!`. -/
noncomputable def gaussLobattoErrInfConst1 (k : ℕ) : ℝ := gaussLobattoErrL2Const1 k
/-- Unfolded definition of `gaussLobattoErrInfConst1`. -/
theorem gaussLobattoErrInfConst1_def (k : ℕ) :
    gaussLobattoErrInfConst1 k = gaussLobattoErrL2Const1 k := by rfl
/-- Positivity `0 < gaussLobattoErrInfConst1 k` for `1 ≤ k`. -/
theorem gaussLobattoErrInfConst1_pos {k : ℕ} (hk : 1 ≤ k) : 0 < gaussLobattoErrInfConst1 k :=
  gaussLobattoErrL2Const1_pos hk
/-- `W^{2, ∞}` error constant for `l = 2`: `C_2(k) = 1 / (k - 2)! + 4 k⁴ Λ_k / k!`. -/
noncomputable def gaussLobattoErrInfConst2 (k : ℕ) : ℝ :=
  1 / ((k - 2).factorial : ℝ) + 4 * (k : ℝ) ^ 4 * gaussLobattoStabConst k / (k.factorial : ℝ)
/-- Unfolded definition of `gaussLobattoErrInfConst2`. -/
theorem gaussLobattoErrInfConst2_def (k : ℕ) :
    gaussLobattoErrInfConst2 k = 1 / ((k - 2).factorial : ℝ) +
      4 * (k : ℝ) ^ 4 * gaussLobattoStabConst k / (k.factorial : ℝ) := by rfl
/-- Positivity `0 < gaussLobattoErrInfConst2 k` for `1 ≤ k`. -/
theorem gaussLobattoErrInfConst2_pos {k : ℕ} (hk : 1 ≤ k) : 0 < gaussLobattoErrInfConst2 k := by
  rw [gaussLobattoErrInfConst2_def]; have := (gaussLobattoStabConst_pos hk).le; positivity
/-- Unified `W^{l, q}` error constant for `l ∈ {0, 1}` (`\eqref{eq:interpolation-theory}`). -/
noncomputable def gaussLobattoErrWlqConst (k : ℕ) : ℝ :=
  gaussLobattoErrL2Const0 k + gaussLobattoErrL2Const1 k
/-- Unfolded definition of `gaussLobattoErrWlqConst`. -/
theorem gaussLobattoErrWlqConst_def (k : ℕ) :
    gaussLobattoErrWlqConst k = gaussLobattoErrL2Const0 k + gaussLobattoErrL2Const1 k := by rfl
/-- Positivity `0 < gaussLobattoErrWlqConst k` for `1 ≤ k`. -/
theorem gaussLobattoErrWlqConst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < gaussLobattoErrWlqConst k :=
  add_pos (gaussLobattoErrL2Const0_pos hk) (gaussLobattoErrL2Const1_pos hk)
/-- Superconvergence constant for `\eqref{eq:z v}`: `2 k² (k + 1) (1 + Λ_k) / (k + 1)!`. -/
noncomputable def gaussLobattoSuperConst (k : ℕ) : ℝ :=
  2 * ((k : ℝ) ^ 2) * ((k : ℝ) + 1) * (1 + gaussLobattoStabConst k) / ((k + 1).factorial : ℝ)
/-- Unfolded definition of `gaussLobattoSuperConst`. -/
theorem gaussLobattoSuperConst_def (k : ℕ) :
    gaussLobattoSuperConst k = 2 * ((k : ℝ) ^ 2) * ((k : ℝ) + 1) * (1 + gaussLobattoStabConst k) /
      ((k + 1).factorial : ℝ) := by rfl
/-- Positivity `0 < gaussLobattoSuperConst k` for `1 ≤ k`. -/
theorem gaussLobattoSuperConst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < gaussLobattoSuperConst k := by
  rw [gaussLobattoSuperConst_def]
  have : (0 : ℝ) < k := Nat.cast_pos.mpr hk; have := gaussLobattoStabConst_pos hk; positivity

/-! #### Reference-Interval Analytic Helpers -/

/-- `m`-th iterated derivative of `r ↦ u (c + s * r)`. -/
theorem iteratedDeriv_comp_affine {u : ℝ → ℝ} (c s : ℝ) (m : ℕ) (hu : ContDiff ℝ m u) (t : ℝ) :
    iteratedDeriv m (fun r ↦ u (c + s * r)) t = s ^ m * iteratedDeriv m u (c + s * t) := by
  let f : ℝ → ℝ := fun z ↦ u (c + z)
  have hf : ContDiff ℝ m f := hu.comp (contDiff_const.add contDiff_id)
  have h1 := congr_fun (iteratedDeriv_comp_const_mul hf s) t
  have h2 : iteratedDeriv m f (s * t) = iteratedDeriv m u (c + s * t) :=
    congr_fun (iteratedDeriv_comp_const_add m u c) (s * t)
  exact h1.trans (by rw [h2])

/-- Smoothness preservation under affine pullback `r ↦ u (c + s * r)`. -/
theorem contDiff_comp_affine {u : ℝ → ℝ} {m : ℕ} (hu : ContDiff ℝ m u) (c s : ℝ) :
    ContDiff ℝ m (fun r ↦ u (c + s * r)) :=
  hu.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

private lemma contDiff_iteratedDeriv_nat {g : ℝ → ℝ} {n l : ℕ} (hg : ContDiff ℝ n g) (hln : l ≤ n) :
    ContDiff ℝ (n - l : ℕ) (iteratedDeriv l g) := by
  have hiff := contDiff_nat_iff_iteratedDeriv.mp hg
  have hcomp : ∀ m : ℕ, iteratedDeriv m (iteratedDeriv l g) = iteratedDeriv (m + l) g := fun m ↦ by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      Function.iterate_add_apply]
  exact contDiff_nat_iff_iteratedDeriv.mpr
    ⟨fun m hm ↦ by rw [hcomp]; exact hiff.1 (m + l) (by omega),
     fun m hm ↦ by rw [hcomp]; exact hiff.2 (m + l) (by omega)⟩

private lemma exists_poly_eq_taylorWithinEval (g : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) :
    ∃ T : ℝ[X], T.natDegree ≤ n ∧
      (∀ t : ℝ, T.eval t = taylorWithinEval g n Set.univ x₀ t) := by
  let T : ℝ[X] := ∑ m ∈ Finset.range (n + 1),
    Polynomial.C (((m.factorial : ℝ)⁻¹) * iteratedDeriv m g x₀) *
      (Polynomial.X - Polynomial.C x₀) ^ m
  refine ⟨T, ?_, fun t ↦ ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact (Polynomial.natDegree_C_mul_le _ _).trans <|
      (Polynomial.natDegree_pow_le.trans (by simp)).trans hmn
  · rw [taylor_within_apply]
    simp only [T, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, smul_eq_mul,
      iteratedDerivWithin_univ]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma taylor_sub_deriv_eq {g : ℝ → ℝ} {n : ℕ} (hg : ContDiff ℝ (n + 1 : ℕ) g) (x₀ t : ℝ) :
    ∀ (l : ℕ), l ≤ n + 1 →
      iteratedDeriv l (fun r ↦ g r - taylorWithinEval g n Set.univ x₀ r) t =
        if l ≤ n then
          iteratedDeriv l g t - taylorWithinEval (iteratedDeriv l g) (n - l) Set.univ x₀ t
        else iteratedDeriv l g t := by
  intro l
  induction l generalizing n g with
  | zero => intro _; simp
  | succ l ih =>
    intro hle
    have hg_d : ContDiff ℝ (n : ℕ) (deriv g) := by
      simpa [iteratedDeriv_one] using contDiff_iteratedDeriv_nat hg (l := 1) (by omega)
    cases n with
    | zero =>
      obtain rfl : l = 0 := by omega
      simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.zero_add, iteratedDeriv_one]
      rw [show (fun r ↦ g r - taylorWithinEval g 0 Set.univ x₀ r) = fun r ↦ g r - g x₀ from
        funext fun r ↦ by simp [taylor_within_zero_eval]]
      exact (((hg.differentiable (by norm_num) t).hasDerivAt).sub_const (g x₀)).deriv
    | succ n =>
      have hsub_deriv : deriv (fun r ↦ g r - taylorWithinEval g (n + 1) Set.univ x₀ r) =
          fun r ↦ deriv g r - taylorWithinEval (deriv g) n Set.univ x₀ r := funext fun r ↦
        (((hg.differentiable (by norm_num) r).hasDerivAt).sub (by
          simpa [derivWithin_univ] using
            hasDerivAt_taylorWithinEval_succ (s := Set.univ) g n (x₀ := x₀) (x := r))).deriv
      rw [iteratedDeriv_succ', hsub_deriv]
      have hih := ih hg_d (by omega)
      by_cases hln : l + 1 ≤ n + 1
      · have hln' : l ≤ n := by omega
        simp only [hln, hln', ↓reduceIte] at hih ⊢
        rw [hih, ← iteratedDeriv_succ', Nat.succ_sub_succ_eq_sub]
      · have hln' : ¬ l ≤ n := by omega
        simp only [hln, hln', ↓reduceIte] at hih ⊢; rw [hih, ← iteratedDeriv_succ']

private lemma iteratedDeriv_sub_taylor_eq_integral {g : ℝ → ℝ} {n l : ℕ}
    (hg : ContDiff ℝ (n + 1 : ℕ) g) (hln : l ≤ n) (t : ℝ) :
    iteratedDeriv l (fun r ↦ g r - taylorWithinEval g n Set.univ (-1) r) t =
      ∫ s in (-1 : ℝ)..t,
        ((t - s) ^ (n - l) / ((n - l).factorial : ℝ)) * iteratedDeriv (n + 1) g s := by
  rw [taylor_sub_deriv_eq hg (-1) t l (by omega), ite_eq_left_iff.mpr (fun h ↦ (h hln).elim)]
  rcases eq_or_ne (-1 : ℝ) t with rfl | ht
  · simp [taylorWithinEval_self]
  have hgl : ContDiff ℝ ((n - l + 1 : ℕ) : ℕ∞) (iteratedDeriv l g) := by
    have h1 := contDiff_iteratedDeriv_nat hg (l := l) (by omega)
    rwa [show n + 1 - l = n - l + 1 by omega] at h1
  have hint := taylor_integral_remainder (f := iteratedDeriv l g) (x := t) (x₀ := (-1 : ℝ))
    (n := n - l) (by exact_mod_cast hgl.contDiffOn)
  have htv : taylorWithinEval (iteratedDeriv l g) (n - l) (Set.uIcc (-1 : ℝ) t) (-1) t =
      taylorWithinEval (iteratedDeriv l g) (n - l) Set.univ (-1) t := by
    rw [taylor_within_apply, taylor_within_apply]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hml : m ≤ n - l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hcd_m : ContDiff ℝ (m : ℕ∞) (iteratedDeriv l g) :=
      hgl.of_le (by exact_mod_cast (by omega : m ≤ n - l + 1))
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht)
      (by exact_mod_cast hcd_m.contDiffAt) Set.left_mem_uIcc, iteratedDerivWithin_univ]
  rw [htv] at hint; rw [hint]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hcomp : iteratedDeriv (n - l + 1) (iteratedDeriv l g) s = iteratedDeriv (n + 1) g s := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply, show (n - l) + 1 + l = n + 1 by omega]
  simp only [smul_eq_mul]; rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht)
    (by exact_mod_cast hgl.contDiffAt) hs, hcomp]

private lemma abs_iteratedDeriv_sub_taylor_le_L1 {g : ℝ → ℝ} {n l : ℕ}
    (hg : ContDiff ℝ (n + 1 : ℕ) g) (hln : l ≤ n) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |iteratedDeriv l (fun r ↦ g r - taylorWithinEval g n Set.univ (-1) r) t| ≤
      2 ^ (n - l) / ((n - l).factorial : ℝ) *
        ∫ s in (-1 : ℝ)..1, |iteratedDeriv (n + 1) g s| := by
  rw [iteratedDeriv_sub_taylor_eq_integral hg hln t]
  have hcont : Continuous (iteratedDeriv (n + 1) g) := hg.continuous_iteratedDeriv (n + 1) le_rfl
  have hint_t : IntervalIntegrable (fun s ↦ |iteratedDeriv (n + 1) g s|) volume (-1) t :=
    hcont.abs.intervalIntegrable (-1) t
  have hfac_pos : (0 : ℝ) < ((n - l).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  calc |∫ s in (-1 : ℝ)..t,
          ((t - s) ^ (n - l) / ((n - l).factorial : ℝ)) * iteratedDeriv (n + 1) g s|
      ≤ ∫ s in (-1 : ℝ)..t,
          (2 ^ (n - l) / ((n - l).factorial : ℝ)) * |iteratedDeriv (n + 1) g s| := by
        refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
          (intervalIntegral.integral_mono_on ht.1 ?_ (hint_t.const_mul _) fun s hs ↦ ?_)
        · exact (((continuous_const.sub continuous_id).pow (n - l)).div_const _ |>.mul
            hcont).abs.intervalIntegrable (-1) t
        · have hts0 : 0 ≤ t - s := sub_nonneg.mpr hs.2
          rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hts0 _) hfac_pos.le)]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ hts0 (by linarith [hs.1, ht.2]) _) hfac_pos.le) (abs_nonneg _)
    _ = (2 ^ (n - l) / ((n - l).factorial : ℝ)) *
          ∫ s in (-1 : ℝ)..t, |iteratedDeriv (n + 1) g s| := intervalIntegral.integral_const_mul _ _
    _ ≤ (2 ^ (n - l) / ((n - l).factorial : ℝ)) *
          ∫ s in (-1 : ℝ)..1, |iteratedDeriv (n + 1) g s| := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          hint_t (hcont.abs.intervalIntegrable t 1)
        have htail : 0 ≤ ∫ s in t..1, |iteratedDeriv (n + 1) g s| :=
          intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ abs_nonneg _
        linarith

private lemma ref_L1_iteratedDeriv {a b : ℝ} {N : ℕ} (P : Partition1D a b N) (j : Fin N) (m : ℕ)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (m + 1 : ℕ) w) :
    (∫ s in (-1 : ℝ)..1, |iteratedDeriv (m + 1) (fun t ↦ w (cellAffineFromRef P j t)) s|) =
      (P.cellLen j / 2) ^ m * ∫ y in P.cell j, |iteratedDeriv (m + 1) w y| := by
  have hh_pos := P.cellLen_pos j
  have hfun : (fun s ↦ |iteratedDeriv (m + 1) (fun t ↦ w (cellAffineFromRef P j t)) s|) =
      fun s ↦ (P.cellLen j / 2) ^ (m + 1) *
        |iteratedDeriv (m + 1) w (cellAffineFromRef P j s)| := funext fun s ↦ by
    rw [show (fun t ↦ w (cellAffineFromRef P j t)) = fun r ↦ w (P.cellMid j + P.cellLen j / 2 * r)
        from rfl, iteratedDeriv_comp_affine (P.cellMid j) (P.cellLen j / 2) (m + 1) hw s,
      abs_mul, abs_pow, abs_of_pos (half_pos hh_pos)]; rfl
  have hch := intervalIntegral.mul_integral_comp_add_mul (a := (-1 : ℝ)) (b := 1)
    (f := fun x ↦ |iteratedDeriv (m + 1) w x|) (c := P.cellLen j / 2) (d := P.cellMid j)
  rw [show P.cellMid j + P.cellLen j / 2 * (-1) = P.node j.castSucc from
      cellAffineFromRef_neg_one P j,
    show P.cellMid j + P.cellLen j / 2 * 1 = P.node j.succ from cellAffineFromRef_one P j,
    intervalIntegral.integral_of_le (P.node_castSucc_le_succ j), integral_Ioc_eq_integral_Ioo,
    ← Partition1D.cell_def] at hch
  rw [hfun, intervalIntegral.integral_const_mul, pow_succ, mul_assoc]
  simpa only [cellAffineFromRef_apply] using congrArg ((P.cellLen j / 2) ^ m * ·) hch

/-- Degree-`n` cell Taylor approximation on `P.closedCell j`: for `w ∈ C^{n+1}(ℝ)`, there exists
`T : ℝ[X]` of degree `≤ n` whose `l`-th derivative error (`l ≤ n`) is bounded on `P.closedCell j`
by `(h_j^{n - l} / (n - l)!) * ∫_{I_j} |w^{(n+1)}|`. -/
theorem exists_cellTaylorPoly_L1 {a b : ℝ} {N : ℕ} (P : Partition1D a b N) (j : Fin N) (n : ℕ)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (n + 1 : ℕ) w) :
    ∃ T : ℝ[X], T.natDegree ≤ n ∧
      (∀ x ∈ P.closedCell j, |w x - T.eval x| ≤
        (P.cellLen j) ^ n / (n.factorial : ℝ) * ∫ y in P.cell j, |iteratedDeriv (n + 1) w y|) ∧
      (1 ≤ n → ∀ x ∈ P.closedCell j, |deriv w x - T.derivative.eval x| ≤
        (P.cellLen j) ^ (n - 1) / ((n - 1).factorial : ℝ) *
          ∫ y in P.cell j, |iteratedDeriv (n + 1) w y|) ∧
      (2 ≤ n → ∀ x ∈ P.closedCell j, |deriv (deriv w) x - T.derivative.derivative.eval x| ≤
        (P.cellLen j) ^ (n - 2) / ((n - 2).factorial : ℝ) *
          ∫ y in P.cell j, |iteratedDeriv (n + 1) w y|) := by
  have hh_pos := P.cellLen_pos j
  let g : ℝ → ℝ := fun t ↦ w (cellAffineFromRef P j t)
  have hg : ContDiff ℝ (n + 1 : ℕ) g := contDiff_comp_affine hw (P.cellMid j) (P.cellLen j / 2)
  obtain ⟨TR, hTR_deg, hTR_eval⟩ := exists_poly_eq_taylorWithinEval g n (-1)
  have hL1 := ref_L1_iteratedDeriv P j n hw
  let T : ℝ[X] := TR.comp (cellToRefPoly P j)
  have hT_deg : T.natDegree ≤ n := Polynomial.natDegree_comp_le.trans <|
    (Nat.mul_le_mul_right _ hTR_deg).trans
      ((Nat.mul_le_mul_left _ (natDegree_cellToRefPoly_le P j)).trans (Nat.mul_one n).le)
  have hfn_sub : (fun r ↦ g r - taylorWithinEval g n Set.univ (-1) r) = fun r ↦ g r - TR.eval r :=
    funext fun r ↦ by rw [hTR_eval]
  refine ⟨T, hT_deg, fun x hx ↦ ?_, fun hn1 x hx ↦ ?_, fun hn2 x hx ↦ ?_⟩
  · have hbd := abs_iteratedDeriv_sub_taylor_le_L1 hg (l := 0) (Nat.zero_le n)
      (cellAffineToRef_mem_Icc P j hx)
    simp only [iteratedDeriv_zero, Nat.sub_zero, hfn_sub, g, hL1] at hbd
    rw [cellAffineFromRef_toRef P j x] at hbd
    rw [show T.eval x = TR.eval (cellAffineToRef P j x) by simp [T]]
    have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    exact hbd.trans_eq (by rw [div_pow]; field_simp [h2])
  · have hbd := abs_iteratedDeriv_sub_taylor_le_L1 hg (l := 1) hn1 (cellAffineToRef_mem_Icc P j hx)
    have hds : deriv (fun r ↦ g r - TR.eval r) (cellAffineToRef P j x) =
        deriv g (cellAffineToRef P j x) - TR.derivative.eval (cellAffineToRef P j x) :=
      (((hg.differentiable (by norm_num) _).hasDerivAt).sub (TR.hasDerivAt _)).deriv
    rw [iteratedDeriv_one, hfn_sub, hds] at hbd; rw [hL1] at hbd
    have hg1 : deriv g (cellAffineToRef P j x) = (P.cellLen j / 2) * deriv w x := by
      have h1 := iteratedDeriv_comp_affine (P.cellMid j) (P.cellLen j / 2) 1
        (hw.of_le (by exact_mod_cast (by omega : 1 ≤ n + 1))) (cellAffineToRef P j x)
      rw [show P.cellMid j + P.cellLen j / 2 * cellAffineToRef P j x = x from
        cellAffineFromRef_toRef P j x] at h1
      simpa [iteratedDeriv_one, g, cellAffineFromRef_apply] using h1
    have hTd : T.derivative.eval x =
        (2 / P.cellLen j) * TR.derivative.eval (cellAffineToRef P j x) := by
      simp [T, Polynomial.derivative_comp]
    have hdiff : deriv w x - T.derivative.eval x =
        (2 / P.cellLen j) * (deriv g (cellAffineToRef P j x) -
          TR.derivative.eval (cellAffineToRef P j x)) := by
      rw [hg1, hTd]; field_simp [hh_pos.ne']
    rw [hdiff, abs_mul, abs_of_pos (div_pos two_pos hh_pos)]
    refine (mul_le_mul_of_nonneg_left hbd (div_pos two_pos hh_pos).le).trans_eq ?_
    have h2 : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) two_ne_zero
    have hpn : (P.cellLen j / 2) ^ n = (P.cellLen j / 2) ^ (n - 1) * (P.cellLen j / 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
    rw [hpn, div_pow]; field_simp [hh_pos.ne', h2]
  · have hbd := abs_iteratedDeriv_sub_taylor_le_L1 hg (l := 2) hn2 (cellAffineToRef_mem_Icc P j hx)
    have hd1 : deriv (fun r ↦ g r - TR.eval r) = fun r ↦ deriv g r - TR.derivative.eval r :=
      funext fun r ↦ (((hg.differentiable (by norm_num) r).hasDerivAt).sub (TR.hasDerivAt r)).deriv
    have hgd : DifferentiableAt ℝ (deriv g) (cellAffineToRef P j x) := by
      simpa [iteratedDeriv_one] using
        (hg.differentiable_iteratedDeriv 1 (by exact_mod_cast (by omega : 1 < n + 1))) _
    have hds2 : deriv (fun r ↦ deriv g r - TR.derivative.eval r) (cellAffineToRef P j x) =
        deriv (deriv g) (cellAffineToRef P j x) -
          TR.derivative.derivative.eval (cellAffineToRef P j x) :=
      (hgd.hasDerivAt.sub (TR.derivative.hasDerivAt _)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hfn_sub, hd1, hds2] at hbd; rw [hL1] at hbd
    have hg2 : deriv (deriv g) (cellAffineToRef P j x) =
        (P.cellLen j / 2) ^ 2 * deriv (deriv w) x := by
      have h1 := iteratedDeriv_comp_affine (P.cellMid j) (P.cellLen j / 2) 2
        (hw.of_le (by exact_mod_cast (by omega : 2 ≤ n + 1))) (cellAffineToRef P j x)
      rw [show P.cellMid j + P.cellLen j / 2 * cellAffineToRef P j x = x from
        cellAffineFromRef_toRef P j x] at h1
      simpa [iteratedDeriv_succ, iteratedDeriv_one, g, cellAffineFromRef_apply] using h1
    have hTd2 : T.derivative.derivative.eval x =
        (2 / P.cellLen j) ^ 2 * TR.derivative.derivative.eval (cellAffineToRef P j x) := by
      have h1 : T.derivative = Polynomial.C (2 / P.cellLen j) *
          TR.derivative.comp (cellToRefPoly P j) := by
        simp [T, Polynomial.derivative_comp]
      rw [h1, Polynomial.derivative_C_mul, Polynomial.derivative_comp, derivative_cellToRefPoly]
      simp; ring
    have hdiff : deriv (deriv w) x - T.derivative.derivative.eval x =
        (2 / P.cellLen j) ^ 2 * (deriv (deriv g) (cellAffineToRef P j x) -
          TR.derivative.derivative.eval (cellAffineToRef P j x)) := by
      rw [hg2, hTd2]; field_simp [hh_pos.ne']
    rw [hdiff, abs_mul, abs_of_pos (sq_pos_of_pos (div_pos two_pos hh_pos))]
    refine (mul_le_mul_of_nonneg_left hbd (sq_nonneg _)).trans_eq ?_
    have h2 : (2 : ℝ) ^ (n - 2) ≠ 0 := pow_ne_zero (n - 2) two_ne_zero
    have hpn : (P.cellLen j / 2) ^ n = (P.cellLen j / 2) ^ (n - 2) * (P.cellLen j / 2) ^ 2 := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
    rw [hpn, div_pow, div_pow]; field_simp [hh_pos.ne', h2]

private lemma integral_abs_Icc_neg_one_one_le {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ s in (-1 : ℝ)..1, |f s| ≤ Real.sqrt 2 * Real.sqrt (∫ s in (-1 : ℝ)..1, (f s) ^ 2) := by
  have hcs : (∫ s in (-1 : ℝ)..1, |f s|) ^ 2 ≤ 2 * ∫ s in (-1 : ℝ)..1, (f s) ^ 2 := by
    let c : ℝ := (∫ s in (-1 : ℝ)..1, |f s|) / 2
    have hnn : 0 ≤ ∫ s in (-1 : ℝ)..1, (|f s| - c) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have h1 : IntervalIntegrable (fun s ↦ (f s) ^ 2) volume (-1) 1 :=
      (hf.pow 2).intervalIntegrable (-1) 1
    have h2 : IntervalIntegrable (fun s ↦ (2 * c) * |f s|) volume (-1) 1 :=
      (continuous_const.mul hf.abs).intervalIntegrable (-1) 1
    have hexp : ∫ s in (-1 : ℝ)..1, (|f s| - c) ^ 2 =
        (∫ s in (-1 : ℝ)..1, (f s) ^ 2) - 2 * c * (∫ s in (-1 : ℝ)..1, |f s|) + 2 * c ^ 2 := by
      have heq : (fun s ↦ (|f s| - c) ^ 2) = fun s ↦ ((f s) ^ 2 - (2 * c) * |f s|) + c ^ 2 :=
        funext fun s ↦ by rw [sub_sq, sq_abs]; ring
      rw [heq, intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const,
        intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul]; ring
    rw [hexp] at hnn; dsimp [c] at hnn; nlinarith
  have hsq2 : 0 ≤ ∫ s in (-1 : ℝ)..1, (f s) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hsq2]; exact hcs

/-- Change of variables for `cellInner P j u v` to the reference interval `[-1, 1]`. -/
theorem cellInner_eq_half_cellLen_mul_integral_ref {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (j : Fin N) (u v : ℝ → ℝ) :
    cellInner P j u v =
      (P.cellLen j / 2) *
        ∫ t in (-1 : ℝ)..1, u (cellAffineFromRef P j t) * v (cellAffineFromRef P j t) := by
  rw [cellInner_eq_intervalIntegral]
  have h := intervalIntegral.mul_integral_comp_add_mul (a := (-1 : ℝ)) (b := 1)
    (f := fun x ↦ u x * v x) (c := P.cellLen j / 2) (d := P.cellMid j)
  rw [show P.cellMid j + P.cellLen j / 2 * (-1) = P.node j.castSucc from
      cellAffineFromRef_neg_one P j,
    show P.cellMid j + P.cellLen j / 2 * 1 = P.node j.succ from cellAffineFromRef_one P j] at h
  simpa only [cellAffineFromRef_apply] using h.symm

/-- Change of variables for `cellNormSq P j u` to the reference interval `[-1, 1]`. -/
theorem cellNormSq_eq_half_cellLen_mul_integral_ref {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (j : Fin N) (u : ℝ → ℝ) :
    cellNormSq P j u =
      (P.cellLen j / 2) * ∫ t in (-1 : ℝ)..1, (u (cellAffineFromRef P j t)) ^ 2 := by
  simpa only [cellNormSq_eq_cellInner_self, sq] using
    cellInner_eq_half_cellLen_mul_integral_ref P j u u

/-- Markov's derivative inequality scaled to `P.closedCell j`: if `p.natDegree ≤ m` and `|p| ≤ M`
on `P.closedCell j`, then `|p'(x)| ≤ (2 * m² / h_j) * M` on `P.closedCell j`. -/
theorem abs_eval_derivative_le_cell {a b : ℝ} {N : ℕ} (P : Partition1D a b N) (j : Fin N)
    {m : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ m) {M : ℝ}
    (hM : ∀ y ∈ P.closedCell j, |p.eval y| ≤ M) {x : ℝ} (hx : x ∈ P.closedCell j) :
    |p.derivative.eval x| ≤ (2 * (m : ℝ) ^ 2 / P.cellLen j) * M := by
  have hh_pos := P.cellLen_pos j
  let q : ℝ[X] := p.comp (cellFromRefPoly P j)
  have hq_deg : q.natDegree ≤ m := Polynomial.natDegree_comp_le.trans <|
    (Nat.mul_le_mul_right _ hp).trans
      ((Nat.mul_le_mul_left _ (natDegree_cellFromRefPoly_le P j)).trans (Nat.mul_one m).le)
  have hq_bd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |q.eval t| ≤ M := fun t ht ↦ by
    simpa [q] using hM _ (cellAffineFromRef_mem_closedCell P j ht)
  have hmk := Polynomial.abs_eval_derivative_le hq_deg hq_bd (cellAffineToRef_mem_Icc P j hx)
  have hqd : q.derivative.eval (cellAffineToRef P j x) =
      (P.cellLen j / 2) * p.derivative.eval x := by
    rw [Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp, eval_cellFromRefPoly,
      cellAffineFromRef_toRef, derivative_cellFromRefPoly, Polynomial.eval_C, mul_comm]
  rw [hqd, abs_mul, abs_of_pos (half_pos hh_pos)] at hmk
  have h := mul_le_mul_of_nonneg_left hmk (div_pos two_pos hh_pos).le
  refine (le_of_eq (by field_simp [hh_pos.ne'])).trans (h.trans_eq ?_)
  field_simp [hh_pos.ne']

/-- Cell `L^1`-to-`L^∞` integral bound: if `|f| ≤ M` on `P.closedCell j`, then
`∫ x in P.cell j, |f x| ≤ P.cellLen j * M`. -/
theorem integral_abs_cell_le_cellLen_mul {a b : ℝ} {N : ℕ} (P : Partition1D a b N) (j : Fin N)
    {f : ℝ → ℝ} {M : ℝ} (hf : Continuous f) (hM : ∀ y ∈ P.closedCell j, |f y| ≤ M) :
    ∫ x in P.cell j, |f x| ≤ P.cellLen j * M := by
  have hint : IntegrableOn (fun x ↦ |f x|) (P.cell j) :=
    (hf.abs.continuousOn.integrableOn_compact (P.isCompact_closedCell j)).mono_set
      (P.cell_subset_closedCell j)
  have hconst : IntegrableOn (fun _ : ℝ ↦ M) (P.cell j) := by
    rw [Partition1D.cell_def]; exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
  calc (∫ x in P.cell j, |f x|) ≤ ∫ _ in P.cell j, M :=
        setIntegral_mono_on hint hconst (P.measurableSet_cell j) fun x hx ↦
          hM x (P.cell_subset_closedCell j hx)
    _ = P.cellLen j * M := by
        rw [Partition1D.cell_def, setIntegral_const,
          Real.volume_real_Ioo_of_le (P.node_castSucc_le_succ j), smul_eq_mul,
          ← Partition1D.cellLen_def]

/-- Cell `L^1`-to-`L^2` Cauchy–Schwarz bound: `∫_{I_j} |f| ≤ √h_j * ‖f‖_{I_j}`. -/
theorem integral_abs_cell_le_sqrt_cellLen_mul_cellNorm {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (j : Fin N) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x in P.cell j, |f x| ≤ Real.sqrt (P.cellLen j) * cellNorm P j f := by
  have hh_pos := P.cellLen_pos j
  have hch := intervalIntegral.mul_integral_comp_add_mul (a := (-1 : ℝ)) (b := 1)
    (f := fun x ↦ |f x|) (c := P.cellLen j / 2) (d := P.cellMid j)
  rw [show P.cellMid j + P.cellLen j / 2 * (-1) = P.node j.castSucc from
      cellAffineFromRef_neg_one P j,
    show P.cellMid j + P.cellLen j / 2 * 1 = P.node j.succ from cellAffineFromRef_one P j,
    intervalIntegral.integral_of_le (P.node_castSucc_le_succ j), integral_Ioc_eq_integral_Ioo,
    ← Partition1D.cell_def] at hch
  have hcs := integral_abs_Icc_neg_one_one_le (f := fun s ↦ f (P.cellMid j + P.cellLen j / 2 * s))
    (hf.comp (continuous_const.add (continuous_const.mul continuous_id)))
  have hcn := cellNormSq_eq_half_cellLen_mul_integral_ref P j f
  rw [← hch]
  refine (mul_le_mul_of_nonneg_left hcs (half_pos hh_pos).le).trans_eq ?_
  have hnn : 0 ≤ ∫ s in (-1 : ℝ)..1, (f (P.cellMid j + P.cellLen j / 2 * s)) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hnn_l : 0 ≤ Real.sqrt (P.cellLen j) * cellNorm P j f := by
    have := cellNorm_nonneg P j f; positivity
  symm; refine (sq_eq_sq₀ hnn_l (by positivity)).mp ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hh_pos.le, cellNorm_sq, hcn,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hnn]
  simp only [cellAffineFromRef_apply]; ring

private lemma deriv_sub_gaussLobattoProj_on_cell {a b : ℝ} {N : ℕ} (P : Partition1D a b N) (k : ℕ)
    (j : Fin N) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) {x : ℝ} (hx : x ∈ P.cell j) :
    deriv (w - (gaussLobattoProj P k w).1) x =
      deriv w x - (cellGaussLobattoPoly P k w j).derivative.eval x := by
  have heq_sub : Set.EqOn (w - (gaussLobattoProj P k w).1)
      (fun y ↦ w y - (cellGaussLobattoPoly P k w j).eval y)
      (Set.Ioo (P.node j.castSucc) (P.node j.succ)) := fun y hy ↦ by
    simp [Pi.sub_apply, eqOn_gaussLobattoProj_cell P k w j (by rwa [Partition1D.cell_def])]
  rw [eqOn_deriv_of_eqOn_Ioo heq_sub (by rwa [← Partition1D.cell_def])]
  exact (((hw.differentiable (by norm_num) x).hasDerivAt).sub
    ((cellGaussLobattoPoly P k w j).hasDerivAt x)).deriv

private lemma abs_eval_le_sqrt_integral_sq_ref {m : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ m)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |q.eval t| ≤ ((m : ℝ) + 1) / Real.sqrt 2 * Real.sqrt (∫ s in (-1 : ℝ)..1, (q.eval s) ^ 2) := by
  obtain ⟨c, hc⟩ := Polynomial.exists_eq_sum_legendre
    (lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hq)))
  have hparseval : ∫ s in (-1 : ℝ)..1, (q.eval s) ^ 2 =
      ∑ l ∈ Finset.range (m + 1), (c l) ^ 2 * (2 / (2 * (l : ℝ) + 1)) := by
    have hfun : (fun s ↦ (q.eval s) ^ 2) = fun s ↦ ∑ l ∈ Finset.range (m + 1),
        ∑ r ∈ Finset.range (m + 1),
          (c l * c r) * ((Polynomial.legendre l).eval s * (Polynomial.legendre r).eval s) := by
      ext s; rw [hc, sq, Polynomial.eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by simp; ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.sum_eq_single l]
        · rw [intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
          simp [sq]
        · intro r _ hrl
          rw [intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre,
            ite_eq_right_iff.mpr (fun h ↦ (hrl h.symm).elim), mul_zero]
        · exact fun h ↦ (h hl).elim
      · exact fun r _ ↦ (continuous_const.mul ((Polynomial.legendre l).continuous.mul
          (Polynomial.legendre r).continuous)).intervalIntegrable (-1) 1
    · intro l _
      have hpoly : (fun s ↦ ∑ r ∈ Finset.range (m + 1),
          (c l * c r) * ((Polynomial.legendre l).eval s * (Polynomial.legendre r).eval s)) =
          fun s ↦ (∑ r ∈ Finset.range (m + 1),
            Polynomial.C (c l * c r) * (Polynomial.legendre l * Polynomial.legendre r)).eval s :=
        funext fun s ↦ by simp [Polynomial.eval_finsetSum]
      rw [hpoly]; exact (Polynomial.continuous _).intervalIntegrable (-1) 1
  have hsum_w : ∀ n : ℕ, ∑ l ∈ Finset.range (n + 1), (2 * (l : ℝ) + 1) / 2 =
      ((n : ℝ) + 1) ^ 2 / 2 := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ d ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (m + 1))
    (fun l ↦ |c l| * Real.sqrt (2 / (2 * (l : ℝ) + 1)))
    (fun l ↦ Real.sqrt ((2 * (l : ℝ) + 1) / 2))
  have hlhs : |q.eval t| ≤ ∑ l ∈ Finset.range (m + 1), |c l| := by
    rw [hc, Polynomial.eval_finsetSum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
    exact (mul_le_mul_of_nonneg_left (Polynomial.abs_legendre_eval_le_one l ht)
      (abs_nonneg _)).trans_eq (mul_one _)
  have hprod : ∀ l ∈ Finset.range (m + 1),
      (|c l| * Real.sqrt (2 / (2 * (l : ℝ) + 1))) * Real.sqrt ((2 * (l : ℝ) + 1) / 2) = |c l| := by
    intro l _; have hpos : (0 : ℝ) < 2 * (l : ℝ) + 1 := by positivity
    rw [mul_assoc, ← Real.sqrt_mul (by positivity),
      show 2 / (2 * (l : ℝ) + 1) * ((2 * (l : ℝ) + 1) / 2) = 1 by field_simp [hpos.ne'],
      Real.sqrt_one, mul_one]
  have hrhs1 : ∑ l ∈ Finset.range (m + 1), (|c l| * Real.sqrt (2 / (2 * (l : ℝ) + 1))) ^ 2 =
      ∫ s in (-1 : ℝ)..1, (q.eval s) ^ 2 := by
    rw [hparseval]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
  have hrhs2 : ∑ l ∈ Finset.range (m + 1), (Real.sqrt ((2 * (l : ℝ) + 1) / 2)) ^ 2 =
      ((m : ℝ) + 1) ^ 2 / 2 := by
    rw [← hsum_w m]; exact Finset.sum_congr rfl fun l _ ↦ Real.sq_sqrt (by positivity)
  rw [Finset.sum_congr rfl hprod, hrhs1, hrhs2] at hcs
  have hq2_nn : 0 ≤ ∫ s in (-1 : ℝ)..1, (q.eval s) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  refine hlhs.trans (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hq2_nn]; linarith

/-! #### `L^∞` Stability and `W^{l, ∞}` / `L^2` / `W^{l, q}` Error Estimates -/

section CellBounds

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

/-- `L^∞` stability of `cellGaussLobattoPoly`: if `|w| ≤ M₀` on `P.closedCell j`, then
`|(G_k w)(x)| ≤ gaussLobattoStabConst k * M₀` on `P.closedCell j` (`1 ≤ k`). -/
theorem abs_eval_cellGaussLobattoPoly_le {k : ℕ} (hk : 1 ≤ k) (j : Fin N) {w : ℝ → ℝ} {M₀ : ℝ}
    (hw : ∀ x ∈ P.closedCell j, |w x| ≤ M₀) {x : ℝ} (hx : x ∈ P.closedCell j) :
    |(cellGaussLobattoPoly P k w j).eval x| ≤ gaussLobattoStabConst k * M₀ := by
  rw [eval_cellGaussLobattoPoly, gaussLobattoStabConst_def]
  exact Quadrature.abs_eval_gaussLobattoInterp_le_log hk
    (fun t ht ↦ hw _ (cellAffineFromRef_mem_closedCell P j ht))
    (cellAffineToRef_mem_Icc P j hx)

private lemma abs_sub_cellGaussLobattoPoly_le_L1 {k : ℕ} (hk : 1 ≤ k) (j : Fin N) {w : ℝ → ℝ}
    (hw : ContDiff ℝ (k + 1 : ℕ) w) {x : ℝ} (hx : x ∈ P.closedCell j) :
    |w x - (cellGaussLobattoPoly P k w j).eval x| ≤
      gaussLobattoErrL2Const0 k * (P.cellLen j) ^ k *
        ∫ y in P.cell j, |iteratedDeriv (k + 1) w y| := by
  obtain ⟨T, hT_deg, hT0, _, _⟩ := exists_cellTaylorPoly_L1 P j k hw
  have hrep : cellGaussLobattoPoly P k w j - T =
      cellGaussLobattoPoly P k (fun y ↦ w y - T.eval y) j := by
    rw [show (fun y ↦ w y - T.eval y) = w - fun y ↦ T.eval y from rfl,
      cellGaussLobattoPoly_sub, cellGaussLobattoPoly_poly P hT_deg]
  have hsplit : w x - (cellGaussLobattoPoly P k w j).eval x =
      (w x - T.eval x) - (cellGaussLobattoPoly P k (fun y ↦ w y - T.eval y) j).eval x := by
    rw [← hrep, Polynomial.eval_sub]; ring
  rw [hsplit]
  refine ((abs_sub _ _).trans
    (add_le_add (hT0 x hx) (abs_eval_cellGaussLobattoPoly_le P hk j hT0 hx))).trans_eq ?_
  rw [gaussLobattoErrL2Const0_def]; ring

private lemma abs_deriv_sub_cellGaussLobattoPoly_le_L1 {k : ℕ} (hk : 1 ≤ k) (j : Fin N)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (k + 1 : ℕ) w) {x : ℝ} (hx : x ∈ P.closedCell j) :
    |deriv w x - (cellGaussLobattoPoly P k w j).derivative.eval x| ≤
      gaussLobattoErrL2Const1 k * (P.cellLen j) ^ (k - 1) *
        ∫ y in P.cell j, |iteratedDeriv (k + 1) w y| := by
  have hh_pos := P.cellLen_pos j
  obtain ⟨T, hT_deg, hT0, hT1, _⟩ := exists_cellTaylorPoly_L1 P j k hw
  set r : ℝ[X] := cellGaussLobattoPoly P k (fun y ↦ w y - T.eval y) j
  have hr_eq : r = cellGaussLobattoPoly P k w j - T := by
    dsimp [r]; rw [show (fun y ↦ w y - T.eval y) = w - fun y ↦ T.eval y from rfl,
      cellGaussLobattoPoly_sub, cellGaussLobattoPoly_poly P hT_deg]
  have hr_d1 := abs_eval_derivative_le_cell P j (natDegree_cellGaussLobattoPoly_le P k _ j)
    (fun y hy ↦ abs_eval_cellGaussLobattoPoly_le P hk j hT0 hy) hx
  have hsplit : deriv w x - (cellGaussLobattoPoly P k w j).derivative.eval x =
      (deriv w x - T.derivative.eval x) - r.derivative.eval x := by
    rw [hr_eq, Polynomial.derivative_sub, Polynomial.eval_sub]; ring
  rw [hsplit]
  refine ((abs_sub _ _).trans (add_le_add (hT1 hk x hx) hr_d1)).trans_eq ?_
  have hpow : (P.cellLen j) ^ k = (P.cellLen j) ^ (k - 1) * P.cellLen j := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [gaussLobattoErrL2Const1_def, hpow]; field_simp [hh_pos.ne']

/-- `L^∞` error bound (`l = 0`): for `1 ≤ k`, `w ∈ C^{k+1}(ℝ)`, and `|w^{(k+1)}| ≤ M` on
`P.closedCell j`, `|w(x) - (G_k w)_j(x)| ≤ C_0(k) * h_j^{k+1} * M` on `P.closedCell j`. -/
theorem abs_sub_cellGaussLobattoPoly_le {k : ℕ} (hk : 1 ≤ k) (j : Fin N) {w : ℝ → ℝ} {M : ℝ}
    (hw : ContDiff ℝ (k + 1 : ℕ) w)
    (hM : ∀ y ∈ P.closedCell j, |iteratedDeriv (k + 1) w y| ≤ M)
    {x : ℝ} (hx : x ∈ P.closedCell j) :
    |w x - (cellGaussLobattoPoly P k w j).eval x| ≤
      gaussLobattoErrInfConst0 k * (P.cellLen j) ^ (k + 1) * M := by
  have hh_pos := P.cellLen_pos j; have hc0 := (gaussLobattoErrL2Const0_pos hk).le
  refine (abs_sub_cellGaussLobattoPoly_le_L1 P hk j hw hx).trans <|
    (mul_le_mul_of_nonneg_left
      (integral_abs_cell_le_cellLen_mul P j (hw.continuous_iteratedDeriv (k + 1) le_rfl) hM)
      (by positivity)).trans_eq ?_
  rw [gaussLobattoErrInfConst0_def, pow_succ]; ring

/-- `W^{1, ∞}` error bound (`l = 1`): for `1 ≤ k`, `w ∈ C^{k+1}(ℝ)`, and `|w^{(k+1)}| ≤ M` on
`P.closedCell j`, `|w'(x) - (G_k w)_j'(x)| ≤ C_1(k) * h_j^k * M` on `P.closedCell j`. -/
theorem abs_deriv_sub_cellGaussLobattoPoly_le {k : ℕ} (hk : 1 ≤ k) (j : Fin N) {w : ℝ → ℝ} {M : ℝ}
    (hw : ContDiff ℝ (k + 1 : ℕ) w)
    (hM : ∀ y ∈ P.closedCell j, |iteratedDeriv (k + 1) w y| ≤ M)
    {x : ℝ} (hx : x ∈ P.closedCell j) :
    |deriv w x - (cellGaussLobattoPoly P k w j).derivative.eval x| ≤
      gaussLobattoErrInfConst1 k * (P.cellLen j) ^ k * M := by
  have hh_pos := P.cellLen_pos j; have hc1 := (gaussLobattoErrL2Const1_pos hk).le
  refine (abs_deriv_sub_cellGaussLobattoPoly_le_L1 P hk j hw hx).trans <|
    (mul_le_mul_of_nonneg_left
      (integral_abs_cell_le_cellLen_mul P j (hw.continuous_iteratedDeriv (k + 1) le_rfl) hM)
      (by positivity)).trans_eq ?_
  have hpow : (P.cellLen j) ^ k = (P.cellLen j) ^ (k - 1) * P.cellLen j := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [gaussLobattoErrInfConst1_def, hpow]; ring

/-- `W^{2, ∞}` error bound (`l = 2`): for `2 ≤ k`, `w ∈ C^{k+1}(ℝ)`, and `|w^{(k+1)}| ≤ M` on
`P.closedCell j`, `|w''(x) - (G_k w)_j''(x)| ≤ C_2(k) * h_j^{k - 1} * M` on `P.closedCell j`. -/
theorem abs_deriv_deriv_sub_cellGaussLobattoPoly_le {k : ℕ} (hk : 2 ≤ k) (j : Fin N)
    {w : ℝ → ℝ} {M : ℝ} (hw : ContDiff ℝ (k + 1 : ℕ) w)
    (hM : ∀ y ∈ P.closedCell j, |iteratedDeriv (k + 1) w y| ≤ M)
    {x : ℝ} (hx : x ∈ P.closedCell j) :
    |deriv (deriv w) x - (cellGaussLobattoPoly P k w j).derivative.derivative.eval x| ≤
      gaussLobattoErrInfConst2 k * (P.cellLen j) ^ (k - 1) * M := by
  have hk1 : 1 ≤ k := by omega
  have hh_pos := P.cellLen_pos j
  obtain ⟨T, hT_deg, hT0, _, hT2⟩ := exists_cellTaylorPoly_L1 P j k hw
  set r : ℝ[X] := cellGaussLobattoPoly P k (fun y ↦ w y - T.eval y) j
  have hr_eq : r = cellGaussLobattoPoly P k w j - T := by
    dsimp [r]; rw [show (fun y ↦ w y - T.eval y) = w - fun y ↦ T.eval y from rfl,
      cellGaussLobattoPoly_sub, cellGaussLobattoPoly_poly P hT_deg]
  have hr_deg : r.natDegree ≤ k := natDegree_cellGaussLobattoPoly_le P k _ j
  have hr_d1 : ∀ y ∈ P.closedCell j, |r.derivative.eval y| ≤
      (2 * (k : ℝ) ^ 2 / P.cellLen j) * (gaussLobattoStabConst k *
        ((P.cellLen j) ^ k / (k.factorial : ℝ) * ∫ z in P.cell j, |iteratedDeriv (k + 1) w z|)) :=
    fun y hy ↦ abs_eval_derivative_le_cell P j hr_deg
      (fun z hz ↦ abs_eval_cellGaussLobattoPoly_le P hk1 j hT0 hz) hy
  have hr_d2 := abs_eval_derivative_le_cell P j
    ((Polynomial.natDegree_derivative_le r).trans ((Nat.sub_le _ _).trans hr_deg)) hr_d1 hx
  have hsplit : deriv (deriv w) x - (cellGaussLobattoPoly P k w j).derivative.derivative.eval x =
      (deriv (deriv w) x - T.derivative.derivative.eval x) - r.derivative.derivative.eval x := by
    rw [hr_eq, Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.eval_sub]; ring
  rw [hsplit]
  have hpowk : (P.cellLen j) ^ k = (P.cellLen j) ^ (k - 2) * (P.cellLen j) ^ 2 := by
    conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
  have hL1_bd : |deriv (deriv w) x - T.derivative.derivative.eval x| +
        |r.derivative.derivative.eval x| ≤
      gaussLobattoErrInfConst2 k * (P.cellLen j) ^ (k - 2) *
        ∫ z in P.cell j, |iteratedDeriv (k + 1) w z| := by
    refine (add_le_add (hT2 hk x hx) hr_d2).trans_eq ?_
    rw [gaussLobattoErrInfConst2_def, hpowk]; field_simp [hh_pos.ne']; ring
  refine ((abs_sub _ _).trans hL1_bd).trans ?_
  have hI := integral_abs_cell_le_cellLen_mul P j (hw.continuous_iteratedDeriv (k + 1) le_rfl) hM
  have hc2 := (gaussLobattoErrInfConst2_pos hk1).le
  refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq ?_
  have hpow1 : (P.cellLen j) ^ (k - 1) = (P.cellLen j) ^ (k - 2) * P.cellLen j := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
  rw [hpow1]; ring

/-- `L^2` error bound (`l = 0, q = 2, p = 2`) on `P.cell j`:
`‖w - G_k w‖_{I_j} ≤ C_0^{L²}(k) * h_j^{k+1} * ‖w^{(k+1)}‖_{I_j}`. -/
theorem cellNorm_sub_gaussLobattoProj_le {k : ℕ} (hk : 1 ≤ k) (j : Fin N) {w : ℝ → ℝ}
    (hw : ContDiff ℝ (k + 1 : ℕ) w) :
    cellNorm P j (w - (gaussLobattoProj P k w).1) ≤
      gaussLobattoErrL2Const0 k * (P.cellLen j) ^ (k + 1) *
        cellNorm P j (iteratedDeriv (k + 1) w) := by
  have hh_pos := P.cellLen_pos j; have hc0 := (gaussLobattoErrL2Const0_pos hk).le
  have hI1_nn : 0 ≤ ∫ y in P.cell j, |iteratedDeriv (k + 1) w y| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  have hint_sq : IntegrableOn
      (fun x ↦ (w x - (cellGaussLobattoPoly P k w j).eval x) ^ 2) (P.cell j) :=
    (((hw.continuous.sub (cellGaussLobattoPoly P k w j).continuous).pow 2
      ).continuousOn.integrableOn_compact (P.isCompact_closedCell j)).mono_set
      (P.cell_subset_closedCell j)
  rw [cellNorm_congr_eqOn P j (v := fun x ↦ w x - (cellGaussLobattoPoly P k w j).eval x)
      fun x hx ↦ by dsimp only [Pi.sub_apply]; rw [eqOn_gaussLobattoProj_cell P k w j hx],
    cellNorm_def]
  refine (Real.sqrt_le_sqrt (cellNormSq_le_cellLen_mul_sq P j hint_sq fun x hx ↦
    abs_sub_cellGaussLobattoPoly_le_L1 P hk j hw (P.cell_subset_closedCell j hx))).trans ?_
  rw [Real.sqrt_mul hh_pos.le, Real.sqrt_sq (by positivity)]
  have hcs := integral_abs_cell_le_sqrt_cellLen_mul_cellNorm P j
    (hw.continuous_iteratedDeriv (k + 1) le_rfl)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by positivity))
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [pow_succ]; linear_combination (gaussLobattoErrL2Const0 k * (P.cellLen j) ^ k *
    cellNorm P j (iteratedDeriv (k + 1) w)) * Real.mul_self_sqrt hh_pos.le

/-- `H^1` seminorm error bound (`l = 1, q = 2, p = 2`) on `P.cell j`:
`‖(w - G_k w)'‖_{I_j} ≤ C_1^{L²}(k) * h_j^k * ‖w^{(k+1)}‖_{I_j}`. -/
theorem cellNorm_deriv_sub_gaussLobattoProj_le {k : ℕ} (hk : 1 ≤ k) (j : Fin N) {w : ℝ → ℝ}
    (hw : ContDiff ℝ (k + 1 : ℕ) w) :
    cellNorm P j (deriv (w - (gaussLobattoProj P k w).1)) ≤
      gaussLobattoErrL2Const1 k * (P.cellLen j) ^ k *
        cellNorm P j (iteratedDeriv (k + 1) w) := by
  have hh_pos := P.cellLen_pos j; have hc1 := (gaussLobattoErrL2Const1_pos hk).le
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1))
  have hcont_dw : Continuous (deriv w) := by
    simpa [iteratedDeriv_one] using
      hw.continuous_iteratedDeriv 1 (by exact_mod_cast (by omega : 1 ≤ k + 1))
  have hint_sq : IntegrableOn
      (fun x ↦ (deriv w x - (cellGaussLobattoPoly P k w j).derivative.eval x) ^ 2) (P.cell j) :=
    (((hcont_dw.sub (cellGaussLobattoPoly P k w j).derivative.continuous).pow 2
      ).continuousOn.integrableOn_compact (P.isCompact_closedCell j)).mono_set
      (P.cell_subset_closedCell j)
  have hI1_nn : 0 ≤ ∫ y in P.cell j, |iteratedDeriv (k + 1) w y| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  rw [cellNorm_congr_eqOn P j (fun x hx ↦ deriv_sub_gaussLobattoProj_on_cell P k j hw1 hx),
    cellNorm_def]
  refine (Real.sqrt_le_sqrt (cellNormSq_le_cellLen_mul_sq P j hint_sq fun x hx ↦
    abs_deriv_sub_cellGaussLobattoPoly_le_L1 P hk j hw (P.cell_subset_closedCell j hx))).trans ?_
  rw [Real.sqrt_mul hh_pos.le, Real.sqrt_sq (by positivity)]
  have hcs := integral_abs_cell_le_sqrt_cellLen_mul_cellNorm P j
    (hw.continuous_iteratedDeriv (k + 1) le_rfl)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by positivity))
    (Real.sqrt_nonneg _)).trans_eq ?_
  have hpow : (P.cellLen j) ^ k = (P.cellLen j) ^ (k - 1) * P.cellLen j := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [hpow]; linear_combination (gaussLobattoErrL2Const1 k * (P.cellLen j) ^ (k - 1) *
    cellNorm P j (iteratedDeriv (k + 1) w)) * Real.mul_self_sqrt hh_pos.le

/-- General `(l, p, q)` `W^{l, q}(I_j)` interpolation error estimate
(`\eqref{eq:interpolation-theory}`, line 640) for `l ∈ {0, 1}` and `1 ≤ p, q ≤ ∞`. -/
theorem eLpNorm_iteratedDeriv_sub_gaussLobattoProj_le {k l : ℕ} (hk : 1 ≤ k) (hl : l ≤ 1)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (_hq : 1 ≤ q) (j : Fin N) {w : ℝ → ℝ}
    (hw : ContDiff ℝ (k + 1 : ℕ) w) :
    (eLpNorm (iteratedDeriv l (w - (gaussLobattoProj P k w).1)) q
        (volume.restrict (P.cell j))).toReal ≤
      gaussLobattoErrWlqConst k *
        (P.cellLen j) ^ (((k + 1 - l : ℕ) : ℝ) + 1 / q.toReal - 1 / p.toReal) *
        (eLpNorm (iteratedDeriv (k + 1) w) p (volume.restrict (P.cell j))).toReal := by
  have hh_pos := P.cellLen_pos j
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1))
  set μ := volume.restrict (P.cell j)
  have hμ_univ : μ Set.univ = ENNReal.ofReal (P.cellLen j) := by
    rw [Measure.restrict_apply_univ, Partition1D.cell_def, Real.volume_Ioo, Partition1D.cellLen_def]
  have hμ_top : μ Set.univ ≠ ⊤ := by rw [hμ_univ]; exact ENNReal.ofReal_ne_top
  have hμ_toReal : (μ Set.univ).toReal = P.cellLen j := by
    rw [hμ_univ, ENNReal.toReal_ofReal hh_pos.le]
  set I1 : ℝ := ∫ x in P.cell j, |iteratedDeriv (k + 1) w x|
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ ↦ abs_nonneg _
  have hL1_to_Lp : I1 ≤ (P.cellLen j) ^ (1 - 1 / p.toReal) *
      (eLpNorm (iteratedDeriv (k + 1) w) p μ).toReal := by
    have hcont_w := hw.continuous_iteratedDeriv (k + 1) le_rfl
    have hmemLp := hcont_w.continuousOn.memLp_restrict_of_subset_isCompact (μ := volume)
      (P.isCompact_closedCell j) (P.measurableSet_cell j) (P.cell_subset_closedCell j) p
    have hint_w : Integrable (fun x ↦ |iteratedDeriv (k + 1) w x|) μ :=
      (hcont_w.abs.continuousOn.integrableOn_compact (P.isCompact_closedCell j)).mono_set
        (P.cell_subset_closedCell j)
    have h1_eq : (eLpNorm (iteratedDeriv (k + 1) w) 1 μ).toReal = I1 := by
      rw [eLpNorm_one_eq_lintegral_eNorm, lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal_abs _,
        ← ofReal_integral_eq_lintegral_ofReal hint_w (Eventually.of_forall fun _ ↦ abs_nonneg _),
        ENNReal.toReal_ofReal hI1_nn]
      exact hcont_w.aestronglyMeasurable
    have hinv_le : 1 / p.toReal ≤ 1 := by
      rcases eq_or_ne p ⊤ with rfl | hp_top
      · simp
      · exact div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hp_top hp) (by norm_num)
    have hcomp_real := ENNReal.toReal_mono (ENNReal.mul_ne_top hmemLp.eLpNorm_lt_top.ne
      (ENNReal.rpow_ne_top_of_nonneg (by simp only [ENNReal.toReal_one, div_one]; linarith) hμ_top))
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) hp hcont_w.aestronglyMeasurable)
    rwa [h1_eq, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, hμ_toReal,
      ENNReal.toReal_one, div_one, mul_comm] at hcomp_real
  have hpt_bound : ∀ x ∈ P.cell j, |iteratedDeriv l (w - (gaussLobattoProj P k w).1) x| ≤
      gaussLobattoErrWlqConst k * (P.cellLen j) ^ (k - l) * I1 := fun x hx ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with rfl | rfl
    · rw [iteratedDeriv_zero, Pi.sub_apply, eqOn_gaussLobattoProj_cell P k w j hx, Nat.sub_zero]
      refine (abs_sub_cellGaussLobattoPoly_le_L1 P hk j hw (P.cell_subset_closedCell j hx)).trans ?_
      rw [gaussLobattoErrWlqConst_def]
      nlinarith [(gaussLobattoErrL2Const1_pos hk).le, mul_nonneg (pow_nonneg hh_pos.le k) hI1_nn]
    · rw [iteratedDeriv_one, deriv_sub_gaussLobattoProj_on_cell P k j hw1 hx]
      refine (abs_deriv_sub_cellGaussLobattoPoly_le_L1 P hk j hw
        (P.cell_subset_closedCell j hx)).trans ?_
      rw [gaussLobattoErrWlqConst_def]
      nlinarith [(gaussLobattoErrL2Const0_pos hk).le,
        mul_nonneg (pow_nonneg hh_pos.le (k - 1)) hI1_nn]
  have hmeas_err : AEStronglyMeasurable (iteratedDeriv l (w - (gaussLobattoProj P k w).1)) μ := by
    have hcont_dw : Continuous (deriv w) := by
      simpa [iteratedDeriv_one] using
        hw.continuous_iteratedDeriv 1 (by exact_mod_cast (by omega : 1 ≤ k + 1))
    have hcont_cell : ContinuousOn
        (fun x ↦ if l = 0 then w x - (cellGaussLobattoPoly P k w j).eval x
          else deriv w x - (cellGaussLobattoPoly P k w j).derivative.eval x) (P.cell j) := by
      split_ifs
      · exact (hw.continuous.sub (cellGaussLobattoPoly P k w j).continuous).continuousOn
      · exact (hcont_dw.sub (cellGaussLobattoPoly P k w j).derivative.continuous).continuousOn
    refine (hcont_cell.aestronglyMeasurable (P.measurableSet_cell j)).congr ?_
    filter_upwards [ae_restrict_mem (P.measurableSet_cell j)] with x hx
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with rfl | rfl
    · simp [iteratedDeriv_zero, Pi.sub_apply, eqOn_gaussLobattoProj_cell P k w j hx]
    · simp [one_ne_zero, iteratedDeriv_one, (deriv_sub_gaussLobattoProj_on_cell P k j hw1 hx).symm]
  set C_bd : ℝ := gaussLobattoErrWlqConst k * (P.cellLen j) ^ (k - l) * I1
  have hC_nn : 0 ≤ C_bd :=
    mul_nonneg (mul_nonneg (gaussLobattoErrWlqConst_pos hk).le (pow_nonneg hh_pos.le _)) hI1_nn
  have hae_bd : ∀ᵐ x ∂μ, ‖iteratedDeriv l (w - (gaussLobattoProj P k w).1) x‖ ≤ C_bd := by
    filter_upwards [ae_restrict_mem (P.measurableSet_cell j)] with x hx
    rw [Real.norm_eq_abs]; exact hpt_bound x hx
  have hbound_real := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hμ_top)
    ENNReal.ofReal_ne_top) (MeasureTheory.eLpNorm_le_of_ae_bound (p := q) hmeas_err hae_bd)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, hμ_toReal, ENNReal.toReal_ofReal hC_nn]
    at hbound_real
  refine hbound_real.trans <| (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL1_to_Lp
    (mul_nonneg (gaussLobattoErrWlqConst_pos hk).le (pow_nonneg hh_pos.le _)))
    (Real.rpow_nonneg hh_pos.le _)).trans_eq ?_
  have hnat : ((k + 1 - l : ℕ) : ℝ) = ((k - l : ℕ) : ℝ) + 1 := by
    rw [show k + 1 - l = (k - l) + 1 by omega, Nat.cast_add, Nat.cast_one]
  rw [← Real.rpow_natCast (P.cellLen j) (k - l), hnat, one_div (p.toReal), one_div (q.toReal)]
  have hexp : (P.cellLen j) ^ ((k - l : ℕ) : ℝ) * (P.cellLen j) ^ (1 - p.toReal⁻¹) *
      (P.cellLen j) ^ q.toReal⁻¹ =
      (P.cellLen j) ^ ((((k - l : ℕ) : ℝ) + 1) + q.toReal⁻¹ - p.toReal⁻¹) := by
    rw [← Real.rpow_add hh_pos, ← Real.rpow_add hh_pos]; congr 1; ring
  linear_combination gaussLobattoErrWlqConst k *
    (eLpNorm (iteratedDeriv (k + 1) w) p μ).toReal * hexp

/-! #### Superconvergence Bound (`\eqref{eq:z v}`, line 515) -/

/-- Diffusive inner-product superconvergence of Gauss–Lobatto interpolation (`\eqref{eq:z v}`):
for `1 ≤ k`, `w ∈ C^{k+2}(ℝ)`, and any polynomial `p : ℝ[X]` with `p.natDegree ≤ k`,
`|(w' - (G_k w)', p')_{I_j}| ≤ C_super(k) * h_j^{k+1} * ‖w^{(k+2)}‖_{I_j} * ‖p'‖_{I_j}`. -/
theorem abs_cellInner_deriv_sub_gaussLobattoProj_poly_le {k : ℕ} (hk : 1 ≤ k) (j : Fin N)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (k + 2 : ℕ) w) {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    |cellInner P j (deriv (w - (gaussLobattoProj P k w).1)) (fun x ↦ p.derivative.eval x)| ≤
      gaussLobattoSuperConst k * (P.cellLen j) ^ (k + 1) *
        cellNorm P j (iteratedDeriv (k + 2) w) * cellNorm P j (fun x ↦ p.derivative.eval x) := by
  have hh_pos := P.cellLen_pos j
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by exact_mod_cast (by omega : 1 ≤ k + 2))
  let g : ℝ → ℝ := fun t ↦ w (cellAffineFromRef P j t)
  have hg : ContDiff ℝ (k + 2 : ℕ) g := contDiff_comp_affine hw (P.cellMid j) (P.cellLen j / 2)
  let q : ℝ[X] := p.comp (cellFromRefPoly P j)
  have hq_deg : q.natDegree ≤ k := Polynomial.natDegree_comp_le.trans <|
    (Nat.mul_le_mul_right _ hp).trans
      ((Nat.mul_le_mul_left _ (natDegree_cellFromRefPoly_le P j)).trans (Nat.mul_one k).le)
  have hq_deriv : ∀ t : ℝ, q.derivative.eval t =
      (P.cellLen j / 2) * p.derivative.eval (cellAffineFromRef P j t) := fun t ↦ by
    rw [ Polynomial.derivative_comp, derivative_cellFromRefPoly, Polynomial.eval_mul,
      Polynomial.eval_comp, eval_cellFromRefPoly, Polynomial.eval_C, mul_comm]
  let gG : ℝ[X] := Quadrature.gaussLobattoInterp k g
  have hinner_ref :
      cellInner P j (deriv (w - (gaussLobattoProj P k w).1)) (fun x ↦ p.derivative.eval x) =
        (2 / P.cellLen j) *
          ∫ t in (-1 : ℝ)..1, (deriv g t - gG.derivative.eval t) * q.derivative.eval t := by
    rw [cellInner_congr_eqOn P j (fun x hx ↦ deriv_sub_gaussLobattoProj_on_cell P k j hw1 hx)
        (Set.eqOn_refl _ _), cellInner_eq_half_cellLen_mul_integral_ref P j]
    have hfun : (fun t ↦ (deriv w (cellAffineFromRef P j t) -
          (cellGaussLobattoPoly P k w j).derivative.eval (cellAffineFromRef P j t)) *
          p.derivative.eval (cellAffineFromRef P j t)) =
        fun t ↦ (2 / P.cellLen j) ^ 2 *
          ((deriv g t - gG.derivative.eval t) * q.derivative.eval t) := funext fun t ↦ by
      have hdg : deriv g t = (P.cellLen j / 2) * deriv w (cellAffineFromRef P j t) := by
        simpa [iteratedDeriv_one, g, cellAffineFromRef_apply] using
          iteratedDeriv_comp_affine (P.cellMid j) (P.cellLen j / 2) 1 hw1 t
      rw [eval_derivative_cellGaussLobattoPoly, cellAffineToRef_fromRef, hdg, hq_deriv]
      dsimp [gG]; field_simp [hh_pos.ne']; ring
    rw [hfun, intervalIntegral.integral_const_mul]; field_simp [hh_pos.ne']
  have hibp : (∫ t in (-1 : ℝ)..1, (deriv g t - gG.derivative.eval t) * q.derivative.eval t) =
      -∫ t in (-1 : ℝ)..1, (g t - gG.eval t) * q.derivative.derivative.eval t := by
    have hcont_dg : Continuous (deriv g) := by
      simpa [iteratedDeriv_one] using
        hg.continuous_iteratedDeriv 1 (by exact_mod_cast (by omega : 1 ≤ k + 2))
    have h1 : IntervalIntegrable
        (fun t ↦ (deriv g t - gG.derivative.eval t) * q.derivative.eval t) volume (-1) 1 :=
      ((hcont_dg.sub gG.derivative.continuous).mul q.derivative.continuous).intervalIntegrable _ _
    have h2 : IntervalIntegrable
        (fun t ↦ (g t - gG.eval t) * q.derivative.derivative.eval t) volume (-1) 1 :=
      ((hg.continuous.sub gG.continuous).mul
        q.derivative.derivative.continuous).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
      (f := fun t ↦ (g t - gG.eval t) * q.derivative.eval t)
      (f' := fun t ↦ (deriv g t - gG.derivative.eval t) * q.derivative.eval t +
        (g t - gG.eval t) * q.derivative.derivative.eval t)
      (fun t _ ↦ ((hg.differentiable (by norm_num) t).hasDerivAt.sub (gG.hasDerivAt t)).mul
        (q.derivative.hasDerivAt t))
      (h1.add h2)
    rw [intervalIntegral.integral_add h1 h2, Quadrature.eval_gaussLobattoInterp_one hk g,
      Quadrature.eval_gaussLobattoInterp_neg_one k g] at hftc
    linarith
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hqdd : q.derivative.derivative = 0 := by
      have hd1 := Polynomial.natDegree_derivative_le q
      exact Polynomial.derivative_eq_zero.mpr (Nat.eq_zero_of_le_zero (by omega))
    rw [hinner_ref, hibp, hqdd]
    simp only [Polynomial.eval_zero, mul_zero, intervalIntegral.integral_zero, neg_zero, abs_zero]
    have := (gaussLobattoSuperConst_pos le_rfl).le
    have := cellNorm_nonneg P j (iteratedDeriv 3 w)
    have := cellNorm_nonneg P j (fun x ↦ p.derivative.eval x)
    positivity
  · obtain ⟨T, hT_deg, hT_eval⟩ := exists_poly_eq_taylorWithinEval g (k + 1) (-1)
    have hT_orth : ∫ t in (-1 : ℝ)..1,
        (T.eval t - (Quadrature.gaussLobattoInterp k (fun r ↦ T.eval r)).eval t) *
          q.derivative.derivative.eval t = 0 := by
      set R : ℝ[X] := (T - Quadrature.gaussLobattoInterp k (fun r ↦ T.eval r)) *
        q.derivative.derivative
      have hR_deg : R.natDegree ≤ 2 * k - 1 := by
        have h1 : (T - Quadrature.gaussLobattoInterp k (fun r ↦ T.eval r)).natDegree ≤ k + 1 :=
          (Polynomial.natDegree_sub_le _ _).trans
            (max_le hT_deg ((Quadrature.natDegree_gaussLobattoInterp_le k _).trans (Nat.le_succ k)))
        have hd1 := Polynomial.natDegree_derivative_le q
        have hd2 := Polynomial.natDegree_derivative_le q.derivative
        exact Polynomial.natDegree_mul_le.trans (by omega)
      have hfun : (fun t ↦ (T.eval t -
            (Quadrature.gaussLobattoInterp k (fun r ↦ T.eval r)).eval t) *
            q.derivative.derivative.eval t) = fun t ↦ R.eval t := funext fun t ↦ by simp [R]
      rw [hfun, ← Quadrature.sum_gaussLobattoWeights_mul_eval hk hR_deg]
      exact Finset.sum_eq_zero fun s _ ↦ by simp [R, Quadrature.eval_gaussLobattoInterp_node]
    set rem : ℝ → ℝ := fun t ↦ g t - T.eval t
    have hrem_int : ∫ t in (-1 : ℝ)..1, (g t - gG.eval t) * q.derivative.derivative.eval t =
        ∫ t in (-1 : ℝ)..1,
          (rem t - (Quadrature.gaussLobattoInterp k rem).eval t) *
            q.derivative.derivative.eval t := by
      have hlin : ∀ t : ℝ, (g t - gG.eval t) * q.derivative.derivative.eval t =
          (rem t - (Quadrature.gaussLobattoInterp k rem).eval t) *
            q.derivative.derivative.eval t +
          (T.eval t - (Quadrature.gaussLobattoInterp k (fun r ↦ T.eval r)).eval t) *
            q.derivative.derivative.eval t := fun t ↦ by
        have hsub := congrArg (Polynomial.eval t)
          (Quadrature.gaussLobattoInterp_sub k g (fun r ↦ T.eval r))
        simp only [Polynomial.eval_sub] at hsub; dsimp [rem, gG]; rw [hsub]; ring
      have hi1 : IntervalIntegrable
          (fun t ↦ (rem t - (Quadrature.gaussLobattoInterp k rem).eval t) *
            q.derivative.derivative.eval t) volume (-1) 1 :=
        (((hg.continuous.sub T.continuous).sub
          (Quadrature.gaussLobattoInterp k rem).continuous).mul
          q.derivative.derivative.continuous).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun t ↦ (T.eval t - (Quadrature.gaussLobattoInterp k (fun r ↦ T.eval r)).eval t) *
            q.derivative.derivative.eval t) volume (-1) 1 :=
        ((T.continuous.sub (Quadrature.gaussLobattoInterp k (fun r ↦ T.eval r)).continuous).mul
          q.derivative.derivative.continuous).intervalIntegrable _ _
      simp_rw [hlin]; rw [intervalIntegral.integral_add hi1 hi2, hT_orth, add_zero]
    have hL1_g := ref_L1_iteratedDeriv P j (k + 1) hw
    have hI_cs := integral_abs_cell_le_sqrt_cellLen_mul_cellNorm P j
      (hw.continuous_iteratedDeriv (k + 2) le_rfl)
    set Nw : ℝ := cellNorm P j (iteratedDeriv (k + 2) w)
    have herr_bd : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        |rem t - (Quadrature.gaussLobattoInterp k rem).eval t| ≤
          (1 + gaussLobattoStabConst k) *
            ((P.cellLen j) ^ (k + 1) / ((k + 1).factorial : ℝ) *
              (Real.sqrt (P.cellLen j) * Nw)) := fun t ht ↦ by
      simpa only [gaussLobattoStabConst_def] using
        Quadrature.abs_sub_gaussLobattoInterp_le_of_poly hk (q := 0) (by simp)
          (fun s hs ↦ by
            have hbd := abs_iteratedDeriv_sub_taylor_le_L1 hg (n := k + 1) (l := 0)
              (Nat.zero_le _) hs
            simp only [iteratedDeriv_zero, Nat.sub_zero, ← hT_eval, g, hL1_g] at hbd
            have h2 : (2 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) two_ne_zero
            have h1 := hbd.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hI_cs (by positivity)) (by positivity))
            simpa only [Polynomial.eval_zero, sub_zero] using h1.trans_eq (by
              rw [div_pow]; field_simp [h2])) ht
    set Q2 : ℝ := Real.sqrt (∫ s in (-1 : ℝ)..1, (q.derivative.eval s) ^ 2)
    have hqd_deg : q.derivative.natDegree ≤ k :=
      (Polynomial.natDegree_derivative_le q).trans ((Nat.sub_le _ _).trans hq_deg)
    have hq''_sup : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        |q.derivative.derivative.eval t| ≤ (k : ℝ) ^ 2 * (((k : ℝ) + 1) / Real.sqrt 2 * Q2) :=
      fun t ht ↦ Polynomial.abs_eval_derivative_le hqd_deg
        (fun s hs ↦ abs_eval_le_sqrt_integral_sq_ref hqd_deg hs) ht
    have hQ2_eq : Real.sqrt (P.cellLen j) * (Q2 / Real.sqrt 2) =
        (P.cellLen j / 2) * cellNorm P j (fun x ↦ p.derivative.eval x) := by
      have hcn := cellNormSq_eq_half_cellLen_mul_integral_ref P j (fun x ↦ p.derivative.eval x)
      have hQ2_sq : Q2 ^ 2 = (P.cellLen j / 2) ^ 2 *
          ∫ t in (-1 : ℝ)..1, (p.derivative.eval (cellAffineFromRef P j t)) ^ 2 := by
        rw [Real.sq_sqrt (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _),
          show (fun t ↦ (q.derivative.eval t) ^ 2) = fun t ↦ (P.cellLen j / 2) ^ 2 *
            (p.derivative.eval (cellAffineFromRef P j t)) ^ 2 from
            funext fun t ↦ by rw [hq_deriv, mul_pow], intervalIntegral.integral_const_mul]
      have hnn_r : 0 ≤ (P.cellLen j / 2) * cellNorm P j (fun x ↦ p.derivative.eval x) := by
        have := cellNorm_nonneg P j (fun x ↦ p.derivative.eval x); positivity
      refine (sq_eq_sq₀ (by positivity) hnn_r).mp ?_
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hh_pos.le,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hQ2_sq, cellNorm_sq, hcn]; ring
    have habs_int : IntervalIntegrable
        (fun t ↦ |(rem t - (Quadrature.gaussLobattoInterp k rem).eval t) *
          q.derivative.derivative.eval t|) volume (-1) 1 :=
      ((((hg.continuous.sub T.continuous).sub
        (Quadrature.gaussLobattoInterp k rem).continuous).mul
        q.derivative.derivative.continuous).abs).intervalIntegrable _ _
    have hint_bd : |∫ t in (-1 : ℝ)..1,
          (rem t - (Quadrature.gaussLobattoInterp k rem).eval t) *
            q.derivative.derivative.eval t| ≤
        2 * ((1 + gaussLobattoStabConst k) *
            ((P.cellLen j) ^ (k + 1) / ((k + 1).factorial : ℝ) * (Real.sqrt (P.cellLen j) * Nw)) *
            ((k : ℝ) ^ 2 * (((k : ℝ) + 1) / Real.sqrt 2 * Q2))) := by
      refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
      refine (intervalIntegral.integral_mono_on (by norm_num) habs_int intervalIntegrable_const
        fun t ht ↦ by
          rw [abs_mul]
          exact mul_le_mul (herr_bd t ht) (hq''_sup t ht) (abs_nonneg _) (by
            have := (gaussLobattoStabConst_pos hk).le
            have := cellNorm_nonneg P j (iteratedDeriv (k + 2) w); positivity)).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hinner_ref, hibp, hrem_int, abs_mul, abs_neg, abs_of_pos (div_pos two_pos hh_pos)]
    refine (mul_le_mul_of_nonneg_left hint_bd (div_pos two_pos hh_pos).le).trans_eq ?_
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hfac : (2 / P.cellLen j) *
          (2 * ((1 + gaussLobattoStabConst k) *
            ((P.cellLen j) ^ (k + 1) / ((k + 1).factorial : ℝ) * (Real.sqrt (P.cellLen j) * Nw)) *
            ((k : ℝ) ^ 2 * (((k : ℝ) + 1) / Real.sqrt 2 * Q2)))) =
        (2 / P.cellLen j) *
          (2 * ((k : ℝ) ^ 2) * ((k : ℝ) + 1) * (1 + gaussLobattoStabConst k) /
            ((k + 1).factorial : ℝ) * (P.cellLen j) ^ (k + 1) * Nw) *
          (Real.sqrt (P.cellLen j) * (Q2 / Real.sqrt 2)) := by field_simp [hsqrt2]
    rw [hfac, hQ2_eq, gaussLobattoSuperConst_def]; field_simp [hh_pos.ne']

/-- Diffusive inner-product superconvergence of Gauss–Lobatto interpolation for `v : dgSpace P k`
(`\eqref{eq:z v}`, line 515):
`|(w' - (G_k w)', v')_{I_j}| ≤ C_super(k) * h_j^{k+1} * ‖w^{(k+2)}‖_{I_j} * ‖v'‖_{I_j}`. -/
theorem abs_cellInner_deriv_sub_gaussLobattoProj_le {k : ℕ} (hk : 1 ≤ k) (j : Fin N)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (k + 2 : ℕ) w) (v : dgSpace P k) :
    |cellInner P j (deriv (w - (gaussLobattoProj P k w).1)) (deriv v.1)| ≤
      gaussLobattoSuperConst k * (P.cellLen j) ^ (k + 1) *
        cellNorm P j (iteratedDeriv (k + 2) w) * cellNorm P j (deriv v.1) := by
  have hdv : Set.EqOn (deriv v.1) (fun x ↦ (dgCellPoly P v j).derivative.eval x) (P.cell j) := by
    rw [← piecewisePoly_dgCellPoly P v]
    exact eqOn_deriv_piecewisePoly_cell P (dgCellPoly P v) j
  rw [cellInner_congr_eqOn P j (Set.eqOn_refl _ _) hdv, cellNorm_congr_eqOn P j hdv]
  exact abs_cellInner_deriv_sub_gaussLobattoProj_poly_le P hk j hw (natDegree_dgCellPoly_le P v j)

end CellBounds

end ErrorEstimatesAndSuperconvergence

end Papers.arxiv_2402_08912
