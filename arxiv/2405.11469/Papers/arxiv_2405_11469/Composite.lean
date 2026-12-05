module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionisio F. Yáñez, "Numerical integration
   rules based on B-spline bases", arXiv:2405.11469, https://arxiv.org/abs/2405.11469. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2405_11469.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial

/-!
# Composite B-Spline Quadrature Rules and Error Analysis

Formalizes Subsection 2.2 ("Composite rules") and the multivariate tensor-product extension of
Dionisio F. Yáñez, *"Numerical integration rules based on B-spline bases"* (`arXiv:2405.11469`),
under standard Lean axioms on top of `Papers.arxiv_2405_11469.Basic` and
`PaperLib.NumericalAnalysis.Approximation.Trapezoidal`:

1. **Uniform grid and cumulative B-integration weights**: step `gridStep`, integer-indexed
   grid nodes `gridNode`, cumulative weights `bIntCumSum` (`ξ_{p, i}`), boundary values,
   antisymmetry `bIntCumSum_symm` (`ξ_{p, i} = 1 - ξ_{p, -i}`), first-difference recovery
   `bIntTerm_eq_bIntCumSum_sub`, and exact tabulated values for degrees `p = 1, ..., 7`.
2. **Composite B-spline quadrature rule**: composite trapezoidal bridge `trapezoidRule`,
   boundary-corrected composite B-spline rule `compositeBSplineRule` (`T^p_{[a,b],N}`),
   linearity, stencil representation `compositeBSplineRule_eq_sum_stencilIndices`, telescoping
   panel equivalence `sum_singlePanelRule_eq_compositeBSplineRule`, explicit formulas at
   `p = 1, 2, 3`, function evaluation count `evalCount`, and polynomial exactness up to degree
   `2 * ⌊p / 2⌋ + 1`.
3. **Convergence order**: explicit quantitative panel-Taylor error bound
   `abs_singlePanelRule_sub_integral_le`, composite error bound on the extended stencil domain
   `abs_compositeBSplineRule_sub_integral_le`, uniform envelope bound
   `abs_compositeBSplineRule_sub_integral_le_of_envelope`, and asymptotic convergence order
   `O(h^{p+2})` for even `p` and `O(h^{p+1})` for odd `p`.
4. **Multivariate tensor-product extension**: recursive $k$-dimensional rule
   `tensorCompositeBSplineRule`, explicit tensor-stencil sum `tensorCompositeBSplineRule_eq_sum`,
   linearity, separable product factorization `tensorCompositeBSplineRule_prod`, and exact
   integration of separable and multivariate polynomials over boxes in `Fin k → ℝ`.

## Main declarations

* `gridStep` (`_def`, `_apply`, `_eq_trapezoidalStep`, `_zero`, `_one`, `_nonneg`, `_pos`),
  `gridNode` (`_def`, `_apply`, `_natCast_eq_trapezoidalNode`, `_zero`, `_natCast_self`,
  `_add_mul_step`, `_succ_sub`, `_mono`)
* `bIntCumSum` (`_def`, `_apply`, `_zero`, `_eq_zero_of_lt`, `_eq_one_of_le`, `_symm`),
  `bIntTerm_eq_bIntCumSum_sub`, `sum_bIntTerm_sub_eq_bIntCumSum_sub`,
  `bIntCumSum_table_deg1_to_3`, `bIntCumSum_table_deg4`, `bIntCumSum_table_deg5`,
  `bIntCumSum_table_decimals`, `bIntCumSum_table_deg6`, `bIntCumSum_table_deg7`
* `trapezoidRule` (`_def`, `_apply`, `_eq_formula`, `_zero_steps`, `_one`, `_self`, `_zero`,
  `_const`, `_add`, `_smul`, `_neg`, `_sub`)
* `compositeBSplineRule` (`_def`, `_apply`, `_zero_steps`, `_self`, `_zero`, `_add`, `_smul`,
  `_neg`, `_sub`), `stencilIndices` (`_def`, `_apply`), `evalCount` (`_def`, `_apply`,
  `_eq_card_stencil`, `_eq_card_image_gridNode`), `compositeBSplineWeight` (`_def`, `_apply`,
  `_eq_zero_of_not_mem`), `compositeBSplineRule_eq_sum_stencilIndices`,
  `sum_singlePanelRule_eq_compositeBSplineRule`, `compositeBSplineRule_one_eq_singlePanelRule`,
  `compositeBSplineRule_p1_eq_trapezoidRule`, `compositeBSplineRule_p2_eq`,
  `compositeBSplineRule_p3_eq`, `compositeBSplineRule_poly_eq_of_le`,
  `compositeBSplineRule_const`, `compositeBSplineRule_poly_eq`,
  `compositeBSplineRule_poly_eq_succ_of_even`
* `bSplineErrorConst` (`_def`, `_nonneg`), `abs_singlePanelRule_sub_integral_le`,
  `abs_compositeBSplineRule_sub_integral_le`,
  `abs_compositeBSplineRule_sub_integral_le_of_envelope`,
  `compositeBSplineRule_sub_integral_isBigO_of_step`, `compositeBSplineRule_sub_integral_isBigO`,
  `compositeBSplineRule_sub_integral_isBigO_even`, `compositeBSplineRule_sub_integral_isBigO_odd`,
  `compositeBSplineRule_sub_integral_isBigO_of_contDiff`
* `tensorCompositeBSplineRule` (`_zero_dim`, `_succ`, `_eq_sum`, `_zero`, `_add`, `_smul`, `_neg`,
  `_sub`, `_sum`, `_prod`, `_const`, `_box_integral_prod`, `_mvPoly_eq`,
  `_mvPoly_eq_of_totalDegree`), `tensorStencilIndices` (`_def`, `mem_tensorStencilIndices`),
  `tensorGridNode` (`_def`, `_apply`), `integral_box_prod`

## Source correspondence

`main.tex` (Subsection 2.2):
* Grid and subinterval setup (Eqs. `\eqref{problema2}`, `\eqref{aproximacionbuena}`):
  `gridStep`, `gridNode`, `bIntCumSum`.
* Cumulative weights `\xi_{p,i}` and Table `\ref{tablaXis}`:
  `bIntCumSum_zero`, `bIntCumSum_symm`, `bIntCumSum_table_deg1_to_3`, `bIntCumSum_table_deg4`,
  `bIntCumSum_table_deg5`, `bIntCumSum_table_decimals`.
* Composite rule `T^p_{[a,b],N}` (Eqs. `\eqref{trapezoide}`, `\eqref{problema3}`):
  `trapezoidRule`, `compositeBSplineRule`, `sum_singlePanelRule_eq_compositeBSplineRule`,
  `compositeBSplineRule_p1_eq_trapezoidRule`, `compositeBSplineRule_p2_eq`,
  `compositeBSplineRule_p3_eq`, `evalCount`, `evalCount_eq_card_stencil`.
* Convergence-order proposition (`main.tex` lines 279–288):
  `abs_singlePanelRule_sub_integral_le`, `abs_compositeBSplineRule_sub_integral_le`,
  `compositeBSplineRule_sub_integral_isBigO`, `compositeBSplineRule_sub_integral_isBigO_even`,
  `compositeBSplineRule_sub_integral_isBigO_odd`.
* Tensor-product extension (`main.tex` line 289):
  `tensorCompositeBSplineRule`, `tensorCompositeBSplineRule_eq_sum`,
  `tensorCompositeBSplineRule_prod`, `tensorCompositeBSplineRule_box_integral_prod`,
  `tensorCompositeBSplineRule_mvPoly_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_11469

open Filter Finset Polynomial
open scoped Polynomial Asymptotics Interval
open MeasureTheory hiding integral_add integral_sub integral_const_mul integral_finsetSum
  integral_zero

/-! ### 1. Uniform Grid and Cumulative B-Integration Weights -/

/-- Uniform step size `h_N = (b - a) / N` on `[a, b]` (totalized to `0` when `N = 0`). -/
noncomputable def gridStep (a b : ℝ) (N : ℕ) : ℝ := (b - a) / N

/-- Definitional unfolding of `gridStep`. -/
theorem gridStep_def (a b : ℝ) (N : ℕ) : gridStep a b N = (b - a) / N := rfl

/-- Pointwise evaluation of `gridStep`. -/
@[simp, grind =] theorem gridStep_apply (a b : ℝ) (N : ℕ) : gridStep a b N = (b - a) / N := rfl

/-- Identification of `gridStep` with `intervalIntegral.trapezoidalStep`. -/
theorem gridStep_eq_trapezoidalStep (a b : ℝ) (N : ℕ) :
    gridStep a b N = intervalIntegral.trapezoidalStep a b N := by
  rw [gridStep_apply, intervalIntegral.trapezoidalStep_def]

/-- `gridStep` evaluates to `0` at `N = 0`. -/
theorem gridStep_zero (a b : ℝ) : gridStep a b 0 = 0 := by simp

/-- `gridStep` at `N = 1` is `b - a`. -/
theorem gridStep_one (a b : ℝ) : gridStep a b 1 = b - a := by simp

/-- Nonnegativity of `gridStep` when `a ≤ b`. -/
theorem gridStep_nonneg {a b : ℝ} (hab : a ≤ b) (N : ℕ) : 0 ≤ gridStep a b N :=
  div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)

/-- Strict positivity of `gridStep` when `a < b` and `0 < N`. -/
theorem gridStep_pos {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) : 0 < gridStep a b N :=
  div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)

/-- Integer-indexed uniform grid node `x_i = a + i * gridStep a b N`. -/
noncomputable def gridNode (a b : ℝ) (N : ℕ) (i : ℤ) : ℝ := a + (i : ℝ) * gridStep a b N

/-- Definitional unfolding of `gridNode`. -/
theorem gridNode_def (a b : ℝ) (N : ℕ) (i : ℤ) :
    gridNode a b N i = a + (i : ℝ) * gridStep a b N := rfl

/-- Pointwise evaluation of `gridNode`. -/
@[simp, grind =] theorem gridNode_apply (a b : ℝ) (N : ℕ) (i : ℤ) :
    gridNode a b N i = a + (i : ℝ) * gridStep a b N := rfl

/-- Identification of `gridNode` at nonnegative integer indices with
`intervalIntegral.trapezoidalNode`. -/
theorem gridNode_natCast_eq_trapezoidalNode (a b : ℝ) (N k : ℕ) :
    gridNode a b N (k : ℤ) = intervalIntegral.trapezoidalNode a b N k := by
  rw [gridNode_apply, intervalIntegral.trapezoidalNode_def, gridStep_eq_trapezoidalStep]; simp

/-- The zero-indexed node equals `a`. -/
theorem gridNode_zero (a b : ℝ) (N : ℕ) : gridNode a b N 0 = a := by simp

/-- The `N`-th node equals `b` whenever `0 < N`. -/
theorem gridNode_natCast_self (a b : ℝ) {N : ℕ} (hN : 0 < N) : gridNode a b N (N : ℤ) = b := by
  rw [gridNode_natCast_eq_trapezoidalNode, intervalIntegral.trapezoidalNode_self a b hN.ne']

/-- Shifting a grid node by `j * gridStep a b N` advances the integer index by `j`. -/
theorem gridNode_add_mul_step (a b : ℝ) (N : ℕ) (i j : ℤ) :
    gridNode a b N i + (j : ℝ) * gridStep a b N = gridNode a b N (i + j) := by
  simp only [gridNode_apply, Int.cast_add]; ring

/-- Consecutive grid nodes differ by `gridStep a b N`. -/
theorem gridNode_succ_sub (a b : ℝ) (N : ℕ) (i : ℤ) :
    gridNode a b N (i + 1) - gridNode a b N i = gridStep a b N := by
  simp only [gridNode_apply, Int.cast_add, Int.cast_one]; ring

/-- Monotonicity of `gridNode` in `i : ℤ` when `a ≤ b`. -/
theorem gridNode_mono {a b : ℝ} (hab : a ≤ b) (N : ℕ) {i j : ℤ} (hij : i ≤ j) :
    gridNode a b N i ≤ gridNode a b N j := by
  simp only [gridNode_apply]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hij) (gridStep_nonneg hab N)) a

/-- Cumulative B-integration weight `ξ_{p, i} = ∑_{j = -2⌊p/2⌋}^i τ_{p, j}`. -/
noncomputable def bIntCumSum (p : ℕ) (i : ℤ) : ℝ :=
  ∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) i, bIntTerm p j

/-- Definitional unfolding of `bIntCumSum`. -/
theorem bIntCumSum_def (p : ℕ) (i : ℤ) :
    bIntCumSum p i = ∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) i, bIntTerm p j := rfl

/-- Pointwise evaluation of `bIntCumSum`. -/
@[simp, grind =] theorem bIntCumSum_apply (p : ℕ) (i : ℤ) :
    bIntCumSum p i = ∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) i, bIntTerm p j := rfl

/-- Half-stencil cumulative weight `ξ_{p, 0} = 1 / 2`. -/
theorem bIntCumSum_zero (p : ℕ) : bIntCumSum p 0 = 1 / 2 := sum_bIntTerm_half_eq_half p

/-- Vanishing of `bIntCumSum p i` strictly to the left of the stencil `-2⌊p/2⌋`. -/
theorem bIntCumSum_eq_zero_of_lt {p : ℕ} {i : ℤ} (hi : i < -2 * ((p / 2 : ℕ) : ℤ)) :
    bIntCumSum p i = 0 := by
  rw [bIntCumSum_apply, Finset.Icc_eq_empty (not_le_of_gt hi), Finset.sum_empty]

/-- Saturation `ξ_{p, i} = 1` for all `i ≥ 2⌊p/2⌋ + 1`. -/
theorem bIntCumSum_eq_one_of_le {p : ℕ} {i : ℤ} (hi : 2 * ((p / 2 : ℕ) : ℤ) + 1 ≤ i) :
    bIntCumSum p i = 1 := by
  rw [bIntCumSum_apply, ← sum_bIntTerm_eq_one p]
  refine (Finset.sum_subset (fun j hj ↦ ?_) fun _ _ hnot ↦
    bIntTerm_eq_zero_of_not_mem_Icc hnot).symm
  rw [Finset.mem_Icc] at hj ⊢; exact ⟨hj.1, hj.2.trans hi⟩

private lemma bIntCumSum_eq_sum_ite (p : ℕ) (i : ℤ) :
    bIntCumSum p i =
      ∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) (2 * ((p / 2 : ℕ) : ℤ) + 1),
        if j ≤ i then bIntTerm p j else 0 := by
  let K : ℤ := ((p / 2 : ℕ) : ℤ); let S : Finset ℤ := Finset.Icc (-2 * K) (2 * K + 1)
  have h1 : bIntCumSum p i = ∑ j ∈ (Finset.Icc (-2 * K) i) ∩ S, bIntTerm p j := by
    rw [bIntCumSum_apply]
    exact (Finset.sum_subset Finset.inter_subset_left fun j hj hnot ↦
      bIntTerm_eq_zero_of_not_mem_Icc fun hs ↦ hnot (Finset.mem_inter.mpr ⟨hj, hs⟩)).symm
  have h2 : (∑ j ∈ S, if j ≤ i then bIntTerm p j else 0) =
      ∑ j ∈ (Finset.Icc (-2 * K) i) ∩ S, bIntTerm p j := by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    dsimp only [S]; ext j; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc]; omega
  exact h1.trans h2.symm

/-- Reflection antisymmetry `ξ_{p, i} = 1 - ξ_{p, -i}` for all `i : ℤ`. -/
theorem bIntCumSum_symm (p : ℕ) (i : ℤ) : bIntCumSum p i = 1 - bIntCumSum p (-i) := by
  let K : ℤ := ((p / 2 : ℕ) : ℤ); let S : Finset ℤ := Finset.Icc (-2 * K) (2 * K + 1)
  have hsym : bIntCumSum p (-i) = ∑ j ∈ S, if 1 - j ≤ -i then bIntTerm p j else 0 := by
    rw [bIntCumSum_eq_sum_ite]; symm
    refine Finset.sum_bij (fun j _ ↦ 1 - j)
      (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega))
      (fun _ _ _ _ heq ↦ by omega)
      (fun j hj ↦ ⟨1 - j, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega), by omega⟩)
      (fun j _ ↦ by rw [bIntTerm_symm])
  have hadd : bIntCumSum p i + bIntCumSum p (-i) = 1 := by
    rw [bIntCumSum_eq_sum_ite, hsym, ← Finset.sum_add_distrib]
    calc ∑ j ∈ S, ((if j ≤ i then bIntTerm p j else 0) + (if 1 - j ≤ -i then bIntTerm p j else 0))
        = ∑ j ∈ S, bIntTerm p j := Finset.sum_congr rfl fun j _ ↦ by
            by_cases hji : j ≤ i
            · rw [ite_eq_left hji, ite_eq_right (by omega : ¬(1 - j ≤ -i)), add_zero]
            · rw [ite_eq_right hji, ite_eq_left (by omega : 1 - j ≤ -i), zero_add]
      _ = 1 := sum_bIntTerm_eq_one p
  linarith

/-- Recovery of `bIntTerm` as the backward difference of `bIntCumSum`:
`τ_{p, j} = ξ_{p, j} - ξ_{p, j - 1}`. -/
theorem bIntTerm_eq_bIntCumSum_sub (p : ℕ) (j : ℤ) :
    bIntTerm p j = bIntCumSum p j - bIntCumSum p (j - 1) := by
  let K : ℤ := ((p / 2 : ℕ) : ℤ)
  by_cases hj : j < -2 * K
  · rw [bIntTerm_eq_zero_of_lt hj, bIntCumSum_eq_zero_of_lt hj,
      bIntCumSum_eq_zero_of_lt (by omega : j - 1 < -2 * K), sub_zero]
  · have hset : Finset.Icc (-2 * K) j = insert j (Finset.Icc (-2 * K) (j - 1)) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [bIntCumSum_apply, bIntCumSum_apply]
    change bIntTerm p j = (∑ m ∈ Finset.Icc (-2 * K) j, bIntTerm p m) -
      ∑ m ∈ Finset.Icc (-2 * K) (j - 1), bIntTerm p m
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring

/-- Telescoping sum of `bIntTerm` over any nonempty integer interval `[a, b]`:
`∑_{j = a}^b τ_{p, j} = ξ_{p, b} - ξ_{p, a - 1}`. -/
theorem sum_bIntTerm_sub_eq_bIntCumSum_sub (p : ℕ) {a b : ℤ} (hab : a ≤ b) :
    (∑ j ∈ Finset.Icc a b, bIntTerm p j) = bIntCumSum p b - bIntCumSum p (a - 1) := by
  simp_rw [bIntTerm_eq_bIntCumSum_sub, Finset.sum_sub_distrib]
  have hshift : ∑ j ∈ Finset.Icc a b, bIntCumSum p (j - 1) =
      ∑ k ∈ Finset.Icc (a - 1) (b - 1), bIntCumSum p k :=
    Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega))
      (fun _ _ _ _ heq ↦ by omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega), by omega⟩)
      (fun _ _ ↦ rfl)
  have h1 : Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
    ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have h2 : Finset.Icc (a - 1) (b - 1) = insert (a - 1) (Finset.Icc a (b - 1)) := by
    ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hshift, h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    h2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring

private lemma bIntCumSum_step_eq {p : ℕ} {i j : ℤ} {a b c : ℝ} (hij : i - 1 = j)
    (hj : bIntCumSum p j = a) (hi : bIntTerm p i = b) (hab : a + b = c) :
    bIntCumSum p i = c := by
  have h := bIntTerm_eq_bIntCumSum_sub p i
  rw [hij, hj, hi] at h
  linarith

/-- Exact rational cumulative weights `ξ_{p, i}` for degrees `p = 1, 2, 3`. -/
theorem bIntCumSum_table_deg1_to_3 :
    bIntCumSum 1 0 = 1 / 2 ∧ bIntCumSum 2 (-1) = -7 / 192 ∧ bIntCumSum 2 (-2) = -1 / 384 ∧
      bIntCumSum 3 (-1) = -1 / 36 ∧ bIntCumSum 3 (-2) = -1 / 144 := by
  have h2m2 : bIntCumSum 2 (-2) = -1 / 384 :=
    bIntCumSum_step_eq rfl (bIntCumSum_eq_zero_of_lt (by norm_num)) bIntTerm_table_deg2.2.2
      (by norm_num)
  have h2m1 : bIntCumSum 2 (-1) = -7 / 192 :=
    bIntCumSum_step_eq rfl h2m2 bIntTerm_table_deg2.2.1 (by norm_num)
  have h3m2 : bIntCumSum 3 (-2) = -1 / 144 :=
    bIntCumSum_step_eq rfl (bIntCumSum_eq_zero_of_lt (by norm_num)) bIntTerm_table_deg3.2.2
      (by norm_num)
  have h3m1 : bIntCumSum 3 (-1) = -1 / 36 :=
    bIntCumSum_step_eq rfl h3m2 bIntTerm_table_deg3.2.1 (by norm_num)
  exact ⟨bIntCumSum_zero 1, h2m1, h2m2, h3m1, h3m2⟩

/-- Exact rational cumulative weights `ξ_{4, i}` for `i = 0, -1, -2, -3, -4`. -/
theorem bIntCumSum_table_deg4 :
    bIntCumSum 4 0 = 1 / 2 ∧ bIntCumSum 4 (-1) = -98681 / 2211840 ∧
      bIntCumSum 4 (-2) = -971 / 442368 ∧ bIntCumSum 4 (-3) = 1793 / 737280 ∧
      bIntCumSum 4 (-4) = 47 / 4423680 := by
  have ht := bIntTerm_table_deg4
  have hm4 : bIntCumSum 4 (-4) = 47 / 4423680 :=
    bIntCumSum_step_eq rfl (bIntCumSum_eq_zero_of_lt (by norm_num)) ht.2.2.2.2 (by norm_num)
  have hm3 : bIntCumSum 4 (-3) = 1793 / 737280 :=
    bIntCumSum_step_eq rfl hm4 ht.2.2.2.1 (by norm_num)
  have hm2 : bIntCumSum 4 (-2) = -971 / 442368 :=
    bIntCumSum_step_eq rfl hm3 ht.2.2.1 (by norm_num)
  have hm1 : bIntCumSum 4 (-1) = -98681 / 2211840 :=
    bIntCumSum_step_eq rfl hm2 ht.2.1 (by norm_num)
  exact ⟨bIntCumSum_zero 4, hm1, hm2, hm3, hm4⟩

/-- Exact rational cumulative weights `ξ_{5, i}` for `i = 0, -1, -2, -3, -4`. -/
theorem bIntCumSum_table_deg5 :
    bIntCumSum 5 0 = 1 / 2 ∧ bIntCumSum 5 (-1) = -3211 / 86400 ∧
      bIntCumSum 5 (-2) = -689 / 86400 ∧ bIntCumSum 5 (-3) = 107 / 28800 ∧
      bIntCumSum 5 (-4) = 13 / 172800 := by
  have ht := bIntTerm_table_deg5
  have hm4 : bIntCumSum 5 (-4) = 13 / 172800 :=
    bIntCumSum_step_eq rfl (bIntCumSum_eq_zero_of_lt (by norm_num)) ht.2.2.2.2 (by norm_num)
  have hm3 : bIntCumSum 5 (-3) = 107 / 28800 :=
    bIntCumSum_step_eq rfl hm4 ht.2.2.2.1 (by norm_num)
  have hm2 : bIntCumSum 5 (-2) = -689 / 86400 :=
    bIntCumSum_step_eq rfl hm3 ht.2.2.1 (by norm_num)
  have hm1 : bIntCumSum 5 (-1) = -3211 / 86400 :=
    bIntCumSum_step_eq rfl hm2 ht.2.1 (by norm_num)
  exact ⟨bIntCumSum_zero 5, hm1, hm2, hm3, hm4⟩

/-- Decimal verification of the tabulated `p = 4, 5` cumulative weights `ξ_{p, i}` within `10⁻¹³`.
-/
theorem bIntCumSum_table_decimals :
    |bIntCumSum 4 (-1) - (-4.461489076967595e-02)| < 1e-13 ∧
      |bIntCumSum 4 (-2) - (-2.195005063657410e-03)| < 1e-13 ∧
      |bIntCumSum 4 (-3) - 2.431911892361110e-03| < 1e-13 ∧
      |bIntCumSum 4 (-4) - 1.062463831018518e-05| < 1e-13 ∧
      |bIntCumSum 5 (-1) - (-3.716435185185185e-02)| < 1e-13 ∧
      |bIntCumSum 5 (-2) - (-7.974537037037042e-03)| < 1e-13 ∧
      |bIntCumSum 5 (-3) - 3.715277777777778e-03| < 1e-13 ∧
      |bIntCumSum 5 (-4) - 7.523148148148149e-05| < 1e-13 := by
  have h4 := bIntCumSum_table_deg4; have h5 := bIntCumSum_table_deg5
  rw [h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Exact rational cumulative weights `ξ_{6, i}` for `i = 0, -1, ..., -6`. -/
theorem bIntCumSum_table_deg6 :
    bIntCumSum 6 0 = 1 / 2 ∧ bIntCumSum 6 (-1) = -39267451 / 825753600 ∧
      bIntCumSum 6 (-2) = -12805279 / 4246732800 ∧ bIntCumSum 6 (-3) = 238815233 / 44590694400 ∧
      bIntCumSum 6 (-4) = -21665173 / 22295347200 ∧ bIntCumSum 6 (-5) = -468409 / 8918138880 ∧
      bIntCumSum 6 (-6) = -2159 / 89181388800 := by
  have ht := bIntTerm_table_deg6
  have hm6 : bIntCumSum 6 (-6) = -2159 / 89181388800 :=
    bIntCumSum_step_eq rfl (bIntCumSum_eq_zero_of_lt (by norm_num)) ht.2.2.2.2.2.2 (by norm_num)
  have hm5 : bIntCumSum 6 (-5) = -468409 / 8918138880 :=
    bIntCumSum_step_eq rfl hm6 ht.2.2.2.2.2.1 (by norm_num)
  have hm4 : bIntCumSum 6 (-4) = -21665173 / 22295347200 :=
    bIntCumSum_step_eq rfl hm5 ht.2.2.2.2.1 (by norm_num)
  have hm3 : bIntCumSum 6 (-3) = 238815233 / 44590694400 :=
    bIntCumSum_step_eq rfl hm4 ht.2.2.2.1 (by norm_num)
  have hm2 : bIntCumSum 6 (-2) = -12805279 / 4246732800 :=
    bIntCumSum_step_eq rfl hm3 ht.2.2.1 (by norm_num)
  have hm1 : bIntCumSum 6 (-1) = -39267451 / 825753600 :=
    bIntCumSum_step_eq rfl hm2 ht.2.1 (by norm_num)
  exact ⟨bIntCumSum_zero 6, hm1, hm2, hm3, hm4, hm5, hm6⟩

/-- Exact rational cumulative weights `ξ_{7, i}` for `i = 0, -1, ..., -6`. -/
theorem bIntCumSum_table_deg7 :
    bIntCumSum 7 0 = 1 / 2 ∧ bIntCumSum 7 (-1) = -527153 / 12700800 ∧
      bIntCumSum 7 (-2) = -1755233 / 203212800 ∧ bIntCumSum 7 (-3) = 557117 / 76204800 ∧
      bIntCumSum 7 (-4) = -6415 / 6096384 ∧ bIntCumSum 7 (-5) = -1849 / 15240960 ∧
      bIntCumSum 7 (-6) = -311 / 609638400 := by
  have ht := bIntTerm_table_deg7
  have hm6 : bIntCumSum 7 (-6) = -311 / 609638400 :=
    bIntCumSum_step_eq rfl (bIntCumSum_eq_zero_of_lt (by norm_num)) ht.2.2.2.2.2.2 (by norm_num)
  have hm5 : bIntCumSum 7 (-5) = -1849 / 15240960 :=
    bIntCumSum_step_eq rfl hm6 ht.2.2.2.2.2.1 (by norm_num)
  have hm4 : bIntCumSum 7 (-4) = -6415 / 6096384 :=
    bIntCumSum_step_eq rfl hm5 ht.2.2.2.2.1 (by norm_num)
  have hm3 : bIntCumSum 7 (-3) = 557117 / 76204800 :=
    bIntCumSum_step_eq rfl hm4 ht.2.2.2.1 (by norm_num)
  have hm2 : bIntCumSum 7 (-2) = -1755233 / 203212800 :=
    bIntCumSum_step_eq rfl hm3 ht.2.2.1 (by norm_num)
  have hm1 : bIntCumSum 7 (-1) = -527153 / 12700800 :=
    bIntCumSum_step_eq rfl hm2 ht.2.1 (by norm_num)
  exact ⟨bIntCumSum_zero 7, hm1, hm2, hm3, hm4, hm5, hm6⟩

/-! ### 2. Composite Trapezoidal Bridge and Composite B-Spline Quadrature Rule -/

/-- Composite trapezoidal rule `T_{[a,b],N}(f)` defined via
`intervalIntegral.compositeTrapezoidal`. -/
noncomputable def trapezoidRule (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  intervalIntegral.compositeTrapezoidal f a b N

/-- Definitional unfolding of `trapezoidRule`. -/
theorem trapezoidRule_def (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    trapezoidRule f a b N = intervalIntegral.compositeTrapezoidal f a b N := rfl

/-- Pointwise evaluation of `trapezoidRule`. -/
@[simp, grind =] theorem trapezoidRule_apply (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    trapezoidRule f a b N = intervalIntegral.compositeTrapezoidal f a b N := rfl

/-- Explicit endpoint-and-interior formula for `trapezoidRule` when `0 < N`:
`T_{[a,b],N}(f) = (h / 2)(f(x_0) + f(x_N)) + h ∑_{i = 1}^{N - 1} f(x_i)`. -/
theorem trapezoidRule_eq_formula (f : ℝ → ℝ) (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    trapezoidRule f a b N =
      (gridStep a b N / 2) * (f (gridNode a b N 0) + f (gridNode a b N N)) +
        gridStep a b N * ∑ i ∈ Finset.Ico 1 N, f (gridNode a b N i) := by
  rw [trapezoidRule_apply, intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico f a b hN.ne',
    ← gridStep_eq_trapezoidalStep, gridNode_zero, gridNode_natCast_self a b hN]
  simp_rw [← gridNode_natCast_eq_trapezoidalNode]; ring

/-- `trapezoidRule` vanishes when `N = 0`. -/
theorem trapezoidRule_zero_steps (f : ℝ → ℝ) (a b : ℝ) : trapezoidRule f a b 0 = 0 := by simp

/-- `trapezoidRule` at `N = 1` recovers `intervalIntegral.trapezoidalRule`. -/
theorem trapezoidRule_one (f : ℝ → ℝ) (a b : ℝ) :
    trapezoidRule f a b 1 = intervalIntegral.trapezoidalRule f a b := by simp

/-- Vanishing of `trapezoidRule` on degenerate intervals `[a, a]`. -/
theorem trapezoidRule_self (f : ℝ → ℝ) (a : ℝ) (N : ℕ) : trapezoidRule f a a N = 0 := by simp

/-- Vanishing of `trapezoidRule` on the zero function. -/
theorem trapezoidRule_zero (a b : ℝ) (N : ℕ) : trapezoidRule 0 a b N = 0 := by simp

/-- Exactness of `trapezoidRule` on constant functions whenever `0 < N`. -/
theorem trapezoidRule_const (c a b : ℝ) {N : ℕ} (hN : 0 < N) :
    trapezoidRule (fun _ ↦ c) a b N = (b - a) * c :=
  intervalIntegral.compositeTrapezoidal_const c a b hN.ne'

/-- Additivity of `trapezoidRule`. -/
theorem trapezoidRule_add (f g : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    trapezoidRule (fun x ↦ f x + g x) a b N =
      trapezoidRule f a b N + trapezoidRule g a b N := by simp

/-- Scalar homogeneity of `trapezoidRule`. -/
theorem trapezoidRule_smul (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    trapezoidRule (fun x ↦ c * f x) a b N = c * trapezoidRule f a b N := by simp

/-- Negation linearity of `trapezoidRule`. -/
theorem trapezoidRule_neg (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    trapezoidRule (fun x ↦ -f x) a b N = -trapezoidRule f a b N := by simp

/-- Subtraction linearity of `trapezoidRule`. -/
theorem trapezoidRule_sub (f g : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    trapezoidRule (fun x ↦ f x - g x) a b N =
      trapezoidRule f a b N - trapezoidRule g a b N := by simp

/-- Composite degree-`p` B-spline quadrature rule `T^p_{[a,b],N}` expressed as a boundary-stencil
correction to the composite trapezoidal rule `trapezoidRule`. -/
noncomputable def compositeBSplineRule (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  trapezoidRule f a b N +
    gridStep a b N * ∑ i ∈ Finset.Icc 1 (2 * ((p / 2 : ℕ) : ℤ)),
      bIntCumSum p (-i) *
        (f (gridNode a b N (-i)) - f (gridNode a b N i) +
          f (gridNode a b N (N + i)) - f (gridNode a b N (N - i)))

/-- Definitional unfolding of `compositeBSplineRule`. -/
theorem compositeBSplineRule_def (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeBSplineRule p f a b N =
      trapezoidRule f a b N +
        gridStep a b N * ∑ i ∈ Finset.Icc 1 (2 * ((p / 2 : ℕ) : ℤ)),
          bIntCumSum p (-i) *
            (f (gridNode a b N (-i)) - f (gridNode a b N i) +
              f (gridNode a b N (N + i)) - f (gridNode a b N (N - i))) := rfl

/-- Pointwise evaluation of `compositeBSplineRule`. -/
@[simp, grind =] theorem compositeBSplineRule_apply (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeBSplineRule p f a b N =
      trapezoidRule f a b N +
        gridStep a b N * ∑ i ∈ Finset.Icc 1 (2 * ((p / 2 : ℕ) : ℤ)),
          bIntCumSum p (-i) *
            (f (gridNode a b N (-i)) - f (gridNode a b N i) +
              f (gridNode a b N (N + i)) - f (gridNode a b N (N - i))) := rfl

/-- `compositeBSplineRule` vanishes when `N = 0`. -/
theorem compositeBSplineRule_zero_steps (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    compositeBSplineRule p f a b 0 = 0 := by simp

/-- Vanishing of `compositeBSplineRule` on degenerate intervals `[a, a]`. -/
theorem compositeBSplineRule_self (p : ℕ) (f : ℝ → ℝ) (a : ℝ) (N : ℕ) :
    compositeBSplineRule p f a a N = 0 := by simp [gridStep_apply]

/-- Vanishing of `compositeBSplineRule` on the zero function. -/
theorem compositeBSplineRule_zero (p : ℕ) (a b : ℝ) (N : ℕ) :
    compositeBSplineRule p 0 a b N = 0 := by simp

/-- Additivity of `compositeBSplineRule`. -/
theorem compositeBSplineRule_add (p : ℕ) (f g : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeBSplineRule p (fun x ↦ f x + g x) a b N =
      compositeBSplineRule p f a b N + compositeBSplineRule p g a b N := by
  simp only [compositeBSplineRule_apply, trapezoidRule_add]
  have hrw : ∀ i : ℤ, bIntCumSum p (-i) *
      (f (gridNode a b N (-i)) + g (gridNode a b N (-i)) -
        (f (gridNode a b N i) + g (gridNode a b N i)) +
        (f (gridNode a b N (N + i)) + g (gridNode a b N (N + i))) -
        (f (gridNode a b N (N - i)) + g (gridNode a b N (N - i)))) =
      bIntCumSum p (-i) * (f (gridNode a b N (-i)) - f (gridNode a b N i) +
        f (gridNode a b N (N + i)) - f (gridNode a b N (N - i))) +
      bIntCumSum p (-i) * (g (gridNode a b N (-i)) - g (gridNode a b N i) +
        g (gridNode a b N (N + i)) - g (gridNode a b N (N - i))) := fun _ ↦ by ring
  simp_rw [hrw, Finset.sum_add_distrib]; ring

/-- Scalar homogeneity of `compositeBSplineRule`. -/
theorem compositeBSplineRule_smul (p : ℕ) (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeBSplineRule p (fun x ↦ c * f x) a b N = c * compositeBSplineRule p f a b N := by
  simp only [compositeBSplineRule_apply, trapezoidRule_smul]
  have hrw : ∀ i : ℤ, bIntCumSum p (-i) *
      (c * f (gridNode a b N (-i)) - c * f (gridNode a b N i) +
        c * f (gridNode a b N (N + i)) - c * f (gridNode a b N (N - i))) =
      c * (bIntCumSum p (-i) * (f (gridNode a b N (-i)) - f (gridNode a b N i) +
        f (gridNode a b N (N + i)) - f (gridNode a b N (N - i)))) := fun _ ↦ by ring
  simp_rw [hrw, ← Finset.mul_sum]; ring

/-- Negation linearity of `compositeBSplineRule`. -/
theorem compositeBSplineRule_neg (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeBSplineRule p (fun x ↦ -f x) a b N = -compositeBSplineRule p f a b N := by
  rw [show (fun x ↦ -f x) = (fun x ↦ (-1 : ℝ) * f x) from funext fun _ ↦ by ring,
    compositeBSplineRule_smul]; ring

/-- Subtraction linearity of `compositeBSplineRule`. -/
theorem compositeBSplineRule_sub (p : ℕ) (f g : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeBSplineRule p (fun x ↦ f x - g x) a b N =
      compositeBSplineRule p f a b N - compositeBSplineRule p g a b N := by
  rw [show (fun x ↦ f x - g x) = (fun x ↦ f x + -g x) from funext fun _ ↦ sub_eq_add_neg _ _,
    compositeBSplineRule_add, compositeBSplineRule_neg, sub_eq_add_neg]

/-- Integer stencil indices `[-2⌊p/2⌋, N + 2⌊p/2⌋]` accessed by `compositeBSplineRule p · a b N`.
-/
def stencilIndices (p N : ℕ) : Finset ℤ :=
  Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) ((N : ℤ) + 2 * ((p / 2 : ℕ) : ℤ))

/-- Definitional unfolding of `stencilIndices`. -/
theorem stencilIndices_def (p N : ℕ) :
    stencilIndices p N = Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) ((N : ℤ) + 2 * ((p / 2 : ℕ) : ℤ)) :=
  rfl

/-- Membership characterization for `stencilIndices`. -/
theorem stencilIndices_apply (p N : ℕ) (j : ℤ) :
    j ∈ stencilIndices p N ↔
      -2 * ((p / 2 : ℕ) : ℤ) ≤ j ∧ j ≤ (N : ℤ) + 2 * ((p / 2 : ℕ) : ℤ) := Finset.mem_Icc

/-- Number of function evaluations used by `compositeBSplineRule p · a b N` (`N + 1 + 4⌊p/2⌋`). -/
def evalCount (p N : ℕ) : ℕ := N + 1 + 4 * (p / 2)

/-- Definitional unfolding of `evalCount`. -/
theorem evalCount_def (p N : ℕ) : evalCount p N = N + 1 + 4 * (p / 2) := rfl

/-- Evaluation of `evalCount`. -/
theorem evalCount_apply (p N : ℕ) : evalCount p N = N + 1 + 4 * (p / 2) := rfl

/-- Cardinality of `stencilIndices p N` equals `evalCount p N = N + 1 + 4⌊p/2⌋`. -/
theorem evalCount_eq_card_stencil (p N : ℕ) : (stencilIndices p N).card = evalCount p N := by
  rw [stencilIndices_def, evalCount_def, Int.card_Icc]; omega

/-- Number of distinct grid evaluation nodes `gridNode a b N j` (`j ∈ stencilIndices p N`) equals
`evalCount p N` whenever `a ≠ b` and `0 < N`. -/
theorem evalCount_eq_card_image_gridNode {p N : ℕ} {a b : ℝ} (hab : a ≠ b) (hN : 0 < N) :
    ((stencilIndices p N).image (gridNode a b N)).card = evalCount p N := by
  have hstep : gridStep a b N ≠ 0 := by
    rw [gridStep_apply]; exact div_ne_zero (sub_ne_zero.mpr hab.symm) (Nat.cast_ne_zero.mpr hN.ne')
  have hinj : Function.Injective (gridNode a b N) := fun i j hij ↦ by
    simp only [gridNode_apply] at hij
    exact Int.cast_injective (mul_right_cancel₀ hstep (add_left_cancel hij))
  rw [Finset.card_image_of_injective _ hinj, evalCount_eq_card_stencil]

/-- Dimensionless stencil weight `ξ_{p, j} - ξ_{p, j - N}` at node `j : ℤ` in
`compositeBSplineRule p · a b N`. -/
noncomputable def compositeBSplineWeight (p N : ℕ) (j : ℤ) : ℝ :=
  bIntCumSum p j - bIntCumSum p (j - N)

/-- Definitional unfolding of `compositeBSplineWeight`. -/
theorem compositeBSplineWeight_def (p N : ℕ) (j : ℤ) :
    compositeBSplineWeight p N j = bIntCumSum p j - bIntCumSum p (j - N) := rfl

/-- Pointwise evaluation of `compositeBSplineWeight`. -/
theorem compositeBSplineWeight_apply (p N : ℕ) (j : ℤ) :
    compositeBSplineWeight p N j = bIntCumSum p j - bIntCumSum p (j - N) := rfl

/-- Compact support of `compositeBSplineWeight p N` inside `stencilIndices p N`. -/
theorem compositeBSplineWeight_eq_zero_of_not_mem {p N : ℕ} {j : ℤ} (hj : j ∉ stencilIndices p N) :
    compositeBSplineWeight p N j = 0 := by
  rw [stencilIndices_apply] at hj; rw [compositeBSplineWeight_apply]
  rcases not_and_or.mp hj with hlt | hgt
  · rw [bIntCumSum_eq_zero_of_lt (by omega), bIntCumSum_eq_zero_of_lt (by omega), sub_zero]
  · rw [bIntCumSum_eq_one_of_le (by omega), bIntCumSum_eq_one_of_le (by omega), sub_self]

private lemma bIntCumSum_eq_step_plus_corr (p : ℕ) (k : ℤ) :
    bIntCumSum p k =
      (if k = 0 then (1 / 2 : ℝ) else if 1 ≤ k then 1 else 0) +
        ∑ i ∈ Finset.Icc 1 (2 * ((p / 2 : ℕ) : ℤ)),
          bIntCumSum p (-i) * ((if k = -i then (1 : ℝ) else 0) - if k = i then 1 else 0) := by
  let K : ℤ := ((p / 2 : ℕ) : ℤ)
  have hK0 : 0 ≤ K := Int.natCast_nonneg _
  have h1 : (∑ i ∈ Finset.Icc 1 (2 * K), bIntCumSum p (-i) * (if k = -i then (1 : ℝ) else 0)) =
      if -2 * K ≤ k ∧ k ≤ -1 then bIntCumSum p k else 0 := by
    have hrw : ∀ i ∈ Finset.Icc 1 (2 * K), bIntCumSum p (-i) * (if k = -i then (1 : ℝ) else 0) =
        if i = -k then bIntCumSum p k else 0 := fun i _ ↦ by
      split_ifs <;> first | (rw [mul_one]; congr 1; omega) | (exfalso; omega) | rw [mul_zero]
    rw [Finset.sum_congr rfl hrw, Finset.sum_ite_eq']; simp only [Finset.mem_Icc]
    by_cases h : -2 * K ≤ k ∧ k ≤ -1
    · rw [ite_eq_left (by omega : 1 ≤ -k ∧ -k ≤ 2 * K), ite_eq_left h]
    · rw [ite_eq_right (by omega : ¬(1 ≤ -k ∧ -k ≤ 2 * K)), ite_eq_right h]
  have h2 : (∑ i ∈ Finset.Icc 1 (2 * K), bIntCumSum p (-i) * (if k = i then (1 : ℝ) else 0)) =
      if 1 ≤ k ∧ k ≤ 2 * K then bIntCumSum p (-k) else 0 := by
    have hrw : ∀ i ∈ Finset.Icc 1 (2 * K), bIntCumSum p (-i) * (if k = i then (1 : ℝ) else 0) =
        if i = k then bIntCumSum p (-k) else 0 := fun i _ ↦ by
      split_ifs <;> first | (rw [mul_one]; congr 1; omega) | (exfalso; omega) | rw [mul_zero]
    rw [Finset.sum_congr rfl hrw, Finset.sum_ite_eq']; simp only [Finset.mem_Icc]
  change bIntCumSum p k = (if k = 0 then (1 / 2 : ℝ) else if 1 ≤ k then 1 else 0) +
    ∑ i ∈ Finset.Icc 1 (2 * K),
      bIntCumSum p (-i) * ((if k = -i then (1 : ℝ) else 0) - if k = i then 1 else 0)
  simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2]
  rcases lt_or_ge k (-2 * K) with hlt | hge
  · rw [bIntCumSum_eq_zero_of_lt hlt, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  · rcases le_or_gt k (-1) with hneg | hgt1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hge, hneg⟩,
        ite_eq_right (by omega)]; ring
    · rcases eq_or_ne k 0 with rfl | hne0
      · rw [bIntCumSum_zero, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
        ring
      · rcases le_or_gt k (2 * K) with hmid | hbig
        · rw [bIntCumSum_symm p k, ite_eq_right (by omega), ite_eq_left (by omega),
            ite_eq_right (by omega), ite_eq_left ⟨by omega, hmid⟩]; ring
        · rw [bIntCumSum_eq_one_of_le (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]; ring

private lemma sum_ite_eq_mul_mem {S : Finset ℤ} {m : ℤ} (hm : m ∈ S) (c : ℝ) (g : ℤ → ℝ) :
    (∑ k ∈ S, (if k = m then c else 0) * g k) = c * g m := by
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' S m (fun k ↦ c * g k), ite_eq_left hm]

/-- Explicit stencil-sum representation of `compositeBSplineRule p f a b N` over
`stencilIndices p N` with dimensionless weights `compositeBSplineWeight p N k`. -/
theorem compositeBSplineRule_eq_sum_stencilIndices (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeBSplineRule p f a b N =
      gridStep a b N *
        ∑ k ∈ stencilIndices p N, compositeBSplineWeight p N k * f (gridNode a b N k) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [compositeBSplineRule_zero_steps, gridStep_zero, zero_mul]
  · let K : ℤ := ((p / 2 : ℕ) : ℤ)
    let S : Finset ℤ := stencilIndices p N
    let x : ℤ → ℝ := gridNode a b N
    have h0S : (0 : ℤ) ∈ S := by rw [stencilIndices_apply]; omega
    have hNS : (N : ℤ) ∈ S := by rw [stencilIndices_apply]; omega
    have htrap_sum :
        trapezoidRule f a b N =
          gridStep a b N * ∑ k ∈ S,
            ((if k = 0 then (1 / 2 : ℝ) else 0) + (if k = (N : ℤ) then 1 / 2 else 0) +
              if 1 ≤ k ∧ k < (N : ℤ) then 1 else 0) * f (x k) := by
      have hmid : (∑ i ∈ Finset.Ico 1 N, f (x i)) =
          ∑ k ∈ S, (if 1 ≤ k ∧ k < (N : ℤ) then (1 : ℝ) else 0) * f (x k) := by
        simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        refine Finset.sum_bij (fun i _ ↦ (i : ℤ))
          (fun i hi ↦ Finset.mem_filter.mpr ⟨(stencilIndices_apply p N i).mpr
            (by rw [Finset.mem_Ico] at hi; omega), by rw [Finset.mem_Ico] at hi; omega⟩)
          (fun _ _ _ _ heq ↦ Int.ofNat.inj heq)
          (fun k hk ↦ by
            rw [Finset.mem_filter] at hk
            exact ⟨k.toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun _ _ ↦ rfl)
      rw [trapezoidRule_eq_formula f a b hN]
      simp_rw [add_mul, Finset.sum_add_distrib, sum_ite_eq_mul_mem h0S,
        sum_ite_eq_mul_mem hNS, ← hmid]; ring
    have hcorr_sum :
        (∑ i ∈ Finset.Icc 1 (2 * K), bIntCumSum p (-i) *
            (f (x (-i)) - f (x i) + f (x (N + i)) - f (x (N - i)))) =
          ∑ k ∈ S, (∑ i ∈ Finset.Icc 1 (2 * K), bIntCumSum p (-i) *
              ((if k = -i then (1 : ℝ) else 0) - (if k = i then 1 else 0) +
                (if k = (N : ℤ) + i then 1 else 0) - if k = (N : ℤ) - i then 1 else 0)) *
            f (x k) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
      have hsub1 (a₁ a₂ a₃ a₄ : ℤ → ℝ) : (∑ k ∈ S, (a₁ k - a₂ k + a₃ k - a₄ k)) =
          (∑ k ∈ S, a₁ k) - (∑ k ∈ S, a₂ k) + (∑ k ∈ S, a₃ k) - ∑ k ∈ S, a₄ k := by
        simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have hrw (k : ℤ) : bIntCumSum p (-i) * ((if k = -i then (1 : ℝ) else 0) -
          (if k = i then 1 else 0) + (if k = (N : ℤ) + i then 1 else 0) -
          if k = (N : ℤ) - i then 1 else 0) * f (x k) =
          (if k = -i then bIntCumSum p (-i) else 0) * f (x k) -
            (if k = i then bIntCumSum p (-i) else 0) * f (x k) +
            (if k = (N : ℤ) + i then bIntCumSum p (-i) else 0) * f (x k) -
            (if k = (N : ℤ) - i then bIntCumSum p (-i) else 0) * f (x k) := by split_ifs <;> ring
      simp_rw [hrw, hsub1]
      rw [sum_ite_eq_mul_mem (by rw [stencilIndices_apply]; omega : -i ∈ S),
        sum_ite_eq_mul_mem (by rw [stencilIndices_apply]; omega : i ∈ S),
        sum_ite_eq_mul_mem (by rw [stencilIndices_apply]; omega : (N : ℤ) + i ∈ S),
        sum_ite_eq_mul_mem (by rw [stencilIndices_apply]; omega : (N : ℤ) - i ∈ S)]; ring
    rw [compositeBSplineRule_apply]
    change trapezoidRule f a b N + gridStep a b N *
        (∑ i ∈ Finset.Icc 1 (2 * K), bIntCumSum p (-i) *
          (f (x (-i)) - f (x i) + f (x (N + i)) - f (x (N - i)))) =
      gridStep a b N * ∑ k ∈ S, compositeBSplineWeight p N k * f (x k)
    rw [htrap_sum, hcorr_sum, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← add_mul]; congr 1
    rw [compositeBSplineWeight_apply, bIntCumSum_eq_step_plus_corr p k,
      bIntCumSum_eq_step_plus_corr p (k - N)]
    have hN0 : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
    have hstep_diff :
        (if k = 0 then (1 / 2 : ℝ) else if 1 ≤ k then 1 else 0) -
            (if k - (N : ℤ) = 0 then (1 / 2 : ℝ) else if 1 ≤ k - (N : ℤ) then 1 else 0) =
          (if k = 0 then (1 / 2 : ℝ) else 0) + (if k = (N : ℤ) then 1 / 2 else 0) +
            if 1 ≤ k ∧ k < (N : ℤ) then 1 else 0 := by
      have hsub0 : (k - (N : ℤ) = 0) ↔ k = N := by omega
      have hsub1 : (1 ≤ k - (N : ℤ)) ↔ (N : ℤ) < k := by omega
      simp only [hsub0, hsub1]
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · simp only [show k ≠ 0 by omega, show ¬(1 ≤ k) by omega, show k ≠ N by omega,
          show ¬((N : ℤ) < k) by omega, ite_false]; norm_num
      · simp only [ite_true, show ¬(1 ≤ (0 : ℤ)) by omega, show (0 : ℤ) ≠ N by omega,
          show ¬((N : ℤ) < 0) by omega, ite_false]; norm_num
      · rcases lt_trichotomy k N with hkN | rfl | hkN
        · simp only [show k ≠ 0 by omega, show 1 ≤ k by omega, show k ≠ N by omega,
            show ¬((N : ℤ) < k) by omega, show 1 ≤ k ∧ k < N by omega, ite_true,
            ite_false]; norm_num
        · simp only [show (N : ℤ) ≠ 0 by omega, show 1 ≤ (N : ℤ) by omega, ite_true,
            show ¬((N : ℤ) < N) by omega, ite_false]; norm_num
        · simp only [show k ≠ 0 by omega, show 1 ≤ k by omega, show k ≠ N by omega, hkN,
            show ¬(k < (N : ℤ)) by omega, ite_true, ite_false]; norm_num
    have hcorr_diff :
        (∑ i ∈ Finset.Icc 1 (2 * K), bIntCumSum p (-i) *
            ((if k = -i then (1 : ℝ) else 0) - if k = i then 1 else 0)) -
          (∑ i ∈ Finset.Icc 1 (2 * K), bIntCumSum p (-i) *
            ((if k - (N : ℤ) = -i then (1 : ℝ) else 0) - if k - (N : ℤ) = i then 1 else 0)) =
          ∑ i ∈ Finset.Icc 1 (2 * K), bIntCumSum p (-i) *
            ((if k = -i then (1 : ℝ) else 0) - (if k = i then 1 else 0) +
              (if k = (N : ℤ) + i then 1 else 0) - if k = (N : ℤ) - i then 1 else 0) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [show (k - (N : ℤ) = -i) ↔ (k = (N : ℤ) - i) by omega,
        show (k - (N : ℤ) = i) ↔ (k = (N : ℤ) + i) by omega]; ring
    linarith

/-- Telescoping equivalence of the sum of `N` single-panel B-spline rules with
`compositeBSplineRule p f a b N` for every `0 < N`. -/
theorem sum_singlePanelRule_eq_compositeBSplineRule (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) {N : ℕ}
    (hN : 0 < N) :
    (∑ i ∈ Finset.range N,
        singlePanelRule p f (gridNode a b N i) (gridNode a b N (i + 1))) =
      compositeBSplineRule p f a b N := by
  let K : ℤ := ((p / 2 : ℕ) : ℤ); let S : Finset ℤ := stencilIndices p N
  let J : Finset ℤ := Finset.Icc (-2 * K) (2 * K + 1)
  have hpanel : ∀ i ∈ Finset.range N,
      singlePanelRule p f (gridNode a b N i) (gridNode a b N (i + 1)) =
        gridStep a b N * ∑ k ∈ S, if (i : ℤ) ≤ k + 2 * K ∧ k - (2 * K + 1) ≤ (i : ℤ) then
          bIntTerm p (k - (i : ℤ)) * f (gridNode a b N k) else 0 := fun i hi ↦ by
    have hi_lt : i < N := Finset.mem_range.mp hi
    rw [singlePanelRule_apply, gridNode_succ_sub, ← Finset.sum_filter]; congr 1
    apply Finset.sum_bij (fun j _ ↦ (i : ℤ) + j)
    · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_filter.mpr
        ⟨(stencilIndices_apply p N _).mpr ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · intro _ _ _ _ heq; omega
    · intro k hk; rw [Finset.mem_filter] at hk
      exact ⟨k - (i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _; rw [gridNode_add_mul_step]; congr 2; ring
  rw [Finset.sum_congr rfl hpanel, ← Finset.mul_sum, Finset.sum_comm,
    compositeBSplineRule_eq_sum_stencilIndices]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoeff : (∑ i ∈ Finset.range N, if (i : ℤ) ≤ k + 2 * K ∧ k - (2 * K + 1) ≤ (i : ℤ) then
      bIntTerm p (k - (i : ℤ)) * f (gridNode a b N k) else 0) =
      (∑ i ∈ Finset.range N, bIntTerm p (k - (i : ℤ))) * f (gridNode a b N k) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hc : (i : ℤ) ≤ k + 2 * K ∧ k - (2 * K + 1) ≤ (i : ℤ)
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc, bIntTerm_eq_zero_of_not_mem_Icc (by
        rw [Finset.mem_Icc]; omega), zero_mul]
  have hreindex : (∑ i ∈ Finset.range N, bIntTerm p (k - (i : ℤ))) =
      ∑ j ∈ Finset.Icc (k - (N : ℤ) + 1) k, bIntTerm p j :=
    Finset.sum_bij (fun i _ ↦ k - (i : ℤ))
      (fun i hi ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hi; omega))
      (fun _ _ _ _ heq ↦ by omega)
      (fun j hj ↦ ⟨(k - j).toNat, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
        by rw [Finset.mem_Icc] at hj; omega⟩) (fun _ _ ↦ rfl)
  rw [hcoeff, hreindex, sum_bIntTerm_sub_eq_bIntCumSum_sub p (by omega),
    show k - (N : ℤ) + 1 - 1 = k - (N : ℤ) by ring, compositeBSplineWeight_apply]

/-- At `N = 1`, `compositeBSplineRule p f a b 1` reduces to `singlePanelRule p f a b`. -/
theorem compositeBSplineRule_one_eq_singlePanelRule (p : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    compositeBSplineRule p f a b 1 = singlePanelRule p f a b := by
  have h := sum_singlePanelRule_eq_compositeBSplineRule p f a b Nat.zero_lt_one
  rw [Finset.sum_range_one, Nat.cast_zero, gridNode_zero, zero_add] at h
  rw [show gridNode a b 1 1 = b by simp] at h; exact h.symm

/-- At `p = 1`, `compositeBSplineRule 1` recovers the composite trapezoidal rule `trapezoidRule`.
-/
theorem compositeBSplineRule_p1_eq_trapezoidRule (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeBSplineRule 1 f a b N = trapezoidRule f a b N := by
  rw [compositeBSplineRule_apply, show Finset.Icc 1 (2 * ((1 / 2 : ℕ) : ℤ)) = ∅ by decide,
    Finset.sum_empty, mul_zero, add_zero]

/-- Explicit closed-form formula for `compositeBSplineRule 2`. -/
theorem compositeBSplineRule_p2_eq (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeBSplineRule 2 f a b N = trapezoidRule f a b N -
      (gridStep a b N / 384) * (f (gridNode a b N (-2)) - f (gridNode a b N 2) +
        f (gridNode a b N (N + 2)) - f (gridNode a b N (N - 2))) -
      (7 * gridStep a b N / 192) * (f (gridNode a b N (-1)) - f (gridNode a b N 1) +
        f (gridNode a b N (N + 1)) - f (gridNode a b N (N - 1))) := by
  have ht := bIntCumSum_table_deg1_to_3
  rw [compositeBSplineRule_apply, show Finset.Icc 1 (2 * ((2 / 2 : ℕ) : ℤ)) = {1, 2} by decide,
    Finset.sum_pair (by decide), ht.2.1, ht.2.2.1]; ring

/-- Explicit closed-form formula for `compositeBSplineRule 3`. -/
theorem compositeBSplineRule_p3_eq (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) :
    compositeBSplineRule 3 f a b N = trapezoidRule f a b N -
      (gridStep a b N / 144) * (f (gridNode a b N (-2)) - f (gridNode a b N 2) +
        f (gridNode a b N (N + 2)) - f (gridNode a b N (N - 2))) -
      (gridStep a b N / 36) * (f (gridNode a b N (-1)) - f (gridNode a b N 1) +
        f (gridNode a b N (N + 1)) - f (gridNode a b N (N - 1))) := by
  have ht := bIntCumSum_table_deg1_to_3
  rw [compositeBSplineRule_apply, show Finset.Icc 1 (2 * ((3 / 2 : ℕ) : ℤ)) = {1, 2} by decide,
    Finset.sum_pair (by decide), ht.2.2.2.1, ht.2.2.2.2]; ring

/-- Exactness of `compositeBSplineRule p` on polynomials of degree at most `2 * ⌊p / 2⌋ + 1`
whenever `0 < N`. -/
theorem compositeBSplineRule_poly_eq_of_le (p : ℕ) {P : ℝ[X]}
    (hP : P.natDegree ≤ 2 * (p / 2) + 1) (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    compositeBSplineRule p (fun t ↦ P.eval t) a b N = ∫ x in a..b, P.eval x := by
  rw [← sum_singlePanelRule_eq_compositeBSplineRule p _ a b hN]
  have hpanels : (∑ i ∈ Finset.range N,
      singlePanelRule p (fun t ↦ P.eval t) (gridNode a b N i) (gridNode a b N (i + 1))) =
      ∑ i ∈ Finset.range N, ∫ x in gridNode a b N i..gridNode a b N (i + 1), P.eval x :=
    Finset.sum_congr rfl fun _ _ ↦ singlePanelRule_poly_eq_of_le p hP _ _
  have hcast : (∑ i ∈ Finset.range N, ∫ x in gridNode a b N i..gridNode a b N (i + 1), P.eval x) =
      ∑ i ∈ Finset.range N,
        ∫ x in gridNode a b N (i : ℕ)..gridNode a b N ((i + 1 : ℕ) : ℤ), P.eval x := by
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; push_cast; rfl
  rw [hpanels, hcast, intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ ↦ gridNode a b N i) (fun _ _ ↦ P.continuous.intervalIntegrable _ _),
    Nat.cast_zero, gridNode_zero, gridNode_natCast_self a b hN]

/-- Exactness of `compositeBSplineRule p` on constant functions whenever `0 < N`. -/
theorem compositeBSplineRule_const (p : ℕ) (c a b : ℝ) {N : ℕ} (hN : 0 < N) :
    compositeBSplineRule p (fun _ ↦ c) a b N = (b - a) * c := by
  simpa using compositeBSplineRule_poly_eq_of_le p (P := Polynomial.C c) (by simp) a b hN

/-- Exactness of `compositeBSplineRule p` on polynomials of degree at most `p` whenever `0 < N`. -/
theorem compositeBSplineRule_poly_eq (p : ℕ) {P : ℝ[X]} (hP : P.natDegree ≤ p) (a b : ℝ) {N : ℕ}
    (hN : 0 < N) : compositeBSplineRule p (fun t ↦ P.eval t) a b N = ∫ x in a..b, P.eval x :=
  compositeBSplineRule_poly_eq_of_le p (hP.trans (by omega)) a b hN

/-- Extra-degree polynomial exactness (`deg ≤ p + 1`) of `compositeBSplineRule p` for even `p`
whenever `0 < N`. -/
theorem compositeBSplineRule_poly_eq_succ_of_even {p : ℕ} (hp : Even p) {P : ℝ[X]}
    (hP : P.natDegree ≤ p + 1) (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    compositeBSplineRule p (fun t ↦ P.eval t) a b N = ∫ x in a..b, P.eval x :=
  compositeBSplineRule_poly_eq_of_le p (hP.trans (by rcases hp with ⟨m, rfl⟩; omega)) a b hN

/-! ### 3. Error Bounds and Convergence Order -/

/-- Explicit degree-dependent quadrature error constant `C_p` appearing in the panel-Taylor
remainder bound `|singlePanelRule p f u v - ∫ x in u..v, f x| ≤ C_p * M * (v - u)^{2⌊p/2⌋ + 3}`.
-/
noncomputable def bSplineErrorConst (p : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) (2 * ((p / 2 : ℕ) : ℤ) + 1),
      |bIntTerm p j| * |(j : ℝ)| ^ (2 * (p / 2) + 2)) / ((2 * (p / 2) + 2).factorial : ℝ) +
    ((2 * (p / 2) + 3).factorial : ℝ)⁻¹

/-- Definitional unfolding of `bSplineErrorConst`. -/
theorem bSplineErrorConst_def (p : ℕ) : bSplineErrorConst p =
    (∑ j ∈ Finset.Icc (-2 * ((p / 2 : ℕ) : ℤ)) (2 * ((p / 2 : ℕ) : ℤ) + 1),
        |bIntTerm p j| * |(j : ℝ)| ^ (2 * (p / 2) + 2)) / ((2 * (p / 2) + 2).factorial : ℝ) +
      ((2 * (p / 2) + 3).factorial : ℝ)⁻¹ := rfl

/-- Nonnegativity of `bSplineErrorConst`. -/
theorem bSplineErrorConst_nonneg (p : ℕ) : 0 ≤ bSplineErrorConst p := by
  rw [bSplineErrorConst_def]
  refine add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _)
    (pow_nonneg (abs_nonneg _) _)) (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma two_mul_div_two_add_two_eq (p : ℕ) :
    2 * (p / 2) + 2 = if Even p then p + 2 else p + 1 := by
  rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [ite_eq_left ⟨k, rfl⟩]; omega
  · rw [ite_eq_right (by intro ⟨m, hm⟩; omega)]; omega

private lemma iteratedDerivWithin_eq_of_Icc_subset {f : ℝ → ℝ} {α β : ℝ} {n k : ℕ}
    {t : Set ℝ} {y : ℝ} (hαβ : α < β) (hf : ContDiffOn ℝ (n : ℕ) f (Set.Icc α β))
    (hkn : k ≤ n) (ht : t ⊆ Set.Icc α β) (hU : UniqueDiffOn ℝ t) (hy : y ∈ t) :
    iteratedDerivWithin k f (Set.Icc α β) y = iteratedDerivWithin k f t y := by
  have hft : HasFTaylorSeriesUpToOn n f (ftaylorSeriesWithin ℝ f (Set.Icc α β)) (Set.Icc α β) :=
    hf.ftaylorSeriesWithin (uniqueDiffOn_Icc hαβ)
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin]
  congr 1
  exact (hft.eq_iteratedFDerivWithin_of_uniqueDiffOn (mod_cast hkn) (uniqueDiffOn_Icc hαβ)
    (ht hy)).symm.trans ((hft.mono ht).eq_iteratedFDerivWithin_of_uniqueDiffOn (mod_cast hkn)
      hU hy)

private lemma taylorWithinEval_eq_of_uIcc_subset {f : ℝ → ℝ} {α β u x : ℝ} {m : ℕ}
    (hαβ : α < β) (hu : u ∈ Set.Icc α β) (hx : x ∈ Set.Icc α β) (hux : u ≠ x)
    (hf : ContDiffOn ℝ ((m + 1 : ℕ)) f (Set.Icc α β)) :
    taylorWithinEval f m (Set.Icc α β) u x = taylorWithinEval f m (Set.uIcc u x) u x := by
  simp_rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [iteratedDerivWithin_eq_of_Icc_subset hαβ hf
    (by rw [Finset.mem_range] at hk; omega) (Set.uIcc_subset_Icc hu hx)
    (uniqueDiffOn_uIcc hux) Set.left_mem_uIcc]

private lemma taylor_remainder_abs_le {f : ℝ → ℝ} {α β M u x : ℝ} {m : ℕ}
    (hu : u ∈ Set.Icc α β) (hx : x ∈ Set.Icc α β)
    (hf : ContDiffOn ℝ ((m + 1 : ℕ)) f (Set.Icc α β))
    (hM : ∀ y ∈ Set.Icc α β, |iteratedDerivWithin (m + 1) f (Set.Icc α β) y| ≤ M) :
    |f x - taylorWithinEval f m (Set.Icc α β) u x| ≤
      M * |x - u| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  by_cases hux : u = x
  · subst hux; simp [taylorWithinEval_self]
  · have hαβ : α < β := by
      rcases lt_or_gt_of_ne hux with h | h
      · exact lt_of_le_of_lt hu.1 (lt_of_lt_of_le h hx.2)
      · exact lt_of_le_of_lt hx.1 (lt_of_lt_of_le h hu.2)
    obtain ⟨x', hx'mem, hx'eq⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv hux (hf.mono (Set.uIcc_subset_Icc hu hx))
    rw [taylorWithinEval_eq_of_uIcc_subset hαβ hu hx hux hf, hx'eq]
    have hx'Ioo : x' ∈ Set.Ioo α β :=
      ⟨lt_of_le_of_lt (le_min hu.1 hx.1) hx'mem.1, lt_of_lt_of_le hx'mem.2 (max_le hu.2 hx.2)⟩
    have hid : iteratedDeriv (m + 1) f x' = iteratedDerivWithin (m + 1) f (Set.Icc α β) x' :=
      (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hαβ)
        (hf.contDiffAt (Icc_mem_nhds hx'Ioo.1 hx'Ioo.2)) (Set.Ioo_subset_Icc_self hx'Ioo)).symm
    have hx'bound : |iteratedDeriv (m + 1) f x'| ≤ M :=
      hid ▸ hM x' (Set.Ioo_subset_Icc_self hx'Ioo)
    rw [abs_div, abs_mul, abs_pow, Nat.abs_cast]
    gcongr

private lemma taylorWithinEval_eq_poly_eval (f : ℝ → ℝ) (m : ℕ) (s : Set ℝ) (u : ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ m ∧ ∀ x : ℝ, P.eval x = taylorWithinEval f m s u x := by
  let P : ℝ[X] := ∑ k ∈ Finset.range (m + 1),
    Polynomial.C ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f s u) *
      (Polynomial.X - Polynomial.C u) ^ k
  refine ⟨P, ?_, fun x ↦ ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range (m + 1)) _ fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact Polynomial.natDegree_pow_le.trans (by simp; omega)
  · simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, taylor_within_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quantitative single-panel Taylor error bound on `[u, v]` (`u ≤ v`) whenever `f` is
`C^{2⌊p/2⌋ + 2}` on an interval `[α, β]` enclosing the extended panel stencil
`[u - 2⌊p/2⌋(v - u), v + 2⌊p/2⌋(v - u)]`. -/
theorem abs_singlePanelRule_sub_integral_le {p : ℕ} {f : ℝ → ℝ} {u v α β M : ℝ}
    (huv : u ≤ v)
    (hα : α ≤ u - 2 * ((p / 2 : ℕ) : ℝ) * (v - u))
    (hβ : v + 2 * ((p / 2 : ℕ) : ℝ) * (v - u) ≤ β)
    (hf : ContDiffOn ℝ ((2 * (p / 2) + 2 : ℕ)) f (Set.Icc α β))
    (hM : ∀ y ∈ Set.Icc α β,
      |iteratedDerivWithin (2 * (p / 2) + 2) f (Set.Icc α β) y| ≤ M) :
    |singlePanelRule p f u v - ∫ x in u..v, f x| ≤
      bSplineErrorConst p * M * (v - u) ^ (2 * (p / 2) + 3) := by
  let m : ℕ := 2 * (p / 2) + 1
  let K : ℤ := ((p / 2 : ℕ) : ℤ)
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := by positivity
  have huv0 : 0 ≤ v - u := sub_nonneg.mpr huv
  have huIcc : u ∈ Set.Icc α β := ⟨by nlinarith, by nlinarith⟩
  have hvIcc : v ∈ Set.Icc α β := ⟨by nlinarith, by nlinarith⟩
  have hsub_uv : Set.Icc u v ⊆ Set.Icc α β := Set.Icc_subset_Icc huIcc.1 hvIcc.2
  have hstencil_mem : ∀ j ∈ Finset.Icc (-2 * K) (2 * K + 1),
      u + (j : ℝ) * (v - u) ∈ Set.Icc α β := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; dsimp only [K] at hj
    have hj1 : ((-2 * ((p / 2 : ℕ) : ℤ) : ℤ) : ℝ) ≤ (j : ℝ) := Int.cast_le.mpr hj.1
    have hj2 : (j : ℝ) ≤ ((2 * ((p / 2 : ℕ) : ℤ) + 1 : ℤ) : ℝ) := Int.cast_le.mpr hj.2
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast, Int.cast_add,
      Int.cast_one] at hj1 hj2
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨P, hP_deg, hP_eval⟩ := taylorWithinEval_eq_poly_eval f m (Set.Icc α β) u
  have hf_int : IntervalIntegrable f volume u v :=
    (hf.continuousOn.mono hsub_uv).intervalIntegrable_of_Icc huv
  have hdiff : singlePanelRule p f u v - ∫ x in u..v, f x =
      singlePanelRule p (fun t ↦ f t - P.eval t) u v - ∫ x in u..v, (f x - P.eval x) := by
    rw [singlePanelRule_sub,
      intervalIntegral.integral_sub hf_int (P.continuous.intervalIntegrable u v),
      singlePanelRule_poly_eq_of_le p hP_deg u v]; ring
  have hrem : ∀ x ∈ Set.Icc α β,
      |f x - P.eval x| ≤ M * |x - u| ^ (m + 1) / ((m + 1).factorial : ℝ) := fun x hx ↦
    hP_eval x ▸ taylor_remainder_abs_le huIcc hx hf hM
  have hrule_le : |singlePanelRule p (fun t ↦ f t - P.eval t) u v| ≤
      ((∑ j ∈ Finset.Icc (-2 * K) (2 * K + 1), |bIntTerm p j| * |(j : ℝ)| ^ (m + 1)) /
          ((m + 1).factorial : ℝ)) * M * (v - u) ^ (m + 2) := by
    rw [singlePanelRule_apply, abs_mul, abs_of_nonneg huv0]
    calc
      (v - u) * |∑ j ∈ Finset.Icc (-2 * K) (2 * K + 1),
          bIntTerm p j * (f (u + (j : ℝ) * (v - u)) - P.eval (u + (j : ℝ) * (v - u)))|
          ≤ (v - u) * ∑ j ∈ Finset.Icc (-2 * K) (2 * K + 1),
              |bIntTerm p j * (f (u + (j : ℝ) * (v - u)) - P.eval (u + (j : ℝ) * (v - u)))| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (v - u) * ∑ j ∈ Finset.Icc (-2 * K) (2 * K + 1),
            |bIntTerm p j| * (M * |(j : ℝ)| ^ (m + 1) * (v - u) ^ (m + 1) /
              ((m + 1).factorial : ℝ)) := by
            gcongr with j hj; rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hr := hrem _ (hstencil_mem j hj)
            rw [show u + (j : ℝ) * (v - u) - u = (j : ℝ) * (v - u) by ring, abs_mul,
              abs_of_nonneg huv0, mul_pow] at hr
            exact hr.trans_eq (by ring)
      _ = ((∑ j ∈ Finset.Icc (-2 * K) (2 * K + 1), |bIntTerm p j| * |(j : ℝ)| ^ (m + 1)) /
            ((m + 1).factorial : ℝ)) * M * (v - u) ^ (m + 2) := by
            have hpull : (∑ j ∈ Finset.Icc (-2 * K) (2 * K + 1),
                |bIntTerm p j| * (M * |(j : ℝ)| ^ (m + 1) * (v - u) ^ (m + 1) /
                  ((m + 1).factorial : ℝ))) =
                (∑ j ∈ Finset.Icc (-2 * K) (2 * K + 1), |bIntTerm p j| * |(j : ℝ)| ^ (m + 1)) *
                  (M * (v - u) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hpull, pow_succ]; ring
  have hint_le : |∫ x in u..v, (f x - P.eval x)| ≤
      ((m + 2).factorial : ℝ)⁻¹ * M * (v - u) ^ (m + 2) := by
    have hmono : ∫ x in u..v, |f x - P.eval x| ≤
        ∫ x in u..v, M * (x - u) ^ (m + 1) / ((m + 1).factorial : ℝ) :=
      intervalIntegral.integral_mono_on huv
        (((hf.continuousOn.mono hsub_uv).sub
          P.continuous.continuousOn).abs.intervalIntegrable_of_Icc huv)
        ((by fun_prop : Continuous fun x : ℝ ↦
          M * (x - u) ^ (m + 1) / ((m + 1).factorial : ℝ)).intervalIntegrable u v)
        fun x hx ↦ by simpa [abs_of_nonneg (sub_nonneg.mpr hx.1)] using hrem x (hsub_uv hx)
    have hpow : ∫ x in u..v, (x - u) ^ (m + 1) = (v - u) ^ (m + 2) / ((m + 2 : ℕ) : ℝ) := by
      have hc := intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ (m + 1)) u (a := u)
        (b := v)
      rw [sub_self] at hc; rw [hc, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
      push_cast; ring
    have heval : (∫ x in u..v, M * (x - u) ^ (m + 1) / ((m + 1).factorial : ℝ)) =
        ((m + 2).factorial : ℝ)⁻¹ * M * (v - u) ^ (m + 2) := by
      simp_rw [div_eq_mul_inv, mul_assoc]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, hpow,
        Nat.factorial_succ (m + 1), Nat.cast_mul, mul_inv]; ring
    exact (intervalIntegral.abs_integral_le_integral_abs huv).trans (hmono.trans_eq heval)
  rw [hdiff]
  refine (abs_sub _ _).trans ((add_le_add hrule_le hint_le).trans_eq ?_)
  rw [bSplineErrorConst_def]; ring

/-- Composite error bound on `[a, b]` for `0 < N`: if `f` is `C^{2⌊p/2⌋ + 2}` on the extended
stencil domain `Ω = [a - 2⌊p/2⌋ h, b + 2⌊p/2⌋ h]` with derivative bound `M`, then
`|(∫ x in a..b, f x) - T^p_{[a,b],N}(f)| ≤ C_p * M * (b - a) * h^{2⌊p/2⌋ + 2}`. -/
theorem abs_compositeBSplineRule_sub_integral_le {p : ℕ} {f : ℝ → ℝ} {a b M : ℝ} {N : ℕ}
    (hab : a ≤ b) (hN : 0 < N)
    (hf : ContDiffOn ℝ ((2 * (p / 2) + 2 : ℕ)) f
      (Set.Icc (a - 2 * ((p / 2 : ℕ) : ℝ) * gridStep a b N)
        (b + 2 * ((p / 2 : ℕ) : ℝ) * gridStep a b N)))
    (hM : ∀ y ∈ Set.Icc (a - 2 * ((p / 2 : ℕ) : ℝ) * gridStep a b N)
        (b + 2 * ((p / 2 : ℕ) : ℝ) * gridStep a b N),
      |iteratedDerivWithin (2 * (p / 2) + 2) f
        (Set.Icc (a - 2 * ((p / 2 : ℕ) : ℝ) * gridStep a b N)
          (b + 2 * ((p / 2 : ℕ) : ℝ) * gridStep a b N)) y| ≤ M) :
    |(∫ x in a..b, f x) - compositeBSplineRule p f a b N| ≤
      bSplineErrorConst p * M * (b - a) * (gridStep a b N) ^ (2 * (p / 2) + 2) := by
  let h : ℝ := gridStep a b N; let K : ℝ := ((p / 2 : ℕ) : ℝ)
  let Ω : Set ℝ := Set.Icc (a - 2 * K * h) (b + 2 * K * h)
  have hh0 : 0 ≤ h := gridStep_nonneg hab N; have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hpanel_sub : ∀ i < N, Set.Icc (gridNode a b N i) (gridNode a b N (i + 1)) ⊆ Ω := fun i hi ↦
    Set.Icc_subset_Icc
      (calc a - 2 * K * h ≤ a := by nlinarith
        _ = gridNode a b N 0 := (gridNode_zero a b N).symm
        _ ≤ gridNode a b N i := gridNode_mono hab N (Int.natCast_nonneg i))
      (calc gridNode a b N ((i : ℤ) + 1) ≤ gridNode a b N N := gridNode_mono hab N (by omega)
        _ = b := gridNode_natCast_self a b hN
        _ ≤ b + 2 * K * h := by nlinarith)
  have hsplit : ∫ x in a..b, f x =
      ∑ i ∈ Finset.range N, ∫ x in gridNode a b N i..gridNode a b N (i + 1), f x := by
    let g : ℕ → ℝ := fun i ↦ gridNode a b N i
    have hint : ∀ i < N, IntervalIntegrable f volume (g i) (g (i + 1)) := fun i hi ↦
      (hf.continuousOn.mono (by simpa only [g, Nat.cast_add, Nat.cast_one] using hpanel_sub i hi)
        ).intervalIntegrable_of_Icc
        (by simpa only [g, Nat.cast_add, Nat.cast_one] using gridNode_mono hab N (by omega))
    have hadj := intervalIntegral.sum_integral_adjacent_intervals hint
    simp only [g, Nat.cast_zero, gridNode_zero, gridNode_natCast_self a b hN] at hadj
    rw [← hadj]; exact Finset.sum_congr rfl fun i _ ↦ by simp only [Nat.cast_add, Nat.cast_one]
  rw [hsplit, ← sum_singlePanelRule_eq_compositeBSplineRule p f a b hN, ← Finset.sum_sub_distrib]
  have hpanel : ∀ i ∈ Finset.range N,
      |(∫ x in gridNode a b N i..gridNode a b N (i + 1), f x) -
          singlePanelRule p f (gridNode a b N i) (gridNode a b N (i + 1))| ≤
        bSplineErrorConst p * M * h ^ (2 * (p / 2) + 3) := fun i hi ↦ by
    have hi_lt : i < N := Finset.mem_range.mp hi
    have hdiff : gridNode a b N ((i : ℤ) + 1) - gridNode a b N (i : ℤ) = h :=
      gridNode_succ_sub a b N i
    have hα : a - 2 * K * h ≤ gridNode a b N (i : ℤ) -
        2 * K * (gridNode a b N ((i : ℤ) + 1) - gridNode a b N (i : ℤ)) := by
      rw [hdiff]; have := gridNode_mono hab N (Int.natCast_nonneg i); rw [gridNode_zero] at this
      linarith
    have hβ : gridNode a b N ((i : ℤ) + 1) +
        2 * K * (gridNode a b N ((i : ℤ) + 1) - gridNode a b N (i : ℤ)) ≤ b + 2 * K * h := by
      rw [hdiff]; have := gridNode_mono hab N (by omega : ((i : ℤ) + 1) ≤ N)
      rw [gridNode_natCast_self a b hN] at this; linarith
    rw [abs_sub_comm]
    have hres := abs_singlePanelRule_sub_integral_le
      (gridNode_mono hab N (show (i : ℤ) ≤ (i : ℤ) + 1 by omega)) hα hβ hf hM
    rwa [hdiff] at hres
  have hNh : (N : ℝ) * h = b - a := by
    simp only [h, gridStep_apply]; field_simp [Nat.cast_ne_zero.mpr hN.ne']
  calc
    |∑ i ∈ Finset.range N, ((∫ x in gridNode a b N i..gridNode a b N (i + 1), f x) -
          singlePanelRule p f (gridNode a b N i) (gridNode a b N (i + 1)))|
        ≤ ∑ i ∈ Finset.range N, |(∫ x in gridNode a b N i..gridNode a b N (i + 1), f x) -
              singlePanelRule p f (gridNode a b N i) (gridNode a b N (i + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range N, (bSplineErrorConst p * M * h ^ (2 * (p / 2) + 3)) :=
          Finset.sum_le_sum hpanel
    _ = bSplineErrorConst p * M * ((N : ℝ) * h) * h ^ (2 * (p / 2) + 2) := by
          simp [Finset.sum_const, nsmul_eq_mul, pow_succ]; ring
    _ = bSplineErrorConst p * M * (b - a) * h ^ (2 * (p / 2) + 2) := by rw [hNh]

/-- Uniform composite error bound for all `N ≥ N₀` from smoothness on the fixed envelope
`Ω_{N₀} = [a - 2⌊p/2⌋ gridStep a b N₀, b + 2⌊p/2⌋ gridStep a b N₀]`. -/
theorem abs_compositeBSplineRule_sub_integral_le_of_envelope {p N₀ : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hN₀ : 0 < N₀)
    (hf : ContDiffOn ℝ ((2 * (p / 2) + 2 : ℕ)) f
      (Set.Icc (a - 2 * ((p / 2 : ℕ) : ℝ) * gridStep a b N₀)
        (b + 2 * ((p / 2 : ℕ) : ℝ) * gridStep a b N₀))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N ≥ N₀,
      |(∫ x in a..b, f x) - compositeBSplineRule p f a b N| ≤
        C * (gridStep a b N) ^ (2 * (p / 2) + 2) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨0, le_rfl, fun N _ ↦ ?_⟩; simp [gridStep_apply]
  · let K : ℝ := ((p / 2 : ℕ) : ℝ)
    let Ω₀ : Set ℝ := Set.Icc (a - 2 * K * gridStep a b N₀) (b + 2 * K * gridStep a b N₀)
    have hstep0 : 0 < gridStep a b N₀ := gridStep_pos hlt hN₀
    have hK0 : 0 ≤ K := Nat.cast_nonneg _
    have hαβ₀ : a - 2 * K * gridStep a b N₀ < b + 2 * K * gridStep a b N₀ := by nlinarith
    obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, by nlinarith, by nlinarith⟩
      (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hαβ₀)).abs
    let M : ℝ := |iteratedDerivWithin (2 * (p / 2) + 2) f Ω₀ y₀|
    refine ⟨bSplineErrorConst p * M * (b - a),
      mul_nonneg (mul_nonneg (bSplineErrorConst_nonneg p) (abs_nonneg _)) (sub_nonneg.mpr hab),
      fun N hN ↦ ?_⟩
    have hNpos : 0 < N := lt_of_lt_of_le hN₀ hN
    have hstep_le : gridStep a b N ≤ gridStep a b N₀ := by
      rw [gridStep_apply, gridStep_apply]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (Nat.cast_pos.mpr hN₀)
        (Nat.cast_le.mpr hN)
    let ΩN : Set ℝ := Set.Icc (a - 2 * K * gridStep a b N) (b + 2 * K * gridStep a b N)
    have hsub : ΩN ⊆ Ω₀ := Set.Icc_subset_Icc (by nlinarith) (by nlinarith)
    have hstepN : 0 < gridStep a b N := gridStep_pos hlt hNpos
    have hαβN : a - 2 * K * gridStep a b N < b + 2 * K * gridStep a b N := by nlinarith
    have hMN : ∀ y ∈ ΩN, |iteratedDerivWithin (2 * (p / 2) + 2) f ΩN y| ≤ M := fun y hy ↦ by
      rw [← iteratedDerivWithin_eq_of_Icc_subset hαβ₀ hf le_rfl hsub (uniqueDiffOn_Icc hαβN) hy]
      exact hy₀ (hsub hy)
    exact abs_compositeBSplineRule_sub_integral_le hab hNpos (hf.mono hsub) hMN

/-- Asymptotic convergence order `O(h^{p+2})` (even `p`) and `O(h^{p+1})` (odd `p`) on any
initial envelope `Ω_{N₀} = [a - 2⌊p/2⌋ gridStep a b N₀, b + 2⌊p/2⌋ gridStep a b N₀]` (`0 < N₀`).
-/
theorem compositeBSplineRule_sub_integral_isBigO_of_step {p N₀ : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hN₀ : 0 < N₀)
    (hf : ContDiffOn ℝ ((if Even p then p + 2 else p + 1 : ℕ)) f
      (Set.Icc (a - 2 * ((p / 2 : ℕ) : ℝ) * gridStep a b N₀)
        (b + 2 * ((p / 2 : ℕ) : ℝ) * gridStep a b N₀))) :
    (fun N : ℕ ↦ (∫ x in a..b, f x) - compositeBSplineRule p f a b N) =O[atTop]
      (fun N : ℕ ↦ (gridStep a b N) ^ (if Even p then p + 2 else p + 1)) := by
  have hm : 2 * (p / 2) + 2 = if Even p then p + 2 else p + 1 := two_mul_div_two_add_two_eq p
  have hf' : ContDiffOn ℝ ((2 * (p / 2) + 2 : ℕ)) f
      (Set.Icc (a - 2 * ((p / 2 : ℕ) : ℝ) * gridStep a b N₀)
        (b + 2 * ((p / 2 : ℕ) : ℝ) * gridStep a b N₀)) := hm ▸ hf
  obtain ⟨C, _, hC⟩ := abs_compositeBSplineRule_sub_integral_le_of_envelope hab hN₀ hf'
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← hm,
    abs_of_nonneg (pow_nonneg (gridStep_nonneg hab N) _)]
  exact hC N hN

/-- Asymptotic convergence order `O(h^{p+2})` (even `p`) and `O(h^{p+1})` (odd `p`) on the
envelope `[a - 2⌊p/2⌋(b - a), b + 2⌊p/2⌋(b - a)]`. -/
theorem compositeBSplineRule_sub_integral_isBigO {p : ℕ} {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ ((if Even p then p + 2 else p + 1 : ℕ)) f
      (Set.Icc (a - 2 * ((p / 2 : ℕ) : ℝ) * (b - a))
        (b + 2 * ((p / 2 : ℕ) : ℝ) * (b - a)))) :
    (fun N : ℕ ↦ (∫ x in a..b, f x) - compositeBSplineRule p f a b N) =O[atTop]
      (fun N : ℕ ↦ (gridStep a b N) ^ (if Even p then p + 2 else p + 1)) :=
  compositeBSplineRule_sub_integral_isBigO_of_step hab Nat.zero_lt_one
    (by simpa [gridStep_one] using hf)

/-- Convergence order `O(h^{p+2})` for even `p`. -/
theorem compositeBSplineRule_sub_integral_isBigO_even {p : ℕ} (hp : Even p) {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hf : ContDiffOn ℝ ((p + 2 : ℕ)) f
      (Set.Icc (a - 2 * ((p / 2 : ℕ) : ℝ) * (b - a))
        (b + 2 * ((p / 2 : ℕ) : ℝ) * (b - a)))) :
    (fun N : ℕ ↦ (∫ x in a..b, f x) - compositeBSplineRule p f a b N) =O[atTop]
      (fun N : ℕ ↦ (gridStep a b N) ^ (p + 2)) := by
  have h := compositeBSplineRule_sub_integral_isBigO (p := p) hab
    (by simpa [hp, Nat.cast_add] using hf)
  simpa [hp] using h

/-- Convergence order `O(h^{p+1})` for odd `p`. -/
theorem compositeBSplineRule_sub_integral_isBigO_odd {p : ℕ} (hp : Odd p) {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hf : ContDiffOn ℝ ((p + 1 : ℕ)) f
      (Set.Icc (a - 2 * ((p / 2 : ℕ) : ℝ) * (b - a))
        (b + 2 * ((p / 2 : ℕ) : ℝ) * (b - a)))) :
    (fun N : ℕ ↦ (∫ x in a..b, f x) - compositeBSplineRule p f a b N) =O[atTop]
      (fun N : ℕ ↦ (gridStep a b N) ^ (p + 1)) := by
  have hnot : ¬Even p := Nat.not_even_iff_odd.mpr hp
  have h := compositeBSplineRule_sub_integral_isBigO (p := p) hab
    (by simpa [hnot, Nat.cast_add] using hf)
  simpa [hnot] using h

/-- Global `ContDiff ℝ` convenience form of the convergence order proposition. -/
theorem compositeBSplineRule_sub_integral_isBigO_of_contDiff {p : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContDiff ℝ ((if Even p then p + 2 else p + 1 : ℕ)) f) :
    (fun N : ℕ ↦ (∫ x in a..b, f x) - compositeBSplineRule p f a b N) =O[atTop]
      (fun N : ℕ ↦ (gridStep a b N) ^ (if Even p then p + 2 else p + 1)) :=
  compositeBSplineRule_sub_integral_isBigO hab hf.contDiffOn

/-! ### 4. Multivariate Tensor-Product Extension -/

/-- Multivariate tensor-product composite B-spline quadrature rule on the coordinate box
`∏ d, [a d, b d]` with `N d` subintervals along coordinate `d : Fin k`. -/
noncomputable def tensorCompositeBSplineRule (p : ℕ) :
    {k : ℕ} → ((Fin k → ℝ) → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℕ) → ℝ
  | 0, f, _a, _b, _N => f 0
  | _ + 1, f, a, b, N => compositeBSplineRule p
      (fun t ↦ tensorCompositeBSplineRule p
        (fun y ↦ f (Fin.cons t y)) (Fin.tail a) (Fin.tail b) (Fin.tail N))
      (a 0) (b 0) (N 0)

/-- Evaluation of `tensorCompositeBSplineRule` in `0` dimensions. -/
theorem tensorCompositeBSplineRule_zero_dim (p : ℕ) (f : (Fin 0 → ℝ) → ℝ) (a b : Fin 0 → ℝ)
    (N : Fin 0 → ℕ) : tensorCompositeBSplineRule p f a b N = f 0 := rfl

/-- Recursive coordinate-`0` unfolding of `tensorCompositeBSplineRule` in `k + 1` dimensions. -/
theorem tensorCompositeBSplineRule_succ (p k : ℕ) (f : (Fin (k + 1) → ℝ) → ℝ)
    (a b : Fin (k + 1) → ℝ) (N : Fin (k + 1) → ℕ) :
    tensorCompositeBSplineRule p f a b N = compositeBSplineRule p (fun t ↦
        tensorCompositeBSplineRule p (fun y ↦ f (Fin.cons t y))
          (Fin.tail a) (Fin.tail b) (Fin.tail N)) (a 0) (b 0) (N 0) := rfl

/-- Tensor-product multi-index stencil `∏ d, stencilIndices p (N d)` in `Fin k → ℤ`. -/
def tensorStencilIndices (p : ℕ) {k : ℕ} (N : Fin k → ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun d ↦ stencilIndices p (N d)

/-- Definitional unfolding of `tensorStencilIndices`. -/
theorem tensorStencilIndices_def (p : ℕ) {k : ℕ} (N : Fin k → ℕ) :
    tensorStencilIndices p N = Fintype.piFinset fun d ↦ stencilIndices p (N d) := rfl

/-- Membership characterization for `tensorStencilIndices`. -/
theorem mem_tensorStencilIndices (p : ℕ) {k : ℕ} (N : Fin k → ℕ) (idx : Fin k → ℤ) :
    idx ∈ tensorStencilIndices p N ↔ ∀ d, idx d ∈ stencilIndices p (N d) := Fintype.mem_piFinset

/-- Tensor-product grid node in `Fin k → ℝ` indexed by `idx : Fin k → ℤ`. -/
noncomputable def tensorGridNode {k : ℕ} (a b : Fin k → ℝ) (N : Fin k → ℕ) (idx : Fin k → ℤ) :
    Fin k → ℝ := fun d ↦ gridNode (a d) (b d) (N d) (idx d)

/-- Definitional unfolding of `tensorGridNode`. -/
theorem tensorGridNode_def {k : ℕ} (a b : Fin k → ℝ) (N : Fin k → ℕ) (idx : Fin k → ℤ) :
    tensorGridNode a b N idx = fun d ↦ gridNode (a d) (b d) (N d) (idx d) := rfl

/-- Pointwise evaluation of `tensorGridNode`. -/
theorem tensorGridNode_apply {k : ℕ} (a b : Fin k → ℝ) (N : Fin k → ℕ) (idx : Fin k → ℤ)
    (d : Fin k) : tensorGridNode a b N idx d = gridNode (a d) (b d) (N d) (idx d) := rfl

/-- Equivalence between the recursive `tensorCompositeBSplineRule` and the explicit $k$-fold
tensor-product stencil sum over `tensorStencilIndices p N`. -/
theorem tensorCompositeBSplineRule_eq_sum (p : ℕ) :
    ∀ {k : ℕ} (f : (Fin k → ℝ) → ℝ) (a b : Fin k → ℝ) (N : Fin k → ℕ),
      tensorCompositeBSplineRule p f a b N =
        (∏ d : Fin k, gridStep (a d) (b d) (N d)) *
          ∑ idx ∈ tensorStencilIndices p N,
            (∏ d : Fin k, compositeBSplineWeight p (N d) (idx d)) *
              f (tensorGridNode a b N idx)
  | 0, f, a, b, N => by
    rw [tensorCompositeBSplineRule_zero_dim, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    have huniq : tensorStencilIndices p N = {0} := by
      ext idx; rw [mem_tensorStencilIndices, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim idx 0, fun _ d ↦ Fin.elim0 d⟩
    rw [huniq, Finset.sum_singleton, Finset.prod_empty, one_mul,
      Subsingleton.elim (tensorGridNode a b N 0) 0]
  | k + 1, f, a, b, N => by
    rw [tensorCompositeBSplineRule_succ, compositeBSplineRule_eq_sum_stencilIndices]
    simp_rw [fun t ↦ tensorCompositeBSplineRule_eq_sum p (fun y ↦ f (Fin.cons t y))
      (Fin.tail a) (Fin.tail b) (Fin.tail N)]
    let gStep : ℝ := ∏ d : Fin k, gridStep (Fin.tail a d) (Fin.tail b d) (Fin.tail N d)
    let term : ℤ × (Fin k → ℤ) → ℝ := fun q ↦
      (compositeBSplineWeight p (N 0) q.1 *
        ∏ d : Fin k, compositeBSplineWeight p (Fin.tail N d) (q.2 d)) *
        f (Fin.cons (gridNode (a 0) (b 0) (N 0) q.1)
          (tensorGridNode (Fin.tail a) (Fin.tail b) (Fin.tail N) q.2))
    have hterm :
        (∑ j ∈ stencilIndices p (N 0), compositeBSplineWeight p (N 0) j *
            (gStep * ∑ idx' ∈ tensorStencilIndices p (Fin.tail N),
              (∏ d : Fin k, compositeBSplineWeight p (Fin.tail N d) (idx' d)) *
                f (Fin.cons (gridNode (a 0) (b 0) (N 0) j)
                  (tensorGridNode (Fin.tail a) (Fin.tail b) (Fin.tail N) idx')))) =
          gStep * ∑ q ∈ stencilIndices p (N 0) ×ˢ tensorStencilIndices p (Fin.tail N), term q := by
      rw [Finset.mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun idx' _ ↦ by dsimp only [term]; ring
    have hprod_step : gridStep (a 0) (b 0) (N 0) * gStep =
        ∏ d : Fin (k + 1), gridStep (a d) (b d) (N d) := by rw [Fin.prod_univ_succ]; rfl
    rw [show (∏ d : Fin k, gridStep (Fin.tail a d) (Fin.tail b d) (Fin.tail N d)) = gStep from rfl,
      hterm, ← mul_assoc, hprod_step]
    congr 1
    refine Finset.sum_bij (fun q _ ↦ Fin.cons q.1 q.2)
      (fun _ hq ↦ by rw [Finset.mem_product, mem_tensorStencilIndices] at hq
                     rw [mem_tensorStencilIndices]; exact Fin.forall_fin_succ.mpr ⟨hq.1, hq.2⟩)
      (fun _ _ _ _ heq ↦ Prod.ext (congr_fun heq 0) (congr_arg Fin.tail heq))
      (fun idx hidx ↦ by rw [mem_tensorStencilIndices, Fin.forall_fin_succ] at hidx
                         exact ⟨(idx 0, Fin.tail idx), Finset.mem_product.mpr ⟨hidx.1,
                           (mem_tensorStencilIndices p (Fin.tail N) (Fin.tail idx)).mpr hidx.2⟩,
                           Fin.cons_self_tail idx⟩)
      (fun q _ ↦ by dsimp only [term]; congr 1
                    · rw [Fin.prod_univ_succ]; rfl
                    · congr 1; ext d; exact Fin.cases rfl (fun _ ↦ rfl) d)

/-- Vanishing of `tensorCompositeBSplineRule` on the zero function. -/
theorem tensorCompositeBSplineRule_zero (p : ℕ) {k : ℕ} (a b : Fin k → ℝ) (N : Fin k → ℕ) :
    tensorCompositeBSplineRule p 0 a b N = 0 := by rw [tensorCompositeBSplineRule_eq_sum]; simp

/-- Additivity of `tensorCompositeBSplineRule`. -/
theorem tensorCompositeBSplineRule_add (p : ℕ) {k : ℕ} (f g : (Fin k → ℝ) → ℝ)
    (a b : Fin k → ℝ) (N : Fin k → ℕ) :
    tensorCompositeBSplineRule p (fun x ↦ f x + g x) a b N =
      tensorCompositeBSplineRule p f a b N + tensorCompositeBSplineRule p g a b N := by
  simp_rw [tensorCompositeBSplineRule_eq_sum, mul_add, Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of `tensorCompositeBSplineRule`. -/
theorem tensorCompositeBSplineRule_smul (p : ℕ) {k : ℕ} (c : ℝ) (f : (Fin k → ℝ) → ℝ)
    (a b : Fin k → ℝ) (N : Fin k → ℕ) :
    tensorCompositeBSplineRule p (fun x ↦ c * f x) a b N =
      c * tensorCompositeBSplineRule p f a b N := by
  simp_rw [tensorCompositeBSplineRule_eq_sum]
  have hpull : (∑ idx ∈ tensorStencilIndices p N,
      (∏ d : Fin k, compositeBSplineWeight p (N d) (idx d)) *
        (c * f (tensorGridNode a b N idx))) = c * ∑ idx ∈ tensorStencilIndices p N,
      (∏ d : Fin k, compositeBSplineWeight p (N d) (idx d)) * f (tensorGridNode a b N idx) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull]; ring

/-- Negation linearity of `tensorCompositeBSplineRule`. -/
theorem tensorCompositeBSplineRule_neg (p : ℕ) {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (a b : Fin k → ℝ) (N : Fin k → ℕ) :
    tensorCompositeBSplineRule p (fun x ↦ -f x) a b N = -tensorCompositeBSplineRule p f a b N := by
  have h : (fun x ↦ -f x) = (fun x ↦ (-1 : ℝ) * f x) := funext fun x ↦ by ring
  rw [h, tensorCompositeBSplineRule_smul]; ring

/-- Subtraction linearity of `tensorCompositeBSplineRule`. -/
theorem tensorCompositeBSplineRule_sub (p : ℕ) {k : ℕ} (f g : (Fin k → ℝ) → ℝ)
    (a b : Fin k → ℝ) (N : Fin k → ℕ) :
    tensorCompositeBSplineRule p (fun x ↦ f x - g x) a b N =
      tensorCompositeBSplineRule p f a b N - tensorCompositeBSplineRule p g a b N := by
  have h : (fun x ↦ f x - g x) = (fun x ↦ f x + -g x) := funext fun x ↦ sub_eq_add_neg _ _
  rw [h, tensorCompositeBSplineRule_add, tensorCompositeBSplineRule_neg, sub_eq_add_neg]

/-- Finite-sum linearity of `tensorCompositeBSplineRule`. -/
theorem tensorCompositeBSplineRule_sum (p : ℕ) {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin k → ℝ) → ℝ) (a b : Fin k → ℝ) (N : Fin k → ℕ) :
    tensorCompositeBSplineRule p (fun x ↦ ∑ i ∈ s, f i x) a b N =
      ∑ i ∈ s, tensorCompositeBSplineRule p (f i) a b N := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact tensorCompositeBSplineRule_zero p a b N
  | @insert j s hj ih => simp_rw [Finset.sum_insert hj]; rw [tensorCompositeBSplineRule_add, ih]

/-- Exact factorization of `tensorCompositeBSplineRule` on separable tensor-product functions
`x ↦ ∏ d, g d (x d)`. -/
theorem tensorCompositeBSplineRule_prod (p : ℕ) :
    ∀ {k : ℕ} (g : Fin k → ℝ → ℝ) (a b : Fin k → ℝ) (N : Fin k → ℕ),
      tensorCompositeBSplineRule p (fun x ↦ ∏ d, g d (x d)) a b N =
        ∏ d, compositeBSplineRule p (g d) (a d) (b d) (N d)
  | 0, _g, _a, _b, _N => by
    rw [tensorCompositeBSplineRule_zero_dim, Finset.univ_eq_empty, Finset.prod_empty,
      Finset.prod_empty]
  | k + 1, g, a, b, N => by
    rw [tensorCompositeBSplineRule_succ, Fin.prod_univ_succ]
    have hfun : (fun t ↦ tensorCompositeBSplineRule p
        (fun y ↦ ∏ d : Fin (k + 1), g d (Fin.cons t y d)) (Fin.tail a) (Fin.tail b) (Fin.tail N)) =
        fun t ↦ (∏ d : Fin k,
          compositeBSplineRule p (g d.succ) (a d.succ) (b d.succ) (N d.succ)) * g 0 t := by
      ext t
      have hsep : (fun y ↦ ∏ d : Fin (k + 1), g d (Fin.cons t y d)) =
          fun y ↦ g 0 t * ∏ d : Fin k, g d.succ (y d) := by ext y; rw [Fin.prod_univ_succ]; rfl
      rw [hsep, tensorCompositeBSplineRule_smul,
        tensorCompositeBSplineRule_prod p (fun d ↦ g d.succ) (Fin.tail a) (Fin.tail b) (Fin.tail N)]
      rw [mul_comm]; rfl
    rw [hfun, compositeBSplineRule_smul, mul_comm]

/-- Exactness of `tensorCompositeBSplineRule` on constant functions whenever `∀ d, 0 < N d`. -/
theorem tensorCompositeBSplineRule_const (p : ℕ) {k : ℕ} (c : ℝ) (a b : Fin k → ℝ)
    {N : Fin k → ℕ} (hN : ∀ d, 0 < N d) :
    tensorCompositeBSplineRule p (fun _ ↦ c) a b N = (∏ d : Fin k, (b d - a d)) * c := by
  have h : (fun x : Fin k → ℝ ↦ c) = fun x ↦ c * ∏ d : Fin k, (fun _ _ ↦ (1 : ℝ)) d (x d) := by
    ext x; simp
  rw [h, tensorCompositeBSplineRule_smul, tensorCompositeBSplineRule_prod p (fun _ _ ↦ (1 : ℝ))]
  have h1 : (∏ d : Fin k, compositeBSplineRule p (fun _ ↦ (1 : ℝ)) (a d) (b d) (N d)) =
      ∏ d : Fin k, (b d - a d) := Finset.prod_congr rfl fun d _ ↦ by
    rw [compositeBSplineRule_const p 1 (a d) (b d) (hN d), mul_one]
  rw [h1, mul_comm]

/-- Fubini factorization of the Lebesgue integral of a separable function over the coordinate box
`Set.univ.pi fun d ↦ Set.Icc (a d) (b d)`. -/
theorem integral_box_prod {k : ℕ} (a b : Fin k → ℝ) (hab : ∀ d, a d ≤ b d) (g : Fin k → ℝ → ℝ) :
    ∫ x in Set.univ.pi (fun d ↦ Set.Icc (a d) (b d)), (∏ d, g d (x d)) =
      ∏ d, ∫ t in (a d)..(b d), g d t := by
  let B : Set (Fin k → ℝ) := Set.univ.pi fun d ↦ Set.Icc (a d) (b d)
  have hind : B.indicator (fun x ↦ ∏ d, g d (x d)) =
      fun x ↦ ∏ d, (Set.Icc (a d) (b d)).indicator (g d) (x d) := by
    ext x; by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun d _ ↦
        (Set.indicator_of_mem (hx d (Set.mem_univ d)) (g d)).symm
    · rw [Set.indicator_of_notMem hx]
      have hex : ∃ d, x d ∉ Set.Icc (a d) (b d) := by
        by_contra hnot; push Not at hnot; exact hx fun d _ ↦ hnot d
      obtain ⟨d₀, hd₀⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ d₀) (Set.indicator_of_notMem hd₀ (g d₀))).symm
  rw [← MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc), hind,
    MeasureTheory.integral_fin_nat_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (hab d)]

/-- Exact box integration of separable polynomial products `x ↦ ∏ d, (P d).eval (x d)` up to
coordinate degree `2 * ⌊p / 2⌋ + 1`. -/
theorem tensorCompositeBSplineRule_box_integral_prod (p : ℕ) {k : ℕ} (P : Fin k → ℝ[X])
    (hP : ∀ d, (P d).natDegree ≤ 2 * (p / 2) + 1) (a b : Fin k → ℝ) (hab : ∀ d, a d ≤ b d)
    {N : Fin k → ℕ} (hN : ∀ d, 0 < N d) :
    tensorCompositeBSplineRule p (fun x ↦ ∏ d, (P d).eval (x d)) a b N =
      ∫ x in Set.univ.pi (fun d ↦ Set.Icc (a d) (b d)), (∏ d, (P d).eval (x d)) := by
  have hprod := tensorCompositeBSplineRule_prod p (fun d t ↦ (P d).eval t) a b N
  have hint := integral_box_prod a b hab (fun d t ↦ (P d).eval t)
  rw [hprod, hint]
  exact Finset.prod_congr rfl fun d _ ↦
    compositeBSplineRule_poly_eq_of_le p (hP d) (a d) (b d) (hN d)

/-- Exact box integration of any multivariate polynomial `P : MvPolynomial (Fin k) ℝ` whose
degree in each coordinate `d` is at most `2 * ⌊p / 2⌋ + 1`. -/
theorem tensorCompositeBSplineRule_mvPoly_eq (p : ℕ) {k : ℕ} (P : MvPolynomial (Fin k) ℝ)
    (hP : ∀ d, P.degreeOf d ≤ 2 * (p / 2) + 1) (a b : Fin k → ℝ) (hab : ∀ d, a d ≤ b d)
    {N : Fin k → ℕ} (hN : ∀ d, 0 < N d) :
    tensorCompositeBSplineRule p (fun x ↦ P.eval x) a b N =
      ∫ x in Set.univ.pi (fun d ↦ Set.Icc (a d) (b d)), P.eval x := by
  let B : Set (Fin k → ℝ) := Set.univ.pi fun d ↦ Set.Icc (a d) (b d)
  have hfun : (fun x : Fin k → ℝ ↦ P.eval x) =
      fun x ↦ ∑ m ∈ P.support, P.coeff m * ∏ d : Fin k, (Polynomial.X ^ m d).eval (x d) := by
    ext x; change P.eval₂ (RingHom.id ℝ) x = _; rw [MvPolynomial.eval₂_eq']
    exact Finset.sum_congr rfl fun m _ ↦ by simp
  have hint : ∀ m ∈ P.support,
      MeasureTheory.IntegrableOn
        (fun x : Fin k → ℝ ↦ P.coeff m * ∏ d : Fin k, (Polynomial.X ^ m d).eval (x d)) B :=
    fun m _ ↦ (continuous_const.mul (continuous_finsetProd _ fun d _ ↦
      (Polynomial.X ^ m d).continuous.comp (continuous_apply d))).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  rw [hfun, tensorCompositeBSplineRule_sum, MeasureTheory.integral_finsetSum P.support hint]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [tensorCompositeBSplineRule_smul, MeasureTheory.integral_const_mul]
  congr 1
  exact tensorCompositeBSplineRule_box_integral_prod p (fun d ↦ Polynomial.X ^ m d)
    (fun d ↦ (Polynomial.natDegree_X_pow_le (m d)).trans
      ((MvPolynomial.monomial_le_degreeOf d hm).trans (hP d))) a b hab hN

/-- Exact box integration of any multivariate polynomial `P : MvPolynomial (Fin k) ℝ` of total
degree at most `2 * ⌊p / 2⌋ + 1`. -/
theorem tensorCompositeBSplineRule_mvPoly_eq_of_totalDegree (p : ℕ) {k : ℕ}
    (P : MvPolynomial (Fin k) ℝ) (hP : P.totalDegree ≤ 2 * (p / 2) + 1)
    (a b : Fin k → ℝ) (hab : ∀ d, a d ≤ b d) {N : Fin k → ℕ} (hN : ∀ d, 0 < N d) :
    tensorCompositeBSplineRule p (fun x ↦ P.eval x) a b N =
      ∫ x in Set.univ.pi (fun d ↦ Set.Icc (a d) (b d)), P.eval x :=
  tensorCompositeBSplineRule_mvPoly_eq p P (fun d ↦ (P.degreeOf_le_totalDegree d).trans hP)
    a b hab hN

end Papers.arxiv_2405_11469
