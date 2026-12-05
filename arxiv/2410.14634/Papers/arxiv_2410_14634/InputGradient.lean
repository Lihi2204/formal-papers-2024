module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Nagar, Girish Varma, "Parallel
   Backpropagation for Inverse of a Convolution with Application to Normalizing Flows",
   arXiv:2410.14634 (v1), https://arxiv.org/abs/2410.14634. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14634.ConvOperator
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Data.Matrix.Mul

/-!
# Input Gradients and Chain Rule for Inverse 2D Convolution

Formalizes the Fréchet derivative of `invConv2D`, the coordinate Jacobian entries `dxDy`,
repaired Theorem 1 (`the:dx_dy`), matrix-inverse entry identification, and the backpropagation
chain rule for input gradients (Eq. (2)) from Section 3.1 and Supplementary Section 5.1 of
Nagar and Varma (`arXiv:2410.14634v1`).

## Main declarations

* `Papers.arxiv_2410_14634.hasFDerivAt_invConv2D_input`,
  `Papers.arxiv_2410_14634.fderiv_invConv2D_input`: Fréchet differentiability of `invConv2D W`
  with constant continuous linear derivative `(convCLE W).symm.toContinuousLinearMap`.
* `Papers.arxiv_2410_14634.dxDy`: coordinate partial derivative
  $\partial x_q / \partial y_p$ defined via `fderiv ℝ (invConv2D W) y (Pi.single p 1) q`.
* `Papers.arxiv_2410_14634.dxDy_of_not_pixelLE`, `Papers.arxiv_2410_14634.dxDy_self`,
  `Papers.arxiv_2410_14634.dxDy_self_eq_one_sub_sum`,
  `Papers.arxiv_2410_14634.dxDy_of_pixelLt`,
  `Papers.arxiv_2410_14634.dxDy_of_pixelLt_filtered`,
  `Papers.arxiv_2410_14634.dxDy_eq_cases`, `Papers.arxiv_2410_14634.dxDy_origin`:
  repaired piecewise characterization and recurrence of `dxDy`.
* `Papers.arxiv_2410_14634.dxDy_eq_convMatrix_inv`: identification of `dxDy W y p q` with
  `(convMatrix m k W)⁻¹ (finProdFinEquiv q) (finProdFinEquiv p)`.
* `Papers.arxiv_2410_14634.hasFDerivAt_comp_invConv2D_input`,
  `Papers.arxiv_2410_14634.inputLossGrad_eq_sum_dxDy`,
  `Papers.arxiv_2410_14634.inputLossGrad_eq_sum_pixelLE`: chain rule for loss gradients with
  respect to the inverse-convolution input `y`.

## Source correspondence

* `sections/3_inv_bpp.tex` (Section 3.1, Eq. `\ref{eqn:conv}`, Eq. (2), Theorem `\ref{the:dx_dy}`)
  and `supplement.tex` (Section `\ref{sec:proofs}`, Theorem 1), in `arXiv:2410.14634v1`.

## Formalization Notes

* In `sections/3_inv_bpp.tex` line 68 (and `supplement.tex` line 151, Eq. (9)), the vanishing
  branch of Theorem `\ref{the:dx_dy}` prints `q ≰ p` instead of `p ≰ q`.
* In `sections/3_inv_bpp.tex` line 69 (and `supplement.tex` line 152, Eq. (9)), the recursive
  branch prints `-\sum_{r \in \Delta(p)} W_{(k,k)-r} \partial x_{p-r'}/\partial y_p` instead of
  the sum over `r \in \Delta(q)` derived at `supplement.tex` line 196 (Eq. (12)).
* In `supplement.tex` line 162, the base case states `\partial x_q / \partial y_{(1,1)} = 0` for
  `q ≠ (1,1)`, whereas it is `\partial x_{(1,1)} / \partial y_p = 0` for `p ≠ (1,1)` that holds
  in general.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_14634

/-! ### 1. Fréchet Derivative of Inverse Convolution -/

/-- The inverse convolution operator `invConv2D W` is Fréchet differentiable at every input `y`
with derivative `(convCLE W).symm.toContinuousLinearMap`. -/
theorem hasFDerivAt_invConv2D_input {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ) :
    HasFDerivAt (invConv2D W) (convCLE W).symm.toContinuousLinearMap y := by
  have hfun :
      ((convCLE W).symm.toContinuousLinearMap :
          ((Fin m × Fin m) → ℝ) → ((Fin m × Fin m) → ℝ)) =
        invConv2D W := by
    funext y'
    exact convCLE_symm_apply W y'
  rw [← hfun]
  exact (convCLE W).symm.toContinuousLinearMap.hasFDerivAt

/-- The Fréchet derivative of `invConv2D W` at any input `y` equals
`(convCLE W).symm.toContinuousLinearMap`. -/
theorem fderiv_invConv2D_input {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ) :
    fderiv ℝ (invConv2D W) y = (convCLE W).symm.toContinuousLinearMap :=
  (hasFDerivAt_invConv2D_input W y).fderiv

/-! ### 2. Coordinate Partial Derivatives and Forward-Substitution Recurrence -/

/-- Coordinate partial derivative $\partial x_q / \partial y_p$ of `x = invConv2D W y` at
output pixel `q` with respect to input pixel `p`. -/
noncomputable def dxDy {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) (p q : Fin m × Fin m) : ℝ :=
  fderiv ℝ (invConv2D W) y (Pi.single p 1) q

/-- Definitional unfolding of `dxDy` in terms of `fderiv ℝ (invConv2D W) y`. -/
theorem dxDy_def {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) (p q : Fin m × Fin m) :
    dxDy W y p q = fderiv ℝ (invConv2D W) y (Pi.single p 1) q := by
  unfold dxDy; rfl

/-- Because `invConv2D W` is linear in `y`, `dxDy W y p q` equals `invConv2D W (Pi.single p 1) q`
and is independent of the evaluation point `y`. -/
theorem dxDy_eq_invConv2D_single {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) (p q : Fin m × Fin m) :
    dxDy W y p q = invConv2D W (Pi.single p 1) q := by
  rw [dxDy_def, fderiv_invConv2D_input]
  exact congrFun (convCLE_symm_apply W (Pi.single p 1)) q

/-- Independence of `dxDy` from the evaluation input `y`. -/
theorem dxDy_indep_input {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y₁ y₂ : (Fin m × Fin m) → ℝ) (p q : Fin m × Fin m) :
    dxDy W y₁ p q = dxDy W y₂ p q := by
  rw [dxDy_eq_invConv2D_single, dxDy_eq_invConv2D_single]

/-- Differentiating the defining causal convolution equation `conv2D W x = y` with respect to
`y_p` yields `conv2D W (dxDy W y p) q = if q = p then 1 else 0`. -/
theorem conv2D_dxDy {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) (p q : Fin m × Fin m) :
    conv2D W (dxDy W y p) q = if q = p then 1 else 0 := by
  have hfun : dxDy W y p = invConv2D W (Pi.single p 1) :=
    funext fun r ↦ dxDy_eq_invConv2D_single W y p r
  rw [hfun]
  have hconv := congrFun (conv2D_invConv2D W (Pi.single p (1 : ℝ))) q
  rw [hconv, Pi.single_apply]

/-- Fundamental forward-substitution recurrence satisfied by `dxDy W y p q`:
`dxDy W y p q = (if q = p then 1 else 0) - ∑ r ∈ causalWindow m k q, W (...) * dxDy W y p r`. -/
theorem dxDy_eq_recurrence {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) (p q : Fin m × Fin m) :
    dxDy W y p q = (if q = p then 1 else 0) -
      ∑ r ∈ causalWindow m k q,
        W (kernelCoord k q r).1 (kernelCoord k q r).2 * dxDy W y p r := by
  have h := conv2D_dxDy W y p q
  rw [conv2D_def] at h
  exact eq_sub_of_add_eq h

/-! ### 3. Repaired Piecewise Characterization of `dxDy` -/

private lemma pixelLE_of_pixelLt {m : ℕ} {p q : Fin m × Fin m} (h : pixelLt p q) :
    pixelLE p q := by
  rw [pixelLt_iff] at h
  exact (pixelLE_iff p q).mpr h.1

private lemma ne_of_pixelLt {m : ℕ} {p q : Fin m × Fin m} (h : pixelLt p q) : p ≠ q := by
  rw [pixelLt_iff] at h
  exact h.2

private theorem dxDy_of_not_pixelLE_aux {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) (p : Fin m × Fin m) :
    ∀ d : ℕ, ∀ q : Fin m × Fin m, q.1.val + q.2.val = d → ¬ pixelLE p q →
      dxDy W y p q = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro q hq hnot
    have hne : q ≠ p := fun hqp ↦ hnot (hqp ▸ pixelLE_refl p)
    rw [dxDy_eq_recurrence]
    simp only [hne, ↓reduceIte, zero_sub]
    have hsum :
        ∑ r ∈ causalWindow m k q,
          W (kernelCoord k q r).1 (kernelCoord k q r).2 * dxDy W y p r = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_le : pixelLE r q := pixelLE_of_pixelLt (pixelLt_of_mem_causalWindow hr)
      have hr_not : ¬ pixelLE p r := fun hpr ↦ hnot (pixelLE_trans hpr hr_le)
      have hr_lt : r.1.val + r.2.val < d := hq ▸ antiDiag_lt_of_mem_causalWindow hr
      rw [ih (r.1.val + r.2.val) hr_lt r rfl hr_not, mul_zero]
    rw [hsum, neg_zero]

/-- Whenever `p` does not precede `q` in the pixel partial order (`¬ pixelLE p q`), the output
pixel `x_q` does not depend on `y_p` and `dxDy W y p q = 0`. -/
theorem dxDy_of_not_pixelLE {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) {p q : Fin m × Fin m} (hpq : ¬ pixelLE p q) :
    dxDy W y p q = 0 :=
  dxDy_of_not_pixelLE_aux W y p _ q rfl hpq

/-- Two distinct pixels on the same anti-diagonal are incomparable in `pixelLE`, so their cross
partial derivative vanishes. -/
theorem dxDy_of_same_antiDiag_ne {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) {p q : Fin m × Fin m}
    (hdiag : p.1.val + p.2.val = q.1.val + q.2.val) (hne : p ≠ q) :
    dxDy W y p q = 0 := by
  apply dxDy_of_not_pixelLE
  intro hle
  have hlt : pixelLt p q := (pixelLt_iff p q).mpr ⟨(pixelLE_iff p q).mp hle, hne⟩
  exact Nat.lt_irrefl _ (hdiag ▸ antiDiag_lt_of_pixelLt hlt)

/-- Diagonal recurrence identity: `dxDy W y p p` equals `1` minus the causal-window sum over
`r ∈ causalWindow m k p`. -/
theorem dxDy_self_eq_one_sub_sum {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) (p : Fin m × Fin m) :
    dxDy W y p p = 1 -
      ∑ r ∈ causalWindow m k p,
        W (kernelCoord k p r).1 (kernelCoord k p r).2 * dxDy W y p r := by
  rw [dxDy_eq_recurrence]
  simp only [↓reduceIte]

/-- Every diagonal partial derivative `dxDy W y p p` equals `1`, because every pixel `r` in
`causalWindow m k p` strictly precedes `p` and thus satisfies `dxDy W y p r = 0`. -/
theorem dxDy_self {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) (p : Fin m × Fin m) :
    dxDy W y p p = 1 := by
  rw [dxDy_self_eq_one_sub_sum]
  have hsum :
      ∑ r ∈ causalWindow m k p,
        W (kernelCoord k p r).1 (kernelCoord k p r).2 * dxDy W y p r = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_lt := pixelLt_of_mem_causalWindow hr
    have hr_not : ¬ pixelLE p r := fun hpr ↦
      (ne_of_pixelLt hr_lt) (pixelLE_antisymm (pixelLE_of_pixelLt hr_lt) hpr)
    rw [dxDy_of_not_pixelLE W y hr_not, mul_zero]
  rw [hsum, sub_zero]

/-- Strictly causal recursive case: when `pixelLt p q`, `dxDy W y p q` equals the negated sum
over `r ∈ causalWindow m k q` of
`W (kernelCoord k q r).1 (kernelCoord k q r).2 * dxDy W y p r`. -/
theorem dxDy_of_pixelLt {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) {p q : Fin m × Fin m} (hpq : pixelLt p q) :
    dxDy W y p q =
      - ∑ r ∈ causalWindow m k q,
        W (kernelCoord k q r).1 (kernelCoord k q r).2 * dxDy W y p r := by
  have hne : q ≠ p := (ne_of_pixelLt hpq).symm
  rw [dxDy_eq_recurrence]
  simp only [hne, ↓reduceIte, zero_sub]

/-- Filtered recursive form for `pixelLt p q`: only causal neighbors `r ∈ causalWindow m k q`
with `pixelLE p r` (each lying on a strictly earlier anti-diagonal) can contribute nonzero
summands. -/
theorem dxDy_of_pixelLt_filtered {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) {p q : Fin m × Fin m} (hpq : pixelLt p q) :
    dxDy W y p q =
      - ∑ r ∈ (causalWindow m k q).filter (pixelLE p),
        W (kernelCoord k q r).1 (kernelCoord k q r).2 * dxDy W y p r := by
  rw [dxDy_of_pixelLt W y hpq]
  congr 1
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hr_not ↦ ?_
  rw [Finset.mem_filter] at hr_not
  have hr_not_le : ¬ pixelLE p r := fun hpr ↦ hr_not ⟨hr, hpr⟩
  rw [dxDy_of_not_pixelLE W y hr_not_le, mul_zero]

/-- Unified three-branch piecewise formula for `dxDy W y p q`. -/
theorem dxDy_eq_cases {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) (p q : Fin m × Fin m) :
    dxDy W y p q =
      if p = q then 1
      else if ¬ pixelLE p q then 0
      else - ∑ r ∈ causalWindow m k q,
        W (kernelCoord k q r).1 (kernelCoord k q r).2 * dxDy W y p r := by
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, dxDy_self]
  · simp only [hpq, ↓reduceIte]
    by_cases hle : pixelLE p q
    · simp only [hle, not_true_eq_false, ↓reduceIte]
      have hlt : pixelLt p q := (pixelLt_iff p q).mpr ⟨(pixelLE_iff p q).mp hle, hpq⟩
      exact dxDy_of_pixelLt W y hlt
    · simp only [hle, not_false_eq_true, ↓reduceIte]
      exact dxDy_of_not_pixelLE W y hle

/-- Base case at the top-left corner `(0, 0)`: `dxDy W y (0, 0) (0, 0) = 1`. -/
theorem dxDy_origin {m k : ℕ} [NeZero m] [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ) :
    dxDy W y (0, 0) (0, 0) = 1 :=
  dxDy_self W y (0, 0)

/-- At output pixel `(0, 0)`, every input pixel `p ≠ (0, 0)` has vanishing partial derivative
`dxDy W y p (0, 0) = 0`. -/
theorem dxDy_at_origin_of_ne {m k : ℕ} [NeZero m] [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    {p : Fin m × Fin m} (hp : p ≠ (0, 0)) :
    dxDy W y p (0, 0) = 0 := by
  apply dxDy_of_not_pixelLE
  intro hle
  rw [pixelLE_iff] at hle
  apply hp
  ext
  · exact Nat.le_zero.mp (by simpa using hle.1)
  · exact Nat.le_zero.mp (by simpa using hle.2)

/-! ### 4. Matrix-Inverse Identification and Input Gradient Chain Rule -/

/-- The coordinate partial derivative `dxDy W y p q` equals the `(q, p)` entry of the inverse
convolution matrix `(convMatrix m k W)⁻¹` under row-major indexing `finProdFinEquiv`. -/
theorem dxDy_eq_convMatrix_inv {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) (p q : Fin m × Fin m) :
    dxDy W y p q = (convMatrix m k W)⁻¹ (finProdFinEquiv q) (finProdFinEquiv p) := by
  rw [dxDy_eq_invConv2D_single, invConv2D_eq_inv_mulVec]
  have hcomp :
      ((Pi.single p (1 : ℝ)) ∘ finProdFinEquiv.symm) =
        Pi.single (finProdFinEquiv p) (1 : ℝ) := by
    funext j
    simp only [Function.comp_apply, Pi.single_apply, finProdFinEquiv.symm_apply_eq]
  rw [hcomp, Matrix.mulVec_single_one, Matrix.col_apply]

/-- Whenever `q` precedes `p` strictly in row-major order, `dxDy W y p q = 0`. -/
theorem dxDy_eq_zero_of_rowMajor_lt {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) {p q : Fin m × Fin m}
    (hqp : finProdFinEquiv q < finProdFinEquiv p) :
    dxDy W y p q = 0 := by
  rw [dxDy_eq_convMatrix_inv]
  exact (convMatrix_inv_isUnitLowerTriangular m k W).1 hqp

/-- Chain rule for composing a differentiable scalar loss `L` with `invConv2D W`: if `L` has
Fréchet derivative `dL` at `invConv2D W y`, then `y' ↦ L (invConv2D W y')` has Fréchet
derivative `dL.comp (convCLE W).symm.toContinuousLinearMap` at `y`. -/
theorem hasFDerivAt_comp_invConv2D_input {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    {L : ((Fin m × Fin m) → ℝ) → ℝ} {dL : ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt L dL (invConv2D W y)) :
    HasFDerivAt (fun y' ↦ L (invConv2D W y'))
      (dL.comp (convCLE W).symm.toContinuousLinearMap) y :=
  HasFDerivAt.comp y hL (hasFDerivAt_invConv2D_input W y)

/-- Fréchet derivative of `y' ↦ L (invConv2D W y')` at `y` under `HasFDerivAt L dL`. -/
theorem fderiv_comp_invConv2D_input {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    {L : ((Fin m × Fin m) → ℝ) → ℝ} {dL : ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt L dL (invConv2D W y)) :
    fderiv ℝ (fun y' ↦ L (invConv2D W y')) y =
      dL.comp (convCLE W).symm.toContinuousLinearMap :=
  (hasFDerivAt_comp_invConv2D_input W y hL).fderiv

/-- Chain rule for input loss gradients: for each pixel `p`, the partial derivative of
`y' ↦ L (invConv2D W y')` with respect to `y_p` equals
`∑ q, dL (Pi.single q 1) * dxDy W y p q`. -/
theorem inputLossGrad_eq_sum_dxDy {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    {L : ((Fin m × Fin m) → ℝ) → ℝ} {dL : ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt L dL (invConv2D W y)) (p : Fin m × Fin m) :
    fderiv ℝ (fun y' ↦ L (invConv2D W y')) y (Pi.single p 1) =
      ∑ q : Fin m × Fin m, dL (Pi.single q 1) * dxDy W y p q := by
  rw [fderiv_comp_invConv2D_input W y hL, ContinuousLinearMap.comp_apply]
  have hvec :
      (convCLE W).symm.toContinuousLinearMap (Pi.single p 1) =
        ∑ q : Fin m × Fin m,
          dxDy W y p q • Pi.single (M := fun _ ↦ ℝ) q (1 : ℝ) := by
    conv_lhs =>
      rw [pi_eq_sum_univ' ((convCLE W).symm.toContinuousLinearMap (Pi.single p 1))]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1
    rw [← fderiv_invConv2D_input W y, ← dxDy_def]
  rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Restricted chain rule for input loss gradients: because `dxDy W y p q = 0` when
`¬ pixelLE p q`, the sum over all pixels `q` restricts to `{q | pixelLE p q}`. -/
theorem inputLossGrad_eq_sum_pixelLE {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    {L : ((Fin m × Fin m) → ℝ) → ℝ} {dL : ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt L dL (invConv2D W y)) (p : Fin m × Fin m) :
    fderiv ℝ (fun y' ↦ L (invConv2D W y')) y (Pi.single p 1) =
      ∑ q ∈ Finset.univ.filter (pixelLE p), dL (Pi.single q 1) * dxDy W y p q := by
  rw [inputLossGrad_eq_sum_dxDy W y hL p]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq_not ↦ ?_
  rw [Finset.mem_filter] at hq_not
  have hnot : ¬ pixelLE p q := fun hpq ↦ hq_not ⟨Finset.mem_univ q, hpq⟩
  rw [dxDy_of_not_pixelLE W y hnot, mul_zero]

end Papers.arxiv_2410_14634
