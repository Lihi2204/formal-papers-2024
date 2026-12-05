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
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Matrix.Normed

/-!
# Kernel Weight Gradients and Chain Rule for Inverse 2D Convolution

Formalizes Fréchet differentiability of `W ↦ invConv2D W y` with respect to the convolution
kernel `W`, the coordinate partial derivatives `dxDW`, the repaired Theorem 2 (`eq:dx_dw`),
support characterization, and the backpropagation chain rule for weight gradients (Eqs. (3)–(4))
from Section 3.2 and Supplementary Section 5.2 of Nagar and Varma (`arXiv:2410.14634v1`).

## Main declarations

* `invConv2DKernelFDeriv`, `invConv2DKernelFDeriv_apply_eq`, `invConv2DKernelFDeriv_origin`,
  `hasFDerivAt_invConv2D_kernel`, `fderiv_invConv2D_kernel`,
  `differentiable_invConv2D_kernel`, `conv2D_invConv2DKernelFDeriv`: explicit anti-diagonal
  recursive Fréchet derivative of `W' ↦ invConv2D W' y`.
* `dxDW`, `dxDW_def`, `dxDW_eq_invConv2DKernelFDeriv`, `invConv2DKernelFDeriv_eq_sum_dxDW`,
  `conv2D_dxDW`, `dxDW_eq_recurrence`: coordinate partial derivatives
  $\partial x_q / \partial W_a$ and differentiated convolution recurrence.
* `dxDW_of_last`, `dxDW_of_lt_offset`, `dxDW_origin`, `dxDW_of_ge_offset`,
  `dxDW_of_ge_offset_filtered`, `dxDW_eq_cases`, `dxDW_at_offset`: repaired Theorem 2
  piecewise characterization, vanishing locus, and base-case evaluation.
* `hasFDerivAt_comp_invConv2D_kernel`, `fderiv_comp_invConv2D_kernel`,
  `fderiv_comp_invConv2D_kernel_apply`, `weightLossGrad_eq_sum_dxDW`, `weightLossGrad_of_last`,
  `weightLossGrad_eq_sum_ge_offset`: chain rule for scalar loss gradients wrt kernel `W`.

## Source correspondence

* `sections/3_inv_bpp.tex` (Section 3.2, Eqs. `\ref{eq:dl_dw}`, `\ref{eq-dw}`, Theorem
  `\ref{eq:dx_dw}`) and `supplement.tex` (Section `\ref{sec:proofs}`, Theorem 2, Eqs.
  `\ref{eqn:xq_wa}`, `\ref{eqn:xq_wa_next}`, `\ref{eqn:last}`), in `arXiv:2410.14634v1`.

## Formalization Notes

* In `sections/3_inv_bpp.tex` (line 126, Theorem `\ref{eq:dx_dw}`) and `supplement.tex`
  (line 236, Theorem 2), the vanishing branch prints `q ≤ a` instead of the true offset
  condition `q.1 < k - 1 - a.1 ∨ q.2 < k - 1 - a.2` (0-based indexing, together with
  `a = (lastFin k, lastFin k)` where the normalized bottom-right weight `W_{(k,k)} = 1` gives
  zero derivative).
* In `supplement.tex` (line 289), the direct-contribution pixel index simplifies to `q - a`
  instead of `q - (k, k) + a` (0-based `(q.1 - (k - 1 - a.1), q.2 - (k - 1 - a.2))`).
* In `sections/3_inv_bpp.tex` (line 127, Theorem `\ref{eq:dx_dw}`) and `supplement.tex`
  (line 237, Theorem 2), the recursive branch restricts the sum to `q' ∈ Δ q(a)` with
  `W_{q' - a} · ∂ x_{q - q'} / ∂ W_a - x_{q - a}` rather than summing over the full causal
  window `r ∈ Δ(q)` with `W_{(k,k) - q + r} · ∂ x_r / ∂ W_a` (as in Supplementary Eqs.
  `\ref{eqn:xq_wa_next}` and `\ref{eqn:last}`) and subtracting `x_{q - (k,k) + a}`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_14634

/-! ### 1. Fréchet Derivative of Inverse Convolution with Respect to Kernel Weights -/

private def kernelEntryCLM {k : ℕ} (c : Fin k × Fin k) :
    Matrix (Fin k) (Fin k) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ ↦ ℝ) c.2).comp
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ ↦ Fin k → ℝ) c.1)

private noncomputable def invConv2DKernelCoordCLMAux {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ) (d : ℕ)
    (q : Fin m × Fin m) : Matrix (Fin k) (Fin k) ℝ →L[ℝ] ℝ :=
  - ∑ r ∈ causalWindow m k q,
      if _h : r.1.val + r.2.val < d then
        invConv2D W y r • kernelEntryCLM (kernelCoord k q r) +
          W (kernelCoord k q r).1 (kernelCoord k q r).2 •
            invConv2DKernelCoordCLMAux W y (r.1.val + r.2.val) r
      else 0
termination_by d

private noncomputable def invConv2DKernelCoordCLM {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    (q : Fin m × Fin m) : Matrix (Fin k) (Fin k) ℝ →L[ℝ] ℝ :=
  invConv2DKernelCoordCLMAux W y (q.1.val + q.2.val + 1) q

private theorem invConv2DKernelCoordCLM_eq {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ) (q : Fin m × Fin m) :
    invConv2DKernelCoordCLM W y q =
      - ∑ r ∈ causalWindow m k q,
          (invConv2D W y r • kernelEntryCLM (kernelCoord k q r) +
            W (kernelCoord k q r).1 (kernelCoord k q r).2 •
              invConv2DKernelCoordCLM W y r) := by
  unfold invConv2DKernelCoordCLM
  conv_lhs => rw [invConv2DKernelCoordCLMAux]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [dite_eq_left (Nat.lt_succ_of_lt (antiDiag_lt_of_mem_causalWindow hr))]
  congr 2
  rw [invConv2DKernelCoordCLMAux, invConv2DKernelCoordCLMAux]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_lt := antiDiag_lt_of_mem_causalWindow hs
  rw [dite_eq_left hs_lt, dite_eq_left (Nat.lt_succ_of_lt hs_lt)]

/-- Explicit Fréchet derivative of `W' ↦ invConv2D W' y` at kernel `W`, defined coordinatewise
via anti-diagonal forward substitution. -/
noncomputable def invConv2DKernelFDeriv {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ) :
    Matrix (Fin k) (Fin k) ℝ →L[ℝ] ((Fin m × Fin m) → ℝ) :=
  ContinuousLinearMap.pi (invConv2DKernelCoordCLM W y)

/-- Recursive directional derivative identity for `invConv2DKernelFDeriv`: differentiating
`x = invConv2D W y` at pixel `q` in direction `dW` gives the negated causal-window sum of
`dW (kernelCoord k q r) * invConv2D W y r + W (kernelCoord k q r) * d(x_r)`. -/
theorem invConv2DKernelFDeriv_apply_eq {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    (dW : Matrix (Fin k) (Fin k) ℝ) (q : Fin m × Fin m) :
    invConv2DKernelFDeriv W y dW q =
      - ∑ r ∈ causalWindow m k q,
          (dW (kernelCoord k q r).1 (kernelCoord k q r).2 * invConv2D W y r +
            W (kernelCoord k q r).1 (kernelCoord k q r).2 *
              invConv2DKernelFDeriv W y dW r) := by
  change invConv2DKernelCoordCLM W y q dW = _
  rw [invConv2DKernelCoordCLM_eq]
  simp only [neg_apply, sum_apply, add_apply, smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hpi : invConv2DKernelFDeriv W y dW r = invConv2DKernelCoordCLM W y r dW := rfl
  have hce : kernelEntryCLM (kernelCoord k q r) dW =
      dW (kernelCoord k q r).1 (kernelCoord k q r).2 := rfl
  rw [hpi, hce, mul_comm (invConv2D W y r)]

/-- At the top-left corner `(0, 0)` (when `0 < m`), the kernel Fréchet derivative of
`invConv2D W y` vanishes in every direction `dW`. -/
@[simp]
theorem invConv2DKernelFDeriv_origin {m k : ℕ} [NeZero m] [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    (dW : Matrix (Fin k) (Fin k) ℝ) :
    invConv2DKernelFDeriv W y dW (0, 0) = 0 := by
  rw [invConv2DKernelFDeriv_apply_eq, causalWindow_origin, Finset.sum_empty, neg_zero]

private theorem hasFDerivAt_invConv2D_kernel_coord {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ) :
    ∀ d : ℕ, ∀ q : Fin m × Fin m, q.1.val + q.2.val = d →
      HasFDerivAt (fun W' : Matrix (Fin k) (Fin k) ℝ ↦ invConv2D W' y q)
        (invConv2DKernelCoordCLM W y q) W := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro q hq
    open scoped Matrix.Norms.Elementwise in
    have heq : (fun W' : Matrix (Fin k) (Fin k) ℝ ↦ invConv2D W' y q) = fun W' ↦
        y q - ∑ r ∈ causalWindow m k q,
          W' (kernelCoord k q r).1 (kernelCoord k q r).2 * invConv2D W' y r :=
      funext fun W' ↦ invConv2D_eq W' y q
    rw [heq, invConv2DKernelCoordCLM_eq]
    refine (HasFDerivAt.fun_sum fun r hr ↦ ?_).const_sub (y q)
    have hW := (kernelEntryCLM (kernelCoord k q r)).hasFDerivAt (x := W)
    have hx := ih (r.1.val + r.2.val) (hq ▸ antiDiag_lt_of_mem_causalWindow hr) r rfl
    exact (hW.fun_mul hx).congr_fderiv (add_comm _ _)

/-- For every fixed input image `y`, the map `W' ↦ invConv2D W' y` is Fréchet differentiable
at every kernel `W` with derivative `invConv2DKernelFDeriv W y`. -/
theorem hasFDerivAt_invConv2D_kernel {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ) :
    HasFDerivAt (fun W' ↦ invConv2D W' y) (invConv2DKernelFDeriv W y) W := by
  open scoped Matrix.Norms.Elementwise in
  exact hasFDerivAt_pi'' fun q ↦
    (hasFDerivAt_invConv2D_kernel_coord W y _ q rfl).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- The Fréchet derivative of `W' ↦ invConv2D W' y` at kernel `W` equals
`invConv2DKernelFDeriv W y`. -/
theorem fderiv_invConv2D_kernel {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ) :
    fderiv ℝ (fun W' ↦ invConv2D W' y) W = invConv2DKernelFDeriv W y := by
  open scoped Matrix.Norms.Elementwise in
  exact (hasFDerivAt_invConv2D_kernel W y).fderiv

/-- For every fixed input image `y`, the map `W' ↦ invConv2D W' y` is everywhere Fréchet
differentiable in the kernel `W'`. -/
theorem differentiable_invConv2D_kernel {m k : ℕ} [NeZero k] (y : (Fin m × Fin m) → ℝ) :
    Differentiable ℝ (fun W' : Matrix (Fin k) (Fin k) ℝ ↦ invConv2D W' y) := by
  open scoped Matrix.Norms.Elementwise in
  exact fun W ↦ (hasFDerivAt_invConv2D_kernel W y).differentiableAt

/-- Differentiating `conv2D W (invConv2D W y) = y` with respect to the kernel in direction `dW`
gives `conv2D W (invConv2DKernelFDeriv W y dW) q = - ∑ r ∈ causalWindow m k q, dW (...) * x r`. -/
theorem conv2D_invConv2DKernelFDeriv {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    (dW : Matrix (Fin k) (Fin k) ℝ) (q : Fin m × Fin m) :
    conv2D W (invConv2DKernelFDeriv W y dW) q =
      - ∑ r ∈ causalWindow m k q,
          dW (kernelCoord k q r).1 (kernelCoord k q r).2 * invConv2D W y r := by
  rw [conv2D_def, invConv2DKernelFDeriv_apply_eq, Finset.sum_add_distrib, neg_add, add_assoc]
  simp only [neg_add_cancel, add_zero]

/-! ### 2. Coordinate Partial Derivatives `dxDW` and Differentiated Convolution Identity -/

/-- Coordinate partial derivative $\partial x_q / \partial W_a$ of `x = invConv2D W y` at
output pixel `q` with respect to kernel entry `W a.1 a.2`. -/
noncomputable def dxDW {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) (a : Fin k × Fin k) (q : Fin m × Fin m) : ℝ :=
  fderiv ℝ (fun W' ↦ invConv2D W' y) W (Matrix.single a.1 a.2 1) q

/-- Definitional unfolding of `dxDW` in terms of `fderiv ℝ (fun W' ↦ invConv2D W' y) W`. -/
theorem dxDW_def {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) (a : Fin k × Fin k) (q : Fin m × Fin m) :
    dxDW W y a q =
      fderiv ℝ (fun W' ↦ invConv2D W' y) W (Matrix.single a.1 a.2 1) q := by
  unfold dxDW; rfl

/-- Evaluation of `dxDW` via the explicit Fréchet derivative `invConv2DKernelFDeriv`. -/
theorem dxDW_eq_invConv2DKernelFDeriv {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    (a : Fin k × Fin k) (q : Fin m × Fin m) :
    dxDW W y a q = invConv2DKernelFDeriv W y (Matrix.single a.1 a.2 1) q := by
  rw [dxDW_def, fderiv_invConv2D_kernel]

private lemma matrix_eq_sum_single {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    A = ∑ a : Fin k × Fin k, A a.1 a.2 • Matrix.single a.1 a.2 1 := by
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
  · simp
  · intro a _ hne
    simp [show ¬ (a.1 = i ∧ a.2 = j) from fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)]
  · exact fun h ↦ absurd (Finset.mem_univ (i, j)) h

/-- Expansion of any directional kernel derivative `invConv2DKernelFDeriv W y dW q` in terms
of the coordinate partial derivatives `dxDW W y a q`. -/
theorem invConv2DKernelFDeriv_eq_sum_dxDW {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    (dW : Matrix (Fin k) (Fin k) ℝ) (q : Fin m × Fin m) :
    invConv2DKernelFDeriv W y dW q =
      ∑ a : Fin k × Fin k, dW a.1 a.2 * dxDW W y a q := by
  nth_rw 1 [matrix_eq_sum_single dW]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, dxDW_eq_invConv2DKernelFDeriv]

private lemma single_one_mul_eq_ite {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    (a : Fin k × Fin k) (q r : Fin m × Fin m) :
    Matrix.single a.1 a.2 (1 : ℝ) (kernelCoord k q r).1 (kernelCoord k q r).2 *
        invConv2D W y r =
      if kernelCoord k q r = a then invConv2D W y r else 0 := by
  rw [Matrix.single_apply]
  by_cases h : kernelCoord k q r = a
  · subst h; simp
  · simp [h, show ¬ (a.1 = (kernelCoord k q r).1 ∧ a.2 = (kernelCoord k q r).2) from
      fun ⟨h1, h2⟩ ↦ h (Prod.ext h1.symm h2.symm)]

/-- Differentiating `conv2D W (invConv2D W y) = y` with respect to kernel entry `W a` yields
`conv2D W (dxDW W y a) q = - ∑ r ∈ (causalWindow m k q).filter (fun r ↦ kernelCoord k q r = a),
invConv2D W y r`. -/
theorem conv2D_dxDW {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) (a : Fin k × Fin k) (q : Fin m × Fin m) :
    conv2D W (dxDW W y a) q =
      - ∑ r ∈ (causalWindow m k q).filter (fun r ↦ kernelCoord k q r = a),
          invConv2D W y r := by
  have hfun : dxDW W y a = invConv2DKernelFDeriv W y (Matrix.single a.1 a.2 1) :=
    funext fun r ↦ dxDW_eq_invConv2DKernelFDeriv W y a r
  rw [hfun, conv2D_invConv2DKernelFDeriv]
  congr 1; rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun r _ ↦ single_one_mul_eq_ite W y a q r

/-- Fundamental forward-substitution recurrence for `dxDW`: for every `a : Fin k × Fin k` and
`q : Fin m × Fin m`,
`dxDW W y a q = -(∑ r ∈ (causalWindow m k q).filter (fun r ↦ kernelCoord k q r = a),
invConv2D W y r) - ∑ r ∈ causalWindow m k q, W (kernelCoord k q r) * dxDW W y a r`. -/
theorem dxDW_eq_recurrence {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) (a : Fin k × Fin k) (q : Fin m × Fin m) :
    dxDW W y a q =
      -(∑ r ∈ (causalWindow m k q).filter (fun r ↦ kernelCoord k q r = a),
          invConv2D W y r) -
        ∑ r ∈ causalWindow m k q,
          W (kernelCoord k q r).1 (kernelCoord k q r).2 * dxDW W y a r := by
  have h := conv2D_dxDW W y a q; rw [conv2D_def] at h; exact eq_sub_of_add_eq h

/-! ### 3. Repaired Theorem 2: Vanishing Region, Support, and Piecewise Formula -/

private theorem dxDW_of_last_aux {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) :
    ∀ d : ℕ, ∀ q : Fin m × Fin m, q.1.val + q.2.val = d →
      dxDW W y (lastFin k, lastFin k) q = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro q hq; rw [dxDW_eq_recurrence]
    have hfilt : (causalWindow m k q).filter
        (fun r ↦ kernelCoord k q r = (lastFin k, lastFin k)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ hr ↦ kernelCoord_ne_last_of_mem_causalWindow k hr
    have hsum : ∑ r ∈ causalWindow m k q, W (kernelCoord k q r).1 (kernelCoord k q r).2 *
        dxDW W y (lastFin k, lastFin k) r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [ih (r.1.val + r.2.val) (hq ▸ antiDiag_lt_of_mem_causalWindow hr) r rfl, mul_zero]
    rw [hfilt, Finset.sum_empty, neg_zero, hsum, sub_zero]

/-- Because `conv2D W` normalizes the bottom-right weight `W (lastFin k) (lastFin k)` to `1`,
`invConv2D W y` does not depend on `W (lastFin k, lastFin k)` and its partial derivative
vanishes identically. -/
theorem dxDW_of_last {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) {a : Fin k × Fin k} (ha : a = (lastFin k, lastFin k))
    (q : Fin m × Fin m) :
    dxDW W y a q = 0 := by
  subst ha; exact dxDW_of_last_aux W y _ q rfl

private theorem dxDW_of_lt_offset_aux {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) (a : Fin k × Fin k) :
    ∀ d : ℕ, ∀ q : Fin m × Fin m, q.1.val + q.2.val = d →
      (q.1.val < k - 1 - a.1.val ∨ q.2.val < k - 1 - a.2.val) →
      dxDW W y a q = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro q hq hlt
    rw [dxDW_eq_recurrence]
    have hfilt : (causalWindow m k q).filter (fun r ↦ kernelCoord k q r = a) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun r hr hka ↦ by
        have hmem := (mem_causalWindow_and_kernelCoord_eq_iff k q a r).mp ⟨hr, hka⟩
        omega
    have hsum :
        ∑ r ∈ causalWindow m k q,
          W (kernelCoord k q r).1 (kernelCoord k q r).2 * dxDW W y a r = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_mem := mem_causalWindow_iff.mp hr
      have hr_lt : r.1.val < k - 1 - a.1.val ∨ r.2.val < k - 1 - a.2.val := by
        have := hr_mem.1; have := hr_mem.2.2.1; omega
      rw [ih (r.1.val + r.2.val) (hq ▸ antiDiag_lt_of_mem_causalWindow hr) r rfl hr_lt,
        mul_zero]
    rw [hfilt, Finset.sum_empty, neg_zero, hsum, sub_zero]

/-- Offset vanishing condition for kernel weight derivatives: whenever
`q.1.val < k - 1 - a.1.val ∨ q.2.val < k - 1 - a.2.val`, kernel weight `W_a` cannot influence
output pixel `x_q` through top-left zero-padded causal windows, so `dxDW W y a q = 0`. -/
theorem dxDW_of_lt_offset {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) {a : Fin k × Fin k} {q : Fin m × Fin m}
    (hlt : q.1.val < k - 1 - a.1.val ∨ q.2.val < k - 1 - a.2.val) :
    dxDW W y a q = 0 :=
  dxDW_of_lt_offset_aux W y a _ q rfl hlt

/-- At the top-left corner `(0, 0)` (when `0 < m`), every kernel weight partial derivative
vanishes: `dxDW W y a (0, 0) = 0`. -/
@[simp]
theorem dxDW_origin {m k : ℕ} [NeZero m] [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) (a : Fin k × Fin k) :
    dxDW W y a (0, 0) = 0 := by
  by_cases ha : a = (lastFin k, lastFin k)
  · exact dxDW_of_last W y ha (0, 0)
  · refine dxDW_of_lt_offset W y ?_
    have := a.1.isLt; have := a.2.isLt
    by_contra hnot; push Not at hnot
    simp only [Fin.val_zero, Nat.le_zero] at hnot
    exact ha (by ext <;> simp <;> omega)

private lemma causalWindow_filter_kernelCoord_eq_singleton {m k : ℕ} [NeZero k]
    {a : Fin k × Fin k} {q : Fin m × Fin m} (ha : a ≠ (lastFin k, lastFin k))
    (h1 : k - 1 - a.1.val ≤ q.1.val) (h2 : k - 1 - a.2.val ≤ q.2.val) :
    (causalWindow m k q).filter (fun r ↦ kernelCoord k q r = a) =
      {(⟨q.1.val - (k - 1 - a.1.val), Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.1.isLt⟩,
        ⟨q.2.val - (k - 1 - a.2.val), Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.2.isLt⟩)} := by
  ext r
  rw [Finset.mem_filter, mem_causalWindow_and_kernelCoord_eq_iff, Finset.mem_singleton]
  exact ⟨fun ⟨_, _, _, hr1, hr2⟩ ↦ Prod.ext (Fin.ext hr1) (Fin.ext hr2),
    fun hr ↦ hr ▸ ⟨ha, h1, h2, rfl, rfl⟩⟩

/-- Active recursive case for `dxDW`: when `a ≠ (lastFin k, lastFin k)` and
`k - 1 - a.1.val ≤ q.1.val` and `k - 1 - a.2.val ≤ q.2.val`, the direct contribution comes from
the unique causal neighbor `q - (k - 1 - a.1, k - 1 - a.2)` and the indirect contribution sums
over all `r ∈ causalWindow m k q`. -/
theorem dxDW_of_ge_offset {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) {a : Fin k × Fin k} {q : Fin m × Fin m}
    (ha : a ≠ (lastFin k, lastFin k))
    (h1 : k - 1 - a.1.val ≤ q.1.val) (h2 : k - 1 - a.2.val ≤ q.2.val) :
    dxDW W y a q =
      -invConv2D W y
        (⟨q.1.val - (k - 1 - a.1.val), Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.1.isLt⟩,
         ⟨q.2.val - (k - 1 - a.2.val), Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.2.isLt⟩) -
        ∑ r ∈ causalWindow m k q,
          W (kernelCoord k q r).1 (kernelCoord k q r).2 * dxDW W y a r := by
  rw [dxDW_eq_recurrence, causalWindow_filter_kernelCoord_eq_singleton ha h1 h2,
    Finset.sum_singleton]

/-- Filtered active recursive case: in the recursive sum of `dxDW_of_ge_offset`, only causal
neighbors `r ∈ causalWindow m k q` satisfying `k - 1 - a.1 ≤ r.1 ∧ k - 1 - a.2 ≤ r.2` can
contribute nonzero summands. -/
theorem dxDW_of_ge_offset_filtered {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) {a : Fin k × Fin k} {q : Fin m × Fin m}
    (ha : a ≠ (lastFin k, lastFin k))
    (h1 : k - 1 - a.1.val ≤ q.1.val) (h2 : k - 1 - a.2.val ≤ q.2.val) :
    dxDW W y a q =
      -invConv2D W y
        (⟨q.1.val - (k - 1 - a.1.val), Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.1.isLt⟩,
         ⟨q.2.val - (k - 1 - a.2.val), Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.2.isLt⟩) -
        ∑ r ∈ (causalWindow m k q).filter
            (fun r ↦ k - 1 - a.1.val ≤ r.1.val ∧ k - 1 - a.2.val ≤ r.2.val),
          W (kernelCoord k q r).1 (kernelCoord k q r).2 * dxDW W y a r := by
  rw [dxDW_of_ge_offset W y ha h1 h2]; congr 1; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hr_not ↦ ?_
  rw [Finset.mem_filter] at hr_not
  have hr_lt : r.1.val < k - 1 - a.1.val ∨ r.2.val < k - 1 - a.2.val := by
    by_contra hge; push Not at hge; exact hr_not ⟨hr, hge.1, hge.2⟩
  rw [dxDW_of_lt_offset W y hr_lt, mul_zero]

/-- Complete piecewise characterization of `dxDW W y a q`: vanishes when
`a = (lastFin k, lastFin k)` or `q.1.val < k - 1 - a.1.val` or `q.2.val < k - 1 - a.2.val`,
and otherwise equals `-invConv2D W y (q - offsetCoord k a)` minus the causal-window sum over
`r ∈ causalWindow m k q`. -/
theorem dxDW_eq_cases {m k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) (a : Fin k × Fin k) (q : Fin m × Fin m) :
    dxDW W y a q =
      if a = (lastFin k, lastFin k) ∨
          q.1.val < k - 1 - a.1.val ∨ q.2.val < k - 1 - a.2.val then 0
      else
        -invConv2D W y
          (⟨q.1.val - (k - 1 - a.1.val), Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.1.isLt⟩,
           ⟨q.2.val - (k - 1 - a.2.val), Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.2.isLt⟩) -
          ∑ r ∈ causalWindow m k q,
            W (kernelCoord k q r).1 (kernelCoord k q r).2 * dxDW W y a r := by
  split_ifs with h
  · rcases h with ha | hlt
    · exact dxDW_of_last W y ha q
    · exact dxDW_of_lt_offset W y hlt
  · push Not at h; exact dxDW_of_ge_offset W y h.1 h.2.1 h.2.2

/-- Base-case evaluation at the minimal active pixel `q = (k - 1 - a.1, k - 1 - a.2)` (when
`a ≠ (lastFin k, lastFin k)` and `q` is in bounds): all earlier causal neighbors lie inside the
vanishing locus, leaving `dxDW W y a q = -y (0, 0)`. -/
theorem dxDW_at_offset {m k : ℕ} [NeZero m] [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin m × Fin m) → ℝ) {a : Fin k × Fin k} (ha : a ≠ (lastFin k, lastFin k))
    (h1 : k - 1 - a.1.val < m) (h2 : k - 1 - a.2.val < m) :
    dxDW W y a (⟨k - 1 - a.1.val, h1⟩, ⟨k - 1 - a.2.val, h2⟩) = -y (0, 0) := by
  let q₀ : Fin m × Fin m := (⟨k - 1 - a.1.val, h1⟩, ⟨k - 1 - a.2.val, h2⟩)
  change dxDW W y a q₀ = -y (0, 0)
  rw [dxDW_of_ge_offset W y ha le_rfl le_rfl]
  have hshift :
      (⟨q₀.1.val - (k - 1 - a.1.val), Nat.lt_of_le_of_lt (Nat.sub_le _ _) q₀.1.isLt⟩,
       ⟨q₀.2.val - (k - 1 - a.2.val), Nat.lt_of_le_of_lt (Nat.sub_le _ _) q₀.2.isLt⟩) =
        ((0, 0) : Fin m × Fin m) := by ext <;> simp [q₀]
  have hsum : ∑ r ∈ causalWindow m k q₀,
      W (kernelCoord k q₀ r).1 (kernelCoord k q₀ r).2 * dxDW W y a r = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_mem := mem_causalWindow_iff.mp hr
    have hr1 : r.1.val ≤ k - 1 - a.1.val := hr_mem.1
    have hr2 : r.2.val ≤ k - 1 - a.2.val := hr_mem.2.2.1
    have hr_lt : r.1.val < k - 1 - a.1.val ∨ r.2.val < k - 1 - a.2.val := by
      by_contra hnot; push Not at hnot
      exact hr_mem.2.2.2.2
        (Prod.ext (Fin.ext (le_antisymm hr1 hnot.1)) (Fin.ext (le_antisymm hr2 hnot.2)))
    rw [dxDW_of_lt_offset W y hr_lt, mul_zero]
  rw [hshift, invConv2D_origin, hsum, sub_zero]

/-! ### 4. Chain Rule for Weight Gradients -/

/-- Chain rule for composing a differentiable scalar loss `L` with `W' ↦ invConv2D W' y`: if
`L` has Fréchet derivative `dL` at `invConv2D W y`, then `W' ↦ L (invConv2D W' y)` has
Fréchet derivative `dL.comp (invConv2DKernelFDeriv W y)` at `W`. -/
theorem hasFDerivAt_comp_invConv2D_kernel {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    {L : ((Fin m × Fin m) → ℝ) → ℝ} {dL : ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt L dL (invConv2D W y)) :
    HasFDerivAt (fun W' ↦ L (invConv2D W' y)) (dL.comp (invConv2DKernelFDeriv W y)) W := by
  open scoped Matrix.Norms.Elementwise in
  exact HasFDerivAt.comp W hL (hasFDerivAt_invConv2D_kernel W y)

/-- Fréchet derivative of `W' ↦ L (invConv2D W' y)` at `W` under `HasFDerivAt L dL`. -/
theorem fderiv_comp_invConv2D_kernel {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    {L : ((Fin m × Fin m) → ℝ) → ℝ} {dL : ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt L dL (invConv2D W y)) :
    fderiv ℝ (fun W' ↦ L (invConv2D W' y)) W = dL.comp (invConv2DKernelFDeriv W y) := by
  open scoped Matrix.Norms.Elementwise in
  exact (hasFDerivAt_comp_invConv2D_kernel W y hL).fderiv

/-- Directional weight-gradient chain rule: for any tangent kernel `dW`, the directional
derivative of `W' ↦ L (invConv2D W' y)` equals
`∑ q, dL (Pi.single q 1) * invConv2DKernelFDeriv W y dW q`. -/
theorem fderiv_comp_invConv2D_kernel_apply {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    {L : ((Fin m × Fin m) → ℝ) → ℝ} {dL : ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt L dL (invConv2D W y)) (dW : Matrix (Fin k) (Fin k) ℝ) :
    fderiv ℝ (fun W' ↦ L (invConv2D W' y)) W dW =
      ∑ q : Fin m × Fin m, dL (Pi.single q 1) * invConv2DKernelFDeriv W y dW q := by
  rw [fderiv_comp_invConv2D_kernel W y hL, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [pi_eq_sum_univ' (invConv2DKernelFDeriv W y dW), map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Chain rule for weight loss gradients: for every kernel index `a : Fin k × Fin k`,
the partial derivative of `W' ↦ L (invConv2D W' y)` with respect to `W_a` equals
`∑ q, dL (Pi.single q 1) * dxDW W y a q`. -/
theorem weightLossGrad_eq_sum_dxDW {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    {L : ((Fin m × Fin m) → ℝ) → ℝ} {dL : ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt L dL (invConv2D W y)) (a : Fin k × Fin k) :
    fderiv ℝ (fun W' ↦ L (invConv2D W' y)) W (Matrix.single a.1 a.2 1) =
      ∑ q : Fin m × Fin m, dL (Pi.single q 1) * dxDW W y a q := by
  rw [fderiv_comp_invConv2D_kernel_apply W y hL]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [dxDW_eq_invConv2DKernelFDeriv]

/-- The loss gradient with respect to the fixed bottom-right kernel entry
`W (lastFin k) (lastFin k)` vanishes identically. -/
theorem weightLossGrad_of_last {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    {L : ((Fin m × Fin m) → ℝ) → ℝ} {dL : ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt L dL (invConv2D W y)) {a : Fin k × Fin k}
    (ha : a = (lastFin k, lastFin k)) :
    fderiv ℝ (fun W' ↦ L (invConv2D W' y)) W (Matrix.single a.1 a.2 1) = 0 := by
  rw [weightLossGrad_eq_sum_dxDW W y hL a]
  exact Finset.sum_eq_zero fun q _ ↦ by rw [dxDW_of_last W y ha q, mul_zero]

/-- Support-restricted weight-gradient chain rule: because `dxDW W y a q = 0` whenever
`q.1.val < k - 1 - a.1.val ∨ q.2.val < k - 1 - a.2.val`, the sum over all pixels `q` restricts
to `{q | k - 1 - a.1.val ≤ q.1.val ∧ k - 1 - a.2.val ≤ q.2.val}`. -/
theorem weightLossGrad_eq_sum_ge_offset {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    {L : ((Fin m × Fin m) → ℝ) → ℝ} {dL : ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt L dL (invConv2D W y)) (a : Fin k × Fin k) :
    fderiv ℝ (fun W' ↦ L (invConv2D W' y)) W (Matrix.single a.1 a.2 1) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin m × Fin m ↦
          k - 1 - a.1.val ≤ q.1.val ∧ k - 1 - a.2.val ≤ q.2.val),
        dL (Pi.single q 1) * dxDW W y a q := by
  rw [weightLossGrad_eq_sum_dxDW W y hL a]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hq_not ↦ ?_
  rw [Finset.mem_filter] at hq_not
  have hlt : q.1.val < k - 1 - a.1.val ∨ q.2.val < k - 1 - a.2.val := by
    by_contra hge; push Not at hge; exact hq_not ⟨Finset.mem_univ q, hge.1, hge.2⟩
  rw [dxDW_of_lt_offset W y hlt, mul_zero]

end Papers.arxiv_2410_14634
