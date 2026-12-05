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
public import Papers.arxiv_2410_14634.InputGradient
public import Papers.arxiv_2410_14634.WeightGradient
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Data.Matrix.Mul

/-!
# Parallel Backpropagation for Inverse 2D Convolution

Formalizes Section 3.3 (`\label{algo:bp_cuda}`, Algorithm 1, Table `\ref{tab:run_time}`),
multi-channel causal convolution and inverse, adjoint/VJP equivalence with Theorems 1–2,
anti-diagonal parallel complexity bounds, and the literal un-repaired Algorithm 1 loop
expressions from Nagar and Varma (`arXiv:2410.14634v1`).

## Main declarations

* `Papers.arxiv_2410_14634.adjointCausalWindow`: reverse causal neighborhood of pixels `q`
  whose causal window contains `p`.
* `Papers.arxiv_2410_14634.backpropInputGrad`,
  `Papers.arxiv_2410_14634.backpropWeightGrad`: repaired single-channel reverse anti-diagonal
  backpropagation for input and weight gradients.
* `Papers.arxiv_2410_14634.dotProduct_conv2D_backpropInputGrad`,
  `Papers.arxiv_2410_14634.dotProduct_invConv2D_eq_backpropInputGrad`,
  `Papers.arxiv_2410_14634.backpropInputGrad_eq_convMatrix_inv_transpose_mulVec`,
  `Papers.arxiv_2410_14634.backpropInputGrad_eq_inputLossGrad`,
  `Papers.arxiv_2410_14634.backpropWeightGrad_eq_weightLossGrad`: exact VJP,
  transpose-inverse, and Fréchet derivative equivalence with Theorems 1–2.
* `Papers.arxiv_2410_14634.causalWindowMC`, `Papers.arxiv_2410_14634.kernelCoordMC`,
  `Papers.arxiv_2410_14634.conv2DMC`, `Papers.arxiv_2410_14634.invConv2DMC`,
  `Papers.arxiv_2410_14634.backpropInputGradMC`,
  `Papers.arxiv_2410_14634.backpropWeightGradMC`,
  `Papers.arxiv_2410_14634.backpropInputGradMC_eq_inputLossGradMC`,
  `Papers.arxiv_2410_14634.backpropWeightGradMC_eq_weightLossGradMC`: multi-channel causal
  convolution, inverse, repaired Algorithm 1 backpropagation, adjoint/loss-gradient identities,
  and single-channel reduction.
* `Papers.arxiv_2410_14634.antiDiagSlice`, `Papers.arxiv_2410_14634.antiDiag_independence`,
  `Papers.arxiv_2410_14634.card_causalWindow_le`,
  `Papers.arxiv_2410_14634.card_adjointCausalWindow_le`,
  `Papers.arxiv_2410_14634.total_causalWindow_ops_le`: anti-diagonal parallelism and $O(mk^2)$
  parallel complexity bounds.
* `Papers.arxiv_2410_14634.algo1LiteralInputGrad`,
  `Papers.arxiv_2410_14634.algo1LiteralWeightGrad`: literal loop updates from Algorithm 1
  (`sections/3_inv_bpp.tex` lines 168 and 172).

## Source correspondence

* `sections/3_inv_bpp.tex` (Section 3, Table `\ref{tab:run_time}`, Section 3.3, complexity
  paragraph line 144, Algorithm `\ref{algo:bp_cuda}`) in `arXiv:2410.14634v1`.

## Formalization Notes

* Algorithm `\ref{algo:bp_cuda}` (`sections/3_inv_bpp.tex` lines 158–179) iterates diagonals
  forward (`d = 0 .. H + W - 1`), accumulates `∂L/∂X[c,h,w] · K[c,k_c,...]` positively into
  `∂L/∂Y[c,h,w]` instead of recursively propagating `∂L/∂Y` backward along anti-diagonals with
  transposed channels `(k_c, c)` and subtraction, and accumulates `+ ∂L/∂X · X` into
  `∂L/∂K[c,k_c,k_h,k_w]` instead of `- ∂L/∂Y · X` at reversed coordinates
  `(k_H - 1 - k_h, k_W - 1 - k_w)` excluding the fixed `(0,0)`-offset identity slice.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2410_14634

private lemma sum_eq_sum_ite {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (f : α → ℝ) :
    ∑ x ∈ s, f x = ∑ x : α, if x ∈ s then f x else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

private lemma sum_mul_single {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) (p : α) :
    ∑ q : α, f q * (Pi.single p (1 : ℝ) : α → ℝ) q = f p := by
  simp [Pi.single_apply]

private lemma sub_antiDiag_lt {H W : ℕ} {p q : Fin H × Fin W}
    (hlt : p.1.val + p.2.val < q.1.val + q.2.val) :
    H + W - (q.1.val + q.2.val) < H + W - (p.1.val + p.2.val) := by
  have h1 := q.1.isLt
  have h2 := q.2.isLt
  omega

/-! ### 1. Adjoint Causal Window and Repaired Single-Channel Backpropagation -/

/-- Adjoint causal neighborhood consisting of pixels `q` whose causal window `causalWindow m k q`
contains `p`. -/
def adjointCausalWindow (m k : ℕ) (p : Fin m × Fin m) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun q ↦
    p.1 ≤ q.1 ∧ q.1.val - p.1.val < k ∧ p.2 ≤ q.2 ∧ q.2.val - p.2.val < k ∧ q ≠ p

/-- Membership characterization of `adjointCausalWindow` in coordinates. -/
@[simp]
theorem mem_adjointCausalWindow_iff {m k : ℕ} {p q : Fin m × Fin m} :
    q ∈ adjointCausalWindow m k p ↔
      p.1 ≤ q.1 ∧ q.1.val - p.1.val < k ∧ p.2 ≤ q.2 ∧ q.2.val - p.2.val < k ∧ q ≠ p := by
  unfold adjointCausalWindow; simp

/-- Symmetry duality: `q ∈ adjointCausalWindow m k p ↔ p ∈ causalWindow m k q`. -/
theorem mem_adjointCausalWindow_iff_mem_causalWindow {m k : ℕ} {p q : Fin m × Fin m} :
    q ∈ adjointCausalWindow m k p ↔ p ∈ causalWindow m k q := by
  rw [mem_adjointCausalWindow_iff, mem_causalWindow_iff, ne_comm]

/-- Every pixel `q ∈ adjointCausalWindow m k p` strictly succeeds `p` in `pixelLt`. -/
theorem pixelLt_of_mem_adjointCausalWindow {m k : ℕ} {p q : Fin m × Fin m}
    (hq : q ∈ adjointCausalWindow m k p) : pixelLt p q :=
  pixelLt_of_mem_causalWindow (mem_adjointCausalWindow_iff_mem_causalWindow.mp hq)

/-- Every pixel `q ∈ adjointCausalWindow m k p` has strictly larger anti-diagonal sum than `p`. -/
theorem antiDiag_lt_of_mem_adjointCausalWindow {m k : ℕ} {p q : Fin m × Fin m}
    (hq : q ∈ adjointCausalWindow m k p) : p.1.val + p.2.val < q.1.val + q.2.val :=
  antiDiag_lt_of_pixelLt (pixelLt_of_mem_adjointCausalWindow hq)

/-- At the bottom-right corner `(lastFin m, lastFin m)` (when `0 < m`), the adjoint causal
neighborhood is empty. -/
@[simp]
theorem adjointCausalWindow_bottomRight (m k : ℕ) [NeZero m] :
    adjointCausalWindow m k (lastFin m, lastFin m) = ∅ := by
  ext q
  simp only [mem_adjointCausalWindow_iff, Finset.notMem_empty, iff_false, not_and]
  intro h1 _ h2 _ hne
  apply hne
  ext
  · exact le_antisymm (by rw [lastFin_val]; exact Nat.le_pred_of_lt q.1.isLt) h1
  · exact le_antisymm (by rw [lastFin_val]; exact Nat.le_pred_of_lt q.2.isLt) h2

private def backpropInputGradAux {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (gX : (Fin m × Fin m) → ℝ) (d : ℕ)
    (p : Fin m × Fin m) : ℝ :=
  gX p - ∑ q ∈ adjointCausalWindow m k p,
    if _h : 2 * m - (q.1.val + q.2.val) < d then
      W (kernelCoord k q p).1 (kernelCoord k q p).2 *
        backpropInputGradAux W gX (2 * m - (q.1.val + q.2.val)) q
    else 0
termination_by d

/-- Repaired single-channel backpropagation for input gradients via reverse anti-diagonal
substitution solving `(Mᵀ gY = gX)`. -/
def backpropInputGrad {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (gX : (Fin m × Fin m) → ℝ) (p : Fin m × Fin m) : ℝ :=
  backpropInputGradAux W gX (2 * m - (p.1.val + p.2.val) + 1) p

/-- Recursive reverse anti-diagonal characterization of `backpropInputGrad`. -/
theorem backpropInputGrad_eq {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (gX : (Fin m × Fin m) → ℝ) (p : Fin m × Fin m) :
    backpropInputGrad W gX p =
      gX p - ∑ q ∈ adjointCausalWindow m k p,
        W (kernelCoord k q p).1 (kernelCoord k q p).2 * backpropInputGrad W gX q := by
  unfold backpropInputGrad
  conv_lhs => rw [backpropInputGradAux]
  congr 1; refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hs := sub_antiDiag_lt (H := m) (W := m) (antiDiag_lt_of_mem_adjointCausalWindow hq)
  rw [dite_eq_left (by omega)]
  congr 1; rw [backpropInputGradAux, backpropInputGradAux]; congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_s := sub_antiDiag_lt (H := m) (W := m) (antiDiag_lt_of_mem_adjointCausalWindow hr)
  rw [dite_eq_left (by omega), dite_eq_left (by omega)]

/-- At the bottom-right corner `(lastFin m, lastFin m)` (when `0 < m`), `backpropInputGrad`
reduces directly to `gX (lastFin m, lastFin m)`. -/
@[simp]
theorem backpropInputGrad_bottomRight {m k : ℕ} [NeZero m] [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (gX : (Fin m × Fin m) → ℝ) :
    backpropInputGrad W gX (lastFin m, lastFin m) = gX (lastFin m, lastFin m) := by
  rw [backpropInputGrad_eq, adjointCausalWindow_bottomRight, Finset.sum_empty, sub_zero]

/-- Repaired single-channel backpropagation for kernel weight gradients, vanishing at the fixed
bottom-right kernel weight `(lastFin k, lastFin k)`. -/
def backpropWeightGrad {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (x gX : (Fin m × Fin m) → ℝ)
    (a : Fin k × Fin k) : ℝ :=
  if a = (lastFin k, lastFin k) then 0
  else
    - ∑ p : Fin m × Fin m, backpropInputGrad W gX p *
        ∑ r ∈ (causalWindow m k p).filter (fun r ↦ kernelCoord k p r = a), x r

/-- Definitional unfolding of `backpropWeightGrad`. -/
theorem backpropWeightGrad_def {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (x gX : (Fin m × Fin m) → ℝ)
    (a : Fin k × Fin k) :
    backpropWeightGrad W x gX a =
      if a = (lastFin k, lastFin k) then 0
      else
        - ∑ p : Fin m × Fin m, backpropInputGrad W gX p *
            ∑ r ∈ (causalWindow m k p).filter (fun r ↦ kernelCoord k p r = a), x r := by
  unfold backpropWeightGrad; rfl

/-- At the normalized bottom-right kernel entry `(lastFin k, lastFin k)`, `backpropWeightGrad`
vanishes identically. -/
theorem backpropWeightGrad_of_last {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (x gX : (Fin m × Fin m) → ℝ)
    {a : Fin k × Fin k} (ha : a = (lastFin k, lastFin k)) :
    backpropWeightGrad W x gX a = 0 := by
  rw [backpropWeightGrad_def]; simp [ha]

/-- Unconditional sum expression for `backpropWeightGrad` across all kernel indices `a`. -/
theorem backpropWeightGrad_eq_neg_sum {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (x gX : (Fin m × Fin m) → ℝ)
    (a : Fin k × Fin k) :
    backpropWeightGrad W x gX a =
      - ∑ p : Fin m × Fin m, backpropInputGrad W gX p *
          ∑ r ∈ (causalWindow m k p).filter (fun r ↦ kernelCoord k p r = a), x r := by
  rw [backpropWeightGrad_def]
  split_ifs with ha
  · subst ha
    have hemp : ∀ p : Fin m × Fin m,
        (causalWindow m k p).filter (fun r ↦ kernelCoord k p r = (lastFin k, lastFin k)) =
          ∅ := fun p ↦
      Finset.filter_eq_empty_iff.mpr fun _ hr ↦ kernelCoord_ne_last_of_mem_causalWindow k hr
    simp [hemp]
  · rfl

/-- Shifted-pixel representation of `backpropWeightGrad` for any active kernel entry
`a ≠ (lastFin k, lastFin k)`. -/
theorem backpropWeightGrad_eq_shifted_sum {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (x gX : (Fin m × Fin m) → ℝ)
    {a : Fin k × Fin k} (ha : a ≠ (lastFin k, lastFin k)) :
    backpropWeightGrad W x gX a =
      - ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦
          k - 1 - a.1.val ≤ p.1.val ∧ k - 1 - a.2.val ≤ p.2.val),
        backpropInputGrad W gX p *
          x (⟨p.1.val - (k - 1 - a.1.val), Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.1.isLt⟩,
             ⟨p.2.val - (k - 1 - a.2.val), Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2.isLt⟩) := by
  rw [backpropWeightGrad_def]
  simp only [ha, ↓reduceIte]
  congr 1; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hp
  · have hfilt : (causalWindow m k p).filter (fun r ↦ kernelCoord k p r = a) =
        {(⟨p.1.val - (k - 1 - a.1.val), Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.1.isLt⟩,
          ⟨p.2.val - (k - 1 - a.2.val), Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2.isLt⟩)} := by
      ext r
      rw [Finset.mem_filter, mem_causalWindow_and_kernelCoord_eq_iff, Finset.mem_singleton]
      exact ⟨fun ⟨_, _, _, hr1, hr2⟩ ↦ Prod.ext (Fin.ext hr1) (Fin.ext hr2),
        fun hr ↦ hr ▸ ⟨ha, hp.1, hp.2, rfl, rfl⟩⟩
    rw [hfilt, Finset.sum_singleton]
  · have hemp : (causalWindow m k p).filter (fun r ↦ kernelCoord k p r = a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r hr hka
      exact hp ⟨((mem_causalWindow_and_kernelCoord_eq_iff k p a r).mp ⟨hr, hka⟩).2.1,
        ((mem_causalWindow_and_kernelCoord_eq_iff k p a r).mp ⟨hr, hka⟩).2.2.1⟩
    rw [hemp, Finset.sum_empty, mul_zero]

/-! ### 2. VJP / Transpose-Inverse Equivalence with Theorems 1 and 2 -/

/-- Fundamental adjoint equation (`Mᵀ gY = gX`): pairing `conv2D W u` with
`backpropInputGrad W gX` equals pairing `u` with `gX`. -/
theorem dotProduct_conv2D_backpropInputGrad {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (u gX : (Fin m × Fin m) → ℝ) :
    ∑ p : Fin m × Fin m, conv2D W u p * backpropInputGrad W gX p =
      ∑ p : Fin m × Fin m, u p * gX p := by
  have hconv : ∀ p, conv2D W u p * backpropInputGrad W gX p =
      u p * backpropInputGrad W gX p +
        ∑ q : Fin m × Fin m, if q ∈ causalWindow m k p then
          W (kernelCoord k p q).1 (kernelCoord k p q).2 * u q * backpropInputGrad W gX p
        else 0 := fun p ↦ by
    rw [conv2D_def, add_mul, Finset.sum_mul, sum_eq_sum_ite]
  simp_rw [hconv, Finset.sum_add_distrib]
  have hswap :
      (∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m, if q ∈ causalWindow m k p then
        W (kernelCoord k p q).1 (kernelCoord k p q).2 * u q * backpropInputGrad W gX p else 0) =
      ∑ q : Fin m × Fin m, u q * ∑ p ∈ adjointCausalWindow m k q,
        W (kernelCoord k p q).1 (kernelCoord k p q).2 * backpropInputGrad W gX p := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    conv_rhs => rw [Finset.mul_sum, sum_eq_sum_ite]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : q ∈ causalWindow m k p
    · have h' := mem_adjointCausalWindow_iff_mem_causalWindow.mpr h
      simp only [h, h', ↓reduceIte]; ring
    · have h' : p ∉ adjointCausalWindow m k q :=
        fun hp ↦ h (mem_adjointCausalWindow_iff_mem_causalWindow.mp hp)
      simp only [h, h', ↓reduceIte]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← mul_add, backpropInputGrad_eq, sub_add_cancel]

/-- Vector-Jacobian product identity for `invConv2D W`: pairing `gX` with `invConv2D W v`
equals pairing `backpropInputGrad W gX` with `v`. -/
theorem dotProduct_invConv2D_eq_backpropInputGrad {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (gX v : (Fin m × Fin m) → ℝ) :
    ∑ p : Fin m × Fin m, gX p * invConv2D W v p =
      ∑ p : Fin m × Fin m, backpropInputGrad W gX p * v p := by
  have hadj := dotProduct_conv2D_backpropInputGrad W (invConv2D W v) gX
  rw [conv2D_invConv2D] at hadj
  simpa [mul_comm] using hadj.symm

/-- Matrix transpose-inverse characterization: `backpropInputGrad W gX p` equals multiplication
of the flattened vector `gX` by `(convMatrix m k W)⁻¹ᵀ`. -/
theorem backpropInputGrad_eq_convMatrix_inv_transpose_mulVec {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (gX : (Fin m × Fin m) → ℝ) (p : Fin m × Fin m) :
    backpropInputGrad W gX p =
      (((convMatrix m k W)⁻¹)ᵀ).mulVec (gX ∘ finProdFinEquiv.symm) (finProdFinEquiv p) := by
  have hv := dotProduct_invConv2D_eq_backpropInputGrad W gX (Pi.single p (1 : ℝ))
  rw [sum_mul_single (backpropInputGrad W gX) p] at hv
  rw [← hv, Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← dxDy_eq_invConv2D_single W 0 p q, dxDy_eq_convMatrix_inv, Matrix.transpose_apply,
    Function.comp_apply, Equiv.symm_apply_apply, mul_comm]

/-- Equivalence of `backpropInputGrad` with the coordinate input-Jacobian sum
`∑ q, gX q * dxDy W y p q`. -/
theorem backpropInputGrad_eq_sum_dxDy {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y gX : (Fin m × Fin m) → ℝ) (p : Fin m × Fin m) :
    backpropInputGrad W gX p = ∑ q : Fin m × Fin m, gX q * dxDy W y p q := by
  have hv := dotProduct_invConv2D_eq_backpropInputGrad W gX (Pi.single p (1 : ℝ))
  rw [sum_mul_single (backpropInputGrad W gX) p] at hv
  rw [← hv]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [dxDy_eq_invConv2D_single]

/-- Exact loss-gradient equivalence for input gradients: `backpropInputGrad W gX p` equals the
Fréchet partial derivative of `y' ↦ L (invConv2D W y')` with respect to `y_p`. -/
theorem backpropInputGrad_eq_inputLossGrad {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    {L : ((Fin m × Fin m) → ℝ) → ℝ} {dL : ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt L dL (invConv2D W y)) (p : Fin m × Fin m) :
    backpropInputGrad W (fun q ↦ dL (Pi.single q 1)) p =
      fderiv ℝ (fun y' ↦ L (invConv2D W y')) y (Pi.single p 1) := by
  rw [backpropInputGrad_eq_sum_dxDy W y _ p, inputLossGrad_eq_sum_dxDy W y hL p]

/-- Equivalence of `backpropWeightGrad` with the coordinate weight-Jacobian sum
`∑ q, gX q * dxDW W y a q`. -/
theorem backpropWeightGrad_eq_sum_dxDW {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y gX : (Fin m × Fin m) → ℝ) (a : Fin k × Fin k) :
    backpropWeightGrad W (invConv2D W y) gX a =
      ∑ q : Fin m × Fin m, gX q * dxDW W y a q := by
  rw [backpropWeightGrad_eq_neg_sum]
  calc
    - ∑ p : Fin m × Fin m, backpropInputGrad W gX p *
        ∑ r ∈ (causalWindow m k p).filter (fun r ↦ kernelCoord k p r = a),
          invConv2D W y r
      = ∑ p : Fin m × Fin m, conv2D W (dxDW W y a) p * backpropInputGrad W gX p := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [conv2D_dxDW]; ring
    _ = ∑ q : Fin m × Fin m, gX q * dxDW W y a q := by
        rw [dotProduct_conv2D_backpropInputGrad]
        exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _

/-- Exact loss-gradient equivalence for kernel weight gradients: `backpropWeightGrad W x gX a`
equals the Fréchet partial derivative of `W' ↦ L (invConv2D W' y)` with respect to `W_a`. -/
theorem backpropWeightGrad_eq_weightLossGrad {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ)
    {L : ((Fin m × Fin m) → ℝ) → ℝ} {dL : ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt L dL (invConv2D W y)) (a : Fin k × Fin k) :
    backpropWeightGrad W (invConv2D W y) (fun q ↦ dL (Pi.single q 1)) a =
      fderiv ℝ (fun W' ↦ L (invConv2D W' y)) W (Matrix.single a.1 a.2 1) := by
  rw [backpropWeightGrad_eq_sum_dxDW W y _ a, weightLossGrad_eq_sum_dxDW W y hL a]

/-! ### 3. Multi-Channel Causal Convolution, Inverse, and Repaired Algorithm 1 -/

/-- Causal spatial neighborhood of pixels `q ≠ p` in `Fin H × Fin W` within a `kH × kW`
top-left zero-padded window. -/
def causalWindowMC (H W kH kW : ℕ) (p : Fin H × Fin W) : Finset (Fin H × Fin W) :=
  Finset.univ.filter fun q ↦
    q.1 ≤ p.1 ∧ p.1.val - q.1.val < kH ∧ q.2 ≤ p.2 ∧ p.2.val - q.2.val < kW ∧ q ≠ p

/-- Membership characterization of `causalWindowMC`. -/
@[simp]
theorem mem_causalWindowMC_iff {H W kH kW : ℕ} {p q : Fin H × Fin W} :
    q ∈ causalWindowMC H W kH kW p ↔
      q.1 ≤ p.1 ∧ p.1.val - q.1.val < kH ∧ q.2 ≤ p.2 ∧ p.2.val - q.2.val < kW ∧ q ≠ p := by
  unfold causalWindowMC; simp

/-- On square `m × m` images with `k × k` kernels, `causalWindowMC` equals `causalWindow`. -/
@[simp]
theorem causalWindowMC_square (m k : ℕ) (p : Fin m × Fin m) :
    causalWindowMC m m k k p = causalWindow m k p := by
  ext q; simp

/-- Every pixel in `causalWindowMC` has strictly smaller anti-diagonal sum than `p`. -/
theorem antiDiag_lt_of_mem_causalWindowMC {H W kH kW : ℕ} {p q : Fin H × Fin W}
    (hq : q ∈ causalWindowMC H W kH kW p) : q.1.val + q.2.val < p.1.val + p.2.val := by
  rw [mem_causalWindowMC_iff] at hq
  rcases hq with ⟨h1, _, h2, _, hne⟩
  have h1v : q.1.val ≤ p.1.val := h1
  have h2v : q.2.val ≤ p.2.val := h2
  have : q.1.val < p.1.val ∨ q.2.val < p.2.val := by
    by_contra hnot; push Not at hnot
    exact hne (Prod.ext (Fin.ext (le_antisymm h1v hnot.1)) (Fin.ext (le_antisymm h2v hnot.2)))
  omega

/-- Multi-channel kernel coordinate `(kH - 1 - (p.1 - q.1), kW - 1 - (p.2 - q.2))` in
`Fin kH × Fin kW`. -/
def kernelCoordMC {H W : ℕ} (kH kW : ℕ) [NeZero kH] [NeZero kW]
    (p q : Fin H × Fin W) : Fin kH × Fin kW :=
  (⟨kH - 1 - (p.1.val - q.1.val),
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (NeZero.pos kH) one_pos)⟩,
   ⟨kW - 1 - (p.2.val - q.2.val),
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (NeZero.pos kW) one_pos)⟩)

@[simp]
theorem kernelCoordMC_fst {H W : ℕ} (kH kW : ℕ) [NeZero kH] [NeZero kW]
    (p q : Fin H × Fin W) :
    (kernelCoordMC kH kW p q).1.val = kH - 1 - (p.1.val - q.1.val) := by
  unfold kernelCoordMC; rfl

@[simp]
theorem kernelCoordMC_snd {H W : ℕ} (kH kW : ℕ) [NeZero kH] [NeZero kW]
    (p q : Fin H × Fin W) :
    (kernelCoordMC kH kW p q).2.val = kW - 1 - (p.2.val - q.2.val) := by
  unfold kernelCoordMC; rfl

/-- On square `k × k` kernels, `kernelCoordMC` coincides with `kernelCoord`. -/
@[simp]
theorem kernelCoordMC_square {m k : ℕ} [NeZero k] (p q : Fin m × Fin m) :
    kernelCoordMC k k p q = kernelCoord k p q := by
  ext <;> simp

/-- For any `q ∈ causalWindowMC H W kH kW p`, `kernelCoordMC kH kW p q` is distinct from
`(lastFin kH, lastFin kW)`. -/
theorem kernelCoordMC_ne_last_of_mem_causalWindowMC {H W : ℕ} (kH kW : ℕ)
    [NeZero kH] [NeZero kW] {p q : Fin H × Fin W}
    (hq : q ∈ causalWindowMC H W kH kW p) :
    kernelCoordMC kH kW p q ≠ (lastFin kH, lastFin kW) := by
  rw [mem_causalWindowMC_iff] at hq
  rcases hq with ⟨h1, hk1, h2, hk2, hne⟩
  have hv1 : q.1.val ≤ p.1.val := h1
  have hv2 : q.2.val ≤ p.2.val := h2
  intro heq
  apply hne
  have heq1 := congrArg (fun x : Fin kH × Fin kW ↦ x.1.val) heq
  have heq2 := congrArg (fun x : Fin kH × Fin kW ↦ x.2.val) heq
  simp only [kernelCoordMC_fst, kernelCoordMC_snd, lastFin_val] at heq1 heq2
  ext <;> omega

/-- Adjoint causal neighborhood in `Fin H × Fin W` consisting of pixels `q` with
`p ∈ causalWindowMC H W kH kW q`. -/
def adjointCausalWindowMC (H W kH kW : ℕ) (p : Fin H × Fin W) : Finset (Fin H × Fin W) :=
  Finset.univ.filter fun q ↦
    p.1 ≤ q.1 ∧ q.1.val - p.1.val < kH ∧ p.2 ≤ q.2 ∧ q.2.val - p.2.val < kW ∧ q ≠ p

/-- Membership characterization of `adjointCausalWindowMC`. -/
@[simp]
theorem mem_adjointCausalWindowMC_iff {H W kH kW : ℕ} {p q : Fin H × Fin W} :
    q ∈ adjointCausalWindowMC H W kH kW p ↔
      p.1 ≤ q.1 ∧ q.1.val - p.1.val < kH ∧ p.2 ≤ q.2 ∧ q.2.val - p.2.val < kW ∧ q ≠ p := by
  unfold adjointCausalWindowMC; simp

/-- Symmetry duality between `adjointCausalWindowMC` and `causalWindowMC`. -/
theorem mem_adjointCausalWindowMC_iff_mem_causalWindowMC {H W kH kW : ℕ}
    {p q : Fin H × Fin W} :
    q ∈ adjointCausalWindowMC H W kH kW p ↔ p ∈ causalWindowMC H W kH kW q := by
  rw [mem_adjointCausalWindowMC_iff, mem_causalWindowMC_iff, ne_comm]

/-- On square `m × m` images, `adjointCausalWindowMC` coincides with `adjointCausalWindow`. -/
@[simp]
theorem adjointCausalWindowMC_square (m k : ℕ) (p : Fin m × Fin m) :
    adjointCausalWindowMC m m k k p = adjointCausalWindow m k p := by
  ext q; simp

/-- Every pixel in `adjointCausalWindowMC` has strictly larger anti-diagonal sum than `p`. -/
theorem antiDiag_lt_of_mem_adjointCausalWindowMC {H W kH kW : ℕ} {p q : Fin H × Fin W}
    (hq : q ∈ adjointCausalWindowMC H W kH kW p) :
    p.1.val + p.2.val < q.1.val + q.2.val :=
  antiDiag_lt_of_mem_causalWindowMC (mem_adjointCausalWindowMC_iff_mem_causalWindowMC.mp hq)

/-- General multi-channel top-left zero-padded 2D causal convolution on `(C, H, W)` images
with `(C, C, kH, kW)` kernel `K`. -/
def rawConv2DMC {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (x : (Fin C × Fin H × Fin W) → ℝ) (cp : Fin C × Fin H × Fin W) : ℝ :=
  ∑ c' : Fin C,
    (K cp.1 c' (lastFin kH) (lastFin kW) * x (c', cp.2) +
      ∑ q ∈ causalWindowMC H W kH kW cp.2,
        K cp.1 c' (kernelCoordMC kH kW cp.2 q).1
          (kernelCoordMC kH kW cp.2 q).2 * x (c', q))

/-- Invertible multi-channel causal 2D convolution `conv2DMC` fixing the `(0, 0)` spatial-offset
channel slice `(lastFin kH, lastFin kW)` to the identity matrix. -/
def conv2DMC {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (x : (Fin C × Fin H × Fin W) → ℝ) (cp : Fin C × Fin H × Fin W) : ℝ :=
  x cp + ∑ c' : Fin C, ∑ q ∈ causalWindowMC H W kH kW cp.2,
    K cp.1 c' (kernelCoordMC kH kW cp.2 q).1
      (kernelCoordMC kH kW cp.2 q).2 * x (c', q)

/-- Definitional unfolding of `rawConv2DMC`. -/
theorem rawConv2DMC_def {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (x : (Fin C × Fin H × Fin W) → ℝ) (cp : Fin C × Fin H × Fin W) :
    rawConv2DMC K x cp =
      ∑ c' : Fin C,
        (K cp.1 c' (lastFin kH) (lastFin kW) * x (c', cp.2) +
          ∑ q ∈ causalWindowMC H W kH kW cp.2,
            K cp.1 c' (kernelCoordMC kH kW cp.2 q).1
              (kernelCoordMC kH kW cp.2 q).2 * x (c', q)) := by
  unfold rawConv2DMC; rfl

/-- Definitional unfolding of `conv2DMC`. -/
theorem conv2DMC_def {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (x : (Fin C × Fin H × Fin W) → ℝ) (cp : Fin C × Fin H × Fin W) :
    conv2DMC K x cp =
      x cp + ∑ c' : Fin C, ∑ q ∈ causalWindowMC H W kH kW cp.2,
        K cp.1 c' (kernelCoordMC kH kW cp.2 q).1
          (kernelCoordMC kH kW cp.2 q).2 * x (c', q) := by
  unfold conv2DMC; rfl

/-- When the bottom-right channel slice of `K` is masked to the identity matrix, `rawConv2DMC`
coincides with `conv2DMC`. -/
theorem rawConv2DMC_eq_conv2DMC {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    {K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ}
    (hK : ∀ c c' : Fin C, K c c' (lastFin kH) (lastFin kW) = if c = c' then 1 else 0)
    (x : (Fin C × Fin H × Fin W) → ℝ) :
    rawConv2DMC K x = conv2DMC K x := by
  funext ⟨c, p⟩
  rw [rawConv2DMC_def, conv2DMC_def, Finset.sum_add_distrib]
  congr 1
  simp only [hK, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private def invConv2DMCAux {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (y : (Fin C × Fin H × Fin W) → ℝ) (d : ℕ) (cp : Fin C × Fin H × Fin W) : ℝ :=
  y cp - ∑ c' : Fin C, ∑ q ∈ causalWindowMC H W kH kW cp.2,
    if _h : q.1.val + q.2.val < d then
      K cp.1 c' (kernelCoordMC kH kW cp.2 q).1
        (kernelCoordMC kH kW cp.2 q).2 *
        invConv2DMCAux K y (q.1.val + q.2.val) (c', q)
    else 0
termination_by d

/-- Explicit multi-channel inverse convolution computed by forward substitution along spatial
anti-diagonals `p.1 + p.2` across all channels. -/
def invConv2DMC {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (y : (Fin C × Fin H × Fin W) → ℝ) (cp : Fin C × Fin H × Fin W) : ℝ :=
  invConv2DMCAux K y (cp.2.1.val + cp.2.2.val + 1) cp

/-- Recursive forward-substitution characterization of `invConv2DMC`. -/
theorem invConv2DMC_eq {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (y : (Fin C × Fin H × Fin W) → ℝ) (cp : Fin C × Fin H × Fin W) :
    invConv2DMC K y cp =
      y cp - ∑ c' : Fin C, ∑ q ∈ causalWindowMC H W kH kW cp.2,
        K cp.1 c' (kernelCoordMC kH kW cp.2 q).1
          (kernelCoordMC kH kW cp.2 q).2 * invConv2DMC K y (c', q) := by
  unfold invConv2DMC
  conv_lhs => rw [invConv2DMCAux]
  congr 1
  refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  have hlt := Nat.lt_succ_of_lt (antiDiag_lt_of_mem_causalWindowMC hq)
  rw [dite_eq_left hlt]
  congr 1; rw [invConv2DMCAux, invConv2DMCAux]; congr 1
  refine Finset.sum_congr rfl fun c'' _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_lt := antiDiag_lt_of_mem_causalWindowMC hr
  rw [dite_eq_left hr_lt, dite_eq_left (Nat.lt_succ_of_lt hr_lt)]

/-- Right inverse identity for multi-channel convolution: `conv2DMC K (invConv2DMC K y) = y`. -/
@[simp]
theorem conv2DMC_invConv2DMC {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (y : (Fin C × Fin H × Fin W) → ℝ) :
    conv2DMC K (invConv2DMC K y) = y := by
  funext cp
  rw [conv2DMC_def, invConv2DMC_eq, sub_add_cancel]

private theorem invConv2DMC_conv2DMC_aux {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (x : (Fin C × Fin H × Fin W) → ℝ) :
    ∀ d : ℕ, ∀ cp : Fin C × Fin H × Fin W, cp.2.1.val + cp.2.2.val = d →
      invConv2DMC K (conv2DMC K x) cp = x cp := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro cp hcp
    rw [invConv2DMC_eq, conv2DMC_def]
    have hsum :
        (∑ c' : Fin C, ∑ q ∈ causalWindowMC H W kH kW cp.2,
          K cp.1 c' (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2 *
            invConv2DMC K (conv2DMC K x) (c', q)) =
        ∑ c' : Fin C, ∑ q ∈ causalWindowMC H W kH kW cp.2,
          K cp.1 c' (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2 *
            x (c', q) := by
      refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
      rw [ih (q.1.val + q.2.val) (hcp ▸ antiDiag_lt_of_mem_causalWindowMC hq) (c', q) rfl]
    rw [hsum, add_sub_cancel_right]

/-- Left inverse identity for multi-channel convolution: `invConv2DMC K (conv2DMC K x) = x`. -/
@[simp]
theorem invConv2DMC_conv2DMC {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (x : (Fin C × Fin H × Fin W) → ℝ) :
    invConv2DMC K (conv2DMC K x) = x :=
  funext fun cp ↦ invConv2DMC_conv2DMC_aux K x _ cp rfl

/-- Multi-channel causal convolution `conv2DMC K` bundled as a continuous linear equivalence on
`(Fin C × Fin H × Fin W) → ℝ`. -/
noncomputable def convMCCLE {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ) :
    ((Fin C × Fin H × Fin W) → ℝ) ≃L[ℝ] ((Fin C × Fin H × Fin W) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := conv2DMC K
      invFun := invConv2DMC K
      left_inv := invConv2DMC_conv2DMC K
      right_inv := conv2DMC_invConv2DMC K
      map_add' := fun x₁ x₂ ↦ funext fun cp ↦ by
        simp only [conv2DMC_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun s x ↦ funext fun cp ↦ by
        simp only [conv2DMC_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [mul_add, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring }

@[simp]
theorem convMCCLE_apply {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (x : (Fin C × Fin H × Fin W) → ℝ) :
    convMCCLE K x = conv2DMC K x := by
  unfold convMCCLE; rfl

@[simp]
theorem convMCCLE_symm_apply {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (y : (Fin C × Fin H × Fin W) → ℝ) :
    (convMCCLE K).symm y = invConv2DMC K y := by
  unfold convMCCLE; rfl

private def backpropInputGradMCAux {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (gX : (Fin C × Fin H × Fin W) → ℝ) (d : ℕ) (cp : Fin C × Fin H × Fin W) : ℝ :=
  gX cp - ∑ c' : Fin C, ∑ q ∈ adjointCausalWindowMC H W kH kW cp.2,
    if _h : H + W - (q.1.val + q.2.val) < d then
      K c' cp.1 (kernelCoordMC kH kW q cp.2).1
        (kernelCoordMC kH kW q cp.2).2 *
        backpropInputGradMCAux K gX (H + W - (q.1.val + q.2.val)) (c', q)
    else 0
termination_by d

/-- Multi-channel adjoint backpropagation for input gradients, sweeping anti-diagonals in
reverse from `d = H + W - 2` down to `0` across all channels `C`. -/
def backpropInputGradMC {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (gX : (Fin C × Fin H × Fin W) → ℝ) (cp : Fin C × Fin H × Fin W) : ℝ :=
  backpropInputGradMCAux K gX (H + W - (cp.2.1.val + cp.2.2.val) + 1) cp

/-- Recursive reverse anti-diagonal characterization of `backpropInputGradMC`. -/
theorem backpropInputGradMC_eq {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (gX : (Fin C × Fin H × Fin W) → ℝ) (cp : Fin C × Fin H × Fin W) :
    backpropInputGradMC K gX cp =
      gX cp - ∑ c' : Fin C, ∑ q ∈ adjointCausalWindowMC H W kH kW cp.2,
        K c' cp.1 (kernelCoordMC kH kW q cp.2).1
          (kernelCoordMC kH kW q cp.2).2 * backpropInputGradMC K gX (c', q) := by
  unfold backpropInputGradMC
  conv_lhs => rw [backpropInputGradMCAux]
  congr 1
  refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  have hs := sub_antiDiag_lt (antiDiag_lt_of_mem_adjointCausalWindowMC hq)
  rw [dite_eq_left (by omega)]
  congr 1; rw [backpropInputGradMCAux, backpropInputGradMCAux]; congr 1
  refine Finset.sum_congr rfl fun c'' _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_s := sub_antiDiag_lt (antiDiag_lt_of_mem_adjointCausalWindowMC hr)
  rw [dite_eq_left (by omega), dite_eq_left (by omega)]

/-- Multi-channel adjoint backpropagation for kernel weight gradients, vanishing at the fixed
`(0, 0)`-offset slice `(lastFin kH, lastFin kW)`. -/
def backpropWeightGradMC {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (x gX : (Fin C × Fin H × Fin W) → ℝ) (c c' : Fin C) (a : Fin kH × Fin kW) : ℝ :=
  if a = (lastFin kH, lastFin kW) then 0
  else
    - ∑ p : Fin H × Fin W, backpropInputGradMC K gX (c, p) *
        ∑ r ∈ (causalWindowMC H W kH kW p).filter
          (fun r ↦ kernelCoordMC kH kW p r = a), x (c', r)

/-- Definitional unfolding of `backpropWeightGradMC`. -/
theorem backpropWeightGradMC_def {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (x gX : (Fin C × Fin H × Fin W) → ℝ) (c c' : Fin C) (a : Fin kH × Fin kW) :
    backpropWeightGradMC K x gX c c' a =
      if a = (lastFin kH, lastFin kW) then 0
      else
        - ∑ p : Fin H × Fin W, backpropInputGradMC K gX (c, p) *
            ∑ r ∈ (causalWindowMC H W kH kW p).filter
              (fun r ↦ kernelCoordMC kH kW p r = a), x (c', r) := by
  unfold backpropWeightGradMC; rfl

/-- Multi-channel weight gradients vanish on the fixed `(0, 0)`-offset identity slice
`(lastFin kH, lastFin kW)`. -/
theorem backpropWeightGradMC_of_last {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (x gX : (Fin C × Fin H × Fin W) → ℝ) (c c' : Fin C)
    {a : Fin kH × Fin kW} (ha : a = (lastFin kH, lastFin kW)) :
    backpropWeightGradMC K x gX c c' a = 0 := by
  rw [backpropWeightGradMC_def]; simp [ha]

/-- Multi-channel adjoint identity: pairing `conv2DMC K u` with `backpropInputGradMC K gX`
equals pairing `u` with `gX`. -/
theorem dotProduct_conv2DMC_backpropInputGradMC {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (u gX : (Fin C × Fin H × Fin W) → ℝ) :
    ∑ cp : Fin C × Fin H × Fin W, conv2DMC K u cp * backpropInputGradMC K gX cp =
      ∑ cp : Fin C × Fin H × Fin W, u cp * gX cp := by
  have hconv : ∀ cp, conv2DMC K u cp * backpropInputGradMC K gX cp =
      u cp * backpropInputGradMC K gX cp +
        ∑ cq : Fin C × Fin H × Fin W, if cq.2 ∈ causalWindowMC H W kH kW cp.2 then
          K cp.1 cq.1 (kernelCoordMC kH kW cp.2 cq.2).1
            (kernelCoordMC kH kW cp.2 cq.2).2 * u cq * backpropInputGradMC K gX cp
        else 0 := fun cp ↦ by
    rw [conv2DMC_def, add_mul, Finset.sum_mul]
    congr 1; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [Finset.sum_mul, sum_eq_sum_ite]
  simp_rw [hconv, Finset.sum_add_distrib]
  have hswap :
      (∑ cp : Fin C × Fin H × Fin W, ∑ cq : Fin C × Fin H × Fin W,
        if cq.2 ∈ causalWindowMC H W kH kW cp.2 then
          K cp.1 cq.1 (kernelCoordMC kH kW cp.2 cq.2).1
            (kernelCoordMC kH kW cp.2 cq.2).2 * u cq * backpropInputGradMC K gX cp
        else 0) =
      ∑ cq : Fin C × Fin H × Fin W, u cq *
        ∑ c : Fin C, ∑ p ∈ adjointCausalWindowMC H W kH kW cq.2,
          K c cq.1 (kernelCoordMC kH kW p cq.2).1 (kernelCoordMC kH kW p cq.2).2 *
            backpropInputGradMC K gX (c, p) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun cq _ ↦ ?_
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs =>
      rw [Finset.mul_sum]
      arg 2; ext c; rw [Finset.mul_sum, sum_eq_sum_ite]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : cq.2 ∈ causalWindowMC H W kH kW p
    · have h' := mem_adjointCausalWindowMC_iff_mem_causalWindowMC.mpr h
      simp only [h, h', ↓reduceIte]; ring
    · have h' : p ∉ adjointCausalWindowMC H W kH kW cq.2 :=
        fun hp ↦ h (mem_adjointCausalWindowMC_iff_mem_causalWindowMC.mp hp)
      simp only [h, h', ↓reduceIte]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun cq _ ↦ ?_
  rw [← mul_add, backpropInputGradMC_eq, sub_add_cancel]

/-- Multi-channel VJP equivalence: pairing `gX` with `invConv2DMC K v` equals pairing
`backpropInputGradMC K gX` with `v`. -/
theorem dotProduct_invConv2DMC_eq_backpropInputGradMC {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ)
    (gX v : (Fin C × Fin H × Fin W) → ℝ) :
    ∑ cp : Fin C × Fin H × Fin W, gX cp * invConv2DMC K v cp =
      ∑ cp : Fin C × Fin H × Fin W, backpropInputGradMC K gX cp * v cp := by
  have hadj := dotProduct_conv2DMC_backpropInputGradMC K (invConv2DMC K v) gX
  rw [conv2DMC_invConv2DMC] at hadj
  simpa [mul_comm] using hadj.symm

/-- Exact loss-gradient equivalence for multi-channel input gradients: `backpropInputGradMC`
computes the Fréchet partial derivative of `y' ↦ L (invConv2DMC K y')`. -/
theorem backpropInputGradMC_eq_inputLossGradMC {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ) (y : (Fin C × Fin H × Fin W) → ℝ)
    {L : ((Fin C × Fin H × Fin W) → ℝ) → ℝ} {dL : ((Fin C × Fin H × Fin W) → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt L dL (invConv2DMC K y)) (cp : Fin C × Fin H × Fin W) :
    backpropInputGradMC K (fun cq ↦ dL (Pi.single cq 1)) cp =
      fderiv ℝ (fun y' ↦ L (invConv2DMC K y')) y (Pi.single cp 1) := by
  have hfun : ((convMCCLE K).symm.toContinuousLinearMap :
      ((Fin C × Fin H × Fin W) → ℝ) → ((Fin C × Fin H × Fin W) → ℝ)) = invConv2DMC K :=
    funext fun y' ↦ convMCCLE_symm_apply K y'
  have hinv : HasFDerivAt (invConv2DMC K) (convMCCLE K).symm.toContinuousLinearMap y := by
    rw [← hfun]; exact (convMCCLE K).symm.toContinuousLinearMap.hasFDerivAt
  have hcomp : HasFDerivAt (fun y' ↦ L (invConv2DMC K y'))
      (dL.comp (convMCCLE K).symm.toContinuousLinearMap) y := hL.comp y hinv
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hvec : (convMCCLE K).symm.toContinuousLinearMap (Pi.single cp 1) =
      ∑ cq : Fin C × Fin H × Fin W,
        invConv2DMC K (Pi.single cp 1) cq • Pi.single (M := fun _ ↦ ℝ) cq (1 : ℝ) := by
    conv_lhs => rw [pi_eq_sum_univ' ((convMCCLE K).symm.toContinuousLinearMap (Pi.single cp 1))]
    refine Finset.sum_congr rfl fun cq _ ↦ ?_
    change ((convMCCLE K).symm (Pi.single cp 1) cq) • Pi.single (M := fun _ ↦ ℝ) cq (1 : ℝ) = _
    rw [convMCCLE_symm_apply]
  rw [hvec, map_sum]
  have hv := dotProduct_invConv2DMC_eq_backpropInputGradMC K
    (fun cq ↦ dL (Pi.single cq 1)) (Pi.single cp (1 : ℝ))
  rw [sum_mul_single (backpropInputGradMC K (fun r ↦ dL (Pi.single r 1))) cp] at hv
  rw [← hv]
  exact Finset.sum_congr rfl fun cq _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma differentiableAt_invConv2DMC_perturb {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ) (y : (Fin C × Fin H × Fin W) → ℝ)
    (c c' : Fin C) (a : Fin kH × Fin kW) :
    ∀ d : ℕ, ∀ cp : Fin C × Fin H × Fin W, cp.2.1.val + cp.2.2.val = d →
      DifferentiableAt ℝ (fun t : ℝ ↦ invConv2DMC (fun c₁ c₂ ↦
        if c₁ = c ∧ c₂ = c' then K c₁ c₂ + t • Matrix.single a.1 a.2 1
        else K c₁ c₂) y cp) 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro cp hcp
    have heq : (fun t : ℝ ↦ invConv2DMC (fun c₁ c₂ ↦
        if c₁ = c ∧ c₂ = c' then K c₁ c₂ + t • Matrix.single a.1 a.2 1
        else K c₁ c₂) y cp) =
      fun t : ℝ ↦ y cp - ∑ c₂ : Fin C, ∑ q ∈ causalWindowMC H W kH kW cp.2,
        (if cp.1 = c ∧ c₂ = c' then
          K cp.1 c₂ (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2 +
            t * Matrix.single a.1 a.2 (1 : ℝ)
              (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2
        else K cp.1 c₂ (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2) *
          invConv2DMC (fun c₁ c₂ ↦
            if c₁ = c ∧ c₂ = c' then K c₁ c₂ + t • Matrix.single a.1 a.2 1
            else K c₁ c₂) y (c₂, q) := by
      funext t; rw [invConv2DMC_eq]
      refine congrArg (y cp - ·)
        (Finset.sum_congr rfl fun c₂ _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_)
      split_ifs <;> simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [heq]
    refine (DifferentiableAt.fun_sum fun c₂ _ ↦ DifferentiableAt.fun_sum fun q hq ↦ ?_).const_sub
      (y cp)
    have hK : DifferentiableAt ℝ (fun t : ℝ ↦
        if cp.1 = c ∧ c₂ = c' then
          K cp.1 c₂ (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2 +
            t * Matrix.single a.1 a.2 (1 : ℝ)
              (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2
        else K cp.1 c₂ (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2) 0 := by
      split_ifs
      · exact (differentiableAt_const _).add (differentiableAt_id.mul_const _)
      · exact differentiableAt_const _
    exact hK.mul
      (ih (q.1.val + q.2.val) (hcp ▸ antiDiag_lt_of_mem_causalWindowMC hq) (c₂, q) rfl)

/-- Exact directional loss-gradient equivalence for multi-channel kernel weights:
`backpropWeightGradMC K (invConv2DMC K y) gX c c' a` equals the derivative at `t = 0` of
`t ↦ L (invConv2DMC K_t y)` under perturbing `K c c'` by `t • Matrix.single a.1 a.2 1`. -/
theorem backpropWeightGradMC_eq_weightLossGradMC {C H W kH kW : ℕ} [NeZero kH] [NeZero kW]
    (K : Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ) (y : (Fin C × Fin H × Fin W) → ℝ)
    {L : ((Fin C × Fin H × Fin W) → ℝ) → ℝ} {dL : ((Fin C × Fin H × Fin W) → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivAt L dL (invConv2DMC K y)) (c c' : Fin C) (a : Fin kH × Fin kW) :
    backpropWeightGradMC K (invConv2DMC K y) (fun cq ↦ dL (Pi.single cq 1)) c c' a =
      deriv (fun t : ℝ ↦ L (invConv2DMC (fun c₁ c₂ ↦
        if c₁ = c ∧ c₂ = c' then K c₁ c₂ + t • Matrix.single a.1 a.2 1
        else K c₁ c₂) y)) 0 := by
  let Kt : ℝ → Fin C → Fin C → Matrix (Fin kH) (Fin kW) ℝ := fun t c₁ c₂ ↦
    if c₁ = c ∧ c₂ = c' then K c₁ c₂ + t • Matrix.single a.1 a.2 1 else K c₁ c₂
  have hK0 : Kt 0 = K := by funext c₁ c₂; simp [Kt]
  let xt : ℝ → (Fin C × Fin H × Fin W) → ℝ := fun t ↦ invConv2DMC (Kt t) y
  let dx : (Fin C × Fin H × Fin W) → ℝ := fun cp ↦ deriv (fun t ↦ xt t cp) 0
  have hxt0 : xt 0 = invConv2DMC K y := by simp [xt, hK0]
  have hxt_deriv : HasDerivAt xt dx 0 := hasDerivAt_pi.mpr fun cp ↦
    (differentiableAt_invConv2DMC_perturb K y c c' a _ cp rfl).hasDerivAt
  have hL_deriv : HasDerivAt (fun t ↦ L (xt t)) (dL dx) 0 := by
    rw [← hxt0] at hL; exact hL.comp_hasDerivAt 0 hxt_deriv
  rw [show (fun t : ℝ ↦ L (invConv2DMC (Kt t) y)) = fun t ↦ L (xt t) from rfl, hL_deriv.deriv]
  have hdL : dL dx = ∑ cp : Fin C × Fin H × Fin W, dx cp * dL (Pi.single cp 1) := by
    conv_lhs => rw [pi_eq_sum_univ' dx, map_sum]
    exact Finset.sum_congr rfl fun cp _ ↦ by rw [map_smul, smul_eq_mul]
  have hconv_dx : ∀ cp : Fin C × Fin H × Fin W, conv2DMC K dx cp =
      if cp.1 = c then
        - ∑ r ∈ (causalWindowMC H W kH kW cp.2).filter
            (fun r ↦ kernelCoordMC kH kW cp.2 r = a), invConv2DMC K y (c', r)
      else 0 := by
    intro cp
    have hconst : HasDerivAt (fun t : ℝ ↦ conv2DMC (Kt t) (xt t) cp) 0 0 := by
      have hfn : (fun t : ℝ ↦ conv2DMC (Kt t) (xt t) cp) = fun _ ↦ y cp :=
        funext fun t ↦ congrFun (conv2DMC_invConv2DMC (Kt t) y) cp
      rw [hfn]; exact hasDerivAt_const (0 : ℝ) (y cp)
    have hexp : HasDerivAt (fun t : ℝ ↦ conv2DMC (Kt t) (xt t) cp)
        (dx cp + ∑ c₂ : Fin C, ∑ q ∈ causalWindowMC H W kH kW cp.2,
          ((if cp.1 = c ∧ c₂ = c' then
              Matrix.single a.1 a.2 (1 : ℝ)
                (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2
            else 0) * invConv2DMC K y (c₂, q) +
            K cp.1 c₂ (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2 *
              dx (c₂, q))) 0 := by
      have hfn : (fun t : ℝ ↦ conv2DMC (Kt t) (xt t) cp) = fun t ↦ xt t cp +
          ∑ c₂ : Fin C, ∑ q ∈ causalWindowMC H W kH kW cp.2,
            (if cp.1 = c ∧ c₂ = c' then
              K cp.1 c₂ (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2 +
                t * Matrix.single a.1 a.2 (1 : ℝ)
                  (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2
            else K cp.1 c₂ (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2) *
              xt t (c₂, q) := by
        funext t; rw [conv2DMC_def]; congr 1
        refine Finset.sum_congr rfl fun c₂ _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        dsimp only [Kt]
        split_ifs <;> simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hfn]
      refine (hasDerivAt_pi.mp hxt_deriv cp).add (HasDerivAt.fun_sum fun c₂ _ ↦
        HasDerivAt.fun_sum fun q _ ↦ ?_)
      have hK' : HasDerivAt (fun t : ℝ ↦
          if cp.1 = c ∧ c₂ = c' then
            K cp.1 c₂ (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2 +
              t * Matrix.single a.1 a.2 (1 : ℝ)
                (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2
          else K cp.1 c₂ (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2)
          (if cp.1 = c ∧ c₂ = c' then
            Matrix.single a.1 a.2 (1 : ℝ)
              (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2
          else 0) 0 := by
        split_ifs
        · exact (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).congr_deriv (one_mul _)
        · exact hasDerivAt_const (0 : ℝ) _
      have hmul := hK'.mul (hasDerivAt_pi.mp hxt_deriv (c₂, q))
      exact hmul.congr_deriv (by split_ifs <;> simp [← hxt0])
    have hzero := hexp.unique hconst
    simp only [Finset.sum_add_distrib] at hzero
    rw [conv2DMC_def]
    have hsolve : dx cp + ∑ c₂ : Fin C, ∑ q ∈ causalWindowMC H W kH kW cp.2,
        K cp.1 c₂ (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2 *
          dx (c₂, q) =
        - ∑ c₂ : Fin C, ∑ q ∈ causalWindowMC H W kH kW cp.2,
          (if cp.1 = c ∧ c₂ = c' then
            Matrix.single a.1 a.2 (1 : ℝ)
              (kernelCoordMC kH kW cp.2 q).1 (kernelCoordMC kH kW cp.2 q).2
          else 0) * invConv2DMC K y (c₂, q) := by
      linarith
    rw [hsolve]
    by_cases hc : cp.1 = c
    · simp only [hc, ↓reduceIte, true_and]
      congr 1
      rw [Finset.sum_eq_single c' (fun c₂ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ c') h)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Matrix.single_apply]
      by_cases hq : kernelCoordMC kH kW cp.2 q = a
      · subst hq; simp
      · simp [hq, show ¬ (a.1 = (kernelCoordMC kH kW cp.2 q).1 ∧
          a.2 = (kernelCoordMC kH kW cp.2 q).2) from
          fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1.symm h2.symm)]
    · simp [hc]
  have hadj := dotProduct_conv2DMC_backpropInputGradMC K dx (fun cq ↦ dL (Pi.single cq 1))
  rw [hdL, ← hadj]
  simp_rw [hconv_dx]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [backpropWeightGradMC_def]
  split_ifs with ha
  · subst ha
    have hemp : ∀ p : Fin H × Fin W, (causalWindowMC H W kH kW p).filter
        (fun r ↦ kernelCoordMC kH kW p r = (lastFin kH, lastFin kW)) = ∅ := fun p ↦
      Finset.filter_eq_empty_iff.mpr fun _ hr ↦
        kernelCoordMC_ne_last_of_mem_causalWindowMC kH kW hr
    simp [hemp]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Single-channel specialization (`C = 1, H = W = m, kH = kW = k`) of `conv2DMC` equals
`conv2D`. -/
theorem singleChannel_conv2DMC_eq {m k : ℕ} [NeZero k]
    (K : Fin 1 → Fin 1 → Matrix (Fin k) (Fin k) ℝ)
    (x : (Fin 1 × Fin m × Fin m) → ℝ) (p : Fin m × Fin m) :
    conv2DMC K x (0, p) = conv2D (K 0 0) (fun q ↦ x (0, q)) p := by
  rw [conv2DMC_def, conv2D_def, Fin.sum_univ_one]; simp

/-- Single-channel specialization (`C = 1, H = W = m, kH = kW = k`) of `invConv2DMC` equals
`invConv2D`. -/
theorem singleChannel_invConv2DMC_eq {m k : ℕ} [NeZero k]
    (K : Fin 1 → Fin 1 → Matrix (Fin k) (Fin k) ℝ)
    (y : (Fin 1 × Fin m × Fin m) → ℝ) (p : Fin m × Fin m) :
    invConv2DMC K y (0, p) = invConv2D (K 0 0) (fun q ↦ y (0, q)) p := by
  have hconv : conv2D (K 0 0) (fun q ↦ invConv2DMC K y (0, q)) = fun q ↦ y (0, q) := by
    funext q
    rw [← singleChannel_conv2DMC_eq K (invConv2DMC K y) q]
    exact congrFun (conv2DMC_invConv2DMC K y) (0, q)
  have hinv := congrFun (congrArg (invConv2D (K 0 0)) hconv) p
  rwa [invConv2D_conv2D] at hinv

/-- Single-channel specialization (`C = 1, H = W = m, kH = kW = k`) of `backpropInputGradMC`
equals `backpropInputGrad`. -/
theorem singleChannel_backpropInputGradMC_eq {m k : ℕ} [NeZero k]
    (K : Fin 1 → Fin 1 → Matrix (Fin k) (Fin k) ℝ)
    (gX : (Fin 1 × Fin m × Fin m) → ℝ) (p : Fin m × Fin m) :
    backpropInputGradMC K gX (0, p) = backpropInputGrad (K 0 0) (fun q ↦ gX (0, q)) p := by
  let u : (Fin 1 × Fin m × Fin m) → ℝ := fun cq ↦ invConv2D (K 0 0) (Pi.single p 1) cq.2
  have hadj := dotProduct_conv2DMC_backpropInputGradMC K u gX
  conv_lhs at hadj => rw [Fintype.sum_prod_type, Fin.sum_univ_one]
  conv_rhs at hadj => rw [Fintype.sum_prod_type, Fin.sum_univ_one]
  have hlhs : (∑ q : Fin m × Fin m,
      conv2DMC K u (0, q) * backpropInputGradMC K gX (0, q)) =
      backpropInputGradMC K gX (0, p) := by
    have hc : ∀ q : Fin m × Fin m,
        conv2DMC K u (0, q) = (Pi.single p (1 : ℝ) : (Fin m × Fin m) → ℝ) q := fun q ↦ by
      rw [singleChannel_conv2DMC_eq]
      exact congrFun (conv2D_invConv2D (K 0 0) (Pi.single p 1)) q
    simp [hc, Pi.single_apply]
  have hrhs : (∑ q : Fin m × Fin m, u (0, q) * gX (0, q)) =
      backpropInputGrad (K 0 0) (fun q ↦ gX (0, q)) p := by
    have hv := dotProduct_invConv2D_eq_backpropInputGrad (K 0 0)
      (fun q ↦ gX (0, q)) (Pi.single p (1 : ℝ))
    rw [sum_mul_single (backpropInputGrad (K 0 0) (fun r ↦ gX (0, r))) p] at hv
    simpa [u, mul_comm] using hv
  rw [hlhs, hrhs] at hadj
  exact hadj

/-- Single-channel specialization (`C = 1, H = W = m, kH = kW = k`) of `backpropWeightGradMC`
equals `backpropWeightGrad`. -/
theorem singleChannel_backpropWeightGradMC_eq {m k : ℕ} [NeZero k]
    (K : Fin 1 → Fin 1 → Matrix (Fin k) (Fin k) ℝ)
    (x gX : (Fin 1 × Fin m × Fin m) → ℝ) (a : Fin k × Fin k) :
    backpropWeightGradMC K x gX 0 0 a =
      backpropWeightGrad (K 0 0) (fun q ↦ x (0, q)) (fun q ↦ gX (0, q)) a := by
  rw [backpropWeightGradMC_def, backpropWeightGrad_def]
  simp [singleChannel_backpropInputGradMC_eq]

/-! ### 4. Anti-Diagonal Parallelism, Complexity Bounds, and Literal Algorithm 1 Loop -/

/-- The `d`-th anti-diagonal slice of pixels `p : Fin m × Fin m` satisfying
`p.1.val + p.2.val = d`. -/
def antiDiagSlice (m d : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p ↦ p.1.val + p.2.val = d

/-- Membership characterization of `antiDiagSlice`. -/
@[simp]
theorem mem_antiDiagSlice_iff {m d : ℕ} {p : Fin m × Fin m} :
    p ∈ antiDiagSlice m d ↔ p.1.val + p.2.val = d := by
  unfold antiDiagSlice; simp

/-- The `d`-th anti-diagonal slice is nonempty if and only if `0 < m` and `d ≤ 2 * m - 2`,
establishing `2 * m - 1` sequential anti-diagonal steps. -/
theorem antiDiagSlice_nonempty_iff (m d : ℕ) :
    (antiDiagSlice m d).Nonempty ↔ 0 < m ∧ d ≤ 2 * m - 2 := by
  constructor
  · rintro ⟨p, hp⟩
    rw [mem_antiDiagSlice_iff] at hp
    have h1 := p.1.isLt; have h2 := p.2.isLt
    exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) h1, by omega⟩
  · rintro ⟨hm, hd⟩
    by_cases hdm : d < m
    · exact ⟨(⟨d, hdm⟩, ⟨0, hm⟩), by simp⟩
    · refine ⟨(⟨m - 1, Nat.sub_lt hm one_pos⟩, ⟨d - (m - 1), by omega⟩), ?_⟩
      simp only [mem_antiDiagSlice_iff]; omega

/-- Thread-level independence on each anti-diagonal synchronization barrier: distinct pixels
`p ≠ q` on `antiDiagSlice m d` satisfy `q ∉ causalWindow m k p`, `q ∉ adjointCausalWindow m k p`,
and `dxDy W y p q = 0`. -/
theorem antiDiag_independence {m k : ℕ} [NeZero k] {d : ℕ} {p q : Fin m × Fin m}
    (hp : p ∈ antiDiagSlice m d) (hq : q ∈ antiDiagSlice m d) (hne : p ≠ q)
    (W : Matrix (Fin k) (Fin k) ℝ) (y : (Fin m × Fin m) → ℝ) :
    q ∉ causalWindow m k p ∧ q ∉ adjointCausalWindow m k p ∧ dxDy W y p q = 0 := by
  rw [mem_antiDiagSlice_iff] at hp hq
  have hdiag : p.1.val + p.2.val = q.1.val + q.2.val := hp.trans hq.symm
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, dxDy_of_same_antiDiag_ne W y hdiag hne⟩
  · exact Nat.lt_irrefl _ (hdiag ▸ antiDiag_lt_of_mem_causalWindow hm)
  · exact Nat.lt_irrefl _ (hdiag ▸ antiDiag_lt_of_mem_adjointCausalWindow hm)

private lemma card_le_erase_last {m k : ℕ} [NeZero k] (s : Finset (Fin m × Fin m))
    (f : (Fin m × Fin m) → Fin k × Fin k)
    (hmap : ∀ q ∈ s, f q ≠ (lastFin k, lastFin k))
    (hinj : Set.InjOn f (s : Set (Fin m × Fin m))) :
    s.card ≤ k * k - 1 := by
  calc
    s.card ≤ (Finset.univ.erase (lastFin k, lastFin k) : Finset (Fin k × Fin k)).card :=
      Finset.card_le_card_of_injOn f
        (fun q hq ↦ Finset.mem_erase.mpr ⟨hmap q hq, Finset.mem_univ _⟩) hinj
    _ = k * k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]

/-- Per-pixel forward causal window cardinality bound: `|causalWindow m k p| ≤ k * k - 1`. -/
theorem card_causalWindow_le (m k : ℕ) (p : Fin m × Fin m) :
    (causalWindow m k p).card ≤ k * k - 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hemp : causalWindow m 0 p = ∅ := by ext q; simp
    rw [hemp, Finset.card_empty]
  · have : NeZero k := ⟨Nat.ne_of_gt hk⟩
    refine card_le_erase_last (causalWindow m k p) (kernelCoord k p)
      (fun q hq ↦ kernelCoord_ne_last_of_mem_causalWindow k hq) fun q₁ hq₁ q₂ hq₂ heq ↦ ?_
    rw [Finset.mem_coe, mem_causalWindow_iff] at hq₁ hq₂
    have hv1 := congrArg (fun x : Fin k × Fin k ↦ x.1.val) heq
    have hv2 := congrArg (fun x : Fin k × Fin k ↦ x.2.val) heq
    simp only [kernelCoord_fst, kernelCoord_snd] at hv1 hv2
    have hq₁1 : q₁.1.val ≤ p.1.val := hq₁.1
    have hq₁2 : q₁.2.val ≤ p.2.val := hq₁.2.2.1
    have hq₂1 : q₂.1.val ≤ p.1.val := hq₂.1
    have hq₂2 : q₂.2.val ≤ p.2.val := hq₂.2.2.1
    ext <;> omega

/-- Per-pixel adjoint causal window cardinality bound:
`|adjointCausalWindow m k p| ≤ k * k - 1`. -/
theorem card_adjointCausalWindow_le (m k : ℕ) (p : Fin m × Fin m) :
    (adjointCausalWindow m k p).card ≤ k * k - 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hemp : adjointCausalWindow m 0 p = ∅ := by ext q; simp
    rw [hemp, Finset.card_empty]
  · have : NeZero k := ⟨Nat.ne_of_gt hk⟩
    refine card_le_erase_last (adjointCausalWindow m k p) (fun q ↦ kernelCoord k q p)
      (fun q hq ↦ kernelCoord_ne_last_of_mem_causalWindow k
        (mem_adjointCausalWindow_iff_mem_causalWindow.mp hq)) fun q₁ hq₁ q₂ hq₂ heq ↦ ?_
    rw [Finset.mem_coe, mem_adjointCausalWindow_iff] at hq₁ hq₂
    have hv1 := congrArg (fun x : Fin k × Fin k ↦ x.1.val) heq
    have hv2 := congrArg (fun x : Fin k × Fin k ↦ x.2.val) heq
    simp only [kernelCoord_fst, kernelCoord_snd] at hv1 hv2
    have hq₁1 : p.1.val ≤ q₁.1.val := hq₁.1
    have hq₁2 : p.2.val ≤ q₁.2.val := hq₁.2.2.1
    have hq₂1 : p.1.val ≤ q₂.1.val := hq₂.1
    have hq₂2 : p.2.val ≤ q₂.2.val := hq₂.2.2.1
    ext <;> omega

/-- Total sequential work bound across all `m * m` pixels: at most `m * m * (k * k - 1)`
causal-window operations. -/
theorem total_causalWindow_ops_le (m k : ℕ) :
    ∑ p : Fin m × Fin m, (causalWindow m k p).card ≤ m * m * (k * k - 1) := by
  calc
    ∑ p : Fin m × Fin m, (causalWindow m k p).card
      ≤ ∑ _p : Fin m × Fin m, (k * k - 1) :=
        Finset.sum_le_sum fun p _ ↦ card_causalWindow_le m k p
    _ = m * m * (k * k - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]

/-- Partition of any sum over `Fin m × Fin m` along the `2 * m - 1` sequential
anti-diagonals. -/
theorem antiDiag_partition_sum {α : Type*} [AddCommMonoid α] (m : ℕ)
    (f : (Fin m × Fin m) → α) :
    ∑ p : Fin m × Fin m, f p = ∑ d ∈ Finset.range (2 * m - 1), ∑ p ∈ antiDiagSlice m d, f p := by
  symm
  refine Finset.sum_fiberwise_of_maps_to (g := fun p ↦ p.1.val + p.2.val) ?_ f
  intro p _
  rw [Finset.mem_range]
  have h1 := p.1.isLt; have h2 := p.2.isLt
  omega

/-- Critical-path parallel span bound across the `2 * m - 1` sequential anti-diagonal steps:
summing the per-diagonal maximum adjoint-window work yields at most `(2 * m - 1) * (k * k - 1)`,
establishing an $O(m k^2)$ parallel span bound. -/
theorem antiDiag_criticalPath_ops_le (m k : ℕ) :
    ∑ d ∈ Finset.range (2 * m - 1),
      (antiDiagSlice m d).sup (fun p ↦ (adjointCausalWindow m k p).card) ≤
        (2 * m - 1) * (k * k - 1) := by
  calc
    ∑ d ∈ Finset.range (2 * m - 1),
        (antiDiagSlice m d).sup (fun p ↦ (adjointCausalWindow m k p).card)
      ≤ ∑ _d ∈ Finset.range (2 * m - 1), (k * k - 1) :=
        Finset.sum_le_sum fun d _ ↦ Finset.sup_le fun p _ ↦ card_adjointCausalWindow_le m k p
    _ = (2 * m - 1) * (k * k - 1) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Un-repaired single-channel forward-sweep input-gradient sum accumulating `gX p * W` over
in-bounds kernel offsets `o` with `o.1 ≤ p.1 ∧ o.2 ≤ p.2`. -/
def algo1LiteralInputGrad {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (gX : (Fin m × Fin m) → ℝ)
    (p : Fin m × Fin m) : ℝ :=
  ∑ o ∈ Finset.univ.filter (fun o : Fin k × Fin k ↦ o.1.val ≤ p.1.val ∧ o.2.val ≤ p.2.val),
    gX p * W
      ⟨k - 1 - o.1.val,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (NeZero.pos k) one_pos)⟩
      ⟨k - 1 - o.2.val,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (NeZero.pos k) one_pos)⟩

/-- Definitional unfolding of `algo1LiteralInputGrad`. -/
theorem algo1LiteralInputGrad_def {m k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (gX : (Fin m × Fin m) → ℝ)
    (p : Fin m × Fin m) :
    algo1LiteralInputGrad W gX p =
      ∑ o ∈ Finset.univ.filter (fun o : Fin k × Fin k ↦ o.1.val ≤ p.1.val ∧ o.2.val ≤ p.2.val),
        gX p * W
          ⟨k - 1 - o.1.val,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (NeZero.pos k) one_pos)⟩
          ⟨k - 1 - o.2.val,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (NeZero.pos k) one_pos)⟩ := by
  unfold algo1LiteralInputGrad; rfl

/-- Un-repaired single-channel forward-sweep kernel-gradient sum accumulating `gX p * x (p - a)`
over pixels `p` with `a.1 ≤ p.1 ∧ a.2 ≤ p.2`. -/
def algo1LiteralWeightGrad {m k : ℕ}
    (x gX : (Fin m × Fin m) → ℝ) (a : Fin k × Fin k) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ a.1.val ≤ p.1.val ∧ a.2.val ≤ p.2.val),
    gX p * x
      (⟨p.1.val - a.1.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.1.isLt⟩,
       ⟨p.2.val - a.2.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2.isLt⟩)

/-- Definitional unfolding of `algo1LiteralWeightGrad`. -/
theorem algo1LiteralWeightGrad_def {m k : ℕ}
    (x gX : (Fin m × Fin m) → ℝ) (a : Fin k × Fin k) :
    algo1LiteralWeightGrad x gX a =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ a.1.val ≤ p.1.val ∧ a.2.val ≤ p.2.val),
        gX p * x
          (⟨p.1.val - a.1.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.1.isLt⟩,
           ⟨p.2.val - a.2.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2.isLt⟩) := by
  unfold algo1LiteralWeightGrad; rfl

end Papers.arxiv_2410_14634
