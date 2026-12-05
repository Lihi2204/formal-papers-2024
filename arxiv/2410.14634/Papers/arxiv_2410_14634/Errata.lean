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
public import Papers.arxiv_2410_14634.ParallelBackprop
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Source Discrepancy Counterexamples and Intended-Domain Witnesses

Constructs concrete, non-degenerate counterexamples demonstrating why the literal un-repaired
statements of Theorem 1 (`the:dx_dy`), Theorem 2 (`eq:dx_dw`), and Algorithm 1 (`algo:bp_cuda`)
in Nagar and Varma (`arXiv:2410.14634v1`) fail on genuine convolution kernels and image grids,
together with joint intended-domain witnesses for the repaired theorems.

## Main declarations

* `Papers.arxiv_2410_14634.sampleKernel`: $2 \times 2$ convolution kernel with bottom-right
  weight `1` and non-zero causal weights `1 / 2`.
* `Papers.arxiv_2410_14634.theorem1_case2_counterexample`,
  `Papers.arxiv_2410_14634.theorem1_case3_counterexample`: refutations of the literal Case 2
  (`q ≰ p`) and Case 3 (`r ∈ Δ(p)`) formulas of Theorem `\ref{the:dx_dy}` and Supplementary
  Section `\ref{sec:proofs}` Theorem 1.
* `Papers.arxiv_2410_14634.theorem2_case1_counterexample`,
  `Papers.arxiv_2410_14634.theorem2_case2_counterexample`: refutations of the literal Case 1
  (`q ≤ a`) and Case 2 (`- x_{q-a}`) formulas of Theorem `\ref{eq:dx_dw}` and Supplementary
  Section `\ref{sec:proofs}` Theorem 2.
* `Papers.arxiv_2410_14634.algo1_inputGrad_counterexample`,
  `Papers.arxiv_2410_14634.algo1_weightGrad_counterexample_last`,
  `Papers.arxiv_2410_14634.algo1_weightGrad_counterexample_active`: refutations of the literal
  Algorithm `\ref{algo:bp_cuda}` loop formulas for both input and kernel weight gradients.
* `Papers.arxiv_2410_14634.intended_domain_joint_witness`: non-degenerate `3 × 3` quadratic-loss
  witness simultaneously verifying `rawConv2D = conv2D`, non-trivial gradients in
  `inputLossGrad_eq_sum_dxDy`, `weightLossGrad_eq_sum_dxDW`, `backpropInputGrad_eq_inputLossGrad`,
  and `backpropWeightGrad_eq_weightLossGrad`.

## Source correspondence

* `sections/3_inv_bpp.tex` (Theorems `\ref{the:dx_dy}`, `\ref{eq:dx_dw}`, Algorithm
  `\ref{algo:bp_cuda}`) and `supplement.tex` (Section `\ref{sec:proofs}`) in
  `arXiv:2410.14634v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_14634

/-! ### 1. Non-Degenerate Sample Convolution Kernel -/

/-- Non-degenerate $2 \times 2$ causal convolution kernel with normalized bottom-right entry
`1` and all causal off-corner weights `1 / 2`. -/
noncomputable def sampleKernel : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 1 / 2

theorem sampleKernel_def :
    sampleKernel = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 1 else 1 / 2 := by
  unfold sampleKernel; rfl

@[simp]
theorem sampleKernel_last : sampleKernel (lastFin 2) (lastFin 2) = 1 := by
  have h : lastFin 2 = 1 := Fin.ext (by simp [lastFin_val])
  rw [h, sampleKernel_def]
  simp

/-- On `sampleKernel`, `rawConv2D` coincides with `conv2D`. -/
theorem rawConv2D_sampleKernel {m : ℕ} (x : (Fin m × Fin m) → ℝ) :
    rawConv2D sampleKernel x = conv2D sampleKernel x :=
  rawConv2D_eq_conv2D sampleKernel_last x

/-- Identity-kernel `k × k` matrix having bottom-right entry `1` and all off-corner entries
`0`. -/
def unitDiagKernel (k : ℕ) [NeZero k] : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.single (lastFin k) (lastFin k) 1

/-- Definitional unfolding of `unitDiagKernel`. -/
theorem unitDiagKernel_def (k : ℕ) [NeZero k] :
    unitDiagKernel k = Matrix.single (lastFin k) (lastFin k) 1 := by
  unfold unitDiagKernel; rfl

@[simp]
theorem unitDiagKernel_last (k : ℕ) [NeZero k] :
    unitDiagKernel k (lastFin k) (lastFin k) = 1 := by
  simp [unitDiagKernel_def]

@[simp]
theorem unitDiagKernel_of_ne_last {k : ℕ} [NeZero k] {c : Fin k × Fin k}
    (hc : c ≠ (lastFin k, lastFin k)) :
    unitDiagKernel k c.1 c.2 = 0 := by
  rw [unitDiagKernel_def, Matrix.single_apply]
  have hnot : ¬ (lastFin k = c.1 ∧ lastFin k = c.2) :=
    fun ⟨h1, h2⟩ ↦ hc (Prod.ext h1.symm h2.symm)
  simp [hnot]

/-- On `unitDiagKernel k`, `rawConv2D` coincides with `conv2D`. -/
theorem rawConv2D_unitDiagKernel {m k : ℕ} [NeZero k] (x : (Fin m × Fin m) → ℝ) :
    rawConv2D (unitDiagKernel k) x = conv2D (unitDiagKernel k) x :=
  rawConv2D_eq_conv2D (unitDiagKernel_last k) x

/-- On `unitDiagKernel k`, `invConv2D` acts as the identity on every image `y`. -/
@[simp]
theorem invConv2D_unitDiagKernel {m k : ℕ} [NeZero k]
    (y : (Fin m × Fin m) → ℝ) (p : Fin m × Fin m) :
    invConv2D (unitDiagKernel k) y p = y p := by
  rw [invConv2D_eq]
  have hsum :
      ∑ q ∈ causalWindow m k p,
        unitDiagKernel k (kernelCoord k p q).1 (kernelCoord k p q).2 *
          invConv2D (unitDiagKernel k) y q = 0 :=
    Finset.sum_eq_zero fun q hq ↦ by
      rw [unitDiagKernel_of_ne_last (kernelCoord_ne_last_of_mem_causalWindow k hq), zero_mul]
  rw [hsum, sub_zero]

/-! ### 2. Counterexamples for Un-Repaired Input-Gradient Recurrence -/

/-- Counterexample refuting the reversed vanishing guard `¬ pixelLE q p → dxDy W y p q = 0` and
the base-case claim `q ≠ (0, 0) → dxDy W y (0, 0) q = 0`: on a `2 × 2` grid with `sampleKernel`
(`rawConv2D = conv2D`), taking `p = (0, 0)` and `q = (0, 1)` gives `¬ pixelLE q p`, yet
`dxDy sampleKernel y (0, 0) (0, 1) = -(1 / 2) ≠ 0`. -/
theorem theorem1_case2_counterexample (y : (Fin 2 × Fin 2) → ℝ) :
    ¬ pixelLE ((0, 1) : Fin 2 × Fin 2) (0, 0) ∧
      ((0, 1) : Fin 2 × Fin 2) ≠ (0, 0) ∧
      dxDy sampleKernel y (0, 0) (0, 1) = -(1 / 2) ∧
      dxDy sampleKernel y (0, 0) (0, 1) ≠ 0 := by
  have hnot : ¬ pixelLE ((0, 1) : Fin 2 × Fin 2) (0, 0) := by
    rw [pixelLE_iff]
    decide
  have hne : ((0, 1) : Fin 2 × Fin 2) ≠ (0, 0) := by decide
  have hlt : pixelLt ((0, 0) : Fin 2 × Fin 2) (0, 1) := by
    rw [pixelLt_iff]
    decide
  have hwin : causalWindow 2 2 ((0, 1) : Fin 2 × Fin 2) = {(0, 0)} := by
    ext r
    rw [mem_causalWindow_iff, Finset.mem_singleton]
    rcases r with ⟨r1, r2⟩
    fin_cases r1 <;> fin_cases r2 <;> decide
  have hdx : dxDy sampleKernel y (0, 0) (0, 1) = -(1 / 2) := by
    rw [dxDy_of_pixelLt sampleKernel y hlt, hwin, Finset.sum_singleton, dxDy_self, mul_one]
    have hkc : kernelCoord 2 ((0, 1) : Fin 2 × Fin 2) (0, 0) = (1, 0) := by
      ext <;> simp [kernelCoord_fst, kernelCoord_snd]
    rw [hkc, sampleKernel_def]
    simp
  refine ⟨hnot, hne, hdx, ?_⟩
  rw [hdx]
  norm_num

/-- Counterexample refuting summing over `r ∈ causalWindow m k p` rather than
`r ∈ causalWindow m k q` in the recursive input-Jacobian branch: at `p = (0, 0)` and `q = (0, 1)`
on a `2 × 2` grid, `pixelLt p q` holds and `causalWindow 2 2 p = ∅` (so any sum over
`r ∈ causalWindow 2 2 p` is `0`), whereas `dxDy sampleKernel y (0, 0) (0, 1) = -(1 / 2) ≠ 0`. -/
theorem theorem1_case3_counterexample (y : (Fin 2 × Fin 2) → ℝ) :
    pixelLt ((0, 0) : Fin 2 × Fin 2) (0, 1) ∧
      causalWindow 2 2 ((0, 0) : Fin 2 × Fin 2) = ∅ ∧
      dxDy sampleKernel y (0, 0) (0, 1) ≠ 0 := by
  have hlt : pixelLt ((0, 0) : Fin 2 × Fin 2) (0, 1) := by
    rw [pixelLt_iff]; decide
  have hemp : causalWindow 2 2 ((0, 0) : Fin 2 × Fin 2) = ∅ := causalWindow_origin 2 2
  exact ⟨hlt, hemp, (theorem1_case2_counterexample y).2.2.2⟩

/-! ### 3. Counterexamples for Un-Repaired Weight-Gradient Recurrence -/

/-- Counterexample refuting the unshifted vanishing guard `pixelLE q a → dxDW W y a q = 0`: on a
`3 × 3` image (`m = 3`) with the `3 × 3` unit-diagonal kernel `unitDiagKernel 3` (`m ≥ k`,
`rawConv2D = conv2D`) and unit input `y = fun _ ↦ 1`, at `q = (1, 1)` and `a = (1, 1)` (1-based
`(2, 2)` and `(2, 2)`) we have `pixelLE q a`, yet
`dxDW (unitDiagKernel 3) y (1, 1) (1, 1) = -1 ≠ 0`. -/
theorem theorem2_case1_counterexample :
    unitDiagKernel 3 (lastFin 3) (lastFin 3) = 1 ∧
      rawConv2D (m := 3) (unitDiagKernel 3) = conv2D (m := 3) (unitDiagKernel 3) ∧
      pixelLE ((1, 1) : Fin 3 × Fin 3) (1, 1) ∧
      dxDW (unitDiagKernel 3) (fun _ : Fin 3 × Fin 3 ↦ 1) (1, 1) (1, 1) = -1 ∧
      dxDW (unitDiagKernel 3) (fun _ : Fin 3 × Fin 3 ↦ 1) (1, 1) (1, 1) ≠ 0 := by
  have hle : pixelLE ((1, 1) : Fin 3 × Fin 3) (1, 1) := pixelLE_refl (1, 1)
  have ha : ((1, 1) : Fin 3 × Fin 3) ≠ (lastFin 3, lastFin 3) := by
    intro h
    have hv := congrArg (fun c : Fin 3 × Fin 3 ↦ c.1.val) h
    simp [lastFin_val] at hv
  have h1 : 3 - 1 - ((1 : Fin 3).val) < 3 := by simp
  have hdx : dxDW (unitDiagKernel 3) (fun _ : Fin 3 × Fin 3 ↦ 1) (1, 1) (1, 1) = -1 := by
    simpa using dxDW_at_offset (m := 3) (k := 3) (unitDiagKernel 3) (fun _ ↦ 1) ha h1 h1
  refine ⟨unitDiagKernel_last 3, funext rawConv2D_unitDiagKernel, hle, hdx, ?_⟩
  rw [hdx]
  norm_num

/-- Counterexample refuting the unshifted direct term `-x_{q - a}` when `a < q` strictly in both
coordinates: on a `3 × 3` image (`m = 3`) with `unitDiagKernel 3` (`k = 3`, `rawConv2D = conv2D`)
and unit input `y = fun _ ↦ 1` (so `x = invConv2D (unitDiagKernel 3) y = fun _ ↦ 1`), taking
0-based `a = (0, 0)` (1-based `(1, 1)`) and `q = (1, 1)` (1-based `(2, 2)`) satisfies strict
inequality in both coordinates (`0 < 1 ∧ 0 < 1`), makes all off-diagonal kernel weights vanish,
and places **both** the 1-based shift `(2, 2) - (1, 1) = (1, 1)` (0-based `(0, 0)`) and the
0-based shift `(1, 1) - (0, 0) = (1, 1)` strictly inside the image grid with `-x = -1 ≠ 0`,
whereas the true derivative is `dxDW (unitDiagKernel 3) y (0, 0) (1, 1) = 0`. -/
theorem theorem2_case2_counterexample :
    unitDiagKernel 3 (lastFin 3) (lastFin 3) = 1 ∧
      rawConv2D (m := 3) (unitDiagKernel 3) = conv2D (m := 3) (unitDiagKernel 3) ∧
      (((0 : Fin 3).val < (1 : Fin 3).val) ∧ ((0 : Fin 3).val < (1 : Fin 3).val)) ∧
      dxDW (unitDiagKernel 3) (fun _ : Fin 3 × Fin 3 ↦ 1) (0, 0) (1, 1) = 0 ∧
      -(invConv2D (unitDiagKernel 3) (fun _ : Fin 3 × Fin 3 ↦ 1) (0, 0)) ≠
        dxDW (unitDiagKernel 3) (fun _ : Fin 3 × Fin 3 ↦ 1) (0, 0) (1, 1) ∧
      -(invConv2D (unitDiagKernel 3) (fun _ : Fin 3 × Fin 3 ↦ 1) (1, 1)) ≠
        dxDW (unitDiagKernel 3) (fun _ : Fin 3 × Fin 3 ↦ 1) (0, 0) (1, 1) := by
  have hstrict : ((0 : Fin 3).val < (1 : Fin 3).val) ∧ ((0 : Fin 3).val < (1 : Fin 3).val) := by
    decide
  have hdx : dxDW (unitDiagKernel 3) (fun _ : Fin 3 × Fin 3 ↦ 1) (0, 0) (1, 1) = 0 :=
    dxDW_of_lt_offset (unitDiagKernel 3) (fun _ : Fin 3 × Fin 3 ↦ 1) (Or.inl (by decide))
  refine ⟨unitDiagKernel_last 3, funext rawConv2D_unitDiagKernel, hstrict, hdx, ?_, ?_⟩
  · rw [invConv2D_unitDiagKernel, hdx]
    norm_num
  · rw [invConv2D_unitDiagKernel, hdx]
    norm_num

/-! ### 4. Counterexamples for Un-Repaired Backpropagation Loop Updates -/

/-- Counterexample refuting `algo1LiteralInputGrad`: on a `2 × 2` image with `sampleKernel`
(`sampleKernel (lastFin 2) (lastFin 2) = 1`) and constant upstream gradient `gX = fun _ ↦ 1`, at
pixel `p = (1, 1)` the un-repaired loop produces `5 / 2`, whereas the true input gradient
`backpropInputGrad sampleKernel gX (1, 1)` equals `1`. -/
theorem algo1_inputGrad_counterexample :
    algo1LiteralInputGrad sampleKernel (fun _ : Fin 2 × Fin 2 ↦ 1) (1, 1) = 5 / 2 ∧
      backpropInputGrad sampleKernel (fun _ : Fin 2 × Fin 2 ↦ 1) (1, 1) = 1 ∧
      algo1LiteralInputGrad sampleKernel (fun _ : Fin 2 × Fin 2 ↦ 1) (1, 1) ≠
        backpropInputGrad sampleKernel (fun _ : Fin 2 × Fin 2 ↦ 1) (1, 1) := by
  have htrue : backpropInputGrad sampleKernel (fun _ : Fin 2 × Fin 2 ↦ 1) (1, 1) = 1 := by
    have hbr : ((1, 1) : Fin 2 × Fin 2) = (lastFin 2, lastFin 2) := by
      ext <;> simp [lastFin_val]
    rw [hbr, backpropInputGrad_bottomRight]
  have hlit :
      algo1LiteralInputGrad sampleKernel (fun _ : Fin 2 × Fin 2 ↦ 1) (1, 1) = 5 / 2 := by
    rw [algo1LiteralInputGrad_def]
    have hfilt : (Finset.univ.filter (fun o : Fin 2 × Fin 2 ↦
        o.1.val ≤ ((1 : Fin 2)).val ∧ o.2.val ≤ ((1 : Fin 2)).val)) = Finset.univ := by
      ext o
      rcases o with ⟨o1, o2⟩
      fin_cases o1 <;> fin_cases o2 <;> simp
    rw [hfilt, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, one_mul, sampleKernel_def,
      Matrix.of_apply]
    norm_num
  refine ⟨hlit, htrue, ?_⟩
  rw [hlit, htrue]
  norm_num

/-- Counterexample refuting `algo1LiteralWeightGrad` at the normalized bottom-right entry
`a = (1, 1)`: on a `2 × 2` image with `W = unitDiagKernel 2` (`W (lastFin 2) (lastFin 2) = 1`,
`rawConv2D W = conv2D W`), `y = fun _ ↦ 1`, `x = invConv2D W y`, and `gX = fun _ ↦ 1`, the
un-repaired loop produces `1` whereas the true weight gradient vanishes. -/
theorem algo1_weightGrad_counterexample_last :
    unitDiagKernel 2 (lastFin 2) (lastFin 2) = 1 ∧
      algo1LiteralWeightGrad (m := 2) (k := 2)
        (invConv2D (unitDiagKernel 2) (fun _ : Fin 2 × Fin 2 ↦ 1))
        (fun _ : Fin 2 × Fin 2 ↦ 1) (1, 1) = 1 ∧
      backpropWeightGrad (unitDiagKernel 2)
        (invConv2D (unitDiagKernel 2) (fun _ : Fin 2 × Fin 2 ↦ 1))
        (fun _ : Fin 2 × Fin 2 ↦ 1) (1, 1) = 0 ∧
      algo1LiteralWeightGrad (m := 2) (k := 2)
          (invConv2D (unitDiagKernel 2) (fun _ : Fin 2 × Fin 2 ↦ 1))
          (fun _ : Fin 2 × Fin 2 ↦ 1) (1, 1) ≠
        backpropWeightGrad (unitDiagKernel 2)
          (invConv2D (unitDiagKernel 2) (fun _ : Fin 2 × Fin 2 ↦ 1))
          (fun _ : Fin 2 × Fin 2 ↦ 1) (1, 1) := by
  have htrue :
      backpropWeightGrad (unitDiagKernel 2)
        (invConv2D (unitDiagKernel 2) (fun _ : Fin 2 × Fin 2 ↦ 1))
        (fun _ : Fin 2 × Fin 2 ↦ 1) (1, 1) = 0 :=
    backpropWeightGrad_of_last (unitDiagKernel 2) _ _ (by ext <;> simp [lastFin_val])
  have hlit :
      algo1LiteralWeightGrad (m := 2) (k := 2)
        (invConv2D (unitDiagKernel 2) (fun _ : Fin 2 × Fin 2 ↦ 1))
        (fun _ : Fin 2 × Fin 2 ↦ 1) (1, 1) = 1 := by
    rw [algo1LiteralWeightGrad_def]
    have hfilt : (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦
        ((1 : Fin 2)).val ≤ p.1.val ∧ ((1 : Fin 2)).val ≤ p.2.val)) = {(1, 1)} := by
      ext p
      rcases p with ⟨p1, p2⟩
      fin_cases p1 <;> fin_cases p2 <;> simp
    rw [hfilt, Finset.sum_singleton, invConv2D_unitDiagKernel]
    norm_num
  refine ⟨unitDiagKernel_last 2, hlit, htrue, ?_⟩
  rw [hlit, htrue]
  norm_num

/-- Counterexample refuting `algo1LiteralWeightGrad` at the active weight `a = (0, 0)`: on a
`2 × 2` image with `W = unitDiagKernel 2` (`W (lastFin 2) (lastFin 2) = 1`,
`rawConv2D W = conv2D W`), `y = fun _ ↦ 1`, `x = invConv2D W y`, and `gX = fun _ ↦ 1`, the
un-repaired loop yields `4` whereas the true weight gradient is `-1`. -/
theorem algo1_weightGrad_counterexample_active :
    unitDiagKernel 2 (lastFin 2) (lastFin 2) = 1 ∧
      algo1LiteralWeightGrad (m := 2) (k := 2)
        (invConv2D (unitDiagKernel 2) (fun _ : Fin 2 × Fin 2 ↦ 1))
        (fun _ : Fin 2 × Fin 2 ↦ 1) (0, 0) = 4 ∧
      backpropWeightGrad (unitDiagKernel 2)
        (invConv2D (unitDiagKernel 2) (fun _ : Fin 2 × Fin 2 ↦ 1))
        (fun _ : Fin 2 × Fin 2 ↦ 1) (0, 0) = -1 ∧
      algo1LiteralWeightGrad (m := 2) (k := 2)
          (invConv2D (unitDiagKernel 2) (fun _ : Fin 2 × Fin 2 ↦ 1))
          (fun _ : Fin 2 × Fin 2 ↦ 1) (0, 0) ≠
        backpropWeightGrad (unitDiagKernel 2)
          (invConv2D (unitDiagKernel 2) (fun _ : Fin 2 × Fin 2 ↦ 1))
          (fun _ : Fin 2 × Fin 2 ↦ 1) (0, 0) := by
  have hback : ∀ p : Fin 2 × Fin 2,
      backpropInputGrad (unitDiagKernel 2) (fun _ : Fin 2 × Fin 2 ↦ 1) p = 1 := by
    intro p
    rw [backpropInputGrad_eq]
    have hsum :
        ∑ q ∈ adjointCausalWindow 2 2 p,
          unitDiagKernel 2 (kernelCoord 2 q p).1 (kernelCoord 2 q p).2 *
            backpropInputGrad (unitDiagKernel 2) (fun _ : Fin 2 × Fin 2 ↦ 1) q = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        have hmem := mem_adjointCausalWindow_iff_mem_causalWindow.mp hq
        rw [unitDiagKernel_of_ne_last (kernelCoord_ne_last_of_mem_causalWindow 2 hmem), zero_mul]
    rw [hsum, sub_zero]
  have ha : ((0, 0) : Fin 2 × Fin 2) ≠ (lastFin 2, lastFin 2) := by
    intro h
    have hv := congrArg (fun c : Fin 2 × Fin 2 ↦ c.1.val) h
    simp [lastFin_val] at hv
  have htrue :
      backpropWeightGrad (unitDiagKernel 2)
        (invConv2D (unitDiagKernel 2) (fun _ : Fin 2 × Fin 2 ↦ 1))
        (fun _ : Fin 2 × Fin 2 ↦ 1) (0, 0) = -1 := by
    rw [backpropWeightGrad_eq_shifted_sum _ _ _ ha]
    have hfilt : (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦
        2 - 1 - ((0 : Fin 2)).val ≤ p.1.val ∧ 2 - 1 - ((0 : Fin 2)).val ≤ p.2.val)) =
        {(1, 1)} := by
      ext p
      rcases p with ⟨p1, p2⟩
      fin_cases p1 <;> fin_cases p2 <;> simp
    rw [hfilt, Finset.sum_singleton, hback (1, 1), invConv2D_unitDiagKernel]
    norm_num
  have hlit :
      algo1LiteralWeightGrad (m := 2) (k := 2)
        (invConv2D (unitDiagKernel 2) (fun _ : Fin 2 × Fin 2 ↦ 1))
        (fun _ : Fin 2 × Fin 2 ↦ 1) (0, 0) = 4 := by
    rw [algo1LiteralWeightGrad_def]
    have hfilt : (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦
        ((0 : Fin 2)).val ≤ p.1.val ∧ ((0 : Fin 2)).val ≤ p.2.val)) = Finset.univ := by
      ext p
      simp
    rw [hfilt, Fintype.sum_prod_type]
    simp [invConv2D_unitDiagKernel]
    norm_num
  refine ⟨unitDiagKernel_last 2, hlit, htrue, ?_⟩
  rw [hlit, htrue]
  norm_num

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain witness on a non-degenerate `3 × 3` image, `sampleKernel`, and
quadratic loss `L(x) = ∑ p, (x p)^2 / 2`: simultaneously satisfies `rawConv2D = conv2D`, unit
Jacobian determinant, exact chain-rule and adjoint backpropagation identities for both input and
kernel weight gradients, with nonzero gradients at `p = (0, 0)` and `a = (0, 0)`. -/
theorem intended_domain_joint_witness :
    let y : (Fin 3 × Fin 3) → ℝ := fun _ ↦ 1
    let L : ((Fin 3 × Fin 3) → ℝ) → ℝ := fun x ↦ ∑ q : Fin 3 × Fin 3, (x q) ^ 2 / 2
    let dL : ((Fin 3 × Fin 3) → ℝ) →L[ℝ] ℝ :=
      ∑ q : Fin 3 × Fin 3,
        invConv2D sampleKernel y q • ContinuousLinearMap.proj (R := ℝ) q
    rawConv2D (m := 3) sampleKernel = conv2D (m := 3) sampleKernel ∧
      (convMatrix 3 2 sampleKernel).det = 1 ∧
      HasFDerivAt L dL (invConv2D sampleKernel y) ∧
      backpropInputGrad sampleKernel (fun q ↦ dL (Pi.single q 1)) (0, 0) =
        fderiv ℝ (fun y' ↦ L (invConv2D sampleKernel y')) y (Pi.single (0, 0) 1) ∧
      backpropWeightGrad sampleKernel (invConv2D sampleKernel y) (fun q ↦ dL (Pi.single q 1))
          (0, 0) =
        fderiv ℝ (fun W' ↦ L (invConv2D W' y)) sampleKernel (Matrix.single 0 0 1) ∧
      fderiv ℝ (fun y' ↦ L (invConv2D sampleKernel y')) y (Pi.single (0, 0) 1) ≠ 0 := by
  intro y L dL
  have hL : HasFDerivAt L dL (invConv2D sampleKernel y) := by
    dsimp only [L, dL]
    refine HasFDerivAt.fun_sum fun q _ ↦ ?_
    have hq := (hasFDerivAt_apply (𝕜 := ℝ) q (invConv2D sampleKernel y)).pow 2
    have hq' := hq.mul_const (1 / 2 : ℝ)
    have hfn : (fun x : (Fin 3 × Fin 3) → ℝ ↦ x q ^ 2 / 2) =
        fun x ↦ x q ^ 2 * (1 / 2 : ℝ) := by
      funext x
      ring
    rw [hfn]
    refine hq'.congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
    ring
  have hin : backpropInputGrad sampleKernel (fun q ↦ dL (Pi.single q 1)) (0, 0) =
      fderiv ℝ (fun y' ↦ L (invConv2D sampleKernel y')) y (Pi.single (0, 0) 1) :=
    backpropInputGrad_eq_inputLossGrad sampleKernel y hL (0, 0)
  have hwt : backpropWeightGrad sampleKernel (invConv2D sampleKernel y)
      (fun q ↦ dL (Pi.single q 1)) (0, 0) =
      fderiv ℝ (fun W' ↦ L (invConv2D W' y)) sampleKernel (Matrix.single 0 0 1) :=
    backpropWeightGrad_eq_weightLossGrad sampleKernel y hL (0, 0)
  have hdL_single : ∀ q : Fin 3 × Fin 3, dL (Pi.single q 1) = invConv2D sampleKernel y q := by
    intro q
    dsimp only [dL]
    simp [sum_apply, Pi.single_apply]
  have hval00 : fderiv ℝ (fun y' ↦ L (invConv2D sampleKernel y')) y (Pi.single (0, 0) 1) ≠ 0 := by
    rw [inputLossGrad_eq_sum_dxDy sampleKernel y hL (0, 0)]
    simp only [hdL_single]
    have hx : invConv2D sampleKernel y (0, 0) = 1 := by
      rw [invConv2D_origin]
    have h01 : invConv2D sampleKernel y (0, 1) = 1 / 2 := by
      rw [invConv2D_eq]
      have hw : causalWindow 3 2 ((0, 1) : Fin 3 × Fin 3) = {(0, 0)} := by
        ext ⟨r1, r2⟩
        rw [mem_causalWindow_iff, Finset.mem_singleton]
        fin_cases r1 <;> fin_cases r2 <;> decide
      rw [hw, Finset.sum_singleton, invConv2D_origin]
      have hkc : kernelCoord 2 ((0, 1) : Fin 3 × Fin 3) (0, 0) = (1, 0) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      rw [hkc, sampleKernel_def]
      norm_num
    have h10 : invConv2D sampleKernel y (1, 0) = 1 / 2 := by
      rw [invConv2D_eq]
      have hw : causalWindow 3 2 ((1, 0) : Fin 3 × Fin 3) = {(0, 0)} := by
        ext ⟨r1, r2⟩
        rw [mem_causalWindow_iff, Finset.mem_singleton]
        fin_cases r1 <;> fin_cases r2 <;> decide
      rw [hw, Finset.sum_singleton, invConv2D_origin]
      have hkc : kernelCoord 2 ((1, 0) : Fin 3 × Fin 3) (0, 0) = (0, 1) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      rw [hkc, sampleKernel_def]
      norm_num
    have h11 : invConv2D sampleKernel y (1, 1) = 0 := by
      rw [invConv2D_eq]
      have hw : causalWindow 3 2 ((1, 1) : Fin 3 × Fin 3) = {(0, 0), (0, 1), (1, 0)} := by
        ext ⟨r1, r2⟩
        rw [mem_causalWindow_iff]
        fin_cases r1 <;> fin_cases r2 <;> decide
      rw [hw]
      have hsub : (∑ q ∈ ({(0, 0), (0, 1), (1, 0)} : Finset (Fin 3 × Fin 3)),
          sampleKernel (kernelCoord 2 (1, 1) q).1 (kernelCoord 2 (1, 1) q).2 *
            invConv2D sampleKernel y q) = 1 := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        rw [invConv2D_origin, h01, h10]
        have hk00 : kernelCoord 2 ((1, 1) : Fin 3 × Fin 3) (0, 0) = (0, 0) := by
          ext <;> simp [kernelCoord_fst, kernelCoord_snd]
        have hk01 : kernelCoord 2 ((1, 1) : Fin 3 × Fin 3) (0, 1) = (0, 1) := by
          ext <;> simp [kernelCoord_fst, kernelCoord_snd]
        have hk10 : kernelCoord 2 ((1, 1) : Fin 3 × Fin 3) (1, 0) = (1, 0) := by
          ext <;> simp [kernelCoord_fst, kernelCoord_snd]
        rw [hk00, hk01, hk10, sampleKernel_def]
        norm_num
      rw [hsub]
      norm_num
    have hdx00 : dxDy sampleKernel y (0, 0) (0, 0) = 1 := dxDy_self sampleKernel y (0, 0)
    have hdx01 : dxDy sampleKernel y (0, 0) (0, 1) = -(1 / 2) := by
      rw [dxDy_of_pixelLt sampleKernel y (by rw [pixelLt_iff]; decide)]
      have hw : causalWindow 3 2 ((0, 1) : Fin 3 × Fin 3) = {(0, 0)} := by
        ext ⟨r1, r2⟩
        rw [mem_causalWindow_iff, Finset.mem_singleton]
        fin_cases r1 <;> fin_cases r2 <;> decide
      rw [hw, Finset.sum_singleton, hdx00, mul_one]
      have hkc : kernelCoord 2 ((0, 1) : Fin 3 × Fin 3) (0, 0) = (1, 0) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      rw [hkc, sampleKernel_def]
      norm_num
    have hdx10 : dxDy sampleKernel y (0, 0) (1, 0) = -(1 / 2) := by
      rw [dxDy_of_pixelLt sampleKernel y (by rw [pixelLt_iff]; decide)]
      have hw : causalWindow 3 2 ((1, 0) : Fin 3 × Fin 3) = {(0, 0)} := by
        ext ⟨r1, r2⟩
        rw [mem_causalWindow_iff, Finset.mem_singleton]
        fin_cases r1 <;> fin_cases r2 <;> decide
      rw [hw, Finset.sum_singleton, hdx00, mul_one]
      have hkc : kernelCoord 2 ((1, 0) : Fin 3 × Fin 3) (0, 0) = (0, 1) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      rw [hkc, sampleKernel_def]
      norm_num
    have h02 : invConv2D sampleKernel y (0, 2) = 3 / 4 := by
      rw [invConv2D_eq]
      have hw : causalWindow 3 2 ((0, 2) : Fin 3 × Fin 3) = {(0, 1)} := by
        ext ⟨r1, r2⟩
        rw [mem_causalWindow_iff, Finset.mem_singleton]
        fin_cases r1 <;> fin_cases r2 <;> decide
      rw [hw, Finset.sum_singleton, h01]
      have hkc : kernelCoord 2 ((0, 2) : Fin 3 × Fin 3) (0, 1) = (1, 0) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      rw [hkc, sampleKernel_def]
      norm_num
    have hdx02 : dxDy sampleKernel y (0, 0) (0, 2) = 1 / 4 := by
      rw [dxDy_of_pixelLt sampleKernel y (by rw [pixelLt_iff]; decide)]
      have hw : causalWindow 3 2 ((0, 2) : Fin 3 × Fin 3) = {(0, 1)} := by
        ext ⟨r1, r2⟩
        rw [mem_causalWindow_iff, Finset.mem_singleton]
        fin_cases r1 <;> fin_cases r2 <;> decide
      rw [hw, Finset.sum_singleton, hdx01]
      have hkc : kernelCoord 2 ((0, 2) : Fin 3 × Fin 3) (0, 1) = (1, 0) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      rw [hkc, sampleKernel_def]
      norm_num
    have h20 : invConv2D sampleKernel y (2, 0) = 3 / 4 := by
      rw [invConv2D_eq]
      have hw : causalWindow 3 2 ((2, 0) : Fin 3 × Fin 3) = {(1, 0)} := by
        ext ⟨r1, r2⟩
        rw [mem_causalWindow_iff, Finset.mem_singleton]
        fin_cases r1 <;> fin_cases r2 <;> decide
      rw [hw, Finset.sum_singleton, h10]
      have hkc : kernelCoord 2 ((2, 0) : Fin 3 × Fin 3) (1, 0) = (0, 1) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      rw [hkc, sampleKernel_def]
      norm_num
    have hdx20 : dxDy sampleKernel y (0, 0) (2, 0) = 1 / 4 := by
      rw [dxDy_of_pixelLt sampleKernel y (by rw [pixelLt_iff]; decide)]
      have hw : causalWindow 3 2 ((2, 0) : Fin 3 × Fin 3) = {(1, 0)} := by
        ext ⟨r1, r2⟩
        rw [mem_causalWindow_iff, Finset.mem_singleton]
        fin_cases r1 <;> fin_cases r2 <;> decide
      rw [hw, Finset.sum_singleton, hdx10]
      have hkc : kernelCoord 2 ((2, 0) : Fin 3 × Fin 3) (1, 0) = (0, 1) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      rw [hkc, sampleKernel_def]
      norm_num
    have h12 : invConv2D sampleKernel y (1, 2) = 3 / 8 := by
      rw [invConv2D_eq]
      have hw : causalWindow 3 2 ((1, 2) : Fin 3 × Fin 3) = {(0, 1), (0, 2), (1, 1)} := by
        ext ⟨r1, r2⟩
        rw [mem_causalWindow_iff]
        fin_cases r1 <;> fin_cases r2 <;> decide
      rw [hw, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [h01, h02, h11]
      have hk01 : kernelCoord 2 ((1, 2) : Fin 3 × Fin 3) (0, 1) = (0, 0) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      have hk02 : kernelCoord 2 ((1, 2) : Fin 3 × Fin 3) (0, 2) = (0, 1) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      have hk11 : kernelCoord 2 ((1, 2) : Fin 3 × Fin 3) (1, 1) = (1, 0) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      rw [hk01, hk02, hk11, sampleKernel_def]
      norm_num
    have hdx11 : dxDy sampleKernel y (0, 0) (1, 1) = 0 := by
      rw [dxDy_of_pixelLt sampleKernel y (by rw [pixelLt_iff]; decide)]
      have hw : causalWindow 3 2 ((1, 1) : Fin 3 × Fin 3) = {(0, 0), (0, 1), (1, 0)} := by
        ext ⟨r1, r2⟩
        rw [mem_causalWindow_iff]
        fin_cases r1 <;> fin_cases r2 <;> decide
      rw [hw, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [hdx00, hdx01, hdx10]
      have hk00 : kernelCoord 2 ((1, 1) : Fin 3 × Fin 3) (0, 0) = (0, 0) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      have hk01 : kernelCoord 2 ((1, 1) : Fin 3 × Fin 3) (0, 1) = (0, 1) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      have hk10 : kernelCoord 2 ((1, 1) : Fin 3 × Fin 3) (1, 0) = (1, 0) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      rw [hk00, hk01, hk10, sampleKernel_def]
      norm_num
    have hdx12 : dxDy sampleKernel y (0, 0) (1, 2) = 1 / 8 := by
      rw [dxDy_of_pixelLt sampleKernel y (by rw [pixelLt_iff]; decide)]
      have hw : causalWindow 3 2 ((1, 2) : Fin 3 × Fin 3) = {(0, 1), (0, 2), (1, 1)} := by
        ext ⟨r1, r2⟩
        rw [mem_causalWindow_iff]
        fin_cases r1 <;> fin_cases r2 <;> decide
      rw [hw, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [hdx01, hdx02, hdx11]
      have hk01 : kernelCoord 2 ((1, 2) : Fin 3 × Fin 3) (0, 1) = (0, 0) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      have hk02 : kernelCoord 2 ((1, 2) : Fin 3 × Fin 3) (0, 2) = (0, 1) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      have hk11 : kernelCoord 2 ((1, 2) : Fin 3 × Fin 3) (1, 1) = (1, 0) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      rw [hk01, hk02, hk11, sampleKernel_def]
      norm_num
    have h21 : invConv2D sampleKernel y (2, 1) = 3 / 8 := by
      rw [invConv2D_eq]
      have hw : causalWindow 3 2 ((2, 1) : Fin 3 × Fin 3) = {(1, 0), (1, 1), (2, 0)} := by
        ext ⟨r1, r2⟩
        rw [mem_causalWindow_iff]
        fin_cases r1 <;> fin_cases r2 <;> decide
      rw [hw, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [h10, h11, h20]
      have hk10 : kernelCoord 2 ((2, 1) : Fin 3 × Fin 3) (1, 0) = (0, 0) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      have hk11 : kernelCoord 2 ((2, 1) : Fin 3 × Fin 3) (1, 1) = (0, 1) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      have hk20 : kernelCoord 2 ((2, 1) : Fin 3 × Fin 3) (2, 0) = (1, 0) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      rw [hk10, hk11, hk20, sampleKernel_def]
      norm_num
    have hdx21 : dxDy sampleKernel y (0, 0) (2, 1) = 1 / 8 := by
      rw [dxDy_of_pixelLt sampleKernel y (by rw [pixelLt_iff]; decide)]
      have hw : causalWindow 3 2 ((2, 1) : Fin 3 × Fin 3) = {(1, 0), (1, 1), (2, 0)} := by
        ext ⟨r1, r2⟩
        rw [mem_causalWindow_iff]
        fin_cases r1 <;> fin_cases r2 <;> decide
      rw [hw, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [hdx10, hdx11, hdx20]
      have hk10 : kernelCoord 2 ((2, 1) : Fin 3 × Fin 3) (1, 0) = (0, 0) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      have hk11 : kernelCoord 2 ((2, 1) : Fin 3 × Fin 3) (1, 1) = (0, 1) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      have hk20 : kernelCoord 2 ((2, 1) : Fin 3 × Fin 3) (2, 0) = (1, 0) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      rw [hk10, hk11, hk20, sampleKernel_def]
      norm_num
    have hdx22 : dxDy sampleKernel y (0, 0) (2, 2) = -(1 / 8) := by
      rw [dxDy_of_pixelLt sampleKernel y (by rw [pixelLt_iff]; decide)]
      have hw : causalWindow 3 2 ((2, 2) : Fin 3 × Fin 3) = {(1, 1), (1, 2), (2, 1)} := by
        ext ⟨r1, r2⟩
        rw [mem_causalWindow_iff]
        fin_cases r1 <;> fin_cases r2 <;> decide
      rw [hw, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [hdx11, hdx12, hdx21]
      have hk11 : kernelCoord 2 ((2, 2) : Fin 3 × Fin 3) (1, 1) = (0, 0) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      have hk12 : kernelCoord 2 ((2, 2) : Fin 3 × Fin 3) (1, 2) = (0, 1) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      have hk21 : kernelCoord 2 ((2, 2) : Fin 3 × Fin 3) (2, 1) = (1, 0) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      rw [hk11, hk12, hk21, sampleKernel_def]
      norm_num
    have h22 : invConv2D sampleKernel y (2, 2) = 5 / 8 := by
      rw [invConv2D_eq]
      have hw : causalWindow 3 2 ((2, 2) : Fin 3 × Fin 3) = {(1, 1), (1, 2), (2, 1)} := by
        ext ⟨r1, r2⟩
        rw [mem_causalWindow_iff]
        fin_cases r1 <;> fin_cases r2 <;> decide
      rw [hw, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [h11, h12, h21]
      have hk11 : kernelCoord 2 ((2, 2) : Fin 3 × Fin 3) (1, 1) = (0, 0) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      have hk12 : kernelCoord 2 ((2, 2) : Fin 3 × Fin 3) (1, 2) = (0, 1) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      have hk21 : kernelCoord 2 ((2, 2) : Fin 3 × Fin 3) (2, 1) = (1, 0) := by
        ext <;> simp [kernelCoord_fst, kernelCoord_snd]
      rw [hk11, hk12, hk21, sampleKernel_def]
      norm_num
    have hsum_ne :
        ∑ q : Fin 3 × Fin 3, invConv2D sampleKernel y q * dxDy sampleKernel y (0, 0) q =
          57 / 64 := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three]
      rw [hx, h01, h02, h10, h11, h12, h20, h21, h22]
      rw [hdx00, hdx01, hdx02, hdx10, hdx11, hdx12, hdx20, hdx21, hdx22]
      norm_num
    rw [hsum_ne]
    norm_num
  exact ⟨funext fun x ↦ rawConv2D_sampleKernel x, det_convMatrix_eq_one 3 2 sampleKernel, hL,
    hin, hwt, hval00⟩

end Papers.arxiv_2410_14634
