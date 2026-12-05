module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Novo, Eduardo Terrés, "Can Neural
   Networks learn Finite Elements?", arXiv:2405.06488 (v1), https://arxiv.org/abs/2405.06488.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06488.CostAnalysis

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Learning-Regime Comparisons: Free-Hidden Nodal Blindness vs. Fixed-Hidden Recovery

This module formalizes the mathematical comparison between the three training regimes studied in
Section 3 of Novo and Terrés (`arXiv:2405.06488v1`), under standard Lean axioms:

* **Nodal blindness and off-node spurious oscillations**: `galerkinCost`, `supgCost`, and
  `uniformSupgCost` depend solely on point evaluations at the partition nodes `x_0, ..., x_N`.
  For `4 ≤ N`, the free-hidden-layer parameter space `MimicNetParams N` contains zero-cost
  global minimizers (`galerkinOscillatingParams`, `supgOscillatingParams`) whose hidden
  breakpoints all lie in `(0, 1)` and which match `u_h` (respectively `u_h^s`) at every mesh node
  while exhibiting arbitrarily large interior midpoint deviations `|M|` and `L²(0, 1)` error growth.
* **Unique recovery under fixed hidden-layer parameters (`\eqref{fix}`)**: When `(W^{[2]}, b^{[2]})`
  are fixed to the stacked hat-basis blocks, any output-layer weights `w` achieving
  `galerkinCost = 0` (respectively `supgCost = 0`) recover `galerkinFEFun` (respectively
  `supgFEFun`) identically on `[0, 1]` and attain the exact same `L²(0, 1)` approximation error
  against `exactModelSolution ε`.
* **Convection-dominated inviscid limit `G(x) = x` and `Cost(G) = 1`**: The reduced limit
  solution `G(x) = x`—realized by `limitFixedWeights`—satisfies `supgCost = 1` on every strict
  subdivision (`2 ≤ N`) and `uniformSupgCost = 1` on every uniform partition while achieving
  `L²(0, 1)` error strictly below `ε / 2` against `exactModelSolution ε`.
* **Joint intended-domain non-vacuity**: `intendedDomain_joint_witness` simultaneously instantiates
  the continuous, Galerkin FEM, SUPG, free-hidden, fixed-hidden, and singular-perturbation theorems
  on non-degenerate parameters (`N = 4`, `uniformPartition 4`, `ε = 1 / 10` and `ε = 1 / 1000`).

## Main declarations

* **Nodal blindness & in-class oscillations**: `galerkinCost_eq_of_eq_nodes`,
  `supgCost_eq_of_eq_nodes`, `uniformSupgCost_eq_of_eq_nodes`, `hatBumpZeroOne`,
  `hatBumpZeroOne_apply_node`, `hatBumpZeroOne_midpoint`, `galerkinOscillatingParams`,
  `galerkinOscillatingParams_breakpoints_mem_Ioo`,
  `galerkinCost_evalMimicNet_galerkinOscillatingParams`,
  `isMinOn_galerkinCost_galerkinOscillatingParams`,
  `evalMimicNet_galerkinOscillatingParams_midpoint`, `supgOscillatingParams`,
  `supgCost_evalMimicNet_supgOscillatingParams`, `isMinOn_supgCost_supgOscillatingParams`,
  `evalMimicNet_supgOscillatingParams_midpoint`.
* **Fixed-hidden-layer unique recovery**:
  `eqOn_galerkinFEFun_of_galerkinCost_evalFixedHiddenNet_eq_zero`,
  `integral_sq_sub_exact_eq_of_galerkinCost_evalFixedHiddenNet_eq_zero`,
  `eqOn_supgFEFun_of_supgCost_evalFixedHiddenNet_eq_zero`,
  `integral_sq_sub_exact_eq_of_supgCost_evalFixedHiddenNet_eq_zero`,
  `eqOn_supgFEFun_of_uniformSupgCost_uniformPartition_evalFixedHiddenNet_eq_zero`.
* **Inviscid limit cost `Cost(G) = 1`**: `supgCost_limitSolution_eq_one`,
  `uniformSupgCost_uniformPartition_limitSolution_eq_one`,
  `supgCost_evalFixedHiddenNet_limitFixedWeights_eq_one`,
  `integral_evalFixedHiddenNet_limitFixedWeights_sub_exactModelSolution_sq_lt`.
* **Joint non-vacuity witness**: `intendedDomain_joint_witness`.

## Source correspondence

From `NN_fem_v_final_3.tex` (`arXiv:2405.06488v1`):
* Section 3.1, Experiment 2 nodal blindness & off-node oscillations (lines 288, 297–308, 460–462):
  `galerkinCost_eq_of_eq_nodes`, `supgCost_eq_of_eq_nodes`, `hatBumpZeroOne`,
  `galerkinOscillatingParams`, `galerkinCost_evalMimicNet_galerkinOscillatingParams`,
  `isMinOn_galerkinCost_galerkinOscillatingParams`,
  `evalMimicNet_galerkinOscillatingParams_midpoint`, `supgOscillatingParams`,
  `supgCost_evalMimicNet_supgOscillatingParams`, `evalMimicNet_supgOscillatingParams_midpoint`.
* Section 3.1–3.2, Experiment 3 fixed hidden layer `\eqref{fix}` & unique recovery
  (lines 98–99, 340–396, 467–473, 510–512):
  `eqOn_galerkinFEFun_of_galerkinCost_evalFixedHiddenNet_eq_zero`,
  `integral_sq_sub_exact_eq_of_galerkinCost_evalFixedHiddenNet_eq_zero`,
  `eqOn_supgFEFun_of_supgCost_evalFixedHiddenNet_eq_zero`,
  `integral_sq_sub_exact_eq_of_supgCost_evalFixedHiddenNet_eq_zero`,
  `eqOn_supgFEFun_of_uniformSupgCost_uniformPartition_evalFixedHiddenNet_eq_zero`.
* Section 3.2, convection-dominated limit `G(x) = x` and `Cost(G) = 1` (lines 484–497):
  `supgCost_limitSolution_eq_one`, `uniformSupgCost_uniformPartition_limitSolution_eq_one`,
  `supgCost_evalFixedHiddenNet_limitFixedWeights_eq_one`,
  `integral_evalFixedHiddenNet_limitFixedWeights_sub_exactModelSolution_sq_lt`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06488

open MeasureTheory Set Filter TopologicalSpace intervalIntegral

/-! ### 1. Nodal Blindness of Cost Functionals and Free-Hidden Spurious Oscillations -/

section NodalBlindness

/-- `galerkinCost` depends only on the nodal values `F (x_0), ..., F (x_N)`: any two functions
agreeing at every partition node have identical Galerkin cost. -/
theorem galerkinCost_eq_of_eq_nodes {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) {F₁ F₂ : ℝ → ℝ}
    (hnodes : ∀ j : Fin (N + 1), F₁ (x j) = F₂ (x j)) :
    galerkinCost hN x ε F₁ = galerkinCost hN x ε F₂ := by
  have h0 : F₁ 0 = F₂ 0 := by
    rw [← hx.isIntervalSubdivision.apply_zero]; exact hnodes 0
  have h1 : F₁ 1 = F₂ 1 := by
    rw [← hx.isIntervalSubdivision.apply_last]; exact hnodes (Fin.last N)
  rw [galerkinCost_apply, galerkinCost_apply, h0, h1]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [discreteDiffusionBracket_apply, hnodes]

/-- `supgCost` depends only on the nodal values `F (x_0), ..., F (x_N)`. -/
theorem supgCost_eq_of_eq_nodes {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) {F₁ F₂ : ℝ → ℝ}
    (hnodes : ∀ j : Fin (N + 1), F₁ (x j) = F₂ (x j)) :
    supgCost hN x ε F₁ = supgCost hN x ε F₂ := by
  have h0 : F₁ 0 = F₂ 0 := by
    rw [← hx.isIntervalSubdivision.apply_zero]; exact hnodes 0
  have h1 : F₁ 1 = F₂ 1 := by
    rw [← hx.isIntervalSubdivision.apply_last]; exact hnodes (Fin.last N)
  rw [supgCost_apply, supgCost_apply, h0, h1]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [discreteDiffusionBracket_apply, hnodes]

/-- `uniformSupgCost` depends only on the nodal values `F (x_0), ..., F (x_N)`. -/
theorem uniformSupgCost_eq_of_eq_nodes {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) {F₁ F₂ : ℝ → ℝ}
    (hnodes : ∀ j : Fin (N + 1), F₁ (x j) = F₂ (x j)) :
    uniformSupgCost hN x ε F₁ = uniformSupgCost hN x ε F₂ := by
  have h0 : F₁ 0 = F₂ 0 := by
    rw [← hx.isIntervalSubdivision.apply_zero]; exact hnodes 0
  have h1 : F₁ 1 = F₂ 1 := by
    rw [← hx.isIntervalSubdivision.apply_last]; exact hnodes (Fin.last N)
  rw [uniformSupgCost_apply, uniformSupgCost_apply, h0, h1]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [discreteDiffusionBracket_apply, hnodes]

/-- Unit-height three-ReLU hat bump supported inside `(x_0, x_1)` and peaking at `(x_0 + x_1) / 2`.
-/
def hatBumpZeroOne {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (t : ℝ) : ℝ :=
  let h₀ := meshStep x ⟨0, hN⟩
  let xm := (x 0 + x ⟨1, Nat.succ_lt_succ hN⟩) / 2
  NeuralNetwork.relu ((t - x 0) / (h₀ / 2)) -
    2 * NeuralNetwork.relu ((t - xm) / (h₀ / 2)) +
    NeuralNetwork.relu ((t - x ⟨1, Nat.succ_lt_succ hN⟩) / (h₀ / 2))

/-- Definitional unfolding of `hatBumpZeroOne`. -/
theorem hatBumpZeroOne_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) :
    hatBumpZeroOne hN x = fun t : ℝ ↦
      let h₀ := meshStep x ⟨0, hN⟩
      let xm := (x 0 + x ⟨1, Nat.succ_lt_succ hN⟩) / 2
      NeuralNetwork.relu ((t - x 0) / (h₀ / 2)) -
        2 * NeuralNetwork.relu ((t - xm) / (h₀ / 2)) +
        NeuralNetwork.relu ((t - x ⟨1, Nat.succ_lt_succ hN⟩) / (h₀ / 2)) := by rfl

@[simp, grind =]
theorem hatBumpZeroOne_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (t : ℝ) :
    hatBumpZeroOne hN x t =
      let h₀ := meshStep x ⟨0, hN⟩
      let xm := (x 0 + x ⟨1, Nat.succ_lt_succ hN⟩) / 2
      NeuralNetwork.relu ((t - x 0) / (h₀ / 2)) -
        2 * NeuralNetwork.relu ((t - xm) / (h₀ / 2)) +
        NeuralNetwork.relu ((t - x ⟨1, Nat.succ_lt_succ hN⟩) / (h₀ / 2)) := by rfl

/-- `hatBumpZeroOne` vanishes at every partition node `x j` (`j : Fin (N + 1)`). -/
theorem hatBumpZeroOne_apply_node {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (j : Fin (N + 1)) :
    hatBumpZeroOne hN x (x j) = 0 := by
  rw [hatBumpZeroOne_apply]
  dsimp only
  have hh₀ : 0 < meshStep x ⟨0, hN⟩ := meshStep_pos hx ⟨0, hN⟩
  have hh₂ : 0 < meshStep x ⟨0, hN⟩ / 2 := half_pos hh₀
  have hx01 : x 0 < x ⟨1, Nat.succ_lt_succ hN⟩ :=
    hx.strictMono (by simp [Fin.lt_def])
  by_cases hj0 : j.val = 0
  · have hj : j = 0 := Fin.ext hj0
    rw [hj, sub_self, zero_div, NeuralNetwork.relu_zero]
    have h1 : (x 0 - (x 0 + x ⟨1, Nat.succ_lt_succ hN⟩) / 2) / (meshStep x ⟨0, hN⟩ / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hh₂.le
    have h2 : (x 0 - x ⟨1, Nat.succ_lt_succ hN⟩) / (meshStep x ⟨0, hN⟩ / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hh₂.le
    rw [NeuralNetwork.relu_eq_zero_of_nonpos h1, NeuralNetwork.relu_eq_zero_of_nonpos h2]
    ring
  · have hj1_le : (⟨1, Nat.succ_lt_succ hN⟩ : Fin (N + 1)) ≤ j :=
      Fin.le_iff_val_le_val.mpr (by dsimp; omega)
    have hxj : x ⟨1, Nat.succ_lt_succ hN⟩ ≤ x j := hx.strictMono.monotone hj1_le
    have ha : 0 ≤ (x j - x 0) / (meshStep x ⟨0, hN⟩ / 2) :=
      div_nonneg (by linarith) hh₂.le
    have hb : 0 ≤ (x j - (x 0 + x ⟨1, Nat.succ_lt_succ hN⟩) / 2) / (meshStep x ⟨0, hN⟩ / 2) :=
      div_nonneg (by linarith) hh₂.le
    have hc : 0 ≤ (x j - x ⟨1, Nat.succ_lt_succ hN⟩) / (meshStep x ⟨0, hN⟩ / 2) :=
      div_nonneg (by linarith) hh₂.le
    rw [NeuralNetwork.relu_eq_self_of_nonneg ha, NeuralNetwork.relu_eq_self_of_nonneg hb,
      NeuralNetwork.relu_eq_self_of_nonneg hc]
    have hne : meshStep x ⟨0, hN⟩ / 2 ≠ 0 := hh₂.ne'
    field_simp [hne]
    ring

/-- At the subinterval midpoint `(x 0 + x 1) / 2`, `hatBumpZeroOne` evaluates to `1`. -/
theorem hatBumpZeroOne_midpoint {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) :
    hatBumpZeroOne hN x ((x 0 + x ⟨1, Nat.succ_lt_succ hN⟩) / 2) = 1 := by
  rw [hatBumpZeroOne_apply]
  dsimp only
  have hh₀ : 0 < meshStep x ⟨0, hN⟩ := meshStep_pos hx ⟨0, hN⟩
  have hh₂ : 0 < meshStep x ⟨0, hN⟩ / 2 := half_pos hh₀
  have hx01 : x 0 < x ⟨1, Nat.succ_lt_succ hN⟩ :=
    hx.strictMono (by simp [Fin.lt_def])
  have hstep : x ⟨1, Nat.succ_lt_succ hN⟩ - x 0 = meshStep x ⟨0, hN⟩ := rfl
  have ha : 0 ≤ ((x 0 + x ⟨1, Nat.succ_lt_succ hN⟩) / 2 - x 0) / (meshStep x ⟨0, hN⟩ / 2) :=
    div_nonneg (by linarith) hh₂.le
  have hc : ((x 0 + x ⟨1, Nat.succ_lt_succ hN⟩) / 2 - x ⟨1, Nat.succ_lt_succ hN⟩) /
      (meshStep x ⟨0, hN⟩ / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hh₂.le
  rw [sub_self, zero_div, NeuralNetwork.relu_zero, NeuralNetwork.relu_eq_self_of_nonneg ha,
    NeuralNetwork.relu_eq_zero_of_nonpos hc]
  have hne : meshStep x ⟨0, hN⟩ / 2 ≠ 0 := hh₂.ne'
  field_simp [hne]
  linarith

private noncomputable def collapsedNodalWeight {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (c : Fin (N - 1) → ℝ) (m : Fin (N + 1)) : ℝ :=
  (if hm : 2 ≤ m.val ∧ m.val - 2 < N - 1 then
      c ⟨m.val - 2, hm.2⟩ / meshStep x ⟨m.val - 1, by omega⟩
    else 0) -
  (if hm : 1 ≤ m.val ∧ m.val - 1 < N - 1 then
      c ⟨m.val - 1, hm.2⟩ *
        (1 / meshStep x ⟨m.val - 1, by omega⟩ + 1 / meshStep x ⟨m.val, by omega⟩)
    else 0) +
  (if hm : m.val < N - 1 then
      c ⟨m.val, hm⟩ / meshStep x ⟨m.val, by omega⟩
    else 0)

private lemma sum_collapsedNodalWeight_relu {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (c : Fin (N - 1) → ℝ) (t : ℝ) :
    ∑ m : Fin (N + 1), collapsedNodalWeight hN x c m * NeuralNetwork.relu (t - x m) =
      nodalHatExpansion hN x c t := by
  have hterm (m : Fin (N + 1)) :
      collapsedNodalWeight hN x c m * NeuralNetwork.relu (t - x m) =
        (if hm : 2 ≤ m.val ∧ m.val - 2 < N - 1 then
          c ⟨m.val - 2, hm.2⟩ *
            (NeuralNetwork.relu (t - x m) / meshStep x ⟨m.val - 1, by omega⟩)
        else 0) -
        (if hm : 1 ≤ m.val ∧ m.val - 1 < N - 1 then
          c ⟨m.val - 1, hm.2⟩ *
            (NeuralNetwork.relu (t - x m) *
              (1 / meshStep x ⟨m.val - 1, by omega⟩ + 1 / meshStep x ⟨m.val, by omega⟩))
        else 0) +
        (if hm : m.val < N - 1 then
          c ⟨m.val, hm⟩ * (NeuralNetwork.relu (t - x m) / meshStep x ⟨m.val, by omega⟩)
        else 0) := by
    dsimp only [collapsedNodalWeight]
    split_ifs <;> ring
  simp_rw [hterm]
  rcases Nat.eq_zero_or_pos (N - 1) with hN1 | hN1
  · have hemp : (Finset.univ : Finset (Fin (N - 1))) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun i _ ↦ by have := i.isLt; omega
    rw [nodalHatExpansion_apply, hemp, Finset.sum_empty]
    exact Finset.sum_eq_zero fun m _ ↦ by
      have h1 : ¬ (2 ≤ m.val ∧ m.val - 2 < N - 1) := by omega
      have h2 : ¬ (1 ≤ m.val ∧ m.val - 1 < N - 1) := by omega
      have h3 : ¬ (m.val < N - 1) := by omega
      rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
      ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 :
      (∑ m : Fin (N + 1),
        if hm : 2 ≤ m.val ∧ m.val - 2 < N - 1 then
          c ⟨m.val - 2, hm.2⟩ *
            (NeuralNetwork.relu (t - x m) / meshStep x ⟨m.val - 1, by omega⟩)
        else 0) =
      ∑ i : Fin (N - 1),
        c i * (NeuralNetwork.relu (t - x ⟨i.val + 2, by omega⟩) /
          meshStep x ⟨i.val + 1, by omega⟩) := by
    rw [← Finset.sum_filter_of_ne (p := fun m : Fin (N + 1) ↦ 2 ≤ m.val ∧ m.val - 2 < N - 1)
      fun m _ hne ↦ by by_contra hm; exact hne (dite_eq_right hm)]
    symm
    refine Finset.sum_bij (fun (i : Fin (N - 1)) _ ↦ (⟨i.val + 2, by omega⟩ : Fin (N + 1)))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := i.isLt; dsimp; omega⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun m hm ↦ ⟨⟨m.val - 2, (Finset.mem_filter.mp hm).2.2⟩, Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hm).2.1; dsimp; omega)⟩)
      fun i _ ↦ ?_
    rw [dite_eq_left (by have := i.isLt; dsimp; omega)]
    congr 2
  have hs2 :
      (∑ m : Fin (N + 1),
        if hm : 1 ≤ m.val ∧ m.val - 1 < N - 1 then
          c ⟨m.val - 1, hm.2⟩ *
            (NeuralNetwork.relu (t - x m) *
              (1 / meshStep x ⟨m.val - 1, by omega⟩ + 1 / meshStep x ⟨m.val, by omega⟩))
        else 0) =
      ∑ i : Fin (N - 1),
        c i * (NeuralNetwork.relu (t - x ⟨i.val + 1, by omega⟩) *
          (1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩)) := by
    rw [← Finset.sum_filter_of_ne (p := fun m : Fin (N + 1) ↦ 1 ≤ m.val ∧ m.val - 1 < N - 1)
      fun m _ hne ↦ by by_contra hm; exact hne (dite_eq_right hm)]
    symm
    refine Finset.sum_bij (fun (i : Fin (N - 1)) _ ↦ (⟨i.val + 1, by omega⟩ : Fin (N + 1)))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := i.isLt; dsimp; omega⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun m hm ↦ ⟨⟨m.val - 1, (Finset.mem_filter.mp hm).2.2⟩, Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hm).2.1; dsimp; omega)⟩)
      fun i _ ↦ ?_
    rw [dite_eq_left (by have := i.isLt; dsimp; omega)]
    congr 2
  have hs3 :
      (∑ m : Fin (N + 1),
        if hm : m.val < N - 1 then
          c ⟨m.val, hm⟩ * (NeuralNetwork.relu (t - x m) / meshStep x ⟨m.val, by omega⟩)
        else 0) =
      ∑ i : Fin (N - 1),
        c i * (NeuralNetwork.relu (t - x ⟨i.val, by omega⟩) /
          meshStep x ⟨i.val, by omega⟩) := by
    rw [← Finset.sum_filter_of_ne (p := fun m : Fin (N + 1) ↦ m.val < N - 1)
      fun m _ hne ↦ by by_contra hm; exact hne (dite_eq_right hm)]
    symm
    refine Finset.sum_bij (fun (i : Fin (N - 1)) _ ↦ (⟨i.val, by omega⟩ : Fin (N + 1)))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := i.isLt; dsimp; omega⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun m hm ↦ ⟨⟨m.val, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, rfl⟩)
      fun i _ ↦ ?_
    rw [dite_eq_left (by have := i.isLt; dsimp; omega)]
  rw [hs1, hs2, hs3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, nodalHatExpansion_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nodalHatFun_eq_relu_sum hN hx i t]
  have hh0 : 0 < meshStep x ⟨i.val, by omega⟩ := meshStep_pos hx _
  have hh1 : 0 < meshStep x ⟨i.val + 1, by omega⟩ := meshStep_pos hx _
  have hsum : 0 < 1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩ := by
    positivity
  rw [div_eq_mul_inv (t - x ⟨i.val, by omega⟩), mul_comm (t - x ⟨i.val, by omega⟩),
    NeuralNetwork.relu_mul_of_nonneg (inv_nonneg.mpr hh0.le),
    mul_comm (t - x ⟨i.val + 1, by omega⟩),
    NeuralNetwork.relu_mul_of_nonneg hsum.le,
    div_eq_mul_inv (t - x ⟨i.val + 2, by omega⟩), mul_comm (t - x ⟨i.val + 2, by omega⟩),
    NeuralNetwork.relu_mul_of_nonneg (inv_nonneg.mpr hh1.le)]
  simp only [div_eq_mul_inv]
  ring

/-- Free-hidden-layer parameter tuple in `MimicNetParams N` (`4 ≤ N`) realizing
`nodalHatExpansion hN x c + M • hatBumpZeroOne hN x` by compressing the `N - 1` hat functions onto
`N + 1` shared-knot neurons and placing a three-neuron interior hat bump of amplitude `M` inside
`(x_0, x_1)`. -/
def oscillatingMimicParams {N : ℕ} (hN4 : 4 ≤ N) (x : Fin (N + 1) → ℝ)
    (c : Fin (N - 1) → ℝ) (M : ℝ) : MimicNetParams N :=
  let hN : 0 < N := Nat.zero_lt_of_lt hN4
  let h₀ := meshStep x ⟨0, hN⟩
  let xm := (x 0 + x ⟨1, Nat.succ_lt_succ hN⟩) / 2
  { w2 := Matrix.of fun k _ ↦
      if k.val < N + 1 then 1
      else if k.val = N + 1 then 1 / (h₀ / 2)
      else if k.val = N + 2 then 1 / (h₀ / 2)
      else if k.val = N + 3 then 1 / (h₀ / 2)
      else 1
    b2 := fun k ↦
      if hk : k.val < N + 1 then -x ⟨k.val, hk⟩
      else if k.val = N + 1 then -x 0 / (h₀ / 2)
      else if k.val = N + 2 then -xm / (h₀ / 2)
      else if k.val = N + 3 then -x ⟨1, Nat.succ_lt_succ hN⟩ / (h₀ / 2)
      else -xm
    w3 := Matrix.of fun _ k ↦
      if hk : k.val < N + 1 then collapsedNodalWeight hN x c ⟨k.val, hk⟩
      else if k.val = N + 1 then M
      else if k.val = N + 2 then -2 * M
      else if k.val = N + 3 then M
      else 0 }

/-- Exact evaluation of `oscillatingMimicParams`: it equals
`nodalHatExpansion hN x c t + M * hatBumpZeroOne hN x t` at every `t : ℝ`. -/
theorem evalMimicNet_oscillatingMimicParams {N : ℕ} (hN4 : 4 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (c : Fin (N - 1) → ℝ) (M t : ℝ) :
    evalMimicNet (oscillatingMimicParams hN4 x c M) t =
      nodalHatExpansion (Nat.zero_lt_of_lt hN4) x c t +
        M * hatBumpZeroOne (Nat.zero_lt_of_lt hN4) x t := by
  let hN : 0 < N := Nat.zero_lt_of_lt hN4
  rw [evalMimicNet_eq_sum]
  have hsplit :
      (∑ k : Fin (3 * (N - 1)),
        (oscillatingMimicParams hN4 x c M).w3 0 k *
          NeuralNetwork.relu
            ((oscillatingMimicParams hN4 x c M).w2 k 0 * t +
              (oscillatingMimicParams hN4 x c M).b2 k)) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (3 * (N - 1)) ↦ k.val < N + 1),
        (oscillatingMimicParams hN4 x c M).w3 0 k *
          NeuralNetwork.relu
            ((oscillatingMimicParams hN4 x c M).w2 k 0 * t +
              (oscillatingMimicParams hN4 x c M).b2 k)) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin (3 * (N - 1)) ↦ ¬ k.val < N + 1),
        (oscillatingMimicParams hN4 x c M).w3 0 k *
          NeuralNetwork.relu
            ((oscillatingMimicParams hN4 x c M).w2 k 0 * t +
              (oscillatingMimicParams hN4 x c M).b2 k)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  congr 1
  · rw [← sum_collapsedNodalWeight_relu hN hx c t]
    refine Finset.sum_nbij'
      (fun k : Fin (3 * (N - 1)) ↦ ⟨k.val % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩)
      (fun m : Fin (N + 1) ↦ ⟨m.val, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := m.isLt; dsimp; omega⟩)
      ?_ ?_ ?_
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      ext; dsimp; exact Nat.mod_eq_of_lt hk'
    · intro m _; ext; dsimp; exact Nat.mod_eq_of_lt m.isLt
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      dsimp only [oscillatingMimicParams, Matrix.of_apply]
      have hidx : (⟨k.val % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩ : Fin (N + 1)) =
          ⟨k.val, hk'⟩ := Fin.ext (Nat.mod_eq_of_lt hk')
      rw [ite_eq_left hk', dite_eq_left hk', dite_eq_left hk', hidx, one_mul, sub_eq_add_neg]
  · let k1 : Fin (3 * (N - 1)) := ⟨N + 1, by omega⟩
    let k2 : Fin (3 * (N - 1)) := ⟨N + 2, by omega⟩
    let k3 : Fin (3 * (N - 1)) := ⟨N + 3, by omega⟩
    have hrest :
        (∑ k ∈ Finset.univ.filter (fun k : Fin (3 * (N - 1)) ↦ ¬ k.val < N + 1),
          (oscillatingMimicParams hN4 x c M).w3 0 k *
            NeuralNetwork.relu
              ((oscillatingMimicParams hN4 x c M).w2 k 0 * t +
                (oscillatingMimicParams hN4 x c M).b2 k)) =
        ∑ k ∈ ({k1, k2, k3} : Finset (Fin (3 * (N - 1)))),
          (oscillatingMimicParams hN4 x c M).w3 0 k *
            NeuralNetwork.relu
              ((oscillatingMimicParams hN4 x c M).w2 k 0 * t +
                (oscillatingMimicParams hN4 x c M).b2 k) := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hk with rfl | rfl | rfl <;> dsimp [k1, k2, k3] <;> omega
      · intro k hk hnot
        have hk' := (Finset.mem_filter.mp hk).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hne1 : k.val ≠ N + 1 := fun h ↦ hnot.1 (Fin.ext h)
        have hne2 : k.val ≠ N + 2 := fun h ↦ hnot.2.1 (Fin.ext h)
        have hne3 : k.val ≠ N + 3 := fun h ↦ hnot.2.2 (Fin.ext h)
        dsimp only [oscillatingMimicParams, Matrix.of_apply]
        rw [dite_eq_right hk', ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3, zero_mul]
    rw [hrest, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · dsimp only [oscillatingMimicParams, Matrix.of_apply, k1, k2, k3]
      simp only [Nat.lt_irrefl, not_lt_of_ge (by omega : N + 1 ≤ N + 2),
        not_lt_of_ge (by omega : N + 1 ≤ N + 3), show N + 2 ≠ N + 1 by omega,
        show N + 3 ≠ N + 1 by omega, show N + 3 ≠ N + 2 by omega, ↓reduceDIte, ↓reduceIte]
      rw [hatBumpZeroOne_apply]
      dsimp only
      have ht1 : (1 / (meshStep x ⟨0, hN⟩ / 2)) * t + -x 0 / (meshStep x ⟨0, hN⟩ / 2) =
          (t - x 0) / (meshStep x ⟨0, hN⟩ / 2) := by ring
      have ht2 : (1 / (meshStep x ⟨0, hN⟩ / 2)) * t +
            -((x 0 + x ⟨1, Nat.succ_lt_succ hN⟩) / 2) / (meshStep x ⟨0, hN⟩ / 2) =
          (t - (x 0 + x ⟨1, Nat.succ_lt_succ hN⟩) / 2) / (meshStep x ⟨0, hN⟩ / 2) := by ring
      have ht3 : (1 / (meshStep x ⟨0, hN⟩ / 2)) * t +
            -x ⟨1, Nat.succ_lt_succ hN⟩ / (meshStep x ⟨0, hN⟩ / 2) =
          (t - x ⟨1, Nat.succ_lt_succ hN⟩) / (meshStep x ⟨0, hN⟩ / 2) := by ring
      rw [ht1, ht2, ht3]
      ring
    · simp only [Finset.mem_singleton]
      intro h; have := congrArg Fin.val h; dsimp [k2, k3] at this; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        have := congrArg Fin.val h <;> dsimp [k1, k2, k3] at this <;> omega

/-- Every hidden neuron of `oscillatingMimicParams` has strictly positive weight `w2 k 0 > 0`
and breakpoint `-b2 k / w2 k 0 ∈ [0, 1]`. -/
theorem oscillatingMimicParams_breakpoints_mem_Icc {N : ℕ} (hN4 : 4 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (c : Fin (N - 1) → ℝ) (M : ℝ)
    (k : Fin (3 * (N - 1))) :
    0 < (oscillatingMimicParams hN4 x c M).w2 k 0 ∧
      -(oscillatingMimicParams hN4 x c M).b2 k / (oscillatingMimicParams hN4 x c M).w2 k 0 ∈
        Set.Icc (0 : ℝ) 1 := by
  let hN : 0 < N := Nat.zero_lt_of_lt hN4
  have hh₀ : 0 < meshStep x ⟨0, hN⟩ := meshStep_pos hx ⟨0, hN⟩
  have hh₂ : 0 < meshStep x ⟨0, hN⟩ / 2 := half_pos hh₀
  have hxm_mem : (x 0 + x ⟨1, Nat.succ_lt_succ hN⟩) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 := hx.isIntervalSubdivision.mem_Icc 0
    have h1 := hx.isIntervalSubdivision.mem_Icc ⟨1, Nat.succ_lt_succ hN⟩
    exact ⟨by linarith [h0.1, h1.1], by linarith [h0.2, h1.2]⟩
  dsimp only [oscillatingMimicParams, Matrix.of_apply]
  split_ifs with h1 h2 h3 h4
  · refine ⟨zero_lt_one, ?_⟩
    simpa [div_one, neg_neg] using hx.isIntervalSubdivision.mem_Icc ⟨k.val, h1⟩
  · refine ⟨one_div_pos.mpr hh₂, ?_⟩
    have hne : meshStep x ⟨0, hN⟩ / 2 ≠ 0 := hh₂.ne'
    have hbp : -(-x 0 / (meshStep x ⟨0, hN⟩ / 2)) / (1 / (meshStep x ⟨0, hN⟩ / 2)) = x 0 := by
      field_simp [hne]
    rw [hbp]
    exact hx.isIntervalSubdivision.mem_Icc 0
  · refine ⟨one_div_pos.mpr hh₂, ?_⟩
    have hne : meshStep x ⟨0, hN⟩ / 2 ≠ 0 := hh₂.ne'
    have hbp :
        -(-((x 0 + x ⟨1, Nat.succ_lt_succ hN⟩) / 2) / (meshStep x ⟨0, hN⟩ / 2)) /
          (1 / (meshStep x ⟨0, hN⟩ / 2)) =
        (x 0 + x ⟨1, Nat.succ_lt_succ hN⟩) / 2 := by
      field_simp [hne]
    rw [hbp]
    exact hxm_mem
  · refine ⟨one_div_pos.mpr hh₂, ?_⟩
    have hne : meshStep x ⟨0, hN⟩ / 2 ≠ 0 := hh₂.ne'
    have hbp :
        -(-x ⟨1, Nat.succ_lt_succ hN⟩ / (meshStep x ⟨0, hN⟩ / 2)) /
          (1 / (meshStep x ⟨0, hN⟩ / 2)) =
        x ⟨1, Nat.succ_lt_succ hN⟩ := by
      field_simp [hne]
    rw [hbp]
    exact hx.isIntervalSubdivision.mem_Icc ⟨1, Nat.succ_lt_succ hN⟩
  · refine ⟨zero_lt_one, ?_⟩
    simpa [div_one, neg_neg] using hxm_mem

/-- Free-hidden parameters `galerkinOscillatingParams hN4 hx hε M` realizing `u_h + M • hatBump₀₁`
(`4 ≤ N`). -/
def galerkinOscillatingParams {N : ℕ} (hN4 : 4 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    MimicNetParams N :=
  oscillatingMimicParams hN4 x (galerkinCoeffVec (Nat.zero_lt_of_lt hN4) hx hε) M

/-- `galerkinOscillatingParams` achieves `galerkinCost = 0` for arbitrary oscillation amplitude `M`.
-/
theorem galerkinCost_evalMimicNet_galerkinOscillatingParams {N : ℕ} (hN4 : 4 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) :
    galerkinCost (Nat.zero_lt_of_lt hN4) x ε
      (evalMimicNet (galerkinOscillatingParams hN4 hx hε M)) = 0 := by
  let hN := Nat.zero_lt_of_lt hN4
  rw [galerkinCost_eq_zero_iff hN hx hε]
  intro j
  rw [galerkinOscillatingParams, evalMimicNet_oscillatingMimicParams hN4 hx,
    hatBumpZeroOne_apply_node hN hx j, mul_zero, add_zero, galerkinFEFun_apply]

/-- Every `galerkinOscillatingParams hN4 hx hε M` is a global minimizer of `galerkinCost` over
`MimicNetParams N` despite its arbitrary off-node amplitude `M`. -/
theorem isMinOn_galerkinCost_galerkinOscillatingParams {N : ℕ} (hN4 : 4 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) :
    IsMinOn (fun P : MimicNetParams N ↦ galerkinCost (Nat.zero_lt_of_lt hN4) x ε (evalMimicNet P))
      Set.univ (galerkinOscillatingParams hN4 hx hε M) := by
  rw [isMinOn_univ_iff]
  intro P
  rw [galerkinCost_evalMimicNet_galerkinOscillatingParams]
  exact galerkinCost_nonneg _ x ε _

/-- At the first cell midpoint `(x_0 + x_1) / 2`, `evalMimicNet (galerkinOscillatingParams ... M)`
deviates from `galerkinFEFun` by exact signed amplitude `M`. -/
theorem evalMimicNet_galerkinOscillatingParams_midpoint {N : ℕ} (hN4 : 4 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) :
    evalMimicNet (galerkinOscillatingParams hN4 hx hε M)
        ((x 0 + x ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_lt hN4)⟩) / 2) -
      galerkinFEFun (Nat.zero_lt_of_lt hN4) hx hε
        ((x 0 + x ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_lt hN4)⟩) / 2) = M := by
  rw [galerkinOscillatingParams, evalMimicNet_oscillatingMimicParams hN4 hx,
    hatBumpZeroOne_midpoint (Nat.zero_lt_of_lt hN4) hx, galerkinFEFun_apply]
  ring

/-- Free-hidden parameters `supgOscillatingParams hN4 hx hε M` realizing `u_h^s + M • hatBump₀₁`
(`4 ≤ N`). -/
def supgOscillatingParams {N : ℕ} (hN4 : 4 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    MimicNetParams N :=
  oscillatingMimicParams hN4 x (supgCoeffVec (Nat.zero_lt_of_lt hN4) hx hε) M

/-- `supgOscillatingParams` achieves `supgCost = 0` for arbitrary oscillation amplitude `M`. -/
theorem supgCost_evalMimicNet_supgOscillatingParams {N : ℕ} (hN4 : 4 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) :
    supgCost (Nat.zero_lt_of_lt hN4) x ε
      (evalMimicNet (supgOscillatingParams hN4 hx hε M)) = 0 := by
  let hN := Nat.zero_lt_of_lt hN4
  rw [supgCost_eq_zero_iff hN hx hε]
  intro j
  rw [supgOscillatingParams, evalMimicNet_oscillatingMimicParams hN4 hx,
    hatBumpZeroOne_apply_node hN hx j, mul_zero, add_zero, supgFEFun_apply]

/-- Every `supgOscillatingParams hN4 hx hε M` is a global minimizer of `supgCost` over
`MimicNetParams N`. -/
theorem isMinOn_supgCost_supgOscillatingParams {N : ℕ} (hN4 : 4 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) :
    IsMinOn (fun P : MimicNetParams N ↦ supgCost (Nat.zero_lt_of_lt hN4) x ε (evalMimicNet P))
      Set.univ (supgOscillatingParams hN4 hx hε M) := by
  rw [isMinOn_univ_iff]
  intro P
  rw [supgCost_evalMimicNet_supgOscillatingParams]
  exact supgCost_nonneg _ x ε _

/-- At `(x_0 + x_1) / 2`, `evalMimicNet (supgOscillatingParams ... M)` deviates from `supgFEFun` by
exact signed amplitude `M`. -/
theorem evalMimicNet_supgOscillatingParams_midpoint {N : ℕ} (hN4 : 4 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) :
    evalMimicNet (supgOscillatingParams hN4 hx hε M)
        ((x 0 + x ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_lt hN4)⟩) / 2) -
      supgFEFun (Nat.zero_lt_of_lt hN4) hx hε
        ((x 0 + x ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_lt hN4)⟩) / 2) = M := by
  rw [supgOscillatingParams, evalMimicNet_oscillatingMimicParams hN4 hx,
    hatBumpZeroOne_midpoint (Nat.zero_lt_of_lt hN4) hx, supgFEFun_apply]
  ring

end NodalBlindness

/-! ### 2. Fixed-Hidden-Layer Unique Recovery Theorem (`\eqref{fix}`) -/

section FixedHiddenRecovery

/-- **Fixed-hidden-layer unique recovery (Galerkin regime)**: when `(W^{[2]}, b^{[2]})` are fixed
to the stacked hat-basis blocks (`evalFixedHiddenNet hN x w`), every output weight tensor `w`
attaining `galerkinCost = 0` recovers `galerkinFEFun hN hx hε` identically across `[0, 1]`. -/
theorem eqOn_galerkinFEFun_of_galerkinCost_evalFixedHiddenNet_eq_zero {N : ℕ} (hN : 0 < N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    {w : Fin (N - 1) → Fin 3 → ℝ}
    (hcost : galerkinCost hN x ε (evalFixedHiddenNet hN x w) = 0) :
    Set.EqOn (evalFixedHiddenNet hN x w) (galerkinFEFun hN hx hε) (Set.Icc 0 1) := by
  have hnodes := (galerkinCost_eq_zero_iff hN hx hε _).mp hcost
  have hF0 : evalFixedHiddenNet hN x w 0 = 0 := evalFixedHiddenNet_zero hN hx w
  have hF1 : evalFixedHiddenNet hN x w 1 = 0 := by
    have hlast := hnodes (Fin.last N)
    rw [hx.isIntervalSubdivision.apply_last, galerkinFEFun_apply,
      nodalHatExpansion_one hN hx] at hlast
    exact hlast
  have hrep := eqOn_nodalHatExpansion_of_cellwise_affine hN hx hF0 hF1
    (exists_continuousAffineMap_eqOn_evalFixedHiddenNet hN hx w)
  have hcoeff :
      (fun i : Fin (N - 1) ↦ evalFixedHiddenNet hN x w (x ⟨i.val + 1, by omega⟩)) =
        galerkinCoeffVec hN hx hε := by
    ext i
    rw [hnodes ⟨i.val + 1, by omega⟩, galerkinFEFun_apply,
      nodalHatExpansion_apply_interiorNode hN hx.strictMono]
  intro t ht
  rw [hrep ht, hcoeff, galerkinFEFun_apply]

/-- Consequently, any zero-cost fixed-hidden network has the exact same `L²(0, 1)` error against
`exactModelSolution ε` as `galerkinFEFun hN hx hε`. -/
theorem integral_sq_sub_exact_eq_of_galerkinCost_evalFixedHiddenNet_eq_zero {N : ℕ} (hN : 0 < N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    {w : Fin (N - 1) → Fin 3 → ℝ}
    (hcost : galerkinCost hN x ε (evalFixedHiddenNet hN x w) = 0) :
    ∫ t in (0 : ℝ)..1, (evalFixedHiddenNet hN x w t - exactModelSolution ε t) ^ 2 =
      ∫ t in (0 : ℝ)..1, (galerkinFEFun hN hx hε t - exactModelSolution ε t) ^ 2 := by
  have heq := eqOn_galerkinFEFun_of_galerkinCost_evalFixedHiddenNet_eq_zero hN hx hε hcost
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  rw [heq ht]

/-- **Fixed-hidden-layer unique recovery (SUPG regime)**: when `(W^{[2]}, b^{[2]})` are fixed to
the stacked hat-basis blocks, every output weight tensor `w` attaining `supgCost = 0` recovers
`supgFEFun hN hx hε` identically across `[0, 1]`. -/
theorem eqOn_supgFEFun_of_supgCost_evalFixedHiddenNet_eq_zero {N : ℕ} (hN : 0 < N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    {w : Fin (N - 1) → Fin 3 → ℝ}
    (hcost : supgCost hN x ε (evalFixedHiddenNet hN x w) = 0) :
    Set.EqOn (evalFixedHiddenNet hN x w) (supgFEFun hN hx hε) (Set.Icc 0 1) := by
  have hnodes := (supgCost_eq_zero_iff hN hx hε _).mp hcost
  have hF0 : evalFixedHiddenNet hN x w 0 = 0 := evalFixedHiddenNet_zero hN hx w
  have hF1 : evalFixedHiddenNet hN x w 1 = 0 := by
    have hlast := hnodes (Fin.last N)
    rw [hx.isIntervalSubdivision.apply_last, supgFEFun_apply,
      nodalHatExpansion_one hN hx] at hlast
    exact hlast
  have hrep := eqOn_nodalHatExpansion_of_cellwise_affine hN hx hF0 hF1
    (exists_continuousAffineMap_eqOn_evalFixedHiddenNet hN hx w)
  have hcoeff :
      (fun i : Fin (N - 1) ↦ evalFixedHiddenNet hN x w (x ⟨i.val + 1, by omega⟩)) =
        supgCoeffVec hN hx hε := by
    ext i
    rw [hnodes ⟨i.val + 1, by omega⟩, supgFEFun_apply,
      nodalHatExpansion_apply_interiorNode hN hx.strictMono]
  intro t ht
  rw [hrep ht, hcoeff, supgFEFun_apply]

/-- Consequently, any zero-`supgCost` fixed-hidden network has the exact same `L²(0, 1)` error
against `exactModelSolution ε` as `supgFEFun hN hx hε`. -/
theorem integral_sq_sub_exact_eq_of_supgCost_evalFixedHiddenNet_eq_zero {N : ℕ} (hN : 0 < N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) {ε : ℝ} (hε : 0 < ε)
    {w : Fin (N - 1) → Fin 3 → ℝ}
    (hcost : supgCost hN x ε (evalFixedHiddenNet hN x w) = 0) :
    ∫ t in (0 : ℝ)..1, (evalFixedHiddenNet hN x w t - exactModelSolution ε t) ^ 2 =
      ∫ t in (0 : ℝ)..1, (supgFEFun hN hx hε t - exactModelSolution ε t) ^ 2 := by
  have heq := eqOn_supgFEFun_of_supgCost_evalFixedHiddenNet_eq_zero hN hx hε hcost
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  rw [heq ht]

/-- Specialization of fixed-hidden SUPG unique recovery to `uniformPartition N` and
`uniformSupgCost`. -/
theorem eqOn_supgFEFun_of_uniformSupgCost_uniformPartition_evalFixedHiddenNet_eq_zero {N : ℕ}
    (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) {w : Fin (N - 1) → Fin 3 → ℝ}
    (hcost : uniformSupgCost hN (uniformPartition N) ε
      (evalFixedHiddenNet hN (uniformPartition N) w) = 0) :
    Set.EqOn (evalFixedHiddenNet hN (uniformPartition N) w)
      (supgFEFun hN (isStrictIntervalSubdivision_uniformPartition hN) hε) (Set.Icc 0 1) := by
  rw [← supgCost_uniformPartition_eq_uniformSupgCost] at hcost
  exact eqOn_supgFEFun_of_supgCost_evalFixedHiddenNet_eq_zero hN
    (isStrictIntervalSubdivision_uniformPartition hN) hε hcost

end FixedHiddenRecovery

/-! ### 3. Inviscid Limit `G(x) = x` and Exact SUPG Cost `Cost(G) = 1` -/

section InviscidLimitCost

/-- On every strict subdivision `x` of `[0, 1]` (`2 ≤ N`) and for every `ε : ℝ`, the reduced
inviscid limit function `limitSolution` (`G(t) = t`) has exact `supgCost` equal to `1`: all
`N - 1` interior SUPG residuals vanish identically, leaving only `G(0)^2 + G(1)^2 = 0 + 1 = 1`. -/
theorem supgCost_limitSolution_eq_one {N : ℕ} (hN2 : 2 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) :
    supgCost (Nat.zero_lt_of_lt hN2) x ε limitSolution = 1 := by
  let hN := Nat.zero_lt_of_lt hN2
  rw [supgCost_apply, limitSolution_zero, limitSolution_one]
  have hsum :
      (∑ i : Fin (N - 1),
        (ε * discreteDiffusionBracket hN x limitSolution i +
          (limitSolution (x ⟨i.val + 1, by omega⟩) - limitSolution (x ⟨i.val, by omega⟩)) -
          meshStep x ⟨i.val, by omega⟩) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hh0 : 0 < meshStep x ⟨i.val, by omega⟩ := meshStep_pos hx _
    have hh1 : 0 < meshStep x ⟨i.val + 1, by omega⟩ := meshStep_pos hx _
    have hbr : discreteDiffusionBracket hN x limitSolution i = 0 := by
      rw [discreteDiffusionBracket_apply, limitSolution_apply, limitSolution_apply,
        limitSolution_apply]
      have hd0 : x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩ =
          meshStep x ⟨i.val, by omega⟩ := rfl
      have hd1 : x ⟨i.val + 2, by omega⟩ - x ⟨i.val + 1, by omega⟩ =
          meshStep x ⟨i.val + 1, by omega⟩ := rfl
      have hne0 : meshStep x ⟨i.val, by omega⟩ ≠ 0 := hh0.ne'
      have hne1 : meshStep x ⟨i.val + 1, by omega⟩ ≠ 0 := hh1.ne'
      calc
        -(1 / meshStep x ⟨i.val, by omega⟩) * x ⟨i.val, by omega⟩ +
            (1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩) *
              x ⟨i.val + 1, by omega⟩ -
            (1 / meshStep x ⟨i.val + 1, by omega⟩) * x ⟨i.val + 2, by omega⟩
          = (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩) / meshStep x ⟨i.val, by omega⟩ -
              (x ⟨i.val + 2, by omega⟩ - x ⟨i.val + 1, by omega⟩) /
                meshStep x ⟨i.val + 1, by omega⟩ := by ring
        _ = 1 - 1 := by rw [hd0, hd1, div_self hne0, div_self hne1]
        _ = 0 := sub_self 1
    rw [hbr, mul_zero, zero_add, limitSolution_apply, limitSolution_apply]
    have hd0 : x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩ = meshStep x ⟨i.val, by omega⟩ := rfl
    rw [hd0, sub_self, zero_pow two_ne_zero]
  rw [hsum]
  norm_num

/-- On `uniformPartition N` (`2 ≤ N`), `uniformSupgCost` evaluated at `limitSolution` equals `1`. -/
theorem uniformSupgCost_uniformPartition_limitSolution_eq_one {N : ℕ} (hN2 : 2 ≤ N) (ε : ℝ) :
    uniformSupgCost (Nat.zero_lt_of_lt hN2) (uniformPartition N) ε limitSolution = 1 := by
  rw [← supgCost_uniformPartition_eq_uniformSupgCost,
    supgCost_limitSolution_eq_one hN2
      (isStrictIntervalSubdivision_uniformPartition (Nat.zero_lt_of_lt hN2)) ε]

/-- The fixed-hidden-layer network with `limitFixedWeights hN2 x` (`w_{1}^{3,1} = h_0`, all other
weights zero) has exact `supgCost` equal to `1`. -/
theorem supgCost_evalFixedHiddenNet_limitFixedWeights_eq_one {N : ℕ} (hN2 : 2 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) (ε : ℝ) :
    supgCost (Nat.zero_lt_of_lt hN2) x ε
      (evalFixedHiddenNet (Nat.zero_lt_of_lt hN2) x (limitFixedWeights hN2 x)) = 1 := by
  let hN := Nat.zero_lt_of_lt hN2
  rw [supgCost_eq_of_eq_nodes hN hx ε
    (F₂ := limitSolution) fun j ↦ ?_, supgCost_limitSolution_eq_one hN2 hx ε]
  rw [evalFixedHiddenNet_limitFixedWeights_of_mem_Icc hN2 hx (hx.isIntervalSubdivision.mem_Icc j),
    limitSolution_apply]

/-- While incurring `supgCost = 1`, `evalFixedHiddenNet _ x (limitFixedWeights hN2 x)` approximates
`exactModelSolution ε` in `L²(0, 1)` within squared error `< ε / 2` for every `ε > 0`. -/
theorem integral_evalFixedHiddenNet_limitFixedWeights_sub_exactModelSolution_sq_lt {N : ℕ}
    (hN2 : 2 ≤ N) {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ t in (0 : ℝ)..1,
      (evalFixedHiddenNet (Nat.zero_lt_of_lt hN2) x (limitFixedWeights hN2 x) t -
        exactModelSolution ε t) ^ 2 < ε / 2 := by
  have heq :
      ∫ t in (0 : ℝ)..1,
        (evalFixedHiddenNet (Nat.zero_lt_of_lt hN2) x (limitFixedWeights hN2 x) t -
          exactModelSolution ε t) ^ 2 =
      ∫ t in (0 : ℝ)..1, (exactModelSolution ε t - limitSolution t) ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [evalFixedHiddenNet_limitFixedWeights_of_mem_Icc hN2 hx ht, limitSolution_apply]
    ring
  rw [heq]
  exact integral_exactModelSolution_sub_limitSolution_sq_lt hε

end InviscidLimitCost

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-degenerate intended-domain sanity check (`N = 4`, `uniformPartition 4`,
diffusion regime `ε₁ = 1 / 10` and convection-dominated regime `ε₂ = 1 / 1000`) verifying that
weak/classical solutions, Galerkin and SUPG finite element spaces (`dim V_h = 3`), three-layer
ReLU mimic networks (`dim = 27`), zero-cost off-node oscillations (`M = 1`), fixed-hidden unique
recovery, and the inviscid limit `G(x) = x` (`Cost(G) = 1`) are jointly inhabited. -/
theorem intendedDomain_joint_witness :
    let hN : 0 < 4 := by decide
    let hN2 : 2 ≤ 4 := by decide
    let hN4 : 4 ≤ 4 := le_rfl
    let hx := isStrictIntervalSubdivision_uniformPartition hN
    let hε₁ : (0 : ℝ) < 1 / 10 := by norm_num
    Module.finrank ℝ (feSubspace hN hx) = 3 ∧
      Module.finrank ℝ (MimicNetParams 4) = 27 ∧
      galerkinCost hN (uniformPartition 4) (1 / 10)
        (evalMimicNet (galerkinMimicParams hN hx hε₁)) = 0 ∧
      galerkinCost hN (uniformPartition 4) (1 / 10)
        (evalMimicNet (galerkinOscillatingParams hN4 hx hε₁ 1)) = 0 ∧
      evalMimicNet (galerkinOscillatingParams hN4 hx hε₁ 1)
          ((uniformPartition 4 0 + uniformPartition 4 ⟨1, by decide⟩) / 2) -
        galerkinFEFun hN hx hε₁
          ((uniformPartition 4 0 + uniformPartition 4 ⟨1, by decide⟩) / 2) = 1 ∧
      supgCost hN (uniformPartition 4) (1 / 1000)
        (evalFixedHiddenNet hN (uniformPartition 4) (limitFixedWeights hN2 (uniformPartition 4))) =
          1 ∧
      ∫ t in (0 : ℝ)..1,
        (evalFixedHiddenNet hN (uniformPartition 4) (limitFixedWeights hN2 (uniformPartition 4)) t -
          exactModelSolution (1 / 1000) t) ^ 2 < (1 / 1000 : ℝ) / 2 := by
  dsimp only
  let hN : 0 < 4 := by decide
  let hN2 : 2 ≤ 4 := by decide
  let hN4 : 4 ≤ 4 := le_rfl
  let hx := isStrictIntervalSubdivision_uniformPartition hN
  let hε₁ : (0 : ℝ) < 1 / 10 := by norm_num
  let hε₂ : (0 : ℝ) < 1 / 1000 := by norm_num
  exact ⟨by rw [finrank_feSubspace hN hx],
    by rw [finrank_mimicNetParams 4],
    galerkinCost_evalMimicNet_galerkinMimicParams hN hx hε₁,
    galerkinCost_evalMimicNet_galerkinOscillatingParams hN4 hx hε₁ 1,
    evalMimicNet_galerkinOscillatingParams_midpoint hN4 hx hε₁ 1,
    supgCost_evalFixedHiddenNet_limitFixedWeights_eq_one hN2 hx (1 / 1000),
    integral_evalFixedHiddenNet_limitFixedWeights_sub_exactModelSolution_sq_lt hN2 hx hε₂⟩

end NonVacuity

end Papers.arxiv_2405_06488

end
