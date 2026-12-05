module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Vaziri and Huazhen Fang,
"Optimal Inferential Control of Convolutional Neural Networks", arXiv:2410.09663 (v1),
https://arxiv.org/abs/2410.09663. Original paper copyright (c) 2024 Ali Vaziri and Huazhen Fang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2410_09663.ProblemSetup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Non-Degenerate Depth-2 Nonlinear 2D CNN Benchmark

This module instantiates the general `SpatiotemporalConvNet` and MPC rollout framework on a
concrete, non-degenerate depth-2, 2-channel `Real.tanh` 2D convolutional surrogate on a `2 × 2`
spatial grid (`n = 4, l = 4, m = 2`, `112` scalar parameters), demonstrating joint continuity,
steady-state equilibrium at `(0, 0)`, strict nonlinearity, and unique global horizon-`5` MPC
minimizer attainment at `w = 0`.

## Main declarations (`Papers.arxiv_2410_09663.*`)

- `burgersBenchmarkHeadLayer`, `burgersBenchmarkTailLayer`, `burgersBenchmarkConv2DNet`,
  `burgersBenchmarkConvNet`, `burgersBenchmarkConvNet_properties`.

## Source correspondence

From `ArXiv_OIC_CNN.tex` (`arXiv:2410.09663v1`):

- Eq. (1) and Eq. (3) (non-degenerate intended-domain instantiation on a multi-channel 2D CNN
  surrogate):
  `burgersBenchmarkHeadLayer`, `burgersBenchmarkTailLayer`, `burgersBenchmarkConv2DNet`,
  `burgersBenchmarkConvNet`, `burgersBenchmarkConvNet_properties`.
-/

public section

namespace Papers.arxiv_2410_09663

open NeuralNetwork PaperLib.NeuralNetwork
open scoped Matrix

/-! ### Concrete Depth-2 Nonlinear 2-Channel 2D CNN Surrogate Benchmark -/

section ConcreteBenchmark

/-- Input `3 × 3` strided convolutional layer mapping `4` stacked state-control channels
`(C_x + C_u = 2 + 2)` to `2` hidden channels on a `2 × 2` spatial grid with same-padding
(`pad = 1`), unit stride, and zero bias. -/
def burgersBenchmarkHeadLayer : StridedConv2DLayer 4 2 2 2 3 3 1 1 1 1 2 2 where
  weight o c := Matrix.of fun u v ↦
    if (c.1 = o.1 ∨ c.1 = o.1 + 2) ∧ u.1 = 1 ∧ v.1 = 1 then 1 else 0
  bias := 0

/-- Output `3 × 3` strided convolutional layer mapping `2` hidden channels to `2` output velocity
channels on a `2 × 2` spatial grid with same-padding (`pad = 1`), unit stride, and zero bias. -/
def burgersBenchmarkTailLayer : StridedConv2DLayer 2 2 2 2 3 3 1 1 1 1 2 2 where
  weight o c := Matrix.of fun u v ↦
    if o = c ∧ u.1 = 1 ∧ v.1 = 1 then 1 else 0
  bias := 0

/-- Depth-`2` bundled `Conv2DNet` chaining `burgersBenchmarkHeadLayer` and
`burgersBenchmarkTailLayer`. -/
def burgersBenchmarkConv2DNet : Conv2DNet 4 2 2 2 2 2 where
  chain := Conv2DChain.cons burgersBenchmarkHeadLayer
    (Conv2DChain.single burgersBenchmarkTailLayer)

/-- Concrete depth-`2` nonlinear (`Real.tanh`) `2`-channel `SpatiotemporalConvNet` on a `2 × 2`
spatial grid (`n = 4`, `l = 4`, `m = 2`). -/
noncomputable def burgersBenchmarkConvNet : SpatiotemporalConvNet 4 4 2 :=
  SpatiotemporalConvNet.ofChannelNet (C_x := 2) (C_u := 2) (H_g := 2)
    burgersBenchmarkConv2DNet Real.tanh

private lemma continuous_real_tanh : Continuous Real.tanh := by
  have hfun : Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma eval_burgersBenchmarkHeadLayer
    (x u : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    burgersBenchmarkHeadLayer.eval (concatChannels2D x u) = x + u := by
  ext o i j
  rw [StridedConv2DLayer.eval_apply]
  simp only [burgersBenchmarkHeadLayer, Pi.zero_apply, add_zero, Matrix.of_apply,
    Pi.add_apply, Matrix.add_apply, Nat.cast_one, one_mul]
  have hinner (c : Fin 4) :
      (∑ u_1 : Fin 3, ∑ v : Fin 3,
        (if (c.1 = o.1 ∨ c.1 = o.1 + 2) ∧ u_1.1 = 1 ∧ v.1 = 1 then (1 : ℝ) else 0) *
          intZeroPad2D (concatChannels2D x u c) ((i.1 : ℤ) + (u_1.1 : ℤ) - 1)
            ((j.1 : ℤ) + (v.1 : ℤ) - 1)) =
        if c.1 = o.1 ∨ c.1 = o.1 + 2 then
          intZeroPad2D (concatChannels2D x u c) (i.1 : ℤ) (j.1 : ℤ)
        else 0 := by
    rw [Fintype.sum_eq_single (1 : Fin 3) fun u_1 hu ↦ Finset.sum_eq_zero fun v _ ↦ by
      have hu1 : u_1.1 ≠ 1 := fun h ↦ hu (Fin.ext h)
      simp [hu1]]
    rw [Fintype.sum_eq_single (1 : Fin 3) fun v hv ↦ by
      have hv1 : v.1 ≠ 1 := fun h ↦ hv (Fin.ext h)
      simp [hv1]]
    have hi : (i.1 : ℤ) + ((1 : Fin 3).1 : ℤ) - 1 = (i.1 : ℤ) := by simp
    have hj : (j.1 : ℤ) + ((1 : Fin 3).1 : ℤ) - 1 = (j.1 : ℤ) := by simp
    rw [hi, hj]
    by_cases hc : c.1 = o.1 ∨ c.1 = o.1 + 2 <;> simp [hc]
  simp_rw [hinner]
  change (∑ c : Fin (2 + 2),
      if c.1 = o.1 ∨ c.1 = o.1 + 2 then
        intZeroPad2D (concatChannels2D x u c) (i.1 : ℤ) (j.1 : ℤ)
      else 0) = x o i j + u o i j
  rw [Fin.sum_univ_add]
  have h₁ : (∑ c₁ : Fin 2,
      if (Fin.castAdd 2 c₁).1 = o.1 ∨ (Fin.castAdd 2 c₁).1 = o.1 + 2 then
        intZeroPad2D (concatChannels2D x u (Fin.castAdd 2 c₁)) (i.1 : ℤ) (j.1 : ℤ)
      else 0) = x o i j := by
    rw [Fintype.sum_eq_single o fun c₁ hc₁ ↦ by
      have hne : ¬ ((Fin.castAdd 2 c₁).1 = o.1 ∨ (Fin.castAdd 2 c₁).1 = o.1 + 2) := by
        have hval : c₁.1 ≠ o.1 := fun hv ↦ hc₁ (Fin.ext hv)
        have hc_lt : c₁.1 < 2 := c₁.2
        simp only [Fin.val_castAdd]; omega
      exact ite_eq_right hne]
    simp
  have h₂ : (∑ c₂ : Fin 2,
      if (Fin.natAdd 2 c₂).1 = o.1 ∨ (Fin.natAdd 2 c₂).1 = o.1 + 2 then
        intZeroPad2D (concatChannels2D x u (Fin.natAdd 2 c₂)) (i.1 : ℤ) (j.1 : ℤ)
      else 0) = u o i j := by
    rw [Fintype.sum_eq_single o fun c₂ hc₂ ↦ by
      have hne : ¬ ((Fin.natAdd 2 c₂).1 = o.1 ∨ (Fin.natAdd 2 c₂).1 = o.1 + 2) := by
        have hval : c₂.1 ≠ o.1 := fun hv ↦ hc₂ (Fin.ext hv)
        have ho_lt : o.1 < 2 := o.2
        simp only [Fin.val_natAdd]; omega
      exact ite_eq_right hne]
    have hhit : (Fin.natAdd 2 o).1 = o.1 ∨ (Fin.natAdd 2 o).1 = o.1 + 2 := by
      simp only [Fin.val_natAdd]; omega
    rw [ite_eq_left hhit, concatChannels2D_natAdd, intZeroPad2D_natCast]
  rw [h₁, h₂]

private lemma eval_burgersBenchmarkTailLayer (z : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    burgersBenchmarkTailLayer.eval z = z := by
  ext o i j
  rw [StridedConv2DLayer.eval_apply]
  simp only [burgersBenchmarkTailLayer, Pi.zero_apply, add_zero, Matrix.of_apply]
  rw [Fintype.sum_eq_single o fun c hc ↦
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hc.symm]]
  rw [Fintype.sum_eq_single (1 : Fin 3) fun u hu ↦ Finset.sum_eq_zero fun v _ ↦ by
    have hu1 : u.1 ≠ 1 := fun h ↦ hu (Fin.ext h)
    simp [hu1]]
  rw [Fintype.sum_eq_single (1 : Fin 3) fun v hv ↦ by
    have hv1 : v.1 ≠ 1 := fun h ↦ hv (Fin.ext h)
    simp [hv1]]
  simp only [Fin.val_one, and_self, ↓reduceIte, one_mul, Nat.cast_one]
  have hi : (i.1 : ℤ) + 1 - 1 = (i.1 : ℤ) := by omega
  have hj : (j.1 : ℤ) + 1 - 1 = (j.1 : ℤ) := by omega
  rw [hi, hj, intZeroPad2D_natCast]

/-- Intended-domain verification for `burgersBenchmarkConvNet`:
1. depth is `2` (`1 < length`);
2. convolutional parameter count is `112` (`0 < paramCount`);
3. the activation `Real.tanh` is continuous;
4. `(0, 0)` is a steady-state equilibrium (`IsSteadyState 0 0`);
5. the surrogate map is strictly nonlinear (`eval (X₁ + X₂) 0 ≠ eval X₁ 0 + eval X₂ 0`);
6. over horizon `H = 5` with unit weights, `w = 0` is the unique global MPC minimizer starting from
   `(0, 0, 0)`. -/
theorem burgersBenchmarkConvNet_properties :
    burgersBenchmarkConvNet.length = 2 ∧
      burgersBenchmarkConvNet.paramCount = 112 ∧
      0 < burgersBenchmarkConvNet.paramCount ∧
      Continuous burgersBenchmarkConvNet.act ∧
      burgersBenchmarkConvNet.IsSteadyState 0 0 ∧
      (∃ X₁ X₂ : Matrix (Fin 4) (Fin 2) ℝ,
        burgersBenchmarkConvNet.eval (X₁ + X₂) 0 ≠
          burgersBenchmarkConvNet.eval X₁ 0 + burgersBenchmarkConvNet.eval X₂ 0) ∧
      (∀ w : Fin 5 → Matrix (Fin 4) (Fin 2) ℝ,
        IsMinOn (mpcRolloutCost burgersBenchmarkConvNet 0 0
          (1 : Matrix (Fin 4) (Fin 4) ℝ) (1 : Matrix (Fin 4) (Fin 4) ℝ)
          (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 0) Set.univ w ↔ w = 0) := by
  have hlen : burgersBenchmarkConvNet.length = 2 := by
    simp [burgersBenchmarkConvNet, burgersBenchmarkConv2DNet, Conv2DNet.length_mk,
      Conv2DChain.length_cons, Conv2DChain.length_single]
  have hparam : burgersBenchmarkConvNet.paramCount = 112 := by
    simp [burgersBenchmarkConvNet, burgersBenchmarkConv2DNet, Conv2DNet.paramCount_mk,
      Conv2DChain.paramCount_cons, Conv2DChain.paramCount_single]
  have hcont : Continuous burgersBenchmarkConvNet.act := by
    simpa [burgersBenchmarkConvNet] using continuous_real_tanh
  have hss : burgersBenchmarkConvNet.IsSteadyState 0 0 := by
    rw [SpatiotemporalConvNet.isSteadyState_iff, burgersBenchmarkConvNet,
      SpatiotemporalConvNet.eval_ofChannelNet, Conv2DNet.evalMatrixPair_def]
    simp only [map_zero, burgersBenchmarkConv2DNet, Conv2DNet.realize_mk,
      Conv2DChain.realize_cons, Conv2DChain.realize_single, eval_burgersBenchmarkHeadLayer,
      add_zero, eval_burgersBenchmarkTailLayer]
    have hact0 : actFeature2D Real.tanh (0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      ext c i j; simp [Real.tanh_zero]
    rw [hact0, map_zero]
  have hnonlin : ∃ X₁ X₂ : Matrix (Fin 4) (Fin 2) ℝ,
      burgersBenchmarkConvNet.eval (X₁ + X₂) 0 ≠
        burgersBenchmarkConvNet.eval X₁ 0 + burgersBenchmarkConvNet.eval X₂ 0 := by
    let M₁ : Matrix (Fin (2 * 2)) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    refine ⟨M₁, M₁, ?_⟩
    intro heq
    rw [burgersBenchmarkConvNet, SpatiotemporalConvNet.eval_ofChannelNet,
      SpatiotemporalConvNet.eval_ofChannelNet] at heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [Conv2DNet.evalMatrixPair_def, map_zero, burgersBenchmarkConv2DNet,
      Conv2DNet.realize_mk, Conv2DChain.realize_cons, Conv2DChain.realize_single,
      eval_burgersBenchmarkHeadLayer, add_zero, eval_burgersBenchmarkTailLayer, Matrix.add_apply,
      feature2DMatrixEquiv_apply, actFeature2D_apply, feature2DMatrixEquiv_symm_apply, M₁,
      Matrix.of_apply] at h00
    have htanh_two : Real.tanh (1 + 1) < Real.tanh 1 + Real.tanh 1 := by
      have h1 : Real.tanh (1 + 1) =
          (Real.tanh 1 + Real.tanh 1) / (1 + Real.tanh 1 * Real.tanh 1) := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add]
        have hc : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
        have hd : Real.cosh 1 * Real.cosh 1 + Real.sinh 1 * Real.sinh 1 ≠ 0 := by
          have hp1 := Real.cosh_pos 1
          have hsq : 0 ≤ Real.sinh 1 * Real.sinh 1 := mul_self_nonneg _
          nlinarith
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp [hc, hd]
      have hpos : 0 < Real.tanh 1 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1)
      rw [h1]
      exact div_lt_self (by linarith) (by nlinarith)
    linarith
  exact ⟨hlen, hparam, by omega, hcont, hss, hnonlin,
    isMinOn_univ_mpcRolloutCost_iff_eq_zero hss Matrix.PosDef.one Matrix.PosDef.one
      Matrix.PosDef.one 0⟩

end ConcreteBenchmark

end Papers.arxiv_2410_09663
