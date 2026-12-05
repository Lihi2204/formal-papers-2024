/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeming Xu, Ziyuan Guo, Kaihong Lu, Huanshui
   Zhang, "Distributed Optimization Algorithm with Superlinear Convergence Rate",
   arXiv:2409.12392, https://arxiv.org/abs/2409.12392, DOI:
   https://doi.org/10.1007/s11432-025-4848-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ConvergenceRate
public import Papers.arxiv_2409_12392.ControlAlgorithm
public import Papers.arxiv_2409_12392.PenaltySpectrum

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.Gradient

/-!
# Local Q-Superlinear Convergence of DOBOC

This file formalizes Section IV (`Theorem 1` and its exact linearization, quadratic special
case, quantitative Lipschitz-Hessian refinement, and erratum disproofs) of
`Superlinear_optimization_based_on_optimal_control.tex` (arXiv:2409.12392).

Under `C²` regularity alone (`HasBoundedLocalHessians f m M`, with no `C³` hypothesis), any
global minimizer `xStar` of `penaltyObj f W lam` is a fixed point of `dobocStep` and
`dobocIter`, the Hessian operator field `TauCeti.hessianOperator (penaltyObj f W lam)` is
continuous, and the DOBOC direction and outer step admit the exact Fréchet derivatives
`I - (I - eta • ∇² F(xStar)) ^ (k + 1)` and `(I - eta • ∇² F(xStar)) ^ (k + 1)` at `xStar`.

Using the exact inverse-Hessian representation `dobocDir_eq_one_sub_pow_inv_penaltyObj`, we
prove the unmodified-hypothesis Theorem 1: whenever `dobocIter f W lam eta x₀` converges to
`xStar` under `0 < eta < 2 / penaltySmoothConst W M lam`, both the Peano/Taylor linearization
remainder and the step error itself are `o(‖x_k - xStar‖)`, yielding
`ConvergesQSuperlinearlyTo (dobocIter f W lam eta x₀) xStar`.

## Main declarations

* Minimizer fixed-point and `C²` Fréchet linearization:
  `Optimization.gradient_penaltyObj_eq_zero_of_isMinOn`,
  `Optimization.dobocDir_eq_zero_of_isMinOn`, `Optimization.dobocStep_eq_self_of_isMinOn`,
  `Optimization.dobocIter_eq_const_of_isMinOn`,
  `Optimization.continuous_hessianOperator_penaltyObj`, `Optimization.continuous_networkHess`,
  `Optimization.hasFDerivAt_dobocDir_of_gradient_eq_zero`,
  `Optimization.hasFDerivAt_dobocStep_of_gradient_eq_zero`,
  `Optimization.hasFDerivAt_dobocDir_of_isMinOn`, `Optimization.fderiv_dobocDir_of_isMinOn`,
  `Optimization.hasFDerivAt_dobocStep_of_isMinOn`,
  `Optimization.hasFDerivAt_dobocDir_of_isConsensusWeight`,
  `Optimization.fderiv_dobocDir_of_isConsensusWeight`,
  `Optimization.hasFDerivAt_dobocStep_of_isConsensusWeight`.
* Theorem 1 (unmodified hypotheses, `C²` regularity):
  `Optimization.doboc_contraction_norm_lt_one`,
  `Optimization.dobocIter_sub_isLittleO_of_doublyStochastic`,
  `Optimization.dobocIter_sub_isLittleO`,
  `Optimization.dobocIter_sub_linearized_isLittleO_of_doublyStochastic`,
  `Optimization.dobocIter_sub_linearized_isLittleO`,
  `Optimization.convergesQSuperlinearlyTo_dobocIter_of_doublyStochastic`,
  `Optimization.convergesQSuperlinearlyTo_dobocIter`.
* Exact quadratic contraction and quantitative Lipschitz-Hessian bound:
  `Optimization.dobocIter_sub_eq_pow_of_hessianOperator_const`,
  `Optimization.norm_dobocIter_sub_le_pow_of_hessianOperator_const`,
  `Optimization.convergesQSuperlinearlyTo_dobocIter_of_hessianOperator_const_of_doublyStochastic`,
  `Optimization.convergesQSuperlinearlyTo_dobocIter_of_hessianOperator_const`,
  `Optimization.norm_dobocIter_sub_le_of_hasLipschitzHessian_of_doublyStochastic`,
  `Optimization.norm_dobocIter_sub_le_of_hasLipschitzHessian`.
* Erratum 4 disproofs and joint multi-agent witness:
  `Optimization.exists_dobocIter_not_le_pow_opNorm_pos`,
  `Optimization.exists_dobocIter_not_eventually_le_pow_opNorm`,
  `Optimization.superlinearConvergence_twoAgent_witness`.

## Source correspondence

From `Superlinear_optimization_based_on_optimal_control.tex`:

* Section IV (`Theorem 1`, lines 346–368):
  - Lines 354–357 minimizer fixed point and Fréchet linearization:
    `dobocDir_eq_zero_of_isMinOn`, `dobocStep_eq_self_of_isMinOn`,
    `hasFDerivAt_dobocDir_of_isMinOn`, `fderiv_dobocDir_of_isMinOn`,
    `hasFDerivAt_dobocStep_of_isMinOn`.
  - Lines 358–367 Peano/Taylor error asymptotic and contraction bound:
    `doboc_contraction_norm_lt_one`, `dobocIter_sub_linearized_isLittleO`,
    `dobocIter_sub_isLittleO`.
  - Theorem 1 conclusion (`Q`-superlinear convergence):
    `convergesQSuperlinearlyTo_dobocIter`,
    `convergesQSuperlinearlyTo_dobocIter_of_doublyStochastic`.

## Formalization Notes

* Erratum 4 (Section IV, Theorem 1, lines 346–350 & 360–367):
  Theorem 1 literally states the non-asymptotic contraction
  `‖x_{k+1} - x_*‖ ≤ ‖I - η ∇² F(x_*)‖ ^ (k + 1) * ‖x_k - x_*‖` for every `k` (even though its
  proof on line 362 uses `≈`), and omits explicit `o(‖x_k - x_*‖)` remainder bounds needed for
  varying `k`. On non-quadratic `C²` objectives satisfying all hypotheses of Theorem 1 (including
  `Tendsto (dobocIter f W lam eta x₀) atTop (𝓝 xStar)`), both the universal bound (`∀ k`) with
  `0 < c < 1` (`exists_dobocIter_not_le_pow_opNorm_pos`) and the eventual tail bound (`∀ᶠ k`) when
  `c = 0` (`exists_dobocIter_not_eventually_le_pow_opNorm`) are false. The literal inequality holds
  globally for constant local Hessians (`norm_dobocIter_sub_le_pow_of_hessianOperator_const`), and
  under `L`-Lipschitz local Hessians picks up an additive `(L / (2 * m)) * ‖x_k - x_*‖ ^ 2`
  remainder (`norm_dobocIter_sub_le_of_hasLipschitzHessian`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_12392

open _root_.Optimization PaperLib.Optimization PaperLib.Optimization.FirstOrder

open Asymptotics Filter InnerProductSpace Matrix Set Topology
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Minimizer Fixed-Point, Continuity, and Fréchet Linearization -/

section MinimizerFixedPointAndLinearization

/-- At any global minimizer `xStar` of `penaltyObj f W lam`, the gradient vanishes provided each
local objective `f i` is differentiable at `xStar i`. -/
theorem gradient_penaltyObj_eq_zero_of_isMinOn {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    {xStar : MultiAgentSpace n p} (hf : ∀ i, DifferentiableAt ℝ (f i) (xStar i))
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar) :
    gradient (penaltyObj f W lam) xStar = 0 := by
  have hloc : IsLocalMin (penaltyObj f W lam) xStar :=
    Eventually.of_forall fun y ↦ hxStar (mem_univ y)
  have hfderiv : fderiv ℝ (penaltyObj f W lam) xStar = 0 :=
    hloc.hasFDerivAt_eq_zero (differentiableAt_penaltyObj W lam hf).hasFDerivAt
  exact TauCeti.gradient_eq_zero_iff.mpr hfderiv

/-- At any global minimizer `xStar` of `penaltyObj f W lam`, all DOBOC inner directions vanish
under symmetric `W` and `C²` local objectives. -/
theorem dobocDir_eq_zero_of_isMinOn {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (lam eta : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    {xStar : MultiAgentSpace n p} (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (l : ℕ) :
    dobocDir f W lam eta xStar l = 0 :=
  dobocDir_eq_zero_of_gradient_penaltyObj_eq_zero hW lam eta hf
    (gradient_penaltyObj_eq_zero_of_isMinOn W lam
      (fun i ↦ (hf i).differentiable (by norm_num) (xStar i)) hxStar) l

/-- Every global minimizer `xStar` of `penaltyObj f W lam` is a fixed point of `dobocStep`
under symmetric `W` and `C²` local objectives. -/
theorem dobocStep_eq_self_of_isMinOn {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (lam eta : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    {xStar : MultiAgentSpace n p} (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (k : ℕ) :
    dobocStep f W lam eta k xStar = xStar :=
  dobocStep_eq_self_of_gradient_penaltyObj_eq_zero hW lam eta hf
    (gradient_penaltyObj_eq_zero_of_isMinOn W lam
      (fun i ↦ (hf i).differentiable (by norm_num) (xStar i)) hxStar) k

/-- Starting `dobocIter` at a global minimizer `xStar` keeps the trajectory at `xStar`. -/
theorem dobocIter_eq_const_of_isMinOn {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (lam eta : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    {xStar : MultiAgentSpace n p} (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (k : ℕ) :
    dobocIter f W lam eta xStar k = xStar := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dobocIter_succ, ih, dobocStep_eq_self_of_isMinOn hW lam eta hf hxStar k]

/-- Continuity of `x ↦ TauCeti.hessianOperator (penaltyObj f W lam) x` for `C²` local costs. -/
theorem continuous_hessianOperator_penaltyObj {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} (W : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (hf : ∀ i, ContDiff ℝ 2 (f i)) :
    Continuous (TauCeti.hessianOperator (penaltyObj f W lam)) :=
  ((contDiff_penaltyObj W lam hf).contDiff_hessianOperator (m := 0) (by norm_num)).continuous

/-- Continuity of `x ↦ networkHess f x` for `C²` local costs. -/
theorem continuous_networkHess {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : ∀ i, ContDiff ℝ 2 (f i)) :
    Continuous (networkHess f) := by
  have heq : networkHess f =
      TauCeti.hessianOperator (penaltyObj f (0 : Matrix (Fin n) (Fin n) ℝ) (0 : ℝ)) := by
    ext x v i
    rw [hessianOperator_penaltyObj (show (0 : Matrix (Fin n) (Fin n) ℝ).IsSymm from by ext; simp)
      (0 : ℝ) hf x]
    simp
  rw [heq]
  exact continuous_hessianOperator_penaltyObj 0 0 hf

private lemma sum_range_pow_mul_one_sub_op {R : Type*} [Ring R] (B : R) (m : ℕ) :
    (∑ j ∈ Finset.range m, B ^ j) * (1 - B) = 1 - B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

private lemma isLittleO_clm_apply_of_tendsto {α E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter α} {T : α → (F →L[ℝ] G)} {b : α → F} {g : α → E}
    (hT : Tendsto T l (𝓝 0)) (hb : b =O[l] g) :
    (fun x ↦ T x (b x)) =o[l] g := by
  obtain ⟨C, hC⟩ := hb.bound
  have hCpos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine isLittleO_iff.mpr fun c hc ↦ ?_
  have hT_ev := (tendsto_zero_iff_norm_tendsto_zero.mp hT).eventually
    (Iio_mem_nhds (div_pos hc hCpos))
  filter_upwards [hT_ev, hC] with x hxT hxb
  calc ‖T x (b x)‖ ≤ ‖T x‖ * ‖b x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (c / max C 1) * (max C 1 * ‖g x‖) :=
        mul_le_mul hxT.le (hxb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
          (norm_nonneg _) (div_pos hc hCpos).le
    _ = c * ‖g x‖ := by field_simp [hCpos.ne']

/-- Exact Fréchet derivative of `x ↦ dobocDir f W lam eta x k` at any `C²` critical point
`xStar` where `gradient (penaltyObj f W lam) xStar = 0`, requiring no `C³` regularity. -/
theorem hasFDerivAt_dobocDir_of_gradient_eq_zero {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (lam eta : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    {xStar : MultiAgentSpace n p} (hgrad : gradient (penaltyObj f W lam) xStar = 0) (k : ℕ) :
    HasFDerivAt (fun x ↦ dobocDir f W lam eta x k)
      ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar) ^ (k + 1))
      xStar := by
  set F := penaltyObj f W lam
  set H := TauCeti.hessianOperator F
  set B : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p := 1 - eta • H xStar
  let Φ : MultiAgentSpace n p → (MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) :=
    fun x ↦ eta • ∑ j ∈ Finset.range (k + 1),
      ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) - eta • H x) ^ j
  have hΦ_cont : Continuous Φ := by
    have hH : Continuous H := continuous_hessianOperator_penaltyObj W lam hf
    have hB : Continuous fun x ↦ (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) - eta • H x :=
      continuous_const.sub (hH.const_smul eta)
    have hsum : ∀ m : ℕ, Continuous fun x ↦ ∑ j ∈ Finset.range m,
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) - eta • H x) ^ j := by
      intro m
      induction m with
      | zero => simpa using continuous_const
      | succ m ih =>
        have hterm : Continuous fun x ↦
            ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) - eta • H x) ^ m :=
          (continuous_pow m).comp hB
        simpa only [Finset.sum_range_succ, Function.comp_def] using
          continuous_add.comp (ih.prodMk hterm)
    exact (hsum (k + 1)).const_smul eta
  have hg_fderiv : HasFDerivAt (gradient F) (H xStar) xStar :=
    (contDiff_penaltyObj W lam hf).contDiffAt.hasFDerivAt_gradient
  have hg_bigO : (fun x ↦ gradient F x) =O[𝓝 xStar] fun x ↦ x - xStar := by
    simpa [hgrad] using hg_fderiv.isBigO_sub
  have hΦ_tendsto : Tendsto (fun x ↦ Φ x - Φ xStar) (𝓝 xStar) (𝓝 0) := by
    simpa only [sub_self] using (hΦ_cont.tendsto xStar).sub_const (Φ xStar)
  have hterm1 : (fun x ↦ (Φ x - Φ xStar) (gradient F x)) =o[𝓝 xStar] fun x ↦ x - xStar :=
    isLittleO_clm_apply_of_tendsto hΦ_tendsto hg_bigO
  have hterm2 : (fun x ↦ Φ xStar (gradient F x - H xStar (x - xStar))) =o[𝓝 xStar]
      fun x ↦ x - xStar := by
    have hlo : (fun x ↦ gradient F x - H xStar (x - xStar)) =o[𝓝 xStar] fun x ↦ x - xStar := by
      simpa [hgrad] using hg_fderiv.isLittleO
    exact ((Φ xStar).isBigO_comp _ _).trans_isLittleO hlo
  have hcomb : (fun x ↦ Φ x (gradient F x) - (Φ xStar ∘L H xStar) (x - xStar)) =o[𝓝 xStar]
      fun x ↦ x - xStar := by
    have heq : (fun x ↦ Φ x (gradient F x) - (Φ xStar ∘L H xStar) (x - xStar)) =
        fun x ↦ (Φ x - Φ xStar) (gradient F x) + Φ xStar (gradient F x - H xStar (x - xStar)) := by
      funext x
      rw [ContinuousLinearMap.comp_apply, sub_apply, map_sub (Φ xStar)]
      exact (sub_add_sub_cancel ((Φ x) (gradient F x)) ((Φ xStar) (gradient F x))
        ((Φ xStar) ((H xStar) (x - xStar)))).symm
    rw [heq]
    exact hterm1.add hterm2
  have hmul_eq : Φ xStar ∘L H xStar = 1 - B ^ (k + 1) := by
    change Φ xStar * H xStar = 1 - B ^ (k + 1)
    dsimp only [Φ]
    rw [smul_mul_assoc, ← mul_smul_comm]
    conv_lhs => rhs; rw [show eta • H xStar = 1 - B by simp [B]]
    exact sum_range_pow_mul_one_sub_op B (k + 1)
  have hdir_eq : (fun x ↦ dobocDir f W lam eta x k) = fun x ↦ Φ x (gradient F x) :=
    funext fun x ↦ dobocDir_eq_sum_pow_penaltyObj hW lam eta hf x k
  rw [hdir_eq, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hzero : Φ xStar (gradient F xStar) = 0 := by simp [hgrad]
  have hshift : Tendsto (fun h : MultiAgentSpace n p ↦ xStar + h) (𝓝 0) (𝓝 xStar) := by
    simpa only [add_zero] using (continuous_const_add xStar).tendsto (0 : MultiAgentSpace n p)
  simpa only [hzero, sub_zero, hmul_eq, Function.comp_def, add_sub_cancel_left] using
    hcomb.comp_tendsto hshift

/-- Exact Fréchet derivative of `dobocStep f W lam eta k` at any `C²` critical point `xStar`. -/
theorem hasFDerivAt_dobocStep_of_gradient_eq_zero {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (lam eta : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    {xStar : MultiAgentSpace n p} (hgrad : gradient (penaltyObj f W lam) xStar = 0) (k : ℕ) :
    HasFDerivAt (dobocStep f W lam eta k)
      (((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar) ^ (k + 1))
      xStar := by
  rw [dobocStep_def]
  refine ((hasFDerivAt_id xStar).sub
    (hasFDerivAt_dobocDir_of_gradient_eq_zero hW lam eta hf hgrad k)).congr_fderiv ?_
  ext v
  simp [sub_apply, one_apply_eq_self]

/-- Exact Fréchet derivative `I - (I - eta • ∇² F(x_*)) ^ (k + 1)` of `dobocDir` at `xStar`
under symmetric doubly stochastic `W`, `0 < lam`, and `HasBoundedLocalHessians f m M`. -/
theorem hasFDerivAt_dobocDir_of_isMinOn {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (eta : ℝ) {xStar : MultiAgentSpace n p}
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar) (k : ℕ) :
    HasFDerivAt (fun x ↦ dobocDir f W lam eta x k)
      ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar) ^ (k + 1))
      xStar :=
  hasFDerivAt_dobocDir_of_gradient_eq_zero hWsymm lam eta hA1.contDiff
    ((isMinOn_penaltyObj_iff_gradient_eq_zero hWsymm hWds hlam hA1).mp hxStar) k

/-- Fréchet derivative `fderiv ℝ (fun x ↦ dobocDir f W lam eta x k) xStar` at `xStar`. -/
theorem fderiv_dobocDir_of_isMinOn {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (eta : ℝ) {xStar : MultiAgentSpace n p}
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar) (k : ℕ) :
    fderiv ℝ (fun x ↦ dobocDir f W lam eta x k) xStar =
      (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar) ^ (k + 1) :=
  (hasFDerivAt_dobocDir_of_isMinOn hWsymm hWds hlam hA1 eta hxStar k).fderiv

/-- Exact Fréchet derivative `(I - eta • ∇² F(x_*)) ^ (k + 1)` of `dobocStep` at `xStar`. -/
theorem hasFDerivAt_dobocStep_of_isMinOn {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (eta : ℝ) {xStar : MultiAgentSpace n p}
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar) (k : ℕ) :
    HasFDerivAt (dobocStep f W lam eta k)
      (((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar) ^ (k + 1))
      xStar :=
  hasFDerivAt_dobocStep_of_gradient_eq_zero hWsymm lam eta hA1.contDiff
    ((isMinOn_penaltyObj_iff_gradient_eq_zero hWsymm hWds hlam hA1).mp hxStar) k

/-- `IsConsensusWeight G W` wrapper for `Optimization.hasFDerivAt_dobocDir_of_isMinOn`. -/
theorem hasFDerivAt_dobocDir_of_isConsensusWeight {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ} (hGW : IsConsensusWeight G W) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (eta : ℝ) {xStar : MultiAgentSpace n p}
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar) (k : ℕ) :
    HasFDerivAt (fun x ↦ dobocDir f W lam eta x k)
      ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar) ^ (k + 1))
      xStar :=
  hasFDerivAt_dobocDir_of_isMinOn hGW.isSymm hGW.mem_doublyStochastic hlam hA1 eta hxStar k

/-- `IsConsensusWeight G W` wrapper for `Optimization.fderiv_dobocDir_of_isMinOn`. -/
theorem fderiv_dobocDir_of_isConsensusWeight {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ} (hGW : IsConsensusWeight G W) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (eta : ℝ) {xStar : MultiAgentSpace n p}
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar) (k : ℕ) :
    fderiv ℝ (fun x ↦ dobocDir f W lam eta x k) xStar =
      (1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        ((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
          eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar) ^ (k + 1) :=
  fderiv_dobocDir_of_isMinOn hGW.isSymm hGW.mem_doublyStochastic hlam hA1 eta hxStar k

/-- `IsConsensusWeight G W` wrapper for `Optimization.hasFDerivAt_dobocStep_of_isMinOn`. -/
theorem hasFDerivAt_dobocStep_of_isConsensusWeight {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ} (hGW : IsConsensusWeight G W) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (eta : ℝ) {xStar : MultiAgentSpace n p}
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar) (k : ℕ) :
    HasFDerivAt (dobocStep f W lam eta k)
      (((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar) ^ (k + 1))
      xStar :=
  hasFDerivAt_dobocStep_of_isMinOn hGW.isSymm hGW.mem_doublyStochastic hlam hA1 eta hxStar k

end MinimizerFixedPointAndLinearization

/-! ### Local Q-Superlinear Convergence of `dobocIter` -/

section SuperlinearConvergence

private lemma norm_pow_succ_le_op {R : Type*} [SeminormedRing R] (B : R) (k : ℕ) :
    ‖B ^ (k + 1)‖ ≤ ‖B‖ ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ B (k + 1), pow_succ ‖B‖ (k + 1)]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg B))

private lemma norm_penaltyHessEquiv_symm_apply_le {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (x v : MultiAgentSpace n p) :
    ‖(penaltyHessEquiv hWsymm hWds hlam hA1 x).symm v‖ ≤ (1 / m) * ‖v‖ := by
  change ‖(penaltyHessEquiv hWsymm hWds hlam hA1 x).symm.toContinuousLinearMap v‖ ≤ _
  exact ((penaltyHessEquiv hWsymm hWds hlam hA1 x).symm.toContinuousLinearMap.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right
      (opNorm_penaltyHessEquiv_symm_le hWsymm hWds hlam hA1 x) (norm_nonneg v))

private lemma dobocIter_sub_eq_decomp {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (eta : ℝ) (x₀ xStar : MultiAgentSpace n p) (k : ℕ) :
    dobocIter f W lam eta x₀ (k + 1) - xStar =
      (penaltyHessEquiv hWsymm hWds hlam hA1 (dobocIter f W lam eta x₀ k)).symm
        (TauCeti.hessianOperator (penaltyObj f W lam) (dobocIter f W lam eta x₀ k)
          (dobocIter f W lam eta x₀ k - xStar) -
          gradient (penaltyObj f W lam) (dobocIter f W lam eta x₀ k)) +
      (((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • TauCeti.hessianOperator (penaltyObj f W lam) (dobocIter f W lam eta x₀ k)) ^
          (k + 1))
        ((penaltyHessEquiv hWsymm hWds hlam hA1 (dobocIter f W lam eta x₀ k)).symm
          (gradient (penaltyObj f W lam) (dobocIter f W lam eta x₀ k))) := by
  set xk := dobocIter f W lam eta x₀ k
  set F := penaltyObj f W lam
  set H := TauCeti.hessianOperator F
  set ek := penaltyHessEquiv hWsymm hWds hlam hA1 xk
  set Bk : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p := 1 - eta • H xk
  have hdir := dobocDir_eq_one_sub_pow_inv_penaltyObj hWsymm lam eta hA1.contDiff xk
    (coe_penaltyHessEquiv hWsymm hWds hlam hA1 xk) k
  have hx_eq : xk - xStar = ek.symm (H xk (xk - xStar)) :=
    (penaltyHessEquiv_symm_apply_hessianOperator hWsymm hWds hlam hA1 xk (xk - xStar)).symm
  rw [dobocIter_succ, dobocStep_apply, hdir]
  have hstep1 : xk - ((1 - Bk ^ (k + 1)) (ek.symm (gradient F xk))) - xStar =
      (xk - xStar) - ek.symm (gradient F xk) + (Bk ^ (k + 1)) (ek.symm (gradient F xk)) := by
    simp only [sub_apply, one_apply_eq_self]
    abel
  rw [hstep1]
  conv_lhs => lhs; lhs; rw [hx_eq]
  rw [← map_sub]

private lemma dobocIter_term2_norm_le {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) {eta : ℝ} (heta : 0 ≤ eta)
    (x₀ : MultiAgentSpace n p) {xStar : MultiAgentSpace n p}
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar) (k : ℕ) :
    ‖(((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • TauCeti.hessianOperator (penaltyObj f W lam) (dobocIter f W lam eta x₀ k)) ^
          (k + 1))
        ((penaltyHessEquiv hWsymm hWds hlam hA1 (dobocIter f W lam eta x₀ k)).symm
          (gradient (penaltyObj f W lam) (dobocIter f W lam eta x₀ k)))‖ ≤
      (max |1 - eta * m| |1 - eta * penaltySmoothConst W M lam|) ^ (k + 1) *
        (penaltySmoothConst W M lam / m) * ‖dobocIter f W lam eta x₀ k - xStar‖ := by
  set xk := dobocIter f W lam eta x₀ k
  set F := penaltyObj f W lam
  set H := TauCeti.hessianOperator F
  set a := penaltySmoothConst W M lam
  set ρ := max |1 - eta * m| |1 - eta * a|
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (le_max_left _ _)
  have hgrad0 : gradient F xStar = 0 :=
    (isMinOn_penaltyObj_iff_gradient_eq_zero hWsymm hWds hlam hA1).mp hxStar
  have hB : ‖(1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) - eta • H xk‖ ≤ ρ :=
    opNorm_one_sub_smul_hessianOperator_penaltyObj_le hWsymm hWds hlam hA1 xk heta
  have hBp : ‖((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) - eta • H xk) ^ (k + 1)‖ ≤
      ρ ^ (k + 1) :=
    (norm_pow_succ_le_op _ k).trans (pow_le_pow_left₀ (norm_nonneg _) hB (k + 1))
  have hg : ‖gradient F xk‖ ≤ a * ‖xk - xStar‖ := by
    rw [show gradient F xk = gradient F xk - gradient F xStar by simp [hgrad0]]
    exact (hasLipschitzGrad_penaltyObj hWsymm hWds hlam hA1).lipschitz xk xStar
  have he : ‖(penaltyHessEquiv hWsymm hWds hlam hA1 xk).symm (gradient F xk)‖ ≤
      (1 / m) * (a * ‖xk - xStar‖) :=
    (norm_penaltyHessEquiv_symm_apply_le hWsymm hWds hlam hA1 xk _).trans
      (mul_le_mul_of_nonneg_left hg (div_nonneg zero_le_one hA1.m_pos.le))
  calc ‖(((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) - eta • H xk) ^ (k + 1))
          ((penaltyHessEquiv hWsymm hWds hlam hA1 xk).symm (gradient F xk))‖
      ≤ ‖((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) - eta • H xk) ^ (k + 1)‖ *
          ‖(penaltyHessEquiv hWsymm hWds hlam hA1 xk).symm (gradient F xk)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ρ ^ (k + 1) * ((1 / m) * (a * ‖xk - xStar‖)) :=
        mul_le_mul hBp he (norm_nonneg _) (pow_nonneg hρ0 _)
    _ = ρ ^ (k + 1) * (a / m) * ‖xk - xStar‖ := by ring

/-- Strict operator-norm contraction `‖1 - eta • ∇² F(x)‖ < 1` under `IsConsensusWeight G W`
when `0 < eta < 2 / penaltySmoothConst W M lam`. -/
theorem doboc_contraction_norm_lt_one {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ} (hGW : IsConsensusWeight G W)
    (hlam : 0 < lam) (hA1 : HasBoundedLocalHessians f m M) (x : MultiAgentSpace n p)
    {eta : ℝ} (heta0 : 0 < eta) (heta : eta < 2 / penaltySmoothConst W M lam) :
    ‖(1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • TauCeti.hessianOperator (penaltyObj f W lam) x‖ < 1 :=
  opNorm_one_sub_smul_hessianOperator_penaltyObj_lt_one hGW.isSymm hGW.mem_doublyStochastic hlam
    hA1 x heta0 heta

/-- Little-o step contraction `(fun k ↦ x_{k+1} - x_*) =o[atTop] (fun k ↦ x_k - x_*)` along any
convergent `dobocIter` trajectory under symmetric doubly stochastic `W`, `0 < lam`,
`HasBoundedLocalHessians f m M`, and `0 < eta < 2 / penaltySmoothConst W M lam`. -/
theorem dobocIter_sub_isLittleO_of_doublyStochastic {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {lam m M eta : ℝ} {x₀ xStar : MultiAgentSpace n p}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (heta0 : 0 < eta)
    (heta : eta < 2 / penaltySmoothConst W M lam)
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (hconv : Tendsto (dobocIter f W lam eta x₀) atTop (𝓝 xStar)) :
    (fun k ↦ dobocIter f W lam eta x₀ (k + 1) - xStar) =o[atTop]
      (fun k ↦ dobocIter f W lam eta x₀ k - xStar) := by
  set x := dobocIter f W lam eta x₀
  set F := penaltyObj f W lam
  set H := TauCeti.hessianOperator F
  set a := penaltySmoothConst W M lam
  set ρ := max |1 - eta * m| |1 - eta * a|
  have hgrad0 : gradient F xStar = 0 :=
    (isMinOn_penaltyObj_iff_gradient_eq_zero hWsymm hWds hlam hA1).mp hxStar
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (le_max_left _ _)
  have hρ1 : ρ < 1 :=
    max_abs_one_sub_lt_one_of_lt_two_div hA1.m_pos (hA1.m_le_penaltySmoothConst hWds hlam)
      heta0 heta
  have hH_tendsto : Tendsto (fun k ↦ H (x k) - H xStar) atTop (𝓝 0) := by
    have ht := (((continuous_hessianOperator_penaltyObj W lam hA1.contDiff).tendsto xStar).comp
      hconv).sub_const (TauCeti.hessianOperator (penaltyObj f W lam) xStar)
    simpa only [Function.comp_def, sub_self] using ht
  have hH_o : (fun k ↦ (H (x k) - H xStar) (x k - xStar)) =o[atTop] fun k ↦ x k - xStar :=
    isLittleO_clm_apply_of_tendsto hH_tendsto (isBigO_refl _ _)
  have hrem_o : (fun k ↦ gradient F (x k) - gradient F xStar - H xStar (x k - xStar))
      =o[atTop] fun k ↦ x k - xStar :=
    (contDiff_penaltyObj W lam hA1.contDiff).contDiffAt.hasFDerivAt_gradient.isLittleO.comp_tendsto
      hconv
  have hw_o : (fun k ↦ H (x k) (x k - xStar) - gradient F (x k)) =o[atTop]
      fun k ↦ x k - xStar := by
    have heq : (fun k ↦ H (x k) (x k - xStar) - gradient F (x k)) =
        fun k ↦ (H (x k) - H xStar) (x k - xStar) -
          (gradient F (x k) - gradient F xStar - H xStar (x k - xStar)) := by
      funext k
      simp only [hgrad0, sub_zero, sub_apply]
      exact (sub_sub_sub_cancel_right ((H (x k)) (x k - xStar)) (gradient F (x k))
        ((H xStar) (x k - xStar))).symm
    rw [heq]
    exact hH_o.sub hrem_o
  have hterm1_o : (fun k ↦
      (penaltyHessEquiv hWsymm hWds hlam hA1 (x k)).symm
        (H (x k) (x k - xStar) - gradient F (x k))) =o[atTop] fun k ↦ x k - xStar := by
    have hbig : (fun k ↦
        (penaltyHessEquiv hWsymm hWds hlam hA1 (x k)).symm
          (H (x k) (x k - xStar) - gradient F (x k))) =O[atTop]
        fun k ↦ H (x k) (x k - xStar) - gradient F (x k) :=
      IsBigO.of_bound (1 / m) (Eventually.of_forall fun k ↦
        norm_penaltyHessEquiv_symm_apply_le hWsymm hWds hlam hA1 (x k) _)
    exact hbig.trans_isLittleO hw_o
  have hterm2_o : (fun k ↦
      (((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) - eta • H (x k)) ^ (k + 1))
        ((penaltyHessEquiv hWsymm hWds hlam hA1 (x k)).symm (gradient F (x k)))) =o[atTop]
      fun k ↦ x k - xStar := by
    have hrate : Tendsto (fun k : ℕ ↦ ρ ^ (k + 1) * (a / m)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
          (tendsto_add_atTop_nat 1)).mul_const (a / m)
    refine isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [hrate.eventually (Iio_mem_nhds hc)] with k hk
    exact (dobocIter_term2_norm_le hWsymm hWds hlam hA1 heta0.le x₀ hxStar k).trans
      (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _))
  have hsum_eq : (fun k ↦ x (k + 1) - xStar) = fun k ↦
      (penaltyHessEquiv hWsymm hWds hlam hA1 (x k)).symm
        (H (x k) (x k - xStar) - gradient F (x k)) +
      (((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) - eta • H (x k)) ^ (k + 1))
        ((penaltyHessEquiv hWsymm hWds hlam hA1 (x k)).symm (gradient F (x k))) :=
    funext fun k ↦ dobocIter_sub_eq_decomp hWsymm hWds hlam hA1 eta x₀ xStar k
  rw [hsum_eq]
  exact hterm1_o.add hterm2_o

/-- Little-o step contraction `(fun k ↦ x_{k+1} - x_*) =o[atTop] (fun k ↦ x_k - x_*)` under
`IsConsensusWeight G W`. -/
theorem dobocIter_sub_isLittleO {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M eta : ℝ} {x₀ xStar : MultiAgentSpace n p}
    (hGW : IsConsensusWeight G W) (hlam : 0 < lam) (hA1 : HasBoundedLocalHessians f m M)
    (heta0 : 0 < eta) (heta : eta < 2 / penaltySmoothConst W M lam)
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (hconv : Tendsto (dobocIter f W lam eta x₀) atTop (𝓝 xStar)) :
    (fun k ↦ dobocIter f W lam eta x₀ (k + 1) - xStar) =o[atTop]
      (fun k ↦ dobocIter f W lam eta x₀ k - xStar) :=
  dobocIter_sub_isLittleO_of_doublyStochastic hGW.isSymm hGW.mem_doublyStochastic hlam hA1
    heta0 heta hxStar hconv

/-- Exact Peano linearization remainder asymptotic along `dobocIter` for symmetric doubly
stochastic `W`:
`(x_{k+1} - x_*) - (I - eta • ∇² F(x_*)) ^ (k + 1) (x_k - x_*) = o(x_k - x_*)`. -/
theorem dobocIter_sub_linearized_isLittleO_of_doublyStochastic {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {lam m M eta : ℝ} {x₀ xStar : MultiAgentSpace n p}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (heta0 : 0 < eta)
    (heta : eta < 2 / penaltySmoothConst W M lam)
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (hconv : Tendsto (dobocIter f W lam eta x₀) atTop (𝓝 xStar)) :
    (fun k ↦ (dobocIter f W lam eta x₀ (k + 1) - xStar) -
      (((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar) ^ (k + 1))
          (dobocIter f W lam eta x₀ k - xStar)) =o[atTop]
      (fun k ↦ dobocIter f W lam eta x₀ k - xStar) := by
  have h1 := dobocIter_sub_isLittleO_of_doublyStochastic hWsymm hWds hlam hA1 heta0 heta hxStar
    hconv
  set BStar : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p :=
    1 - eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar
  have hB1 : ‖BStar‖ < 1 :=
    opNorm_one_sub_smul_hessianOperator_penaltyObj_lt_one hWsymm hWds hlam hA1 xStar heta0 heta
  have hrate : Tendsto (fun k : ℕ ↦ ‖BStar‖ ^ (k + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hB1).comp (tendsto_add_atTop_nat 1)
  have h2 : (fun k ↦ (BStar ^ (k + 1)) (dobocIter f W lam eta x₀ k - xStar)) =o[atTop]
      fun k ↦ dobocIter f W lam eta x₀ k - xStar := by
    refine isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [hrate.eventually (Iio_mem_nhds hc)] with k hk
    calc ‖(BStar ^ (k + 1)) (dobocIter f W lam eta x₀ k - xStar)‖
        ≤ ‖BStar ^ (k + 1)‖ * ‖dobocIter f W lam eta x₀ k - xStar‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖BStar‖ ^ (k + 1) * ‖dobocIter f W lam eta x₀ k - xStar‖ :=
          mul_le_mul_of_nonneg_right (norm_pow_succ_le_op BStar k) (norm_nonneg _)
      _ ≤ c * ‖dobocIter f W lam eta x₀ k - xStar‖ :=
          mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)
  exact h1.sub h2

/-- Exact Peano linearization remainder asymptotic along `dobocIter` under
`IsConsensusWeight G W`. -/
theorem dobocIter_sub_linearized_isLittleO {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M eta : ℝ} {x₀ xStar : MultiAgentSpace n p}
    (hGW : IsConsensusWeight G W) (hlam : 0 < lam) (hA1 : HasBoundedLocalHessians f m M)
    (heta0 : 0 < eta) (heta : eta < 2 / penaltySmoothConst W M lam)
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (hconv : Tendsto (dobocIter f W lam eta x₀) atTop (𝓝 xStar)) :
    (fun k ↦ (dobocIter f W lam eta x₀ (k + 1) - xStar) -
      (((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar) ^ (k + 1))
          (dobocIter f W lam eta x₀ k - xStar)) =o[atTop]
      (fun k ↦ dobocIter f W lam eta x₀ k - xStar) :=
  dobocIter_sub_linearized_isLittleO_of_doublyStochastic hGW.isSymm hGW.mem_doublyStochastic
    hlam hA1 heta0 heta hxStar hconv

/-- Under symmetric doubly stochastic `W`, `0 < lam`, `HasBoundedLocalHessians f m M`,
`0 < eta < 2 / penaltySmoothConst W M lam`, global minimizer `xStar`, and convergence
`dobocIter f W lam eta x₀ → xStar`, `dobocIter` converges Q-superlinearly to `xStar`. -/
theorem convergesQSuperlinearlyTo_dobocIter_of_doublyStochastic {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {lam m M eta : ℝ} {x₀ xStar : MultiAgentSpace n p}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (heta0 : 0 < eta)
    (heta : eta < 2 / penaltySmoothConst W M lam)
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (hconv : Tendsto (dobocIter f W lam eta x₀) atTop (𝓝 xStar)) :
    ConvergesQSuperlinearlyTo (dobocIter f W lam eta x₀) xStar := by
  intro r hr
  simpa only [dist_eq_norm] using
    isLittleO_iff.mp
      (dobocIter_sub_isLittleO_of_doublyStochastic hWsymm hWds hlam hA1 heta0 heta hxStar hconv)
      hr

/-- Under `IsConsensusWeight G W`, `0 < lam`, `HasBoundedLocalHessians f m M`,
`0 < eta < 2 / penaltySmoothConst W M lam`, global minimizer `xStar`, and convergence
`dobocIter f W lam eta x₀ → xStar`, `dobocIter` converges Q-superlinearly to `xStar`. -/
theorem convergesQSuperlinearlyTo_dobocIter {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M eta : ℝ} {x₀ xStar : MultiAgentSpace n p}
    (hGW : IsConsensusWeight G W) (hlam : 0 < lam) (hA1 : HasBoundedLocalHessians f m M)
    (heta0 : 0 < eta) (heta : eta < 2 / penaltySmoothConst W M lam)
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (hconv : Tendsto (dobocIter f W lam eta x₀) atTop (𝓝 xStar)) :
    ConvergesQSuperlinearlyTo (dobocIter f W lam eta x₀) xStar :=
  convergesQSuperlinearlyTo_dobocIter_of_doublyStochastic hGW.isSymm hGW.mem_doublyStochastic
    hlam hA1 heta0 heta hxStar hconv

end SuperlinearConvergence

/-! ### Exact Quadratic Contraction and Quantitative Lipschitz-Hessian Bound -/

section QuadraticExactAndLipschitzHessian

/-- When every local objective has constant Hessian operator (quadratic local objectives),
the Hessian operator of `penaltyObj f W lam` is constant everywhere. -/
theorem hessianOperator_penaltyObj_eq_of_hessianOperator_const {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (lam : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (hconst : ∀ i y₁ y₂, TauCeti.hessianOperator (f i) y₁ = TauCeti.hessianOperator (f i) y₂)
    (x y : MultiAgentSpace n p) :
    TauCeti.hessianOperator (penaltyObj f W lam) x =
      TauCeti.hessianOperator (penaltyObj f W lam) y := by
  ext v i
  rw [hessianOperator_penaltyObj_apply hW lam hf x v i,
    hessianOperator_penaltyObj_apply hW lam hf y v i, hconst i (x i) (y i)]

/-- On quadratic local objectives (constant local Hessians), `gradient (penaltyObj f W lam)` is
exact affine-linear: `∇ F(x) - ∇ F(y) = ∇² F(y) (x - y)`. -/
theorem gradient_penaltyObj_sub_eq_hessianOperator_of_const {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (lam : ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (hconst : ∀ i y₁ y₂, TauCeti.hessianOperator (f i) y₁ = TauCeti.hessianOperator (f i) y₂)
    (x y : MultiAgentSpace n p) :
    gradient (penaltyObj f W lam) x - gradient (penaltyObj f W lam) y =
      TauCeti.hessianOperator (penaltyObj f W lam) y (x - y) := by
  set F := penaltyObj f W lam
  set H0 := TauCeti.hessianOperator F y
  have hF_cd : ContDiff ℝ 2 F := contDiff_penaltyObj W lam hf
  have hderiv (t : ℝ) :
      HasDerivAt ((fun s : ℝ ↦ gradient F (y + s • (x - y))) - fun s : ℝ ↦ s • H0 (x - y))
        0 t := by
    have hseg : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x - y)).const_add y
    have h1 : HasDerivAt (fun s : ℝ ↦ gradient F (y + s • (x - y)))
        (TauCeti.hessianOperator F (y + t • (x - y)) (x - y)) t :=
      hF_cd.contDiffAt.hasFDerivAt_gradient.comp_hasDerivAt t hseg
    have h2 : HasDerivAt (fun s : ℝ ↦ s • H0 (x - y)) (H0 (x - y)) t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const (H0 (x - y))
    have hH : TauCeti.hessianOperator F (y + t • (x - y)) = H0 :=
      hessianOperator_penaltyObj_eq_of_hessianOperator_const hW lam hf hconst _ y
    rw [hH] at h1
    simpa only [sub_self] using h1.sub h2
  have hconst_φ := is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) 1 0
  have h10 : gradient F x - H0 (x - y) = gradient F y := by
    simpa using hconst_φ
  rw [← h10]
  abel

/-- **Exact quadratic contraction identity:** when all local Hessian operators are constant,
the literal equality `x_{k+1} - x_* = (I - eta • ∇² F(x_*)) ^ (k + 1) (x_k - x_*)` holds for
every `k : ℕ` without assuming convergence `Tendsto`. -/
theorem dobocIter_sub_eq_pow_of_hessianOperator_const {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (eta : ℝ) (x₀ : MultiAgentSpace n p)
    {xStar : MultiAgentSpace n p} (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (hconst : ∀ i y₁ y₂, TauCeti.hessianOperator (f i) y₁ = TauCeti.hessianOperator (f i) y₂)
    (k : ℕ) :
    dobocIter f W lam eta x₀ (k + 1) - xStar =
      (((1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar) ^ (k + 1))
          (dobocIter f W lam eta x₀ k - xStar) := by
  set xk := dobocIter f W lam eta x₀ k
  set F := penaltyObj f W lam
  set H := TauCeti.hessianOperator F
  have hgrad0 : gradient F xStar = 0 :=
    (isMinOn_penaltyObj_iff_gradient_eq_zero hWsymm hWds hlam hA1).mp hxStar
  have hHx : H xk = H xStar :=
    hessianOperator_penaltyObj_eq_of_hessianOperator_const hWsymm lam hA1.contDiff hconst xk xStar
  have hgrad_lin : gradient F xk = H xk (xk - xStar) := by
    have hsub := gradient_penaltyObj_sub_eq_hessianOperator_of_const hWsymm lam hA1.contDiff
      hconst xk xStar
    rw [hgrad0, sub_zero] at hsub
    rw [hsub, hHx]
  have hdecomp := dobocIter_sub_eq_decomp hWsymm hWds hlam hA1 eta x₀ xStar k
  rw [hdecomp, hgrad_lin, sub_self, map_zero, zero_add,
    penaltyHessEquiv_symm_apply_hessianOperator hWsymm hWds hlam hA1 xk (xk - xStar)]
  exact congrArg (fun T : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p ↦
    ((1 - eta • T) ^ (k + 1)) (xk - xStar)) hHx

/-- Exact operator-norm contraction for constant local Hessians:
`‖x_{k+1} - x_*‖ ≤ ‖I - eta • ∇² F(x_*)‖ ^ (k + 1) * ‖x_k - x_*‖` for all `k : ℕ`. -/
theorem norm_dobocIter_sub_le_pow_of_hessianOperator_const {n p : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ} {lam m M : ℝ}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (eta : ℝ) (x₀ : MultiAgentSpace n p)
    {xStar : MultiAgentSpace n p} (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (hconst : ∀ i y₁ y₂, TauCeti.hessianOperator (f i) y₁ = TauCeti.hessianOperator (f i) y₂)
    (k : ℕ) :
    ‖dobocIter f W lam eta x₀ (k + 1) - xStar‖ ≤
      ‖(1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
        eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar‖ ^ (k + 1) *
        ‖dobocIter f W lam eta x₀ k - xStar‖ := by
  rw [dobocIter_sub_eq_pow_of_hessianOperator_const hWsymm hWds hlam hA1 eta x₀ hxStar hconst k]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_pow_succ_le_op _ k) (norm_nonneg _))

/-- Global Q-superlinear convergence from any `x₀` (without assuming `Tendsto`) when local
objectives have constant Hessians and `0 < eta < 2 / penaltySmoothConst W M lam` (symmetric doubly
stochastic `W`). -/
theorem convergesQSuperlinearlyTo_dobocIter_of_hessianOperator_const_of_doublyStochastic
    {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {lam m M eta : ℝ} {x₀ xStar : MultiAgentSpace n p}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (heta0 : 0 < eta)
    (heta : eta < 2 / penaltySmoothConst W M lam)
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (hconst : ∀ i y₁ y₂, TauCeti.hessianOperator (f i) y₁ = TauCeti.hessianOperator (f i) y₂) :
    ConvergesQSuperlinearlyTo (dobocIter f W lam eta x₀) xStar := by
  set c := ‖(1 : MultiAgentSpace n p →L[ℝ] MultiAgentSpace n p) -
    eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar‖
  have hc1 : c < 1 :=
    opNorm_one_sub_smul_hessianOperator_penaltyObj_lt_one hWsymm hWds hlam hA1 xStar heta0 heta
  have hrate : Tendsto (fun k : ℕ ↦ c ^ (k + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hc1).comp (tendsto_add_atTop_nat 1)
  exact convergesQSuperlinearlyTo_of_eventually_le_mul hrate
    (Eventually.of_forall fun k ↦ by
      simpa only [dist_eq_norm] using
        norm_dobocIter_sub_le_pow_of_hessianOperator_const hWsymm hWds hlam hA1 eta x₀ hxStar
          hconst k)

/-- Global Q-superlinear convergence from any `x₀` (without assuming `Tendsto`) when local
objectives have constant Hessians under `IsConsensusWeight G W`. -/
theorem convergesQSuperlinearlyTo_dobocIter_of_hessianOperator_const {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M eta : ℝ} {x₀ xStar : MultiAgentSpace n p}
    (hGW : IsConsensusWeight G W) (hlam : 0 < lam) (hA1 : HasBoundedLocalHessians f m M)
    (heta0 : 0 < eta) (heta : eta < 2 / penaltySmoothConst W M lam)
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (hconst : ∀ i y₁ y₂, TauCeti.hessianOperator (f i) y₁ = TauCeti.hessianOperator (f i) y₂) :
    ConvergesQSuperlinearlyTo (dobocIter f W lam eta x₀) xStar :=
  convergesQSuperlinearlyTo_dobocIter_of_hessianOperator_const_of_doublyStochastic hGW.isSymm
    hGW.mem_doublyStochastic hlam hA1 heta0 heta hxStar hconst

/-- **Quantitative non-asymptotic DOBOC error bound under `L`-Lipschitz local Hessians**
(symmetric doubly stochastic `W`): for every `k : ℕ`,
`‖x_{k+1} - x_*‖ ≤ ρ ^ (k + 1) * (a / m) * ‖x_k - x_*‖ + (L / (2 * m)) * ‖x_k - x_*‖ ^ 2`. -/
theorem norm_dobocIter_sub_le_of_hasLipschitzHessian_of_doublyStochastic {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {W : Matrix (Fin n) (Fin n) ℝ}
    {lam m M L eta : ℝ} {x₀ xStar : MultiAgentSpace n p}
    (hWsymm : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ (Fin n)) (hlam : 0 < lam)
    (hA1 : HasBoundedLocalHessians f m M) (heta : 0 ≤ eta)
    (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i)) (k : ℕ) :
    ‖dobocIter f W lam eta x₀ (k + 1) - xStar‖ ≤
      (max |1 - eta * m| |1 - eta * penaltySmoothConst W M lam|) ^ (k + 1) *
          (penaltySmoothConst W M lam / m) *
          ‖dobocIter f W lam eta x₀ k - xStar‖ +
        (L / (2 * m)) * ‖dobocIter f W lam eta x₀ k - xStar‖ ^ 2 := by
  set xk := dobocIter f W lam eta x₀ k
  set F := penaltyObj f W lam
  set H := TauCeti.hessianOperator F
  have hgrad0 : gradient F xStar = 0 :=
    (isMinOn_penaltyObj_iff_gradient_eq_zero hWsymm hWds hlam hA1).mp hxStar
  have hF_lipH : TauCeti.HasLipschitzHessian L F :=
    hasLipschitzHessian_penaltyObj hWsymm lam hA1.contDiff hL
  have htay : ‖H xk (xk - xStar) - gradient F xk‖ ≤ (L / 2) * ‖xk - xStar‖ ^ 2 := by
    have heq : H xk (xk - xStar) - gradient F xk =
        gradient F xStar - gradient F xk - H xk (xStar - xk) := by
      rw [hgrad0, show xStar - xk = -(xk - xStar) by abel, map_neg]
      abel
    rw [heq]
    simpa only [norm_sub_rev xStar xk] using hF_lipH.norm_gradient_sub_sub_hessian_le xk xStar
  have hterm1 : ‖(penaltyHessEquiv hWsymm hWds hlam hA1 xk).symm
      (H xk (xk - xStar) - gradient F xk)‖ ≤ (L / (2 * m)) * ‖xk - xStar‖ ^ 2 :=
    (norm_penaltyHessEquiv_symm_apply_le hWsymm hWds hlam hA1 xk _).trans
      ((mul_le_mul_of_nonneg_left htay (div_nonneg zero_le_one hA1.m_pos.le)).trans_eq (by ring))
  have hterm2 := dobocIter_term2_norm_le hWsymm hWds hlam hA1 heta x₀ hxStar k
  rw [dobocIter_sub_eq_decomp hWsymm hWds hlam hA1 eta x₀ xStar k]
  exact (norm_add_le _ _).trans (by linarith)

/-- Quantitative non-asymptotic DOBOC error bound under `L`-Lipschitz local Hessians and
`IsConsensusWeight G W`. -/
theorem norm_dobocIter_sub_le_of_hasLipschitzHessian {n p : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {lam m M L eta : ℝ} {x₀ xStar : MultiAgentSpace n p}
    (hGW : IsConsensusWeight G W) (hlam : 0 < lam) (hA1 : HasBoundedLocalHessians f m M)
    (heta : 0 ≤ eta) (hxStar : IsMinOn (penaltyObj f W lam) Set.univ xStar)
    (hL : ∀ i, TauCeti.HasLipschitzHessian L (f i)) (k : ℕ) :
    ‖dobocIter f W lam eta x₀ (k + 1) - xStar‖ ≤
      (max |1 - eta * m| |1 - eta * penaltySmoothConst W M lam|) ^ (k + 1) *
          (penaltySmoothConst W M lam / m) *
          ‖dobocIter f W lam eta x₀ k - xStar‖ +
        (L / (2 * m)) * ‖dobocIter f W lam eta x₀ k - xStar‖ ^ 2 :=
  norm_dobocIter_sub_le_of_hasLipschitzHessian_of_doublyStochastic hGW.isSymm
    hGW.mem_doublyStochastic hlam hA1 heta hxStar hL k

end QuadraticExactAndLipschitzHessian

/-! ### Counterexamples to Remainderless Contraction and Joint Multi-Agent Witness -/

section ErrataDisproofsAndWitnesses

private def vec1 (s : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ s
private def state1 (s : ℝ) : MultiAgentSpace 1 1 := WithLp.toLp 2 fun _ ↦ vec1 s

@[simp]
private lemma vec1_apply (s : ℝ) (i : Fin 1) : vec1 s i = s := rfl

@[simp]
private lemma state1_apply (s : ℝ) (i : Fin 1) : state1 s i = vec1 s := rfl

private lemma state1_zero : state1 0 = 0 := by ext i j; simp

private lemma norm_state1 (s : ℝ) : ‖state1 s‖ = |s| := by
  rw [PiLp.norm_eq_of_L2]
  simp [PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs]

private lemma norm_fin_one_state (x : MultiAgentSpace 1 1) : ‖x‖ = |x 0 0| := by
  rw [PiLp.norm_eq_of_L2]
  simp [PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs]

private lemma vec1_eq_smul_one (s : ℝ) : vec1 s = s • vec1 1 := by ext i; simp

private lemma isConsensusWeight_bot_one :
    IsConsensusWeight (⊥ : SimpleGraph (Fin 1)) (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) := by
  refine ⟨by ext i j; simp, ?_, fun _ ↦ by simp, fun i j hij ↦ ?_⟩
  · rw [mem_doublyStochastic_iff_sum]
    exact ⟨fun _ _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
  · simp [Fin.eq_zero i, Fin.eq_zero j] at hij

private lemma penaltySmoothConst_bot_one (M : ℝ) :
    penaltySmoothConst (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) M 1 = M := by
  have hwmin : minDiagWeight (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) = 1 :=
    le_antisymm (minDiagWeight_le _ 0) (le_minDiagWeight_iff.mpr fun _ ↦ by simp)
  rw [penaltySmoothConst_apply, hwmin]
  ring

private lemma gradient_comp_proj0 {φ φ' : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (y : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z 0)) y = vec1 (φ' (y 0)) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z 0))
      (innerSL ℝ (vec1 (φ' (y 0)))) y := by
    refine ((hφ (y 0)).comp_hasFDerivAt y p0.hasFDerivAt).congr_fderiv ?_
    ext v
    simp [p0, PiLp.inner_apply, PiLp.proj_apply]
    ring
  exact (hasGradientAt_iff_hasFDerivAt_innerSL.mpr hfd).gradient

private lemma hessianOperator_comp_proj0 {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t)
    (y : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.hessianOperator (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z 0)) y =
      φ'' (y 0) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  rw [← TauCeti.fderiv_gradient]
  have hg : gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z 0)) = fun z ↦ vec1 (φ' (z 0)) :=
    funext (gradient_comp_proj0 hφ)
  rw [hg]
  have hscalar : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ' (z 0))
      (φ'' (y 0) • p0) y :=
    (hφ' (y 0)).comp_hasFDerivAt y p0.hasFDerivAt
  have hvec : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ vec1 (φ' (z 0)))
      ((φ'' (y 0) • p0).smulRight (vec1 1)) y := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin 1) ↦ vec1 (φ' (z 0))) =
        fun z ↦ φ' (z 0) • vec1 1 := funext fun z ↦ vec1_eq_smul_one (φ' (z 0))
    rw [hfun]
    exact hscalar.smul_const (vec1 1)
  refine hvec.fderiv.trans ?_
  ext v i
  rw [Fin.eq_zero i, ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply,
    one_apply_eq_self, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  change (φ'' (y 0) * v 0) * 1 = φ'' (y 0) * v 0
  ring

private lemma hasBoundedLocalHessians_fin_one {φ φ' φ'' : ℝ → ℝ}
    (hcd : ContDiff ℝ 2 φ) (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t) {m M : ℝ} (hm : 0 < m)
    (hb : ∀ t, m ≤ φ'' t ∧ φ'' t ≤ M) :
    HasBoundedLocalHessians (fun (_ : Fin 1) (z : EuclideanSpace ℝ (Fin 1)) ↦ φ (z 0)) m M := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hmM : m ≤ M := (hb 0).1.trans (hb 0).2
  have hf_cd : ∀ _ : Fin 1, ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z 0)) :=
    fun _ ↦ hcd.comp p0.contDiff
  refine HasBoundedLocalHessians.of_inner_bounds hm hmM hf_cd fun _ y v ↦ ?_
  rw [hessianOperator_comp_proj0 hφ hφ' y, smul_apply,
    one_apply_eq_self, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact ⟨mul_le_mul_of_nonneg_right (hb (y 0)).1 (sq_nonneg _),
    mul_le_mul_of_nonneg_right (hb (y 0)).2 (sq_nonneg _)⟩

private lemma opNorm_one_sub_smul_hessian_fin_one_zero {φ φ' φ'' : ℝ → ℝ}
    (hcd : ContDiff ℝ 2 φ) (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t) (eta : ℝ) :
    ‖(1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) -
        eta • TauCeti.hessianOperator
          (penaltyObj (fun (_ : Fin 1) (z : EuclideanSpace ℝ (Fin 1)) ↦ φ (z 0))
            (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) 1) 0‖ =
      |1 - eta * φ'' 0| := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ z ↦ φ (z 0)
  have hf_cd : ∀ i, ContDiff ℝ 2 (f i) := fun _ ↦ hcd.comp p0.contDiff
  have hW : W.IsSymm := by ext i j; simp [W]
  have hH0 : TauCeti.hessianOperator (penaltyObj f W 1) 0 =
      φ'' 0 • (1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) := by
    ext v i j
    rw [hessianOperator_penaltyObj_apply hW 1 hf_cd 0 v i]
    have hv0 : v i - ∑ k : Fin 1, W i k • v k = 0 := by
      simp [W, Fin.eq_zero i]
    rw [hv0, smul_zero, add_zero, hessianOperator_comp_proj0 hφ hφ' ((0 : MultiAgentSpace 1 1) i)]
    simp [Fin.eq_zero i]
  have hnt : Nontrivial (MultiAgentSpace 1 1) :=
    ⟨⟨state1 1, 0, fun h ↦ by simpa [state1_zero] using congrFun (congrArg (fun x ↦ x 0) h) 0⟩⟩
  rw [hH0, smul_smul,
    show (1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) -
        (eta * φ'' 0) • (1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) =
      (1 - eta * φ'' 0) • (1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) by
      rw [sub_smul, one_smul],
    norm_smul, Real.norm_eq_abs,
    show (1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) =
      ContinuousLinearMap.id ℝ (MultiAgentSpace 1 1) from rfl,
    ContinuousLinearMap.norm_id, mul_one]

private lemma dobocIter_succ_fin_one {φ φ' φ'' : ℝ → ℝ}
    (hcd : ContDiff ℝ 2 φ) (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t, HasDerivAt φ' (φ'' t) t) {m M : ℝ} (hm : 0 < m)
    (hb : ∀ t, m ≤ φ'' t ∧ φ'' t ≤ M) (eta : ℝ) (x₀ : MultiAgentSpace 1 1) (k : ℕ) :
    let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ z ↦ φ (z 0)
    let s := dobocIter f W 1 eta x₀ k 0 0
    dobocIter f W 1 eta x₀ (k + 1) =
      state1 (s - ((1 - (1 - eta * φ'' s) ^ (k + 1)) / φ'' s) * φ' s) := by
  dsimp only
  let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ z ↦ φ (z 0)
  let xk := dobocIter f W 1 eta x₀ k
  let s := xk 0 0
  have hGW := isConsensusWeight_bot_one
  have hA1 := hasBoundedLocalHessians_fin_one hcd hφ hφ' hm hb
  have he := coe_penaltyHessEquiv hGW.isSymm hGW.mem_doublyStochastic zero_lt_one hA1 xk
  have hdir := dobocDir_eq_one_sub_pow_inv_penaltyObj hGW.isSymm 1 eta hA1.contDiff xk he k
  have hHs : 0 < φ'' s := hm.trans_le (hb s).1
  have hgrad_xk : gradient (penaltyObj f W 1) xk = state1 (φ' s) := by
    ext i j
    rw [gradient_penaltyObj_apply hGW.isSymm 1
      (fun i ↦ (hA1.contDiff i).differentiable (by norm_num) (xk i)) i]
    have hcons : xk i - ∑ l : Fin 1, W i l • xk l = 0 := by simp [W, Fin.eq_zero i]
    rw [hcons, smul_zero, add_zero, gradient_comp_proj0 hφ (xk i)]
    simp [Fin.eq_zero i, s]
  have hH_xk : TauCeti.hessianOperator (penaltyObj f W 1) xk =
      φ'' s • (1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) := by
    ext v i j
    rw [hessianOperator_penaltyObj_apply hGW.isSymm 1 hA1.contDiff xk v i]
    have hcons : v i - ∑ l : Fin 1, W i l • v l = 0 := by simp [W, Fin.eq_zero i]
    rw [hcons, smul_zero, add_zero, hessianOperator_comp_proj0 hφ hφ' (xk i)]
    simp [Fin.eq_zero i, s]
  have hinv_grad : (penaltyHessEquiv hGW.isSymm hGW.mem_doublyStochastic zero_lt_one hA1 xk).symm
      (gradient (penaltyObj f W 1) xk) = state1 ((φ'' s)⁻¹ * φ' s) := by
    apply (penaltyHessEquiv hGW.isSymm hGW.mem_doublyStochastic zero_lt_one hA1 xk).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, penaltyHessEquiv_apply, hH_xk, hgrad_xk]
    ext i j
    simp only [smul_apply, one_apply_eq_self, PiLp.smul_apply, smul_eq_mul, state1_apply,
      vec1_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hHs.ne', one_mul]
  have hpow : ∀ (m_idx : ℕ) (v : MultiAgentSpace 1 1),
      (((1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) -
        eta • TauCeti.hessianOperator (penaltyObj f W 1) xk) ^ m_idx) v =
        (1 - eta * φ'' s) ^ m_idx • v := fun m_idx v ↦ by
    rw [hH_xk, smul_smul,
      show (1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) -
          (eta * φ'' s) • (1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) =
        (1 - eta * φ'' s) • (1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) by
        rw [sub_smul, one_smul],
      smul_pow, one_pow]
    simp
  rw [dobocIter_succ, dobocStep_apply, hdir, hinv_grad]
  ext i j
  rw [PiLp.sub_apply, sub_apply, one_apply_eq_self, hpow]
  simp only [Fin.eq_zero i, Fin.eq_zero j, state1_apply, vec1_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  rw [show xk 0 0 = s from rfl]
  ring

private def phi (σ t : ℝ) : ℝ := (7 / 2 : ℝ) * t ^ 2 + σ * ((1 / 4 : ℝ) * (1 - Real.cos (2 * t)))
private def phi' (σ t : ℝ) : ℝ := 7 * t + σ * ((1 / 2 : ℝ) * Real.sin (2 * t))
private def phi'' (σ t : ℝ) : ℝ := 7 + σ * Real.cos (2 * t)

private lemma phi_deriv (σ : ℝ) : ∀ t, HasDerivAt (phi σ) (phi' σ t) t := fun t ↦ by
  have h1 : HasDerivAt (fun s : ℝ ↦ (7 / 2 : ℝ) * s ^ 2) (7 * t) t :=
    (((hasDerivAt_id' t).pow 2).const_mul (7 / 2 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ σ * ((1 / 4 : ℝ) * (1 - Real.cos (2 * s))))
      (σ * ((1 / 2 : ℝ) * Real.sin (2 * t))) t := by
    have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t :=
      (Real.hasDerivAt_cos (2 * t)).comp t
        (by simpa using (hasDerivAt_id' t).const_mul 2)
    exact (((hasDerivAt_const t (1 : ℝ)).sub hc).const_mul (1 / 4 : ℝ)).const_mul σ
      |>.congr_deriv (by ring)
  exact h1.add h2

private lemma phi'_deriv (σ : ℝ) : ∀ t, HasDerivAt (phi' σ) (phi'' σ t) t := fun t ↦ by
  have h1 : HasDerivAt (fun s : ℝ ↦ 7 * s) 7 t := by
    simpa using (hasDerivAt_id' t).const_mul 7
  have h2 : HasDerivAt (fun s : ℝ ↦ σ * ((1 / 2 : ℝ) * Real.sin (2 * s)))
      (σ * Real.cos (2 * t)) t := by
    have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s)) (Real.cos (2 * t) * 2) t :=
      (Real.hasDerivAt_sin (2 * t)).comp t
        (by simpa using (hasDerivAt_id' t).const_mul 2)
    exact ((hs.const_mul (1 / 2 : ℝ)).const_mul σ).congr_deriv (by ring)
  exact h1.add h2

private lemma phi_contDiff (σ : ℝ) : ContDiff ℝ 2 (phi σ) :=
  (contDiff_const.mul (contDiff_id.pow 2)).add
    (contDiff_const.mul (contDiff_const.mul
      (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))))

private lemma phi_hess_bounds {σ : ℝ} (hσ : |σ| = 1) (t : ℝ) :
    (6 : ℝ) ≤ phi'' σ t ∧ phi'' σ t ≤ 8 := by
  have h1 : |σ * Real.cos (2 * t)| ≤ 1 := by
    rw [abs_mul, hσ, one_mul]
    exact Real.abs_cos_le_one _
  dsimp only [phi'']
  exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩

private lemma phi_isMinOn_zero {σ : ℝ} (hσ : |σ| = 1) :
    let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ y ↦ phi σ (y 0)
    IsMinOn (penaltyObj f W 1) Set.univ (0 : MultiAgentSpace 1 1) := by
  dsimp only
  let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ y ↦ phi σ (y 0)
  have hGW := isConsensusWeight_bot_one
  have hA1 := hasBoundedLocalHessians_fin_one (phi_contDiff σ) (phi_deriv σ) (phi'_deriv σ)
    (by norm_num) (phi_hess_bounds hσ)
  rw [isMinOn_penaltyObj_iff_gradient_eq_zero hGW.isSymm hGW.mem_doublyStochastic zero_lt_one hA1]
  ext i j
  rw [gradient_penaltyObj_apply hGW.isSymm 1
    (fun l ↦ (hA1.contDiff l).differentiable (by norm_num) ((0 : MultiAgentSpace 1 1) l)) i]
  have hcons : (0 : MultiAgentSpace 1 1) i - ∑ l : Fin 1, W i l • (0 : MultiAgentSpace 1 1) l =
      0 := by simp
  rw [hcons, smul_zero, add_zero, gradient_comp_proj0 (phi_deriv σ)]
  simp [phi']

private lemma phiPos_step_contraction (s : ℝ) (k : ℕ) :
    let H := phi'' 1 s
    let α := (1 - (1 - (1 / 16 : ℝ) * H) ^ (k + 1)) / H
    |s - α * phi' 1 s| ≤ (9 / 10 : ℝ) * |s| := by
  dsimp only
  set H := phi'' 1 s
  set r := 1 - (1 / 16 : ℝ) * H
  set α := (1 - r ^ (k + 1)) / H
  have hH_bounds : 6 ≤ H ∧ H ≤ 8 := phi_hess_bounds (by norm_num) s
  have hr_bounds : 1 / 2 ≤ r ∧ r ≤ 5 / 8 := by dsimp only [r]; exact ⟨by linarith, by linarith⟩
  have hr_pow : r ^ (k + 1) ≤ 5 / 8 :=
    (pow_le_pow_left₀ (by linarith) hr_bounds.2 (k + 1)).trans
      (pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero k))
  have hα_lo : 3 / 64 ≤ α :=
    (le_div_iff₀ (by linarith : 0 < H)).mpr (by nlinarith)
  have hα_hi : α ≤ 1 / 6 := by
    have hr0 : 0 ≤ r ^ (k + 1) := pow_nonneg (by linarith) _
    exact (div_le_iff₀ (by linarith : 0 < H)).mpr (by nlinarith)
  have hsin : |Real.sin (2 * s)| ≤ 2 * |s| := by
    have h := Real.abs_sin_le_abs (x := 2 * s)
    have h2 : |2 * s| = 2 * |s| := by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith
  have hα2 : |α / 2| = α / 2 := abs_of_nonneg (by linarith)
  have htri : |s - α * phi' 1 s| ≤ |1 - 7 * α| * |s| + α * |s| := by
    have hsplit : s - α * phi' 1 s = (1 - 7 * α) * s - (α / 2) * Real.sin (2 * s) := by
      dsimp only [phi']; ring
    rw [hsplit]
    calc |(1 - 7 * α) * s - (α / 2) * Real.sin (2 * s)|
        ≤ |(1 - 7 * α) * s| + |(α / 2) * Real.sin (2 * s)| := abs_sub _ _
      _ = |1 - 7 * α| * |s| + (α / 2) * |Real.sin (2 * s)| := by
          rw [abs_mul, abs_mul, hα2]
      _ ≤ |1 - 7 * α| * |s| + (α / 2) * (2 * |s|) := by gcongr
      _ = |1 - 7 * α| * |s| + α * |s| := by ring
  have hcoef : |1 - 7 * α| + α ≤ 9 / 10 := by
    rcases le_or_gt 0 (1 - 7 * α) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_neg h]; linarith
  calc |s - α * phi' 1 s|
      ≤ (|1 - 7 * α| + α) * |s| := by linarith
    _ ≤ (9 / 10 : ℝ) * |s| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg s)

private lemma phiNeg_step_bounds {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 4) (k : ℕ) :
    let H := phi'' (-1) s
    let α := (1 - (1 - (1 / 6 : ℝ) * H) ^ (k + 1)) / H
    0 < |s - α * phi' (-1) s| ∧ |s - α * phi' (-1) s| ≤ (1 / 4 : ℝ) * s := by
  dsimp only
  set H := phi'' (-1) s
  set r := 1 - (1 / 6 : ℝ) * H
  set α := (1 - r ^ (k + 1)) / H
  have hH_bounds : 6 < H ∧ H ≤ 8 := by
    have hc1 : Real.cos (2 * s) < 1 := by
      have hle : Real.cos (2 * s) ≤ 1 - 2 / Real.pi ^ 2 * (2 * s) ^ 2 :=
        Real.cos_le_one_sub_mul_cos_sq (by rw [abs_of_pos (by linarith)]; linarith [Real.two_le_pi])
      have hpos : 0 < 2 / Real.pi ^ 2 * (2 * s) ^ 2 := by positivity
      linarith
    have hc0 := Real.neg_one_le_cos (2 * s)
    dsimp only [H, phi'']
    exact ⟨by linarith, by linarith⟩
  have hsin_pos : 0 < Real.sin (2 * s) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.two_le_pi])
  have hsin_lt : Real.sin (2 * s) < 2 * s := Real.sin_lt (by linarith)
  have hψ_pos : 0 < phi' (-1) s := by dsimp only [phi']; linarith
  have hψ_lt : phi' (-1) s < 7 * s := by dsimp only [phi']; linarith
  have hs2 : s ^ 2 ≤ 1 / 16 := by nlinarith
  have hs3_le : s ^ 3 ≤ (1 / 16 : ℝ) * s := by nlinarith
  rcases k with _ | k
  · have hα1 : α = 1 / 6 := by
      dsimp only [α, r]
      rw [show 1 - (1 - 1 / 6 * H) ^ (0 + 1) = (1 / 6 : ℝ) * H by ring]
      exact mul_div_cancel_right₀ _ (by linarith)
    have heq : s - α * phi' (-1) s = (-s + (1 / 2 : ℝ) * Real.sin (2 * s)) / 6 := by
      rw [hα1]; dsimp only [phi']; ring
    rw [heq, abs_of_neg (by linarith)]
    have hlow : 2 * s - (2 * s) ^ 3 / 6 < Real.sin (2 * s) := Real.sin_gt_sub_cube (by linarith)
    exact ⟨by linarith, by linarith⟩
  · have hpi2 : Real.pi ^ 2 < 10 := by
      have h := Real.pi_lt_d2
      nlinarith [Real.pi_pos]
    have hcos_ub : Real.cos (2 * s) ≤ 1 - (1 / 5 : ℝ) * (2 * s) ^ 2 := by
      have hle := Real.cos_le_one_sub_mul_cos_sq
        (x := 2 * s) (by rw [abs_of_pos (by linarith)]; linarith [Real.two_le_pi])
      have hfrac : (1 / 5 : ℝ) ≤ 2 / Real.pi ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]; linarith
      have := mul_le_mul_of_nonneg_right hfrac (sq_nonneg (2 * s))
      linarith
    have hsin_lb : 2 * s - (2 * s) ^ 3 / 6 < Real.sin (2 * s) := Real.sin_gt_sub_cube (by linarith)
    have hcos_lb : 1 - (2 * s) ^ 2 / 2 ≤ Real.cos (2 * s) := Real.one_sub_sq_div_two_le_cos
    have hid : s * H - phi' (-1) s =
        (1 / 2 : ℝ) * (Real.sin (2 * s) - (2 * s) * Real.cos (2 * s)) := by
      dsimp only [H, phi'', phi']; ring
    have hgap_lo : (2 / 15 : ℝ) * s ^ 3 < s * H - phi' (-1) s := by rw [hid]; nlinarith
    have hgap_hi : s * H - phi' (-1) s ≤ 2 * s ^ 3 := by rw [hid]; nlinarith
    have hr_abs : |r| ≤ s ^ 2 / 3 := by
      have hr_eq : r = -((1 - Real.cos (2 * s)) / 6) := by dsimp only [r, H, phi'']; ring
      have htrig : 1 - Real.cos (2 * s) = 2 * Real.sin s ^ 2 := by
        linarith [Real.sin_sq_eq_half_sub s]
      have hsin_sq : Real.sin s ^ 2 ≤ s ^ 2 := Real.sin_sq_le_sq
      rw [hr_eq, abs_neg, abs_of_nonneg (by linarith [Real.cos_le_one (2 * s)]), htrig]
      linarith
    have hr_pow : |r ^ (k + 2)| ≤ s ^ 4 / 9 := by
      rw [abs_pow]
      have h1 : |r| ^ (k + 2) ≤ |r| ^ 2 :=
        pow_le_pow_of_le_one (abs_nonneg _) (hr_abs.trans (by nlinarith)) (by omega)
      have h2 : |r| ^ 2 ≤ (s ^ 2 / 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hr_abs 2
      linarith
    have hrψ : |r ^ (k + 2) * phi' (-1) s| ≤ (7 / 144 : ℝ) * s ^ 3 := by
      rw [abs_mul, abs_of_pos hψ_pos]
      have hmul := mul_le_mul hr_pow hψ_lt.le hψ_pos.le (by positivity)
      have hs5 : s ^ 5 ≤ (1 / 16 : ℝ) * s ^ 3 := by nlinarith [pow_pos hs0 3]
      linarith
    have hnum_pos : 0 < s * H - (1 - r ^ (k + 2)) * phi' (-1) s := by
      have hs3 : 0 < s ^ 3 := pow_pos hs0 3
      linarith [(abs_le.mp hrψ).1, (abs_le.mp hrψ).2]
    have hnum_ub : s * H - (1 - r ^ (k + 2)) * phi' (-1) s ≤ 3 * s ^ 3 := by
      have hs3 : 0 < s ^ 3 := pow_pos hs0 3
      linarith [(abs_le.mp hrψ).1, (abs_le.mp hrψ).2]
    have heq : s - α * phi' (-1) s = (s * H - (1 - r ^ (k + 2)) * phi' (-1) s) / H := by
      dsimp only [α]
      field_simp [(by linarith : H ≠ 0)]
    rw [heq]
    have hpos : 0 < (s * H - (1 - r ^ (k + 2)) * phi' (-1) s) / H :=
      div_pos hnum_pos (by linarith)
    rw [abs_of_pos hpos]
    have hdiv : (s * H - (1 - r ^ (k + 2)) * phi' (-1) s) / H ≤ (3 * s ^ 3) / 6 :=
      div_le_div₀ (by positivity) hnum_ub (by norm_num) hH_bounds.1.le
    exact ⟨hpos, by linarith⟩

private lemma phiNeg_step_abs_bounds {s : ℝ} (hs0 : s ≠ 0) (hs1 : |s| ≤ 1 / 4) (k : ℕ) :
    let H := phi'' (-1) s
    let α := (1 - (1 - (1 / 6 : ℝ) * H) ^ (k + 1)) / H
    0 < |s - α * phi' (-1) s| ∧ |s - α * phi' (-1) s| ≤ (1 / 4 : ℝ) * |s| := by
  dsimp only
  rcases lt_trichotomy s 0 with hsneg | rfl | hspos
  · have hb := phiNeg_step_bounds (neg_pos.mpr hsneg) (by rwa [abs_of_neg hsneg] at hs1) k
    have hH : phi'' (-1) (-s) = phi'' (-1) s := by simp [phi'']
    have hψ : phi' (-1) (-s) = -phi' (-1) s := by simp [phi']; ring
    have hinner : -s - (1 - (1 - 1 / 6 * phi'' (-1) (-s)) ^ (k + 1)) / phi'' (-1) (-s) *
          phi' (-1) (-s) =
        -(s - (1 - (1 - 1 / 6 * phi'' (-1) s) ^ (k + 1)) / phi'' (-1) s * phi' (-1) s) := by
      rw [hH, hψ]; ring
    dsimp only at hb
    rw [hinner, abs_neg] at hb
    rwa [abs_of_neg hsneg]
  · exact False.elim (hs0 rfl)
  · rw [abs_of_pos hspos] at hs1 ⊢
    exact phiNeg_step_bounds hspos hs1 k

/-- Smooth strongly convex scalar objective satisfying `IsConsensusWeight G W`, `0 < lam`,
`HasBoundedLocalHessians f 6 8`, `0 < eta < 2 / penaltySmoothConst W 8 1`,
`IsMinOn (penaltyObj f W 1) Set.univ 0`, and global convergence `Tendsto ... atTop (𝓝 0)` with
strictly positive contraction factor `c = ‖1 - eta • ∇² F(0)‖ = 1 / 2 ∈ (0, 1)`, for which the
remainderless inequality `‖x_{k+1} - x_*‖ ≤ c ^ (k + 1) * ‖x_k - x_*‖` fails at `k = 0`. -/
theorem exists_dobocIter_not_le_pow_opNorm_pos :
    ∃ (G : SimpleGraph (Fin 1)) (W : Matrix (Fin 1) (Fin 1) ℝ) (lam m M eta : ℝ)
      (f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (xStar x₀ : MultiAgentSpace 1 1),
      IsConsensusWeight G W ∧ 0 < lam ∧ HasBoundedLocalHessians f m M ∧
        0 < eta ∧ eta < 2 / penaltySmoothConst W M lam ∧
        IsMinOn (penaltyObj f W lam) Set.univ xStar ∧
        Tendsto (dobocIter f W lam eta x₀) atTop (𝓝 xStar) ∧
        0 < ‖(1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) -
          eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar‖ ∧
        ‖(1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) -
          eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar‖ < 1 ∧
        ¬ ∀ k : ℕ,
          ‖dobocIter f W lam eta x₀ (k + 1) - xStar‖ ≤
            ‖(1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) -
              eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar‖ ^ (k + 1) *
              ‖dobocIter f W lam eta x₀ k - xStar‖ := by
  let G : SimpleGraph (Fin 1) := ⊥
  let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ y ↦ phi 1 (y 0)
  let x₀ : MultiAgentSpace 1 1 := state1 (Real.pi / 2)
  have hGW := isConsensusWeight_bot_one
  have hb : ∀ t, (6 : ℝ) ≤ phi'' 1 t ∧ phi'' 1 t ≤ 8 := phi_hess_bounds (by norm_num)
  have hA1 : HasBoundedLocalHessians f 6 8 :=
    hasBoundedLocalHessians_fin_one (phi_contDiff 1) (phi_deriv 1) (phi'_deriv 1) (by norm_num) hb
  have heta : (1 / 16 : ℝ) < 2 / penaltySmoothConst W 8 1 := by
    rw [penaltySmoothConst_bot_one]; norm_num
  have hmin : IsMinOn (penaltyObj f W 1) Set.univ (0 : MultiAgentSpace 1 1) :=
    phi_isMinOn_zero (by norm_num)
  have hc_eq : ‖(1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) -
      (1 / 16 : ℝ) • TauCeti.hessianOperator (penaltyObj f W 1) 0‖ = 1 / 2 := by
    rw [opNorm_one_sub_smul_hessian_fin_one_zero (phi_contDiff 1) (phi_deriv 1) (phi'_deriv 1)]
    simp [phi'']
    norm_num
  have hstep_dec : ∀ k : ℕ,
      ‖dobocIter f W 1 (1 / 16) x₀ (k + 1)‖ ≤
        (9 / 10 : ℝ) * ‖dobocIter f W 1 (1 / 16) x₀ k‖ := fun k ↦ by
    rw [dobocIter_succ_fin_one (phi_contDiff 1) (phi_deriv 1) (phi'_deriv 1) (by norm_num) hb
      (1 / 16) x₀ k, norm_state1, norm_fin_one_state]
    exact phiPos_step_contraction _ k
  have hbound : ∀ k : ℕ, ‖dobocIter f W 1 (1 / 16) x₀ k‖ ≤ (9 / 10 : ℝ) ^ k * ‖x₀‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc ‖dobocIter f W 1 (1 / 16) x₀ (k + 1)‖
          ≤ (9 / 10 : ℝ) * ‖dobocIter f W 1 (1 / 16) x₀ k‖ := hstep_dec k
        _ ≤ (9 / 10 : ℝ) * ((9 / 10 : ℝ) ^ k * ‖x₀‖) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (9 / 10 : ℝ) ^ (k + 1) * ‖x₀‖ := by ring
  have hconv : Tendsto (dobocIter f W 1 (1 / 16) x₀) atTop (𝓝 0) :=
    squeeze_zero_norm hbound (by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (9 / 10 : ℝ) < 1)).mul_const ‖x₀‖)
  have hx1_eq : dobocIter f W 1 (1 / 16) x₀ 1 = state1 (9 * Real.pi / 32) := by
    rw [dobocIter_succ_fin_one (phi_contDiff 1) (phi_deriv 1) (phi'_deriv 1) (by norm_num) hb
      (1 / 16) x₀ 0]
    have hx00 : dobocIter f W 1 (1 / 16) x₀ 0 0 0 = Real.pi / 2 := rfl
    rw [hx00]
    have hc : Real.cos (2 * (Real.pi / 2)) = -1 := by
      rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
    have hs : Real.sin (2 * (Real.pi / 2)) = 0 := by
      rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
    congr 1
    dsimp only [phi'', phi']
    rw [hc, hs]
    ring
  refine ⟨G, W, 1, 6, 8, 1 / 16, f, 0, x₀, hGW, zero_lt_one, hA1, by norm_num, heta, hmin,
    hconv, by rw [hc_eq]; norm_num, by rw [hc_eq]; norm_num, fun hfor ↦ ?_⟩
  have h0 := hfor 0
  rw [hc_eq, sub_zero, sub_zero, hx1_eq, norm_state1, dobocIter_zero, norm_state1,
    abs_of_pos (by positivity), abs_of_pos (by positivity)] at h0
  linarith [Real.pi_pos]

/-- Smooth strongly convex scalar objective satisfying `IsConsensusWeight G W`, `0 < lam`,
`HasBoundedLocalHessians f 6 8`, `0 < eta < 2 / penaltySmoothConst W 8 1`,
`IsMinOn (penaltyObj f W 1) Set.univ 0`, and global convergence `Tendsto ... atTop (𝓝 0)` with
`c = ‖1 - eta • ∇² F(0)‖ = 0` and `0 < ‖x_{k+1} - x_*‖` for every `k : ℕ`, refuting both the
universal inequality `∀ k` and the eventual tail inequality `∀ᶠ k in atTop`. -/
theorem exists_dobocIter_not_eventually_le_pow_opNorm :
    ∃ (G : SimpleGraph (Fin 1)) (W : Matrix (Fin 1) (Fin 1) ℝ) (lam m M eta : ℝ)
      (f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (xStar x₀ : MultiAgentSpace 1 1),
      IsConsensusWeight G W ∧ 0 < lam ∧ HasBoundedLocalHessians f m M ∧
        0 < eta ∧ eta < 2 / penaltySmoothConst W M lam ∧
        IsMinOn (penaltyObj f W lam) Set.univ xStar ∧
        Tendsto (dobocIter f W lam eta x₀) atTop (𝓝 xStar) ∧
        (∀ k : ℕ, ¬ (‖dobocIter f W lam eta x₀ (k + 1) - xStar‖ ≤
          ‖(1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) -
            eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar‖ ^ (k + 1) *
            ‖dobocIter f W lam eta x₀ k - xStar‖)) ∧
        ¬ ∀ᶠ k in atTop,
          ‖dobocIter f W lam eta x₀ (k + 1) - xStar‖ ≤
            ‖(1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) -
              eta • TauCeti.hessianOperator (penaltyObj f W lam) xStar‖ ^ (k + 1) *
              ‖dobocIter f W lam eta x₀ k - xStar‖ := by
  let G : SimpleGraph (Fin 1) := ⊥
  let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ y ↦ phi (-1) (y 0)
  let x₀ : MultiAgentSpace 1 1 := state1 (1 / 4)
  have hGW := isConsensusWeight_bot_one
  have hb : ∀ t, (6 : ℝ) ≤ phi'' (-1) t ∧ phi'' (-1) t ≤ 8 := phi_hess_bounds (by norm_num)
  have hA1 : HasBoundedLocalHessians f 6 8 :=
    hasBoundedLocalHessians_fin_one (phi_contDiff (-1)) (phi_deriv (-1)) (phi'_deriv (-1))
      (by norm_num) hb
  have heta : (1 / 6 : ℝ) < 2 / penaltySmoothConst W 8 1 := by
    rw [penaltySmoothConst_bot_one]; norm_num
  have hmin : IsMinOn (penaltyObj f W 1) Set.univ (0 : MultiAgentSpace 1 1) :=
    phi_isMinOn_zero (by norm_num)
  have hc_eq : ‖(1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) -
      (1 / 6 : ℝ) • TauCeti.hessianOperator (penaltyObj f W 1) 0‖ = 0 := by
    rw [opNorm_one_sub_smul_hessian_fin_one_zero (phi_contDiff (-1)) (phi_deriv (-1))
      (phi'_deriv (-1))]
    simp [phi'']
    norm_num
  have hind : ∀ k : ℕ,
      0 < ‖dobocIter f W 1 (1 / 6) x₀ k‖ ∧
        ‖dobocIter f W 1 (1 / 6) x₀ k‖ ≤ (1 / 4 : ℝ) ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      rw [dobocIter_zero, norm_state1]
      norm_num
    | succ k ih =>
      have hsucc := dobocIter_succ_fin_one (phi_contDiff (-1)) (phi_deriv (-1)) (phi'_deriv (-1))
        (by norm_num) hb (1 / 6) x₀ k
      have hnormk := norm_fin_one_state (dobocIter f W 1 (1 / 6) x₀ k)
      have hne0 : dobocIter f W 1 (1 / 6) x₀ k 0 0 ≠ 0 := by
        rw [hnormk] at ih
        exact abs_pos.mp ih.1
      have hle14 : |dobocIter f W 1 (1 / 6) x₀ k 0 0| ≤ 1 / 4 := by
        rw [← hnormk]
        exact ih.2.trans (pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero k))
      have hstep := phiNeg_step_abs_bounds hne0 hle14 k
      rw [hsucc, norm_state1]
      refine ⟨hstep.1, hstep.2.trans ?_⟩
      rw [← hnormk, pow_succ']
      exact mul_le_mul_of_nonneg_left ih.2 (by norm_num)
  have hconv : Tendsto (dobocIter f W 1 (1 / 6) x₀) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ (hind k).2) (by
      simpa only [Function.comp_def] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 4 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1))
  have hnever : ∀ k : ℕ, ¬ (‖dobocIter f W 1 (1 / 6) x₀ (k + 1) - 0‖ ≤
      ‖(1 : MultiAgentSpace 1 1 →L[ℝ] MultiAgentSpace 1 1) -
        (1 / 6 : ℝ) • TauCeti.hessianOperator (penaltyObj f W 1) 0‖ ^ (k + 1) *
        ‖dobocIter f W 1 (1 / 6) x₀ k - 0‖) := fun k hle ↦ by
    rw [hc_eq, zero_pow (Nat.succ_ne_zero k), zero_mul, sub_zero] at hle
    exact not_lt_of_ge hle (hind (k + 1)).1
  refine ⟨G, W, 1, 6, 8, 1 / 6, f, 0, x₀, hGW, zero_lt_one, hA1, by norm_num, heta, hmin,
    hconv, hnever, fun hev ↦ ?_⟩
  obtain ⟨k, hk⟩ := hev.exists
  exact hnever k hk

/-- Joint non-vacuity witness on a two-agent network (`G = ⊤ : SimpleGraph (Fin 2)` over
`EuclideanSpace ℝ (Fin 1)`) with heterogeneous local quadratic costs
`(2 * ‖y‖ ^ 2 / 2, 4 * ‖y‖ ^ 2 / 2)`, off-consensus initial point `x₀ ≠ 0`, `lam = 1`,
`eta = 1 / 5`, jointly establishing `IsConsensusWeight G W`, `HasBoundedLocalHessians f 2 4`,
`(1 / 5 : ℝ) < 2 / penaltySmoothConst W 4 1`, and
`ConvergesQSuperlinearlyTo (dobocIter f W 1 (1 / 5) x₀) 0`. -/
theorem superlinearConvergence_twoAgent_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i y ↦ (if i = 0 then (2 : ℝ) else 4) * (‖y‖ ^ 2 / 2)
    let x₀ : MultiAgentSpace 2 1 :=
      WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun _ ↦ if i = 0 then 1 else 0
    IsConsensusWeight G W ∧
      HasBoundedLocalHessians f 2 4 ∧
      (1 / 5 : ℝ) < 2 / penaltySmoothConst W 4 1 ∧
      IsMinOn (penaltyObj f W 1) Set.univ (0 : MultiAgentSpace 2 1) ∧
      x₀ ≠ 0 ∧
      ConvergesQSuperlinearlyTo (dobocIter f W 1 (1 / 5) x₀) 0 := by
  classical
  dsimp only
  set G : SimpleGraph (Fin 2) := ⊤
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  set c : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 4
  set q : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  set f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i y ↦ c i * q y
  set x₀ : MultiAgentSpace 2 1 := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun _ ↦ if i = 0 then 1 else 0
  have hGW : IsConsensusWeight G W := by
    refine ⟨by ext i j; simp [W], ?_, fun _ ↦ by norm_num [W], fun i j hij ↦ ?_⟩
    · rw [mem_doublyStochastic_iff_sum]
      exact ⟨fun _ _ ↦ by norm_num [W], fun i ↦ by fin_cases i <;> norm_num [W, Fin.sum_univ_two],
        fun j ↦ by fin_cases j <;> norm_num [W, Fin.sum_univ_two]⟩
    · exact ⟨fun h0 ↦ by exfalso; revert h0; norm_num [W],
        fun hnot ↦ False.elim (hnot ((SimpleGraph.mem_neighborSet G i j).mpr hij.symm))⟩
  have hq_cd : ContDiff ℝ 2 q := (contDiff_norm_sq ℝ).div_const 2
  have hf_cd : ∀ i, ContDiff ℝ 2 (f i) := fun i ↦ contDiff_const.mul hq_cd
  have hH : ∀ i (y : EuclideanSpace ℝ (Fin 1)), TauCeti.hessianOperator (f i) y =
      c i • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) := fun i y ↦ by
    rw [hessianOperator_const_mul (c i)
      hq_cd.contDiffAt.hasFDerivAt_gradient.differentiableAt, hessianOperator_half_norm_sq]
    rfl
  have hA1 : HasBoundedLocalHessians f 2 4 := by
    refine HasBoundedLocalHessians.of_inner_bounds (by norm_num) (by norm_num) hf_cd fun i y v ↦ ?_
    rw [hH i y, smul_apply, one_apply_eq_self, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hci : 2 ≤ c i ∧ c i ≤ 4 := by fin_cases i <;> norm_num [c]
    exact ⟨mul_le_mul_of_nonneg_right hci.1 (sq_nonneg _),
      mul_le_mul_of_nonneg_right hci.2 (sq_nonneg _)⟩
  have hwmin : minDiagWeight W = 1 / 2 := by
    refine le_antisymm (minDiagWeight_le W 0) ?_
    rw [le_minDiagWeight_iff]; intro i; fin_cases i <;> norm_num [W]
  have heta : (1 / 5 : ℝ) < 2 / penaltySmoothConst W 4 1 := by
    rw [penaltySmoothConst_apply, hwmin]; norm_num
  have hmin : IsMinOn (penaltyObj f W 1) Set.univ (0 : MultiAgentSpace 2 1) := by
    rw [isMinOn_penaltyObj_iff_gradient_eq_zero hGW.isSymm hGW.mem_doublyStochastic zero_lt_one hA1]
    ext i j
    rw [gradient_penaltyObj_apply hGW.isSymm 1
      (fun l ↦ (hA1.contDiff l).differentiable (by norm_num) ((0 : MultiAgentSpace 2 1) l)) i]
    have hgrad_q : gradient q 0 = 0 := by
      have hg0 : gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 + 0) 0 =
          (1 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) := TauCeti.gradient_mul_norm_sq_add 1 0 0
      simpa [q, div_eq_inv_mul, mul_comm] using hg0
    have hgrad_f : gradient (f i) 0 = 0 := by
      have heq : f i = c i • q := by ext y; simp [f, smul_eq_mul]
      rw [heq, TauCeti.gradient_const_smul, hgrad_q, smul_zero]
    simp [hgrad_f]
  have hx0_ne : x₀ ≠ 0 := fun h0 ↦ by
    have := congrFun (congrArg (fun x ↦ x 0) h0) 0; simp [x₀] at this
  have hconst : ∀ i y₁ y₂, TauCeti.hessianOperator (f i) y₁ = TauCeti.hessianOperator (f i) y₂ :=
    fun i y₁ y₂ ↦ by rw [hH i y₁, hH i y₂]
  exact ⟨hGW, hA1, heta, hmin, hx0_ne,
    convergesQSuperlinearlyTo_dobocIter_of_hessianOperator_const hGW zero_lt_one hA1
      (by norm_num) heta hmin hconst⟩

end ErrataDisproofsAndWitnesses
end Optimization
end Papers.arxiv_2409_12392
end
