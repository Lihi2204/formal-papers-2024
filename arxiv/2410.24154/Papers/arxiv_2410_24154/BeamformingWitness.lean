/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Hassaan Hashmi,
   Dionysis Kalogerias, "Data-Driven Learning of Two-Stage Beamformers in Passive IRS-Assisted
   Systems with Inexact Oracles", arXiv:2410.24154 (v1), https://arxiv.org/abs/2410.24154.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Diagonal
public import Papers.arxiv_2410_24154.FirstStageDifferentiability
public import Papers.arxiv_2410_24154.MoreauEnvelope

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# MISO Downlink Beamforming Models and Intended-Domain Non-Vacuity Witnesses

Formalizes the passive IRS-assisted MISO downlink weighted-sumrate utility and idealized and
physical varactor-capacitance IRS channel models of Pougkakiotis, Hashmi, and Kalogerias
(`arXiv:2410.24154v1`), together with both single-antenna (`S = 1, M = 1, K = 1`, `irsWitness_*`)
and multi-antenna, multi-element (`S = 2, M = 2, K = 1`, `irsMultiWitness_*`) intended-domain
instances satisfying `TwoStageAssumptions` under standard Lean axioms:

1. **MISO downlink weighted sumrate and transmit power constraint**: block extraction and stacking
   on `SignalSpace (M * K)`, per-receiver `receiverSINR`, `weightedSumrate`, joint `C^2` smoothness
   `contDiff_weightedSumrate`, and nonempty compact power constraint `powerBall`.
2. **Idealized and physical varactor IRS channel models**: `irsReflectionVec`,
   `irsDownlinkChannel`, `irsChannelVec`, `physicalIrsChannel`, `physicalIrsChannelVec`, `C^2`
   smoothness, and global `B_H, L_{H,0}, L_{H,1}`-Lipschitz regularity
   (`irsChannelVec_regularity`, `physicalIrsChannelVec_regularity`).
3. **Single-antenna passive IRS witness (`S = 1, M = 1, K = 1`)**: non-Dirac Rician measure
   `irsWitness_P`, circle solution set `irsWitness_secondStageArgMax_eq_sphere`,
   `irsWitness_twoStageAssumptions`, `irsWitness_firstStageObj_strict_variation`, and
   `irsWitness_moreauEnvelope_smooth`.
4. **Multi-antenna, multi-element passive IRS witness (`S = 2, M = 2, K = 1`)**: unit-vector
   orthogonal decomposition `norm_sq_eq_inner_sq_add_norm_sub_proj_sq` and
   `norm_sub_smul_unit_sq`, matched-filter value `irsMultiWitness_secondStageVal_eq` and complex
   circle `irsMultiWitness_secondStageArgMax_eq`, genuine state and phase variation of
   `secondStageArgMax` (`irsMultiWitness_secondStageArgMax_disjoint_state`,
   `irsMultiWitness_secondStageArgMax_disjoint_phase`), and `irsMultiWitness_twoStageAssumptions`.

## Main declarations

- `extractReceiverBlock`, `stackReceiverBlocks`, `receiverSINR`, `weightedSumrate`,
  `contDiff_weightedSumrate`, `powerBall`
- `irsReflectionVec`, `irsDownlinkChannel`, `irsChannelVec`, `irsChannelVec_regularity`,
  `physicalIrsChannel`, `physicalIrsChannelVec`, `physicalIrsChannelVec_regularity`
- `irsWitness_F`, `irsWitness_W_set`, `irsWitness_Θ`, `irsWitness_P`, `irsWitness_H`,
  `irsWitness_twoStageAssumptions`, `irsWitness_moreauEnvelope_smooth`
- `norm_sq_eq_inner_sq_add_norm_sub_proj_sq`, `norm_sub_smul_unit_sq`
- `irsMultiWitness_F`, `irsMultiWitness_W_set`, `irsMultiWitness_Θ`, `irsMultiWitness_losVec`,
  `irsMultiWitness_H`, `irsMultiWitness_secondStageVal_eq`, `irsMultiWitness_secondStageArgMax_eq`,
  `irsMultiWitness_secondStageArgMax_disjoint_state`,
  `irsMultiWitness_secondStageArgMax_disjoint_phase`, `irsMultiWitness_twoStageAssumptions`

## Source correspondence

- `iZoSGA_TWC.tex:512-526` (`\label{sec: numerical results}`, `\eqref{eq:2}`,
  `\eqref{eqn: two-stage sumrate}`): `receiverSINR`, `weightedSumrate`,
  `contDiff_weightedSumrate`, `powerBall`.
- `iZoSGA_TWC.tex:527-536` (idealized passive IRS downlink channel): `irsReflectionVec`,
  `irsDownlinkChannel`, `irsChannelVec`, `contDiff_irsChannelVec`, `irsChannelVec_regularity`,
  `irsWitness_twoStageAssumptions`, `irsMultiWitness_twoStageAssumptions`.
- `iZoSGA_TWC.tex:592-601` (physical varactor-capacitance EM IRS channel):
  `physicalIrsChannel`, `physicalIrsChannelVec`, `contDiff_physicalIrsChannelVec`,
  `physicalIrsChannelVec_regularity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_24154

open Complex Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace NNReal ENNReal Gradient

/-! ### 1. MISO Downlink Weighted Sumrate and Transmit Power Constraint -/

section WeightedSumrate
/-- Extracts receiver `k`'s `M`-antenna block from `SignalSpace (M * K)` via `finProdFinEquiv`. -/
noncomputable def extractReceiverBlock {M K : ℕ}
    (v : SignalSpace (M * K)) (k : Fin K) : SignalSpace M :=
  WithLp.toLp 2 fun m : Fin M ↦ v (finProdFinEquiv (m, k))
/-- Unfolding identity for `extractReceiverBlock`. -/
theorem extractReceiverBlock_def {M K : ℕ} (v : SignalSpace (M * K)) (k : Fin K) :
    extractReceiverBlock v k = WithLp.toLp 2 fun m : Fin M ↦ v (finProdFinEquiv (m, k)) := by
  rw [extractReceiverBlock]
/-- Coordinate evaluation of `extractReceiverBlock`. -/
@[simp] theorem extractReceiverBlock_apply {M K : ℕ} (v : SignalSpace (M * K)) (k : Fin K)
    (m : Fin M) : extractReceiverBlock v k m = v (finProdFinEquiv (m, k)) := by
  rw [extractReceiverBlock]
/-- Stacks `K` per-receiver `M`-antenna vectors into `SignalSpace (M * K)`. -/
noncomputable def stackReceiverBlocks {M K : ℕ} (b : Fin K → SignalSpace M) :
    SignalSpace (M * K) :=
  WithLp.toLp 2 fun i : Fin (M * K) ↦ b (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1
/-- Unfolding identity for `stackReceiverBlocks`. -/
theorem stackReceiverBlocks_def {M K : ℕ} (b : Fin K → SignalSpace M) : stackReceiverBlocks b =
    WithLp.toLp 2 fun i ↦ b (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1 := by
  rw [stackReceiverBlocks]
/-- Coordinate evaluation of `stackReceiverBlocks`. -/
@[simp] theorem stackReceiverBlocks_apply {M K : ℕ} (b : Fin K → SignalSpace M)
    (idx : Fin (M * K)) :
    stackReceiverBlocks b idx = b (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1 := by
  rw [stackReceiverBlocks]
/-- Extracting block `k` from `stackReceiverBlocks b` recovers `b k`. -/
@[simp] theorem extractReceiverBlock_stackReceiverBlocks {M K : ℕ}
    (b : Fin K → SignalSpace M) (k : Fin K) :
    extractReceiverBlock (stackReceiverBlocks b) k = b k := by ext m; simp
/-- Stacking all extracted receiver blocks recovers the original vector. -/
@[simp] theorem stackReceiverBlocks_extractReceiverBlock {M K : ℕ} (v : SignalSpace (M * K)) :
    stackReceiverBlocks (extractReceiverBlock v) = v := by
  ext idx; simp only [stackReceiverBlocks_apply, extractReceiverBlock_apply, Prod.mk.eta,
    finProdFinEquiv.apply_symm_apply]
/-- Squared Euclidean norm of `v : SignalSpace (M * K)` decomposes across receiver blocks. -/
theorem sum_norm_extractReceiverBlock_sq {M K : ℕ} (v : SignalSpace (M * K)) :
    (∑ k : Fin K, ‖extractReceiverBlock v k‖ ^ 2) = ‖v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, extractReceiverBlock_apply]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact Equiv.sum_comp finProdFinEquiv fun idx ↦ ‖v idx‖ ^ 2
/-- Squared Euclidean norm of `stackReceiverBlocks b` equals the sum of block squared norms. -/
theorem norm_stackReceiverBlocks_sq {M K : ℕ} (b : Fin K → SignalSpace M) :
    ‖stackReceiverBlocks b‖ ^ 2 = ∑ k : Fin K, ‖b k‖ ^ 2 := by
  rw [← sum_norm_extractReceiverBlock_sq (stackReceiverBlocks b)]; simp
/-- Per-receiver signal-to-interference-plus-noise ratio on `SignalSpace (M * K)`. -/
noncomputable def receiverSINR {M K : ℕ} (σ_sq : Fin K → ℝ) (W z : SignalSpace (M * K))
    (k : Fin K) : ℝ := ‖⟪extractReceiverBlock z k, extractReceiverBlock W k⟫_ℂ‖ ^ 2 /
  ((∑ j ∈ Finset.univ.erase k, ‖⟪extractReceiverBlock z k, extractReceiverBlock W j⟫_ℂ‖ ^ 2) +
    σ_sq k)
/-- Unfolding identity for `receiverSINR`. -/
theorem receiverSINR_def {M K : ℕ} (σ_sq : Fin K → ℝ) (W z : SignalSpace (M * K)) (k : Fin K) :
    receiverSINR σ_sq W z k = ‖⟪extractReceiverBlock z k, extractReceiverBlock W k⟫_ℂ‖ ^ 2 /
      ((∑ j ∈ Finset.univ.erase k,
        ‖⟪extractReceiverBlock z k, extractReceiverBlock W j⟫_ℂ‖ ^ 2) + σ_sq k) := by
  rw [receiverSINR]
/-- Pointwise evaluation formula for `receiverSINR`. -/
@[simp] theorem receiverSINR_apply {M K : ℕ} (σ_sq : Fin K → ℝ) (W z : SignalSpace (M * K))
    (k : Fin K) : receiverSINR σ_sq W z k =
      ‖⟪extractReceiverBlock z k, extractReceiverBlock W k⟫_ℂ‖ ^ 2 / ((∑ j ∈ Finset.univ.erase k,
        ‖⟪extractReceiverBlock z k, extractReceiverBlock W j⟫_ℂ‖ ^ 2) + σ_sq k) := by
  rw [receiverSINR]
/-- Strictly positive interference-plus-noise denominator when `0 < σ_sq k`. -/
theorem receiverSINR_denom_pos {M K : ℕ} {σ_sq : Fin K → ℝ} (W z : SignalSpace (M * K))
    {k : Fin K} (hσ : 0 < σ_sq k) : 0 < (∑ j ∈ Finset.univ.erase k,
      ‖⟪extractReceiverBlock z k, extractReceiverBlock W j⟫_ℂ‖ ^ 2) + σ_sq k := by
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase k) ↦
    sq_nonneg ‖⟪extractReceiverBlock z k, extractReceiverBlock W j⟫_ℂ‖]
/-- Nonnegativity of `receiverSINR` when `0 < σ_sq k`. -/
theorem receiverSINR_nonneg {M K : ℕ} {σ_sq : Fin K → ℝ} (W z : SignalSpace (M * K)) {k : Fin K}
    (hσ : 0 < σ_sq k) : 0 ≤ receiverSINR σ_sq W z k :=
  div_nonneg (sq_nonneg _) (receiverSINR_denom_pos W z hσ).le
/-- Strict positivity of `1 + receiverSINR` when `0 < σ_sq k`. -/
theorem one_add_receiverSINR_pos {M K : ℕ} {σ_sq : Fin K → ℝ} (W z : SignalSpace (M * K))
    {k : Fin K} (hσ : 0 < σ_sq k) : 0 < 1 + receiverSINR σ_sq W z k := by
  linarith [receiverSINR_nonneg W z hσ]
/-- MISO downlink weighted sumrate utility `F_S(W, z) = ∑_k α_k log_2(1 + SINR_k(W, z))`. -/
noncomputable def weightedSumrate {M K : ℕ} (α σ_sq : Fin K → ℝ)
    (W z : SignalSpace (M * K)) : ℝ :=
  ∑ k : Fin K, α k * Real.logb 2 (1 + receiverSINR σ_sq W z k)
/-- Unfolding identity for `weightedSumrate`. -/
theorem weightedSumrate_def {M K : ℕ} (α σ_sq : Fin K → ℝ) : weightedSumrate (M := M) α σ_sq =
    fun W z ↦ ∑ k : Fin K, α k * Real.logb 2 (1 + receiverSINR σ_sq W z k) := by
  ext W z; rw [weightedSumrate]
/-- Pointwise evaluation formula for `weightedSumrate`. -/
@[simp] theorem weightedSumrate_apply {M K : ℕ} (α σ_sq : Fin K → ℝ) (W z : SignalSpace (M * K)) :
    weightedSumrate α σ_sq W z =
      ∑ k : Fin K, α k * Real.logb 2 (1 + receiverSINR σ_sq W z k) := by rw [weightedSumrate]
private lemma contDiff_coord_complex {N : ℕ} {n : WithTop ℕ∞} (idx : Fin N) :
    ContDiff ℝ n (fun v : SignalSpace N ↦ v idx) :=
  (((ContinuousLinearMap.proj (R := ℂ) idx).comp
    (EuclideanSpace.equiv (Fin N) ℂ).toContinuousLinearMap).restrictScalars ℝ).contDiff
private lemma contDiff_inner_norm_sq {M K : ℕ} {n : WithTop ℕ∞} (k j : Fin K) :
    ContDiff ℝ n (fun p : SignalSpace (M * K) × SignalSpace (M * K) ↦
      ‖⟪extractReceiverBlock p.2 k, extractReceiverBlock p.1 j⟫_ℂ‖ ^ 2) := by
  have h_in : ContDiff ℝ n (fun p : SignalSpace (M * K) × SignalSpace (M * K) ↦
      ⟪extractReceiverBlock p.2 k, extractReceiverBlock p.1 j⟫_ℂ) := by
    have heq : (fun p : SignalSpace (M * K) × SignalSpace (M * K) ↦
        ⟪extractReceiverBlock p.2 k, extractReceiverBlock p.1 j⟫_ℂ) = fun p ↦ ∑ m : Fin M,
          starRingEnd ℂ (p.2 (finProdFinEquiv (m, k))) * p.1 (finProdFinEquiv (m, j)) := by
      ext p; simp [PiLp.inner_apply, mul_comm]
    rw [heq]; exact ContDiff.sum fun m _ ↦
      (Complex.conjCLE.contDiff.comp ((contDiff_coord_complex _).comp contDiff_snd)).mul
        ((contDiff_coord_complex _).comp contDiff_fst)
  have hsq : (fun p : SignalSpace (M * K) × SignalSpace (M * K) ↦
      ‖⟪extractReceiverBlock p.2 k, extractReceiverBlock p.1 j⟫_ℂ‖ ^ 2) =
      fun p ↦ (Complex.reCLM (⟪extractReceiverBlock p.2 k, extractReceiverBlock p.1 j⟫_ℂ)) ^ 2 +
        (Complex.imCLM (⟪extractReceiverBlock p.2 k, extractReceiverBlock p.1 j⟫_ℂ)) ^ 2 := by
    ext p; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  rw [hsq]
  exact ((Complex.reCLM.contDiff.comp h_in).pow 2).add ((Complex.imCLM.contDiff.comp h_in).pow 2)
/-- `receiverSINR` is jointly `C^2` over `ℝ` when `0 < σ_sq k`. -/
theorem contDiff_receiverSINR {M K : ℕ} {σ_sq : Fin K → ℝ} (k : Fin K) (hσ : 0 < σ_sq k) :
    ContDiff ℝ 2 (fun p : SignalSpace (M * K) × SignalSpace (M * K) ↦
      receiverSINR σ_sq p.1 p.2 k) :=
  (contDiff_inner_norm_sq k k).div
    ((ContDiff.sum fun j _ ↦ contDiff_inner_norm_sq k j).add contDiff_const)
    fun p ↦ (receiverSINR_denom_pos p.1 p.2 hσ).ne'
/-- `weightedSumrate α σ_sq` is jointly `C^2` over `ℝ` whenever every receiver has positive noise
variance `0 < σ_sq k`. -/
theorem contDiff_weightedSumrate {M K : ℕ} (α : Fin K → ℝ) {σ_sq : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ_sq k) :
    ContDiff ℝ 2 (Function.uncurry (weightedSumrate (M := M) α σ_sq)) := by
  have heq : Function.uncurry (weightedSumrate (M := M) α σ_sq) =
      fun p : SignalSpace (M * K) × SignalSpace (M * K) ↦
        ∑ k : Fin K, α k * (Real.log (1 + receiverSINR σ_sq p.1 p.2 k) / Real.log 2) := by
    ext p; simp [Function.uncurry, Real.logb]
  rw [heq]; refine ContDiff.sum fun k _ ↦ contDiff_const.mul ?_
  have harg : ContDiff ℝ 2 (fun p : SignalSpace (M * K) × SignalSpace (M * K) ↦
      1 + receiverSINR σ_sq p.1 p.2 k) := contDiff_const.add (contDiff_receiverSINR k (hσ k))
  exact (contDiff_iff_contDiffAt.2 fun p ↦
    (Real.contDiffAt_log.2 (one_add_receiverSINR_pos p.1 p.2 (hσ k)).ne').comp p
      harg.contDiffAt).div_const (Real.log 2)
/-- Transmit power budget feasible set `{W : SignalSpace M_U | ‖W‖ ≤ √P_tx}`. -/
def powerBall {M_U : ℕ} (P_tx : ℝ) : Set (SignalSpace M_U) :=
  {W : SignalSpace M_U | ‖W‖ ≤ Real.sqrt P_tx}
/-- Unfolding identity for `powerBall`. -/
theorem powerBall_def {M_U : ℕ} (P_tx : ℝ) :
    (powerBall P_tx : Set (SignalSpace M_U)) = {W | ‖W‖ ≤ Real.sqrt P_tx} := by rw [powerBall]
/-- Membership characterization for `powerBall`. -/
@[simp, grind =] theorem mem_powerBall_iff {M_U : ℕ} {P_tx : ℝ} {W : SignalSpace M_U} :
    W ∈ powerBall P_tx ↔ ‖W‖ ≤ Real.sqrt P_tx := by rw [powerBall]; rfl
/-- `powerBall P_tx` coincides with the closed Euclidean ball of radius `√P_tx` at `0`. -/
theorem powerBall_eq_closedBall {M_U : ℕ} (P_tx : ℝ) :
    (powerBall P_tx : Set (SignalSpace M_U)) = Metric.closedBall 0 (Real.sqrt P_tx) := by
  ext W; simp [Metric.mem_closedBall, dist_zero_right]
/-- For `0 ≤ P_tx`, `W ∈ powerBall P_tx` is equivalent to `‖W‖ ^ 2 ≤ P_tx`. -/
theorem mem_powerBall_iff_norm_sq_le {M_U : ℕ} {P_tx : ℝ} (hP : 0 ≤ P_tx) {W : SignalSpace M_U} :
    W ∈ powerBall P_tx ↔ ‖W‖ ^ 2 ≤ P_tx := by
  rw [mem_powerBall_iff]
  exact ⟨fun h ↦ (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hP),
    fun h ↦ (Real.sqrt_sq (norm_nonneg W)).symm.trans_le (Real.sqrt_le_sqrt h)⟩
/-- `powerBall P_tx` is always nonempty (`0 ∈ powerBall P_tx`). -/
theorem powerBall_nonempty {M_U : ℕ} (P_tx : ℝ) :
    (powerBall P_tx : Set (SignalSpace M_U)).Nonempty := ⟨0, by simp [Real.sqrt_nonneg]⟩
/-- `powerBall P_tx` is compact in finite-dimensional `SignalSpace M_U`. -/
theorem isCompact_powerBall {M_U : ℕ} (P_tx : ℝ) :
    IsCompact (powerBall P_tx : Set (SignalSpace M_U)) := by
  rw [powerBall_eq_closedBall]; exact isCompact_closedBall 0 (Real.sqrt P_tx)
end WeightedSumrate

/-! ### 2. Idealized and Physical Varactor-Capacitance IRS Channel Models -/
section IRSChannelModels
/-- Idealized IRS reflection coefficient `A_s e^{j φ_s}` at element `s ∈ Fin S`. -/
noncomputable def irsReflectionVec {S : ℕ} (A : Fin S → ℝ) (φ : ParamSpace S) (s : Fin S) : ℂ :=
  (A s : ℂ) * Complex.exp (Complex.I * (φ s : ℂ))
/-- Unfolding identity for `irsReflectionVec`. -/
theorem irsReflectionVec_def {S : ℕ} (A : Fin S → ℝ) (φ : ParamSpace S) :
    irsReflectionVec A φ = fun s ↦ (A s : ℂ) * Complex.exp (Complex.I * (φ s : ℂ)) := by
  ext s; rw [irsReflectionVec]
/-- Coordinate evaluation of `irsReflectionVec`. -/
@[simp] theorem irsReflectionVec_apply {S : ℕ} (A : Fin S → ℝ) (φ : ParamSpace S) (s : Fin S) :
    irsReflectionVec A φ s = (A s : ℂ) * Complex.exp (Complex.I * (φ s : ℂ)) := by
  rw [irsReflectionVec]
/-- Modulus of `irsReflectionVec A φ s` equals `|A s|`. -/
theorem norm_irsReflectionVec {S : ℕ} (A : Fin S → ℝ) (φ : ParamSpace S) (s : Fin S) :
    ‖irsReflectionVec A φ s‖ = |A s| := by
  rw [irsReflectionVec_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Idealized IRS downlink channel `G^H Diag(A ∘ e^{j φ}) h_{r,k} + h_{d,k}` to receiver `k`. -/
noncomputable def irsDownlinkChannel {S M K : ℕ} (A : Fin S → ℝ) (G : Matrix (Fin S) (Fin M) ℂ)
    (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M) (φ : ParamSpace S) (k : Fin K) :
    SignalSpace M :=
  WithLp.toLp 2 <| Matrix.mulVec G.conjTranspose
    (Matrix.mulVec (Matrix.diagonal (irsReflectionVec A φ)) (h_r k).ofLp) + (h_d k).ofLp
/-- Unfolding identity for `irsDownlinkChannel`. -/
theorem irsDownlinkChannel_def {S M K : ℕ} (A : Fin S → ℝ) (G : Matrix (Fin S) (Fin M) ℂ)
    (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M) (φ : ParamSpace S) (k : Fin K) :
    irsDownlinkChannel A G h_r h_d φ k = WithLp.toLp 2 (Matrix.mulVec G.conjTranspose
      (Matrix.mulVec (Matrix.diagonal (irsReflectionVec A φ)) (h_r k).ofLp) + (h_d k).ofLp) := by
  rw [irsDownlinkChannel]
/-- Stacked `SignalSpace (M * K)` idealized IRS channel vector `vec([h_1(φ) ... h_K(φ)])`. -/
noncomputable def irsChannelVec {S M K : ℕ} (A : Fin S → ℝ) (G : Matrix (Fin S) (Fin M) ℂ)
    (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M) (φ : ParamSpace S) :
    SignalSpace (M * K) := stackReceiverBlocks (irsDownlinkChannel A G h_r h_d φ)
/-- Unfolding identity for `irsChannelVec`. -/
theorem irsChannelVec_def {S M K : ℕ} (A : Fin S → ℝ) (G : Matrix (Fin S) (Fin M) ℂ)
    (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M) (φ : ParamSpace S) :
    irsChannelVec A G h_r h_d φ = stackReceiverBlocks (irsDownlinkChannel A G h_r h_d φ) := by
  rw [irsChannelVec]
/-- Extracting receiver block `k` from `irsChannelVec` recovers `irsDownlinkChannel`. -/
@[simp] theorem extractReceiverBlock_irsChannelVec {S M K : ℕ} (A : Fin S → ℝ)
    (G : Matrix (Fin S) (Fin M) ℂ) (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M)
    (φ : ParamSpace S) (k : Fin K) :
    extractReceiverBlock (irsChannelVec A G h_r h_d φ) k =
      irsDownlinkChannel A G h_r h_d φ k := by
  rw [irsChannelVec_def, extractReceiverBlock_stackReceiverBlocks]

/-- Physical EM varactor-capacitance IRS channel `G^H Diag(θ_elem(c_var)) h_{r,k} + h_{d,k}`. -/
noncomputable def physicalIrsChannel {S M K : ℕ} (θ_elem : ℝ → ℂ) (G : Matrix (Fin S) (Fin M) ℂ)
    (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M) (c_var : ParamSpace S)
    (k : Fin K) : SignalSpace M :=
  WithLp.toLp 2 <| Matrix.mulVec G.conjTranspose
    (Matrix.mulVec (Matrix.diagonal fun s : Fin S ↦ θ_elem (c_var s)) (h_r k).ofLp) + (h_d k).ofLp
/-- Unfolding identity for `physicalIrsChannel`. -/
theorem physicalIrsChannel_def {S M K : ℕ} (θ_elem : ℝ → ℂ) (G : Matrix (Fin S) (Fin M) ℂ)
    (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M) (c_var : ParamSpace S)
    (k : Fin K) :
    physicalIrsChannel θ_elem G h_r h_d c_var k = WithLp.toLp 2 (Matrix.mulVec G.conjTranspose
      (Matrix.mulVec (Matrix.diagonal fun s : Fin S ↦ θ_elem (c_var s)) (h_r k).ofLp) +
      (h_d k).ofLp) := by rw [physicalIrsChannel]
/-- Stacked `SignalSpace (M * K)` physical varactor-capacitance IRS channel vector. -/
noncomputable def physicalIrsChannelVec {S M K : ℕ} (θ_elem : ℝ → ℂ)
    (G : Matrix (Fin S) (Fin M) ℂ) (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M)
    (c_var : ParamSpace S) : SignalSpace (M * K) :=
  stackReceiverBlocks (physicalIrsChannel θ_elem G h_r h_d c_var)
/-- Unfolding identity for `physicalIrsChannelVec`. -/
theorem physicalIrsChannelVec_def {S M K : ℕ} (θ_elem : ℝ → ℂ) (G : Matrix (Fin S) (Fin M) ℂ)
    (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M) (c_var : ParamSpace S) :
    physicalIrsChannelVec θ_elem G h_r h_d c_var =
      stackReceiverBlocks (physicalIrsChannel θ_elem G h_r h_d c_var) := by
  rw [physicalIrsChannelVec]
/-- Extracting receiver block `k` from `physicalIrsChannelVec` recovers `physicalIrsChannel`. -/
@[simp] theorem extractReceiverBlock_physicalIrsChannelVec {S M K : ℕ} (θ_elem : ℝ → ℂ)
    (G : Matrix (Fin S) (Fin M) ℂ) (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M)
    (c_var : ParamSpace S) (k : Fin K) :
    extractReceiverBlock (physicalIrsChannelVec θ_elem G h_r h_d c_var) k =
      physicalIrsChannel θ_elem G h_r h_d c_var k := by
  rw [physicalIrsChannelVec_def, extractReceiverBlock_stackReceiverBlocks]

/-- Per-element cascaded non-LoS vector with `(m, k)`-entry `star (G s m) * h_r k s`. -/
noncomputable def irsCascadeVec {S M K : ℕ} (G : Matrix (Fin S) (Fin M) ℂ)
    (h_r : Fin K → SignalSpace S) (s : Fin S) : SignalSpace (M * K) :=
  stackReceiverBlocks fun k ↦ WithLp.toLp 2 fun m : Fin M ↦ star (G s m) * h_r k s
/-- Unfolding identity for `irsCascadeVec`. -/
theorem irsCascadeVec_def {S M K : ℕ} (G : Matrix (Fin S) (Fin M) ℂ)
    (h_r : Fin K → SignalSpace S) (s : Fin S) :
    irsCascadeVec G h_r s =
      stackReceiverBlocks fun k ↦ WithLp.toLp 2 fun m : Fin M ↦ star (G s m) * h_r k s := by
  rw [irsCascadeVec]
/-- Coordinate evaluation of `irsCascadeVec`. -/
@[simp] theorem irsCascadeVec_apply {S M K : ℕ} (G : Matrix (Fin S) (Fin M) ℂ)
    (h_r : Fin K → SignalSpace S) (s : Fin S) (idx : Fin (M * K)) :
    irsCascadeVec G h_r s idx =
      star (G s (finProdFinEquiv.symm idx).1) * h_r (finProdFinEquiv.symm idx).2 s := by
  rw [irsCascadeVec, stackReceiverBlocks_apply]

private noncomputable def elemIrsVec {S M K : ℕ} (ψ : Fin S → ℝ → ℂ)
    (G : Matrix (Fin S) (Fin M) ℂ) (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M)
    (θ : ParamSpace S) : SignalSpace (M * K) :=
  (∑ s : Fin S, ψ s (θ s) • irsCascadeVec G h_r s) + stackReceiverBlocks h_d
private lemma sum_apply_signalSpace {N : ℕ} {ι : Type*} (t : Finset ι)
    (f : ι → SignalSpace N) (idx : Fin N) : (∑ i ∈ t, f i) idx = ∑ i ∈ t, f i idx := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]
private lemma elemIrsVec_eq_stack {S M K : ℕ} (ψ : Fin S → ℝ → ℂ) (G : Matrix (Fin S) (Fin M) ℂ)
    (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M) (θ : ParamSpace S) :
    stackReceiverBlocks (fun k ↦ WithLp.toLp 2 (Matrix.mulVec G.conjTranspose
      (Matrix.mulVec (Matrix.diagonal fun s : Fin S ↦ ψ s (θ s)) (h_r k).ofLp) +
      (h_d k).ofLp)) = elemIrsVec ψ G h_r h_d θ := by
  ext idx
  rw [stackReceiverBlocks_apply, elemIrsVec, PiLp.add_apply, sum_apply_signalSpace,
    stackReceiverBlocks_apply]
  set p := finProdFinEquiv.symm idx
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, PiLp.smul_apply, smul_eq_mul, irsCascadeVec_apply]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hdiag : (∑ s' : Fin S, (if s = s' then ψ s (θ s) else 0) * (h_r p.2).ofLp s') =
      ψ s (θ s) * h_r p.2 s := by
    rw [Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [Ne.symm hs'])
      (fun hs ↦ absurd (Finset.mem_univ s) hs)]; simp
  rw [hdiag]; ring
private lemma physicalIrsChannelVec_eq_elemIrsVec {S M K : ℕ} (θ_elem : ℝ → ℂ)
    (G : Matrix (Fin S) (Fin M) ℂ) (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M) :
    physicalIrsChannelVec θ_elem G h_r h_d = elemIrsVec (fun _ ↦ θ_elem) G h_r h_d := by
  ext θ idx; simpa [physicalIrsChannelVec_def, physicalIrsChannel_def] using
    congrArg (fun v : SignalSpace (M * K) ↦ v idx)
      (elemIrsVec_eq_stack (fun _ ↦ θ_elem) G h_r h_d θ)
private lemma irsChannelVec_eq_elemIrsVec {S M K : ℕ} (A : Fin S → ℝ)
    (G : Matrix (Fin S) (Fin M) ℂ) (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M) :
    irsChannelVec A G h_r h_d =
      elemIrsVec (fun s t ↦ (A s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) G h_r h_d := by
  ext φ idx; simpa [irsChannelVec_def, irsDownlinkChannel_def, irsReflectionVec_def] using
    congrArg (fun v : SignalSpace (M * K) ↦ v idx)
      (elemIrsVec_eq_stack (fun s t ↦ (A s : ℂ) * Complex.exp (Complex.I * (t : ℂ))) G h_r h_d φ)
private noncomputable def paramCoordCLM {S : ℕ} (s : Fin S) : ParamSpace S →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) s).comp
    (EuclideanSpace.equiv (Fin S) ℝ).toContinuousLinearMap
private noncomputable def smulVecCLM {N : ℕ} (w : SignalSpace N) : ℂ →L[ℝ] SignalSpace N :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight w).restrictScalars ℝ
private noncomputable def extractBlockCLM {M K : ℕ} (k : Fin K) :
    SignalSpace (M * K) →L[ℝ] SignalSpace M :=
  ((EuclideanSpace.equiv (Fin M) ℂ).symm.toContinuousLinearMap.restrictScalars ℝ).comp
    (ContinuousLinearMap.pi fun m : Fin M ↦
      ((ContinuousLinearMap.proj (R := ℂ) (finProdFinEquiv (m, k))).comp
        (EuclideanSpace.equiv (Fin (M * K)) ℂ).toContinuousLinearMap).restrictScalars ℝ)
private lemma contDiff_elemIrsVec {S M K : ℕ} {ψ : Fin S → ℝ → ℂ} (hψ : ∀ s, ContDiff ℝ 2 (ψ s))
    (G : Matrix (Fin S) (Fin M) ℂ) (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M) :
    ContDiff ℝ 2 (elemIrsVec ψ G h_r h_d) := by
  unfold elemIrsVec
  exact (ContDiff.sum fun s _ ↦ (smulVecCLM (irsCascadeVec G h_r s)).contDiff.comp
    ((hψ s).comp (paramCoordCLM s).contDiff)).add contDiff_const
private lemma hasFDerivAt_elemIrsVec {S M K : ℕ} {ψ : Fin S → ℝ → ℂ}
    (hψ : ∀ s, Differentiable ℝ (ψ s)) (G : Matrix (Fin S) (Fin M) ℂ)
    (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M) (θ : ParamSpace S) :
    HasFDerivAt (elemIrsVec ψ G h_r h_d)
      (∑ s : Fin S, (paramCoordCLM s).smulRight
        (deriv (ψ s) (θ s) • irsCascadeVec G h_r s)) θ := by
  unfold elemIrsVec
  have hsum : HasFDerivAt
      (fun θ' : ParamSpace S ↦ ∑ s : Fin S, ψ s (θ' s) • irsCascadeVec G h_r s)
      (∑ s : Fin S, (paramCoordCLM s).smulRight
        (deriv (ψ s) (θ s) • irsCascadeVec G h_r s)) θ := by
    refine HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin S))) fun s _ ↦ ?_
    have h1 := ((hψ s (θ s)).hasDerivAt.hasFDerivAt).comp θ (paramCoordCLM s).hasFDerivAt
    refine ((smulVecCLM (irsCascadeVec G h_r s)).hasFDerivAt.comp θ h1).congr_fderiv ?_
    ext v idx; simp [paramCoordCLM, smulVecCLM, Complex.real_smul, mul_assoc]
  simpa using hsum.fun_add (hasFDerivAt_const (stackReceiverBlocks h_d) θ)
private lemma coord_lip_of_deriv_le {S : ℕ} {g : ℝ → ℂ} {M : ℝ}
    (hg : Differentiable ℝ g) (hM_nn : 0 ≤ M) (hM : ∀ t, ‖deriv g t‖ ≤ M)
    (s : Fin S) (θ₁ θ₂ : ParamSpace S) : ‖g (θ₁ s) - g (θ₂ s)‖ ≤ M * ‖θ₁ - θ₂‖ := by
  have hlip : LipschitzWith (Real.toNNReal M) g :=
    lipschitzWith_of_nnNorm_deriv_le hg fun t ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM_nn]; exact hM t
  have hd := hlip.dist_le_mul (θ₁ s) (θ₂ s)
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hM_nn] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (θ₁ - θ₂) s) hM_nn)
private lemma elemIrsVec_regularity {S M K : ℕ} {ψ : Fin S → ℝ → ℂ} {M₀ M₁ M₂ : Fin S → ℝ}
    (hψ_cd : ∀ s, ContDiff ℝ 2 (ψ s))
    (hM₀_nn : ∀ s, 0 ≤ M₀ s) (hM₀ : ∀ s t, ‖ψ s t‖ ≤ M₀ s)
    (hM₁_nn : ∀ s, 0 ≤ M₁ s) (hM₁ : ∀ s t, ‖deriv (ψ s) t‖ ≤ M₁ s)
    (hM₂_nn : ∀ s, 0 ≤ M₂ s) (hM₂ : ∀ s t, ‖deriv (deriv (ψ s)) t‖ ≤ M₂ s)
    (G : Matrix (Fin S) (Fin M) ℂ) (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M) :
    let B_H := (∑ s : Fin S, M₀ s * ‖irsCascadeVec G h_r s‖) + ‖stackReceiverBlocks h_d‖
    let L_H0 := ∑ s : Fin S, M₁ s * ‖irsCascadeVec G h_r s‖
    let L_H1 := ∑ s : Fin S, M₂ s * ‖irsCascadeVec G h_r s‖
    0 ≤ B_H ∧ 0 ≤ L_H0 ∧ 0 ≤ L_H1 ∧
      (∀ θ : ParamSpace S, ‖elemIrsVec ψ G h_r h_d θ‖ ≤ B_H) ∧
      LipschitzWith (Real.toNNReal L_H0) (elemIrsVec ψ G h_r h_d) ∧
      LipschitzWith (Real.toNNReal L_H1) (fderiv ℝ (elemIrsVec ψ G h_r h_d)) := by
  intro B_H L_H0 L_H1
  have hB_nn : 0 ≤ B_H := add_nonneg
    (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hM₀_nn s) (norm_nonneg _)) (norm_nonneg _)
  have hL0_nn : 0 ≤ L_H0 := Finset.sum_nonneg fun s _ ↦ mul_nonneg (hM₁_nn s) (norm_nonneg _)
  have hL1_nn : 0 ≤ L_H1 := Finset.sum_nonneg fun s _ ↦ mul_nonneg (hM₂_nn s) (norm_nonneg _)
  have hψ_diff : ∀ s, Differentiable ℝ (ψ s) := fun s ↦ (hψ_cd s).differentiable (by decide)
  have hdψ_diff : ∀ s, Differentiable ℝ (deriv (ψ s)) := fun s ↦
    (((contDiff_succ_iff_deriv (n := (1 : ℕ))).1 (hψ_cd s)).2.2).differentiable (by decide)
  refine ⟨hB_nn, hL0_nn, hL1_nn, fun θ ↦ ?_, LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_,
    LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_⟩
  · refine (norm_add_le _ _).trans ((add_le_add (norm_sum_le _ _) le_rfl).trans
      (add_le_add (Finset.sum_le_sum fun s _ ↦ ?_) le_rfl))
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hM₀ s (θ s)) (norm_nonneg _)
  · rw [Real.coe_toNNReal _ hL0_nn, dist_eq_norm, dist_eq_norm]
    have hsub : elemIrsVec ψ G h_r h_d θ₁ - elemIrsVec ψ G h_r h_d θ₂ =
        ∑ s : Fin S, (ψ s (θ₁ s) - ψ s (θ₂ s)) • irsCascadeVec G h_r s := by
      simp only [elemIrsVec, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, sub_smul]
    rw [hsub]
    calc ‖∑ s : Fin S, (ψ s (θ₁ s) - ψ s (θ₂ s)) • irsCascadeVec G h_r s‖
        ≤ ∑ s : Fin S, (M₁ s * ‖θ₁ - θ₂‖) * ‖irsCascadeVec G h_r s‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ by
            rw [norm_smul]; exact mul_le_mul_of_nonneg_right
              (coord_lip_of_deriv_le (hψ_diff s) (hM₁_nn s) (hM₁ s) s θ₁ θ₂) (norm_nonneg _))
      _ = L_H0 * ‖θ₁ - θ₂‖ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Real.coe_toNNReal _ hL1_nn, dist_eq_norm, dist_eq_norm,
      (hasFDerivAt_elemIrsVec hψ_diff G h_r h_d θ₁).fderiv,
      (hasFDerivAt_elemIrsVec hψ_diff G h_r h_d θ₂).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL1_nn (norm_nonneg _)) fun v ↦ ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply]
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ s : Fin S, ((paramCoordCLM s v) • (deriv (ψ s) (θ₁ s) • irsCascadeVec G h_r s) -
            (paramCoordCLM s v) • (deriv (ψ s) (θ₂ s) • irsCascadeVec G h_r s))‖
        ≤ ∑ s : Fin S, ‖v‖ * ((M₂ s * ‖θ₁ - θ₂‖) * ‖irsCascadeVec G h_r s‖) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ by
            rw [← smul_sub, ← sub_smul, norm_smul, norm_smul]
            exact mul_le_mul (PiLp.norm_apply_le v s)
              (mul_le_mul_of_nonneg_right
                (coord_lip_of_deriv_le (hdψ_diff s) (hM₂_nn s) (hM₂ s) s θ₁ θ₂) (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg v))
      _ = L_H1 * ‖θ₁ - θ₂‖ * ‖v‖ := by
          rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `physicalIrsChannelVec` is `C^2` whenever `θ_elem` is `C^2`. -/
theorem contDiff_physicalIrsChannelVec {S M K : ℕ} {θ_elem : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ_elem)
    (G : Matrix (Fin S) (Fin M) ℂ) (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M) :
    ContDiff ℝ 2 (physicalIrsChannelVec θ_elem G h_r h_d) := by
  rw [physicalIrsChannelVec_eq_elemIrsVec]; exact contDiff_elemIrsVec (fun _ ↦ hθ) G h_r h_d
/-- Per-receiver `physicalIrsChannel` is `C^2` whenever `θ_elem` is `C^2`. -/
theorem contDiff_physicalIrsChannel {S M K : ℕ} {θ_elem : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ_elem)
    (G : Matrix (Fin S) (Fin M) ℂ) (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M)
    (k : Fin K) : ContDiff ℝ 2 (fun c_var ↦ physicalIrsChannel θ_elem G h_r h_d c_var k) := by
  have heq : (fun c_var ↦ physicalIrsChannel θ_elem G h_r h_d c_var k) =
      (extractBlockCLM k) ∘ (physicalIrsChannelVec θ_elem G h_r h_d) := by
    ext c_var m; simp [extractBlockCLM, ← extractReceiverBlock_physicalIrsChannelVec]
  rw [heq]; exact (extractBlockCLM k).contDiff.comp (contDiff_physicalIrsChannelVec hθ G h_r h_d)
/-- Bounded `C^2` element response `θ_elem` implies global boundedness and
`L_{H,0}, L_{H,1}`-Lipschitz regularity of `physicalIrsChannelVec` and its Fréchet derivative. -/
theorem physicalIrsChannelVec_regularity {S M K : ℕ} {θ_elem : ℝ → ℂ} {M₀ M₁ M₂ : ℝ}
    (hθ_cd : ContDiff ℝ 2 θ_elem) (hM₀_nn : 0 ≤ M₀) (hM₀ : ∀ c, ‖θ_elem c‖ ≤ M₀)
    (hM₁_nn : 0 ≤ M₁) (hM₁ : ∀ c, ‖deriv θ_elem c‖ ≤ M₁)
    (hM₂_nn : 0 ≤ M₂) (hM₂ : ∀ c, ‖deriv (deriv θ_elem) c‖ ≤ M₂)
    (G : Matrix (Fin S) (Fin M) ℂ) (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M) :
    let B_H := (∑ s : Fin S, M₀ * ‖irsCascadeVec G h_r s‖) + ‖stackReceiverBlocks h_d‖
    let L_H0 := ∑ s : Fin S, M₁ * ‖irsCascadeVec G h_r s‖
    let L_H1 := ∑ s : Fin S, M₂ * ‖irsCascadeVec G h_r s‖
    0 ≤ B_H ∧ 0 ≤ L_H0 ∧ 0 ≤ L_H1 ∧
      (∀ c_var : ParamSpace S, ‖physicalIrsChannelVec θ_elem G h_r h_d c_var‖ ≤ B_H) ∧
      LipschitzWith (Real.toNNReal L_H0) (physicalIrsChannelVec θ_elem G h_r h_d) ∧
      LipschitzWith (Real.toNNReal L_H1) (fderiv ℝ (physicalIrsChannelVec θ_elem G h_r h_d)) := by
  rw [physicalIrsChannelVec_eq_elemIrsVec]
  exact elemIrsVec_regularity (fun _ ↦ hθ_cd) (fun _ ↦ hM₀_nn) (fun _ ↦ hM₀)
    (fun _ ↦ hM₁_nn) (fun _ ↦ hM₁) (fun _ ↦ hM₂_nn) (fun _ ↦ hM₂) G h_r h_d

private lemma hasDerivAt_ampExp (a t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (a : ℂ) * Complex.exp (Complex.I * (x : ℂ)))
      ((a : ℂ) * Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
  exact (by ring : (a : ℂ) * (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) =
      (a : ℂ) * Complex.I * Complex.exp (Complex.I * (t : ℂ))) ▸
    (((Complex.hasDerivAt_exp _).comp t hlin).const_mul (a : ℂ))
private lemma hasDerivAt_ampExp_deriv (a t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (a : ℂ) * Complex.I * Complex.exp (Complex.I * (x : ℂ)))
      (-(a : ℂ) * Complex.exp (Complex.I * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
  have hv : ((a : ℂ) * Complex.I) * (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) =
      -(a : ℂ) * Complex.exp (Complex.I * (t : ℂ)) := by
    calc ((a : ℂ) * Complex.I) * (Complex.exp (Complex.I * (t : ℂ)) * Complex.I)
        = (a : ℂ) * Complex.exp (Complex.I * (t : ℂ)) * (Complex.I * Complex.I) := by ring
      _ = -(a : ℂ) * Complex.exp (Complex.I * (t : ℂ)) := by rw [Complex.I_mul_I]; ring
  exact hv ▸ (((Complex.hasDerivAt_exp _).comp t hlin).const_mul ((a : ℂ) * Complex.I))
private lemma contDiff_ampExp (a : ℝ) :
    ContDiff ℝ 2 (fun x : ℝ ↦ (a : ℂ) * Complex.exp (Complex.I * (x : ℂ))) :=
  contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
/-- `irsChannelVec` is globally `C^2` over `ℝ` for every amplitude profile `A : Fin S → ℝ`. -/
theorem contDiff_irsChannelVec {S M K : ℕ} (A : Fin S → ℝ) (G : Matrix (Fin S) (Fin M) ℂ)
    (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M) :
    ContDiff ℝ 2 (irsChannelVec A G h_r h_d) := by
  rw [irsChannelVec_eq_elemIrsVec]
  exact contDiff_elemIrsVec (fun s ↦ contDiff_ampExp (A s)) G h_r h_d
/-- Per-receiver `irsDownlinkChannel` is globally `C^2` over `ℝ`. -/
theorem contDiff_irsDownlinkChannel {S M K : ℕ} (A : Fin S → ℝ) (G : Matrix (Fin S) (Fin M) ℂ)
    (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M) (k : Fin K) :
    ContDiff ℝ 2 (fun φ ↦ irsDownlinkChannel A G h_r h_d φ k) := by
  have heq : (fun φ ↦ irsDownlinkChannel A G h_r h_d φ k) =
      (extractBlockCLM k) ∘ (irsChannelVec A G h_r h_d) := by
    ext φ m; simp [extractBlockCLM, ← extractReceiverBlock_irsChannelVec]
  rw [heq]; exact (extractBlockCLM k).contDiff.comp (contDiff_irsChannelVec A G h_r h_d)
/-- Global norm bound `B_H` and `L`-Lipschitz regularity of `irsChannelVec` and its Fréchet
derivative. -/
theorem irsChannelVec_regularity {S M K : ℕ} (A : Fin S → ℝ) (G : Matrix (Fin S) (Fin M) ℂ)
    (h_r : Fin K → SignalSpace S) (h_d : Fin K → SignalSpace M) :
    let B_H := (∑ s : Fin S, |A s| * ‖irsCascadeVec G h_r s‖) + ‖stackReceiverBlocks h_d‖
    let L := ∑ s : Fin S, |A s| * ‖irsCascadeVec G h_r s‖
    0 ≤ B_H ∧ 0 ≤ L ∧ (∀ φ : ParamSpace S, ‖irsChannelVec A G h_r h_d φ‖ ≤ B_H) ∧
      LipschitzWith (Real.toNNReal L) (irsChannelVec A G h_r h_d) ∧
      LipschitzWith (Real.toNNReal L) (fderiv ℝ (irsChannelVec A G h_r h_d)) := by
  intro B_H L
  have hd1 : ∀ s : Fin S, deriv (fun x : ℝ ↦ (A s : ℂ) * Complex.exp (Complex.I * (x : ℂ))) =
      fun x : ℝ ↦ (A s : ℂ) * Complex.I * Complex.exp (Complex.I * (x : ℂ)) :=
    fun s ↦ funext fun t ↦ (hasDerivAt_ampExp (A s) t).deriv
  have hd2 : ∀ s : Fin S,
      deriv (deriv (fun x : ℝ ↦ (A s : ℂ) * Complex.exp (Complex.I * (x : ℂ)))) =
        fun x : ℝ ↦ -(A s : ℂ) * Complex.exp (Complex.I * (x : ℂ)) := fun s ↦ by
    rw [hd1 s]; exact funext fun t ↦ (hasDerivAt_ampExp_deriv (A s) t).deriv
  have hreg := elemIrsVec_regularity (fun s ↦ contDiff_ampExp (A s)) (fun s ↦ abs_nonneg (A s))
    (fun s t ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal, mul_one])
    (fun s ↦ abs_nonneg (A s)) (fun s t ↦ by
      rw [hd1 s, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        mul_one, Complex.norm_exp_I_mul_ofReal, mul_one])
    (fun s ↦ abs_nonneg (A s)) (fun s t ↦ by
      rw [hd2 s, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_I_mul_ofReal, mul_one]) G h_r h_d
  rw [← irsChannelVec_eq_elemIrsVec] at hreg
  obtain ⟨hB, hL, _, hbd, hlip0, hlip1⟩ := hreg; exact ⟨hB, hL, hbd, hlip0, hlip1⟩
end IRSChannelModels

/-! ### 3. Single-Antenna Passive IRS Intended-Domain Witness (`S = 1, M = 1, K = 1`) -/

section IntendedDomainWitness

private lemma param1_norm_sq (θ : ParamSpace 1) : ‖θ‖ ^ 2 = (θ 0) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]
private lemma signal1_norm_sq (v : SignalSpace 1) : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]
private lemma signal1_norm (v : SignalSpace 1) : ‖v‖ = ‖v 0‖ := by
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_sq (norm_nonneg (v 0)), signal1_norm_sq]
private lemma isCompact_param1_interval {a b : ℝ} :
    IsCompact {θ : ParamSpace 1 | a ≤ θ 0 ∧ θ 0 ≤ b} := by
  have heq : {θ : ParamSpace 1 | a ≤ θ 0 ∧ θ 0 ≤ b} =
      (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) '' Set.Icc a b := by
    ext θ; refine ⟨fun h ↦ ⟨θ 0, h, by ext i; fin_cases i; simp⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩; simpa using ht
  rw [heq]; exact isCompact_Icc.image (continuous_id.smul continuous_const)
private lemma convex_param1_interval {a b : ℝ} :
    Convex ℝ {θ : ParamSpace 1 | a ≤ θ 0 ∧ θ 0 ≤ b} :=
  (convex_Icc a b).linear_preimage (paramCoordCLM 0).toLinearMap

/-- Single-antenna, single-receiver weighted sumrate utility (`M = 1, K = 1`, `α = 1`, `σ^2 = 1`).
-/
noncomputable def irsWitness_F : SignalSpace (1 * 1) → SignalSpace (1 * 1) → ℝ :=
  weightedSumrate (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)
/-- Transmit power ball `powerBall 1` (`P_tx = 1`) for the passive IRS witness. -/
def irsWitness_W_set : Set (SignalSpace (1 * 1)) := powerBall 1
/-- Compact convex phase-shift domain `[-π, π]` in `ParamSpace 1`. -/
def irsWitness_Θ : Set (ParamSpace 1) := {θ : ParamSpace 1 | -Real.pi ≤ θ 0 ∧ θ 0 ≤ Real.pi}
/-- Equiprobable two-state Rician environment measure on `Bool`. -/
noncomputable def irsWitness_P : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
/-- `irsWitness_P` is a genuine non-Dirac probability measure on `Bool`. -/
instance instIsProbabilityMeasureIrsWitnessP : IsProbabilityMeasure irsWitness_P where
  measure_univ := by
    simp only [irsWitness_P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
/-- LoS gain taking distinct values `3` (`true`) and `2` (`false`) across states of nature. -/
def irsWitness_losGain (b : Bool) : ℝ := if b then 3 else 2
/-- Passive unit-modulus single-antenna IRS channel `e^{j θ_0} + d(b)` across two Rician states. -/
noncomputable def irsWitness_H (θ : ParamSpace 1) (b : Bool) : SignalSpace (1 * 1) :=
  irsChannelVec (fun _ : Fin 1 ↦ 1) (Matrix.of fun _ _ ↦ 1)
    (fun _ : Fin 1 ↦ EuclideanSpace.single 0 1)
    (fun _ : Fin 1 ↦ EuclideanSpace.single 0 (irsWitness_losGain b : ℂ)) θ
/-- Positive weak-concavity modulus `ρtilde(b) = 3 / log 2 + 1` for `irsWitness_H`. -/
noncomputable def irsWitness_ρtilde (_ : Bool) : ℝ := 3 / Real.log 2 + 1

/-- Squared channel magnitude `‖irsWitness_H θ b 0‖² = (1 + d(b)²) + 2 d(b) cos(θ_0)`. -/
theorem irsWitness_H_norm_sq (θ : ParamSpace 1) (b : Bool) :
    ‖irsWitness_H θ b 0‖ ^ 2 =
      (1 + irsWitness_losGain b ^ 2) + 2 * irsWitness_losGain b * Real.cos (θ 0) := by
  have h0 : finProdFinEquiv.symm (0 : Fin (1 * 1)) = (0, 0) := by ext <;> simp
  have happ : irsWitness_H θ b 0 =
      Complex.exp (Complex.I * (θ 0 : ℂ)) + (irsWitness_losGain b : ℂ) := by
    simp [irsWitness_H, irsChannelVec_def, stackReceiverBlocks_apply, h0, irsDownlinkChannel_def,
      irsReflectionVec_apply]
  rw [happ, show Complex.I * (θ 0 : ℂ) = (θ 0 : ℂ) * Complex.I by ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  linear_combination Real.cos_sq_add_sin_sq (θ 0)

/-- Uniform positive channel gain lower bound `1 ≤ ‖irsWitness_H θ b 0‖²` across all phases and
Rician states. -/
theorem irsWitness_H_norm_sq_ge_one (θ : ParamSpace 1) (b : Bool) :
    1 ≤ ‖irsWitness_H θ b 0‖ ^ 2 := by
  rw [irsWitness_H_norm_sq]; have hcos := Real.neg_one_le_cos (θ 0)
  cases b <;> simp only [irsWitness_losGain, Bool.false_eq_true, ↓reduceIte] <;> linarith

/-- Explicit log-SINR representation `irsWitness_F W z = log₂(1 + ‖z 0‖² ‖W‖²)`. -/
theorem irsWitness_F_eq (W z : SignalSpace (1 * 1)) :
    irsWitness_F W z = Real.logb 2 (1 + ‖z 0‖ ^ 2 * ‖W‖ ^ 2) := by
  have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  have hf0 : finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) = 0 := by decide
  rw [irsWitness_F, weightedSumrate_apply, Fin.sum_univ_one, one_mul, receiverSINR_apply,
    herase, Finset.sum_empty, zero_add, div_one]; congr 2
  have hin : ⟪extractReceiverBlock z 0, extractReceiverBlock W 0⟫_ℂ =
      starRingEnd ℂ (z 0) * W 0 := by
    simp [PiLp.inner_apply, extractReceiverBlock_apply, hf0, mul_comm]
  rw [hin, norm_mul, RCLike.norm_conj, mul_pow, signal1_norm_sq W]

/-- On the passive IRS sumrate witness, `secondStageArgMax` is the entire non-singleton unit
circle `{W | ‖W‖ = 1}` at every `θ` and state `b`. -/
theorem irsWitness_secondStageArgMax_eq_sphere (θ : ParamSpace 1) (b : Bool) :
    secondStageArgMax irsWitness_F irsWitness_W_set irsWitness_H θ b =
      {W : SignalSpace (1 * 1) | ‖W‖ = 1} := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hz_pos : 0 < ‖irsWitness_H θ b 0‖ ^ 2 :=
    lt_of_lt_of_le one_pos (irsWitness_H_norm_sq_ge_one θ b)
  let W1 : SignalSpace (1 * 1) := EuclideanSpace.single 0 (1 : ℂ)
  have hW1_norm : ‖W1‖ = 1 := by simp [W1, EuclideanSpace.orthonormal_single.norm_eq_one]
  have hW1_mem : W1 ∈ irsWitness_W_set := by simp [irsWitness_W_set, mem_powerBall_iff, hW1_norm]
  ext W; rw [mem_secondStageArgMax_iff]
  constructor
  · rintro ⟨hW_mem, hW_max⟩; change ‖W‖ = 1
    have hW_le : ‖W‖ ≤ 1 := by simpa [irsWitness_W_set, mem_powerBall_iff] using hW_mem
    by_contra hne
    have hW_sq_lt : ‖W‖ ^ 2 < 1 := by nlinarith [norm_nonneg W, lt_of_le_of_ne hW_le hne]
    have hle := isMaxOn_iff.1 hW_max W1 hW1_mem
    rw [irsWitness_F_eq, irsWitness_F_eq, hW1_norm, Real.logb, Real.logb,
      div_le_div_iff_of_pos_right hlog2] at hle
    linarith [Real.log_lt_log (by positivity)
      (show 1 + ‖irsWitness_H θ b 0‖ ^ 2 * ‖W‖ ^ 2 < 1 + ‖irsWitness_H θ b 0‖ ^ 2 * 1 ^ 2
        by nlinarith)]
  · intro (hW_eq : ‖W‖ = 1)
    refine ⟨by simp [irsWitness_W_set, mem_powerBall_iff, hW_eq], isMaxOn_iff.2 fun W' hW' ↦ ?_⟩
    have hW'_sq : ‖W'‖ ^ 2 ≤ 1 := (mem_powerBall_iff_norm_sq_le zero_le_one).1 hW'
    rw [irsWitness_F_eq, irsWitness_F_eq, hW_eq, Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by nlinarith)) hlog2.le

/-- Closed-form second-stage optimal value on the passive IRS weighted-sumrate witness. -/
theorem irsWitness_secondStageVal_eq (θ : ParamSpace 1) (b : Bool) :
    secondStageVal irsWitness_F irsWitness_W_set irsWitness_H θ b =
      Real.logb 2 ((2 + irsWitness_losGain b ^ 2) +
        2 * irsWitness_losGain b * Real.cos (θ 0)) := by
  let W1 : SignalSpace (1 * 1) := EuclideanSpace.single 0 (1 : ℂ)
  have hW1_norm : ‖W1‖ = 1 := by simp [W1, EuclideanSpace.orthonormal_single.norm_eq_one]
  have hmem : W1 ∈ secondStageArgMax irsWitness_F irsWitness_W_set irsWitness_H θ b := by
    rw [irsWitness_secondStageArgMax_eq_sphere]; exact hW1_norm
  rw [← secondStageObj_eq_secondStageVal_of_mem hmem, irsWitness_F_eq, hW1_norm,
    irsWitness_H_norm_sq]; congr 1; ring

@[simp, grind =]
theorem irsWitness_W_set_def : irsWitness_W_set = powerBall 1 := by rw [irsWitness_W_set]

/-- Uniform upper bound `secondStageVal ≤ 5` across all phases and states on `irsWitness`. -/
theorem irsWitness_secondStageVal_le_five (θ : ParamSpace 1) (b : Bool) :
    secondStageVal irsWitness_F irsWitness_W_set irsWitness_H θ b ≤ 5 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [irsWitness_secondStageVal_eq, Real.logb, div_le_iff₀ hlog2]
  have harg_pos : 0 < (2 + irsWitness_losGain b ^ 2) +
      2 * irsWitness_losGain b * Real.cos (θ 0) := by
    have hcos := Real.neg_one_le_cos (θ 0)
    cases b <;> simp only [irsWitness_losGain, Bool.false_eq_true, ↓reduceIte] <;> linarith
  have harg_le : (2 + irsWitness_losGain b ^ 2) + 2 * irsWitness_losGain b * Real.cos (θ 0) ≤
      (2 : ℝ) ^ (5 : ℕ) := by
    have hcos := Real.cos_le_one (θ 0)
    cases b <;> simp only [irsWitness_losGain, Bool.false_eq_true, ↓reduceIte] <;> linarith
  refine (Real.log_le_log harg_pos harg_le).trans_eq ?_
  rw [Real.log_pow]; ring

private lemma irsWitness_weakConcave_state (b : Bool) :
    NonsmoothOptimization.IsWeaklyConcaveOn (irsWitness_ρtilde b) Set.univ
      (fun θ : ParamSpace 1 ↦ secondStageVal irsWitness_F irsWitness_W_set irsWitness_H θ b) := by
  set d : ℝ := irsWitness_losGain b
  have hd_ge : 2 ≤ d := by cases b <;> norm_num [d, irsWitness_losGain]
  have hd_le : d ≤ 3 := by cases b <;> norm_num [d, irsWitness_losGain]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let q : ℝ → ℝ := fun t ↦ (2 + d ^ 2) + 2 * d * Real.cos t
  have hq_ge : ∀ t : ℝ, 2 ≤ q t := fun t ↦ by dsimp [q]; nlinarith [Real.neg_one_le_cos t]
  let ρ : ℝ := irsWitness_ρtilde b
  let ψ1 : ℝ → ℝ := fun t ↦ -(Real.log (q t) / Real.log 2) + (ρ / 2) * t ^ 2
  let g1 : ℝ → ℝ := fun t ↦ (2 * d * Real.sin t) / (q t * Real.log 2) + ρ * t
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (-(2 * d * Real.sin t)) t := fun t ↦ by
    have h := (hasDerivAt_const t (2 + d ^ 2)).add ((Real.hasDerivAt_cos t).const_mul (2 * d))
    exact (by ring : (0 : ℝ) + 2 * d * (-Real.sin t) = -(2 * d * Real.sin t)) ▸ h
  have hψ1_deriv : ∀ t : ℝ, HasDerivAt ψ1 (g1 t) t := fun t ↦ by
    have hqt_pos : 0 < q t := lt_of_lt_of_le two_pos (hq_ge t)
    have hdiv := ((Real.hasDerivAt_log hqt_pos.ne').comp t (hq_deriv t)).div_const (Real.log 2)
    have hv : -((q t)⁻¹ * -(2 * d * Real.sin t) / Real.log 2) + (ρ / 2) * (2 * t ^ (2 - 1)) =
        g1 t := by dsimp [g1]; field_simp [hqt_pos.ne', hlog2.ne']
    exact hv ▸ (hdiv.neg.add ((hasDerivAt_pow 2 t).const_mul (ρ / 2)))
  have hg1_deriv : ∀ t : ℝ, HasDerivAt g1
      ((2 * d * Real.cos t * q t + (2 * d * Real.sin t) ^ 2) /
        (q t ^ 2 * Real.log 2) + ρ) t := fun t ↦ by
    have hqt_pos : 0 < q t := lt_of_lt_of_le two_pos (hq_ge t)
    have hquot := ((Real.hasDerivAt_sin t).const_mul (2 * d)).div
      ((hq_deriv t).mul_const (Real.log 2)) (mul_ne_zero hqt_pos.ne' hlog2.ne')
    have hv : (2 * d * Real.cos t * (q t * Real.log 2) -
          2 * d * Real.sin t * (-(2 * d * Real.sin t) * Real.log 2)) /
          (q t * Real.log 2) ^ 2 + ρ * 1 =
        (2 * d * Real.cos t * q t + (2 * d * Real.sin t) ^ 2) / (q t ^ 2 * Real.log 2) + ρ := by
      field_simp [hqt_pos.ne', hlog2.ne']; ring
    exact hv ▸ hquot.add ((hasDerivAt_id t).const_mul ρ)
  have hg1_mono : MonotoneOn (deriv ψ1) (interior (Set.univ : Set ℝ)) := by
    rw [show deriv ψ1 = g1 from funext fun t ↦ (hψ1_deriv t).deriv, interior_univ]
    refine monotoneOn_of_deriv_nonneg convex_univ
      (fun t _ ↦ (hg1_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg1_deriv t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hg1_deriv t).deriv]
    have hqt_ge : 2 ≤ q t := hq_ge t
    have hqt_pos : 0 < q t := lt_of_lt_of_le two_pos hqt_ge
    have hprod_nn : 0 ≤ (2 * d * q t) * (1 + Real.cos t) :=
      mul_nonneg (by nlinarith) (by linarith [Real.neg_one_le_cos t])
    have hnum_ge : -(2 * d * q t) ≤ 2 * d * Real.cos t * q t + (2 * d * Real.sin t) ^ 2 := by
      linarith [hprod_nn, sq_nonneg (2 * d * Real.sin t),
        show (2 * d * q t) * (1 + Real.cos t) = 2 * d * q t + 2 * d * Real.cos t * q t by ring]
    have h1 := div_le_div_of_nonneg_right hnum_ge (by positivity : 0 ≤ q t ^ 2 * Real.log 2)
    have h2 : -(3 / Real.log 2) ≤ (-(2 * d * q t)) / (q t ^ 2 * Real.log 2) := by
      rw [show (-(2 * d * q t)) / (q t ^ 2 * Real.log 2) = -(2 * d) / (q t * Real.log 2) by
          field_simp [hqt_pos.ne', hlog2.ne'],
        neg_div, neg_le_neg_iff, div_le_div_iff₀ (mul_pos hqt_pos hlog2) hlog2]; nlinarith
    dsimp [ρ, irsWitness_ρtilde]; linarith
  have hψ1_conv := hg1_mono.convexOn_of_deriv convex_univ
    (fun t _ ↦ (hψ1_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hψ1_deriv t).differentiableAt.differentiableWithinAt)
  rw [NonsmoothOptimization.isWeaklyConcaveOn_iff]
  have hfn_eq : (fun θ : ParamSpace 1 ↦
      -secondStageVal irsWitness_F irsWitness_W_set irsWitness_H θ b +
        (irsWitness_ρtilde b / 2) * ‖θ‖ ^ 2) = ψ1 ∘ (paramCoordCLM 0).toLinearMap := by
    ext θ; change -secondStageVal _ _ _ θ b + _ = ψ1 (θ 0)
    rw [irsWitness_secondStageVal_eq, Real.logb, param1_norm_sq]
  rw [hfn_eq]; simpa using hψ1_conv.comp_linearMap (paramCoordCLM 0).toLinearMap

/-- Joint satisfiability of `TwoStageAssumptions` for the single-antenna passive IRS
weighted-sumrate model on `U = Set.univ ⊇ irsWitness_Θ`. -/
theorem irsWitness_twoStageAssumptions :
    TwoStageAssumptions irsWitness_F irsWitness_W_set irsWitness_Θ Set.univ
      irsWitness_H irsWitness_P id 4 1 1 irsWitness_ρtilde := by
  have h0 : finProdFinEquiv.symm (0 : Fin (1 * 1)) = (0, 0) := by ext <;> simp
  have hcas_norm : ‖irsCascadeVec (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℂ))
      (fun _ : Fin 1 ↦ EuclideanSpace.single 0 (1 : ℂ)) 0‖ = 1 := by
    rw [signal1_norm]; simp [irsCascadeVec_apply, h0]
  have hhd_norm : ∀ b : Bool, ‖stackReceiverBlocks (fun _ : Fin 1 ↦
      (EuclideanSpace.single 0 (irsWitness_losGain b : ℂ) : SignalSpace 1))‖ ≤ 3 := fun b ↦ by
    rw [signal1_norm]; cases b <;> simp [stackReceiverBlocks_apply, h0, irsWitness_losGain]
    norm_num
  have hreg := fun b : Bool ↦ irsChannelVec_regularity
    (fun _ : Fin 1 ↦ (1 : ℝ)) (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℂ))
    (fun _ : Fin 1 ↦ EuclideanSpace.single 0 (1 : ℂ))
    (fun _ : Fin 1 ↦ EuclideanSpace.single 0 (irsWitness_losGain b : ℂ))
  have hL_eq : (∑ s : Fin 1, |(1 : ℝ)| * ‖irsCascadeVec (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℂ))
      (fun _ : Fin 1 ↦ EuclideanSpace.single 0 (1 : ℂ)) s‖) = 1 := by
    rw [Fin.sum_univ_one, abs_one, one_mul, hcas_norm]
  refine
    { hF_contDiff := contDiff_weightedSumrate _ (fun _ ↦ one_pos)
      hΘ_nonempty := ⟨0, by simp [irsWitness_Θ, Real.pi_nonneg]⟩
      hΘ_compact := isCompact_param1_interval, hΘ_convex := convex_param1_interval
      hΘ_subset := Set.subset_univ _, hU_open := isOpen_univ, hU_convex := convex_univ
      hW_nonempty := powerBall_nonempty 1, hW_compact := isCompact_powerBall 1
      hω_meas := measurable_id, hH_meas := fun _ ↦ measurable_of_countable _
      hH_bound := Eventually.of_forall fun b θ _ ↦ ?_
      hH_contDiff := Eventually.of_forall fun _ ↦ contDiff_irsChannelVec _ _ _ _
      hH_lip0 := Eventually.of_forall fun b ↦ by have hl := (hreg b).2.2.2.1; rwa [hL_eq] at hl
      hL_H0_nonneg := zero_le_one
      hH_lip1 := Eventually.of_forall fun b ↦ by have hl := (hreg b).2.2.2.2; rwa [hL_eq] at hl
      hL_H1_nonneg := zero_le_one
      hρtilde_pos := Eventually.of_forall fun _ ↦ by
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        dsimp [irsWitness_ρtilde]; positivity
      hρtilde_int := Integrable.of_finite
      h_weakConcave := Eventually.of_forall irsWitness_weakConcave_state }
  refine ((hreg b).2.2.1 θ).trans ?_; rw [hL_eq]; linarith [hhd_norm b]

private lemma integral_irsWitness_P (g : Bool → ℝ) :
    ∫ b, g b ∂irsWitness_P = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
  have hne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  have hint_b : ∀ b : Bool, Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun b ↦
    (Integrable.of_finite (μ := Measure.dirac b)).smul_measure hne
  rw [irsWitness_P, MeasureTheory.integral_add_measure (hint_b true) (hint_b false),
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    integral_dirac, integral_dirac]; norm_num

/-- Non-constancy of `firstStageObj` on `irsWitness_Θ`: constructive phase alignment at `0`
strictly outperforms destructive alignment at `π`. -/
theorem irsWitness_firstStageObj_strict_variation :
    (0 : ParamSpace 1) ∈ irsWitness_Θ ∧ EuclideanSpace.single 0 Real.pi ∈ irsWitness_Θ ∧
      firstStageObj irsWitness_F irsWitness_W_set irsWitness_H irsWitness_P id
        (EuclideanSpace.single 0 Real.pi) <
      firstStageObj irsWitness_F irsWitness_W_set irsWitness_H irsWitness_P id 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨by simp [irsWitness_Θ, Real.pi_nonneg],
    by simp [irsWitness_Θ, neg_le_self Real.pi_pos.le], ?_⟩
  rw [firstStageObj_def, firstStageObj_def, integral_irsWitness_P, integral_irsWitness_P]
  simp only [id_eq, irsWitness_secondStageVal_eq, PiLp.zero_apply, Real.cos_zero,
    PiLp.single_apply, ↓reduceIte, Real.cos_pi, irsWitness_losGain, Bool.false_eq_true, Real.logb]
  linarith [div_lt_div_of_pos_right (Real.log_lt_log (by norm_num)
      (show (2 + 3 ^ 2) + 2 * 3 * (-1 : ℝ) < (2 + 3 ^ 2) + 2 * 3 * (1 : ℝ) by norm_num)) hlog2,
    div_lt_div_of_pos_right (Real.log_lt_log (by norm_num)
      (show (2 + 2 ^ 2) + 2 * 2 * (-1 : ℝ) < (2 + 2 ^ 2) + 2 * 2 * (1 : ℝ) by norm_num)) hlog2]

/-- Weak concavity of `firstStageObj` and global gradient formula for `constrainedMoreauEnv` on the
single-antenna passive IRS weighted-sumrate model. -/
theorem irsWitness_moreauEnvelope_smooth :
    let f := firstStageObj irsWitness_F irsWitness_W_set irsWitness_H irsWitness_P id
    ∃ ρ : ℝ, 0 < ρ ∧ NonsmoothOptimization.IsWeaklyConcaveOn ρ irsWitness_Θ f ∧
      ∀ ⦃ρbar : ℝ⦄, ρ < ρbar → ∀ u : ParamSpace 1,
        constrainedProx irsWitness_Θ f ρbar u ∈ irsWitness_Θ ∧
        HasGradientAt (constrainedMoreauEnv irsWitness_Θ f ρbar)
          (ρbar • (u - constrainedProx irsWitness_Θ f ρbar u)) u := by
  intro f; have hA := irsWitness_twoStageAssumptions
  obtain ⟨hgrad, _, ⟨ρhat, _, hwcx⟩, hρ_builder⟩ := thm_gradient_firstStageObj hA
  obtain ⟨hρ_pos, hwcc⟩ := hρ_builder (fun _ ↦ ρhat) (integrable_const ρhat) hwcx
  have hf_cont : ContinuousOn f irsWitness_Θ := fun θ hθ ↦
    (hgrad θ hθ (fun _ _ ↦ EuclideanSpace.single 0 1) (Eventually.of_forall fun b ↦ by
      rw [irsWitness_secondStageArgMax_eq_sphere]
      simp [EuclideanSpace.orthonormal_single.norm_eq_one])).continuousAt.continuousWithinAt
  refine ⟨_, hρ_pos, hwcc, fun ρbar hρ_lt u ↦ ?_⟩; have hρbar_pos : 0 < ρbar := hρ_pos.trans hρ_lt
  exact ⟨constrainedProx_mem hA.hΘ_nonempty hA.hΘ_compact.isClosed hf_cont hwcc hρbar_pos hρ_lt u,
    hasGradientAt_constrainedMoreauEnv hA.hΘ_nonempty hA.hΘ_compact.isClosed hf_cont hwcc
      hρbar_pos hρ_lt u⟩
end IntendedDomainWitness

/-! ### 4. Multi-Antenna, Multi-Element Passive IRS Witness (`S = 2, M = 2, K = 1`) -/

section MultiAntennaIntendedDomainWitness

/-- Unit-vector orthogonal decomposition of the squared norm in `SignalSpace N`:
`‖W‖² = ‖⟪u, W⟫_ℂ‖² + ‖W - ⟪u, W⟫_ℂ • u‖²` whenever `‖u‖ = 1`. -/
theorem norm_sq_eq_inner_sq_add_norm_sub_proj_sq {N : ℕ} {u : SignalSpace N} (hu : ‖u‖ = 1)
    (W : SignalSpace N) :
    ‖W‖ ^ 2 = ‖⟪u, W⟫_ℂ‖ ^ 2 + ‖W - ⟪u, W⟫_ℂ • u‖ ^ 2 := by
  have horth : ⟪⟪u, W⟫_ℂ • u, W - ⟪u, W⟫_ℂ • u⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    norm_num
  have hsq := norm_add_sq (𝕜 := ℂ) (⟪u, W⟫_ℂ • u) (W - ⟪u, W⟫_ℂ • u)
  rwa [add_sub_cancel, horth, map_zero, mul_zero, add_zero, norm_smul, hu, mul_one] at hsq

/-- Orthogonal decomposition of `‖W - c • u‖²` along a unit vector `‖u‖ = 1` in `SignalSpace N`. -/
theorem norm_sub_smul_unit_sq {N : ℕ} {u : SignalSpace N} (hu : ‖u‖ = 1)
    (W : SignalSpace N) (c : ℂ) :
    ‖W - c • u‖ ^ 2 = ‖⟪u, W⟫_ℂ - c‖ ^ 2 + (‖W‖ ^ 2 - ‖⟪u, W⟫_ℂ‖ ^ 2) := by
  have horth : ⟪(⟪u, W⟫_ℂ - c) • u, W - ⟪u, W⟫_ℂ • u⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    norm_num
  have hsum : (⟪u, W⟫_ℂ - c) • u + (W - ⟪u, W⟫_ℂ • u) = W - c • u := by rw [sub_smul]; abel
  have hsq := norm_add_sq (𝕜 := ℂ) ((⟪u, W⟫_ℂ - c) • u) (W - ⟪u, W⟫_ℂ • u)
  rw [hsum, horth, map_zero, mul_zero, add_zero, norm_smul, hu, mul_one] at hsq
  linarith [norm_sq_eq_inner_sq_add_norm_sub_proj_sq hu W]

/-- Two-antenna, single-receiver weighted sumrate utility (`M = 2, K = 1`, `α = 1`, `σ^2 = 1`). -/
noncomputable def irsMultiWitness_F : SignalSpace (2 * 1) → SignalSpace (2 * 1) → ℝ :=
  weightedSumrate (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)

/-- Unfolding identity for `irsMultiWitness_F`. -/
theorem irsMultiWitness_F_def :
    irsMultiWitness_F = weightedSumrate (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) := by
  rw [irsMultiWitness_F]

/-- Unit transmit power ball `powerBall 1` in `SignalSpace (2 * 1)`. -/
def irsMultiWitness_W_set : Set (SignalSpace (2 * 1)) := powerBall 1

/-- Unfolding identity for `irsMultiWitness_W_set`. -/
@[simp, grind =]
theorem irsMultiWitness_W_set_def : irsMultiWitness_W_set = powerBall 1 := by
  rw [irsMultiWitness_W_set]

/-- Compact convex two-element phase-shift ball `Metric.closedBall 0 π` in `ParamSpace 2`. -/
noncomputable def irsMultiWitness_Θ : Set (ParamSpace 2) := Metric.closedBall 0 Real.pi

/-- Unfolding identity for `irsMultiWitness_Θ`. -/
@[simp, grind =]
theorem irsMultiWitness_Θ_def : irsMultiWitness_Θ = Metric.closedBall 0 Real.pi := by
  rw [irsMultiWitness_Θ]

/-- State-dependent two-antenna line-of-sight channel vector `(3, 2)` (`true`) or `(2, 3)`
(`false`) in `SignalSpace 2`. -/
noncomputable def irsMultiWitness_losVec (b : Bool) : SignalSpace 2 :=
  WithLp.toLp 2 fun m : Fin 2 ↦
    if m = 0 then (if b then (3 : ℂ) else 2) else (if b then (2 : ℂ) else 3)

/-- Unfolding identity for `irsMultiWitness_losVec`. -/
theorem irsMultiWitness_losVec_def (b : Bool) :
    irsMultiWitness_losVec b = WithLp.toLp 2 fun m : Fin 2 ↦
      if m = 0 then (if b then (3 : ℂ) else 2) else (if b then (2 : ℂ) else 3) := by
  rw [irsMultiWitness_losVec]

/-- Coordinate evaluation of `irsMultiWitness_losVec`. -/
@[simp]
theorem irsMultiWitness_losVec_apply (b : Bool) (m : Fin 2) :
    irsMultiWitness_losVec b m =
      if m = 0 then (if b then (3 : ℂ) else 2) else (if b then (2 : ℂ) else 3) := by
  rw [irsMultiWitness_losVec]

/-- Two-element, two-antenna passive IRS channel `(e^{j θ_0} + d_0(b), e^{j θ_1} + d_1(b))` with
identity BS-to-IRS matrix `G = 1` and all-ones IRS-to-receiver link. -/
noncomputable def irsMultiWitness_H (θ : ParamSpace 2) (b : Bool) : SignalSpace (2 * 1) :=
  irsChannelVec (fun _ : Fin 2 ↦ 1) (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (fun _ : Fin 1 ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ 1)
    (fun _ : Fin 1 ↦ irsMultiWitness_losVec b) θ

/-- Unfolding identity for `irsMultiWitness_H`. -/
theorem irsMultiWitness_H_def (θ : ParamSpace 2) (b : Bool) :
    irsMultiWitness_H θ b =
      irsChannelVec (fun _ : Fin 2 ↦ 1) (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (fun _ : Fin 1 ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ 1)
        (fun _ : Fin 1 ↦ irsMultiWitness_losVec b) θ := by
  rw [irsMultiWitness_H]

/-- Positive weak-concavity modulus `ρtilde(b) = 6 / log 2` for `irsMultiWitness_H`. -/
noncomputable def irsMultiWitness_ρtilde (_ : Bool) : ℝ := 6 / Real.log 2

/-- Unfolding identity for `irsMultiWitness_ρtilde`. -/
@[simp]
theorem irsMultiWitness_ρtilde_def (b : Bool) : irsMultiWitness_ρtilde b = 6 / Real.log 2 := by
  rw [irsMultiWitness_ρtilde]

/-- Explicit log-SINR representation `irsMultiWitness_F W z = log₂(1 + ‖⟪z, W⟫_ℂ‖²)` on
`SignalSpace (2 * 1)`. -/
theorem irsMultiWitness_F_eq (W z : SignalSpace (2 * 1)) :
    irsMultiWitness_F W z = Real.logb 2 (1 + ‖⟪z, W⟫_ℂ‖ ^ 2) := by
  have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  rw [irsMultiWitness_F, weightedSumrate_apply, Fin.sum_univ_one, one_mul, receiverSINR_apply,
    herase, Finset.sum_empty, zero_add, div_one]
  congr 3

private lemma signal21_norm_sq (v : SignalSpace (2 * 1)) :
    ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  have hf0 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)) = 0 := by decide
  have hf1 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)) = 1 := by decide
  rw [← sum_norm_extractReceiverBlock_sq v, Fin.sum_univ_one, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp [extractReceiverBlock_apply, hf0, hf1]

private lemma norm_exp_I_mul_add_real_sq (t d : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) + (d : ℂ)‖ ^ 2 = (1 + d ^ 2) + 2 * d * Real.cos t := by
  rw [show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  linear_combination Real.cos_sq_add_sin_sq t

/-- First antenna coordinate of `irsMultiWitness_H θ b`. -/
theorem irsMultiWitness_H_apply_zero (θ : ParamSpace 2) (b : Bool) :
    irsMultiWitness_H θ b 0 =
      Complex.exp (Complex.I * (θ 0 : ℂ)) + (if b then (3 : ℂ) else 2) := by
  have h0 : finProdFinEquiv.symm (0 : Fin (2 * 1)) = ((0 : Fin 2), (0 : Fin 1)) := by decide
  rw [irsMultiWitness_H, irsChannelVec_eq_elemIrsVec, elemIrsVec, PiLp.add_apply,
    sum_apply_signalSpace, Fin.sum_univ_two]
  simp only [PiLp.smul_apply, smul_eq_mul, irsCascadeVec_apply, stackReceiverBlocks_apply, h0,
    Matrix.one_apply, ↓reduceIte, Fin.isValue, one_ne_zero, mul_one, irsMultiWitness_losVec_apply]
  norm_num

/-- Second antenna coordinate of `irsMultiWitness_H θ b`. -/
theorem irsMultiWitness_H_apply_one (θ : ParamSpace 2) (b : Bool) :
    irsMultiWitness_H θ b 1 =
      Complex.exp (Complex.I * (θ 1 : ℂ)) + (if b then (2 : ℂ) else 3) := by
  have h1 : finProdFinEquiv.symm (1 : Fin (2 * 1)) = ((1 : Fin 2), (0 : Fin 1)) := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [irsMultiWitness_H, irsChannelVec_eq_elemIrsVec, elemIrsVec, PiLp.add_apply,
    sum_apply_signalSpace, Fin.sum_univ_two]
  simp only [PiLp.smul_apply, smul_eq_mul, irsCascadeVec_apply, stackReceiverBlocks_apply, h1,
    Matrix.one_apply, ↓reduceIte, Fin.isValue, zero_ne_one, h10, mul_one,
    irsMultiWitness_losVec_apply]
  norm_num

/-- Closed-form squared Euclidean norm of `irsMultiWitness_H θ b`. -/
theorem irsMultiWitness_H_norm_sq (θ : ParamSpace 2) (b : Bool) :
    ‖irsMultiWitness_H θ b‖ ^ 2 =
      15 + 2 * (if b then (3 : ℝ) else 2) * Real.cos (θ 0) +
        2 * (if b then (2 : ℝ) else 3) * Real.cos (θ 1) := by
  rw [signal21_norm_sq, irsMultiWitness_H_apply_zero, irsMultiWitness_H_apply_one]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
  · simpa [show ((2 : ℝ) : ℂ) = 2 by norm_num, show ((3 : ℝ) : ℂ) = 3 by norm_num] using
      by linear_combination norm_exp_I_mul_add_real_sq (θ 0) 2 + norm_exp_I_mul_add_real_sq (θ 1) 3
  · simpa [show ((3 : ℝ) : ℂ) = 3 by norm_num, show ((2 : ℝ) : ℂ) = 2 by norm_num] using
      by linear_combination norm_exp_I_mul_add_real_sq (θ 0) 3 + norm_exp_I_mul_add_real_sq (θ 1) 2

/-- Tight uniform squared-norm bounds `5 ≤ ‖irsMultiWitness_H θ b‖² ≤ 25` (hence `2 ≤ · ≤ 32`). -/
theorem irsMultiWitness_H_norm_sq_bounds (θ : ParamSpace 2) (b : Bool) :
    5 ≤ ‖irsMultiWitness_H θ b‖ ^ 2 ∧ ‖irsMultiWitness_H θ b‖ ^ 2 ≤ 25 := by
  rw [irsMultiWitness_H_norm_sq]
  have hc0_lo := Real.neg_one_le_cos (θ 0)
  have hc0_hi := Real.cos_le_one (θ 0)
  have hc1_lo := Real.neg_one_le_cos (θ 1)
  have hc1_hi := Real.cos_le_one (θ 1)
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> constructor <;> linarith

/-- Uniform lower bound `2 ≤ ‖irsMultiWitness_H θ b‖²` across all phases and states. -/
theorem irsMultiWitness_H_norm_sq_ge_two (θ : ParamSpace 2) (b : Bool) :
    2 ≤ ‖irsMultiWitness_H θ b‖ ^ 2 := by
  linarith [(irsMultiWitness_H_norm_sq_bounds θ b).1]

/-- Strict positivity of `‖irsMultiWitness_H θ b‖` across all phases and states. -/
theorem irsMultiWitness_H_norm_pos (θ : ParamSpace 2) (b : Bool) :
    0 < ‖irsMultiWitness_H θ b‖ := by
  by_contra hle
  have h0 : ‖irsMultiWitness_H θ b‖ = 0 := le_antisymm (not_lt.1 hle) (norm_nonneg _)
  have hge := irsMultiWitness_H_norm_sq_ge_two θ b
  rw [h0] at hge; norm_num at hge

/-- Unit norm of the normalized channel direction `(‖h‖⁻¹ : ℂ) • h` for `irsMultiWitness_H`. -/
theorem norm_unit_irsMultiWitness_H (θ : ParamSpace 2) (b : Bool) :
    ‖(‖irsMultiWitness_H θ b‖⁻¹ : ℂ) • irsMultiWitness_H θ b‖ = 1 := by
  have hpos := irsMultiWitness_H_norm_pos θ b
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    inv_mul_cancel₀ hpos.ne']

/-- Factorization of `‖⟪irsMultiWitness_H θ b, W⟫_ℂ‖²` along the normalized channel direction. -/
theorem inner_irsMultiWitness_H_sq (θ : ParamSpace 2) (b : Bool) (W : SignalSpace (2 * 1)) :
    ‖⟪irsMultiWitness_H θ b, W⟫_ℂ‖ ^ 2 =
      ‖irsMultiWitness_H θ b‖ ^ 2 *
        ‖⟪(‖irsMultiWitness_H θ b‖⁻¹ : ℂ) • irsMultiWitness_H θ b, W⟫_ℂ‖ ^ 2 := by
  have hpos := irsMultiWitness_H_norm_pos θ b
  rw [inner_smul_left, norm_mul, map_inv₀, Complex.conj_ofReal, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hpos.le, mul_pow, inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 hpos.ne'), one_mul]

/-- Closed-form second-stage optimal value `log₂(1 + ‖irsMultiWitness_H θ b‖²)` on the
multi-antenna passive IRS weighted-sumrate model. -/
theorem irsMultiWitness_secondStageVal_eq (θ : ParamSpace 2) (b : Bool) :
    secondStageVal irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_H θ b =
      Real.logb 2 (1 + ‖irsMultiWitness_H θ b‖ ^ 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let u : SignalSpace (2 * 1) := (‖irsMultiWitness_H θ b‖⁻¹ : ℂ) • irsMultiWitness_H θ b
  have hu_norm : ‖u‖ = 1 := norm_unit_irsMultiWitness_H θ b
  have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
  have hu_mem : u ∈ irsMultiWitness_W_set := by
    simp [irsMultiWitness_W_set, mem_powerBall_iff, hu_norm]
  have hu_val : irsMultiWitness_F u (irsMultiWitness_H θ b) =
      Real.logb 2 (1 + ‖irsMultiWitness_H θ b‖ ^ 2) := by
    rw [irsMultiWitness_F_eq, inner_irsMultiWitness_H_sq]
    change Real.logb 2 (1 + ‖irsMultiWitness_H θ b‖ ^ 2 * ‖⟪u, u⟫_ℂ‖ ^ 2) = _
    rw [huu, norm_one, one_pow, mul_one]
  have hu_max : u ∈ secondStageArgMax irsMultiWitness_F irsMultiWitness_W_set
      irsMultiWitness_H θ b := by
    rw [mem_secondStageArgMax_iff]
    refine ⟨hu_mem, isMaxOn_iff.2 fun W hW ↦ ?_⟩
    have hW_sq : ‖W‖ ^ 2 ≤ 1 := (mem_powerBall_iff_norm_sq_le zero_le_one).1 hW
    have hin_le : ‖⟪u, W⟫_ℂ‖ ^ 2 ≤ 1 := by
      linarith [norm_sq_eq_inner_sq_add_norm_sub_proj_sq hu_norm W, sq_nonneg ‖W - ⟪u, W⟫_ℂ • u‖]
    rw [hu_val, irsMultiWitness_F_eq, inner_irsMultiWitness_H_sq, Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (by nlinarith [sq_nonneg ‖irsMultiWitness_H θ b‖])) hlog2.le
  rw [← secondStageObj_eq_secondStageVal_of_mem hu_max, hu_val]

/-- On the multi-antenna passive IRS model, `secondStageArgMax` is the matched-filter complex unit
circle `{c • (‖h‖⁻¹ • h) | ‖c‖ = 1}` along `h = irsMultiWitness_H θ b`. -/
theorem irsMultiWitness_secondStageArgMax_eq (θ : ParamSpace 2) (b : Bool) :
    secondStageArgMax irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_H θ b =
      {W : SignalSpace (2 * 1) |
        ∃ c : ℂ, ‖c‖ = 1 ∧ W = c • ((‖irsMultiWitness_H θ b‖⁻¹ : ℂ) • irsMultiWitness_H θ b)} := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hh_sq_pos : 0 < ‖irsMultiWitness_H θ b‖ ^ 2 :=
    lt_of_lt_of_le two_pos (irsMultiWitness_H_norm_sq_ge_two θ b)
  let u : SignalSpace (2 * 1) := (‖irsMultiWitness_H θ b‖⁻¹ : ℂ) • irsMultiWitness_H θ b
  have hu_norm : ‖u‖ = 1 := norm_unit_irsMultiWitness_H θ b
  have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
  have hu_mem : u ∈ irsMultiWitness_W_set := by
    simp [irsMultiWitness_W_set, mem_powerBall_iff, hu_norm]
  ext W; rw [mem_secondStageArgMax_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hW_mem, hW_max⟩
    have hW_sq : ‖W‖ ^ 2 ≤ 1 := (mem_powerBall_iff_norm_sq_le zero_le_one).1 hW_mem
    have horth := norm_sq_eq_inner_sq_add_norm_sub_proj_sq hu_norm W
    have hin_le : ‖⟪u, W⟫_ℂ‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖W - ⟪u, W⟫_ℂ • u‖]
    have hin_eq : ‖⟪u, W⟫_ℂ‖ ^ 2 = 1 := by
      by_contra hne
      have hin_lt : ‖⟪u, W⟫_ℂ‖ ^ 2 < 1 := lt_of_le_of_ne hin_le hne
      have hle := isMaxOn_iff.1 hW_max u hu_mem
      rw [irsMultiWitness_F_eq, irsMultiWitness_F_eq, inner_irsMultiWitness_H_sq,
        inner_irsMultiWitness_H_sq] at hle
      change Real.logb 2 (1 + ‖irsMultiWitness_H θ b‖ ^ 2 * ‖⟪u, u⟫_ℂ‖ ^ 2) ≤
        Real.logb 2 (1 + ‖irsMultiWitness_H θ b‖ ^ 2 * ‖⟪u, W⟫_ℂ‖ ^ 2) at hle
      rw [huu, norm_one, one_pow, mul_one, Real.logb, Real.logb,
        div_le_div_iff_of_pos_right hlog2] at hle
      linarith [Real.log_lt_log (by positivity)
        (show 1 + ‖irsMultiWitness_H θ b‖ ^ 2 * ‖⟪u, W⟫_ℂ‖ ^ 2 <
          1 + ‖irsMultiWitness_H θ b‖ ^ 2 by nlinarith)]
    have hperp_zero : ‖W - ⟪u, W⟫_ℂ • u‖ = 0 := by
      nlinarith [sq_nonneg ‖W - ⟪u, W⟫_ℂ • u‖, norm_nonneg (W - ⟪u, W⟫_ℂ • u)]
    exact ⟨⟪u, W⟫_ℂ, by nlinarith [norm_nonneg ⟪u, W⟫_ℂ], sub_eq_zero.1 (norm_eq_zero.1 hperp_zero)⟩
  · rintro ⟨c, hc_norm, rfl⟩
    have hcW_mem : c • u ∈ irsMultiWitness_W_set := by
      rw [irsMultiWitness_W_set_def, mem_powerBall_iff, Real.sqrt_one, norm_smul, hc_norm, hu_norm,
        mul_one]
    refine ⟨hcW_mem, isMaxOn_iff.2 fun W' hW' ↦ ?_⟩
    have hW'_sq : ‖W'‖ ^ 2 ≤ 1 := (mem_powerBall_iff_norm_sq_le zero_le_one).1 hW'
    have hin_le : ‖⟪u, W'⟫_ℂ‖ ^ 2 ≤ 1 := by
      linarith [norm_sq_eq_inner_sq_add_norm_sub_proj_sq hu_norm W',
        sq_nonneg ‖W' - ⟪u, W'⟫_ℂ • u‖]
    rw [irsMultiWitness_F_eq, irsMultiWitness_F_eq, inner_irsMultiWitness_H_sq,
      inner_irsMultiWitness_H_sq]
    change Real.logb 2 (1 + ‖irsMultiWitness_H θ b‖ ^ 2 * ‖⟪u, W'⟫_ℂ‖ ^ 2) ≤
      Real.logb 2 (1 + ‖irsMultiWitness_H θ b‖ ^ 2 * ‖⟪u, c • u⟫_ℂ‖ ^ 2)
    have hcu : ‖⟪u, c • u⟫_ℂ‖ ^ 2 = 1 := by
      rw [inner_smul_right, huu, mul_one, hc_norm, one_pow]
    rw [hcu, mul_one (‖irsMultiWitness_H θ b‖ ^ 2), Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by nlinarith)) hlog2.le

/-- Uniform upper bound `secondStageVal ≤ 6` across all phases and states on `irsMultiWitness`. -/
theorem irsMultiWitness_secondStageVal_le_six (θ : ParamSpace 2) (b : Bool) :
    secondStageVal irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_H θ b ≤ 6 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbds := irsMultiWitness_H_norm_sq_bounds θ b
  rw [irsMultiWitness_secondStageVal_eq, Real.logb, div_le_iff₀ hlog2]
  have hle : 1 + ‖irsMultiWitness_H θ b‖ ^ 2 ≤ (2 : ℝ) ^ (6 : ℕ) := by norm_num; linarith [hbds.2]
  refine (Real.log_le_log (by linarith [hbds.1]) hle).trans_eq ?_
  rw [Real.log_pow]; ring

/-- Genuine state dependence of `secondStageArgMax` on `irsMultiWitness`: at `θ = 0`, the optimal
precoder circles in Rician states `true` and `false` are disjoint. -/
theorem irsMultiWitness_secondStageArgMax_disjoint_state :
    Disjoint (secondStageArgMax irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_H 0 true)
      (secondStageArgMax irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_H 0 false) := by
  rw [Set.disjoint_left]
  intro W hW1 hW2
  rw [irsMultiWitness_secondStageArgMax_eq, Set.mem_ofPred_eq] at hW1 hW2
  obtain ⟨c₁, hc₁, hW1_eq⟩ := hW1
  obtain ⟨c₂, _, hW2_eq⟩ := hW2
  have hn1 : (‖irsMultiWitness_H 0 true‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (irsMultiWitness_H_norm_pos 0 true).ne'
  have hc1_ne : c₁ ≠ 0 := fun h0 ↦ by simp [h0] at hc₁
  set α₁ : ℂ := c₁ * (‖irsMultiWitness_H 0 true‖⁻¹ : ℂ)
  set α₂ : ℂ := c₂ * (‖irsMultiWitness_H 0 false‖⁻¹ : ℂ)
  have hα₁_ne : α₁ ≠ 0 := mul_ne_zero hc1_ne (inv_ne_zero hn1)
  have heq0 : α₁ * irsMultiWitness_H 0 true 0 = α₂ * irsMultiWitness_H 0 false 0 := by
    simpa [α₁, α₂, smul_smul] using
      congrArg (fun v : SignalSpace (2 * 1) ↦ v 0) (hW1_eq.symm.trans hW2_eq)
  have heq1 : α₁ * irsMultiWitness_H 0 true 1 = α₂ * irsMultiWitness_H 0 false 1 := by
    simpa [α₁, α₂, smul_smul] using
      congrArg (fun v : SignalSpace (2 * 1) ↦ v 1) (hW1_eq.symm.trans hW2_eq)
  rw [irsMultiWitness_H_apply_zero, irsMultiWitness_H_apply_zero] at heq0
  rw [irsMultiWitness_H_apply_one, irsMultiWitness_H_apply_one] at heq1
  simp only [PiLp.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ↓reduceIte,
    Bool.false_eq_true] at heq0 heq1
  norm_num at heq0 heq1
  have h7 : α₁ * 7 = 0 := by linear_combination 4 * heq0 - 3 * heq1
  exact absurd (mul_eq_zero.1 h7 |>.resolve_right (by norm_num)) hα₁_ne

/-- Genuine phase dependence of `secondStageArgMax` on `irsMultiWitness`: in state `true`, the
optimal precoder circles at `θ = 0` and `θ = (π, 0)` are disjoint. -/
theorem irsMultiWitness_secondStageArgMax_disjoint_phase :
    Disjoint (secondStageArgMax irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_H 0 true)
      (secondStageArgMax irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_H
        (EuclideanSpace.single 0 Real.pi) true) := by
  rw [Set.disjoint_left]
  intro W hW1 hW2
  rw [irsMultiWitness_secondStageArgMax_eq, Set.mem_ofPred_eq] at hW1 hW2
  obtain ⟨c₁, hc₁, hW1_eq⟩ := hW1
  obtain ⟨c₂, _, hW2_eq⟩ := hW2
  have hn1 : (‖irsMultiWitness_H 0 true‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (irsMultiWitness_H_norm_pos 0 true).ne'
  have hc1_ne : c₁ ≠ 0 := fun h0 ↦ by simp [h0] at hc₁
  set α₁ : ℂ := c₁ * (‖irsMultiWitness_H 0 true‖⁻¹ : ℂ)
  set α₂ : ℂ := c₂ * (‖irsMultiWitness_H (EuclideanSpace.single 0 Real.pi) true‖⁻¹ : ℂ)
  have hα₁_ne : α₁ ≠ 0 := mul_ne_zero hc1_ne (inv_ne_zero hn1)
  have heq0 : α₁ * irsMultiWitness_H 0 true 0 =
      α₂ * irsMultiWitness_H (EuclideanSpace.single 0 Real.pi) true 0 := by
    simpa [α₁, α₂, smul_smul] using
      congrArg (fun v : SignalSpace (2 * 1) ↦ v 0) (hW1_eq.symm.trans hW2_eq)
  have heq1 : α₁ * irsMultiWitness_H 0 true 1 =
      α₂ * irsMultiWitness_H (EuclideanSpace.single 0 Real.pi) true 1 := by
    simpa [α₁, α₂, smul_smul] using
      congrArg (fun v : SignalSpace (2 * 1) ↦ v 1) (hW1_eq.symm.trans hW2_eq)
  rw [irsMultiWitness_H_apply_zero, irsMultiWitness_H_apply_zero] at heq0
  rw [irsMultiWitness_H_apply_one, irsMultiWitness_H_apply_one] at heq1
  have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have hs0 : (EuclideanSpace.single (0 : Fin 2) Real.pi) 0 = Real.pi := by simp
  have hs1 : (EuclideanSpace.single (0 : Fin 2) Real.pi) 1 = 0 := by simp
  rw [hs0, hexp_pi] at heq0
  rw [hs1] at heq1
  simp only [PiLp.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ↓reduceIte]
    at heq0 heq1
  norm_num at heq0 heq1
  rw [← heq1] at heq0
  have h2 : α₁ * 2 = 0 := by linear_combination heq0
  exact absurd (mul_eq_zero.1 h2 |>.resolve_right (by norm_num)) hα₁_ne

private lemma hasFDerivAt_param2_coord (i : Fin 2) (θ : ParamSpace 2) :
    HasFDerivAt (fun x : ParamSpace 2 ↦ x i)
      (InnerProductSpace.toDual ℝ (ParamSpace 2) (EuclideanSpace.single i 1)) θ := by
  have heq : (fun x : ParamSpace 2 ↦ x i) =
      InnerProductSpace.toDual ℝ (ParamSpace 2) (EuclideanSpace.single i (1 : ℝ)) := by
    ext x; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (ParamSpace 2) (EuclideanSpace.single i 1)).hasFDerivAt

private lemma irsMultiWitness_weakConcave_state (b : Bool) :
    NonsmoothOptimization.IsWeaklyConcaveOn (irsMultiWitness_ρtilde b) Set.univ
      (fun θ : ParamSpace 2 ↦
        secondStageVal irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_H θ b) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set d₀ : ℝ := if b then 3 else 2
  set d₁ : ℝ := if b then 2 else 3
  have hd0_nn : 0 ≤ d₀ := by cases b <;> norm_num [d₀]
  have hd0_le : d₀ ≤ 3 := by cases b <;> norm_num [d₀]
  have hd1_nn : 0 ≤ d₁ := by cases b <;> norm_num [d₁]
  have hd1_le : d₁ ≤ 3 := by cases b <;> norm_num [d₁]
  let q : ParamSpace 2 → ℝ := fun θ ↦ 16 + 2 * d₀ * Real.cos (θ 0) + 2 * d₁ * Real.cos (θ 1)
  have hq_eq : ∀ θ : ParamSpace 2, 1 + ‖irsMultiWitness_H θ b‖ ^ 2 = q θ := fun θ ↦ by
    rw [irsMultiWitness_H_norm_sq]; dsimp [q, d₀, d₁]; ring
  have hq_ge : ∀ θ : ParamSpace 2, 6 ≤ q θ := fun θ ↦ by
    rw [← hq_eq θ]; linarith [(irsMultiWitness_H_norm_sq_bounds θ b).1]
  let e₀ : ParamSpace 2 := EuclideanSpace.single 0 1
  let e₁ : ParamSpace 2 := EuclideanSpace.single 1 1
  let g : ParamSpace 2 → ParamSpace 2 := fun θ ↦
    ((-2 * d₀ * Real.sin (θ 0)) / (q θ * Real.log 2)) • e₀ +
      ((-2 * d₁ * Real.sin (θ 1)) / (q θ * Real.log 2)) • e₁
  have hgrad : ∀ θ : ParamSpace 2,
      HasGradientAt (fun x ↦
        secondStageVal irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_H x b)
        (g θ) θ := fun θ ↦ by
    have hq_pos : 0 < q θ := by linarith [hq_ge θ]
    have hc0 : HasFDerivAt (fun x : ParamSpace 2 ↦ 2 * d₀ * Real.cos (x 0))
        ((-2 * d₀ * Real.sin (θ 0)) • InnerProductSpace.toDual ℝ (ParamSpace 2) e₀) θ := by
      have hcos := (Real.hasDerivAt_cos (θ 0)).comp_hasFDerivAt θ (hasFDerivAt_param2_coord 0 θ)
      have hsc : (2 * d₀) * (-Real.sin (θ 0)) = -2 * d₀ * Real.sin (θ 0) := by ring
      simpa [Pi.smul_def, Function.comp_def, smul_smul, hsc, e₀] using hcos.const_smul (2 * d₀)
    have hc1 : HasFDerivAt (fun x : ParamSpace 2 ↦ 2 * d₁ * Real.cos (x 1))
        ((-2 * d₁ * Real.sin (θ 1)) • InnerProductSpace.toDual ℝ (ParamSpace 2) e₁) θ := by
      have hcos := (Real.hasDerivAt_cos (θ 1)).comp_hasFDerivAt θ (hasFDerivAt_param2_coord 1 θ)
      have hsc : (2 * d₁) * (-Real.sin (θ 1)) = -2 * d₁ * Real.sin (θ 1) := by ring
      simpa [Pi.smul_def, Function.comp_def, smul_smul, hsc, e₁] using hcos.const_smul (2 * d₁)
    have hq_fd : HasFDerivAt q
        ((-2 * d₀ * Real.sin (θ 0)) • InnerProductSpace.toDual ℝ (ParamSpace 2) e₀ +
          (-2 * d₁ * Real.sin (θ 1)) • InnerProductSpace.toDual ℝ (ParamSpace 2) e₁) θ := by
      simpa [q, add_assoc] using ((hasFDerivAt_const (16 : ℝ) θ).fun_add hc0).fun_add hc1
    have hlog_d : HasDerivAt (fun y : ℝ ↦ Real.log y / Real.log 2)
        ((q θ * Real.log 2)⁻¹) (q θ) := by
      have hv : (q θ)⁻¹ / Real.log 2 = (q θ * Real.log 2)⁻¹ := by
        field_simp [hq_pos.ne', hlog2.ne']
      exact hv ▸ (Real.hasDerivAt_log hq_pos.ne').div_const (Real.log 2)
    have hv_eq : (fun x : ParamSpace 2 ↦
        secondStageVal irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_H x b) =
        fun x ↦ Real.log (q x) / Real.log 2 := by
      ext x; rw [irsMultiWitness_secondStageVal_eq, Real.logb, hq_eq x]
    rw [hv_eq, hasGradientAt_iff_hasFDerivAt]
    refine (HasDerivAt.comp_hasFDerivAt θ hlog_d hq_fd).congr_fderiv ?_
    ext v
    simp only [g, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have hq_lip : ∀ x y : ParamSpace 2, |q x - q y| ≤ 12 * ‖x - y‖ := fun x y ↦ by
    have hsub : q x - q y =
        2 * d₀ * (Real.cos (x 0) - Real.cos (y 0)) +
          2 * d₁ * (Real.cos (x 1) - Real.cos (y 1)) := by dsimp [q]; ring
    have hc0 : |2 * d₀ * (Real.cos (x 0) - Real.cos (y 0))| ≤ 6 * ‖x - y‖ := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * d₀)]
      have h2 : |x 0 - y 0| ≤ ‖x - y‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
      exact mul_le_mul (by linarith) ((Real.abs_cos_sub_cos_le _ _).trans h2) (abs_nonneg _)
        (by norm_num)
    have hc1 : |2 * d₁ * (Real.cos (x 1) - Real.cos (y 1))| ≤ 6 * ‖x - y‖ := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * d₁)]
      have h2 : |x 1 - y 1| ≤ ‖x - y‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
      exact mul_le_mul (by linarith) ((Real.abs_cos_sub_cos_le _ _).trans h2) (abs_nonneg _)
        (by norm_num)
    rw [hsub]; exact (abs_add_le _ _).trans (by linarith)
  have hcomp_lip : ∀ (i : Fin 2) (d : ℝ), 0 ≤ d → d ≤ 3 → ∀ x y : ParamSpace 2,
      |(-2 * d * Real.sin (x i)) / (q x * Real.log 2) -
          (-2 * d * Real.sin (y i)) / (q y * Real.log 2)| ≤
        (3 / Real.log 2) * ‖x - y‖ := fun i d hd_nn hd_le x y ↦ by
    have hqx : 6 ≤ q x := hq_ge x
    have hqy : 6 ≤ q y := hq_ge y
    have hqx_pos : 0 < q x := by linarith
    have hqy_pos : 0 < q y := by linarith
    set sx := -2 * d * Real.sin (x i)
    set sy := -2 * d * Real.sin (y i)
    have hsy_abs : |sy| ≤ 6 := by
      rw [show sy = -(2 * d) * Real.sin (y i) by dsimp [sy]; ring, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ 2 * d)]
      nlinarith [Real.abs_sin_le_one (y i), abs_nonneg (Real.sin (y i))]
    have hs_diff : |sx - sy| ≤ 6 * ‖x - y‖ := by
      have h2 : |x i - y i| ≤ ‖x - y‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
      rw [show sx - sy = -(2 * d) * (Real.sin (x i) - Real.sin (y i)) by dsimp [sx, sy]; ring,
        abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * d)]
      exact mul_le_mul (by linarith) ((Real.abs_sin_sub_sin_le _ _).trans h2) (abs_nonneg _)
        (by norm_num)
    have hsplit : sx / (q x * Real.log 2) - sy / (q y * Real.log 2) =
        ((sx - sy) / q x + sy * (q y - q x) / (q x * q y)) / Real.log 2 := by
      field_simp [hqx_pos.ne', hqy_pos.ne', hlog2.ne']; ring
    rw [hsplit, abs_div, abs_of_pos hlog2]
    have ht1 : |(sx - sy) / q x| ≤ ‖x - y‖ := by
      rw [abs_div, abs_of_pos hqx_pos, div_le_iff₀ hqx_pos]
      nlinarith [norm_nonneg (x - y)]
    have ht2 : |sy * (q y - q x) / (q x * q y)| ≤ 2 * ‖x - y‖ := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hqx_pos hqy_pos), abs_sub_comm (q y) (q x),
        div_le_iff₀ (mul_pos hqx_pos hqy_pos)]
      have hq36 : 36 ≤ q x * q y := by nlinarith
      have hprod : |sy| * |q x - q y| ≤ 6 * (12 * ‖x - y‖) :=
        mul_le_mul hsy_abs (hq_lip x y) (abs_nonneg _) (by positivity)
      nlinarith [norm_nonneg (x - y)]
    have hsum_le : |(sx - sy) / q x + sy * (q y - q x) / (q x * q y)| ≤ 3 * ‖x - y‖ :=
      (abs_add_le _ _).trans (by linarith)
    calc |(sx - sy) / q x + sy * (q y - q x) / (q x * q y)| / Real.log 2
        ≤ (3 * ‖x - y‖) / Real.log 2 := div_le_div_of_nonneg_right hsum_le hlog2.le
      _ = (3 / Real.log 2) * ‖x - y‖ := by ring
  have hlip : ∀ x y : ParamSpace 2, ‖g x - g y‖ ≤ irsMultiWitness_ρtilde b * ‖x - y‖ :=
      fun x y ↦ by
    have he0 : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.orthonormal_single.norm_eq_one]
    have he1 : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.orthonormal_single.norm_eq_one]
    have h0_lip := hcomp_lip 0 d₀ hd0_nn hd0_le x y
    have h1_lip := hcomp_lip 1 d₁ hd1_nn hd1_le x y
    have hsum6 : (3 / Real.log 2) * ‖x - y‖ + (3 / Real.log 2) * ‖x - y‖ =
        (6 / Real.log 2) * ‖x - y‖ := by ring
    have hdiff : g x - g y =
        ((-2 * d₀ * Real.sin (x 0)) / (q x * Real.log 2) -
          (-2 * d₀ * Real.sin (y 0)) / (q y * Real.log 2)) • e₀ +
        ((-2 * d₁ * Real.sin (x 1)) / (q x * Real.log 2) -
          (-2 * d₁ * Real.sin (y 1)) / (q y * Real.log 2)) • e₁ := by
      change _ • e₀ + _ • e₁ - (_ • e₀ + _ • e₁) = _; module
    rw [hdiff, irsMultiWitness_ρtilde_def]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, he0, he1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  exact NonsmoothOptimization.isWeaklyConcave_of_lipschitz_grad hgrad hlip

/-- Joint satisfiability of `TwoStageAssumptions` for the two-element, two-antenna passive IRS
weighted-sumrate model on `U = Set.univ ⊇ irsMultiWitness_Θ` with `B_H = 5`, `L_{H,0} = 2`,
`L_{H,1} = 2`, and `irsMultiWitness_ρtilde`. -/
theorem irsMultiWitness_twoStageAssumptions :
    TwoStageAssumptions irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_Θ Set.univ
      irsMultiWitness_H irsWitness_P id 5 2 2 irsMultiWitness_ρtilde := by
  have h0 : finProdFinEquiv.symm (0 : Fin (2 * 1)) = ((0 : Fin 2), (0 : Fin 1)) := by decide
  have h1 : finProdFinEquiv.symm (1 : Fin (2 * 1)) = ((1 : Fin 2), (0 : Fin 1)) := by decide
  let G : Matrix (Fin 2) (Fin 2) ℂ := 1
  let h_r : Fin 1 → SignalSpace 2 := fun _ ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ 1
  have hcas0 : ‖irsCascadeVec G h_r 0‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), signal21_norm_sq, irsCascadeVec_apply, irsCascadeVec_apply,
      h0, h1]
    simp [G, h_r]
  have hcas1 : ‖irsCascadeVec G h_r 1‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), signal21_norm_sq, irsCascadeVec_apply, irsCascadeVec_apply,
      h0, h1]
    simp [G, h_r]
  have hL_eq : (∑ s : Fin 2, |(1 : ℝ)| * ‖irsCascadeVec G h_r s‖) = 2 := by
    rw [Fin.sum_univ_two, abs_one, one_mul, one_mul, hcas0, hcas1]; norm_num
  have hreg := fun b : Bool ↦ irsChannelVec_regularity
    (fun _ : Fin 2 ↦ (1 : ℝ)) G h_r (fun _ : Fin 1 ↦ irsMultiWitness_losVec b)
  refine
    { hF_contDiff := contDiff_weightedSumrate _ (fun _ ↦ one_pos)
      hΘ_nonempty := ⟨0, by simp [irsMultiWitness_Θ, Real.pi_nonneg]⟩
      hΘ_compact := isCompact_closedBall 0 Real.pi
      hΘ_convex := convex_closedBall 0 Real.pi
      hΘ_subset := Set.subset_univ _
      hU_open := isOpen_univ
      hU_convex := convex_univ
      hW_nonempty := powerBall_nonempty 1
      hW_compact := isCompact_powerBall 1
      hω_meas := measurable_id
      hH_meas := fun _ ↦ measurable_of_countable _
      hH_bound := Eventually.of_forall fun b θ _ ↦ by
        dsimp only [id_eq]
        rw [← Real.sqrt_sq (norm_nonneg (irsMultiWitness_H θ b))]
        refine (Real.sqrt_le_sqrt (irsMultiWitness_H_norm_sq_bounds θ b).2).trans_eq ?_
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      hH_contDiff := Eventually.of_forall fun _ ↦ contDiff_irsChannelVec _ _ _ _
      hH_lip0 := Eventually.of_forall fun b ↦ by
        have hl := (hreg b).2.2.2.1; rwa [hL_eq] at hl
      hL_H0_nonneg := by norm_num
      hH_lip1 := Eventually.of_forall fun b ↦ by
        have hl := (hreg b).2.2.2.2; rwa [hL_eq] at hl
      hL_H1_nonneg := by norm_num
      hρtilde_pos := Eventually.of_forall fun _ ↦ by
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        rw [irsMultiWitness_ρtilde_def]; positivity
      hρtilde_int := Integrable.of_finite
      h_weakConcave := Eventually.of_forall irsMultiWitness_weakConcave_state }

end MultiAntennaIntendedDomainWitness

end Papers.arxiv_2410_24154
