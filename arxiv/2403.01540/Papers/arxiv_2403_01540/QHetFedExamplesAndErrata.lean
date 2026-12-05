/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Viktoria
   Fodor, "A Hierarchical Federated Learning Approach for the Internet of Things",
   arXiv:2403.01540 (v1), https://arxiv.org/abs/2403.01540. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_01540/README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2403_01540.HierLocalConvergence
public import Papers.arxiv_2403_01540.QHetFedComparison
public import Papers.arxiv_2403_01540.QHetFedConvergence
public import Papers.arxiv_2403_01540.QHetFedOptimization
public import Papers.arxiv_2403_01540.QHetFedProbability
public import Papers.arxiv_2403_01540.SystemAndAlgorithms

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2403_01540.HierLocalProbability
import Papers.arxiv_2403_01540.QHetFedCorollaries

/-!
# Joint Non-Degenerate Domain Witness and Formal Errata Disproofs for `arXiv:2403.01540v1`

Provides:
1. A concrete non-degenerate joint domain witness on `d = 2`, `C = 2`, `N = ![2, 2]` realizing
   `EuclideanSpace ℝ (Fin 2)`, without-replacement mini-batch stochastic gradients, `s = 4` QSGD
   quantization, `TauCeti.HasLipschitzGrad 1`, `TauCeti.IsPolyakLojasiewicz 1 0`, nonzero
   heterogeneity `G^2 = 1`, runtime models `compTime` and `commTimeDE`, candidate attainment
   `optJ_min_attained_at_candidate`, `QHetFed` Theorem 1 and Lemma 2, `Hier-Local-QSGD` Lemma 1,
   and strict error-increase positivity `0 < errorIncreaseRepaired`, all under standard Lean
   axioms.
2. Explicit Lean counterexamples and disproof theorems for every erratum documented in
   `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_01540

/-! ### Part 1: Joint non-degenerate domain witness (anti-vacuity) -/

section JointDomainWitness

/-- Sample space `Fin 2 × Bool` for the two-cluster, two-dimensional joint domain witness. -/
abbrev WitnessSample : Type := Fin 2 × Bool

/-- Balanced cluster-size vector `N = ![2, 2]` across `C = 2` clusters. -/
def witnessN : Fin 2 → ℕ := ![2, 2]

/-- Definitional expansion of `witnessN`. -/
theorem witnessN_def : witnessN = ![2, 2] := by rfl

/-- Pointwise evaluation of `witnessN`. -/
@[simp, grind =]
theorem witnessN_apply (l : Fin 2) : witnessN l = ![2, 2] l := by rfl

/-- Total device count for `witnessN` equals `4`. -/
@[simp, grind =]
theorem witness_totalDevices_eq : totalDevices witnessN = 4 := by
  rw [totalDevices_def, Fin.sum_univ_two]
  simp [witnessN_apply]

/-- Maximum cluster size for `witnessN` equals `2`. -/
@[simp, grind =]
theorem witness_maxClusterSize_eq : maxClusterSize witnessN = 2 := by
  apply le_antisymm
  · rw [maxClusterSize_def, show (2 : ℝ) = ((2 : ℝ≥0) : ℝ) by norm_num]
    exact NNReal.coe_le_coe.mpr (Finset.sup_le fun l _ ↦ by
      fin_cases l <;> simp [witnessN_apply])
  · simpa [witnessN_apply] using le_maxClusterSize witnessN 0

/-- Maximum inverse cluster size for `witnessN` equals `2⁻¹`. -/
@[simp, grind =]
theorem witness_maxInvClusterSize_eq : maxInvClusterSize witnessN = 2⁻¹ := by
  apply le_antisymm
  · rw [maxInvClusterSize_def, show (2⁻¹ : ℝ) = ((2⁻¹ : ℝ≥0) : ℝ) by norm_num]
    exact NNReal.coe_le_coe.mpr (Finset.sup_le fun l _ ↦ by
      fin_cases l <;> simp [witnessN_apply])
  · simpa [witnessN_apply] using inv_le_maxInvClusterSize witnessN 0

/-- Local dataset `D_n^l = {(l, false), (l, true)}` of size `2` on cluster `l`, device `n`. -/
def witnessDataset (l : Fin 2) (_n : Fin (witnessN l)) : Finset WitnessSample :=
  {(l, false), (l, true)}

/-- Definitional expansion of `witnessDataset`. -/
theorem witnessDataset_def (l : Fin 2) (n : Fin (witnessN l)) :
    witnessDataset l n = {(l, false), (l, true)} := by rfl

/-- Every local dataset in the joint domain witness has cardinality `2`. -/
@[simp, grind =]
theorem witnessDataset_card (l : Fin 2) (n : Fin (witnessN l)) :
    #(witnessDataset l n) = 2 := by
  rw [witnessDataset_def, Finset.card_pair]
  simp

/-- Sample-wise quadratic loss `ℓ(w, ξ)` on `EuclideanSpace ℝ (Fin 2)`. -/
def witnessSampleLoss (w : EuclideanSpace ℝ (Fin 2)) (ξ : WitnessSample) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2 +
    ⟪(if ξ.1 = 0 then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1) +
      (if ξ.2 then EuclideanSpace.single 1 1 else -EuclideanSpace.single 1 1), w⟫_ℝ

/-- Definitional expansion of `witnessSampleLoss`. -/
theorem witnessSampleLoss_def (w : EuclideanSpace ℝ (Fin 2)) (ξ : WitnessSample) :
    witnessSampleLoss w ξ =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 +
        ⟪(if ξ.1 = 0 then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1) +
          (if ξ.2 then EuclideanSpace.single 1 1 else -EuclideanSpace.single 1 1), w⟫_ℝ := by
  rfl

/-- Sample-wise gradient `∇_w ℓ(w, ξ)` on `EuclideanSpace ℝ (Fin 2)`. -/
def witnessSampleGrad (w : EuclideanSpace ℝ (Fin 2)) (ξ : WitnessSample) :
    EuclideanSpace ℝ (Fin 2) :=
  w + (if ξ.1 = 0 then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1) +
    (if ξ.2 then EuclideanSpace.single 1 1 else -EuclideanSpace.single 1 1)

/-- Definitional expansion of `witnessSampleGrad`. -/
theorem witnessSampleGrad_def (w : EuclideanSpace ℝ (Fin 2)) (ξ : WitnessSample) :
    witnessSampleGrad w ξ =
      w + (if ξ.1 = 0 then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1) +
        (if ξ.2 then EuclideanSpace.single 1 1 else -EuclideanSpace.single 1 1) := by rfl

/-- Exact local gradient `∇F_n^l(w) = w ± e₀`. -/
theorem witness_localGrad_eq (l : Fin 2) (n : Fin (witnessN l))
    (w : EuclideanSpace ℝ (Fin 2)) :
    localGrad witnessSampleGrad (witnessDataset l n) w =
      w + (if l = 0 then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1) := by
  rw [localGrad_def, witnessDataset_card, witnessDataset_def]
  rw [Finset.sum_pair (by simp)]
  simp only [witnessSampleGrad_def, Bool.false_eq_true, ↓reduceIte]
  have hsum :
      (w + (if l = 0 then EuclideanSpace.single 0 (1 : ℝ) else -EuclideanSpace.single 0 1) +
          -EuclideanSpace.single 1 1) +
        (w + (if l = 0 then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1) +
          EuclideanSpace.single 1 1) =
      (2 : ℝ) •
        (w + (if l = 0 then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1)) := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul]
  norm_num

/-- Exact local loss `F_n^l(w) = (1/2) ‖w‖^2 + ⟪±e₀, w⟫`. -/
theorem witness_localLoss_eq (l : Fin 2) (n : Fin (witnessN l))
    (w : EuclideanSpace ℝ (Fin 2)) :
    localLoss witnessSampleLoss (witnessDataset l n) w =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 +
        ⟪if l = 0 then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1, w⟫_ℝ := by
  rw [localLoss_def, witnessDataset_card, witnessDataset_def]
  rw [Finset.sum_pair (by simp)]
  simp only [witnessSampleLoss_def, Bool.false_eq_true, ↓reduceIte, inner_add_left,
    inner_neg_left]
  ring

/-- Exact global loss `F(w) = (1/2) ‖w‖^2`. -/
theorem witness_globalLoss_eq (w : EuclideanSpace ℝ (Fin 2)) :
    globalLoss witnessSampleLoss witnessDataset w = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
  rw [globalLoss_eq_inv_totalDevices_sum (D₀ := 2) (by norm_num) witnessDataset_card,
    witness_totalDevices_eq]
  simp_rw [witness_localLoss_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Fin.sum_univ_two]
  simp [witnessN_apply, inner_neg_left]
  ring

/-- Exact global gradient `∇F(w) = w`. -/
theorem witness_globalGrad_eq (w : EuclideanSpace ℝ (Fin 2)) :
    globalGrad witnessSampleGrad witnessDataset w = w := by
  rw [globalGrad_eq_inv_totalDevices_sum (D₀ := 2) (by norm_num) witnessDataset_card,
    witness_totalDevices_eq]
  simp_rw [witness_localGrad_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, Fin.sum_univ_two]
  simp only [witnessN_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  have h1 : ((1 : Fin 2) ≠ 0) := by decide
  simp only [h1, ↓reduceIte]
  rw [show (2 : ℝ) • (w + EuclideanSpace.single 0 (1 : ℝ)) +
      (2 : ℝ) • (w + -EuclideanSpace.single 0 (1 : ℝ)) = (4 : ℝ) • w by
    rw [smul_add, smul_add, smul_neg, add_add_add_comm, add_neg_cancel, add_zero, ← add_smul]
    norm_num]
  rw [smul_smul]
  norm_num

/-- `globalLoss` has `1`-Lipschitz gradient `globalGrad` (`L = 1`). -/
theorem witness_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad 1
      (globalLoss witnessSampleLoss witnessDataset)
      (globalGrad witnessSampleGrad witnessDataset) := by
  have hF : globalLoss witnessSampleLoss witnessDataset =
      fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2 / 2 := by
    funext w
    rw [witness_globalLoss_eq]
    ring
  have hg : globalGrad witnessSampleGrad witnessDataset = id := by
    funext w
    exact witness_globalGrad_eq w
  rw [hF, hg]
  exact TauCeti.hasLipschitzGrad_half_norm_sq

/-- `0` is a strict global minimizer of `globalLoss` with `F* = 0`. -/
theorem witness_isMin :
    IsMinOn (globalLoss witnessSampleLoss witnessDataset) Set.univ 0 ∧
      ∃ w, globalLoss witnessSampleLoss witnessDataset 0 <
        globalLoss witnessSampleLoss witnessDataset w := by
  refine ⟨fun w _ ↦ ?_, EuclideanSpace.single 0 1, ?_⟩
  · change globalLoss witnessSampleLoss witnessDataset 0 ≤
      globalLoss witnessSampleLoss witnessDataset w
    rw [witness_globalLoss_eq, witness_globalLoss_eq, norm_zero]
    norm_num
  · rw [witness_globalLoss_eq, witness_globalLoss_eq, norm_zero, PiLp.norm_single]
    norm_num

/-- `globalLoss` satisfies the Polyak–Łojasiewicz condition with `δ = 1` and `F* = 0`. -/
theorem witness_isPL :
    TauCeti.IsPolyakLojasiewicz 1 0
      (globalLoss witnessSampleLoss witnessDataset)
      (globalGrad witnessSampleGrad witnessDataset) := by
  rw [TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨zero_lt_one, fun w ↦ ⟨?_, ?_⟩⟩
  · rw [witness_globalLoss_eq]
    positivity
  · rw [witness_globalLoss_eq, witness_globalGrad_eq]
    ring_nf
    exact le_rfl

/-- Exact uniform heterogeneity bound `G^2 = 1 > 0` across both clusters. -/
theorem witness_het :
    HasHeterogeneityBound
      (globalGrad witnessSampleGrad witnessDataset)
      (fun l n ↦ localGrad witnessSampleGrad (witnessDataset l n)) 1 := by
  refine ⟨zero_le_one, fun l n w ↦ ?_⟩
  dsimp only
  rw [witness_globalGrad_eq, witness_localGrad_eq]
  have hsub : w - (w + if l = 0 then EuclideanSpace.single 0 (1 : ℝ)
      else -EuclideanSpace.single 0 1) =
      -(if l = 0 then EuclideanSpace.single 0 (1 : ℝ) else -EuclideanSpace.single 0 1) := by
    abel
  rw [hsub, norm_neg]
  split_ifs
  · simp [PiLp.norm_single]
  · simp [norm_neg, PiLp.norm_single]

section WitnessMiniBatch

/-- Discrete measurable space on `Finset WitnessSample` for the domain witness. -/
local instance instMeasurableSpaceFinsetWitness :
    MeasurableSpace (Finset WitnessSample) := ⊤

/-- Singleton measurability for `Finset WitnessSample` in the domain witness. -/
local instance instMeasurableSingletonClassFinsetWitness :
    MeasurableSingletonClass (Finset WitnessSample) := ⟨fun _ ↦ trivial⟩

private lemma isProbabilityMeasure_witnessMiniBatch (l : Fin 2) (n : Fin (witnessN l)) :
    IsProbabilityMeasure (miniBatchMeasure (witnessDataset l n) 1) := by
  refine ⟨?_⟩
  rw [miniBatchMeasure_def, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  have hpos : 0 < Nat.choose #(witnessDataset l n) 1 := by
    rw [witnessDataset_card]
    norm_num
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

/-- Without-replacement mini-batch sampling (`B = 1`) yields `IsUnbiasedStochGrad` with
`varBound = 1 ^ 2 / 1 = 1 > 0`. -/
theorem witness_stochGrad (l : Fin 2) (n : Fin (witnessN l)) :
    IsUnbiasedStochGrad
      (miniBatchMeasure (witnessDataset l n) 1)
      (miniBatchGrad witnessSampleGrad (witnessDataset l n) 1)
      (localGrad witnessSampleGrad (witnessDataset l n))
      (1 ^ 2 / (1 : ℝ)) := by
  simpa using isUnbiasedStochGrad_miniBatchGrad (B := 1) le_rfl
    (by rw [witnessDataset_card l n]; norm_num) witnessSampleGrad
    (fun ξ ↦ (continuous_id.add continuous_const).add continuous_const)
    zero_le_one fun w ξ hξ ↦ by
      rw [witness_localGrad_eq]
      rw [witnessDataset_def, Finset.mem_insert, Finset.mem_singleton] at hξ
      rcases hξ with rfl | rfl
      · simp only [witnessSampleGrad_def, Bool.false_eq_true, ite_false]
        have hsub : w + (if l = 0 then EuclideanSpace.single 0 (1 : ℝ)
            else -EuclideanSpace.single 0 1) + -EuclideanSpace.single 1 1 -
            (w + (if l = 0 then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1)) =
            -EuclideanSpace.single 1 1 := by abel
        rw [hsub, norm_neg, PiLp.norm_single]
        norm_num
      · simp only [witnessSampleGrad_def, ↓reduceIte]
        have hsub : w + (if l = 0 then EuclideanSpace.single 0 (1 : ℝ)
            else -EuclideanSpace.single 0 1) + EuclideanSpace.single 1 1 -
            (w + (if l = 0 then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1)) =
            EuclideanSpace.single 1 1 := by abel
        rw [hsub, PiLp.norm_single]
        norm_num

/-- Closed-form evaluation `qsgdVarianceBound 2 4 = 1 / 8`. -/
@[simp, grind =]
theorem witness_qsgdVarianceBound_eq : qsgdVarianceBound 2 4 = 1 / 8 := by
  rw [qsgdVarianceBound_def, min_eq_left]
  · norm_num
  · have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith

/-- `4`-level QSGD on `EuclideanSpace ℝ (Fin 2)` satisfies `IsUnbiasedQuantizer`. -/
theorem witness_qsgd :
    IsUnbiasedQuantizer (qsgdMeasure 2) (qsgdQuantizer 2 4) (qsgdVarianceBound 2 4) :=
  isUnbiasedQuantizer_qsgd 2 (by norm_num)

/-- Joint realization of all repaired step-size conditions, runtime models, Section IV
optimization candidate attainment, `QHetFed` Theorem 1 and Lemma 2, `Hier-Local-QSGD` Lemma 1,
and strict error-increase positivity `0 < errorIncreaseRepaired` on one concrete witness. -/
theorem witness_joint_bounds :
    let q := qsgdVarianceBound 2 4
    let w₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let Pξ := fun l n ↦ miniBatchMeasure (witnessDataset l n) 1
    let sg := fun l n ↦ miniBatchGrad witnessSampleGrad (witnessDataset l n) 1
    let F := globalLoss witnessSampleLoss witnessDataset
    let gradF := globalGrad witnessSampleGrad witnessDataset
    qhetFedStepCond1Repaired witnessN 1 (1 / 100) q q 3 2 ∧
    qhetFedStepCond2Repaired witnessN 1 (1 / 100) q q 3 2 ∧
    hierLocalStepCondRepaired witnessN 1 (1 / 100) q q 3 2 ∧
    0 < compTime 1 2 2 ∧
    (commTimeDE (1 / 10) 1 1 1 1 = 1 / 10 ∧ 0 < commTimeDE (1 / 10) 1 1 1 1) ∧
    (∃ τStar ∈ Set.Icc (1 : ℝ) ((10 - 1) / (1 + 1 / 10)),
      IsMinOn (optJ ((2 / 4 : ℝ) * (1 + q)) (1 / 10) 10)
        (Set.Icc 1 ((10 - 1) / (1 + 1 / 10))) τStar) ∧
    (∫ ω : QHetFedSeqSpace 2 witnessN 3 2 1 (Finset WitnessSample) (Fin 2 → ℝ) (Fin 2 → ℝ),
      (F (qhetFedIterFin sg (qsgdQuantizer 2 4) (qsgdQuantizer 2 4)
        (1 / 100) 3 2 1 w₀ ω 1 le_rfl) - 0)
      ∂(qhetFedSeqMeasure witnessN 3 2 1 Pξ (qsgdMeasure 2) (qsgdMeasure 2)) ≤
      (1 - (1 / 100 : ℝ) * ((3 : ℝ) + 2) * 1) ^ 1 * (F w₀ - 0) +
        ((1 - (1 - (1 / 100 : ℝ) * ((3 : ℝ) + 2) * 1) ^ 1) /
          (1 - (1 - (1 / 100 : ℝ) * ((3 : ℝ) + 2) * 1))) *
          qhetFedErrorRepaired 2 (totalDevices witnessN) 1 (1 / 100) (1 ^ 2 / 1) 1 q q 1 3 2) ∧
    ((1 : ℝ)⁻¹ * ∑ t : Fin 1,
      ∫ ω : QHetFedSeqSpace 2 witnessN 3 2 1 (Finset WitnessSample) (Fin 2 → ℝ) (Fin 2 → ℝ),
        ‖gradF (qhetFedIterFin sg (qsgdQuantizer 2 4) (qsgdQuantizer 2 4) (1 / 100) 3 2 1
          w₀ ω t.1 (Nat.le_of_lt t.isLt))‖ ^ 2
        ∂(qhetFedSeqMeasure witnessN 3 2 1 Pξ (qsgdMeasure 2) (qsgdMeasure 2)) ≤
      2 * (F w₀ - 0) / ((1 / 100 : ℝ) * ((3 : ℝ) + 2) * 1) +
        qhetFedRateErrorRepaired 2 (totalDevices witnessN) 1 (1 / 100) (1 ^ 2 / 1) 1 q q 1 3 2) ∧
    (∫ ω : HierLocalSeqSpace 2 witnessN 3 2 1 (Finset WitnessSample) (Fin 2 → ℝ) (Fin 2 → ℝ),
      (F (hierLocalIterFin sg (qsgdQuantizer 2 4) (qsgdQuantizer 2 4) (1 / 100) 3 2 1 w₀ ω 1
        le_rfl) - 0)
      ∂(hierLocalSeqMeasure witnessN 3 2 1 Pξ (qsgdMeasure 2) (qsgdMeasure 2)) ≤
      (1 - (1 / 100 : ℝ) * ((3 : ℝ) * 2) * 1) ^ 1 * (F w₀ - 0) +
        ((1 - (1 - (1 / 100 : ℝ) * ((3 : ℝ) * 2) * 1) ^ 1) /
          (1 - (1 - (1 / 100 : ℝ) * ((3 : ℝ) * 2) * 1))) *
          hierLocalErrorRepaired 2 (totalDevices witnessN) 1 (1 / 100) (1 ^ 2 / 1) 1 q q 1 3 2) ∧
    0 < errorIncreaseRepaired 2 (totalDevices witnessN) 1 (1 / 100) (1 ^ 2 / 1) 1 q q 1 3 2 := by
  intro q w₀ Pξ sg F gradF
  have hProb : ∀ l n, IsProbabilityMeasure (Pξ l n) := isProbabilityMeasure_witnessMiniBatch
  have hcond1 : qhetFedStepCond1Repaired witnessN 1 (1 / 100) q q 3 2 := by
    rw [qhetFedStepCond1Repaired_def]
    simp only [q, witness_qsgdVarianceBound_eq, witness_totalDevices_eq,
      witness_maxClusterSize_eq, witness_maxInvClusterSize_eq]
    norm_num
  have hcond2 : qhetFedStepCond2Repaired witnessN 1 (1 / 100) q q 3 2 := by
    rw [qhetFedStepCond2Repaired_def]
    simp only [q, witness_qsgdVarianceBound_eq, witness_totalDevices_eq,
      witness_maxClusterSize_eq]
    norm_num
  have hcondHL : hierLocalStepCondRepaired witnessN 1 (1 / 100) q q 3 2 := by
    rw [hierLocalStepCondRepaired_def]
    simp only [q, witness_qsgdVarianceBound_eq, witness_totalDevices_eq,
      witness_maxClusterSize_eq, witness_maxInvClusterSize_eq]
    norm_num
  have hcomp : 0 < compTime 1 2 2 := compTime_pos zero_lt_one (by norm_num) (by norm_num)
  have hcomm_eq : commTimeDE (1 / 10) 1 1 1 1 = 1 / 10 := by
    rw [commTimeDE_def]
    have hlog : Real.logb 2 (1 + 1 * 1 / (1 : ℝ)) = 1 := by
      rw [mul_one, div_one, one_add_one_eq_two, Real.logb_self_eq_one one_lt_two]
    rw [hlog, mul_one, div_one]
  have hcomm : commTimeDE (1 / 10) 1 1 1 1 = 1 / 10 ∧ 0 < commTimeDE (1 / 10) 1 1 1 1 :=
    ⟨hcomm_eq, hcomm_eq.symm ▸ (by norm_num)⟩
  obtain ⟨τStar, hτ_mem, hτ_min, _⟩ :=
    optJ_min_attained_at_candidate ((2 / 4 : ℝ) * (1 + q)) (r := 1 / 10) (A := 10)
      (by norm_num) (by norm_num)
  have hNpos : ∀ l : Fin 2, 0 < witnessN l := fun l ↦ by
    fin_cases l <;> simp [witnessN_apply]
  let g := fun l n ↦ localGrad witnessSampleGrad (witnessDataset l n)
  have hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ 1 * ‖w₁ - w₂‖ := by
    intro l n w₁ w₂
    simp only [g, witness_localGrad_eq, one_mul]
    have hsub : (w₁ + if l = 0 then EuclideanSpace.single 0 (1 : ℝ)
          else -EuclideanSpace.single 0 1) -
        (w₂ + if l = 0 then EuclideanSpace.single 0 1 else -EuclideanSpace.single 0 1) =
        w₁ - w₂ := by abel
    rw [hsub]
  have hthm1 := qhetFed_convergence Pξ (qsgdMeasure 2) (qsgdMeasure 2) (by norm_num) hNpos
    (qsgdQuantizer 2 4) (qsgdQuantizer 2 4) witness_hasLipschitzGrad witness_stochGrad
    witness_qsgd witness_qsgd hg_lip witness_het witness_isPL le_rfl (by norm_num) 3 2 1
    (by norm_num) hcond1 hcond2 w₀
  have hlem2 := qhetFed_convergence_rate Pξ (qsgdMeasure 2) (qsgdMeasure 2) (by norm_num) hNpos
    (qsgdQuantizer 2 4) (qsgdQuantizer 2 4) witness_hasLipschitzGrad
    (fun w ↦ by rw [witness_globalLoss_eq]; positivity)
    witness_stochGrad witness_qsgd witness_qsgd hg_lip witness_het (by norm_num) 3 2 1
    (by norm_num) (by norm_num) hcond1 hcond2 w₀
  have hlem1 := hierLocal_convergence Pξ (qsgdMeasure 2) (qsgdMeasure 2) (by norm_num) hNpos
    (qsgdQuantizer 2 4) (qsgdQuantizer 2 4) witness_hasLipschitzGrad witness_stochGrad
    witness_qsgd witness_qsgd hg_lip witness_het witness_isPL le_rfl (by norm_num) 3 2 1
    (by norm_num) hcondHL w₀
  have herr_pos := errorIncreaseRepaired_pos (C := 2) (N := totalDevices witnessN)
    (L := 1) (μ := 1 / 100) (σsq := 1 ^ 2 / 1) (B := 1) (q₁ := q) (q₂ := q) (Gsq := 1)
    (τ := 3) (γ := 2) zero_lt_one (by norm_num) (by norm_num) zero_lt_one
    (qsgdVarianceBound_nonneg 2 4) (qsgdVarianceBound_nonneg 2 4) zero_le_one
    (Or.inl ⟨le_rfl, le_rfl⟩)
  refine ⟨hcond1, hcond2, hcondHL, hcomp, hcomm, ⟨τStar, hτ_mem, hτ_min⟩, ?_, ?_, ?_, herr_pos⟩
  · simpa [q, w₀, Pξ, sg, F] using hthm1
  · simpa [q, w₀, Pξ, sg, F, gradF] using hlem2
  · simpa [q, w₀, Pξ, sg, F] using hlem1

end WitnessMiniBatch

end JointDomainWitness

/-! ### Part 2: Formal Lean disproofs of all compiled errata -/

section ErrataDefinitions

/-- Printed Theorem 1 first step-size condition. -/
def qhetFedStepCond1Printed {C : ℕ} (N : Fin C → ℕ) (L μ q₁ q₂ : ℝ) (τ γ : ℕ) : Prop :=
  0 ≤ 1 - L ^ 2 * μ ^ 2 *
      ((τ : ℝ) * (γ : ℝ) + (τ : ℝ) * ((τ : ℝ) - 1) / 2 +
        q₁ * ((τ : ℝ) + (γ : ℝ)) * maxInvClusterSize N) -
    L * μ * ((τ : ℝ) + q₁ / (totalDevices N : ℝ) + q₂ * q₁ / (totalDevices N : ℝ) +
      (τ : ℝ) * q₂ * maxClusterSize N / (totalDevices N : ℝ))

/-- Definitional expansion of `qhetFedStepCond1Printed`. -/
theorem qhetFedStepCond1Printed_def {C : ℕ} (N : Fin C → ℕ) (L μ q₁ q₂ : ℝ) (τ γ : ℕ) :
    qhetFedStepCond1Printed N L μ q₁ q₂ τ γ =
      (0 ≤ 1 - L ^ 2 * μ ^ 2 *
          ((τ : ℝ) * (γ : ℝ) + (τ : ℝ) * ((τ : ℝ) - 1) / 2 +
            q₁ * ((τ : ℝ) + (γ : ℝ)) * maxInvClusterSize N) -
        L * μ * ((τ : ℝ) + q₁ / (totalDevices N : ℝ) + q₂ * q₁ / (totalDevices N : ℝ) +
          (τ : ℝ) * q₂ * maxClusterSize N / (totalDevices N : ℝ))) := by rfl

/-- Printed Theorem 1 second step-size condition. -/
def qhetFedStepCond2Printed {C : ℕ} (N : Fin C → ℕ) (L μ q₁ q₂ : ℝ) (γ : ℕ) : Prop :=
  0 ≤ 1 - L ^ 2 * μ ^ 2 * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) -
    L * μ * (γ : ℝ) * (1 + (1 + q₂) * q₁ / (totalDevices N : ℝ) +
      q₂ * maxClusterSize N / (totalDevices N : ℝ))

/-- Definitional expansion of `qhetFedStepCond2Printed`. -/
theorem qhetFedStepCond2Printed_def {C : ℕ} (N : Fin C → ℕ) (L μ q₁ q₂ : ℝ) (γ : ℕ) :
    qhetFedStepCond2Printed N L μ q₁ q₂ γ =
      (0 ≤ 1 - L ^ 2 * μ ^ 2 * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) -
        L * μ * (γ : ℝ) * (1 + (1 + q₂) * q₁ / (totalDevices N : ℝ) +
          q₂ * maxClusterSize N / (totalDevices N : ℝ))) := by rfl

/-- Printed Corollary 2 step-size condition for `γ = 1`. -/
def qhetFedCor2StepCondPrinted {C : ℕ} (N : Fin C → ℕ) (L μ q₁ q₂ : ℝ) (τ : ℕ) : Prop :=
  0 ≤ 1 - L ^ 2 * μ ^ 2 *
      ((τ : ℝ) + (τ : ℝ) * ((τ : ℝ) - 1) / 2 + q₁ * ((τ : ℝ) + 1) * maxInvClusterSize N) -
    L * μ * (1 + q₂) *
      ((τ : ℝ) * maxClusterSize N / (totalDevices N : ℝ) + q₁ / (totalDevices N : ℝ))

/-- Definitional expansion of `qhetFedCor2StepCondPrinted`. -/
theorem qhetFedCor2StepCondPrinted_def {C : ℕ} (N : Fin C → ℕ) (L μ q₁ q₂ : ℝ) (τ : ℕ) :
    qhetFedCor2StepCondPrinted N L μ q₁ q₂ τ =
      (0 ≤ 1 - L ^ 2 * μ ^ 2 *
          ((τ : ℝ) + (τ : ℝ) * ((τ : ℝ) - 1) / 2 + q₁ * ((τ : ℝ) + 1) * maxInvClusterSize N) -
        L * μ * (1 + q₂) *
          ((τ : ℝ) * maxClusterSize N / (totalDevices N : ℝ) +
            q₁ / (totalDevices N : ℝ))) := by rfl

/-- Printed Corollary 2 steady-state error (`\label{conalt}` proof, Eq. 462) for `γ = 1`:
`(L μ^2 / 2)(σ^2 / B)((L μ / N) C (1 + q₁) ((τ + 1) τ / 2)
  + (1 / N)(τ + 1)(1 + q₂)(1 + q₁)) + (μ (τ + 1) / 2) G^2`. -/
def qhetFedCor2ErrorPrinted (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ : ℕ) : ℝ :=
  (L * μ ^ 2 / 2) * (σsq / B) *
    ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * (((τ : ℝ) + 1) * (τ : ℝ) / 2) +
      (1 / (N : ℝ)) * ((τ : ℝ) + 1) * (1 + q₂) * (1 + q₁)) +
    (μ * ((τ : ℝ) + 1) / 2) * Gsq

/-- Definitional expansion of `qhetFedCor2ErrorPrinted`. -/
theorem qhetFedCor2ErrorPrinted_def (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ : ℕ) :
    qhetFedCor2ErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ =
      (L * μ ^ 2 / 2) * (σsq / B) *
        ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * (((τ : ℝ) + 1) * (τ : ℝ) / 2) +
          (1 / (N : ℝ)) * ((τ : ℝ) + 1) * (1 + q₂) * (1 + q₁)) +
        (μ * ((τ : ℝ) + 1) / 2) * Gsq := by rfl

/-- Identity between `qhetFedCor2ErrorPrinted` and `qhetFedErrorPrinted` at `γ = 1`. -/
theorem qhetFedCor2ErrorPrinted_eq (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ : ℕ) :
    qhetFedCor2ErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ =
      qhetFedErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ 1 := by
  rw [qhetFedCor2ErrorPrinted_def, qhetFedErrorPrinted_def]
  push_cast
  ring

/-- Printed Corollary 3 first step-size condition (`C = 1`, `q₂ = 0`). -/
def qhetFedCor3StepCond1Printed (N₀ : ℕ) (L μ q₁ : ℝ) (τ γ : ℕ) : Prop :=
  0 ≤ 1 - L ^ 2 * μ ^ 2 *
      ((τ : ℝ) * (γ : ℝ) + (τ : ℝ) * ((τ : ℝ) - 1) / 2 + q₁ * ((τ : ℝ) + (γ : ℝ)) / (N₀ : ℝ)) -
    L * μ * ((τ : ℝ) + q₁ / (N₀ : ℝ))

/-- Definitional expansion of `qhetFedCor3StepCond1Printed`. -/
theorem qhetFedCor3StepCond1Printed_def (N₀ : ℕ) (L μ q₁ : ℝ) (τ γ : ℕ) :
    qhetFedCor3StepCond1Printed N₀ L μ q₁ τ γ =
      (0 ≤ 1 - L ^ 2 * μ ^ 2 *
          ((τ : ℝ) * (γ : ℝ) + (τ : ℝ) * ((τ : ℝ) - 1) / 2 +
            q₁ * ((τ : ℝ) + (γ : ℝ)) / (N₀ : ℝ)) -
        L * μ * ((τ : ℝ) + q₁ / (N₀ : ℝ))) := by rfl

/-- Printed Corollary 3 second step-size condition (`C = 1`, `q₂ = 0`). -/
def qhetFedCor3StepCond2Printed (N₀ : ℕ) (L μ q₁ : ℝ) (γ : ℕ) : Prop :=
  0 ≤ 1 - L ^ 2 * μ ^ 2 * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) -
    L * μ * (γ : ℝ) * (1 + q₁ / (N₀ : ℝ))

/-- Definitional expansion of `qhetFedCor3StepCond2Printed`. -/
theorem qhetFedCor3StepCond2Printed_def (N₀ : ℕ) (L μ q₁ : ℝ) (γ : ℕ) :
    qhetFedCor3StepCond2Printed N₀ L μ q₁ γ =
      (0 ≤ 1 - L ^ 2 * μ ^ 2 * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) -
        L * μ * (γ : ℝ) * (1 + q₁ / (N₀ : ℝ))) := by rfl

/-- Printed Algorithm 2 cloud aggregation update with `1 / N_l` instead of `1 / N`. -/
def alg2CloudUpdatePrinted {d C : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (N : Fin C → ℕ) (z : Fin C → EuclideanSpace ℝ (Fin d)) (l : Fin C) :
    EuclideanSpace ℝ (Fin d) :=
  w + (N l : ℝ)⁻¹ • ∑ j : Fin C, (N j : ℝ) • z j

/-- Definitional expansion of `alg2CloudUpdatePrinted`. -/
theorem alg2CloudUpdatePrinted_def {d C : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (N : Fin C → ℕ) (z : Fin C → EuclideanSpace ℝ (Fin d)) (l : Fin C) :
    alg2CloudUpdatePrinted w N z l = w + (N l : ℝ)⁻¹ • ∑ j : Fin C, (N j : ℝ) • z j := by rfl

/-- Repaired Algorithm 2 cloud aggregation update using `1 / totalDevices N`. -/
def alg2CloudUpdateRepaired {d C : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (N : Fin C → ℕ) (z : Fin C → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  w + (totalDevices N : ℝ)⁻¹ • ∑ j : Fin C, (N j : ℝ) • z j

/-- Definitional expansion of `alg2CloudUpdateRepaired`. -/
theorem alg2CloudUpdateRepaired_def {d C : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (N : Fin C → ℕ) (z : Fin C → EuclideanSpace ℝ (Fin d)) :
    alg2CloudUpdateRepaired w N z =
      w + (totalDevices N : ℝ)⁻¹ • ∑ j : Fin C, (N j : ℝ) • z j := by rfl

/-- Single-cluster, single-device size profile `N = fun _ ↦ 1` (`![1]`). -/
abbrev detN : Fin 1 → ℕ := fun _ ↦ 1

/-- `detN` equals the singleton vector `![1]`. -/
theorem detN_eq_vec : detN = ![1] := by
  funext l
  fin_cases l
  rfl

/-- Deterministic `1`-dimensional quadratic objective `F(w) = (1/2) ‖w‖^2`. -/
def detF (w : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 / 2 : ℝ) * ‖w‖ ^ 2

/-- Definitional expansion of `detF`. -/
theorem detF_def (w : EuclideanSpace ℝ (Fin 1)) : detF w = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by rfl

/-- Exact gradient `∇detF(w) = w`. -/
def detGradF (w : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := w

/-- Definitional expansion of `detGradF`. -/
theorem detGradF_def (w : EuclideanSpace ℝ (Fin 1)) : detGradF w = w := by rfl

/-- Unit initial vector `w₀ = EuclideanSpace.single 0 1` in `EuclideanSpace ℝ (Fin 1)`. -/
def detW0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- Definitional expansion of `detW0`. -/
theorem detW0_def : detW0 = EuclideanSpace.single 0 (1 : ℝ) := by rfl

/-- Deterministic Dirac stochastic-gradient noise measure on `Unit`. -/
def detPxi : ∀ l : Fin 1, Fin (detN l) → Measure Unit := fun _ _ ↦ Measure.dirac ()

/-- Definitional expansion of `detPxi`. -/
theorem detPxi_def : detPxi = fun (_ : Fin 1) (_ : Fin 1) ↦ Measure.dirac () := by rfl

/-- Deterministic exact gradient oracle `detSg l n w _ = w` for `detF`. -/
def detSg : ∀ l : Fin 1, Fin (detN l) →
    EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ w _ ↦ w

/-- Definitional expansion of `detSg`. -/
theorem detSg_def : detSg = fun (_ : Fin 1) (_ : Fin 1) w (_ : Unit) ↦ w := by rfl

/-- Identity quantizer `detQ x _ = x` on `EuclideanSpace ℝ (Fin 1)`. -/
def detQ : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) := fun x _ ↦ x

/-- Definitional expansion of `detQ`. -/
theorem detQ_def : detQ = fun x (_ : Unit) ↦ x := by rfl

/-- Fair coin probability measure on `Bool` for two-point quantizer counterexamples. -/
def boolHalfMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional expansion of `boolHalfMeasure`. -/
theorem boolHalfMeasure_def :
    boolHalfMeasure = (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false := by rfl

/-- Unbiased binary quantizer with variance growth `q = 4`: `Q(x, true) = 3 x`,
`Q(x, false) = -x`. -/
def boolQuantizer (x : EuclideanSpace ℝ (Fin 1)) (b : Bool) : EuclideanSpace ℝ (Fin 1) :=
  (if b then (3 : ℝ) else -1) • x

/-- Definitional expansion of `boolQuantizer`. -/
theorem boolQuantizer_def (x : EuclideanSpace ℝ (Fin 1)) (b : Bool) :
    boolQuantizer x b = (if b then (3 : ℝ) else -1) • x := by rfl

end ErrataDefinitions

section ErrataProofs

private lemma detF_hasLipschitzGrad : TauCeti.HasLipschitzGrad 1 detF detGradF := by
  have hF : detF = fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2 / 2 := by
    funext w
    rw [detF_def]
    ring
  have hg : detGradF = id := by
    funext w
    exact detGradF_def w
  rw [hF, hg]
  exact TauCeti.hasLipschitzGrad_half_norm_sq

private lemma detF_isMin : IsMinOn detF Set.univ 0 := by
  intro w _
  change detF 0 ≤ detF w
  rw [detF_def, detF_def, norm_zero]
  norm_num

private lemma detF_isPL : TauCeti.IsPolyakLojasiewicz 1 0 detF detGradF := by
  rw [TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨zero_lt_one, fun w ↦ ⟨by rw [detF_def]; positivity, ?_⟩⟩
  rw [detF_def, detGradF_def]
  ring_nf
  exact le_rfl

private lemma detGradF_het :
    HasHeterogeneityBound detGradF (fun (_ : Fin 1) (_ : Fin 1) ↦ detGradF) 0 :=
  ⟨le_rfl, fun _ _ w ↦ by simp⟩

private lemma detW0_norm : ‖detW0‖ = 1 := by
  rw [detW0_def, PiLp.norm_single]
  norm_num

private lemma dirac_isUnbiasedQuantizer :
    IsUnbiasedQuantizer (Measure.dirac ()) detQ 0 := by
  have hmeas : StronglyMeasurable (Function.uncurry detQ) := by
    have heq : Function.uncurry detQ = fun p : EuclideanSpace ℝ (Fin 1) × Unit ↦ p.1 := by
      ext ⟨x, u⟩
      simp [detQ_def]
    rw [heq]
    exact continuous_fst.measurable.stronglyMeasurable
  refine ⟨le_rfl, hmeas, fun x ↦ integrable_dirac eNorm_lt_top,
    fun x ↦ integrable_dirac eNorm_lt_top, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp [detQ_def]
  · simp [detQ_def]

private lemma dirac_isUnbiasedStochGrad (l n : Fin 1) :
    IsUnbiasedStochGrad (detPxi l n) (detSg l n) detGradF 0 := by
  have hmeas : StronglyMeasurable (Function.uncurry (detSg l n)) := by
    have heq : Function.uncurry (detSg l n) =
        fun p : EuclideanSpace ℝ (Fin 1) × Unit ↦ p.1 := by
      ext ⟨w, u⟩
      simp [detSg_def]
    rw [heq]
    exact continuous_fst.measurable.stronglyMeasurable
  refine ⟨le_rfl, hmeas, fun w ↦ by rw [detPxi_def]; exact integrable_dirac eNorm_lt_top,
    fun w ↦ by rw [detPxi_def]; exact integrable_dirac eNorm_lt_top, fun w ↦ ?_, fun w ↦ ?_⟩
  · simp [detPxi_def, detSg_def, detGradF_def]
  · simp [detPxi_def, detSg_def, detGradF_def]

private lemma qhetFedIterFin_det_eq (μ : ℝ) (T : ℕ) (w₀ : EuclideanSpace ℝ (Fin 1))
    (ω : QHetFedSeqSpace 1 detN 1 1 T Unit Unit Unit) (k : ℕ) (hk : k ≤ T) :
    qhetFedIterFin detSg detQ detQ μ 1 1 T w₀ ω k hk = ((1 - μ) ^ (2 * k)) • w₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qhetFedIterFin_succ, ih (Nat.le_of_succ_le hk), qhetFedRoundAt_def, qhetFedRound_def]
    have hstep : ∀ v : EuclideanSpace ℝ (Fin 1), v - μ • v = (1 - μ) • v := fun v ↦ by
      rw [sub_smul, one_smul]
    have hcl : ∀ (ξIntra uIntra ξLoc : ∀ l : Fin 1, Fin (detN l) → Fin 1 → Unit)
        (uInter : ∀ l : Fin 1, Fin (detN l) → Unit) (l : Fin 1),
        qhetFedClusterModel (C := 1) (N := detN) detSg detQ μ 1 1
          (((1 - μ) ^ (2 * k)) • w₀) ξIntra uIntra ξLoc uInter l =
        ((1 - μ) ^ 2 * (1 - μ) ^ (2 * k)) • w₀ := by
      intro ξIntra uIntra ξLoc uInter l
      have hl : l = 0 := Subsingleton.elim l 0
      subst hl
      rw [qhetFedClusterModel_def]
      have htau :
          qhetFedIntraTraj (C := 1) (N := detN) detSg detQ μ 1
            (((1 - μ) ^ (2 * k)) • w₀) ξIntra uIntra 0 1 le_rfl =
          ((1 - μ) * (1 - μ) ^ (2 * k)) • w₀ := by
        rw [qhetFedIntraTraj_succ, qhetFedIntraTraj_zero]
        dsimp only
        rw [detSg_def, detQ_def]
        simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul]
        rw [hstep, smul_smul]
      rw [htau]
      dsimp only
      have hloc1 : ∀ n : Fin (detN 0),
          qhetFedLocalTraj (detSg 0 n) μ 1 (((1 - μ) * (1 - μ) ^ (2 * k)) • w₀)
            (ξLoc 0 n) 1 le_rfl =
          ((1 - μ) * ((1 - μ) * (1 - μ) ^ (2 * k))) • w₀ := fun n ↦ by
        rw [qhetFedLocalTraj_succ, qhetFedLocalTraj_zero]
        dsimp only
        rw [detSg_def, hstep, smul_smul]
      simp_rw [hloc1, detQ_def]
      simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul]
      rw [add_sub_cancel, ← mul_assoc, ← sq]
    simp only [totalDevices_finOne, Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul]
    rw [hcl, detQ_def]
    dsimp only
    rw [add_sub_cancel, show 2 * (k + 1) = 2 + 2 * k by ring, pow_add]

private lemma hierLocalClusterTraj_det_eq (τ γ : ℕ) (μ : ℝ) (w₀ : EuclideanSpace ℝ (Fin 1))
    (ξBatch : ∀ l : Fin 1, Fin (detN l) → Fin τ → Fin γ → Unit)
    (uEdge : ∀ l : Fin 1, Fin (detN l) → Fin τ → Unit) (i : ℕ) (hi : i ≤ τ) :
    hierLocalClusterTraj (C := 1) (N := detN) detSg detQ μ τ γ w₀ ξBatch uEdge 0 i hi =
      ((1 - μ) ^ (i * γ)) • w₀ := by
  have hloc : ∀ (n : Fin 1) (w : EuclideanSpace ℝ (Fin 1)) (ξLoc : Fin γ → Unit)
      (j : ℕ) (hj : j ≤ γ),
      qhetFedLocalTraj (detSg 0 n) μ γ w ξLoc j hj = ((1 - μ) ^ j) • w := by
    intro n w ξLoc j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [qhetFedLocalTraj_succ, ih (Nat.le_of_succ_le hj)]
      dsimp only
      rw [detSg_def, show ∀ v : EuclideanSpace ℝ (Fin 1), v - μ • v = (1 - μ) • v from
        fun v ↦ by rw [sub_smul, one_smul], smul_smul, pow_succ']
  induction i with
  | zero => simp
  | succ i ih =>
    rw [hierLocalClusterTraj_succ, ih (Nat.le_of_succ_le hi)]
    dsimp only
    simp_rw [hloc]
    simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul, detQ_def]
    rw [add_sub_cancel, smul_smul, ← pow_add, Nat.succ_mul, add_comm γ (i * γ)]

private lemma hierLocalIterFin_det_eq (τ γ : ℕ) (μ : ℝ) (T : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin 1)) (ω : HierLocalSeqSpace 1 detN τ γ T Unit Unit Unit)
    (k : ℕ) (hk : k ≤ T) :
    hierLocalIterFin detSg detQ detQ μ τ γ T w₀ ω k hk = ((1 - μ) ^ (τ * γ * k)) • w₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hierLocalIterFin_succ, ih (Nat.le_of_succ_le hk),
      hierLocalRoundAt_def, hierLocalRound_def]
    simp only [totalDevices_finOne, Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul]
    rw [hierLocalClusterTraj_det_eq, detQ_def]
    dsimp only
    rw [add_sub_cancel, smul_smul, ← pow_add, mul_add, mul_one, add_comm (τ * γ)]

private lemma erratum_thm1_bound_false :
    ¬ (∫ ω : QHetFedSeqSpace 1 detN 1 1 1 Unit Unit Unit,
        (detF (qhetFedIterFin detSg detQ detQ (1 / 2) 1 1 1 detW0 ω 1 le_rfl) - 0)
        ∂(qhetFedSeqMeasure detN 1 1 1 detPxi (Measure.dirac ()) (Measure.dirac ())) ≤
      (1 - (1 / 2 : ℝ) * ((1 : ℝ) + 1) * 1) ^ 1 * (detF detW0 - 0) +
        ((1 - (1 - (1 / 2 : ℝ) * ((1 : ℝ) + 1) * 1) ^ 1) /
          (1 - (1 - (1 / 2 : ℝ) * ((1 : ℝ) + 1) * 1))) *
          qhetFedErrorPrinted 1 (totalDevices detN) 1 (1 / 2) 0 1 0 0 0 1 1) := by
  have hconst : ∀ ω : QHetFedSeqSpace 1 detN 1 1 1 Unit Unit Unit,
      detF (qhetFedIterFin detSg detQ detQ (1 / 2) 1 1 1 detW0 ω 1 le_rfl) - 0 = 1 / 32 := by
    intro ω
    rw [qhetFedIterFin_det_eq, detF_def, norm_smul, Real.norm_of_nonneg (by norm_num), detW0_norm]
    norm_num
  simp_rw [hconst]
  have hprob : ∀ l n, IsProbabilityMeasure (detPxi l n) := fun l n ↦ by
    rw [detPxi_def]
    infer_instance
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul, qhetFedErrorPrinted_def]
  norm_num

/-- Theorem 1 printed counterexample:
all assumptions and printed step-size conditions hold (`1/4 ≥ 0`, `1/2 ≥ 0`), yet the printed
Theorem 1 bound fails (`1/32 > 0`). -/
theorem erratum_thm1_printed_counterexample :
    TauCeti.HasLipschitzGrad 1 detF detGradF ∧
    IsMinOn detF Set.univ 0 ∧
    TauCeti.IsPolyakLojasiewicz 1 0 detF detGradF ∧
    HasHeterogeneityBound detGradF (fun (_ : Fin 1) (_ : Fin 1) ↦ detGradF) 0 ∧
    IsUnbiasedQuantizer (Measure.dirac ()) detQ 0 ∧
    (∀ l n, IsUnbiasedStochGrad (detPxi l n) (detSg l n) detGradF 0) ∧
    qhetFedStepCond1Printed detN 1 (1 / 2) 0 0 1 1 ∧
    qhetFedStepCond2Printed detN 1 (1 / 2) 0 0 1 ∧
    (0 ≤ 1 - (1 / 2 : ℝ) * ((1 : ℝ) + 1) * 1 ∧ 1 - (1 / 2 : ℝ) * ((1 : ℝ) + 1) * 1 < 1) ∧
    ¬ (∫ ω : QHetFedSeqSpace 1 detN 1 1 1 Unit Unit Unit,
        (detF (qhetFedIterFin detSg detQ detQ (1 / 2) 1 1 1 detW0 ω 1 le_rfl) - 0)
        ∂(qhetFedSeqMeasure detN 1 1 1 detPxi (Measure.dirac ()) (Measure.dirac ())) ≤
      (1 - (1 / 2 : ℝ) * ((1 : ℝ) + 1) * 1) ^ 1 * (detF detW0 - 0) +
        ((1 - (1 - (1 / 2 : ℝ) * ((1 : ℝ) + 1) * 1) ^ 1) /
          (1 - (1 - (1 / 2 : ℝ) * ((1 : ℝ) + 1) * 1))) *
          qhetFedErrorPrinted 1 (totalDevices detN) 1 (1 / 2) 0 1 0 0 0 1 1) := by
  refine ⟨detF_hasLipschitzGrad, detF_isMin, detF_isPL, detGradF_het, dirac_isUnbiasedQuantizer,
    dirac_isUnbiasedStochGrad, ?_, ?_, by norm_num, erratum_thm1_bound_false⟩
  · rw [qhetFedStepCond1Printed_def]
    simp [totalDevices_finOne, maxClusterSize_finOne, maxInvClusterSize_finOne]
    norm_num
  · rw [qhetFedStepCond2Printed_def]
    simp [totalDevices_finOne, maxClusterSize_finOne]
    norm_num

/-- Corollary 2 printed counterexample: printed condition holds (`1/4 ≥ 0`),
yet the printed Corollary 2 bound at `γ = 1` fails (`1/32 > 0`). -/
theorem erratum_cor2_printed_counterexample :
    qhetFedCor2StepCondPrinted detN 1 (1 / 2) 0 0 1 ∧
    ¬ (∫ ω : QHetFedSeqSpace 1 detN 1 1 1 Unit Unit Unit,
        (detF (qhetFedIterFin detSg detQ detQ (1 / 2) 1 1 1 detW0 ω 1 le_rfl) - 0)
        ∂(qhetFedSeqMeasure detN 1 1 1 detPxi (Measure.dirac ()) (Measure.dirac ())) ≤
      (1 - (1 / 2 : ℝ) * ((1 : ℝ) + 1) * 1) ^ 1 * (detF detW0 - 0) +
        ((1 - (1 - (1 / 2 : ℝ) * ((1 : ℝ) + 1) * 1) ^ 1) /
          (1 - (1 - (1 / 2 : ℝ) * ((1 : ℝ) + 1) * 1))) *
          qhetFedCor2ErrorPrinted 1 (totalDevices detN) 1 (1 / 2) 0 1 0 0 0 1) := by
  refine ⟨?_, ?_⟩
  · rw [qhetFedCor2StepCondPrinted_def]
    simp [totalDevices_finOne, maxClusterSize_finOne, maxInvClusterSize_finOne]
    norm_num
  · rw [qhetFedCor2ErrorPrinted_eq]
    exact erratum_thm1_bound_false

/-- Corollary 3 printed counterexample (`C = 1, q₂ = 0`): both printed conditions hold (`1/4 ≥ 0`
and `1/2 ≥ 0`), yet the printed Corollary 3 bound fails (`1/32 > 0`). -/
theorem erratum_cor3_printed_counterexample :
    qhetFedCor3StepCond1Printed 1 1 (1 / 2) 0 1 1 ∧
    qhetFedCor3StepCond2Printed 1 1 (1 / 2) 0 1 ∧
    ¬ (∫ ω : QHetFedSeqSpace 1 detN 1 1 1 Unit Unit Unit,
        (detF (qhetFedIterFin detSg detQ detQ (1 / 2) 1 1 1 detW0 ω 1 le_rfl) - 0)
        ∂(qhetFedSeqMeasure detN 1 1 1 detPxi (Measure.dirac ()) (Measure.dirac ())) ≤
      (1 - (1 / 2 : ℝ) * ((1 : ℝ) + 1) * 1) ^ 1 * (detF detW0 - 0) +
        ((1 - (1 - (1 / 2 : ℝ) * ((1 : ℝ) + 1) * 1) ^ 1) /
          (1 - (1 - (1 / 2 : ℝ) * ((1 : ℝ) + 1) * 1))) *
          qhetFedErrorPrinted 1 (totalDevices detN) 1 (1 / 2) 0 1 0 0 0 1 1) := by
  refine ⟨?_, ?_, erratum_thm1_bound_false⟩
  · rw [qhetFedCor3StepCond1Printed_def]
    norm_num
  · rw [qhetFedCor3StepCond2Printed_def]
    norm_num

/-- Lemma 2 printed counterexample (Eq. 603 at `T = 2`): all assumptions and printed conditions
hold, yet the printed Lemma 2 convergence-rate bound fails (`17/32 > 16/32`). -/
theorem erratum_lemma2_printed_counterexample :
    qhetFedStepCond1Printed detN 1 (1 / 2) 0 0 1 1 ∧
    qhetFedStepCond2Printed detN 1 (1 / 2) 0 0 1 ∧
    ¬ ((2 : ℝ)⁻¹ * ∑ t : Fin 2,
        ∫ ω : QHetFedSeqSpace 1 detN 1 1 2 Unit Unit Unit,
          ‖detGradF (qhetFedIterFin detSg detQ detQ (1 / 2) 1 1 2 detW0 ω t.1
            (Nat.le_of_lt t.isLt))‖ ^ 2
          ∂(qhetFedSeqMeasure detN 1 1 2 detPxi (Measure.dirac ()) (Measure.dirac ())) ≤
      2 * (detF detW0 - 0) / ((1 / 2 : ℝ) * ((1 : ℝ) + 1) * 2) +
        qhetFedRateErrorPrinted 1 (totalDevices detN) 1 (1 / 2) 0 1 0 0 0 1 1) := by
  refine ⟨erratum_thm1_printed_counterexample.2.2.2.2.2.2.1,
    erratum_thm1_printed_counterexample.2.2.2.2.2.2.2.1, ?_⟩
  have hprob : ∀ l n, IsProbabilityMeasure (detPxi l n) := fun l n ↦ by
    rw [detPxi_def]
    infer_instance
  have hconst : ∀ t : Fin 2, ∀ ω : QHetFedSeqSpace 1 detN 1 1 2 Unit Unit Unit,
      ‖detGradF (qhetFedIterFin detSg detQ detQ (1 / 2) 1 1 2 detW0 ω t.1
        (Nat.le_of_lt t.isLt))‖ ^ 2 = ((1 / 2 : ℝ) ^ (2 * t.1)) ^ 2 := by
    intro t ω
    rw [qhetFedIterFin_det_eq, detGradF_def, norm_smul, Real.norm_of_nonneg (by positivity),
      detW0_norm, mul_one]
    norm_num
  have hsum : (∑ t : Fin 2,
      ∫ ω : QHetFedSeqSpace 1 detN 1 1 2 Unit Unit Unit,
        ‖detGradF (qhetFedIterFin detSg detQ detQ (1 / 2) 1 1 2 detW0 ω t.1
          (Nat.le_of_lt t.isLt))‖ ^ 2
        ∂(qhetFedSeqMeasure detN 1 1 2 detPxi (Measure.dirac ()) (Measure.dirac ()))) =
      17 / 16 := by
    have hterm : ∀ t : Fin 2,
        ∫ ω : QHetFedSeqSpace 1 detN 1 1 2 Unit Unit Unit,
          ‖detGradF (qhetFedIterFin detSg detQ detQ (1 / 2) 1 1 2 detW0 ω t.1
            (Nat.le_of_lt t.isLt))‖ ^ 2
          ∂(qhetFedSeqMeasure detN 1 1 2 detPxi (Measure.dirac ()) (Measure.dirac ())) =
          ((1 / 2 : ℝ) ^ (2 * t.1)) ^ 2 := by
      intro t
      simp_rw [hconst t]
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp_rw [hterm, Fin.sum_univ_two]
    norm_num
  rw [hsum, detF_def, detW0_norm, qhetFedRateErrorPrinted_def]
  norm_num

/-- Every printed steady-state error (`qhetFedErrorPrinted`, `hierLocalErrorPrinted`,
`qhetFedRateErrorPrinted`) is strictly smaller than its true repaired bound whenever `C, N, L, μ,
σ^2, B, τ, γ > 0` and `q₁, q₂, G^2 ≥ 0`. -/
theorem erratum_error_strictly_larger {C N : ℕ} {L μ σsq B q₁ q₂ Gsq : ℝ} {τ γ : ℕ}
    (hC : 0 < C) (hN : 0 < N) (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 < σsq) (hB : 0 < B)
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hG : 0 ≤ Gsq) (hτ : 0 < τ) (hγ : 0 < γ) :
    qhetFedErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ <
      qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ ∧
    hierLocalErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ <
      hierLocalErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ ∧
    qhetFedRateErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ <
      qhetFedRateErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ := by
  have hC' : (0 : ℝ) < C := Nat.cast_pos.2 hC
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hτ' : (1 : ℝ) ≤ τ := Nat.one_le_cast.2 hτ
  have hγ' : (1 : ℝ) ≤ γ := Nat.one_le_cast.2 hγ
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_pos]
    have hdiff : qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ -
        qhetFedErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ =
        (3 / 4 : ℝ) * (L * μ ^ 2 * (σsq / B) *
          ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * ((τ : ℝ) * (((τ : ℝ) - 1) + 2 * γ)))) +
        (3 / 4 : ℝ) * (L * μ ^ 2 * (σsq / B) * (L * μ * ((γ : ℝ) * (γ - 1)))) +
        (1 / 2 : ℝ) * (L * μ ^ 2 * (σsq / B) * ((1 / N) * (τ + γ) * (1 + q₂) * (1 + q₁))) +
        (1 / 2 : ℝ) * (μ * (τ + γ) * Gsq) := by
      rw [qhetFedErrorRepaired_def, qhetFedErrorPrinted_def]
      ring
    rw [hdiff]
    have h1 : 0 ≤ (3 / 4 : ℝ) * (L * μ ^ 2 * (σsq / B) *
        ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * ((τ : ℝ) * (((τ : ℝ) - 1) + 2 * γ)))) := by
      have : (0 : ℝ) ≤ (τ : ℝ) - 1 + 2 * γ := by linarith
      positivity
    have h2 : 0 ≤ (3 / 4 : ℝ) * (L * μ ^ 2 * (σsq / B) * (L * μ * ((γ : ℝ) * (γ - 1)))) := by
      have : (0 : ℝ) ≤ (γ : ℝ) - 1 := by linarith
      positivity
    have h3 : 0 < (1 / 2 : ℝ) * (L * μ ^ 2 * (σsq / B) *
        ((1 / N) * (τ + γ) * (1 + q₂) * (1 + q₁))) := by positivity
    have h4 : 0 ≤ (1 / 2 : ℝ) * (μ * (τ + γ) * Gsq) := by positivity
    linarith
  · rw [← sub_pos]
    have hdiff : hierLocalErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ -
        hierLocalErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ =
        (3 / 4 : ℝ) * (L * μ ^ 2 * (σsq / B) *
          ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * (γ : ℝ) ^ 2 * ((τ : ℝ) * (τ - 1)))) +
        (L * μ ^ 2 * (σsq / B) * ((L * μ / N) * C * q₁ * γ ^ 2 * ((τ : ℝ) * (τ - 1)))) +
        (3 / 4 : ℝ) * (L * μ ^ 2 * (σsq / B) * (L * μ * (τ : ℝ) * ((γ : ℝ) * (γ - 1)))) +
        (1 / 2 : ℝ) * (L * μ ^ 2 * (σsq / B) * ((1 / N) * τ * γ * (1 + q₂) * (1 + q₁))) +
        (L * μ ^ 2 * (σsq / B) * ((1 / N) * τ * γ * (1 + q₂) * q₁)) +
        (1 / 2 : ℝ) * (μ * ((τ : ℝ) * γ) * Gsq) := by
      rw [hierLocalErrorRepaired_def, hierLocalErrorPrinted_def]
      ring
    rw [hdiff]
    have hτ1 : (0 : ℝ) ≤ (τ : ℝ) - 1 := by linarith
    have hγ1 : (0 : ℝ) ≤ (γ : ℝ) - 1 := by linarith
    have h4 : 0 < (1 / 2 : ℝ) * (L * μ ^ 2 * (σsq / B) *
        ((1 / N) * τ * γ * (1 + q₂) * (1 + q₁))) := by positivity
    have h1 : 0 ≤ (3 / 4 : ℝ) * (L * μ ^ 2 * (σsq / B) *
        ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * (γ : ℝ) ^ 2 * ((τ : ℝ) * (τ - 1)))) := by
      positivity
    have h2 : 0 ≤ L * μ ^ 2 * (σsq / B) * ((L * μ / N) * C * q₁ * γ ^ 2 * ((τ : ℝ) * (τ - 1))) :=
      by positivity
    have h3 : 0 ≤ (3 / 4 : ℝ) *
        (L * μ ^ 2 * (σsq / B) * (L * μ * (τ : ℝ) * ((γ : ℝ) * (γ - 1)))) := by
      positivity
    have h5 : 0 ≤ L * μ ^ 2 * (σsq / B) * ((1 / N) * τ * γ * (1 + q₂) * q₁) := by positivity
    have h6 : 0 ≤ (1 / 2 : ℝ) * (μ * ((τ : ℝ) * γ) * Gsq) := by positivity
    linarith
  · rw [← sub_pos, qhetFedRateErrorRepaired_def, qhetFedRateErrorPrinted_def]
    have hdiff :
        (2 * L ^ 2 * μ ^ 2 * (σsq / B) *
          ((C : ℝ) / (N : ℝ) * (1 + q₁) * (τ : ℝ) * (1 + ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ))) +
            (γ : ℝ) * ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ))) +
          2 * L * μ * (σsq / B) / (N : ℝ) * (1 + q₂) * (1 + q₁) + 2 * Gsq) -
        ((L ^ 2 * μ ^ 2 / 2) * (σsq / B) *
          ((C : ℝ) / (N : ℝ) * (1 + q₁) * (τ : ℝ) * (1 + ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ))) +
            (γ : ℝ) * ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ))) +
          L * μ * (σsq / B) * (1 / (N : ℝ)) * (1 + q₂) * (1 + q₁) + Gsq) =
        (3 / 2 : ℝ) * (L ^ 2 * μ ^ 2 * (σsq / B) *
          ((C : ℝ) / (N : ℝ) * (1 + q₁) * (τ : ℝ) * (((τ : ℝ) + 2 * (γ : ℝ) - 1) /
            ((τ : ℝ) + (γ : ℝ))) + (γ : ℝ) * ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ)))) +
        L * μ * (σsq / B) / (N : ℝ) * (1 + q₂) * (1 + q₁) + Gsq := by
      have hτγ : (τ : ℝ) + (γ : ℝ) ≠ 0 := by positivity
      field_simp [hN'.ne', hτγ]
      ring
    rw [hdiff]
    have hnum : (0 : ℝ) ≤ (τ : ℝ) + 2 * (γ : ℝ) - 1 := by linarith
    have hγ1 : (0 : ℝ) ≤ (γ : ℝ) - 1 := by linarith
    have hmid : 0 < L * μ * (σsq / B) / (N : ℝ) * (1 + q₂) * (1 + q₁) := by positivity
    have hleft : 0 ≤ (3 / 2 : ℝ) * (L ^ 2 * μ ^ 2 * (σsq / B) *
        ((C : ℝ) / (N : ℝ) * (1 + q₁) * (τ : ℝ) * (((τ : ℝ) + 2 * (γ : ℝ) - 1) /
          ((τ : ℝ) + (γ : ℝ))) + (γ : ℝ) * ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ)))) := by positivity
    linarith

/-- Assumption 4 boundary error: the paper allows `δ ≥ 0`, but at `δ = 0` (which holds on the
constant zero objective) `c = 1 - μ (τ + γ) · 0 = 1` gives `1 - c = 0` in the geometric factor
`(1 - c^T) / (1 - c)` and violates `TauCeti.IsPolyakLojasiewicz`. -/
theorem erratum_assumption4_zero_delta (μ : ℝ) (τ γ : ℕ) :
    (∀ _w : EuclideanSpace ℝ (Fin 1),
      2 * (0 : ℝ) * (0 - 0) ≤ ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2) ∧
    ¬ TauCeti.IsPolyakLojasiewicz 0 0 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ 0) (fun _ ↦ 0) ∧
    1 - (1 - μ * ((τ : ℝ) + (γ : ℝ)) * 0) = 0 := by
  refine ⟨fun _ ↦ by simp, fun h ↦ lt_irrefl (0 : ℝ) h.pos, by ring⟩

private lemma integrable_boolHalfMeasure {E : Type} [NormedAddCommGroup E]
    (f : Bool → E) : Integrable f boolHalfMeasure := by
  rw [boolHalfMeasure_def]
  have h12 : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hd : ∀ b : Bool, Integrable f (Measure.dirac b) := fun b ↦ integrable_dirac (by simp)
  exact ((hd true).smul_measure h12).add_measure ((hd false).smul_measure h12)

private lemma integral_boolHalfMeasure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂boolHalfMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  have h12 : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have htoReal : ((1 / 2 : ℝ≥0∞).toReal) = 1 / 2 := by norm_num
  have hd : ∀ b : Bool, Integrable f (Measure.dirac b) := fun b ↦ integrable_dirac (by simp)
  rw [boolHalfMeasure_def,
    integral_add_measure ((hd true).smul_measure h12) ((hd false).smul_measure h12),
    integral_smul_measure, integral_smul_measure, htoReal, integral_dirac, integral_dirac]

/-- `boolHalfMeasure` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_boolHalfMeasure : IsProbabilityMeasure boolHalfMeasure := by
  refine ⟨?_⟩
  rw [boolHalfMeasure_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, mul_one]
  simp only [one_div]
  exact ENNReal.inv_two_add_inv_two

/-- `boolQuantizer` is an unbiased quantizer with variance growth constant `q = 4`. -/
theorem isUnbiasedQuantizer_boolQuantizer :
    IsUnbiasedQuantizer boolHalfMeasure boolQuantizer 4 := by
  have hmeas : StronglyMeasurable (Function.uncurry boolQuantizer) := by
    have heq : Function.uncurry boolQuantizer =
        fun p : EuclideanSpace ℝ (Fin 1) × Bool ↦
          if p.2 then (3 : ℝ) • p.1 else (-1 : ℝ) • p.1 := by
      ext ⟨x, b⟩
      simp [Function.uncurry, boolQuantizer_def]
    rw [heq]
    refine Measurable.stronglyMeasurable ?_
    refine Measurable.ite (measurable_snd (measurableSet_singleton true)) ?_ ?_
    · exact ((continuous_const (y := (3 : ℝ))).smul continuous_fst).measurable
    · exact ((continuous_const (y := (-1 : ℝ))).smul continuous_fst).measurable
  refine ⟨by norm_num, hmeas, fun x ↦ integrable_boolHalfMeasure _,
    fun x ↦ integrable_boolHalfMeasure _, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [integral_boolHalfMeasure (boolQuantizer x), boolQuantizer_def, boolQuantizer_def]
    simp only [↓reduceIte, Bool.false_eq_true, smul_smul]
    rw [← add_smul]
    norm_num
  · rw [integral_boolHalfMeasure (fun b ↦ ‖boolQuantizer x b - x‖ ^ 2), boolQuantizer_def,
      boolQuantizer_def]
    simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul]
    have h1 : ‖(3 : ℝ) • x - x‖ = 2 * ‖x‖ := by
      rw [show (3 : ℝ) • x - x = (2 : ℝ) • x by module, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
    have h2 : ‖(-1 : ℝ) • x - x‖ = 2 * ‖x‖ := by
      rw [show (-1 : ℝ) • x - x = (-2 : ℝ) • x by module, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)]
    rw [h1, h2]
    linarith

private lemma hierLocalSeq_evalBool_mp (τ γ : ℕ) :
    MeasurePreserving (fun ω : HierLocalSeqSpace 1 detN τ γ 1 Unit Unit Bool ↦ (ω 0).2 0)
      (hierLocalSeqMeasure detN τ γ 1 detPxi (Measure.dirac ()) boolHalfMeasure)
      boolHalfMeasure := by
  have hprobBool : IsProbabilityMeasure boolHalfMeasure := isProbabilityMeasure_boolHalfMeasure
  have hprobPxi : ∀ l n, IsProbabilityMeasure (detPxi l n) := fun l n ↦ by
    rw [detPxi_def]
    infer_instance
  have h1 : MeasurePreserving
      (fun ω : HierLocalSeqSpace 1 detN τ γ 1 Unit Unit Bool ↦ ω 0)
      (hierLocalSeqMeasure detN τ γ 1 detPxi (Measure.dirac ()) boolHalfMeasure)
      (hierLocalRoundMeasure detN τ γ detPxi (Measure.dirac ()) boolHalfMeasure) := by
    rw [hierLocalSeqMeasure_def]
    exact measurePreserving_eval
      (fun _ : Fin 1 ↦ hierLocalRoundMeasure detN τ γ detPxi (Measure.dirac ()) boolHalfMeasure)
      (0 : Fin 1)
  have h2 : MeasurePreserving
      (fun r : HierLocalRoundSpace 1 detN τ γ Unit Unit Bool ↦ r.2)
      (hierLocalRoundMeasure detN τ γ detPxi (Measure.dirac ()) boolHalfMeasure)
      (Measure.pi fun _ : Fin 1 ↦ boolHalfMeasure) := by
    rw [hierLocalRoundMeasure_def]
    exact measurePreserving_snd
  have h3 : MeasurePreserving (fun u : Fin 1 → Bool ↦ u 0)
      (Measure.pi fun _ : Fin 1 ↦ boolHalfMeasure) boolHalfMeasure :=
    measurePreserving_eval (fun _ : Fin 1 ↦ boolHalfMeasure) (0 : Fin 1)
  exact h3.comp (h2.comp h1)

private lemma hierLocalIterFin_bool_eq (τ γ : ℕ) (μ : ℝ) (w₀ : EuclideanSpace ℝ (Fin 1))
    (ω : HierLocalSeqSpace 1 detN τ γ 1 Unit Unit Bool) :
    hierLocalIterFin detSg detQ boolQuantizer μ τ γ 1 w₀ ω 1 le_rfl =
      ((1 : ℝ) + (if (ω 0).2 0 then (3 : ℝ) else -1) * ((1 - μ) ^ (τ * γ) - 1)) • w₀ := by
  rw [hierLocalIterFin_succ, hierLocalIterFin_zero, hierLocalRoundAt_def, hierLocalRound_def]
  simp only [totalDevices_finOne, Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul,
    hierLocalClusterTraj_det_eq, boolQuantizer_def]
  rw [show ((1 - μ) ^ (τ * γ)) • w₀ - w₀ = ((1 - μ) ^ (τ * γ) - 1) • w₀ by
      rw [sub_smul, one_smul],
    smul_smul]
  nth_rw 1 [← one_smul ℝ w₀]
  rw [← add_smul]
  rfl

/-- Lemma 1 printed counterexample (`hierLocalStepCondPrinted`, Eq. 494): at `τ = 2, γ = 5,
μ = 1/12`, `hierLocalStepCondPrinted` holds (`1/36 ≥ 0`) and `0 ≤ c̄ = 1/6 < 1`, yet the printed
Lemma 1 optimality gap bound fails (`(11/12)^20 / 2 > 1/12`). -/
theorem erratum_lemma1_printed_counterexample :
    hierLocalStepCondPrinted 1 1 (1 / 12) 0 0 2 5 ∧
    (0 ≤ 1 - (1 / 12 : ℝ) * ((2 : ℝ) * 5) * 1 ∧ 1 - (1 / 12 : ℝ) * ((2 : ℝ) * 5) * 1 < 1) ∧
    ¬ (∫ ω : HierLocalSeqSpace 1 detN 2 5 1 Unit Unit Unit,
        (detF (hierLocalIterFin detSg detQ detQ (1 / 12) 2 5 1 detW0 ω 1 le_rfl) - 0)
        ∂(hierLocalSeqMeasure detN 2 5 1 detPxi (Measure.dirac ()) (Measure.dirac ())) ≤
      (1 - (1 / 12 : ℝ) * ((2 : ℝ) * 5) * 1) ^ 1 * (detF detW0 - 0) +
        ((1 - (1 - (1 / 12 : ℝ) * ((2 : ℝ) * 5) * 1) ^ 1) /
          (1 - (1 - (1 / 12 : ℝ) * ((2 : ℝ) * 5) * 1))) *
          hierLocalErrorPrinted 1 (totalDevices detN) 1 (1 / 12) 0 1 0 0 0 2 5) := by
  refine ⟨by rw [hierLocalStepCondPrinted_def]; norm_num, by norm_num, ?_⟩
  have hprob : ∀ l n, IsProbabilityMeasure (detPxi l n) := fun l n ↦ by
    rw [detPxi_def]
    infer_instance
  have hconst : ∀ ω : HierLocalSeqSpace 1 detN 2 5 1 Unit Unit Unit,
      detF (hierLocalIterFin detSg detQ detQ (1 / 12) 2 5 1 detW0 ω 1 le_rfl) - 0 =
        (1 / 2 : ℝ) * ((11 / 12 : ℝ) ^ 10) ^ 2 := by
    intro ω
    rw [hierLocalIterFin_det_eq, detF_def, norm_smul, Real.norm_of_nonneg (by positivity),
      detW0_norm, mul_one]
    norm_num
  simp_rw [hconst]
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul, detF_def, detW0_norm,
    hierLocalErrorPrinted_def]
  norm_num

/-- Lemma 1 printed counterexample with `boolQuantizer` (`q₂ = 4`): at `τ = 2, γ = 5,
μ = 5/252`, `hierLocalStepCondPrinted` holds (`1/15876 ≥ 0`) and `0 ≤ c̄ < 1`, yet the printed
Lemma 1 bound fails under `boolHalfMeasure`. -/
theorem erratum_lemma1_quantized_printed_counterexample :
    IsProbabilityMeasure boolHalfMeasure ∧
    IsUnbiasedQuantizer boolHalfMeasure boolQuantizer 4 ∧
    hierLocalStepCondPrinted 1 1 (5 / 252) 0 4 2 5 ∧
    (0 ≤ 1 - (5 / 252 : ℝ) * ((2 : ℝ) * 5) * 1 ∧ 1 - (5 / 252 : ℝ) * ((2 : ℝ) * 5) * 1 < 1) ∧
    ¬ (∫ ω : HierLocalSeqSpace 1 detN 2 5 1 Unit Unit Bool,
        (detF (hierLocalIterFin detSg detQ boolQuantizer (5 / 252) 2 5 1 detW0 ω 1 le_rfl) - 0)
        ∂(hierLocalSeqMeasure detN 2 5 1 detPxi (Measure.dirac ()) boolHalfMeasure) ≤
      (1 - (5 / 252 : ℝ) * ((2 : ℝ) * 5) * 1) ^ 1 * (detF detW0 - 0) +
        ((1 - (1 - (5 / 252 : ℝ) * ((2 : ℝ) * 5) * 1) ^ 1) /
          (1 - (1 - (5 / 252 : ℝ) * ((2 : ℝ) * 5) * 1))) *
          hierLocalErrorPrinted 1 (totalDevices detN) 1 (5 / 252) 0 1 0 4 0 2 5) := by
  refine ⟨isProbabilityMeasure_boolHalfMeasure, isUnbiasedQuantizer_boolQuantizer,
    by rw [hierLocalStepCondPrinted_def]; norm_num, by norm_num, ?_⟩
  let fBool : Bool → ℝ := fun b ↦
    (1 / 2 : ℝ) * ((1 : ℝ) + (if b then (3 : ℝ) else -1) *
      ((1 - (5 / 252 : ℝ)) ^ 10 - 1)) ^ 2
  have hcomp :
      (fun ω : HierLocalSeqSpace 1 detN 2 5 1 Unit Unit Bool ↦
        detF (hierLocalIterFin detSg detQ boolQuantizer (5 / 252) 2 5 1 detW0 ω 1 le_rfl) - 0) =
      fun ω ↦ fBool ((ω 0).2 0) := by
    ext ω
    rw [hierLocalIterFin_bool_eq, detF_def, norm_smul, Real.norm_eq_abs, detW0_norm, mul_one,
      sq_abs, sub_zero]
  have hmp := hierLocalSeq_evalBool_mp 2 5
  have hint_eq :
      ∫ ω : HierLocalSeqSpace 1 detN 2 5 1 Unit Unit Bool, fBool ((ω 0).2 0)
        ∂(hierLocalSeqMeasure detN 2 5 1 detPxi (Measure.dirac ()) boolHalfMeasure) =
      (1 / 2 : ℝ) * fBool true + (1 / 2 : ℝ) * fBool false := by
    have h1 := integral_map hmp.measurable.aemeasurable
      (hmp.map_eq ▸ (integrable_boolHalfMeasure fBool).aestronglyMeasurable)
    rw [hmp.map_eq] at h1
    rw [← h1, integral_boolHalfMeasure fBool, smul_eq_mul, smul_eq_mul]
  rw [hcomp, hint_eq, detF_def, detW0_norm, hierLocalErrorPrinted_def]
  dsimp only [fBool]
  norm_num

/-- Algorithm 2 line 592 typo: `alg2CloudUpdatePrinted` divides by `N l` instead of
`totalDevices N`, giving `single 0 (5/2) ≠ single 0 1` on `N = ![2, 3]`. -/
theorem erratum_alg2_cloud_update :
    let N : Fin 2 → ℕ := ![2, 3]
    let z : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    alg2CloudUpdatePrinted 0 N z 0 = EuclideanSpace.single 0 (5 / 2 : ℝ) ∧
    alg2CloudUpdateRepaired 0 N z = EuclideanSpace.single 0 (1 : ℝ) ∧
    alg2CloudUpdatePrinted 0 N z 0 ≠ alg2CloudUpdateRepaired 0 N z := by
  intro N z
  have hsum : ∑ j : Fin 2, (N j : ℝ) • z j = (5 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := by
    rw [Fin.sum_univ_two]
    simp only [N, z, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, ← add_smul]
    norm_num
  have htot : totalDevices N = 5 := by
    rw [totalDevices_def, Fin.sum_univ_two]
    simp [N]
  have hp : alg2CloudUpdatePrinted 0 N z 0 = EuclideanSpace.single 0 (5 / 2 : ℝ) := by
    rw [alg2CloudUpdatePrinted_def, zero_add, hsum, smul_smul]
    simp only [N, Matrix.cons_val_zero, Nat.cast_ofNat]
    apply PiLp.ext
    intro i
    fin_cases i
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    norm_num
  have hr : alg2CloudUpdateRepaired 0 N z = EuclideanSpace.single 0 (1 : ℝ) := by
    rw [alg2CloudUpdateRepaired_def, zero_add, hsum, htot, smul_smul]
    norm_num
  refine ⟨hp, hr, ?_⟩
  rw [hp, hr]
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  simp only [PiLp.single_apply, ↓reduceIte] at h0
  norm_num at h0

/-- Section III unconditional positivity claim fails outside `(3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)`:
at `τ = 2, γ = 2` (`q₁ = 1`), `deltaQ1Printed < 0`, `deltaQ1Repaired < 0`, and
`errorIncreasePrinted < 0`, while at `τ = 1, γ = 1` every term is strictly negative. -/
theorem erratum_section3_unconditional_pos_false :
    deltaQ1Printed 1 1 1 1 1 1 0 2 2 = -1 / 2 ∧
    deltaQ1Repaired 1 1 1 1 1 1 0 2 2 = -2 ∧
    deltaQ2Printed 1 1 1 1 1 0 0 2 2 = 0 ∧
    deltaHetPrinted 1 1 2 2 = 0 ∧
    errorIncreasePrinted 2 2 1 1 1 1 1 0 0 2 2 = -1 / 2 ∧
    errorIncreasePrinted 2 2 1 1 1 1 1 0 0 2 2 < 0 ∧
    deltaQ1Printed 1 1 1 1 1 1 0 1 1 < 0 ∧
    deltaQ2Printed 1 1 1 1 1 0 0 1 1 < 0 ∧
    deltaHetPrinted 1 1 1 1 < 0 ∧
    errorIncreasePrinted 1 1 1 1 1 1 0 0 1 1 1 < 0 := by
  simp only [deltaQ1Printed_def, deltaQ1Repaired_def, deltaQ2Printed_def, deltaHetPrinted_def,
    errorIncreasePrinted_def, hierLocalErrorPrinted_def, qhetFedErrorPrinted_def]
  norm_num

/-- Section IV candidate set failure (degenerate `a₀ = b₀ = 0`): at `K = 4/3, r = 1, A = 5`,
both quadratic roots evaluate (via division by zero) to `0 ∉ [1, 2]`, while `optJ` is strictly
smaller at the missing right endpoint `τ = 2` than at `τ = 1` (`8/3 < 7/2`). -/
theorem erratum_section4_candidate_degenerate :
    optQuadA (4 / 3) 1 = 0 ∧
    optQuadB (4 / 3) 1 5 = 0 ∧
    (0 : ℝ) ∉ Set.Icc (1 : ℝ) ((5 - 1) / (1 + 1)) ∧
    optJ (4 / 3) 1 5 2 = 8 / 3 ∧
    optJ (4 / 3) 1 5 1 = 7 / 2 ∧
    optJ (4 / 3) 1 5 2 < optJ (4 / 3) 1 5 1 ∧
    IsMinOn (optJ (4 / 3) 1 5) (Set.Icc (1 : ℝ) ((5 - 1) / (1 + 1))) 2 := by
  refine ⟨by rw [optQuadA_def]; norm_num, by rw [optQuadB_def]; norm_num, by norm_num,
    by rw [optJ_def]; norm_num, by rw [optJ_def]; norm_num,
    by rw [optJ_def, optJ_def]; norm_num, fun τ hτ ↦ ?_⟩
  change optJ (4 / 3) 1 5 2 ≤ optJ (4 / 3) 1 5 τ
  have hτ1 : 1 ≤ τ := hτ.1
  have hτ2 : τ ≤ 2 := by linarith [hτ.2]
  have hden : 0 < 5 - τ := by linarith
  rw [optJ_def, optJ_def, ← sub_nonneg]
  simp only [one_mul]
  have hid :
      ((1 - (1 + τ) / (5 - τ)) * ((4 / 3 - 1 - 1) * τ + 5) + 4 / 3 * τ) -
      ((1 - (1 + 2) / (5 - 2)) * ((4 / 3 - 1 - 1) * 2 + 5) + 4 / 3 * 2) =
      10 * (2 - τ) / (3 * (5 - τ)) := by
    field_simp [hden.ne']
    ring
  rw [hid]
  have h2τ : 0 ≤ 2 - τ := by linarith
  positivity

/-- Section IV candidate set failure (missing right endpoint): at `K = 1/2, r = 1, A = 5`,
`a₀ = -5/2 ≠ 0` and `b₀^2 - 4 a₀ c₀ = 150 ≥ 0`, yet both quadratic roots lie strictly above `2`,
while `optJ` attains its unique minimum on `[1, 2]` at the omitted right endpoint `τ = 2`
(`1 < 9/4`). -/
theorem erratum_section4_candidate_missing_endpoint :
    optQuadA (1 / 2) 1 = -5 / 2 ∧
    optQuadA (1 / 2) 1 ≠ 0 ∧
    0 ≤ optQuadB (1 / 2) 1 5 ^ 2 - 4 * optQuadA (1 / 2) 1 * optQuadC (1 / 2) 1 5 ∧
    (-optQuadB (1 / 2) 1 5 +
      Real.sqrt (optQuadB (1 / 2) 1 5 ^ 2 - 4 * optQuadA (1 / 2) 1 * optQuadC (1 / 2) 1 5)) /
      (2 * optQuadA (1 / 2) 1) ∉ Set.Icc (1 : ℝ) ((5 - 1) / (1 + 1)) ∧
    (-optQuadB (1 / 2) 1 5 -
      Real.sqrt (optQuadB (1 / 2) 1 5 ^ 2 - 4 * optQuadA (1 / 2) 1 * optQuadC (1 / 2) 1 5)) /
      (2 * optQuadA (1 / 2) 1) ∉ Set.Icc (1 : ℝ) ((5 - 1) / (1 + 1)) ∧
    IsMinOn (optJ (1 / 2) 1 5) (Set.Icc (1 : ℝ) ((5 - 1) / (1 + 1))) 2 ∧
    optJ (1 / 2) 1 5 2 < optJ (1 / 2) 1 5 1 := by
  have ha : optQuadA (1 / 2) 1 = -5 / 2 := by rw [optQuadA_def]; norm_num
  have hb : optQuadB (1 / 2) 1 5 = 25 := by rw [optQuadB_def]; norm_num
  have hc : optQuadC (1 / 2) 1 5 = -95 / 2 := by rw [optQuadC_def]; norm_num
  have hdisc_eq :
      optQuadB (1 / 2) 1 5 ^ 2 - 4 * optQuadA (1 / 2) 1 * optQuadC (1 / 2) 1 5 = 150 := by
    rw [ha, hb, hc]; norm_num
  have hsqrt_lt : Real.sqrt 150 < 15 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt_nn : 0 ≤ Real.sqrt 150 := Real.sqrt_nonneg 150
  refine ⟨ha, by rw [ha]; norm_num, by rw [hdisc_eq]; norm_num, ?_, ?_, fun τ hτ ↦ ?_,
    by rw [optJ_def, optJ_def]; norm_num⟩
  · rw [hdisc_eq, ha, hb]
    intro hmem
    have hle : (-25 + Real.sqrt 150) / (2 * (-5 / 2 : ℝ)) ≤ 2 := by linarith [hmem.2]
    rw [div_le_iff_of_neg (by norm_num)] at hle
    linarith
  · rw [hdisc_eq, ha, hb]
    intro hmem
    have hle : (-25 - Real.sqrt 150) / (2 * (-5 / 2 : ℝ)) ≤ 2 := by linarith [hmem.2]
    rw [div_le_iff_of_neg (by norm_num)] at hle
    linarith
  · change optJ (1 / 2) 1 5 2 ≤ optJ (1 / 2) 1 5 τ
    have hτ2 : τ ≤ 2 := by linarith [hτ.2]
    have hden : 0 < 5 - τ := by linarith
    rw [optJ_def, optJ_def, ← sub_nonneg]
    simp only [one_mul]
    have hid :
        ((1 - (1 + τ) / (5 - τ)) * ((1 / 2 - 1 - 1) * τ + 5) + 1 / 2 * τ) -
        ((1 - (1 + 2) / (5 - 2)) * ((1 / 2 - 1 - 1) * 2 + 5) + 1 / 2 * 2) =
        5 * (2 - τ) * (3 - τ) / (2 * (5 - τ)) := by
      field_simp [hden.ne']
      ring
    rw [hid]
    have h2τ : 0 ≤ 2 - τ := by linarith
    have h3τ : 0 ≤ 3 - τ := by linarith
    positivity

/-- Appendix Eq. (867) error: `‖a + b‖^2 ≤ ‖a‖^2 + ‖b‖^2` is false without the factor of `2`
from Young's inequality (`4 > 2`). -/
theorem erratum_appendix_sq_norm_add :
    ∃ a b : EuclideanSpace ℝ (Fin 1), ‖a‖ ^ 2 + ‖b‖ ^ 2 < ‖a + b‖ ^ 2 := by
  refine ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, ?_⟩
  rw [← two_smul ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), norm_smul,
    Real.norm_of_nonneg (by norm_num), PiLp.norm_single]
  norm_num

/-- Appendix Eq. (977) error: cross-stage gradient sums are not orthogonal (`81/625 ≠ 41/625`). -/
theorem erratum_appendix_orthogonality_false :
    let w₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let μ : ℝ := 1 / 5
    ‖μ • detGradF w₀ + μ • detGradF (w₀ - μ • detGradF w₀)‖ ^ 2 ≠
      ‖μ • detGradF w₀‖ ^ 2 + ‖μ • detGradF (w₀ - μ • detGradF w₀)‖ ^ 2 := by
  intro w₀ μ
  have hw0 : ‖w₀‖ = 1 := by
    dsimp only [w₀]
    rw [PiLp.norm_single]
    norm_num
  have h1 : w₀ - μ • detGradF w₀ = ((4 / 5 : ℝ)) • w₀ := by
    rw [detGradF_def]
    nth_rw 1 [← one_smul ℝ w₀]
    rw [← sub_smul]
    simp only [μ]
    norm_num
  have hsum : μ • detGradF w₀ + μ • detGradF (w₀ - μ • detGradF w₀) = ((9 / 25 : ℝ)) • w₀ := by
    rw [h1, detGradF_def, detGradF_def, smul_smul, ← add_smul]
    norm_num [μ]
  rw [hsum, h1, detGradF_def, detGradF_def, smul_smul, norm_smul, norm_smul, norm_smul, hw0]
  norm_num [μ]

end ErrataProofs

end Papers.arxiv_2403_01540

end
