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
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2403_01540.HierLocalProbability
public import Papers.arxiv_2403_01540.QHetFedProbability
public import Papers.arxiv_2403_01540.SystemAndAlgorithms

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2403_01540.HierLocalDriftSum
import Papers.arxiv_2403_01540.HierLocalExpectation
import Papers.arxiv_2403_01540.HierLocalRoundVariance
import Papers.arxiv_2403_01540.ProbabilityTools
import Papers.arxiv_2403_01540.QHetFedSeqRegularity

/-!
# One-Round Descent and Multi-Round Convergence for `Hier-Local-QSGD`

Formalizes Lemma 1 of `arXiv:2403.01540v1`: one-round expected objective descent
(`hierLocal_oneRound_descent_general`, `hierLocal_oneRound_descent`), Polyak–Łojasiewicz
optimality gap contraction (`hierLocal_oneRound_pl_descent`), and multi-round convergence bounds
(`hierLocal_convergence_sum`, `hierLocal_convergence`, `hierLocal_convergence_of_isMin`,
`hierLocal_convergence_randomInit`, `hierLocal_convergence_iter`) under the repaired learning-rate
condition `hierLocalStepCondRepaired` and repaired steady-state error `hierLocalErrorRepaired`,
verified under standard Lean axioms.

From `IEEEIoTJournal_QHetFed.tex` (`arXiv:2403.01540v1`),
Section III (`Algorithm 2`, `Lemma 1`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_01540

section HierLocalDescentAndConvergence

/-- General one-round objective descent bound for `Hier-Local-QSGD` before imposing step-size
bounds. -/
theorem hierLocal_oneRound_descent_general {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    (hC : 0 < C) (hN : ∀ l : Fin C, 0 < N l)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ q₂ Gsq : ℝ}
    (hsmoothF : TauCeti.HasLipschitzGrad L F gradF)
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (hhet : HasHeterogeneityBound gradF g Gsq)
    {μ : ℝ} (hμ : 0 ≤ μ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
      F (hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω)
      ∂(hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂) - F w₀ ≤
    -(μ * ((τ : ℝ) * (γ : ℝ)) / 2) * ‖gradF w₀‖ ^ 2 -
    (μ / (2 * (totalDevices N : ℝ))) *
      (1 - 2 * L ^ 2 * μ ^ 2 *
          (2 * (γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) + 2 * (γ : ℝ) * ((γ : ℝ) - 1) +
            4 * q₁ * (τ : ℝ) * (γ : ℝ) ^ 2 * maxInvClusterSize N) -
        2 * L * μ *
          ((τ : ℝ) * (γ : ℝ) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
            2 * (1 + q₂) * q₁ * (γ : ℝ) / (totalDevices N : ℝ))) *
      (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
        ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
          ‖g l n (qhetFedLocalTraj (sg l n) μ γ
            (hierLocalClusterTraj sg Q₁ μ τ γ w₀
              (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
              l i.1 (Nat.le_of_lt i.isLt))
            (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
          ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁)) +
    hierLocalErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ := by
  let PRound := hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂
  let PStage := Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁
  let vLoc : (l : Fin C) → Fin (N l) → Fin τ →
      (Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) → Fin γ → EuclideanSpace ℝ (Fin d) :=
    fun l n i ωStage j ↦ qhetFedLocalTraj (sg l n) μ γ
      (hierLocalClusterTraj sg Q₁ μ τ γ w₀
        (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
        l i.1 (Nat.le_of_lt i.isLt))
      (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt)
  have hNpos : 0 < totalDevices N := totalDevices_pos hC hN
  have hNtot_ne : (totalDevices N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  obtain ⟨_, hw₁_L2⟩ :=
    memLp_hierLocalRoundAt Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ w₀
  have hdiff_L2 : MemLp (fun ω ↦ hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀) 2 PRound :=
    hw₁_L2.sub (memLp_const w₀)
  have hint_F1 : Integrable (fun ω ↦ F (hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω)) PRound :=
    integrable_loss_hierLocalRoundAt Pξ PQ₁ PQ₂ hsmoothF Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ w₀
  have hint_in : Integrable (fun ω ↦
      ⟪gradF w₀, hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀⟫_ℝ) PRound :=
    (innerSL ℝ (gradF w₀)).integrable_comp (hdiff_L2.integrable one_le_two)
  have hint_sq : Integrable (fun ω ↦
      L / 2 * ‖hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ ^ 2) PRound :=
    (hdiff_L2.integrable_norm_pow (by norm_num)).const_mul _
  have hsmooth_int :
      ∫ ω, F (hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω) ∂PRound ≤
      F w₀ + ∫ ω, ⟪gradF w₀, hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀⟫_ℝ ∂PRound +
      (L / 2) * ∫ ω, ‖hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ ^ 2 ∂PRound := by
    have hm :
        ∫ ω, F (hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω) ∂PRound ≤
        ∫ ω, (F w₀ + ⟪gradF w₀, hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀⟫_ℝ +
          L / 2 * ‖hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ ^ 2) ∂PRound :=
      integral_mono hint_F1 (((integrable_const (F w₀)).add hint_in).add hint_sq)
        fun ω ↦ hsmoothF.apply_le_add_inner_add_div_norm_sq w₀
          (hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω)
    have hint_in1 : Integrable (fun ω ↦
        F w₀ + ⟪gradF w₀, hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀⟫_ℝ) PRound :=
      (integrable_const (F w₀)).add hint_in
    refine hm.trans_eq ?_
    rw [integral_add hint_in1 hint_sq,
      integral_add (integrable_const (F w₀)) hint_in, integral_const, integral_const_mul]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  have hcomm_in :
      (∫ ω, ⟪gradF w₀, hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀⟫_ℝ ∂PRound) =
      ⟪gradF w₀, ∫ ω, (hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀) ∂PRound⟫_ℝ :=
    (innerSL ℝ (gradF w₀)).integral_comp_comm (hdiff_L2.integrable one_le_two)
  have hsub_eq :=
    integral_hierLocalRoundAt_sub Pξ PQ₁ PQ₂ hN Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ w₀
  have hinner_eq :
      ⟪gradF w₀, ∫ ω, (hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀) ∂PRound⟫_ℝ =
      -(μ / (totalDevices N : ℝ)) *
        (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
          ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
            ⟪gradF w₀, g l n (vLoc l n i ωStage j)⟫_ℝ ∂PStage) := by
    rw [hsub_eq, inner_neg_right, inner_smul_right, inner_smul_right, ← mul_assoc,
      ← div_eq_mul_inv, neg_mul]
    congr 1
    congr 1
    change (innerSL ℝ (gradF w₀)) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hg_L2 :=
      (memLp_hierLocal_stage_grad Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀ l n i j).2
    exact ((innerSL ℝ (gradF w₀)).integral_comp_comm (hg_L2.integrable one_le_two)).symm
  have hpolar : ∀ (l : Fin C) (n : Fin (N l)) (i : Fin τ) (j : Fin γ),
      ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
        ⟪gradF w₀, g l n (vLoc l n i ωStage j)⟫_ℝ ∂PStage =
      (‖gradF w₀‖ ^ 2 +
        ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
          ‖g l n (vLoc l n i ωStage j)‖ ^ 2 ∂PStage -
        ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
          ‖gradF w₀ - g l n (vLoc l n i ωStage j)‖ ^ 2 ∂PStage) / 2 := by
    intro l n i j
    have hg_L2 :=
      (memLp_hierLocal_stage_grad Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀ l n i j).2
    have hint_gn : Integrable (fun ωStage ↦ ‖g l n (vLoc l n i ωStage j)‖ ^ 2) PStage :=
      hg_L2.integrable_norm_pow (by norm_num)
    have hint1 : Integrable (fun ωStage ↦
        ‖gradF w₀‖ ^ 2 + ‖g l n (vLoc l n i ωStage j)‖ ^ 2) PStage :=
      (integrable_const _).add hint_gn
    have hint2 : Integrable (fun ωStage ↦
        ‖gradF w₀ - g l n (vLoc l n i ωStage j)‖ ^ 2) PStage :=
      ((memLp_const (gradF w₀)).sub hg_L2).integrable_norm_pow (by norm_num)
    have hpt : (fun ωStage ↦ ⟪gradF w₀, g l n (vLoc l n i ωStage j)⟫_ℝ) =
        fun ωStage ↦ ((‖gradF w₀‖ ^ 2 + ‖g l n (vLoc l n i ωStage j)‖ ^ 2) -
          ‖gradF w₀ - g l n (vLoc l n i ωStage j)‖ ^ 2) / 2 := by
      funext ωStage
      exact real_inner_eq_norm_sq_sub _ _
    rw [hpt, integral_div, integral_sub hint1 hint2,
      integral_add (integrable_const _) hint_gn, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  have hdiff : ∀ (l : Fin C) (n : Fin (N l)) (i : Fin τ) (j : Fin γ),
      ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
        ‖gradF w₀ - g l n (vLoc l n i ωStage j)‖ ^ 2 ∂PStage ≤
      2 * Gsq + 2 * L ^ 2 * ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
        ‖vLoc l n i ωStage j - w₀‖ ^ 2 ∂PStage := by
    intro l n i j
    have hv_L2 := (memLp_hierLocalLocalTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀ l n i
      j.1 (Nat.le_of_lt j.isLt)).2
    have hg_L2 :=
      (memLp_hierLocal_stage_grad Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀ l n i j).2
    have hint_L : Integrable (fun ωStage ↦
        ‖gradF w₀ - g l n (vLoc l n i ωStage j)‖ ^ 2) PStage :=
      ((memLp_const (gradF w₀)).sub hg_L2).integrable_norm_pow (by norm_num)
    have hint_R2 : Integrable (fun ωStage ↦
        2 * L ^ 2 * ‖vLoc l n i ωStage j - w₀‖ ^ 2) PStage :=
      ((hv_L2.sub (memLp_const w₀)).integrable_norm_pow (by norm_num)).const_mul _
    have hint_R : Integrable (fun ωStage ↦
        2 * Gsq + 2 * L ^ 2 * ‖vLoc l n i ωStage j - w₀‖ ^ 2) PStage :=
      (integrable_const _).add hint_R2
    have hm_int := integral_mono hint_L hint_R fun ωStage ↦ by
      have heq : gradF w₀ - g l n (vLoc l n i ωStage j) =
          (gradF w₀ - g l n w₀) + (g l n w₀ - g l n (vLoc l n i ωStage j)) := by abel
      rw [heq]
      have hy := sq_norm_add_le (gradF w₀ - g l n w₀)
        (g l n w₀ - g l n (vLoc l n i ωStage j))
      have hlip : ‖g l n w₀ - g l n (vLoc l n i ωStage j)‖ ^ 2 ≤
          L ^ 2 * ‖vLoc l n i ωStage j - w₀‖ ^ 2 := by
        have h1 := hg_lip l n w₀ (vLoc l n i ωStage j)
        rw [norm_sub_rev w₀ _] at h1
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
      linarith [hhet.2 l n w₀]
    refine hm_int.trans_eq ?_
    rw [integral_add (integrable_const _) hint_R2, integral_const, integral_const_mul]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  have hsum_card_one : (∑ _l : Fin C, ∑ _n : Fin (N _l), (1 : ℝ)) = (totalDevices N : ℝ) := by
    rw [totalDevices_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hdiff_sum :
      (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
        ∫ ωStage, ‖gradF w₀ - g l n (vLoc l n i ωStage j)‖ ^ 2 ∂PStage) ≤
      2 * (totalDevices N : ℝ) * ((τ : ℝ) * (γ : ℝ)) * Gsq +
      2 * L ^ 2 * (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
        ∫ ωStage, ‖vLoc l n i ωStage j - w₀‖ ^ 2 ∂PStage) := by
    have hle1 :
        (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
          ∫ ωStage, ‖gradF w₀ - g l n (vLoc l n i ωStage j)‖ ^ 2 ∂PStage) ≤
        ∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
          (2 * Gsq + 2 * L ^ 2 * ∫ ωStage, ‖vLoc l n i ωStage j - w₀‖ ^ 2 ∂PStage) :=
      Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun n _ ↦
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hdiff l n i j
    refine hle1.trans_eq ?_
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hG_sum :
        (∑ l : Fin C, (N l : ℝ) * ((τ : ℝ) * ((γ : ℝ) * (2 * Gsq)))) =
        2 * (totalDevices N : ℝ) * ((τ : ℝ) * (γ : ℝ)) * Gsq := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, ← totalDevices_def]
      ring
    rw [hG_sum]
  have hdrift := sum_integral_hierLocalDrift_sq Pξ PQ₁ hN Q₁ hsg hQ₁ hg_lip μ τ γ w₀
  have hinner_le :
      ∫ ω, ⟪gradF w₀, hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀⟫_ℝ ∂PRound ≤
      -(μ * ((τ : ℝ) * (γ : ℝ)) / 2) * ‖gradF w₀‖ ^ 2 -
      (μ / (2 * (totalDevices N : ℝ))) *
        (1 - 2 * L ^ 2 * μ ^ 2 *
          (2 * (γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) + 2 * (γ : ℝ) * ((γ : ℝ) - 1) +
            4 * q₁ * (τ : ℝ) * (γ : ℝ) ^ 2 * maxInvClusterSize N)) *
        (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
          ∫ ωStage, ‖g l n (vLoc l n i ωStage j)‖ ^ 2 ∂PStage) +
      (L ^ 2 * μ ^ 3 / (totalDevices N : ℝ) *
        ((C : ℝ) * (1 + 2 * q₁) * (γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) +
          (totalDevices N : ℝ) * (τ : ℝ) * (γ : ℝ) * ((γ : ℝ) - 1)) * varBound +
       μ * ((τ : ℝ) * (γ : ℝ)) * Gsq) := by
    rw [hcomm_in, hinner_eq]
    have hrew_sum :
        (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
          ∫ ωStage, ⟪gradF w₀, g l n (vLoc l n i ωStage j)⟫_ℝ ∂PStage) =
        ((totalDevices N : ℝ) * ((τ : ℝ) * (γ : ℝ)) * ‖gradF w₀‖ ^ 2 +
          (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
            ∫ ωStage, ‖g l n (vLoc l n i ωStage j)‖ ^ 2 ∂PStage) -
          (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
            ∫ ωStage, ‖gradF w₀ - g l n (vLoc l n i ωStage j)‖ ^ 2 ∂PStage)) / 2 := by
      have hpt : ∀ (l : Fin C) (n : Fin (N l)),
          (∑ i : Fin τ, ∑ j : Fin γ,
            ∫ ωStage, ⟪gradF w₀, g l n (vLoc l n i ωStage j)⟫_ℝ ∂PStage) =
          (((τ : ℝ) * (γ : ℝ)) * ‖gradF w₀‖ ^ 2 * (1 : ℝ) +
           (∑ i : Fin τ, ∑ j : Fin γ,
             ∫ ωStage, ‖g l n (vLoc l n i ωStage j)‖ ^ 2 ∂PStage) -
           (∑ i : Fin τ, ∑ j : Fin γ,
             ∫ ωStage, ‖gradF w₀ - g l n (vLoc l n i ωStage j)‖ ^ 2 ∂PStage)) / 2 := by
        intro l n
        simp_rw [hpolar l n, ← Finset.sum_div, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      simp_rw [hpt, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsum_card_one]
      ring
    have hdiff_all := hdiff_sum.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hdrift (by positivity)))
    have hpref_nn : 0 ≤ μ / (2 * (totalDevices N : ℝ)) := by positivity
    rw [hrew_sum]
    have hmul_eq :
        -(μ / (totalDevices N : ℝ)) *
          (((totalDevices N : ℝ) * ((τ : ℝ) * (γ : ℝ)) * ‖gradF w₀‖ ^ 2 +
            (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
              ∫ ωStage, ‖g l n (vLoc l n i ωStage j)‖ ^ 2 ∂PStage) -
            (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
              ∫ ωStage, ‖gradF w₀ - g l n (vLoc l n i ωStage j)‖ ^ 2 ∂PStage)) / 2) =
        -(μ * ((τ : ℝ) * (γ : ℝ)) / 2) * ‖gradF w₀‖ ^ 2 -
        (μ / (2 * (totalDevices N : ℝ))) *
          (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
            ∫ ωStage, ‖g l n (vLoc l n i ωStage j)‖ ^ 2 ∂PStage) +
        (μ / (2 * (totalDevices N : ℝ))) *
          (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
            ∫ ωStage, ‖gradF w₀ - g l n (vLoc l n i ωStage j)‖ ^ 2 ∂PStage) := by
      field_simp [hNtot_ne]
      ring
    rw [hmul_eq]
    have hstep := add_le_add_right (mul_le_mul_of_nonneg_left hdiff_all hpref_nn)
      (-(μ * ((τ : ℝ) * (γ : ℝ)) / 2) * ‖gradF w₀‖ ^ 2 -
        (μ / (2 * (totalDevices N : ℝ))) *
          (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
            ∫ ωStage, ‖g l n (vLoc l n i ωStage j)‖ ^ 2 ∂PStage))
    refine hstep.trans_eq ?_
    field_simp [hNtot_ne]
    ring
  have hvar2 :=
    integral_hierLocalRoundAt_sub_sq Pξ PQ₁ PQ₂ hN Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ w₀
  have hL2_nn : 0 ≤ L / 2 := div_nonneg hsmoothF.nonneg (by norm_num)
  have h2nd := mul_le_mul_of_nonneg_left hvar2 hL2_nn
  have hcomb :
      ∫ ω, F (hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω) ∂PRound - F w₀ ≤
      (∫ ω, ⟪gradF w₀, hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀⟫_ℝ ∂PRound) +
      (L / 2) * ∫ ω, ‖hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ ^ 2 ∂PRound := by
    linarith [hsmooth_int]
  refine (hcomb.trans (add_le_add hinner_le h2nd)).trans_eq ?_
  rw [hierLocalErrorRepaired_def]
  field_simp [hNtot_ne]
  ring

/-- One-round objective descent inequality for `Hier-Local-QSGD` under the repaired
learning-rate condition `hierLocalStepCondRepaired`:
`E[F(w_1)] - F(w_0) ≤ -(μ τ γ / 2) ‖∇F(w_0)‖^2 + ē_rep`. -/
theorem hierLocal_oneRound_descent {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    (hC : 0 < C) (hN : ∀ l : Fin C, 0 < N l)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ q₂ Gsq : ℝ}
    (hsmoothF : TauCeti.HasLipschitzGrad L F gradF)
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (hhet : HasHeterogeneityBound gradF g Gsq)
    {μ : ℝ} (hμ : 0 ≤ μ) (τ γ : ℕ)
    (hcond : hierLocalStepCondRepaired N L μ q₁ q₂ τ γ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
      F (hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω)
      ∂(hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂) - F w₀ ≤
    -(μ * ((τ : ℝ) * (γ : ℝ)) / 2) * ‖gradF w₀‖ ^ 2 +
      hierLocalErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ := by
  have hgen := hierLocal_oneRound_descent_general Pξ PQ₁ PQ₂ hC hN Q₁ Q₂ hsmoothF hsg
    hQ₁ hQ₂ hg_lip hhet hμ τ γ w₀
  rw [hierLocalStepCondRepaired_def] at hcond
  have hNpos : 0 < totalDevices N := totalDevices_pos hC hN
  have hpref_nn : 0 ≤ μ / (2 * (totalDevices N : ℝ)) := by positivity
  have hS_nn : 0 ≤
      ∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
        ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
          ‖g l n (qhetFedLocalTraj (sg l n) μ γ
            (hierLocalClusterTraj sg Q₁ μ τ γ w₀
              (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
              l i.1 (Nat.le_of_lt i.isLt))
            (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
          ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) :=
    Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun n _ ↦
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _
  have hterm : 0 ≤
      (μ / (2 * (totalDevices N : ℝ))) *
        (1 - 2 * L ^ 2 * μ ^ 2 *
            (2 * (γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) + 2 * (γ : ℝ) * ((γ : ℝ) - 1) +
              4 * q₁ * (τ : ℝ) * (γ : ℝ) ^ 2 * maxInvClusterSize N) -
          2 * L * μ *
            ((τ : ℝ) * (γ : ℝ) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
              2 * (1 + q₂) * q₁ * (γ : ℝ) / (totalDevices N : ℝ))) *
        (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
          ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
            ‖g l n (qhetFedLocalTraj (sg l n) μ γ
              (hierLocalClusterTraj sg Q₁ μ τ γ w₀
                (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
                l i.1 (Nat.le_of_lt i.isLt))
              (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
            ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁)) :=
    mul_nonneg (mul_nonneg hpref_nn hcond) hS_nn
  linarith

/-- One-round Polyak–Łojasiewicz optimality gap contraction for `Hier-Local-QSGD`:
`E[F(w_1)] - F* ≤ (1 - μ τ γ δ)(F(w_0) - F*) + ē_rep`. -/
theorem hierLocal_oneRound_pl_descent {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    (hC : 0 < C) (hN : ∀ l : Fin C, 0 < N l)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ q₂ Gsq δ FStar : ℝ}
    (hsmoothF : TauCeti.HasLipschitzGrad L F gradF)
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (hhet : HasHeterogeneityBound gradF g Gsq)
    (hpl : TauCeti.IsPolyakLojasiewicz δ FStar F gradF)
    {μ : ℝ} (hμ : 0 ≤ μ) (τ γ : ℕ)
    (hcond : hierLocalStepCondRepaired N L μ q₁ q₂ τ γ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
      F (hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω)
      ∂(hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂) - FStar ≤
    (1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ) * (F w₀ - FStar) +
      hierLocalErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ := by
  have hdesc := hierLocal_oneRound_descent Pξ PQ₁ PQ₂ hC hN Q₁ Q₂ hsmoothF hsg
    hQ₁ hQ₂ hg_lip hhet hμ τ γ hcond w₀
  have hpl_w0 := hpl.two_mul_sub_le_norm_sq w₀
  have hpref_nn : 0 ≤ μ * ((τ : ℝ) * (γ : ℝ)) / 2 := by positivity
  have hpl_mul :
      μ * ((τ : ℝ) * (γ : ℝ)) * δ * (F w₀ - FStar) ≤
      (μ * ((τ : ℝ) * (γ : ℝ)) / 2) * ‖gradF w₀‖ ^ 2 := by
    calc μ * ((τ : ℝ) * (γ : ℝ)) * δ * (F w₀ - FStar)
        = (μ * ((τ : ℝ) * (γ : ℝ)) / 2) * (2 * δ * (F w₀ - FStar)) := by ring
      _ ≤ (μ * ((τ : ℝ) * (γ : ℝ)) / 2) * ‖gradF w₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hpl_w0 hpref_nn
  linarith

/-- Multi-round geometric-sum optimality gap bound for `Hier-Local-QSGD`
(valid for all `0 ≤ δ ≤ L`). -/
theorem hierLocal_convergence_sum {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    (hC : 0 < C) (hN : ∀ l : Fin C, 0 < N l)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ q₂ Gsq δ FStar : ℝ}
    (hsmoothF : TauCeti.HasLipschitzGrad L F gradF)
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (hhet : HasHeterogeneityBound gradF g Gsq)
    (hpl : TauCeti.IsPolyakLojasiewicz δ FStar F gradF)
    (hδL : δ ≤ L)
    {μ : ℝ} (hμ : 0 ≤ μ) (τ γ T : ℕ)
    (hcond : hierLocalStepCondRepaired N L μ q₁ q₂ τ γ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : HierLocalSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂,
      (F (hierLocalIterFin sg Q₁ Q₂ μ τ γ T w₀ ω T le_rfl) - FStar)
      ∂(hierLocalSeqMeasure N τ γ T Pξ PQ₁ PQ₂) ≤
    (1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ) ^ T * (F w₀ - FStar) +
      (∑ t ∈ Finset.range T, (1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ) ^ t) *
        hierLocalErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ := by
  let c : ℝ := 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ
  let e : ℝ := hierLocalErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ
  have hc : 0 ≤ c :=
    hierLocal_contraction_nonneg_of_cond hC hsmoothF.nonneg hμ hδL hQ₁.1 hQ₂.1 hcond
  have he_nn : 0 ≤ e := hierLocalErrorRepaired_nonneg hsmoothF.nonneg hμ
    (hsg ⟨0, hC⟩ ⟨0, hN ⟨0, hC⟩⟩).1 zero_le_one hQ₁.1 hQ₂.1 hhet.1 τ γ
  cases T with
  | zero =>
    simp_rw [hierLocalIterFin_zero]
    rw [integral_const, probReal_univ]
    simp
  | succ m =>
    let PSeq := hierLocalSeqMeasure N τ γ (m + 1) Pξ PQ₁ PQ₂
    let PRound := hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂
    let x : ℕ → ℝ := fun k ↦
      if hk : k ≤ m + 1 then
        ∫ ω, (F (hierLocalIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω k hk) - FStar) ∂PSeq
      else 0
    have hx_step : ∀ k, x (k + 1) ≤ c * x k + e := by
      intro k
      by_cases hk : k + 1 ≤ m + 1
      · have hk' : k ≤ m + 1 := Nat.le_of_succ_le hk
        dsimp only [x]
        split_ifs
        let kFin : Fin (m + 1) := ⟨k, hk⟩
        let W : HierLocalSeqSpace C N τ γ (m + 1) Ωξ ΩQ₁ ΩQ₂ → EuclideanSpace ℝ (Fin d) :=
          fun ω ↦ hierLocalIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω k hk'
        obtain ⟨hW_meas, hW_L2⟩ :=
          memLp_hierLocalIterFin Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ (m + 1) w₀ k hk'
        obtain ⟨hW1_meas, hW1_L2⟩ :=
          memLp_hierLocalIterFin Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ (m + 1)
            w₀ (k + 1) hk
        have hW_indep : ∀ ω u, W (Function.update ω kFin u) = W ω := fun ω u ↦
          hierLocalIterFin_indep sg Q₁ Q₂ μ τ γ (m + 1) w₀ k hk' _ _ fun t ht ↦
            Function.update_of_ne (Fin.ne_of_lt ht) u ω
        let K : EuclideanSpace ℝ (Fin d) → HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ → ℝ :=
          fun w u ↦ F (hierLocalRoundAt sg Q₁ Q₂ μ τ γ w u) - FStar
        let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ ∫ u, K w u ∂PRound
        have hint_K : Integrable (fun ω ↦ K (W ω) (ω kFin))
            (Measure.pi fun _ : Fin (m + 1) ↦ PRound) := by
          rw [← hierLocalSeqMeasure_def N τ γ (m + 1) Pξ PQ₁ PQ₂]
          simpa [K, W, kFin, hierLocalIterFin_succ] using
            integrable_loss_sub_of_memLp_two hsmoothF FStar hW1_meas hW1_L2
        have hstep : ∫ ω, K (W ω) (ω kFin) ∂PSeq = ∫ ω, ψ (W ω) ∂PSeq := by
          dsimp only [PSeq]
          rw [hierLocalSeqMeasure_def]
          exact integral_comp_fin_step kFin hW_indep (K := K) (ψ := ψ) hint_K (fun _ ↦ rfl)
        have hψ_bound : ∀ w, ψ w ≤ c * (F w - FStar) + e := by
          intro w
          dsimp only [ψ, K]
          rw [integral_sub
            (integrable_loss_hierLocalRoundAt Pξ PQ₁ PQ₂ hsmoothF Q₁ Q₂ hsg hQ₁ hQ₂
              hg_lip μ τ γ w)
            (integrable_const FStar), integral_const, probReal_univ, smul_eq_mul, one_mul]
          exact hierLocal_oneRound_pl_descent Pξ PQ₁ PQ₂ hC hN Q₁ Q₂ hsmoothF hsg hQ₁ hQ₂
            hg_lip hhet hpl hμ τ γ hcond w
        have hint_FW : Integrable (fun ω ↦ F (W ω) - FStar) PSeq :=
          integrable_loss_sub_of_memLp_two hsmoothF FStar hW_meas hW_L2
        have hint_rhs : Integrable (fun ω ↦ c * (F (W ω) - FStar) + e) PSeq :=
          (hint_FW.const_mul c).add (integrable_const e)
        have hint_ψ : Integrable (fun ω ↦ ψ (W ω)) PSeq := by
          refine hint_rhs.mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
          · have hsm_psi : StronglyMeasurable ψ := by
              have hK_sm := hsmoothF.continuous.comp_stronglyMeasurable
                (hierLocalRoundAt_joint_sm Q₁ Q₂ (fun l n ↦ (hsg l n).2.1)
                  hQ₁.2.1 hQ₂.2.1 μ τ γ)
              exact (hK_sm.sub stronglyMeasurable_const).integral_prod_right'
            exact (hsm_psi.comp_measurable hW_meas.measurable).aestronglyMeasurable
          · rw [Real.norm_of_nonneg (integral_nonneg fun u ↦
              sub_nonneg.mpr (hpl.le_apply (hierLocalRoundAt sg Q₁ Q₂ μ τ γ (W ω) u)))]
            exact hψ_bound (W ω)
        have hLHS_eq :
            ∫ ω, (F (hierLocalIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω (k + 1) hk) - FStar) ∂PSeq =
            ∫ ω, K (W ω) (ω kFin) ∂PSeq := by
          simp_rw [hierLocalIterFin_succ]
          rfl
        calc ∫ ω, (F (hierLocalIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω (k + 1) hk) - FStar) ∂PSeq
            = ∫ ω, ψ (W ω) ∂PSeq := hLHS_eq.trans hstep
          _ ≤ ∫ ω, (c * (F (W ω) - FStar) + e) ∂PSeq :=
              integral_mono hint_ψ hint_rhs fun ω ↦ hψ_bound (W ω)
          _ = c * ∫ ω, (F (W ω) - FStar) ∂PSeq + e := by
              rw [integral_add (hint_FW.const_mul c) (integrable_const e),
                integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      · dsimp only [x]
        split_ifs with hk0
        · have hnn : 0 ≤ ∫ ω,
              (F (hierLocalIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω k hk0) - FStar) ∂PSeq :=
            integral_nonneg fun ω ↦ sub_nonneg.mpr (hpl.le_apply _)
          nlinarith
        · rw [mul_zero, zero_add]
          exact he_nn
    have hrec := affine_recurrence_le c e hc hx_step (m + 1)
    have hxm : x (m + 1) = ∫ ω,
        (F (hierLocalIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω (m + 1) le_rfl) - FStar) ∂PSeq := by
      have hm1 : m + 1 ≤ m + 1 := le_rfl
      dsimp only [x]
      split_ifs
      rfl
    have hx0 : x 0 = F w₀ - FStar := by
      have h0 : 0 ≤ m + 1 := Nat.zero_le _
      dsimp only [x]
      split_ifs
      simp_rw [hierLocalIterFin_zero]
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hxm, hx0] at hrec
    exact hrec

/-- Lemma 1 of `arXiv:2403.01540v1`: closed-form `T`-round optimality gap bound for
`Hier-Local-QSGD` under the repaired learning-rate condition `hierLocalStepCondRepaired`:
`E[F(w_T)] - F* ≤ c̄^T (F(w_0) - F*) + ((1 - c̄^T) / (1 - c̄)) ē_rep`. -/
theorem hierLocal_convergence {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    (hC : 0 < C) (hN : ∀ l : Fin C, 0 < N l)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ q₂ Gsq δ FStar : ℝ}
    (hsmoothF : TauCeti.HasLipschitzGrad L F gradF)
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (hhet : HasHeterogeneityBound gradF g Gsq)
    (hpl : TauCeti.IsPolyakLojasiewicz δ FStar F gradF)
    (hδL : δ ≤ L)
    {μ : ℝ} (hμ : 0 ≤ μ) (τ γ T : ℕ)
    (hc_lt : 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ < 1)
    (hcond : hierLocalStepCondRepaired N L μ q₁ q₂ τ γ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : HierLocalSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂,
      (F (hierLocalIterFin sg Q₁ Q₂ μ τ γ T w₀ ω T le_rfl) - FStar)
      ∂(hierLocalSeqMeasure N τ γ T Pξ PQ₁ PQ₂) ≤
    (1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ) ^ T * (F w₀ - FStar) +
      ((1 - (1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ) ^ T) /
        (1 - (1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ))) *
        hierLocalErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ := by
  have hsum := hierLocal_convergence_sum Pξ PQ₁ PQ₂ hC hN Q₁ Q₂ hsmoothF hsg hQ₁ hQ₂ hg_lip
    hhet hpl hδL hμ τ γ T hcond w₀
  rwa [sum_range_pow_eq_div hc_lt T] at hsum

/-- Lemma 1 of `arXiv:2403.01540v1` for any non-constant `L`-smooth objective `F` attaining a
global minimum `F* = F(w*)`: derives `δ ≤ L` automatically via `pl_const_le_smoothness`. -/
theorem hierLocal_convergence_of_isMin {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    (hC : 0 < C) (hN : ∀ l : Fin C, 0 < N l)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ q₂ Gsq δ : ℝ} {wStar : EuclideanSpace ℝ (Fin d)}
    (hsmoothF : TauCeti.HasLipschitzGrad L F gradF)
    (hmin : IsMinOn F Set.univ wStar)
    (hnonconst : ∃ w, F wStar < F w)
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (hhet : HasHeterogeneityBound gradF g Gsq)
    (hpl : TauCeti.IsPolyakLojasiewicz δ (F wStar) F gradF)
    {μ : ℝ} (hμ : 0 ≤ μ) (τ γ T : ℕ)
    (hc_lt : 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ < 1)
    (hcond : hierLocalStepCondRepaired N L μ q₁ q₂ τ γ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : HierLocalSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂,
      (F (hierLocalIterFin sg Q₁ Q₂ μ τ γ T w₀ ω T le_rfl) - F wStar)
      ∂(hierLocalSeqMeasure N τ γ T Pξ PQ₁ PQ₂) ≤
    (1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ) ^ T * (F w₀ - F wStar) +
      ((1 - (1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ) ^ T) /
        (1 - (1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ))) *
        hierLocalErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ :=
  hierLocal_convergence Pξ PQ₁ PQ₂ hC hN Q₁ Q₂ hsmoothF hsg hQ₁ hQ₂ hg_lip hhet hpl
    (pl_const_le_smoothness hsmoothF hmin hpl.two_mul_sub_le_norm_sq hnonconst)
    hμ τ γ T hc_lt hcond w₀

/-- Lemma 1 of `arXiv:2403.01540v1` with a random initial model `W₀ : Ω₀ → ℝ^d` (`MemLp 2 P₀`):
`E[F(w_T)] - F* ≤ c̄^T (E[F(w_0)] - F*) + ((1 - c̄^T) / (1 - c̄)) ē_rep`. -/
theorem hierLocal_convergence_randomInit {d C : ℕ} {N : Fin C → ℕ} {Ω₀ Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (P₀ : Measure Ω₀)
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [IsProbabilityMeasure P₀] [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    (hC : 0 < C) (hN : ∀ l : Fin C, 0 < N l)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ q₂ Gsq δ FStar : ℝ}
    (hsmoothF : TauCeti.HasLipschitzGrad L F gradF)
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (hhet : HasHeterogeneityBound gradF g Gsq)
    (hpl : TauCeti.IsPolyakLojasiewicz δ FStar F gradF)
    (hδL : δ ≤ L)
    {μ : ℝ} (hμ : 0 ≤ μ) (τ γ T : ℕ)
    (hc_lt : 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ < 1)
    (hcond : hierLocalStepCondRepaired N L μ q₁ q₂ τ γ)
    {W₀ : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hW₀_meas : StronglyMeasurable W₀) (hW₀_L2 : MemLp W₀ 2 P₀) :
    ∫ z : Ω₀ × HierLocalSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂,
      (F (hierLocalIterFin sg Q₁ Q₂ μ τ γ T (W₀ z.1) z.2 T le_rfl) - FStar)
      ∂(P₀.prod (hierLocalSeqMeasure N τ γ T Pξ PQ₁ PQ₂)) ≤
    (1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ) ^ T * (∫ ω₀ : Ω₀, (F (W₀ ω₀) - FStar) ∂P₀) +
      ((1 - (1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ) ^ T) /
        (1 - (1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ))) *
        hierLocalErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ := by
  let PSeq := hierLocalSeqMeasure N τ γ T Pξ PQ₁ PQ₂
  let c : ℝ := 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ
  let e : ℝ := hierLocalErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ
  have hIter_joint : ∀ k (hk : k ≤ T),
      StronglyMeasurable (fun z : Ω₀ × HierLocalSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂ ↦
        hierLocalIterFin sg Q₁ Q₂ μ τ γ T (W₀ z.1) z.2 k hk) ∧
      MemLp (fun z : Ω₀ × HierLocalSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂ ↦
        hierLocalIterFin sg Q₁ Q₂ μ τ γ T (W₀ z.1) z.2 k hk) 2 (P₀.prod PSeq) := by
    obtain ⟨A, B, hA, hB, hgrowth⟩ :=
      hierLocalRoundAt_sq_norm_growth Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ
    have hK_sm :=
      hierLocalRoundAt_joint_sm Q₁ Q₂ (fun l n ↦ (hsg l n).2.1) hQ₁.2.1 hQ₂.2.1 μ τ γ
    intro k hk
    induction k with
    | zero =>
      simp_rw [hierLocalIterFin_zero]
      exact ⟨hW₀_meas.comp_measurable measurable_fst, hW₀_L2.comp_fst PSeq⟩
    | succ k ih =>
      obtain ⟨ih_m, ih_2⟩ := ih (Nat.le_of_succ_le hk)
      cases T with
      | zero => omega
      | succ m =>
        let kFin : Fin (m + 1) := ⟨k, hk⟩
        let eMove : (Ω₀ × HierLocalSeqSpace C N τ γ (m + 1) Ωξ ΩQ₁ ΩQ₂) ≃ᵐ
            ((Ω₀ × (Fin m → HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂)) ×
              HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) :=
          ((MeasurableEquiv.refl Ω₀).prodCongr
            ((MeasurableEquiv.piFinSuccAbove
              (fun _ : Fin (m + 1) ↦ HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) kFin).trans
              MeasurableEquiv.prodComm)).trans MeasurableEquiv.prodAssoc.symm
        let PRest := Measure.pi fun _ : Fin m ↦ hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂
        let PRound := hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂
        have hmpMove : MeasurePreserving eMove (P₀.prod PSeq) ((P₀.prod PRest).prod PRound) := by
          dsimp only [PSeq]
          rw [hierLocalSeqMeasure_def]
          exact ((MeasurePreserving.id P₀).prod
            ((measurePreserving_piFinSuccAbove _ kFin).trans
              Measure.measurePreserving_swap)).trans
            (measurePreserving_prodAssoc P₀ PRest PRound).symm
        obtain ⟨u₀⟩ := nonempty_of_prob PRound
        let XBase : (Ω₀ × (Fin m → HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂)) →
            EuclideanSpace ℝ (Fin d) := fun q ↦
          hierLocalIterFin sg Q₁ Q₂ μ τ γ (m + 1) (W₀ q.1) (kFin.insertNth u₀ q.2)
            k (Nat.le_of_succ_le hk)
        have hX_eq : ∀ q u, hierLocalIterFin sg Q₁ Q₂ μ τ γ (m + 1)
            (W₀ q.1) (kFin.insertNth u q.2) k (Nat.le_of_succ_le hk) = XBase q := fun q u ↦
          hierLocalIterFin_indep sg Q₁ Q₂ μ τ γ (m + 1) (W₀ q.1) k (Nat.le_of_succ_le hk) _ _
            fun t ht ↦ by
              obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Fin.ne_of_lt (show t < kFin from ht))
              rw [← hr, Fin.insertNth_apply_succAbove (α := fun _ ↦ _),
                Fin.insertNth_apply_succAbove (α := fun _ ↦ _)]
        have hX_full : ∀ z : Ω₀ × HierLocalSeqSpace C N τ γ (m + 1) Ωξ ΩQ₁ ΩQ₂,
            XBase (z.1, fun r ↦ z.2 (kFin.succAbove r)) =
            hierLocalIterFin sg Q₁ Q₂ μ τ γ (m + 1) (W₀ z.1) z.2 k
              (Nat.le_of_succ_le hk) := by
          intro z
          dsimp only [XBase]
          refine hierLocalIterFin_indep sg Q₁ Q₂ μ τ γ (m + 1) (W₀ z.1) k
            (Nat.le_of_succ_le hk) _ _ fun t ht ↦ ?_
          obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Fin.ne_of_lt (show t < kFin from ht))
          rw [← hr, Fin.insertNth_apply_succAbove (α := fun _ ↦ _)]
        have hXBase_m : StronglyMeasurable XBase := by
          have hins : Measurable (fun q :
              Ω₀ × (Fin m → HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) ↦
              (q.1, @Fin.insertNth m
                (fun _ ↦ HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) kFin u₀ q.2)) := by
            refine measurable_fst.prodMk ?_
            rw [measurable_pi_iff]
            intro t
            by_cases ht : t = kFin
            · subst ht; simp
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq ht
              simp only [Fin.insertNth_apply_succAbove (α := fun _ ↦ _)]
              exact (measurable_pi_apply r).comp measurable_snd
          exact ih_m.comp_measurable hins
        have hXBase_2 : MemLp XBase 2 (P₀.prod PRest) := by
          have hprod : MemLp (fun w : (Ω₀ × (Fin m → HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂)) ×
              HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
              hierLocalIterFin sg Q₁ Q₂ μ τ γ (m + 1) (W₀ (eMove.symm w).1) (eMove.symm w).2
                k (Nat.le_of_succ_le hk)) 2 ((P₀.prod PRest).prod PRound) :=
            ih_2.comp_measurePreserving hmpMove.symm
          have hrew : (fun w : (Ω₀ × (Fin m → HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂)) ×
              HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦ ‖XBase w.1‖ ^ 2) =
              fun w ↦ ‖hierLocalIterFin sg Q₁ Q₂ μ τ γ (m + 1)
                (W₀ (eMove.symm w).1) (eMove.symm w).2 k (Nat.le_of_succ_le hk)‖ ^ 2 := by
            ext ⟨q, u⟩
            exact congrArg (‖·‖ ^ 2) (hX_eq q u).symm
          rw [memLp_two_iff_integrable_sq_norm hXBase_m.aestronglyMeasurable]
          have hsq := hprod.integrable_norm_pow (by norm_num)
          rw [← hrew] at hsq
          exact hsq.of_comp_fst (IsProbabilityMeasure.ne_zero PRound)
        have hK_int : ∀ w, Integrable
            (fun u : HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
              ‖hierLocalRoundAt sg Q₁ Q₂ μ τ γ w u‖ ^ 2) PRound := fun w ↦
          (memLp_hierLocalRoundAt Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂
            hg_lip μ τ γ w).2.integrable_norm_pow (by norm_num)
        have hcomp_2 := memLp_two_comp_kernel hXBase_m hXBase_2 hK_sm hK_int hA hB hgrowth
        have hcomp_eq :
            (fun w : (Ω₀ × (Fin m → HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂)) ×
              HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
              hierLocalRoundAt sg Q₁ Q₂ μ τ γ (XBase w.1) w.2) ∘ eMove =
            fun z : Ω₀ × HierLocalSeqSpace C N τ γ (m + 1) Ωξ ΩQ₁ ΩQ₂ ↦
              hierLocalIterFin sg Q₁ Q₂ μ τ γ (m + 1) (W₀ z.1) z.2 (k + 1) hk := by
          funext z
          rw [hierLocalIterFin_succ]
          exact congrArg (fun w ↦ hierLocalRoundAt sg Q₁ Q₂ μ τ γ w (z.2 kFin)) (hX_full z)
        have hmeas_out : StronglyMeasurable
            (fun z : Ω₀ × HierLocalSeqSpace C N τ γ (m + 1) Ωξ ΩQ₁ ΩQ₂ ↦
              hierLocalIterFin sg Q₁ Q₂ μ τ γ (m + 1) (W₀ z.1) z.2 (k + 1) hk) := by
          have h1 : (fun z : Ω₀ × HierLocalSeqSpace C N τ γ (m + 1) Ωξ ΩQ₁ ΩQ₂ ↦
              hierLocalIterFin sg Q₁ Q₂ μ τ γ (m + 1) (W₀ z.1) z.2 (k + 1) hk) =
              fun z ↦ hierLocalRoundAt sg Q₁ Q₂ μ τ γ
                (hierLocalIterFin sg Q₁ Q₂ μ τ γ (m + 1) (W₀ z.1) z.2 k
                  (Nat.le_of_succ_le hk))
                (z.2 kFin) := by
            funext z
            exact hierLocalIterFin_succ sg Q₁ Q₂ μ τ γ (m + 1) (W₀ z.1) z.2 k hk
          rw [h1]
          exact hK_sm.comp_measurable
            (ih_m.measurable.prodMk ((measurable_pi_apply kFin).comp measurable_snd))
        refine ⟨hmeas_out, ?_⟩
        rw [← hcomp_eq]
        exact hcomp_2.comp_measurePreserving hmpMove
  obtain ⟨hT_meas, hT_2⟩ := hIter_joint T le_rfl
  have hint_prod := integrable_loss_sub_of_memLp_two hsmoothF FStar hT_meas hT_2
  rw [integral_prod _ hint_prod]
  have hint_W0 : Integrable (fun ω₀ : Ω₀ ↦ F (W₀ ω₀) - FStar) P₀ :=
    integrable_loss_sub_of_memLp_two hsmoothF FStar hW₀_meas hW₀_L2
  have hint_R : Integrable (fun ω₀ : Ω₀ ↦
      c ^ T * (F (W₀ ω₀) - FStar) + ((1 - c ^ T) / (1 - c)) * e) P₀ :=
    (hint_W0.const_mul _).add (integrable_const _)
  have hmono := integral_mono hint_prod.integral_prod_left hint_R fun ω₀ ↦
    hierLocal_convergence Pξ PQ₁ PQ₂ hC hN Q₁ Q₂ hsmoothF hsg hQ₁ hQ₂ hg_lip hhet hpl hδL
      hμ τ γ T hc_lt hcond (W₀ ω₀)
  refine hmono.trans_eq ?_
  rw [integral_add (hint_W0.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Lemma 1 of `arXiv:2403.01540v1` for the infinite-horizon `Hier-Local-QSGD` trajectory
`hierLocalIter` under the canonical infinite product measure `Measure.infinitePi`. -/
theorem hierLocal_convergence_iter {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    (hC : 0 < C) (hN : ∀ l : Fin C, 0 < N l)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ q₂ Gsq δ FStar : ℝ}
    (hsmoothF : TauCeti.HasLipschitzGrad L F gradF)
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (hhet : HasHeterogeneityBound gradF g Gsq)
    (hpl : TauCeti.IsPolyakLojasiewicz δ FStar F gradF)
    (hδL : δ ≤ L)
    {μ : ℝ} (hμ : 0 ≤ μ) (τ γ T : ℕ)
    (hc_lt : 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ < 1)
    (hcond : hierLocalStepCondRepaired N L μ q₁ q₂ τ γ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    let PRound := hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂
    let PInf : Measure (ℕ → HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) :=
      Measure.infinitePi fun _ : ℕ ↦ PRound
    ∫ ω : ℕ → HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
      (F (hierLocalIter sg Q₁ Q₂ μ τ γ w₀
        (fun t l n i j ↦ ((ω t).1 i).1 j l n)
        (fun t l n i ↦ ((ω t).1 i).2 l n)
        (fun t ↦ (ω t).2) T) - FStar) ∂PInf ≤
    (1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ) ^ T * (F w₀ - FStar) +
      ((1 - (1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ) ^ T) /
        (1 - (1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ))) *
        hierLocalErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ := by
  intro PRound PInf
  let projT : (ℕ → HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) →
      HierLocalSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂ := fun ω t ↦ ω t.1
  let eRange : Finset.range T ≃ Fin T :=
    { toFun := fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩
      invFun := fun t ↦ ⟨t.1, Finset.mem_range.mpr t.isLt⟩
      left_inv := fun i ↦ Subtype.ext rfl
      right_inv := fun t ↦ Fin.ext rfl }
  let ePi : (∀ _ : Finset.range T, HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) ≃ᵐ
      HierLocalSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂ :=
    MeasurableEquiv.piCongrLeft
      (fun _ : Fin T ↦ HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) eRange
  have hmp_res : MeasurePreserving (Finset.range T).restrict PInf
      (Measure.pi fun _ : Finset.range T ↦ PRound) :=
    ⟨(Finset.range T).measurable_restrict,
      Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ PRound) (I := Finset.range T)⟩
  have hmp_pi : MeasurePreserving ePi (Measure.pi fun _ : Finset.range T ↦ PRound)
      (hierLocalSeqMeasure N τ γ T Pξ PQ₁ PQ₂) := by
    rw [hierLocalSeqMeasure_def]
    exact measurePreserving_piCongrLeft (fun _ : Fin T ↦ PRound) eRange
  have hproj_eq : ePi ∘ (Finset.range T).restrict = projT := by
    funext ω t
    change MeasurableEquiv.piCongrLeft
      (fun _ : Fin T ↦ HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂)
      eRange ((Finset.range T).restrict ω) t = ω t.1
    rw [← eRange.apply_symm_apply t, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  have hmp_proj : MeasurePreserving projT PInf (hierLocalSeqMeasure N τ γ T Pξ PQ₁ PQ₂) := by
    rw [← hproj_eq]
    exact hmp_pi.comp hmp_res
  have hiter_eq : ∀ (ω : ℕ → HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) k (hk : k ≤ T),
      hierLocalIterFin sg Q₁ Q₂ μ τ γ T w₀ (projT ω) k hk =
      hierLocalIter sg Q₁ Q₂ μ τ γ w₀
        (fun t l n i j ↦ ((ω t).1 i).1 j l n)
        (fun t l n i ↦ ((ω t).1 i).2 l n)
        (fun t ↦ (ω t).2) k := by
    intro ω k hk
    induction k with
    | zero => rw [hierLocalIterFin_zero, hierLocalIter_zero]
    | succ k ih =>
      rw [hierLocalIterFin_succ, hierLocalIter_succ, ih (Nat.le_of_succ_le hk),
        hierLocalRoundAt_def]
  obtain ⟨hT_m, hT_2⟩ :=
    memLp_hierLocalIterFin Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ T w₀ T le_rfl
  have hint_seq := integrable_loss_sub_of_memLp_two hsmoothF FStar hT_m hT_2
  have hmap_int :
      ∫ ω : ℕ → HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
        (F (hierLocalIter sg Q₁ Q₂ μ τ γ w₀
          (fun t l n i j ↦ ((ω t).1 i).1 j l n)
          (fun t l n i ↦ ((ω t).1 i).2 l n)
          (fun t ↦ (ω t).2) T) - FStar) ∂PInf =
      ∫ ωSeq : HierLocalSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂,
        (F (hierLocalIterFin sg Q₁ Q₂ μ τ γ T w₀ ωSeq T le_rfl) - FStar)
        ∂(hierLocalSeqMeasure N τ γ T Pξ PQ₁ PQ₂) := by
    have h1 := integral_map hmp_proj.measurable.aemeasurable
      (hmp_proj.map_eq ▸ hint_seq.aestronglyMeasurable)
      (f := fun ωSeq : HierLocalSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂ ↦
        F (hierLocalIterFin sg Q₁ Q₂ μ τ γ T w₀ ωSeq T le_rfl) - FStar)
    rw [hmp_proj.map_eq] at h1
    refine Eq.trans ?_ h1.symm
    congr 1
    funext ω
    exact congrArg (fun w ↦ F w - FStar) (hiter_eq ω T le_rfl).symm
  rw [hmap_int]
  exact hierLocal_convergence Pξ PQ₁ PQ₂ hC hN Q₁ Q₂ hsmoothF hsg hQ₁ hQ₂ hg_lip hhet hpl
    hδL hμ τ γ T hc_lt hcond w₀

end HierLocalDescentAndConvergence

end Papers.arxiv_2403_01540
