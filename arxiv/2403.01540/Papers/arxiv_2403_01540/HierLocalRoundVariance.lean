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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2403_01540.HierLocalProbability
public import Papers.arxiv_2403_01540.QHetFedProbability
public import Papers.arxiv_2403_01540.SystemAndAlgorithms

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2403_01540.HierLocalExpectation
import Papers.arxiv_2403_01540.HierLocalMartingale

/-!
# One-Round Update Second Moment for `Hier-Local-QSGD`

Establishes the one-round expected squared parameter update bound
`integral_hierLocalRoundAt_sub_sq` for `Hier-Local-QSGD`.

From `IEEEIoTJournal_QHetFed.tex` (`arXiv:2403.01540v1`),
Section III (`Algorithm 2`, `Lemma 1`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_01540

section RoundVariance

private lemma hierLocal_weighted_cluster_stage_sq {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
    (hN : ∀ l : Fin C, 0 < N l)
    {sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (wCluster : Fin C → ℝ) (hw_nonneg : ∀ l, 0 ≤ wCluster l)
    (hw_sum : (∑ l : Fin C, (N l : ℝ) * wCluster l) = 1) :
    ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
      ‖∑ l : Fin C, ((N l : ℝ) * wCluster l) •
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n') l τ le_rfl
          - w₀)‖ ^ 2
      ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) ≤
    2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * (∑ l : Fin C, ∑ n : Fin (N l), wCluster l * ∑ i : Fin τ,
      ∑ j : Fin γ, ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
        ‖g l n (qhetFedLocalTraj (sg l n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l n) j.1
          (Nat.le_of_lt j.isLt))‖ ^ 2
        ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁)) +
    4 * μ ^ 2 * q₁ * (γ : ℝ) * (∑ l : Fin C, ∑ n : Fin (N l), (wCluster l) ^ 2 * ∑ i : Fin τ,
      ∑ j : Fin γ, ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
        ‖g l n (qhetFedLocalTraj (sg l n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l n) j.1
          (Nat.le_of_lt j.isLt))‖ ^ 2
        ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁)) +
    2 * (τ : ℝ) * μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound *
      (∑ l : Fin C, (N l : ℝ) * (wCluster l) ^ 2) := by
  let a : ∀ l : Fin C, Fin (N l) → ℝ := fun l _ ↦ wCluster l
  have ha_nonneg : ∀ l n, 0 ≤ a l n := fun l _ ↦ hw_nonneg l
  have ha_sum : (∑ l : Fin C, ∑ n : Fin (N l), a l n) = 1 := by
    simp only [a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hw_sum
  have hrew : ∀ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
      (∑ l : Fin C, ((N l : ℝ) * wCluster l) •
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l τ le_rfl - w₀)) =
      ∑ l : Fin C, ∑ n : Fin (N l), a l n • ∑ i : Fin τ,
        Q₁ (qhetFedLocalTraj (sg l n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l n) γ le_rfl -
          hierLocalClusterTraj sg Q₁ μ τ γ w₀
            (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
            l i.1 (Nat.le_of_lt i.isLt)) ((ωStage i).2 l n) := by
    intro ωStage
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hierLocalClusterTraj_sub_eq sg Q₁ μ τ γ w₀
      (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n') l τ le_rfl]
    simp only [Fin.isLt, ↓reduceIte]
    rw [Finset.smul_sum]
    have hNl_ne : (N l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN l).ne'
    have hpt : ∀ i : Fin τ, ((N l : ℝ) * wCluster l) • ((N l : ℝ)⁻¹ • ∑ n : Fin (N l),
        Q₁ (qhetFedLocalTraj (sg l n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l n) γ le_rfl -
          hierLocalClusterTraj sg Q₁ μ τ γ w₀
            (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
            l i.1 (Nat.le_of_lt i.isLt)) ((ωStage i).2 l n)) =
        ∑ n : Fin (N l), a l n •
          Q₁ (qhetFedLocalTraj (sg l n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
            (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
            l i.1 (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l n) γ le_rfl -
            hierLocalClusterTraj sg Q₁ μ τ γ w₀
              (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
              l i.1 (Nat.le_of_lt i.isLt)) ((ωStage i).2 l n) := by
      intro i
      rw [smul_smul, show ((N l : ℝ) * wCluster l) * (N l : ℝ)⁻¹ = wCluster l from by
        field_simp [hNl_ne], Finset.smul_sum]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ ↦ (Finset.smul_sum).symm
  simp_rw [hrew]
  have hbound := (integral_hierLocal_weighted_stage_update_sq Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀
    a ha_nonneg ha_sum).2
  refine hbound.trans_eq ?_
  have hsum_sq : (∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2) =
      ∑ l : Fin C, (N l : ℝ) * (wCluster l) ^ 2 := by
    simp only [a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_sq]

private lemma hierLocal_cluster_sub_sq {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
    (hN : ∀ l : Fin C, 0 < N l)
    {sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (l₀ : Fin C) :
    ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
      ‖hierLocalClusterTraj sg Q₁ μ τ γ w₀
        (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
        l₀ τ le_rfl - w₀‖ ^ 2
      ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) ≤
    2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * (N l₀ : ℝ)⁻¹ * (∑ n : Fin (N l₀), ∑ i : Fin τ,
      ∑ j : Fin γ, ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
        ‖g l₀ n (qhetFedLocalTraj (sg l₀ n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l₀ i.1 (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l₀ n) j.1
          (Nat.le_of_lt j.isLt))‖ ^ 2
        ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁)) +
    4 * μ ^ 2 * q₁ * (γ : ℝ) * ((N l₀ : ℝ)⁻¹) ^ 2 * (∑ n : Fin (N l₀), ∑ i : Fin τ,
      ∑ j : Fin γ, ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
        ‖g l₀ n (qhetFedLocalTraj (sg l₀ n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l₀ i.1 (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l₀ n) j.1
          (Nat.le_of_lt j.isLt))‖ ^ 2
        ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁)) +
    2 * (τ : ℝ) * μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound * (N l₀ : ℝ)⁻¹ := by
  have hNl_ne : (N l₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN l₀).ne'
  let wC : Fin C → ℝ := fun l ↦ if l = l₀ then (N l₀ : ℝ)⁻¹ else 0
  have hwC_nonneg : ∀ l, 0 ≤ wC l := fun l ↦ by dsimp only [wC]; split_ifs <;> positivity
  have hwC_sum : (∑ l : Fin C, (N l : ℝ) * wC l) = 1 := by
    have h1 : ∀ l : Fin C, (N l : ℝ) * wC l = if l = l₀ then 1 else 0 := fun l ↦ by
      dsimp only [wC]; split_ifs with hl
      · rw [hl, mul_inv_cancel₀ hNl_ne]
      · simp
    simp_rw [h1]; simp
  have hc_rew : ∀ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
      hierLocalClusterTraj sg Q₁ μ τ γ w₀
        (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
        l₀ τ le_rfl - w₀ =
      ∑ l : Fin C, ((N l : ℝ) * wC l) •
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l τ le_rfl - w₀) := fun ωStage ↦ by
    have hpt : ∀ l : Fin C, ((N l : ℝ) * wC l) •
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l τ le_rfl - w₀) =
        if l = l₀ then
          hierLocalClusterTraj sg Q₁ μ τ γ w₀
            (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
            l₀ τ le_rfl - w₀
        else 0 := fun l ↦ by
      dsimp only [wC]; split_ifs with hl
      · rw [hl, mul_inv_cancel₀ hNl_ne, one_smul]
      · simp
    simp_rw [hpt]; simp
  simp_rw [hc_rew]
  refine (hierLocal_weighted_cluster_stage_sq Pξ PQ₁ hN Q₁ hsg hQ₁ hg_lip μ τ γ w₀
    wC hwC_nonneg hwC_sum).trans_eq ?_
  have h1 : ∀ l : Fin C, (∑ n : Fin (N l), wC l * ∑ i : Fin τ, ∑ j : Fin γ,
      ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
        ‖g l n (qhetFedLocalTraj (sg l n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l n) j.1
          (Nat.le_of_lt j.isLt))‖ ^ 2
        ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁)) =
      if l = l₀ then (N l₀ : ℝ)⁻¹ * ∑ n : Fin (N l₀), ∑ i : Fin τ, ∑ j : Fin γ,
        ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
          ‖g l₀ n (qhetFedLocalTraj (sg l₀ n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
            (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
            l₀ i.1 (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l₀ n) j.1
            (Nat.le_of_lt j.isLt))‖ ^ 2
          ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) else 0 := by
    intro l; dsimp only [wC]; split_ifs with hl
    · subst hl; rw [← Finset.mul_sum]
    · simp
  have h2 : ∀ l : Fin C, (∑ n : Fin (N l), (wC l) ^ 2 * ∑ i : Fin τ, ∑ j : Fin γ,
      ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
        ‖g l n (qhetFedLocalTraj (sg l n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l n) j.1
          (Nat.le_of_lt j.isLt))‖ ^ 2
        ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁)) =
      if l = l₀ then ((N l₀ : ℝ)⁻¹) ^ 2 * ∑ n : Fin (N l₀), ∑ i : Fin τ, ∑ j : Fin γ,
        ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
          ‖g l₀ n (qhetFedLocalTraj (sg l₀ n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀
            (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
            l₀ i.1 (Nat.le_of_lt i.isLt)) (fun p ↦ (ωStage i).1 p l₀ n) j.1
            (Nat.le_of_lt j.isLt))‖ ^ 2
          ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) else 0 := by
    intro l; dsimp only [wC]; split_ifs with hl
    · subst hl; rw [← Finset.mul_sum]
    · simp
  have h3 : (∑ l : Fin C, (N l : ℝ) * (wC l) ^ 2) = (N l₀ : ℝ)⁻¹ := by
    have hpt : ∀ l : Fin C, (N l : ℝ) * (wC l) ^ 2 =
        if l = l₀ then (N l₀ : ℝ) * ((N l₀ : ℝ)⁻¹) ^ 2 else 0 := fun l ↦ by
      dsimp only [wC]; split_ifs with hl
      · rw [hl]
      · simp
    simp_rw [hpt]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hNl_ne]
  simp_rw [h1, h2]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h3]
  ring

/-- Second moment of the one-round `Hier-Local-QSGD` parameter update `‖w_{t+1} - w_t‖^2` over
`hierLocalRoundMeasure`. -/
theorem integral_hierLocalRoundAt_sub_sq {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    (hN : ∀ l : Fin C, 0 < N l)
    {sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ q₂ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁) (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
      ‖hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ ^ 2
      ∂(hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂) ≤
    2 * μ ^ 2 / (totalDevices N : ℝ) *
      ((τ : ℝ) * (γ : ℝ) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
        2 * (1 + q₂) * q₁ * (γ : ℝ) / (totalDevices N : ℝ)) *
      (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
        ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
          ‖g l n (qhetFedLocalTraj (sg l n) μ γ
            (hierLocalClusterTraj sg Q₁ μ τ γ w₀
              (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
              l i.1 (Nat.le_of_lt i.isLt))
            (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
          ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁)) +
    2 * μ ^ 2 / (totalDevices N : ℝ) * (τ : ℝ) * (γ : ℝ) * (1 + q₂) * (1 + 2 * q₁) *
      varBound := by
  cases C with
  | zero =>
    simp_rw [hierLocalRoundAt_def, hierLocalRound_def, maxClusterSize_zero]
    simp
  | succ C =>
    have hC : 0 < C + 1 := Nat.succ_pos C
    have hNtot_pos : 0 < totalDevices N := totalDevices_pos hC hN
    have hNtot_ne : (totalDevices N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNtot_pos.ne'
    let PStage := Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁
    let cMod : Fin (C + 1) → (Fin τ → HierStageSpace (C + 1) N γ Ωξ ΩQ₁) →
        EuclideanSpace ℝ (Fin d) :=
      fun l ωStage ↦ hierLocalClusterTraj sg Q₁ μ τ γ w₀
        (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n') l τ le_rfl
    obtain ⟨hwAll_meas, hwAll_L2⟩ :=
      memLp_hierLocalClusterTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀ τ le_rfl
    have hcMod_L2 : ∀ l : Fin (C + 1), StronglyMeasurable (cMod l) ∧ MemLp (cMod l) 2 PStage :=
      fun l ↦ by
        have hm : StronglyMeasurable (cMod l) :=
          (continuous_apply l).comp_stronglyMeasurable hwAll_meas
        have hl2 : MemLp (cMod l) 2 PStage :=
          hwAll_L2.mono hm.aestronglyMeasurable
            (Eventually.of_forall fun ωStage ↦ norm_le_pi_norm (fun l' ↦ cMod l' ωStage) l)
        exact ⟨hm, hl2⟩
    have hrew_round :
        (fun ω : HierLocalRoundSpace (C + 1) N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
          ‖hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ ^ 2) =
        fun ω : (Fin τ → HierStageSpace (C + 1) N γ Ωξ ΩQ₁) × (Fin (C + 1) → ΩQ₂) ↦
          ‖(0 : EuclideanSpace ℝ (Fin d)) +
            ∑ l : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l : ℝ)) •
              Q₂ (cMod l ω.1 - w₀) (ω.2 l)‖ ^ 2 := by
      ext ω
      rw [hierLocalRoundAt_def, hierLocalRound_def, add_sub_cancel_left, Finset.smul_sum,
        zero_add]
      congr 2
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [smul_smul]
    have hStepQ2 :
        ∫ ω : HierLocalRoundSpace (C + 1) N τ γ Ωξ ΩQ₁ ΩQ₂,
          ‖hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ ^ 2
          ∂(hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂) ≤
        ∫ ωStage : Fin τ → HierStageSpace (C + 1) N γ Ωξ ΩQ₁,
          ‖∑ l : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l : ℝ)) •
            (cMod l ωStage - w₀)‖ ^ 2 ∂PStage +
        q₂ * ∑ l₀ : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)) ^ 2 *
          ∫ ωStage : Fin τ → HierStageSpace (C + 1) N γ Ωξ ΩQ₁,
            ‖cMod l₀ ωStage - w₀‖ ^ 2 ∂PStage := by
      rw [hierLocalRoundMeasure_def, hrew_round]
      have hq := integral_quantizer_weighted_sum_sq hQ₂
        (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) (memLp_const 0)
        (fun l z ↦ cMod l z - w₀)
        (fun l ↦ (hcMod_L2 l).1.sub stronglyMeasurable_const)
        (fun l ↦ (hcMod_L2 l).2.sub (memLp_const w₀))
        (fun l ↦ (totalDevices N : ℝ)⁻¹ * (N l : ℝ))
      simpa only [zero_add] using hq
    let S_l : Fin (C + 1) → ℝ := fun l ↦ ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
      ∫ ωStage : Fin τ → HierStageSpace (C + 1) N γ Ωξ ΩQ₁,
        ‖g l n (qhetFedLocalTraj (sg l n) μ γ
          (hierLocalClusterTraj sg Q₁ μ τ γ w₀
            (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
            l i.1 (Nat.le_of_lt i.isLt))
          (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PStage
    let S : ℝ := ∑ l : Fin (C + 1), S_l l
    have hS_l_nonneg : ∀ l, 0 ≤ S_l l := fun l ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _
    let wGlob : Fin (C + 1) → ℝ := fun _ ↦ (totalDevices N : ℝ)⁻¹
    have hwGlob_nonneg : ∀ l, 0 ≤ wGlob l := fun _ ↦ by positivity
    have hwGlob_sum : (∑ l : Fin (C + 1), (N l : ℝ) * wGlob l) = 1 := by
      dsimp only [wGlob]
      rw [← Finset.sum_mul, ← Nat.cast_sum, ← totalDevices_def, mul_inv_cancel₀ hNtot_ne]
    have hGlob :
        ∫ ωStage : Fin τ → HierStageSpace (C + 1) N γ Ωξ ΩQ₁,
          ‖∑ l : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l : ℝ)) •
            (cMod l ωStage - w₀)‖ ^ 2 ∂PStage ≤
        2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * ((totalDevices N : ℝ)⁻¹ * S) +
        4 * μ ^ 2 * q₁ * (γ : ℝ) * (((totalDevices N : ℝ)⁻¹) ^ 2 * S) +
        2 * (τ : ℝ) * μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound *
          (totalDevices N : ℝ)⁻¹ := by
      have hrew_g : ∀ ωStage,
          (∑ l : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l : ℝ)) • (cMod l ωStage - w₀)) =
          ∑ l : Fin (C + 1), ((N l : ℝ) * wGlob l) • (cMod l ωStage - w₀) := fun ωStage ↦
        Finset.sum_congr rfl fun l _ ↦ by dsimp only [wGlob]; rw [mul_comm]
      simp_rw [hrew_g]
      refine (hierLocal_weighted_cluster_stage_sq Pξ PQ₁ hN Q₁ hsg hQ₁ hg_lip μ τ γ w₀
        wGlob hwGlob_nonneg hwGlob_sum).trans_eq ?_
      have hs1 : (∑ l : Fin (C + 1), ∑ n : Fin (N l), wGlob l * ∑ i : Fin τ, ∑ j : Fin γ,
          ∫ ωStage : Fin τ → HierStageSpace (C + 1) N γ Ωξ ΩQ₁,
            ‖g l n (qhetFedLocalTraj (sg l n) μ γ
              (hierLocalClusterTraj sg Q₁ μ τ γ w₀
                (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
                l i.1 (Nat.le_of_lt i.isLt))
              (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PStage) =
          (totalDevices N : ℝ)⁻¹ * S := by
        dsimp only [S, S_l, wGlob]
        simp_rw [← Finset.mul_sum]
      have hs2 : (∑ l : Fin (C + 1), ∑ n : Fin (N l), (wGlob l) ^ 2 * ∑ i : Fin τ, ∑ j : Fin γ,
          ∫ ωStage : Fin τ → HierStageSpace (C + 1) N γ Ωξ ΩQ₁,
            ‖g l n (qhetFedLocalTraj (sg l n) μ γ
              (hierLocalClusterTraj sg Q₁ μ τ γ w₀
                (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
                l i.1 (Nat.le_of_lt i.isLt))
              (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PStage) =
          ((totalDevices N : ℝ)⁻¹) ^ 2 * S := by
        dsimp only [S, S_l, wGlob]
        simp_rw [← Finset.mul_sum]
      have hs3 : (∑ l : Fin (C + 1), (N l : ℝ) * (wGlob l) ^ 2) = (totalDevices N : ℝ)⁻¹ := by
        dsimp only [wGlob]
        rw [← Finset.sum_mul, ← Nat.cast_sum, ← totalDevices_def]
        field_simp [hNtot_ne]
      rw [hs1, hs2, hs3]
    have hClustSum :
        ∑ l₀ : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)) ^ 2 *
          ∫ ωStage : Fin τ → HierStageSpace (C + 1) N γ Ωξ ΩQ₁,
            ‖cMod l₀ ωStage - w₀‖ ^ 2 ∂PStage ≤
        2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * (maxClusterSize N / (totalDevices N : ℝ) ^ 2 * S) +
        4 * μ ^ 2 * q₁ * (γ : ℝ) * (1 / (totalDevices N : ℝ) ^ 2 * S) +
        2 * (τ : ℝ) * μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound *
          (totalDevices N : ℝ)⁻¹ := by
      have hpt : ∀ l₀ : Fin (C + 1),
          ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)) ^ 2 *
            ∫ ωStage : Fin τ → HierStageSpace (C + 1) N γ Ωξ ΩQ₁,
              ‖cMod l₀ ωStage - w₀‖ ^ 2 ∂PStage ≤
          2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) *
            (maxClusterSize N / (totalDevices N : ℝ) ^ 2 * S_l l₀) +
          4 * μ ^ 2 * q₁ * (γ : ℝ) * (1 / (totalDevices N : ℝ) ^ 2 * S_l l₀) +
          2 * (τ : ℝ) * μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound *
            ((N l₀ : ℝ) / (totalDevices N : ℝ) ^ 2) := by
        intro l₀
        have hNl_ne : (N l₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN l₀).ne'
        have hc := mul_le_mul_of_nonneg_left
          (hierLocal_cluster_sub_sq Pξ PQ₁ hN Q₁ hsg hQ₁ hg_lip μ τ γ w₀ l₀)
          (sq_nonneg ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)))
        have hc_eq :
            ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)) ^ 2 *
              (2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * (N l₀ : ℝ)⁻¹ * S_l l₀ +
               4 * μ ^ 2 * q₁ * (γ : ℝ) * ((N l₀ : ℝ)⁻¹) ^ 2 * S_l l₀ +
               2 * (τ : ℝ) * μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound * (N l₀ : ℝ)⁻¹) =
            2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * ((N l₀ : ℝ) / (totalDevices N : ℝ) ^ 2 * S_l l₀) +
            4 * μ ^ 2 * q₁ * (γ : ℝ) * (1 / (totalDevices N : ℝ) ^ 2 * S_l l₀) +
            2 * (τ : ℝ) * μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound *
              ((N l₀ : ℝ) / (totalDevices N : ℝ) ^ 2) := by
          field_simp [hNl_ne, hNtot_ne]
        have hbound1 :
            2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * ((N l₀ : ℝ) / (totalDevices N : ℝ) ^ 2 * S_l l₀) ≤
            2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) *
              (maxClusterSize N / (totalDevices N : ℝ) ^ 2 * S_l l₀) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (le_maxClusterSize N l₀) (sq_nonneg _))
              (hS_l_nonneg l₀))
            (by positivity)
        exact hc.trans (hc_eq.le.trans (add_le_add (add_le_add hbound1 le_rfl) le_rfl))
      refine (Finset.sum_le_sum fun l₀ _ ↦ hpt l₀).trans_eq ?_
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have htot_sum : (∑ l₀ : Fin (C + 1), (N l₀ : ℝ) / (totalDevices N : ℝ) ^ 2) =
          (totalDevices N : ℝ)⁻¹ := by
        rw [← Finset.sum_div, ← Nat.cast_sum, ← totalDevices_def]
        field_simp [hNtot_ne]
      rw [htot_sum]
    have hq2 : 0 ≤ q₂ := hQ₂.1
    have hfinal := hStepQ2.trans (add_le_add hGlob (mul_le_mul_of_nonneg_left hClustSum hq2))
    refine hfinal.trans_eq ?_
    dsimp only [S, S_l, PStage]
    field_simp [hNtot_ne]
    ring

end RoundVariance

end Papers.arxiv_2403_01540
