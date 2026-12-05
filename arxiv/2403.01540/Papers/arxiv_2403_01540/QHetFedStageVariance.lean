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
public import Papers.arxiv_2403_01540.ConvergenceQHetFedOneRound
public import Papers.arxiv_2403_01540.ProbabilityTools
public import Papers.arxiv_2403_01540.QHetFedMartingale
public import Papers.arxiv_2403_01540.QHetFedProbability
public import Papers.arxiv_2403_01540.QHetFedRoundExpectation
public import Papers.arxiv_2403_01540.QHetFedStageMartingale
public import Papers.arxiv_2403_01540.SystemAndAlgorithms

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unified Stage Martingale-Plus-Drift Second-Moment Bound for `QHetFed`

Establishes the unified two-stage (`Fin τ` intra-set quantized SGD + `Fin γ` local SGD)
martingale-plus-drift `L^2` bound `integral_weighted_stage_update_sq` for arbitrary normalized
cluster-device weights and step cutoffs.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_01540

section StageMartingaleAndDrift


private lemma memLp_intra_exactGrad {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (τ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (l : Fin C) (n : Fin (N l)) (i : Fin τ) :
    MemLp (fun ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
      g l n (qhetFedIntraTraj sg Q₁ μ τ w₀
        (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
        l i.1 (Nat.le_of_lt i.isLt))) 2
      (Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁) := by
  obtain ⟨hAll_meas, hAll_L2⟩ := memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ w₀
    i.1 (Nat.le_of_lt i.isLt)
  have h1_meas : StronglyMeasurable (fun ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
      qhetFedIntraTraj sg Q₁ μ τ w₀
        (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
        l i.1 (Nat.le_of_lt i.isLt)) :=
    (continuous_apply l).comp_stronglyMeasurable hAll_meas
  have h1_L2 : MemLp (fun ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
      qhetFedIntraTraj sg Q₁ μ τ w₀
        (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
        l i.1 (Nat.le_of_lt i.isLt)) 2
      (Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁) :=
    hAll_L2.mono h1_meas.aestronglyMeasurable (Eventually.of_forall fun ωIntra ↦
      norm_le_pi_norm (fun l' : Fin C ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
        (fun l'' n'' r ↦ (ωIntra r).1 l'' n'') (fun l'' n'' r ↦ (ωIntra r).2 l'' n'')
        l' i.1 (Nat.le_of_lt i.isLt)) l)
  exact (memLp_grad_comp (hg_lip l n) h1_meas h1_L2).2

private lemma memLp_loc_exactGrad {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (l : Fin C) (n : Fin (N l)) (j : Fin γ) :
    MemLp (fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
      g l n (qhetFedLocalTraj (sg l n) μ γ
        (qhetFedIntraTraj sg Q₁ μ τ w₀
          (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n')
          l τ le_rfl)
        (fun p ↦ z.2 p l n) j.1 (Nat.le_of_lt j.isLt))) 2
      ((Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
        (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n')) := by
  let PIntra := Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁
  let PBatch := Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
  obtain ⟨hwAll_meas, hwAll_L2⟩ := memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ w₀ τ le_rfl
  have hw_meas : StronglyMeasurable (fun ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
      qhetFedIntraTraj sg Q₁ μ τ w₀
        (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n') l τ le_rfl) :=
    (continuous_apply l).comp_stronglyMeasurable hwAll_meas
  have hw_L2 : MemLp (fun ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
      qhetFedIntraTraj sg Q₁ μ τ w₀
        (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n') l τ le_rfl) 2
      PIntra :=
    hwAll_L2.mono hw_meas.aestronglyMeasurable (Eventually.of_forall fun ωIntra ↦
      norm_le_pi_norm (fun l' : Fin C ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
        (fun l'' n'' r ↦ (ωIntra r).1 l'' n'') (fun l'' n'' r ↦ (ωIntra r).2 l'' n'')
        l' τ le_rfl) l)
  obtain ⟨hloc_meas, hloc_L2⟩ := memLp_qhetFedLocalTraj_comp (Pξ l n) (hsg l n) (hg_lip l n)
    μ γ j.1 (Nat.le_of_lt j.isLt) hw_meas hw_L2
  have hmp_batch : MeasurePreserving
      (fun (b : Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) (p : Fin γ) ↦ b p l n)
      PBatch (Measure.pi fun _ : Fin γ ↦ Pξ l n) :=
    measurePreserving_pi
      (fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n')
      (fun _ : Fin γ ↦ Pξ l n) (fun _ ↦ measurePreserving_clusterDevEval N Pξ l n)
  have hmp_base := (MeasurePreserving.id PIntra).prod hmp_batch
  exact (memLp_grad_comp (hg_lip l n)
    (hloc_meas.comp_measurable hmp_base.measurable)
    (hloc_L2.comp_measurePreserving hmp_base)).2

private lemma integral_stage_martingale_sq {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (kIntra : ℕ) (hkIntra : kIntra ≤ τ) (kLoc : ℕ) (hkLoc : kLoc ≤ γ)
    (a : ∀ l : Fin C, Fin (N l) → ℝ) :
    ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
      ‖∑ l : Fin C, ∑ n : Fin (N l), a l n •
        (∑ i : Fin τ,
          (if i.1 < kIntra then
            Q₁ (sg l n (qhetFedIntraTraj sg Q₁ μ τ w₀
              (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n')
              l i.1 (Nat.le_of_lt i.isLt)) ((z.1 i).1 l n)) ((z.1 i).2 l n) -
            g l n (qhetFedIntraTraj sg Q₁ μ τ w₀
              (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n')
              l i.1 (Nat.le_of_lt i.isLt))
           else 0) +
         ∑ j : Fin γ,
          (if j.1 < kLoc then
            sg l n (qhetFedLocalTraj (sg l n) μ γ
              (qhetFedIntraTraj sg Q₁ μ τ w₀
                (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n')
                l τ le_rfl)
              (fun p ↦ z.2 p l n) j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n) -
            g l n (qhetFedLocalTraj (sg l n) μ γ
              (qhetFedIntraTraj sg Q₁ μ τ w₀
                (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n')
                l τ le_rfl)
              (fun p ↦ z.2 p l n) j.1 (Nat.le_of_lt j.isLt))
           else 0))‖ ^ 2
      ∂((Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
          (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n')) ≤
      ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 *
        (q₁ * (∑ i : Fin τ, if i.1 < kIntra then
          ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖g l n (qhetFedIntraTraj sg Q₁ μ τ w₀
              (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
              l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
            ∂(Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁)
          else 0) +
         ((kIntra : ℝ) * (1 + q₁) + (kLoc : ℝ)) * varBound) := by
  let ΩIntra := Fin τ → IntraStepSpace C N Ωξ ΩQ₁
  let PIntra : Measure ΩIntra := Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁
  let ΩStep := ∀ l' : Fin C, Fin (N l') → Ωξ
  let PStep : Measure ΩStep := Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
  let ΩBatch := Fin γ → ΩStep
  let PBatch : Measure ΩBatch := Measure.pi fun _ : Fin γ ↦ PStep
  let PBase := PIntra.prod PBatch
  let wIntra : ΩIntra → (l : Fin C) → (k : ℕ) → k ≤ τ → EuclideanSpace ℝ (Fin d) :=
    fun ωIntra l k hk ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
      (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n') l k hk
  let wTau : ΩIntra → Fin C → EuclideanSpace ℝ (Fin d) := fun ωIntra l ↦ wIntra ωIntra l τ le_rfl
  let wLoc : (l : Fin C) → Fin (N l) → ΩIntra × ΩBatch → (k : ℕ) → k ≤ γ →
      EuclideanSpace ℝ (Fin d) :=
    fun l n z k hk ↦ qhetFedLocalTraj (sg l n) μ γ (wTau z.1 l) (fun p ↦ z.2 p l n) k hk
  let MIntra : ΩIntra → EuclideanSpace ℝ (Fin d) := fun ωIntra ↦
    ∑ i : Fin τ, if i.1 < kIntra then
      ∑ l : Fin C, ∑ n : Fin (N l), a l n •
        (Q₁ (sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))
          ((ωIntra i).1 l n)) ((ωIntra i).2 l n) -
         g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)))
    else 0
  let MLoc : ΩIntra × ΩBatch → EuclideanSpace ℝ (Fin d) := fun z ↦
    ∑ j : Fin γ, if j.1 < kLoc then
      ∑ l : Fin C, ∑ n : Fin (N l), a l n •
        (sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n) -
         g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)))
    else 0
  obtain ⟨hMIntra_L2, hMIntra_le⟩ := integral_intra_martingale_sq Pξ PQ₁ Q₁ hsg hQ₁ hg_lip
    μ τ w₀ kIntra hkIntra a
  have hMLoc_L2 : MemLp MLoc 2 PBase := by
    refine memLp_sum_fun (by norm_num) Finset.univ fun j _ ↦ ?_
    split_ifs
    · refine memLp_sum_fun (by norm_num) Finset.univ fun l _ ↦
        memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦ ?_
      cases γ with
      | zero => exact Fin.elim0 j
      | succ m =>
        have hsg_L2 := local_step_batch_memLp Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ m w₀ l n j
        obtain ⟨hwAll_meas, hwAll_L2⟩ := memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ w₀
          τ le_rfl
        have hw_meas : StronglyMeasurable (fun ωIntra ↦ wTau ωIntra l) :=
          (continuous_apply l).comp_stronglyMeasurable hwAll_meas
        have hw_L2 : MemLp (fun ωIntra ↦ wTau ωIntra l) 2 PIntra :=
          hwAll_L2.mono hw_meas.aestronglyMeasurable (Eventually.of_forall fun ωIntra ↦
            norm_le_pi_norm (fun l' : Fin C ↦ wIntra ωIntra l' τ le_rfl) l)
        obtain ⟨hloc_meas, hloc_L2⟩ := memLp_qhetFedLocalTraj_comp (Pξ l n) (hsg l n) (hg_lip l n)
          μ (m + 1) j.1 (Nat.le_of_lt j.isLt) hw_meas hw_L2
        have hmp_batch : MeasurePreserving
            (fun (b : Fin (m + 1) → ΩStep) (p : Fin (m + 1)) ↦ b p l n)
            (Measure.pi fun _ : Fin (m + 1) ↦ PStep)
            (Measure.pi fun _ : Fin (m + 1) ↦ Pξ l n) :=
          measurePreserving_pi (fun _ : Fin (m + 1) ↦ PStep)
            (fun _ : Fin (m + 1) ↦ Pξ l n) (fun _ ↦ measurePreserving_clusterDevEval N Pξ l n)
        have hmp_base := (MeasurePreserving.id PIntra).prod hmp_batch
        have hg_L2 := (memLp_grad_comp (hg_lip l n)
          (hloc_meas.comp_measurable hmp_base.measurable)
          (hloc_L2.comp_measurePreserving hmp_base)).2
        exact (hsg_L2.sub hg_L2).const_smul (a l n)
    · exact MemLp.zero
  have hMLoc_zero : ∀ ωIntra : ΩIntra, ∫ ωBatch : ΩBatch, MLoc (ωIntra, ωBatch) ∂PBatch = 0 := by
    intro ωIntra
    cases γ with
    | zero => simp [MLoc]
    | succ m =>
      have hterm : ∀ (j : Fin (m + 1)) (l : Fin C) (n : Fin (N l)),
          Integrable (fun ωBatch : ΩBatch ↦ a l n •
            (sg l n (wLoc l n (ωIntra, ωBatch) j.1 (Nat.le_of_lt j.isLt)) (ωBatch j l n) -
             g l n (wLoc l n (ωIntra, ωBatch) j.1 (Nat.le_of_lt j.isLt)))) PBatch ∧
          ∫ ωBatch : ΩBatch, a l n •
            (sg l n (wLoc l n (ωIntra, ωBatch) j.1 (Nat.le_of_lt j.isLt)) (ωBatch j l n) -
             g l n (wLoc l n (ωIntra, ωBatch) j.1 (Nat.le_of_lt j.isLt))) ∂PBatch = 0 := by
        intro j l n
        have hmp_batch : MeasurePreserving
            (fun (b : Fin (m + 1) → ΩStep) (p : Fin (m + 1)) ↦ b p l n)
            PBatch (Measure.pi fun _ : Fin (m + 1) ↦ Pξ l n) :=
          measurePreserving_pi (fun _ : Fin (m + 1) ↦ PStep)
            (fun _ : Fin (m + 1) ↦ Pξ l n) (fun _ ↦ measurePreserving_clusterDevEval N Pξ l n)
        obtain ⟨hloc_meas, hloc_L2⟩ := memLp_qhetFedLocalTraj (Pξ l n) (hsg l n) (hg_lip l n)
          μ (m + 1) (wTau ωIntra l) j.1 (Nat.le_of_lt j.isLt)
        have hX_indep : ∀ ξLoc u,
            qhetFedLocalTraj (sg l n) μ (m + 1) (wTau ωIntra l)
              (Function.update ξLoc j u) j.1 (Nat.le_of_lt j.isLt) =
            qhetFedLocalTraj (sg l n) μ (m + 1) (wTau ωIntra l) ξLoc j.1
              (Nat.le_of_lt j.isLt) := fun ξLoc u ↦
          qhetFedLocalTraj_indep (sg l n) μ (m + 1) (wTau ωIntra l) j.1
            (Nat.le_of_lt j.isLt) _ _ fun p hp ↦ Function.update_of_ne (Fin.ne_of_lt hp) u ξLoc
        have hK_le : ∀ w, ∫ ξ, ‖sg l n w ξ‖ ^ 2 ∂(Pξ l n) ≤
            (2 * ‖g l n 0‖ ^ 2 + varBound) + (2 * L ^ 2) * ‖w‖ ^ 2 := by
          intro w
          have h1 : ‖g l n w‖ ≤ ‖g l n 0‖ + ‖g l n w - g l n 0‖ := by
            simpa using norm_add_le (g l n 0) (g l n w - g l n 0)
          have h2 : ‖g l n w - g l n 0‖ ≤ L * ‖w‖ := by simpa using hg_lip l n w 0
          have h3 : ‖g l n w‖ ≤ ‖g l n 0‖ + L * ‖w‖ := h1.trans (add_le_add le_rfl h2)
          have h4 : ‖g l n w‖ ^ 2 ≤ (‖g l n 0‖ + L * ‖w‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h3 2
          have hgw : ‖g l n w‖ ^ 2 ≤ 2 * ‖g l n 0‖ ^ 2 + 2 * L ^ 2 * ‖w‖ ^ 2 := by
            nlinarith [sq_nonneg (‖g l n 0‖ - L * ‖w‖)]
          linarith [(memLp_and_sq_norm_stochGrad (hsg l n) w).2]
        have hvar0 : 0 ≤ varBound := (hsg l n).1
        have hsg_1 := memLp_comp_fin_step j hloc_meas hloc_L2 hX_indep (hsg l n).2.1
          (fun w ↦ (memLp_and_sq_norm_stochGrad (hsg l n) w).1.integrable_norm_pow
            (by norm_num))
          (by positivity) (by positivity) hK_le
        have hg_1 := memLp_grad_comp (hg_lip l n) hloc_meas hloc_L2
        have hint_sub : Integrable (fun ξLoc : Fin (m + 1) → Ωξ ↦
            sg l n (qhetFedLocalTraj (sg l n) μ (m + 1) (wTau ωIntra l) ξLoc j.1
              (Nat.le_of_lt j.isLt)) (ξLoc j) -
            g l n (qhetFedLocalTraj (sg l n) μ (m + 1) (wTau ωIntra l) ξLoc j.1
              (Nat.le_of_lt j.isLt))) (Measure.pi fun _ ↦ Pξ l n) :=
          (hsg_1.2.sub hg_1.2).integrable one_le_two
        refine ⟨hmp_batch.integrable_comp_of_integrable (hint_sub.smul (a l n)), ?_⟩
        have hae : AEStronglyMeasurable (fun ξLoc : Fin (m + 1) → Ωξ ↦
            sg l n (qhetFedLocalTraj (sg l n) μ (m + 1) (wTau ωIntra l) ξLoc j.1
              (Nat.le_of_lt j.isLt)) (ξLoc j) -
            g l n (qhetFedLocalTraj (sg l n) μ (m + 1) (wTau ωIntra l) ξLoc j.1
              (Nat.le_of_lt j.isLt)))
            (Measure.map (fun (b : Fin (m + 1) → ΩStep) (p : Fin (m + 1)) ↦ b p l n) PBatch) := by
          rw [hmp_batch.map_eq]
          exact (hsg_1.1.sub hg_1.1).aestronglyMeasurable
        have hmap := integral_map hmp_batch.measurable.aemeasurable hae
        rw [hmp_batch.map_eq] at hmap
        rw [integral_smul]
        change a l n • ∫ b : Fin (m + 1) → ΩStep, (fun ξLoc : Fin (m + 1) → Ωξ ↦
          sg l n (qhetFedLocalTraj (sg l n) μ (m + 1) (wTau ωIntra l) ξLoc j.1
            (Nat.le_of_lt j.isLt)) (ξLoc j) -
          g l n (qhetFedLocalTraj (sg l n) μ (m + 1) (wTau ωIntra l) ξLoc j.1
            (Nat.le_of_lt j.isLt))) (fun p ↦ b p l n) ∂PBatch = 0
        rw [← hmap]
        have hstep0 := integral_comp_fin_step j hX_indep
          (hsg_1.2.integrable one_le_two) (hsg l n).2.2.2.2.1
        rw [integral_sub (hsg_1.2.integrable one_le_two) (hg_1.2.integrable one_le_two),
          hstep0, sub_self, smul_zero]
      have hint_j : ∀ j : Fin (m + 1), Integrable (fun ωBatch : ΩBatch ↦
          if j.1 < kLoc then
            ∑ l : Fin C, ∑ n : Fin (N l), a l n •
              (sg l n (wLoc l n (ωIntra, ωBatch) j.1 (Nat.le_of_lt j.isLt)) (ωBatch j l n) -
               g l n (wLoc l n (ωIntra, ωBatch) j.1 (Nat.le_of_lt j.isLt)))
          else 0) PBatch := by
        intro j
        split_ifs
        · exact integrable_finsetSum Finset.univ fun l _ ↦
            integrable_finsetSum Finset.univ fun n _ ↦ (hterm j l n).1
        · exact integrable_zero _ _ _
      change ∫ ωBatch : ΩBatch, ∑ j : Fin (m + 1), _ ∂PBatch = 0
      rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs
      · rw [integral_finsetSum Finset.univ fun l _ ↦
          integrable_finsetSum Finset.univ fun n _ ↦ (hterm j l n).1]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun n _ ↦ (hterm j l n).1]
        exact Finset.sum_eq_zero fun n _ ↦ (hterm j l n).2
      · simp
  have hMLoc_le : ∫ z : ΩIntra × ΩBatch, ‖MLoc z‖ ^ 2 ∂PBase ≤
      ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 * ((kLoc : ℝ) * varBound) := by
    have hint_sq : Integrable (fun z : ΩIntra × ΩBatch ↦ ‖MLoc z‖ ^ 2) PBase :=
      hMLoc_L2.integrable_norm_pow (by norm_num)
    rw [integral_prod _ hint_sq]
    have hinner : ∀ ωIntra : ΩIntra,
        ∫ ωBatch : ΩBatch, ‖MLoc (ωIntra, ωBatch)‖ ^ 2 ∂PBatch ≤
          ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 * ((kLoc : ℝ) * varBound) :=
      fun ωIntra ↦ integral_batch_martingale_sq Pξ hsg hg_lip μ γ (wTau ωIntra)
        kLoc hkLoc a
    calc ∫ ωIntra : ΩIntra, ∫ ωBatch : ΩBatch, ‖MLoc (ωIntra, ωBatch)‖ ^ 2 ∂PBatch ∂PIntra
        ≤ ∫ _ωIntra : ΩIntra,
            ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 * ((kLoc : ℝ) * varBound) ∂PIntra :=
          integral_mono hint_sq.integral_prod_left (integrable_const _) hinner
      _ = ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 * ((kLoc : ℝ) * varBound) := by
          rw [integral_const]
          simp only [probReal_univ, smul_eq_mul, one_mul]
  have hpt_z : ∀ z : ΩIntra × ΩBatch,
      (∑ l : Fin C, ∑ n : Fin (N l), a l n •
        (∑ i : Fin τ,
          (if i.1 < kIntra then
            Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
              ((z.1 i).1 l n)) ((z.1 i).2 l n) -
            g l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
           else 0) +
         ∑ j : Fin γ,
          (if j.1 < kLoc then
            sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n) -
            g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))
           else 0))) =
      MIntra z.1 + MLoc z := by
    intro z
    dsimp only [MIntra, MLoc]
    have hsmul_ite : ∀ (p : Prop) [Decidable p] (c : ℝ) (v : EuclideanSpace ℝ (Fin d)),
        c • (if p then v else 0) = if p then c • v else 0 := by
      intro p _ c v; split_ifs <;> simp
    simp_rw [smul_add, Finset.smul_sum, hsmul_ite, Finset.sum_add_distrib, sum_ite_lt_cluster]
  have hnorm_eq :
      (fun z : ΩIntra × ΩBatch ↦
        ‖∑ l : Fin C, ∑ n : Fin (N l), a l n •
          (∑ i : Fin τ,
            (if i.1 < kIntra then
              Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
                ((z.1 i).1 l n)) ((z.1 i).2 l n) -
              g l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
             else 0) +
           ∑ j : Fin γ,
            (if j.1 < kLoc then
              sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n) -
              g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))
             else 0))‖ ^ 2) =
      fun z : ΩIntra × ΩBatch ↦ ‖MIntra z.1 + MLoc z‖ ^ 2 := by
    funext z
    rw [hpt_z z]
  rw [hnorm_eq, integral_prod_add_norm_sq hMIntra_L2 hMLoc_L2 hMLoc_zero]
  refine (add_le_add hMIntra_le hMLoc_le).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

private lemma sq_norm_stage_det_le {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (kIntra : ℕ) (hkIntra : kIntra ≤ τ) (kLoc : ℕ) (hkLoc : kLoc ≤ γ)
    (a : ∀ l : Fin C, Fin (N l) → ℝ)
    (ha_nonneg : ∀ l n, 0 ≤ a l n)
    (ha_sum : (∑ l : Fin C, ∑ n : Fin (N l), a l n) = 1) :
    ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
      ‖∑ l : Fin C, ∑ n : Fin (N l), a l n •
        ((∑ i : Fin τ, if i.1 < kIntra then
          g l n (qhetFedIntraTraj sg Q₁ μ τ w₀
            (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n')
            l i.1 (Nat.le_of_lt i.isLt))
          else 0) +
         (∑ j : Fin γ, if j.1 < kLoc then
          g l n (qhetFedLocalTraj (sg l n) μ γ
            (qhetFedIntraTraj sg Q₁ μ τ w₀
              (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n')
              l τ le_rfl)
            (fun p ↦ z.2 p l n) j.1 (Nat.le_of_lt j.isLt))
          else 0))‖ ^ 2
      ∂((Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
          (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n')) ≤
      ((kIntra : ℝ) + (kLoc : ℝ)) * ∑ l : Fin C, ∑ n : Fin (N l), a l n *
        ((∑ i : Fin τ, if i.1 < kIntra then
          ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖g l n (qhetFedIntraTraj sg Q₁ μ τ w₀
              (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
              l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
            ∂(Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁)
          else 0) +
         (∑ j : Fin γ, if j.1 < kLoc then
          ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
            ‖g l n (qhetFedLocalTraj (sg l n) μ γ
              (qhetFedIntraTraj sg Q₁ μ τ w₀
                (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n')
                l τ le_rfl)
              (fun p ↦ z.2 p l n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
            ∂((Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
                (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'))
          else 0)) := by
  let ΩIntra := Fin τ → IntraStepSpace C N Ωξ ΩQ₁
  let PIntra : Measure ΩIntra := Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁
  let ΩBatch := Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ
  let PBatch : Measure ΩBatch :=
    Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
  let PBase := PIntra.prod PBatch
  let wIntra : ΩIntra → (l : Fin C) → (k : ℕ) → k ≤ τ → EuclideanSpace ℝ (Fin d) :=
    fun ωIntra l k hk ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
      (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n') l k hk
  let wLoc : (l : Fin C) → Fin (N l) → ΩIntra × ΩBatch → (k : ℕ) → k ≤ γ →
      EuclideanSpace ℝ (Fin d) :=
    fun l n z k hk ↦ qhetFedLocalTraj (sg l n) μ γ (wIntra z.1 l τ le_rfl) (fun p ↦ z.2 p l n) k hk
  have gIntraL2 : ∀ (l : Fin C) (n : Fin (N l)) (i : Fin τ),
      MemLp (fun ωIntra : ΩIntra ↦ g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))) 2 PIntra :=
    memLp_intra_exactGrad Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ w₀
  have gLocL2 : ∀ (l : Fin C) (n : Fin (N l)) (j : Fin γ),
      MemLp (fun z : ΩIntra × ΩBatch ↦ g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))) 2 PBase :=
    memLp_loc_exactGrad Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀
  let D : ΩIntra × ΩBatch → EuclideanSpace ℝ (Fin d) := fun z ↦
    ∑ l : Fin C, ∑ n : Fin (N l), a l n •
      ((∑ i : Fin τ, if i.1 < kIntra then g l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt)) else 0) +
       (∑ j : Fin γ, if j.1 < kLoc then g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) else 0))
  have hD_L2 : MemLp D 2 PBase := by
    refine memLp_sum_fun (by norm_num) Finset.univ fun l _ ↦
      memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦ ?_
    refine ((memLp_sum_fun (by norm_num) Finset.univ fun i _ ↦ ?_).add
      (memLp_sum_fun (by norm_num) Finset.univ fun j _ ↦ ?_)).const_smul (a l n)
    · split_ifs
      · exact (gIntraL2 l n i).comp_fst PBatch
      · exact MemLp.zero
    · split_ifs
      · exact gLocL2 l n j
      · exact MemLp.zero
  have hint_L : Integrable (fun z : ΩIntra × ΩBatch ↦ ‖D z‖ ^ 2) PBase :=
    hD_L2.integrable_norm_pow (by norm_num)
  have hpt : ∀ z : ΩIntra × ΩBatch,
      ‖D z‖ ^ 2 ≤ ((kIntra : ℝ) + (kLoc : ℝ)) *
        ((∑ i : Fin τ, if i.1 < kIntra then
            ∑ l : Fin C, ∑ n : Fin (N l), a l n *
              ‖g l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
          else 0) +
         (∑ j : Fin γ, if j.1 < kLoc then
            ∑ l : Fin C, ∑ n : Fin (N l), a l n *
              ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
          else 0)) := by
    intro z
    let uVec : Fin kIntra → EuclideanSpace ℝ (Fin d) := fun i' ↦
      ∑ l : Fin C, ∑ n : Fin (N l),
        a l n • g l n (wIntra z.1 l i'.1 (lt_of_lt_of_le i'.isLt hkIntra).le)
    let wVec : Fin kLoc → EuclideanSpace ℝ (Fin d) := fun j' ↦
      ∑ l : Fin C, ∑ n : Fin (N l),
        a l n • g l n (wLoc l n z j'.1 (lt_of_lt_of_le j'.isLt hkLoc).le)
    have hrew_D : D z = (∑ i' : Fin kIntra, uVec i') + (∑ j' : Fin kLoc, wVec j') := by
      dsimp only [D]
      have hsmul_ite : ∀ (p : Prop) [Decidable p] (c : ℝ) (v : EuclideanSpace ℝ (Fin d)),
          c • (if p then v else 0) = if p then c • v else 0 := by
        intro p _ c v; split_ifs <;> simp
      simp_rw [smul_add, Finset.smul_sum, hsmul_ite, Finset.sum_add_distrib, sum_ite_lt_cluster]
      congr 1
      · exact sum_ite_lt_eq_sum_fin τ kIntra hkIntra
          (fun i hi ↦ ∑ l : Fin C, ∑ n : Fin (N l), a l n • g l n (wIntra z.1 l i hi.le))
      · exact sum_ite_lt_eq_sum_fin γ kLoc hkLoc
          (fun j hj ↦ ∑ l : Fin C, ∑ n : Fin (N l), a l n • g l n (wLoc l n z j hj.le))
    have hcs1 : ‖(∑ i' : Fin kIntra, uVec i') + (∑ j' : Fin kLoc, wVec j')‖ ^ 2 ≤
        ((kIntra : ℝ) + (kLoc : ℝ)) *
          ((∑ i' : Fin kIntra, ‖uVec i'‖ ^ 2) + (∑ j' : Fin kLoc, ‖wVec j'‖ ^ 2)) :=
      sq_norm_sum_add_sum_le uVec wVec
    have hu_le : (∑ i' : Fin kIntra, ‖uVec i'‖ ^ 2) ≤
        ∑ i : Fin τ, if i.1 < kIntra then
          ∑ l : Fin C, ∑ n : Fin (N l), a l n *
            ‖g l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
        else 0 := by
      rw [sum_ite_lt_eq_sum_fin τ kIntra hkIntra (fun i hi ↦
        ∑ l : Fin C, ∑ n : Fin (N l), a l n * ‖g l n (wIntra z.1 l i hi.le)‖ ^ 2)]
      exact Finset.sum_le_sum fun i' _ ↦
        sq_norm_weighted_nested_sum_le a ha_nonneg ha_sum
          (fun l n ↦ g l n (wIntra z.1 l i'.1 (lt_of_lt_of_le i'.isLt hkIntra).le))
    have hw_le : (∑ j' : Fin kLoc, ‖wVec j'‖ ^ 2) ≤
        ∑ j : Fin γ, if j.1 < kLoc then
          ∑ l : Fin C, ∑ n : Fin (N l), a l n *
            ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
        else 0 := by
      rw [sum_ite_lt_eq_sum_fin γ kLoc hkLoc (fun j hj ↦
        ∑ l : Fin C, ∑ n : Fin (N l), a l n * ‖g l n (wLoc l n z j hj.le)‖ ^ 2)]
      exact Finset.sum_le_sum fun j' _ ↦
        sq_norm_weighted_nested_sum_le a ha_nonneg ha_sum
          (fun l n ↦ g l n (wLoc l n z j'.1 (lt_of_lt_of_le j'.isLt hkLoc).le))
    rw [hrew_D]
    exact hcs1.trans (mul_le_mul_of_nonneg_left (add_le_add hu_le hw_le) (by positivity))
  have hint_intra : ∀ (l : Fin C) (n : Fin (N l)) (i : Fin τ),
      Integrable (fun z : ΩIntra × ΩBatch ↦
        ‖g l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2) PBase :=
    fun l n i ↦ ((gIntraL2 l n i).comp_fst PBatch).integrable_norm_pow (by norm_num)
  have hint_loc : ∀ (l : Fin C) (n : Fin (N l)) (j : Fin γ),
      Integrable (fun z : ΩIntra × ΩBatch ↦
        ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2) PBase :=
    fun l n j ↦ (gLocL2 l n j).integrable_norm_pow (by norm_num)
  have hint_R : Integrable (fun z : ΩIntra × ΩBatch ↦
      ((kIntra : ℝ) + (kLoc : ℝ)) *
        ((∑ i : Fin τ, if i.1 < kIntra then
            ∑ l : Fin C, ∑ n : Fin (N l), a l n *
              ‖g l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
          else 0) +
         (∑ j : Fin γ, if j.1 < kLoc then
            ∑ l : Fin C, ∑ n : Fin (N l), a l n *
              ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
          else 0))) PBase := by
    refine Integrable.const_mul (Integrable.add ?_ ?_) _
    · refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      split_ifs
      · exact integrable_finsetSum Finset.univ fun l _ ↦
          integrable_finsetSum Finset.univ fun n _ ↦ (hint_intra l n i).const_mul _
      · exact integrable_zero _ _ _
    · refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
      split_ifs
      · exact integrable_finsetSum Finset.univ fun l _ ↦
          integrable_finsetSum Finset.univ fun n _ ↦ (hint_loc l n j).const_mul _
      · exact integrable_zero _ _ _
  have hm := integral_mono hint_L hint_R hpt
  refine hm.trans_eq ?_
  rw [integral_const_mul, integral_add
    (integrable_finsetSum Finset.univ fun i _ ↦ by
      split_ifs
      · exact integrable_finsetSum Finset.univ fun l _ ↦
          integrable_finsetSum Finset.univ fun n _ ↦ (hint_intra l n i).const_mul _
      · exact integrable_zero _ _ _)
    (integrable_finsetSum Finset.univ fun j _ ↦ by
      split_ifs
      · exact integrable_finsetSum Finset.univ fun l _ ↦
          integrable_finsetSum Finset.univ fun n _ ↦ (hint_loc l n j).const_mul _
      · exact integrable_zero _ _ _)]
  congr 1
  have hS1 :
      (∫ z : ΩIntra × ΩBatch, ∑ i : Fin τ, if i.1 < kIntra then
          ∑ l : Fin C, ∑ n : Fin (N l), a l n *
            ‖g l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
        else 0 ∂PBase) =
      ∑ l : Fin C, ∑ n : Fin (N l), a l n *
        (∑ i : Fin τ, if i.1 < kIntra then
          ∫ ωIntra : ΩIntra, ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
        else 0) := by
    have hpt1 : ∀ z : ΩIntra × ΩBatch,
        (∑ i : Fin τ, if i.1 < kIntra then
          ∑ l : Fin C, ∑ n : Fin (N l), a l n *
            ‖g l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 else 0) =
        ∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, if i.1 < kIntra then
          a l n * ‖g l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 else 0 :=
      fun z ↦ (sum_ite_lt_cluster τ fun l n i ↦
        a l n * ‖g l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2).symm
    simp_rw [hpt1]
    have hi_int : ∀ l n (i : Fin τ), Integrable (fun z : ΩIntra × ΩBatch ↦
        if i.1 < kIntra then a l n * ‖g l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
        else 0) PBase := fun l n i ↦ by
      split_ifs
      · exact (hint_intra l n i).const_mul _
      · exact integrable_zero _ _ _
    rw [integral_finsetSum Finset.univ fun l _ ↦
      integrable_finsetSum Finset.univ fun n _ ↦
        integrable_finsetSum Finset.univ fun i _ ↦ hi_int l n i]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun n _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦ hi_int l n i]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun i _ ↦ hi_int l n i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [integral_const_mul, integral_fun_fst
        (fun ωIntra : ΩIntra ↦ ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2)]
      simp
    · simp
  have hS2 :
      (∫ z : ΩIntra × ΩBatch, ∑ j : Fin γ, if j.1 < kLoc then
          ∑ l : Fin C, ∑ n : Fin (N l), a l n *
            ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
        else 0 ∂PBase) =
      ∑ l : Fin C, ∑ n : Fin (N l), a l n *
        (∑ j : Fin γ, if j.1 < kLoc then
          ∫ z : ΩIntra × ΩBatch, ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase
        else 0) := by
    have hpt2 : ∀ z : ΩIntra × ΩBatch,
        (∑ j : Fin γ, if j.1 < kLoc then
          ∑ l : Fin C, ∑ n : Fin (N l), a l n *
            ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 else 0) =
        ∑ l : Fin C, ∑ n : Fin (N l), ∑ j : Fin γ, if j.1 < kLoc then
          a l n * ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 else 0 :=
      fun z ↦ (sum_ite_lt_cluster γ fun l n j ↦
        a l n * ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2).symm
    simp_rw [hpt2]
    have hj_int : ∀ l n (j : Fin γ), Integrable (fun z : ΩIntra × ΩBatch ↦
        if j.1 < kLoc then a l n * ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
        else 0) PBase := fun l n j ↦ by
      split_ifs
      · exact (hint_loc l n j).const_mul _
      · exact integrable_zero _ _ _
    rw [integral_finsetSum Finset.univ fun l _ ↦
      integrable_finsetSum Finset.univ fun n _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hj_int l n j]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun n _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hj_int l n j]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hj_int l n j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [integral_const_mul]
    · simp
  rw [hS1, hS2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Unified stage martingale-plus-drift `L^2` and second-moment bound on
`(Fin τ → IntraStepSpace) × (Fin γ → ∀ l', Fin (N l') → Ωξ)` for arbitrary non-negative
normalized cluster-device weights `a` and cutoffs `kIntra ≤ τ`, `kLoc ≤ γ`. -/
theorem integral_weighted_stage_update_sq {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (kIntra : ℕ) (hkIntra : kIntra ≤ τ) (kLoc : ℕ) (hkLoc : kLoc ≤ γ)
    (a : ∀ l : Fin C, Fin (N l) → ℝ)
    (ha_nonneg : ∀ l n, 0 ≤ a l n)
    (ha_sum : (∑ l : Fin C, ∑ n : Fin (N l), a l n) = 1) :
    MemLp (fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
      (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
      ∑ l : Fin C, ∑ n : Fin (N l), a l n •
        ((∑ i : Fin τ, if i.1 < kIntra then
          Q₁ (sg l n (qhetFedIntraTraj sg Q₁ μ τ w₀
            (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n')
            l i.1 (Nat.le_of_lt i.isLt)) ((z.1 i).1 l n)) ((z.1 i).2 l n)
          else 0) +
         (∑ j : Fin γ, if j.1 < kLoc then
          sg l n (qhetFedLocalTraj (sg l n) μ γ
            (qhetFedIntraTraj sg Q₁ μ τ w₀
              (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n')
              l τ le_rfl)
            (fun p ↦ z.2 p l n) j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)
          else 0))) 2
      ((Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
        (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n')) ∧
    ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
      ‖∑ l : Fin C, ∑ n : Fin (N l), a l n •
        ((∑ i : Fin τ, if i.1 < kIntra then
          Q₁ (sg l n (qhetFedIntraTraj sg Q₁ μ τ w₀
            (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n')
            l i.1 (Nat.le_of_lt i.isLt)) ((z.1 i).1 l n)) ((z.1 i).2 l n)
          else 0) +
         (∑ j : Fin γ, if j.1 < kLoc then
          sg l n (qhetFedLocalTraj (sg l n) μ γ
            (qhetFedIntraTraj sg Q₁ μ τ w₀
              (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n')
              l τ le_rfl)
            (fun p ↦ z.2 p l n) j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)
          else 0))‖ ^ 2
      ∂((Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
          (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n')) ≤
      2 * ((kIntra : ℝ) + (kLoc : ℝ)) * ∑ l : Fin C, ∑ n : Fin (N l), a l n *
        ((∑ i : Fin τ, if i.1 < kIntra then
          ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖g l n (qhetFedIntraTraj sg Q₁ μ τ w₀
              (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
              l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
            ∂(Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁)
          else 0) +
         (∑ j : Fin γ, if j.1 < kLoc then
          ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
            ‖g l n (qhetFedLocalTraj (sg l n) μ γ
              (qhetFedIntraTraj sg Q₁ μ τ w₀
                (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n')
                l τ le_rfl)
              (fun p ↦ z.2 p l n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
            ∂((Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
                (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'))
          else 0)) +
      2 * ∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 *
        (q₁ * (∑ i : Fin τ, if i.1 < kIntra then
          ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖g l n (qhetFedIntraTraj sg Q₁ μ τ w₀
              (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
              l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
            ∂(Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁)
          else 0) +
         ((kIntra : ℝ) * (1 + q₁) + (kLoc : ℝ)) * varBound) := by
  let ΩIntra := Fin τ → IntraStepSpace C N Ωξ ΩQ₁
  let PIntra : Measure ΩIntra := Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁
  let ΩBatch := Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ
  let PBatch : Measure ΩBatch :=
    Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
  let PBase := PIntra.prod PBatch
  let wIntra : ΩIntra → (l : Fin C) → (k : ℕ) → k ≤ τ → EuclideanSpace ℝ (Fin d) :=
    fun ωIntra l k hk ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
      (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n') l k hk
  let wLoc : (l : Fin C) → Fin (N l) → ΩIntra × ΩBatch → (k : ℕ) → k ≤ γ →
      EuclideanSpace ℝ (Fin d) :=
    fun l n z k hk ↦ qhetFedLocalTraj (sg l n) μ γ (wIntra z.1 l τ le_rfl) (fun p ↦ z.2 p l n) k hk
  let U : ΩIntra × ΩBatch → EuclideanSpace ℝ (Fin d) := fun z ↦
    ∑ l : Fin C, ∑ n : Fin (N l), a l n •
      ((∑ i : Fin τ, if i.1 < kIntra then
        Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
          ((z.1 i).1 l n)) ((z.1 i).2 l n)
        else 0) +
       (∑ j : Fin γ, if j.1 < kLoc then
        sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)
        else 0))
  let D : ΩIntra × ΩBatch → EuclideanSpace ℝ (Fin d) := fun z ↦
    ∑ l : Fin C, ∑ n : Fin (N l), a l n •
      ((∑ i : Fin τ, if i.1 < kIntra then g l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt)) else 0) +
       (∑ j : Fin γ, if j.1 < kLoc then g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) else 0))
  let M : ΩIntra × ΩBatch → EuclideanSpace ℝ (Fin d) := fun z ↦
    ∑ l : Fin C, ∑ n : Fin (N l), a l n •
      (∑ i : Fin τ,
        (if i.1 < kIntra then
          Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
            ((z.1 i).1 l n)) ((z.1 i).2 l n) -
          g l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
         else 0) +
       ∑ j : Fin γ,
        (if j.1 < kLoc then
          sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n) -
          g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))
         else 0))
  have hU_eq : ∀ z, U z = D z + M z := by
    intro z
    dsimp only [U, D, M]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← smul_add, add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 2
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp [add_sub_cancel]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp [add_sub_cancel]
  have hD_L2 : MemLp D 2 PBase := by
    refine memLp_sum_fun (by norm_num) Finset.univ fun l _ ↦
      memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦ ?_
    refine ((memLp_sum_fun (by norm_num) Finset.univ fun i _ ↦ ?_).add
      (memLp_sum_fun (by norm_num) Finset.univ fun j _ ↦ ?_)).const_smul (a l n)
    · split_ifs
      · exact (memLp_intra_exactGrad Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ w₀ l n i).comp_fst PBatch
      · exact MemLp.zero
    · split_ifs
      · exact memLp_loc_exactGrad Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀ l n j
      · exact MemLp.zero
  have hU_L2 : MemLp U 2 PBase := by
    refine memLp_sum_fun (by norm_num) Finset.univ fun l _ ↦
      memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦ ?_
    refine ((memLp_sum_fun (by norm_num) Finset.univ fun i _ ↦ ?_).add
      (memLp_sum_fun (by norm_num) Finset.univ fun j _ ↦ ?_)).const_smul (a l n)
    · split_ifs
      · cases τ with
        | zero => exact Fin.elim0 i
        | succ m =>
          exact (intra_step_memLp_and_integral Pξ PQ₁ Q₁ hsg hQ₁ hg_lip
            μ m w₀ l n i).1.comp_fst PBatch
      · exact MemLp.zero
    · split_ifs
      · cases γ with
        | zero => exact Fin.elim0 j
        | succ m => exact local_step_batch_memLp Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ m w₀ l n j
      · exact MemLp.zero
  refine ⟨hU_L2, ?_⟩
  have hM_eq : M = fun z ↦ U z - D z := by funext z; rw [hU_eq z, add_sub_cancel_left]
  have hM_L2 : MemLp M 2 PBase := hM_eq ▸ hU_L2.sub hD_L2
  have hD2 : Integrable (fun z : ΩIntra × ΩBatch ↦ 2 * ‖D z‖ ^ 2) PBase :=
    (hD_L2.integrable_norm_pow (by norm_num)).const_mul 2
  have hM2 : Integrable (fun z : ΩIntra × ΩBatch ↦ 2 * ‖M z‖ ^ 2) PBase :=
    (hM_L2.integrable_norm_pow (by norm_num)).const_mul 2
  have hmono : ∫ z : ΩIntra × ΩBatch, ‖U z‖ ^ 2 ∂PBase ≤
      2 * (∫ z : ΩIntra × ΩBatch, ‖D z‖ ^ 2 ∂PBase) +
      2 * (∫ z : ΩIntra × ΩBatch, ‖M z‖ ^ 2 ∂PBase) := by
    have hm := integral_mono (hU_L2.integrable_norm_pow (by norm_num)) (hD2.add hM2) fun z ↦ by
      rw [hU_eq z]; exact sq_norm_add_le (D z) (M z)
    exact hm.trans_eq ((integral_add hD2 hM2).trans
      (by rw [integral_const_mul, integral_const_mul]))
  have hD_b := sq_norm_stage_det_le Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀
    kIntra hkIntra kLoc hkLoc a ha_nonneg ha_sum
  have hM_b := integral_stage_martingale_sq Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀
    kIntra hkIntra kLoc hkLoc a
  refine hmono.trans ?_
  rw [mul_assoc 2 ((kIntra : ℝ) + (kLoc : ℝ)) _]
  exact add_le_add (mul_le_mul_of_nonneg_left hD_b (by norm_num))
    (mul_le_mul_of_nonneg_left hM_b (by norm_num))

end StageMartingaleAndDrift

end Papers.arxiv_2403_01540
