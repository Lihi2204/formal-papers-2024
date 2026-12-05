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

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2403_01540.QHetFedDriftSum
public import Papers.arxiv_2403_01540.QHetFedProbability
public import Papers.arxiv_2403_01540.SystemAndAlgorithms

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2403_01540.ConvergenceQHetFedOneRound
import Papers.arxiv_2403_01540.ProbabilityTools
import Papers.arxiv_2403_01540.QHetFedRoundExpectation
import Papers.arxiv_2403_01540.QHetFedRoundVariance

/-!
# One-Round Descent and Polyak–Łojasiewicz Contraction for `QHetFed`

Establishes the one-round expected objective descent inequality (`qhetFed_oneRound_descent`) and
the one-round Polyak–Łojasiewicz optimality gap contraction (`qhetFed_oneRound_pl_descent`)
for `QHetFed`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_01540

section OneRoundDescent

private lemma memLp_grad_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P]
    {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hg : ∀ w₁ w₂, ‖g w₁ - g w₂‖ ≤ L * ‖w₁ - w₂‖)
    {W : Ω → EuclideanSpace ℝ (Fin d)}
    (hW_meas : StronglyMeasurable W) (hW_L2 : MemLp W 2 P) :
    StronglyMeasurable (fun ω ↦ g (W ω)) ∧ MemLp (fun ω ↦ g (W ω)) 2 P := by
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro w ε hε
    refine ⟨ε / max L 1, by positivity, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    calc ‖g y - g w‖
        ≤ L * ‖y - w‖ := hg y w
      _ ≤ max L 1 * ‖y - w‖ := mul_le_mul_of_nonneg_right (le_max_left L 1) (norm_nonneg _)
      _ < max L 1 * (ε / max L 1) := mul_lt_mul_of_pos_left hy (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hmeas : StronglyMeasurable (fun ω ↦ g (W ω)) := hg_cont.comp_stronglyMeasurable hW_meas
  refine ⟨hmeas, ?_⟩
  have hdom : MemLp (fun ω ↦ ‖g 0‖ + max L 0 * ‖W ω‖) 2 P :=
    (memLp_const ‖g 0‖).add (hW_L2.norm.const_smul (max L 0))
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have htri : ‖g (W ω)‖ ≤ ‖g 0‖ + ‖g (W ω) - g 0‖ := by
    simpa using norm_add_le (g 0) (g (W ω) - g 0)
  have hlip : ‖g (W ω) - g 0‖ ≤ L * ‖W ω‖ := by simpa using hg (W ω) 0
  have hle : L * ‖W ω‖ ≤ max L 0 * ‖W ω‖ :=
    mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)
  linarith

/-- General one-round objective descent bound for `QHetFed` before imposing step-size bounds. -/
theorem qhetFed_oneRound_descent_general {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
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
    let PRound := qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂
    let PIntra := Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁
    let PBatch := Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
    let PBase := PIntra.prod PBatch
    let wIntra : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) → (l : Fin C) → (r : ℕ) → r ≤ τ →
        EuclideanSpace ℝ (Fin d) :=
      fun ωIntra l r hr ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
        (fun l' n' s ↦ (ωIntra s).1 l' n') (fun l' n' s ↦ (ωIntra s).2 l' n') l r hr
    let wLoc : (l : Fin C) → Fin (N l) →
        ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) →
        (r : ℕ) → r ≤ γ → EuclideanSpace ℝ (Fin d) :=
      fun l n z r hr ↦ qhetFedLocalTraj (sg l n) μ γ (wIntra z.1 l τ le_rfl)
        (fun p ↦ z.2 p l n) r hr
    ∫ ω : QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
      F (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω) ∂PRound - F w₀ ≤
    -(μ * ((τ : ℝ) + (γ : ℝ)) / 2) * ‖gradF w₀‖ ^ 2 -
    (μ / (2 * (totalDevices N : ℝ))) *
      (1 - 2 * L ^ 2 * μ ^ 2 *
          ((τ : ℝ) * ((τ : ℝ) - 1) + 2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1) +
            2 * q₁ * ((τ : ℝ) + (γ : ℝ)) * maxInvClusterSize N) -
        2 * L * μ *
          (((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
            (1 + q₂) * q₁ / (totalDevices N : ℝ))) *
      (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ,
        ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
          ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) -
    (μ / (2 * (totalDevices N : ℝ))) *
      (1 - 2 * L ^ 2 * μ ^ 2 * (2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1)) -
        2 * L * μ *
          (((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
            (1 + q₂) * q₁ * (γ : ℝ) / (totalDevices N : ℝ))) *
      (∑ l : Fin C, ∑ n : Fin (N l), ∑ j : Fin γ,
        ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
            (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase) +
    qhetFedErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ := by
  intro PRound PIntra PBatch PBase wIntra wLoc
  have hq₁ : 0 ≤ q₁ := hQ₁.1
  have hq₂ : 0 ≤ q₂ := hQ₂.1
  have hNpos : 0 < totalDevices N := totalDevices_pos hC hN
  have hNtot_ne : (totalDevices N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  obtain ⟨hw₁_meas, hw₁_L2⟩ :=
    memLp_qhetFedRoundAt Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ w₀
  have hdiff_L2 : MemLp (fun ω ↦ qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀) 2 PRound :=
    hw₁_L2.sub (memLp_const w₀)
  have hint_F1 : Integrable (fun ω ↦ F (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω)) PRound :=
    integrable_loss_qhetFedRoundAt Pξ PQ₁ PQ₂ hsmoothF Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ w₀
  have hint_in : Integrable (fun ω ↦
      ⟪gradF w₀, qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀⟫_ℝ) PRound :=
    (innerSL ℝ (gradF w₀)).integrable_comp (hdiff_L2.integrable one_le_two)
  have hint_sq : Integrable (fun ω ↦
      L / 2 * ‖qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ ^ 2) PRound :=
    (hdiff_L2.integrable_norm_pow (by norm_num)).const_mul _
  have hsmooth_int :
      ∫ ω, F (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω) ∂PRound ≤
      F w₀ + ∫ ω, ⟪gradF w₀, qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀⟫_ℝ ∂PRound +
      (L / 2) * ∫ ω, ‖qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ ^ 2 ∂PRound := by
    have hm :
        ∫ ω, F (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω) ∂PRound ≤
        ∫ ω, (F w₀ + ⟪gradF w₀, qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀⟫_ℝ +
          L / 2 * ‖qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ ^ 2) ∂PRound :=
      integral_mono hint_F1 (((integrable_const (F w₀)).add hint_in).add hint_sq)
        fun ω ↦ hsmoothF.apply_le_add_inner_add_div_norm_sq w₀
          (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω)
    have hint_in1 : Integrable (fun ω ↦
        F w₀ + ⟪gradF w₀, qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀⟫_ℝ) PRound :=
      (integrable_const (F w₀)).add hint_in
    refine hm.trans_eq ?_
    rw [integral_add hint_in1 hint_sq,
      integral_add (integrable_const (F w₀)) hint_in, integral_const, integral_const_mul]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  have hcomm_in :
      (∫ ω, ⟪gradF w₀, qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀⟫_ℝ ∂PRound) =
      ⟪gradF w₀, ∫ ω, (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀) ∂PRound⟫_ℝ :=
    (innerSL ℝ (gradF w₀)).integral_comp_comm (hdiff_L2.integrable one_le_two)
  have hsub_eq := integral_qhetFedRoundAt_sub Pξ PQ₁ PQ₂ hN Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ w₀
  obtain ⟨hwAll_meas, hwAll_L2⟩ :=
    memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ w₀ τ le_rfl
  have hmp_batch : ∀ (l : Fin C) (n : Fin (N l)), MeasurePreserving
      (fun (b' : Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) (p : Fin γ) ↦ b' p l n)
      PBatch (Measure.pi fun _ : Fin γ ↦ Pξ l n) := fun l n ↦
    measurePreserving_pi
      (fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n')
      (fun _ : Fin γ ↦ Pξ l n) (fun _ ↦ measurePreserving_clusterDevEval N Pξ l n)
  have hgIntra_int : ∀ (l : Fin C) (n : Fin (N l)) (i : Fin τ),
      Integrable (fun ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
        g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))) PIntra := by
    intro l n i
    obtain ⟨hAll_m, hAll_2⟩ :=
      memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ w₀ i.1 (Nat.le_of_lt i.isLt)
    have hm := (continuous_apply l).comp_stronglyMeasurable hAll_m
    have h2 := hAll_2.mono hm.aestronglyMeasurable (Eventually.of_forall fun ωIntra ↦
      norm_le_pi_norm (fun l' : Fin C ↦ wIntra ωIntra l' i.1 (Nat.le_of_lt i.isLt)) l)
    exact (memLp_grad_comp (hg_lip l n) hm h2).2.integrable one_le_two
  have hgLoc_int : ∀ (l : Fin C) (n : Fin (N l)) (j : Fin γ),
      Integrable (fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
        g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))) PBase := by
    intro l n j
    have hwTau_m := (continuous_apply l).comp_stronglyMeasurable hwAll_meas
    have hwTau_2 : MemLp (fun ωIntra ↦ wIntra ωIntra l τ le_rfl) 2 PIntra :=
      hwAll_L2.mono hwTau_m.aestronglyMeasurable (Eventually.of_forall fun ωIntra ↦
        norm_le_pi_norm (fun l' : Fin C ↦ wIntra ωIntra l' τ le_rfl) l)
    obtain ⟨hl_m, hl_2⟩ := memLp_qhetFedLocalTraj_comp (Pξ l n) (hsg l n) (hg_lip l n)
      μ γ j.1 (Nat.le_of_lt j.isLt) hwTau_m hwTau_2
    have hmp_base := (MeasurePreserving.id PIntra).prod (hmp_batch l n)
    exact (memLp_grad_comp (hg_lip l n) (hl_m.comp_measurable hmp_base.measurable)
      (hl_2.comp_measurePreserving hmp_base)).2.integrable one_le_two
  have hinner_eq :
      ⟪gradF w₀, ∫ ω, (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀) ∂PRound⟫_ℝ =
      -(μ / (totalDevices N : ℝ)) *
        (∑ l : Fin C, ∑ n : Fin (N l),
          ((∑ i : Fin τ, ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ⟪gradF w₀, g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))⟫_ℝ ∂PIntra) +
           (∑ j : Fin γ, ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
              (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
            ⟪gradF w₀, g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))⟫_ℝ ∂PBase))) := by
    rw [hsub_eq, inner_neg_right, inner_smul_right, inner_smul_right, ← mul_assoc,
      ← div_eq_mul_inv, neg_mul]
    congr 1
    congr 1
    change (innerSL ℝ (gradF w₀)) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact ((innerSL ℝ (gradF w₀)).integral_comp_comm (hgIntra_int l n i)).symm
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hwTau_m := (continuous_apply l).comp_stronglyMeasurable hwAll_meas
      have hwTau_2 : MemLp (fun ωIntra ↦ wIntra ωIntra l τ le_rfl) 2 PIntra :=
        hwAll_L2.mono hwTau_m.aestronglyMeasurable (Eventually.of_forall fun ωIntra ↦
          norm_le_pi_norm (fun l' : Fin C ↦ wIntra ωIntra l' τ le_rfl) l)
      obtain ⟨hl_m, hl_2⟩ := memLp_qhetFedLocalTraj_comp (Pξ l n) (hsg l n) (hg_lip l n)
        μ γ j.1 (Nat.le_of_lt j.isLt) hwTau_m hwTau_2
      have hg_pair_int : Integrable
          (fun q : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × (Fin γ → Ωξ) ↦
            g l n (qhetFedLocalTraj (sg l n) μ γ (wIntra q.1 l τ le_rfl)
              q.2 j.1 (Nat.le_of_lt j.isLt)))
          (PIntra.prod (Measure.pi fun _ : Fin γ ↦ Pξ l n)) :=
        (memLp_grad_comp (hg_lip l n) hl_m hl_2).2.integrable one_le_two
      have hmp_base := (MeasurePreserving.id PIntra).prod (hmp_batch l n)
      have hinner_pair_int : Integrable
          (fun q : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × (Fin γ → Ωξ) ↦
            ⟪gradF w₀, g l n (qhetFedLocalTraj (sg l n) μ γ (wIntra q.1 l τ le_rfl)
              q.2 j.1 (Nat.le_of_lt j.isLt))⟫_ℝ)
          (PIntra.prod (Measure.pi fun _ : Fin γ ↦ Pξ l n)) :=
        (innerSL ℝ (gradF w₀)).integrable_comp hg_pair_int
      rw [← integral_prod _ hg_pair_int,
        ← (innerSL ℝ (gradF w₀)).integral_comp_comm hg_pair_int,
        ← hmp_base.map_eq, integral_map hmp_base.measurable.aemeasurable
          (hmp_base.map_eq ▸ hinner_pair_int.aestronglyMeasurable)]
      rfl
  have hpolar_intra : ∀ (l : Fin C) (n : Fin (N l)) (i : Fin τ),
      ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
        ⟪gradF w₀, g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))⟫_ℝ ∂PIntra =
      (‖gradF w₀‖ ^ 2 +
        ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
          ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra -
        ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
          ‖gradF w₀ - g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) / 2 := by
    intro l n i
    obtain ⟨hAll_m, hAll_2⟩ :=
      memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ w₀ i.1 (Nat.le_of_lt i.isLt)
    have hm := (continuous_apply l).comp_stronglyMeasurable hAll_m
    have h2 := hAll_2.mono hm.aestronglyMeasurable (Eventually.of_forall fun ωIntra ↦
      norm_le_pi_norm (fun l' : Fin C ↦ wIntra ωIntra l' i.1 (Nat.le_of_lt i.isLt)) l)
    have hg_L2 := (memLp_grad_comp (hg_lip l n) hm h2).2
    have hint_gn : Integrable (fun ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
        ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2) PIntra :=
      hg_L2.integrable_norm_pow (by norm_num)
    have hint1 : Integrable (fun ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
        ‖gradF w₀‖ ^ 2 + ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2) PIntra :=
      (integrable_const _).add hint_gn
    have hint2 : Integrable (fun ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
        ‖gradF w₀ - g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2) PIntra :=
      ((memLp_const (gradF w₀)).sub hg_L2).integrable_norm_pow (by norm_num)
    have hpt : (fun ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
        ⟪gradF w₀, g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))⟫_ℝ) =
        fun ωIntra ↦ ((‖gradF w₀‖ ^ 2 +
          ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2) -
          ‖gradF w₀ - g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2) / 2 := by
      funext ωIntra
      exact real_inner_eq_norm_sq_sub _ _
    rw [hpt, integral_div, integral_sub hint1 hint2,
      integral_add (integrable_const _) hint_gn, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  have hpolar_loc : ∀ (l : Fin C) (n : Fin (N l)) (j : Fin γ),
      ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
        ⟪gradF w₀, g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))⟫_ℝ ∂PBase =
      (‖gradF w₀‖ ^ 2 +
        ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
            (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase -
        ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
            (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          ‖gradF w₀ - g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase) / 2 := by
    intro l n j
    have hwTau_m := (continuous_apply l).comp_stronglyMeasurable hwAll_meas
    have hwTau_2 : MemLp (fun ωIntra ↦ wIntra ωIntra l τ le_rfl) 2 PIntra :=
      hwAll_L2.mono hwTau_m.aestronglyMeasurable (Eventually.of_forall fun ωIntra ↦
        norm_le_pi_norm (fun l' : Fin C ↦ wIntra ωIntra l' τ le_rfl) l)
    obtain ⟨hl_m, hl_2⟩ := memLp_qhetFedLocalTraj_comp (Pξ l n) (hsg l n) (hg_lip l n)
      μ γ j.1 (Nat.le_of_lt j.isLt) hwTau_m hwTau_2
    have hmp_base := (MeasurePreserving.id PIntra).prod (hmp_batch l n)
    have hg_L2 := (memLp_grad_comp (hg_lip l n) (hl_m.comp_measurable hmp_base.measurable)
      (hl_2.comp_measurePreserving hmp_base)).2
    have hint_gn : Integrable (fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
        ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2) PBase :=
      hg_L2.integrable_norm_pow (by norm_num)
    have hint1 : Integrable (fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
        ‖gradF w₀‖ ^ 2 + ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2) PBase :=
      (integrable_const _).add hint_gn
    have hint2 : Integrable (fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
        ‖gradF w₀ - g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2) PBase :=
      ((memLp_const (gradF w₀)).sub hg_L2).integrable_norm_pow (by norm_num)
    have hpt : (fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
        ⟪gradF w₀, g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))⟫_ℝ) =
        fun z ↦ ((‖gradF w₀‖ ^ 2 +
          ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2) -
          ‖gradF w₀ - g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2) / 2 := by
      funext z
      exact real_inner_eq_norm_sq_sub _ _
    rw [hpt, integral_div, integral_sub hint1 hint2,
      integral_add (integrable_const _) hint_gn, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  have hdiff_intra : ∀ (l : Fin C) (n : Fin (N l)) (i : Fin τ),
      ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
        ‖gradF w₀ - g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra ≤
      2 * Gsq + 2 * L ^ 2 * ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
        ‖wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt) - w₀‖ ^ 2 ∂PIntra := by
    intro l n i
    obtain ⟨hAll_m, hAll_2⟩ :=
      memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ w₀ i.1 (Nat.le_of_lt i.isLt)
    have hm := (continuous_apply l).comp_stronglyMeasurable hAll_m
    have h2 := hAll_2.mono hm.aestronglyMeasurable (Eventually.of_forall fun ωIntra ↦
      norm_le_pi_norm (fun l' : Fin C ↦ wIntra ωIntra l' i.1 (Nat.le_of_lt i.isLt)) l)
    have hg_L2 := (memLp_grad_comp (hg_lip l n) hm h2).2
    have hint_L : Integrable (fun ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
        ‖gradF w₀ - g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2) PIntra :=
      ((memLp_const (gradF w₀)).sub hg_L2).integrable_norm_pow (by norm_num)
    have hint_R : Integrable (fun ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
        2 * Gsq + 2 * L ^ 2 *
          ‖wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt) - w₀‖ ^ 2) PIntra :=
      (integrable_const _).add
        (((h2.sub (memLp_const w₀)).integrable_norm_pow (by norm_num)).const_mul _)
    have hm_int := integral_mono hint_L hint_R fun ωIntra ↦ by
      have heq : gradF w₀ - g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)) =
          (gradF w₀ - g l n w₀) +
          (g l n w₀ - g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))) := by abel
      rw [heq]
      have hy := sq_norm_add_le (gradF w₀ - g l n w₀)
        (g l n w₀ - g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)))
      have hlip : ‖g l n w₀ - g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ≤
          L ^ 2 * ‖wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt) - w₀‖ ^ 2 := by
        have h1 := hg_lip l n w₀ (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))
        rw [norm_sub_rev w₀ _] at h1
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        exact h2.trans_eq (by ring)
      linarith [hhet.2 l n w₀]
    have hint_R2 : Integrable (fun ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
        2 * L ^ 2 * ‖wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt) - w₀‖ ^ 2) PIntra :=
      ((h2.sub (memLp_const w₀)).integrable_norm_pow (by norm_num)).const_mul _
    refine hm_int.trans_eq ?_
    rw [integral_add (integrable_const _) hint_R2, integral_const, integral_const_mul]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  have hdiff_loc : ∀ (l : Fin C) (n : Fin (N l)) (j : Fin γ),
      ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
        ‖gradF w₀ - g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase ≤
      2 * Gsq + 2 * L ^ 2 * ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
        ‖wLoc l n z j.1 (Nat.le_of_lt j.isLt) - w₀‖ ^ 2 ∂PBase := by
    intro l n j
    have hwTau_m := (continuous_apply l).comp_stronglyMeasurable hwAll_meas
    have hwTau_2 : MemLp (fun ωIntra ↦ wIntra ωIntra l τ le_rfl) 2 PIntra :=
      hwAll_L2.mono hwTau_m.aestronglyMeasurable (Eventually.of_forall fun ωIntra ↦
        norm_le_pi_norm (fun l' : Fin C ↦ wIntra ωIntra l' τ le_rfl) l)
    obtain ⟨hl_m, hl_2⟩ := memLp_qhetFedLocalTraj_comp (Pξ l n) (hsg l n) (hg_lip l n)
      μ γ j.1 (Nat.le_of_lt j.isLt) hwTau_m hwTau_2
    have hmp_base := (MeasurePreserving.id PIntra).prod (hmp_batch l n)
    have hwLoc_2 := hl_2.comp_measurePreserving hmp_base
    have hg_L2 := (memLp_grad_comp (hg_lip l n) (hl_m.comp_measurable hmp_base.measurable)
      hwLoc_2).2
    have hint_L : Integrable (fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
        ‖gradF w₀ - g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2) PBase :=
      ((memLp_const (gradF w₀)).sub hg_L2).integrable_norm_pow (by norm_num)
    have hint_R : Integrable (fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
        2 * Gsq + 2 * L ^ 2 *
          ‖wLoc l n z j.1 (Nat.le_of_lt j.isLt) - w₀‖ ^ 2) PBase :=
      (integrable_const _).add
        (((hwLoc_2.sub (memLp_const w₀)).integrable_norm_pow (by norm_num)).const_mul _)
    have hm_int := integral_mono hint_L hint_R fun z ↦ by
      have heq : gradF w₀ - g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) =
          (gradF w₀ - g l n w₀) +
          (g l n w₀ - g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))) := by abel
      rw [heq]
      have hy := sq_norm_add_le (gradF w₀ - g l n w₀)
        (g l n w₀ - g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)))
      have hlip : ‖g l n w₀ - g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ≤
          L ^ 2 * ‖wLoc l n z j.1 (Nat.le_of_lt j.isLt) - w₀‖ ^ 2 := by
        have h1 := hg_lip l n w₀ (wLoc l n z j.1 (Nat.le_of_lt j.isLt))
        rw [norm_sub_rev w₀ _] at h1
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        exact h2.trans_eq (by ring)
      linarith [hhet.2 l n w₀]
    have hint_R2 : Integrable (fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
        2 * L ^ 2 * ‖wLoc l n z j.1 (Nat.le_of_lt j.isLt) - w₀‖ ^ 2) PBase :=
      ((hwLoc_2.sub (memLp_const w₀)).integrable_norm_pow (by norm_num)).const_mul _
    refine hm_int.trans_eq ?_
    rw [integral_add (integrable_const _) hint_R2, integral_const, integral_const_mul]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  have hsum_card_one : (∑ _l : Fin C, ∑ _n : Fin (N _l), (1 : ℝ)) = (totalDevices N : ℝ) := by
    rw [totalDevices_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hdiff_sum :
      (∑ l : Fin C, ∑ n : Fin (N l),
        ((∑ i : Fin τ, ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
          ‖gradF w₀ - g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
         (∑ j : Fin γ, ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
            (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          ‖gradF w₀ - g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase))) ≤
      2 * (totalDevices N : ℝ) * ((τ : ℝ) + (γ : ℝ)) * Gsq +
      2 * L ^ 2 * (∑ l : Fin C, ∑ n : Fin (N l),
        ((∑ i : Fin τ, ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
          ‖wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt) - w₀‖ ^ 2 ∂PIntra) +
         (∑ j : Fin γ, ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
            (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          ‖wLoc l n z j.1 (Nat.le_of_lt j.isLt) - w₀‖ ^ 2 ∂PBase))) := by
    have hle1 :
        (∑ l : Fin C, ∑ n : Fin (N l),
          ((∑ i : Fin τ, ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖gradF w₀ - g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
           (∑ j : Fin γ, ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
              (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
            ‖gradF w₀ - g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase))) ≤
        (∑ l : Fin C, ∑ n : Fin (N l),
          ((∑ i : Fin τ, (2 * Gsq + 2 * L ^ 2 * ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt) - w₀‖ ^ 2 ∂PIntra)) +
           (∑ j : Fin γ, (2 * Gsq + 2 * L ^ 2 * ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
              (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
            ‖wLoc l n z j.1 (Nat.le_of_lt j.isLt) - w₀‖ ^ 2 ∂PBase)))) :=
      Finset.sum_le_sum (s := Finset.univ) fun (l : Fin C) _ ↦
        Finset.sum_le_sum (s := Finset.univ) fun (n : Fin (N l)) _ ↦
          add_le_add (Finset.sum_le_sum fun i _ ↦ hdiff_intra l n i)
            (Finset.sum_le_sum fun j _ ↦ hdiff_loc l n j)
    refine hle1.trans_eq ?_
    have hpt : ∀ (l : Fin C) (n : Fin (N l)),
        ((∑ i : Fin τ, (2 * Gsq + 2 * L ^ 2 * ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
          ‖wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt) - w₀‖ ^ 2 ∂PIntra)) +
         (∑ j : Fin γ, (2 * Gsq + 2 * L ^ 2 * ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
            (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          ‖wLoc l n z j.1 (Nat.le_of_lt j.isLt) - w₀‖ ^ 2 ∂PBase))) =
        (2 * ((τ : ℝ) + (γ : ℝ)) * Gsq) * (1 : ℝ) +
        2 * L ^ 2 *
          ((∑ i : Fin τ, ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt) - w₀‖ ^ 2 ∂PIntra) +
           (∑ j : Fin γ, ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
              (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
            ‖wLoc l n z j.1 (Nat.le_of_lt j.isLt) - w₀‖ ^ 2 ∂PBase)) := by
      intro l n
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_card_one]
    simp_rw [Finset.sum_add_distrib]
    ring
  have hdrift := sum_integral_qhetFedTraj_sub_sq Pξ PQ₁ hN Q₁ hsg hQ₁ hq₁ hg_lip μ τ γ w₀
  have hinner_le :
      ∫ ω, ⟪gradF w₀, qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀⟫_ℝ ∂PRound ≤
      -(μ * ((τ : ℝ) + (γ : ℝ)) / 2) * ‖gradF w₀‖ ^ 2 -
      (μ / (2 * (totalDevices N : ℝ))) *
        (1 - 2 * L ^ 2 * μ ^ 2 *
            ((τ : ℝ) * ((τ : ℝ) - 1) + 2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1) +
              2 * q₁ * ((τ : ℝ) + (γ : ℝ)) * maxInvClusterSize N)) *
        (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ,
          ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) -
      (μ / (2 * (totalDevices N : ℝ))) *
        (1 - 2 * L ^ 2 * μ ^ 2 * (2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1))) *
        (∑ l : Fin C, ∑ n : Fin (N l), ∑ j : Fin γ,
          ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
              (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
            ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase) +
      (L ^ 2 * μ ^ 3 / (totalDevices N : ℝ) *
        ((C : ℝ) * (1 + q₁) * (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) +
          (totalDevices N : ℝ) * ((γ : ℝ) * ((γ : ℝ) - 1))) * varBound +
       μ * ((τ : ℝ) + (γ : ℝ)) * Gsq) := by
    rw [hcomm_in, hinner_eq]
    have hrew_sum :
        (∑ l : Fin C, ∑ n : Fin (N l),
          ((∑ i : Fin τ, ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ⟪gradF w₀, g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))⟫_ℝ ∂PIntra) +
           (∑ j : Fin γ, ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
              (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
            ⟪gradF w₀, g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))⟫_ℝ ∂PBase))) =
        ((totalDevices N : ℝ) * ((τ : ℝ) + (γ : ℝ)) * ‖gradF w₀‖ ^ 2 +
          ((∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ,
            ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
              ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
           (∑ l : Fin C, ∑ n : Fin (N l), ∑ j : Fin γ,
            ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
                (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
              ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase)) -
          (∑ l : Fin C, ∑ n : Fin (N l),
            ((∑ i : Fin τ, ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
              ‖gradF w₀ - g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
             (∑ j : Fin γ, ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
                (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
              ‖gradF w₀ - g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase)))) / 2 := by
      have hpt : ∀ (l : Fin C) (n : Fin (N l)),
          ((∑ i : Fin τ, ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ⟪gradF w₀, g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))⟫_ℝ ∂PIntra) +
           (∑ j : Fin γ, ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
              (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
            ⟪gradF w₀, g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))⟫_ℝ ∂PBase)) =
          (((τ : ℝ) + (γ : ℝ)) * ‖gradF w₀‖ ^ 2 * (1 : ℝ) +
           ((∑ i : Fin τ, ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
             ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
            (∑ j : Fin γ, ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
                (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
              ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase)) -
           ((∑ i : Fin τ, ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
             ‖gradF w₀ - g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
            (∑ j : Fin γ, ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
                (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
              ‖gradF w₀ - g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase))) / 2 := by
        intro l n
        simp_rw [hpolar_intra l n, hpolar_loc l n, ← Finset.sum_div, Finset.sum_sub_distrib,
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
          (((totalDevices N : ℝ) * ((τ : ℝ) + (γ : ℝ)) * ‖gradF w₀‖ ^ 2 +
            ((∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ,
              ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
                ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
             (∑ l : Fin C, ∑ n : Fin (N l), ∑ j : Fin γ,
              ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
                  (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
                ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase)) -
            (∑ l : Fin C, ∑ n : Fin (N l),
              ((∑ i : Fin τ, ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
                ‖gradF w₀ - g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
               (∑ j : Fin γ, ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
                  (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
                ‖gradF w₀ - g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase)))) / 2) =
        -(μ * ((τ : ℝ) + (γ : ℝ)) / 2) * ‖gradF w₀‖ ^ 2 -
        (μ / (2 * (totalDevices N : ℝ))) *
          ((∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ,
            ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
              ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
           (∑ l : Fin C, ∑ n : Fin (N l), ∑ j : Fin γ,
            ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
                (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
              ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase)) +
        (μ / (2 * (totalDevices N : ℝ))) *
          (∑ l : Fin C, ∑ n : Fin (N l),
            ((∑ i : Fin τ, ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
              ‖gradF w₀ - g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
             (∑ j : Fin γ, ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
                (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
              ‖gradF w₀ - g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase))) := by
      field_simp [hNtot_ne]
      ring
    rw [hmul_eq]
    have hstep := add_le_add_right (mul_le_mul_of_nonneg_left hdiff_all hpref_nn)
      (-(μ * ((τ : ℝ) + (γ : ℝ)) / 2) * ‖gradF w₀‖ ^ 2 -
        (μ / (2 * (totalDevices N : ℝ))) *
          ((∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ,
            ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
              ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
           (∑ l : Fin C, ∑ n : Fin (N l), ∑ j : Fin γ,
            ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
                (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
              ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase)))
    refine hstep.trans_eq ?_
    field_simp [hNtot_ne]
    ring
  have hvar2 := integral_qhetFedRoundAt_sub_sq Pξ PQ₁ PQ₂ hN Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ w₀
  have hL2_nn : 0 ≤ L / 2 := div_nonneg hsmoothF.nonneg (by norm_num)
  have h2nd := mul_le_mul_of_nonneg_left hvar2 hL2_nn
  have hcomb :
      ∫ ω, F (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω) ∂PRound - F w₀ ≤
      (∫ ω, ⟪gradF w₀, qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀⟫_ℝ ∂PRound) +
      (L / 2) * ∫ ω, ‖qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ ^ 2 ∂PRound := by
    linarith [hsmooth_int]
  refine (hcomb.trans (add_le_add hinner_le h2nd)).trans_eq ?_
  rw [qhetFedErrorRepaired_def]
  field_simp [hNtot_ne]
  ring

/-- One-round objective descent inequality for `QHetFed` under the repaired learning-rate
conditions `qhetFedStepCond1Repaired` and `qhetFedStepCond2Repaired`:
`E[F(w_1)] - F(w_0) ≤ -(μ (τ + γ) / 2) ‖∇F(w_0)‖^2 + e_rep`. -/
theorem qhetFed_oneRound_descent {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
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
    (hcond1 : qhetFedStepCond1Repaired N L μ q₁ q₂ τ γ)
    (hcond2 : qhetFedStepCond2Repaired N L μ q₁ q₂ τ γ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
      F (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω)
      ∂(qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂) - F w₀ ≤
    -(μ * ((τ : ℝ) + (γ : ℝ)) / 2) * ‖gradF w₀‖ ^ 2 +
      qhetFedErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ := by
  have hgen := qhetFed_oneRound_descent_general Pξ PQ₁ PQ₂ hC hN Q₁ Q₂ hsmoothF hsg
    hQ₁ hQ₂ hg_lip hhet hμ τ γ w₀
  have hNpos : 0 < totalDevices N := totalDevices_pos hC hN
  have hpref_nn : 0 ≤ μ / (2 * (totalDevices N : ℝ)) := by positivity
  have hS1_nn : 0 ≤
      (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ,
        ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
          ‖g l n (qhetFedIntraTraj sg Q₁ μ τ w₀
            (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
            l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
          ∂(Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁)) :=
    Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun n _ ↦
      Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hS2_nn : 0 ≤
      (∑ l : Fin C, ∑ n : Fin (N l), ∑ j : Fin γ,
        ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
            (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          ‖g l n (qhetFedLocalTraj (sg l n) μ γ
            (qhetFedIntraTraj sg Q₁ μ τ w₀
              (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n')
              l τ le_rfl)
            (fun p ↦ z.2 p l n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
          ∂((Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
              (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'))) :=
    Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun n _ ↦
      Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have ht1 : 0 ≤
      (μ / (2 * (totalDevices N : ℝ))) *
        (1 - 2 * L ^ 2 * μ ^ 2 *
            ((τ : ℝ) * ((τ : ℝ) - 1) + 2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1) +
              2 * q₁ * ((τ : ℝ) + (γ : ℝ)) * maxInvClusterSize N) -
          2 * L * μ *
            (((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
              (1 + q₂) * q₁ / (totalDevices N : ℝ))) *
        (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ,
          ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖g l n (qhetFedIntraTraj sg Q₁ μ τ w₀
              (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
              l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
            ∂(Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁)) :=
    mul_nonneg (mul_nonneg hpref_nn hcond1) hS1_nn
  have ht2 : 0 ≤
      (μ / (2 * (totalDevices N : ℝ))) *
        (1 - 2 * L ^ 2 * μ ^ 2 * (2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1)) -
          2 * L * μ *
            (((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
              (1 + q₂) * q₁ * (γ : ℝ) / (totalDevices N : ℝ))) *
        (∑ l : Fin C, ∑ n : Fin (N l), ∑ j : Fin γ,
          ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
              (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
            ‖g l n (qhetFedLocalTraj (sg l n) μ γ
              (qhetFedIntraTraj sg Q₁ μ τ w₀
                (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n')
                l τ le_rfl)
              (fun p ↦ z.2 p l n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
            ∂((Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
                (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'))) :=
    mul_nonneg (mul_nonneg hpref_nn hcond2) hS2_nn
  linarith

/-- One-round Polyak–Łojasiewicz optimality gap contraction for `QHetFed`:
`E[F(w_1)] - F* ≤ (1 - μ (τ + γ) δ)(F(w_0) - F*) + e_rep`. -/
theorem qhetFed_oneRound_pl_descent {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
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
    (hcond1 : qhetFedStepCond1Repaired N L μ q₁ q₂ τ γ)
    (hcond2 : qhetFedStepCond2Repaired N L μ q₁ q₂ τ γ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
      F (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω)
      ∂(qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂) - FStar ≤
    (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) * (F w₀ - FStar) +
      qhetFedErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ := by
  have hdesc := qhetFed_oneRound_descent Pξ PQ₁ PQ₂ hC hN Q₁ Q₂ hsmoothF hsg
    hQ₁ hQ₂ hg_lip hhet hμ τ γ hcond1 hcond2 w₀
  have hpl_w0 := hpl.two_mul_sub_le_norm_sq w₀
  have hpref_nn : 0 ≤ μ * ((τ : ℝ) + (γ : ℝ)) / 2 := by positivity
  have hpl_mul :
      μ * ((τ : ℝ) + (γ : ℝ)) * δ * (F w₀ - FStar) ≤
      (μ * ((τ : ℝ) + (γ : ℝ)) / 2) * ‖gradF w₀‖ ^ 2 := by
    calc μ * ((τ : ℝ) + (γ : ℝ)) * δ * (F w₀ - FStar)
        = (μ * ((τ : ℝ) + (γ : ℝ)) / 2) * (2 * δ * (F w₀ - FStar)) := by ring
      _ ≤ (μ * ((τ : ℝ) + (γ : ℝ)) / 2) * ‖gradF w₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hpl_w0 hpref_nn
  linarith

end OneRoundDescent

end Papers.arxiv_2403_01540
