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
public import Papers.arxiv_2403_01540.QHetFedProbability
public import Papers.arxiv_2403_01540.SystemAndAlgorithms

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2403_01540.ConvergenceQHetFedOneRound
import Papers.arxiv_2403_01540.ProbabilityTools
import Papers.arxiv_2403_01540.QHetFedDescent
import Papers.arxiv_2403_01540.QHetFedRoundExpectation
import Papers.arxiv_2403_01540.QHetFedStageVariance

/-!
# One-Round Update Second Moment for `QHetFed`

Establishes the one-round expected squared parameter update bound `integral_qhetFedRoundAt_sub_sq`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_01540

section RoundVariance

private lemma memLp_prod_clusterDev_rv {Ω₀ Ω E : Type*} {C : ℕ} {N : Fin C → ℕ}
    {mΩ₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
    {P₀ : Measure Ω₀} {P : ∀ l : Fin C, Fin (N l) → Measure Ω}
    [IsProbabilityMeasure P₀] [∀ l n, IsProbabilityMeasure (P l n)]
    [NormedAddCommGroup E]
    (l : Fin C) (n : Fin (N l)) {f : Ω₀ × Ω → E}
    (hf_meas : StronglyMeasurable f) (hf_L2 : MemLp f 2 (P₀.prod (P l n))) :
    StronglyMeasurable (fun z : Ω₀ × (∀ l' : Fin C, Fin (N l') → Ω) ↦ f (z.1, z.2 l n)) ∧
    MemLp (fun z : Ω₀ × (∀ l' : Fin C, Fin (N l') → Ω) ↦ f (z.1, z.2 l n)) 2
      (P₀.prod (Measure.pi fun l' ↦ Measure.pi fun n' ↦ P l' n')) := by
  have hmp := (MeasurePreserving.id P₀).prod (measurePreserving_clusterDevEval N P l n)
  exact ⟨hf_meas.comp_measurable hmp.measurable, hf_L2.comp_measurePreserving hmp⟩

/-- Second moment of the one-round `QHetFed` parameter update `‖w_{t+1} - w_t‖^2` over
`qhetFedRoundMeasure`. -/
theorem integral_qhetFedRoundAt_sub_sq {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    (hN : ∀ l : Fin C, 0 < N l)
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ q₂ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
      ‖qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ ^ 2
      ∂(qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂) ≤
    2 * μ ^ 2 / (totalDevices N : ℝ) *
      (((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
        (1 + q₂) * q₁ / (totalDevices N : ℝ)) *
      (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ,
        ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
          ‖g l n (qhetFedIntraTraj sg Q₁ μ τ w₀
            (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
            l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
          ∂(Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁)) +
    2 * μ ^ 2 / (totalDevices N : ℝ) *
      (((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
        (1 + q₂) * q₁ * (γ : ℝ) / (totalDevices N : ℝ)) *
      (∑ l : Fin C, ∑ n : Fin (N l), ∑ j : Fin γ,
        ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
            (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          ‖g l n (qhetFedLocalTraj (sg l n) μ γ
            (qhetFedIntraTraj sg Q₁ μ τ w₀
              (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n')
              l τ le_rfl)
            (fun p ↦ z.2 p l n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
          ∂((Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
              (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'))) +
    2 * μ ^ 2 / (totalDevices N : ℝ) * ((τ : ℝ) + (γ : ℝ)) * (1 + q₂) * (1 + q₁) * varBound := by
  cases C with
  | zero =>
    simp_rw [qhetFedRoundAt_def, qhetFedRound_def, maxClusterSize_zero]
    simp
  | succ C =>
    have hC : 0 < C + 1 := Nat.succ_pos C
    have hNtot_pos : 0 < totalDevices N := totalDevices_pos hC hN
    have hNtot_ne : (totalDevices N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNtot_pos.ne'
    have hNl_ne : ∀ l : Fin (C + 1), (N l : ℝ) ≠ 0 :=
      fun l ↦ Nat.cast_ne_zero.mpr (hN l).ne'
    let ΩIntra := Fin τ → IntraStepSpace (C + 1) N Ωξ ΩQ₁
    let PIntra : Measure ΩIntra := Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁
    let ΩStep := ∀ l' : Fin (C + 1), Fin (N l') → Ωξ
    let PStep : Measure ΩStep := Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
    let ΩBatch := Fin γ → ΩStep
    let PBatch : Measure ΩBatch := Measure.pi fun _ : Fin γ ↦ PStep
    let PUInter := Measure.pi fun l' : Fin (C + 1) ↦ Measure.pi fun _ : Fin (N l') ↦ PQ₁
    let PUCloud := Measure.pi fun _ : Fin (C + 1) ↦ PQ₂
    let PBase := PIntra.prod PBatch
    let PStage := PBase.prod PUInter
    let wIntra : ΩIntra → (l : Fin (C + 1)) → (k : ℕ) → k ≤ τ →
        EuclideanSpace ℝ (Fin d) :=
      fun ωIntra l k hk ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
        (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n') l k hk
    let wTau : ΩIntra → Fin (C + 1) → EuclideanSpace ℝ (Fin d) :=
      fun ωIntra l ↦ wIntra ωIntra l τ le_rfl
    let wLoc : (l : Fin (C + 1)) → Fin (N l) → ΩIntra × ΩBatch →
        (k : ℕ) → k ≤ γ → EuclideanSpace ℝ (Fin d) :=
      fun l n z k hk ↦ qhetFedLocalTraj (sg l n) μ γ (wTau z.1 l) (fun p ↦ z.2 p l n) k hk
    let cMod : Fin (C + 1) → (ΩIntra × ΩBatch) × (∀ l' : Fin (C + 1), Fin (N l') → ΩQ₁) →
        EuclideanSpace ℝ (Fin d) :=
      fun l z ↦ wTau z.1.1 l + (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
        Q₁ (wLoc l n z.1 γ le_rfl - wTau z.1.1 l) (z.2 l n)
    obtain ⟨hwAll_meas, hwAll_L2⟩ :=
      memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ w₀ τ le_rfl
    have hwTau_L2 : ∀ l : Fin (C + 1),
        StronglyMeasurable (fun ωIntra ↦ wTau ωIntra l) ∧
        MemLp (fun ωIntra ↦ wTau ωIntra l) 2 PIntra := by
      intro l
      have hm : StronglyMeasurable (fun ωIntra ↦ wTau ωIntra l) :=
        (continuous_apply l).comp_stronglyMeasurable hwAll_meas
      have hl2 : MemLp (fun ωIntra ↦ wTau ωIntra l) 2 PIntra :=
        hwAll_L2.mono hm.aestronglyMeasurable (Eventually.of_forall fun ωIntra ↦
          norm_le_pi_norm (fun l' : Fin (C + 1) ↦ wTau ωIntra l') l)
      exact ⟨hm, hl2⟩
    have hdiff_L2 : ∀ (l : Fin (C + 1)) (n : Fin (N l)),
        StronglyMeasurable (fun z : ΩIntra × ΩBatch ↦ wLoc l n z γ le_rfl - wTau z.1 l) ∧
        MemLp (fun z : ΩIntra × ΩBatch ↦ wLoc l n z γ le_rfl - wTau z.1 l) 2 PBase := by
      intro l n
      obtain ⟨hloc_meas, hloc_L2⟩ := memLp_qhetFedLocalTraj_comp (Pξ l n) (hsg l n)
        (hg_lip l n) μ γ γ le_rfl (hwTau_L2 l).1 (hwTau_L2 l).2
      have hmp_batch : MeasurePreserving
          (fun (b : ΩBatch) (p : Fin γ) ↦ b p l n)
          PBatch (Measure.pi fun _ : Fin γ ↦ Pξ l n) :=
        measurePreserving_pi
          (μ := fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n')
          (ν := fun _ : Fin γ ↦ Pξ l n)
          (f := fun _ b ↦ b l n)
          (hf := fun _ ↦ measurePreserving_clusterDevEval N Pξ l n)
      have hmp_base := (MeasurePreserving.id PIntra).prod hmp_batch
      exact ⟨(hloc_meas.comp_measurable hmp_base.measurable).sub
          ((hwTau_L2 l).1.comp_measurable measurable_fst),
        (hloc_L2.comp_measurePreserving hmp_base).sub ((hwTau_L2 l).2.comp_fst PBatch)⟩
    have hcMod_L2 : ∀ l : Fin (C + 1), StronglyMeasurable (cMod l) ∧ MemLp (cMod l) 2 PStage := by
      intro l
      have hterm : ∀ n : Fin (N l),
          StronglyMeasurable (fun z : (ΩIntra × ΩBatch) ×
            (∀ l' : Fin (C + 1), Fin (N l') → ΩQ₁) ↦
            Q₁ (wLoc l n z.1 γ le_rfl - wTau z.1.1 l) (z.2 l n)) ∧
          MemLp (fun z : (ΩIntra × ΩBatch) ×
            (∀ l' : Fin (C + 1), Fin (N l') → ΩQ₁) ↦
            Q₁ (wLoc l n z.1 γ le_rfl - wTau z.1.1 l) (z.2 l n)) 2 PStage := by
        intro n
        obtain ⟨hq_meas, hq_L2⟩ := memLp_quantizer_comp hQ₁
          (hdiff_L2 l n).1 (hdiff_L2 l n).2
        exact memLp_prod_clusterDev_rv (P₀ := PBase) l n hq_meas hq_L2
      have hsum_meas := Finset.stronglyMeasurable_fun_sum Finset.univ fun n _ ↦ (hterm n).1
      have hsum_L2 := memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦ (hterm n).2
      exact ⟨((hwTau_L2 l).1.comp_measurable (measurable_fst.comp measurable_fst)).add
          (hsum_meas.const_smul (N l : ℝ)⁻¹),
        (((hwTau_L2 l).2.comp_fst PBatch).comp_fst PUInter).add
          (hsum_L2.const_smul (N l : ℝ)⁻¹)⟩
    let eAll :=
      (@MeasurableEquiv.prodAssoc ΩIntra ΩBatch
        ((∀ l' : Fin (C + 1), Fin (N l') → ΩQ₁) × (Fin (C + 1) → ΩQ₂))
        _ _ _).symm.trans
      (@MeasurableEquiv.prodAssoc (ΩIntra × ΩBatch)
        (∀ l' : Fin (C + 1), Fin (N l') → ΩQ₁) (Fin (C + 1) → ΩQ₂)
        _ _ _).symm
    have hmpAll : MeasurePreserving eAll
        (qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂) (PStage.prod PUCloud) :=
      (measurePreserving_prodAssoc PIntra PBatch (PUInter.prod PUCloud)).symm.trans
        (measurePreserving_prodAssoc PBase PUInter PUCloud).symm
    have hrew_round :
        (fun ω : QHetFedRoundSpace (C + 1) N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
          ‖qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ ^ 2) =
        (fun q : ((ΩIntra × ΩBatch) × (∀ l' : Fin (C + 1), Fin (N l') → ΩQ₁)) ×
            (Fin (C + 1) → ΩQ₂) ↦
          ‖(0 : EuclideanSpace ℝ (Fin d)) +
            ∑ l : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l : ℝ)) •
              Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2) ∘ eAll := by
      funext ⟨ωIntra, ωBatch, uInter, uCloud⟩
      dsimp only [Function.comp_apply, eAll, cMod, wLoc, wTau, wIntra]
      rw [qhetFedRoundAt_def, qhetFedRound_def]
      simp_rw [qhetFedClusterModel_def]
      rw [add_sub_cancel_left, zero_add, Finset.smul_sum]
      congr 2
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [smul_smul]
      rfl
    have hStepQ2 :
        ∫ ω : QHetFedRoundSpace (C + 1) N τ γ Ωξ ΩQ₁ ΩQ₂,
          ‖qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ ^ 2
          ∂(qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂) ≤
        ∫ z, ‖(0 : EuclideanSpace ℝ (Fin d)) +
          ∑ l : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l : ℝ)) •
            (cMod l z - w₀)‖ ^ 2 ∂PStage +
        q₂ * ∑ l : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l : ℝ)) ^ 2 *
          ∫ z, ‖cMod l z - w₀‖ ^ 2 ∂PStage := by
      have hmem_Q₂ : MemLp (fun ω : QHetFedRoundSpace (C + 1) N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
          qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀) 2
          (qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂) :=
        (memLp_qhetFedRoundAt Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ w₀).2.sub
          (memLp_const w₀)
      have hrew_vec :
          (fun ω : QHetFedRoundSpace (C + 1) N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
            qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀) =
          (fun q : ((ΩIntra × ΩBatch) × (∀ l' : Fin (C + 1), Fin (N l') → ΩQ₁)) ×
              (Fin (C + 1) → ΩQ₂) ↦
            (0 : EuclideanSpace ℝ (Fin d)) +
              ∑ l : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l : ℝ)) •
                Q₂ (cMod l q.1 - w₀) (q.2 l)) ∘ eAll := by
        funext ⟨ωIntra, ωBatch, uInter, uCloud⟩
        dsimp only [Function.comp_apply, eAll, cMod, wLoc, wTau, wIntra]
        rw [qhetFedRoundAt_def, qhetFedRound_def]
        simp_rw [qhetFedClusterModel_def]
        rw [add_sub_cancel_left, zero_add, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [smul_smul]
        rfl
      have hint_Q₂ : Integrable (fun q : ((ΩIntra × ΩBatch) ×
          (∀ l' : Fin (C + 1), Fin (N l') → ΩQ₁)) × (Fin (C + 1) → ΩQ₂) ↦
          ‖(0 : EuclideanSpace ℝ (Fin d)) +
            ∑ l : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l : ℝ)) •
              Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2) (PStage.prod PUCloud) := by
        rw [hrew_vec] at hmem_Q₂
        exact (hmem_Q₂.comp_measurePreserving hmpAll.symm).integrable_norm_pow (by norm_num)
      have heq_map :
          ∫ ω : QHetFedRoundSpace (C + 1) N τ γ Ωξ ΩQ₁ ΩQ₂,
            ‖qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ ^ 2
            ∂(qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂) =
          ∫ q : ((ΩIntra × ΩBatch) × (∀ l' : Fin (C + 1), Fin (N l') → ΩQ₁)) ×
              (Fin (C + 1) → ΩQ₂),
            ‖(0 : EuclideanSpace ℝ (Fin d)) +
              ∑ l : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l : ℝ)) •
                Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2 ∂(PStage.prod PUCloud) := by
        have hmap := integral_map hmpAll.measurable.aemeasurable
          (hmpAll.map_eq ▸ hint_Q₂.aestronglyMeasurable)
        rw [hmpAll.map_eq] at hmap
        rw [hrew_round]
        exact hmap.symm
      rw [heq_map]
      exact integral_quantizer_weighted_sum_sq hQ₂
        (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) (memLp_const 0)
        (fun l z ↦ cMod l z - w₀)
        (fun l ↦ (hcMod_L2 l).1.sub stronglyMeasurable_const)
        (fun l ↦ (hcMod_L2 l).2.sub (memLp_const w₀))
        (fun l ↦ (totalDevices N : ℝ)⁻¹ * (N l : ℝ))
    have hStageBound :
        ∀ (wCluster : Fin (C + 1) → ℝ)
          (hw_nonneg : ∀ l, 0 ≤ wCluster l)
          (hw_sum : (∑ l : Fin (C + 1), (N l : ℝ) * wCluster l) = 1),
        ∫ z, ‖∑ l : Fin (C + 1), (∑ _n : Fin (N l), wCluster l) • (cMod l z - w₀)‖ ^ 2 ∂PStage ≤
        2 * μ ^ 2 * ((τ : ℝ) + (γ : ℝ)) *
          ∑ l : Fin (C + 1), ∑ n : Fin (N l), wCluster l *
            ((∑ i : Fin τ, ∫ ωIntra : ΩIntra,
              ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
             (∑ j : Fin γ, ∫ z : ΩIntra × ΩBatch,
              ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase)) +
        2 * μ ^ 2 *
          ∑ l : Fin (C + 1), ∑ n : Fin (N l), (wCluster l) ^ 2 *
            (q₁ * (∑ i : Fin τ, ∫ ωIntra : ΩIntra,
              ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
             ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound) +
        q₁ * ∑ l : Fin (C + 1), ∑ n : Fin (N l), (wCluster l) ^ 2 *
          ∫ z : ΩIntra × ΩBatch, ‖wLoc l n z γ le_rfl - wTau z.1 l‖ ^ 2 ∂PBase := by
      intro wCluster hw_nonneg hw_sum
      let a : ∀ l : Fin (C + 1), Fin (N l) → ℝ := fun l _ ↦ wCluster l
      have ha_nonneg : ∀ l n, 0 ≤ a l n := fun l _ ↦ hw_nonneg l
      have ha_sum : (∑ l : Fin (C + 1), ∑ n : Fin (N l), a l n) = 1 := by
        have h1 : ∀ l : Fin (C + 1), (∑ _n : Fin (N l), a l _n) = (N l : ℝ) * wCluster l := by
          intro l
          dsimp only [a]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp_rw [h1]
        exact hw_sum
      let B : ΩIntra × ΩBatch → EuclideanSpace ℝ (Fin d) := fun z ↦
        ∑ l : Fin (C + 1), ∑ _n : Fin (N l), wCluster l • (wTau z.1 l - w₀)
      have hB_L2 : MemLp B 2 PBase :=
        memLp_sum_fun (by norm_num) Finset.univ fun l _ ↦
          memLp_sum_fun (by norm_num) Finset.univ fun _n _ ↦
            (((hwTau_L2 l).2.sub (memLp_const w₀)).comp_fst PBatch).const_smul (wCluster l)
      have hrew_Q1 :
          (fun z : (ΩIntra × ΩBatch) × (∀ l' : Fin (C + 1), Fin (N l') → ΩQ₁) ↦
            ‖∑ l : Fin (C + 1), (∑ _n : Fin (N l), wCluster l) • (cMod l z - w₀)‖ ^ 2) =
          fun z : (ΩIntra × ΩBatch) × (∀ l' : Fin (C + 1), Fin (N l') → ΩQ₁) ↦
            ‖B z.1 + ∑ l : Fin (C + 1), ∑ n : Fin (N l),
              a l n • Q₁ (wLoc l n z.1 γ le_rfl - wTau z.1.1 l) (z.2 l n)‖ ^ 2 := by
        ext ⟨zBase, uInter⟩
        congr 2
        have hl_eq : ∀ l : Fin (C + 1),
            (∑ _n : Fin (N l), wCluster l) • (cMod l (zBase, uInter) - w₀) =
            (∑ _n : Fin (N l), wCluster l • (wTau zBase.1 l - w₀)) +
              ∑ n : Fin (N l), wCluster l •
                Q₁ (wLoc l n zBase γ le_rfl - wTau zBase.1 l) (uInter l n) := by
          intro l
          have hcmod_sub : cMod l (zBase, uInter) - w₀ =
              (wTau zBase.1 l - w₀) + (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
                Q₁ (wLoc l n zBase γ le_rfl - wTau zBase.1 l) (uInter l n) := by
            dsimp only [cMod]
            abel_nf
          have hcard : (∑ _n : Fin (N l), wCluster l) = (N l : ℝ) * wCluster l := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hcoeff : ((N l : ℝ) * wCluster l) * (N l : ℝ)⁻¹ = wCluster l := by
            field_simp [hNl_ne l]
          rw [hcmod_sub, smul_add, Finset.sum_smul]
          congr 1
          rw [hcard, smul_smul, hcoeff, Finset.smul_sum]
        simp_rw [hl_eq, Finset.sum_add_distrib]
        rfl
      have hq1 := integral_nested_quantizer_weighted_sum_sq hQ₁ B hB_L2
        (fun l n z ↦ wLoc l n z γ le_rfl - wTau z.1 l)
        (fun l n ↦ (hdiff_L2 l n).1) (fun l n ↦ (hdiff_L2 l n).2) a
      have hB_rew :
          (fun z : ΩIntra × ΩBatch ↦
            ‖B z + ∑ l : Fin (C + 1), ∑ n : Fin (N l),
              a l n • (wLoc l n z γ le_rfl - wTau z.1 l)‖ ^ 2) =
          fun z : ΩIntra × ΩBatch ↦
            μ ^ 2 * ‖∑ l : Fin (C + 1), ∑ n : Fin (N l), a l n •
              ((∑ i : Fin τ, if i.1 < τ then
                Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
                  ((z.1 i).1 l n)) ((z.1 i).2 l n)
                else 0) +
               (∑ j : Fin γ, if j.1 < γ then
                sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)
                else 0))‖ ^ 2 := by
        ext z
        have hvec : B z + ∑ l : Fin (C + 1), ∑ n : Fin (N l),
            a l n • (wLoc l n z γ le_rfl - wTau z.1 l) =
            -(μ • ∑ l : Fin (C + 1), ∑ n : Fin (N l), a l n •
              ((∑ i : Fin τ, if i.1 < τ then
                Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
                  ((z.1 i).1 l n)) ((z.1 i).2 l n)
                else 0) +
               (∑ j : Fin γ, if j.1 < γ then
                sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)
                else 0))) := by
          dsimp only [B, a]
          rw [← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_neg_distrib]
          have htau_l : wTau z.1 l - w₀ = -(μ • (N l : ℝ)⁻¹ • ∑ i : Fin τ, ∑ n : Fin (N l),
              Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
                ((z.1 i).1 l n)) ((z.1 i).2 l n)) := by
            dsimp only [wTau, wIntra]
            exact qhetFedIntraTraj_tau_sub sg Q₁ μ τ w₀ _ _ l
          have hsum_tau :
              (∑ _n : Fin (N l), wCluster l • (wTau z.1 l - w₀)) =
              -(μ • ∑ n : Fin (N l), wCluster l • ∑ i : Fin τ,
                Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
                  ((z.1 i).1 l n)) ((z.1 i).2 l n)) := by
            have hcard : (∑ _n : Fin (N l), wCluster l) = (N l : ℝ) * wCluster l := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hcoeff : (((N l : ℝ) * wCluster l) * μ) * (N l : ℝ)⁻¹ = μ * wCluster l := by
              field_simp [hNl_ne l]
            rw [← Finset.sum_smul, hcard, htau_l, smul_neg, smul_smul, smul_smul, hcoeff,
              ← smul_smul, Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.smul_sum]
          have hloc_ln : ∀ n : Fin (N l),
              wLoc l n z γ le_rfl - wTau z.1 l =
              -(μ • ∑ j : Fin γ, sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)) :=
            fun n ↦ qhetFedLocalTraj_gamma_sub (sg l n) μ γ (wTau z.1 l) (fun p ↦ z.2 p l n)
          have hsum_loc :
              (∑ n : Fin (N l), wCluster l • (wLoc l n z γ le_rfl - wTau z.1 l)) =
              -(μ • ∑ n : Fin (N l), wCluster l • ∑ j : Fin γ,
                sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)) := by
            have hpt : ∀ n : Fin (N l),
                wCluster l • (wLoc l n z γ le_rfl - wTau z.1 l) =
                -(μ • wCluster l • ∑ j : Fin γ,
                  sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)) := fun n ↦ by
              rw [hloc_ln n, smul_neg, smul_comm (wCluster l) μ]
            simp_rw [hpt]
            rw [Finset.sum_neg_distrib, ← Finset.smul_sum]
          simp only [Fin.isLt, ↓reduceIte]
          rw [Finset.sum_add_distrib, hsum_tau, hsum_loc, ← neg_add, ← smul_add,
            ← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [← smul_add]
        rw [hvec, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      obtain ⟨_, hU_sq⟩ := integral_weighted_stage_update_sq Pξ PQ₁ Q₁ hsg hQ₁ hg_lip
        μ τ γ w₀ τ le_rfl γ le_rfl a ha_nonneg ha_sum
      have hU_sq' :
          ∫ z : ΩIntra × ΩBatch,
            ‖∑ l : Fin (C + 1), ∑ n : Fin (N l), a l n •
              ((∑ i : Fin τ, if i.1 < τ then
                Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
                  ((z.1 i).1 l n)) ((z.1 i).2 l n)
                else 0) +
               (∑ j : Fin γ, if j.1 < γ then
                sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)
                else 0))‖ ^ 2 ∂PBase ≤
          2 * ((τ : ℝ) + (γ : ℝ)) *
            ∑ l : Fin (C + 1), ∑ n : Fin (N l), a l n *
              ((∑ i : Fin τ, if i.1 < τ then
                ∫ ωIntra : ΩIntra,
                  ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
                else 0) +
               (∑ j : Fin γ, if j.1 < γ then
                ∫ z : ΩIntra × ΩBatch,
                  ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase
                else 0)) +
          2 *
            ∑ l : Fin (C + 1), ∑ n : Fin (N l), (a l n) ^ 2 *
              (q₁ * (∑ i : Fin τ, if i.1 < τ then
                ∫ ωIntra : ΩIntra,
                  ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
                else 0) +
               ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound) := hU_sq
      simp only [Fin.isLt, ↓reduceIte] at hU_sq' hB_rew
      rw [hrew_Q1]
      refine hq1.trans ?_
      rw [hB_rew, integral_const_mul]
      have hscal : ∀ A B : ℝ, μ ^ 2 * (2 * ((τ : ℝ) + (γ : ℝ)) * A + 2 * B) =
          2 * μ ^ 2 * ((τ : ℝ) + (γ : ℝ)) * A + 2 * μ ^ 2 * B := fun _ _ ↦ by ring
      exact add_le_add
        ((mul_le_mul_of_nonneg_left hU_sq' (sq_nonneg μ)).trans_eq (hscal _ _)) le_rfl
    let aGlob : ∀ l : Fin (C + 1), Fin (N l) → ℝ := fun _ _ ↦ (totalDevices N : ℝ)⁻¹
    let wGlob : Fin (C + 1) → ℝ := fun _ ↦ (totalDevices N : ℝ)⁻¹
    have hwGlob_nonneg : ∀ l, 0 ≤ wGlob l := fun _ ↦ by positivity
    have hwGlob_sum : (∑ l : Fin (C + 1), (N l : ℝ) * wGlob l) = 1 := by
      dsimp only [wGlob]
      rw [← Finset.sum_mul, ← Nat.cast_sum, ← totalDevices_def, mul_inv_cancel₀ hNtot_ne]
    have hGlob_rew :
        (∫ z, ‖(0 : EuclideanSpace ℝ (Fin d)) +
          ∑ l : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l : ℝ)) •
            (cMod l z - w₀)‖ ^ 2 ∂PStage) =
        ∫ z, ‖∑ l : Fin (C + 1), (∑ _n : Fin (N l), wGlob l) • (cMod l z - w₀)‖ ^ 2
          ∂PStage := by
      congr 1
      ext z
      rw [zero_add]
      congr 2
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [wGlob]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have hGlob := hStageBound wGlob hwGlob_nonneg hwGlob_sum
    rw [← hGlob_rew] at hGlob
    have hClust : ∀ l₀ : Fin (C + 1),
        ∫ z, ‖cMod l₀ z - w₀‖ ^ 2 ∂PStage ≤
        2 * μ ^ 2 * ((τ : ℝ) + (γ : ℝ)) * (N l₀ : ℝ)⁻¹ *
          ∑ n : Fin (N l₀),
            ((∑ i : Fin τ, ∫ ωIntra : ΩIntra,
              ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
             (∑ j : Fin γ, ∫ z : ΩIntra × ΩBatch,
              ‖g l₀ n (wLoc l₀ n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase)) +
        2 * μ ^ 2 * (N l₀ : ℝ)⁻¹ ^ 2 *
          ∑ n : Fin (N l₀),
            (q₁ * (∑ i : Fin τ, ∫ ωIntra : ΩIntra,
              ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
             ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound) +
        q₁ * (N l₀ : ℝ)⁻¹ ^ 2 *
          ∑ n : Fin (N l₀),
            ∫ z : ΩIntra × ΩBatch, ‖wLoc l₀ n z γ le_rfl - wTau z.1 l₀‖ ^ 2 ∂PBase := by
      intro l₀
      let wC : Fin (C + 1) → ℝ := fun l ↦ if l = l₀ then (N l₀ : ℝ)⁻¹ else 0
      have hwC_nonneg : ∀ l, 0 ≤ wC l := fun l ↦ by dsimp only [wC]; split_ifs <;> positivity
      have hwC_sum : (∑ l : Fin (C + 1), (N l : ℝ) * wC l) = 1 := by
        have h1 : ∀ l : Fin (C + 1), (N l : ℝ) * wC l = if l = l₀ then 1 else 0 := by
          intro l
          dsimp only [wC]
          split_ifs with hl
          · rw [hl, mul_inv_cancel₀ (hNl_ne l₀)]
          · simp
        simp_rw [h1]
        simp
      have hc_rew :
          (∫ z, ‖cMod l₀ z - w₀‖ ^ 2 ∂PStage) =
          ∫ z, ‖∑ l : Fin (C + 1), (∑ _n : Fin (N l), wC l) • (cMod l z - w₀)‖ ^ 2 ∂PStage := by
        congr 1
        ext z
        congr 2
        have h1 : ∀ l : Fin (C + 1),
            (∑ _n : Fin (N l), wC l) • (cMod l z - w₀) =
            if l = l₀ then cMod l₀ z - w₀ else 0 := by
          intro l
          dsimp only [wC]
          split_ifs with hl
          · rw [hl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_inv_cancel₀ (hNl_ne l₀), one_smul]
          · simp
        simp_rw [h1]
        simp
      have hSC := hStageBound wC hwC_nonneg hwC_sum
      rw [← hc_rew] at hSC
      refine hSC.trans_eq ?_
      have h1 : ∀ l : Fin (C + 1),
          (∑ n : Fin (N l), wC l *
            ((∑ i : Fin τ, ∫ ωIntra : ΩIntra,
              ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
             (∑ j : Fin γ, ∫ z : ΩIntra × ΩBatch,
              ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase))) =
          if l = l₀ then
            (N l₀ : ℝ)⁻¹ * ∑ n : Fin (N l₀),
              ((∑ i : Fin τ, ∫ ωIntra : ΩIntra,
                ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
               (∑ j : Fin γ, ∫ z : ΩIntra × ΩBatch,
                ‖g l₀ n (wLoc l₀ n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase))
          else 0 := by
        intro l
        dsimp only [wC]
        split_ifs with hl
        · rw [hl, ← Finset.mul_sum]
        · simp
      have h2 : ∀ l : Fin (C + 1),
          (∑ n : Fin (N l), (wC l) ^ 2 *
            (q₁ * (∑ i : Fin τ, ∫ ωIntra : ΩIntra,
              ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
             ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound)) =
          if l = l₀ then
            (N l₀ : ℝ)⁻¹ ^ 2 * ∑ n : Fin (N l₀),
              (q₁ * (∑ i : Fin τ, ∫ ωIntra : ΩIntra,
                ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
               ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound)
          else 0 := by
        intro l
        dsimp only [wC]
        split_ifs with hl
        · rw [hl, ← Finset.mul_sum]
        · simp
      have h3 : ∀ l : Fin (C + 1),
          (∑ n : Fin (N l), (wC l) ^ 2 *
            ∫ z : ΩIntra × ΩBatch, ‖wLoc l n z γ le_rfl - wTau z.1 l‖ ^ 2 ∂PBase) =
          if l = l₀ then
            (N l₀ : ℝ)⁻¹ ^ 2 * ∑ n : Fin (N l₀),
              ∫ z : ΩIntra × ΩBatch, ‖wLoc l₀ n z γ le_rfl - wTau z.1 l₀‖ ^ 2 ∂PBase
          else 0 := by
        intro l
        dsimp only [wC]
        split_ifs with hl
        · subst l
          rw [← Finset.mul_sum]
        · simp
      simp_rw [h1, h2, h3]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hq2 := hQ₂.1
    have hq1 := hQ₁.1
    have hcomb12 :
        ∫ ω : QHetFedRoundSpace (C + 1) N τ γ Ωξ ΩQ₁ ΩQ₂,
          ‖qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω - w₀‖ ^ 2
          ∂(qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂) ≤
        2 * μ ^ 2 / (totalDevices N : ℝ) *
          (((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
            (1 + q₂) * q₁ / (totalDevices N : ℝ)) *
          (∑ l : Fin (C + 1), ∑ n : Fin (N l), ∑ i : Fin τ,
            ∫ ωIntra : ΩIntra, ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
        2 * μ ^ 2 * ((τ : ℝ) + (γ : ℝ)) / (totalDevices N : ℝ) *
          (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) *
          (∑ l : Fin (C + 1), ∑ n : Fin (N l), ∑ j : Fin γ,
            ∫ z : ΩIntra × ΩBatch,
              ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase) +
        (1 + q₂) * q₁ / (totalDevices N : ℝ) ^ 2 *
          (∑ l : Fin (C + 1), ∑ n : Fin (N l),
            ∫ z : ΩIntra × ΩBatch, ‖wLoc l n z γ le_rfl - wTau z.1 l‖ ^ 2 ∂PBase) +
        2 * μ ^ 2 / (totalDevices N : ℝ) * (1 + q₂) *
          ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound := by
      have hsum_clust :
          ∑ l₀ : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)) ^ 2 *
            ∫ z, ‖cMod l₀ z - w₀‖ ^ 2 ∂PStage ≤
          2 * μ ^ 2 * ((τ : ℝ) + (γ : ℝ)) *
            (maxClusterSize N / (totalDevices N : ℝ) ^ 2) *
            (∑ l : Fin (C + 1), ∑ n : Fin (N l),
              ((∑ i : Fin τ, ∫ ωIntra : ΩIntra,
                ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
               (∑ j : Fin γ, ∫ z : ΩIntra × ΩBatch,
                ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase))) +
          2 * μ ^ 2 / (totalDevices N : ℝ) ^ 2 *
            (∑ l : Fin (C + 1), ∑ n : Fin (N l),
              (q₁ * (∑ i : Fin τ, ∫ ωIntra : ΩIntra,
                ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
               ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound)) +
          q₁ / (totalDevices N : ℝ) ^ 2 *
            (∑ l : Fin (C + 1), ∑ n : Fin (N l),
              ∫ z : ΩIntra × ΩBatch, ‖wLoc l n z γ le_rfl - wTau z.1 l‖ ^ 2 ∂PBase) := by
        have hstep1 :
            ∑ l₀ : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)) ^ 2 *
              ∫ z, ‖cMod l₀ z - w₀‖ ^ 2 ∂PStage ≤
            (∑ l₀ : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)) ^ 2 *
              (2 * μ ^ 2 * ((τ : ℝ) + (γ : ℝ)) * (N l₀ : ℝ)⁻¹ *
                ∑ n : Fin (N l₀),
                  ((∑ i : Fin τ, ∫ ωIntra : ΩIntra,
                    ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
                   (∑ j : Fin γ, ∫ z : ΩIntra × ΩBatch,
                    ‖g l₀ n (wLoc l₀ n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase)))) +
            (∑ l₀ : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)) ^ 2 *
              (2 * μ ^ 2 * (N l₀ : ℝ)⁻¹ ^ 2 *
                ∑ n : Fin (N l₀),
                  (q₁ * (∑ i : Fin τ, ∫ ωIntra : ΩIntra,
                    ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
                   ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound))) +
            (∑ l₀ : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)) ^ 2 *
              (q₁ * (N l₀ : ℝ)⁻¹ ^ 2 *
                ∑ n : Fin (N l₀),
                  ∫ z : ΩIntra × ΩBatch, ‖wLoc l₀ n z γ le_rfl - wTau z.1 l₀‖ ^ 2 ∂PBase)) := by
          have hs := Finset.sum_le_sum (s := Finset.univ) fun (l₀ : Fin (C + 1)) _ ↦
            mul_le_mul_of_nonneg_left (hClust l₀)
              (sq_nonneg ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)))
          have hpt : ∀ l₀ : Fin (C + 1),
              ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)) ^ 2 *
                (2 * μ ^ 2 * ((τ : ℝ) + (γ : ℝ)) * (N l₀ : ℝ)⁻¹ *
                  ∑ n : Fin (N l₀),
                    ((∑ i : Fin τ, ∫ ωIntra : ΩIntra,
                      ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
                     (∑ j : Fin γ, ∫ z : ΩIntra × ΩBatch,
                      ‖g l₀ n (wLoc l₀ n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase)) +
                 2 * μ ^ 2 * (N l₀ : ℝ)⁻¹ ^ 2 *
                  ∑ n : Fin (N l₀),
                    (q₁ * (∑ i : Fin τ, ∫ ωIntra : ΩIntra,
                      ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
                     ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound) +
                 q₁ * (N l₀ : ℝ)⁻¹ ^ 2 *
                  ∑ n : Fin (N l₀),
                    ∫ z : ΩIntra × ΩBatch, ‖wLoc l₀ n z γ le_rfl - wTau z.1 l₀‖ ^ 2 ∂PBase) =
              ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)) ^ 2 *
                (2 * μ ^ 2 * ((τ : ℝ) + (γ : ℝ)) * (N l₀ : ℝ)⁻¹ *
                  ∑ n : Fin (N l₀),
                    ((∑ i : Fin τ, ∫ ωIntra : ΩIntra,
                      ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
                     (∑ j : Fin γ, ∫ z : ΩIntra × ΩBatch,
                      ‖g l₀ n (wLoc l₀ n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase))) +
              ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)) ^ 2 *
                (2 * μ ^ 2 * (N l₀ : ℝ)⁻¹ ^ 2 *
                  ∑ n : Fin (N l₀),
                    (q₁ * (∑ i : Fin τ, ∫ ωIntra : ΩIntra,
                      ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
                     ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound)) +
              ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)) ^ 2 *
                (q₁ * (N l₀ : ℝ)⁻¹ ^ 2 *
                  ∑ n : Fin (N l₀),
                    ∫ z : ΩIntra × ΩBatch, ‖wLoc l₀ n z γ le_rfl - wTau z.1 l₀‖ ^ 2 ∂PBase) :=
            fun l₀ ↦ by ring
          rw [Finset.sum_congr rfl fun l₀ _ ↦ hpt l₀, Finset.sum_add_distrib,
            Finset.sum_add_distrib] at hs
          exact hs
        have htermA :
            (∑ l₀ : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)) ^ 2 *
              (2 * μ ^ 2 * ((τ : ℝ) + (γ : ℝ)) * (N l₀ : ℝ)⁻¹ *
                ∑ n : Fin (N l₀),
                  ((∑ i : Fin τ, ∫ ωIntra : ΩIntra,
                    ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
                   (∑ j : Fin γ, ∫ z : ΩIntra × ΩBatch,
                    ‖g l₀ n (wLoc l₀ n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase)))) ≤
            2 * μ ^ 2 * ((τ : ℝ) + (γ : ℝ)) *
              (maxClusterSize N / (totalDevices N : ℝ) ^ 2) *
              (∑ l : Fin (C + 1), ∑ n : Fin (N l),
                ((∑ i : Fin τ, ∫ ωIntra : ΩIntra,
                  ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
                 (∑ j : Fin γ, ∫ z : ΩIntra × ΩBatch,
                  ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun l₀ _ ↦ ?_
          have hcancel : ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)) ^ 2 *
              (2 * μ ^ 2 * ((τ : ℝ) + (γ : ℝ)) * (N l₀ : ℝ)⁻¹) =
              2 * μ ^ 2 * ((τ : ℝ) + (γ : ℝ)) *
                ((N l₀ : ℝ) / (totalDevices N : ℝ) ^ 2) := by
            field_simp [hNl_ne l₀, hNtot_ne]
          rw [← mul_assoc, hcancel]
          have hS_nonneg : 0 ≤ ∑ n : Fin (N l₀),
              ((∑ i : Fin τ, ∫ ωIntra : ΩIntra,
                ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
               (∑ j : Fin γ, ∫ z : ΩIntra × ΩBatch,
                ‖g l₀ n (wLoc l₀ n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase)) :=
            Finset.sum_nonneg fun n _ ↦ add_nonneg
              (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (le_maxClusterSize N l₀) (sq_nonneg _))
              (by positivity)) hS_nonneg
        have htermB :
            (∑ l₀ : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)) ^ 2 *
              (2 * μ ^ 2 * (N l₀ : ℝ)⁻¹ ^ 2 *
                ∑ n : Fin (N l₀),
                  (q₁ * (∑ i : Fin τ, ∫ ωIntra : ΩIntra,
                    ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
                   ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound))) =
            2 * μ ^ 2 / (totalDevices N : ℝ) ^ 2 *
              (∑ l : Fin (C + 1), ∑ n : Fin (N l),
                (q₁ * (∑ i : Fin τ, ∫ ωIntra : ΩIntra,
                  ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
                 ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
          field_simp [hNl_ne l₀, hNtot_ne]
        have htermC :
            (∑ l₀ : Fin (C + 1), ((totalDevices N : ℝ)⁻¹ * (N l₀ : ℝ)) ^ 2 *
              (q₁ * (N l₀ : ℝ)⁻¹ ^ 2 *
                ∑ n : Fin (N l₀),
                  ∫ z : ΩIntra × ΩBatch, ‖wLoc l₀ n z γ le_rfl - wTau z.1 l₀‖ ^ 2 ∂PBase)) =
            q₁ / (totalDevices N : ℝ) ^ 2 *
              (∑ l : Fin (C + 1), ∑ n : Fin (N l),
                ∫ z : ΩIntra × ΩBatch, ‖wLoc l n z γ le_rfl - wTau z.1 l‖ ^ 2 ∂PBase) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
          field_simp [hNl_ne l₀, hNtot_ne]
        rw [htermB, htermC] at hstep1
        exact hstep1.trans (add_le_add (add_le_add htermA le_rfl) le_rfl)
      have hvar_sum :
          (∑ l : Fin (C + 1), ∑ _n : Fin (N l),
            ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound) =
          (totalDevices N : ℝ) * (((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound) := by
        have hcard : (∑ l : Fin (C + 1), ∑ _n : Fin (N l), (1 : ℝ)) = (totalDevices N : ℝ) := by
          rw [totalDevices_def, Nat.cast_sum]
          simp
        calc ∑ l : Fin (C + 1), ∑ _n : Fin (N l), ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound
            = (∑ l : Fin (C + 1), ∑ _n : Fin (N l), (1 : ℝ)) *
                (((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [Finset.sum_mul]
                simp
          _ = _ := by rw [hcard]
      have hsplit_sums :
          (∑ l : Fin (C + 1), ∑ n : Fin (N l), aGlob l n *
            ((∑ i : Fin τ, ∫ ωIntra : ΩIntra,
              ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
             (∑ j : Fin γ, ∫ z : ΩIntra × ΩBatch,
              ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase))) =
          (totalDevices N : ℝ)⁻¹ *
            ((∑ l : Fin (C + 1), ∑ n : Fin (N l), ∑ i : Fin τ,
              ∫ ωIntra : ΩIntra,
                ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
             (∑ l : Fin (C + 1), ∑ n : Fin (N l), ∑ j : Fin γ,
              ∫ z : ΩIntra × ΩBatch,
                ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase)) := by
        dsimp only [aGlob]
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hsplit_inner1 :
          (∑ l : Fin (C + 1), ∑ n : Fin (N l),
            ((∑ i : Fin τ, ∫ ωIntra : ΩIntra,
              ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
             (∑ j : Fin γ, ∫ z : ΩIntra × ΩBatch,
              ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase))) =
          (∑ l : Fin (C + 1), ∑ n : Fin (N l), ∑ i : Fin τ,
            ∫ ωIntra : ΩIntra, ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
          (∑ l : Fin (C + 1), ∑ n : Fin (N l), ∑ j : Fin γ,
            ∫ z : ΩIntra × ΩBatch, ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase) := by
        simp_rw [Finset.sum_add_distrib]
      have hsplit_inner2 :
          (∑ l : Fin (C + 1), ∑ n : Fin (N l),
            (q₁ * (∑ i : Fin τ, ∫ ωIntra : ΩIntra,
              ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
             ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound)) =
          q₁ * (∑ l : Fin (C + 1), ∑ n : Fin (N l), ∑ i : Fin τ,
            ∫ ωIntra : ΩIntra, ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
          (totalDevices N : ℝ) * (((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound) := by
        have h1 :
            (∑ l : Fin (C + 1), ∑ n : Fin (N l),
              (q₁ * (∑ i : Fin τ, ∫ ωIntra : ΩIntra,
                ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
               ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound)) =
            (∑ l : Fin (C + 1), ∑ n : Fin (N l),
              q₁ * ∑ i : Fin τ, ∫ ωIntra : ΩIntra,
                ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
            (∑ l : Fin (C + 1), ∑ _n : Fin (N l),
              ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound) := by
          simp_rw [Finset.sum_add_distrib]
        have h2 :
            (∑ l : Fin (C + 1), ∑ n : Fin (N l),
              q₁ * ∑ i : Fin τ, ∫ ωIntra : ΩIntra,
                ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) =
            q₁ * (∑ l : Fin (C + 1), ∑ n : Fin (N l), ∑ i : Fin τ,
              ∫ ωIntra : ΩIntra,
                ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
        rw [h1, h2, hvar_sum]
      have hGlob2 :
          (∑ l : Fin (C + 1), ∑ n : Fin (N l), (aGlob l n) ^ 2 *
            (q₁ * (∑ i : Fin τ, ∫ ωIntra : ΩIntra,
              ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
             ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound)) =
          (totalDevices N : ℝ)⁻¹ ^ 2 *
            (q₁ * (∑ l : Fin (C + 1), ∑ n : Fin (N l), ∑ i : Fin τ,
              ∫ ωIntra : ΩIntra,
                ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
             (totalDevices N : ℝ) * (((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound)) := by
        dsimp only [aGlob]
        rw [← hsplit_inner2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]
      have hGlob3 :
          (∑ l : Fin (C + 1), ∑ n : Fin (N l), (aGlob l n) ^ 2 *
            ∫ z : ΩIntra × ΩBatch, ‖wLoc l n z γ le_rfl - wTau z.1 l‖ ^ 2 ∂PBase) =
          (totalDevices N : ℝ)⁻¹ ^ 2 *
            ∑ l : Fin (C + 1), ∑ n : Fin (N l),
              ∫ z : ΩIntra × ΩBatch, ‖wLoc l n z γ le_rfl - wTau z.1 l‖ ^ 2 ∂PBase := by
        dsimp only [aGlob]
        simp_rw [← Finset.mul_sum]
      rw [hsplit_sums, hGlob2, hGlob3] at hGlob
      rw [hsplit_inner1, hsplit_inner2] at hsum_clust
      have hcomb_eq : ∀ s₁ s₂ s₃ : ℝ,
          (2 * μ ^ 2 * ((τ : ℝ) + (γ : ℝ)) * ((totalDevices N : ℝ)⁻¹ * (s₁ + s₂)) +
           2 * μ ^ 2 * ((totalDevices N : ℝ)⁻¹ ^ 2 *
             (q₁ * s₁ + (totalDevices N : ℝ) * (((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound))) +
           q₁ * ((totalDevices N : ℝ)⁻¹ ^ 2 * s₃)) +
          q₂ * (2 * μ ^ 2 * ((τ : ℝ) + (γ : ℝ)) *
            (maxClusterSize N / (totalDevices N : ℝ) ^ 2) * (s₁ + s₂) +
            2 * μ ^ 2 / (totalDevices N : ℝ) ^ 2 *
              (q₁ * s₁ + (totalDevices N : ℝ) * (((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound)) +
            q₁ / (totalDevices N : ℝ) ^ 2 * s₃) =
          2 * μ ^ 2 / (totalDevices N : ℝ) *
            (((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
              (1 + q₂) * q₁ / (totalDevices N : ℝ)) * s₁ +
          2 * μ ^ 2 * ((τ : ℝ) + (γ : ℝ)) / (totalDevices N : ℝ) *
            (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) * s₂ +
          (1 + q₂) * q₁ / (totalDevices N : ℝ) ^ 2 * s₃ +
          2 * μ ^ 2 / (totalDevices N : ℝ) * (1 + q₂) *
            ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound := fun _ _ _ ↦ by
        field_simp [hNtot_ne]
        ring
      exact (hStepQ2.trans
        (add_le_add hGlob (mul_le_mul_of_nonneg_left hsum_clust hq2))).trans_eq
        (hcomb_eq _ _ _)
    have hwTau_loc :
        ∑ l : Fin (C + 1), ∑ n : Fin (N l),
          ∫ z : ΩIntra × ΩBatch, ‖wLoc l n z γ le_rfl - wTau z.1 l‖ ^ 2 ∂PBase ≤
        2 * μ ^ 2 * (γ : ℝ) *
          (∑ l : Fin (C + 1), ∑ n : Fin (N l), ∑ j : Fin γ,
            ∫ z : ΩIntra × ΩBatch, ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase) +
        (totalDevices N : ℝ) * (2 * μ ^ 2 * (γ : ℝ) * varBound) := by
      have hpt : ∀ (l : Fin (C + 1)) (n : Fin (N l)),
          ∫ z : ΩIntra × ΩBatch, ‖wLoc l n z γ le_rfl - wTau z.1 l‖ ^ 2 ∂PBase ≤
          2 * μ ^ 2 * (γ : ℝ) * (∑ j : Fin γ,
            ∫ z : ΩIntra × ΩBatch, ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase) +
          2 * μ ^ 2 * (γ : ℝ) * varBound := by
        intro l n
        have h1 := integral_qhetFedLocalTraj_sub_wTau_sq Pξ PQ₁ Q₁ hsg hQ₁ hg_lip
          μ τ γ w₀ l n γ le_rfl
        simp only [Fin.isLt, ↓reduceIte] at h1
        exact h1
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun (l : Fin (C + 1)) _ ↦
        Finset.sum_le_sum (s := Finset.univ) fun (n : Fin (N l)) _ ↦ hpt l n
      refine hsum.trans_eq ?_
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hcard :
          (2 * μ ^ 2 * (γ : ℝ) * ∑ _l : Fin (C + 1), ∑ _n : Fin (N _l), varBound) =
          (totalDevices N : ℝ) * (2 * μ ^ 2 * (γ : ℝ) * varBound) := by
        rw [totalDevices_def, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hcard]
    have hpref : 0 ≤ (1 + q₂) * q₁ / (totalDevices N : ℝ) ^ 2 := by positivity
    have hcoeff_eq : ∀ s₁ s₂ : ℝ,
        2 * μ ^ 2 / (totalDevices N : ℝ) *
          (((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
            (1 + q₂) * q₁ / (totalDevices N : ℝ)) * s₁ +
        2 * μ ^ 2 * ((τ : ℝ) + (γ : ℝ)) / (totalDevices N : ℝ) *
          (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) * s₂ +
        (1 + q₂) * q₁ / (totalDevices N : ℝ) ^ 2 *
          (2 * μ ^ 2 * (γ : ℝ) * s₂ + (totalDevices N : ℝ) * (2 * μ ^ 2 * (γ : ℝ) * varBound)) +
        2 * μ ^ 2 / (totalDevices N : ℝ) * (1 + q₂) *
          ((τ : ℝ) * (1 + q₁) + (γ : ℝ)) * varBound =
        2 * μ ^ 2 / (totalDevices N : ℝ) *
          (((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
            (1 + q₂) * q₁ / (totalDevices N : ℝ)) * s₁ +
        2 * μ ^ 2 / (totalDevices N : ℝ) *
          (((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
            (1 + q₂) * q₁ * (γ : ℝ) / (totalDevices N : ℝ)) * s₂ +
        2 * μ ^ 2 / (totalDevices N : ℝ) * ((τ : ℝ) + (γ : ℝ)) * (1 + q₂) * (1 + q₁) *
          varBound := fun _ _ ↦ by
      field_simp [hNtot_ne]
      ring
    exact (hcomb12.trans
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hwTau_loc hpref)) le_rfl)).trans_eq
      (hcoeff_eq _ _)

end RoundVariance

end Papers.arxiv_2403_01540
