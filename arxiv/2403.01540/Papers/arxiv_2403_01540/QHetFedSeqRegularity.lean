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
public import Papers.arxiv_2403_01540.QHetFedProbability
public import Papers.arxiv_2403_01540.SystemAndAlgorithms

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2403_01540.ConvergenceQHetFedOneRound
import Papers.arxiv_2403_01540.ProbabilityTools
import Papers.arxiv_2403_01540.QHetFedOneRoundDescent
import Papers.arxiv_2403_01540.QHetFedSeqGrowth

/-!
# Multi-Round `L^2` Regularity and Growth for `QHetFed`

Establishes quadratic second-moment growth for `qhetFedRoundAt` (`qhetFedRoundAt_sq_norm_growth`),
prefix independence (`qhetFedIterFin_indep`), finite-horizon `MemLp 2` regularity
(`memLp_qhetFedIterFin`), and integrability of `L`-smooth objective excess
(`integrable_loss_sub_of_memLp_two`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_01540

section MultiRoundRegularity

private lemma memLp_prod_clusterDev_reg {Ω₀ Ω E : Type*} {C : ℕ} {N : Fin C → ℕ}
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

private lemma memLp_clusterModel_parts {d C : ℕ} {N : Fin C → ℕ}
    {ΩIntra Ωξ ΩQ₁ : Type*}
    [MeasurableSpace ΩIntra] [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (PIntra : Measure ΩIntra) (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [IsProbabilityMeasure PIntra] [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁]
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (γ : ℕ) (l : Fin C)
    (wTau : ΩIntra → EuclideanSpace ℝ (Fin d))
    (hw_meas : StronglyMeasurable wTau) (hw_L2 : MemLp wTau 2 PIntra) :
    let PBatch : Measure (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) :=
      Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
    let PUInter : Measure (∀ l' : Fin C, Fin (N l') → ΩQ₁) :=
      Measure.pi fun l' : Fin C ↦ Measure.pi fun _ : Fin (N l') ↦ PQ₁
    let PStage := (PIntra.prod PBatch).prod PUInter
    let cMod : (ΩIntra × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) ×
        (∀ l' : Fin C, Fin (N l') → ΩQ₁) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ wTau z.1.1 + (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
        Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau z.1.1) (fun r ↦ z.1.2 r l n) γ le_rfl -
          wTau z.1.1) (z.2 l n)
    StronglyMeasurable cMod ∧ MemLp cMod 2 PStage ∧
    ∀ n : Fin (N l),
      StronglyMeasurable (fun zBase : ΩIntra × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
        qhetFedLocalTraj (sg l n) μ γ (wTau zBase.1) (fun r ↦ zBase.2 r l n) γ le_rfl -
          wTau zBase.1) ∧
      MemLp (fun zBase : ΩIntra × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
        qhetFedLocalTraj (sg l n) μ γ (wTau zBase.1) (fun r ↦ zBase.2 r l n) γ le_rfl -
          wTau zBase.1) 2 (PIntra.prod PBatch) ∧
      MemLp (fun z : (ΩIntra × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) ×
          (∀ l' : Fin C, Fin (N l') → ΩQ₁) ↦
        Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau z.1.1) (fun r ↦ z.1.2 r l n) γ le_rfl -
          wTau z.1.1) (z.2 l n)) 2 PStage := by
  intro PBatch PUInter PStage cMod
  have hmp_batch : ∀ n : Fin (N l), MeasurePreserving
      (fun (b : Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) (r : Fin γ) ↦ b r l n)
      PBatch (Measure.pi fun _ : Fin γ ↦ Pξ l n) := fun n ↦
    measurePreserving_pi
      (fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n')
      (fun _ : Fin γ ↦ Pξ l n) (fun _ ↦ measurePreserving_clusterDevEval N Pξ l n)
  have hdiff : ∀ n : Fin (N l),
      StronglyMeasurable (fun zBase : ΩIntra × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
        qhetFedLocalTraj (sg l n) μ γ (wTau zBase.1) (fun r ↦ zBase.2 r l n) γ le_rfl -
          wTau zBase.1) ∧
      MemLp (fun zBase : ΩIntra × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
        qhetFedLocalTraj (sg l n) μ γ (wTau zBase.1) (fun r ↦ zBase.2 r l n) γ le_rfl -
          wTau zBase.1) 2 (PIntra.prod PBatch) := by
    intro n
    obtain ⟨hloc_m, hloc_2⟩ := memLp_qhetFedLocalTraj_comp (Pξ l n) (hsg l n) (hg_lip l n)
      μ γ γ le_rfl hw_meas hw_L2
    have hmp_base := (MeasurePreserving.id PIntra).prod (hmp_batch n)
    exact ⟨(hloc_m.comp_measurable hmp_base.measurable).sub
        (hw_meas.comp_measurable measurable_fst),
      (hloc_2.comp_measurePreserving hmp_base).sub (hw_L2.comp_fst PBatch)⟩
  have hq1 : ∀ n : Fin (N l),
      StronglyMeasurable (fun z : (ΩIntra × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) ×
          (∀ l' : Fin C, Fin (N l') → ΩQ₁) ↦
        Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau z.1.1) (fun r ↦ z.1.2 r l n) γ le_rfl -
          wTau z.1.1) (z.2 l n)) ∧
      MemLp (fun z : (ΩIntra × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) ×
          (∀ l' : Fin C, Fin (N l') → ΩQ₁) ↦
        Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau z.1.1) (fun r ↦ z.1.2 r l n) γ le_rfl -
          wTau z.1.1) (z.2 l n)) 2 PStage := by
    intro n
    obtain ⟨hq_m, hq_2⟩ := memLp_quantizer_comp hQ₁ (hdiff n).1 (hdiff n).2
    exact memLp_prod_clusterDev_reg (P₀ := PIntra.prod PBatch) l n hq_m hq_2
  have hcMod_m : StronglyMeasurable cMod :=
    ((hw_meas.comp_measurable measurable_fst).comp_measurable measurable_fst).add
      ((Finset.stronglyMeasurable_fun_sum Finset.univ fun n _ ↦ (hq1 n).1).const_smul
        (N l : ℝ)⁻¹)
  have hcMod_2 : MemLp cMod 2 PStage :=
    ((hw_L2.comp_fst PBatch).comp_fst PUInter).add
      ((memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦ (hq1 n).2).const_smul (N l : ℝ)⁻¹)
  exact ⟨hcMod_m, hcMod_2, fun n ↦ ⟨(hdiff n).1, (hdiff n).2, (hq1 n).2⟩⟩

private lemma qhetFedClusterModel_sq_norm_growth {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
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
    (μ : ℝ) (τ γ : ℕ) :
    ∃ (A_c B_c : Fin C → ℝ), (∀ l, 0 ≤ A_c l) ∧ (∀ l, 0 ≤ B_c l) ∧
      ∀ (w₀ : EuclideanSpace ℝ (Fin d)) (l : Fin C),
        let PIntra := Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁
        let PBatch := Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
        let PUInter := Measure.pi fun l' : Fin C ↦ Measure.pi fun _ : Fin (N l') ↦ PQ₁
        ∫ z : ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
            (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) × (∀ l' : Fin C, Fin (N l') → ΩQ₁),
          ‖qhetFedIntraTraj sg Q₁ μ τ w₀
              (fun l' n i ↦ (z.1.1 i).1 l' n) (fun l' n i ↦ (z.1.1 i).2 l' n) l τ le_rfl +
            (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
              Q₁ (qhetFedLocalTraj (sg l n) μ γ
                (qhetFedIntraTraj sg Q₁ μ τ w₀
                  (fun l' n i ↦ (z.1.1 i).1 l' n) (fun l' n i ↦ (z.1.1 i).2 l' n) l τ le_rfl)
                (fun r ↦ z.1.2 r l n) γ le_rfl -
                qhetFedIntraTraj sg Q₁ μ τ w₀
                  (fun l' n i ↦ (z.1.1 i).1 l' n) (fun l' n i ↦ (z.1.1 i).2 l' n) l τ le_rfl)
              (z.2 l n)‖ ^ 2 ∂((PIntra.prod PBatch).prod PUInter) ≤
          A_c l + B_c l * ‖w₀‖ ^ 2 := by
  obtain ⟨A₁, B₁, hA₁, hB₁, hIntra_b⟩ :=
    qhetFedIntraTraj_sq_norm_growth Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ τ le_rfl
  have hLoc_ex : ∀ l : Fin C, ∀ n : Fin (N l), ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ wStart : EuclideanSpace ℝ (Fin d),
        ∫ ξLoc : Fin γ → Ωξ, ‖qhetFedLocalTraj (sg l n) μ γ wStart ξLoc γ le_rfl‖ ^ 2
          ∂(Measure.pi fun _ : Fin γ ↦ Pξ l n) ≤ A + B * ‖wStart‖ ^ 2 :=
    fun l n ↦ qhetFedLocalTraj_sq_norm_growth (Pξ l n) (hsg l n) (hg_lip l n) μ γ
  choose A₂ B₂ hA₂ hB₂ hLoc_b using hLoc_ex
  let A_c : Fin C → ℝ := fun l ↦
    2 * A₁ + 2 * (1 + q₁) * ∑ n : Fin (N l), (2 * A₂ l n + 2 * (1 + B₂ l n) * A₁)
  let B_c : Fin C → ℝ := fun l ↦
    2 * B₁ + 2 * (1 + q₁) * ∑ n : Fin (N l), (2 * (1 + B₂ l n) * B₁)
  have hAc : ∀ l, 0 ≤ A_c l := fun l ↦ by
    have := hQ₁.1
    refine add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ ?_))
    have := hA₂ l n; have := hB₂ l n; positivity
  have hBc : ∀ l, 0 ≤ B_c l := fun l ↦ by
    have := hQ₁.1
    refine add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ ?_))
    have := hB₂ l n; positivity
  refine ⟨A_c, B_c, hAc, hBc, fun w₀ l ↦ ?_⟩
  let PIntra := Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁
  let PBatch := Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
  let PUInter := Measure.pi fun l' : Fin C ↦ Measure.pi fun _ : Fin (N l') ↦ PQ₁
  let wTau : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) → EuclideanSpace ℝ (Fin d) :=
    fun ωIntra ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
      (fun l' n i ↦ (ωIntra i).1 l' n) (fun l' n i ↦ (ωIntra i).2 l' n) l τ le_rfl
  obtain ⟨hwAll_meas, hwAll_L2⟩ :=
    memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ w₀ τ le_rfl
  have hw_meas : StronglyMeasurable wTau :=
    (continuous_apply l).comp_stronglyMeasurable hwAll_meas
  have hwTau_L2 : MemLp wTau 2 PIntra :=
    hwAll_L2.mono hw_meas.aestronglyMeasurable (Eventually.of_forall fun ωIntra ↦
      norm_le_pi_norm (fun l' : Fin C ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
        (fun l'' n i ↦ (ωIntra i).1 l'' n) (fun l'' n i ↦ (ωIntra i).2 l'' n) l' τ le_rfl) l)
  have hwTau_sq : ∫ ωIntra, ‖wTau ωIntra‖ ^ 2 ∂PIntra ≤ A₁ + B₁ * ‖w₀‖ ^ 2 := by
    have hint1 := hwTau_L2.integrable_norm_pow (by norm_num)
    have hint2 := hwAll_L2.integrable_norm_pow (by norm_num)
    have hm := integral_mono hint1 hint2 fun ωIntra ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (fun l' : Fin C ↦ qhetFedIntraTraj
        sg Q₁ μ τ w₀ (fun l'' n i ↦ (ωIntra i).1 l'' n) (fun l'' n i ↦ (ωIntra i).2 l'' n)
        l' τ le_rfl) l) 2
    exact hm.trans (hIntra_b w₀)
  obtain ⟨_, hcMod_L2, hparts⟩ := memLp_clusterModel_parts PIntra Pξ PQ₁ Q₁ hsg hQ₁ hg_lip
    μ γ l wTau hw_meas hwTau_L2
  have hdiff_m := fun n ↦ (hparts n).1
  have hdiff_L2 := fun n ↦ (hparts n).2.1
  have hq1_L2 := fun n ↦ (hparts n).2.2
  have hint_lhs : Integrable (fun z : ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
      (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) × (∀ l' : Fin C, Fin (N l') → ΩQ₁) ↦
      ‖wTau z.1.1 + (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
        Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau z.1.1) (fun r ↦ z.1.2 r l n) γ le_rfl -
          wTau z.1.1) (z.2 l n)‖ ^ 2) ((PIntra.prod PBatch).prod PUInter) :=
    hcMod_L2.integrable_norm_pow (by norm_num)
  have hint_rhs : Integrable (fun z : ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
      (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) × (∀ l' : Fin C, Fin (N l') → ΩQ₁) ↦
      2 * ‖wTau z.1.1‖ ^ 2 + 2 * ∑ n : Fin (N l),
        ‖Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau z.1.1) (fun r ↦ z.1.2 r l n) γ le_rfl -
          wTau z.1.1) (z.2 l n)‖ ^ 2) ((PIntra.prod PBatch).prod PUInter) :=
    (((hwTau_L2.comp_fst PBatch).comp_fst PUInter).integrable_norm_pow
      (by norm_num)).const_mul 2 |>.add
      ((integrable_finsetSum Finset.univ fun n _ ↦
        (hq1_L2 n).integrable_norm_pow (by norm_num)).const_mul 2)
  have hpt1 : ∀ z : ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
      (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) × (∀ l' : Fin C, Fin (N l') → ΩQ₁),
      ‖wTau z.1.1 + (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
        Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau z.1.1) (fun r ↦ z.1.2 r l n) γ le_rfl -
          wTau z.1.1) (z.2 l n)‖ ^ 2 ≤
      2 * ‖wTau z.1.1‖ ^ 2 + 2 * ∑ n : Fin (N l),
        ‖Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau z.1.1) (fun r ↦ z.1.2 r l n) γ le_rfl -
          wTau z.1.1) (z.2 l n)‖ ^ 2 := by
    intro z
    refine (sq_norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hcs := sq_norm_fintype_sum_le (fun n : Fin (N l) ↦
      Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau z.1.1) (fun r ↦ z.1.2 r l n) γ le_rfl -
        wTau z.1.1) (z.2 l n))
    simp only [Fintype.card_fin] at hcs
    rcases eq_or_ne (N l) 0 with hNl0 | hNl_ne
    · simp [hNl0]
    · have hNl_pos : (0 : ℝ) < N l := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNl_ne)
      have h1_le : (1 : ℝ) ≤ N l := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hNl_ne)
      have hinv_le : ((N l : ℝ)⁻¹) ^ 2 * (N l : ℝ) ≤ 1 := by
        rw [inv_pow, sq, mul_inv, mul_assoc, inv_mul_cancel₀ hNl_pos.ne', mul_one,
          inv_le_one_iff₀]
        exact Or.inr h1_le
      calc 2 * (((N l : ℝ)⁻¹) ^ 2 * ‖∑ n : Fin (N l), _‖ ^ 2)
          ≤ 2 * (((N l : ℝ)⁻¹) ^ 2 * ((N l : ℝ) * ∑ n : Fin (N l), ‖_‖ ^ 2)) := by gcongr
        _ = 2 * ((((N l : ℝ)⁻¹) ^ 2 * (N l : ℝ)) * ∑ n : Fin (N l), ‖_‖ ^ 2) := by ring
        _ ≤ 2 * (1 * ∑ n : Fin (N l), ‖_‖ ^ 2) := by gcongr
        _ = 2 * ∑ n : Fin (N l), ‖_‖ ^ 2 := by rw [one_mul]
  have hm1 := integral_mono hint_lhs hint_rhs hpt1
  rw [integral_add
    ((((hwTau_L2.comp_fst PBatch).comp_fst PUInter).integrable_norm_pow
      (by norm_num)).const_mul 2)
    ((integrable_finsetSum Finset.univ fun n _ ↦
      (hq1_L2 n).integrable_norm_pow (by norm_num)).const_mul 2),
    integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun n _ ↦ (hq1_L2 n).integrable_norm_pow (by norm_num)] at hm1
  have hw_int :
      ∫ z : ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) × (∀ l' : Fin C, Fin (N l') → ΩQ₁),
        ‖wTau z.1.1‖ ^ 2 ∂((PIntra.prod PBatch).prod PUInter) =
      ∫ ωIntra, ‖wTau ωIntra‖ ^ 2 ∂PIntra := by
    rw [integral_fun_fst (fun zBase : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦ ‖wTau zBase.1‖ ^ 2)]
    simp only [PUInter, probReal_univ, one_smul]
    rw [integral_fun_fst (fun ωIntra ↦ ‖wTau ωIntra‖ ^ 2)]
    simp [PBatch]
  have hmp_batch : ∀ n : Fin (N l), MeasurePreserving
      (fun (b : Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) (r : Fin γ) ↦ b r l n)
      PBatch (Measure.pi fun _ : Fin γ ↦ Pξ l n) := fun n ↦
    measurePreserving_pi
      (fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n')
      (fun _ : Fin γ ↦ Pξ l n) (fun _ ↦ measurePreserving_clusterDevEval N Pξ l n)
  have hq1_int : ∀ n : Fin (N l),
      ∫ z : ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) × (∀ l' : Fin C, Fin (N l') → ΩQ₁),
        ‖Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau z.1.1) (fun r ↦ z.1.2 r l n) γ le_rfl -
          wTau z.1.1) (z.2 l n)‖ ^ 2 ∂((PIntra.prod PBatch).prod PUInter) ≤
      (1 + q₁) * (2 * A₂ l n + 2 * (1 + B₂ l n) * (A₁ + B₁ * ‖w₀‖ ^ 2)) := by
    intro n
    have hmp_u := (MeasurePreserving.id (PIntra.prod PBatch)).prod
      (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n)
    have h1_L2 : MemLp (fun q : ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) × ΩQ₁ ↦
        Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau q.1.1) (fun r ↦ q.1.2 r l n) γ le_rfl -
          wTau q.1.1) q.2) 2 ((PIntra.prod PBatch).prod PQ₁) :=
      (memLp_quantizer_comp hQ₁ (hdiff_m n) (hdiff_L2 n)).2
    have hint_1 := h1_L2.integrable_norm_pow (by norm_num)
    have hmap1 :
        ∫ z : ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) × (∀ l' : Fin C, Fin (N l') → ΩQ₁),
          ‖Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau z.1.1) (fun r ↦ z.1.2 r l n) γ le_rfl -
            wTau z.1.1) (z.2 l n)‖ ^ 2 ∂((PIntra.prod PBatch).prod PUInter) =
        ∫ q : ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) × ΩQ₁,
          ‖Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau q.1.1) (fun r ↦ q.1.2 r l n) γ le_rfl -
            wTau q.1.1) q.2‖ ^ 2 ∂((PIntra.prod PBatch).prod PQ₁) := by
      have h1 := integral_map hmp_u.measurable.aemeasurable
        (hmp_u.map_eq ▸ hint_1.aestronglyMeasurable)
        (f := fun q : ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) × ΩQ₁ ↦
          ‖Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau q.1.1) (fun r ↦ q.1.2 r l n) γ le_rfl -
            wTau q.1.1) q.2‖ ^ 2)
      rw [hmp_u.map_eq] at h1
      dsimp only [Prod.map, id] at h1
      exact h1.symm
    rw [hmap1, integral_prod _ hint_1]
    have hint_R : Integrable (fun zBase : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
        (1 + q₁) * ‖qhetFedLocalTraj (sg l n) μ γ (wTau zBase.1)
          (fun r ↦ zBase.2 r l n) γ le_rfl - wTau zBase.1‖ ^ 2) (PIntra.prod PBatch) :=
      ((hdiff_L2 n).integrable_norm_pow (by norm_num)).const_mul _
    have hstep_q := integral_mono hint_1.integral_prod_left hint_R
      fun zBase ↦ (memLp_and_sq_norm_quantizer hQ₁
        (qhetFedLocalTraj (sg l n) μ γ (wTau zBase.1) (fun r ↦ zBase.2 r l n) γ le_rfl -
          wTau zBase.1)).2
    rw [integral_const_mul] at hstep_q
    obtain ⟨_, hloc_L2⟩ := memLp_qhetFedLocalTraj_comp (Pξ l n) (hsg l n) (hg_lip l n)
      μ γ γ le_rfl hw_meas hwTau_L2
    have hmp_base := (MeasurePreserving.id PIntra).prod (hmp_batch n)
    have hloc_base_int : Integrable (fun zBase : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
        2 * ‖qhetFedLocalTraj (sg l n) μ γ (wTau zBase.1)
          (fun r ↦ zBase.2 r l n) γ le_rfl‖ ^ 2) (PIntra.prod PBatch) := by
      have h := ((hloc_L2.comp_measurePreserving hmp_base).integrable_norm_pow
        (by norm_num)).const_mul 2
      dsimp only [Function.comp_def, Prod.map, id] at h
      exact h
    have hint_d2 : Integrable (fun zBase : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
        2 * ‖qhetFedLocalTraj (sg l n) μ γ (wTau zBase.1)
          (fun r ↦ zBase.2 r l n) γ le_rfl‖ ^ 2 + 2 * ‖wTau zBase.1‖ ^ 2)
        (PIntra.prod PBatch) :=
      hloc_base_int.add (((hwTau_L2.comp_fst PBatch).integrable_norm_pow (by norm_num)).const_mul 2)
    have hstep_d := integral_mono ((hdiff_L2 n).integrable_norm_pow (by norm_num)) hint_d2
      fun zBase ↦ by
        rw [sub_eq_add_neg]
        refine (sq_norm_add_le _ _).trans ?_
        rw [norm_neg]
    rw [integral_add hloc_base_int
      (((hwTau_L2.comp_fst PBatch).integrable_norm_pow (by norm_num)).const_mul 2),
      integral_const_mul, integral_const_mul] at hstep_d
    have hloc_int :
        ∫ zBase : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          ‖qhetFedLocalTraj (sg l n) μ γ (wTau zBase.1)
            (fun r ↦ zBase.2 r l n) γ le_rfl‖ ^ 2 ∂(PIntra.prod PBatch) ≤
        A₂ l n + B₂ l n * (A₁ + B₁ * ‖w₀‖ ^ 2) := by
      have hint_l := hloc_L2.integrable_norm_pow (by norm_num)
      have hmap_b :
          ∫ zBase : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
            (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
            ‖qhetFedLocalTraj (sg l n) μ γ (wTau zBase.1)
              (fun r ↦ zBase.2 r l n) γ le_rfl‖ ^ 2 ∂(PIntra.prod PBatch) =
          ∫ q : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × (Fin γ → Ωξ),
            ‖qhetFedLocalTraj (sg l n) μ γ (wTau q.1) q.2 γ le_rfl‖ ^ 2
            ∂(PIntra.prod (Measure.pi fun _ : Fin γ ↦ Pξ l n)) := by
        have h1 := integral_map hmp_base.measurable.aemeasurable
          (hmp_base.map_eq ▸ hint_l.aestronglyMeasurable)
          (f := fun q : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × (Fin γ → Ωξ) ↦
            ‖qhetFedLocalTraj (sg l n) μ γ (wTau q.1) q.2 γ le_rfl‖ ^ 2)
        rw [hmp_base.map_eq] at h1
        dsimp only [Prod.map, id] at h1
        exact h1.symm
      rw [hmap_b, integral_prod _ hint_l]
      have hint_dom2 : Integrable (fun ωIntra ↦ A₂ l n + B₂ l n * ‖wTau ωIntra‖ ^ 2)
          PIntra :=
        (integrable_const _).add ((hwTau_L2.integrable_norm_pow (by norm_num)).const_mul _)
      have hm2 := integral_mono hint_l.integral_prod_left hint_dom2
        fun ωIntra ↦ hLoc_b l n (wTau ωIntra)
      rw [integral_add (integrable_const _)
        ((hwTau_L2.integrable_norm_pow (by norm_num)).const_mul _),
        integral_const, integral_const_mul] at hm2
      simp only [probReal_univ, smul_eq_mul, one_mul] at hm2
      exact hm2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hwTau_sq (hB₂ l n)))
    have hw_base_int :
        ∫ zBase : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          ‖wTau zBase.1‖ ^ 2 ∂(PIntra.prod PBatch) ≤ A₁ + B₁ * ‖w₀‖ ^ 2 := by
      rw [integral_fun_fst (fun ωIntra ↦ ‖wTau ωIntra‖ ^ 2)]
      simp only [PBatch, probReal_univ, one_smul]
      exact hwTau_sq
    have h1q : 0 ≤ 1 + q₁ := by positivity [hQ₁.1]
    refine (hstep_q.trans (mul_le_mul_of_nonneg_left
      (hstep_d.trans (add_le_add (mul_le_mul_of_nonneg_left hloc_int zero_le_two)
        (mul_le_mul_of_nonneg_left hw_base_int zero_le_two)))
      h1q)).trans_eq (by ring)
  calc ∫ z, ‖wTau z.1.1 + (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
          Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau z.1.1) (fun r ↦ z.1.2 r l n) γ le_rfl -
            wTau z.1.1) (z.2 l n)‖ ^ 2 ∂((PIntra.prod PBatch).prod PUInter)
      ≤ 2 * (A₁ + B₁ * ‖w₀‖ ^ 2) + 2 * ∑ n : Fin (N l),
          (1 + q₁) * (2 * A₂ l n + 2 * (1 + B₂ l n) * (A₁ + B₁ * ‖w₀‖ ^ 2)) := by
        rw [hw_int] at hm1
        exact hm1.trans (add_le_add (mul_le_mul_of_nonneg_left hwTau_sq zero_le_two)
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hq1_int n) zero_le_two))
    _ = A_c l + B_c l * ‖w₀‖ ^ 2 := by
        have hterm_eq : ∀ n : Fin (N l),
            (1 + q₁) * (2 * A₂ l n + 2 * (1 + B₂ l n) * (A₁ + B₁ * ‖w₀‖ ^ 2)) =
            (1 + q₁) * (2 * A₂ l n + 2 * (1 + B₂ l n) * A₁) +
              ((1 + q₁) * (2 * (1 + B₂ l n) * B₁)) * ‖w₀‖ ^ 2 := fun n ↦ by ring
        rw [Finset.sum_congr rfl fun n _ ↦ hterm_eq n, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
        dsimp only [A_c, B_c]
        ring

private lemma qhetFedRound_prod_sq_le {d C : ℕ} {N : Fin C → ℕ}
    {ΩStage ΩQ₂ : Type*} [MeasurableSpace ΩStage] [MeasurableSpace ΩQ₂]
    (PStage : Measure ΩStage) (PQ₂ : Measure ΩQ₂)
    [IsProbabilityMeasure PStage] [IsProbabilityMeasure PQ₂]
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    {q₂ : ℝ} (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (w₀ : EuclideanSpace ℝ (Fin d))
    (cMod : Fin C → ΩStage → EuclideanSpace ℝ (Fin d))
    (hcMod_m : ∀ l : Fin C, StronglyMeasurable (cMod l))
    (hcMod_L2 : ∀ l : Fin C, MemLp (cMod l) 2 PStage)
    {A_c B_c : Fin C → ℝ}
    (hcMod_sq : ∀ l : Fin C, ∫ z, ‖cMod l z‖ ^ 2 ∂PStage ≤ A_c l + B_c l * ‖w₀‖ ^ 2) :
    let PUCloud := Measure.pi fun _ : Fin C ↦ PQ₂
    let A_r : ℝ := 2 * (C : ℝ) * (1 + q₂) * ∑ l : Fin C, (2 * A_c l)
    let B_r : ℝ := 2 + 2 * (C : ℝ) * (1 + q₂) * ∑ l : Fin C, (2 * B_c l + 2)
    ∫ q : ΩStage × (Fin C → ΩQ₂),
      ‖w₀ + (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, (N l : ℝ) •
        Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2 ∂(PStage.prod PUCloud) ≤
    A_r + B_r * ‖w₀‖ ^ 2 := by
  intro PUCloud A_r B_r
  have hcMod_diff_m : ∀ l : Fin C, StronglyMeasurable (fun z ↦ cMod l z - w₀) := fun l ↦
    (hcMod_m l).sub stronglyMeasurable_const
  have hcMod_diff_L2 : ∀ l : Fin C, MemLp (fun z ↦ cMod l z - w₀) 2 PStage := fun l ↦
    (hcMod_L2 l).sub (memLp_const w₀)
  have hq2_L2 : ∀ l : Fin C, MemLp
      (fun q : ΩStage × (Fin C → ΩQ₂) ↦ Q₂ (cMod l q.1 - w₀) (q.2 l)) 2
      (PStage.prod PUCloud) := fun l ↦
    (memLp_quantizer_comp hQ₂ (hcMod_diff_m l) (hcMod_diff_L2 l)).2.comp_measurePreserving
      ((MeasurePreserving.id PStage).prod (measurePreserving_eval (fun _ : Fin C ↦ PQ₂) l))
  have hint_prod_lhs : Integrable
      (fun q : ΩStage × (Fin C → ΩQ₂) ↦
        ‖w₀ + (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, (N l : ℝ) •
          Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2) (PStage.prod PUCloud) :=
    ((memLp_const w₀).add ((memLp_sum_fun (by norm_num) Finset.univ fun l _ ↦
      (hq2_L2 l).const_smul (N l : ℝ)).const_smul (totalDevices N : ℝ)⁻¹)).integrable_norm_pow
      (by norm_num)
  have hint_prod_rhs : Integrable
      (fun q : ΩStage × (Fin C → ΩQ₂) ↦
        2 * ‖w₀‖ ^ 2 + 2 * (C : ℝ) * ∑ l : Fin C, ‖Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2)
      (PStage.prod PUCloud) :=
    (integrable_const _).add ((integrable_finsetSum Finset.univ fun l _ ↦
      (hq2_L2 l).integrable_norm_pow (by norm_num)).const_mul _)
  have hpt_r : ∀ q : ΩStage × (Fin C → ΩQ₂),
      ‖w₀ + (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, (N l : ℝ) •
        Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2 ≤
      2 * ‖w₀‖ ^ 2 + 2 * (C : ℝ) * ∑ l : Fin C, ‖Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2 := by
    intro q
    refine (sq_norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hcs := sq_norm_fintype_sum_le
      (fun l : Fin C ↦ (N l : ℝ) • Q₂ (cMod l q.1 - w₀) (q.2 l))
    simp only [Fintype.card_fin] at hcs
    have hsum_l :
        ((totalDevices N : ℝ)⁻¹) ^ 2 *
          ((C : ℝ) * ∑ l : Fin C, ‖(N l : ℝ) • Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2) ≤
        (C : ℝ) * ∑ l : Fin C, ‖Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2 := by
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg C)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hNl_le : ((totalDevices N : ℝ)⁻¹) ^ 2 * (N l : ℝ) ^ 2 ≤ 1 := by
        rcases eq_or_ne (totalDevices N) 0 with hN0 | hN_ne
        · simp [hN0]
        · have hle : (N l : ℝ) ≤ (totalDevices N : ℝ) :=
            Nat.cast_le.mpr (le_totalDevices N l)
          have hpos : (0 : ℝ) < totalDevices N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN_ne)
          have hdiv : (N l : ℝ) / (totalDevices N : ℝ) ≤ 1 := (div_le_one hpos).mpr hle
          calc ((totalDevices N : ℝ)⁻¹) ^ 2 * (N l : ℝ) ^ 2
              = ((N l : ℝ) / (totalDevices N : ℝ)) ^ 2 := by ring
            _ ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
            _ = 1 := one_pow 2
      calc ((totalDevices N : ℝ)⁻¹) ^ 2 * ((N l : ℝ) ^ 2 * ‖Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2)
          = (((totalDevices N : ℝ)⁻¹) ^ 2 * (N l : ℝ) ^ 2) *
              ‖Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2 := by ring
        _ ≤ 1 * ‖Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hNl_le (sq_nonneg _)
        _ = ‖Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2 := one_mul _
    calc 2 * (((totalDevices N : ℝ)⁻¹) ^ 2 *
          ‖∑ l : Fin C, (N l : ℝ) • Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2)
        ≤ 2 * (((totalDevices N : ℝ)⁻¹) ^ 2 *
            ((C : ℝ) * ∑ l : Fin C, ‖(N l : ℝ) • Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2)) := by
          gcongr
      _ ≤ 2 * ((C : ℝ) * ∑ l : Fin C, ‖Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_l zero_le_two
      _ = 2 * (C : ℝ) * ∑ l : Fin C, ‖Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2 := by ring
  have hm_r := integral_mono hint_prod_lhs hint_prod_rhs hpt_r
  rw [integral_add (integrable_const _) ((integrable_finsetSum Finset.univ fun l _ ↦
      (hq2_L2 l).integrable_norm_pow (by norm_num)).const_mul _),
    integral_const, integral_const_mul,
    integral_finsetSum Finset.univ fun l _ ↦ (hq2_L2 l).integrable_norm_pow (by norm_num)] at hm_r
  simp only [probReal_univ, smul_eq_mul, one_mul] at hm_r
  have hq2_int : ∀ l : Fin C,
      ∫ q : ΩStage × (Fin C → ΩQ₂), ‖Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2 ∂(PStage.prod PUCloud) ≤
      (1 + q₂) * (2 * (A_c l + B_c l * ‖w₀‖ ^ 2) + 2 * ‖w₀‖ ^ 2) := by
    intro l
    have hdiff_l := hcMod_diff_L2 l
    have hmp_u2 :=
      (MeasurePreserving.id PStage).prod (measurePreserving_eval (fun _ : Fin C ↦ PQ₂) l)
    have h1_L2 := (memLp_quantizer_comp hQ₂ (hcMod_diff_m l) hdiff_l).2
    have hint_1 := h1_L2.integrable_norm_pow (by norm_num)
    have hmap1 :
        ∫ q : ΩStage × (Fin C → ΩQ₂), ‖Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2 ∂(PStage.prod PUCloud) =
        ∫ q : ΩStage × ΩQ₂, ‖Q₂ (cMod l q.1 - w₀) q.2‖ ^ 2 ∂(PStage.prod PQ₂) := by
      have h1 := integral_map hmp_u2.measurable.aemeasurable
        (hmp_u2.map_eq ▸ hint_1.aestronglyMeasurable)
        (f := fun q : ΩStage × ΩQ₂ ↦ ‖Q₂ (cMod l q.1 - w₀) q.2‖ ^ 2)
      rw [hmp_u2.map_eq] at h1
      dsimp only [Prod.map, id, Function.eval] at h1
      exact h1.symm
    rw [hmap1, integral_prod _ hint_1]
    have hint_R : Integrable (fun z ↦ (1 + q₂) * ‖cMod l z - w₀‖ ^ 2) PStage :=
      (hdiff_l.integrable_norm_pow (by norm_num)).const_mul _
    have hstep_q := integral_mono hint_1.integral_prod_left hint_R
      fun z ↦ (memLp_and_sq_norm_quantizer hQ₂ (cMod l z - w₀)).2
    rw [integral_const_mul] at hstep_q
    have hint_d2 : Integrable (fun z ↦ 2 * ‖cMod l z‖ ^ 2 + 2 * ‖w₀‖ ^ 2) PStage :=
      (((hcMod_L2 l).integrable_norm_pow (by norm_num)).const_mul 2).add (integrable_const _)
    have hstep_d := integral_mono (hdiff_l.integrable_norm_pow (by norm_num)) hint_d2 fun z ↦ by
      rw [sub_eq_add_neg]
      refine (sq_norm_add_le _ _).trans ?_
      rw [norm_neg]
    rw [integral_add (((hcMod_L2 l).integrable_norm_pow (by norm_num)).const_mul 2)
      (integrable_const _), integral_const_mul, integral_const] at hstep_d
    simp only [probReal_univ, smul_eq_mul, one_mul] at hstep_d
    have h1q2 : 0 ≤ 1 + q₂ := by positivity [hQ₂.1]
    exact hstep_q.trans (mul_le_mul_of_nonneg_left
      (hstep_d.trans (add_le_add (mul_le_mul_of_nonneg_left (hcMod_sq l) zero_le_two) le_rfl))
      h1q2)
  calc ∫ q, ‖w₀ + (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, (N l : ℝ) •
          Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2 ∂(PStage.prod PUCloud)
      ≤ 2 * ‖w₀‖ ^ 2 + 2 * (C : ℝ) * ∑ l : Fin C,
          (1 + q₂) * (2 * (A_c l + B_c l * ‖w₀‖ ^ 2) + 2 * ‖w₀‖ ^ 2) :=
        hm_r.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun l _ ↦ hq2_int l) (by positivity)))
    _ = A_r + B_r * ‖w₀‖ ^ 2 := by
        have hterm_eq : ∀ l : Fin C,
            (1 + q₂) * (2 * (A_c l + B_c l * ‖w₀‖ ^ 2) + 2 * ‖w₀‖ ^ 2) =
            (1 + q₂) * (2 * A_c l) + ((1 + q₂) * (2 * B_c l + 2)) * ‖w₀‖ ^ 2 := fun l ↦ by ring
        have hsum1 : ∑ l : Fin C, (1 + q₂) * (2 * A_c l) = (1 + q₂) * ∑ l : Fin C, (2 * A_c l) :=
          (Finset.mul_sum _ _ _).symm
        have hsum2 : ∑ l : Fin C, (1 + q₂) * (2 * B_c l + 2) =
            (1 + q₂) * ∑ l : Fin C, (2 * B_c l + 2) :=
          (Finset.mul_sum _ _ _).symm
        rw [Finset.sum_congr rfl fun l _ ↦ hterm_eq l, Finset.sum_add_distrib,
          ← Finset.sum_mul, hsum1, hsum2]
        dsimp only [A_r, B_r]
        ring

/-- Affine-in-`‖w₀‖^2` second-moment growth bound for `qhetFedRoundAt`. -/
theorem qhetFedRoundAt_sq_norm_growth {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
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
    (μ : ℝ) (τ γ : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ w₀ : EuclideanSpace ℝ (Fin d),
        ∫ ω : QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
          ‖qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω‖ ^ 2
          ∂(qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂) ≤ A + B * ‖w₀‖ ^ 2 := by
  obtain ⟨A_c, B_c, hAc, hBc, hcMod_sq⟩ :=
    qhetFedClusterModel_sq_norm_growth Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ
  let A_r : ℝ := 2 * (C : ℝ) * (1 + q₂) * ∑ l : Fin C, (2 * A_c l)
  let B_r : ℝ := 2 + 2 * (C : ℝ) * (1 + q₂) * ∑ l : Fin C, (2 * B_c l + 2)
  have hAr : 0 ≤ A_r := by
    have := hQ₂.1
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦ by have := hAc l; positivity)
  have hBr : 0 ≤ B_r := by
    have := hQ₂.1
    exact add_nonneg zero_le_two
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦ by have := hBc l; positivity))
  refine ⟨A_r, B_r, hAr, hBr, fun w₀ ↦ ?_⟩
  let PIntra := Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁
  let PBatch := Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
  let PUInter := Measure.pi fun l' : Fin C ↦ Measure.pi fun _ : Fin (N l') ↦ PQ₁
  let PUCloud := Measure.pi fun _ : Fin C ↦ PQ₂
  let PRound := qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂
  let wTau : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) → Fin C → EuclideanSpace ℝ (Fin d) :=
    fun ωIntra l ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
      (fun l' n i ↦ (ωIntra i).1 l' n) (fun l' n i ↦ (ωIntra i).2 l' n) l τ le_rfl
  let cMod : Fin C →
      ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) ×
        (∀ l' : Fin C, Fin (N l') → ΩQ₁) → EuclideanSpace ℝ (Fin d) :=
    fun l z ↦ wTau z.1.1 l + (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
      Q₁ (qhetFedLocalTraj (sg l n) μ γ (wTau z.1.1 l) (fun r ↦ z.1.2 r l n) γ le_rfl -
        wTau z.1.1 l) (z.2 l n)
  obtain ⟨hwAll_meas, hwAll_L2⟩ :=
    memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ w₀ τ le_rfl
  have hwTau_m : ∀ l : Fin C, StronglyMeasurable (fun ωIntra ↦ wTau ωIntra l) := fun l ↦
    (continuous_apply l).comp_stronglyMeasurable hwAll_meas
  have hwTau_L2 : ∀ l : Fin C, MemLp (fun ωIntra ↦ wTau ωIntra l) 2 PIntra := fun l ↦
    hwAll_L2.mono (hwTau_m l).aestronglyMeasurable
      (Eventually.of_forall fun ωIntra ↦ norm_le_pi_norm (wTau ωIntra) l)
  let eAll :=
    (@MeasurableEquiv.prodAssoc (Fin τ → IntraStepSpace C N Ωξ ΩQ₁)
      (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)
      ((∀ l' : Fin C, Fin (N l') → ΩQ₁) × (Fin C → ΩQ₂)) _ _ _).symm.trans
    (@MeasurableEquiv.prodAssoc
      ((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ))
      (∀ l' : Fin C, Fin (N l') → ΩQ₁) (Fin C → ΩQ₂) _ _ _).symm
  let PStage := (PIntra.prod PBatch).prod PUInter
  have hmpAll : MeasurePreserving eAll PRound (PStage.prod PUCloud) :=
    (measurePreserving_prodAssoc PIntra PBatch (PUInter.prod PUCloud)).symm.trans
      (measurePreserving_prodAssoc (PIntra.prod PBatch) PUInter PUCloud).symm
  have hmap_r :
      ∫ ω : QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
        ‖qhetFedRoundAt sg Q₁ Q₂ μ τ γ w₀ ω‖ ^ 2 ∂PRound =
      ∫ q : (((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) × (∀ l' : Fin C, Fin (N l') → ΩQ₁)) ×
        (Fin C → ΩQ₂),
        ‖w₀ + (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, (N l : ℝ) •
          Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2 ∂(PStage.prod PUCloud) := by
    have h1 := hmpAll.integral_comp'
      (g := fun q : (((Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ)) × (∀ l' : Fin C, Fin (N l') → ΩQ₁)) ×
        (Fin C → ΩQ₂) ↦
        ‖w₀ + (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, (N l : ℝ) •
          Q₂ (cMod l q.1 - w₀) (q.2 l)‖ ^ 2)
    refine Eq.trans ?_ h1
    congr 1
  rw [hmap_r]
  have hparts : ∀ l : Fin C, StronglyMeasurable (cMod l) ∧ MemLp (cMod l) 2 PStage := fun l ↦
    let h := memLp_clusterModel_parts PIntra Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ γ l
      (fun ωIntra ↦ wTau ωIntra l) (hwTau_m l) (hwTau_L2 l)
    ⟨h.1, h.2.1⟩
  exact qhetFedRound_prod_sq_le PStage PQ₂ Q₂ hQ₂ w₀ cMod
    (fun l ↦ (hparts l).1) (fun l ↦ (hparts l).2) (fun l ↦ hcMod_sq w₀ l)

/-- Prefix independence of `qhetFedIterFin` at step `k ≤ T`. -/
theorem qhetFedIterFin_indep {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ T : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : k ≤ T) (ω₁ ω₂ : QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂)
    (hprev : ∀ t : Fin T, t.1 < k → ω₁ t = ω₂ t) :
    qhetFedIterFin sg Q₁ Q₂ μ τ γ T w₀ ω₁ k hk =
      qhetFedIterFin sg Q₁ Q₂ μ τ γ T w₀ ω₂ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := ih (Nat.le_of_succ_le hk) fun t ht ↦ hprev t (Nat.lt_succ_of_lt ht)
    have hωk : ω₁ ⟨k, hk⟩ = ω₂ ⟨k, hk⟩ := hprev ⟨k, hk⟩ (Nat.lt_succ_self k)
    rw [qhetFedIterFin_succ, qhetFedIterFin_succ, h1, hωk]

/-- Strong measurability and `MemLp 2` regularity of the `k`-round `QHetFed` iterate
`qhetFedIterFin` on `qhetFedSeqMeasure N τ γ T Pξ PQ₁ PQ₂` for every `k ≤ T`. -/
theorem memLp_qhetFedIterFin {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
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
    (μ : ℝ) (τ γ T : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ k (hk : k ≤ T),
      StronglyMeasurable (fun ω : QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂ ↦
        qhetFedIterFin sg Q₁ Q₂ μ τ γ T w₀ ω k hk) ∧
      MemLp (fun ω : QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂ ↦
        qhetFedIterFin sg Q₁ Q₂ μ τ γ T w₀ ω k hk) 2
        (qhetFedSeqMeasure N τ γ T Pξ PQ₁ PQ₂) := by
  cases T with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp_rw [qhetFedIterFin_zero]
    exact ⟨stronglyMeasurable_const, memLp_const w₀⟩
  | succ m =>
    obtain ⟨A, B, hA, hB, hgrowth⟩ :=
      qhetFedRoundAt_sq_norm_growth Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ
    have hK_sm := qhetFedRoundAt_joint_sm Q₁ Q₂ (fun l n ↦ (hsg l n).2.1) hQ₁.2.1 hQ₂.2.1 μ τ γ
    have hK_int : ∀ w, Integrable
        (fun ω : QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
          ‖qhetFedRoundAt sg Q₁ Q₂ μ τ γ w ω‖ ^ 2)
        (qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂) := fun w ↦
      (memLp_qhetFedRoundAt Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ w).2.integrable_norm_pow
        (by norm_num)
    intro k hk
    induction k with
    | zero =>
      simp_rw [qhetFedIterFin_zero]
      exact ⟨stronglyMeasurable_const, memLp_const w₀⟩
    | succ k ih =>
      obtain ⟨ih_meas, ih_L2⟩ := ih (Nat.le_of_succ_le hk)
      let kFin : Fin (m + 1) := ⟨k, hk⟩
      have hindep : ∀ ω u,
          qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ (Function.update ω kFin u) k
            (Nat.le_of_succ_le hk) =
          qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω k (Nat.le_of_succ_le hk) := fun ω u ↦
        qhetFedIterFin_indep sg Q₁ Q₂ μ τ γ (m + 1) w₀ k (Nat.le_of_succ_le hk) _ _ fun t ht ↦
          Function.update_of_ne (Fin.ne_of_lt ht) u ω
      rw [qhetFedSeqMeasure_def N τ γ (m + 1) Pξ PQ₁ PQ₂]
      exact memLp_comp_fin_step kFin ih_meas ih_L2 hindep hK_sm hK_int hA hB hgrowth

/-- Any strongly measurable `MemLp 2` model random variable `W` has integrable `L`-smooth objective
excess `F (W ω) - FStar`. -/
theorem integrable_loss_sub_of_memLp_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {LF : ℝ}
    (hsmoothF : TauCeti.HasLipschitzGrad LF F gradF) (FStar : ℝ)
    {W : Ω → EuclideanSpace ℝ (Fin d)}
    (hW_meas : StronglyMeasurable W) (hW_L2 : MemLp W 2 P) :
    Integrable (fun ω ↦ F (W ω) - FStar) P := by
  have hnorm_int : Integrable (fun ω ↦ ‖W ω‖) P := (hW_L2.integrable one_le_two).norm
  have hsq_int : Integrable (fun ω ↦ ‖W ω‖ ^ 2) P := hW_L2.integrable_norm_pow (by norm_num)
  have hdom : Integrable (fun ω ↦ |F 0 - FStar| + ‖gradF 0‖ * ‖W ω‖ + LF / 2 * ‖W ω‖ ^ 2) P :=
    ((integrable_const _).add (hnorm_int.const_mul _)).add (hsq_int.const_mul _)
  refine hdom.mono'
    ((hsmoothF.continuous.comp_stronglyMeasurable hW_meas).sub
      stronglyMeasurable_const).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have h1 : |F (W ω) - F 0 - ⟪gradF 0, W ω⟫_ℝ| ≤ LF / 2 * ‖W ω‖ ^ 2 := by
    simpa using hsmoothF.abs_sub_sub_inner_le 0 (W ω)
  have h2 : |F (W ω) - FStar| ≤
      |F (W ω) - F 0 - ⟪gradF 0, W ω⟫_ℝ| + (|F 0 - FStar| + |⟪gradF 0, W ω⟫_ℝ|) := by
    have htri := abs_add_le (F (W ω) - F 0 - ⟪gradF 0, W ω⟫_ℝ) ((F 0 - FStar) + ⟪gradF 0, W ω⟫_ℝ)
    have htri2 := abs_add_le (F 0 - FStar) ⟪gradF 0, W ω⟫_ℝ
    have heq :
        F (W ω) - F 0 - ⟪gradF 0, W ω⟫_ℝ + ((F 0 - FStar) + ⟪gradF 0, W ω⟫_ℝ) =
        F (W ω) - FStar := by ring
    rw [heq] at htri
    linarith
  have hcs : |⟪gradF 0, W ω⟫_ℝ| ≤ ‖gradF 0‖ * ‖W ω‖ := abs_real_inner_le_norm (gradF 0) (W ω)
  rw [Real.norm_eq_abs]
  linarith

end MultiRoundRegularity

end Papers.arxiv_2403_01540
