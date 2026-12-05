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
import Papers.arxiv_2403_01540.QHetFedMartingale
import Papers.arxiv_2403_01540.QHetFedRoundExpectation
import Papers.arxiv_2403_01540.QHetFedStageVariance

/-!
# Tight Trajectory Drift Second-Moment Bounds for `QHetFed`

Establishes the tight second-moment trajectory drift bound
(`integral_qhetFedLocalTraj_sub_sq_tight`) and summed device-step parameter drift bound
(`sum_integral_qhetFedTraj_sub_sq`) for `QHetFed`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_01540

section OneRoundDriftSum
private lemma sum_fin_ite_lt_eq_prefix {k γ : ℕ} (hk : k ≤ γ) {E : Type*} [AddCommMonoid E]
    (f : (r : ℕ) → r ≤ γ → E) :
    (∑ j : Fin γ, if j.1 < k then f j.1 (Nat.le_of_lt j.isLt) else 0) =
    ∑ p : Fin k, f p.1 (lt_of_lt_of_le p.isLt hk).le := by
  have hfilt :
      (∑ j : Fin γ, if j.1 < k then f j.1 (Nat.le_of_lt j.isLt) else 0) =
      ∑ j ∈ (Finset.univ : Finset (Fin γ)).filter (fun j : Fin γ ↦ j.1 < k),
        f j.1 (Nat.le_of_lt j.isLt) := by
    rw [Finset.sum_filter]
  rw [hfilt]
  refine (Finset.sum_nbij (fun p : Fin k ↦ (⟨p.1, lt_of_lt_of_le p.isLt hk⟩ : Fin γ))
    ?_ ?_ ?_ ?_).symm
  · intro p _
    simp
  · intro a _ b _ hab
    exact Fin.ext (Fin.mk.inj hab)
  · intro j hj
    obtain ⟨_, hj_lt⟩ := Finset.mem_filter.mp hj
    exact ⟨⟨j.1, hj_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro p _
    rfl

private lemma memLp_and_zero_batch_martingale {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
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
    (kLoc : ℕ) (_hkLoc : kLoc ≤ γ) (b : ∀ l : Fin C, Fin (N l) → ℝ) :
    let ΩIntra := Fin τ → IntraStepSpace C N Ωξ ΩQ₁
    let PIntra : Measure ΩIntra := Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁
    let ΩStep := ∀ l' : Fin C, Fin (N l') → Ωξ
    let PStep : Measure ΩStep := Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
    let ΩBatch := Fin γ → ΩStep
    let PBatch : Measure ΩBatch := Measure.pi fun _ : Fin γ ↦ PStep
    let wTau : ΩIntra → Fin C → EuclideanSpace ℝ (Fin d) := fun ωIntra l ↦
      qhetFedIntraTraj sg Q₁ μ τ w₀
        (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n') l τ le_rfl
    let wLoc : (l : Fin C) → Fin (N l) → ΩIntra × ΩBatch → (r : ℕ) → r ≤ γ →
        EuclideanSpace ℝ (Fin d) :=
      fun l n z r hr ↦ qhetFedLocalTraj (sg l n) μ γ (wTau z.1 l) (fun p ↦ z.2 p l n) r hr
    let MLoc : ΩIntra × ΩBatch → EuclideanSpace ℝ (Fin d) := fun z ↦
      ∑ j : Fin γ, if j.1 < kLoc then
        ∑ l : Fin C, ∑ n : Fin (N l), b l n •
          (sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n) -
           g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)))
      else 0
    MemLp MLoc 2 (PIntra.prod PBatch) ∧
      ∀ ωIntra : ΩIntra, ∫ ωBatch : ΩBatch, MLoc (ωIntra, ωBatch) ∂PBatch = 0 := by
  intro ΩIntra PIntra ΩStep PStep ΩBatch PBatch wTau wLoc MLoc
  have hMLoc_L2 : MemLp MLoc 2 (PIntra.prod PBatch) := by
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
            norm_le_pi_norm (fun l' : Fin C ↦ wTau ωIntra l') l)
        obtain ⟨hloc_meas, hloc_L2⟩ := memLp_qhetFedLocalTraj_comp (Pξ l n) (hsg l n) (hg_lip l n)
          μ (m + 1) j.1 (Nat.le_of_lt j.isLt) hw_meas hw_L2
        have hmp_batch : MeasurePreserving (fun (b' : Fin (m + 1) → ΩStep) (p : Fin (m + 1)) ↦
            b' p l n) PBatch (Measure.pi fun _ : Fin (m + 1) ↦ Pξ l n) :=
          measurePreserving_pi (fun _ : Fin (m + 1) ↦ PStep)
            (fun _ : Fin (m + 1) ↦ Pξ l n) (fun _ ↦ measurePreserving_clusterDevEval N Pξ l n)
        have hmp_base := (MeasurePreserving.id PIntra).prod hmp_batch
        have hg_L2 := (memLp_grad_comp (hg_lip l n)
          (hloc_meas.comp_measurable hmp_base.measurable)
          (hloc_L2.comp_measurePreserving hmp_base)).2
        exact (hsg_L2.sub hg_L2).const_smul (b l n)
    · exact MemLp.zero
  have hMLoc_zero : ∀ ωIntra : ΩIntra, ∫ ωBatch : ΩBatch, MLoc (ωIntra, ωBatch) ∂PBatch = 0 := by
    intro ωIntra
    cases γ with
    | zero => simp [MLoc]
    | succ m =>
      have hterm : ∀ (j : Fin (m + 1)) (l : Fin C) (n : Fin (N l)),
          Integrable (fun ωBatch : ΩBatch ↦ b l n •
            (sg l n (wLoc l n (ωIntra, ωBatch) j.1 (Nat.le_of_lt j.isLt)) (ωBatch j l n) -
             g l n (wLoc l n (ωIntra, ωBatch) j.1 (Nat.le_of_lt j.isLt)))) PBatch ∧
          ∫ ωBatch : ΩBatch, b l n •
            (sg l n (wLoc l n (ωIntra, ωBatch) j.1 (Nat.le_of_lt j.isLt)) (ωBatch j l n) -
             g l n (wLoc l n (ωIntra, ωBatch) j.1 (Nat.le_of_lt j.isLt))) ∂PBatch = 0 := by
        intro j l n
        have hmp_batch : MeasurePreserving (fun (b' : Fin (m + 1) → ΩStep) (p : Fin (m + 1)) ↦
            b' p l n) PBatch (Measure.pi fun _ : Fin (m + 1) ↦ Pξ l n) :=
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
        refine ⟨hmp_batch.integrable_comp_of_integrable (hint_sub.smul (b l n)), ?_⟩
        have hae : AEStronglyMeasurable (fun ξLoc : Fin (m + 1) → Ωξ ↦
            sg l n (qhetFedLocalTraj (sg l n) μ (m + 1) (wTau ωIntra l) ξLoc j.1
              (Nat.le_of_lt j.isLt)) (ξLoc j) -
            g l n (qhetFedLocalTraj (sg l n) μ (m + 1) (wTau ωIntra l) ξLoc j.1
              (Nat.le_of_lt j.isLt)))
            (Measure.map (fun (b' : Fin (m + 1) → ΩStep) (p : Fin (m + 1)) ↦ b' p l n)
              PBatch) := by
          rw [hmp_batch.map_eq]
          exact (hsg_1.1.sub hg_1.1).aestronglyMeasurable
        have hmap := integral_map hmp_batch.measurable.aemeasurable hae
        rw [hmp_batch.map_eq] at hmap
        rw [integral_smul]
        change b l n • ∫ b' : Fin (m + 1) → ΩStep, (fun ξLoc : Fin (m + 1) → Ωξ ↦
          sg l n (qhetFedLocalTraj (sg l n) μ (m + 1) (wTau ωIntra l) ξLoc j.1
            (Nat.le_of_lt j.isLt)) (ξLoc j) -
          g l n (qhetFedLocalTraj (sg l n) μ (m + 1) (wTau ωIntra l) ξLoc j.1
            (Nat.le_of_lt j.isLt))) (fun p ↦ b' p l n) ∂PBatch = 0
        rw [← hmap]
        have hstep0 := integral_comp_fin_step j hX_indep
          (hsg_1.2.integrable one_le_two) (hsg l n).2.2.2.2.1
        rw [integral_sub (hsg_1.2.integrable one_le_two) (hg_1.2.integrable one_le_two),
          hstep0, sub_self, smul_zero]
      have hint_j : ∀ j : Fin (m + 1), Integrable (fun ωBatch : ΩBatch ↦
          if j.1 < kLoc then
            ∑ l : Fin C, ∑ n : Fin (N l), b l n •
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
  exact ⟨hMLoc_L2, hMLoc_zero⟩

/-- Tight second moment of the local parameter drift `w_{n,τ,k,t}^l - w_t` for `k ≤ γ`, obtained
via a single Young split between stochastic gradient drift and orthogonal martingale noise. -/
theorem integral_qhetFedLocalTraj_sub_sq_tight {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
    (hN : ∀ l : Fin C, 0 < N l)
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
    (l₀ : Fin C) (n₀ : Fin (N l₀)) (k : ℕ) (hk : k ≤ γ) :
    ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
      ‖qhetFedLocalTraj (sg l₀ n₀) μ γ
        (qhetFedIntraTraj sg Q₁ μ τ w₀
          (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n') l₀ τ le_rfl)
        (fun p ↦ z.2 p l₀ n₀) k hk - w₀‖ ^ 2
      ∂((Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
          (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n')) ≤
    2 * μ ^ 2 * (((τ : ℝ) + (k : ℝ)) / (N l₀ : ℝ) + q₁ / (N l₀ : ℝ) ^ 2) *
      (∑ i : Fin τ, ∑ n : Fin (N l₀),
        ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
          ‖g l₀ n (qhetFedIntraTraj sg Q₁ μ τ w₀
            (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
            l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
          ∂(Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁)) +
    2 * μ ^ 2 * ((τ : ℝ) + (k : ℝ)) * (∑ j : Fin γ, if j.1 < k then
      ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
        ‖g l₀ n₀ (qhetFedLocalTraj (sg l₀ n₀) μ γ
          (qhetFedIntraTraj sg Q₁ μ τ w₀
            (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n') l₀ τ le_rfl)
          (fun p ↦ z.2 p l₀ n₀) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
        ∂((Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
            (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'))
      else 0) +
    2 * μ ^ 2 * ((τ : ℝ) * (1 + q₁) / (N l₀ : ℝ) + (k : ℝ)) * varBound := by
  let ΩIntra := Fin τ → IntraStepSpace C N Ωξ ΩQ₁
  let PIntra : Measure ΩIntra := Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁
  let ΩStep := ∀ l' : Fin C, Fin (N l') → Ωξ
  let PStep : Measure ΩStep := Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
  let ΩBatch := Fin γ → ΩStep
  let PBatch : Measure ΩBatch := Measure.pi fun _ : Fin γ ↦ PStep
  let PBase := PIntra.prod PBatch
  let wIntra : ΩIntra → (l : Fin C) → (r : ℕ) → r ≤ τ → EuclideanSpace ℝ (Fin d) :=
    fun ωIntra l r hr ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
      (fun l' n' s ↦ (ωIntra s).1 l' n') (fun l' n' s ↦ (ωIntra s).2 l' n') l r hr
  let wTau : ΩIntra → Fin C → EuclideanSpace ℝ (Fin d) := fun ωIntra l ↦ wIntra ωIntra l τ le_rfl
  let wLoc : (l : Fin C) → Fin (N l) → ΩIntra × ΩBatch → (r : ℕ) → r ≤ γ →
      EuclideanSpace ℝ (Fin d) :=
    fun l n z r hr ↦ qhetFedLocalTraj (sg l n) μ γ (wTau z.1 l) (fun p ↦ z.2 p l n) r hr
  let a : ∀ l : Fin C, Fin (N l) → ℝ := fun l _ ↦ if l = l₀ then (N l₀ : ℝ)⁻¹ else 0
  let b : ∀ l : Fin C, Fin (N l) → ℝ :=
    fun l n ↦ if hl : l = l₀ then if (hl ▸ n) = n₀ then 1 else 0 else 0
  let MIntra : ΩIntra → EuclideanSpace ℝ (Fin d) := fun ωIntra ↦
    ∑ i : Fin τ, if i.1 < τ then
      ∑ l : Fin C, ∑ n : Fin (N l), a l n •
        (Q₁ (sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))
          ((ωIntra i).1 l n)) ((ωIntra i).2 l n) -
         g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt)))
    else 0
  let MLoc : ΩIntra × ΩBatch → EuclideanSpace ℝ (Fin d) := fun z ↦
    ∑ j : Fin γ, if j.1 < k then
      ∑ l : Fin C, ∑ n : Fin (N l), b l n •
        (sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n) -
         g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)))
    else 0
  let D : ΩIntra × ΩBatch → EuclideanSpace ℝ (Fin d) := fun z ↦
    (∑ i : Fin τ, (N l₀ : ℝ)⁻¹ •
      ∑ n : Fin (N l₀), g l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt))) +
    (∑ j : Fin γ, if j.1 < k then
      g l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt))
     else 0)
  have hDiff_eq : ∀ z : ΩIntra × ΩBatch,
      wLoc l₀ n₀ z k hk - w₀ = -(μ • (D z + (MIntra z.1 + MLoc z))) := by
    intro z
    have h1 : wLoc l₀ n₀ z k hk - wTau z.1 l₀ =
        -(μ • ∑ j : Fin γ, if j.1 < k then
          sg l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l₀ n₀) else 0) := by
      change qhetFedLocalTraj (sg l₀ n₀) μ γ (wTau z.1 l₀) (fun p ↦ z.2 p l₀ n₀) k hk -
        wTau z.1 l₀ = _
      rw [qhetFedLocalTraj_eq_sub (sg l₀ n₀) μ γ (wTau z.1 l₀) (fun p ↦ z.2 p l₀ n₀) k hk,
        sub_sub_cancel_left]
    have h2 : wTau z.1 l₀ - w₀ =
        -(μ • (N l₀ : ℝ)⁻¹ • ∑ i : Fin τ, ∑ n : Fin (N l₀),
          Q₁ (sg l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt))
            ((z.1 i).1 l₀ n)) ((z.1 i).2 l₀ n)) :=
      qhetFedIntraTraj_tau_sub sg Q₁ μ τ w₀
        (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n') l₀
    have hMI_eq : MIntra z.1 =
        ((N l₀ : ℝ)⁻¹ • ∑ i : Fin τ, ∑ n : Fin (N l₀),
          Q₁ (sg l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt))
            ((z.1 i).1 l₀ n)) ((z.1 i).2 l₀ n)) -
        (∑ i : Fin τ, (N l₀ : ℝ)⁻¹ •
          ∑ n : Fin (N l₀), g l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt))) := by
      dsimp only [MIntra, a]
      simp only [Fin.isLt, ↓reduceIte]
      have hcluster : ∀ i : Fin τ,
          (∑ l : Fin C, ∑ n : Fin (N l),
            (if l = l₀ then (N l₀ : ℝ)⁻¹ else 0) •
              (Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
                ((z.1 i).1 l n)) ((z.1 i).2 l n) -
               g l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt)))) =
          (N l₀ : ℝ)⁻¹ • ∑ n : Fin (N l₀),
            (Q₁ (sg l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt))
              ((z.1 i).1 l₀ n)) ((z.1 i).2 l₀ n) -
             g l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt))) := by
        intro i
        have hinner : ∀ l : Fin C,
            (∑ n : Fin (N l),
              (if l = l₀ then (N l₀ : ℝ)⁻¹ else 0) •
                (Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
                  ((z.1 i).1 l n)) ((z.1 i).2 l n) -
                 g l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt)))) =
            if l = l₀ then
              (N l₀ : ℝ)⁻¹ • ∑ n : Fin (N l₀),
                (Q₁ (sg l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt))
                  ((z.1 i).1 l₀ n)) ((z.1 i).2 l₀ n) -
                 g l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt)))
            else 0 := by
          intro l
          split_ifs with hl
          · subst hl
            rw [← Finset.smul_sum]
          · simp
        simp_rw [hinner]
        simp
      simp_rw [hcluster, Finset.sum_sub_distrib, smul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      conv_lhs => rw [← Finset.smul_sum]
    have hML_eq : MLoc z =
        (∑ j : Fin γ, if j.1 < k then
          sg l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l₀ n₀) else 0) -
        (∑ j : Fin γ, if j.1 < k then
          g l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt)) else 0) := by
      dsimp only [MLoc, b]
      have hterm : ∀ j : Fin γ,
          (if j.1 < k then ∑ l : Fin C, ∑ n : Fin (N l),
            (if hl : l = l₀ then if (hl ▸ n) = n₀ then (1 : ℝ) else 0 else 0) •
              (sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n) -
               g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)))
           else 0) =
          (if j.1 < k then
            sg l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l₀ n₀) else 0) -
          (if j.1 < k then
            g l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt)) else 0) := by
        intro j
        split_ifs
        · have hinner : ∀ l : Fin C,
              (∑ n : Fin (N l),
                (if hl : l = l₀ then if (hl ▸ n) = n₀ then (1 : ℝ) else 0 else 0) •
                  (sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n) -
                   g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)))) =
              if l = l₀ then
                (sg l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l₀ n₀) -
                 g l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt)))
              else 0 := by
            intro l
            split_ifs with hl
            · subst hl
              simp
            · simp
          simp_rw [hinner]
          simp
        · simp
      simp_rw [hterm, Finset.sum_sub_distrib]
    have hsplit : wLoc l₀ n₀ z k hk - w₀ =
        (wLoc l₀ n₀ z k hk - wTau z.1 l₀) + (wTau z.1 l₀ - w₀) := (sub_add_sub_cancel _ _ _).symm
    let SIntra := (N l₀ : ℝ)⁻¹ • ∑ i : Fin τ, ∑ n : Fin (N l₀),
      Q₁ (sg l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt))
        ((z.1 i).1 l₀ n)) ((z.1 i).2 l₀ n)
    let DIntra := ∑ i : Fin τ, (N l₀ : ℝ)⁻¹ •
      ∑ n : Fin (N l₀), g l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt))
    let SLoc := ∑ j : Fin γ, if j.1 < k then
      sg l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l₀ n₀) else 0
    let DLoc := ∑ j : Fin γ, if j.1 < k then
      g l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt)) else 0
    have h1' : wLoc l₀ n₀ z k hk - wTau z.1 l₀ = -(μ • SLoc) := h1
    have h2' : wTau z.1 l₀ - w₀ = -(μ • SIntra) := h2
    have hMI' : MIntra z.1 = SIntra - DIntra := hMI_eq
    have hML' : MLoc z = SLoc - DLoc := hML_eq
    have hD' : D z = DIntra + DLoc := rfl
    rw [hsplit, h1', h2', hMI', hML', hD', ← neg_add, ← smul_add]
    congr 2
    abel
  obtain ⟨hMIntra_L2, hMIntra_le⟩ := integral_intra_martingale_sq Pξ PQ₁ Q₁ hsg hQ₁ hg_lip
    μ τ w₀ τ le_rfl a
  obtain ⟨hMLoc_L2, hMLoc_zero⟩ := memLp_and_zero_batch_martingale Pξ PQ₁ Q₁ hsg hQ₁ hg_lip
    μ τ γ w₀ k hk b
  have hMLoc_le : ∫ z : ΩIntra × ΩBatch, ‖MLoc z‖ ^ 2 ∂PBase ≤ (k : ℝ) * varBound := by
    have hint_sq : Integrable (fun z : ΩIntra × ΩBatch ↦ ‖MLoc z‖ ^ 2) PBase :=
      hMLoc_L2.integrable_norm_pow (by norm_num)
    rw [integral_prod _ hint_sq]
    have hinner : ∀ ωIntra : ΩIntra,
        ∫ ωBatch : ΩBatch, ‖MLoc (ωIntra, ωBatch)‖ ^ 2 ∂PBatch ≤ (k : ℝ) * varBound := by
      intro ωIntra
      have hb := integral_batch_martingale_sq Pξ hsg hg_lip μ γ (wTau ωIntra) k hk b
      have hb_eq : (∑ l : Fin C, ∑ n : Fin (N l), (b l n) ^ 2 * ((k : ℝ) * varBound)) =
          (k : ℝ) * varBound := by
        have h1 : ∀ l : Fin C,
            (∑ n : Fin (N l), (b l n) ^ 2 * ((k : ℝ) * varBound)) =
            if l = l₀ then (k : ℝ) * varBound else 0 := by
          intro l
          dsimp only [b]
          split_ifs with hl
          · subst hl
            simp
          · simp
        simp_rw [h1]
        simp
      exact hb.trans_eq hb_eq
    calc ∫ ωIntra : ΩIntra, ∫ ωBatch : ΩBatch, ‖MLoc (ωIntra, ωBatch)‖ ^ 2 ∂PBatch ∂PIntra
        ≤ ∫ _ωIntra : ΩIntra, (k : ℝ) * varBound ∂PIntra :=
          integral_mono hint_sq.integral_prod_left (integrable_const _) hinner
      _ = (k : ℝ) * varBound := by
          rw [integral_const]
          simp only [probReal_univ, smul_eq_mul, one_mul]
  have hM_le :
      ∫ z : ΩIntra × ΩBatch, ‖MIntra z.1 + MLoc z‖ ^ 2 ∂PBase ≤
      (q₁ / (N l₀ : ℝ) ^ 2) * (∑ i : Fin τ, ∑ n : Fin (N l₀),
        ∫ ωIntra : ΩIntra,
          ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
      ((τ : ℝ) * (1 + q₁) / (N l₀ : ℝ) + (k : ℝ)) * varBound := by
    rw [integral_prod_add_norm_sq hMIntra_L2 hMLoc_L2 hMLoc_zero]
    have hNl0_ne : (N l₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN l₀).ne'
    have hMIntra_eq :
        (∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 *
          (q₁ * (∑ i : Fin τ, if i.1 < τ then
            ∫ ωIntra : ΩIntra,
              ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
           else 0) +
           (τ : ℝ) * (1 + q₁) * varBound)) =
        (q₁ / (N l₀ : ℝ) ^ 2) * (∑ i : Fin τ, ∑ n : Fin (N l₀),
          ∫ ωIntra : ΩIntra,
            ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
        ((τ : ℝ) * (1 + q₁) / (N l₀ : ℝ)) * varBound := by
      simp only [Fin.isLt, ↓reduceIte]
      have h1 : ∀ l : Fin C,
          (∑ n : Fin (N l), (a l n) ^ 2 *
            (q₁ * (∑ i : Fin τ,
              ∫ ωIntra : ΩIntra,
                ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
             (τ : ℝ) * (1 + q₁) * varBound)) =
          if l = l₀ then
            (q₁ / (N l₀ : ℝ) ^ 2) * (∑ i : Fin τ, ∑ n : Fin (N l₀),
              ∫ ωIntra : ΩIntra,
                ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
            ((τ : ℝ) * (1 + q₁) / (N l₀ : ℝ)) * varBound
          else 0 := by
        intro l
        dsimp only [a]
        split_ifs with hl
        · subst hl
          have hdist : ∀ n : Fin (N l),
              ((N l : ℝ)⁻¹) ^ 2 *
                (q₁ * (∑ i : Fin τ,
                  ∫ ωIntra : ΩIntra,
                    ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
                 (τ : ℝ) * (1 + q₁) * varBound) =
              (((N l : ℝ)⁻¹) ^ 2 * q₁) * (∑ i : Fin τ,
                ∫ ωIntra : ΩIntra,
                  ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
              ((N l : ℝ)⁻¹) ^ 2 * ((τ : ℝ) * (1 + q₁) * varBound) := fun n ↦ by ring
          simp_rw [hdist, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun (n : Fin (N l)) (i : Fin τ) ↦ ∫ ωIntra : ΩIntra,
              ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra)]
          have hcard :
              ((N l : ℝ)⁻¹) ^ 2 * ((τ : ℝ) * (1 + q₁) * ∑ _n : Fin (N l), varBound) =
              ((τ : ℝ) * (1 + q₁) / (N l : ℝ)) * varBound := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNl0_ne]
          rw [hcard]
          ring
        · simp
      simp_rw [h1]
      simp
    exact (add_le_add (hMIntra_le.trans_eq hMIntra_eq) hMLoc_le).trans_eq (by ring)
  obtain ⟨hwAll_meas, hwAll_L2⟩ :=
    memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ w₀ τ le_rfl
  have hwTau_meas : StronglyMeasurable (fun ωIntra ↦ wTau ωIntra l₀) :=
    (continuous_apply l₀).comp_stronglyMeasurable hwAll_meas
  have hwTau_L2 : MemLp (fun ωIntra ↦ wTau ωIntra l₀) 2 PIntra :=
    hwAll_L2.mono hwTau_meas.aestronglyMeasurable (Eventually.of_forall fun ωIntra ↦
      norm_le_pi_norm (fun l' : Fin C ↦ wTau ωIntra l') l₀)
  have hmp_batch : MeasurePreserving
      (fun (b' : Fin γ → ΩStep) (p : Fin γ) ↦ b' p l₀ n₀)
      PBatch (Measure.pi fun _ : Fin γ ↦ Pξ l₀ n₀) :=
    measurePreserving_pi
      (fun _ : Fin γ ↦ PStep) (fun _ : Fin γ ↦ Pξ l₀ n₀)
      (fun _ ↦ measurePreserving_clusterDevEval N Pξ l₀ n₀)
  have hmp_base := (MeasurePreserving.id PIntra).prod hmp_batch
  have hgIntra_L2 : ∀ (i : Fin τ) (n : Fin (N l₀)),
      MemLp (fun ωIntra : ΩIntra ↦
        g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))) 2 PIntra := by
    intro i n
    obtain ⟨hAll_m, hAll_2⟩ :=
      memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ w₀ i.1 (Nat.le_of_lt i.isLt)
    have hm := (continuous_apply l₀).comp_stronglyMeasurable hAll_m
    have h2 := hAll_2.mono hm.aestronglyMeasurable (Eventually.of_forall fun ωIntra ↦
      norm_le_pi_norm (fun l' : Fin C ↦ wIntra ωIntra l' i.1 (Nat.le_of_lt i.isLt)) l₀)
    exact (memLp_grad_comp (hg_lip l₀ n) hm h2).2
  have hgLoc_L2 : ∀ j : Fin γ,
      MemLp (fun z : ΩIntra × ΩBatch ↦
        g l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt))) 2 PBase := by
    intro j
    obtain ⟨hl_m, hl_2⟩ := memLp_qhetFedLocalTraj_comp (Pξ l₀ n₀) (hsg l₀ n₀) (hg_lip l₀ n₀)
      μ γ j.1 (Nat.le_of_lt j.isLt) hwTau_meas hwTau_L2
    exact (memLp_grad_comp (hg_lip l₀ n₀) (hl_m.comp_measurable hmp_base.measurable)
      (hl_2.comp_measurePreserving hmp_base)).2
  have hD_L2 : MemLp D 2 PBase := by
    refine (memLp_sum_fun (by norm_num) Finset.univ fun i _ ↦ ?_).add
      (memLp_sum_fun (by norm_num) Finset.univ fun j _ ↦ ?_)
    · exact (memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦
        (hgIntra_L2 i n).comp_fst PBatch).const_smul (N l₀ : ℝ)⁻¹
    · split_ifs
      · exact hgLoc_L2 j
      · exact MemLp.zero
  have hD_le :
      ∫ z : ΩIntra × ΩBatch, ‖D z‖ ^ 2 ∂PBase ≤
      (((τ : ℝ) + (k : ℝ)) / (N l₀ : ℝ)) * (∑ i : Fin τ, ∑ n : Fin (N l₀),
        ∫ ωIntra : ΩIntra,
          ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
      ((τ : ℝ) + (k : ℝ)) * (∑ j : Fin γ, if j.1 < k then
        ∫ z : ΩIntra × ΩBatch, ‖g l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase
       else 0) := by
    have hpt : ∀ z : ΩIntra × ΩBatch,
        ‖D z‖ ^ 2 ≤
        ((τ : ℝ) + (k : ℝ)) *
          ((∑ i : Fin τ, (N l₀ : ℝ)⁻¹ * ∑ n : Fin (N l₀),
            ‖g l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2) +
           (∑ j : Fin γ, if j.1 < k then
            ‖g l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 else 0)) := by
      intro z
      let u : Fin τ → EuclideanSpace ℝ (Fin d) := fun i ↦
        (N l₀ : ℝ)⁻¹ • ∑ n : Fin (N l₀), g l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt))
      let w : Fin k → EuclideanSpace ℝ (Fin d) := fun p ↦
        g l₀ n₀ (wLoc l₀ n₀ z p.1 (lt_of_lt_of_le p.isLt hk).le)
      have hDz_eq : D z = (∑ i : Fin τ, u i) + (∑ p : Fin k, w p) := by
        dsimp only [D, u, w]
        rw [sum_fin_ite_lt_eq_prefix hk
          (fun r hr ↦ g l₀ n₀ (wLoc l₀ n₀ z r hr))]
      rw [hDz_eq]
      have hcs1 := sq_norm_sum_add_sum_le u w
      have hcs_u :
          (∑ i : Fin τ, ‖u i‖ ^ 2) ≤
          ∑ i : Fin τ, (N l₀ : ℝ)⁻¹ * ∑ n : Fin (N l₀),
            ‖g l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        dsimp only [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_pow]
        have hcs2 := sq_norm_fintype_sum_le
          (fun n : Fin (N l₀) ↦ g l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt)))
        rw [Fintype.card_fin] at hcs2
        have hNl0_ne : (N l₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN l₀).ne'
        calc ((N l₀ : ℝ)⁻¹) ^ 2 *
              ‖∑ n : Fin (N l₀), g l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
            ≤ ((N l₀ : ℝ)⁻¹) ^ 2 * ((N l₀ : ℝ) *
                ∑ n : Fin (N l₀),
                  ‖g l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
          _ = (N l₀ : ℝ)⁻¹ *
                ∑ n : Fin (N l₀),
                  ‖g l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 := by
              field_simp [hNl0_ne]
      have hcs_w :
          (∑ p : Fin k, ‖w p‖ ^ 2) =
          ∑ j : Fin γ, if j.1 < k then
            ‖g l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 else 0 := by
        dsimp only [w]
        exact (sum_fin_ite_lt_eq_prefix hk
          (fun r hr ↦ ‖g l₀ n₀ (wLoc l₀ n₀ z r hr)‖ ^ 2)).symm
      rw [hcs_w] at hcs1
      exact hcs1.trans (mul_le_mul_of_nonneg_left (add_le_add hcs_u le_rfl) (by positivity))
    have hint_R : Integrable (fun z : ΩIntra × ΩBatch ↦
        ((τ : ℝ) + (k : ℝ)) *
          ((∑ i : Fin τ, (N l₀ : ℝ)⁻¹ * ∑ n : Fin (N l₀),
            ‖g l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2) +
           (∑ j : Fin γ, if j.1 < k then
            ‖g l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 else 0))) PBase := by
      refine Integrable.const_mul (Integrable.add ?_ ?_) _
      · exact integrable_finsetSum Finset.univ fun i _ ↦
          (integrable_finsetSum Finset.univ fun n _ ↦
            ((hgIntra_L2 i n).comp_fst PBatch).integrable_norm_pow (by norm_num)).const_mul _
      · refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
        split_ifs
        · exact (hgLoc_L2 j).integrable_norm_pow (by norm_num)
        · exact integrable_zero _ _ _
    have hm := integral_mono (hD_L2.integrable_norm_pow (by norm_num)) hint_R hpt
    refine hm.trans_eq ?_
    rw [integral_const_mul, integral_add
      (integrable_finsetSum Finset.univ fun i _ ↦
        (integrable_finsetSum Finset.univ fun n _ ↦
          ((hgIntra_L2 i n).comp_fst PBatch).integrable_norm_pow (by norm_num)).const_mul _)
      (integrable_finsetSum Finset.univ fun j _ ↦ by
        split_ifs
        · exact (hgLoc_L2 j).integrable_norm_pow (by norm_num)
        · exact integrable_zero _ _ _)]
    have hS1 :
        (∫ z : ΩIntra × ΩBatch, ∑ i : Fin τ, (N l₀ : ℝ)⁻¹ * ∑ n : Fin (N l₀),
          ‖g l₀ n (wIntra z.1 l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PBase) =
        (N l₀ : ℝ)⁻¹ * ∑ i : Fin τ, ∑ n : Fin (N l₀),
          ∫ ωIntra : ΩIntra,
            ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra := by
      rw [integral_finsetSum Finset.univ fun i _ ↦
        (integrable_finsetSum Finset.univ fun n _ ↦
          ((hgIntra_L2 i n).comp_fst PBatch).integrable_norm_pow (by norm_num)).const_mul _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, integral_finsetSum Finset.univ fun n _ ↦
        ((hgIntra_L2 i n).comp_fst PBatch).integrable_norm_pow (by norm_num)]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [PBase]
      rw [integral_fun_fst
        (fun ωIntra : ΩIntra ↦ ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2)]
      simp only [PBatch, probReal_univ, one_smul]
    have hS2 :
        (∫ z : ΩIntra × ΩBatch, ∑ j : Fin γ, if j.1 < k then
          ‖g l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 else 0 ∂PBase) =
        ∑ j : Fin γ, if j.1 < k then
          ∫ z : ΩIntra × ΩBatch,
            ‖g l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase
        else 0 := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ by
        split_ifs
        · exact (hgLoc_L2 j).integrable_norm_pow (by norm_num)
        · exact integrable_zero _ _ _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hS1, hS2]
    ring
  have hM_L2 : MemLp (fun z : ΩIntra × ΩBatch ↦ MIntra z.1 + MLoc z) 2 PBase :=
    (hMIntra_L2.comp_fst PBatch).add hMLoc_L2
  have hnorm_eq :
      (fun z : ΩIntra × ΩBatch ↦ ‖wLoc l₀ n₀ z k hk - w₀‖ ^ 2) =
      fun z : ΩIntra × ΩBatch ↦ μ ^ 2 * ‖D z + (MIntra z.1 + MLoc z)‖ ^ 2 := by
    funext z
    rw [hDiff_eq z, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hmono :
      ∫ z : ΩIntra × ΩBatch, ‖D z + (MIntra z.1 + MLoc z)‖ ^ 2 ∂PBase ≤
      2 * ∫ z : ΩIntra × ΩBatch, ‖D z‖ ^ 2 ∂PBase +
      2 * ∫ z : ΩIntra × ΩBatch, ‖MIntra z.1 + MLoc z‖ ^ 2 ∂PBase := by
    have hm := integral_mono ((hD_L2.add hM_L2).integrable_norm_pow (by norm_num))
      (((hD_L2.integrable_norm_pow (by norm_num)).const_mul 2).add
        ((hM_L2.integrable_norm_pow (by norm_num)).const_mul 2)) fun z ↦
      sq_norm_add_le (D z) (MIntra z.1 + MLoc z)
    refine hm.trans_eq ?_
    change ∫ z : ΩIntra × ΩBatch, (2 * ‖D z‖ ^ 2 + 2 * ‖MIntra z.1 + MLoc z‖ ^ 2) ∂PBase = _
    rw [integral_add ((hD_L2.integrable_norm_pow (by norm_num)).const_mul 2)
      ((hM_L2.integrable_norm_pow (by norm_num)).const_mul 2),
      integral_const_mul, integral_const_mul]
  change ∫ z : ΩIntra × ΩBatch, ‖wLoc l₀ n₀ z k hk - w₀‖ ^ 2 ∂PBase ≤ _
  rw [hnorm_eq, integral_const_mul]
  have hcomb := (mul_le_mul_of_nonneg_left
    (hmono.trans (add_le_add (mul_le_mul_of_nonneg_left hD_le (by norm_num))
      (mul_le_mul_of_nonneg_left hM_le (by norm_num)))) (sq_nonneg μ))
  exact hcomb.trans_eq (by ring)

/-- Summed parameter drift second moment across all clusters, devices, and steps `(i < τ, j < γ)`
for one round of `QHetFed`. -/
theorem sum_integral_qhetFedTraj_sub_sq {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
    (hN : ∀ l : Fin C, 0 < N l)
    {sg : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁) (hq₁ : 0 ≤ q₁)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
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
    (∑ l : Fin C, ∑ n : Fin (N l),
      ((∑ i : Fin τ, ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
        ‖wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt) - w₀‖ ^ 2 ∂PIntra) +
       (∑ j : Fin γ, ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
        ‖wLoc l n z j.1 (Nat.le_of_lt j.isLt) - w₀‖ ^ 2 ∂PBase))) ≤
    μ ^ 2 * ((τ : ℝ) * ((τ : ℝ) - 1) + 2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1) +
        2 * q₁ * ((τ : ℝ) + (γ : ℝ)) * maxInvClusterSize N) *
      (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ,
        ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
          ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
    μ ^ 2 * (2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1)) *
      (∑ l : Fin C, ∑ n : Fin (N l), ∑ j : Fin γ,
        ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
            (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase) +
    μ ^ 2 * ((C : ℝ) * (1 + q₁) * (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) +
        (totalDevices N : ℝ) * ((γ : ℝ) * ((γ : ℝ) - 1))) * varBound := by
  intro PIntra PBatch PBase wIntra wLoc
  have hNl_ne : ∀ l : Fin C, (N l : ℝ) ≠ 0 := fun l ↦ Nat.cast_ne_zero.mpr (hN l).ne'
  have hIntra_cluster : ∀ l : Fin C,
      (∑ _n : Fin (N l), ∑ i : Fin τ,
        ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
          ‖wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt) - w₀‖ ^ 2 ∂PIntra) ≤
      μ ^ 2 * ((τ : ℝ) * ((τ : ℝ) - 1) + 2 * q₁ * (τ : ℝ) * maxInvClusterSize N) *
        (∑ n : Fin (N l), ∑ i : Fin τ,
          ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
      μ ^ 2 * ((1 + q₁) * ((τ : ℝ) * ((τ : ℝ) - 1))) * varBound := by
    intro l
    let GIntra : Fin τ → ℝ := fun r ↦ ∑ m : Fin (N l),
      ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
        ‖g l m (wIntra ωIntra l r.1 (Nat.le_of_lt r.isLt))‖ ^ 2 ∂PIntra
    have hGIntra_nn : ∀ r : Fin τ, 0 ≤ GIntra r := fun r ↦
      Finset.sum_nonneg fun m _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hstep_i : ∀ i : Fin τ,
        ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
          ‖wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt) - w₀‖ ^ 2 ∂PIntra ≤
        2 * μ ^ 2 * ((i : ℝ) / (N l : ℝ) + q₁ / (N l : ℝ) ^ 2) *
          (∑ r : Fin τ, if r.1 < i.1 then GIntra r else 0) +
        2 * μ ^ 2 * (1 + q₁) * ((i : ℝ) / (N l : ℝ)) * varBound := fun i ↦
      integral_qhetFedIntraTraj_sub_sq Pξ PQ₁ hN Q₁ hsg hQ₁ hg_lip μ τ w₀ l i.1
        (Nat.le_of_lt i.isLt)
    have hsum_n :
        (∑ _n : Fin (N l), ∑ i : Fin τ,
          ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt) - w₀‖ ^ 2 ∂PIntra) =
        (N l : ℝ) * ∑ i : Fin τ,
          ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt) - w₀‖ ^ 2 ∂PIntra := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_n]
    have hsum_i := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun (i : Fin τ) _ ↦ hstep_i i)
      (Nat.cast_nonneg (N l))
    have hlin_expand :
        (N l : ℝ) * ∑ i : Fin τ,
          (2 * μ ^ 2 * ((i : ℝ) / (N l : ℝ) + q₁ / (N l : ℝ) ^ 2) *
            (∑ r : Fin τ, if r.1 < i.1 then GIntra r else 0) +
           2 * μ ^ 2 * (1 + q₁) * ((i : ℝ) / (N l : ℝ)) * varBound) =
        2 * μ ^ 2 * (∑ i : Fin τ, (i : ℝ) * ∑ r : Fin τ, if r.1 < i.1 then GIntra r else 0) +
        2 * μ ^ 2 * (q₁ * (N l : ℝ)⁻¹) *
          (∑ i : Fin τ, ∑ r : Fin τ, if r.1 < i.1 then GIntra r else 0) +
        2 * μ ^ 2 * (1 + q₁) * (∑ i : Fin τ, (i : ℝ)) * varBound := by
      rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · have hsplit :
            (∑ i : Fin τ, (N l : ℝ) * (2 * μ ^ 2 * ((i : ℝ) / (N l : ℝ) + q₁ / (N l : ℝ) ^ 2) *
              (∑ r : Fin τ, if r.1 < i.1 then GIntra r else 0))) =
            (∑ i : Fin τ, 2 * μ ^ 2 * ((i : ℝ) *
              (∑ r : Fin τ, if r.1 < i.1 then GIntra r else 0))) +
            (∑ i : Fin τ, (2 * μ ^ 2 * (q₁ * (N l : ℝ)⁻¹)) *
              (∑ r : Fin τ, if r.1 < i.1 then GIntra r else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          field_simp [hNl_ne l]
        rw [hsplit, ← Finset.mul_sum, ← Finset.mul_sum]
      · have hterm : ∀ i : Fin τ,
            (N l : ℝ) * (2 * μ ^ 2 * (1 + q₁) * ((i : ℝ) / (N l : ℝ)) * varBound) =
            (2 * μ ^ 2 * (1 + q₁) * varBound) * (i : ℝ) := by
          intro i
          field_simp [hNl_ne l]
        simp_rw [hterm, ← Finset.mul_sum]
        ring
    have htri1 := sum_fin_mul_lt_sum_le τ hGIntra_nn
    have htri2 := sum_fin_lt_sum_le τ hGIntra_nn
    have hsum_cast := sum_fin_cast_eq τ
    have hq_inv : 2 * μ ^ 2 * (q₁ * (N l : ℝ)⁻¹) ≤
        2 * μ ^ 2 * (q₁ * maxInvClusterSize N) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (inv_le_maxInvClusterSize N l) hq₁) (by positivity)
    have htri2_nn : 0 ≤ ∑ i : Fin τ, ∑ r : Fin τ, if r.1 < i.1 then GIntra r else 0 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦ by
        split_ifs
        · exact hGIntra_nn r
        · exact le_rfl
    have hqinv_nn : 0 ≤ 2 * μ ^ 2 * (q₁ * maxInvClusterSize N) :=
      mul_nonneg (by positivity) (mul_nonneg hq₁ (NNReal.coe_nonneg _))
    have hterm2 :
        2 * μ ^ 2 * (q₁ * (N l : ℝ)⁻¹) *
          (∑ i : Fin τ, ∑ r : Fin τ, if r.1 < i.1 then GIntra r else 0) ≤
        2 * μ ^ 2 * (q₁ * maxInvClusterSize N) * ((τ : ℝ) * ∑ r : Fin τ, GIntra r) :=
      mul_le_mul hq_inv htri2 htri2_nn hqinv_nn
    have hG_comm : (∑ r : Fin τ, GIntra r) =
        ∑ n : Fin (N l), ∑ i : Fin τ,
          ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra :=
      Finset.sum_comm
    have hcomb := hsum_i.trans_eq hlin_expand |>.trans
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left htri1 (by positivity)) hterm2) le_rfl)
    rw [hsum_cast, hG_comm] at hcomb
    exact hcomb.trans_eq (by ring)
  have hLoc_cluster : ∀ l : Fin C,
      (∑ n : Fin (N l), ∑ j : Fin γ,
        ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
            (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          ‖wLoc l n z j.1 (Nat.le_of_lt j.isLt) - w₀‖ ^ 2 ∂PBase) ≤
      μ ^ 2 * (2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1) +
          2 * q₁ * (γ : ℝ) * maxInvClusterSize N) *
        (∑ n : Fin (N l), ∑ i : Fin τ,
          ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
      μ ^ 2 * (2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1)) *
        (∑ n : Fin (N l), ∑ j : Fin γ,
          ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
              (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
            ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase) +
      μ ^ 2 * (2 * (1 + q₁) * (τ : ℝ) * (γ : ℝ) +
          (N l : ℝ) * ((γ : ℝ) * ((γ : ℝ) - 1))) * varBound := by
    intro l
    let GIntra : Fin τ → ℝ := fun r ↦ ∑ m : Fin (N l),
      ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
        ‖g l m (wIntra ωIntra l r.1 (Nat.le_of_lt r.isLt))‖ ^ 2 ∂PIntra
    have hpt_nj : ∀ (n : Fin (N l)) (j : Fin γ),
        ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
            (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          ‖wLoc l n z j.1 (Nat.le_of_lt j.isLt) - w₀‖ ^ 2 ∂PBase ≤
        2 * μ ^ 2 * (((τ : ℝ) + (j : ℝ)) / (N l : ℝ) + q₁ / (N l : ℝ) ^ 2) *
          (∑ r : Fin τ, GIntra r) +
        2 * μ ^ 2 * ((τ : ℝ) + (j : ℝ)) * (∑ p : Fin γ, if p.1 < j.1 then
          ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
              (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
            ‖g l n (wLoc l n z p.1 (Nat.le_of_lt p.isLt))‖ ^ 2 ∂PBase
          else 0) +
        2 * μ ^ 2 * ((τ : ℝ) * (1 + q₁) / (N l : ℝ) + (j : ℝ)) * varBound := by
      intro n j
      have h1 := integral_qhetFedLocalTraj_sub_sq_tight Pξ PQ₁ hN Q₁ hsg hQ₁ hg_lip
        μ τ γ w₀ l n j.1 (Nat.le_of_lt j.isLt)
      exact h1.trans_eq (by rw [Finset.sum_comm])
    have hsum_nj :
        (∑ n : Fin (N l), ∑ j : Fin γ,
          ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
              (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
            ‖wLoc l n z j.1 (Nat.le_of_lt j.isLt) - w₀‖ ^ 2 ∂PBase) ≤
        (∑ _n : Fin (N l), ∑ j : Fin γ,
          2 * μ ^ 2 * (((τ : ℝ) + (j : ℝ)) / (N l : ℝ) + q₁ / (N l : ℝ) ^ 2) *
            (∑ r : Fin τ, GIntra r)) +
        (∑ n : Fin (N l), ∑ j : Fin γ,
          2 * μ ^ 2 * ((τ : ℝ) + (j : ℝ)) * (∑ p : Fin γ, if p.1 < j.1 then
            ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
                (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
              ‖g l n (wLoc l n z p.1 (Nat.le_of_lt p.isLt))‖ ^ 2 ∂PBase
            else 0)) +
        (∑ _n : Fin (N l), ∑ j : Fin γ,
          2 * μ ^ 2 * ((τ : ℝ) * (1 + q₁) / (N l : ℝ) + (j : ℝ)) * varBound) := by
      have hle := Finset.sum_le_sum (s := Finset.univ) fun (n : Fin (N l)) _ ↦
        Finset.sum_le_sum (s := Finset.univ) fun (j : Fin γ) _ ↦ hpt_nj n j
      refine hle.trans_eq ?_
      simp_rw [Finset.sum_add_distrib]
    have hsum_τj : (∑ j : Fin γ, ((τ : ℝ) + (j : ℝ))) =
        (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1) / 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sum_fin_cast_eq]
      ring
    have hT1 :
        (∑ _n : Fin (N l), ∑ j : Fin γ,
          2 * μ ^ 2 * (((τ : ℝ) + (j : ℝ)) / (N l : ℝ) + q₁ / (N l : ℝ) ^ 2) *
            (∑ r : Fin τ, GIntra r)) ≤
        μ ^ 2 * (2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1) +
            2 * q₁ * (γ : ℝ) * maxInvClusterSize N) *
          (∑ n : Fin (N l), ∑ i : Fin τ,
            ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
              ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) := by
      have hG_nn : 0 ≤ ∑ r : Fin τ, GIntra r :=
        Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun m _ ↦
          integral_nonneg fun _ ↦ sq_nonneg _
      have heq1 :
          (∑ _n : Fin (N l), ∑ j : Fin γ,
            2 * μ ^ 2 * (((τ : ℝ) + (j : ℝ)) / (N l : ℝ) + q₁ / (N l : ℝ) ^ 2) *
              (∑ r : Fin τ, GIntra r)) =
          μ ^ 2 * (2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1) +
              2 * q₁ * (γ : ℝ) * (N l : ℝ)⁻¹) *
            (∑ r : Fin τ, GIntra r) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
          ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, hsum_τj]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNl_ne l]
      have hinv := inv_le_maxInvClusterSize N l
      have hcoeff :
          μ ^ 2 * (2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1) +
              2 * q₁ * (γ : ℝ) * (N l : ℝ)⁻¹) ≤
          μ ^ 2 * (2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1) +
              2 * q₁ * (γ : ℝ) * maxInvClusterSize N) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg μ)
        have hqinv : 2 * q₁ * (γ : ℝ) * (N l : ℝ)⁻¹ ≤
            2 * q₁ * (γ : ℝ) * maxInvClusterSize N :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
        linarith
      rw [heq1]
      exact (mul_le_mul_of_nonneg_right hcoeff hG_nn).trans_eq (by rw [Finset.sum_comm])
    have hT2 :
        (∑ n : Fin (N l), ∑ j : Fin γ,
          2 * μ ^ 2 * ((τ : ℝ) + (j : ℝ)) * (∑ p : Fin γ, if p.1 < j.1 then
            ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
                (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
              ‖g l n (wLoc l n z p.1 (Nat.le_of_lt p.isLt))‖ ^ 2 ∂PBase
            else 0)) ≤
        μ ^ 2 * (2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1)) *
          (∑ n : Fin (N l), ∑ j : Fin γ,
            ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
                (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
              ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase) := by
      have hn_le : ∀ n : Fin (N l),
          (∑ j : Fin γ, 2 * μ ^ 2 * ((τ : ℝ) + (j : ℝ)) * (∑ p : Fin γ, if p.1 < j.1 then
            ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
                (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
              ‖g l n (wLoc l n z p.1 (Nat.le_of_lt p.isLt))‖ ^ 2 ∂PBase
            else 0)) ≤
          μ ^ 2 * (2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1)) *
            (∑ p : Fin γ, ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
                (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
              ‖g l n (wLoc l n z p.1 (Nat.le_of_lt p.isLt))‖ ^ 2 ∂PBase) := by
        intro n
        have hstep_j : ∀ j : Fin γ,
            2 * μ ^ 2 * ((τ : ℝ) + (j : ℝ)) * (∑ p : Fin γ, if p.1 < j.1 then
              ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
                  (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
                ‖g l n (wLoc l n z p.1 (Nat.le_of_lt p.isLt))‖ ^ 2 ∂PBase
              else 0) ≤
            2 * μ ^ 2 * ((τ : ℝ) + (j : ℝ)) * (∑ p : Fin γ,
              ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
                  (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
                ‖g l n (wLoc l n z p.1 (Nat.le_of_lt p.isLt))‖ ^ 2 ∂PBase) := by
          intro j
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (by positivity)
          split_ifs
          · exact le_rfl
          · exact integral_nonneg fun _ ↦ sq_nonneg _
        refine (Finset.sum_le_sum fun j _ ↦ hstep_j j).trans_eq ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_τj]
        ring
      exact (Finset.sum_le_sum fun n _ ↦ hn_le n).trans_eq (Finset.mul_sum _ _ _).symm
    have hT3 :
        (∑ _n : Fin (N l), ∑ j : Fin γ,
          2 * μ ^ 2 * ((τ : ℝ) * (1 + q₁) / (N l : ℝ) + (j : ℝ)) * varBound) =
        μ ^ 2 * (2 * (1 + q₁) * (τ : ℝ) * (γ : ℝ) +
            (N l : ℝ) * ((γ : ℝ) * ((γ : ℝ) - 1))) * varBound := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, sum_fin_cast_eq]
      field_simp [hNl_ne l]
    exact hsum_nj.trans (add_le_add (add_le_add hT1 hT2) hT3.le)
  have hCluster : ∀ l : Fin C,
      (∑ n : Fin (N l),
        ((∑ i : Fin τ, ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
          ‖wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt) - w₀‖ ^ 2 ∂PIntra) +
         (∑ j : Fin γ, ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
            (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          ‖wLoc l n z j.1 (Nat.le_of_lt j.isLt) - w₀‖ ^ 2 ∂PBase))) ≤
      μ ^ 2 * ((τ : ℝ) * ((τ : ℝ) - 1) + 2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1) +
          2 * q₁ * ((τ : ℝ) + (γ : ℝ)) * maxInvClusterSize N) *
        (∑ n : Fin (N l), ∑ i : Fin τ,
          ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra) +
      μ ^ 2 * (2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1)) *
        (∑ n : Fin (N l), ∑ j : Fin γ,
          ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
              (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
            ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase) +
      μ ^ 2 * ((1 + q₁) * (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) +
          (N l : ℝ) * ((γ : ℝ) * ((γ : ℝ) - 1))) * varBound := by
    intro l
    rw [Finset.sum_add_distrib]
    exact (add_le_add (hIntra_cluster l) (hLoc_cluster l)).trans_eq (by ring)
  have hAll := Finset.sum_le_sum (s := Finset.univ) fun (l : Fin C) _ ↦ hCluster l
  refine hAll.trans_eq ?_
  have htotN : (∑ l : Fin C, (N l : ℝ)) = (totalDevices N : ℝ) := by
    rw [totalDevices_def, Nat.cast_sum]
  have hvar_eq :
      (∑ l : Fin C, μ ^ 2 * ((1 + q₁) * (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) +
          (N l : ℝ) * ((γ : ℝ) * ((γ : ℝ) - 1))) * varBound) =
      μ ^ 2 * ((C : ℝ) * (1 + q₁) * (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) +
          (totalDevices N : ℝ) * ((γ : ℝ) * ((γ : ℝ) - 1))) * varBound := by
    have hrew : ∀ l : Fin C,
        μ ^ 2 * ((1 + q₁) * (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) +
            (N l : ℝ) * ((γ : ℝ) * ((γ : ℝ) - 1))) * varBound =
        (μ ^ 2 * ((1 + q₁) * (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ))) * varBound) +
        (μ ^ 2 * ((γ : ℝ) * ((γ : ℝ) - 1)) * varBound) * (N l : ℝ) := fun l ↦ by ring
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, htotN]
    ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hvar_eq]

end OneRoundDriftSum

end Papers.arxiv_2403_01540
