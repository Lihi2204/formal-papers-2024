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
import Papers.arxiv_2403_01540.QHetFedMartingale
import Papers.arxiv_2403_01540.QHetFedRoundExpectation
import Papers.arxiv_2403_01540.QHetFedStageVariance

/-!
# Trajectory Drift Second Moments and Nested Quantizer Orthogonality for `QHetFed`

Establishes trajectory drift second-moment bounds (`integral_qhetFedIntraTraj_sub_sq`,
`integral_qhetFedLocalTraj_sub_wTau_sq`, `integral_qhetFedLocalTraj_sub_sq`) and nested
cluster-device quantizer orthogonality (`integral_nested_quantizer_weighted_sum_sq`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_01540

section TrajectoryAndRoundVariance

private lemma memLp_prod_clusterDev {Ω₀ Ω E : Type*} {C : ℕ} {N : Fin C → ℕ}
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

/-- Second moment of the intra-set parameter drift `w_{k,t}^l - w_t` for `k ≤ τ`. -/
theorem integral_qhetFedIntraTraj_sub_sq {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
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
    (μ : ℝ) (τ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (l₀ : Fin C) (k : ℕ) (hk : k ≤ τ) :
    ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
      ‖qhetFedIntraTraj sg Q₁ μ τ w₀
        (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
        l₀ k hk - w₀‖ ^ 2
      ∂(Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁) ≤
    2 * μ ^ 2 * ((k : ℝ) / (N l₀ : ℝ) + q₁ / (N l₀ : ℝ) ^ 2) *
      (∑ i : Fin τ, if i.1 < k then ∑ n : Fin (N l₀),
        ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
          ‖g l₀ n (qhetFedIntraTraj sg Q₁ μ τ w₀
            (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
            l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
          ∂(Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁)
       else 0) +
    2 * μ ^ 2 * (1 + q₁) * ((k : ℝ) / (N l₀ : ℝ)) * varBound := by
  let PIntra := Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁
  let ΩBatch0 := Fin 0 → ∀ l' : Fin C, Fin (N l') → Ωξ
  let PBatch0 : Measure ΩBatch0 :=
    Measure.pi fun _ : Fin 0 ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'
  let wIntra : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) → (l : Fin C) → (r : ℕ) → r ≤ τ →
      EuclideanSpace ℝ (Fin d) :=
    fun ωIntra l r hr ↦ qhetFedIntraTraj sg Q₁ μ τ w₀
      (fun l' n' s ↦ (ωIntra s).1 l' n') (fun l' n' s ↦ (ωIntra s).2 l' n') l r hr
  let a : ∀ l : Fin C, Fin (N l) → ℝ := fun l _ ↦ if l = l₀ then (N l₀ : ℝ)⁻¹ else 0
  have ha_nonneg : ∀ l n, 0 ≤ a l n := fun l n ↦ by dsimp only [a]; split_ifs <;> positivity
  have hNl0_ne : (N l₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN l₀).ne'
  have ha_sum : (∑ l : Fin C, ∑ n : Fin (N l), a l n) = 1 := by
    have hinner : ∀ l : Fin C,
        (∑ _n : Fin (N l), a l _n) = if l = l₀ then (1 : ℝ) else 0 := by
      intro l
      dsimp only [a]
      split_ifs with hl
      · subst hl
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ hNl0_ne]
      · simp
    simp_rw [hinner]
    simp
  obtain ⟨_, hU_sq⟩ := integral_weighted_stage_update_sq Pξ PQ₁ Q₁ hsg hQ₁ hg_lip
    μ τ 0 w₀ k hk 0 le_rfl a ha_nonneg ha_sum
  let b₀ : ΩBatch0 := fun j ↦ Fin.elim0 j
  have hrew : ∀ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
      wIntra ωIntra l₀ k hk - w₀ =
      -(μ • ∑ l : Fin C, ∑ n : Fin (N l), a l n •
        ((∑ i : Fin τ, if i.1 < k then
          Q₁ (sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))
            ((ωIntra i).1 l n)) ((ωIntra i).2 l n)
          else 0) +
         (∑ j : Fin 0, if j.1 < 0 then
          sg l n (qhetFedLocalTraj (sg l n) μ 0 (wIntra ωIntra l τ le_rfl)
            (fun p ↦ b₀ p l n) j.1 (Nat.le_of_lt j.isLt)) (b₀ j l n)
          else 0))) := by
    intro ωIntra
    dsimp only [wIntra]
    rw [qhetFedIntraTraj_eq_sub sg Q₁ μ τ w₀ _ _ l₀ k hk, sub_sub_cancel_left]
    congr 1
    have hsum_l : ∀ l : Fin C,
        (∑ n : Fin (N l), a l n •
          ((∑ i : Fin τ, if i.1 < k then
            Q₁ (sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))
              ((ωIntra i).1 l n)) ((ωIntra i).2 l n)
            else 0) +
           (∑ j : Fin 0, if j.1 < 0 then
            sg l n (qhetFedLocalTraj (sg l n) μ 0 (wIntra ωIntra l τ le_rfl)
              (fun p ↦ b₀ p l n) j.1 (Nat.le_of_lt j.isLt)) (b₀ j l n)
            else 0))) =
        if l = l₀ then
          (N l₀ : ℝ)⁻¹ • ∑ i : Fin τ, if i.1 < k then ∑ n : Fin (N l₀),
            Q₁ (sg l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))
              ((ωIntra i).1 l₀ n)) ((ωIntra i).2 l₀ n)
          else 0
        else 0 := by
      intro l
      dsimp only [a]
      split_ifs with hl
      · subst hl
        simp only [not_lt_zero, ↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty,
          add_zero, ← Finset.smul_sum]
        congr 1
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        split_ifs with hi
        · rfl
        · simp
      · simp
    rw [Finset.sum_congr rfl fun l _ ↦ hsum_l l]
    simp
    rfl
  have hnorm_eq :
      (fun ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
        ‖wIntra ωIntra l₀ k hk - w₀‖ ^ 2) =
      fun ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
        μ ^ 2 * ‖∑ l : Fin C, ∑ n : Fin (N l), a l n •
          ((∑ i : Fin τ, if i.1 < k then
            Q₁ (sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))
              ((ωIntra i).1 l n)) ((ωIntra i).2 l n)
            else 0) +
           (∑ j : Fin 0, if j.1 < 0 then
            sg l n (qhetFedLocalTraj (sg l n) μ 0 (wIntra ωIntra l τ le_rfl)
              (fun p ↦ b₀ p l n) j.1 (Nat.le_of_lt j.isLt)) (b₀ j l n)
            else 0))‖ ^ 2 := by
    funext ωIntra
    rw [hrew ωIntra, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hprod_eq :
      (∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × ΩBatch0,
        ‖∑ l : Fin C, ∑ n : Fin (N l), a l n •
          ((∑ i : Fin τ, if i.1 < k then
            Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
              ((z.1 i).1 l n)) ((z.1 i).2 l n)
            else 0) +
           (∑ j : Fin 0, if j.1 < 0 then
            sg l n (qhetFedLocalTraj (sg l n) μ 0 (wIntra z.1 l τ le_rfl)
              (fun p ↦ z.2 p l n) j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)
            else 0))‖ ^ 2 ∂(PIntra.prod PBatch0)) =
      ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
        ‖∑ l : Fin C, ∑ n : Fin (N l), a l n •
          ((∑ i : Fin τ, if i.1 < k then
            Q₁ (sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))
              ((ωIntra i).1 l n)) ((ωIntra i).2 l n)
            else 0) +
           (∑ j : Fin 0, if j.1 < 0 then
            sg l n (qhetFedLocalTraj (sg l n) μ 0 (wIntra ωIntra l τ le_rfl)
              (fun p ↦ b₀ p l n) j.1 (Nat.le_of_lt j.isLt)) (b₀ j l n)
            else 0))‖ ^ 2 ∂PIntra := by
    have hconst :
        (fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × ΩBatch0 ↦
          ‖∑ l : Fin C, ∑ n : Fin (N l), a l n •
            ((∑ i : Fin τ, if i.1 < k then
              Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
                ((z.1 i).1 l n)) ((z.1 i).2 l n)
              else 0) +
             (∑ j : Fin 0, if j.1 < 0 then
              sg l n (qhetFedLocalTraj (sg l n) μ 0 (wIntra z.1 l τ le_rfl)
                (fun p ↦ z.2 p l n) j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)
              else 0))‖ ^ 2) =
        fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × ΩBatch0 ↦
          ‖∑ l : Fin C, ∑ n : Fin (N l), a l n •
            ((∑ i : Fin τ, if i.1 < k then
              Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
                ((z.1 i).1 l n)) ((z.1 i).2 l n)
              else 0) +
             (∑ j : Fin 0, if j.1 < 0 then
              sg l n (qhetFedLocalTraj (sg l n) μ 0 (wIntra z.1 l τ le_rfl)
                (fun p ↦ b₀ p l n) j.1 (Nat.le_of_lt j.isLt)) (b₀ j l n)
              else 0))‖ ^ 2 := by
      ext ⟨ωIntra, b⟩
      simp
    rw [hconst, integral_fun_fst
      (fun ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁ ↦
        ‖∑ l : Fin C, ∑ n : Fin (N l), a l n •
          ((∑ i : Fin τ, if i.1 < k then
            Q₁ (sg l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))
              ((ωIntra i).1 l n)) ((ωIntra i).2 l n)
            else 0) +
           (∑ j : Fin 0, if j.1 < 0 then
            sg l n (qhetFedLocalTraj (sg l n) μ 0 (wIntra ωIntra l τ le_rfl)
              (fun p ↦ b₀ p l n) j.1 (Nat.le_of_lt j.isLt)) (b₀ j l n)
            else 0))‖ ^ 2)]
    simp
  change ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
    ‖wIntra ωIntra l₀ k hk - w₀‖ ^ 2 ∂PIntra ≤ _
  rw [hnorm_eq, integral_const_mul, ← hprod_eq]
  have hmul := mul_le_mul_of_nonneg_left hU_sq (sq_nonneg μ)
  refine hmul.trans_eq ?_
  have hrhs1 :
      (∑ l : Fin C, ∑ n : Fin (N l), a l n *
        ((∑ i : Fin τ, if i.1 < k then
          ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
          else 0) +
         (∑ j : Fin 0, if j.1 < 0 then
          ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × ΩBatch0,
            ‖g l n (qhetFedLocalTraj (sg l n) μ 0 (wIntra z.1 l τ le_rfl)
              (fun p ↦ z.2 p l n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
            ∂(PIntra.prod PBatch0)
          else 0))) =
      (N l₀ : ℝ)⁻¹ * ∑ i : Fin τ, if i.1 < k then ∑ n : Fin (N l₀),
        ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
          ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
      else 0 := by
    simp only [Nat.not_lt_zero, ↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have hpt_l : ∀ l : Fin C,
        (∑ n : Fin (N l), a l n * ∑ i : Fin τ, if i.1 < k then
          ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
          else 0) =
        if l = l₀ then
          (N l₀ : ℝ)⁻¹ * ∑ i : Fin τ, if i.1 < k then ∑ n : Fin (N l₀),
            ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
              ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
          else 0
        else 0 := by
      intro l
      dsimp only [a]
      split_ifs with hl
      · subst hl
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        split_ifs with hi
        · rfl
        · simp
      · simp
    simp_rw [hpt_l]
    simp
  have hrhs2 :
      (∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 *
        (q₁ * (∑ i : Fin τ, if i.1 < k then
          ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
          else 0) +
         ((k : ℝ) * (1 + q₁) + ((0 : ℕ) : ℝ)) * varBound)) =
      (q₁ / (N l₀ : ℝ) ^ 2) * (∑ i : Fin τ, if i.1 < k then ∑ n : Fin (N l₀),
        ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
          ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
        else 0) +
      (1 + q₁) * ((k : ℝ) / (N l₀ : ℝ)) * varBound := by
    have hpt_l : ∀ l : Fin C,
        (∑ n : Fin (N l), (a l n) ^ 2 *
          (q₁ * (∑ i : Fin τ, if i.1 < k then
            ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
              ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
            else 0) +
           ((k : ℝ) * (1 + q₁) + ((0 : ℕ) : ℝ)) * varBound)) =
        if l = l₀ then
          (q₁ / (N l₀ : ℝ) ^ 2) * (∑ i : Fin τ, if i.1 < k then ∑ n : Fin (N l₀),
            ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
              ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
            else 0) +
          (1 + q₁) * ((k : ℝ) / (N l₀ : ℝ)) * varBound
        else 0 := by
      intro l
      dsimp only [a]
      split_ifs with hl
      · subst l
        have hsplit :
            (∑ n : Fin (N l₀), ((N l₀ : ℝ)⁻¹) ^ 2 *
              (q₁ * (∑ i : Fin τ, if i.1 < k then
                ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
                  ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
                else 0) +
               ((k : ℝ) * (1 + q₁) + ((0 : ℕ) : ℝ)) * varBound)) =
            (∑ n : Fin (N l₀), ((N l₀ : ℝ)⁻¹) ^ 2 *
              (q₁ * ∑ i : Fin τ, if i.1 < k then
                ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
                  ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
                else 0)) +
            (∑ _n : Fin (N l₀), ((N l₀ : ℝ)⁻¹) ^ 2 *
              (((k : ℝ) * (1 + q₁) + ((0 : ℕ) : ℝ)) * varBound)) := by
          simp_rw [mul_add (((N l₀ : ℝ)⁻¹) ^ 2)]
          exact Finset.sum_add_distrib
        have h1 :
            (∑ n : Fin (N l₀), ((N l₀ : ℝ)⁻¹) ^ 2 * (q₁ * ∑ i : Fin τ, if i.1 < k then
              ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
                ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
              else 0)) =
            (q₁ / (N l₀ : ℝ) ^ 2) * (∑ i : Fin τ, if i.1 < k then ∑ n : Fin (N l₀),
              ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
                ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
              else 0) := by
          have hpt_n : ∀ n : Fin (N l₀),
              ((N l₀ : ℝ)⁻¹) ^ 2 * (q₁ * ∑ i : Fin τ, if i.1 < k then
                ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
                  ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
                else 0) =
              (q₁ / (N l₀ : ℝ) ^ 2) * ∑ i : Fin τ, if i.1 < k then
                ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
                  ‖g l₀ n (wIntra ωIntra l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
                else 0 := fun n ↦ by ring
          simp_rw [hpt_n]
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with hi
          · rfl
          · simp
        have h2 :
            (∑ _n : Fin (N l₀), ((N l₀ : ℝ)⁻¹) ^ 2 *
              (((k : ℝ) * (1 + q₁) + ((0 : ℕ) : ℝ)) * varBound)) =
            (1 + q₁) * ((k : ℝ) / (N l₀ : ℝ)) * varBound := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp only [CharP.cast_eq_zero, add_zero]
          field_simp [hNl0_ne]
        rw [hsplit, h1, h2]
      · simp
    simp_rw [hpt_l]
    simp
  rw [hrhs1, hrhs2]
  simp only [CharP.cast_eq_zero, add_zero]
  ring

/-- Second moment of the local `γ`-step drift `w_{n,τ,k,t}^l - w_{τ,t}^l` for `k ≤ γ`. -/
theorem integral_qhetFedLocalTraj_sub_wTau_sq {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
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
    (l₀ : Fin C) (n₀ : Fin (N l₀)) (k : ℕ) (hk : k ≤ γ) :
    ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
        (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
      ‖qhetFedLocalTraj (sg l₀ n₀) μ γ
        (qhetFedIntraTraj sg Q₁ μ τ w₀
          (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n') l₀ τ le_rfl)
        (fun p ↦ z.2 p l₀ n₀) k hk -
       qhetFedIntraTraj sg Q₁ μ τ w₀
        (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n') l₀ τ le_rfl‖ ^ 2
      ∂((Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
          (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n')) ≤
    2 * μ ^ 2 * (k : ℝ) * (∑ j : Fin γ, if j.1 < k then
      ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
        ‖g l₀ n₀ (qhetFedLocalTraj (sg l₀ n₀) μ γ
          (qhetFedIntraTraj sg Q₁ μ τ w₀
            (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n') l₀ τ le_rfl)
          (fun p ↦ z.2 p l₀ n₀) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
        ∂((Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
            (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'))
      else 0) +
    2 * μ ^ 2 * (k : ℝ) * varBound := by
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
  let a : ∀ l : Fin C, Fin (N l) → ℝ := fun l n ↦
    if h : l = l₀ then (if n = h ▸ n₀ then 1 else 0) else 0
  have ha_nonneg : ∀ l n, 0 ≤ a l n := fun l n ↦ by dsimp only [a]; split_ifs <;> positivity
  have ha_sum : (∑ l : Fin C, ∑ n : Fin (N l), a l n) = 1 := by
    have hinner : ∀ l : Fin C, (∑ n : Fin (N l), a l n) = if l = l₀ then (1 : ℝ) else 0 := by
      intro l
      dsimp only [a]
      split_ifs with hl
      · subst hl
        simp
      · simp
    simp_rw [hinner]
    simp
  obtain ⟨_, hU_sq⟩ := integral_weighted_stage_update_sq Pξ PQ₁ Q₁ hsg hQ₁ hg_lip
    μ τ γ w₀ 0 (Nat.zero_le τ) k hk a ha_nonneg ha_sum
  have hrew : ∀ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
      (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
      wLoc l₀ n₀ z k hk - wIntra z.1 l₀ τ le_rfl =
      -(μ • ∑ l : Fin C, ∑ n : Fin (N l), a l n •
        ((∑ i : Fin τ, if i.1 < 0 then
          Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
            ((z.1 i).1 l n)) ((z.1 i).2 l n)
          else 0) +
         (∑ j : Fin γ, if j.1 < k then
          sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)
          else 0))) := by
    intro z
    dsimp only [wLoc, wIntra]
    rw [qhetFedLocalTraj_eq_sub (sg l₀ n₀) μ γ _ (fun p ↦ z.2 p l₀ n₀) k hk,
      sub_sub_cancel_left]
    congr 1
    simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, zero_add]
    have hinner : ∀ l : Fin C,
        (∑ n : Fin (N l), a l n • ∑ j : Fin γ, if j.1 < k then
          sg l n (qhetFedLocalTraj (sg l n) μ γ
            (qhetFedIntraTraj sg Q₁ μ τ w₀
              (fun l' n' s ↦ (z.1 s).1 l' n') (fun l' n' s ↦ (z.1 s).2 l' n') l τ le_rfl)
            (fun p ↦ z.2 p l n) j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)
          else 0) =
        if l = l₀ then
          ∑ j : Fin γ, if j.1 < k then
            sg l₀ n₀ (qhetFedLocalTraj (sg l₀ n₀) μ γ
              (qhetFedIntraTraj sg Q₁ μ τ w₀
                (fun l' n' s ↦ (z.1 s).1 l' n') (fun l' n' s ↦ (z.1 s).2 l' n') l₀ τ le_rfl)
              (fun p ↦ z.2 p l₀ n₀) j.1 (Nat.le_of_lt j.isLt)) (z.2 j l₀ n₀)
          else 0
        else 0 := by
      intro l
      dsimp only [a]
      split_ifs with hl
      · subst hl
        simp
      · simp
    simp_rw [hinner]
    simp
  have hnorm_eq :
      (fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦
        ‖wLoc l₀ n₀ z k hk - wIntra z.1 l₀ τ le_rfl‖ ^ 2) =
      fun z ↦ μ ^ 2 * ‖∑ l : Fin C, ∑ n : Fin (N l), a l n •
        ((∑ i : Fin τ, if i.1 < 0 then
          Q₁ (sg l n (wIntra z.1 l i.1 (Nat.le_of_lt i.isLt))
            ((z.1 i).1 l n)) ((z.1 i).2 l n)
          else 0) +
         (∑ j : Fin γ, if j.1 < k then
          sg l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt)) (z.2 j l n)
          else 0))‖ ^ 2 := by
    funext z
    rw [hrew z, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  change ∫ z, ‖wLoc l₀ n₀ z k hk - wIntra z.1 l₀ τ le_rfl‖ ^ 2 ∂PBase ≤ _
  rw [hnorm_eq, integral_const_mul]
  have hmul := mul_le_mul_of_nonneg_left hU_sq (sq_nonneg μ)
  refine hmul.trans_eq ?_
  have hrhs1 :
      (∑ l : Fin C, ∑ n : Fin (N l), a l n *
        ((∑ i : Fin τ, if i.1 < 0 then
          ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
          else 0) +
         (∑ j : Fin γ, if j.1 < k then
          ∫ z, ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase
          else 0))) =
      ∑ j : Fin γ, if j.1 < k then
        ∫ z, ‖g l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase
      else 0 := by
    simp only [not_lt_zero, ↓reduceIte, Finset.sum_const_zero, zero_add]
    have hinner : ∀ l : Fin C,
        (∑ n : Fin (N l), a l n * ∑ j : Fin γ, if j.1 < k then
          ∫ z, ‖g l n (wLoc l n z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase
          else 0) =
        if l = l₀ then
          ∑ j : Fin γ, if j.1 < k then
            ∫ z, ‖g l₀ n₀ (wLoc l₀ n₀ z j.1 (Nat.le_of_lt j.isLt))‖ ^ 2 ∂PBase
          else 0
        else 0 := by
      intro l
      dsimp only [a]
      split_ifs with hl
      · subst hl
        simp
      · simp
    simp_rw [hinner]
    simp
  have hrhs2 :
      (∑ l : Fin C, ∑ n : Fin (N l), (a l n) ^ 2 *
        (q₁ * (∑ i : Fin τ, if i.1 < 0 then
          ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
            ‖g l n (wIntra ωIntra l i.1 (Nat.le_of_lt i.isLt))‖ ^ 2 ∂PIntra
          else 0) +
         (((0 : ℕ) : ℝ) * (1 + q₁) + (k : ℝ)) * varBound)) =
      (k : ℝ) * varBound := by
    simp only [not_lt_zero, ↓reduceIte, Finset.sum_const_zero, mul_zero, CharP.cast_eq_zero,
      zero_mul, zero_add]
    have hsq : ∀ l : Fin C, ∀ n : Fin (N l), (a l n) ^ 2 = a l n := by
      intro l n
      dsimp only [a]
      split_ifs <;> simp
    simp_rw [hsq, ← Finset.sum_mul, ha_sum, one_mul]
  rw [hrhs1, hrhs2]
  simp only [CharP.cast_eq_zero, zero_add]
  ring

/-- Second moment of the total local parameter drift `w_{n,τ,k,t}^l - w_t` for `k ≤ γ`. -/
theorem integral_qhetFedLocalTraj_sub_sq {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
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
    4 * μ ^ 2 * ((τ : ℝ) / (N l₀ : ℝ) + q₁ / (N l₀ : ℝ) ^ 2) *
      (∑ i : Fin τ, ∑ n : Fin (N l₀),
        ∫ ωIntra : Fin τ → IntraStepSpace C N Ωξ ΩQ₁,
          ‖g l₀ n (qhetFedIntraTraj sg Q₁ μ τ w₀
            (fun l' n' r ↦ (ωIntra r).1 l' n') (fun l' n' r ↦ (ωIntra r).2 l' n')
            l₀ i.1 (Nat.le_of_lt i.isLt))‖ ^ 2
          ∂(Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁)) +
    4 * μ ^ 2 * (k : ℝ) * (∑ j : Fin γ, if j.1 < k then
      ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
          (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
        ‖g l₀ n₀ (qhetFedLocalTraj (sg l₀ n₀) μ γ
          (qhetFedIntraTraj sg Q₁ μ τ w₀
            (fun l' n' r ↦ (z.1 r).1 l' n') (fun l' n' r ↦ (z.1 r).2 l' n') l₀ τ le_rfl)
          (fun p ↦ z.2 p l₀ n₀) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
        ∂((Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
            (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n'))
      else 0) +
    4 * μ ^ 2 * ((τ : ℝ) * (1 + q₁) / (N l₀ : ℝ) + (k : ℝ)) * varBound := by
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
  obtain ⟨hwAll_meas, hwAll_L2⟩ :=
    memLp_qhetFedIntraTraj Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ w₀ τ le_rfl
  have hwTau_meas : StronglyMeasurable (fun ωIntra ↦ wIntra ωIntra l₀ τ le_rfl) :=
    (continuous_apply l₀).comp_stronglyMeasurable hwAll_meas
  have hwTau_L2 : MemLp (fun ωIntra ↦ wIntra ωIntra l₀ τ le_rfl) 2 PIntra :=
    hwAll_L2.mono hwTau_meas.aestronglyMeasurable (Eventually.of_forall fun ωIntra ↦
      norm_le_pi_norm (fun l' : Fin C ↦ wIntra ωIntra l' τ le_rfl) l₀)
  obtain ⟨hloc_meas, hloc_L2⟩ := memLp_qhetFedLocalTraj_comp (Pξ l₀ n₀) (hsg l₀ n₀)
    (hg_lip l₀ n₀) μ γ k hk hwTau_meas hwTau_L2
  have hmp_batch : MeasurePreserving
      (fun (b : Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) (p : Fin γ) ↦ b p l₀ n₀)
      PBatch (Measure.pi fun _ : Fin γ ↦ Pξ l₀ n₀) :=
    measurePreserving_pi
      (μ := fun _ : Fin γ ↦ Measure.pi fun l' ↦ Measure.pi fun n' ↦ Pξ l' n')
      (ν := fun _ : Fin γ ↦ Pξ l₀ n₀)
      (f := fun _ b ↦ b l₀ n₀)
      (hf := fun _ ↦ measurePreserving_clusterDevEval N Pξ l₀ n₀)
  have hmp_base := (MeasurePreserving.id PIntra).prod hmp_batch
  have h1_L2 : MemLp (fun z ↦ wLoc l₀ n₀ z k hk - wIntra z.1 l₀ τ le_rfl) 2 PBase :=
    (hloc_L2.comp_measurePreserving hmp_base).sub (hwTau_L2.comp_fst PBatch)
  have h2_L2 : MemLp (fun z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
      (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ) ↦ wIntra z.1 l₀ τ le_rfl - w₀) 2 PBase :=
    (hwTau_L2.sub (memLp_const w₀)).comp_fst PBatch
  have h0_L2 : MemLp (fun z ↦ wLoc l₀ n₀ z k hk - w₀) 2 PBase :=
    (hloc_L2.comp_measurePreserving hmp_base).sub (memLp_const w₀)
  have hmono :
      ∫ z, ‖wLoc l₀ n₀ z k hk - w₀‖ ^ 2 ∂PBase ≤
      2 * ∫ z, ‖wLoc l₀ n₀ z k hk - wIntra z.1 l₀ τ le_rfl‖ ^ 2 ∂PBase +
      2 * ∫ ωIntra, ‖wIntra ωIntra l₀ τ le_rfl - w₀‖ ^ 2 ∂PIntra := by
    have hm := integral_mono (h0_L2.integrable_norm_pow (by norm_num))
      ((h1_L2.integrable_norm_pow (by norm_num)).const_mul 2 |>.add
        ((h2_L2.integrable_norm_pow (by norm_num)).const_mul 2)) fun z ↦ by
      have heq : wLoc l₀ n₀ z k hk - w₀ =
          (wLoc l₀ n₀ z k hk - wIntra z.1 l₀ τ le_rfl) +
          (wIntra z.1 l₀ τ le_rfl - w₀) := by abel
      rw [heq]
      exact sq_norm_add_le _ _
    have hadd_eq :
        ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
            (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
          (2 * ‖wLoc l₀ n₀ z k hk - wIntra z.1 l₀ τ le_rfl‖ ^ 2 +
           2 * ‖wIntra z.1 l₀ τ le_rfl - w₀‖ ^ 2) ∂PBase =
        2 * ∫ z, ‖wLoc l₀ n₀ z k hk - wIntra z.1 l₀ τ le_rfl‖ ^ 2 ∂PBase +
        2 * ∫ ωIntra, ‖wIntra ωIntra l₀ τ le_rfl - w₀‖ ^ 2 ∂PIntra := by
      have hfst :
          ∫ z : (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
              (Fin γ → ∀ l' : Fin C, Fin (N l') → Ωξ),
            ‖wIntra z.1 l₀ τ le_rfl - w₀‖ ^ 2 ∂PBase =
          ∫ ωIntra, ‖wIntra ωIntra l₀ τ le_rfl - w₀‖ ^ 2 ∂PIntra := by
        dsimp only [PBase]
        rw [integral_fun_fst (fun ωIntra ↦ ‖wIntra ωIntra l₀ τ le_rfl - w₀‖ ^ 2)]
        simp [PBatch]
      rw [integral_add ((h1_L2.integrable_norm_pow (by norm_num)).const_mul 2)
        ((h2_L2.integrable_norm_pow (by norm_num)).const_mul 2),
        integral_const_mul, integral_const_mul, hfst]
    exact hm.trans_eq hadd_eq
  have hA := integral_qhetFedLocalTraj_sub_wTau_sq Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀ l₀ n₀ k hk
  have hB := integral_qhetFedIntraTraj_sub_sq Pξ PQ₁ hN Q₁ hsg hQ₁ hg_lip μ τ w₀ l₀ τ le_rfl
  simp only [Fin.isLt, ↓reduceIte] at hB
  have h2_nn : (0 : ℝ) ≤ 2 := by norm_num
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hA h2_nn)
    (mul_le_mul_of_nonneg_left hB h2_nn)
  change ∫ z, ‖wLoc l₀ n₀ z k hk - w₀‖ ^ 2 ∂PBase ≤ _
  exact (hmono.trans hcomb).trans_eq (by ring)

/-- Nested cluster-device quantizer orthogonality lemma on
`P₀.prod (Measure.pi fun l : Fin C ↦ Measure.pi fun _ : Fin (N l) ↦ PQ)`:
`∫ (ω₀, u), ‖B ω₀ + ∑ l, ∑ n, c l n • Q (X l n ω₀) (u l n)‖^2 ≤
  ∫ ω₀, ‖B ω₀ + ∑ l, ∑ n, c l n • X l n ω₀‖^2 +
    q * ∑ l, ∑ n, (c l n)^2 * ∫ ω₀, ‖X l n ω₀‖^2`. -/
theorem integral_nested_quantizer_weighted_sum_sq {Ω₀ ΩQ : Type*} {C : ℕ} {N : Fin C → ℕ}
    {mΩ₀ : MeasurableSpace Ω₀} {mΩQ : MeasurableSpace ΩQ}
    {P₀ : Measure Ω₀} {PQ : Measure ΩQ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure PQ]
    {d : ℕ} {Q : EuclideanSpace ℝ (Fin d) → ΩQ → EuclideanSpace ℝ (Fin d)} {q : ℝ}
    (hQ : IsUnbiasedQuantizer PQ Q q)
    (B : Ω₀ → EuclideanSpace ℝ (Fin d)) (hB : MemLp B 2 P₀)
    (X : ∀ l : Fin C, Fin (N l) → Ω₀ → EuclideanSpace ℝ (Fin d))
    (hX_meas : ∀ l n, StronglyMeasurable (X l n))
    (hX : ∀ l n, MemLp (X l n) 2 P₀)
    (c : ∀ l : Fin C, Fin (N l) → ℝ) :
    ∫ z : Ω₀ × (∀ l : Fin C, Fin (N l) → ΩQ),
      ‖B z.1 + ∑ l : Fin C, ∑ n : Fin (N l), c l n • Q (X l n z.1) (z.2 l n)‖ ^ 2
        ∂(P₀.prod (Measure.pi fun l ↦ Measure.pi fun _ : Fin (N l) ↦ PQ)) ≤
      ∫ ω₀ : Ω₀, ‖B ω₀ + ∑ l : Fin C, ∑ n : Fin (N l), c l n • X l n ω₀‖ ^ 2 ∂P₀ +
        q * ∑ l : Fin C, ∑ n : Fin (N l), (c l n) ^ 2 * ∫ ω₀ : Ω₀, ‖X l n ω₀‖ ^ 2 ∂P₀ := by
  let S : Ω₀ → EuclideanSpace ℝ (Fin d) := fun ω₀ ↦
    B ω₀ + ∑ l : Fin C, ∑ n : Fin (N l), c l n • X l n ω₀
  have hS_L2 : MemLp S 2 P₀ :=
    hB.add (memLp_sum_fun (by norm_num) Finset.univ fun l _ ↦
      memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦ (hX l n).const_smul (c l n))
  let Kdiff : EuclideanSpace ℝ (Fin d) → ΩQ → EuclideanSpace ℝ (Fin d) :=
    fun x y ↦ Q x y - x
  have hKdiff_meas : StronglyMeasurable (Function.uncurry Kdiff) :=
    hQ.2.1.sub measurable_fst.stronglyMeasurable
  have hKdiff_int : ∀ x, Integrable (fun y ↦ ‖Kdiff x y‖ ^ 2) PQ := hQ.2.2.2.1
  have hKdiff_L2 : ∀ l n, MemLp (fun z : Ω₀ × ΩQ ↦ Kdiff (X l n z.1) z.2) 2 (P₀.prod PQ) := by
    intro l n
    refine memLp_two_comp_kernel (hX_meas l n) (hX l n) hKdiff_meas hKdiff_int
      le_rfl hQ.1 fun x ↦ ?_
    simpa [Kdiff] using hQ.2.2.2.2.2 x
  let Y : ∀ l : Fin C, Fin (N l) → Ω₀ → ΩQ → EuclideanSpace ℝ (Fin d) :=
    fun l n ω₀ y ↦ c l n • Kdiff (X l n ω₀) y
  have hY_joint : ∀ l n,
      StronglyMeasurable (fun z : Ω₀ × ΩQ ↦ Y l n z.1 z.2) ∧
      MemLp (fun z : Ω₀ × ΩQ ↦ Y l n z.1 z.2) 2 (P₀.prod PQ) := by
    intro l n
    have hm : StronglyMeasurable (fun z : Ω₀ × ΩQ ↦ Kdiff (X l n z.1) z.2) :=
      hKdiff_meas.comp_measurable ((hX_meas l n).measurable.prodMap measurable_id)
    exact ⟨hm.const_smul (c l n), (hKdiff_L2 l n).const_smul (c l n)⟩
  have hY_L2 : ∀ l n, MemLp (fun z : Ω₀ × ΩQ ↦ Y l n z.1 z.2) 2 (P₀.prod PQ) :=
    fun l n ↦ (hY_joint l n).2
  have hY_meas : ∀ l n ω₀, StronglyMeasurable (Y l n ω₀) := fun l n ω₀ ↦
    (hKdiff_meas.comp_measurable (measurable_const.prodMk measurable_id)).const_smul (c l n)
  have hY_int : ∀ l n ω₀, Integrable (Y l n ω₀) PQ := by
    intro l n ω₀
    refine ((memLp_two_iff_integrable_sq_norm
      (hY_meas l n ω₀).aestronglyMeasurable).mpr ?_).integrable one_le_two
    have hdom : Integrable (fun y ↦ (c l n) ^ 2 * ‖Q (X l n ω₀) y - X l n ω₀‖ ^ 2) PQ :=
      (hQ.2.2.2.1 (X l n ω₀)).const_mul _
    refine hdom.mono' ((continuous_norm.pow 2).comp_aestronglyMeasurable
      (hY_meas l n ω₀).aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Y, Kdiff]
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hY_zero : ∀ l n ω₀, ∫ y, Y l n ω₀ y ∂PQ = 0 := by
    intro l n ω₀
    change ∫ y, c l n • (Q (X l n ω₀) y - X l n ω₀) ∂PQ = 0
    rw [integral_smul, integral_sub (hQ.2.2.1 (X l n ω₀)) (integrable_const _),
      hQ.2.2.2.2.1 (X l n ω₀), integral_const]
    simp
  let PU := Measure.pi fun l : Fin C ↦ Measure.pi fun _ : Fin (N l) ↦ PQ
  let YSum : Ω₀ × (∀ l : Fin C, Fin (N l) → ΩQ) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ ∑ l : Fin C, ∑ n : Fin (N l), Y l n z.1 (z.2 l n)
  have hYSum_L2 : MemLp YSum 2 (P₀.prod PU) :=
    memLp_sum_fun (by norm_num) Finset.univ fun l _ ↦
      memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦
        (memLp_prod_clusterDev l n (hY_joint l n).1 (hY_joint l n).2).2
  have hYSum_zero : ∀ ω₀ : Ω₀, ∫ u : ∀ l : Fin C, Fin (N l) → ΩQ, YSum (ω₀, u) ∂PU = 0 := by
    intro ω₀
    change ∫ u : ∀ l : Fin C, Fin (N l) → ΩQ,
      ∑ l : Fin C, ∑ n : Fin (N l), Y l n ω₀ (u l n) ∂PU = 0
    have hint_ln : ∀ l n, Integrable (fun u : ∀ l' : Fin C, Fin (N l') → ΩQ ↦
        Y l n ω₀ (u l n)) PU := fun l n ↦
      (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ) l n).integrable_comp_of_integrable
        (hY_int l n ω₀)
    rw [integral_finsetSum Finset.univ fun l _ ↦
      integrable_finsetSum Finset.univ fun n _ ↦ hint_ln l n]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun n _ ↦ hint_ln l n]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hmp := measurePreserving_clusterDevEval N (fun _ _ ↦ PQ) l n
    change ∫ u : ∀ l' : Fin C, Fin (N l') → ΩQ, Y l n ω₀ (u l n) ∂PU = 0
    rw [← integral_map hmp.measurable.aemeasurable
      (hmp.map_eq ▸ (hY_meas l n ω₀).aestronglyMeasurable), hmp.map_eq]
    exact hY_zero l n ω₀
  have hrew :
      (fun z : Ω₀ × (∀ l : Fin C, Fin (N l) → ΩQ) ↦
        ‖B z.1 + ∑ l : Fin C, ∑ n : Fin (N l), c l n • Q (X l n z.1) (z.2 l n)‖ ^ 2) =
      fun z : Ω₀ × (∀ l : Fin C, Fin (N l) → ΩQ) ↦ ‖S z.1 + YSum z‖ ^ 2 := by
    ext ⟨ω₀, u⟩
    congr 1
    simp only [S, YSum, Y, Kdiff, smul_sub, Finset.sum_sub_distrib]
    abel_nf
  rw [hrew, integral_prod_add_norm_sq hS_L2 hYSum_L2 hYSum_zero,
    integral_nested_pi_zero_mean_sum_norm_sq Y hY_L2 hY_meas hY_int hY_zero]
  refine add_le_add le_rfl ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hint_sq : Integrable (fun z : Ω₀ × ΩQ ↦ ‖Y l n z.1 z.2‖ ^ 2) (P₀.prod PQ) :=
    (hY_L2 l n).integrable_norm_pow (by norm_num)
  rw [integral_prod _ hint_sq]
  have hinner_bound : ∀ ω₀ : Ω₀,
      ∫ y : ΩQ, ‖Y l n ω₀ y‖ ^ 2 ∂PQ ≤ (c l n) ^ 2 * (q * ‖X l n ω₀‖ ^ 2) := by
    intro ω₀
    have heq : (fun y : ΩQ ↦ ‖Y l n ω₀ y‖ ^ 2) =
        fun y : ΩQ ↦ (c l n) ^ 2 * ‖Q (X l n ω₀) y - X l n ω₀‖ ^ 2 := by
      ext y
      simp only [Y, Kdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [heq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hQ.2.2.2.2.2 (X l n ω₀)) (sq_nonneg _)
  have hint_L : Integrable (fun ω₀ : Ω₀ ↦ ∫ y : ΩQ, ‖Y l n ω₀ y‖ ^ 2 ∂PQ) P₀ :=
    hint_sq.integral_prod_left
  have hint_R : Integrable (fun ω₀ : Ω₀ ↦ (c l n) ^ 2 * (q * ‖X l n ω₀‖ ^ 2)) P₀ :=
    ((hX l n).integrable_norm_pow (by norm_num)).const_mul _ |>.const_mul _
  calc ∫ ω₀ : Ω₀, ∫ y : ΩQ, ‖Y l n ω₀ y‖ ^ 2 ∂PQ ∂P₀
      ≤ ∫ ω₀ : Ω₀, (c l n) ^ 2 * (q * ‖X l n ω₀‖ ^ 2) ∂P₀ :=
        integral_mono hint_L hint_R hinner_bound
    _ = q * ((c l n) ^ 2 * ∫ ω₀ : Ω₀, ‖X l n ω₀‖ ^ 2 ∂P₀) := by
        rw [integral_const_mul, integral_const_mul]
        ring

end TrajectoryAndRoundVariance

end Papers.arxiv_2403_01540
