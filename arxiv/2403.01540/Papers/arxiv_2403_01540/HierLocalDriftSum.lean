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
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2403_01540.HierLocalExpectation
import Papers.arxiv_2403_01540.HierLocalMartingale
import Papers.arxiv_2403_01540.ProbabilityTools
import Papers.arxiv_2403_01540.QHetFedRoundExpectation

/-!
# Trajectory Drift Second-Moment Bounds for `Hier-Local-QSGD`

Establishes the stage-local parameter drift bound (`integral_hierLocalLocalTraj_sub_sq`) and the
summed trajectory drift second-moment bound (`sum_integral_hierLocalDrift_sq`) for
`Hier-Local-QSGD`.

From `IEEEIoTJournal_QHetFed.tex` (`arXiv:2403.01540v1`),
Section III (`Algorithm 2`, `Lemma 1`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_01540

section PrivateHelpers

private lemma sum_fin_ite_lt_eq_prefix {k γ : ℕ} (hk : k ≤ γ) {E : Type*} [AddCommMonoid E]
    (f : Fin γ → E) :
    (∑ j : Fin γ, if j.1 < k then f j else 0) =
      ∑ p : Fin k, f ⟨p.1, lt_of_lt_of_le p.isLt hk⟩ := by
  have hfilt :
      (∑ j : Fin γ, if j.1 < k then f j else 0) =
        ∑ j ∈ (Finset.univ : Finset (Fin γ)).filter (fun j : Fin γ ↦ j.1 < k), f j := by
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

end PrivateHelpers

section HierLocalDriftSum

/-- Stage-local parameter drift second-moment bound for `Hier-Local-QSGD` at device `(l₀, n₀)`,
stage `i₀ : Fin τ`, and local step `kLoc ≤ γ`. -/
theorem integral_hierLocalLocalTraj_sub_sq {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
    {sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d)) {varBound L q₁ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (l₀ : Fin C) (n₀ : Fin (N l₀)) (i₀ : Fin τ) (kLoc : ℕ) (hkLoc : kLoc ≤ γ) :
    ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
      ‖qhetFedLocalTraj (sg l₀ n₀) μ γ
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l₀ i₀.1 (Nat.le_of_lt i₀.isLt))
        (fun p ↦ (ωStage i₀).1 p l₀ n₀) kLoc hkLoc - w₀‖ ^ 2
      ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) ≤
    4 * μ ^ 2 * (i₀ : ℝ) * (γ : ℝ) * (N l₀ : ℝ)⁻¹ *
      (∑ i : Fin τ, if i.1 < i₀.1 then ∑ n : Fin (N l₀), ∑ j : Fin γ,
        ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
          ‖g l₀ n (qhetFedLocalTraj (sg l₀ n) μ γ
            (hierLocalClusterTraj sg Q₁ μ τ γ w₀
              (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
              l₀ i.1 (Nat.le_of_lt i.isLt))
            (fun p ↦ (ωStage i).1 p l₀ n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
          ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) else 0) +
    4 * μ ^ 2 * (kLoc : ℝ) *
      (∑ p : Fin γ, if p.1 < kLoc then
        ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
          ‖g l₀ n₀ (qhetFedLocalTraj (sg l₀ n₀) μ γ
            (hierLocalClusterTraj sg Q₁ μ τ γ w₀
              (fun l' n' r p' ↦ (ωStage r).1 p' l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
              l₀ i₀.1 (Nat.le_of_lt i₀.isLt))
            (fun p' ↦ (ωStage i₀).1 p' l₀ n₀) p.1 (Nat.le_of_lt p.isLt))‖ ^ 2
          ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) else 0) +
    4 * μ ^ 2 * q₁ * (γ : ℝ) * (N l₀ : ℝ)⁻¹ ^ 2 *
      (∑ n : Fin (N l₀), ∑ i : Fin τ, if i.1 < i₀.1 then ∑ j : Fin γ,
        ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
          ‖g l₀ n (qhetFedLocalTraj (sg l₀ n) μ γ
            (hierLocalClusterTraj sg Q₁ μ τ γ w₀
              (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
              l₀ i.1 (Nat.le_of_lt i.isLt))
            (fun p ↦ (ωStage i).1 p l₀ n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
          ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) else 0) +
    2 * (i₀ : ℝ) * (N l₀ : ℝ)⁻¹ * μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound +
    2 * μ ^ 2 * (kLoc : ℝ) * varBound := by
  let PStage : Measure (Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) :=
    Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁
  let wCl : (Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) → Fin C → Fin τ →
      EuclideanSpace ℝ (Fin d) := fun ωStage l i ↦
    hierLocalClusterTraj sg Q₁ μ τ γ w₀
      (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
      l i.1 (Nat.le_of_lt i.isLt)
  let vLoc : (l : Fin C) → Fin (N l) → Fin τ →
      (Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) → Fin γ → EuclideanSpace ℝ (Fin d) :=
    fun l n i ωStage j ↦
      qhetFedLocalTraj (sg l n) μ γ (wCl ωStage l i) (fun p ↦ (ωStage i).1 p l n)
        j.1 (Nat.le_of_lt j.isLt)
  let D₁ : (Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) → EuclideanSpace ℝ (Fin d) :=
    fun ωStage ↦ ∑ i : Fin τ, if i.1 < i₀.1 then
      (N l₀ : ℝ)⁻¹ • ∑ n : Fin (N l₀), ∑ j : Fin γ, g l₀ n (vLoc l₀ n i ωStage j)
    else 0
  let D₂ : (Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) → EuclideanSpace ℝ (Fin d) :=
    fun ωStage ↦ ∑ p : Fin γ, if p.1 < kLoc then g l₀ n₀ (vLoc l₀ n₀ i₀ ωStage p) else 0
  let M₁ : (Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) → EuclideanSpace ℝ (Fin d) :=
    fun ωStage ↦ ∑ i : Fin τ, if i.1 < i₀.1 then ∑ n : Fin (N l₀),
      (N l₀ : ℝ)⁻¹ • (Q₁ (qhetFedLocalTraj (sg l₀ n) μ γ (wCl ωStage l₀ i)
          (fun p ↦ (ωStage i).1 p l₀ n) γ le_rfl - wCl ωStage l₀ i) ((ωStage i).2 l₀ n) +
        μ • ∑ j : Fin γ, g l₀ n (vLoc l₀ n i ωStage j)) else 0
  let M₂ : (Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) → EuclideanSpace ℝ (Fin d) :=
    fun ωStage ↦ -(μ • ∑ p : Fin γ, if p.1 < kLoc then
      (sg l₀ n₀ (vLoc l₀ n₀ i₀ ωStage p) ((ωStage i₀).1 p l₀ n₀) -
        g l₀ n₀ (vLoc l₀ n₀ i₀ ωStage p)) else 0)
  have hDecomp : ∀ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
      qhetFedLocalTraj (sg l₀ n₀) μ γ (wCl ωStage l₀ i₀)
        (fun p ↦ (ωStage i₀).1 p l₀ n₀) kLoc hkLoc - w₀ =
      -(μ • (D₁ ωStage + D₂ ωStage)) + (M₁ ωStage + M₂ ωStage) := by
    intro ωStage
    have hLocSub :
        qhetFedLocalTraj (sg l₀ n₀) μ γ (wCl ωStage l₀ i₀)
          (fun p ↦ (ωStage i₀).1 p l₀ n₀) kLoc hkLoc - wCl ωStage l₀ i₀ =
        -(μ • D₂ ωStage) + M₂ ωStage := by
      rw [qhetFedLocalTraj_eq_sub, sub_sub_cancel_left]
      dsimp only [D₂, M₂]
      rw [← neg_add, ← smul_add]
      congr 2
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> simp [vLoc]
    have hClSub : wCl ωStage l₀ i₀ - w₀ = -(μ • D₁ ωStage) + M₁ ωStage := by
      have hClEq : wCl ωStage l₀ i₀ - w₀ =
          ∑ i : Fin τ, if i.1 < i₀.1 then
            (N l₀ : ℝ)⁻¹ • ∑ n : Fin (N l₀), Q₁ (qhetFedLocalTraj (sg l₀ n) μ γ
              (wCl ωStage l₀ i) (fun p ↦ (ωStage i).1 p l₀ n) γ le_rfl - wCl ωStage l₀ i)
              ((ωStage i).2 l₀ n)
          else 0 := hierLocalClusterTraj_sub_eq sg Q₁ μ τ γ w₀
        (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
        l₀ i₀.1 (Nat.le_of_lt i₀.isLt)
      have hsub : ∀ i : Fin τ,
          (if i.1 < i₀.1 then
            (N l₀ : ℝ)⁻¹ • ∑ n : Fin (N l₀), Q₁ (qhetFedLocalTraj (sg l₀ n) μ γ
              (wCl ωStage l₀ i) (fun p ↦ (ωStage i).1 p l₀ n) γ le_rfl - wCl ωStage l₀ i)
              ((ωStage i).2 l₀ n)
           else 0) +
          (μ • if i.1 < i₀.1 then
            (N l₀ : ℝ)⁻¹ • ∑ n : Fin (N l₀), ∑ j : Fin γ, g l₀ n (vLoc l₀ n i ωStage j)
           else 0) =
          if i.1 < i₀.1 then ∑ n : Fin (N l₀), (N l₀ : ℝ)⁻¹ •
            (Q₁ (qhetFedLocalTraj (sg l₀ n) μ γ (wCl ωStage l₀ i)
              (fun p ↦ (ωStage i).1 p l₀ n) γ le_rfl - wCl ωStage l₀ i) ((ωStage i).2 l₀ n) +
              μ • ∑ j : Fin γ, g l₀ n (vLoc l₀ n i ωStage j))
          else 0 := by
        intro i
        split_ifs
        · simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.smul_sum, smul_comm μ (N l₀ : ℝ)⁻¹]
        · simp
      have hsum_eq : (wCl ωStage l₀ i₀ - w₀) + μ • D₁ ωStage = M₁ ωStage := by
        rw [hClEq]
        dsimp only [D₁, M₁]
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ hsub i
      rw [← hsum_eq]
      abel
    calc qhetFedLocalTraj (sg l₀ n₀) μ γ (wCl ωStage l₀ i₀)
            (fun p ↦ (ωStage i₀).1 p l₀ n₀) kLoc hkLoc - w₀
        = (qhetFedLocalTraj (sg l₀ n₀) μ γ (wCl ωStage l₀ i₀)
            (fun p ↦ (ωStage i₀).1 p l₀ n₀) kLoc hkLoc - wCl ωStage l₀ i₀) +
          (wCl ωStage l₀ i₀ - w₀) := (sub_add_sub_cancel _ _ _).symm
      _ = (-(μ • D₂ ωStage) + M₂ ωStage) + (-(μ • D₁ ωStage) + M₁ ωStage) := by
          rw [hLocSub, hClSub]
      _ = -(μ • (D₁ ωStage + D₂ ωStage)) + (M₁ ωStage + M₂ ωStage) := by
          rw [smul_add, neg_add]
          abel
  have hD₁_L2 : MemLp D₁ 2 PStage :=
    memLp_sum_fun (by norm_num) Finset.univ fun i _ ↦ by
      split_ifs
      · exact (memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦
          memLp_sum_fun (by norm_num) Finset.univ fun j _ ↦
            (memLp_hierLocal_stage_grad Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀
              l₀ n i j).2).const_smul (N l₀ : ℝ)⁻¹
      · exact MemLp.zero
  have hD₂_L2 : MemLp D₂ 2 PStage :=
    memLp_sum_fun (by norm_num) Finset.univ fun p _ ↦ by
      split_ifs
      · exact (memLp_hierLocal_stage_grad Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀
          l₀ n₀ i₀ p).2
      · exact MemLp.zero
  obtain ⟨hM₁_L2, hM₂_L2, hM_le⟩ :=
    integral_hierLocal_stage_plus_local_martingale_sq Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀
      l₀ n₀ i₀ kLoc hkLoc
  have hV_L2 : MemLp (fun ωStage ↦ qhetFedLocalTraj (sg l₀ n₀) μ γ (wCl ωStage l₀ i₀)
      (fun p ↦ (ωStage i₀).1 p l₀ n₀) kLoc hkLoc - w₀) 2 PStage := by
    rw [show (fun ωStage ↦ qhetFedLocalTraj (sg l₀ n₀) μ γ (wCl ωStage l₀ i₀)
        (fun p ↦ (ωStage i₀).1 p l₀ n₀) kLoc hkLoc - w₀) =
        fun ωStage ↦ -(μ • (D₁ ωStage + D₂ ωStage)) + (M₁ ωStage + M₂ ωStage) from
      funext hDecomp]
    exact (((hD₁_L2.add hD₂_L2).const_smul μ).neg).add (hM₁_L2.add hM₂_L2)
  have hM_L2 : MemLp (fun ωStage ↦ M₁ ωStage + M₂ ωStage) 2 PStage := hM₁_L2.add hM₂_L2
  have hpt_split : ∀ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
      ‖qhetFedLocalTraj (sg l₀ n₀) μ γ (wCl ωStage l₀ i₀)
        (fun p ↦ (ωStage i₀).1 p l₀ n₀) kLoc hkLoc - w₀‖ ^ 2 ≤
      4 * μ ^ 2 * ‖D₁ ωStage‖ ^ 2 + 4 * μ ^ 2 * ‖D₂ ωStage‖ ^ 2 +
        2 * ‖M₁ ωStage + M₂ ωStage‖ ^ 2 := by
    intro ωStage
    rw [hDecomp ωStage]
    have h1 := sq_norm_add_le (-(μ • (D₁ ωStage + D₂ ωStage))) (M₁ ωStage + M₂ ωStage)
    have h2 : ‖-(μ • (D₁ ωStage + D₂ ωStage))‖ ^ 2 ≤
        2 * μ ^ 2 * ‖D₁ ωStage‖ ^ 2 + 2 * μ ^ 2 * ‖D₂ ωStage‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact (mul_le_mul_of_nonneg_left (sq_norm_add_le (D₁ ωStage) (D₂ ωStage))
        (sq_nonneg μ)).trans_eq (by ring)
    linarith
  have hI1 : Integrable (fun ωStage ↦ 4 * μ ^ 2 * ‖D₁ ωStage‖ ^ 2) PStage :=
    (hD₁_L2.integrable_norm_pow (by norm_num)).const_mul (4 * μ ^ 2)
  have hI2 : Integrable (fun ωStage ↦ 4 * μ ^ 2 * ‖D₂ ωStage‖ ^ 2) PStage :=
    (hD₂_L2.integrable_norm_pow (by norm_num)).const_mul (4 * μ ^ 2)
  have hI3 : Integrable (fun ωStage ↦ 2 * ‖M₁ ωStage + M₂ ωStage‖ ^ 2) PStage :=
    (hM_L2.integrable_norm_pow (by norm_num)).const_mul 2
  have hI12 : Integrable (fun ωStage ↦
      4 * μ ^ 2 * ‖D₁ ωStage‖ ^ 2 + 4 * μ ^ 2 * ‖D₂ ωStage‖ ^ 2) PStage := hI1.add hI2
  have hInt_RHS : Integrable (fun ωStage ↦
      4 * μ ^ 2 * ‖D₁ ωStage‖ ^ 2 + 4 * μ ^ 2 * ‖D₂ ωStage‖ ^ 2 +
        2 * ‖M₁ ωStage + M₂ ωStage‖ ^ 2) PStage := hI12.add hI3
  have hMain_mono :
      ∫ ωStage, ‖qhetFedLocalTraj (sg l₀ n₀) μ γ (wCl ωStage l₀ i₀)
        (fun p ↦ (ωStage i₀).1 p l₀ n₀) kLoc hkLoc - w₀‖ ^ 2 ∂PStage ≤
      4 * μ ^ 2 * ∫ ωStage, ‖D₁ ωStage‖ ^ 2 ∂PStage +
      4 * μ ^ 2 * ∫ ωStage, ‖D₂ ωStage‖ ^ 2 ∂PStage +
      2 * ∫ ωStage, ‖M₁ ωStage + M₂ ωStage‖ ^ 2 ∂PStage := by
    refine (integral_mono (hV_L2.integrable_norm_pow (by norm_num)) hInt_RHS
      hpt_split).trans_eq ?_
    rw [integral_add hI12 hI3, integral_add hI1 hI2,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hNl0_ne : (N l₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n₀.pos.ne'
  have hD₁_pt : ∀ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
      ‖D₁ ωStage‖ ^ 2 ≤ (i₀ : ℝ) * (γ : ℝ) * (N l₀ : ℝ)⁻¹ *
        ∑ i : Fin τ, if i.1 < i₀.1 then ∑ n : Fin (N l₀), ∑ j : Fin γ,
          ‖g l₀ n (vLoc l₀ n i ωStage j)‖ ^ 2 else 0 := by
    intro ωStage
    let u : Fin τ → EuclideanSpace ℝ (Fin d) := fun i ↦
      (N l₀ : ℝ)⁻¹ • ∑ n : Fin (N l₀), ∑ j : Fin γ, g l₀ n (vLoc l₀ n i ωStage j)
    have hD₁_pref : D₁ ωStage = ∑ r : Fin i₀.1, u ⟨r.1, lt_of_lt_of_le r.isLt i₀.isLt.le⟩ :=
      sum_fin_ite_lt_eq_prefix i₀.isLt.le u
    rw [hD₁_pref]
    have hcs1 := sq_norm_fin_sum_le i₀.1 fun r ↦ u ⟨r.1, lt_of_lt_of_le r.isLt i₀.isLt.le⟩
    have hcs_u : ∀ i : Fin τ, ‖u i‖ ^ 2 ≤ (γ : ℝ) * (N l₀ : ℝ)⁻¹ *
        ∑ n : Fin (N l₀), ∑ j : Fin γ, ‖g l₀ n (vLoc l₀ n i ωStage j)‖ ^ 2 := by
      intro i
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
        mul_pow]
      have hcs_n := sq_norm_fintype_sum_le
        (fun n : Fin (N l₀) ↦ ∑ j : Fin γ, g l₀ n (vLoc l₀ n i ωStage j))
      rw [Fintype.card_fin] at hcs_n
      have hcs_j : (∑ n : Fin (N l₀), ‖∑ j : Fin γ, g l₀ n (vLoc l₀ n i ωStage j)‖ ^ 2) ≤
          (γ : ℝ) * ∑ n : Fin (N l₀), ∑ j : Fin γ, ‖g l₀ n (vLoc l₀ n i ωStage j)‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun n _ ↦ sq_norm_fin_sum_le γ _
      calc ((N l₀ : ℝ)⁻¹) ^ 2 * ‖∑ n : Fin (N l₀), ∑ j : Fin γ, g l₀ n (vLoc l₀ n i ωStage j)‖ ^ 2
          ≤ ((N l₀ : ℝ)⁻¹) ^ 2 * ((N l₀ : ℝ) * ((γ : ℝ) *
              ∑ n : Fin (N l₀), ∑ j : Fin γ, ‖g l₀ n (vLoc l₀ n i ωStage j)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hcs_n.trans (mul_le_mul_of_nonneg_left hcs_j
              (Nat.cast_nonneg _))) (sq_nonneg _)
        _ = (γ : ℝ) * (N l₀ : ℝ)⁻¹ *
              ∑ n : Fin (N l₀), ∑ j : Fin γ, ‖g l₀ n (vLoc l₀ n i ωStage j)‖ ^ 2 := by
            field_simp [hNl0_ne]
    have hback : (∑ r : Fin i₀.1, ‖u ⟨r.1, lt_of_lt_of_le r.isLt i₀.isLt.le⟩‖ ^ 2) =
        ∑ i : Fin τ, if i.1 < i₀.1 then ‖u i‖ ^ 2 else 0 :=
      (sum_fin_ite_lt_eq_prefix i₀.isLt.le fun i ↦ ‖u i‖ ^ 2).symm
    rw [hback] at hcs1
    have hsum_u : (∑ i : Fin τ, if i.1 < i₀.1 then ‖u i‖ ^ 2 else 0) ≤
        (γ : ℝ) * (N l₀ : ℝ)⁻¹ *
          ∑ i : Fin τ, if i.1 < i₀.1 then ∑ n : Fin (N l₀), ∑ j : Fin γ,
            ‖g l₀ n (vLoc l₀ n i ωStage j)‖ ^ 2 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs
      · exact hcs_u i
      · simp
    calc ‖∑ r : Fin i₀.1, u ⟨r.1, lt_of_lt_of_le r.isLt i₀.isLt.le⟩‖ ^ 2
        ≤ ((i₀.1 : ℕ) : ℝ) * ∑ i : Fin τ, if i.1 < i₀.1 then ‖u i‖ ^ 2 else 0 := hcs1
      _ ≤ (i₀ : ℝ) * ((γ : ℝ) * (N l₀ : ℝ)⁻¹ *
            ∑ i : Fin τ, if i.1 < i₀.1 then ∑ n : Fin (N l₀), ∑ j : Fin γ,
              ‖g l₀ n (vLoc l₀ n i ωStage j)‖ ^ 2 else 0) :=
          mul_le_mul_of_nonneg_left hsum_u (Nat.cast_nonneg _)
      _ = (i₀ : ℝ) * (γ : ℝ) * (N l₀ : ℝ)⁻¹ *
            ∑ i : Fin τ, if i.1 < i₀.1 then ∑ n : Fin (N l₀), ∑ j : Fin γ,
              ‖g l₀ n (vLoc l₀ n i ωStage j)‖ ^ 2 else 0 := by ring
  have hint_g : ∀ l n i j, Integrable (fun ωStage ↦
      ‖g l n (vLoc l n i ωStage j)‖ ^ 2) PStage := fun l n i j ↦
    (memLp_hierLocal_stage_grad Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀
      l n i j).2.integrable_norm_pow (by norm_num)
  have hint_D₁_i : ∀ i : Fin τ, Integrable (fun ωStage ↦ if i.1 < i₀.1 then
      ∑ n : Fin (N l₀), ∑ j : Fin γ, ‖g l₀ n (vLoc l₀ n i ωStage j)‖ ^ 2 else 0) PStage := by
    intro i
    split_ifs
    · exact integrable_finsetSum Finset.univ fun n _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_g l₀ n i j
    · exact integrable_zero _ _ _
  have hD₁_int :
      ∫ ωStage, ‖D₁ ωStage‖ ^ 2 ∂PStage ≤
      (i₀ : ℝ) * (γ : ℝ) * (N l₀ : ℝ)⁻¹ *
        (∑ i : Fin τ, if i.1 < i₀.1 then ∑ n : Fin (N l₀), ∑ j : Fin γ,
          ∫ ωStage, ‖g l₀ n (vLoc l₀ n i ωStage j)‖ ^ 2 ∂PStage else 0) := by
    refine (integral_mono (hD₁_L2.integrable_norm_pow (by norm_num))
      ((integrable_finsetSum Finset.univ fun i _ ↦ hint_D₁_i i).const_mul _)
      hD₁_pt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_D₁_i i]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [integral_finsetSum Finset.univ fun n _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hint_g l₀ n i j]
      exact Finset.sum_congr rfl fun n _ ↦
        integral_finsetSum Finset.univ fun j _ ↦ hint_g l₀ n i j
    · exact integral_zero _ _
  have hD₂_pt : ∀ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
      ‖D₂ ωStage‖ ^ 2 ≤ (kLoc : ℝ) *
        ∑ p : Fin γ, if p.1 < kLoc then ‖g l₀ n₀ (vLoc l₀ n₀ i₀ ωStage p)‖ ^ 2 else 0 := by
    intro ωStage
    have hD₂_pref : D₂ ωStage = ∑ r : Fin kLoc,
        g l₀ n₀ (vLoc l₀ n₀ i₀ ωStage ⟨r.1, lt_of_lt_of_le r.isLt hkLoc⟩) :=
      sum_fin_ite_lt_eq_prefix hkLoc fun p ↦ g l₀ n₀ (vLoc l₀ n₀ i₀ ωStage p)
    rw [hD₂_pref]
    have hcs := sq_norm_fin_sum_le kLoc fun r ↦
      g l₀ n₀ (vLoc l₀ n₀ i₀ ωStage ⟨r.1, lt_of_lt_of_le r.isLt hkLoc⟩)
    exact hcs.trans_eq (congrArg ((kLoc : ℝ) * ·)
      (sum_fin_ite_lt_eq_prefix hkLoc fun p ↦ ‖g l₀ n₀ (vLoc l₀ n₀ i₀ ωStage p)‖ ^ 2).symm)
  have hint_D₂_p : ∀ p : Fin γ, Integrable (fun ωStage ↦ if p.1 < kLoc then
      ‖g l₀ n₀ (vLoc l₀ n₀ i₀ ωStage p)‖ ^ 2 else 0) PStage := by
    intro p
    split_ifs
    · exact hint_g l₀ n₀ i₀ p
    · exact integrable_zero _ _ _
  have hD₂_int :
      ∫ ωStage, ‖D₂ ωStage‖ ^ 2 ∂PStage ≤ (kLoc : ℝ) *
        (∑ p : Fin γ, if p.1 < kLoc then
          ∫ ωStage, ‖g l₀ n₀ (vLoc l₀ n₀ i₀ ωStage p)‖ ^ 2 ∂PStage else 0) := by
    refine (integral_mono (hD₂_L2.integrable_norm_pow (by norm_num))
      ((integrable_finsetSum Finset.univ fun p _ ↦ hint_D₂_p p).const_mul _)
      hD₂_pt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun p _ ↦ hint_D₂_p p]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs
    · rfl
    · exact integral_zero _ _
  have hComb := hMain_mono.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hD₁_int (by positivity))
    (mul_le_mul_of_nonneg_left hD₂_int (by positivity)))
    (mul_le_mul_of_nonneg_left hM_le zero_le_two))
  exact hComb.trans_eq (by ring)

/-- Summed parameter drift second moment across all clusters, devices, stages, and local steps
`(l₀, n₀, i₀, j₀)` for one round of `Hier-Local-QSGD`. -/
theorem sum_integral_hierLocalDrift_sq {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
    (hN : ∀ l : Fin C, 0 < N l)
    {sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d)) {varBound L q₁ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    (∑ l₀ : Fin C, ∑ n₀ : Fin (N l₀), ∑ i₀ : Fin τ, ∑ j₀ : Fin γ,
      ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
        ‖qhetFedLocalTraj (sg l₀ n₀) μ γ
          (hierLocalClusterTraj sg Q₁ μ τ γ w₀
            (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
            l₀ i₀.1 (Nat.le_of_lt i₀.isLt))
          (fun p ↦ (ωStage i₀).1 p l₀ n₀) j₀.1 (Nat.le_of_lt j₀.isLt) - w₀‖ ^ 2
        ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁)) ≤
    μ ^ 2 * (2 * (γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) + 2 * (γ : ℝ) * ((γ : ℝ) - 1) +
        4 * q₁ * (τ : ℝ) * (γ : ℝ) ^ 2 * maxInvClusterSize N) *
      (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ,
        ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
          ‖g l n (qhetFedLocalTraj (sg l n) μ γ
            (hierLocalClusterTraj sg Q₁ μ τ γ w₀
              (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
              l i.1 (Nat.le_of_lt i.isLt))
            (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt))‖ ^ 2
          ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁)) +
    μ ^ 2 * ((C : ℝ) * (1 + 2 * q₁) * (γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) +
        (totalDevices N : ℝ) * (τ : ℝ) * (γ : ℝ) * ((γ : ℝ) - 1)) * varBound := by
  let PStage : Measure (Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) :=
    Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁
  let vLoc : (l : Fin C) → Fin (N l) → Fin τ →
      (Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) → Fin γ → EuclideanSpace ℝ (Fin d) :=
    fun l n i ωStage j ↦
      qhetFedLocalTraj (sg l n) μ γ
        (hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n' r p ↦ (ωStage r).1 p l' n') (fun l' n' r ↦ (ωStage r).2 l' n')
          l i.1 (Nat.le_of_lt i.isLt))
        (fun p ↦ (ωStage i).1 p l n) j.1 (Nat.le_of_lt j.isLt)
  let G : (l : Fin C) → Fin (N l) → Fin τ → Fin γ → ℝ := fun l n i j ↦
    ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
      ‖g l n (vLoc l n i ωStage j)‖ ^ 2 ∂PStage
  have hG_nn : ∀ l n i j, 0 ≤ G l n i j := fun l n i j ↦
    integral_nonneg fun _ ↦ sq_nonneg _
  have hq₁ : 0 ≤ q₁ := hQ₁.1
  have hNl_ne : ∀ l : Fin C, (N l : ℝ) ≠ 0 := fun l ↦ Nat.cast_ne_zero.mpr (hN l).ne'
  have hpt : ∀ (l₀ : Fin C) (n₀ : Fin (N l₀)) (i₀ : Fin τ) (j₀ : Fin γ),
      ∫ ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁,
        ‖vLoc l₀ n₀ i₀ ωStage j₀ - w₀‖ ^ 2 ∂PStage ≤
      4 * μ ^ 2 * (i₀ : ℝ) * (γ : ℝ) * (N l₀ : ℝ)⁻¹ *
        (∑ i : Fin τ, if i.1 < i₀.1 then ∑ n : Fin (N l₀), ∑ j : Fin γ, G l₀ n i j else 0) +
      4 * μ ^ 2 * (j₀ : ℝ) *
        (∑ p : Fin γ, if p.1 < j₀.1 then G l₀ n₀ i₀ p else 0) +
      4 * μ ^ 2 * q₁ * (γ : ℝ) * (N l₀ : ℝ)⁻¹ ^ 2 *
        (∑ n : Fin (N l₀), ∑ i : Fin τ, if i.1 < i₀.1 then ∑ j : Fin γ, G l₀ n i j else 0) +
      2 * (i₀ : ℝ) * (N l₀ : ℝ)⁻¹ * μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound +
      2 * μ ^ 2 * (j₀ : ℝ) * varBound := fun l₀ n₀ i₀ j₀ ↦
    integral_hierLocalLocalTraj_sub_sq Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ w₀ l₀ n₀ i₀
      j₀.1 (Nat.le_of_lt j₀.isLt)
  have hsum_all := Finset.sum_le_sum (s := Finset.univ) fun (l₀ : Fin C) _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun (n₀ : Fin (N l₀)) _ ↦
      Finset.sum_le_sum (s := Finset.univ) fun (i₀ : Fin τ) _ ↦
        Finset.sum_le_sum (s := Finset.univ) fun (j₀ : Fin γ) _ ↦ hpt l₀ n₀ i₀ j₀
  simp_rw [Finset.sum_add_distrib] at hsum_all
  have hT1 :
      (∑ l₀ : Fin C, ∑ _n₀ : Fin (N l₀), ∑ i₀ : Fin τ, ∑ _j₀ : Fin γ,
        4 * μ ^ 2 * (i₀ : ℝ) * (γ : ℝ) * (N l₀ : ℝ)⁻¹ *
          (∑ i : Fin τ, if i.1 < i₀.1 then ∑ n : Fin (N l₀), ∑ j : Fin γ, G l₀ n i j else 0)) ≤
      2 * μ ^ 2 * (γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) *
        (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ, G l n i j) := by
    have hcl : ∀ l₀ : Fin C,
        (∑ _n₀ : Fin (N l₀), ∑ i₀ : Fin τ, ∑ _j₀ : Fin γ,
          4 * μ ^ 2 * (i₀ : ℝ) * (γ : ℝ) * (N l₀ : ℝ)⁻¹ *
            (∑ i : Fin τ, if i.1 < i₀.1 then ∑ n : Fin (N l₀), ∑ j : Fin γ,
              G l₀ n i j else 0)) ≤
        2 * μ ^ 2 * (γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) *
          (∑ n : Fin (N l₀), ∑ i : Fin τ, ∑ j : Fin γ, G l₀ n i j) := by
      intro l₀
      let F : Fin τ → ℝ := fun i ↦ ∑ n : Fin (N l₀), ∑ j : Fin γ, G l₀ n i j
      have hF_nn : ∀ i, 0 ≤ F i := fun i ↦
        Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦ hG_nn l₀ n i j
      have hrew :
          (∑ _n₀ : Fin (N l₀), ∑ i₀ : Fin τ, ∑ _j₀ : Fin γ,
            4 * μ ^ 2 * (i₀ : ℝ) * (γ : ℝ) * (N l₀ : ℝ)⁻¹ *
              (∑ i : Fin τ, if i.1 < i₀.1 then F i else 0)) =
          4 * μ ^ 2 * (γ : ℝ) ^ 2 *
            (∑ i₀ : Fin τ, (i₀ : ℝ) * ∑ i : Fin τ, if i.1 < i₀.1 then F i else 0) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
        field_simp [hNl_ne l₀]
      rw [hrew]
      have htri := mul_le_mul_of_nonneg_left (sum_fin_mul_lt_sum_le τ hF_nn)
        (by positivity : 0 ≤ 4 * μ ^ 2 * (γ : ℝ) ^ 2)
      refine htri.trans_eq ?_
      have hcomm : (∑ i : Fin τ, F i) =
          ∑ n : Fin (N l₀), ∑ i : Fin τ, ∑ j : Fin γ, G l₀ n i j := Finset.sum_comm
      rw [hcomm]
      ring
    exact (Finset.sum_le_sum fun l₀ _ ↦ hcl l₀).trans_eq (Finset.mul_sum _ _ _).symm
  have hT2 :
      (∑ l₀ : Fin C, ∑ n₀ : Fin (N l₀), ∑ i₀ : Fin τ, ∑ j₀ : Fin γ,
        4 * μ ^ 2 * (j₀ : ℝ) * (∑ p : Fin γ, if p.1 < j₀.1 then G l₀ n₀ i₀ p else 0)) ≤
      2 * μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) *
        (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ, G l n i j) := by
    have hstep : ∀ (l₀ : Fin C) (n₀ : Fin (N l₀)) (i₀ : Fin τ),
        (∑ j₀ : Fin γ, 4 * μ ^ 2 * (j₀ : ℝ) *
          (∑ p : Fin γ, if p.1 < j₀.1 then G l₀ n₀ i₀ p else 0)) ≤
        2 * μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) * (∑ j : Fin γ, G l₀ n₀ i₀ j) := by
      intro l₀ n₀ i₀
      have hrew :
          (∑ j₀ : Fin γ, 4 * μ ^ 2 * (j₀ : ℝ) *
            (∑ p : Fin γ, if p.1 < j₀.1 then G l₀ n₀ i₀ p else 0)) =
          4 * μ ^ 2 * (∑ j₀ : Fin γ, (j₀ : ℝ) *
            (∑ p : Fin γ, if p.1 < j₀.1 then G l₀ n₀ i₀ p else 0)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j₀ _ ↦ by ring
      rw [hrew]
      exact (mul_le_mul_of_nonneg_left
        (sum_fin_mul_lt_sum_le γ (hG_nn l₀ n₀ i₀))
        (by positivity : 0 ≤ 4 * μ ^ 2)).trans_eq (by ring)
    have hs := Finset.sum_le_sum (s := Finset.univ) fun (l₀ : Fin C) _ ↦
      Finset.sum_le_sum (s := Finset.univ) fun (n₀ : Fin (N l₀)) _ ↦
        Finset.sum_le_sum (s := Finset.univ) fun (i₀ : Fin τ) _ ↦ hstep l₀ n₀ i₀
    refine hs.trans_eq ?_
    simp_rw [← Finset.mul_sum]
  have hT3 :
      (∑ l₀ : Fin C, ∑ _n₀ : Fin (N l₀), ∑ i₀ : Fin τ, ∑ _j₀ : Fin γ,
        4 * μ ^ 2 * q₁ * (γ : ℝ) * (N l₀ : ℝ)⁻¹ ^ 2 *
          (∑ n : Fin (N l₀), ∑ i : Fin τ, if i.1 < i₀.1 then ∑ j : Fin γ,
            G l₀ n i j else 0)) ≤
      4 * μ ^ 2 * q₁ * (τ : ℝ) * (γ : ℝ) ^ 2 * maxInvClusterSize N *
        (∑ l : Fin C, ∑ n : Fin (N l), ∑ i : Fin τ, ∑ j : Fin γ, G l n i j) := by
    have hcl : ∀ l₀ : Fin C,
        (∑ _n₀ : Fin (N l₀), ∑ i₀ : Fin τ, ∑ _j₀ : Fin γ,
          4 * μ ^ 2 * q₁ * (γ : ℝ) * (N l₀ : ℝ)⁻¹ ^ 2 *
            (∑ n : Fin (N l₀), ∑ i : Fin τ, if i.1 < i₀.1 then ∑ j : Fin γ,
              G l₀ n i j else 0)) ≤
        4 * μ ^ 2 * q₁ * (τ : ℝ) * (γ : ℝ) ^ 2 * maxInvClusterSize N *
          (∑ n : Fin (N l₀), ∑ i : Fin τ, ∑ j : Fin γ, G l₀ n i j) := by
      intro l₀
      let F : Fin τ → ℝ := fun i ↦ ∑ n : Fin (N l₀), ∑ j : Fin γ, G l₀ n i j
      have hF_nn : ∀ i, 0 ≤ F i := fun i ↦
        Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦ hG_nn l₀ n i j
      have hswap : ∀ i₀ : Fin τ,
          (∑ n : Fin (N l₀), ∑ i : Fin τ, if i.1 < i₀.1 then ∑ j : Fin γ, G l₀ n i j else 0) =
          ∑ i : Fin τ, if i.1 < i₀.1 then F i else 0 := by
        intro i₀
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by
          split_ifs <;> simp [F]
      simp_rw [hswap]
      have hrew :
          (∑ _n₀ : Fin (N l₀), ∑ i₀ : Fin τ, ∑ _j₀ : Fin γ,
            4 * μ ^ 2 * q₁ * (γ : ℝ) * (N l₀ : ℝ)⁻¹ ^ 2 *
              (∑ i : Fin τ, if i.1 < i₀.1 then F i else 0)) =
          4 * μ ^ 2 * q₁ * (γ : ℝ) ^ 2 * (N l₀ : ℝ)⁻¹ *
            (∑ i₀ : Fin τ, ∑ i : Fin τ, if i.1 < i₀.1 then F i else 0) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
        field_simp [hNl_ne l₀]
      rw [hrew]
      have htri := mul_le_mul_of_nonneg_left (sum_fin_lt_sum_le τ hF_nn)
        (by positivity : 0 ≤ 4 * μ ^ 2 * q₁ * (γ : ℝ) ^ 2 * (N l₀ : ℝ)⁻¹)
      have hsum_nn : 0 ≤ (τ : ℝ) * ∑ i : Fin τ, F i :=
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ hF_nn i)
      have hinv := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (inv_le_maxInvClusterSize N l₀)
          (by positivity : 0 ≤ 4 * μ ^ 2 * q₁ * (γ : ℝ) ^ 2)) hsum_nn
      refine (htri.trans hinv).trans_eq ?_
      have hcomm : (∑ i : Fin τ, F i) =
          ∑ n : Fin (N l₀), ∑ i : Fin τ, ∑ j : Fin γ, G l₀ n i j := Finset.sum_comm
      rw [hcomm]
      ring
    exact (Finset.sum_le_sum fun l₀ _ ↦ hcl l₀).trans_eq (Finset.mul_sum _ _ _).symm
  have hT4 :
      (∑ l₀ : Fin C, ∑ _n₀ : Fin (N l₀), ∑ i₀ : Fin τ, ∑ _j₀ : Fin γ,
        2 * (i₀ : ℝ) * (N l₀ : ℝ)⁻¹ * μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound) =
      μ ^ 2 * ((C : ℝ) * (1 + 2 * q₁) * (γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1)) * varBound := by
    have hcl : ∀ l₀ : Fin C,
        (∑ _n₀ : Fin (N l₀), ∑ i₀ : Fin τ, ∑ _j₀ : Fin γ,
          2 * (i₀ : ℝ) * (N l₀ : ℝ)⁻¹ * μ ^ 2 * (γ : ℝ) * (1 + 2 * q₁) * varBound) =
        μ ^ 2 * ((1 + 2 * q₁) * (γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1)) * varBound := by
      intro l₀
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hrew :
          (∑ i₀ : Fin τ, (γ : ℝ) * (2 * (i₀ : ℝ) * (N l₀ : ℝ)⁻¹ * μ ^ 2 * (γ : ℝ) *
            (1 + 2 * q₁) * varBound)) =
          (2 * (N l₀ : ℝ)⁻¹ * μ ^ 2 * (γ : ℝ) ^ 2 * (1 + 2 * q₁) * varBound) *
            ∑ i₀ : Fin τ, (i₀ : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₀ _ ↦ by ring
      rw [hrew, sum_fin_cast_eq]
      field_simp [hNl_ne l₀]
    simp_rw [hcl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hT5 :
      (∑ l₀ : Fin C, ∑ _n₀ : Fin (N l₀), ∑ _i₀ : Fin τ, ∑ j₀ : Fin γ,
        2 * μ ^ 2 * (j₀ : ℝ) * varBound) =
      μ ^ 2 * ((totalDevices N : ℝ) * (τ : ℝ) * (γ : ℝ) * ((γ : ℝ) - 1)) * varBound := by
    have hstep :
        (∑ j₀ : Fin γ, 2 * μ ^ 2 * (j₀ : ℝ) * varBound) =
        μ ^ 2 * ((γ : ℝ) * ((γ : ℝ) - 1)) * varBound := by
      have hrew : (∑ j₀ : Fin γ, 2 * μ ^ 2 * (j₀ : ℝ) * varBound) =
          (2 * μ ^ 2 * varBound) * ∑ j₀ : Fin γ, (j₀ : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j₀ _ ↦ by ring
      rw [hrew, sum_fin_cast_eq]
      ring
    simp_rw [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have htot : (∑ l₀ : Fin C, (N l₀ : ℝ)) = (totalDevices N : ℝ) := by
      rw [totalDevices_def, Nat.cast_sum]
    rw [← Finset.sum_mul, htot]
    ring
  have hFin := hsum_all.trans (add_le_add (add_le_add (add_le_add (add_le_add hT1 hT2) hT3)
    hT4.le) hT5.le)
  exact hFin.trans_eq (by ring)

end HierLocalDriftSum

end Papers.arxiv_2403_01540
