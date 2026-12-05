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
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2403_01540.QHetFedProbability
public import Papers.arxiv_2403_01540.SystemAndAlgorithms

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2403_01540.ConvergenceQHetFedOneRound
import Papers.arxiv_2403_01540.ProbabilityTools
import Papers.arxiv_2403_01540.QHetFedOneRoundDescent
import Papers.arxiv_2403_01540.QHetFedRoundExpectation
import Papers.arxiv_2403_01540.QHetFedSeqGrowth
import Papers.arxiv_2403_01540.QHetFedSeqRegularity

/-!
# Multi-Round Convergence Theorem for `QHetFed`

Formalizes Theorem 1 of `arXiv:2403.01540v1`: the `T`-round expected optimality gap contraction
and steady-state error bound for `QHetFed` under the repaired learning-rate conditions
`qhetFedStepCond1Repaired` and `qhetFedStepCond2Repaired` and repaired steady-state error
`qhetFedErrorRepaired`, for deterministic initialization (`qhetFed_convergence_sum`,
`qhetFed_convergence`), random initialization (`qhetFed_convergence_randomInit`), and the
infinite-horizon product-measure trajectory (`qhetFed_convergence_iter`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_01540

section Theorem1Convergence

private lemma qhetFedErrorRepaired_nonneg {C N : ℕ} {L μ varBound q₁ q₂ Gsq : ℝ}
    (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hv : 0 ≤ varBound) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hG : 0 ≤ Gsq)
    (τ γ : ℕ) :
    0 ≤ qhetFedErrorRepaired C N L μ varBound 1 q₁ q₂ Gsq τ γ := by
  rw [qhetFedErrorRepaired_def]
  have hτ1 : (0 : ℝ) ≤ (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) := by
    rcases eq_or_lt_of_le (Nat.zero_le τ) with rfl | hτ_pos
    · simp
    · have h1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ_pos
      positivity
  have hγ1 : (0 : ℝ) ≤ (γ : ℝ) * ((γ : ℝ) - 1) := by
    rcases eq_or_lt_of_le (Nat.zero_le γ) with rfl | hγ_pos
    · simp
    · have h1 : (1 : ℝ) ≤ (γ : ℝ) := Nat.one_le_cast.mpr hγ_pos
      positivity
  have heq :
      (L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) =
      ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁)) *
        ((τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ))) := by ring
  rw [heq]
  positivity

/-- Multi-round geometric-sum optimality gap bound for `QHetFed` (valid for all `0 ≤ δ ≤ L`). -/
theorem qhetFed_convergence_sum {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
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
    (hcond1 : qhetFedStepCond1Repaired N L μ q₁ q₂ τ γ)
    (hcond2 : qhetFedStepCond2Repaired N L μ q₁ q₂ τ γ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂,
      (F (qhetFedIterFin sg Q₁ Q₂ μ τ γ T w₀ ω T le_rfl) - FStar)
      ∂(qhetFedSeqMeasure N τ γ T Pξ PQ₁ PQ₂) ≤
    (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T * (F w₀ - FStar) +
      (∑ t ∈ Finset.range T, (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ t) *
        qhetFedErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ := by
  let c : ℝ := 1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ
  let e : ℝ := qhetFedErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ
  have hc : 0 ≤ c :=
    qhetFed_contraction_nonneg_of_cond2 hC hsmoothF.nonneg hμ hδL hQ₁.1 hQ₂.1 hcond2
  have he_nn : 0 ≤ e := qhetFedErrorRepaired_nonneg hsmoothF.nonneg hμ
    (hsg ⟨0, hC⟩ ⟨0, hN ⟨0, hC⟩⟩).1 hQ₁.1 hQ₂.1 hhet.1 τ γ
  cases T with
  | zero =>
    simp_rw [qhetFedIterFin_zero]
    rw [integral_const, probReal_univ]
    simp
  | succ m =>
    let PSeq := qhetFedSeqMeasure N τ γ (m + 1) Pξ PQ₁ PQ₂
    let PRound := qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂
    let x : ℕ → ℝ := fun k ↦
      if hk : k ≤ m + 1 then
        ∫ ω, (F (qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω k hk) - FStar) ∂PSeq
      else 0
    have hx_step : ∀ k, x (k + 1) ≤ c * x k + e := by
      intro k
      by_cases hk : k + 1 ≤ m + 1
      · have hk' : k ≤ m + 1 := Nat.le_of_succ_le hk
        dsimp only [x]
        split_ifs
        let kFin : Fin (m + 1) := ⟨k, hk⟩
        let W : QHetFedSeqSpace C N τ γ (m + 1) Ωξ ΩQ₁ ΩQ₂ → EuclideanSpace ℝ (Fin d) :=
          fun ω ↦ qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω k hk'
        obtain ⟨hW_meas, hW_L2⟩ :=
          memLp_qhetFedIterFin Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ (m + 1) w₀ k hk'
        obtain ⟨hW1_meas, hW1_L2⟩ :=
          memLp_qhetFedIterFin Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ (m + 1) w₀ (k + 1) hk
        have hW_indep : ∀ ω u, W (Function.update ω kFin u) = W ω := fun ω u ↦
          qhetFedIterFin_indep sg Q₁ Q₂ μ τ γ (m + 1) w₀ k hk' _ _ fun t ht ↦
            Function.update_of_ne (Fin.ne_of_lt ht) u ω
        let K : EuclideanSpace ℝ (Fin d) → QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ → ℝ :=
          fun w u ↦ F (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w u) - FStar
        let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ ∫ u, K w u ∂PRound
        have hint_K : Integrable (fun ω ↦ K (W ω) (ω kFin)) PSeq := by
          simpa [K, W, kFin, qhetFedIterFin_succ] using
            integrable_loss_sub_of_memLp_two hsmoothF FStar hW1_meas hW1_L2
        have hstep := integral_comp_fin_step kFin hW_indep (K := K) (ψ := ψ)
          hint_K (fun _ ↦ rfl)
        have hψ_bound : ∀ w, ψ w ≤ c * (F w - FStar) + e := by
          intro w
          dsimp only [ψ, K]
          rw [integral_sub
            (integrable_loss_qhetFedRoundAt Pξ PQ₁ PQ₂ hsmoothF Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ w)
            (integrable_const FStar), integral_const, probReal_univ, smul_eq_mul, one_mul]
          exact qhetFed_oneRound_pl_descent Pξ PQ₁ PQ₂ hC hN Q₁ Q₂ hsmoothF hsg hQ₁ hQ₂
            hg_lip hhet hpl hμ τ γ hcond1 hcond2 w
        have hint_FW : Integrable (fun ω ↦ F (W ω) - FStar) PSeq :=
          integrable_loss_sub_of_memLp_two hsmoothF FStar hW_meas hW_L2
        have hint_rhs : Integrable (fun ω ↦ c * (F (W ω) - FStar) + e) PSeq :=
          (hint_FW.const_mul c).add (integrable_const e)
        have hint_ψ : Integrable (fun ω ↦ ψ (W ω)) PSeq := by
          refine hint_rhs.mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
          · have hsm_psi : StronglyMeasurable ψ := by
              have hK_sm := hsmoothF.continuous.comp_stronglyMeasurable
                (qhetFedRoundAt_joint_sm Q₁ Q₂ (fun l n ↦ (hsg l n).2.1) hQ₁.2.1 hQ₂.2.1 μ τ γ)
              exact (hK_sm.sub stronglyMeasurable_const).integral_prod_right'
            exact (hsm_psi.comp_measurable hW_meas.measurable).aestronglyMeasurable
          · rw [Real.norm_of_nonneg (integral_nonneg fun u ↦
              sub_nonneg.mpr (hpl.le_apply (qhetFedRoundAt sg Q₁ Q₂ μ τ γ (W ω) u)))]
            exact hψ_bound (W ω)
        have hLHS_eq :
            ∫ ω, (F (qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω (k + 1) hk) - FStar) ∂PSeq =
            ∫ ω, K (W ω) (ω kFin) ∂PSeq := rfl
        calc ∫ ω, (F (qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω (k + 1) hk) - FStar) ∂PSeq
            = ∫ ω, ψ (W ω) ∂PSeq := hLHS_eq.trans hstep
          _ ≤ ∫ ω, (c * (F (W ω) - FStar) + e) ∂PSeq :=
              integral_mono hint_ψ hint_rhs fun ω ↦ hψ_bound (W ω)
          _ = c * ∫ ω, (F (W ω) - FStar) ∂PSeq + e := by
              rw [integral_add (hint_FW.const_mul c) (integrable_const e),
                integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      · dsimp only [x]
        split_ifs with hk0
        · have hnn : 0 ≤ ∫ ω,
              (F (qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω k hk0) - FStar) ∂PSeq :=
            integral_nonneg fun ω ↦ sub_nonneg.mpr (hpl.le_apply _)
          nlinarith
        · rw [mul_zero, zero_add]
          exact he_nn
    have hrec := affine_recurrence_le c e hc hx_step (m + 1)
    have hxm : x (m + 1) = ∫ ω,
        (F (qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω (m + 1) le_rfl) - FStar) ∂PSeq := by
      have hm1 : m + 1 ≤ m + 1 := le_rfl
      dsimp only [x]
      split_ifs
      rfl
    have hx0 : x 0 = F w₀ - FStar := by
      have h0 : 0 ≤ m + 1 := Nat.zero_le _
      dsimp only [x]
      split_ifs
      simp_rw [qhetFedIterFin_zero]
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hxm, hx0] at hrec
    exact hrec

/-- Theorem 1: closed-form `T`-round optimality gap bound for
`QHetFed` under the repaired learning-rate conditions `qhetFedStepCond1Repaired` and
`qhetFedStepCond2Repaired`:
`E[F(w_T)] - F* ≤ c^T (F(w_0) - F*) + ((1 - c^T) / (1 - c)) e_rep`. -/
theorem qhetFed_convergence {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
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
    (hc_lt : 1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ < 1)
    (hcond1 : qhetFedStepCond1Repaired N L μ q₁ q₂ τ γ)
    (hcond2 : qhetFedStepCond2Repaired N L μ q₁ q₂ τ γ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂,
      (F (qhetFedIterFin sg Q₁ Q₂ μ τ γ T w₀ ω T le_rfl) - FStar)
      ∂(qhetFedSeqMeasure N τ γ T Pξ PQ₁ PQ₂) ≤
    (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T * (F w₀ - FStar) +
      ((1 - (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T) /
        (1 - (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ))) *
        qhetFedErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ := by
  have hsum := qhetFed_convergence_sum Pξ PQ₁ PQ₂ hC hN Q₁ Q₂ hsmoothF hsg hQ₁ hQ₂ hg_lip
    hhet hpl hδL hμ τ γ T hcond1 hcond2 w₀
  rwa [sum_range_pow_eq_div hc_lt T] at hsum

/-- Theorem 1 for any non-constant `L`-smooth objective `F`
attaining a global minimum `F* = F(w*)`: derives `δ ≤ L` automatically via
`pl_const_le_smoothness`. -/
theorem qhetFed_convergence_of_isMin {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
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
    (hc_lt : 1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ < 1)
    (hcond1 : qhetFedStepCond1Repaired N L μ q₁ q₂ τ γ)
    (hcond2 : qhetFedStepCond2Repaired N L μ q₁ q₂ τ γ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂,
      (F (qhetFedIterFin sg Q₁ Q₂ μ τ γ T w₀ ω T le_rfl) - F wStar)
      ∂(qhetFedSeqMeasure N τ γ T Pξ PQ₁ PQ₂) ≤
    (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T * (F w₀ - F wStar) +
      ((1 - (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T) /
        (1 - (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ))) *
        qhetFedErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ :=
  qhetFed_convergence Pξ PQ₁ PQ₂ hC hN Q₁ Q₂ hsmoothF hsg hQ₁ hQ₂ hg_lip hhet hpl
    (pl_const_le_smoothness hsmoothF hmin hpl.two_mul_sub_le_norm_sq hnonconst)
    hμ τ γ T hc_lt hcond1 hcond2 w₀

/-- Theorem 1 with a random initial model `W₀ : Ω₀ → ℝ^d` (`MemLp 2 P₀`):
`E[F(w_T)] - F* ≤ c^T (E[F(w_0)] - F*) + ((1 - c^T) / (1 - c)) e_rep`. -/
theorem qhetFed_convergence_randomInit {d C : ℕ} {N : Fin C → ℕ} {Ω₀ Ωξ ΩQ₁ ΩQ₂ : Type*}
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
    (hc_lt : 1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ < 1)
    (hcond1 : qhetFedStepCond1Repaired N L μ q₁ q₂ τ γ)
    (hcond2 : qhetFedStepCond2Repaired N L μ q₁ q₂ τ γ)
    {W₀ : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hW₀_meas : StronglyMeasurable W₀) (hW₀_L2 : MemLp W₀ 2 P₀) :
    ∫ z : Ω₀ × QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂,
      (F (qhetFedIterFin sg Q₁ Q₂ μ τ γ T (W₀ z.1) z.2 T le_rfl) - FStar)
      ∂(P₀.prod (qhetFedSeqMeasure N τ γ T Pξ PQ₁ PQ₂)) ≤
    (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T * (∫ ω₀ : Ω₀, (F (W₀ ω₀) - FStar) ∂P₀) +
      ((1 - (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T) /
        (1 - (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ))) *
        qhetFedErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ := by
  let PSeq := qhetFedSeqMeasure N τ γ T Pξ PQ₁ PQ₂
  let c : ℝ := 1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ
  let e : ℝ := qhetFedErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ
  have hc_nn : 0 ≤ c :=
    qhetFed_contraction_nonneg_of_cond2 hC hsmoothF.nonneg hμ hδL hQ₁.1 hQ₂.1 hcond2
  have hIter_joint : ∀ k (hk : k ≤ T),
      StronglyMeasurable (fun z : Ω₀ × QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂ ↦
        qhetFedIterFin sg Q₁ Q₂ μ τ γ T (W₀ z.1) z.2 k hk) ∧
      MemLp (fun z : Ω₀ × QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂ ↦
        qhetFedIterFin sg Q₁ Q₂ μ τ γ T (W₀ z.1) z.2 k hk) 2 (P₀.prod PSeq) := by
    obtain ⟨A, B, hA, hB, hgrowth⟩ :=
      qhetFedRoundAt_sq_norm_growth Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ
    have hK_sm := qhetFedRoundAt_joint_sm Q₁ Q₂ (fun l n ↦ (hsg l n).2.1) hQ₁.2.1 hQ₂.2.1 μ τ γ
    intro k hk
    induction k with
    | zero =>
      simp_rw [qhetFedIterFin_zero]
      exact ⟨hW₀_meas.comp_measurable measurable_fst, hW₀_L2.comp_fst PSeq⟩
    | succ k ih =>
      obtain ⟨ih_m, ih_2⟩ := ih (Nat.le_of_succ_le hk)
      cases T with
      | zero => omega
      | succ m =>
        let kFin : Fin (m + 1) := ⟨k, hk⟩
        let eMove : (Ω₀ × QHetFedSeqSpace C N τ γ (m + 1) Ωξ ΩQ₁ ΩQ₂) ≃ᵐ
            ((Ω₀ × (Fin m → QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂)) ×
              QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) :=
          ((MeasurableEquiv.refl Ω₀).prodCongr
            ((MeasurableEquiv.piFinSuccAbove
              (fun _ : Fin (m + 1) ↦ QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) kFin).trans
              MeasurableEquiv.prodComm)).trans MeasurableEquiv.prodAssoc.symm
        let PRest := Measure.pi fun _ : Fin m ↦ qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂
        let PRound := qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂
        have hmpMove : MeasurePreserving eMove (P₀.prod PSeq) ((P₀.prod PRest).prod PRound) :=
          ((MeasurePreserving.id P₀).prod
            ((measurePreserving_piFinSuccAbove _ kFin).trans Measure.measurePreserving_swap)).trans
            (measurePreserving_prodAssoc P₀ PRest PRound).symm
        obtain ⟨u₀⟩ := nonempty_of_prob PRound
        let XBase : (Ω₀ × (Fin m → QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂)) →
            EuclideanSpace ℝ (Fin d) := fun q ↦
          qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) (W₀ q.1) (kFin.insertNth u₀ q.2)
            k (Nat.le_of_succ_le hk)
        have hX_eq : ∀ q u, qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1)
            (W₀ q.1) (kFin.insertNth u q.2) k (Nat.le_of_succ_le hk) = XBase q := fun q u ↦
          qhetFedIterFin_indep sg Q₁ Q₂ μ τ γ (m + 1) (W₀ q.1) k (Nat.le_of_succ_le hk) _ _
            fun t ht ↦ by
              obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Fin.ne_of_lt (show t < kFin from ht))
              rw [← hr, Fin.insertNth_apply_succAbove (α := fun _ ↦ _),
                Fin.insertNth_apply_succAbove (α := fun _ ↦ _)]
        have hX_full : ∀ z : Ω₀ × QHetFedSeqSpace C N τ γ (m + 1) Ωξ ΩQ₁ ΩQ₂,
            XBase (z.1, fun r ↦ z.2 (kFin.succAbove r)) =
            qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) (W₀ z.1) z.2 k (Nat.le_of_succ_le hk) := by
          intro z
          dsimp only [XBase]
          refine qhetFedIterFin_indep sg Q₁ Q₂ μ τ γ (m + 1) (W₀ z.1) k
            (Nat.le_of_succ_le hk) _ _ fun t ht ↦ ?_
          obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Fin.ne_of_lt (show t < kFin from ht))
          rw [← hr, Fin.insertNth_apply_succAbove (α := fun _ ↦ _)]
        have hXBase_m : StronglyMeasurable XBase := by
          have hins : Measurable (fun q :
              Ω₀ × (Fin m → QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) ↦
              (q.1, @Fin.insertNth m
                (fun _ ↦ QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) kFin u₀ q.2)) := by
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
          have hprod : MemLp (fun w : (Ω₀ × (Fin m → QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂)) ×
              QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
              qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) (W₀ (eMove.symm w).1) (eMove.symm w).2
                k (Nat.le_of_succ_le hk)) 2 ((P₀.prod PRest).prod PRound) :=
            ih_2.comp_measurePreserving hmpMove.symm
          have hrew : (fun w : (Ω₀ × (Fin m → QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂)) ×
              QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦ ‖XBase w.1‖ ^ 2) =
              fun w ↦ ‖qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) (W₀ (eMove.symm w).1) (eMove.symm w).2
                k (Nat.le_of_succ_le hk)‖ ^ 2 := by
            ext ⟨q, u⟩
            exact congrArg (‖·‖ ^ 2) (hX_eq q u).symm
          rw [memLp_two_iff_integrable_sq_norm hXBase_m.aestronglyMeasurable]
          have hsq := hprod.integrable_norm_pow (by norm_num)
          rw [← hrew] at hsq
          exact hsq.of_comp_fst (IsProbabilityMeasure.ne_zero PRound)
        have hK_int : ∀ w, Integrable
            (fun u : QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
              ‖qhetFedRoundAt sg Q₁ Q₂ μ τ γ w u‖ ^ 2) PRound := fun w ↦
          (memLp_qhetFedRoundAt Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ w).2.integrable_norm_pow
            (by norm_num)
        have hcomp_2 := memLp_two_comp_kernel hXBase_m hXBase_2 hK_sm hK_int hA hB hgrowth
        have hcomp_eq :
            (fun w : (Ω₀ × (Fin m → QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂)) ×
              QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
              qhetFedRoundAt sg Q₁ Q₂ μ τ γ (XBase w.1) w.2) ∘ eMove =
            fun z : Ω₀ × QHetFedSeqSpace C N τ γ (m + 1) Ωξ ΩQ₁ ΩQ₂ ↦
              qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) (W₀ z.1) z.2 (k + 1) hk := by
          funext z
          exact congrArg (fun w ↦ qhetFedRoundAt sg Q₁ Q₂ μ τ γ w (z.2 kFin)) (hX_full z)
        have hmeas_out : StronglyMeasurable
            (fun z : Ω₀ × QHetFedSeqSpace C N τ γ (m + 1) Ωξ ΩQ₁ ΩQ₂ ↦
              qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) (W₀ z.1) z.2 (k + 1) hk) := by
          have h1 : (fun z : Ω₀ × QHetFedSeqSpace C N τ γ (m + 1) Ωξ ΩQ₁ ΩQ₂ ↦
              qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) (W₀ z.1) z.2 (k + 1) hk) =
              fun z ↦ qhetFedRoundAt sg Q₁ Q₂ μ τ γ
                (qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) (W₀ z.1) z.2 k (Nat.le_of_succ_le hk))
                (z.2 kFin) := rfl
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
    qhetFed_convergence Pξ PQ₁ PQ₂ hC hN Q₁ Q₂ hsmoothF hsg hQ₁ hQ₂ hg_lip hhet hpl hδL
      hμ τ γ T hc_lt hcond1 hcond2 (W₀ ω₀)
  refine hmono.trans_eq ?_
  rw [integral_add (hint_W0.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Theorem 1 for the infinite-horizon `QHetFed` trajectory `qhetFedIter`
under the canonical infinite product measure `Measure.infinitePi`. -/
theorem qhetFed_convergence_iter {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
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
    (hc_lt : 1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ < 1)
    (hcond1 : qhetFedStepCond1Repaired N L μ q₁ q₂ τ γ)
    (hcond2 : qhetFedStepCond2Repaired N L μ q₁ q₂ τ γ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    let PRound := qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂
    let PInf : Measure (ℕ → QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) :=
      Measure.infinitePi fun _ : ℕ ↦ PRound
    ∫ ω : ℕ → QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
      (F (qhetFedIter sg Q₁ Q₂ μ τ γ w₀
        (fun t l n i ↦ ((ω t).1 i).1 l n)
        (fun t l n i ↦ ((ω t).1 i).2 l n)
        (fun t l n j ↦ (ω t).2.1 j l n)
        (fun t ↦ (ω t).2.2.1)
        (fun t ↦ (ω t).2.2.2) T) - FStar) ∂PInf ≤
    (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T * (F w₀ - FStar) +
      ((1 - (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T) /
        (1 - (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ))) *
        qhetFedErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ := by
  intro PRound PInf
  let projT : (ℕ → QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) →
      QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂ := fun ω t ↦ ω t.1
  let eRange : Finset.range T ≃ Fin T :=
    { toFun := fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩
      invFun := fun t ↦ ⟨t.1, Finset.mem_range.mpr t.isLt⟩
      left_inv := fun i ↦ Subtype.ext rfl
      right_inv := fun t ↦ Fin.ext rfl }
  let ePi : (∀ _ : Finset.range T, QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) ≃ᵐ
      QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂ :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin T ↦ QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) eRange
  have hmp_res : MeasurePreserving (Finset.range T).restrict PInf
      (Measure.pi fun _ : Finset.range T ↦ PRound) :=
    ⟨(Finset.range T).measurable_restrict,
      Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ PRound) (I := Finset.range T)⟩
  have hmp_pi : MeasurePreserving ePi (Measure.pi fun _ : Finset.range T ↦ PRound)
      (qhetFedSeqMeasure N τ γ T Pξ PQ₁ PQ₂) :=
    measurePreserving_piCongrLeft (fun _ : Fin T ↦ PRound) eRange
  have hproj_eq : ePi ∘ (Finset.range T).restrict = projT := by
    funext ω t
    change MeasurableEquiv.piCongrLeft (fun _ : Fin T ↦ QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂)
      eRange ((Finset.range T).restrict ω) t = ω t.1
    rw [← eRange.apply_symm_apply t, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  have hmp_proj : MeasurePreserving projT PInf (qhetFedSeqMeasure N τ γ T Pξ PQ₁ PQ₂) := by
    rw [← hproj_eq]
    exact hmp_pi.comp hmp_res
  have hiter_eq : ∀ (ω : ℕ → QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) k (hk : k ≤ T),
      qhetFedIterFin sg Q₁ Q₂ μ τ γ T w₀ (projT ω) k hk =
      qhetFedIter sg Q₁ Q₂ μ τ γ w₀
        (fun t l n i ↦ ((ω t).1 i).1 l n)
        (fun t l n i ↦ ((ω t).1 i).2 l n)
        (fun t l n j ↦ (ω t).2.1 j l n)
        (fun t ↦ (ω t).2.2.1)
        (fun t ↦ (ω t).2.2.2) k := by
    intro ω k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [qhetFedIterFin_succ, qhetFedIter_succ, ih (Nat.le_of_succ_le hk)]
      rfl
  obtain ⟨hT_m, hT_2⟩ :=
    memLp_qhetFedIterFin Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ T w₀ T le_rfl
  have hint_seq := integrable_loss_sub_of_memLp_two hsmoothF FStar hT_m hT_2
  have hmap_int :
      ∫ ω : ℕ → QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
        (F (qhetFedIter sg Q₁ Q₂ μ τ γ w₀
          (fun t l n i ↦ ((ω t).1 i).1 l n)
          (fun t l n i ↦ ((ω t).1 i).2 l n)
          (fun t l n j ↦ (ω t).2.1 j l n)
          (fun t ↦ (ω t).2.2.1)
          (fun t ↦ (ω t).2.2.2) T) - FStar) ∂PInf =
      ∫ ωSeq : QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂,
        (F (qhetFedIterFin sg Q₁ Q₂ μ τ γ T w₀ ωSeq T le_rfl) - FStar)
        ∂(qhetFedSeqMeasure N τ γ T Pξ PQ₁ PQ₂) := by
    have h1 := integral_map hmp_proj.measurable.aemeasurable
      (hmp_proj.map_eq ▸ hint_seq.aestronglyMeasurable)
      (f := fun ωSeq : QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂ ↦
        F (qhetFedIterFin sg Q₁ Q₂ μ τ γ T w₀ ωSeq T le_rfl) - FStar)
    rw [hmp_proj.map_eq] at h1
    refine Eq.trans ?_ h1.symm
    congr 1
    funext ω
    exact congrArg (fun w ↦ F w - FStar) (hiter_eq ω T le_rfl).symm
  rw [hmap_int]
  exact qhetFed_convergence Pξ PQ₁ PQ₂ hC hN Q₁ Q₂ hsmoothF hsg hQ₁ hQ₂ hg_lip hhet hpl hδL
    hμ τ γ T hc_lt hcond1 hcond2 w₀

end Theorem1Convergence

end Papers.arxiv_2403_01540
