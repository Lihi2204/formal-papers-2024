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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2403_01540.QHetFedProbability
public import Papers.arxiv_2403_01540.SystemAndAlgorithms

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2403_01540.QHetFedOneRoundDescent
import Papers.arxiv_2403_01540.QHetFedRoundExpectation
import Papers.arxiv_2403_01540.QHetFedSeqGrowth
import Papers.arxiv_2403_01540.QHetFedSeqRegularity

/-!
# Convergence Rate (Lemma 2) and Delay-Constrained System Optimization for `QHetFed`

Formalizes Lemma 2 and Section IV of `arXiv:2403.01540v1`:
1. The `T`-round averaged squared gradient norm bound (`qhetFed_convergence_rate`,
   `qhetFed_convergence_rate_of_isMin`, `qhetFed_convergence_rate_iter`) using the repaired
   convergence-rate error term `qhetFedRateErrorRepaired` alongside the printed counterpart
   `qhetFedRateErrorPrinted`.
2. Computation and communication delay models (`compTime`, `commTimeDE`, `qhetFedIterDelay`,
   `qhetFedTotalRuntime`, `hierLocalIterDelay`, `hierLocalTotalRuntime`), the delay-constrained
   reduction `J(τ)` (`optObjective`, `optJ`), the exact derivative quadratic equation
   `deriv (optJ K r A) τ = 0 ↔ a₀ τ^2 + b₀ τ + c₀ = 0`, closed-form candidate attainment
   over `[1, (A - 1) / (1 + r)]` (`optJ_min_attained_at_candidate`), and two-variable
   delay-constrained minimization (`optObjective_delayConstrained_min`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2403_01540

section Lemma2ConvergenceRate

/-- Repaired steady-state convergence-rate error bound in Lemma 2 (`2 / (μ (τ + γ))` times
`qhetFedErrorRepaired`):
`2 L^2 μ^2 (σ^2 / B) ((C / N)(1 + q₁) τ (1 + (γ - 1)/(τ + γ)) + γ (γ - 1)/(τ + γ))
  + 2 L μ (σ^2 / B) / N * (1 + q₂)(1 + q₁) + 2 G^2`. -/
def qhetFedRateErrorRepaired (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) : ℝ :=
  2 * L ^ 2 * μ ^ 2 * (σsq / B) *
    ((C : ℝ) / (N : ℝ) * (1 + q₁) * (τ : ℝ) * (1 + ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ))) +
      (γ : ℝ) * ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ))) +
  2 * L * μ * (σsq / B) / (N : ℝ) * (1 + q₂) * (1 + q₁) +
  2 * Gsq

/-- Definitional expansion of `qhetFedRateErrorRepaired`. -/
theorem qhetFedRateErrorRepaired_def (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) :
    qhetFedRateErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ =
      2 * L ^ 2 * μ ^ 2 * (σsq / B) *
        ((C : ℝ) / (N : ℝ) * (1 + q₁) * (τ : ℝ) * (1 + ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ))) +
          (γ : ℝ) * ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ))) +
      2 * L * μ * (σsq / B) / (N : ℝ) * (1 + q₂) * (1 + q₁) +
      2 * Gsq := by rfl

/-- Printed steady-state convergence-rate error expression in Eq. (603) of Lemma 2:
`(L^2 μ^2 / 2)(σ^2 / B)((C / N)(1 + q₁) τ (1 + (γ - 1)/(τ + γ)) + γ (γ - 1)/(τ + γ))
  + L μ (σ^2 / B)(1 / N)(1 + q₂)(1 + q₁) + G^2`. -/
def qhetFedRateErrorPrinted (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) : ℝ :=
  (L ^ 2 * μ ^ 2 / 2) * (σsq / B) *
    ((C : ℝ) / (N : ℝ) * (1 + q₁) * (τ : ℝ) * (1 + ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ))) +
      (γ : ℝ) * ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ))) +
  L * μ * (σsq / B) * (1 / (N : ℝ)) * (1 + q₂) * (1 + q₁) +
  Gsq

/-- Definitional expansion of `qhetFedRateErrorPrinted`. -/
theorem qhetFedRateErrorPrinted_def (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) :
    qhetFedRateErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ =
      (L ^ 2 * μ ^ 2 / 2) * (σsq / B) *
        ((C : ℝ) / (N : ℝ) * (1 + q₁) * (τ : ℝ) * (1 + ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ))) +
          (γ : ℝ) * ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ))) +
      L * μ * (σsq / B) * (1 / (N : ℝ)) * (1 + q₂) * (1 + q₁) +
      Gsq := by rfl

/-- When `μ ≠ 0` and `τ + γ ≠ 0`, normalizing `qhetFedErrorRepaired` by `μ (τ + γ) / 2` yields
`qhetFedRateErrorRepaired`. -/
theorem qhetFedRateErrorRepaired_eq_div (C N : ℕ) {L μ σsq B q₁ q₂ Gsq : ℝ}
    {τ γ : ℕ} (hμ : μ ≠ 0) (hτγ : (τ : ℝ) + (γ : ℝ) ≠ 0) :
    (2 / (μ * ((τ : ℝ) + (γ : ℝ)))) *
      qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ =
      qhetFedRateErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ := by
  rw [qhetFedErrorRepaired_def, qhetFedRateErrorRepaired_def]
  field_simp [hμ, hτγ]
  ring

/-- Under nonnegative variance/quantization/heterogeneity parameters and `0 < τ + γ`, the printed
expression `qhetFedRateErrorPrinted` is bounded above by `qhetFedRateErrorRepaired`. -/
theorem qhetFedRateErrorPrinted_le_repaired (C N : ℕ) {L μ σsq B q₁ q₂ Gsq : ℝ}
    (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hσ : 0 ≤ σsq) (hB : 0 ≤ B)
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hG : 0 ≤ Gsq) {τ γ : ℕ} (hτγ : 0 < τ + γ) :
    qhetFedRateErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ ≤
      qhetFedRateErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ := by
  rw [qhetFedRateErrorPrinted_def, qhetFedRateErrorRepaired_def]
  have hτγ_pos : (0 : ℝ) < (τ : ℝ) + (γ : ℝ) := by exact_mod_cast hτγ
  have hτ_term : (0 : ℝ) ≤ 1 + ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ)) := by
    have heq : 1 + ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ)) =
        ((τ : ℝ) + 2 * (γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ)) := by
      field_simp [hτγ_pos.ne']; ring
    rw [heq]
    refine div_nonneg ?_ hτγ_pos.le
    rcases eq_or_lt_of_le (Nat.zero_le γ) with rfl | hγ_pos
    · have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast (show 1 ≤ τ by omega)
      linarith
    · have hγ1 : (1 : ℝ) ≤ (γ : ℝ) := Nat.one_le_cast.mpr hγ_pos
      linarith [Nat.cast_nonneg (α := ℝ) τ]
  have hγ_term : (0 : ℝ) ≤ (γ : ℝ) * ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ)) := by
    refine div_nonneg ?_ hτγ_pos.le
    rcases eq_or_lt_of_le (Nat.zero_le γ) with rfl | hγ_pos
    · simp
    · have hγ1 : (1 : ℝ) ≤ (γ : ℝ) := Nat.one_le_cast.mpr hγ_pos
      positivity
  have hbracket :
      0 ≤ (C : ℝ) / (N : ℝ) * (1 + q₁) * (τ : ℝ) * (1 + ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ))) +
          (γ : ℝ) * ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ)) :=
    add_nonneg (mul_nonneg (by positivity) hτ_term) hγ_term
  have h1 :
      (L ^ 2 * μ ^ 2 / 2) * (σsq / B) *
          ((C : ℝ) / (N : ℝ) * (1 + q₁) * (τ : ℝ) * (1 + ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ))) +
            (γ : ℝ) * ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ))) ≤
      2 * L ^ 2 * μ ^ 2 * (σsq / B) *
          ((C : ℝ) / (N : ℝ) * (1 + q₁) * (τ : ℝ) * (1 + ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ))) +
            (γ : ℝ) * ((γ : ℝ) - 1) / ((τ : ℝ) + (γ : ℝ))) := by
    have hnn : 0 ≤ L ^ 2 * μ ^ 2 * (σsq / B) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) hbracket
  have h2 :
      L * μ * (σsq / B) * (1 / (N : ℝ)) * (1 + q₂) * (1 + q₁) ≤
      2 * L * μ * (σsq / B) / (N : ℝ) * (1 + q₂) * (1 + q₁) := by
    have hnn : 0 ≤ L * μ * (σsq / B) / (N : ℝ) * (1 + q₂) * (1 + q₁) := by positivity
    have heq :
        L * μ * (σsq / B) * (1 / (N : ℝ)) * (1 + q₂) * (1 + q₁) =
        L * μ * (σsq / B) / (N : ℝ) * (1 + q₂) * (1 + q₁) := by ring
    rw [heq]
    calc L * μ * (σsq / B) / (N : ℝ) * (1 + q₂) * (1 + q₁)
        ≤ 2 * (L * μ * (σsq / B) / (N : ℝ) * (1 + q₂) * (1 + q₁)) :=
          le_mul_of_one_le_left hnn one_le_two
      _ = _ := by ring
  linarith

private lemma memLp_grad_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {d : ℕ} {L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmoothF : TauCeti.HasLipschitzGrad L F gradF)
    {W : Ω → EuclideanSpace ℝ (Fin d)}
    (hW_meas : StronglyMeasurable W) (hW_L2 : MemLp W 2 P) :
    StronglyMeasurable (fun ω ↦ gradF (W ω)) ∧ MemLp (fun ω ↦ gradF (W ω)) 2 P := by
  have hmeas : StronglyMeasurable (fun ω ↦ gradF (W ω)) :=
    hsmoothF.continuous_grad.comp_stronglyMeasurable hW_meas
  refine ⟨hmeas, ?_⟩
  have hdom : MemLp (fun ω ↦ ‖gradF 0‖ + L * ‖W ω‖) 2 P :=
    (memLp_const ‖gradF 0‖).add (hW_L2.norm.const_smul L)
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have htri : ‖gradF (W ω)‖ ≤ ‖gradF 0‖ + ‖gradF (W ω) - gradF 0‖ := by
    simpa using norm_add_le (gradF 0) (gradF (W ω) - gradF 0)
  have hlip : ‖gradF (W ω) - gradF 0‖ ≤ L * ‖W ω‖ := by
    simpa using hsmoothF.lipschitz (W ω) 0
  linarith

/-- Lemma 2: `T`-round averaged expected squared gradient norm bound for
`QHetFed` under `qhetFedStepCond1Repaired` and `qhetFedStepCond2Repaired`, for any `L`-smooth
objective `F` bounded below by `FStar`. -/
theorem qhetFed_convergence_rate {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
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
    {varBound L q₁ q₂ Gsq FStar : ℝ}
    (hsmoothF : TauCeti.HasLipschitzGrad L F gradF)
    (hFStar : ∀ w, FStar ≤ F w)
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (hhet : HasHeterogeneityBound gradF g Gsq)
    {μ : ℝ} (hμ : 0 < μ) (τ γ T : ℕ) (hτγ : 0 < τ + γ) (hT : 0 < T)
    (hcond1 : qhetFedStepCond1Repaired N L μ q₁ q₂ τ γ)
    (hcond2 : qhetFedStepCond2Repaired N L μ q₁ q₂ τ γ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    (T : ℝ)⁻¹ * ∑ t : Fin T,
      ∫ ω : QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂,
        ‖gradF (qhetFedIterFin sg Q₁ Q₂ μ τ γ T w₀ ω t.1 (Nat.le_of_lt t.isLt))‖ ^ 2
        ∂(qhetFedSeqMeasure N τ γ T Pξ PQ₁ PQ₂) ≤
    2 * (F w₀ - FStar) / (μ * ((τ : ℝ) + (γ : ℝ)) * (T : ℝ)) +
      qhetFedRateErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ := by
  cases T with
  | zero => exact absurd rfl hT.ne'
  | succ m =>
    let PSeq := qhetFedSeqMeasure N τ γ (m + 1) Pξ PQ₁ PQ₂
    let PRound := qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂
    let c₂ : ℝ := μ * ((τ : ℝ) + (γ : ℝ)) / 2
    let e : ℝ := qhetFedErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ
    have hτγ_pos : (0 : ℝ) < (τ : ℝ) + (γ : ℝ) := by exact_mod_cast hτγ
    have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
    let gap : ℕ → ℝ := fun k ↦
      if hk : k ≤ m + 1 then
        ∫ ω, (F (qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω k hk) - FStar) ∂PSeq
      else 0
    let gradSq : ℕ → ℝ := fun k ↦
      if hk : k < m + 1 then
        ∫ ω, ‖gradF (qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω k
          (Nat.le_of_lt hk))‖ ^ 2 ∂PSeq
      else 0
    have hstep_le : ∀ k < m + 1, c₂ * gradSq k ≤ gap k - gap (k + 1) + e := by
      intro k hk
      have hk1 : k + 1 ≤ m + 1 := hk
      have hk' : k ≤ m + 1 := Nat.le_of_lt hk
      dsimp only [gradSq, gap]
      split_ifs
      let kFin : Fin (m + 1) := ⟨k, hk⟩
      let W : QHetFedSeqSpace C N τ γ (m + 1) Ωξ ΩQ₁ ΩQ₂ → EuclideanSpace ℝ (Fin d) :=
        fun ω ↦ qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω k hk'
      obtain ⟨hW_meas, hW_L2⟩ :=
        memLp_qhetFedIterFin Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ (m + 1) w₀ k hk'
      obtain ⟨_, hW1_L2⟩ :=
        memLp_qhetFedIterFin Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ (m + 1) w₀ (k + 1) hk1
      have hW_indep : ∀ ω u, W (Function.update ω kFin u) = W ω := fun ω u ↦
        qhetFedIterFin_indep sg Q₁ Q₂ μ τ γ (m + 1) w₀ k hk' _ _ fun t ht ↦
          Function.update_of_ne (Fin.ne_of_lt ht) u ω
      let K : EuclideanSpace ℝ (Fin d) → QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ → ℝ :=
        fun w u ↦ F (qhetFedRoundAt sg Q₁ Q₂ μ τ γ w u) - FStar
      let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ ∫ u, K w u ∂PRound
      have hint_K : Integrable (fun ω ↦ K (W ω) (ω kFin)) PSeq := by
        simpa [K, W, kFin, qhetFedIterFin_succ] using
          integrable_loss_sub_of_memLp_two hsmoothF FStar
            (memLp_qhetFedIterFin Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ (m + 1)
              w₀ (k + 1) hk1).1 hW1_L2
      have hstep := integral_comp_fin_step kFin hW_indep (K := K) (ψ := ψ) hint_K (fun _ ↦ rfl)
      have hψ_bound : ∀ w, ψ w ≤ (F w - FStar) - c₂ * ‖gradF w‖ ^ 2 + e := by
        intro w
        dsimp only [ψ, K]
        rw [integral_sub
          (integrable_loss_qhetFedRoundAt Pξ PQ₁ PQ₂ hsmoothF Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ w)
          (integrable_const FStar), integral_const, probReal_univ, smul_eq_mul, one_mul]
        have hdesc := qhetFed_oneRound_descent Pξ PQ₁ PQ₂ hC hN Q₁ Q₂ hsmoothF hsg hQ₁ hQ₂
          hg_lip hhet hμ.le τ γ hcond1 hcond2 w
        dsimp only [c₂, e]; linarith
      have hint_FW : Integrable (fun ω ↦ F (W ω) - FStar) PSeq :=
        integrable_loss_sub_of_memLp_two hsmoothF FStar hW_meas hW_L2
      have hint_grad : Integrable (fun ω ↦ c₂ * ‖gradF (W ω)‖ ^ 2) PSeq :=
        ((memLp_grad_comp hsmoothF hW_meas hW_L2).2.integrable_norm_pow
          (by norm_num)).const_mul c₂
      have hint_rhs : Integrable (fun ω ↦
          (F (W ω) - FStar) - c₂ * ‖gradF (W ω)‖ ^ 2 + e) PSeq :=
        (hint_FW.sub hint_grad).add (integrable_const e)
      have hint_dom : Integrable (fun ω ↦ (F (W ω) - FStar) + e) PSeq :=
        hint_FW.add (integrable_const e)
      have hint_ψ : Integrable (fun ω ↦ ψ (W ω)) PSeq := by
        refine hint_dom.mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
        · have hK_sm := hsmoothF.continuous.comp_stronglyMeasurable
            (qhetFedRoundAt_joint_sm Q₁ Q₂ (fun l n ↦ (hsg l n).2.1) hQ₁.2.1 hQ₂.2.1 μ τ γ)
          exact (((hK_sm.sub stronglyMeasurable_const).integral_prod_right').comp_measurable
            hW_meas.measurable).aestronglyMeasurable
        · have hψ_nn : 0 ≤ ψ (W ω) := integral_nonneg fun u ↦ sub_nonneg.mpr (hFStar _)
          rw [Real.norm_of_nonneg hψ_nn]
          have hnn : 0 ≤ c₂ * ‖gradF (W ω)‖ ^ 2 := mul_nonneg hc₂_pos.le (sq_nonneg _)
          linarith [hψ_bound (W ω)]
      have hmono :
          ∫ ω, (F (qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω (k + 1) hk1) - FStar) ∂PSeq ≤
          ∫ ω, (F (W ω) - FStar) ∂PSeq - c₂ * ∫ ω, ‖gradF (W ω)‖ ^ 2 ∂PSeq + e := by
        calc ∫ ω, (F (qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω (k + 1) hk1) - FStar) ∂PSeq
            = ∫ ω, ψ (W ω) ∂PSeq := hstep
          _ ≤ ∫ ω, ((F (W ω) - FStar) - c₂ * ‖gradF (W ω)‖ ^ 2 + e) ∂PSeq :=
              integral_mono hint_ψ hint_rhs fun ω ↦ hψ_bound (W ω)
          _ = ∫ ω, (F (W ω) - FStar) ∂PSeq - c₂ * ∫ ω, ‖gradF (W ω)‖ ^ 2 ∂PSeq + e := by
              rw [integral_add (f := fun ω ↦ F (W ω) - FStar - c₂ * ‖gradF (W ω)‖ ^ 2)
                  (g := fun _ ↦ e) (hint_FW.sub hint_grad) (integrable_const e),
                integral_sub (f := fun ω ↦ F (W ω) - FStar)
                  (g := fun ω ↦ c₂ * ‖gradF (W ω)‖ ^ 2) hint_FW hint_grad,
                integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith
    have hsum_le : c₂ * ∑ k ∈ Finset.range (m + 1), gradSq k ≤
        ∑ k ∈ Finset.range (m + 1), (gap k - gap (k + 1) + e) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦ hstep_le k (Finset.mem_range.mp hk)
    have htel : ∑ k ∈ Finset.range (m + 1), (gap k - gap (k + 1) + e) =
        gap 0 - gap (m + 1) + ((m + 1 : ℕ) : ℝ) * e := by
      rw [Finset.sum_add_distrib, Finset.sum_range_sub' gap (m + 1), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    have hgap0 : gap 0 = F w₀ - FStar := by
      dsimp only [gap]
      split_ifs with h0
      · simp_rw [qhetFedIterFin_zero]
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      · exact absurd (Nat.zero_le (m + 1)) h0
    have hgapT_nn : 0 ≤ gap (m + 1) := by
      dsimp only [gap]
      split_ifs with hm
      · exact integral_nonneg fun ω ↦ sub_nonneg.mpr (hFStar _)
      · exact absurd le_rfl hm
    let gradSum : ℝ := ∑ t : Fin (m + 1), ∫ ω : QHetFedSeqSpace C N τ γ (m + 1) Ωξ ΩQ₁ ΩQ₂,
      ‖gradF (qhetFedIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω t.1 (Nat.le_of_lt t.isLt))‖ ^ 2 ∂PSeq
    have hsum_grad_eq : gradSum = ∑ k ∈ Finset.range (m + 1), gradSq k := by
      have h1 : gradSum = ∑ t : Fin (m + 1), gradSq t.1 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        dsimp only [gradSq]
        split_ifs with hlt
        · rfl
        · exact absurd t.isLt hlt
      exact h1.trans (Fin.sum_univ_eq_sum_range gradSq (m + 1))
    have hprod_le : c₂ * gradSum ≤ (F w₀ - FStar) + ((m + 1 : ℕ) : ℝ) * e := by
      rw [hsum_grad_eq]; linarith
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hdiv := div_le_div_of_nonneg_right hprod_le (mul_pos hm1_pos hc₂_pos).le
    have hLHS_rew : (c₂ * gradSum) / (((m + 1 : ℕ) : ℝ) * c₂) =
        ((m + 1 : ℕ) : ℝ)⁻¹ * gradSum := by field_simp [hm1_pos.ne', hc₂_pos.ne']
    have hRHS_rew : ((F w₀ - FStar) + ((m + 1 : ℕ) : ℝ) * e) / (((m + 1 : ℕ) : ℝ) * c₂) =
        2 * (F w₀ - FStar) / (μ * ((τ : ℝ) + (γ : ℝ)) * ((m + 1 : ℕ) : ℝ)) +
          (2 / (μ * ((τ : ℝ) + (γ : ℝ)))) * e := by
      dsimp only [c₂]; field_simp [hm1_pos.ne', hμ.ne', hτγ_pos.ne']
    rw [hLHS_rew, hRHS_rew, qhetFedRateErrorRepaired_eq_div C (totalDevices N) hμ.ne' hτγ_pos.ne']
      at hdiv
    exact hdiv

/-- Lemma 2 specialized to a global minimizer `IsMinOn F Set.univ wStar`. -/
theorem qhetFed_convergence_rate_of_isMin {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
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
    {varBound L q₁ q₂ Gsq : ℝ} {wStar : EuclideanSpace ℝ (Fin d)}
    (hsmoothF : TauCeti.HasLipschitzGrad L F gradF)
    (hmin : IsMinOn F Set.univ wStar)
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (hhet : HasHeterogeneityBound gradF g Gsq)
    {μ : ℝ} (hμ : 0 < μ) (τ γ T : ℕ) (hτγ : 0 < τ + γ) (hT : 0 < T)
    (hcond1 : qhetFedStepCond1Repaired N L μ q₁ q₂ τ γ)
    (hcond2 : qhetFedStepCond2Repaired N L μ q₁ q₂ τ γ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    (T : ℝ)⁻¹ * ∑ t : Fin T,
      ∫ ω : QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂,
        ‖gradF (qhetFedIterFin sg Q₁ Q₂ μ τ γ T w₀ ω t.1 (Nat.le_of_lt t.isLt))‖ ^ 2
        ∂(qhetFedSeqMeasure N τ γ T Pξ PQ₁ PQ₂) ≤
    2 * (F w₀ - F wStar) / (μ * ((τ : ℝ) + (γ : ℝ)) * (T : ℝ)) +
      qhetFedRateErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ :=
  qhetFed_convergence_rate Pξ PQ₁ PQ₂ hC hN Q₁ Q₂ hsmoothF (fun w ↦ hmin (Set.mem_univ w))
    hsg hQ₁ hQ₂ hg_lip hhet hμ τ γ T hτγ hT hcond1 hcond2 w₀

/-- Lemma 2 for the infinite-horizon `QHetFed` trajectory `qhetFedIter`
under the canonical infinite product measure `Measure.infinitePi`. -/
theorem qhetFed_convergence_rate_iter {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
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
    {varBound L q₁ q₂ Gsq FStar : ℝ}
    (hsmoothF : TauCeti.HasLipschitzGrad L F gradF)
    (hFStar : ∀ w, FStar ≤ F w)
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (hhet : HasHeterogeneityBound gradF g Gsq)
    {μ : ℝ} (hμ : 0 < μ) (τ γ T : ℕ) (hτγ : 0 < τ + γ) (hT : 0 < T)
    (hcond1 : qhetFedStepCond1Repaired N L μ q₁ q₂ τ γ)
    (hcond2 : qhetFedStepCond2Repaired N L μ q₁ q₂ τ γ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    let PRound := qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂
    let PInf : Measure (ℕ → QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) :=
      Measure.infinitePi fun _ : ℕ ↦ PRound
    (T : ℝ)⁻¹ * ∑ t : Fin T,
      ∫ ω : ℕ → QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
        ‖gradF (qhetFedIter sg Q₁ Q₂ μ τ γ w₀
          (fun s l n i ↦ ((ω s).1 i).1 l n)
          (fun s l n i ↦ ((ω s).1 i).2 l n)
          (fun s l n j ↦ (ω s).2.1 j l n)
          (fun s ↦ (ω s).2.2.1)
          (fun s ↦ (ω s).2.2.2) t.1)‖ ^ 2 ∂PInf ≤
    2 * (F w₀ - FStar) / (μ * ((τ : ℝ) + (γ : ℝ)) * (T : ℝ)) +
      qhetFedRateErrorRepaired C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ γ := by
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
        (fun s l n i ↦ ((ω s).1 i).1 l n)
        (fun s l n i ↦ ((ω s).1 i).2 l n)
        (fun s l n j ↦ (ω s).2.1 j l n)
        (fun s ↦ (ω s).2.2.1)
        (fun s ↦ (ω s).2.2.2) k := by
    intro ω k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [qhetFedIterFin_succ, qhetFedIter_succ, ih (Nat.le_of_succ_le hk)]
      rfl
  have hmap_term : ∀ t : Fin T,
      ∫ ω : ℕ → QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂,
        ‖gradF (qhetFedIter sg Q₁ Q₂ μ τ γ w₀
          (fun s l n i ↦ ((ω s).1 i).1 l n)
          (fun s l n i ↦ ((ω s).1 i).2 l n)
          (fun s l n j ↦ (ω s).2.1 j l n)
          (fun s ↦ (ω s).2.2.1)
          (fun s ↦ (ω s).2.2.2) t.1)‖ ^ 2 ∂PInf =
      ∫ ωSeq : QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂,
        ‖gradF (qhetFedIterFin sg Q₁ Q₂ μ τ γ T w₀ ωSeq t.1 (Nat.le_of_lt t.isLt))‖ ^ 2
        ∂(qhetFedSeqMeasure N τ γ T Pξ PQ₁ PQ₂) := by
    intro t
    obtain ⟨ht_m, ht_2⟩ := memLp_qhetFedIterFin Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip
      μ τ γ T w₀ t.1 (Nat.le_of_lt t.isLt)
    have hgrad_2 := (memLp_grad_comp hsmoothF ht_m ht_2).2
    have hint_seq : Integrable (fun ωSeq : QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂ ↦
        ‖gradF (qhetFedIterFin sg Q₁ Q₂ μ τ γ T w₀ ωSeq t.1 (Nat.le_of_lt t.isLt))‖ ^ 2)
        (qhetFedSeqMeasure N τ γ T Pξ PQ₁ PQ₂) :=
      hgrad_2.integrable_norm_pow (by norm_num)
    have h1 := integral_map hmp_proj.measurable.aemeasurable
      (hmp_proj.map_eq ▸ hint_seq.aestronglyMeasurable)
      (f := fun ωSeq : QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂ ↦
        ‖gradF (qhetFedIterFin sg Q₁ Q₂ μ τ γ T w₀ ωSeq t.1 (Nat.le_of_lt t.isLt))‖ ^ 2)
    rw [hmp_proj.map_eq] at h1
    refine Eq.trans ?_ h1.symm
    congr 1
    funext ω
    exact congrArg (fun w ↦ ‖gradF w‖ ^ 2) (hiter_eq ω t.1 (Nat.le_of_lt t.isLt)).symm
  simp_rw [hmap_term]
  exact qhetFed_convergence_rate Pξ PQ₁ PQ₂ hC hN Q₁ Q₂ hsmoothF hFStar hsg hQ₁ hQ₂
    hg_lip hhet hμ τ γ T hτγ hT hcond1 hcond2 w₀

end Lemma2ConvergenceRate

/-! ### Section IV runtime models and closed-form delay-constrained optimization -/

section RuntimeAndOptimization

/-- Device local computation time per gradient step: `t_CP = c * D / f`. -/
def compTime (c D f : ℝ) : ℝ := c * D / f

/-- Definitional expansion of `compTime`. -/
theorem compTime_def (c D f : ℝ) : compTime c D f = c * D / f := by rfl

/-- Device-to-edge wireless communication time per intra-set upload:
`t_DE = d_b / (B * log₂(1 + h * p / N₀))`. -/
def commTimeDE (d_b B h p N₀ : ℝ) : ℝ :=
  d_b / (B * Real.logb 2 (1 + h * p / N₀))

/-- Definitional expansion of `commTimeDE`. -/
theorem commTimeDE_def (d_b B h p N₀ : ℝ) :
    commTimeDE d_b B h p N₀ = d_b / (B * Real.logb 2 (1 + h * p / N₀)) := by rfl

/-- When all physical parameters are strictly positive, `compTime c D f` is strictly positive. -/
theorem compTime_pos {c D f : ℝ} (hc : 0 < c) (hD : 0 < D) (hf : 0 < f) :
    0 < compTime c D f := by
  rw [compTime_def]
  positivity

/-- When all channel and model-size parameters are strictly positive, `commTimeDE` is strictly
positive. -/
theorem commTimeDE_pos {d_b B h p N₀ : ℝ}
    (hd : 0 < d_b) (hB : 0 < B) (hh : 0 < h) (hp : 0 < p) (hN₀ : 0 < N₀) :
    0 < commTimeDE d_b B h p N₀ := by
  rw [commTimeDE_def]
  have hpos : 0 < h * p / N₀ := by positivity
  have hlog : 0 < Real.logb 2 (1 + h * p / N₀) :=
    Real.logb_pos one_lt_two (by linarith)
  positivity

/-- Delay per global round of `QHetFed`:
`T_di(τ, γ) = (τ + γ) * t_CP + τ * t_DE + t_EC`. -/
def qhetFedIterDelay (t_CP t_DE t_EC τ γ : ℝ) : ℝ :=
  (τ + γ) * t_CP + τ * t_DE + t_EC

/-- Definitional expansion of `qhetFedIterDelay`. -/
theorem qhetFedIterDelay_def (t_CP t_DE t_EC τ γ : ℝ) :
    qhetFedIterDelay t_CP t_DE t_EC τ γ = (τ + γ) * t_CP + τ * t_DE + t_EC := by rfl

/-- Total runtime of `QHetFed` across `T` global rounds:
`T_d = T * T_di(τ, γ)`. -/
def qhetFedTotalRuntime (T : ℕ) (t_CP t_DE t_EC τ γ : ℝ) : ℝ :=
  (T : ℝ) * qhetFedIterDelay t_CP t_DE t_EC τ γ

/-- Definitional expansion of `qhetFedTotalRuntime`. -/
theorem qhetFedTotalRuntime_def (T : ℕ) (t_CP t_DE t_EC τ γ : ℝ) :
    qhetFedTotalRuntime T t_CP t_DE t_EC τ γ =
      (T : ℝ) * qhetFedIterDelay t_CP t_DE t_EC τ γ := by rfl

/-- Delay per global round of `Hier-Local-QSGD`:
`τ * γ * t_CP + τ * t_DE + t_EC`. -/
def hierLocalIterDelay (t_CP t_DE t_EC τ γ : ℝ) : ℝ :=
  τ * γ * t_CP + τ * t_DE + t_EC

/-- Definitional expansion of `hierLocalIterDelay`. -/
theorem hierLocalIterDelay_def (t_CP t_DE t_EC τ γ : ℝ) :
    hierLocalIterDelay t_CP t_DE t_EC τ γ = τ * γ * t_CP + τ * t_DE + t_EC := by rfl

/-- Total runtime of `Hier-Local-QSGD` across `T` global rounds:
`T * (τ * γ * t_CP + τ * t_DE + t_EC)`. -/
def hierLocalTotalRuntime (T : ℕ) (t_CP t_DE t_EC τ γ : ℝ) : ℝ :=
  (T : ℝ) * hierLocalIterDelay t_CP t_DE t_EC τ γ

/-- Definitional expansion of `hierLocalTotalRuntime`. -/
theorem hierLocalTotalRuntime_def (T : ℕ) (t_CP t_DE t_EC τ γ : ℝ) :
    hierLocalTotalRuntime T t_CP t_DE t_EC τ γ =
      (T : ℝ) * hierLocalIterDelay t_CP t_DE t_EC τ γ := by rfl

/-- Eq. (`\label{forgamma}`, part 1): solving the deadline constraint `T_d = T * T_di(τ, γ)` for
`τ + γ`. -/
theorem delayConstrainedSum_eq {T : ℕ} {T_d t_CP t_DE t_EC τ γ : ℝ}
    (hTd : T_d = qhetFedTotalRuntime T t_CP t_DE t_EC τ γ)
    (hT : (T : ℝ) ≠ 0) (htCP : t_CP ≠ 0) :
    τ + γ = T_d / ((T : ℝ) * t_CP) - (t_DE / t_CP) * τ - t_EC / t_CP := by
  rw [hTd, qhetFedTotalRuntime_def, qhetFedIterDelay_def]
  field_simp [hT, htCP]
  ring

/-- Eq. (`\label{forgamma}`, part 2): solving the deadline constraint `T_d = T * T_di(τ, γ)` for
`γ` in terms of `τ`. -/
theorem delayConstrainedGamma_eq {T : ℕ} {T_d t_CP t_DE t_EC τ γ : ℝ}
    (hTd : T_d = qhetFedTotalRuntime T t_CP t_DE t_EC τ γ)
    (hT : (T : ℝ) ≠ 0) (htCP : t_CP ≠ 0) :
    γ = T_d / ((T : ℝ) * t_CP) - (1 + t_DE / t_CP) * τ - t_EC / t_CP := by
  rw [hTd, qhetFedTotalRuntime_def, qhetFedIterDelay_def]
  field_simp [hT, htCP]
  ring

/-- Section IV surrogate optimization objective with `K = (C / N)(1 + q₁)`:
`K * τ * (1 + (γ - 1)/(τ + γ)) + γ * (γ - 1)/(τ + γ)`. -/
def optObjective (K τ γ : ℝ) : ℝ :=
  K * τ * (1 + (γ - 1) / (τ + γ)) + γ * (γ - 1) / (τ + γ)

/-- Definitional expansion of `optObjective`. -/
theorem optObjective_def (K τ γ : ℝ) :
    optObjective K τ γ = K * τ * (1 + (γ - 1) / (τ + γ)) + γ * (γ - 1) / (τ + γ) := by rfl

/-- Reduced single-variable objective `J(τ)` obtained by substituting `γ = A - (1 + r) τ` with
`r = t_DE / t_CP` and `A = T_d / (T t_CP) - t_EC / t_CP`:
`(1 - (1 + τ) / (A - r * τ)) * ((K - 1 - r) * τ + A) + K * τ`. -/
def optJ (K r A τ : ℝ) : ℝ :=
  (1 - (1 + τ) / (A - r * τ)) * ((K - 1 - r) * τ + A) + K * τ

/-- Definitional expansion of `optJ`. -/
theorem optJ_def (K r A τ : ℝ) :
    optJ K r A τ = (1 - (1 + τ) / (A - r * τ)) * ((K - 1 - r) * τ + A) + K * τ := by rfl

/-- Exact equality between `optObjective K τ γ` and `optJ K r A τ` under `γ = A - (1 + r) * τ`. -/
theorem optObjective_eq_optJ {K r A τ γ : ℝ} (hγ : γ = A - (1 + r) * τ)
    (hden : A - r * τ ≠ 0) :
    optObjective K τ γ = optJ K r A τ := by
  rw [optObjective_def, optJ_def, hγ]
  have hsum : τ + (A - (1 + r) * τ) = A - r * τ := by ring
  rw [hsum]
  apply mul_left_cancel₀ hden
  have hd1 : (A - r * τ) * ((A - (1 + r) * τ - 1) / (A - r * τ)) = A - (1 + r) * τ - 1 :=
    mul_div_cancel₀ _ hden
  have hd2 : (A - r * τ) * ((1 + τ) / (A - r * τ)) = 1 + τ := mul_div_cancel₀ _ hden
  have hsub : (A - r * τ) * (1 - (1 + τ) / (A - r * τ)) = (A - r * τ) - (1 + τ) := by
    rw [mul_sub, mul_one, hd2]
  calc (A - r * τ) *
        (K * τ * (1 + (A - (1 + r) * τ - 1) / (A - r * τ)) +
          (A - (1 + r) * τ) * (A - (1 + r) * τ - 1) / (A - r * τ))
      = K * τ * ((A - r * τ) + (A - r * τ) * ((A - (1 + r) * τ - 1) / (A - r * τ))) +
          (A - (1 + r) * τ) * (A - (1 + r) * τ - 1) * ((A - r * τ) / (A - r * τ)) := by ring
    _ = ((A - r * τ) - (1 + τ)) * ((K - 1 - r) * τ + A) + (A - r * τ) * (K * τ) := by
          rw [hd1, div_self hden, mul_one]; ring
    _ = (A - r * τ) * ((1 - (1 + τ) / (A - r * τ)) * ((K - 1 - r) * τ + A) + K * τ) := by
          rw [← hsub]; ring

/-- Quadratic numerator coefficient `a₀` of `J'(τ)`: `(K - 1 - r)(r^2 + r) + K r^2`. -/
def optQuadA (K r : ℝ) : ℝ := (K - 1 - r) * (r ^ 2 + r) + K * r ^ 2

/-- Definitional expansion of `optQuadA`. -/
theorem optQuadA_def (K r : ℝ) :
    optQuadA K r = (K - 1 - r) * (r ^ 2 + r) + K * r ^ 2 := by rfl

/-- Linear numerator coefficient `b₀` of `J'(τ)`:
`(K - 1 - r)(r - A - 2 A r) + (-A - r)(K - 1 - r) - 2 K A r`. -/
def optQuadB (K r A : ℝ) : ℝ :=
  (K - 1 - r) * (r - A - 2 * A * r) + (-A - r) * (K - 1 - r) - 2 * K * A * r

/-- Definitional expansion of `optQuadB`. -/
theorem optQuadB_def (K r A : ℝ) :
    optQuadB K r A =
      (K - 1 - r) * (r - A - 2 * A * r) + (-A - r) * (K - 1 - r) - 2 * K * A * r := by rfl

/-- Constant numerator coefficient `c₀` of `J'(τ)`:
`(K - 1 - r)(A^2 - A) + (-A - r) A + K A^2`. -/
def optQuadC (K r A : ℝ) : ℝ :=
  (K - 1 - r) * (A ^ 2 - A) + (-A - r) * A + K * A ^ 2

/-- Definitional expansion of `optQuadC`. -/
theorem optQuadC_def (K r A : ℝ) :
    optQuadC K r A = (K - 1 - r) * (A ^ 2 - A) + (-A - r) * A + K * A ^ 2 := by rfl

/-- Exact derivative of `optJ K r A` at any point `τ` with `A - r * τ ≠ 0`. -/
theorem hasDerivAt_optJ {K r A τ : ℝ} (hden : A - r * τ ≠ 0) :
    HasDerivAt (optJ K r A)
      ((optQuadA K r * τ ^ 2 + optQuadB K r A * τ + optQuadC K r A) / (A - r * τ) ^ 2) τ := by
  rw [show optJ K r A = fun t ↦ (1 - (1 + t) / (A - r * t)) * ((K - 1 - r) * t + A) + K * t
    from funext (optJ_def K r A)]
  have h1t : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 τ := by
    simpa using (hasDerivAt_id τ).const_add (1 : ℝ)
  have hden_d : HasDerivAt (fun t : ℝ ↦ A - r * t) (-r) τ := by
    simpa using (hasDerivAt_const τ A).fun_sub (by simpa using (hasDerivAt_id τ).const_mul r)
  have hfrac : HasDerivAt (fun t : ℝ ↦ (1 + t) / (A - r * t))
      ((1 * (A - r * τ) - (1 + τ) * (-r)) / (A - r * τ) ^ 2) τ :=
    h1t.fun_div hden_d hden
  have hleft : HasDerivAt (fun t : ℝ ↦ 1 - (1 + t) / (A - r * t))
      (-((1 * (A - r * τ) - (1 + τ) * (-r)) / (A - r * τ) ^ 2)) τ := by
    simpa using (hasDerivAt_const τ (1 : ℝ)).fun_sub hfrac
  have hright : HasDerivAt (fun t : ℝ ↦ (K - 1 - r) * t + A) (K - 1 - r) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (K - 1 - r)).add_const A
  have hlin : HasDerivAt (fun t : ℝ ↦ K * t) K τ := by
    simpa using (hasDerivAt_id τ).const_mul K
  refine ((hleft.fun_mul hright).fun_add hlin).congr_deriv ?_
  rw [optQuadA_def, optQuadB_def, optQuadC_def]
  field_simp [hden]
  ring

/-- Stationarity equivalence for `optJ K r A` whenever `A - r * τ ≠ 0`:
`deriv (optJ K r A) τ = 0 ↔ a₀ τ^2 + b₀ τ + c₀ = 0`. -/
theorem deriv_optJ_eq_zero_iff {K r A τ : ℝ} (hden : A - r * τ ≠ 0) :
    deriv (optJ K r A) τ = 0 ↔
      optQuadA K r * τ ^ 2 + optQuadB K r A * τ + optQuadC K r A = 0 := by
  rw [(hasDerivAt_optJ (K := K) (r := r) (A := A) hden).deriv, div_eq_zero_iff]
  simp [pow_ne_zero 2 hden]

/-- Exact quadratic root formula for `a * τ^2 + b * τ + c = 0` when `a ≠ 0`. -/
theorem quadratic_eq_zero_iff_roots {a b c τ : ℝ} (ha : a ≠ 0) :
    a * τ ^ 2 + b * τ + c = 0 ↔
      0 ≤ b ^ 2 - 4 * a * c ∧
      (τ = (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) ∨
       τ = (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) := by
  have h4a : 4 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have hcomp : a * τ ^ 2 + b * τ + c = 0 ↔ (2 * a * τ + b) ^ 2 = b ^ 2 - 4 * a * c := by
    have heq : 4 * a * (a * τ ^ 2 + b * τ + c) = (2 * a * τ + b) ^ 2 - (b ^ 2 - 4 * a * c) := by
      ring
    constructor
    · intro h
      linarith [show (2 * a * τ + b) ^ 2 - (b ^ 2 - 4 * a * c) = 0 by rw [← heq, h, mul_zero]]
    · intro h
      exact (mul_eq_zero.mp (by rw [heq, h, sub_self])).resolve_left h4a
  rw [hcomp]
  constructor
  · intro hsq
    have hdisc : 0 ≤ b ^ 2 - 4 * a * c := hsq ▸ sq_nonneg _
    refine ⟨hdisc, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (Real.sq_sqrt hdisc).symm) with hpos | hneg
    · exact Or.inl (eq_div_of_mul_eq h2a (by linarith))
    · exact Or.inr (eq_div_of_mul_eq h2a (by linarith))
  · rintro ⟨hdisc, hroot | hroot⟩
    · rw [hroot, show 2 * a * ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) + b =
        Real.sqrt (b ^ 2 - 4 * a * c) by (field_simp [h2a]; ring), Real.sq_sqrt hdisc]
    · rw [hroot, show 2 * a * ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) + b =
        -Real.sqrt (b ^ 2 - 4 * a * c) by (field_simp [h2a]; ring), neg_sq, Real.sq_sqrt hdisc]

/-- Positivity of the denominator `A - r * τ` on the feasible interval
`Set.Icc 1 ((A - 1) / (1 + r))` whenever `0 ≤ r` and `1 ≤ (A - 1) / (1 + r)`. -/
theorem optJ_den_pos_of_mem_Icc {r A τ : ℝ} (hr : 0 ≤ r)
    (hτ : τ ∈ Set.Icc 1 ((A - 1) / (1 + r))) :
    0 < A - r * τ := by
  have h1r : 0 < 1 + r := by linarith
  have hmul : τ * (1 + r) ≤ A - 1 := (le_div_iff₀ h1r).mp hτ.2
  have h1τ : 1 ≤ τ := hτ.1
  linarith

/-- Existence of a global minimizer `τ_* ∈ [1, (A - 1)/(1 + r)]` of `optJ K r A` whenever
`0 ≤ r` and `1 ≤ (A - 1) / (1 + r)`. -/
theorem optJ_exists_isMinOn_Icc (K : ℝ) {r A : ℝ}
    (hr : 0 ≤ r) (hA : 1 ≤ (A - 1) / (1 + r)) :
    ∃ τStar ∈ Set.Icc 1 ((A - 1) / (1 + r)),
      IsMinOn (optJ K r A) (Set.Icc 1 ((A - 1) / (1 + r))) τStar := by
  have hden : ∀ τ ∈ Set.Icc 1 ((A - 1) / (1 + r)), A - r * τ ≠ 0 := fun τ hτ ↦
    (optJ_den_pos_of_mem_Icc hr hτ).ne'
  have hcont : ContinuousOn (optJ K r A) (Set.Icc 1 ((A - 1) / (1 + r))) := by
    rw [show optJ K r A = fun τ ↦ (1 - (1 + τ) / (A - r * τ)) * ((K - 1 - r) * τ + A) + K * τ
      from funext (optJ_def K r A)]
    refine (((continuousOn_const.sub ((continuousOn_const.add continuousOn_id).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) hden)).mul
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const))).add
      (continuousOn_const.mul continuousOn_id)
  exact isCompact_Icc.exists_isMinOn ⟨1, le_rfl, hA⟩ hcont

/-- Necessary first-order condition for any minimizer `τ_* ∈ [1, (A - 1)/(1 + r)]` of
`optJ K r A`: either `τ_*` lies on the boundary `{1, (A - 1)/(1 + r)}` or satisfies the
critical-point quadratic `a₀ τ_*^2 + b₀ τ_* + c₀ = 0`. -/
theorem optJ_isMinOn_Icc_cases {K r A τStar : ℝ}
    (hτ : τStar ∈ Set.Icc 1 ((A - 1) / (1 + r)))
    (hden : A - r * τStar ≠ 0)
    (hmin : IsMinOn (optJ K r A) (Set.Icc 1 ((A - 1) / (1 + r))) τStar) :
    τStar = 1 ∨ τStar = (A - 1) / (1 + r) ∨
      optQuadA K r * τStar ^ 2 + optQuadB K r A * τStar + optQuadC K r A = 0 := by
  rcases eq_or_lt_of_le hτ.1 with rfl | h1_lt
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le hτ.2 with htop | h2_lt
    · exact Or.inr (Or.inl htop)
    · refine Or.inr (Or.inr ((deriv_optJ_eq_zero_iff hden).mp ?_))
      rw [(hasDerivAt_optJ (K := K) (r := r) (A := A) hden).deriv]
      exact (hmin.isLocalMin (Icc_mem_nhds h1_lt h2_lt)).hasDerivAt_eq_zero (hasDerivAt_optJ hden)

/-- Sharp closed-form candidate attainment for Section IV (`optJ` minimization on
`[1, (A - 1)/(1 + r)]`): there exists a global minimizer `τ_* ∈ [1, (A - 1)/(1 + r)]` that
is either an endpoint (`1` or `(A - 1)/(1 + r)`), a real root of the quadratic
`a₀ τ^2 + b₀ τ + c₀ = 0` when `a₀ ≠ 0`, or the linear root `-c₀ / b₀` when `a₀ = 0 ∧ b₀ ≠ 0`
(covering the identically-constant case `a₀ = b₀ = c₀ = 0` via the endpoint `τ_* = 1`). -/
theorem optJ_min_attained_at_candidate (K : ℝ) {r A : ℝ}
    (hr : 0 ≤ r) (hA : 1 ≤ (A - 1) / (1 + r)) :
    ∃ τStar ∈ Set.Icc 1 ((A - 1) / (1 + r)),
      IsMinOn (optJ K r A) (Set.Icc 1 ((A - 1) / (1 + r))) τStar ∧
      (τStar = 1 ∨ τStar = (A - 1) / (1 + r) ∨
        (optQuadA K r ≠ 0 ∧
          0 ≤ optQuadB K r A ^ 2 - 4 * optQuadA K r * optQuadC K r A ∧
          (τStar = (-optQuadB K r A +
              Real.sqrt (optQuadB K r A ^ 2 - 4 * optQuadA K r * optQuadC K r A)) /
              (2 * optQuadA K r) ∨
           τStar = (-optQuadB K r A -
              Real.sqrt (optQuadB K r A ^ 2 - 4 * optQuadA K r * optQuadC K r A)) /
              (2 * optQuadA K r))) ∨
        (optQuadA K r = 0 ∧ optQuadB K r A ≠ 0 ∧
          τStar = -optQuadC K r A / optQuadB K r A)) := by
  obtain ⟨τ₀, hτ₀_mem, hτ₀_min⟩ := optJ_exists_isMinOn_Icc K hr hA
  have hden₀ : A - r * τ₀ ≠ 0 := (optJ_den_pos_of_mem_Icc hr hτ₀_mem).ne'
  rcases optJ_isMinOn_Icc_cases hτ₀_mem hden₀ hτ₀_min with rfl | htop | hquad
  · exact ⟨1, hτ₀_mem, hτ₀_min, Or.inl rfl⟩
  · exact ⟨τ₀, hτ₀_mem, hτ₀_min, Or.inr (Or.inl htop)⟩
  · by_cases ha : optQuadA K r = 0
    · by_cases hb : optQuadB K r A = 0
      · have hc : optQuadC K r A = 0 := by
          rw [ha, hb, zero_mul, zero_mul, zero_add, zero_add] at hquad; exact hquad
        have hderiv_zero : ∀ τ ∈ Set.Icc 1 ((A - 1) / (1 + r)),
            HasDerivAt (optJ K r A) 0 τ := fun τ hτ ↦ by
          have hd := hasDerivAt_optJ (K := K) (r := r) (A := A)
            (optJ_den_pos_of_mem_Icc hr hτ).ne'
          rwa [show (optQuadA K r * τ ^ 2 + optQuadB K r A * τ + optQuadC K r A) /
            (A - r * τ) ^ 2 = 0 by rw [ha, hb, hc]; simp] at hd
        have hconst : optJ K r A 1 = optJ K r A τ₀ := by
          have hnorm := (convex_Icc 1 ((A - 1) / (1 + r))).norm_image_sub_le_of_norm_deriv_le
            (fun τ hτ ↦ (hderiv_zero τ hτ).differentiableAt)
            (fun τ hτ ↦ by rw [(hderiv_zero τ hτ).deriv, norm_zero]) hτ₀_mem ⟨le_rfl, hA⟩
          rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
        exact ⟨1, ⟨le_rfl, hA⟩, fun τ hτ ↦ hconst.symm ▸ hτ₀_min hτ, Or.inl rfl⟩
      · have hlin : τ₀ = -optQuadC K r A / optQuadB K r A := by
          rw [ha, zero_mul, zero_add] at hquad; exact eq_div_of_mul_eq hb (by linarith)
        exact ⟨τ₀, hτ₀_mem, hτ₀_min, Or.inr (Or.inr (Or.inr ⟨ha, hb, hlin⟩))⟩
    · obtain ⟨hdisc, hroots⟩ := (quadratic_eq_zero_iff_roots ha).mp hquad
      exact ⟨τ₀, hτ₀_mem, hτ₀_min, Or.inr (Or.inr (Or.inl ⟨ha, hdisc, hroots⟩))⟩

/-- End-to-end two-variable delay-constrained optimization over `(τ, γ)` in Section IV:
under `0 < T`, `0 < t_CP`, `0 ≤ t_DE`, and `1 ≤ (A - 1) / (1 + r)` where `r = t_DE / t_CP` and
`A = T_d / (T * t_CP) - t_EC / t_CP`, there exists a feasible pair `(τ_*, γ_*)` with `1 ≤ τ_*`,
`1 ≤ γ_*`, and `qhetFedTotalRuntime T t_CP t_DE t_EC τ_* γ_* = T_d` that globally minimizes
`optObjective K τ γ` over all feasible `(τ, γ)` satisfying `1 ≤ τ`, `1 ≤ γ`, and the deadline
constraint, with `γ_* = T_d / (T * t_CP) - (1 + t_DE / t_CP) * τ_* - t_EC / t_CP` and `τ_*`
attained at one of the closed-form candidate points. -/
theorem optObjective_delayConstrained_min (K : ℝ) {T : ℕ} (hT : 0 < T)
    {T_d t_CP t_DE t_EC : ℝ} (htCP : 0 < t_CP) (htDE : 0 ≤ t_DE) :
    let r := t_DE / t_CP
    let A := T_d / ((T : ℝ) * t_CP) - t_EC / t_CP
    1 ≤ (A - 1) / (1 + r) →
    ∃ τStar γStar : ℝ,
      1 ≤ τStar ∧
      1 ≤ γStar ∧
      qhetFedTotalRuntime T t_CP t_DE t_EC τStar γStar = T_d ∧
      γStar = T_d / ((T : ℝ) * t_CP) - (1 + t_DE / t_CP) * τStar - t_EC / t_CP ∧
      (∀ τ γ : ℝ, 1 ≤ τ → 1 ≤ γ → qhetFedTotalRuntime T t_CP t_DE t_EC τ γ = T_d →
        optObjective K τStar γStar ≤ optObjective K τ γ) ∧
      (τStar = 1 ∨ τStar = (A - 1) / (1 + r) ∨
        (optQuadA K r ≠ 0 ∧
          0 ≤ optQuadB K r A ^ 2 - 4 * optQuadA K r * optQuadC K r A ∧
          (τStar = (-optQuadB K r A +
              Real.sqrt (optQuadB K r A ^ 2 - 4 * optQuadA K r * optQuadC K r A)) /
              (2 * optQuadA K r) ∨
           τStar = (-optQuadB K r A -
              Real.sqrt (optQuadB K r A ^ 2 - 4 * optQuadA K r * optQuadC K r A)) /
              (2 * optQuadA K r))) ∨
        (optQuadA K r = 0 ∧ optQuadB K r A ≠ 0 ∧
          τStar = -optQuadC K r A / optQuadB K r A)) := by
  intro r A hA
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have htCP_ne : t_CP ≠ 0 := htCP.ne'
  have hr : 0 ≤ r := div_nonneg htDE htCP.le
  have h1r : 0 < 1 + r := by linarith
  obtain ⟨τStar, hτStar_mem, hτStar_min, hτStar_cand⟩ := optJ_min_attained_at_candidate K hr hA
  refine ⟨τStar, A - (1 + r) * τStar, hτStar_mem.1, ?_, ?_, ?_, ?_, hτStar_cand⟩
  · have hmul : τStar * (1 + r) ≤ A - 1 := (le_div_iff₀ h1r).mp hτStar_mem.2
    linarith
  · rw [qhetFedTotalRuntime_def, qhetFedIterDelay_def]
    dsimp only [r, A]
    field_simp [hT_ne, htCP_ne]
    ring
  · dsimp only [r, A]
    ring
  · intro τ γ hτ1 hγ1 hrun
    have hγ_eq : γ = A - (1 + r) * τ := by
      have h := delayConstrainedGamma_eq hrun.symm hT_ne htCP_ne
      dsimp only [r, A] at h ⊢
      linarith
    have hτ_mem : τ ∈ Set.Icc 1 ((A - 1) / (1 + r)) :=
      ⟨hτ1, (le_div_iff₀ h1r).mpr (by linarith)⟩
    have hdenStar : A - r * τStar ≠ 0 := (optJ_den_pos_of_mem_Icc hr hτStar_mem).ne'
    have hden : A - r * τ ≠ 0 := (optJ_den_pos_of_mem_Icc hr hτ_mem).ne'
    rw [optObjective_eq_optJ rfl hdenStar, optObjective_eq_optJ hγ_eq hden]
    exact hτStar_min hτ_mem

end RuntimeAndOptimization

end Papers.arxiv_2403_01540
