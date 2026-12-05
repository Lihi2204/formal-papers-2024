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

import Papers.arxiv_2403_01540.QHetFedConvergence
import Papers.arxiv_2403_01540.QHetFedSeqRegularity

/-!
# Remarks 1–4 and Corollaries 1–3 for `QHetFed`

Formalizes Remarks 1–3 (contraction speed monotonicity in `μ` and `τ + γ`, equal cluster-size
optimality for learning-rate bounds, and additive separability and monotonicity of quantization
and data heterogeneity errors), Corollary 1 and Remark 4 (trade-off between `τ` and `γ` under
constant `τ + γ = β` across the threshold `N/C - 1`), Corollary 2 (`γ = 1` single-local-step
specialization), and Corollary 3 (`C = 1, q₂ = 0` single-cell specialization) of
`arXiv:2403.01540v1`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_01540

section Remarks1To3

/-- Remark 1: Increasing the learning rate `μ` or total step count `τ + γ` reduces the
contraction factor `c = 1 - μ (τ + γ) δ` whenever `0 ≤ δ`. -/
theorem qhetFed_contraction_antitone {μ₁ μ₂ δ : ℝ} {τ₁ γ₁ τ₂ γ₂ : ℕ}
    (hμ₀ : 0 ≤ μ₁) (hμ : μ₁ ≤ μ₂)
    (hτγ : (τ₁ : ℝ) + (γ₁ : ℝ) ≤ (τ₂ : ℝ) + (γ₂ : ℝ)) (hδ : 0 ≤ δ) :
    1 - μ₂ * ((τ₂ : ℝ) + (γ₂ : ℝ)) * δ ≤ 1 - μ₁ * ((τ₁ : ℝ) + (γ₁ : ℝ)) * δ := by
  have h1 : μ₁ * ((τ₁ : ℝ) + (γ₁ : ℝ)) ≤ μ₂ * ((τ₂ : ℝ) + (γ₂ : ℝ)) :=
    mul_le_mul hμ hτγ (by positivity) (hμ₀.trans hμ)
  linarith [mul_le_mul_of_nonneg_right h1 hδ]

/-- Remark 2 (part 1): Equal cluster sizes `N l = N₀` minimize `maxClusterSize N` among all
`C`-cluster partitions with `totalDevices N = C * N₀`. -/
theorem qhetFed_balanced_clusters_optimal_max {C N₀ : ℕ} {N : Fin C → ℕ}
    (hC : 0 < C) (htot : totalDevices N = C * N₀) :
    (N₀ : ℝ) ≤ maxClusterSize N := by
  by_contra hlt
  push Not at hlt
  have heach : ∀ l : Fin C, (N l : ℝ) < (N₀ : ℝ) :=
    fun l ↦ (le_maxClusterSize N l).trans_lt hlt
  have hsum : (totalDevices N : ℝ) < (C : ℝ) * (N₀ : ℝ) := by
    rw [totalDevices_def, Nat.cast_sum]
    calc ∑ l : Fin C, (N l : ℝ)
        < ∑ _l : Fin C, (N₀ : ℝ) := Finset.sum_lt_sum_of_nonempty
            ⟨⟨0, hC⟩, Finset.mem_univ _⟩ fun l _ ↦ heach l
      _ = (C : ℝ) * (N₀ : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htot_eq : (totalDevices N : ℝ) = (C : ℝ) * (N₀ : ℝ) := by exact_mod_cast htot
  linarith

/-- Remark 2 (part 2): Equal cluster sizes `N l = N₀` minimize `maxInvClusterSize N` among all
`C`-cluster partitions with `totalDevices N = C * N₀`. -/
theorem qhetFed_balanced_clusters_optimal_maxInv {C N₀ : ℕ} {N : Fin C → ℕ}
    (hC : 0 < C) (hN₀ : 0 < N₀) (hN : ∀ l, 0 < N l) (htot : totalDevices N = C * N₀) :
    (N₀ : ℝ)⁻¹ ≤ maxInvClusterSize N := by
  have hN₀_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN₀
  by_contra hlt
  push Not at hlt
  have hinv_lt : ∀ l : Fin C, (N l : ℝ)⁻¹ < (N₀ : ℝ)⁻¹ :=
    fun l ↦ (inv_le_maxInvClusterSize N l).trans_lt hlt
  have hgt : ∀ l : Fin C, (N₀ : ℝ) < (N l : ℝ) := by
    intro l
    have hNl_pos : (0 : ℝ) < N l := Nat.cast_pos.mpr (hN l)
    exact (inv_lt_inv₀ hNl_pos hN₀_pos).mp (hinv_lt l)
  have hsum : (C : ℝ) * (N₀ : ℝ) < (totalDevices N : ℝ) := by
    rw [totalDevices_def, Nat.cast_sum]
    calc (C : ℝ) * (N₀ : ℝ)
        = ∑ _l : Fin C, (N₀ : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ < ∑ l : Fin C, (N l : ℝ) := Finset.sum_lt_sum_of_nonempty
          ⟨⟨0, hC⟩, Finset.mem_univ _⟩ fun l _ ↦ hgt l
  have htot_eq : (totalDevices N : ℝ) = (C : ℝ) * (N₀ : ℝ) := by exact_mod_cast htot
  linarith

/-- Remark 2 (part 3): Equal cluster sizes `N l = N₀` allow the widest learning-rate range in
`qhetFedStepCond1Repaired` and `qhetFedStepCond2Repaired`. -/
theorem qhetFed_balanced_clusters_stepCond {C N₀ : ℕ} {N : Fin C → ℕ}
    (hC : 0 < C) (hN₀ : 0 < N₀) (hN : ∀ l, 0 < N l) (htot : totalDevices N = C * N₀)
    {L μ q₁ q₂ : ℝ} (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (τ γ : ℕ) :
    (qhetFedStepCond1Repaired N L μ q₁ q₂ τ γ →
      qhetFedStepCond1Repaired (fun _ : Fin C ↦ N₀) L μ q₁ q₂ τ γ) ∧
    (qhetFedStepCond2Repaired N L μ q₁ q₂ τ γ →
      qhetFedStepCond2Repaired (fun _ : Fin C ↦ N₀) L μ q₁ q₂ τ γ) := by
  have htot_bal : totalDevices (fun _ : Fin C ↦ N₀) = totalDevices N := by
    rw [totalDevices_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, htot]
  have hmax_bal : maxClusterSize (fun _ : Fin C ↦ N₀) = (N₀ : ℝ) := by
    apply le_antisymm
    · rw [maxClusterSize_def]
      exact NNReal.coe_le_coe.mpr
        (Finset.sup_le fun _ _ ↦ (le_rfl : (N₀ : ℝ≥0) ≤ (N₀ : ℝ≥0)))
    · exact le_maxClusterSize (fun _ : Fin C ↦ N₀) ⟨0, hC⟩
  have hmaxInv_bal : maxInvClusterSize (fun _ : Fin C ↦ N₀) = (N₀ : ℝ)⁻¹ := by
    apply le_antisymm
    · rw [maxInvClusterSize_def]
      exact NNReal.coe_le_coe.mpr
        (Finset.sup_le fun _ _ ↦ (le_rfl : ((N₀ : ℝ≥0))⁻¹ ≤ ((N₀ : ℝ≥0))⁻¹))
    · exact inv_le_maxInvClusterSize (fun _ : Fin C ↦ N₀) ⟨0, hC⟩
  have hmax_le : maxClusterSize (fun _ : Fin C ↦ N₀) ≤ maxClusterSize N :=
    hmax_bal ▸ qhetFed_balanced_clusters_optimal_max hC htot
  have hmaxInv_le : maxInvClusterSize (fun _ : Fin C ↦ N₀) ≤ maxInvClusterSize N :=
    hmaxInv_bal ▸ qhetFed_balanced_clusters_optimal_maxInv hC hN₀ hN htot
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [qhetFedStepCond1Repaired_def] at h1 ⊢
    rw [htot_bal]
    have hA :
        (τ : ℝ) * ((τ : ℝ) - 1) + 2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1) +
          2 * q₁ * ((τ : ℝ) + (γ : ℝ)) * maxInvClusterSize (fun _ : Fin C ↦ N₀) ≤
        (τ : ℝ) * ((τ : ℝ) - 1) + 2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1) +
          2 * q₁ * ((τ : ℝ) + (γ : ℝ)) * maxInvClusterSize N := by gcongr
    have hB :
        ((τ : ℝ) + (γ : ℝ)) *
          (1 + q₂ * maxClusterSize (fun _ : Fin C ↦ N₀) / (totalDevices N : ℝ)) +
          (1 + q₂) * q₁ / (totalDevices N : ℝ) ≤
        ((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
          (1 + q₂) * q₁ / (totalDevices N : ℝ) := by gcongr
    have hA' := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2 * L ^ 2 * μ ^ 2)
    have hB' := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2 * L * μ)
    linarith
  · rw [qhetFedStepCond2Repaired_def] at h2 ⊢
    rw [htot_bal]
    have hB :
        ((τ : ℝ) + (γ : ℝ)) *
          (1 + q₂ * maxClusterSize (fun _ : Fin C ↦ N₀) / (totalDevices N : ℝ)) +
          (1 + q₂) * q₁ * (γ : ℝ) / (totalDevices N : ℝ) ≤
        ((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
          (1 + q₂) * q₁ * (γ : ℝ) / (totalDevices N : ℝ) := by gcongr
    have hB' := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2 * L * μ)
    linarith

/-- Remark 3 (part 1): `qhetFedErrorRepaired` is monotone nondecreasing in data heterogeneity
`G^2`. -/
theorem qhetFedErrorRepaired_mono_het (C N : ℕ) {L μ σsq B q₁ q₂ Gsq₁ Gsq₂ : ℝ}
    (hμ : 0 ≤ μ) (hG : Gsq₁ ≤ Gsq₂) (τ γ : ℕ) :
    qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq₁ τ γ ≤
      qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq₂ τ γ := by
  rw [qhetFedErrorRepaired_def, qhetFedErrorRepaired_def]
  have hpref : 0 ≤ μ * ((τ : ℝ) + (γ : ℝ)) := by positivity
  linarith [mul_le_mul_of_nonneg_left hG hpref]

/-- Remark 3 (part 2): `qhetFedErrorRepaired` is monotone nondecreasing in quantization variances
`q₁` and `q₂`. -/
theorem qhetFedErrorRepaired_mono_quant (C N : ℕ) {L μ σsq B q₁ q₁' q₂ q₂' Gsq : ℝ}
    (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hσ : 0 ≤ σsq) (hB : 0 ≤ B)
    (hq₁_nn : 0 ≤ q₁) (hq₂_nn : 0 ≤ q₂) (hq₁ : q₁ ≤ q₁') (hq₂ : q₂ ≤ q₂') (τ γ : ℕ) :
    qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ ≤
      qhetFedErrorRepaired C N L μ σsq B q₁' q₂' Gsq τ γ := by
  rw [qhetFedErrorRepaired_def, qhetFedErrorRepaired_def]
  have h1q1 : 1 + q₁ ≤ 1 + q₁' := by linarith
  have h1q2 : 1 + q₂ ≤ 1 + q₂' := by linarith
  have h1q1_nn : 0 ≤ 1 + q₁ := by linarith
  have hprod : (1 + q₂) * (1 + q₁) ≤ (1 + q₂') * (1 + q₁') :=
    mul_le_mul h1q2 h1q1 h1q1_nn (by linarith)
  have hτ_nn : (0 : ℝ) ≤ (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) := by
    rcases eq_or_lt_of_le (Nat.zero_le τ) with rfl | hτ_pos
    · simp
    · have h1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ_pos
      positivity
  have hpref1 : 0 ≤ L * μ ^ 2 * (σsq / B) := by positivity
  have hpref2 :
      0 ≤ (L * μ / (N : ℝ)) * (C : ℝ) * ((τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ))) :=
    mul_nonneg (by positivity) hτ_nn
  have hpref3 : 0 ≤ (1 / (N : ℝ)) * ((τ : ℝ) + (γ : ℝ)) := by positivity
  have hterm1 :
      (L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) ≤
      (L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁') * (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) := by
    have heq1 :
        (L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) =
        ((L * μ / (N : ℝ)) * (C : ℝ) * ((τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)))) *
          (1 + q₁) := by ring
    have heq2 :
        (L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁') * (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) =
        ((L * μ / (N : ℝ)) * (C : ℝ) * ((τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)))) *
          (1 + q₁') := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left h1q1 hpref2
  have hterm2 :
      (1 / (N : ℝ)) * ((τ : ℝ) + (γ : ℝ)) * (1 + q₂) * (1 + q₁) ≤
      (1 / (N : ℝ)) * ((τ : ℝ) + (γ : ℝ)) * (1 + q₂') * (1 + q₁') := by
    have heq1 :
        (1 / (N : ℝ)) * ((τ : ℝ) + (γ : ℝ)) * (1 + q₂) * (1 + q₁) =
        ((1 / (N : ℝ)) * ((τ : ℝ) + (γ : ℝ))) * ((1 + q₂) * (1 + q₁)) := by ring
    have heq2 :
        (1 / (N : ℝ)) * ((τ : ℝ) + (γ : ℝ)) * (1 + q₂') * (1 + q₁') =
        ((1 / (N : ℝ)) * ((τ : ℝ) + (γ : ℝ))) * ((1 + q₂') * (1 + q₁')) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left hprod hpref3
  have hinner :
      (L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) +
        L * μ * ((γ : ℝ) * ((γ : ℝ) - 1)) +
        (1 / (N : ℝ)) * ((τ : ℝ) + (γ : ℝ)) * (1 + q₂) * (1 + q₁) ≤
      (L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁') * (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) +
        L * μ * ((γ : ℝ) * ((γ : ℝ) - 1)) +
        (1 / (N : ℝ)) * ((τ : ℝ) + (γ : ℝ)) * (1 + q₂') * (1 + q₁') := by
    linarith
  linarith [mul_le_mul_of_nonneg_left hinner hpref1]

/-- Remark 3 (part 3): Additive separability of `qhetFedErrorRepaired` into quantization/stochastic
variance error and data heterogeneity error `μ (τ + γ) G^2`. -/
theorem qhetFedErrorRepaired_separable (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) :
    qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ =
      qhetFedErrorRepaired C N L μ σsq B q₁ q₂ 0 τ γ +
        μ * ((τ : ℝ) + (γ : ℝ)) * Gsq := by
  rw [qhetFedErrorRepaired_def, qhetFedErrorRepaired_def]
  ring

end Remarks1To3

section Corollary1AndRemark4

/-- Algebraic identity from Corollary 1 (`\label{op_gap}` proof): for constant `β = τ + γ`,
`(C/N)(1 + q₁) τ ((τ - 1)/2 + (β - τ)) + (β - τ)(β - τ - 1)/2 =
  (1 - (C/N)(1 + q₁))(τ^2 / 2 - (β - 1/2) τ) + β(β - 1)/2`. -/
theorem paperTradeoffExpr_eq {C N : ℕ} (hN : (N : ℝ) ≠ 0) (q₁ β τ : ℝ) :
    (C : ℝ) / (N : ℝ) * (1 + q₁) * τ * ((τ - 1) / 2 + (β - τ)) +
      (β - τ) * (β - τ - 1) / 2 =
    (1 - (C : ℝ) / (N : ℝ) * (1 + q₁)) * (τ ^ 2 / 2 - (β - 1 / 2) * τ) +
      β * (β - 1) / 2 := by
  field_simp [hN]
  ring

/-- Repaired steady-state error `qhetFedErrorRepaired` under constant `τ + γ = β` (`τ ≤ β`),
isolating the `τ`-dependent quadratic `(1 - (C/N)(1 + q₁)) (τ^2 - (2β - 1) τ)`. -/
theorem qhetFedErrorRepaired_fixedSum_eq {C N : ℕ} (hN : (N : ℝ) ≠ 0)
    (L μ σsq B q₁ q₂ Gsq : ℝ) {τ β : ℕ} (hτβ : τ ≤ β) :
    qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ (β - τ) =
      L ^ 2 * μ ^ 3 * (σsq / B) *
        ((1 - (C : ℝ) / (N : ℝ) * (1 + q₁)) *
          ((τ : ℝ) ^ 2 - (2 * (β : ℝ) - 1) * (τ : ℝ)) +
         (β : ℝ) * ((β : ℝ) - 1)) +
      L * μ ^ 2 * (σsq / B) / (N : ℝ) * (β : ℝ) * (1 + q₂) * (1 + q₁) +
      μ * (β : ℝ) * Gsq := by
  rw [qhetFedErrorRepaired_def, Nat.cast_sub hτβ]
  field_simp [hN]
  ring

private lemma quad_tradeoff_sub_nonpos {τ₁ τ₂ β : ℕ} (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂β : τ₂ ≤ β) :
    ((τ₂ : ℝ) ^ 2 - (2 * (β : ℝ) - 1) * (τ₂ : ℝ)) -
      ((τ₁ : ℝ) ^ 2 - (2 * (β : ℝ) - 1) * (τ₁ : ℝ)) ≤ 0 := by
  rcases eq_or_lt_of_le hτ₁₂ with rfl | hlt
  · simp
  · have hfac :
        ((τ₂ : ℝ) ^ 2 - (2 * (β : ℝ) - 1) * (τ₂ : ℝ)) -
          ((τ₁ : ℝ) ^ 2 - (2 * (β : ℝ) - 1) * (τ₁ : ℝ)) =
        ((τ₂ : ℝ) - (τ₁ : ℝ)) * (((τ₂ : ℝ) + (τ₁ : ℝ)) - (2 * (β : ℝ) - 1)) := by ring
    rw [hfac]
    have hdiff_nn : (0 : ℝ) ≤ (τ₂ : ℝ) - (τ₁ : ℝ) := by
      have h1 : (τ₁ : ℝ) ≤ (τ₂ : ℝ) := Nat.cast_le.mpr hτ₁₂
      linarith
    have hsum_np : ((τ₂ : ℝ) + (τ₁ : ℝ)) - (2 * (β : ℝ) - 1) ≤ 0 := by
      have h1 : τ₁ + 1 ≤ τ₂ := hlt
      have h2 : (τ₁ : ℝ) + 1 ≤ (β : ℝ) := by exact_mod_cast h1.trans hτ₂β
      have h3 : (τ₂ : ℝ) ≤ (β : ℝ) := Nat.cast_le.mpr hτ₂β
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hdiff_nn hsum_np

private lemma quad_tradeoff_sub_neg {τ₁ τ₂ β : ℕ} (hτ₁₂ : τ₁ < τ₂) (hτ₂β : τ₂ < β) :
    ((τ₂ : ℝ) ^ 2 - (2 * (β : ℝ) - 1) * (τ₂ : ℝ)) -
      ((τ₁ : ℝ) ^ 2 - (2 * (β : ℝ) - 1) * (τ₁ : ℝ)) < 0 := by
  have hfac :
      ((τ₂ : ℝ) ^ 2 - (2 * (β : ℝ) - 1) * (τ₂ : ℝ)) -
        ((τ₁ : ℝ) ^ 2 - (2 * (β : ℝ) - 1) * (τ₁ : ℝ)) =
      ((τ₂ : ℝ) - (τ₁ : ℝ)) * (((τ₂ : ℝ) + (τ₁ : ℝ)) - (2 * (β : ℝ) - 1)) := by ring
  rw [hfac]
  have hdiff_pos : (0 : ℝ) < (τ₂ : ℝ) - (τ₁ : ℝ) := by
    have h1 : (τ₁ : ℝ) < (τ₂ : ℝ) := Nat.cast_lt.mpr hτ₁₂
    linarith
  have hsum_neg : ((τ₂ : ℝ) + (τ₁ : ℝ)) - (2 * (β : ℝ) - 1) < 0 := by
    have h1 : (τ₂ : ℝ) ≤ (β : ℝ) - 1 := by
      have : τ₂ + 1 ≤ β := hτ₂β
      have : (τ₂ : ℝ) + 1 ≤ (β : ℝ) := by exact_mod_cast this
      linarith
    have h2 : (τ₁ : ℝ) ≤ (β : ℝ) - 2 := by
      have : τ₁ + 2 ≤ β := Nat.lt_of_lt_of_le (Nat.add_lt_add_right hτ₁₂ 1) hτ₂β
      have : (τ₁ : ℝ) + 2 ≤ (β : ℝ) := by exact_mod_cast this
      linarith
    linarith
  exact mul_neg_of_pos_of_neg hdiff_pos hsum_neg

/-- Corollary 1 (low-quantization-variance regime `q₁ ≤ N/C - 1`): under fixed total steps
`τ + γ = β`, increasing `τ` (so `τ₁ ≤ τ₂ ≤ β`, reducing `γ`) decreases `qhetFedErrorRepaired`. -/
theorem qhetFedErrorRepaired_fixedSum_antitone_of_lt {C N : ℕ}
    (hC : 0 < C) (hN : 0 < N) {L μ σsq B q₁ q₂ Gsq : ℝ}
    (hμ : 0 ≤ μ) (hσ : 0 ≤ σsq) (hB : 0 ≤ B)
    (hq₁ : q₁ ≤ (N : ℝ) / (C : ℝ) - 1) {τ₁ τ₂ β : ℕ} (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂β : τ₂ ≤ β) :
    qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ₂ (β - τ₂) ≤
      qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ₁ (β - τ₁) := by
  have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [qhetFedErrorRepaired_fixedSum_eq hN_pos.ne' L μ σsq B q₁ q₂ Gsq hτ₂β,
    qhetFedErrorRepaired_fixedSum_eq hN_pos.ne' L μ σsq B q₁ q₂ Gsq (hτ₁₂.trans hτ₂β)]
  have hfac_nn : 0 ≤ 1 - (C : ℝ) / (N : ℝ) * (1 + q₁) := by
    have hmul := mul_le_mul_of_nonneg_left (show 1 + q₁ ≤ (N : ℝ) / (C : ℝ) by linarith)
      (div_nonneg hC_pos.le hN_pos.le)
    rw [div_mul_div_cancel₀ hN_pos.ne', div_self hC_pos.ne'] at hmul
    linarith
  have hq_np := quad_tradeoff_sub_nonpos hτ₁₂ hτ₂β
  have hpref_nn : 0 ≤ L ^ 2 * μ ^ 3 * (σsq / B) := by positivity
  have hprod_np :
      (L ^ 2 * μ ^ 3 * (σsq / B)) *
        ((1 - (C : ℝ) / (N : ℝ) * (1 + q₁)) *
          (((τ₂ : ℝ) ^ 2 - (2 * (β : ℝ) - 1) * (τ₂ : ℝ)) -
            ((τ₁ : ℝ) ^ 2 - (2 * (β : ℝ) - 1) * (τ₁ : ℝ)))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hpref_nn (mul_nonpos_of_nonneg_of_nonpos hfac_nn hq_np)
  linarith

/-- Corollary 1 (strict inequality when `q₁ < N/C - 1`): under fixed total steps `τ + γ = β`,
strictly increasing `τ` (`τ₁ < τ₂ < β`) strictly decreases `qhetFedErrorRepaired`. -/
theorem qhetFedErrorRepaired_fixedSum_strictAnti_of_lt {C N : ℕ}
    (hC : 0 < C) (hN : 0 < N) {L μ σsq B q₁ q₂ Gsq : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 < σsq) (hB : 0 < B)
    (hq₁ : q₁ < (N : ℝ) / (C : ℝ) - 1) {τ₁ τ₂ β : ℕ} (hτ₁₂ : τ₁ < τ₂) (hτ₂β : τ₂ < β) :
    qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ₂ (β - τ₂) <
      qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ₁ (β - τ₁) := by
  have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [qhetFedErrorRepaired_fixedSum_eq hN_pos.ne' L μ σsq B q₁ q₂ Gsq hτ₂β.le,
    qhetFedErrorRepaired_fixedSum_eq hN_pos.ne' L μ σsq B q₁ q₂ Gsq (hτ₁₂.le.trans hτ₂β.le)]
  have hfac_pos : 0 < 1 - (C : ℝ) / (N : ℝ) * (1 + q₁) := by
    have hmul := mul_lt_mul_of_pos_left (show 1 + q₁ < (N : ℝ) / (C : ℝ) by linarith)
      (div_pos hC_pos hN_pos)
    rw [div_mul_div_cancel₀ hN_pos.ne', div_self hC_pos.ne'] at hmul
    linarith
  have hq_neg := quad_tradeoff_sub_neg hτ₁₂ hτ₂β
  have hpref_pos : 0 < L ^ 2 * μ ^ 3 * (σsq / B) := by positivity
  have hprod_neg :
      (L ^ 2 * μ ^ 3 * (σsq / B)) *
        ((1 - (C : ℝ) / (N : ℝ) * (1 + q₁)) *
          (((τ₂ : ℝ) ^ 2 - (2 * (β : ℝ) - 1) * (τ₂ : ℝ)) -
            ((τ₁ : ℝ) ^ 2 - (2 * (β : ℝ) - 1) * (τ₁ : ℝ)))) < 0 :=
    mul_neg_of_pos_of_neg hpref_pos (mul_neg_of_pos_of_neg hfac_pos hq_neg)
  linarith

/-- Corollary 1 (high-quantization-variance regime `N/C - 1 ≤ q₁`): under fixed total steps
`τ + γ = β`, decreasing `τ` (from `τ₂` to `τ₁`, increasing `γ`) decreases `qhetFedErrorRepaired`. -/
theorem qhetFedErrorRepaired_fixedSum_monotone_of_gt {C N : ℕ}
    (hC : 0 < C) (hN : 0 < N) {L μ σsq B q₁ q₂ Gsq : ℝ}
    (hμ : 0 ≤ μ) (hσ : 0 ≤ σsq) (hB : 0 ≤ B)
    (hq₁ : (N : ℝ) / (C : ℝ) - 1 ≤ q₁) {τ₁ τ₂ β : ℕ} (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂β : τ₂ ≤ β) :
    qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ₁ (β - τ₁) ≤
      qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ₂ (β - τ₂) := by
  have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [qhetFedErrorRepaired_fixedSum_eq hN_pos.ne' L μ σsq B q₁ q₂ Gsq (hτ₁₂.trans hτ₂β),
    qhetFedErrorRepaired_fixedSum_eq hN_pos.ne' L μ σsq B q₁ q₂ Gsq hτ₂β]
  have hfac_np : 1 - (C : ℝ) / (N : ℝ) * (1 + q₁) ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left (show (N : ℝ) / (C : ℝ) ≤ 1 + q₁ by linarith)
      (div_nonneg hC_pos.le hN_pos.le)
    rw [div_mul_div_cancel₀ hN_pos.ne', div_self hC_pos.ne'] at hmul
    linarith
  have hq_np := quad_tradeoff_sub_nonpos hτ₁₂ hτ₂β
  have hpref_nn : 0 ≤ L ^ 2 * μ ^ 3 * (σsq / B) := by positivity
  have hprod_nn :
      0 ≤ (L ^ 2 * μ ^ 3 * (σsq / B)) *
        ((1 - (C : ℝ) / (N : ℝ) * (1 + q₁)) *
          (((τ₂ : ℝ) ^ 2 - (2 * (β : ℝ) - 1) * (τ₂ : ℝ)) -
            ((τ₁ : ℝ) ^ 2 - (2 * (β : ℝ) - 1) * (τ₁ : ℝ)))) :=
    mul_nonneg hpref_nn (mul_nonneg_of_nonpos_of_nonpos hfac_np hq_np)
  linarith

/-- Corollary 1 (strict inequality when `N/C - 1 < q₁`): under fixed total steps `τ + γ = β`,
strictly decreasing `τ` (`τ₁ < τ₂ < β`, increasing `γ`) strictly decreases
`qhetFedErrorRepaired`. -/
theorem qhetFedErrorRepaired_fixedSum_strictMono_of_gt {C N : ℕ}
    (hC : 0 < C) (hN : 0 < N) {L μ σsq B q₁ q₂ Gsq : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 < σsq) (hB : 0 < B)
    (hq₁ : (N : ℝ) / (C : ℝ) - 1 < q₁)
    {τ₁ τ₂ β : ℕ} (hτ₁₂ : τ₁ < τ₂) (hτ₂β : τ₂ < β) :
    qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ₁ (β - τ₁) <
      qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ₂ (β - τ₂) := by
  have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [qhetFedErrorRepaired_fixedSum_eq hN_pos.ne' L μ σsq B q₁ q₂ Gsq (hτ₁₂.le.trans hτ₂β.le),
    qhetFedErrorRepaired_fixedSum_eq hN_pos.ne' L μ σsq B q₁ q₂ Gsq hτ₂β.le]
  have hfac_neg : 1 - (C : ℝ) / (N : ℝ) * (1 + q₁) < 0 := by
    have hmul := mul_lt_mul_of_pos_left (show (N : ℝ) / (C : ℝ) < 1 + q₁ by linarith)
      (div_pos hC_pos hN_pos)
    rw [div_mul_div_cancel₀ hN_pos.ne', div_self hC_pos.ne'] at hmul
    linarith
  have hq_neg := quad_tradeoff_sub_neg hτ₁₂ hτ₂β
  have hpref_pos : 0 < L ^ 2 * μ ^ 3 * (σsq / B) := by positivity
  have hprod_pos :
      0 < (L ^ 2 * μ ^ 3 * (σsq / B)) *
        ((1 - (C : ℝ) / (N : ℝ) * (1 + q₁)) *
          (((τ₂ : ℝ) ^ 2 - (2 * (β : ℝ) - 1) * (τ₂ : ℝ)) -
            ((τ₁ : ℝ) ^ 2 - (2 * (β : ℝ) - 1) * (τ₁ : ℝ)))) :=
    mul_pos hpref_pos (mul_pos_of_neg_of_neg hfac_neg hq_neg)
  linarith

/-- Corollary 1 & Remark 4 full `T`-round optimality gap comparison when `q₁ ≤ N/C - 1`:
increasing `τ` under fixed `τ + γ = β` reduces the Theorem 1 optimality gap bound. -/
theorem qhetFed_gap_tradeoff_le_of_lt {C N : ℕ} (hC : 0 < C) (hN : 0 < N)
    {L μ σsq B q₁ q₂ Gsq δ initGap : ℝ} {τ₁ τ₂ β T : ℕ}
    (hμ : 0 ≤ μ) (hσ : 0 ≤ σsq) (hB : 0 ≤ B)
    (hc_nn : 0 ≤ 1 - μ * (β : ℝ) * δ) (hc_lt : 1 - μ * (β : ℝ) * δ < 1)
    (hq₁ : q₁ ≤ (N : ℝ) / (C : ℝ) - 1) (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂β : τ₂ ≤ β) :
    let c := 1 - μ * (β : ℝ) * δ
    c ^ T * initGap + ((1 - c ^ T) / (1 - c)) *
        qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ₂ (β - τ₂) ≤
      c ^ T * initGap + ((1 - c ^ T) / (1 - c)) *
        qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ₁ (β - τ₁) := by
  intro c
  have hgeom_nn : 0 ≤ (1 - c ^ T) / (1 - c) := by
    rw [← sum_range_pow_eq_div hc_lt T]
    exact Finset.sum_nonneg fun t _ ↦ pow_nonneg hc_nn t
  have herr := qhetFedErrorRepaired_fixedSum_antitone_of_lt
    (L := L) (q₂ := q₂) (Gsq := Gsq) hC hN hμ hσ hB hq₁ hτ₁₂ hτ₂β
  linarith [mul_le_mul_of_nonneg_left herr hgeom_nn]

/-- Corollary 1 & Remark 4 strict `T`-round optimality gap comparison when `q₁ < N/C - 1`:
strictly increasing `τ` (`τ₁ < τ₂ < β`) under fixed `τ + γ = β` strictly reduces the Theorem 1
optimality gap bound for `0 < T`. -/
theorem qhetFed_gap_tradeoff_lt_of_lt {C N : ℕ} (hC : 0 < C) (hN : 0 < N)
    {L μ σsq B q₁ q₂ Gsq δ initGap : ℝ} {τ₁ τ₂ β T : ℕ}
    (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 < σsq) (hB : 0 < B)
    (hc_nn : 0 ≤ 1 - μ * (β : ℝ) * δ) (hc_lt : 1 - μ * (β : ℝ) * δ < 1)
    (hq₁ : q₁ < (N : ℝ) / (C : ℝ) - 1) (hτ₁₂ : τ₁ < τ₂) (hτ₂β : τ₂ < β) (hT : 0 < T) :
    let c := 1 - μ * (β : ℝ) * δ
    c ^ T * initGap + ((1 - c ^ T) / (1 - c)) *
        qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ₂ (β - τ₂) <
      c ^ T * initGap + ((1 - c ^ T) / (1 - c)) *
        qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ₁ (β - τ₁) := by
  intro c
  have hgeom_pos : 0 < (1 - c ^ T) / (1 - c) :=
    div_pos (sub_pos.mpr (pow_lt_one₀ hc_nn hc_lt hT.ne')) (sub_pos.mpr hc_lt)
  have herr := qhetFedErrorRepaired_fixedSum_strictAnti_of_lt
    (L := L) (q₂ := q₂) (Gsq := Gsq) hC hN hL hμ hσ hB hq₁ hτ₁₂ hτ₂β
  linarith [mul_lt_mul_of_pos_left herr hgeom_pos]

/-- Corollary 1 & Remark 4 full `T`-round optimality gap comparison when `N/C - 1 ≤ q₁`:
decreasing `τ` (increasing `γ`) under fixed `τ + γ = β` reduces the Theorem 1 optimality gap
bound. -/
theorem qhetFed_gap_tradeoff_le_of_gt {C N : ℕ} (hC : 0 < C) (hN : 0 < N)
    {L μ σsq B q₁ q₂ Gsq δ initGap : ℝ} {τ₁ τ₂ β T : ℕ}
    (hμ : 0 ≤ μ) (hσ : 0 ≤ σsq) (hB : 0 ≤ B)
    (hc_nn : 0 ≤ 1 - μ * (β : ℝ) * δ) (hc_lt : 1 - μ * (β : ℝ) * δ < 1)
    (hq₁ : (N : ℝ) / (C : ℝ) - 1 ≤ q₁) (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂β : τ₂ ≤ β) :
    let c := 1 - μ * (β : ℝ) * δ
    c ^ T * initGap + ((1 - c ^ T) / (1 - c)) *
        qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ₁ (β - τ₁) ≤
      c ^ T * initGap + ((1 - c ^ T) / (1 - c)) *
        qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ₂ (β - τ₂) := by
  intro c
  have hgeom_nn : 0 ≤ (1 - c ^ T) / (1 - c) := by
    rw [← sum_range_pow_eq_div hc_lt T]
    exact Finset.sum_nonneg fun t _ ↦ pow_nonneg hc_nn t
  have herr := qhetFedErrorRepaired_fixedSum_monotone_of_gt
    (L := L) (q₂ := q₂) (Gsq := Gsq) hC hN hμ hσ hB hq₁ hτ₁₂ hτ₂β
  linarith [mul_le_mul_of_nonneg_left herr hgeom_nn]

/-- Corollary 1 & Remark 4 strict `T`-round optimality gap comparison when `N/C - 1 < q₁`:
strictly decreasing `τ` (`τ₁ < τ₂ < β`, increasing `γ`) under fixed `τ + γ = β` strictly reduces
the Theorem 1 optimality gap bound for `0 < T`. -/
theorem qhetFed_gap_tradeoff_lt_of_gt {C N : ℕ} (hC : 0 < C) (hN : 0 < N)
    {L μ σsq B q₁ q₂ Gsq δ initGap : ℝ} {τ₁ τ₂ β T : ℕ}
    (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 < σsq) (hB : 0 < B)
    (hc_nn : 0 ≤ 1 - μ * (β : ℝ) * δ) (hc_lt : 1 - μ * (β : ℝ) * δ < 1)
    (hq₁ : (N : ℝ) / (C : ℝ) - 1 < q₁) (hτ₁₂ : τ₁ < τ₂) (hτ₂β : τ₂ < β) (hT : 0 < T) :
    let c := 1 - μ * (β : ℝ) * δ
    c ^ T * initGap + ((1 - c ^ T) / (1 - c)) *
        qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ₁ (β - τ₁) <
      c ^ T * initGap + ((1 - c ^ T) / (1 - c)) *
        qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ₂ (β - τ₂) := by
  intro c
  have hgeom_pos : 0 < (1 - c ^ T) / (1 - c) :=
    div_pos (sub_pos.mpr (pow_lt_one₀ hc_nn hc_lt hT.ne')) (sub_pos.mpr hc_lt)
  have herr := qhetFedErrorRepaired_fixedSum_strictMono_of_gt
    (L := L) (q₂ := q₂) (Gsq := Gsq) hC hN hL hμ hσ hB hq₁ hτ₁₂ hτ₂β
  linarith [mul_lt_mul_of_pos_left herr hgeom_pos]

/-- Remark 4: For QSGD quantization with `s₁` quantization levels (`qsgdVarianceBound d s₁`),
increasing `s₁` reduces `qsgdVarianceBound d s₁`, so high `s₁` enters the `q₁ ≤ N/C - 1`
intra-set-dominant regime of Corollary 1. -/
theorem qsgd_q1_le_threshold_of_le {d s₁ s₂ C N : ℕ}
    (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂)
    (h_thresh : qsgdVarianceBound d s₁ ≤ (N : ℝ) / (C : ℝ) - 1) :
    qsgdVarianceBound d s₂ ≤ (N : ℝ) / (C : ℝ) - 1 :=
  (qsgdVarianceBound_antitone d hs₁ hs).trans h_thresh

end Corollary1AndRemark4

section Corollary2AndCorollary3

/-- Single-step local training learning-rate condition for `QHetFed` when `γ = 1`
(Corollary 2, repaired counterpart of `\label{conalt}`):
`1 - 2 L^2 μ^2 (τ(τ + 1) + 2 q₁ (τ + 1) max_l (1/N_l))
  - 2 L μ ((τ + 1)(1 + q₂ max_l N_l / N) + (1 + q₂) q₁ / N) ≥ 0`. -/
def qhetFedStepCondSingleLocal {C : ℕ} (N : Fin C → ℕ)
    (L μ q₁ q₂ : ℝ) (τ : ℕ) : Prop :=
  0 ≤ 1 - 2 * L ^ 2 * μ ^ 2 *
      ((τ : ℝ) * ((τ : ℝ) + 1) + 2 * q₁ * ((τ : ℝ) + 1) * maxInvClusterSize N) -
    2 * L * μ *
      (((τ : ℝ) + 1) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
        (1 + q₂) * q₁ / (totalDevices N : ℝ))

/-- Single-step local training steady-state error for `QHetFed` when `γ = 1` (Corollary 2):
`L μ^2 (σ^2 / B) ((L μ / N) C (1 + q₁) τ (τ + 1) + (1 / N)(τ + 1)(1 + q₂)(1 + q₁))
  + μ (τ + 1) G^2`. -/
def qhetFedErrorSingleLocal (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ : ℕ) : ℝ :=
  L * μ ^ 2 * (σsq / B) *
    ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * ((τ : ℝ) * ((τ : ℝ) + 1)) +
      (1 / (N : ℝ)) * ((τ : ℝ) + 1) * (1 + q₂) * (1 + q₁)) +
  μ * ((τ : ℝ) + 1) * Gsq

/-- Equivalence between `qhetFedStepCond1Repaired` at `γ = 1` and `qhetFedStepCondSingleLocal`. -/
theorem qhetFedStepCondSingleLocal_iff {C : ℕ} (N : Fin C → ℕ)
    (L μ q₁ q₂ : ℝ) (τ : ℕ) :
    qhetFedStepCond1Repaired N L μ q₁ q₂ τ 1 ↔
      qhetFedStepCondSingleLocal N L μ q₁ q₂ τ := by
  rw [qhetFedStepCond1Repaired_def, qhetFedStepCondSingleLocal]
  have heq1 :
      (τ : ℝ) * ((τ : ℝ) - 1) + 2 * (τ : ℝ) * ((1 : ℕ) : ℝ) +
        ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) +
        2 * q₁ * ((τ : ℝ) + ((1 : ℕ) : ℝ)) * maxInvClusterSize N =
      (τ : ℝ) * ((τ : ℝ) + 1) + 2 * q₁ * ((τ : ℝ) + 1) * maxInvClusterSize N := by
    push_cast
    ring
  have heq2 :
      ((τ : ℝ) + ((1 : ℕ) : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
        (1 + q₂) * q₁ / (totalDevices N : ℝ) =
      ((τ : ℝ) + 1) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
        (1 + q₂) * q₁ / (totalDevices N : ℝ) := by
    push_cast
    rfl
  rw [heq1, heq2]

/-- Identity between `qhetFedErrorRepaired` at `γ = 1` and `qhetFedErrorSingleLocal`. -/
theorem qhetFedErrorSingleLocal_eq (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ : ℕ) :
    qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ 1 =
      qhetFedErrorSingleLocal C N L μ σsq B q₁ q₂ Gsq τ := by
  rw [qhetFedErrorRepaired_def, qhetFedErrorSingleLocal]
  push_cast
  ring

/-- Corollary 2 step-size implication: for `γ = 1` and any `τ : ℕ`, `qhetFedStepCondSingleLocal`
implies `qhetFedStepCond2Repaired N L μ q₁ q₂ τ 1`. -/
theorem qhetFedStepCond2Repaired_one_of_singleLocal {C : ℕ} (N : Fin C → ℕ)
    {L μ q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (τ : ℕ)
    (h1 : qhetFedStepCondSingleLocal N L μ q₁ q₂ τ) :
    qhetFedStepCond2Repaired N L μ q₁ q₂ τ 1 := by
  rw [qhetFedStepCond2Repaired_def]
  rw [qhetFedStepCondSingleLocal] at h1
  push_cast
  have hτ_diff : (0 : ℝ) ≤ (τ : ℝ) * ((τ : ℝ) + 1) - 2 * (τ : ℝ) := by
    rcases eq_or_lt_of_le (Nat.zero_le τ) with rfl | hτ_pos
    · simp
    · have h1_le : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ_pos
      nlinarith
  have hmaxInv_nn : 0 ≤ maxInvClusterSize N := NNReal.coe_nonneg _
  have hcoeff_le :
      2 * (τ : ℝ) * 1 + 1 * (1 - 1) ≤
      (τ : ℝ) * ((τ : ℝ) + 1) + 2 * q₁ * ((τ : ℝ) + 1) * maxInvClusterSize N := by
    have hq1_nn : 0 ≤ 2 * q₁ * ((τ : ℝ) + 1) * maxInvClusterSize N := by positivity
    linarith
  have hquad_le :
      2 * L ^ 2 * μ ^ 2 * (2 * (τ : ℝ) * 1 + 1 * (1 - 1)) ≤
      2 * L ^ 2 * μ ^ 2 *
        ((τ : ℝ) * ((τ : ℝ) + 1) + 2 * q₁ * ((τ : ℝ) + 1) * maxInvClusterSize N) :=
    mul_le_mul_of_nonneg_left hcoeff_le (by positivity)
  have hlin_eq :
      ((τ : ℝ) + 1) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
        (1 + q₂) * q₁ * 1 / (totalDevices N : ℝ) =
      ((τ : ℝ) + 1) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
        (1 + q₂) * q₁ / (totalDevices N : ℝ) := by ring
  rw [hlin_eq]
  linarith

/-- Corollary 2: `T`-round convergence of `QHetFed` with `γ = 1` local step
under the single learning-rate condition `qhetFedStepCondSingleLocal`. -/
theorem qhetFed_convergence_singleLocal {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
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
    {μ : ℝ} (hμ : 0 ≤ μ) (τ T : ℕ)
    (hc_lt : 1 - μ * ((τ : ℝ) + 1) * δ < 1)
    (hcond : qhetFedStepCondSingleLocal N L μ q₁ q₂ τ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : QHetFedSeqSpace C N τ 1 T Ωξ ΩQ₁ ΩQ₂,
      (F (qhetFedIterFin sg Q₁ Q₂ μ τ 1 T w₀ ω T le_rfl) - FStar)
      ∂(qhetFedSeqMeasure N τ 1 T Pξ PQ₁ PQ₂) ≤
    (1 - μ * ((τ : ℝ) + 1) * δ) ^ T * (F w₀ - FStar) +
      ((1 - (1 - μ * ((τ : ℝ) + 1) * δ) ^ T) /
        (1 - (1 - μ * ((τ : ℝ) + 1) * δ))) *
        qhetFedErrorSingleLocal C (totalDevices N) L μ varBound 1 q₁ q₂ Gsq τ := by
  have hc_lt1 : 1 - μ * ((τ : ℝ) + ((1 : ℕ) : ℝ)) * δ < 1 := by
    push_cast
    exact hc_lt
  have h1 : qhetFedStepCond1Repaired N L μ q₁ q₂ τ 1 :=
    (qhetFedStepCondSingleLocal_iff N L μ q₁ q₂ τ).mpr hcond
  have h2 : qhetFedStepCond2Repaired N L μ q₁ q₂ τ 1 :=
    qhetFedStepCond2Repaired_one_of_singleLocal N hQ₁.1 τ hcond
  have hconv := qhetFed_convergence Pξ PQ₁ PQ₂ hC hN Q₁ Q₂ hsmoothF hsg hQ₁ hQ₂ hg_lip
    hhet hpl hδL hμ τ 1 T hc_lt1 h1 h2 w₀
  rw [qhetFedErrorSingleLocal_eq] at hconv
  simpa using hconv

/-- For a single cluster `N : Fin 1 → ℕ`, `totalDevices N = N 0`. -/
@[simp, grind =]
theorem totalDevices_finOne (N : Fin 1 → ℕ) : totalDevices N = N 0 := by
  simp [totalDevices_def]

/-- For a single cluster `N : Fin 1 → ℕ`, `maxClusterSize N = (N 0 : ℝ)`. -/
@[simp, grind =]
theorem maxClusterSize_finOne (N : Fin 1 → ℕ) : maxClusterSize N = (N 0 : ℝ) := by
  simp [maxClusterSize_def]

/-- For a single cluster `N : Fin 1 → ℕ`, `maxInvClusterSize N = (N 0 : ℝ)⁻¹`. -/
@[simp, grind =]
theorem maxInvClusterSize_finOne (N : Fin 1 → ℕ) : maxInvClusterSize N = (N 0 : ℝ)⁻¹ := by
  simp [maxInvClusterSize_def]

/-- Single-cell (`C = 1, q₂ = 0`) first learning-rate condition for `QHetFed` (Corollary 3). -/
def qhetFedStepCond1SingleCluster (N₀ : ℕ) (L μ q₁ : ℝ) (τ γ : ℕ) : Prop :=
  0 ≤ 1 - 2 * L ^ 2 * μ ^ 2 *
      ((τ : ℝ) * ((τ : ℝ) - 1) + 2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1) +
        2 * q₁ * ((τ : ℝ) + (γ : ℝ)) / (N₀ : ℝ)) -
    2 * L * μ * (((τ : ℝ) + (γ : ℝ)) + q₁ / (N₀ : ℝ))

/-- Single-cell (`C = 1, q₂ = 0`) second learning-rate condition for `QHetFed` (Corollary 3). -/
def qhetFedStepCond2SingleCluster (N₀ : ℕ) (L μ q₁ : ℝ) (τ γ : ℕ) : Prop :=
  0 ≤ 1 - 2 * L ^ 2 * μ ^ 2 * (2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1)) -
    2 * L * μ * (((τ : ℝ) + (γ : ℝ)) + q₁ * (γ : ℝ) / (N₀ : ℝ))

/-- Single-cell (`C = 1, q₂ = 0`) steady-state error for `QHetFed` (Corollary 3). -/
def qhetFedErrorSingleCluster (N₀ : ℕ) (L μ σsq B q₁ Gsq : ℝ) (τ γ : ℕ) : ℝ :=
  L * μ ^ 2 * (σsq / B) *
    ((L * μ / (N₀ : ℝ)) * (1 + q₁) * (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) +
      L * μ * ((γ : ℝ) * ((γ : ℝ) - 1)) +
      (1 / (N₀ : ℝ)) * ((τ : ℝ) + (γ : ℝ)) * (1 + q₁)) +
  μ * ((τ : ℝ) + (γ : ℝ)) * Gsq

/-- Equivalence between `qhetFedStepCond1Repaired` on `Fin 1` with `q₂ = 0` and
`qhetFedStepCond1SingleCluster`. -/
theorem qhetFedStepCond1SingleCluster_iff (N : Fin 1 → ℕ) (L μ q₁ : ℝ) (τ γ : ℕ) :
    qhetFedStepCond1Repaired N L μ q₁ 0 τ γ ↔
      qhetFedStepCond1SingleCluster (N 0) L μ q₁ τ γ := by
  rw [qhetFedStepCond1Repaired_def, qhetFedStepCond1SingleCluster]
  simp only [totalDevices_finOne, maxClusterSize_finOne, maxInvClusterSize_finOne,
    zero_mul, zero_div, add_zero, mul_one, one_mul]
  simp_rw [div_eq_mul_inv]

/-- Equivalence between `qhetFedStepCond2Repaired` on `Fin 1` with `q₂ = 0` and
`qhetFedStepCond2SingleCluster`. -/
theorem qhetFedStepCond2SingleCluster_iff (N : Fin 1 → ℕ) (L μ q₁ : ℝ) (τ γ : ℕ) :
    qhetFedStepCond2Repaired N L μ q₁ 0 τ γ ↔
      qhetFedStepCond2SingleCluster (N 0) L μ q₁ τ γ := by
  rw [qhetFedStepCond2Repaired_def, qhetFedStepCond2SingleCluster]
  simp only [totalDevices_finOne, maxClusterSize_finOne, zero_mul, zero_div, add_zero,
    mul_one, one_mul]

/-- Identity between `qhetFedErrorRepaired 1 N₀` with `q₂ = 0` and
`qhetFedErrorSingleCluster N₀`. -/
theorem qhetFedErrorSingleCluster_eq (N₀ : ℕ) (L μ σsq B q₁ Gsq : ℝ) (τ γ : ℕ) :
    qhetFedErrorRepaired 1 N₀ L μ σsq B q₁ 0 Gsq τ γ =
      qhetFedErrorSingleCluster N₀ L μ σsq B q₁ Gsq τ γ := by
  rw [qhetFedErrorRepaired_def, qhetFedErrorSingleCluster]
  simp only [Nat.cast_one, add_zero, mul_one]

/-- Corollary 3: `T`-round convergence of `QHetFed` in the single-cell specialization `C = 1`
and lossless edge-to-cloud communication `q₂ = 0`. -/
theorem qhetFed_convergence_singleCluster {d : ℕ} {N : Fin 1 → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin 1, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    (hN : ∀ l : Fin 1, 0 < N l)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {sg : ∀ l : Fin 1, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin 1, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    {varBound L q₁ Gsq δ FStar : ℝ}
    (hsmoothF : TauCeti.HasLipschitzGrad L F gradF)
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ 0)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖)
    (hhet : HasHeterogeneityBound gradF g Gsq)
    (hpl : TauCeti.IsPolyakLojasiewicz δ FStar F gradF)
    (hδL : δ ≤ L)
    {μ : ℝ} (hμ : 0 ≤ μ) (τ γ T : ℕ)
    (hc_lt : 1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ < 1)
    (hcond1 : qhetFedStepCond1SingleCluster (N 0) L μ q₁ τ γ)
    (hcond2 : qhetFedStepCond2SingleCluster (N 0) L μ q₁ τ γ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω : QHetFedSeqSpace 1 N τ γ T Ωξ ΩQ₁ ΩQ₂,
      (F (qhetFedIterFin sg Q₁ Q₂ μ τ γ T w₀ ω T le_rfl) - FStar)
      ∂(qhetFedSeqMeasure N τ γ T Pξ PQ₁ PQ₂) ≤
    (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T * (F w₀ - FStar) +
      ((1 - (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ) ^ T) /
        (1 - (1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ))) *
        qhetFedErrorSingleCluster (N 0) L μ varBound 1 q₁ Gsq τ γ := by
  have h1 : qhetFedStepCond1Repaired N L μ q₁ 0 τ γ :=
    (qhetFedStepCond1SingleCluster_iff N L μ q₁ τ γ).mpr hcond1
  have h2 : qhetFedStepCond2Repaired N L μ q₁ 0 τ γ :=
    (qhetFedStepCond2SingleCluster_iff N L μ q₁ τ γ).mpr hcond2
  have hconv := qhetFed_convergence Pξ PQ₁ PQ₂ Nat.zero_lt_one hN Q₁ Q₂ hsmoothF hsg hQ₁ hQ₂
    hg_lip hhet hpl hδL hμ τ γ T hc_lt h1 h2 w₀
  rw [totalDevices_finOne, qhetFedErrorSingleCluster_eq] at hconv
  exact hconv

end Corollary2AndCorollary3

end Papers.arxiv_2403_01540
