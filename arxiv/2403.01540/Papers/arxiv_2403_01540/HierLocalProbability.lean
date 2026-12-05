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
import Papers.arxiv_2403_01540.QHetFedSeqGrowth
import Papers.arxiv_2403_01540.QHetFedSeqRegularity

/-!
# Canonical Product Spaces and `L^2` Regularity for `Hier-Local-QSGD`

Defines the repaired step-size condition `hierLocalStepCondRepaired` and steady-state error
`hierLocalErrorRepaired`, constructs canonical stage/round/sequence product probability spaces,
and proves prefix independence, telescoping, joint strong measurability, `MemLp 2` regularity,
quadratic growth (`hierLocalRoundAt_sq_norm_growth`), and smooth loss integrability.

From `IEEEIoTJournal_QHetFed.tex` (`arXiv:2403.01540v1`),
Section III (`Algorithm 2`, `Lemma 1`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2403_01540

/-! ### Repaired step-size condition and steady-state error for `Hier-Local-QSGD` -/

section RepairedHierLocalDefs

/-- Repaired learning-rate condition for `Hier-Local-QSGD`. -/
def hierLocalStepCondRepaired {C : ℕ} (N : Fin C → ℕ) (L μ q₁ q₂ : ℝ) (τ γ : ℕ) : Prop :=
  0 ≤ 1 - 2 * L ^ 2 * μ ^ 2 *
      (2 * (γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) + 2 * (γ : ℝ) * ((γ : ℝ) - 1) +
        4 * q₁ * (τ : ℝ) * (γ : ℝ) ^ 2 * maxInvClusterSize N) -
    2 * L * μ * ((τ : ℝ) * (γ : ℝ) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
      2 * (1 + q₂) * q₁ * (γ : ℝ) / (totalDevices N : ℝ))

/-- Definitional expansion of `hierLocalStepCondRepaired`. -/
theorem hierLocalStepCondRepaired_def {C : ℕ} (N : Fin C → ℕ) (L μ q₁ q₂ : ℝ) (τ γ : ℕ) :
    hierLocalStepCondRepaired N L μ q₁ q₂ τ γ =
      (0 ≤ 1 - 2 * L ^ 2 * μ ^ 2 *
          (2 * (γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) + 2 * (γ : ℝ) * ((γ : ℝ) - 1) +
            4 * q₁ * (τ : ℝ) * (γ : ℝ) ^ 2 * maxInvClusterSize N) -
        2 * L * μ * ((τ : ℝ) * (γ : ℝ) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
          2 * (1 + q₂) * q₁ * (γ : ℝ) / (totalDevices N : ℝ))) := by rfl

/-- Repaired steady-state optimization error for `Hier-Local-QSGD`. -/
def hierLocalErrorRepaired (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) : ℝ :=
  L * μ ^ 2 * (σsq / B) *
    ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + 2 * q₁) * (γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) +
      L * μ * (τ : ℝ) * (γ : ℝ) * ((γ : ℝ) - 1) +
      (1 / (N : ℝ)) * (τ : ℝ) * (γ : ℝ) * (1 + q₂) * (1 + 2 * q₁)) +
  μ * ((τ : ℝ) * (γ : ℝ)) * Gsq

/-- Definitional expansion of `hierLocalErrorRepaired`. -/
theorem hierLocalErrorRepaired_def (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) :
    hierLocalErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ =
      L * μ ^ 2 * (σsq / B) *
        ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + 2 * q₁) * (γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) +
          L * μ * (τ : ℝ) * (γ : ℝ) * ((γ : ℝ) - 1) +
          (1 / (N : ℝ)) * (τ : ℝ) * (γ : ℝ) * (1 + q₂) * (1 + 2 * q₁)) +
      μ * ((τ : ℝ) * (γ : ℝ)) * Gsq := by rfl

private lemma nat_cast_mul_sub_one_nonneg (k : ℕ) : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp
  · exact mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.2 (Nat.one_le_cast.2 hk))

/-- Nonnegativity of `hierLocalErrorRepaired` under nonnegative parameters. -/
theorem hierLocalErrorRepaired_nonneg {C N : ℕ} {L μ σsq B q₁ q₂ Gsq : ℝ}
    (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hσ : 0 ≤ σsq) (hB : 0 ≤ B)
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hG : 0 ≤ Gsq) (τ γ : ℕ) :
    0 ≤ hierLocalErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ := by
  rw [hierLocalErrorRepaired_def]
  have hτ := nat_cast_mul_sub_one_nonneg τ; have hγ := nat_cast_mul_sub_one_nonneg γ
  rw [mul_assoc ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + 2 * q₁) * (γ : ℝ) ^ 2),
    mul_assoc (L * μ * (τ : ℝ))]
  positivity

/-- Whenever `0 < C`, `0 ≤ L`, `0 ≤ μ`, `δ ≤ L`, `0 ≤ q₁`, and `0 ≤ q₂`,
`hierLocalStepCondRepaired` implies `0 ≤ 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ`. -/
theorem hierLocal_contraction_nonneg_of_cond {C : ℕ} {N : Fin C → ℕ} {L μ δ q₁ q₂ : ℝ} {τ γ : ℕ}
    (hC : 0 < C) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hδL : δ ≤ L) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hcond : hierLocalStepCondRepaired N L μ q₁ q₂ τ γ) :
    0 ≤ 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ := by
  rw [hierLocalStepCondRepaired_def] at hcond
  have hmaxN : 0 ≤ maxClusterSize N :=
    (Nat.cast_nonneg (N ⟨0, hC⟩)).trans (le_maxClusterSize N ⟨0, hC⟩)
  have hmaxInv : 0 ≤ maxInvClusterSize N :=
    (inv_nonneg.mpr (Nat.cast_nonneg (N ⟨0, hC⟩))).trans (inv_le_maxInvClusterSize N ⟨0, hC⟩)
  have hτ := nat_cast_mul_sub_one_nonneg τ; have hγ := nat_cast_mul_sub_one_nonneg γ
  have hquad : 0 ≤ 2 * L ^ 2 * μ ^ 2 * (2 * (γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) +
      2 * (γ : ℝ) * ((γ : ℝ) - 1) + 4 * q₁ * (τ : ℝ) * (γ : ℝ) ^ 2 * maxInvClusterSize N) := by
    rw [mul_assoc (2 * (γ : ℝ) ^ 2), mul_assoc 2 (γ : ℝ)]; positivity
  have hτγ : (0 : ℝ) ≤ (τ : ℝ) * (γ : ℝ) := by positivity
  have hq2 : 0 ≤ q₂ * maxClusterSize N / (totalDevices N : ℝ) := by positivity
  have hq1 : 0 ≤ 2 * (1 + q₂) * q₁ * (γ : ℝ) / (totalDevices N : ℝ) := by positivity
  have h1 : (τ : ℝ) * (γ : ℝ) ≤ (τ : ℝ) * (γ : ℝ) *
      (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
      2 * (1 + q₂) * q₁ * (γ : ℝ) / (totalDevices N : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := (1 : ℝ)) hq2) hτγ, hq1]
  linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * L * μ),
    mul_le_mul_of_nonneg_left hδL (mul_nonneg hμ hτγ), mul_nonneg (mul_nonneg hL hμ) hτγ]

end RepairedHierLocalDefs

/-! ### Canonical product probability spaces and evaluators for `Hier-Local-QSGD` -/

section HierLocalSpaces

/-- One-stage intra-set randomness `(ξ_stage, u_edge)` for `Hier-Local-QSGD`. -/
abbrev HierStageSpace (C : ℕ) (N : Fin C → ℕ) (γ : ℕ) (Ωξ ΩQ₁ : Type*) : Type _ :=
  (Fin γ → ∀ l : Fin C, Fin (N l) → Ωξ) × (∀ l : Fin C, Fin (N l) → ΩQ₁)

/-- Canonical product probability measure on `HierStageSpace C N γ Ωξ ΩQ₁`. -/
def hierStageMeasure {C : ℕ} (N : Fin C → ℕ) (γ : ℕ) {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) : Measure (HierStageSpace C N γ Ωξ ΩQ₁) :=
  (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l ↦ Measure.pi fun n ↦ Pξ l n).prod
    (Measure.pi fun l ↦ Measure.pi fun _ : Fin (N l) ↦ PQ₁)

/-- Definitional expansion of `hierStageMeasure`. -/
theorem hierStageMeasure_def {C : ℕ} (N : Fin C → ℕ) (γ : ℕ) {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) :
    hierStageMeasure N γ Pξ PQ₁ =
      (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l ↦ Measure.pi fun n ↦ Pξ l n).prod
        (Measure.pi fun l ↦ Measure.pi fun _ : Fin (N l) ↦ PQ₁) := by rfl

/-- `hierStageMeasure` is a probability measure. -/
instance instIsProbabilityMeasureHierStage {C : ℕ} (N : Fin C → ℕ) (γ : ℕ) {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁] :
    IsProbabilityMeasure (hierStageMeasure N γ Pξ PQ₁) := by
  rw [hierStageMeasure_def]; infer_instance

/-- Canonical one-round sample space `(stages, uCloud)` for `Hier-Local-QSGD`. -/
abbrev HierLocalRoundSpace (C : ℕ) (N : Fin C → ℕ) (τ γ : ℕ) (Ωξ ΩQ₁ ΩQ₂ : Type*) : Type _ :=
  (Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) × (Fin C → ΩQ₂)

/-- Canonical product probability measure on `HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂`. -/
def hierLocalRoundMeasure {C : ℕ} (N : Fin C → ℕ) (τ γ : ℕ) {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂) :
    Measure (HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) :=
  (Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁).prod (Measure.pi fun _ : Fin C ↦ PQ₂)

/-- Definitional expansion of `hierLocalRoundMeasure`. -/
theorem hierLocalRoundMeasure_def {C : ℕ} (N : Fin C → ℕ) (τ γ : ℕ) {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂) :
    hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂ =
      (Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁).prod
        (Measure.pi fun _ : Fin C ↦ PQ₂) := by rfl

/-- `hierLocalRoundMeasure` is a probability measure. -/
instance instIsProbabilityMeasureHierLocalRound {C : ℕ} (N : Fin C → ℕ) (τ γ : ℕ)
    {Ωξ ΩQ₁ ΩQ₂ : Type*} [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂] :
    IsProbabilityMeasure (hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂) := by
  rw [hierLocalRoundMeasure_def]; infer_instance

/-- Canonical `T`-round sample space `Fin T → HierLocalRoundSpace` for `Hier-Local-QSGD`. -/
abbrev HierLocalSeqSpace (C : ℕ) (N : Fin C → ℕ) (τ γ T : ℕ) (Ωξ ΩQ₁ ΩQ₂ : Type*) : Type _ :=
  Fin T → HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂

/-- Canonical product probability measure across rounds `t : Fin T` for `Hier-Local-QSGD`. -/
def hierLocalSeqMeasure {C : ℕ} (N : Fin C → ℕ) (τ γ T : ℕ) {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂) :
    Measure (HierLocalSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂) :=
  Measure.pi fun _ : Fin T ↦ hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂

/-- Definitional expansion of `hierLocalSeqMeasure`. -/
theorem hierLocalSeqMeasure_def {C : ℕ} (N : Fin C → ℕ) (τ γ T : ℕ) {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂) :
    hierLocalSeqMeasure N τ γ T Pξ PQ₁ PQ₂ =
      Measure.pi fun _ : Fin T ↦ hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂ := by rfl

/-- `hierLocalSeqMeasure` is a probability measure. -/
instance instIsProbabilityMeasureHierLocalSeq {C : ℕ} (N : Fin C → ℕ) (τ γ T : ℕ)
    {Ωξ ΩQ₁ ΩQ₂ : Type*} [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂] :
    IsProbabilityMeasure (hierLocalSeqMeasure N τ γ T Pξ PQ₁ PQ₂) := by
  rw [hierLocalSeqMeasure_def]; infer_instance

/-- Evaluates one round of `Hier-Local-QSGD` (`hierLocalRound`) on `HierLocalRoundSpace`. -/
def hierLocalRoundAt {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d)) (μ : ℝ) (τ γ : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (ω : HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) :
    EuclideanSpace ℝ (Fin d) :=
  hierLocalRound stochGrad Q₁ Q₂ μ τ γ w₀
    (fun l n i j ↦ (ω.1 i).1 j l n) (fun l n i ↦ (ω.1 i).2 l n) ω.2

/-- Definitional expansion of `hierLocalRoundAt`. -/
theorem hierLocalRoundAt_def {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d)) (μ : ℝ) (τ γ : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (ω : HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) :
    hierLocalRoundAt stochGrad Q₁ Q₂ μ τ γ w₀ ω = hierLocalRound stochGrad Q₁ Q₂ μ τ γ w₀
      (fun l n i j ↦ (ω.1 i).1 j l n) (fun l n i ↦ (ω.1 i).2 l n) ω.2 := by rfl

/-- Evaluates the `k`-round `Hier-Local-QSGD` iterate (`0 ≤ k ≤ T`) on `HierLocalSeqSpace`. -/
def hierLocalIterFin {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d)) (μ : ℝ) (τ γ T : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (ω : HierLocalSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂) :
    (k : ℕ) → k ≤ T → EuclideanSpace ℝ (Fin d)
  | 0, _ => w₀
  | k + 1, hk => hierLocalRoundAt stochGrad Q₁ Q₂ μ τ γ
      (hierLocalIterFin stochGrad Q₁ Q₂ μ τ γ T w₀ ω k (Nat.le_of_succ_le hk)) (ω ⟨k, hk⟩)

/-- At step `0`, `hierLocalIterFin` equals `w₀`. -/
@[simp, grind =]
theorem hierLocalIterFin_zero {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d)) (μ : ℝ) (τ γ T : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (ω : HierLocalSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂) (h0 : 0 ≤ T) :
    hierLocalIterFin stochGrad Q₁ Q₂ μ τ γ T w₀ ω 0 h0 = w₀ := by rfl

/-- At step `k + 1`, `hierLocalIterFin` advances via `hierLocalRoundAt`. -/
theorem hierLocalIterFin_succ {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d)) (μ : ℝ) (τ γ T : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (ω : HierLocalSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂)
    (k : ℕ) (hk : k + 1 ≤ T) :
    hierLocalIterFin stochGrad Q₁ Q₂ μ τ γ T w₀ ω (k + 1) hk =
      hierLocalRoundAt stochGrad Q₁ Q₂ μ τ γ
        (hierLocalIterFin stochGrad Q₁ Q₂ μ τ γ T w₀ ω k (Nat.le_of_succ_le hk))
        (ω ⟨k, hk⟩) := by rfl

/-- `hierLocalIterFin` agrees with `hierLocalIter` on any infinite extension of the
`T`-round sample sequence. -/
theorem hierLocalIterFin_eq_hierLocalIter {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d)) (μ : ℝ) (τ γ T : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (ω : HierLocalSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂)
    (ω₀ : HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) :
    let ωExt : ℕ → HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ :=
      fun t ↦ if ht : t < T then ω ⟨t, ht⟩ else ω₀
    ∀ k (hk : k ≤ T), hierLocalIterFin stochGrad Q₁ Q₂ μ τ γ T w₀ ω k hk =
      hierLocalIter stochGrad Q₁ Q₂ μ τ γ w₀ (fun t l n i j ↦ ((ωExt t).1 i).1 j l n)
        (fun t l n i ↦ ((ωExt t).1 i).2 l n) (fun t ↦ (ωExt t).2) k := by
  intro ωExt k hk; induction k with
  | zero => rfl
  | succ k ih =>
    have hω : ωExt k = ω ⟨k, hk⟩ := by
      dsimp only [ωExt]; split_ifs with h <;> [rfl; exact absurd hk h]
    rw [hierLocalIterFin_succ, hierLocalIter_succ, ih (Nat.le_of_succ_le hk),
      hierLocalRoundAt_def, ← hω]

end HierLocalSpaces

/-! ### Prefix independence, telescoping, measurability, and `L^2` growth -/

section HierLocalRegularity

private lemma mp_integral_eq {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → E} (hg : Integrable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  have h := integral_map hf.measurable.aemeasurable (hf.map_eq ▸ hg.aestronglyMeasurable)
  rw [hf.map_eq] at h; exact h.symm

private lemma integral_sq_le_affine_sum {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E]
    {F : Ω → E} {G : ι → Ω → ℝ} (hF : MemLp F 2 P) (hG_int : ∀ i, Integrable (G i) P)
    {c₀ c₁ B : ℝ} (hc₁ : 0 ≤ c₁) (hpt : ∀ ω, ‖F ω‖ ^ 2 ≤ c₀ + c₁ * ∑ i : ι, G i ω)
    (hsum : ∑ i : ι, ∫ ω, G i ω ∂P ≤ B) : ∫ ω, ‖F ω‖ ^ 2 ∂P ≤ c₀ + c₁ * B := by
  have hS := integrable_finsetSum Finset.univ fun i _ ↦ hG_int i
  have hm := integral_mono (hF.integrable_norm_pow (by norm_num))
    ((integrable_const c₀).add (hS.const_mul c₁)) hpt
  dsimp only [Pi.add_apply] at hm
  rw [integral_add (integrable_const _) (hS.const_mul _), integral_const, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ hG_int i, probReal_univ, smul_eq_mul, one_mul] at hm
  exact hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hc₁))

private lemma pi_norm_sq_le_sum {C : ℕ} {E : Type*} [NormedAddCommGroup E] (v : Fin C → E) :
    ‖v‖ ^ 2 ≤ ∑ l : Fin C, ‖v l‖ ^ 2 := by
  rcases eq_or_ne C 0 with rfl | hC
  · simp [Subsingleton.elim v 0]
  · have hne : (Finset.univ : Finset (Fin C)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hC⟩, mem_univ _⟩
    obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_sup' hne (fun l : Fin C ↦ ‖v l‖₊)
    rw [Pi.norm_def, ← Finset.sup'_eq_sup hne, hl₀, coe_nnNorm]
    exact Finset.single_le_sum (fun l _ ↦ sq_nonneg (‖v l‖)) (mem_univ l₀)

private lemma sq_norm_avg_le_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] (f : ι → E) :
    ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ‖∑ i : ι, f i‖ ^ 2 ≤ ∑ i : ι, ‖f i‖ ^ 2 := by
  rcases eq_or_ne (Fintype.card ι) 0 with h0 | hne
  · simp [h0, Finset.sum_nonneg]
  · have h2 : ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (Fintype.card ι : ℝ) ≤ 1 := by
      rw [sq, mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hne), mul_one]
      exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hne))
    exact ((mul_le_mul_of_nonneg_left (sq_norm_fintype_sum_le f) (sq_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm).trans ((mul_le_mul_of_nonneg_right h2
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (one_mul _))

private lemma sq_norm_weighted_avg_le_sum {C : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (N : Fin C → ℕ) (f : Fin C → E) :
    ((totalDevices N : ℝ)⁻¹) ^ 2 * ‖∑ l : Fin C, (N l : ℝ) • f l‖ ^ 2 ≤
      (C : ℝ) * ∑ l : Fin C, ‖f l‖ ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (sq_norm_fintype_sum_le fun l ↦ (N l : ℝ) • f l)
    (sq_nonneg _)).trans ?_
  simp only [Fintype.card_fin]; rw [mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (Nat.cast_nonneg C)
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc]
  have hNl : ((totalDevices N : ℝ)⁻¹) ^ 2 * (N l : ℝ) ^ 2 ≤ 1 := by
    rcases eq_or_ne (totalDevices N) 0 with hN0 | hN_ne
    · simp [hN0]
    · rw [inv_pow, inv_mul_le_one₀ (sq_pos_of_ne_zero (Nat.cast_ne_zero.mpr hN_ne))]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (le_totalDevices N l)) 2
  exact (mul_le_mul_of_nonneg_right hNl (sq_nonneg _)).trans_eq (one_mul _)

private lemma integral_quantizer_prod_sub_sq_le {Ω₀ ΩQ : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace ΩQ] {P₀ : Measure Ω₀} {PQ : Measure ΩQ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure PQ] {d : ℕ}
    {Q : EuclideanSpace ℝ (Fin d) → ΩQ → EuclideanSpace ℝ (Fin d)} {q : ℝ}
    (hQ : IsUnbiasedQuantizer PQ Q q) {W : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hW_m : StronglyMeasurable W) (hW_L2 : MemLp W 2 P₀) (w₀ : EuclideanSpace ℝ (Fin d))
    {M : ℝ} (hW_sq : ∫ ω₀, ‖W ω₀‖ ^ 2 ∂P₀ ≤ M) :
    StronglyMeasurable (fun z : Ω₀ × ΩQ ↦ Q (W z.1 - w₀) z.2) ∧
    MemLp (fun z : Ω₀ × ΩQ ↦ Q (W z.1 - w₀) z.2) 2 (P₀.prod PQ) ∧
    ∫ z : Ω₀ × ΩQ, ‖Q (W z.1 - w₀) z.2‖ ^ 2 ∂(P₀.prod PQ) ≤ (1 + q) * (2 * M + 2 * ‖w₀‖ ^ 2) := by
  have hdiff_m : StronglyMeasurable (fun ω₀ ↦ W ω₀ - w₀) := hW_m.sub stronglyMeasurable_const
  have hdiff_L2 : MemLp (fun ω₀ ↦ W ω₀ - w₀) 2 P₀ := hW_L2.sub (memLp_const w₀)
  obtain ⟨hq_m, hq_L2⟩ := memLp_quantizer_comp hQ hdiff_m hdiff_L2
  refine ⟨hq_m, hq_L2, ?_⟩
  have hint1 := hq_L2.integrable_norm_pow (by norm_num); rw [integral_prod _ hint1]
  have hstep_q := integral_mono hint1.integral_prod_left
    ((hdiff_L2.integrable_norm_pow (by norm_num)).const_mul (1 + q))
    fun ω₀ ↦ (memLp_and_sq_norm_quantizer hQ (W ω₀ - w₀)).2
  have hW2 := (hW_L2.integrable_norm_pow (by norm_num)).const_mul 2
  have hint_d2 : Integrable (fun ω₀ ↦ 2 * ‖W ω₀‖ ^ 2 + 2 * ‖w₀‖ ^ 2) P₀ :=
    hW2.add (integrable_const _)
  have hstep_d := integral_mono (hdiff_L2.integrable_norm_pow (by norm_num)) hint_d2
    fun ω₀ ↦ by rw [sub_eq_add_neg]; exact (sq_norm_add_le _ _).trans_eq (by rw [norm_neg])
  rw [integral_const_mul] at hstep_q
  rw [integral_add hW2 (integrable_const _), integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hstep_d
  exact hstep_q.trans (mul_le_mul_of_nonneg_left (hstep_d.trans (add_le_add
    (mul_le_mul_of_nonneg_left hW_sq zero_le_two) le_rfl)) (by positivity [hQ.1]))

private lemma hierLocalTraj_joint_sm {d : ℕ} {Ωξ : Type*} [MeasurableSpace Ωξ]
    {sg : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    (hsg : StronglyMeasurable (Function.uncurry sg)) (μ : ℝ) (γ : ℕ) :
    ∀ j (hj : j ≤ γ), StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × (Fin γ → Ωξ) ↦ qhetFedLocalTraj sg μ γ p.1 p.2 j hj) := by
  intro j hj; induction j with
  | zero => simp_rw [qhetFedLocalTraj_zero]; exact measurable_fst.stronglyMeasurable
  | succ j ih =>
    have ihj := ih (Nat.le_of_succ_le hj); simp_rw [qhetFedLocalTraj_succ]
    exact ihj.sub ((hsg.comp_measurable (ihj.measurable.prodMk
      ((measurable_pi_apply (⟨j, hj⟩ : Fin γ)).comp measurable_snd))).const_smul μ)

private def hierStageKernel {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    (sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d)) (μ : ℝ) (γ : ℕ)
    (wVec : Fin C → EuclideanSpace ℝ (Fin d)) (step : HierStageSpace C N γ Ωξ ΩQ₁) :
    Fin C → EuclideanSpace ℝ (Fin d) :=
  fun l ↦ wVec l + (N l : ℝ)⁻¹ • ∑ n : Fin (N l),
    Q₁ (qhetFedLocalTraj (sg l n) μ γ (wVec l) (fun j ↦ step.1 j l n) γ le_rfl - wVec l)
      (step.2 l n)

private lemma hierStageKernel_joint_sm {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    {sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ l n, StronglyMeasurable (Function.uncurry (sg l n)))
    (hQ₁ : StronglyMeasurable (Function.uncurry Q₁)) (μ : ℝ) (γ : ℕ) :
    StronglyMeasurable (Function.uncurry (hierStageKernel sg Q₁ μ γ)) := by
  rw [stronglyMeasurable_iff_measurable]; refine Measurable.of_eval fun l ↦ ?_
  have hw : Measurable (fun p : (Fin C → EuclideanSpace ℝ (Fin d)) ×
      HierStageSpace C N γ Ωξ ΩQ₁ ↦ p.1 l) := (measurable_pi_apply l).comp measurable_fst
  refine (hw.stronglyMeasurable.add ((Finset.stronglyMeasurable_fun_sum Finset.univ fun n _ ↦
    ?_).const_smul (N l : ℝ)⁻¹)).measurable
  have hbatch : Measurable (fun p : (Fin C → EuclideanSpace ℝ (Fin d)) ×
      HierStageSpace C N γ Ωξ ΩQ₁ ↦ fun j : Fin γ ↦ p.2.1 j l n) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply n).comp ((measurable_pi_apply l).comp
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)))
  exact hQ₁.comp_measurable ((((hierLocalTraj_joint_sm (hsg l n) μ γ γ le_rfl).comp_measurable
    (hw.prodMk hbatch)).sub hw.stronglyMeasurable).measurable.prodMk
    ((measurable_pi_apply n).comp ((measurable_pi_apply l).comp
      (measurable_snd.comp measurable_snd))))

/-- Prefix independence of `hierLocalClusterTraj` at step `k ≤ τ`. -/
theorem hierLocalClusterTraj_indep {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    (sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d)) (μ : ℝ) (τ γ : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : k ≤ τ)
    (ω₁ ω₂ : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁)
    (hprev : ∀ i : Fin τ, i.1 < k → ω₁ i = ω₂ i) :
    (fun l : Fin C ↦ hierLocalClusterTraj sg Q₁ μ τ γ w₀
      (fun l n i j ↦ (ω₁ i).1 j l n) (fun l n i ↦ (ω₁ i).2 l n) l k hk) =
    fun l : Fin C ↦ hierLocalClusterTraj sg Q₁ μ τ γ w₀
      (fun l n i j ↦ (ω₂ i).1 j l n) (fun l n i ↦ (ω₂ i).2 l n) l k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext l; rw [hierLocalClusterTraj_succ, hierLocalClusterTraj_succ, congrFun
      (ih (Nat.le_of_succ_le hk) fun i hi ↦ hprev i (Nat.lt_succ_of_lt hi)) l,
      hprev ⟨k, hk⟩ (Nat.lt_succ_self k)]

/-- Prefix independence of `hierLocalIterFin` at step `k ≤ T`. -/
theorem hierLocalIterFin_indep {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d)) (μ : ℝ) (τ γ T : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : k ≤ T)
    (ω₁ ω₂ : HierLocalSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂)
    (hprev : ∀ t : Fin T, t.1 < k → ω₁ t = ω₂ t) :
    hierLocalIterFin sg Q₁ Q₂ μ τ γ T w₀ ω₁ k hk =
      hierLocalIterFin sg Q₁ Q₂ μ τ γ T w₀ ω₂ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hierLocalIterFin_succ, hierLocalIterFin_succ, ih (Nat.le_of_succ_le hk)
      fun t ht ↦ hprev t (Nat.lt_succ_of_lt ht), hprev ⟨k, hk⟩ (Nat.lt_succ_self k)]

/-- Exact telescoping expansion of `hierLocalClusterTraj ... l k hk - w₀`. -/
theorem hierLocalClusterTraj_sub_eq {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    (sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d)) (μ : ℝ) (τ γ : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (ξBatch : ∀ l : Fin C, Fin (N l) → Fin τ → Fin γ → Ωξ)
    (uEdge : ∀ l : Fin C, Fin (N l) → Fin τ → ΩQ₁) (l : Fin C) (k : ℕ) (hk : k ≤ τ) :
    hierLocalClusterTraj sg Q₁ μ τ γ w₀ ξBatch uEdge l k hk - w₀ =
      ∑ i : Fin τ, if i.1 < k then
        (N l : ℝ)⁻¹ • ∑ n : Fin (N l), Q₁ (qhetFedLocalTraj (sg l n) μ γ
            (hierLocalClusterTraj sg Q₁ μ τ γ w₀ ξBatch uEdge l i.1 (Nat.le_of_lt i.isLt))
            (ξBatch l n i) γ le_rfl -
          hierLocalClusterTraj sg Q₁ μ τ γ w₀ ξBatch uEdge l i.1 (Nat.le_of_lt i.isLt))
          (uEdge l n i) else 0 := by
  induction k with
  | zero => rw [hierLocalClusterTraj_zero]; simp
  | succ k ih =>
    let kFin : Fin τ := ⟨k, hk⟩
    let term : Fin τ → EuclideanSpace ℝ (Fin d) := fun i ↦ (N l : ℝ)⁻¹ • ∑ n : Fin (N l), Q₁
      (qhetFedLocalTraj (sg l n) μ γ (hierLocalClusterTraj sg Q₁ μ τ γ w₀ ξBatch uEdge l i.1
          (Nat.le_of_lt i.isLt)) (ξBatch l n i) γ le_rfl -
        hierLocalClusterTraj sg Q₁ μ τ γ w₀ ξBatch uEdge l i.1 (Nat.le_of_lt i.isLt)) (uEdge l n i)
    have hpt : ∀ i : Fin τ, (if i.1 < k + 1 then term i else 0) =
        (if i.1 < k then term i else 0) + (if i = kFin then term i else 0) := fun i ↦ by
      rcases lt_trichotomy i.1 k with hi | hi | hi
      · simp [hi, Nat.lt_succ_of_lt hi, Fin.ne_of_lt (show i < kFin from hi)]
      · obtain rfl : i = kFin := Fin.ext hi; simp [kFin]
      · simp [Nat.not_lt.mpr hi.le, Nat.not_lt.mpr (Nat.succ_le_of_lt hi),
          (Fin.ne_of_lt (show kFin < i from hi)).symm]
    have hsum_split : (∑ i : Fin τ, if i.1 < k + 1 then term i else 0) =
        (∑ i : Fin τ, if i.1 < k then term i else 0) + term kFin := by
      simp_rw [hpt]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
    rw [hierLocalClusterTraj_succ, add_sub_right_comm, ih (Nat.le_of_succ_le hk)]
    exact hsum_split.symm

/-- Joint strong measurability of `hierLocalClusterTraj` in `(w₀, ω)`. -/
theorem hierLocalClusterTraj_joint_sm {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    {sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d)}
    (hsg : ∀ l n, StronglyMeasurable (Function.uncurry (sg l n)))
    (hQ₁ : StronglyMeasurable (Function.uncurry Q₁)) (μ : ℝ) (τ γ : ℕ) :
    ∀ k (hk : k ≤ τ), StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × (Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) ↦
        fun l : Fin C ↦ hierLocalClusterTraj sg Q₁ μ τ γ p.1
          (fun l' n i j ↦ (p.2 i).1 j l' n) (fun l' n i ↦ (p.2 i).2 l' n) l k hk) := by
  have hK_sm := hierStageKernel_joint_sm hsg hQ₁ μ γ
  intro k hk; induction k with
  | zero =>
    simp_rw [hierLocalClusterTraj_zero]; rw [stronglyMeasurable_iff_measurable]
    exact Measurable.of_eval fun _ ↦ measurable_fst
  | succ k ih =>
    exact hK_sm.comp_measurable ((ih (Nat.le_of_succ_le hk)).measurable.prodMk
      ((measurable_pi_apply (⟨k, hk⟩ : Fin τ)).comp measurable_snd))

/-- Joint strong measurability of `hierLocalRoundAt` in `(w₀, ω)`. -/
theorem hierLocalRoundAt_joint_sm {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    {sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (hsg : ∀ l n, StronglyMeasurable (Function.uncurry (sg l n)))
    (hQ₁ : StronglyMeasurable (Function.uncurry Q₁))
    (hQ₂ : StronglyMeasurable (Function.uncurry Q₂)) (μ : ℝ) (τ γ : ℕ) :
    StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
        hierLocalRoundAt sg Q₁ Q₂ μ τ γ p.1 p.2) := by
  simp_rw [hierLocalRoundAt_def, hierLocalRound_def]
  have hcMod : ∀ l : Fin C, StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) ×
      HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦ hierLocalClusterTraj sg Q₁ μ τ γ p.1
        (fun l' n i j ↦ (p.2.1 i).1 j l' n) (fun l' n i ↦ (p.2.1 i).2 l' n) l τ le_rfl) :=
    fun l ↦ ((continuous_apply l).comp_stronglyMeasurable
      (hierLocalClusterTraj_joint_sm hsg hQ₁ μ τ γ τ le_rfl)).comp_measurable
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact measurable_fst.stronglyMeasurable.add ((Finset.stronglyMeasurable_fun_sum Finset.univ
    fun l _ ↦ (hQ₂.comp_measurable (((hcMod l).sub
      measurable_fst.stronglyMeasurable).measurable.prodMk ((measurable_pi_apply l).comp
      (measurable_snd.comp measurable_snd)))).const_smul (N l : ℝ)).const_smul
    (totalDevices N : ℝ)⁻¹)

section PrivateGrowth

variable {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*} [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
  (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
  [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
  {sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
  {g : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d)) {varBound L q₁ : ℝ}
  (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
  (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
  (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖) (μ : ℝ)
include hsg hQ₁ hg_lip

private lemma hierStageKernel_memLp_and_sq_norm_le (γ : ℕ) :
    ∃ aStep bStep : ℝ, 0 ≤ aStep ∧ 0 ≤ bStep ∧ ∀ wVec : Fin C → EuclideanSpace ℝ (Fin d),
      MemLp (hierStageKernel sg Q₁ μ γ wVec) 2 (hierStageMeasure N γ Pξ PQ₁) ∧
      ∫ step, ‖hierStageKernel sg Q₁ μ γ wVec step‖ ^ 2 ∂(hierStageMeasure N γ Pξ PQ₁) ≤
        aStep + bStep * ‖wVec‖ ^ 2 := by
  choose A₂ B₂ hA₂ hB₂ hLoc_b using fun l n ↦
    qhetFedLocalTraj_sq_norm_growth (Pξ l n) (hsg l n) (hg_lip l n) μ γ
  let aStep := 2 * ∑ l : Fin C, ∑ n : Fin (N l), (1 + q₁) * (2 * A₂ l n)
  let bStep := 2 * (C : ℝ) + 2 * ∑ l : Fin C, ∑ n : Fin (N l), (1 + q₁) * (2 * B₂ l n + 2)
  have h1q : 0 ≤ 1 + q₁ := by positivity [hQ₁.1]
  refine ⟨aStep, bStep, mul_nonneg zero_le_two (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg
    fun n _ ↦ by have := hA₂ l n; positivity), add_nonneg (by positivity)
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun n _ ↦ by
      have := hB₂ l n; positivity)), fun wVec ↦ ?_⟩
  let PStep := hierStageMeasure N γ Pξ PQ₁
  let qterm : ∀ l : Fin C, Fin (N l) → HierStageSpace C N γ Ωξ ΩQ₁ → EuclideanSpace ℝ (Fin d) :=
    fun l n step ↦ Q₁ (qhetFedLocalTraj (sg l n) μ γ (wVec l)
      (fun j ↦ step.1 j l n) γ le_rfl - wVec l) (step.2 l n)
  have hmeas_wVec : StronglyMeasurable (hierStageKernel sg Q₁ μ γ wVec) :=
    (hierStageKernel_joint_sm (fun l n ↦ (hsg l n).2.1) hQ₁.2.1 μ γ).comp_measurable
      (measurable_const.prodMk measurable_id)
  have hterm : ∀ l n, MemLp (qterm l n) 2 PStep ∧ ∫ step, ‖qterm l n step‖ ^ 2 ∂PStep ≤
      (1 + q₁) * (2 * A₂ l n + (2 * B₂ l n + 2) * ‖wVec‖ ^ 2) := fun l n ↦ by
    have hmp : MeasurePreserving (fun step : HierStageSpace C N γ Ωξ ΩQ₁ ↦ (fun j ↦ step.1 j l n,
        step.2 l n)) PStep ((Measure.pi fun _ : Fin γ ↦ Pξ l n).prod PQ₁) :=
      (measurePreserving_pi _ _ fun _ ↦ measurePreserving_clusterDevEval N Pξ l n).prod
        (measurePreserving_clusterDevEval N (fun _ _ ↦ PQ₁) l n)
    obtain ⟨hloc_m, hloc_L2⟩ :=
      memLp_qhetFedLocalTraj (Pξ l n) (hsg l n) (hg_lip l n) μ γ (wVec l) γ le_rfl
    have hbw := pow_le_pow_left₀ (norm_nonneg (wVec l)) (norm_le_pi_norm wVec l) 2
    obtain ⟨_, hq_L2, hq_int⟩ := integral_quantizer_prod_sub_sq_le hQ₁ hloc_m hloc_L2 (wVec l)
      ((hLoc_b l n (wVec l)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbw (hB₂ l n))))
    refine ⟨hq_L2.comp_measurePreserving hmp, ?_⟩
    rw [mp_integral_eq hmp (hq_L2.integrable_norm_pow (by norm_num))]
    exact (hq_int.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbw zero_le_two)) h1q)).trans_eq (by ring)
  have hpt : ∀ step, ‖hierStageKernel sg Q₁ μ γ wVec step‖ ^ 2 ≤ 2 * (C : ℝ) * ‖wVec‖ ^ 2 +
      2 * ∑ l : Fin C, ∑ n : Fin (N l), ‖qterm l n step‖ ^ 2 := fun step ↦ by
    have h1 : ‖hierStageKernel sg Q₁ μ γ wVec step‖ ^ 2 ≤
        ∑ l : Fin C, (2 * ‖wVec l‖ ^ 2 + 2 * ∑ n : Fin (N l), ‖qterm l n step‖ ^ 2) :=
      (pi_norm_sq_le_sum _).trans <| Finset.sum_le_sum fun l _ ↦ (sq_norm_add_le _ _).trans
        (add_le_add le_rfl <| by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          simpa only [Fintype.card_fin] using
            mul_le_mul_of_nonneg_left (sq_norm_avg_le_sum fun n ↦ qterm l n step) zero_le_two)
    have hsum_w : ∑ l : Fin C, ‖wVec l‖ ^ 2 ≤ (C : ℝ) * ‖wVec‖ ^ 2 := (Finset.sum_le_sum
      fun l _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm wVec l) 2).trans_eq
      (by simp [Finset.sum_const])
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1; nlinarith
  have hsum_l : ∀ l, Integrable (fun step ↦ ∑ n : Fin (N l), ‖qterm l n step‖ ^ 2) PStep :=
    fun l ↦ integrable_finsetSum Finset.univ fun n _ ↦
      (hterm l n).1.integrable_norm_pow (by norm_num)
  have hK_L2 : MemLp (hierStageKernel sg Q₁ μ γ wVec) 2 PStep :=
    (memLp_two_iff_integrable_sq_norm hmeas_wVec.aestronglyMeasurable).2 <|
      ((integrable_const (2 * (C : ℝ) * ‖wVec‖ ^ 2)).add
        ((integrable_finsetSum Finset.univ fun l _ ↦ hsum_l l).const_mul 2)).mono'
      ((continuous_norm.pow 2).comp_stronglyMeasurable hmeas_wVec).aestronglyMeasurable
      (Eventually.of_forall fun step ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt step)
  have hsum_bound : ∑ l : Fin C, ∫ step, (∑ n : Fin (N l), ‖qterm l n step‖ ^ 2) ∂PStep ≤
      (∑ l : Fin C, ∑ n : Fin (N l), (1 + q₁) * (2 * A₂ l n)) +
        (∑ l : Fin C, ∑ n : Fin (N l), (1 + q₁) * (2 * B₂ l n + 2)) * ‖wVec‖ ^ 2 := by
    simp_rw [integral_finsetSum Finset.univ fun n _ ↦
      (hterm _ n).1.integrable_norm_pow (by norm_num)]
    calc _ ≤ ∑ l : Fin C, ∑ n : Fin (N l),
          ((1 + q₁) * (2 * A₂ l n) + (1 + q₁) * (2 * B₂ l n + 2) * ‖wVec‖ ^ 2) :=
        Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun n _ ↦
          (hterm l n).2.trans_eq (by ring)
      _ = _ := by simp_rw [Finset.sum_add_distrib]; congr 1; simp_rw [← Finset.sum_mul]
  exact ⟨hK_L2, (integral_sq_le_affine_sum hK_L2 hsum_l zero_le_two hpt hsum_bound).trans_eq
    (by dsimp only [aStep, bStep]; ring)⟩

private lemma hierLocalClusterTraj_memLp_and_growth (τ γ : ℕ) :
    ∀ k (hk : k ≤ τ), ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ w₀ : EuclideanSpace ℝ (Fin d),
      let f := fun (ωStage : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) (l : Fin C) ↦
        hierLocalClusterTraj sg Q₁ μ τ γ w₀
          (fun l' n i j ↦ (ωStage i).1 j l' n) (fun l' n i ↦ (ωStage i).2 l' n) l k hk
      StronglyMeasurable f ∧
      MemLp f 2 (Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) ∧
      ∫ ωStage, ‖f ωStage‖ ^ 2 ∂(Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁) ≤
        A + B * ‖w₀‖ ^ 2 := by
  let PStage := Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁
  let PStep := hierStageMeasure N γ Pξ PQ₁
  obtain ⟨aStep, bStep, haStep, hbStep, hK⟩ :=
    hierStageKernel_memLp_and_sq_norm_le Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ γ
  have hK_sm := hierStageKernel_joint_sm (fun l n ↦ (hsg l n).2.1) hQ₁.2.1 μ γ
  intro k hk; induction k with
  | zero =>
    refine ⟨0, 1, le_rfl, zero_le_one, fun w₀ ↦ ?_⟩
    simp_rw [hierLocalClusterTraj_zero]; refine ⟨stronglyMeasurable_const, memLp_const _, ?_⟩
    rw [integral_const, probReal_univ, one_smul, zero_add, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg w₀)).2 fun _ ↦ le_rfl) 2
  | succ k ih =>
    obtain ⟨A, B, hA, hB, ih_all⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨aStep + bStep * A, bStep * B, by positivity, by positivity, fun w₀ ↦ ?_⟩
    cases τ with
    | zero => omega
    | succ m =>
      let kFin : Fin (m + 1) := ⟨k, hk⟩
      let X : (Fin (m + 1) → HierStageSpace C N γ Ωξ ΩQ₁) → Fin C → EuclideanSpace ℝ (Fin d) :=
        fun ωStage l ↦ hierLocalClusterTraj sg Q₁ μ (m + 1) γ w₀
          (fun l' n i j ↦ (ωStage i).1 j l' n) (fun l' n i ↦ (ωStage i).2 l' n) l k
          (Nat.le_of_succ_le hk)
      have hX_indep : ∀ ωStage (step : HierStageSpace C N γ Ωξ ΩQ₁),
          X (Function.update ωStage kFin step) = X ωStage := fun ωStage step ↦
        hierLocalClusterTraj_indep sg Q₁ μ (m + 1) γ w₀ k (Nat.le_of_succ_le hk) _ _
          fun i hi ↦ Function.update_of_ne (Fin.ne_of_lt hi) step ωStage
      obtain ⟨hX_meas, hX_L2, hX_sq⟩ := ih_all w₀
      change MemLp X 2 PStage at hX_L2; change ∫ ωStage, ‖X ωStage‖ ^ 2 ∂PStage ≤ _ at hX_sq
      obtain ⟨hsucc_meas, hsucc_L2⟩ := memLp_comp_fin_step kFin hX_meas hX_L2 hX_indep hK_sm
        (fun wVec ↦ (hK wVec).1.integrable_norm_pow (by norm_num)) haStep hbStep
        (fun wVec ↦ (hK wVec).2)
      have hstep := integral_comp_fin_step kFin hX_indep
        (K := fun wVec step ↦ ‖hierStageKernel sg Q₁ μ γ wVec step‖ ^ 2)
        (ψ := fun wVec ↦ ∫ step, ‖hierStageKernel sg Q₁ μ γ wVec step‖ ^ 2 ∂PStep)
        (hsucc_L2.integrable_norm_pow (by norm_num)) (fun _ ↦ rfl)
      have hX2 := hX_L2.integrable_norm_pow (by norm_num)
      have hint_dom : Integrable (fun ωStage ↦ aStep + bStep * ‖X ωStage‖ ^ 2) PStage :=
        (integrable_const _).add (hX2.const_mul _)
      have hmeas_psi : StronglyMeasurable (fun wVec : Fin C → EuclideanSpace ℝ (Fin d) ↦
          ∫ step, ‖hierStageKernel sg Q₁ μ γ wVec step‖ ^ 2 ∂PStep) :=
        ((continuous_norm.pow 2).comp_stronglyMeasurable hK_sm).integral_prod_right'
      have hint_psi : Integrable (fun ωStage ↦
          ∫ step, ‖hierStageKernel sg Q₁ μ γ (X ωStage) step‖ ^ 2 ∂PStep) PStage :=
        hint_dom.mono' (hmeas_psi.comp_measurable hX_meas.measurable).aestronglyMeasurable
          (Eventually.of_forall fun ωStage ↦ by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
            exact (hK (X ωStage)).2)
      have haff : ∫ ωStage, (aStep + bStep * ‖X ωStage‖ ^ 2) ∂PStage =
          aStep + bStep * ∫ ωStage, ‖X ωStage‖ ^ 2 ∂PStage := by
        rw [integral_add (integrable_const _) (hX2.const_mul _), integral_const,
          integral_const_mul, probReal_univ, smul_eq_mul, one_mul]
      exact ⟨hsucc_meas, hsucc_L2, ((hstep.trans_le (integral_mono hint_psi hint_dom fun ωStage ↦
        (hK (X ωStage)).2)).trans (haff.le.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hX_sq hbStep)))).trans_eq (by ring)⟩

private lemma hierLocalRoundAt_memLp_and_growth {ΩQ₂ : Type*} [MeasurableSpace ΩQ₂]
    (PQ₂ : Measure ΩQ₂) [IsProbabilityMeasure PQ₂]
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d)) {q₂ : ℝ}
    (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂) (τ γ : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ w₀ : EuclideanSpace ℝ (Fin d),
      MemLp (hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀) 2 (hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂) ∧
      ∫ ω : HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂, ‖hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω‖ ^ 2
        ∂(hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂) ≤ A + B * ‖w₀‖ ^ 2 := by
  obtain ⟨A₁, B₁, hA₁, hB₁, hCl⟩ :=
    hierLocalClusterTraj_memLp_and_growth Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ τ le_rfl
  refine ⟨2 * (C : ℝ) * (C : ℝ) * (1 + q₂) * (2 * A₁),
    2 + 2 * (C : ℝ) * (C : ℝ) * (1 + q₂) * (2 * B₁ + 2),
    by have := hQ₂.1; positivity, by have := hQ₂.1; positivity, fun w₀ ↦ ?_⟩
  let PStage := Measure.pi fun _ : Fin τ ↦ hierStageMeasure N γ Pξ PQ₁
  let PRound := hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂
  obtain ⟨hwAll_meas, hwAll_L2, hCluster⟩ := hCl w₀
  let hw2 := hwAll_L2.integrable_norm_pow (by norm_num)
  let cMod : Fin C → (Fin τ → HierStageSpace C N γ Ωξ ΩQ₁) → EuclideanSpace ℝ (Fin d) :=
    fun l ωStage ↦ hierLocalClusterTraj sg Q₁ μ τ γ w₀
      (fun l' n i j ↦ (ωStage i).1 j l' n) (fun l' n i ↦ (ωStage i).2 l' n) l τ le_rfl
  have hc_m := fun l ↦ (continuous_apply l).comp_stronglyMeasurable hwAll_meas
  have hc_L2 : ∀ l, MemLp (cMod l) 2 PStage := fun l ↦ hwAll_L2.mono (hc_m l).aestronglyMeasurable
    (Eventually.of_forall fun ωStage ↦ norm_le_pi_norm (fun l' ↦ cMod l' ωStage) l)
  have hc_sq : ∀ l, ∫ ωStage, ‖cMod l ωStage‖ ^ 2 ∂PStage ≤ A₁ + B₁ * ‖w₀‖ ^ 2 := fun l ↦
    (integral_mono ((hc_L2 l).integrable_norm_pow (by norm_num)) hw2 fun ωStage ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (fun l' ↦ cMod l' ωStage) l) 2).trans
      hCluster
  let qterm : Fin C → HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ → EuclideanSpace ℝ (Fin d) :=
    fun l ω ↦ Q₂ (cMod l ω.1 - w₀) (ω.2 l)
  have hq2 : ∀ l, MemLp (qterm l) 2 PRound ∧ ∫ ω, ‖qterm l ω‖ ^ 2 ∂PRound ≤
      (1 + q₂) * (2 * (A₁ + B₁ * ‖w₀‖ ^ 2) + 2 * ‖w₀‖ ^ 2) := fun l ↦ by
    have hmp : MeasurePreserving (fun ω : HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
        (ω.1, ω.2 l)) PRound (PStage.prod PQ₂) :=
      (MeasurePreserving.id PStage).prod (measurePreserving_eval (fun _ : Fin C ↦ PQ₂) l)
    obtain ⟨_, h1_L2, h1_int⟩ :=
      integral_quantizer_prod_sub_sq_le hQ₂ (hc_m l) (hc_L2 l) w₀ (hc_sq l)
    refine ⟨h1_L2.comp_measurePreserving hmp, ?_⟩
    rw [mp_integral_eq hmp (h1_L2.integrable_norm_pow (by norm_num))]; exact h1_int
  have hrew : hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ = fun ω ↦
      w₀ + (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, (N l : ℝ) • qterm l ω := by
    ext ω; rw [hierLocalRoundAt_def, hierLocalRound_def]
  have hround_L2 : MemLp (hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀) 2 PRound := hrew.symm ▸
    (memLp_const w₀).add ((memLp_sum_fun (by norm_num) Finset.univ
      fun l _ ↦ (hq2 l).1.const_smul (N l : ℝ)).const_smul (totalDevices N : ℝ)⁻¹)
  have hpt : ∀ ω, ‖hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω‖ ^ 2 ≤
      2 * ‖w₀‖ ^ 2 + 2 * (C : ℝ) * ∑ l : Fin C, ‖qterm l ω‖ ^ 2 := fun ω ↦ by
    rw [hierLocalRoundAt_def, hierLocalRound_def]
    refine (sq_norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact (mul_le_mul_of_nonneg_left (sq_norm_weighted_avg_le_sum N fun l ↦ qterm l ω)
      zero_le_two).trans_eq (by ring)
  exact ⟨hround_L2, (integral_sq_le_affine_sum hround_L2
    (fun l ↦ (hq2 l).1.integrable_norm_pow (by norm_num)) (by positivity) hpt
    (Finset.sum_le_sum fun l _ ↦ (hq2 l).2)).trans_eq (by simp [Finset.sum_const]; ring)⟩

end PrivateGrowth

/-- `Hier-Local-QSGD` cluster trajectory `hierLocalClusterTraj` is strongly measurable and
`MemLp 2` on `Fin τ → HierStageSpace C N γ Ωξ ΩQ₁` for every step `k ≤ τ`. -/
theorem memLp_hierLocalClusterTraj {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁]
    {sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d)) {varBound L q₁ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖) (μ : ℝ) (τ γ : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ k (hk : k ≤ τ),
      StronglyMeasurable (fun ω : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁ ↦ fun l : Fin C ↦
        hierLocalClusterTraj sg Q₁ μ τ γ w₀ (fun l n i j ↦ (ω i).1 j l n)
          (fun l n i ↦ (ω i).2 l n) l k hk) ∧
      MemLp (fun ω : Fin τ → HierStageSpace C N γ Ωξ ΩQ₁ ↦ fun l : Fin C ↦
        hierLocalClusterTraj sg Q₁ μ τ γ w₀ (fun l n i j ↦ (ω i).1 j l n)
          (fun l n i ↦ (ω i).2 l n) l k hk) 2 (Measure.pi fun _ ↦ hierStageMeasure N γ Pξ PQ₁) :=
  fun k hk ↦ by
    obtain ⟨_, _, _, _, h⟩ :=
      hierLocalClusterTraj_memLp_and_growth Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ τ γ k hk
    exact ⟨(h w₀).1, (h w₀).2.1⟩

/-- One-round `Hier-Local-QSGD` update `hierLocalRoundAt` is strongly measurable and `MemLp 2`
on `hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂`. -/
theorem memLp_hierLocalRoundAt {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    {sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d)) {varBound L q₁ q₂ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁) (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖) (μ : ℝ) (τ γ : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    StronglyMeasurable (hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀) ∧
    MemLp (hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀) 2 (hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂) := by
  obtain ⟨_, _, _, _, h⟩ :=
    hierLocalRoundAt_memLp_and_growth Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ PQ₂ Q₂ hQ₂ τ γ
  exact ⟨(hierLocalRoundAt_joint_sm Q₁ Q₂ (fun l n ↦ (hsg l n).2.1) hQ₁.2.1 hQ₂.2.1 μ τ
    γ).comp_measurable (measurable_const.prodMk measurable_id), (h w₀).1⟩

/-- Affine-in-`‖w₀‖^2` second-moment growth bound for `hierLocalRoundAt`. -/
theorem hierLocalRoundAt_sq_norm_growth {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    {sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d)) {varBound L q₁ q₂ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁) (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖) (μ : ℝ) (τ γ : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ w₀ : EuclideanSpace ℝ (Fin d),
      ∫ ω : HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂, ‖hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω‖ ^ 2
        ∂(hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂) ≤ A + B * ‖w₀‖ ^ 2 := by
  obtain ⟨A, B, hA, hB, h⟩ :=
    hierLocalRoundAt_memLp_and_growth Pξ PQ₁ Q₁ hsg hQ₁ hg_lip μ PQ₂ Q₂ hQ₂ τ γ
  exact ⟨A, B, hA, hB, fun w₀ ↦ (h w₀).2⟩

/-- Strong measurability and `MemLp 2` regularity of the `k`-round `Hier-Local-QSGD` iterate
`hierLocalIterFin` on `hierLocalSeqMeasure N τ γ T Pξ PQ₁ PQ₂` for every `k ≤ T`. -/
theorem memLp_hierLocalIterFin {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    {sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d)) {varBound L q₁ q₂ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁) (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖) (μ : ℝ) (τ γ T : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ k (hk : k ≤ T),
      StronglyMeasurable (fun ω : HierLocalSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂ ↦
        hierLocalIterFin sg Q₁ Q₂ μ τ γ T w₀ ω k hk) ∧
      MemLp (fun ω : HierLocalSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂ ↦
        hierLocalIterFin sg Q₁ Q₂ μ τ γ T w₀ ω k hk) 2
        (hierLocalSeqMeasure N τ γ T Pξ PQ₁ PQ₂) := by
  cases T with
  | zero =>
    intro k hk; obtain rfl : k = 0 := by omega
    simp_rw [hierLocalIterFin_zero]; exact ⟨stronglyMeasurable_const, memLp_const w₀⟩
  | succ m =>
    obtain ⟨A, B, hA, hB, hgrowth⟩ :=
      hierLocalRoundAt_sq_norm_growth Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ
    have hK_sm :=
      hierLocalRoundAt_joint_sm Q₁ Q₂ (fun l n ↦ (hsg l n).2.1) hQ₁.2.1 hQ₂.2.1 μ τ γ
    have hK_int : ∀ w, Integrable (fun ω ↦ ‖hierLocalRoundAt sg Q₁ Q₂ μ τ γ w ω‖ ^ 2)
        (hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂) := fun w ↦ (memLp_hierLocalRoundAt Pξ PQ₁
      PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ w).2.integrable_norm_pow (by norm_num)
    intro k hk; induction k with
    | zero => simp_rw [hierLocalIterFin_zero]; exact ⟨stronglyMeasurable_const, memLp_const w₀⟩
    | succ k ih =>
      obtain ⟨ih_meas, ih_L2⟩ := ih (Nat.le_of_succ_le hk)
      let kFin : Fin (m + 1) := ⟨k, hk⟩
      have hindep : ∀ ω u, hierLocalIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀
          (Function.update ω kFin u) k (Nat.le_of_succ_le hk) =
          hierLocalIterFin sg Q₁ Q₂ μ τ γ (m + 1) w₀ ω k (Nat.le_of_succ_le hk) := fun ω u ↦
        hierLocalIterFin_indep sg Q₁ Q₂ μ τ γ (m + 1) w₀ k (Nat.le_of_succ_le hk) _ _ fun t ht ↦
          Function.update_of_ne (Fin.ne_of_lt ht) u ω
      rw [hierLocalSeqMeasure_def N τ γ (m + 1) Pξ PQ₁ PQ₂]
      exact memLp_comp_fin_step kFin ih_meas ih_L2 hindep hK_sm hK_int hA hB hgrowth

/-- Integrability of an `L`-smooth objective `F` along one round of `Hier-Local-QSGD`. -/
theorem integrable_loss_hierLocalRoundAt {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {LF : ℝ}
    (hsmoothF : TauCeti.HasLipschitzGrad LF F gradF)
    {sg : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d)) {varBound L q₁ q₂ : ℝ}
    (hsg : ∀ l n, IsUnbiasedStochGrad (Pξ l n) (sg l n) (g l n) varBound)
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁) (hQ₂ : IsUnbiasedQuantizer PQ₂ Q₂ q₂)
    (hg_lip : ∀ l n w₁ w₂, ‖g l n w₁ - g l n w₂‖ ≤ L * ‖w₁ - w₂‖) (μ : ℝ) (τ γ : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω : HierLocalRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ ↦
      F (hierLocalRoundAt sg Q₁ Q₂ μ τ γ w₀ ω)) (hierLocalRoundMeasure N τ γ Pξ PQ₁ PQ₂) := by
  obtain ⟨hm, hL2⟩ := memLp_hierLocalRoundAt Pξ PQ₁ PQ₂ Q₁ Q₂ hsg hQ₁ hQ₂ hg_lip μ τ γ w₀
  simpa using integrable_loss_sub_of_memLp_two hsmoothF 0 hm hL2

end HierLocalRegularity

end Papers.arxiv_2403_01540
