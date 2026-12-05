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
public import Papers.arxiv_2403_01540.ProbabilityTools
public import Papers.arxiv_2403_01540.SystemAndAlgorithms

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Canonical Product Spaces and `L^2` Kernel Helpers for Hierarchical FL

Defines the repaired step-size conditions and steady-state optimization error `e_rep` for
`QHetFed`, constructs canonical finite-horizon and single-round product probability spaces, and
establishes nested product orthogonality and step-wise `L^2` Markov kernel propagation lemmas.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2403_01540

section AlgebraicAndRepairedDefs

/-- Maximum cluster size `max_l N_l` across all clusters `l : Fin C`. -/
def maxClusterSize {C : ℕ} (N : Fin C → ℕ) : ℝ :=
  ((Finset.univ.sup (fun l : Fin C ↦ (N l : ℝ≥0)) : ℝ≥0) : ℝ)

/-- Definitional expansion of `maxClusterSize`. -/
theorem maxClusterSize_def {C : ℕ} (N : Fin C → ℕ) :
    maxClusterSize N = ((Finset.univ.sup (fun l : Fin C ↦ (N l : ℝ≥0)) : ℝ≥0) : ℝ) := rfl

/-- Over `0` clusters, `maxClusterSize` equals `0`. -/
@[simp, grind =]
theorem maxClusterSize_zero (N : Fin 0 → ℕ) : maxClusterSize N = 0 := by
  simp [maxClusterSize_def]

/-- Every cluster size is bounded above by `maxClusterSize N`. -/
theorem le_maxClusterSize {C : ℕ} (N : Fin C → ℕ) (l : Fin C) :
    (N l : ℝ) ≤ maxClusterSize N :=
  NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun l : Fin C ↦ (N l : ℝ≥0)) (mem_univ l))

/-- Maximum inverse cluster size `max_l (1 / N_l)` across all clusters `l : Fin C`. -/
def maxInvClusterSize {C : ℕ} (N : Fin C → ℕ) : ℝ :=
  ((Finset.univ.sup (fun l : Fin C ↦ ((N l : ℝ≥0)⁻¹)) : ℝ≥0) : ℝ)

/-- Definitional expansion of `maxInvClusterSize`. -/
theorem maxInvClusterSize_def {C : ℕ} (N : Fin C → ℕ) :
    maxInvClusterSize N =
      ((Finset.univ.sup (fun l : Fin C ↦ ((N l : ℝ≥0)⁻¹)) : ℝ≥0) : ℝ) := rfl

/-- Over `0` clusters, `maxInvClusterSize` equals `0`. -/
@[simp, grind =]
theorem maxInvClusterSize_zero (N : Fin 0 → ℕ) : maxInvClusterSize N = 0 := by
  simp [maxInvClusterSize_def]

/-- Every inverse cluster size `(N l)⁻¹` is bounded above by `maxInvClusterSize N`. -/
theorem inv_le_maxInvClusterSize {C : ℕ} (N : Fin C → ℕ) (l : Fin C) :
    (N l : ℝ)⁻¹ ≤ maxInvClusterSize N :=
  NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun l : Fin C ↦ ((N l : ℝ≥0)⁻¹)) (mem_univ l))

/-- Cauchy–Schwarz bound for finite sums in a normed group:
`‖∑ i : Fin k, f i‖^2 ≤ k * ∑ i : Fin k, ‖f i‖^2`. -/
theorem sq_norm_fin_sum_le {E : Type*} [NormedAddCommGroup E] (k : ℕ) (f : Fin k → E) :
    ‖∑ i : Fin k, f i‖ ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i : Fin k, f i‖ ^ 2 ≤ (∑ i : Fin k, ‖f i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have h2 : (∑ i : Fin k, ‖f i‖) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, ‖f i‖ ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin k ↦ ‖f i‖)
  exact h1.trans h2

/-- Cauchy–Schwarz bound for Fintype-indexed sums in a normed group:
`‖∑ i : ι, f i‖^2 ≤ Fintype.card ι * ∑ i : ι, ‖f i‖^2`. -/
theorem sq_norm_fintype_sum_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (f : ι → E) :
    ‖∑ i : ι, f i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i : ι, f i‖ ^ 2 ≤ (∑ i : ι, ‖f i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have h2 : (∑ i : ι, ‖f i‖) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ‖f i‖ ^ 2 := by
    simpa [Finset.card_univ] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : ι ↦ ‖f i‖)
  exact h1.trans h2

/-- Young's squared-norm inequality `‖a + b‖^2 ≤ 2‖a‖^2 + 2‖b‖^2`. -/
theorem sq_norm_add_le {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have ha : 0 ≤ ‖a‖ := norm_nonneg a
  have hb : 0 ≤ ‖b‖ := norm_nonneg b
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Exact identity `∑ i : Fin k, (i : ℝ) = k * (k - 1) / 2` in `ℝ`. -/
theorem sum_fin_cast_eq (k : ℕ) :
    ∑ i : Fin k, (i : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    rw [ih]
    ring

/-- Nested triangular sum bound `∑ i < k, i * ∑ j < i, f j ≤ (k * (k - 1) / 2) * ∑ j < k, f j`
for nonnegative `f : Fin k → ℝ`. -/
theorem sum_fin_mul_lt_sum_le (k : ℕ) {f : Fin k → ℝ} (hf : ∀ j, 0 ≤ f j) :
    ∑ i : Fin k, (i : ℝ) * ∑ j : Fin k, (if j.1 < i.1 then f j else 0) ≤
      ((k : ℝ) * ((k : ℝ) - 1) / 2) * ∑ j : Fin k, f j := by
  calc ∑ i : Fin k, (i : ℝ) * ∑ j : Fin k, (if j.1 < i.1 then f j else 0)
      ≤ ∑ i : Fin k, (i : ℝ) * ∑ j : Fin k, f j := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact hf j
    _ = (∑ i : Fin k, (i : ℝ)) * ∑ j : Fin k, f j := by rw [← Finset.sum_mul]
    _ = ((k : ℝ) * ((k : ℝ) - 1) / 2) * ∑ j : Fin k, f j := by rw [sum_fin_cast_eq]

/-- Double-triangular sum bound:
`∑ i : Fin k, ∑ j : Fin k, (if j.1 < i.1 then f j else 0) ≤ k * ∑ j : Fin k, f j`. -/
theorem sum_fin_lt_sum_le (k : ℕ) {f : Fin k → ℝ} (hf : ∀ j, 0 ≤ f j) :
    ∑ i : Fin k, ∑ j : Fin k, (if j.1 < i.1 then f j else 0) ≤
      (k : ℝ) * ∑ j : Fin k, f j := by
  calc ∑ i : Fin k, ∑ j : Fin k, (if j.1 < i.1 then f j else 0)
      ≤ ∑ _i : Fin k, ∑ j : Fin k, f j := by
        refine Finset.sum_le_sum fun _i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact hf j
    _ = (k : ℝ) * ∑ j : Fin k, f j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact inner-product polarization identity:
`⟪a, b⟫_ℝ = (‖a‖^2 + ‖b‖^2 - ‖a - b‖^2) / 2`. -/
theorem real_inner_eq_norm_sq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) :
    ⟪a, b⟫_ℝ = (‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2) / 2 := by
  rw [norm_sub_sq_real]
  ring

/-- Affine geometric recurrence lemma: if `x (t + 1) ≤ c * x t + e` with `0 ≤ c`, then for all
`t : ℕ`, `x t ≤ c ^ t * x 0 + (∑ s ∈ Finset.range t, c ^ s) * e`. -/
theorem affine_recurrence_le (c e : ℝ) (hc : 0 ≤ c) {x : ℕ → ℝ}
    (hx : ∀ t, x (t + 1) ≤ c * x t + e) (t : ℕ) :
    x t ≤ c ^ t * x 0 + (∑ s ∈ Finset.range t, c ^ s) * e := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsum : ∑ s ∈ Finset.range t, c ^ (s + 1) = c * ∑ s ∈ Finset.range t, c ^ s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ pow_succ' c s
    calc x (t + 1)
        ≤ c * x t + e := hx t
      _ ≤ c * (c ^ t * x 0 + (∑ s ∈ Finset.range t, c ^ s) * e) + e :=
          add_le_add (mul_le_mul_of_nonneg_left ih hc) le_rfl
      _ = c ^ (t + 1) * x 0 + (∑ s ∈ Finset.range (t + 1), c ^ s) * e := by
          rw [Finset.sum_range_succ', pow_zero, hsum]
          ring

/-- Geometric finite sum formula: for `c < 1`,
`∑ s ∈ Finset.range t, c ^ s = (1 - c ^ t) / (1 - c)`. -/
theorem sum_range_pow_eq_div {c : ℝ} (hc : c < 1) (t : ℕ) :
    ∑ s ∈ Finset.range t, c ^ s = (1 - c ^ t) / (1 - c) := by
  have hne : (1 : ℝ) - c ≠ 0 := sub_ne_zero.mpr hc.ne'
  rw [eq_div_iff hne]
  exact geom_sum_mul_neg c t

/-- Repaired first learning-rate condition for `QHetFed`:
`1 - 2 L^2 μ^2 (τ(τ - 1) + 2 τ γ + γ(γ - 1) + 2 q₁ (τ + γ) max_l (1 / N_l))
  - 2 L μ ((τ + γ)(1 + q₂ max_l N_l / N) + (1 + q₂) q₁ / N) ≥ 0`. -/
def qhetFedStepCond1Repaired {C : ℕ} (N : Fin C → ℕ)
    (L μ q₁ q₂ : ℝ) (τ γ : ℕ) : Prop :=
  0 ≤ 1 - 2 * L ^ 2 * μ ^ 2 *
      ((τ : ℝ) * ((τ : ℝ) - 1) + 2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1) +
        2 * q₁ * ((τ : ℝ) + (γ : ℝ)) * maxInvClusterSize N) -
    2 * L * μ *
      (((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
        (1 + q₂) * q₁ / (totalDevices N : ℝ))

/-- Definitional expansion of `qhetFedStepCond1Repaired`. -/
theorem qhetFedStepCond1Repaired_def {C : ℕ} (N : Fin C → ℕ)
    (L μ q₁ q₂ : ℝ) (τ γ : ℕ) :
    qhetFedStepCond1Repaired N L μ q₁ q₂ τ γ =
      (0 ≤ 1 - 2 * L ^ 2 * μ ^ 2 *
          ((τ : ℝ) * ((τ : ℝ) - 1) + 2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1) +
            2 * q₁ * ((τ : ℝ) + (γ : ℝ)) * maxInvClusterSize N) -
        2 * L * μ *
          (((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
            (1 + q₂) * q₁ / (totalDevices N : ℝ))) := rfl

/-- Repaired second learning-rate condition for `QHetFed`:
`1 - 2 L^2 μ^2 (2 τ γ + γ(γ - 1))
  - 2 L μ ((τ + γ)(1 + q₂ max_l N_l / N) + (1 + q₂) q₁ γ / N) ≥ 0`. -/
def qhetFedStepCond2Repaired {C : ℕ} (N : Fin C → ℕ)
    (L μ q₁ q₂ : ℝ) (τ γ : ℕ) : Prop :=
  0 ≤ 1 - 2 * L ^ 2 * μ ^ 2 * (2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1)) -
    2 * L * μ *
      (((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
        (1 + q₂) * q₁ * (γ : ℝ) / (totalDevices N : ℝ))

/-- Definitional expansion of `qhetFedStepCond2Repaired`. -/
theorem qhetFedStepCond2Repaired_def {C : ℕ} (N : Fin C → ℕ)
    (L μ q₁ q₂ : ℝ) (τ γ : ℕ) :
    qhetFedStepCond2Repaired N L μ q₁ q₂ τ γ =
      (0 ≤ 1 - 2 * L ^ 2 * μ ^ 2 * (2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1)) -
        2 * L * μ *
          (((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
            (1 + q₂) * q₁ * (γ : ℝ) / (totalDevices N : ℝ))) := rfl

/-- Repaired steady-state optimization error `e_rep` for `QHetFed`:
`L μ^2 (σ^2 / B) ((L μ / N) C (1 + q₁) τ ((τ - 1) + 2 γ) + L μ γ(γ - 1)
  + (1 / N) (τ + γ)(1 + q₂)(1 + q₁)) + μ (τ + γ) G^2`. -/
def qhetFedErrorRepaired (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) : ℝ :=
  L * μ ^ 2 * (σsq / B) *
    ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) +
      L * μ * ((γ : ℝ) * ((γ : ℝ) - 1)) +
      (1 / (N : ℝ)) * ((τ : ℝ) + (γ : ℝ)) * (1 + q₂) * (1 + q₁)) +
  μ * ((τ : ℝ) + (γ : ℝ)) * Gsq

/-- Definitional expansion of `qhetFedErrorRepaired`. -/
theorem qhetFedErrorRepaired_def (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) :
    qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ =
      L * μ ^ 2 * (σsq / B) *
        ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) +
          L * μ * ((γ : ℝ) * ((γ : ℝ) - 1)) +
          (1 / (N : ℝ)) * ((τ : ℝ) + (γ : ℝ)) * (1 + q₂) * (1 + q₁)) +
      μ * ((τ : ℝ) + (γ : ℝ)) * Gsq := rfl

/-- Whenever `0 ≤ δ ≤ L` and `0 ≤ μ`, `0 ≤ q₁`, `0 ≤ q₂`, `0 < C`,
`qhetFedStepCond2Repaired` implies `0 ≤ 1 - μ (τ + γ) δ`. -/
theorem qhetFed_contraction_nonneg_of_cond2 {C : ℕ} {N : Fin C → ℕ}
    {L μ δ q₁ q₂ : ℝ} {τ γ : ℕ}
    (hC : 0 < C) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hδL : δ ≤ L)
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hcond2 : qhetFedStepCond2Repaired N L μ q₁ q₂ τ γ) :
    0 ≤ 1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ := by
  unfold qhetFedStepCond2Repaired at hcond2
  have hmaxN : 0 ≤ maxClusterSize N :=
    (Nat.cast_nonneg (N ⟨0, hC⟩)).trans (le_maxClusterSize N ⟨0, hC⟩)
  have hq2_term : 0 ≤ q₂ * maxClusterSize N / (totalDevices N : ℝ) := by positivity
  have hq1_term : 0 ≤ (1 + q₂) * q₁ * (γ : ℝ) / (totalDevices N : ℝ) := by positivity
  have hγ_quad : (0 : ℝ) ≤ 2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1) := by
    rcases eq_or_lt_of_le (Nat.zero_le γ) with rfl | hγ_pos
    · simp
    · have hγ1 : (0 : ℝ) ≤ (γ : ℝ) - 1 := by
        have h1 : (1 : ℝ) ≤ (γ : ℝ) := Nat.one_le_cast.mpr hγ_pos
        linarith
      positivity
  have hγ_term : 0 ≤ 2 * L ^ 2 * μ ^ 2 * (2 * (τ : ℝ) * (γ : ℝ) + (γ : ℝ) * ((γ : ℝ) - 1)) :=
    by positivity
  have hτγ_nonneg : (0 : ℝ) ≤ (τ : ℝ) + (γ : ℝ) := by positivity
  have hsub : (τ : ℝ) + (γ : ℝ) ≤
      ((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
        (1 + q₂) * q₁ * (γ : ℝ) / (totalDevices N : ℝ) := by
    have h1 : ((τ : ℝ) + (γ : ℝ)) * 1 ≤
        ((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hq2_term) hτγ_nonneg
    linarith
  have h2Lμ : 0 ≤ 2 * L * μ := by positivity
  have hlin_ge : L * μ * ((τ : ℝ) + (γ : ℝ)) ≤
      2 * L * μ * (((τ : ℝ) + (γ : ℝ)) * (1 + q₂ * maxClusterSize N / (totalDevices N : ℝ)) +
        (1 + q₂) * q₁ * (γ : ℝ) / (totalDevices N : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hsub h2Lμ
    nlinarith [mul_nonneg (mul_nonneg hL hμ) hτγ_nonneg]
  have hμδ : μ * ((τ : ℝ) + (γ : ℝ)) * δ ≤ L * μ * ((τ : ℝ) + (γ : ℝ)) := by
    calc μ * ((τ : ℝ) + (γ : ℝ)) * δ
        ≤ μ * ((τ : ℝ) + (γ : ℝ)) * L :=
          mul_le_mul_of_nonneg_left hδL (mul_nonneg hμ hτγ_nonneg)
      _ = L * μ * ((τ : ℝ) + (γ : ℝ)) := by ring
  linarith

/-- Average loss `(1 / N) ∑_{l,n} F_n^l(w)` inherits `L`-Lipschitz gradient smoothness from
device-wise `L`-smoothness whenever `0 < totalDevices N`. -/
theorem hasLipschitzGrad_avgLoss {d C : ℕ} {N : Fin C → ℕ} {L : ℝ}
    {localLoss : ∀ l : Fin C, Fin (N l) → EuclideanSpace ℝ (Fin d) → ℝ}
    {localGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hNpos : 0 < totalDevices N)
    (hF_eq : ∀ w, F w = (totalDevices N : ℝ)⁻¹ * ∑ l : Fin C, ∑ n : Fin (N l), localLoss l n w)
    (hgradF_eq : ∀ w, gradF w =
      (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, ∑ n : Fin (N l), localGrad l n w)
    (hsmooth : ∀ l n, TauCeti.HasLipschitzGrad L (localLoss l n) (localGrad l n)) :
    TauCeti.HasLipschitzGrad L F gradF := by
  have hL : 0 ≤ L := by
    by_contra hlt
    push Not at hlt
    have h0 : totalDevices N = 0 := by
      rw [totalDevices_def]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_contra hnl
      have hnl_pos : 0 < N l := Nat.pos_of_ne_zero hnl
      exact absurd (hsmooth l ⟨0, hnl_pos⟩).nonneg (not_le.mpr hlt)
    omega
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨hL, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · have hsum : HasFDerivAt
        (fun x ↦ ∑ l : Fin C, ∑ n : Fin (N l), localLoss l n x)
        (∑ l : Fin C, ∑ n : Fin (N l), innerSL ℝ (localGrad l n w)) w := by
      simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun l _ ↦
        HasFDerivAt.fun_sum (u := Finset.univ) fun n _ ↦ (hsmooth l n).hasFDerivAt w
    have hmul := hsum.const_smul (totalDevices N : ℝ)⁻¹
    have hlin : innerSL ℝ (gradF w) =
        (totalDevices N : ℝ)⁻¹ • ∑ l : Fin C, ∑ n : Fin (N l), innerSL ℝ (localGrad l n w) := by
      rw [hgradF_eq w]
      simp [map_smul, map_sum]
    have hfn : ((totalDevices N : ℝ)⁻¹ •
        fun x ↦ ∑ l : Fin C, ∑ n : Fin (N l), localLoss l n x) = F := by
      ext x
      rw [hF_eq x]
      rfl
    rw [hlin, ← hfn]
    exact hmul
  · rw [hgradF_eq w₁, hgradF_eq w₂, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), ← Finset.sum_sub_distrib]
    have hsum_sub :
        ∑ l : Fin C, ((∑ n : Fin (N l), localGrad l n w₁) - ∑ n : Fin (N l), localGrad l n w₂) =
        ∑ l : Fin C, ∑ n : Fin (N l), (localGrad l n w₁ - localGrad l n w₂) := by
      simp only [Finset.sum_sub_distrib]
    rw [hsum_sub]
    have htot_ne : (totalDevices N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    calc (totalDevices N : ℝ)⁻¹ *
          ‖∑ l : Fin C, ∑ n : Fin (N l), (localGrad l n w₁ - localGrad l n w₂)‖
        ≤ (totalDevices N : ℝ)⁻¹ *
          ∑ l : Fin C, ‖∑ n : Fin (N l), (localGrad l n w₁ - localGrad l n w₂)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ (totalDevices N : ℝ)⁻¹ *
          ∑ l : Fin C, ∑ n : Fin (N l), ‖localGrad l n w₁ - localGrad l n w₂‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun l _ ↦ norm_sum_le _ _)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ (totalDevices N : ℝ)⁻¹ *
          ∑ l : Fin C, ∑ _n : Fin (N l), L * ‖w₁ - w₂‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun l _ ↦
              Finset.sum_le_sum fun n _ ↦ (hsmooth l n).lipschitz w₁ w₂)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = L * ‖w₁ - w₂‖ := by
          have hcard : (∑ l : Fin C, ∑ _n : Fin (N l), (1 : ℝ)) = (totalDevices N : ℝ) := by
            rw [totalDevices_def, Nat.cast_sum]
            simp
          have hfac : (∑ l : Fin C, ∑ _n : Fin (N l), L * ‖w₁ - w₂‖) =
              (totalDevices N : ℝ) * (L * ‖w₁ - w₂‖) := by
            rw [← hcard, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul, one_mul]
          rw [hfac, ← mul_assoc, inv_mul_cancel₀ htot_ne, one_mul]

end AlgebraicAndRepairedDefs

/-! ### Canonical product probability spaces for `QHetFed` -/

section QHetFedSpaces

/-- One-step intra-set randomness `(ξ_intra^step, u_intra^step)` across all clusters and devices. -/
abbrev IntraStepSpace (C : ℕ) (N : Fin C → ℕ) (Ωξ ΩQ₁ : Type*) : Type _ :=
  (∀ l : Fin C, Fin (N l) → Ωξ) × (∀ l : Fin C, Fin (N l) → ΩQ₁)

/-- Canonical product probability measure on `IntraStepSpace C N Ωξ ΩQ₁`. -/
def intraStepMeasure {C : ℕ} (N : Fin C → ℕ) {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁) :
    Measure (IntraStepSpace C N Ωξ ΩQ₁) :=
  (Measure.pi fun l ↦ Measure.pi fun n ↦ Pξ l n).prod
    (Measure.pi fun l ↦ Measure.pi fun _ : Fin (N l) ↦ PQ₁)

/-- Definitional expansion of `intraStepMeasure`. -/
theorem intraStepMeasure_def {C : ℕ} (N : Fin C → ℕ) {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁) :
    intraStepMeasure N Pξ PQ₁ =
      (Measure.pi fun l ↦ Measure.pi fun n ↦ Pξ l n).prod
        (Measure.pi fun l ↦ Measure.pi fun _ : Fin (N l) ↦ PQ₁) := rfl

instance instIsProbabilityMeasureIntraStep {C : ℕ} (N : Fin C → ℕ) {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁] :
    IsProbabilityMeasure (intraStepMeasure N Pξ PQ₁) := by
  rw [intraStepMeasure_def]
  infer_instance

/-- Canonical one-round sample space for `QHetFed`:
`(intraSteps, localBatches, uInter, uCloud)`. -/
abbrev QHetFedRoundSpace (C : ℕ) (N : Fin C → ℕ) (τ γ : ℕ)
    (Ωξ ΩQ₁ ΩQ₂ : Type*) : Type _ :=
  (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) ×
  (Fin γ → ∀ l : Fin C, Fin (N l) → Ωξ) ×
  (∀ l : Fin C, Fin (N l) → ΩQ₁) ×
  (Fin C → ΩQ₂)

/-- Canonical product probability measure on `QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂`. -/
def qhetFedRoundMeasure {C : ℕ} (N : Fin C → ℕ) (τ γ : ℕ)
    {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂) :
    Measure (QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) :=
  (Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
    ((Measure.pi fun _ : Fin γ ↦ Measure.pi fun l ↦ Measure.pi fun n ↦ Pξ l n).prod
      ((Measure.pi fun l ↦ Measure.pi fun _ : Fin (N l) ↦ PQ₁).prod
        (Measure.pi fun _ : Fin C ↦ PQ₂)))

/-- Definitional expansion of `qhetFedRoundMeasure`. -/
theorem qhetFedRoundMeasure_def {C : ℕ} (N : Fin C → ℕ) (τ γ : ℕ)
    {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂) :
    qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂ =
      (Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
        ((Measure.pi fun _ : Fin γ ↦ Measure.pi fun l ↦ Measure.pi fun n ↦ Pξ l n).prod
          ((Measure.pi fun l ↦ Measure.pi fun _ : Fin (N l) ↦ PQ₁).prod
            (Measure.pi fun _ : Fin C ↦ PQ₂))) := rfl

instance instIsProbabilityMeasureQHetFedRound {C : ℕ} (N : Fin C → ℕ) (τ γ : ℕ)
    {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂] :
    IsProbabilityMeasure (qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂) := by
  rw [qhetFedRoundMeasure_def]
  infer_instance

/-- Canonical `T`-round sample space `Fin T → QHetFedRoundSpace` for `QHetFed`. -/
abbrev QHetFedSeqSpace (C : ℕ) (N : Fin C → ℕ) (τ γ T : ℕ)
    (Ωξ ΩQ₁ ΩQ₂ : Type*) : Type _ :=
  Fin T → QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂

/-- Canonical product probability measure across rounds `t : Fin T` for `QHetFed`. -/
def qhetFedSeqMeasure {C : ℕ} (N : Fin C → ℕ) (τ γ T : ℕ)
    {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂) :
    Measure (QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂) :=
  Measure.pi fun _ : Fin T ↦ qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂

/-- Definitional expansion of `qhetFedSeqMeasure`. -/
theorem qhetFedSeqMeasure_def {C : ℕ} (N : Fin C → ℕ) (τ γ T : ℕ)
    {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂) :
    qhetFedSeqMeasure N τ γ T Pξ PQ₁ PQ₂ =
      Measure.pi fun _ : Fin T ↦ qhetFedRoundMeasure N τ γ Pξ PQ₁ PQ₂ := rfl

instance instIsProbabilityMeasureQHetFedSeq {C : ℕ} (N : Fin C → ℕ) (τ γ T : ℕ)
    {Ωξ ΩQ₁ ΩQ₂ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁] [MeasurableSpace ΩQ₂]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ)
    (PQ₁ : Measure ΩQ₁) (PQ₂ : Measure ΩQ₂)
    [∀ l n, IsProbabilityMeasure (Pξ l n)]
    [IsProbabilityMeasure PQ₁] [IsProbabilityMeasure PQ₂] :
    IsProbabilityMeasure (qhetFedSeqMeasure N τ γ T Pξ PQ₁ PQ₂) := by
  rw [qhetFedSeqMeasure_def]
  infer_instance

/-- Evaluates one round of `QHetFed` (`qhetFedRound`) at an element of `QHetFedRoundSpace`. -/
def qhetFedRoundAt {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ω : QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) :
    EuclideanSpace ℝ (Fin d) :=
  qhetFedRound stochGrad Q₁ Q₂ μ τ γ w₀
    (fun l n i ↦ (ω.1 i).1 l n)
    (fun l n i ↦ (ω.1 i).2 l n)
    (fun l n j ↦ ω.2.1 j l n)
    ω.2.2.1
    ω.2.2.2

/-- Definitional expansion of `qhetFedRoundAt`. -/
theorem qhetFedRoundAt_def {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ω : QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) :
    qhetFedRoundAt stochGrad Q₁ Q₂ μ τ γ w₀ ω =
      qhetFedRound stochGrad Q₁ Q₂ μ τ γ w₀
        (fun l n i ↦ (ω.1 i).1 l n)
        (fun l n i ↦ (ω.1 i).2 l n)
        (fun l n j ↦ ω.2.1 j l n)
        ω.2.2.1
        ω.2.2.2 := rfl

/-- Evaluates the `k`-round `QHetFed` iterate (`0 ≤ k ≤ T`) on `QHetFedSeqSpace C N τ γ T`. -/
def qhetFedIterFin {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ T : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ω : QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂) :
    (k : ℕ) → k ≤ T → EuclideanSpace ℝ (Fin d)
  | 0, _ => w₀
  | k + 1, hk =>
      qhetFedRoundAt stochGrad Q₁ Q₂ μ τ γ
        (qhetFedIterFin stochGrad Q₁ Q₂ μ τ γ T w₀ ω k (Nat.le_of_succ_le hk))
        (ω ⟨k, hk⟩)

/-- At step `0`, `qhetFedIterFin` equals `w₀`. -/
@[simp, grind =]
theorem qhetFedIterFin_zero {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ T : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ω : QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂) (h0 : 0 ≤ T) :
    qhetFedIterFin stochGrad Q₁ Q₂ μ τ γ T w₀ ω 0 h0 = w₀ := rfl

/-- At step `k + 1`, `qhetFedIterFin` advances via `qhetFedRoundAt`. -/
theorem qhetFedIterFin_succ {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ T : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ω : QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂) (k : ℕ) (hk : k + 1 ≤ T) :
    qhetFedIterFin stochGrad Q₁ Q₂ μ τ γ T w₀ ω (k + 1) hk =
      qhetFedRoundAt stochGrad Q₁ Q₂ μ τ γ
        (qhetFedIterFin stochGrad Q₁ Q₂ μ τ γ T w₀ ω k (Nat.le_of_succ_le hk))
        (ω ⟨k, hk⟩) := rfl

/-- `qhetFedIterFin` agrees with `qhetFedIter` on any infinite extension of the `T`-round
sample sequence. -/
theorem qhetFedIterFin_eq_qhetFedIter {d C : ℕ} {N : Fin C → ℕ} {Ωξ ΩQ₁ ΩQ₂ : Type*}
    (stochGrad : ∀ l : Fin C, Fin (N l) →
      EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d))
    (Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d))
    (Q₂ : EuclideanSpace ℝ (Fin d) → ΩQ₂ → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) (τ γ T : ℕ) (w₀ : EuclideanSpace ℝ (Fin d))
    (ω : QHetFedSeqSpace C N τ γ T Ωξ ΩQ₁ ΩQ₂)
    (ω₀ : QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂) :
    let ωExt : ℕ → QHetFedRoundSpace C N τ γ Ωξ ΩQ₁ ΩQ₂ :=
      fun t ↦ if ht : t < T then ω ⟨t, ht⟩ else ω₀
    ∀ k (hk : k ≤ T),
      qhetFedIterFin stochGrad Q₁ Q₂ μ τ γ T w₀ ω k hk =
        qhetFedIter stochGrad Q₁ Q₂ μ τ γ w₀
          (fun t l n i ↦ ((ωExt t).1 i).1 l n)
          (fun t l n i ↦ ((ωExt t).1 i).2 l n)
          (fun t l n j ↦ (ωExt t).2.1 j l n)
          (fun t ↦ (ωExt t).2.2.1)
          (fun t ↦ (ωExt t).2.2.2) k := by
  intro ωExt k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [qhetFedIterFin, qhetFedIter_succ, ih (Nat.le_of_succ_le hk)]
    have hω : ωExt k = ω ⟨k, hk⟩ := by
      dsimp only [ωExt]
      split_ifs with hlt
      · rfl
      · exact absurd hk hlt
    simp only [qhetFedRoundAt, hω]

/-- Combined intra-and-local stage sample type for unified martingale indexing over
`Fin (τ + γ)`. -/
abbrev QHetFedStageStep (C : ℕ) (N : Fin C → ℕ) (Ωξ ΩQ₁ : Type*) : Type _ :=
  IntraStepSpace C N Ωξ ΩQ₁ × (∀ l : Fin C, Fin (N l) → Ωξ)

/-- Canonical product probability measure on `QHetFedStageStep C N Ωξ ΩQ₁`. -/
def qhetFedStageStepMeasure {C : ℕ} (N : Fin C → ℕ) {Ωξ ΩQ₁ : Type*}
    [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁) :
    Measure (QHetFedStageStep C N Ωξ ΩQ₁) :=
  (intraStepMeasure N Pξ PQ₁).prod (Measure.pi fun l ↦ Measure.pi fun n ↦ Pξ l n)

instance instIsProbabilityMeasureQHetFedStageStep {C : ℕ} (N : Fin C → ℕ)
    {Ωξ ΩQ₁ : Type*} [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁] :
    IsProbabilityMeasure (qhetFedStageStepMeasure N Pξ PQ₁) := by
  rw [qhetFedStageStepMeasure]
  infer_instance

/-- Measure-preserving projection from `Fin (τ + γ) → QHetFedStageStep C N Ωξ ΩQ₁` onto
`(Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × (Fin γ → ∀ l : Fin C, Fin (N l) → Ωξ)`. -/
def qhetFedStageProj {C : ℕ} {N : Fin C → ℕ} (τ γ : ℕ) {Ωξ ΩQ₁ : Type*}
    (ω : Fin (τ + γ) → QHetFedStageStep C N Ωξ ΩQ₁) :
    (Fin τ → IntraStepSpace C N Ωξ ΩQ₁) × (Fin γ → ∀ l : Fin C, Fin (N l) → Ωξ) :=
  (fun i : Fin τ ↦ (ω (Fin.castAdd γ i)).1, fun j : Fin γ ↦ (ω (Fin.natAdd τ j)).2)

theorem measurePreserving_qhetFedStageProj {C : ℕ} (N : Fin C → ℕ) (τ γ : ℕ)
    {Ωξ ΩQ₁ : Type*} [MeasurableSpace Ωξ] [MeasurableSpace ΩQ₁]
    (Pξ : ∀ l : Fin C, Fin (N l) → Measure Ωξ) (PQ₁ : Measure ΩQ₁)
    [∀ l n, IsProbabilityMeasure (Pξ l n)] [IsProbabilityMeasure PQ₁] :
    MeasurePreserving (qhetFedStageProj (N := N) τ γ (Ωξ := Ωξ) (ΩQ₁ := ΩQ₁))
      (Measure.pi fun _ : Fin (τ + γ) ↦ qhetFedStageStepMeasure N Pξ PQ₁)
      ((Measure.pi fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁).prod
        (Measure.pi fun _ : Fin γ ↦ Measure.pi fun l ↦ Measure.pi fun n ↦ Pξ l n)) := by
  let S := QHetFedStageStep C N Ωξ ΩQ₁
  let PS := qhetFedStageStepMeasure N Pξ PQ₁
  have hmp1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin τ ⊕ Fin γ ↦ S) finSumFinEquiv.symm)
      (Measure.pi fun _ : Fin (τ + γ) ↦ PS)
      (Measure.pi fun _ : Fin τ ⊕ Fin γ ↦ PS) :=
    measurePreserving_piCongrLeft (fun _ : Fin τ ⊕ Fin γ ↦ PS) finSumFinEquiv.symm
  have hmp2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin τ ⊕ Fin γ ↦ PS)
  have hmp3 := (measurePreserving_pi (fun _ : Fin τ ↦ PS)
      (fun _ : Fin τ ↦ intraStepMeasure N Pξ PQ₁) fun _ ↦ measurePreserving_fst).prod
    (measurePreserving_pi (fun _ : Fin γ ↦ PS)
      (fun _ : Fin γ ↦ Measure.pi fun l ↦ Measure.pi fun n ↦ Pξ l n)
      fun _ ↦ measurePreserving_snd)
  have hcomp :
      ((fun p : (Fin τ → S) × (Fin γ → S) ↦ (fun i ↦ (p.1 i).1, fun j ↦ (p.2 j).2)) ∘
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin τ ⊕ Fin γ ↦ S)) ∘
          (MeasurableEquiv.piCongrLeft (fun _ : Fin τ ⊕ Fin γ ↦ S) finSumFinEquiv.symm))) =
      qhetFedStageProj (N := N) τ γ (Ωξ := Ωξ) (ΩQ₁ := ΩQ₁) := by
    funext ω
    rw [Prod.ext_iff]
    constructor
    · funext i
      have hl : (Sum.inl i : Fin τ ⊕ Fin γ) = finSumFinEquiv.symm (Fin.castAdd γ i) := by
        rw [← finSumFinEquiv_apply_left i, finSumFinEquiv.symm_apply_apply]
      change ((MeasurableEquiv.piCongrLeft (fun _ : Fin τ ⊕ Fin γ ↦ S) finSumFinEquiv.symm) ω
        (Sum.inl i)).1 = (ω (Fin.castAdd γ i)).1
      rw [hl, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      simp
    · funext j
      have hr : (Sum.inr j : Fin τ ⊕ Fin γ) = finSumFinEquiv.symm (Fin.natAdd τ j) := by
        rw [← finSumFinEquiv_apply_right j, finSumFinEquiv.symm_apply_apply]
      change ((MeasurableEquiv.piCongrLeft (fun _ : Fin τ ⊕ Fin γ ↦ S) finSumFinEquiv.symm) ω
        (Sum.inr j)).2 = (ω (Fin.natAdd τ j)).2
      rw [hr, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      simp
  rw [← hcomp]
  exact hmp3.comp (hmp2.comp hmp1)

end QHetFedSpaces

/-! ### General probability helpers for nested products and quantizers -/

section NestedProbabilityHelpers

/-- Nonemptiness of a type carrying a probability measure. -/
theorem nonempty_of_prob {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : P Set.univ = 1 := IsProbabilityMeasure.measure_univ
  rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
  exact one_ne_zero h1.symm

/-- Rewriting `kFin.insertNth u ωRest` as `Function.update (kFin.insertNth u₀ ωRest) kFin u`. -/
private lemma insertNth_eq_update {m : ℕ} {Ω : Type*} (kFin : Fin (m + 1)) (u₀ u : Ω)
    (ωRest : Fin m → Ω) :
    @Fin.insertNth m (fun _ ↦ Ω) kFin u ωRest =
      Function.update (@Fin.insertNth m (fun _ ↦ Ω) kFin u₀ ωRest) kFin u := by
  ext r
  by_cases hr : r = kFin
  · subst hr
    simp
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
    simp [Fin.insertNth_apply_succAbove (α := fun _ ↦ Ω), Fin.succAbove_ne kFin j]

/-- Rewriting `kFin.insertNth u (fun j ↦ ω (kFin.succAbove j))` as `Function.update ω kFin u`. -/
private lemma insertNth_succAbove_eq_update {m : ℕ} {Ω : Type*} (kFin : Fin (m + 1)) (u : Ω)
    (ω : Fin (m + 1) → Ω) :
    @Fin.insertNth m (fun _ ↦ Ω) kFin u (fun j ↦ ω (kFin.succAbove j)) =
      Function.update ω kFin u := by
  ext r
  by_cases hr : r = kFin
  · subst hr
    simp
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
    simp [Fin.insertNth_apply_succAbove (α := fun _ ↦ Ω), Fin.succAbove_ne kFin j]

/-- Step-wise `L^2` and strong-measurability propagation on `Fin (m + 1) → Ω`: if `X` is
strongly measurable, `MemLp 2`, and independent of coordinate `kFin`, and `K` is a quadratically
bounded `L^2` Markov kernel, then `ω ↦ K (X ω) (ω kFin)` is strongly measurable and `MemLp 2`. -/
theorem memLp_comp_fin_step {m : ℕ} {Ω E₁ E₂ : Type*}
    {mΩ : MeasurableSpace Ω} {mE₁ : MeasurableSpace E₁}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E₁] [BorelSpace E₁] [NormedAddCommGroup E₂]
    (kFin : Fin (m + 1))
    {X : (Fin (m + 1) → Ω) → E₁}
    (hX_meas : StronglyMeasurable X)
    (hX_L2 : MemLp X 2 (Measure.pi fun _ : Fin (m + 1) ↦ P))
    (hX_indep : ∀ ω u, X (Function.update ω kFin u) = X ω)
    {K : E₁ → Ω → E₂}
    (hK_meas : StronglyMeasurable (Function.uncurry K))
    (hK_int : ∀ x, Integrable (fun u ↦ ‖K x u‖ ^ 2) P)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hK_bound : ∀ x, ∫ u, ‖K x u‖ ^ 2 ∂P ≤ a + b * ‖x‖ ^ 2) :
    StronglyMeasurable (fun ω : Fin (m + 1) → Ω ↦ K (X ω) (ω kFin)) ∧
    MemLp (fun ω : Fin (m + 1) → Ω ↦ K (X ω) (ω kFin)) 2
      (Measure.pi fun _ : Fin (m + 1) ↦ P) := by
  have hmeas_out : StronglyMeasurable (fun ω : Fin (m + 1) → Ω ↦ K (X ω) (ω kFin)) :=
    hK_meas.comp_measurable (hX_meas.measurable.prodMk (measurable_pi_apply kFin))
  refine ⟨hmeas_out, ?_⟩
  obtain ⟨u₀⟩ := nonempty_of_prob P
  let PAll : Measure (Fin (m + 1) → Ω) := Measure.pi fun _ : Fin (m + 1) ↦ P
  let PRest : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ P
  let eSplit :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) kFin).trans MeasurableEquiv.prodComm
  have hmpSplit : MeasurePreserving eSplit PAll (PRest.prod P) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ P) kFin).trans
      Measure.measurePreserving_swap
  let baseX : (Fin m → Ω) → E₁ := fun ωRest ↦ X (@Fin.insertNth m (fun _ ↦ Ω) kFin u₀ ωRest)
  have hbase_eq : ∀ ωRest u, X (@Fin.insertNth m (fun _ ↦ Ω) kFin u ωRest) = baseX ωRest := by
    intro ωRest u
    dsimp only [baseX]
    rw [insertNth_eq_update kFin u₀ u ωRest, hX_indep]
  have hbase_meas : StronglyMeasurable baseX := by
    have hins : Measurable
        (fun ωRest : Fin m → Ω ↦ @Fin.insertNth m (fun _ ↦ Ω) kFin u₀ ωRest) := by
      rw [measurable_pi_iff]
      intro r
      by_cases hr : r = kFin
      · subst hr
        simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
        simpa [Fin.insertNth_apply_succAbove (α := fun _ ↦ Ω)] using measurable_pi_apply j
    exact hX_meas.comp_measurable hins
  have hprod_L2 : MemLp (fun w : (Fin m → Ω) × Ω ↦ X (eSplit.symm w)) 2 (PRest.prod P) :=
    hX_L2.comp_measurePreserving hmpSplit.symm
  have hconst_prod :
      (fun w : (Fin m → Ω) × Ω ↦ ‖baseX w.1‖ ^ 2) =
      fun w : (Fin m → Ω) × Ω ↦ ‖X (eSplit.symm w)‖ ^ 2 := by
    ext ⟨ωRest, u⟩
    change ‖baseX ωRest‖ ^ 2 = ‖X (@Fin.insertNth m (fun _ ↦ Ω) kFin u ωRest)‖ ^ 2
    rw [hbase_eq ωRest u]
  have hbase_L2 : MemLp baseX 2 PRest := by
    rw [memLp_two_iff_integrable_sq_norm hbase_meas.aestronglyMeasurable]
    have hsq := hprod_L2.integrable_norm_pow (by norm_num)
    rw [← hconst_prod] at hsq
    exact hsq.of_comp_fst (IsProbabilityMeasure.ne_zero P)
  have hcomp_L2 := memLp_two_comp_kernel hbase_meas hbase_L2 hK_meas hK_int ha hb hK_bound
  have hcomp_eq :
      (fun w : (Fin m → Ω) × Ω ↦ K (baseX w.1) w.2) ∘ eSplit =
      fun ω : Fin (m + 1) → Ω ↦ K (X ω) (ω kFin) := by
    ext ω
    change K (baseX (fun j ↦ ω (kFin.succAbove j))) (ω kFin) = K (X ω) (ω kFin)
    have hbx : baseX (fun j ↦ ω (kFin.succAbove j)) = X ω := by
      dsimp only [baseX]
      rw [insertNth_succAbove_eq_update kFin u₀ ω, hX_indep]
    rw [hbx]
  change MemLp (fun ω : Fin (m + 1) → Ω ↦ K (X ω) (ω kFin)) 2 PAll
  rw [← hcomp_eq]
  exact hcomp_L2.comp_measurePreserving hmpSplit

/-- Step-wise conditional expectation reduction on `Fin (m + 1) → Ω`: if `X` is independent of
coordinate `kFin`, `ω ↦ K (X ω) (ω kFin)` is integrable, and `∫ u, K x u ∂P = ψ x`, then
`∫ ω, K (X ω) (ω kFin) = ∫ ω, ψ (X ω)`. -/
theorem integral_comp_fin_step {m : ℕ} {Ω E₁ E₂ : Type*}
    {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (kFin : Fin (m + 1))
    {X : (Fin (m + 1) → Ω) → E₁}
    (hX_indep : ∀ ω u, X (Function.update ω kFin u) = X ω)
    {K : E₁ → Ω → E₂} {ψ : E₁ → E₂}
    (hint : Integrable (fun ω : Fin (m + 1) → Ω ↦ K (X ω) (ω kFin))
      (Measure.pi fun _ : Fin (m + 1) ↦ P))
    (hmean : ∀ x, ∫ u, K x u ∂P = ψ x) :
    ∫ ω : Fin (m + 1) → Ω, K (X ω) (ω kFin) ∂(Measure.pi fun _ : Fin (m + 1) ↦ P) =
      ∫ ω : Fin (m + 1) → Ω, ψ (X ω) ∂(Measure.pi fun _ : Fin (m + 1) ↦ P) := by
  obtain ⟨u₀⟩ := nonempty_of_prob P
  let PAll : Measure (Fin (m + 1) → Ω) := Measure.pi fun _ : Fin (m + 1) ↦ P
  let PRest : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ P
  change Integrable (fun ω : Fin (m + 1) → Ω ↦ K (X ω) (ω kFin)) PAll at hint
  change ∫ ω : Fin (m + 1) → Ω, K (X ω) (ω kFin) ∂PAll =
    ∫ ω : Fin (m + 1) → Ω, ψ (X ω) ∂PAll
  let eSplit :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) kFin).trans MeasurableEquiv.prodComm
  have hmpSplit : MeasurePreserving eSplit PAll (PRest.prod P) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ P) kFin).trans
      Measure.measurePreserving_swap
  let baseX : (Fin m → Ω) → E₁ := fun ωRest ↦ X (@Fin.insertNth m (fun _ ↦ Ω) kFin u₀ ωRest)
  have hbase_eq : ∀ ωRest u, X (@Fin.insertNth m (fun _ ↦ Ω) kFin u ωRest) = baseX ωRest := by
    intro ωRest u
    dsimp only [baseX]
    rw [insertNth_eq_update kFin u₀ u ωRest, hX_indep]
  have hcomp_L :
      (fun ω : Fin (m + 1) → Ω ↦ K (X ω) (ω kFin)) =
      fun ω ↦ K (baseX (eSplit ω).1) (eSplit ω).2 := by
    ext ω
    change K (X ω) (ω kFin) = K (baseX (fun j ↦ ω (kFin.succAbove j))) (ω kFin)
    have hbx : baseX (fun j ↦ ω (kFin.succAbove j)) = X ω := by
      dsimp only [baseX]
      rw [insertNth_succAbove_eq_update kFin u₀ ω, hX_indep]
    rw [hbx]
  have hcomp_R :
      (fun ω : Fin (m + 1) → Ω ↦ ψ (X ω)) =
      fun ω ↦ ψ (baseX (eSplit ω).1) := by
    ext ω
    change ψ (X ω) = ψ (baseX (fun j ↦ ω (kFin.succAbove j)))
    have hbx : baseX (fun j ↦ ω (kFin.succAbove j)) = X ω := by
      dsimp only [baseX]
      rw [insertNth_succAbove_eq_update kFin u₀ ω, hX_indep]
    rw [hbx]
  have hint_prod : Integrable (fun w : (Fin m → Ω) × Ω ↦ K (baseX w.1) w.2) (PRest.prod P) := by
    have h1 : (fun w : (Fin m → Ω) × Ω ↦ K (baseX w.1) w.2) =
        fun w ↦ K (X (eSplit.symm w)) (eSplit.symm w kFin) := by
      ext ⟨ωRest, u⟩
      change K (baseX ωRest) u =
        K (X (@Fin.insertNth m (fun _ ↦ Ω) kFin u ωRest))
          ((@Fin.insertNth m (fun _ ↦ Ω) kFin u ωRest) kFin)
      rw [hbase_eq ωRest u, Fin.insertNth_apply_same (α := fun _ ↦ Ω)]
    rw [h1]
    exact hmpSplit.symm.integrable_comp_of_integrable hint
  rw [hcomp_L, hcomp_R,
    hmpSplit.integral_comp' (g := fun w : (Fin m → Ω) × Ω ↦ K (baseX w.1) w.2),
    hmpSplit.integral_comp' (g := fun w : (Fin m → Ω) × Ω ↦ ψ (baseX w.1)),
    integral_prod _ hint_prod]
  simp_rw [hmean]
  rw [integral_fun_fst (fun ωRest ↦ ψ (baseX ωRest))]
  simp

/-- Any `MemLp` map `W : Ω → ∀ l : Fin C, Fin (N l) → E` has `MemLp` components `ω ↦ W ω l n`. -/
theorem memLp_eval_cluster_dev {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {C : ℕ} {N : Fin C → ℕ} {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {W : Ω → ∀ l : Fin C, Fin (N l) → E} (hW : MemLp W p P) (l : Fin C) (n : Fin (N l)) :
    MemLp (fun ω ↦ W ω l n) p P := by
  have h1 : Continuous fun f : (∀ l : Fin C, Fin (N l) → E) ↦ f l := continuous_apply l
  have h2 : Continuous fun g : (Fin (N l) → E) ↦ g n := continuous_apply n
  have hmeas : AEStronglyMeasurable (fun ω ↦ W ω l n) P :=
    (h2.comp h1).comp_aestronglyMeasurable hW.aestronglyMeasurable
  exact hW.mono hmeas (Eventually.of_forall fun ω ↦
    (norm_le_pi_norm (W ω l) n).trans (norm_le_pi_norm (W ω) l))

/-- Second moment of an unbiased quantizer `Q(x)` is bounded by `(1 + q) * ‖x‖^2` and
`Q(x)` is `MemLp 2 PQ`. -/
theorem memLp_and_sq_norm_quantizer {d : ℕ} {ΩQ : Type*} [MeasurableSpace ΩQ]
    {PQ : Measure ΩQ} [IsProbabilityMeasure PQ]
    {Q : EuclideanSpace ℝ (Fin d) → ΩQ → EuclideanSpace ℝ (Fin d)} {q : ℝ}
    (hQ : IsUnbiasedQuantizer PQ Q q) (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (Q x) 2 PQ ∧ ∫ u, ‖Q x u‖ ^ 2 ∂PQ ≤ (1 + q) * ‖x‖ ^ 2 := by
  rcases hQ with ⟨_, hQ_meas, _, hQ_sq, hQ_mean, hQ_var⟩
  have hQx_meas : StronglyMeasurable (Q x) :=
    hQ_meas.comp_measurable (measurable_const.prodMk measurable_id)
  have hdiff_meas : StronglyMeasurable (fun u ↦ Q x u - x) := hQx_meas.sub stronglyMeasurable_const
  have hdiff_L2 : MemLp (fun u ↦ Q x u - x) 2 PQ :=
    (memLp_two_iff_integrable_sq_norm hdiff_meas.aestronglyMeasurable).mpr (hQ_sq x)
  have hx_L2 : MemLp (fun _ : ΩQ ↦ x) 2 PQ := memLp_const x
  have hQx_eq : Q x = fun u ↦ x + (Q x u - x) := by ext u; simp
  have hQx_L2 : MemLp (Q x) 2 PQ := by
    rw [hQx_eq]
    exact hx_L2.add hdiff_L2
  refine ⟨hQx_L2, ?_⟩
  let P1 : Measure Unit := Measure.dirac ()
  have hX1 : MemLp (fun _ : Unit ↦ x) 2 P1 := memLp_const x
  have hY1 : MemLp (fun z : Unit × ΩQ ↦ Q x z.2 - x) 2 (P1.prod PQ) :=
    hdiff_L2.comp_snd P1
  have hY1_zero : ∀ _u : Unit, ∫ y : ΩQ, (Q x y - x) ∂PQ = 0 := by
    intro _u
    rw [integral_sub (hQx_L2.integrable one_le_two) (integrable_const x), hQ_mean x,
      integral_const]
    simp
  have horth := integral_prod_add_norm_sq hX1 hY1 hY1_zero
  have hL : ∫ z : Unit × ΩQ, ‖x + (Q x z.2 - x)‖ ^ 2 ∂(P1.prod PQ) =
      ∫ u : ΩQ, ‖Q x u‖ ^ 2 ∂PQ := by
    have heq : (fun z : Unit × ΩQ ↦ ‖x + (Q x z.2 - x)‖ ^ 2) =
        fun z : Unit × ΩQ ↦ ‖Q x z.2‖ ^ 2 := by ext z; simp
    rw [heq, integral_fun_snd (fun u ↦ ‖Q x u‖ ^ 2)]
    simp
  have hR : ∫ z : Unit × ΩQ, ‖Q x z.2 - x‖ ^ 2 ∂(P1.prod PQ) =
      ∫ u : ΩQ, ‖Q x u - x‖ ^ 2 ∂PQ := by
    rw [integral_fun_snd (fun u ↦ ‖Q x u - x‖ ^ 2)]
    simp
  rw [hL, hR] at horth
  have hXint : ∫ _u : Unit, ‖x‖ ^ 2 ∂P1 = ‖x‖ ^ 2 := by simp
  rw [hXint] at horth
  nlinarith [hQ_var x]

/-- Second moment of an unbiased stochastic gradient `sg(w, ξ)` is bounded by
`‖g(w)‖^2 + varBound` and `sg(w)` is `MemLp 2 Pξ`. -/
theorem memLp_and_sq_norm_stochGrad {d : ℕ} {Ωξ : Type*} [MeasurableSpace Ωξ]
    {Pξ : Measure Ωξ} [IsProbabilityMeasure Pξ]
    {sg : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {varBound : ℝ}
    (hsg : IsUnbiasedStochGrad Pξ sg g varBound) (w : EuclideanSpace ℝ (Fin d)) :
    MemLp (sg w) 2 Pξ ∧ ∫ ξ, ‖sg w ξ‖ ^ 2 ∂Pξ ≤ ‖g w‖ ^ 2 + varBound := by
  rcases hsg with ⟨_, hsg_meas, _, hsg_sq, hsg_mean, hsg_var⟩
  have hsgw_meas : StronglyMeasurable (sg w) :=
    hsg_meas.comp_measurable (measurable_const.prodMk measurable_id)
  have hdiff_meas : StronglyMeasurable (fun ξ ↦ sg w ξ - g w) :=
    hsgw_meas.sub stronglyMeasurable_const
  have hdiff_L2 : MemLp (fun ξ ↦ sg w ξ - g w) 2 Pξ :=
    (memLp_two_iff_integrable_sq_norm hdiff_meas.aestronglyMeasurable).mpr (hsg_sq w)
  have hgw_L2 : MemLp (fun _ : Ωξ ↦ g w) 2 Pξ := memLp_const (g w)
  have hsgw_eq : sg w = fun ξ ↦ g w + (sg w ξ - g w) := by ext ξ; simp
  have hsgw_L2 : MemLp (sg w) 2 Pξ := by
    rw [hsgw_eq]
    exact hgw_L2.add hdiff_L2
  refine ⟨hsgw_L2, ?_⟩
  let P1 : Measure Unit := Measure.dirac ()
  have hX1 : MemLp (fun _ : Unit ↦ g w) 2 P1 := memLp_const (g w)
  have hY1 : MemLp (fun z : Unit × Ωξ ↦ sg w z.2 - g w) 2 (P1.prod Pξ) :=
    hdiff_L2.comp_snd P1
  have hY1_zero : ∀ _u : Unit, ∫ ξ : Ωξ, (sg w ξ - g w) ∂Pξ = 0 := by
    intro _u
    rw [integral_sub (hsgw_L2.integrable one_le_two) (integrable_const (g w)), hsg_mean w,
      integral_const]
    simp
  have horth := integral_prod_add_norm_sq hX1 hY1 hY1_zero
  have hL : ∫ z : Unit × Ωξ, ‖g w + (sg w z.2 - g w)‖ ^ 2 ∂(P1.prod Pξ) =
      ∫ ξ : Ωξ, ‖sg w ξ‖ ^ 2 ∂Pξ := by
    have heq : (fun z : Unit × Ωξ ↦ ‖g w + (sg w z.2 - g w)‖ ^ 2) =
        fun z : Unit × Ωξ ↦ ‖sg w z.2‖ ^ 2 := by ext z; simp
    rw [heq, integral_fun_snd (fun ξ ↦ ‖sg w ξ‖ ^ 2)]
    simp
  have hR : ∫ z : Unit × Ωξ, ‖sg w z.2 - g w‖ ^ 2 ∂(P1.prod Pξ) =
      ∫ ξ : Ωξ, ‖sg w ξ - g w‖ ^ 2 ∂Pξ := by
    rw [integral_fun_snd (fun ξ ↦ ‖sg w ξ - g w‖ ^ 2)]
    simp
  rw [hL, hR] at horth
  have hXint : ∫ _u : Unit, ‖g w‖ ^ 2 ∂P1 = ‖g w‖ ^ 2 := by simp
  rw [hXint] at horth
  linarith [hsg_var w]

/-- Quantizer orthogonality lemma for weighted finite sums on `P₀.prod (Measure.pi fun _ ↦ PQ)`:
`∫ (ω₀, u), ‖B ω₀ + ∑ i, c i • Q (X i ω₀) (u i)‖^2 ≤
  ∫ ω₀, ‖B ω₀ + ∑ i, c i • X i ω₀‖^2 + q * ∑ i, (c i)^2 * ∫ ω₀, ‖X i ω₀‖^2`. -/
theorem integral_quantizer_weighted_sum_sq {Ω₀ ΩQ ι : Type*} [Fintype ι]
    {mΩ₀ : MeasurableSpace Ω₀} {mΩQ : MeasurableSpace ΩQ}
    {P₀ : Measure Ω₀} {PQ : Measure ΩQ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure PQ]
    {d : ℕ} {Q : EuclideanSpace ℝ (Fin d) → ΩQ → EuclideanSpace ℝ (Fin d)} {q : ℝ}
    (hQ : IsUnbiasedQuantizer PQ Q q)
    (B : Ω₀ → EuclideanSpace ℝ (Fin d)) (hB : MemLp B 2 P₀)
    (X : ι → Ω₀ → EuclideanSpace ℝ (Fin d))
    (hX_meas : ∀ i, StronglyMeasurable (X i)) (hX : ∀ i, MemLp (X i) 2 P₀)
    (c : ι → ℝ) :
    ∫ z : Ω₀ × (ι → ΩQ),
      ‖B z.1 + ∑ i : ι, c i • Q (X i z.1) (z.2 i)‖ ^ 2
        ∂(P₀.prod (Measure.pi fun _ : ι ↦ PQ)) ≤
      ∫ ω₀ : Ω₀, ‖B ω₀ + ∑ i : ι, c i • X i ω₀‖ ^ 2 ∂P₀ +
        q * ∑ i : ι, (c i) ^ 2 * ∫ ω₀ : Ω₀, ‖X i ω₀‖ ^ 2 ∂P₀ := by
  let S : Ω₀ → EuclideanSpace ℝ (Fin d) := fun ω₀ ↦ B ω₀ + ∑ i : ι, c i • X i ω₀
  have hS_L2 : MemLp S 2 P₀ :=
    hB.add (memLp_sum_fun (by norm_num) Finset.univ fun i _ ↦ (hX i).const_smul (c i))
  let Kdiff : EuclideanSpace ℝ (Fin d) → ΩQ → EuclideanSpace ℝ (Fin d) :=
    fun x y ↦ Q x y - x
  have hKdiff_meas : StronglyMeasurable (Function.uncurry Kdiff) :=
    hQ.2.1.sub measurable_fst.stronglyMeasurable
  have hKdiff_int : ∀ x, Integrable (fun y ↦ ‖Kdiff x y‖ ^ 2) PQ := hQ.2.2.2.1
  have hKdiff_L2 : ∀ i : ι, MemLp (fun z : Ω₀ × ΩQ ↦ Kdiff (X i z.1) z.2) 2 (P₀.prod PQ) := by
    intro i
    refine memLp_two_comp_kernel (hX_meas i) (hX i) hKdiff_meas hKdiff_int
      le_rfl hQ.1 fun x ↦ ?_
    simpa [Kdiff] using hQ.2.2.2.2.2 x
  let Y : ι → Ω₀ → ΩQ → EuclideanSpace ℝ (Fin d) :=
    fun i ω₀ y ↦ c i • Kdiff (X i ω₀) y
  have hY_L2 : ∀ i : ι, MemLp (fun z : Ω₀ × ΩQ ↦ Y i z.1 z.2) 2 (P₀.prod PQ) :=
    fun i ↦ (hKdiff_L2 i).const_smul (c i)
  have hY_zero : ∀ i ω₀, ∫ y, Y i ω₀ y ∂PQ = 0 := by
    intro i ω₀
    change ∫ y, c i • (Q (X i ω₀) y - X i ω₀) ∂PQ = 0
    rw [integral_smul, integral_sub (hQ.2.2.1 (X i ω₀)) (integrable_const _),
      hQ.2.2.2.2.1 (X i ω₀), integral_const]
    simp
  let YSum : Ω₀ × (ι → ΩQ) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ ∑ i : ι, Y i z.1 (z.2 i)
  have hYSum_L2 : MemLp YSum 2 (P₀.prod (Measure.pi fun _ : ι ↦ PQ)) :=
    memLp_sum_fun (by norm_num) Finset.univ fun i _ ↦
      memLp_two_prod_pi_eval (P₂ := fun _ : ι ↦ PQ) i (hY_L2 i)
  have hYSum_zero : ∀ ω₀ : Ω₀, ∫ u : ι → ΩQ, YSum (ω₀, u) ∂(Measure.pi fun _ : ι ↦ PQ) = 0 := by
    intro ω₀
    change ∫ u : ι → ΩQ, ∑ i : ι, Y i ω₀ (u i) ∂(Measure.pi fun _ : ι ↦ PQ) = 0
    have hY_w_meas : ∀ i : ι, StronglyMeasurable (Y i ω₀) := fun i ↦
      (hKdiff_meas.comp_measurable (measurable_const.prodMk measurable_id)).const_smul (c i)
    have hint_i : ∀ i : ι,
        Integrable (fun u : ι → ΩQ ↦ Y i ω₀ (u i)) (Measure.pi fun _ : ι ↦ PQ) := by
      intro i
      have h0 : Integrable (Y i ω₀) PQ := by
        refine ((memLp_two_iff_integrable_sq_norm
          (hY_w_meas i).aestronglyMeasurable).mpr ?_).integrable one_le_two
        have hdom : Integrable (fun y ↦ (c i) ^ 2 * ‖Q (X i ω₀) y - X i ω₀‖ ^ 2) PQ :=
          (hQ.2.2.2.1 (X i ω₀)).const_mul _
        refine hdom.mono' ((continuous_norm.pow 2).comp_aestronglyMeasurable
          (hY_w_meas i).aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
        dsimp only [Y, Kdiff]
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact (measurePreserving_eval (fun _ : ι ↦ PQ) i).integrable_comp_of_integrable h0
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmp := measurePreserving_eval (fun _ : ι ↦ PQ) i
    change ∫ u : ι → ΩQ, Y i ω₀ (u i) ∂(Measure.pi fun _ : ι ↦ PQ) = 0
    rw [← integral_map hmp.measurable.aemeasurable
      (hmp.map_eq ▸ (hY_w_meas i).aestronglyMeasurable), hmp.map_eq]
    exact hY_zero i ω₀
  have hrew :
      (fun z : Ω₀ × (ι → ΩQ) ↦ ‖B z.1 + ∑ i : ι, c i • Q (X i z.1) (z.2 i)‖ ^ 2) =
      fun z : Ω₀ × (ι → ΩQ) ↦ ‖S z.1 + YSum z‖ ^ 2 := by
    ext ⟨ω₀, u⟩
    congr 1
    simp only [S, YSum, Y, Kdiff, smul_sub, Finset.sum_sub_distrib]
    abel_nf
  rw [hrew, integral_prod_add_norm_sq hS_L2 hYSum_L2 hYSum_zero,
    integral_pi_zero_mean_sum_norm_sq Y hY_L2 hY_zero]
  refine add_le_add le_rfl ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hint_sq : Integrable (fun z : Ω₀ × ΩQ ↦ ‖Y i z.1 z.2‖ ^ 2) (P₀.prod PQ) :=
    (hY_L2 i).integrable_norm_pow (by norm_num)
  rw [integral_prod _ hint_sq]
  have hinner_bound : ∀ ω₀ : Ω₀,
      ∫ y : ΩQ, ‖Y i ω₀ y‖ ^ 2 ∂PQ ≤ (c i) ^ 2 * (q * ‖X i ω₀‖ ^ 2) := by
    intro ω₀
    have heq : (fun y : ΩQ ↦ ‖Y i ω₀ y‖ ^ 2) =
        fun y : ΩQ ↦ (c i) ^ 2 * ‖Q (X i ω₀) y - X i ω₀‖ ^ 2 := by
      ext y
      simp only [Y, Kdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [heq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hQ.2.2.2.2.2 (X i ω₀)) (sq_nonneg _)
  have hint_L : Integrable (fun ω₀ : Ω₀ ↦ ∫ y : ΩQ, ‖Y i ω₀ y‖ ^ 2 ∂PQ) P₀ :=
    hint_sq.integral_prod_left
  have hint_R : Integrable (fun ω₀ : Ω₀ ↦ (c i) ^ 2 * (q * ‖X i ω₀‖ ^ 2)) P₀ :=
    ((hX i).integrable_norm_pow (by norm_num)).const_mul _ |>.const_mul _
  calc ∫ ω₀ : Ω₀, ∫ y : ΩQ, ‖Y i ω₀ y‖ ^ 2 ∂PQ ∂P₀
      ≤ ∫ ω₀ : Ω₀, (c i) ^ 2 * (q * ‖X i ω₀‖ ^ 2) ∂P₀ :=
        integral_mono hint_L hint_R hinner_bound
    _ = q * ((c i) ^ 2 * ∫ ω₀ : Ω₀, ‖X i ω₀‖ ^ 2 ∂P₀) := by
        rw [integral_const_mul, integral_const_mul]
        ring

/-- Nested cluster-device zero-mean sum Pythagorean identity:
`∫ (ω₀, u), ‖∑ l, ∑ n, Y l n ω₀ (u l n)‖^2 = ∑ l, ∑ n, ∫ (ω₀, y), ‖Y l n ω₀ y‖^2`. -/
theorem integral_nested_pi_zero_mean_sum_norm_sq {Ω₀ Ω : Type*} {C : ℕ} {N : Fin C → ℕ}
    {mΩ₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
    {P₀ : Measure Ω₀} {P : ∀ l : Fin C, Fin (N l) → Measure Ω}
    [IsProbabilityMeasure P₀] [∀ l n, IsProbabilityMeasure (P l n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Y : ∀ l : Fin C, Fin (N l) → Ω₀ → Ω → E)
    (hY_L2 : ∀ l n, MemLp (fun z : Ω₀ × Ω ↦ Y l n z.1 z.2) 2 (P₀.prod (P l n)))
    (hY_meas : ∀ l n ω₀, StronglyMeasurable (Y l n ω₀))
    (hY_int : ∀ l n ω₀, Integrable (Y l n ω₀) (P l n))
    (hY_zero : ∀ l n ω₀, ∫ u, Y l n ω₀ u ∂(P l n) = 0) :
    ∫ z : Ω₀ × (∀ l : Fin C, Fin (N l) → Ω),
      ‖∑ l : Fin C, ∑ n : Fin (N l), Y l n z.1 (z.2 l n)‖ ^ 2
        ∂(P₀.prod (Measure.pi fun l ↦ Measure.pi fun n ↦ P l n)) =
      ∑ l : Fin C, ∑ n : Fin (N l),
        ∫ z : Ω₀ × Ω, ‖Y l n z.1 z.2‖ ^ 2 ∂(P₀.prod (P l n)) := by
  induction C generalizing P₀ with
  | zero => simp
  | succ C ih =>
    let ePi := MeasurableEquiv.piFinSuccAbove (fun l : Fin (C + 1) ↦ Fin (N l) → Ω) 0
    have hmpPi := measurePreserving_piFinSuccAbove
      (fun l : Fin (C + 1) ↦ Measure.pi fun n ↦ P l n) 0
    let eAll := ((MeasurableEquiv.refl Ω₀).prodCongr (ePi.trans MeasurableEquiv.prodComm)).trans
      MeasurableEquiv.prodAssoc.symm
    have hmpAll : MeasurePreserving eAll
        (P₀.prod (Measure.pi fun l ↦ Measure.pi fun n ↦ P l n))
        ((P₀.prod (Measure.pi fun j : Fin C ↦ Measure.pi fun n ↦ P (Fin.succAbove 0 j) n)).prod
          (Measure.pi fun n : Fin (N 0) ↦ P 0 n)) :=
      ((MeasurePreserving.id P₀).prod (hmpPi.trans Measure.measurePreserving_swap)).trans
        (measurePreserving_prodAssoc P₀ _ _).symm
    rw [← hmpAll.symm.integral_comp eAll.symm.measurableEmbedding]
    have hrew :
        (fun w : (Ω₀ × (∀ j : Fin C, Fin (N (Fin.succAbove 0 j)) → Ω)) × (Fin (N 0) → Ω) ↦
          ‖∑ l : Fin (C + 1), ∑ n : Fin (N l),
            Y l n (eAll.symm w).1 ((eAll.symm w).2 l n)‖ ^ 2) =
        fun w : (Ω₀ × (∀ j : Fin C, Fin (N (Fin.succAbove 0 j)) → Ω)) × (Fin (N 0) → Ω) ↦
          ‖(∑ j : Fin C, ∑ n : Fin (N (Fin.succAbove 0 j)),
              Y (Fin.succAbove 0 j) n w.1.1 (w.1.2 j n)) +
            ∑ n : Fin (N 0), Y 0 n w.1.1 (w.2 n)‖ ^ 2 := by
      ext ⟨⟨ω₀, uRest⟩, u₀⟩
      rw [Fin.sum_univ_succ]
      have h0 : (eAll.symm ((ω₀, uRest), u₀)).2 0 = u₀ :=
        Fin.insertNth_apply_same (α := fun l : Fin (C + 1) ↦ Fin (N l) → Ω) 0 u₀ uRest
      have hsucc : ∀ j : Fin C, (eAll.symm ((ω₀, uRest), u₀)).2 j.succ = uRest j :=
        fun j ↦ Fin.insertNth_apply_succAbove (α := fun l : Fin (C + 1) ↦ Fin (N l) → Ω)
          0 u₀ uRest j
      have hfst : (eAll.symm ((ω₀, uRest), u₀)).1 = ω₀ := rfl
      rw [hfst, h0, add_comm]
      simp_rw [hsucc]
      rfl
    rw [hrew]
    let PPi := Measure.pi fun j : Fin C ↦ Measure.pi fun n ↦ P (Fin.succAbove 0 j) n
    let PRest := P₀.prod PPi
    have hX_L2 : MemLp
        (fun z : Ω₀ × (∀ j : Fin C, Fin (N (Fin.succAbove 0 j)) → Ω) ↦
          ∑ j : Fin C, ∑ n : Fin (N (Fin.succAbove 0 j)),
            Y (Fin.succAbove 0 j) n z.1 (z.2 j n)) 2 PRest := by
      refine memLp_sum_fun (by norm_num) Finset.univ fun j _ ↦
        memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦ ?_
      have hmp1 : MeasurePreserving
          (fun u : (∀ j' : Fin C, Fin (N (Fin.succAbove 0 j')) → Ω) ↦ u j)
          PPi (Measure.pi fun n' : Fin (N (Fin.succAbove 0 j)) ↦ P (Fin.succAbove 0 j) n') :=
        measurePreserving_eval
          (fun j' : Fin C ↦ Measure.pi fun n' : Fin (N (Fin.succAbove 0 j')) ↦
            P (Fin.succAbove 0 j') n') j
      have hmp2 : MeasurePreserving
          (fun v : Fin (N (Fin.succAbove 0 j)) → Ω ↦ v n)
          (Measure.pi fun n' : Fin (N (Fin.succAbove 0 j)) ↦ P (Fin.succAbove 0 j) n')
          (P (Fin.succAbove 0 j) n) :=
        measurePreserving_eval
          (fun n' : Fin (N (Fin.succAbove 0 j)) ↦ P (Fin.succAbove 0 j) n') n
      have hmp_jn : MeasurePreserving
          (fun z : Ω₀ × (∀ j' : Fin C, Fin (N (Fin.succAbove 0 j')) → Ω) ↦ (z.1, z.2 j n))
          PRest (P₀.prod (P (Fin.succAbove 0 j) n)) :=
        (MeasurePreserving.id P₀).prod (hmp2.comp hmp1)
      exact (hY_L2 (Fin.succAbove 0 j) n).comp_measurePreserving hmp_jn
    let eFst := MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl Ω₀).prodCongr
        (MeasurableEquiv.prodComm
          (α := ∀ j : Fin C, Fin (N (Fin.succAbove 0 j)) → Ω)
          (β := Fin (N 0) → Ω))).trans
        MeasurableEquiv.prodAssoc.symm)
    have hmpFst : MeasurePreserving eFst
        (PRest.prod (Measure.pi fun n : Fin (N 0) ↦ P 0 n))
        ((P₀.prod (Measure.pi fun n : Fin (N 0) ↦ P 0 n)).prod PPi) :=
      (measurePreserving_prodAssoc P₀ _ _).trans
        (((MeasurePreserving.id P₀).prod Measure.measurePreserving_swap).trans
          (measurePreserving_prodAssoc P₀ _ _).symm)
    have hY0_L2 : MemLp
        (fun w : (Ω₀ × (∀ j : Fin C, Fin (N (Fin.succAbove 0 j)) → Ω)) × (Fin (N 0) → Ω) ↦
          ∑ n : Fin (N 0), Y 0 n w.1.1 (w.2 n)) 2
        (PRest.prod (Measure.pi fun n : Fin (N 0) ↦ P 0 n)) := by
      have hcomp :
          (fun w : (Ω₀ × (∀ j : Fin C, Fin (N (Fin.succAbove 0 j)) → Ω)) × (Fin (N 0) → Ω) ↦
            ∑ n : Fin (N 0), Y 0 n w.1.1 (w.2 n)) =
          (fun q : (Ω₀ × (Fin (N 0) → Ω)) × (∀ j : Fin C, Fin (N (Fin.succAbove 0 j)) → Ω) ↦
            ∑ n : Fin (N 0), Y 0 n q.1.1 (q.1.2 n)) ∘ eFst := by
        ext ⟨⟨ω₀, uRest⟩, u₀⟩
        rfl
      rw [hcomp]
      have hinner0 : MemLp
          (fun q : Ω₀ × (Fin (N 0) → Ω) ↦ ∑ n : Fin (N 0), Y 0 n q.1 (q.2 n)) 2
          (P₀.prod (Measure.pi fun n : Fin (N 0) ↦ P 0 n)) :=
        memLp_sum_fun (by norm_num) Finset.univ fun n _ ↦
          memLp_two_prod_pi_eval (P₂ := fun n : Fin (N 0) ↦ P 0 n) n (hY_L2 0 n)
      exact (hinner0.comp_fst _).comp_measurePreserving hmpFst
    have hY0_zero : ∀ z : Ω₀ × (∀ j : Fin C, Fin (N (Fin.succAbove 0 j)) → Ω),
        ∫ u₀ : Fin (N 0) → Ω, ∑ n : Fin (N 0), Y 0 n z.1 (u₀ n)
          ∂(Measure.pi fun n : Fin (N 0) ↦ P 0 n) = 0 := by
      intro ⟨ω₀, _uRest⟩
      have hint_n : ∀ n : Fin (N 0),
          Integrable (fun u₀ : Fin (N 0) → Ω ↦ Y 0 n ω₀ (u₀ n))
            (Measure.pi fun n : Fin (N 0) ↦ P 0 n) := fun n ↦
        (measurePreserving_eval (fun n : Fin (N 0) ↦ P 0 n) n).integrable_comp_of_integrable
          (hY_int 0 n ω₀)
      rw [integral_finsetSum Finset.univ fun n _ ↦ hint_n n]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hmp_n := measurePreserving_eval (fun n : Fin (N 0) ↦ P 0 n) n
      change ∫ u₀ : Fin (N 0) → Ω, Y 0 n ω₀ (u₀ n) ∂(Measure.pi fun n ↦ P 0 n) = 0
      rw [← integral_map hmp_n.measurable.aemeasurable
        (hmp_n.map_eq ▸ (hY_meas 0 n ω₀).aestronglyMeasurable), hmp_n.map_eq]
      exact hY_zero 0 n ω₀
    rw [integral_prod_add_norm_sq hX_L2 hY0_L2 hY0_zero]
    have hih := ih (P := fun j n ↦ P (Fin.succAbove 0 j) n)
      (fun j n ↦ Y (Fin.succAbove 0 j) n)
      (fun j n ↦ hY_L2 (Fin.succAbove 0 j) n) (fun j n ↦ hY_meas (Fin.succAbove 0 j) n)
      (fun j n ↦ hY_int (Fin.succAbove 0 j) n) (fun j n ↦ hY_zero (Fin.succAbove 0 j) n)
    have h0_eq :
        ∫ w : (Ω₀ × (∀ j : Fin C, Fin (N (Fin.succAbove 0 j)) → Ω)) × (Fin (N 0) → Ω),
          ‖∑ n : Fin (N 0), Y 0 n w.1.1 (w.2 n)‖ ^ 2
          ∂(PRest.prod (Measure.pi fun n : Fin (N 0) ↦ P 0 n)) =
        ∑ n : Fin (N 0), ∫ z : Ω₀ × Ω, ‖Y 0 n z.1 z.2‖ ^ 2 ∂(P₀.prod (P 0 n)) := by
      have h1 :
          ∫ w : (Ω₀ × (∀ j : Fin C, Fin (N (Fin.succAbove 0 j)) → Ω)) × (Fin (N 0) → Ω),
            ‖∑ n : Fin (N 0), Y 0 n w.1.1 (w.2 n)‖ ^ 2
            ∂(PRest.prod (Measure.pi fun n : Fin (N 0) ↦ P 0 n)) =
          ∫ q : (Ω₀ × (Fin (N 0) → Ω)) × (∀ j : Fin C, Fin (N (Fin.succAbove 0 j)) → Ω),
            ‖∑ n : Fin (N 0), Y 0 n q.1.1 (q.1.2 n)‖ ^ 2
            ∂((P₀.prod (Measure.pi fun n : Fin (N 0) ↦ P 0 n)).prod PPi) :=
        hmpFst.integral_comp'
          (g := fun q : (Ω₀ × (Fin (N 0) → Ω)) ×
              (∀ j : Fin C, Fin (N (Fin.succAbove 0 j)) → Ω) ↦
            ‖∑ n : Fin (N 0), Y 0 n q.1.1 (q.1.2 n)‖ ^ 2)
      rw [h1, integral_fun_fst
        (fun q : Ω₀ × (Fin (N 0) → Ω) ↦ ‖∑ n : Fin (N 0), Y 0 n q.1 (q.2 n)‖ ^ 2)]
      simp only [PPi, probReal_univ, one_smul]
      exact integral_pi_zero_mean_sum_norm_sq (Y 0) (fun n ↦ hY_L2 0 n) (fun n ↦ hY_zero 0 n)
    rw [hih, h0_eq, add_comm, Fin.sum_univ_succ]
    rfl

end NestedProbabilityHelpers

/-! ### Kernel composition `L^2` helpers -/

section KernelCompositionHelpers

/-- Composition of an `L^2` model variable `W : Ω₀ → ℝ^d` with a quantized stochastic gradient
`Q (sg (W ω₀) ξ) u` yields a strongly measurable `L^2` variable on `P₀.prod ((Pξ l n).prod PQ₁)`
whenever `g l n` is `L`-Lipschitz. -/
theorem memLp_quantized_stochGrad_comp {Ω₀ Ωξ ΩQ₁ : Type*}
    {mΩ₀ : MeasurableSpace Ω₀} {mΩξ : MeasurableSpace Ωξ} {mΩQ₁ : MeasurableSpace ΩQ₁}
    {P₀ : Measure Ω₀} {Pξ : Measure Ωξ} {PQ₁ : Measure ΩQ₁}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Pξ] [IsProbabilityMeasure PQ₁]
    {d : ℕ} {Q₁ : EuclideanSpace ℝ (Fin d) → ΩQ₁ → EuclideanSpace ℝ (Fin d)} {q₁ : ℝ}
    (hQ₁ : IsUnbiasedQuantizer PQ₁ Q₁ q₁)
    {sg : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {varBound L : ℝ}
    (hsg : IsUnbiasedStochGrad Pξ sg g varBound)
    (hg_lip : ∀ w₁ w₂, ‖g w₁ - g w₂‖ ≤ L * ‖w₁ - w₂‖)
    {W : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hW_meas : StronglyMeasurable W) (hW_L2 : MemLp W 2 P₀) :
    StronglyMeasurable (fun z : Ω₀ × (Ωξ × ΩQ₁) ↦ Q₁ (sg (W z.1) z.2.1) z.2.2) ∧
    MemLp (fun z : Ω₀ × (Ωξ × ΩQ₁) ↦ Q₁ (sg (W z.1) z.2.1) z.2.2) 2
      (P₀.prod (Pξ.prod PQ₁)) := by
  let K : EuclideanSpace ℝ (Fin d) → Ωξ × ΩQ₁ → EuclideanSpace ℝ (Fin d) :=
    fun w z ↦ Q₁ (sg w z.1) z.2
  have hK_meas : StronglyMeasurable (Function.uncurry K) := by
    have h1 : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × Ωξ × ΩQ₁ ↦
        sg p.1 p.2.1) :=
      hsg.2.1.comp_measurable (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    exact hQ₁.2.1.comp_measurable (h1.measurable.prodMk (measurable_snd.comp measurable_snd))
  have hK_L2 : ∀ w, MemLp (K w) 2 (Pξ.prod PQ₁) := by
    intro w
    have hsgw_meas : StronglyMeasurable (sg w) :=
      hsg.2.1.comp_measurable (measurable_const.prodMk measurable_id)
    have hsgw_L2 : MemLp (sg w) 2 Pξ := (memLp_and_sq_norm_stochGrad hsg w).1
    have hK_int_inner : ∀ x, Integrable (fun u ↦ ‖Q₁ x u‖ ^ 2) PQ₁ :=
      fun x ↦ (memLp_and_sq_norm_quantizer hQ₁ x).1.integrable_norm_pow (by norm_num)
    have h1q : 0 ≤ 1 + q₁ := by positivity [hQ₁.1]
    refine memLp_two_comp_kernel hsgw_meas hsgw_L2 hQ₁.2.1
      hK_int_inner le_rfl h1q fun x ↦ ?_
    simpa using (memLp_and_sq_norm_quantizer hQ₁ x).2
  have hK_int : ∀ w, Integrable (fun z ↦ ‖K w z‖ ^ 2) (Pξ.prod PQ₁) :=
    fun w ↦ (hK_L2 w).integrable_norm_pow (by norm_num)
  have hK_bound : ∀ w, ∫ z, ‖K w z‖ ^ 2 ∂(Pξ.prod PQ₁) ≤
      (1 + q₁) * (2 * ‖g 0‖ ^ 2 + varBound) + ((1 + q₁) * (2 * L ^ 2)) * ‖w‖ ^ 2 := by
    intro w
    have hsq_int : Integrable (fun z : Ωξ × ΩQ₁ ↦ ‖Q₁ (sg w z.1) z.2‖ ^ 2) (Pξ.prod PQ₁) :=
      hK_int w
    rw [integral_prod _ hsq_int]
    have hint_R : Integrable (fun ξ : Ωξ ↦ (1 + q₁) * ‖sg w ξ‖ ^ 2) Pξ :=
      ((memLp_and_sq_norm_stochGrad hsg w).1.integrable_norm_pow (by norm_num)).const_mul _
    have h1q : 0 ≤ 1 + q₁ := by positivity [hQ₁.1]
    calc ∫ ξ : Ωξ, ∫ u : ΩQ₁, ‖Q₁ (sg w ξ) u‖ ^ 2 ∂PQ₁ ∂Pξ
        ≤ ∫ ξ : Ωξ, (1 + q₁) * ‖sg w ξ‖ ^ 2 ∂Pξ :=
          integral_mono hsq_int.integral_prod_left hint_R
            fun ξ ↦ (memLp_and_sq_norm_quantizer hQ₁ (sg w ξ)).2
      _ = (1 + q₁) * ∫ ξ : Ωξ, ‖sg w ξ‖ ^ 2 ∂Pξ := integral_const_mul _ _
      _ ≤ (1 + q₁) * (‖g w‖ ^ 2 + varBound) :=
          mul_le_mul_of_nonneg_left (memLp_and_sq_norm_stochGrad hsg w).2 h1q
      _ ≤ (1 + q₁) * (2 * ‖g 0‖ ^ 2 + varBound) + ((1 + q₁) * (2 * L ^ 2)) * ‖w‖ ^ 2 := by
          have h1 : ‖g w‖ ≤ ‖g 0‖ + ‖g w - g 0‖ := by
            simpa using norm_add_le (g 0) (g w - g 0)
          have h2 : ‖g w - g 0‖ ≤ L * ‖w‖ := by simpa using hg_lip w 0
          have h3 : ‖g w‖ ≤ ‖g 0‖ + L * ‖w‖ := h1.trans (add_le_add le_rfl h2)
          have h4 : ‖g w‖ ^ 2 ≤ (‖g 0‖ + L * ‖w‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h3 2
          have hgw : ‖g w‖ ^ 2 ≤ 2 * ‖g 0‖ ^ 2 + 2 * L ^ 2 * ‖w‖ ^ 2 := by
            nlinarith [sq_nonneg (‖g 0‖ - L * ‖w‖)]
          nlinarith
  have hmeas_out : StronglyMeasurable (fun z : Ω₀ × (Ωξ × ΩQ₁) ↦ K (W z.1) z.2) :=
    hK_meas.comp_measurable (hW_meas.measurable.prodMap measurable_id)
  have h1q : 0 ≤ 1 + q₁ := by positivity [hQ₁.1]
  have hvar0 : 0 ≤ varBound := hsg.1
  have ha0 : 0 ≤ (1 + q₁) * (2 * ‖g 0‖ ^ 2 + varBound) := mul_nonneg h1q (by positivity)
  have hb0 : 0 ≤ (1 + q₁) * (2 * L ^ 2) := mul_nonneg h1q (by positivity)
  exact ⟨hmeas_out, memLp_two_comp_kernel hW_meas hW_L2 hK_meas hK_int ha0 hb0 hK_bound⟩

/-- Composition of an `L^2` model variable `W : Ω₀ → ℝ^d` with an unquantized stochastic
gradient `sg (W ω₀) ξ` yields a strongly measurable `L^2` variable on `P₀.prod (Pξ l n)`. -/
theorem memLp_stochGrad_comp {Ω₀ Ωξ : Type*}
    {mΩ₀ : MeasurableSpace Ω₀} {mΩξ : MeasurableSpace Ωξ}
    {P₀ : Measure Ω₀} {Pξ : Measure Ωξ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure Pξ]
    {d : ℕ} {sg : EuclideanSpace ℝ (Fin d) → Ωξ → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {varBound L : ℝ}
    (hsg : IsUnbiasedStochGrad Pξ sg g varBound)
    (hg_lip : ∀ w₁ w₂, ‖g w₁ - g w₂‖ ≤ L * ‖w₁ - w₂‖)
    {W : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hW_meas : StronglyMeasurable W) (hW_L2 : MemLp W 2 P₀) :
    StronglyMeasurable (fun z : Ω₀ × Ωξ ↦ sg (W z.1) z.2) ∧
    MemLp (fun z : Ω₀ × Ωξ ↦ sg (W z.1) z.2) 2 (P₀.prod Pξ) := by
  have hK_int : ∀ w, Integrable (fun ξ ↦ ‖sg w ξ‖ ^ 2) Pξ :=
    fun w ↦ (memLp_and_sq_norm_stochGrad hsg w).1.integrable_norm_pow (by norm_num)
  have hK_bound : ∀ w, ∫ ξ, ‖sg w ξ‖ ^ 2 ∂Pξ ≤
      (2 * ‖g 0‖ ^ 2 + varBound) + (2 * L ^ 2) * ‖w‖ ^ 2 := by
    intro w
    have h1 : ‖g w‖ ≤ ‖g 0‖ + ‖g w - g 0‖ := by simpa using norm_add_le (g 0) (g w - g 0)
    have h2 : ‖g w - g 0‖ ≤ L * ‖w‖ := by simpa using hg_lip w 0
    have h3 : ‖g w‖ ≤ ‖g 0‖ + L * ‖w‖ := h1.trans (add_le_add le_rfl h2)
    have h4 : ‖g w‖ ^ 2 ≤ (‖g 0‖ + L * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have hgw : ‖g w‖ ^ 2 ≤ 2 * ‖g 0‖ ^ 2 + 2 * L ^ 2 * ‖w‖ ^ 2 := by
      nlinarith [sq_nonneg (‖g 0‖ - L * ‖w‖)]
    linarith [(memLp_and_sq_norm_stochGrad hsg w).2]
  have hmeas_out : StronglyMeasurable (fun z : Ω₀ × Ωξ ↦ sg (W z.1) z.2) :=
    hsg.2.1.comp_measurable (hW_meas.measurable.prodMap measurable_id)
  have hvar0 : 0 ≤ varBound := hsg.1
  have ha0 : 0 ≤ 2 * ‖g 0‖ ^ 2 + varBound := by positivity
  have hb0 : 0 ≤ 2 * L ^ 2 := by positivity
  exact ⟨hmeas_out, memLp_two_comp_kernel hW_meas hW_L2 hsg.2.1 hK_int ha0 hb0 hK_bound⟩

/-- Composition of an `L^2` vector `W : Ω₀ → ℝ^d` with an unbiased quantizer `Q (W ω₀) u`
yields a strongly measurable `L^2` variable on `P₀.prod PQ`. -/
theorem memLp_quantizer_comp {Ω₀ ΩQ : Type*}
    {mΩ₀ : MeasurableSpace Ω₀} {mΩQ : MeasurableSpace ΩQ}
    {P₀ : Measure Ω₀} {PQ : Measure ΩQ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure PQ]
    {d : ℕ} {Q : EuclideanSpace ℝ (Fin d) → ΩQ → EuclideanSpace ℝ (Fin d)} {q : ℝ}
    (hQ : IsUnbiasedQuantizer PQ Q q)
    {W : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hW_meas : StronglyMeasurable W) (hW_L2 : MemLp W 2 P₀) :
    StronglyMeasurable (fun z : Ω₀ × ΩQ ↦ Q (W z.1) z.2) ∧
    MemLp (fun z : Ω₀ × ΩQ ↦ Q (W z.1) z.2) 2 (P₀.prod PQ) := by
  have hK_int : ∀ x, Integrable (fun u ↦ ‖Q x u‖ ^ 2) PQ :=
    fun x ↦ (memLp_and_sq_norm_quantizer hQ x).1.integrable_norm_pow (by norm_num)
  have hK_bound : ∀ x, ∫ u, ‖Q x u‖ ^ 2 ∂PQ ≤ 0 + (1 + q) * ‖x‖ ^ 2 := by
    intro x
    simpa using (memLp_and_sq_norm_quantizer hQ x).2
  have hmeas_out : StronglyMeasurable (fun z : Ω₀ × ΩQ ↦ Q (W z.1) z.2) :=
    hQ.2.1.comp_measurable (hW_meas.measurable.prodMap measurable_id)
  have h1q : 0 ≤ 1 + q := by positivity [hQ.1]
  exact ⟨hmeas_out, memLp_two_comp_kernel hW_meas hW_L2 hQ.2.1 hK_int le_rfl h1q hK_bound⟩

end KernelCompositionHelpers

end Papers.arxiv_2403_01540
