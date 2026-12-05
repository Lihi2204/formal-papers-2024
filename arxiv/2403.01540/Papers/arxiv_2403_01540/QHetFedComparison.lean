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
public import Papers.arxiv_2403_01540.HierLocalProbability
public import Papers.arxiv_2403_01540.QHetFedProbability

/-!
# Analytical Comparison Between `QHetFed` and `Hier-Local-QSGD`

Formalizes Section III of `arXiv:2403.01540v1` under standard Lean axioms: printed vs repaired
error formulas (`qhetFedErrorPrinted`, `hierLocalStepCondPrinted`, `hierLocalErrorPrinted`),
four-part decompositions of `Δ = ē - e`, sharp positivity (`tau_mul_gamma_sub_sum_pos`,
`q1_coeff_printed_pos`, `localComp_coeff_pos`) in `(3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)`,
contraction speed (`Remark 5`), parameter monotonicity (`Remark 6`), and outperformance in
noiseless and low-noise regimes (`Remark 7`).
-/

public section
noncomputable section

namespace Papers.arxiv_2403_01540

/-! ### Printed expressions and comparison with repaired counterparts -/
section PrintedVsRepaired

/-- Printed steady-state optimization error for `QHetFed`. -/
def qhetFedErrorPrinted (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) : ℝ :=
  (L * μ ^ 2 / 2) * (σsq / B) *
    ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * (τ : ℝ) * (((τ : ℝ) - 1) / 2 + (γ : ℝ)) +
      L * μ * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) +
      (1 / (N : ℝ)) * ((τ : ℝ) + (γ : ℝ)) * (1 + q₂) * (1 + q₁)) +
    (μ * ((τ : ℝ) + (γ : ℝ)) / 2) * Gsq
/-- Definitional expansion of `qhetFedErrorPrinted`. -/
theorem qhetFedErrorPrinted_def (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) :
    qhetFedErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ = (L * μ ^ 2 / 2) * (σsq / B) *
      ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * (τ : ℝ) * (((τ : ℝ) - 1) / 2 + (γ : ℝ)) +
        L * μ * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) +
        (1 / (N : ℝ)) * ((τ : ℝ) + (γ : ℝ)) * (1 + q₂) * (1 + q₁)) +
      (μ * ((τ : ℝ) + (γ : ℝ)) / 2) * Gsq := by rfl

/-- Printed learning-rate condition for `Hier-Local-QSGD`. -/
def hierLocalStepCondPrinted (N : ℕ) (L μ q₁ q₂ : ℝ) (τ γ : ℕ) : Prop :=
  0 ≤ 1 - L ^ 2 * μ ^ 2 * ((γ : ℝ) * ((γ : ℝ) - 1) / 2 +
        (γ : ℝ) * (τ : ℝ) * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + q₁ * (τ : ℝ))) -
    L * μ * (1 + q₂) * ((γ : ℝ) * (τ : ℝ) + q₁ * (γ : ℝ) / (N : ℝ))
/-- Definitional equality for `hierLocalStepCondPrinted`. -/
theorem hierLocalStepCondPrinted_def (N : ℕ) (L μ q₁ q₂ : ℝ) (τ γ : ℕ) :
    hierLocalStepCondPrinted N L μ q₁ q₂ τ γ = (0 ≤ 1 - L ^ 2 * μ ^ 2 *
      ((γ : ℝ) * ((γ : ℝ) - 1) / 2 + (γ : ℝ) * (τ : ℝ) *
        ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + q₁ * (τ : ℝ))) -
      L * μ * (1 + q₂) * ((γ : ℝ) * (τ : ℝ) + q₁ * (γ : ℝ) / (N : ℝ))) := by rfl
/-- Equivalence characterization of `hierLocalStepCondPrinted`. -/
theorem hierLocalStepCondPrinted_iff (N : ℕ) (L μ q₁ q₂ : ℝ) (τ γ : ℕ) :
    hierLocalStepCondPrinted N L μ q₁ q₂ τ γ ↔ 0 ≤ 1 - L ^ 2 * μ ^ 2 *
      ((γ : ℝ) * ((γ : ℝ) - 1) / 2 + (γ : ℝ) * (τ : ℝ) *
        ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + q₁ * (τ : ℝ))) -
      L * μ * (1 + q₂) * ((γ : ℝ) * (τ : ℝ) + q₁ * (γ : ℝ) / (N : ℝ)) := by rfl

/-- Printed steady-state optimization error for `Hier-Local-QSGD`. -/
def hierLocalErrorPrinted (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) : ℝ :=
  (L * μ ^ 2 / 2) * (σsq / B) *
    ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * ((γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) / 2) +
      L * μ * ((τ : ℝ) * (γ : ℝ) * ((γ : ℝ) - 1) / 2) +
      (1 / (N : ℝ)) * ((τ : ℝ) * (γ : ℝ)) * (1 + q₂) * (1 + q₁)) +
    (μ * ((τ : ℝ) * (γ : ℝ)) / 2) * Gsq
/-- Definitional expansion of `hierLocalErrorPrinted`. -/
theorem hierLocalErrorPrinted_def (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) :
    hierLocalErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ = (L * μ ^ 2 / 2) * (σsq / B) *
      ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * ((γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) / 2) +
        L * μ * ((τ : ℝ) * (γ : ℝ) * ((γ : ℝ) - 1) / 2) +
        (1 / (N : ℝ)) * ((τ : ℝ) * (γ : ℝ)) * (1 + q₂) * (1 + q₁)) +
      (μ * ((τ : ℝ) * (γ : ℝ)) / 2) * Gsq := by rfl

private lemma nat_mul_sub_one_nonneg (k : ℕ) : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp
  · exact mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.2 (Nat.one_le_cast.2 hk))

private lemma nat_mul_half_sub_add_nonneg (τ γ : ℕ) :
    (0 : ℝ) ≤ (τ : ℝ) * (((τ : ℝ) - 1) / 2 + (γ : ℝ)) := by
  rcases eq_or_lt_of_le (Nat.zero_le τ) with rfl | hτ
  · simp
  · exact mul_nonneg (Nat.cast_nonneg _)
      (by have : (1 : ℝ) ≤ τ := Nat.one_le_cast.2 hτ; positivity)

private lemma nat_mul_sub_add_two_nonneg (τ γ : ℕ) :
    (0 : ℝ) ≤ (τ : ℝ) * (((τ : ℝ) - 1) + 2 * (γ : ℝ)) := by
  rcases eq_or_lt_of_le (Nat.zero_le τ) with rfl | hτ
  · simp
  · exact mul_nonneg (Nat.cast_nonneg _)
      (by have : (1 : ℝ) ≤ τ := Nat.one_le_cast.2 hτ; positivity)

/-- Nonnegativity of `qhetFedErrorRepaired` under nonnegative parameters. -/
theorem qhetFedErrorRepaired_nonneg {C N : ℕ} {L μ σsq B q₁ q₂ Gsq : ℝ} (hL : 0 ≤ L) (hμ : 0 ≤ μ)
    (hσ : 0 ≤ σsq) (hB : 0 ≤ B) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hG : 0 ≤ Gsq) (τ γ : ℕ) :
    0 ≤ qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ := by
  rw [qhetFedErrorRepaired_def]
  have hτ := nat_mul_sub_add_two_nonneg τ γ; have hγ := nat_mul_sub_one_nonneg γ
  rw [mul_assoc ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁))]; positivity

/-- Nonnegativity of `qhetFedErrorPrinted` under nonnegative parameters. -/
theorem qhetFedErrorPrinted_nonneg {C N : ℕ} {L μ σsq B q₁ q₂ Gsq : ℝ} (hL : 0 ≤ L) (hμ : 0 ≤ μ)
    (hσ : 0 ≤ σsq) (hB : 0 ≤ B) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hG : 0 ≤ Gsq) (τ γ : ℕ) :
    0 ≤ qhetFedErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ := by
  rw [qhetFedErrorPrinted_def]
  have hτ := nat_mul_half_sub_add_nonneg τ γ; have hγ := nat_mul_sub_one_nonneg γ
  rw [mul_assoc ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁)),
    show (γ : ℝ) * ((γ : ℝ) - 1) / 2 = ((γ : ℝ) * ((γ : ℝ) - 1)) / 2 by ring]; positivity

/-- Nonnegativity of `hierLocalErrorPrinted` under nonnegative parameters. -/
theorem hierLocalErrorPrinted_nonneg {C N : ℕ} {L μ σsq B q₁ q₂ Gsq : ℝ} (hL : 0 ≤ L) (hμ : 0 ≤ μ)
    (hσ : 0 ≤ σsq) (hB : 0 ≤ B) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hG : 0 ≤ Gsq) (τ γ : ℕ) :
    0 ≤ hierLocalErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ := by
  rw [hierLocalErrorPrinted_def]
  have hτ := nat_mul_sub_one_nonneg τ; have hγ := nat_mul_sub_one_nonneg γ
  rw [show (γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) / 2 =
      (γ : ℝ) ^ 2 * ((τ : ℝ) * ((τ : ℝ) - 1)) / 2 by ring,
    show (τ : ℝ) * (γ : ℝ) * ((γ : ℝ) - 1) / 2 = (τ : ℝ) * ((γ : ℝ) * ((γ : ℝ) - 1)) / 2 by ring]
  positivity

/-- Under nonnegative parameters, `qhetFedErrorPrinted ≤ qhetFedErrorRepaired`. -/
theorem qhetFedErrorPrinted_le_repaired (C N : ℕ) {L μ σsq B q₁ q₂ Gsq : ℝ} (hL : 0 ≤ L)
    (hμ : 0 ≤ μ) (hσ : 0 ≤ σsq) (hB : 0 ≤ B) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hG : 0 ≤ Gsq)
    (τ γ : ℕ) : qhetFedErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ ≤
      qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ := by
  have hτ := nat_mul_sub_add_two_nonneg τ γ; have hγ := nat_mul_sub_one_nonneg γ
  rw [← sub_nonneg, show qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ -
      qhetFedErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ = (3 / 4 : ℝ) * (L * μ ^ 2 * (σsq / B) *
      ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * ((τ : ℝ) * (((τ : ℝ) - 1) + 2 * γ)))) +
      (3 / 4 : ℝ) * (L * μ ^ 2 * (σsq / B) * (L * μ * ((γ : ℝ) * (γ - 1)))) +
      (1 / 2 : ℝ) * (L * μ ^ 2 * (σsq / B) * ((1 / N) * (τ + γ) * (1 + q₂) * (1 + q₁))) +
      (1 / 2 : ℝ) * (μ * (τ + γ) * Gsq) by
    rw [qhetFedErrorRepaired_def, qhetFedErrorPrinted_def]; ring]; positivity

/-- Under nonnegative parameters, `hierLocalErrorPrinted ≤ hierLocalErrorRepaired`. -/
theorem hierLocalErrorPrinted_le_repaired (C N : ℕ) {L μ σsq B q₁ q₂ Gsq : ℝ} (hL : 0 ≤ L)
    (hμ : 0 ≤ μ) (hσ : 0 ≤ σsq) (hB : 0 ≤ B) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hG : 0 ≤ Gsq)
    (τ γ : ℕ) : hierLocalErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ ≤
      hierLocalErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ := by
  have hτ := nat_mul_sub_one_nonneg τ; have hγ := nat_mul_sub_one_nonneg γ
  rw [← sub_nonneg, show hierLocalErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ -
      hierLocalErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ = (3 / 4 : ℝ) * (L * μ ^ 2 * (σsq / B) *
      ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + q₁) * (γ : ℝ) ^ 2 * ((τ : ℝ) * (τ - 1)))) +
      (L * μ ^ 2 * (σsq / B) * ((L * μ / N) * C * q₁ * γ ^ 2 * ((τ : ℝ) * (τ - 1)))) +
      (3 / 4 : ℝ) * (L * μ ^ 2 * (σsq / B) * (L * μ * (τ : ℝ) * ((γ : ℝ) * (γ - 1)))) +
      (1 / 2 : ℝ) * (L * μ ^ 2 * (σsq / B) * ((1 / N) * τ * γ * (1 + q₂) * (1 + q₁))) +
      (L * μ ^ 2 * (σsq / B) * ((1 / N) * τ * γ * (1 + q₂) * q₁)) +
      (1 / 2 : ℝ) * (μ * ((τ : ℝ) * γ) * Gsq) by
    rw [hierLocalErrorRepaired_def, hierLocalErrorPrinted_def]; ring]; positivity

end PrintedVsRepaired

/-! ### Error increase decompositions (printed and repaired) -/
section Decompositions

/-- Printed quantization layer-1 error increase `Δ^{Q_1}`. -/
def deltaQ1Printed (C N : ℕ) (L μ σsq B q₁ : ℝ) (τ γ : ℕ) : ℝ :=
  (L ^ 2 * μ ^ 3 / (2 * (N : ℝ))) * (σsq / B) * (C : ℝ) * (1 + q₁) *
    (((γ : ℝ) ^ 2 - 1) * (τ : ℝ) * ((τ : ℝ) - 1) / 2 - (τ : ℝ) * (γ : ℝ))
/-- Definitional expansion of `deltaQ1Printed`. -/
theorem deltaQ1Printed_def (C N : ℕ) (L μ σsq B q₁ : ℝ) (τ γ : ℕ) :
    deltaQ1Printed C N L μ σsq B q₁ τ γ = (L ^ 2 * μ ^ 3 / (2 * (N : ℝ))) * (σsq / B) *
      (C : ℝ) * (1 + q₁) *
      (((γ : ℝ) ^ 2 - 1) * (τ : ℝ) * ((τ : ℝ) - 1) / 2 - (τ : ℝ) * (γ : ℝ)) := by rfl

/-- Printed quantization layer-2 error increase `Δ^{Q_2}`. -/
def deltaQ2Printed (N : ℕ) (L μ σsq B q₁ q₂ : ℝ) (τ γ : ℕ) : ℝ :=
  (L * μ ^ 2 / (2 * (N : ℝ))) * (σsq / B) * (1 + q₂) * (1 + q₁) *
    ((τ : ℝ) * (γ : ℝ) - (τ : ℝ) - (γ : ℝ))
/-- Definitional expansion of `deltaQ2Printed`. -/
theorem deltaQ2Printed_def (N : ℕ) (L μ σsq B q₁ q₂ : ℝ) (τ γ : ℕ) :
    deltaQ2Printed N L μ σsq B q₁ q₂ τ γ = (L * μ ^ 2 / (2 * (N : ℝ))) * (σsq / B) *
      (1 + q₂) * (1 + q₁) * ((τ : ℝ) * (γ : ℝ) - (τ : ℝ) - (γ : ℝ)) := by rfl

/-- Printed stochastic local-computation error increase `Δ^{local-comp}`. -/
def deltaLocalCompPrinted (L μ σsq B : ℝ) (τ γ : ℕ) : ℝ :=
  (L ^ 2 * μ ^ 3 / 2) * (σsq / B) * (((τ : ℝ) - 1) * (γ : ℝ) * ((γ : ℝ) - 1) / 2)
/-- Definitional expansion of `deltaLocalCompPrinted`. -/
theorem deltaLocalCompPrinted_def (L μ σsq B : ℝ) (τ γ : ℕ) :
    deltaLocalCompPrinted L μ σsq B τ γ = (L ^ 2 * μ ^ 3 / 2) * (σsq / B) *
      (((τ : ℝ) - 1) * (γ : ℝ) * ((γ : ℝ) - 1) / 2) := by rfl

/-- Printed data-heterogeneity error increase `Δ^{het}`. -/
def deltaHetPrinted (μ Gsq : ℝ) (τ γ : ℕ) : ℝ :=
  (μ / 2) * Gsq * ((τ : ℝ) * (γ : ℝ) - (τ : ℝ) - (γ : ℝ))
/-- Definitional expansion of `deltaHetPrinted`. -/
theorem deltaHetPrinted_def (μ Gsq : ℝ) (τ γ : ℕ) :
    deltaHetPrinted μ Gsq τ γ = (μ / 2) * Gsq * ((τ : ℝ) * (γ : ℝ) - (τ : ℝ) - (γ : ℝ)) := by rfl

/-- Printed total steady-state error increase `Δ = ē - e`. -/
def errorIncreasePrinted (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) : ℝ :=
  hierLocalErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ -
    qhetFedErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ
/-- Definitional expansion of `errorIncreasePrinted`. -/
theorem errorIncreasePrinted_def (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) :
    errorIncreasePrinted C N L μ σsq B q₁ q₂ Gsq τ γ =
      hierLocalErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ -
        qhetFedErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ := by rfl

/-- Exact four-part decomposition of `errorIncreasePrinted`. -/
theorem errorIncreasePrinted_eq_sum_parts (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) :
    errorIncreasePrinted C N L μ σsq B q₁ q₂ Gsq τ γ = deltaQ1Printed C N L μ σsq B q₁ τ γ +
      deltaQ2Printed N L μ σsq B q₁ q₂ τ γ + deltaLocalCompPrinted L μ σsq B τ γ +
      deltaHetPrinted μ Gsq τ γ := by
  rw [errorIncreasePrinted_def, hierLocalErrorPrinted_def, qhetFedErrorPrinted_def,
    deltaQ1Printed_def, deltaQ2Printed_def, deltaLocalCompPrinted_def, deltaHetPrinted_def]
  (by_cases hN : (N : ℝ) = 0 <;> [simp [hN]; field_simp [hN]]) <;> ring

/-- Repaired quantization layer-1 error increase `Δ_rep^{Q_1}`. -/
def deltaQ1Repaired (C N : ℕ) (L μ σsq B q₁ : ℝ) (τ γ : ℕ) : ℝ :=
  (L ^ 2 * μ ^ 3 / (N : ℝ)) * (σsq / B) * (C : ℝ) *
    ((1 + q₁) * (((γ : ℝ) ^ 2 - 1) * (τ : ℝ) * ((τ : ℝ) - 1) - 2 * (τ : ℝ) * (γ : ℝ)) +
      q₁ * (γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1))
/-- Definitional expansion of `deltaQ1Repaired`. -/
theorem deltaQ1Repaired_def (C N : ℕ) (L μ σsq B q₁ : ℝ) (τ γ : ℕ) :
    deltaQ1Repaired C N L μ σsq B q₁ τ γ = (L ^ 2 * μ ^ 3 / (N : ℝ)) * (σsq / B) * (C : ℝ) *
      ((1 + q₁) * (((γ : ℝ) ^ 2 - 1) * (τ : ℝ) * ((τ : ℝ) - 1) - 2 * (τ : ℝ) * (γ : ℝ)) +
        q₁ * (γ : ℝ) ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1)) := by rfl

/-- Repaired quantization layer-2 error increase `Δ_rep^{Q_2}`. -/
def deltaQ2Repaired (N : ℕ) (L μ σsq B q₁ q₂ : ℝ) (τ γ : ℕ) : ℝ :=
  (L * μ ^ 2 / (N : ℝ)) * (σsq / B) * (1 + q₂) *
    ((1 + q₁) * ((τ : ℝ) * (γ : ℝ) - (τ : ℝ) - (γ : ℝ)) + q₁ * (τ : ℝ) * (γ : ℝ))
/-- Definitional expansion of `deltaQ2Repaired`. -/
theorem deltaQ2Repaired_def (N : ℕ) (L μ σsq B q₁ q₂ : ℝ) (τ γ : ℕ) :
    deltaQ2Repaired N L μ σsq B q₁ q₂ τ γ = (L * μ ^ 2 / (N : ℝ)) * (σsq / B) * (1 + q₂) *
      ((1 + q₁) * ((τ : ℝ) * (γ : ℝ) - (τ : ℝ) - (γ : ℝ)) + q₁ * (τ : ℝ) * (γ : ℝ)) := by rfl

/-- Repaired stochastic local-computation error increase `Δ_rep^{local-comp}`. -/
def deltaLocalCompRepaired (L μ σsq B : ℝ) (τ γ : ℕ) : ℝ :=
  L ^ 2 * μ ^ 3 * (σsq / B) * (((τ : ℝ) - 1) * (γ : ℝ) * ((γ : ℝ) - 1))
/-- Definitional expansion of `deltaLocalCompRepaired`. -/
theorem deltaLocalCompRepaired_def (L μ σsq B : ℝ) (τ γ : ℕ) :
    deltaLocalCompRepaired L μ σsq B τ γ =
      L ^ 2 * μ ^ 3 * (σsq / B) * (((τ : ℝ) - 1) * (γ : ℝ) * ((γ : ℝ) - 1)) := by rfl

/-- Repaired data-heterogeneity error increase `Δ_rep^{het}`. -/
def deltaHetRepaired (μ Gsq : ℝ) (τ γ : ℕ) : ℝ :=
  μ * Gsq * ((τ : ℝ) * (γ : ℝ) - (τ : ℝ) - (γ : ℝ))
/-- Definitional expansion of `deltaHetRepaired`. -/
theorem deltaHetRepaired_def (μ Gsq : ℝ) (τ γ : ℕ) :
    deltaHetRepaired μ Gsq τ γ = μ * Gsq * ((τ : ℝ) * (γ : ℝ) - (τ : ℝ) - (γ : ℝ)) := by rfl

/-- Repaired total steady-state error increase `Δ_rep = ē_rep - e_rep`. -/
def errorIncreaseRepaired (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) : ℝ :=
  hierLocalErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ -
    qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ
/-- Definitional expansion of `errorIncreaseRepaired`. -/
theorem errorIncreaseRepaired_def (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) :
    errorIncreaseRepaired C N L μ σsq B q₁ q₂ Gsq τ γ =
      hierLocalErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ -
        qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ := by rfl

/-- Exact four-part decomposition of `errorIncreaseRepaired`. -/
theorem errorIncreaseRepaired_eq_sum_parts (C N : ℕ) (L μ σsq B q₁ q₂ Gsq : ℝ) (τ γ : ℕ) :
    errorIncreaseRepaired C N L μ σsq B q₁ q₂ Gsq τ γ = deltaQ1Repaired C N L μ σsq B q₁ τ γ +
      deltaQ2Repaired N L μ σsq B q₁ q₂ τ γ + deltaLocalCompRepaired L μ σsq B τ γ +
      deltaHetRepaired μ Gsq τ γ := by
  rw [errorIncreaseRepaired_def, hierLocalErrorRepaired_def, qhetFedErrorRepaired_def,
    deltaQ1Repaired_def, deltaQ2Repaired_def, deltaLocalCompRepaired_def, deltaHetRepaired_def]
  (by_cases hN : (N : ℝ) = 0 <;> [simp [hN]; field_simp [hN]]) <;> ring

end Decompositions

/-! ### Sharp combinatorial bounds and positivity of all error-increase terms -/
section Positivity

private lemma ge_two_of_reg {τ γ : ℕ} (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    2 ≤ τ ∧ 2 ≤ γ := by rcases hreg with ⟨hτ, hγ⟩ | ⟨hτ, hγ⟩ <;> omega

/-- Lower bound `1 ≤ τ * γ - τ - γ` in the sharp regime. -/
theorem one_le_tau_mul_gamma_sub_sum {τ γ : ℕ} (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    (1 : ℝ) ≤ (τ : ℝ) * (γ : ℝ) - (τ : ℝ) - (γ : ℝ) := by
  rw [show (τ : ℝ) * (γ : ℝ) - (τ : ℝ) - (γ : ℝ) = ((τ : ℝ) - 1) * ((γ : ℝ) - 1) - 1 by ring]
  rcases hreg with ⟨hτ, hγ⟩ | ⟨hτ, hγ⟩
  · nlinarith [show (3 : ℝ) ≤ τ by exact_mod_cast hτ, show (2 : ℝ) ≤ γ by exact_mod_cast hγ]
  · nlinarith [show (2 : ℝ) ≤ τ by exact_mod_cast hτ, show (3 : ℝ) ≤ γ by exact_mod_cast hγ]

/-- Strict positivity `0 < τ * γ - τ - γ` in the sharp regime. -/
theorem tau_mul_gamma_sub_sum_pos {τ γ : ℕ} (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    (0 : ℝ) < (τ : ℝ) * (γ : ℝ) - (τ : ℝ) - (γ : ℝ) := by
  linarith [one_le_tau_mul_gamma_sub_sum hreg]

/-- Lower bound `4 ≤ (γ^2 - 1) * τ * (τ - 1) - 2 * τ * γ` in the sharp regime. -/
theorem four_le_q1_coeff_repaired {τ γ : ℕ} (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    (4 : ℝ) ≤ ((γ : ℝ) ^ 2 - 1) * (τ : ℝ) * ((τ : ℝ) - 1) - 2 * (τ : ℝ) * (γ : ℝ) := by
  rw [show ((γ : ℝ) ^ 2 - 1) * (τ : ℝ) * ((τ : ℝ) - 1) - 2 * (τ : ℝ) * (γ : ℝ) =
      (τ : ℝ) * (((γ : ℝ) ^ 2 - 1) * ((τ : ℝ) - 1) - 2 * (γ : ℝ)) by ring]
  rcases hreg with ⟨hτ, hγ⟩ | ⟨hτ, hγ⟩
  · have hτ' : (3 : ℝ) ≤ τ := (by exact_mod_cast hτ)
    have hγ' : (2 : ℝ) ≤ γ := (by exact_mod_cast hγ)
    have hm := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ τ - 1 by linarith)
      (by nlinarith : (0 : ℝ) ≤ γ ^ 2 - 1)
    nlinarith [show (2 : ℝ) ≤ ((γ : ℝ) ^ 2 - 1) * ((τ : ℝ) - 1) - 2 * γ by
      nlinarith [sq_nonneg ((γ : ℝ) - 2)]]
  · have hτ' : (2 : ℝ) ≤ τ := (by exact_mod_cast hτ)
    have hγ' : (3 : ℝ) ≤ γ := (by exact_mod_cast hγ)
    have hm := le_mul_of_one_le_right (by nlinarith : (0 : ℝ) ≤ γ ^ 2 - 1) (by linarith)
    nlinarith [show (2 : ℝ) ≤ ((γ : ℝ) ^ 2 - 1) * ((τ : ℝ) - 1) - 2 * γ by
      nlinarith [sq_nonneg ((γ : ℝ) - 3)]]

/-- Strict positivity of the quantization layer-1 combinatorial factor in the sharp regime. -/
theorem q1_coeff_printed_pos {τ γ : ℕ} (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    (0 : ℝ) < ((γ : ℝ) ^ 2 - 1) * (τ : ℝ) * ((τ : ℝ) - 1) / 2 - (τ : ℝ) * (γ : ℝ) := by
  linarith [four_le_q1_coeff_repaired hreg]

/-- Strict positivity of `(τ - 1) * γ * (γ - 1)` whenever `2 ≤ τ` and `2 ≤ γ`. -/
theorem localComp_coeff_pos {τ γ : ℕ} (hτ : 2 ≤ τ) (hγ : 2 ≤ γ) :
    (0 : ℝ) < ((τ : ℝ) - 1) * (γ : ℝ) * ((γ : ℝ) - 1) := by
  have h1 : (0 : ℝ) < τ - 1 := by linarith [show (2 : ℝ) ≤ τ by exact_mod_cast hτ]
  have h2 : (0 : ℝ) < γ - 1 := by linarith [show (2 : ℝ) ≤ γ by exact_mod_cast hγ]
  positivity

/-- Nonnegativity of printed `Δ^{Q_1}` in the sharp regime. -/
theorem deltaQ1Printed_nonneg {C N : ℕ} {L μ σsq B q₁ : ℝ} {τ γ : ℕ} (hμ : 0 ≤ μ)
    (hσ : 0 ≤ σsq) (hB : 0 ≤ B) (hq₁ : 0 ≤ q₁) (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    0 ≤ deltaQ1Printed C N L μ σsq B q₁ τ γ := by
  rw [deltaQ1Printed_def]; have hc := (q1_coeff_printed_pos hreg).le; positivity
/-- Strict positivity of printed `Δ^{Q_1}` in the sharp regime. -/
theorem deltaQ1Printed_pos {C N : ℕ} {L μ σsq B q₁ : ℝ} {τ γ : ℕ} (hC : 0 < C) (hN : 0 < N)
    (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 < σsq) (hB : 0 < B) (hq₁ : 0 ≤ q₁)
    (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) : 0 < deltaQ1Printed C N L μ σsq B q₁ τ γ := by
  rw [deltaQ1Printed_def]; have hc := q1_coeff_printed_pos hreg
  have : (0 : ℝ) < C := Nat.cast_pos.2 hC; have : (0 : ℝ) < N := Nat.cast_pos.2 hN; positivity

/-- Nonnegativity of printed `Δ^{Q_2}` in the sharp regime. -/
theorem deltaQ2Printed_nonneg {N : ℕ} {L μ σsq B q₁ q₂ : ℝ} {τ γ : ℕ} (hL : 0 ≤ L)
    (hσ : 0 ≤ σsq) (hB : 0 ≤ B) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) : 0 ≤ deltaQ2Printed N L μ σsq B q₁ q₂ τ γ := by
  rw [deltaQ2Printed_def]; have hc := (tau_mul_gamma_sub_sum_pos hreg).le; positivity
/-- Strict positivity of printed `Δ^{Q_2}` in the sharp regime. -/
theorem deltaQ2Printed_pos {N : ℕ} {L μ σsq B q₁ q₂ : ℝ} {τ γ : ℕ} (hN : 0 < N) (hL : 0 < L)
    (hμ : 0 < μ) (hσ : 0 < σsq) (hB : 0 < B) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) : 0 < deltaQ2Printed N L μ σsq B q₁ q₂ τ γ := by
  rw [deltaQ2Printed_def]; have hc := tau_mul_gamma_sub_sum_pos hreg
  have : (0 : ℝ) < N := Nat.cast_pos.2 hN; positivity

/-- Nonnegativity of printed `Δ^{local-comp}` in the sharp regime. -/
theorem deltaLocalCompPrinted_nonneg {L μ σsq B : ℝ} {τ γ : ℕ} (hμ : 0 ≤ μ) (hσ : 0 ≤ σsq)
    (hB : 0 ≤ B) (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    0 ≤ deltaLocalCompPrinted L μ σsq B τ γ := by
  rw [deltaLocalCompPrinted_def]; obtain ⟨hτ, hγ⟩ := ge_two_of_reg hreg
  have hc := (localComp_coeff_pos hτ hγ).le; positivity
/-- Strict positivity of printed `Δ^{local-comp}` in the sharp regime. -/
theorem deltaLocalCompPrinted_pos {L μ σsq B : ℝ} {τ γ : ℕ} (hL : 0 < L) (hμ : 0 < μ)
    (hσ : 0 < σsq) (hB : 0 < B) (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    0 < deltaLocalCompPrinted L μ σsq B τ γ := by
  rw [deltaLocalCompPrinted_def]; obtain ⟨hτ, hγ⟩ := ge_two_of_reg hreg
  have hc := localComp_coeff_pos hτ hγ; positivity

/-- Nonnegativity of printed `Δ^{het}` in the sharp regime. -/
theorem deltaHetPrinted_nonneg {μ Gsq : ℝ} {τ γ : ℕ} (hμ : 0 ≤ μ) (hG : 0 ≤ Gsq)
    (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) : 0 ≤ deltaHetPrinted μ Gsq τ γ := by
  rw [deltaHetPrinted_def]; have hc := (tau_mul_gamma_sub_sum_pos hreg).le; positivity
/-- Strict positivity of printed `Δ^{het}` in the sharp regime. -/
theorem deltaHetPrinted_pos {μ Gsq : ℝ} {τ γ : ℕ} (hμ : 0 < μ) (hG : 0 < Gsq)
    (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) : 0 < deltaHetPrinted μ Gsq τ γ := by
  rw [deltaHetPrinted_def]; have hc := tau_mul_gamma_sub_sum_pos hreg; positivity

/-- Nonnegativity of printed `Δ = ē - e` in the sharp regime. -/
theorem errorIncreasePrinted_nonneg {C N : ℕ} {L μ σsq B q₁ q₂ Gsq : ℝ} {τ γ : ℕ} (hL : 0 ≤ L)
    (hμ : 0 ≤ μ) (hσ : 0 ≤ σsq) (hB : 0 ≤ B) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hG : 0 ≤ Gsq)
    (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    0 ≤ errorIncreasePrinted C N L μ σsq B q₁ q₂ Gsq τ γ := by
  rw [errorIncreasePrinted_eq_sum_parts]; exact add_nonneg (add_nonneg (add_nonneg
    (deltaQ1Printed_nonneg hμ hσ hB hq₁ hreg) (deltaQ2Printed_nonneg hL hσ hB hq₁ hq₂ hreg))
    (deltaLocalCompPrinted_nonneg hμ hσ hB hreg)) (deltaHetPrinted_nonneg hμ hG hreg)
/-- Strict positivity of printed `Δ = ē - e` from positive variance noise in the sharp regime. -/
theorem errorIncreasePrinted_pos {C N : ℕ} {L μ σsq B q₁ q₂ Gsq : ℝ} {τ γ : ℕ} (hL : 0 < L)
    (hμ : 0 < μ) (hσ : 0 < σsq) (hB : 0 < B) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hG : 0 ≤ Gsq)
    (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    0 < errorIncreasePrinted C N L μ σsq B q₁ q₂ Gsq τ γ := by
  rw [errorIncreasePrinted_eq_sum_parts]; exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
    (add_nonneg (deltaQ1Printed_nonneg hμ.le hσ.le hB.le hq₁ hreg)
      (deltaQ2Printed_nonneg hL.le hσ.le hB.le hq₁ hq₂ hreg))
    (deltaLocalCompPrinted_pos hL hμ hσ hB hreg)) (deltaHetPrinted_nonneg hμ.le hG hreg)
/-- Strict positivity of printed `Δ = ē - e` from positive data heterogeneity `G^2 > 0`. -/
theorem errorIncreasePrinted_pos_of_het {C N : ℕ} {L μ σsq B q₁ q₂ Gsq : ℝ} {τ γ : ℕ} (hL : 0 ≤ L)
    (hμ : 0 < μ) (hσ : 0 ≤ σsq) (hB : 0 ≤ B) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hG : 0 < Gsq)
    (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    0 < errorIncreasePrinted C N L μ σsq B q₁ q₂ Gsq τ γ := by
  rw [errorIncreasePrinted_eq_sum_parts]; exact add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg
    (deltaQ1Printed_nonneg hμ.le hσ hB hq₁ hreg) (deltaQ2Printed_nonneg hL hσ hB hq₁ hq₂ hreg))
    (deltaLocalCompPrinted_nonneg hμ.le hσ hB hreg)) (deltaHetPrinted_pos hμ hG hreg)

/-- Printed steady-state error ordering `e ≤ ē` in the sharp regime. -/
theorem qhetFedErrorPrinted_le_hierLocalErrorPrinted {C N : ℕ} {L μ σsq B q₁ q₂ Gsq : ℝ}
    {τ γ : ℕ} (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hσ : 0 ≤ σsq) (hB : 0 ≤ B) (hq₁ : 0 ≤ q₁)
    (hq₂ : 0 ≤ q₂) (hG : 0 ≤ Gsq) (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    qhetFedErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ ≤
      hierLocalErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ :=
  sub_nonneg.mp (errorIncreasePrinted_nonneg hL hμ hσ hB hq₁ hq₂ hG hreg)
/-- Strict printed steady-state error ordering `e < ē` in the sharp regime. -/
theorem qhetFedErrorPrinted_lt_hierLocalErrorPrinted {C N : ℕ} {L μ σsq B q₁ q₂ Gsq : ℝ}
    {τ γ : ℕ} (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 < σsq) (hB : 0 < B) (hq₁ : 0 ≤ q₁)
    (hq₂ : 0 ≤ q₂) (hG : 0 ≤ Gsq) (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    qhetFedErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ <
      hierLocalErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ :=
  sub_pos.mp (errorIncreasePrinted_pos hL hμ hσ hB hq₁ hq₂ hG hreg)

/-- Nonnegativity of repaired `Δ_rep^{Q_1}` in the sharp regime. -/
theorem deltaQ1Repaired_nonneg {C N : ℕ} {L μ σsq B q₁ : ℝ} {τ γ : ℕ} (hμ : 0 ≤ μ)
    (hσ : 0 ≤ σsq) (hB : 0 ≤ B) (hq₁ : 0 ≤ q₁) (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    0 ≤ deltaQ1Repaired C N L μ σsq B q₁ τ γ := by
  rw [deltaQ1Repaired_def]; have hτ := nat_mul_sub_one_nonneg τ
  have hc1 : 0 ≤ ((γ : ℝ) ^ 2 - 1) * τ * (τ - 1) - 2 * τ * γ := by
    linarith [four_le_q1_coeff_repaired hreg]
  rw [mul_assoc (q₁ * (γ : ℝ) ^ 2)]; positivity
/-- Strict positivity of repaired `Δ_rep^{Q_1}` in the sharp regime. -/
theorem deltaQ1Repaired_pos {C N : ℕ} {L μ σsq B q₁ : ℝ} {τ γ : ℕ} (hC : 0 < C) (hN : 0 < N)
    (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 < σsq) (hB : 0 < B) (hq₁ : 0 ≤ q₁)
    (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) : 0 < deltaQ1Repaired C N L μ σsq B q₁ τ γ := by
  rw [deltaQ1Repaired_def]; have hτ := nat_mul_sub_one_nonneg τ
  have hc1 : 0 < ((γ : ℝ) ^ 2 - 1) * τ * (τ - 1) - 2 * τ * γ := by
    linarith [four_le_q1_coeff_repaired hreg]
  rw [mul_assoc (q₁ * (γ : ℝ) ^ 2)]
  have : (0 : ℝ) < C := Nat.cast_pos.2 hC; have : (0 : ℝ) < N := Nat.cast_pos.2 hN; positivity

/-- Nonnegativity of repaired `Δ_rep^{Q_2}` in the sharp regime. -/
theorem deltaQ2Repaired_nonneg {N : ℕ} {L μ σsq B q₁ q₂ : ℝ} {τ γ : ℕ} (hL : 0 ≤ L)
    (hσ : 0 ≤ σsq) (hB : 0 ≤ B) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) : 0 ≤ deltaQ2Repaired N L μ σsq B q₁ q₂ τ γ := by
  rw [deltaQ2Repaired_def]; have hc := (tau_mul_gamma_sub_sum_pos hreg).le; positivity
/-- Strict positivity of repaired `Δ_rep^{Q_2}` in the sharp regime. -/
theorem deltaQ2Repaired_pos {N : ℕ} {L μ σsq B q₁ q₂ : ℝ} {τ γ : ℕ} (hN : 0 < N) (hL : 0 < L)
    (hμ : 0 < μ) (hσ : 0 < σsq) (hB : 0 < B) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) : 0 < deltaQ2Repaired N L μ σsq B q₁ q₂ τ γ := by
  rw [deltaQ2Repaired_def]; have hc := tau_mul_gamma_sub_sum_pos hreg
  have : (0 : ℝ) < N := Nat.cast_pos.2 hN; positivity

/-- Nonnegativity of repaired `Δ_rep^{local-comp}` in the sharp regime. -/
theorem deltaLocalCompRepaired_nonneg {L μ σsq B : ℝ} {τ γ : ℕ} (hμ : 0 ≤ μ) (hσ : 0 ≤ σsq)
    (hB : 0 ≤ B) (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    0 ≤ deltaLocalCompRepaired L μ σsq B τ γ := by
  rw [deltaLocalCompRepaired_def]; obtain ⟨hτ, hγ⟩ := ge_two_of_reg hreg
  have hc := (localComp_coeff_pos hτ hγ).le; positivity
/-- Strict positivity of repaired `Δ_rep^{local-comp}` in the sharp regime. -/
theorem deltaLocalCompRepaired_pos {L μ σsq B : ℝ} {τ γ : ℕ} (hL : 0 < L) (hμ : 0 < μ)
    (hσ : 0 < σsq) (hB : 0 < B) (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    0 < deltaLocalCompRepaired L μ σsq B τ γ := by
  rw [deltaLocalCompRepaired_def]; obtain ⟨hτ, hγ⟩ := ge_two_of_reg hreg
  have hc := localComp_coeff_pos hτ hγ; positivity

/-- Nonnegativity of repaired `Δ_rep^{het}` in the sharp regime. -/
theorem deltaHetRepaired_nonneg {μ Gsq : ℝ} {τ γ : ℕ} (hμ : 0 ≤ μ) (hG : 0 ≤ Gsq)
    (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) : 0 ≤ deltaHetRepaired μ Gsq τ γ := by
  rw [deltaHetRepaired_def]; have hc := (tau_mul_gamma_sub_sum_pos hreg).le; positivity
/-- Strict positivity of repaired `Δ_rep^{het}` in the sharp regime. -/
theorem deltaHetRepaired_pos {μ Gsq : ℝ} {τ γ : ℕ} (hμ : 0 < μ) (hG : 0 < Gsq)
    (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) : 0 < deltaHetRepaired μ Gsq τ γ := by
  rw [deltaHetRepaired_def]; have hc := tau_mul_gamma_sub_sum_pos hreg; positivity

/-- Nonnegativity of repaired `Δ_rep = ē_rep - e_rep` in the sharp regime. -/
theorem errorIncreaseRepaired_nonneg {C N : ℕ} {L μ σsq B q₁ q₂ Gsq : ℝ} {τ γ : ℕ} (hL : 0 ≤ L)
    (hμ : 0 ≤ μ) (hσ : 0 ≤ σsq) (hB : 0 ≤ B) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hG : 0 ≤ Gsq)
    (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    0 ≤ errorIncreaseRepaired C N L μ σsq B q₁ q₂ Gsq τ γ := by
  rw [errorIncreaseRepaired_eq_sum_parts]; exact add_nonneg (add_nonneg (add_nonneg
    (deltaQ1Repaired_nonneg hμ hσ hB hq₁ hreg) (deltaQ2Repaired_nonneg hL hσ hB hq₁ hq₂ hreg))
    (deltaLocalCompRepaired_nonneg hμ hσ hB hreg)) (deltaHetRepaired_nonneg hμ hG hreg)
/-- Strict positivity of repaired `Δ_rep` from positive variance noise in the sharp regime. -/
theorem errorIncreaseRepaired_pos {C N : ℕ} {L μ σsq B q₁ q₂ Gsq : ℝ} {τ γ : ℕ} (hL : 0 < L)
    (hμ : 0 < μ) (hσ : 0 < σsq) (hB : 0 < B) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hG : 0 ≤ Gsq)
    (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    0 < errorIncreaseRepaired C N L μ σsq B q₁ q₂ Gsq τ γ := by
  rw [errorIncreaseRepaired_eq_sum_parts]; exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
    (add_nonneg (deltaQ1Repaired_nonneg hμ.le hσ.le hB.le hq₁ hreg)
      (deltaQ2Repaired_nonneg hL.le hσ.le hB.le hq₁ hq₂ hreg))
    (deltaLocalCompRepaired_pos hL hμ hσ hB hreg)) (deltaHetRepaired_nonneg hμ.le hG hreg)
/-- Strict positivity of repaired `Δ_rep` from positive data heterogeneity `G^2 > 0`. -/
theorem errorIncreaseRepaired_pos_of_het {C N : ℕ} {L μ σsq B q₁ q₂ Gsq : ℝ} {τ γ : ℕ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hσ : 0 ≤ σsq) (hB : 0 ≤ B) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hG : 0 < Gsq) (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    0 < errorIncreaseRepaired C N L μ σsq B q₁ q₂ Gsq τ γ := by
  rw [errorIncreaseRepaired_eq_sum_parts]; exact add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg
    (deltaQ1Repaired_nonneg hμ.le hσ hB hq₁ hreg) (deltaQ2Repaired_nonneg hL hσ hB hq₁ hq₂ hreg))
    (deltaLocalCompRepaired_nonneg hμ.le hσ hB hreg)) (deltaHetRepaired_pos hμ hG hreg)

/-- Repaired steady-state error ordering `e_rep ≤ ē_rep` in the sharp regime. -/
theorem qhetFedErrorRepaired_le_hierLocalErrorRepaired {C N : ℕ} {L μ σsq B q₁ q₂ Gsq : ℝ}
    {τ γ : ℕ} (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hσ : 0 ≤ σsq) (hB : 0 ≤ B) (hq₁ : 0 ≤ q₁)
    (hq₂ : 0 ≤ q₂) (hG : 0 ≤ Gsq) (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ ≤
      hierLocalErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ :=
  sub_nonneg.mp (errorIncreaseRepaired_nonneg hL hμ hσ hB hq₁ hq₂ hG hreg)
/-- Strict repaired steady-state error ordering `e_rep < ē_rep` in the sharp regime. -/
theorem qhetFedErrorRepaired_lt_hierLocalErrorRepaired {C N : ℕ} {L μ σsq B q₁ q₂ Gsq : ℝ}
    {τ γ : ℕ} (hL : 0 < L) (hμ : 0 < μ) (hσ : 0 < σsq) (hB : 0 < B) (hq₁ : 0 ≤ q₁)
    (hq₂ : 0 ≤ q₂) (hG : 0 ≤ Gsq) (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ <
      hierLocalErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ :=
  sub_pos.mp (errorIncreaseRepaired_pos hL hμ hσ hB hq₁ hq₂ hG hreg)

end Positivity

/-! ### Remark 5: Convergence speed comparison -/
section Remark5Contraction

/-- Remark 5: `Hier-Local-QSGD` has a strictly smaller contraction factor in the sharp regime. -/
theorem hierLocal_contraction_lt_qhetFed {μ δ : ℝ} {τ γ : ℕ} (hμ : 0 < μ) (hδ : 0 < δ)
    (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ < 1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ := by
  have hsum : (τ : ℝ) + γ < τ * γ := by linarith [tau_mul_gamma_sub_sum_pos hreg]
  linarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsum hμ) hδ]

/-- Remark 5 (weak): for `2 ≤ τ, γ`, `Hier-Local-QSGD`'s contraction factor is `≤` `QHetFed`'s. -/
theorem hierLocal_contraction_le_qhetFed {μ δ : ℝ} {τ γ : ℕ} (hμ : 0 ≤ μ) (hδ : 0 ≤ δ)
    (hτ : 2 ≤ τ) (hγ : 2 ≤ γ) :
    1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ ≤ 1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ := by
  have hτ' : (2 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hγ' : (2 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hsum : (τ : ℝ) + γ ≤ τ * γ := by nlinarith
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hμ) hδ]

/-- Remark 5 (boundary tie at `τ = 2, γ = 2`): both contraction factors coincide. -/
theorem hierLocal_contraction_eq_qhetFed_two_two (μ δ : ℝ) :
    1 - μ * (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) * δ =
      1 - μ * (((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * δ := by push_cast; ring

/-- Remark 5 (`τ = 1` or `γ = 1`): `QHetFed` has a strictly smaller contraction factor. -/
theorem qhetFed_contraction_lt_hierLocal_of_one {μ δ : ℝ} {τ γ : ℕ} (hμ : 0 < μ) (hδ : 0 < δ)
    (h : (τ = 1 ∧ 2 ≤ γ) ∨ (γ = 1 ∧ 2 ≤ τ)) :
    1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ < 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ := by
  have hsum : (τ : ℝ) * γ < τ + γ := by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  linarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsum hμ) hδ]

end Remark5Contraction

/-! ### Remark 6: Monotonicity of error increase -/
section Remark6Monotonicity

private lemma tau_mul_gamma_sub_sum_mono {τ₁ τ₂ γ₁ γ₂ : ℕ} (hτ₁ : 1 ≤ τ₁) (hγ₁ : 1 ≤ γ₁)
    (hτ : τ₁ ≤ τ₂) (hγ : γ₁ ≤ γ₂) :
    (τ₁ : ℝ) * (γ₁ : ℝ) - (τ₁ : ℝ) - (γ₁ : ℝ) ≤ (τ₂ : ℝ) * (γ₂ : ℝ) - (τ₂ : ℝ) - (γ₂ : ℝ) := by
  rw [show (τ₁ : ℝ) * γ₁ - τ₁ - γ₁ = ((τ₁ : ℝ) - 1) * (γ₁ - 1) - 1 by ring,
    show (τ₂ : ℝ) * γ₂ - τ₂ - γ₂ = ((τ₂ : ℝ) - 1) * (γ₂ - 1) - 1 by ring]
  have hτ₁' : (1 : ℝ) ≤ τ₁ := Nat.one_le_cast.2 hτ₁
  have hγ₁' : (1 : ℝ) ≤ γ₁ := Nat.one_le_cast.2 hγ₁
  have hτ₂' : (τ₁ : ℝ) ≤ τ₂ := Nat.cast_le.2 hτ; have hγ₂' : (γ₁ : ℝ) ≤ γ₂ := Nat.cast_le.2 hγ
  linarith [mul_le_mul (show (τ₁ : ℝ) - 1 ≤ τ₂ - 1 by linarith)
    (show (γ₁ : ℝ) - 1 ≤ γ₂ - 1 by linarith) (by linarith) (by linarith)]

private lemma q1_coeff_repaired_mono {τ₁ τ₂ γ₁ γ₂ : ℕ} (hτ₁ : 2 ≤ τ₁) (hγ₁ : 2 ≤ γ₁)
    (hτ : τ₁ ≤ τ₂) (hγ : γ₁ ≤ γ₂) :
    ((γ₁ : ℝ) ^ 2 - 1) * (τ₁ : ℝ) * ((τ₁ : ℝ) - 1) - 2 * (τ₁ : ℝ) * (γ₁ : ℝ) ≤
      ((γ₂ : ℝ) ^ 2 - 1) * (τ₂ : ℝ) * ((τ₂ : ℝ) - 1) - 2 * (τ₂ : ℝ) * (γ₂ : ℝ) := by
  have hτ₁' : (2 : ℝ) ≤ τ₁ := (by exact_mod_cast hτ₁)
  have hγ₁' : (2 : ℝ) ≤ γ₁ := (by exact_mod_cast hγ₁)
  have hτ₂' : (τ₁ : ℝ) ≤ τ₂ := Nat.cast_le.2 hτ; have hγ₂' : (γ₁ : ℝ) ≤ γ₂ := Nat.cast_le.2 hγ
  have hm := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ τ₂ + τ₁ - 1 by linarith)
    (by nlinarith : (0 : ℝ) ≤ γ₁ ^ 2 - 1)
  have hpos : 0 ≤ ((γ₁ : ℝ) ^ 2 - 1) * ((τ₂ : ℝ) + τ₁ - 1) - 2 * γ₁ := by
    nlinarith [sq_nonneg ((γ₁ : ℝ) - 2)]
  have htau : ((γ₁ : ℝ) ^ 2 - 1) * τ₁ * (τ₁ - 1) - 2 * τ₁ * γ₁ ≤
      ((γ₁ : ℝ) ^ 2 - 1) * τ₂ * (τ₂ - 1) - 2 * τ₂ * γ₁ := sub_nonneg.mp (by
    rw [show (((γ₁ : ℝ) ^ 2 - 1) * τ₂ * (τ₂ - 1) - 2 * τ₂ * γ₁) -
        (((γ₁ : ℝ) ^ 2 - 1) * τ₁ * (τ₁ - 1) - 2 * τ₁ * γ₁) =
        ((τ₂ : ℝ) - τ₁) * (((γ₁ : ℝ) ^ 2 - 1) * ((τ₂ : ℝ) + τ₁ - 1) - 2 * γ₁) by ring]
    exact mul_nonneg (by linarith) hpos)
  have hgam : ((γ₁ : ℝ) ^ 2 - 1) * τ₂ * (τ₂ - 1) - 2 * τ₂ * γ₁ ≤
      ((γ₂ : ℝ) ^ 2 - 1) * τ₂ * (τ₂ - 1) - 2 * τ₂ * γ₂ := sub_nonneg.mp (by
    rw [show (((γ₂ : ℝ) ^ 2 - 1) * τ₂ * (τ₂ - 1) - 2 * τ₂ * γ₂) -
        (((γ₁ : ℝ) ^ 2 - 1) * τ₂ * (τ₂ - 1) - 2 * τ₂ * γ₁) =
        ((γ₂ : ℝ) - γ₁) * τ₂ * (((τ₂ : ℝ) - 1) * ((γ₂ : ℝ) + γ₁) - 2) by ring]
    exact mul_nonneg (by nlinarith) (by nlinarith))
  exact htau.trans hgam

private lemma localComp_coeff_mono {τ₁ τ₂ γ₁ γ₂ : ℕ} (hτ₁ : 1 ≤ τ₁) (hγ₁ : 1 ≤ γ₁)
    (hτ : τ₁ ≤ τ₂) (hγ : γ₁ ≤ γ₂) :
    ((τ₁ : ℝ) - 1) * (γ₁ : ℝ) * ((γ₁ : ℝ) - 1) ≤ ((τ₂ : ℝ) - 1) * (γ₂ : ℝ) * ((γ₂ : ℝ) - 1) := by
  have hτ₁' : (1 : ℝ) ≤ τ₁ := Nat.one_le_cast.2 hτ₁
  have hγ₁' : (1 : ℝ) ≤ γ₁ := Nat.one_le_cast.2 hγ₁
  have hτ₂' : (τ₁ : ℝ) ≤ τ₂ := Nat.cast_le.2 hτ; have hγ₂' : (γ₁ : ℝ) ≤ γ₂ := Nat.cast_le.2 hγ
  exact mul_le_mul (mul_le_mul (by linarith) hγ₂' (Nat.cast_nonneg _) (by linarith))
    (by linarith) (by linarith) (mul_nonneg (by linarith) (Nat.cast_nonneg _))

/-- Remark 6 (variance-ratio, printed): `errorIncreasePrinted` is monotone on the sharp regime. -/
theorem errorIncreasePrinted_mono_ratio
    {C₁ C₂ N : ℕ} {L μ σsq₁ B₁ σsq₂ B₂ q₁ q₁' q₂ q₂' G₁ G₂ : ℝ} {τ₁ τ₂ γ₁ γ₂ : ℕ}
    (hC : C₁ ≤ C₂) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hvar₀ : 0 ≤ σsq₁ / B₁)
    (hvar : σsq₁ / B₁ ≤ σsq₂ / B₂) (hq₁₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ q₁') (hq₂₀ : 0 ≤ q₂)
    (hq₂ : q₂ ≤ q₂') (hG₀ : 0 ≤ G₁) (hG : G₁ ≤ G₂) (hτ : τ₁ ≤ τ₂) (hγ : γ₁ ≤ γ₂)
    (hreg : (3 ≤ τ₁ ∧ 2 ≤ γ₁) ∨ (2 ≤ τ₁ ∧ 3 ≤ γ₁)) :
    errorIncreasePrinted C₁ N L μ σsq₁ B₁ q₁ q₂ G₁ τ₁ γ₁ ≤
      errorIncreasePrinted C₂ N L μ σsq₂ B₂ q₁' q₂' G₂ τ₂ γ₂ := by
  rw [errorIncreasePrinted_eq_sum_parts, errorIncreasePrinted_eq_sum_parts]
  obtain ⟨hτ₁, hγ₁⟩ := ge_two_of_reg hreg
  have hC' : (C₁ : ℝ) ≤ C₂ := Nat.cast_le.2 hC; have hvar₂ := hvar₀.trans hvar
  have hq₁' := hq₁₀.trans hq₁; have hq₂' := hq₂₀.trans hq₂; have hG₂ := hG₀.trans hG
  have h1c_nn := (q1_coeff_printed_pos hreg).le; have h2c_nn := (tau_mul_gamma_sub_sum_pos hreg).le
  have h1c_le : ((γ₁ : ℝ) ^ 2 - 1) * τ₁ * (τ₁ - 1) / 2 - τ₁ * γ₁ ≤
      ((γ₂ : ℝ) ^ 2 - 1) * τ₂ * (τ₂ - 1) / 2 - τ₂ * γ₂ := by
    linarith [q1_coeff_repaired_mono hτ₁ hγ₁ hτ hγ]
  have h2c_le := tau_mul_gamma_sub_sum_mono (by omega) (by omega) hτ hγ
  have h3c_nn := div_nonneg (localComp_coeff_pos hτ₁ hγ₁).le zero_le_two
  have h3c_le := div_le_div_of_nonneg_right (localComp_coeff_mono (by omega) (by omega) hτ hγ)
    zero_le_two
  exact add_le_add (add_le_add (add_le_add (by rw [deltaQ1Printed_def, deltaQ1Printed_def]; gcongr)
    (by rw [deltaQ2Printed_def, deltaQ2Printed_def]; gcongr))
    (by rw [deltaLocalCompPrinted_def, deltaLocalCompPrinted_def]; gcongr))
    (by rw [deltaHetPrinted_def, deltaHetPrinted_def]; gcongr)
/-- Remark 6 (printed): `errorIncreasePrinted` is monotone in `C, σ^2, q₁, q₂, G^2, τ, γ`. -/
theorem errorIncreasePrinted_mono
    {C₁ C₂ N : ℕ} {L μ σsq₁ σsq₂ B q₁ q₁' q₂ q₂' G₁ G₂ : ℝ} {τ₁ τ₂ γ₁ γ₂ : ℕ}
    (hC : C₁ ≤ C₂) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hσ₀ : 0 ≤ σsq₁) (hσ : σsq₁ ≤ σsq₂) (hB : 0 ≤ B)
    (hq₁₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ q₁') (hq₂₀ : 0 ≤ q₂) (hq₂ : q₂ ≤ q₂') (hG₀ : 0 ≤ G₁)
    (hG : G₁ ≤ G₂) (hτ : τ₁ ≤ τ₂) (hγ : γ₁ ≤ γ₂) (hreg : (3 ≤ τ₁ ∧ 2 ≤ γ₁) ∨ (2 ≤ τ₁ ∧ 3 ≤ γ₁)) :
    errorIncreasePrinted C₁ N L μ σsq₁ B q₁ q₂ G₁ τ₁ γ₁ ≤
      errorIncreasePrinted C₂ N L μ σsq₂ B q₁' q₂' G₂ τ₂ γ₂ :=
  errorIncreasePrinted_mono_ratio hC hL hμ (div_nonneg hσ₀ hB)
    (div_le_div_of_nonneg_right hσ hB) hq₁₀ hq₁ hq₂₀ hq₂ hG₀ hG hτ hγ hreg

/-- Remark 6 (variance-ratio, repaired): `errorIncreaseRepaired` is monotone on the sharp regime. -/
theorem errorIncreaseRepaired_mono_ratio
    {C₁ C₂ N : ℕ} {L μ σsq₁ B₁ σsq₂ B₂ q₁ q₁' q₂ q₂' G₁ G₂ : ℝ} {τ₁ τ₂ γ₁ γ₂ : ℕ}
    (hC : C₁ ≤ C₂) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hvar₀ : 0 ≤ σsq₁ / B₁)
    (hvar : σsq₁ / B₁ ≤ σsq₂ / B₂) (hq₁₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ q₁') (hq₂₀ : 0 ≤ q₂)
    (hq₂ : q₂ ≤ q₂') (hG₀ : 0 ≤ G₁) (hG : G₁ ≤ G₂) (hτ : τ₁ ≤ τ₂) (hγ : γ₁ ≤ γ₂)
    (hreg : (3 ≤ τ₁ ∧ 2 ≤ γ₁) ∨ (2 ≤ τ₁ ∧ 3 ≤ γ₁)) :
    errorIncreaseRepaired C₁ N L μ σsq₁ B₁ q₁ q₂ G₁ τ₁ γ₁ ≤
      errorIncreaseRepaired C₂ N L μ σsq₂ B₂ q₁' q₂' G₂ τ₂ γ₂ := by
  rw [errorIncreaseRepaired_eq_sum_parts, errorIncreaseRepaired_eq_sum_parts]
  obtain ⟨hτ₁, hγ₁⟩ := ge_two_of_reg hreg
  have hC' : (C₁ : ℝ) ≤ C₂ := Nat.cast_le.2 hC; have hvar₂ := hvar₀.trans hvar
  have hq₁' := hq₁₀.trans hq₁; have hq₂' := hq₂₀.trans hq₂; have hG₂ := hG₀.trans hG
  have hτ₁' : (1 : ℝ) ≤ τ₁ := Nat.one_le_cast.2 (by omega)
  have hτ₂' : (τ₁ : ℝ) ≤ τ₂ := Nat.cast_le.2 hτ; have hγ₂' : (γ₁ : ℝ) ≤ γ₂ := Nat.cast_le.2 hγ
  have hτ₁0 := sub_nonneg.2 hτ₁'; have hτ₂0 := sub_nonneg.2 (hτ₁'.trans hτ₂')
  have h1c_nn : 0 ≤ ((γ₁ : ℝ) ^ 2 - 1) * τ₁ * (τ₁ - 1) - 2 * τ₁ * γ₁ := by
    linarith [four_le_q1_coeff_repaired hreg]
  have h1c_le := q1_coeff_repaired_mono hτ₁ hγ₁ hτ hγ
  have h2c_nn := (tau_mul_gamma_sub_sum_pos hreg).le
  have h3c_nn := (localComp_coeff_pos hτ₁ hγ₁).le
  have h2c_le := tau_mul_gamma_sub_sum_mono (by omega) (by omega) hτ hγ
  have h3c_le := localComp_coeff_mono (by omega) (by omega) hτ hγ
  exact add_le_add (add_le_add (add_le_add
    (by rw [deltaQ1Repaired_def, deltaQ1Repaired_def]; gcongr)
    (by rw [deltaQ2Repaired_def, deltaQ2Repaired_def]; gcongr))
    (by rw [deltaLocalCompRepaired_def, deltaLocalCompRepaired_def]; gcongr))
    (by rw [deltaHetRepaired_def, deltaHetRepaired_def]; gcongr)
/-- Remark 6 (repaired): `errorIncreaseRepaired` is monotone in `C, σ^2, q₁, q₂, G^2, τ, γ`. -/
theorem errorIncreaseRepaired_mono
    {C₁ C₂ N : ℕ} {L μ σsq₁ σsq₂ B q₁ q₁' q₂ q₂' G₁ G₂ : ℝ} {τ₁ τ₂ γ₁ γ₂ : ℕ}
    (hC : C₁ ≤ C₂) (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hσ₀ : 0 ≤ σsq₁) (hσ : σsq₁ ≤ σsq₂) (hB : 0 ≤ B)
    (hq₁₀ : 0 ≤ q₁) (hq₁ : q₁ ≤ q₁') (hq₂₀ : 0 ≤ q₂) (hq₂ : q₂ ≤ q₂') (hG₀ : 0 ≤ G₁)
    (hG : G₁ ≤ G₂) (hτ : τ₁ ≤ τ₂) (hγ : γ₁ ≤ γ₂) (hreg : (3 ≤ τ₁ ∧ 2 ≤ γ₁) ∨ (2 ≤ τ₁ ∧ 3 ≤ γ₁)) :
    errorIncreaseRepaired C₁ N L μ σsq₁ B q₁ q₂ G₁ τ₁ γ₁ ≤
      errorIncreaseRepaired C₂ N L μ σsq₂ B q₁' q₂' G₂ τ₂ γ₂ :=
  errorIncreaseRepaired_mono_ratio hC hL hμ (div_nonneg hσ₀ hB)
    (div_le_div_of_nonneg_right hσ hB) hq₁₀ hq₁ hq₂₀ hq₂ hG₀ hG hτ hγ hreg

end Remark6Monotonicity

/-! ### Remark 7: `Hier-Local-QSGD` outperforms `QHetFed` in i.i.d. / low-noise regimes -/
section Remark7Outperformance

private lemma contraction_lt_one_of_reg {μ δ : ℝ} {τ γ : ℕ} (hμ : 0 < μ) (hδ : 0 < δ)
    (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) : 1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ < 1 := by
  obtain ⟨hτ, hγ⟩ := ge_two_of_reg hreg
  have hτ' : (2 : ℝ) ≤ τ := (by exact_mod_cast hτ)
  have hγ' : (2 : ℝ) ≤ γ := (by exact_mod_cast hγ)
  linarith [show 0 < μ * ((τ : ℝ) + γ) * δ by positivity]

private lemma geom_factor_nonneg {c : ℝ} (hc_nn : 0 ≤ c) (hc_lt : c < 1) (T : ℕ) :
    0 ≤ (1 - c ^ T) / (1 - c) := by
  rw [← sum_range_pow_eq_div hc_lt T]; exact Finset.sum_nonneg fun t _ ↦ pow_nonneg hc_nn t

/-- Remark 7 (noiseless, repaired): `Hier-Local-QSGD` has smaller `T`-round gap bound. -/
theorem hierLocal_gap_lt_qhetFed_noiseless {C N : ℕ} {L μ δ B q₁ q₂ initGap : ℝ} {τ γ T : ℕ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hcBar_nn : 0 ≤ 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ)
    (hT : 0 < T) (hinit : 0 < initGap) (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    let cBar := 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ; let c := 1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ
    cBar ^ T * initGap + ((1 - cBar ^ T) / (1 - cBar)) *
        hierLocalErrorRepaired C N L μ 0 B q₁ q₂ 0 τ γ <
      c ^ T * initGap + ((1 - c ^ T) / (1 - c)) * qhetFedErrorRepaired C N L μ 0 B q₁ q₂ 0 τ γ := by
  intro cBar c
  simp only [hierLocalErrorRepaired_def, qhetFedErrorRepaired_def, zero_div, mul_zero, zero_mul,
    add_zero]
  exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hierLocal_contraction_lt_qhetFed hμ hδ hreg)
    hcBar_nn hT.ne') hinit
/-- Remark 7 (noiseless, printed): `Hier-Local-QSGD` has smaller printed `T`-round gap bound. -/
theorem hierLocal_gap_lt_qhetFed_printed_noiseless
    {C N : ℕ} {L μ δ B q₁ q₂ initGap : ℝ} {τ γ T : ℕ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hcBar_nn : 0 ≤ 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ)
    (hT : 0 < T) (hinit : 0 < initGap) (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    let cBar := 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ; let c := 1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ
    cBar ^ T * initGap + ((1 - cBar ^ T) / (1 - cBar)) *
        hierLocalErrorPrinted C N L μ 0 B q₁ q₂ 0 τ γ <
      c ^ T * initGap + ((1 - c ^ T) / (1 - c)) * qhetFedErrorPrinted C N L μ 0 B q₁ q₂ 0 τ γ := by
  intro cBar c
  simp only [hierLocalErrorPrinted_def, qhetFedErrorPrinted_def, zero_div, mul_zero, zero_mul,
    add_zero]
  exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hierLocal_contraction_lt_qhetFed hμ hδ hreg)
    hcBar_nn hT.ne') hinit

private lemma hierLocal_gap_lt_init_low_noise
    {C N : ℕ} {L μ δ B q₁ q₂ initGap : ℝ} {τ γ T : ℕ} (hL : 0 ≤ L) (hμ : 0 < μ) (hδ : 0 < δ)
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hcBar_nn : 0 ≤ 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ) (hT : 0 < T)
    (hinit : 0 < initGap) (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σsq Gsq : ℝ, 0 ≤ σsq → 0 ≤ Gsq → σsq / B < ε → Gsq < ε →
      let cBar := 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ; let c := 1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ
      cBar ^ T * initGap + ((1 - cBar ^ T) / (1 - cBar)) *
          hierLocalErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ < c ^ T * initGap := by
  let cBar : ℝ := 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ; let c : ℝ := 1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ
  have hBar_lt_c := hierLocal_contraction_lt_qhetFed hμ hδ hreg
  have hgap_pos := mul_pos (sub_pos.mpr (pow_lt_pow_left₀ hBar_lt_c hcBar_nn hT.ne')) hinit
  let geomBar : ℝ := (1 - cBar ^ T) / (1 - cBar)
  have hgeomBar_nn := geom_factor_nonneg hcBar_nn
    (hBar_lt_c.trans (contraction_lt_one_of_reg hμ hδ hreg)) T
  let A₁ : ℝ := L * μ ^ 2 * ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + 2 * q₁) * (γ : ℝ) ^ 2 * (τ : ℝ) *
    ((τ : ℝ) - 1) + L * μ * (τ : ℝ) * (γ : ℝ) * ((γ : ℝ) - 1) +
    (1 / (N : ℝ)) * (τ : ℝ) * (γ : ℝ) * (1 + q₂) * (1 + 2 * q₁))
  let A₂ : ℝ := μ * ((τ : ℝ) * (γ : ℝ))
  have hA₁_nn : 0 ≤ A₁ := by
    dsimp only [A₁]; have := nat_mul_sub_one_nonneg τ; have := nat_mul_sub_one_nonneg γ
    rw [mul_assoc ((L * μ / (N : ℝ)) * (C : ℝ) * (1 + 2 * q₁) * (γ : ℝ) ^ 2),
      mul_assoc (L * μ * (τ : ℝ))]; positivity
  have hA₂_nn : 0 ≤ A₂ := mul_nonneg hμ.le (by positivity)
  let M : ℝ := geomBar * (A₁ + A₂) + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  refine ⟨((c ^ T - cBar ^ T) * initGap) / M, div_pos hgap_pos hM_pos, fun σsq Gsq _ _ hσB hGε ↦ ?_⟩
  intro _ _; change cBar ^ T * initGap +
    geomBar * hierLocalErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ < c ^ T * initGap
  rw [show hierLocalErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ = A₁ * (σsq / B) + A₂ * Gsq by
    rw [hierLocalErrorRepaired_def]; dsimp only [A₁, A₂]; ring]
  have h1 : A₁ * (σsq / B) + A₂ * Gsq ≤ (A₁ + A₂) * (((c ^ T - cBar ^ T) * initGap) / M) := by
    linarith [mul_le_mul_of_nonneg_left hσB.le hA₁_nn, mul_le_mul_of_nonneg_left hGε.le hA₂_nn]
  have hlt := mul_lt_mul_of_pos_right (show geomBar * (A₁ + A₂) < M by dsimp only [M]; linarith)
    (div_pos hgap_pos hM_pos)
  rw [mul_div_cancel₀ _ hM_pos.ne', mul_assoc geomBar] at hlt
  linarith [mul_le_mul_of_nonneg_left h1 hgeomBar_nn]

/-- Remark 7 (low-noise, repaired): `Hier-Local-QSGD` beats `QHetFed` for `σ^2/B, G^2 < ε`. -/
theorem hierLocal_gap_lt_qhetFed_low_noise
    {C N : ℕ} {L μ δ B q₁ q₂ initGap : ℝ} {τ γ T : ℕ} (hL : 0 ≤ L) (hμ : 0 < μ) (hδ : 0 < δ)
    (hB : 0 ≤ B) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hcBar_nn : 0 ≤ 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ)
    (hT : 0 < T) (hinit : 0 < initGap) (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σsq Gsq : ℝ, 0 ≤ σsq → 0 ≤ Gsq → σsq / B < ε → Gsq < ε →
      let cBar := 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ; let c := 1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ
      cBar ^ T * initGap + ((1 - cBar ^ T) / (1 - cBar)) *
          hierLocalErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ <
        c ^ T * initGap +
          ((1 - c ^ T) / (1 - c)) * qhetFedErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ := by
  obtain ⟨ε, hε, hlt⟩ := hierLocal_gap_lt_init_low_noise (C := C) (N := N) (B := B)
    hL hμ hδ hq₁ hq₂ hcBar_nn hT hinit hreg
  refine ⟨ε, hε, fun σsq Gsq hσ hG hσB hGε ↦ ?_⟩; intro cBar c
  have hgeom_nn := geom_factor_nonneg
    (hcBar_nn.trans (hierLocal_contraction_lt_qhetFed hμ hδ hreg).le)
    (contraction_lt_one_of_reg hμ hδ hreg) T
  exact (hlt σsq Gsq hσ hG hσB hGε).trans_le (le_add_of_nonneg_right
    (mul_nonneg hgeom_nn (qhetFedErrorRepaired_nonneg hL hμ.le hσ hB hq₁ hq₂ hG τ γ)))
/-- Remark 7 (low-noise, printed): `Hier-Local-QSGD` beats `QHetFed` for `σ^2/B, G^2 < ε`. -/
theorem hierLocal_gap_lt_qhetFed_printed_low_noise
    {C N : ℕ} {L μ δ B q₁ q₂ initGap : ℝ} {τ γ T : ℕ} (hL : 0 ≤ L) (hμ : 0 < μ) (hδ : 0 < δ)
    (hB : 0 ≤ B) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hcBar_nn : 0 ≤ 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ)
    (hT : 0 < T) (hinit : 0 < initGap) (hreg : (3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σsq Gsq : ℝ, 0 ≤ σsq → 0 ≤ Gsq → σsq / B < ε → Gsq < ε →
      let cBar := 1 - μ * ((τ : ℝ) * (γ : ℝ)) * δ; let c := 1 - μ * ((τ : ℝ) + (γ : ℝ)) * δ
      cBar ^ T * initGap + ((1 - cBar ^ T) / (1 - cBar)) *
          hierLocalErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ <
        c ^ T * initGap +
          ((1 - c ^ T) / (1 - c)) * qhetFedErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ := by
  obtain ⟨ε, hε, hlt⟩ := hierLocal_gap_lt_init_low_noise (C := C) (N := N) (B := B)
    hL hμ hδ hq₁ hq₂ hcBar_nn hT hinit hreg
  refine ⟨ε, hε, fun σsq Gsq hσ hG hσB hGε ↦ ?_⟩; intro cBar c
  have hBar_lt_c := hierLocal_contraction_lt_qhetFed hμ hδ hreg
  have hc_lt_one := contraction_lt_one_of_reg hμ hδ hreg
  have hgeomBar_nn := geom_factor_nonneg hcBar_nn (hBar_lt_c.trans hc_lt_one) T
  have hgeom_nn := geom_factor_nonneg (hcBar_nn.trans hBar_lt_c.le) hc_lt_one T
  have hleft : cBar ^ T * initGap + ((1 - cBar ^ T) / (1 - cBar)) *
        hierLocalErrorPrinted C N L μ σsq B q₁ q₂ Gsq τ γ ≤ cBar ^ T * initGap +
      ((1 - cBar ^ T) / (1 - cBar)) * hierLocalErrorRepaired C N L μ σsq B q₁ q₂ Gsq τ γ :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hierLocalErrorPrinted_le_repaired C N hL hμ.le hσ hB hq₁ hq₂ hG τ γ) hgeomBar_nn)
  exact (hleft.trans_lt (hlt σsq Gsq hσ hG hσB hGε)).trans_le (le_add_of_nonneg_right
    (mul_nonneg hgeom_nn (qhetFedErrorPrinted_nonneg hL hμ.le hσ hB hq₁ hq₂ hG τ γ)))

end Remark7Outperformance
end Papers.arxiv_2403_01540
