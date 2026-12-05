module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Levi, "A Simple Model of Inference
   Scaling Laws", arXiv:2410.16377 (v1), https://arxiv.org/abs/2410.16377. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2410_16377.BetaScalingLaws

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Compute Scaling Laws for Repeated-Sampling Inference

This module formalizes the connection between repeated-sampling trial counts and total inference
compute (`FLOPS`) from Section 3.4 of Noam Levi, *A Simple Model of Inference Scaling Laws*
(`arXiv:2410.16377v1`), proved under standard Lean axioms.

## Main declarations

- Core definitions and `@[simp]`/`*_def` API: `totalInferenceFlops`, `normalizedInferenceCost`,
  `trialsOfCompute`, `trialsOfTargetCoverage`, `coverageOfCompute`, `inferenceLossOfCompute`,
  `discreteTrialsOfCompute`.
- Algebraic inversions and compositions: `totalInferenceFlops_eq_normalized_mul`,
  `normalizedInferenceCost_eq_div`, `trialsOfCompute_totalInferenceFlops`,
  `totalInferenceFlops_trialsOfCompute`, `trialsOfTargetCoverage_pos`,
  `trialsOfTargetCoverage_asympPassAtK`, `asympPassAtK_trialsOfTargetCoverage`,
  `coverageOfCompute_eq`, `inferenceLossOfCompute_eq`,
  `coverageOfCompute_add_inferenceLossOfCompute`, `coverageOfCompute_totalInferenceFlops`,
  `inferenceLossOfCompute_totalInferenceFlops`,
  `coverageOfCompute_totalInferenceFlops_trialsOfTargetCoverage`.
- Asymptotic compute scaling (`C → ∞`): `tendsto_trialsOfCompute_atTop`,
  `tendsto_discreteTrialsOfCompute_atTop`, `inferenceLoss_trialsOfCompute_isEquivalent`,
  `inferenceLossOfCompute_isEquivalent_rpow`, `inferenceLoss_trialsOfCompute_isEquivalent_rpow`,
  `inferenceLoss_discreteTrialsOfCompute_isEquivalent`,
  `inferenceLoss_discreteTrialsOfCompute_isEquivalent_rpow`, `tendsto_inferenceLossOfCompute_atTop`,
  `tendsto_coverageOfCompute_atTop`, `tendsto_inferenceLoss_trialsOfCompute_atTop`,
  `tendsto_betaPassAtK_trialsOfCompute_atTop`,
  `tendsto_inferenceLoss_discreteTrialsOfCompute_atTop`,
  `tendsto_betaPassAtK_discreteTrialsOfCompute_atTop`,
  `tendsto_log_inferenceLossOfCompute_div_log_atTop`,
  `tendsto_log_inferenceLoss_trialsOfCompute_div_log_atTop`.
- Compute trade-offs, contours, and monotonicity: `strictMonoOn_asympPassAtK_in_k`,
  `strictAntiOn_asympInferenceLoss_in_k`, `strictMonoOn_coverageOfCompute_in_compute`,
  `strictAntiOn_coverageOfCompute_in_flopsPerToken`,
  `strictAntiOn_coverageOfCompute_in_flopsPerToken_Ioo`,
  `strictAntiOn_coverageOfCompute_in_flopsPerToken_zero_prompt`,
  `strictAntiOn_coverageOfCompute_in_promptTokens`,
  `strictAntiOn_coverageOfCompute_in_decodeTokens`,
  `strictAntiOn_inferenceLossOfCompute_in_compute`,
  `strictMonoOn_inferenceLossOfCompute_in_flopsPerToken`,
  `strictMonoOn_inferenceLossOfCompute_in_promptTokens`,
  `strictMonoOn_inferenceLossOfCompute_in_decodeTokens`,
  `coverageOfCompute_ge_iff_totalInferenceFlops_le`,
  `log_totalInferenceFlops_contour_in_flopsPerToken`,
  `log_totalInferenceFlops_contour_in_equalTokens`.
- Concrete Llama-3-8B MATH compute witness: `llama3_8B_compute_witness`.

## Source correspondence

From `main.tex` (`arXiv:2410.16377v1`, Section 3.4, lines 435--492):

- Total inference FLOPS `C = N_p * F + N_d * F * k` and normalized cost `C / F` (lines 450--467,
  480): `totalInferenceFlops`, `normalizedInferenceCost`, `trialsOfCompute`, and inverse lemmas.
- Target-coverage trial inversion and compute coverage (`\label{eq:cost}`, lines 468--481):
  `trialsOfTargetCoverage`, `coverageOfCompute`, `trialsOfTargetCoverage_asympPassAtK`,
  `asympPassAtK_trialsOfTargetCoverage`, `coverageOfCompute_ge_iff_totalInferenceFlops_le`.
- Inference loss `C ^ (-β)` power-law decay (lines 483--491): `inferenceLossOfCompute`,
  `discreteTrialsOfCompute`, `inferenceLossOfCompute_isEquivalent_rpow`,
  `inferenceLoss_trialsOfCompute_isEquivalent_rpow`,
  `inferenceLoss_discreteTrialsOfCompute_isEquivalent`,
  `tendsto_log_inferenceLoss_trialsOfCompute_div_log_atTop`.
- Figure 3 (`Figs/costs.pdf`, lines 437--447, 481): parameter trade-offs, log--log contours, and
  Llama-3-8B MATH slice comparison (`strictMonoOn_coverageOfCompute_in_compute`,
  `strictAntiOn_coverageOfCompute_in_flopsPerToken*`,
  `strictAntiOn_coverageOfCompute_in_promptTokens`,
  `strictAntiOn_coverageOfCompute_in_decodeTokens`, `log_totalInferenceFlops_contour_*`,
  `llama3_8B_compute_witness`).

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter Set Topology
open scoped Real

namespace Papers.arxiv_2410_16377

/-! ### Core Definitions and `@[simp]` API -/

/-- Total inference floating-point operations `N_p * F + N_d * F * k` for `N_p` prompt tokens,
`N_d` decoded tokens per completion, `F` FLOPS per token, and `k` inference trials. -/
noncomputable def totalInferenceFlops (N_p N_d F k : ℝ) : ℝ :=
  N_p * F + N_d * F * k

/-- Definitional unfolding of `totalInferenceFlops`. -/
theorem totalInferenceFlops_def (N_p N_d F k : ℝ) :
    totalInferenceFlops N_p N_d F k = N_p * F + N_d * F * k :=
  rfl

/-- At zero trials, total inference FLOPS reduces to the prompt-processing cost `N_p * F`. -/
@[simp]
theorem totalInferenceFlops_zero_trials (N_p N_d F : ℝ) :
    totalInferenceFlops N_p N_d F 0 = N_p * F := by
  simp [totalInferenceFlops_def]

/-- At zero FLOPS per token, total inference FLOPS vanishes. -/
@[simp]
theorem totalInferenceFlops_zero_flops (N_p N_d k : ℝ) :
    totalInferenceFlops N_p N_d 0 k = 0 := by
  simp [totalInferenceFlops_def]

/-- Normalized total inference cost `C / F = N_p + N_d * k` expressed in token units. -/
noncomputable def normalizedInferenceCost (N_p N_d k : ℝ) : ℝ :=
  N_p + N_d * k

/-- Definitional unfolding of `normalizedInferenceCost`. -/
theorem normalizedInferenceCost_def (N_p N_d k : ℝ) :
    normalizedInferenceCost N_p N_d k = N_p + N_d * k :=
  rfl

/-- At zero trials, normalized inference cost equals the prompt token count `N_p`. -/
@[simp]
theorem normalizedInferenceCost_zero_trials (N_p N_d : ℝ) :
    normalizedInferenceCost N_p N_d 0 = N_p := by
  simp [normalizedInferenceCost_def]

/-- Continuous number of inference trials `(C / F - N_p) / N_d` afforded by total inference
compute budget `C`. -/
noncomputable def trialsOfCompute (N_p N_d F C : ℝ) : ℝ :=
  (C / F - N_p) / N_d

/-- Definitional unfolding of `trialsOfCompute`. -/
theorem trialsOfCompute_def (N_p N_d F C : ℝ) :
    trialsOfCompute N_p N_d F C = (C / F - N_p) / N_d :=
  rfl

/-- With zero decoded tokens per trial, `trialsOfCompute` evaluates to `0` by totalized division.
-/
@[simp]
theorem trialsOfCompute_zero_decode (N_p F C : ℝ) :
    trialsOfCompute N_p 0 F C = 0 := by
  simp [trialsOfCompute_def]

/-- When total compute `C = N_p * F` equals the prompt-processing cost and `F ≠ 0`, zero trials
are afforded. -/
@[simp]
theorem trialsOfCompute_prompt_only (N_p N_d F : ℝ) (hF : F ≠ 0) :
    trialsOfCompute N_p N_d F (N_p * F) = 0 := by
  rw [trialsOfCompute_def, mul_div_cancel_right₀ _ hF, sub_self, zero_div]

/-- Asymptotic number of trials
`(((A - target) * ProbabilityTheory.beta α β) / (A * Real.Gamma β)) ^ (-(1 / β))` required to
reach coverage `target < A`. -/
noncomputable def trialsOfTargetCoverage (A α β target : ℝ) : ℝ :=
  (((A - target) * ProbabilityTheory.beta α β) / (A * Real.Gamma β)) ^ (-(1 / β))

/-- Definitional unfolding of `trialsOfTargetCoverage`. -/
theorem trialsOfTargetCoverage_def (A α β target : ℝ) :
    trialsOfTargetCoverage A α β target =
      (((A - target) * ProbabilityTheory.beta α β) / (A * Real.Gamma β)) ^ (-(1 / β)) :=
  rfl

/-- Reaching the exact asymptote `target = A` requires zero finite trials under the totalized power
convention when `β ≠ 0`. -/
@[simp]
theorem trialsOfTargetCoverage_self (A α β : ℝ) (hβ : β ≠ 0) :
    trialsOfTargetCoverage A α β A = 0 := by
  rw [trialsOfTargetCoverage_def, sub_self, zero_mul, zero_div,
    Real.zero_rpow (neg_ne_zero.mpr (one_div_ne_zero hβ))]

/-- When the ceiling `A = 0` and `β ≠ 0`, `trialsOfTargetCoverage` vanishes by totalized division.
-/
@[simp]
theorem trialsOfTargetCoverage_zero_left (α β target : ℝ) (hβ : β ≠ 0) :
    trialsOfTargetCoverage 0 α β target = 0 := by
  rw [trialsOfTargetCoverage_def, zero_mul, div_zero,
    Real.zero_rpow (neg_ne_zero.mpr (one_div_ne_zero hβ))]

/-- Asymptotic coverage `pass@k` as a function of total inference compute `C`. -/
noncomputable def coverageOfCompute (A α β N_p N_d F C : ℝ) : ℝ :=
  asympPassAtK A α β (trialsOfCompute N_p N_d F C)

/-- Definitional unfolding of `coverageOfCompute`. -/
theorem coverageOfCompute_def (A α β N_p N_d F C : ℝ) :
    coverageOfCompute A α β N_p N_d F C = asympPassAtK A α β (trialsOfCompute N_p N_d F C) :=
  rfl

/-- Zero-ceiling vanishing of `coverageOfCompute`. -/
@[simp]
theorem coverageOfCompute_zero_left (α β N_p N_d F C : ℝ) :
    coverageOfCompute 0 α β N_p N_d F C = 0 := by
  simp [coverageOfCompute_def]

/-- Asymptotic inference loss as a function of total inference compute `C`. -/
noncomputable def inferenceLossOfCompute (A α β N_p N_d F C : ℝ) : ℝ :=
  asympInferenceLoss A α β (trialsOfCompute N_p N_d F C)

/-- Definitional unfolding of `inferenceLossOfCompute`. -/
theorem inferenceLossOfCompute_def (A α β N_p N_d F C : ℝ) :
    inferenceLossOfCompute A α β N_p N_d F C =
      asympInferenceLoss A α β (trialsOfCompute N_p N_d F C) :=
  rfl

/-- Zero-ceiling vanishing of `inferenceLossOfCompute`. -/
@[simp]
theorem inferenceLossOfCompute_zero_left (α β N_p N_d F C : ℝ) :
    inferenceLossOfCompute 0 α β N_p N_d F C = 0 := by
  simp [inferenceLossOfCompute_def]

/-- Discrete integer number of inference completions `Nat.floor (trialsOfCompute N_p N_d F C)`
afforded by total inference compute budget `C`. -/
noncomputable def discreteTrialsOfCompute (N_p N_d F C : ℝ) : ℕ :=
  Nat.floor (trialsOfCompute N_p N_d F C)

/-- Definitional unfolding of `discreteTrialsOfCompute`. -/
theorem discreteTrialsOfCompute_def (N_p N_d F C : ℝ) :
    discreteTrialsOfCompute N_p N_d F C = Nat.floor (trialsOfCompute N_p N_d F C) :=
  rfl

/-- With zero decoded tokens per trial, `discreteTrialsOfCompute` evaluates to `0`. -/
@[simp]
theorem discreteTrialsOfCompute_zero_decode (N_p F C : ℝ) :
    discreteTrialsOfCompute N_p 0 F C = 0 := by
  simp [discreteTrialsOfCompute_def]

/-- When total compute `C = N_p * F` equals the prompt-processing cost and `F ≠ 0`,
`discreteTrialsOfCompute` evaluates to `0`. -/
@[simp]
theorem discreteTrialsOfCompute_prompt_only (N_p N_d F : ℝ) (hF : F ≠ 0) :
    discreteTrialsOfCompute N_p N_d F (N_p * F) = 0 := by
  simp [discreteTrialsOfCompute_def, hF]

/-! ### Exact Algebraic Inversions and Composition Identities -/

/-- Total inference FLOPS factors as normalized inference cost multiplied by `F`. -/
theorem totalInferenceFlops_eq_normalized_mul (N_p N_d F k : ℝ) :
    totalInferenceFlops N_p N_d F k = normalizedInferenceCost N_p N_d k * F := by
  rw [totalInferenceFlops_def, normalizedInferenceCost_def]
  ring

/-- Dividing total inference FLOPS by nonzero `F` recovers `normalizedInferenceCost`. -/
theorem normalizedInferenceCost_eq_div {F : ℝ} (hF : F ≠ 0) (N_p N_d k : ℝ) :
    totalInferenceFlops N_p N_d F k / F = normalizedInferenceCost N_p N_d k := by
  rw [totalInferenceFlops_eq_normalized_mul, mul_div_cancel_right₀ _ hF]

/-- Left inverse: `trialsOfCompute` recovers `k` from `totalInferenceFlops N_p N_d F k` when
`F ≠ 0` and `N_d ≠ 0`. -/
theorem trialsOfCompute_totalInferenceFlops {F N_d : ℝ} (hF : F ≠ 0) (hNd : N_d ≠ 0)
    (N_p k : ℝ) :
    trialsOfCompute N_p N_d F (totalInferenceFlops N_p N_d F k) = k := by
  rw [trialsOfCompute_def, totalInferenceFlops_def]
  field_simp
  ring

/-- Right inverse: `totalInferenceFlops` recovers `C` from `trialsOfCompute N_p N_d F C` when
`F ≠ 0` and `N_d ≠ 0`. -/
theorem totalInferenceFlops_trialsOfCompute {F N_d : ℝ} (hF : F ≠ 0) (hNd : N_d ≠ 0)
    (N_p C : ℝ) :
    totalInferenceFlops N_p N_d F (trialsOfCompute N_p N_d F C) = C := by
  rw [totalInferenceFlops_def, trialsOfCompute_def]
  field_simp
  ring

/-- Positivity of `trialsOfTargetCoverage A α β target` when `0 < A`, `0 < α`, `0 < β`, and
`target < A`. -/
theorem trialsOfTargetCoverage_pos {A α β target : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (htarget : target < A) :
    0 < trialsOfTargetCoverage A α β target := by
  rw [trialsOfTargetCoverage_def]
  have hbase : 0 < ((A - target) * ProbabilityTheory.beta α β) / (A * Real.Gamma β) :=
    div_pos (mul_pos (sub_pos.mpr htarget) (ProbabilityTheory.beta_pos hα hβ))
      (mul_pos hA (Real.Gamma_pos_of_pos hβ))
  exact Real.rpow_pos_of_pos hbase _

/-- Left inverse: `trialsOfTargetCoverage` recovers `k > 0` from `asympPassAtK A α β k` when
`0 < A`, `0 < α`, and `0 < β`. -/
theorem trialsOfTargetCoverage_asympPassAtK {A α β k : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) :
    trialsOfTargetCoverage A α β (asympPassAtK A α β k) = k := by
  rw [trialsOfTargetCoverage_def, asympPassAtK_def]
  have hB : ProbabilityTheory.beta α β ≠ 0 := (ProbabilityTheory.beta_pos hα hβ).ne'
  have hΓ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hbase :
      ((A - A * (1 - (Real.Gamma β / ProbabilityTheory.beta α β) * k ^ (-β))) *
          ProbabilityTheory.beta α β) / (A * Real.Gamma β) =
        k ^ (-β) := by
    field_simp [hA.ne', hB, hΓ]
    ring
  rw [hbase, ← Real.rpow_mul hk.le]
  have hexp : (-β) * (-(1 / β)) = 1 := by
    field_simp [hβ.ne']
  rw [hexp, Real.rpow_one]

/-- Right inverse: `asympPassAtK` evaluated at `trialsOfTargetCoverage A α β target` equals
`target` when `0 < A`, `0 < α`, `0 < β`, and `target < A`. -/
theorem asympPassAtK_trialsOfTargetCoverage {A α β target : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (htarget : target < A) :
    asympPassAtK A α β (trialsOfTargetCoverage A α β target) = target := by
  rw [asympPassAtK_def, trialsOfTargetCoverage_def]
  have hB : ProbabilityTheory.beta α β ≠ 0 := (ProbabilityTheory.beta_pos hα hβ).ne'
  have hΓ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hbase_pos : 0 < ((A - target) * ProbabilityTheory.beta α β) / (A * Real.Gamma β) :=
    div_pos (mul_pos (sub_pos.mpr htarget) (ProbabilityTheory.beta_pos hα hβ))
      (mul_pos hA (Real.Gamma_pos_of_pos hβ))
  rw [← Real.rpow_mul hbase_pos.le]
  have hexp : (-(1 / β)) * (-β) = 1 := by
    field_simp [hβ.ne']
  rw [hexp, Real.rpow_one]
  field_simp [hA.ne', hB, hΓ]
  ring

/-- Expanded formula for `coverageOfCompute A α β N_p N_d F C`. -/
theorem coverageOfCompute_eq (A α β N_p N_d F C : ℝ) :
    coverageOfCompute A α β N_p N_d F C =
      A * (1 - (Real.Gamma β / ProbabilityTheory.beta α β) * ((C / F - N_p) / N_d) ^ (-β)) := by
  rw [coverageOfCompute_def, asympPassAtK_def, trialsOfCompute_def]

/-- Expanded formula for `inferenceLossOfCompute A α β N_p N_d F C`. -/
theorem inferenceLossOfCompute_eq (A α β N_p N_d F C : ℝ) :
    inferenceLossOfCompute A α β N_p N_d F C =
      A * (Real.Gamma β / ProbabilityTheory.beta α β) * ((C / F - N_p) / N_d) ^ (-β) := by
  rw [inferenceLossOfCompute_def, asympInferenceLoss_def, trialsOfCompute_def]

/-- Conservation law `coverageOfCompute A α β N_p N_d F C + inferenceLossOfCompute A α β N_p N_d F C
= A`. -/
theorem coverageOfCompute_add_inferenceLossOfCompute (A α β N_p N_d F C : ℝ) :
    coverageOfCompute A α β N_p N_d F C + inferenceLossOfCompute A α β N_p N_d F C = A := by
  rw [coverageOfCompute_eq, inferenceLossOfCompute_eq]
  ring

/-- Composition identity: `coverageOfCompute` evaluated at `totalInferenceFlops N_p N_d F k`
equals `asympPassAtK A α β k` when `F ≠ 0` and `N_d ≠ 0`. -/
theorem coverageOfCompute_totalInferenceFlops {F N_d : ℝ} (hF : F ≠ 0) (hNd : N_d ≠ 0)
    (A α β N_p k : ℝ) :
    coverageOfCompute A α β N_p N_d F (totalInferenceFlops N_p N_d F k) = asympPassAtK A α β k := by
  rw [coverageOfCompute_def, trialsOfCompute_totalInferenceFlops hF hNd]

/-- Composition identity: `inferenceLossOfCompute` evaluated at `totalInferenceFlops N_p N_d F k`
equals `asympInferenceLoss A α β k` when `F ≠ 0` and `N_d ≠ 0`. -/
theorem inferenceLossOfCompute_totalInferenceFlops {F N_d : ℝ} (hF : F ≠ 0) (hNd : N_d ≠ 0)
    (A α β N_p k : ℝ) :
    inferenceLossOfCompute A α β N_p N_d F (totalInferenceFlops N_p N_d F k) =
      asympInferenceLoss A α β k := by
  rw [inferenceLossOfCompute_def, trialsOfCompute_totalInferenceFlops hF hNd]

/-- Achieving a target coverage `target < A`: evaluating `coverageOfCompute` at the compute
budget `totalInferenceFlops N_p N_d F (trialsOfTargetCoverage A α β target)` yields `target`
when `0 < A`, `0 < α`, `0 < β`, `F ≠ 0`, and `N_d ≠ 0`. -/
theorem coverageOfCompute_totalInferenceFlops_trialsOfTargetCoverage
    {A α β target F N_d : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (htarget : target < A)
    (hF : F ≠ 0) (hNd : N_d ≠ 0) (N_p : ℝ) :
    coverageOfCompute A α β N_p N_d F
        (totalInferenceFlops N_p N_d F (trialsOfTargetCoverage A α β target)) =
      target := by
  rw [coverageOfCompute_totalInferenceFlops hF hNd,
    asympPassAtK_trialsOfTargetCoverage hA hα hβ htarget]

/-! ### Asymptotic Compute Scaling as `C → ∞` -/

/-- As total compute `C → ∞` with `0 < F` and `0 < N_d`, `trialsOfCompute N_p N_d F C → ∞`. -/
theorem tendsto_trialsOfCompute_atTop {F N_d : ℝ} (hF : 0 < F) (hNd : 0 < N_d) (N_p : ℝ) :
    Tendsto (trialsOfCompute N_p N_d F) atTop atTop := by
  have heq : trialsOfCompute N_p N_d F = fun C : ℝ ↦ (C / F - N_p) / N_d :=
    funext (trialsOfCompute_def N_p N_d F)
  have hdiv : Tendsto (fun C : ℝ ↦ C / F) atTop atTop := tendsto_id.atTop_div_const hF
  have hsub : Tendsto (fun C : ℝ ↦ C / F - N_p) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-N_p) hdiv
  rw [heq]
  exact hsub.atTop_div_const hNd

/-- As total compute `C → ∞` with `0 < F` and `0 < N_d`, `discreteTrialsOfCompute N_p N_d F C → ∞`.
-/
theorem tendsto_discreteTrialsOfCompute_atTop {F N_d : ℝ} (hF : 0 < F) (hNd : 0 < N_d) (N_p : ℝ) :
    Tendsto (discreteTrialsOfCompute N_p N_d F) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_trialsOfCompute_atTop hF hNd N_p)

/-- Asymptotic equivalence between exact Beta `inferenceLoss` at continuous trial count
`trialsOfCompute N_p N_d F C` and `inferenceLossOfCompute A α β N_p N_d F C` as `C → ∞`. -/
theorem inferenceLoss_trialsOfCompute_isEquivalent {A α β N_d F : ℝ}
    (hA : A ≠ 0) (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hF : 0 < F) (N_p : ℝ) :
    (fun C : ℝ ↦ inferenceLoss A α β (trialsOfCompute N_p N_d F C)) ~[atTop]
      (fun C : ℝ ↦ inferenceLossOfCompute A α β N_p N_d F C) :=
  (inferenceLoss_isEquivalent_atTop hA hα hβ).comp_tendsto
    (tendsto_trialsOfCompute_atTop hF hNd N_p)

private lemma inferenceLossOfCompute_eq_prefactor_mul_rpow {A α β N_p N_d F C : ℝ}
    (hNd : 0 < N_d) (hF : 0 < F) (hC_pos : 0 < C) (hC_npf : N_p * F < C) :
    inferenceLossOfCompute A α β N_p N_d F C =
      (A * (Real.Gamma β * (N_d * F) ^ β / ProbabilityTheory.beta α β) * C ^ (-β)) *
        (1 - (N_p * F) / C) ^ (-β) := by
  rw [inferenceLossOfCompute_eq]
  have hNdF_pos : 0 < N_d * F := mul_pos hNd hF
  have htrials_eq : (C / F - N_p) / N_d = (C / (N_d * F)) * (1 - (N_p * F) / C) := by
    field_simp [hF.ne', hNd.ne', hC_pos.ne']
  have h1_pos : 0 < C / (N_d * F) := div_pos hC_pos hNdF_pos
  have h2_pos : 0 < 1 - (N_p * F) / C := sub_pos.mpr ((div_lt_one hC_pos).mpr hC_npf)
  rw [htrials_eq, Real.mul_rpow h1_pos.le h2_pos.le, Real.div_rpow hC_pos.le hNdF_pos.le,
    Real.rpow_neg hNdF_pos.le, div_inv_eq_mul]
  ring

/-- Power-law asymptotic equivalence of `inferenceLossOfCompute A α β N_p N_d F C` to
`A * (Real.Gamma β * (N_d * F) ^ β / ProbabilityTheory.beta α β) * C ^ (-β)` as `C → ∞`. -/
theorem inferenceLossOfCompute_isEquivalent_rpow {A α β N_d F : ℝ}
    (hA : A ≠ 0) (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hF : 0 < F) (N_p : ℝ) :
    (fun C : ℝ ↦ inferenceLossOfCompute A α β N_p N_d F C) ~[atTop]
      (fun C : ℝ ↦ A * (Real.Gamma β * (N_d * F) ^ β / ProbabilityTheory.beta α β) * C ^ (-β)) := by
  have hB_ne : ProbabilityTheory.beta α β ≠ 0 := (ProbabilityTheory.beta_pos hα hβ).ne'
  have hΓ_ne : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hNdF_pos : 0 < N_d * F := mul_pos hNd hF
  have hNdF_ne : (N_d * F) ^ β ≠ 0 := (Real.rpow_pos_of_pos hNdF_pos β).ne'
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop 0] with C hC
    exact mul_ne_zero (mul_ne_zero hA (div_ne_zero (mul_ne_zero hΓ_ne hNdF_ne) hB_ne))
      (Real.rpow_pos_of_pos hC (-β)).ne'
  · have hdiv : Tendsto (fun C : ℝ ↦ (N_p * F) / C) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlim_base : Tendsto (fun C : ℝ ↦ 1 - (N_p * F) / C) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hdiv
    have hlim_pow : Tendsto (fun C : ℝ ↦ (1 - (N_p * F) / C) ^ (-β)) atTop (𝓝 1) := by
      have hcont := (Real.continuousAt_rpow_const (1 : ℝ) (-β) (Or.inl one_ne_zero)).tendsto
      simpa [Function.comp_def] using hcont.comp hlim_base
    refine hlim_pow.congr' ?_
    filter_upwards [eventually_gt_atTop (max (N_p * F) 0)] with C hC
    have hC_npf : N_p * F < C := (le_max_left _ _).trans_lt hC
    have hC_pos : 0 < C := (le_max_right _ _).trans_lt hC
    rw [Pi.div_apply, inferenceLossOfCompute_eq_prefactor_mul_rpow hNd hF hC_pos hC_npf]
    have hpref_ne :
        A * (Real.Gamma β * (N_d * F) ^ β / ProbabilityTheory.beta α β) * C ^ (-β) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hA (div_ne_zero (mul_ne_zero hΓ_ne hNdF_ne) hB_ne))
        (Real.rpow_pos_of_pos hC_pos (-β)).ne'
    exact (mul_div_cancel_left₀ _ hpref_ne).symm

/-- Exact `C ^ (-β)` power-law decay of `inferenceLoss A α β (trialsOfCompute N_p N_d F C)` as
total inference compute `C → ∞`. -/
theorem inferenceLoss_trialsOfCompute_isEquivalent_rpow {A α β N_d F : ℝ}
    (hA : A ≠ 0) (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hF : 0 < F) (N_p : ℝ) :
    (fun C : ℝ ↦ inferenceLoss A α β (trialsOfCompute N_p N_d F C)) ~[atTop]
      (fun C : ℝ ↦ A * (Real.Gamma β * (N_d * F) ^ β / ProbabilityTheory.beta α β) * C ^ (-β)) :=
  (inferenceLoss_trialsOfCompute_isEquivalent hA hα hβ hNd hF N_p).trans
    (inferenceLossOfCompute_isEquivalent_rpow hA hα hβ hNd hF N_p)

private lemma asympInferenceLoss_nat_floor_isEquivalent_atTop {A α β : ℝ}
    (hA : A ≠ 0) (hα : 0 < α) (hβ : 0 < β) :
    (fun k : ℝ ↦ asympInferenceLoss A α β (Nat.floor k : ℝ)) ~[atTop]
      (fun k : ℝ ↦ asympInferenceLoss A α β k) := by
  have hB_ne : ProbabilityTheory.beta α β ≠ 0 := (ProbabilityTheory.beta_pos hα hβ).ne'
  have hΓ_ne : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    rw [asympInferenceLoss_def]
    exact mul_ne_zero (mul_ne_zero hA (div_ne_zero hΓ_ne hB_ne))
      (Real.rpow_pos_of_pos hk (-β)).ne'
  · have hratio : Tendsto (fun k : ℝ ↦ (Nat.floor k : ℝ) / k) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun k : ℝ ↦ (1 : ℝ) / k) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hlow : Tendsto (fun k : ℝ ↦ 1 - 1 / k) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hdiv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with k hk
        have hlt : k - 1 < (Nat.floor k : ℝ) := Nat.sub_one_lt_floor k
        have hdiv_lt : (k - 1) / k < (Nat.floor k : ℝ) / k := div_lt_div_of_pos_right hlt hk
        have heq : (k - 1) / k = 1 - 1 / k := by
          field_simp [hk.ne']
        linarith
      · filter_upwards [eventually_gt_atTop 0] with k hk
        exact div_le_one_of_le₀ (Nat.floor_le hk.le) hk.le
    have hpow : Tendsto (fun k : ℝ ↦ ((Nat.floor k : ℝ) / k) ^ (-β)) atTop (𝓝 1) := by
      have hcont := (Real.continuousAt_rpow_const (1 : ℝ) (-β) (Or.inl one_ne_zero)).tendsto
      simpa [Function.comp_def] using hcont.comp hratio
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
    have hk_pos : 0 < k := by linarith
    have hfloor_pos : 0 < (Nat.floor k : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Nat.floor k : ℝ) := by
        exact_mod_cast Nat.le_floor (by exact_mod_cast hk)
      linarith
    rw [Pi.div_apply, asympInferenceLoss_def, asympInferenceLoss_def,
      Real.div_rpow hfloor_pos.le hk_pos.le]
    have hpref_ne : A * (Real.Gamma β / ProbabilityTheory.beta α β) ≠ 0 :=
      mul_ne_zero hA (div_ne_zero hΓ_ne hB_ne)
    field_simp [hpref_ne]

/-- Asymptotic equivalence between exact Beta `inferenceLoss` at discrete integer trial count
`discreteTrialsOfCompute N_p N_d F C` and `inferenceLossOfCompute A α β N_p N_d F C` as `C → ∞`. -/
theorem inferenceLoss_discreteTrialsOfCompute_isEquivalent {A α β N_d F : ℝ}
    (hA : A ≠ 0) (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hF : 0 < F) (N_p : ℝ) :
    (fun C : ℝ ↦ inferenceLoss A α β (discreteTrialsOfCompute N_p N_d F C)) ~[atTop]
      (fun C : ℝ ↦ inferenceLossOfCompute A α β N_p N_d F C) := by
  have h1 :
      (fun C : ℝ ↦ inferenceLoss A α β (discreteTrialsOfCompute N_p N_d F C)) ~[atTop]
        (fun C : ℝ ↦ asympInferenceLoss A α β (discreteTrialsOfCompute N_p N_d F C)) :=
    (inferenceLoss_nat_isEquivalent_atTop hA hα hβ).comp_tendsto
      (tendsto_discreteTrialsOfCompute_atTop hF hNd N_p)
  have h2 :
      (fun C : ℝ ↦ asympInferenceLoss A α β (discreteTrialsOfCompute N_p N_d F C)) ~[atTop]
        (fun C : ℝ ↦ inferenceLossOfCompute A α β N_p N_d F C) := by
    have hcomp := (asympInferenceLoss_nat_floor_isEquivalent_atTop hA hα hβ).comp_tendsto
      (tendsto_trialsOfCompute_atTop hF hNd N_p)
    simpa only [Function.comp_def, discreteTrialsOfCompute_def, inferenceLossOfCompute_def] using
      hcomp
  exact h1.trans h2

/-- Exact `C ^ (-β)` power-law decay of `inferenceLoss A α β (discreteTrialsOfCompute N_p N_d F C)`
as total inference compute `C → ∞`. -/
theorem inferenceLoss_discreteTrialsOfCompute_isEquivalent_rpow {A α β N_d F : ℝ}
    (hA : A ≠ 0) (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hF : 0 < F) (N_p : ℝ) :
    (fun C : ℝ ↦ inferenceLoss A α β (discreteTrialsOfCompute N_p N_d F C)) ~[atTop]
      (fun C : ℝ ↦ A * (Real.Gamma β * (N_d * F) ^ β / ProbabilityTheory.beta α β) * C ^ (-β)) :=
  (inferenceLoss_discreteTrialsOfCompute_isEquivalent hA hα hβ hNd hF N_p).trans
    (inferenceLossOfCompute_isEquivalent_rpow hA hα hβ hNd hF N_p)

/-- Vanishing of `inferenceLossOfCompute A α β N_p N_d F C` as `C → ∞` when `0 < β`, `0 < N_d`,
and `0 < F`. -/
theorem tendsto_inferenceLossOfCompute_atTop {β N_d F : ℝ}
    (hβ : 0 < β) (hNd : 0 < N_d) (hF : 0 < F) (A α N_p : ℝ) :
    Tendsto (inferenceLossOfCompute A α β N_p N_d F) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun C : ℝ ↦ (trialsOfCompute N_p N_d F C) ^ (-β)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hβ).comp (tendsto_trialsOfCompute_atTop hF hNd N_p)
  have hmul :
      Tendsto (fun C : ℝ ↦
        A * (Real.Gamma β / ProbabilityTheory.beta α β) * (trialsOfCompute N_p N_d F C) ^ (-β))
        atTop (𝓝 0) := by
    simpa using hrpow.const_mul (A * (Real.Gamma β / ProbabilityTheory.beta α β))
  exact hmul.congr fun C ↦ (inferenceLossOfCompute_eq A α β N_p N_d F C).symm

/-- Convergence of `coverageOfCompute A α β N_p N_d F C` to `A` as `C → ∞` when `0 < β`,
`0 < N_d`, and `0 < F`. -/
theorem tendsto_coverageOfCompute_atTop {β N_d F : ℝ}
    (hβ : 0 < β) (hNd : 0 < N_d) (hF : 0 < F) (A α N_p : ℝ) :
    Tendsto (coverageOfCompute A α β N_p N_d F) atTop (𝓝 A) := by
  have heq :
      coverageOfCompute A α β N_p N_d F =
        fun C : ℝ ↦ A - inferenceLossOfCompute A α β N_p N_d F C := by
    ext C
    linarith [coverageOfCompute_add_inferenceLossOfCompute A α β N_p N_d F C]
  rw [heq]
  simpa using tendsto_const_nhds.sub (tendsto_inferenceLossOfCompute_atTop hβ hNd hF A α N_p)

/-- Vanishing of `inferenceLoss A α β (trialsOfCompute N_p N_d F C)` as `C → ∞` when `0 < α`,
`0 < β`, `0 < N_d`, and `0 < F`. -/
theorem tendsto_inferenceLoss_trialsOfCompute_atTop {α β N_d F : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hF : 0 < F) (A N_p : ℝ) :
    Tendsto (fun C : ℝ ↦ inferenceLoss A α β (trialsOfCompute N_p N_d F C)) atTop (𝓝 0) :=
  (tendsto_inferenceLoss_atTop hα hβ).comp (tendsto_trialsOfCompute_atTop hF hNd N_p)

/-- Convergence of `betaPassAtK A α β (trialsOfCompute N_p N_d F C)` to `A` as `C → ∞` when
`0 < α`, `0 < β`, `0 < N_d`, and `0 < F`. -/
theorem tendsto_betaPassAtK_trialsOfCompute_atTop {α β N_d F : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hF : 0 < F) (A N_p : ℝ) :
    Tendsto (fun C : ℝ ↦ betaPassAtK A α β (trialsOfCompute N_p N_d F C)) atTop (𝓝 A) :=
  (tendsto_betaPassAtK_atTop hα hβ).comp (tendsto_trialsOfCompute_atTop hF hNd N_p)

/-- Vanishing of `inferenceLoss A α β (discreteTrialsOfCompute N_p N_d F C)` as `C → ∞` when
`0 < α`, `0 < β`, `0 < N_d`, and `0 < F`. -/
theorem tendsto_inferenceLoss_discreteTrialsOfCompute_atTop {α β N_d F : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hF : 0 < F) (A N_p : ℝ) :
    Tendsto (fun C : ℝ ↦ inferenceLoss A α β (discreteTrialsOfCompute N_p N_d F C))
      atTop (𝓝 0) :=
  (tendsto_inferenceLoss_nat_atTop hα hβ).comp (tendsto_discreteTrialsOfCompute_atTop hF hNd N_p)

/-- Convergence of `betaPassAtK A α β (discreteTrialsOfCompute N_p N_d F C)` to `A` as `C → ∞`
when `0 < α`, `0 < β`, `0 < N_d`, and `0 < F`. -/
theorem tendsto_betaPassAtK_discreteTrialsOfCompute_atTop {α β N_d F : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hF : 0 < F) (A N_p : ℝ) :
    Tendsto (fun C : ℝ ↦ betaPassAtK A α β (discreteTrialsOfCompute N_p N_d F C))
      atTop (𝓝 A) :=
  (tendsto_betaPassAtK_nat_atTop hα hβ).comp (tendsto_discreteTrialsOfCompute_atTop hF hNd N_p)

private lemma tendsto_log_div_log_of_isEquivalent_rpow {f : ℝ → ℝ} {c β : ℝ}
    (hc : 0 < c) (hequiv : f ~[atTop] (fun C : ℝ ↦ c * C ^ (-β))) :
    Tendsto (fun C : ℝ ↦ Real.log (f C) / Real.log C) atTop (𝓝 (-β)) := by
  have hratio_lim : Tendsto (fun C : ℝ ↦ f C / (c * C ^ (-β))) atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp hequiv
    filter_upwards [eventually_gt_atTop 0] with C hC
    exact mul_ne_zero hc.ne' (Real.rpow_pos_of_pos hC (-β)).ne'
  have hlog_ratio :
      Tendsto (fun C : ℝ ↦ Real.log (f C / (c * C ^ (-β))) / Real.log C) atTop (𝓝 0) := by
    have hnum : Tendsto (fun C : ℝ ↦ Real.log (f C / (c * C ^ (-β)))) atTop (𝓝 0) := by
      simpa only [Real.log_one, Function.comp_def] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_lim
    exact hnum.div_atTop Real.tendsto_log_atTop
  have hlog_const : Tendsto (fun C : ℝ ↦ Real.log c / Real.log C) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hsum :
      Tendsto (fun C : ℝ ↦
        Real.log (f C / (c * C ^ (-β))) / Real.log C + Real.log c / Real.log C + (-β))
        atTop (𝓝 (0 + 0 + (-β))) :=
    (hlog_ratio.add hlog_const).add tendsto_const_nhds
  rw [zero_add, zero_add] at hsum
  refine hsum.congr' ?_
  have hpos_ev : ∀ᶠ C in atTop, 0 < f C / (c * C ^ (-β)) :=
    hratio_lim.eventually (eventually_gt_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop 1, hpos_ev] with C hC hratio_pos
  have hC_pos : 0 < C := by linarith
  have hlogC_ne : Real.log C ≠ 0 := (Real.log_pos hC).ne'
  have hrpow_pos : 0 < C ^ (-β) := Real.rpow_pos_of_pos hC_pos (-β)
  have hbase_pos : 0 < c * C ^ (-β) := mul_pos hc hrpow_pos
  have hdecomp : f C = (f C / (c * C ^ (-β))) * (c * C ^ (-β)) :=
    (div_mul_cancel₀ _ hbase_pos.ne').symm
  rw [hdecomp, Real.log_mul hratio_pos.ne' hbase_pos.ne',
    Real.log_mul hc.ne' hrpow_pos.ne', Real.log_rpow hC_pos (-β)]
  field_simp [hlogC_ne]
  ring

private lemma compute_rpow_prefactor_pos {A α β N_d F : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hF : 0 < F) :
    0 < A * (Real.Gamma β * (N_d * F) ^ β / ProbabilityTheory.beta α β) :=
  mul_pos hA (div_pos (mul_pos (Real.Gamma_pos_of_pos hβ)
    (Real.rpow_pos_of_pos (mul_pos hNd hF) β)) (ProbabilityTheory.beta_pos hα hβ))

/-- Log--log compute scaling slope `-β` for `inferenceLossOfCompute`:
`Real.log (inferenceLossOfCompute A α β N_p N_d F C) / Real.log C → -β` as `C → ∞` when
`0 < A`, `0 < α`, `0 < β`, `0 < N_d`, and `0 < F`. -/
theorem tendsto_log_inferenceLossOfCompute_div_log_atTop {A α β N_d F : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hF : 0 < F) (N_p : ℝ) :
    Tendsto (fun C : ℝ ↦ Real.log (inferenceLossOfCompute A α β N_p N_d F C) / Real.log C)
      atTop (𝓝 (-β)) :=
  tendsto_log_div_log_of_isEquivalent_rpow (compute_rpow_prefactor_pos hA hα hβ hNd hF)
    (inferenceLossOfCompute_isEquivalent_rpow hA.ne' hα hβ hNd hF N_p)

/-- Log--log compute scaling slope `-β` for exact Beta `inferenceLoss`:
`Real.log (inferenceLoss A α β (trialsOfCompute N_p N_d F C)) / Real.log C → -β` as `C → ∞`
when `0 < A`, `0 < α`, `0 < β`, `0 < N_d`, and `0 < F`. -/
theorem tendsto_log_inferenceLoss_trialsOfCompute_div_log_atTop {A α β N_d F : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hF : 0 < F) (N_p : ℝ) :
    Tendsto
      (fun C : ℝ ↦ Real.log (inferenceLoss A α β (trialsOfCompute N_p N_d F C)) / Real.log C)
      atTop (𝓝 (-β)) :=
  tendsto_log_div_log_of_isEquivalent_rpow (compute_rpow_prefactor_pos hA hα hβ hNd hF)
    (inferenceLoss_trialsOfCompute_isEquivalent_rpow hA.ne' hα hβ hNd hF N_p)

/-! ### Compute Trade-offs, Iso-Coverage Contours, and Monotonicity -/

/-- Strict increase of asymptotic coverage `asympPassAtK A α β k` in positive trial count `k > 0`
when `0 < A`, `0 < α`, and `0 < β`. -/
theorem strictMonoOn_asympPassAtK_in_k {A α β : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (fun k : ℝ ↦ asympPassAtK A α β k) (Set.Ioi 0) := by
  intro k₁ hk₁ k₂ hk₂ hk₁₂
  rw [mem_Ioi] at hk₁ hk₂
  dsimp only
  rw [asympPassAtK_def, asympPassAtK_def]
  have hrpow := Real.rpow_lt_rpow_of_neg hk₁ hk₁₂ (neg_lt_zero.mpr hβ)
  have hc := div_pos (Real.Gamma_pos_of_pos hβ) (ProbabilityTheory.beta_pos hα hβ)
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (mul_lt_mul_of_pos_left hrpow hc) 1) hA

/-- Strict decrease of asymptotic inference loss `asympInferenceLoss A α β k` in positive trial
count `k > 0` when `0 < A`, `0 < α`, and `0 < β`. -/
theorem strictAntiOn_asympInferenceLoss_in_k {A α β : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) :
    StrictAntiOn (fun k : ℝ ↦ asympInferenceLoss A α β k) (Set.Ioi 0) := by
  intro k₁ hk₁ k₂ hk₂ hk₁₂
  have hmono := strictMonoOn_asympPassAtK_in_k hA hα hβ hk₁ hk₂ hk₁₂
  dsimp only at hmono ⊢
  rw [asympPassAtK_def, asympPassAtK_def] at hmono
  rw [asympInferenceLoss_def, asympInferenceLoss_def]
  linarith

private lemma trialsOfCompute_pos_of_prompt_mul_lt {N_p N_d F C : ℝ}
    (hNd : 0 < N_d) (hF : 0 < F) (hC : N_p * F < C) :
    0 < trialsOfCompute N_p N_d F C := by
  rw [trialsOfCompute_def]
  exact div_pos (sub_pos.mpr ((lt_div_iff₀ hF).mpr hC)) hNd

private lemma strictAntiOn_of_strictMonoOn_add_const {S : Set ℝ} {f g : ℝ → ℝ} {A : ℝ}
    (hmono : StrictMonoOn f S) (hsum : ∀ x, f x + g x = A) : StrictAntiOn g S :=
  fun x hx y hy hxy ↦ by linarith [hmono hx hy hxy, hsum x, hsum y]

private lemma strictMonoOn_of_strictAntiOn_add_const {S : Set ℝ} {f g : ℝ → ℝ} {A : ℝ}
    (hanti : StrictAntiOn f S) (hsum : ∀ x, f x + g x = A) : StrictMonoOn g S :=
  fun x hx y hy hxy ↦ by linarith [hanti hx hy hxy, hsum x, hsum y]

/-- Strict increase of `coverageOfCompute A α β N_p N_d F C` with respect to total inference
compute `C` on `Set.Ioi (N_p * F)` when `0 < A`, `0 < α`, `0 < β`, `0 < N_d`, and `0 < F`. -/
theorem strictMonoOn_coverageOfCompute_in_compute {A α β N_d F : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hF : 0 < F) (N_p : ℝ) :
    StrictMonoOn (fun C : ℝ ↦ coverageOfCompute A α β N_p N_d F C) (Set.Ioi (N_p * F)) := by
  intro C₁ hC₁ C₂ hC₂ hC₁₂
  rw [mem_Ioi] at hC₁ hC₂
  refine strictMonoOn_asympPassAtK_in_k hA hα hβ
    (trialsOfCompute_pos_of_prompt_mul_lt hNd hF hC₁)
    (trialsOfCompute_pos_of_prompt_mul_lt hNd hF hC₂) ?_
  rw [trialsOfCompute_def, trialsOfCompute_def]
  exact div_lt_div_of_pos_right (sub_lt_sub_right (div_lt_div_of_pos_right hC₁₂ hF) N_p) hNd

/-- Strict decrease of `coverageOfCompute A α β N_p N_d F C` with respect to FLOPS per token `F`
on `{F : ℝ | 0 < F ∧ N_p * F < C}` when `0 < A`, `0 < α`, `0 < β`, `0 < N_d`, and `0 < C`. -/
theorem strictAntiOn_coverageOfCompute_in_flopsPerToken {A α β N_p N_d C : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hC : 0 < C) :
    StrictAntiOn (fun F : ℝ ↦ coverageOfCompute A α β N_p N_d F C)
      {F : ℝ | 0 < F ∧ N_p * F < C} := by
  rintro F₁ ⟨hF₁_pos, hF₁_lt⟩ F₂ ⟨hF₂_pos, hF₂_lt⟩ hF₁₂
  refine strictMonoOn_asympPassAtK_in_k hA hα hβ
    (trialsOfCompute_pos_of_prompt_mul_lt hNd hF₂_pos hF₂_lt)
    (trialsOfCompute_pos_of_prompt_mul_lt hNd hF₁_pos hF₁_lt) ?_
  rw [trialsOfCompute_def, trialsOfCompute_def]
  exact div_lt_div_of_pos_right (sub_lt_sub_right (div_lt_div_of_pos_left hC hF₁_pos hF₁₂) N_p) hNd

/-- Strict decrease of `coverageOfCompute A α β N_p N_d F C` with respect to FLOPS per token `F`
on `Set.Ioo 0 (C / N_p)` when `0 < A`, `0 < α`, `0 < β`, `0 ≤ N_p`, `0 < N_d`, and `0 < C`. -/
theorem strictAntiOn_coverageOfCompute_in_flopsPerToken_Ioo {A α β N_p N_d C : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hNp : 0 ≤ N_p) (hNd : 0 < N_d) (hC : 0 < C) :
    StrictAntiOn (fun F : ℝ ↦ coverageOfCompute A α β N_p N_d F C) (Set.Ioo 0 (C / N_p)) := by
  refine (strictAntiOn_coverageOfCompute_in_flopsPerToken hA hα hβ hNd hC).mono ?_
  rintro F ⟨hF0, hF_lt⟩
  rcases eq_or_lt_of_le hNp with rfl | hNp_pos
  · rw [div_zero] at hF_lt
    exact False.elim (hF0.asymm hF_lt)
  · exact ⟨hF0, (lt_div_iff₀' hNp_pos).mp hF_lt⟩

/-- Strict decrease of `coverageOfCompute A α β 0 N_d F C` with respect to FLOPS per token `F`
on `Set.Ioi 0` when `0 < A`, `0 < α`, `0 < β`, `0 < N_d`, and `0 < C`. -/
theorem strictAntiOn_coverageOfCompute_in_flopsPerToken_zero_prompt {A α β N_d C : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hC : 0 < C) :
    StrictAntiOn (fun F : ℝ ↦ coverageOfCompute A α β 0 N_d F C) (Set.Ioi 0) :=
  (strictAntiOn_coverageOfCompute_in_flopsPerToken hA hα hβ hNd hC).mono
    fun _ hF ↦ ⟨hF, by simpa using hC⟩

/-- Strict decrease of `coverageOfCompute A α β N_p N_d F C` with respect to prompt token count
`N_p` on `Set.Iio (C / F)` when `0 < A`, `0 < α`, `0 < β`, `0 < N_d`, and `0 < F`. -/
theorem strictAntiOn_coverageOfCompute_in_promptTokens {A α β N_d F : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hF : 0 < F) (C : ℝ) :
    StrictAntiOn (fun N_p : ℝ ↦ coverageOfCompute A α β N_p N_d F C) (Set.Iio (C / F)) := by
  intro N_p₁ hN₁ N_p₂ hN₂ hN₁₂
  rw [mem_Iio] at hN₁ hN₂
  refine strictMonoOn_asympPassAtK_in_k hA hα hβ
    (trialsOfCompute_pos_of_prompt_mul_lt hNd hF ((lt_div_iff₀ hF).mp hN₂))
    (trialsOfCompute_pos_of_prompt_mul_lt hNd hF ((lt_div_iff₀ hF).mp hN₁)) ?_
  rw [trialsOfCompute_def, trialsOfCompute_def]
  exact div_lt_div_of_pos_right (sub_lt_sub_left hN₁₂ (C / F)) hNd

/-- Strict decrease of `coverageOfCompute A α β N_p N_d F C` with respect to decoded token count
`N_d` on `Set.Ioi 0` when `0 < A`, `0 < α`, `0 < β`, `0 < F`, and `N_p * F < C`. -/
theorem strictAntiOn_coverageOfCompute_in_decodeTokens {A α β N_p F C : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hF : 0 < F) (hC : N_p * F < C) :
    StrictAntiOn (fun N_d : ℝ ↦ coverageOfCompute A α β N_p N_d F C) (Set.Ioi 0) := by
  intro N_d₁ hN₁ N_d₂ hN₂ hN₁₂
  rw [mem_Ioi] at hN₁ hN₂
  refine strictMonoOn_asympPassAtK_in_k hA hα hβ
    (trialsOfCompute_pos_of_prompt_mul_lt hN₂ hF hC)
    (trialsOfCompute_pos_of_prompt_mul_lt hN₁ hF hC) ?_
  rw [trialsOfCompute_def, trialsOfCompute_def]
  exact div_lt_div_of_pos_left (sub_pos.mpr ((lt_div_iff₀ hF).mpr hC)) hN₁ hN₁₂

/-- Strict decrease of `inferenceLossOfCompute A α β N_p N_d F C` with respect to total
inference compute `C` on `Set.Ioi (N_p * F)` when `0 < A`, `0 < α`, `0 < β`, `0 < N_d`, and
`0 < F`. -/
theorem strictAntiOn_inferenceLossOfCompute_in_compute {A α β N_d F : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hF : 0 < F) (N_p : ℝ) :
    StrictAntiOn (fun C : ℝ ↦ inferenceLossOfCompute A α β N_p N_d F C) (Set.Ioi (N_p * F)) :=
  strictAntiOn_of_strictMonoOn_add_const
    (strictMonoOn_coverageOfCompute_in_compute hA hα hβ hNd hF N_p)
    (fun C ↦ coverageOfCompute_add_inferenceLossOfCompute A α β N_p N_d F C)

/-- Strict increase of `inferenceLossOfCompute A α β N_p N_d F C` with respect to FLOPS per
token `F` on `{F : ℝ | 0 < F ∧ N_p * F < C}` when `0 < A`, `0 < α`, `0 < β`, `0 < N_d`, and
`0 < C`. -/
theorem strictMonoOn_inferenceLossOfCompute_in_flopsPerToken {A α β N_p N_d C : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hC : 0 < C) :
    StrictMonoOn (fun F : ℝ ↦ inferenceLossOfCompute A α β N_p N_d F C)
      {F : ℝ | 0 < F ∧ N_p * F < C} :=
  strictMonoOn_of_strictAntiOn_add_const
    (strictAntiOn_coverageOfCompute_in_flopsPerToken hA hα hβ hNd hC)
    (fun F ↦ coverageOfCompute_add_inferenceLossOfCompute A α β N_p N_d F C)

/-- Strict increase of `inferenceLossOfCompute A α β N_p N_d F C` with respect to prompt token
count `N_p` on `Set.Iio (C / F)` when `0 < A`, `0 < α`, `0 < β`, `0 < N_d`, and `0 < F`. -/
theorem strictMonoOn_inferenceLossOfCompute_in_promptTokens {A α β N_d F : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hNd : 0 < N_d) (hF : 0 < F) (C : ℝ) :
    StrictMonoOn (fun N_p : ℝ ↦ inferenceLossOfCompute A α β N_p N_d F C) (Set.Iio (C / F)) :=
  strictMonoOn_of_strictAntiOn_add_const
    (strictAntiOn_coverageOfCompute_in_promptTokens hA hα hβ hNd hF C)
    (fun N_p ↦ coverageOfCompute_add_inferenceLossOfCompute A α β N_p N_d F C)

/-- Strict increase of `inferenceLossOfCompute A α β N_p N_d F C` with respect to decoded token
count `N_d` on `Set.Ioi 0` when `0 < A`, `0 < α`, `0 < β`, `0 < F`, and `N_p * F < C`. -/
theorem strictMonoOn_inferenceLossOfCompute_in_decodeTokens {A α β N_p F C : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hF : 0 < F) (hC : N_p * F < C) :
    StrictMonoOn (fun N_d : ℝ ↦ inferenceLossOfCompute A α β N_p N_d F C) (Set.Ioi 0) :=
  strictMonoOn_of_strictAntiOn_add_const
    (strictAntiOn_coverageOfCompute_in_decodeTokens hA hα hβ hF hC)
    (fun N_d ↦ coverageOfCompute_add_inferenceLossOfCompute A α β N_p N_d F C)

/-- Minimal total inference compute threshold: for `0 < A`, `0 < α`, `0 < β`, `target < A`,
`0 < N_d`, `0 < F`, and `N_p * F < C`, `coverageOfCompute A α β N_p N_d F C` reaches `target` if
and only if `C` is at least `totalInferenceFlops N_p N_d F (trialsOfTargetCoverage A α β target)`.
-/
theorem coverageOfCompute_ge_iff_totalInferenceFlops_le {A α β target N_p N_d F C : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (htarget : target < A)
    (hNd : 0 < N_d) (hF : 0 < F) (hC : N_p * F < C) :
    target ≤ coverageOfCompute A α β N_p N_d F C ↔
      totalInferenceFlops N_p N_d F (trialsOfTargetCoverage A α β target) ≤ C := by
  set C₀ : ℝ := totalInferenceFlops N_p N_d F (trialsOfTargetCoverage A α β target)
  have hk₀_pos := trialsOfTargetCoverage_pos hA hα hβ htarget
  have hC₀_mem : C₀ ∈ Set.Ioi (N_p * F) := by
    rw [mem_Ioi]; dsimp only [C₀]; rw [totalInferenceFlops_def]
    linarith [mul_pos (mul_pos hNd hF) hk₀_pos]
  have hcov₀ : coverageOfCompute A α β N_p N_d F C₀ = target :=
    coverageOfCompute_totalInferenceFlops_trialsOfTargetCoverage
      hA hα hβ htarget hF.ne' hNd.ne' N_p
  rw [← hcov₀]
  exact (strictMonoOn_coverageOfCompute_in_compute hA hα hβ hNd hF N_p).le_iff_le hC₀_mem hC

/-- Log--log iso-coverage contour in `(C, F)` coordinates: for fixed token counts `N_p ≥ 0`,
`N_d > 0` and fixed trial count `k > 0`, `log C = log F + log (normalizedInferenceCost N_p N_d k)`.
-/
theorem log_totalInferenceFlops_contour_in_flopsPerToken {N_p N_d F k : ℝ}
    (hNp : 0 ≤ N_p) (hNd : 0 < N_d) (hF : 0 < F) (hk : 0 < k) :
    Real.log (totalInferenceFlops N_p N_d F k) =
      Real.log F + Real.log (normalizedInferenceCost N_p N_d k) := by
  have hnorm_pos : 0 < normalizedInferenceCost N_p N_d k := by
    rw [normalizedInferenceCost_def]
    linarith [mul_pos hNd hk]
  rw [totalInferenceFlops_eq_normalized_mul, Real.log_mul hnorm_pos.ne' hF.ne', add_comm]

/-- Log--log iso-coverage contour in `(C, N)` coordinates when prompt and decode token counts
are equal (`N_p = N_d = N > 0`): `log C = log N + log (F * (1 + k))`. -/
theorem log_totalInferenceFlops_contour_in_equalTokens {N F k : ℝ}
    (hN : 0 < N) (hF : 0 < F) (hk : 0 < k) :
    Real.log (totalInferenceFlops N N F k) = Real.log N + Real.log (F * (1 + k)) := by
  have hfac_pos : 0 < F * (1 + k) := mul_pos hF (by linarith)
  have heq : totalInferenceFlops N N F k = N * (F * (1 + k)) := by
    rw [totalInferenceFlops_def]
    ring
  rw [heq, Real.log_mul hN.ne' hfac_pos.ne']

/-! ### Concrete Llama-3-8B MATH Compute Witness -/

private lemma llama3_8B_slice_summary {F : ℝ} {k : ℕ} (hF : 0 < F) (hk : 0 < k)
    (htrials : trialsOfCompute (5 * 10 ^ 5) (5 * 10 ^ 5) F (10 ^ 15) = (k : ℝ)) :
    (5 * 10 ^ 5 : ℝ) * F < 10 ^ 15 ∧
      trialsOfCompute (5 * 10 ^ 5) (5 * 10 ^ 5) F (10 ^ 15) = (k : ℝ) ∧
      discreteTrialsOfCompute (5 * 10 ^ 5) (5 * 10 ^ 5) F (10 ^ 15) = k ∧
      totalInferenceFlops (5 * 10 ^ 5) (5 * 10 ^ 5) F (k : ℝ) = 10 ^ 15 ∧
      ((fun C : ℝ ↦
        inferenceLoss 1 (24 / 10) (34 / 100) (trialsOfCompute (5 * 10 ^ 5) (5 * 10 ^ 5) F C))
        ~[atTop]
        (fun C : ℝ ↦
          1 * (Real.Gamma (34 / 100) * ((5 * 10 ^ 5 : ℝ) * F) ^ (34 / 100 : ℝ) /
            ProbabilityTheory.beta (24 / 10) (34 / 100)) * C ^ (-(34 / 100 : ℝ)))) ∧
      Tendsto
        (fun C : ℝ ↦
          Real.log
            (inferenceLoss 1 (24 / 10) (34 / 100) (trialsOfCompute (5 * 10 ^ 5) (5 * 10 ^ 5) F C)) /
            Real.log C)
        atTop (𝓝 (-(34 / 100 : ℝ))) := by
  have hNd : (0 : ℝ) < 5 * 10 ^ 5 := by norm_num
  have hdisc : discreteTrialsOfCompute (5 * 10 ^ 5) (5 * 10 ^ 5) F (10 ^ 15) = k := by
    rw [discreteTrialsOfCompute_def, htrials, Nat.floor_natCast]
  have hflops : totalInferenceFlops (5 * 10 ^ 5) (5 * 10 ^ 5) F (k : ℝ) = 10 ^ 15 := by
    rw [← htrials]
    exact totalInferenceFlops_trialsOfCompute hF.ne' hNd.ne' (5 * 10 ^ 5) (10 ^ 15)
  have hlt : (5 * 10 ^ 5 : ℝ) * F < 10 ^ 15 := by
    rw [← hflops, totalInferenceFlops_def]
    linarith [mul_pos (mul_pos hNd hF) (Nat.cast_pos.mpr hk)]
  exact ⟨hlt, htrials, hdisc, hflops,
    inferenceLoss_trialsOfCompute_isEquivalent_rpow
      one_ne_zero (by norm_num) (by norm_num) hNd hF (5 * 10 ^ 5),
    tendsto_log_inferenceLoss_trialsOfCompute_div_log_atTop
      one_pos (by norm_num) (by norm_num) hNd hF (5 * 10 ^ 5)⟩

private lemma llama3_8B_cov_199_gt :
    3 / 5 <
      coverageOfCompute 1 (24 / 10) (34 / 100) (5 * 10 ^ 5) (5 * 10 ^ 5) (10 ^ 7) (10 ^ 15) := by
  have hΓ24 : 1 < Real.Gamma (24 / 10) := by
    rw [← Real.Gamma_two]
    exact Real.Gamma_strictMonoOn_Ici (by simp) (by norm_num) (by norm_num)
  have hΓ274 : Real.Gamma (24 / 10 + 34 / 100) < 2 := by
    have hΓ3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, Real.Gamma_two]
      norm_num
    rw [← hΓ3]
    exact Real.Gamma_strictMonoOn_Ici (by norm_num) (by norm_num : (2 : ℝ) ≤ 3) (by norm_num)
  have hpref_lt : Real.Gamma (34 / 100) / ProbabilityTheory.beta (24 / 10) (34 / 100) < 2 := by
    have hbeta : ProbabilityTheory.beta (24 / 10) (34 / 100) =
        Real.Gamma (24 / 10) * Real.Gamma (34 / 100) / Real.Gamma (24 / 10 + 34 / 100) := rfl
    have hΓ34_ne : Real.Gamma (34 / 100) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [hbeta, div_div_eq_mul_div, mul_comm (Real.Gamma (34 / 100)), mul_div_mul_right _ _ hΓ34_ne]
    exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hrpow_lt : (199 : ℝ) ^ (-(34 / 100 : ℝ)) < 1 / 5 := by
    have h1 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 199)
      (by norm_num : -(34 / 100 : ℝ) < -(1 / 3))
    have h2 := Real.rpow_lt_rpow_of_neg
      (by norm_num : (0 : ℝ) < 125) (by norm_num : (125 : ℝ) < 199) (by norm_num : -(1 / 3 : ℝ) < 0)
    have h3 : (125 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 5 := by
      rw [show (125 : ℝ) = (5 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hrpow_pos : 0 < (199 : ℝ) ^ (-(34 / 100 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hprod_lt := mul_lt_mul hpref_lt hrpow_lt.le hrpow_pos (by norm_num)
  have htrials : trialsOfCompute (5 * 10 ^ 5) (5 * 10 ^ 5) (10 ^ 7) (10 ^ 15) = 199 := by
    rw [trialsOfCompute_def]; norm_num
  rw [coverageOfCompute_def, htrials, asympPassAtK_def]
  linarith

private lemma inferenceLossOfCompute_lt_of_coverage_lt
    {A α β N_p₁ N_d₁ F₁ C₁ N_p₂ N_d₂ F₂ C₂ : ℝ}
    (hcov : coverageOfCompute A α β N_p₂ N_d₂ F₂ C₂ < coverageOfCompute A α β N_p₁ N_d₁ F₁ C₁) :
    inferenceLossOfCompute A α β N_p₁ N_d₁ F₁ C₁ <
      inferenceLossOfCompute A α β N_p₂ N_d₂ F₂ C₂ := by
  linarith [coverageOfCompute_add_inferenceLossOfCompute A α β N_p₁ N_d₁ F₁ C₁,
    coverageOfCompute_add_inferenceLossOfCompute A α β N_p₂ N_d₂ F₂ C₂]

/-- Concrete Llama-3-8B MATH compute witness (`A = 1`, `α = 24 / 10`, `β = 34 / 100`,
`N_p = 5 * 10 ^ 5`, `N_d = 5 * 10 ^ 5`) comparing `F = 10 ^ 5`, `10 ^ 6`, and `10 ^ 7` at fixed
total inference compute `C = 10 ^ 15`: joint positivity, exact trial counts (`19999`, `1999`,
`199`), quantitative coverage lower bound (`3 / 5 < coverage` at `F = 10 ^ 7`) and strict ordering
across the three FLOPS-per-token regimes, reverse ordering of inference losses, and power-law
compute scaling with exponent `-(34 / 100)`. -/
theorem llama3_8B_compute_witness :
    let A : ℝ := 1
    let α : ℝ := 24 / 10
    let β : ℝ := 34 / 100
    let N_p : ℝ := 5 * 10 ^ 5
    let N_d : ℝ := 5 * 10 ^ 5
    let C : ℝ := 10 ^ 15
    (0 < A ∧ A ≤ 1 ∧ 0 < α ∧ 0 < β ∧ 0 < N_p ∧ 0 < N_d ∧ 0 < C) ∧
      (trialsOfCompute N_p N_d (10 ^ 5) C = 19999 ∧
        trialsOfCompute N_p N_d (10 ^ 6) C = 1999 ∧
        trialsOfCompute N_p N_d (10 ^ 7) C = 199) ∧
      (discreteTrialsOfCompute N_p N_d (10 ^ 5) C = 19999 ∧
        discreteTrialsOfCompute N_p N_d (10 ^ 6) C = 1999 ∧
        discreteTrialsOfCompute N_p N_d (10 ^ 7) C = 199) ∧
      (totalInferenceFlops N_p N_d (10 ^ 5) 19999 = C ∧
        totalInferenceFlops N_p N_d (10 ^ 6) 1999 = C ∧
        totalInferenceFlops N_p N_d (10 ^ 7) 199 = C) ∧
      (3 / 5 < coverageOfCompute A α β N_p N_d (10 ^ 7) C ∧
        coverageOfCompute A α β N_p N_d (10 ^ 7) C <
          coverageOfCompute A α β N_p N_d (10 ^ 6) C ∧
        coverageOfCompute A α β N_p N_d (10 ^ 6) C <
          coverageOfCompute A α β N_p N_d (10 ^ 5) C ∧
        coverageOfCompute A α β N_p N_d (10 ^ 5) C < A) ∧
      (inferenceLossOfCompute A α β N_p N_d (10 ^ 5) C <
          inferenceLossOfCompute A α β N_p N_d (10 ^ 6) C ∧
        inferenceLossOfCompute A α β N_p N_d (10 ^ 6) C <
          inferenceLossOfCompute A α β N_p N_d (10 ^ 7) C) ∧
      ((fun C' : ℝ ↦ inferenceLoss A α β (trialsOfCompute N_p N_d (10 ^ 6) C')) ~[atTop]
        (fun C' : ℝ ↦
          A * (Real.Gamma β * (N_d * (10 ^ 6)) ^ β / ProbabilityTheory.beta α β) * C' ^ (-β))) ∧
      Tendsto
        (fun C' : ℝ ↦
          Real.log (inferenceLoss A α β (trialsOfCompute N_p N_d (10 ^ 6) C')) / Real.log C')
        atTop (𝓝 (-β)) := by
  have hs5 := llama3_8B_slice_summary (F := 10 ^ 5) (k := 19999) (by norm_num) (by norm_num)
    (by rw [trialsOfCompute_def]; norm_num)
  have hs6 := llama3_8B_slice_summary (F := 10 ^ 6) (k := 1999) (by norm_num) (by norm_num)
    (by rw [trialsOfCompute_def]; norm_num)
  have hs7 := llama3_8B_slice_summary (F := 10 ^ 7) (k := 199) (by norm_num) (by norm_num)
    (by rw [trialsOfCompute_def]; norm_num)
  have hanti :
      StrictAntiOn (fun F : ℝ ↦ coverageOfCompute 1 (24 / 10) (34 / 100) (5 * 10 ^ 5) (5 * 10 ^ 5)
        F (10 ^ 15)) (Set.Ioo 0 ((10 ^ 15 : ℝ) / (5 * 10 ^ 5))) :=
    strictAntiOn_coverageOfCompute_in_flopsPerToken_Ioo
      one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcov76 := hanti (by norm_num : (10 ^ 6 : ℝ) ∈ Set.Ioo 0 ((10 ^ 15 : ℝ) / (5 * 10 ^ 5)))
    (by norm_num : (10 ^ 7 : ℝ) ∈ Set.Ioo 0 ((10 ^ 15 : ℝ) / (5 * 10 ^ 5))) (by norm_num)
  have hcov65 := hanti (by norm_num : (10 ^ 5 : ℝ) ∈ Set.Ioo 0 ((10 ^ 15 : ℝ) / (5 * 10 ^ 5)))
    (by norm_num : (10 ^ 6 : ℝ) ∈ Set.Ioo 0 ((10 ^ 15 : ℝ) / (5 * 10 ^ 5))) (by norm_num)
  have hloss5_pos :
      0 < inferenceLossOfCompute 1 (24 / 10) (34 / 100)
        (5 * 10 ^ 5) (5 * 10 ^ 5) (10 ^ 5) (10 ^ 15) := by
    rw [inferenceLossOfCompute_def, hs5.2.1, asympInferenceLoss_def]
    exact mul_pos (mul_pos one_pos (div_pos (Real.Gamma_pos_of_pos (by norm_num))
      (ProbabilityTheory.beta_pos (by norm_num) (by norm_num))))
      (Real.rpow_pos_of_pos (by norm_num) _)
  have hcov5_lt :
      coverageOfCompute 1 (24 / 10) (34 / 100)
        (5 * 10 ^ 5) (5 * 10 ^ 5) (10 ^ 5) (10 ^ 15) < 1 := by
    linarith [coverageOfCompute_add_inferenceLossOfCompute
      1 (24 / 10) (34 / 100) (5 * 10 ^ 5) (5 * 10 ^ 5) (10 ^ 5) (10 ^ 15)]
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩,
    ⟨hs5.2.1, hs6.2.1, hs7.2.1⟩,
    ⟨hs5.2.2.1, hs6.2.2.1, hs7.2.2.1⟩,
    ⟨hs5.2.2.2.1, hs6.2.2.2.1, hs7.2.2.2.1⟩,
    ⟨llama3_8B_cov_199_gt, hcov76, hcov65, hcov5_lt⟩,
    ⟨inferenceLossOfCompute_lt_of_coverage_lt hcov65,
      inferenceLossOfCompute_lt_of_coverage_lt hcov76⟩,
    hs6.2.2.2.2.1,
    hs6.2.2.2.2.2⟩

end Papers.arxiv_2410_16377
