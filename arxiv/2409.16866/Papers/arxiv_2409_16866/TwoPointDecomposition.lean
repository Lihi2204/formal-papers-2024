module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Wang, Zifan Wang, Karl Henrik
   Johansson, Sandra Hirche, "Risk-averse learning with delayed feedback", arXiv:2409.16866
   (v3), https://arxiv.org/abs/2409.16866. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.16866/README.md.
-/

public import Papers.arxiv_2409_16866.MartingaleConcentration

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Point Deterministic Regret Decomposition and Virtual Causality

This module establishes the deterministic pathwise regret decompositions (for both mutually
independent sample batches and common random samples), sample-error bounds, canonical product
sample space, and virtual-timeline causality invariance for the two-point zeroth-order risk-averse
learning algorithm (Algorithm 2) in S. Wang, Z. Wang, S. Hirche, and K. H. Johansson,
*Risk-Averse Learning with Delayed Feedback* (`arXiv:2409.16866v3`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2409.16866».twoPointSlotError`,
  `Papers.«arxiv-2409.16866».twoPointSlotError_nonneg`,
  `Papers.«arxiv-2409.16866».twoPointSlotError_le_four_mul`,
  `Papers.«arxiv-2409.16866».twoPointSlotGrad`,
  `Papers.«arxiv-2409.16866».twoPointMartingaleSum`: slot-level dual empirical CVaR residual,
  empirical two-point gradient vector, and spherical martingale-difference sum along the utilized
  virtual timeline.
- `Papers.«arxiv-2409.16866».twoPointIterate_mem_shrunkenSet`,
  `Papers.«arxiv-2409.16866».twoPointPlayedPlus_mem_X`,
  `Papers.«arxiv-2409.16866».twoPointPlayedMinus_mem_X`,
  `Papers.«arxiv-2409.16866».twoPointDynamicRegret_le_deterministic`,
  `Papers.«arxiv-2409.16866».twoPointDynamicRegret_common_le_deterministic`: admissibility of all
  played queries and pathwise deterministic regret decompositions for `twoPointDynamicRegret` with
  independent sample batches and with common random samples (Remark 4).
- `Papers.«arxiv-2409.16866».twoPointSlotSpace`,
  `Papers.«arxiv-2409.16866».twoPointSampleSpace`,
  `Papers.«arxiv-2409.16866».twoPointProductMeasure`,
  `Papers.«arxiv-2409.16866».isProbabilityMeasure_twoPointProductMeasure`,
  `Papers.«arxiv-2409.16866».virtualProjSeq_twoPoint_congr`,
  `Papers.«arxiv-2409.16866».twoPointSlotUpdate_invariant`: canonical product sample space and
  virtual-timeline causality invariance under future-slot updates.

## Source correspondence

Corresponds to `3two-point.tex` and `6appendix.tex` in `arXiv:2409.16866v3`:
- `3two-point.tex:93-198` (`\label{eq:DR 2}`, `\label{eq:DR two-point}`,
  `\label{eq:two-point virtual decomposition}`, `\label{eq:empirical error decomposition 2}`):
  two-point dynamic regret reduction, real-to-virtual decomposition, and dual empirical CVaR
  residual.
- `3two-point.tex:225-343` (`\label{eq:two point gradient norm}`,
  `\label{eq:multi-update order 2}`, `\label{eq:gradient decomposition 2}`,
  `\label{eq:two-point projected sum}`, `\label{eq:two-point squared gradient sum}`,
  `\label{eq:virtual order 2}`): pathwise gradient norm bound, Cauchy–Schwarz $R_1$ delay-error
  bound, and $R_2$ projected gradient decomposition.
- `3two-point.tex:419-440` (`\label{remark:common random samples}`): refined pathwise
  deterministic regret decomposition under common random samples.
- `6appendix.tex:47-138` (`\label{lemma:comparator}`): out-of-order comparator path-length bounds
  used in the virtual telescoping inequality.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16866

open MeasureTheory Filter Set
open scoped Pointwise ENNReal NNReal ProbabilityTheory Topology RealInnerProductSpace

/-! ### 1. Dual Empirical Error, Martingale Sum, and Deterministic Regret Decomposition -/

section DeterministicDecomposition

/-- Sum of finite-sample empirical CVaR estimation errors across the two antithetic batches
queried at real slot `s`. -/
def twoPointSlotError {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) (s : Fin T) : ℝ :=
  |empiricalCvar α
      (fun i ↦ J s (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ s) (ξ₁ s i)) -
    cvarCost P α (J s) (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ s)| +
  |empiricalCvar α
      (fun i ↦ J s (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ s) (ξ₂ s i)) -
    cvarCost P α (J s) (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ s)|

lemma twoPointSlotError_def {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (m delays : Fin T → ℕ) (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) :
    twoPointSlotError P X r δ α η x₀ m delays J u ξ₁ ξ₂ = fun s ↦
      |empiricalCvar α
          (fun i ↦ J s (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ s) (ξ₁ s i)) -
        cvarCost P α (J s) (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ s)| +
      |empiricalCvar α
          (fun i ↦ J s (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ s) (ξ₂ s i)) -
        cvarCost P α (J s) (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ s)| := by rfl

@[simp]
theorem twoPointSlotError_apply {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (m delays : Fin T → ℕ) (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) (s : Fin T) :
    twoPointSlotError P X r δ α η x₀ m delays J u ξ₁ ξ₂ s =
      |empiricalCvar α
          (fun i ↦ J s (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ s) (ξ₁ s i)) -
        cvarCost P α (J s) (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ s)| +
      |empiricalCvar α
          (fun i ↦ J s (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ s) (ξ₂ s i)) -
        cvarCost P α (J s) (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ s)| := by rfl

/-- Nonnegativity of `twoPointSlotError`. -/
theorem twoPointSlotError_nonneg {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (m delays : Fin T → ℕ) (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) (s : Fin T) :
    0 ≤ twoPointSlotError P X r δ α η x₀ m delays J u ξ₁ ξ₂ s := by
  rw [twoPointSlotError_apply]; positivity

/-- Slot-`s` empirical two-point CVaR gradient vector. -/
def twoPointSlotGrad {d T : ℕ} {Ξ : Type*} (X : Set (EuclideanSpace ℝ (Fin d)))
    (r δ α η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (m delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) (s : Fin T) : EuclideanSpace ℝ (Fin d) :=
  twoPointGradEst α δ
    (fun i ↦ J s (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ s) (ξ₁ s i))
    (fun i ↦ J s (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ s) (ξ₂ s i))
    (u s : EuclideanSpace ℝ (Fin d))

lemma twoPointSlotGrad_def {d T : ℕ} {Ξ : Type*} (X : Set (EuclideanSpace ℝ (Fin d)))
    (r δ α η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (m delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) :
    twoPointSlotGrad X r δ α η x₀ m delays J u ξ₁ ξ₂ = fun s ↦
      twoPointGradEst α δ
        (fun i ↦ J s (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ s) (ξ₁ s i))
        (fun i ↦ J s (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ s) (ξ₂ s i))
        (u s : EuclideanSpace ℝ (Fin d)) := by rfl

@[simp]
theorem twoPointSlotGrad_apply {d T : ℕ} {Ξ : Type*} (X : Set (EuclideanSpace ℝ (Fin d)))
    (r δ α η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (m delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) (s : Fin T) :
    twoPointSlotGrad X r δ α η x₀ m delays J u ξ₁ ξ₂ s =
      twoPointGradEst α δ
        (fun i ↦ J s (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ s) (ξ₁ s i))
        (fun i ↦ J s (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ s) (ξ₂ s i))
        (u s : EuclideanSpace ℝ (Fin d)) := by rfl

/-- Zero-mean spherical martingale sum along the utilized virtual timeline, pairing the
difference between `smoothedCvarGrad` and the population `twoPointEstimator` against
`x̃_τ - shrunkenPoint r δ (xStar (virtualToReal delays τ).val)`. -/
def twoPointMartingaleSum {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (m delays : Fin T → ℕ) (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) : ℝ :=
  ∑ τ : Fin (totalArrivals delays),
    let s := virtualToReal delays τ
    let xGen := twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ s.val
    let gBar := fun q : Fin T ↦ twoPointGradEst α δ
      (fun i ↦ J q (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ q) (ξ₁ q i))
      (fun i ↦ J q (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ q) (ξ₂ q i))
      (u q : EuclideanSpace ℝ (Fin d))
    let xVirt := virtualProjSeq (shrunkenSet X r δ) η x₀ delays gBar τ.val
    ⟪smoothedCvarGrad P α δ (J s) xGen -
        NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s)) δ xGen
          (u s : EuclideanSpace ℝ (Fin d)),
      xVirt - shrunkenPoint r δ (xStar s.val)⟫

lemma twoPointMartingaleSum_def {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (m delays : Fin T → ℕ) (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ : ∀ t : Fin T, Fin (m t) → Ξ) :
    twoPointMartingaleSum P X r δ α η x₀ m delays J xStar u ξ₁ = fun ξ₂ ↦
      ∑ τ : Fin (totalArrivals delays),
        let s := virtualToReal delays τ
        let xGen := twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ s.val
        let gBar := fun q : Fin T ↦ twoPointGradEst α δ
          (fun i ↦ J q (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ q) (ξ₁ q i))
          (fun i ↦ J q (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ q) (ξ₂ q i))
          (u q : EuclideanSpace ℝ (Fin d))
        let xVirt := virtualProjSeq (shrunkenSet X r δ) η x₀ delays gBar τ.val
        ⟪smoothedCvarGrad P α δ (J s) xGen -
            NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s)) δ xGen
              (u s : EuclideanSpace ℝ (Fin d)),
          xVirt - shrunkenPoint r δ (xStar s.val)⟫ := by rfl

@[simp]
theorem twoPointMartingaleSum_apply {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (m delays : Fin T → ℕ) (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) :
    twoPointMartingaleSum P X r δ α η x₀ m delays J xStar u ξ₁ ξ₂ =
      ∑ τ : Fin (totalArrivals delays),
        let s := virtualToReal delays τ
        let xGen := twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ s.val
        let gBar := fun q : Fin T ↦ twoPointGradEst α δ
          (fun i ↦ J q (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ q) (ξ₁ q i))
          (fun i ↦ J q (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ q) (ξ₂ q i))
          (u q : EuclideanSpace ℝ (Fin d))
        let xVirt := virtualProjSeq (shrunkenSet X r δ) η x₀ delays gBar τ.val
        ⟪smoothedCvarGrad P α δ (J s) xGen -
            NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s)) δ xGen
              (u s : EuclideanSpace ℝ (Fin d)),
          xVirt - shrunkenPoint r δ (xStar s.val)⟫ := by rfl

/-- Every iterate of `twoPointIterate` up to step `T` remains in `shrunkenSet X r δ`. -/
theorem twoPointIterate_mem_shrunkenSet {d T : ℕ} {Ξ : Type*}
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η : ℝ} (hX_cl : IsClosed X)
    (hX_conv : Convex ℝ X) (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ shrunkenSet X r δ)
    (m delays : Fin T → ℕ) (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) {k : ℕ} (hk : k ≤ T) :
    twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ k ∈ shrunkenSet X r δ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X := hball (Metric.mem_closedBall_self hr.le)
  rw [twoPointIterate_eq_virtualProjSeq X r δ α η x₀ m delays J u ξ₁ ξ₂ hk]
  exact virtualProjSeq_mem (shrunkenSet_nonempty h0 r δ) (isClosed_shrunkenSet hX_cl r δ)
    (convex_shrunkenSet hX_conv r δ) η hx₀ delays _ _

/-- Every positive perturbed action `twoPointPlayedPlus` lies in `X`. -/
theorem twoPointPlayedPlus_mem_X {d T : ℕ} {Ξ : Type*}
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η : ℝ} (hX_cl : IsClosed X)
    (hX_conv : Convex ℝ X) (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδr : δ < r) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (m delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) (t : Fin T) :
    twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ t ∈ X := by
  rw [twoPointPlayedPlus_def]
  exact add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0 hδr
    (twoPointIterate_mem_shrunkenSet hX_cl hX_conv hball hr hx₀ m delays J u ξ₁ ξ₂ t.isLt.le)
    (norm_eq_of_mem_sphere (u t)).le

/-- Every negative perturbed action `twoPointPlayedMinus` lies in `X`. -/
theorem twoPointPlayedMinus_mem_X {d T : ℕ} {Ξ : Type*}
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α η : ℝ} (hX_cl : IsClosed X)
    (hX_conv : Convex ℝ X) (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδr : δ < r) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (m delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) (t : Fin T) :
    twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ t ∈ X := by
  rw [twoPointPlayedMinus_def]
  exact sub_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0 hδr
    (twoPointIterate_mem_shrunkenSet hX_cl hX_conv hball hr hx₀ m delays J u ξ₁ ξ₂ t.isLt.le)
    (norm_eq_of_mem_sphere (u t)).le

/-- Uniform deterministic magnitude bound `twoPointSlotError ≤ 4 * U`. -/
theorem twoPointSlotError_le_four_mul {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))}
    {r δ α η U : ℝ} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 ≤ δ)
    (hδr : δ < r) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ shrunkenSet X r δ) (m delays : Fin T → ℕ) (hm_pos : ∀ t : Fin T, 0 < m t)
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) (s : Fin T) :
    twoPointSlotError P X r δ α η x₀ m delays J u ξ₁ ξ₂ s ≤ 4 * U := by
  have hp := twoPointPlayedPlus_mem_X (α := α) (η := η) hX_cl hX_conv hball hr hδ0 hδr hx₀ m
    delays J u ξ₁ ξ₂ s
  have hm := twoPointPlayedMinus_mem_X (α := α) (η := η) hX_cl hX_conv hball hr hδ0 hδr hx₀ m
    delays J u ξ₁ ξ₂ s
  have he1 := abs_empiricalCvar_le (hm_pos s) hα (fun i ↦ hJ_bound s _ hp (ξ₁ s i))
  have hc1 := abs_cvarCost_le (P := P) hU hα (hJ_meas s _ hp).aemeasurable
    (Filter.Eventually.of_forall (hJ_bound s _ hp))
  have he2 := abs_empiricalCvar_le (hm_pos s) hα (fun i ↦ hJ_bound s _ hm (ξ₂ s i))
  have hc2 := abs_cvarCost_le (P := P) hU hα (hJ_meas s _ hm).aemeasurable
    (Filter.Eventually.of_forall (hJ_bound s _ hm))
  rw [twoPointSlotError_apply]
  have d1 := (abs_sub _ _).trans (add_le_add he1 hc1)
  have d2 := (abs_sub _ _).trans (add_le_add he2 hc2)
  linarith

private lemma twoPointDynamicRegret_decomp_core {d T dBar : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {r δ α η D_x U : ℝ} (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r) (hη : 0 < η)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D_x) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) {L₀ : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ shrunkenSet X r δ) (m : Fin T → ℕ)
    {delays : Fin T → ℕ} (hd_le : ∀ t : Fin T, delays t ≤ dBar)
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ : Ξ, |J t x ξ| ≤ U)
    (hJ_conv : ∀ t : Fin T, ∀ ξ : Ξ, ConvexOn ℝ X (fun x ↦ J t x ξ))
    (hJ_lip : ∀ t : Fin T, ∀ ξ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ) X)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)} (hxStar : ∀ t < T, xStar t ∈ X)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) :
    twoPointDynamicRegret P X r δ α η x₀ m delays J xStar u ξ₁ ξ₂ ≤
      (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) + 2 * U * (dBar : ℝ) +
      (L₀ : ℝ) * (∑ τ : Fin (totalArrivals delays),
        ∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
          if hj : j < totalArrivals delays then
            η * ‖twoPointSlotGrad X r δ α η x₀ m delays J u ξ₁ ξ₂
              (virtualToReal delays ⟨j, hj⟩)‖
          else 0) +
      (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar) / (2 * η) +
      (η / 2) * (∑ τ : Fin (totalArrivals delays),
        ‖twoPointSlotGrad X r δ α η x₀ m delays J u ξ₁ ξ₂ (virtualToReal delays τ)‖ ^ 2) +
      ((d : ℝ) * D_x / (2 * δ)) *
        (∑ τ : Fin (totalArrivals delays),
          twoPointSlotError P X r δ α η x₀ m delays J u ξ₁ ξ₂ (virtualToReal delays τ)) +
      twoPointMartingaleSum P X r δ α η x₀ m delays J xStar u ξ₁ ξ₂ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X := hball (Metric.mem_closedBall_self hr.le)
  set C := shrunkenSet X r δ
  have hCne := shrunkenSet_nonempty h0 r δ
  have hCcl := isClosed_shrunkenSet hX_cl r δ
  have hC := convex_shrunkenSet hX_conv r δ
  have hJ_int : ∀ t : Fin T, ∀ x ∈ X, Integrable (J t x) P := fun t x hx ↦
    (integrable_const U).mono' (hJ_meas t x hx).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact hJ_bound t x hx ξ)
  have hC_conv : ∀ t : Fin T, ConvexOn ℝ X (cvarCost P α (J t)) := fun t ↦
    convexOn_cvarCost hX_conv hα (hJ_int t) (Filter.Eventually.of_forall (hJ_conv t))
  obtain ⟨hC_lip, hC_bound⟩ := cvarCost_lip_bound (P := P) hα hU hJ_meas hJ_bound hJ_lip
  let xSeq := twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂
  let gBar := twoPointSlotGrad X r δ α η x₀ m delays J u ξ₁ ξ₂
  let xVirt := virtualProjSeq C η x₀ delays gBar
  let err := twoPointSlotError P X r δ α η x₀ m delays J u ξ₁ ξ₂
  have hx_mem : ∀ s : Fin T, xSeq s.val ∈ C := fun s ↦
    twoPointIterate_mem_shrunkenSet hX_cl hX_conv hball hr hx₀ m delays J u ξ₁ ξ₂ s.isLt.le
  have hxVirt_mem : ∀ k, xVirt k ∈ C := virtualProjSeq_mem hCne hCcl hC η hx₀ delays gBar
  have hstep1 : twoPointDynamicRegret P X r δ α η x₀ m delays J xStar u ξ₁ ξ₂ ≤
      (∑ t : Fin T, (smoothedCvar P α δ (J t) (xSeq t.val) -
        smoothedCvar P α δ (J t) (shrunkenPoint r δ (xStar t.val)))) +
        (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) := by
    rw [twoPointDynamicRegret_def]
    calc ∑ t : Fin T, ((cvarCost P α (J t) (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ t) +
            cvarCost P α (J t) (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ t)) / 2 -
            cvarCost P α (J t) (xStar t.val))
        ≤ ∑ t : Fin T, ((smoothedCvar P α δ (J t) (xSeq t.val) - smoothedCvar P α δ (J t)
            (shrunkenPoint r δ (xStar t.val))) + (3 + D_x / r) * δ * (L₀ : ℝ)) :=
          Finset.sum_le_sum fun t _ ↦ by
            rw [twoPointPlayedPlus_def, twoPointPlayedMinus_def]
            exact cvarCost_twoPoint_avg_sub_le_smoothedCvar hX_conv hball hr hδ0.le hδr hdiam
              (hC_lip t) (hx_mem t) (norm_eq_of_mem_sphere (u t)).le (hxStar t.val t.isLt)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  set L := totalArrivals delays
  let yVirt : Fin L → EuclideanSpace ℝ (Fin d) := fun τ ↦
    shrunkenPoint r δ (xStar (virtualToReal delays τ).val)
  have hyVirt_mem : ∀ τ : Fin L, yVirt τ ∈ C := fun τ ↦
    shrunkenPoint_mem_shrunkenSet hX_conv h0 hr hδ0.le hδr (hxStar _ (virtualToReal delays τ).isLt)
  have hstep2 : (∑ t : Fin T, (smoothedCvar P α δ (J t) (xSeq t.val) -
        smoothedCvar P α δ (J t) (shrunkenPoint r δ (xStar t.val)))) ≤
      (∑ τ : Fin L, ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ))
        (xSeq (virtualToReal delays τ).val), xSeq (virtualToReal delays τ).val - xVirt τ.val⟫) +
      (∑ τ : Fin L, ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ))
        (xSeq (virtualToReal delays τ).val), xVirt τ.val - yVirt τ⟫) + 2 * U * (dBar : ℝ) := by
    have hvirt := sum_sub_virtualToReal_le hd_le hU
      (f := fun t : Fin T ↦ smoothedCvar P α δ (J t) (xSeq t.val))
      (g := fun t : Fin T ↦ smoothedCvar P α δ (J t) (shrunkenPoint r δ (xStar t.val)))
      (fun t ↦ abs_smoothedCvar_le hX_conv hball hr hδ0.le hδr (hC_bound t) (hx_mem t))
      (fun t ↦ abs_smoothedCvar_le hX_conv hball hr hδ0.le hδr (hC_bound t)
        (shrunkenPoint_mem_shrunkenSet hX_conv h0 hr hδ0.le hδr (hxStar t.val t.isLt)))
    have hgrad_le : (∑ τ : Fin L, (smoothedCvar P α δ (J (virtualToReal delays τ))
        (xSeq (virtualToReal delays τ).val) - smoothedCvar P α δ (J (virtualToReal delays τ))
        (yVirt τ))) ≤
        (∑ τ : Fin L, ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ))
          (xSeq (virtualToReal delays τ).val), xSeq (virtualToReal delays τ).val - xVirt τ.val⟫) +
        (∑ τ : Fin L, ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ))
          (xSeq (virtualToReal delays τ).val), xVirt τ.val - yVirt τ⟫) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun τ _ ↦ ?_
      set s := virtualToReal delays τ
      have hsub := smoothedCvar_sub_le_inner_smoothedCvarGrad hd hX_conv hball hr hδ0 hδr
        (hC_conv s) (hC_lip s) (hx_mem s) (hyVirt_mem τ)
      rwa [show xSeq s.val - yVirt τ = (xSeq s.val - xVirt τ.val) + (xVirt τ.val - yVirt τ) by abel,
        inner_add_right] at hsub
    linarith
  have hR1 : (∑ τ : Fin L, ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ))
      (xSeq (virtualToReal delays τ).val), xSeq (virtualToReal delays τ).val - xVirt τ.val⟫) ≤
      (L₀ : ℝ) * ∑ τ : Fin L,
        ∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
          if hj : j < L then η * ‖gBar (virtualToReal delays ⟨j, hj⟩)‖ else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    set s := virtualToReal delays τ
    have hcs : ⟪smoothedCvarGrad P α δ (J s) (xSeq s.val), xSeq s.val - xVirt τ.val⟫ ≤
        (L₀ : ℝ) * ‖xSeq s.val - xVirt τ.val‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (norm_smoothedCvarGrad_le hd hX_conv hball hr hδ0 hδr (hC_lip s) (hx_mem s))
        (norm_nonneg _))
    have hcum := cumArrivals_virtualToReal_le delays τ
    have hmis := norm_sub_virtualProjSeq_le hCne hCcl hC hη.le hx₀ delays gBar hcum τ.isLt.le
    have hx_virt : xSeq s.val = virtualProjSeq C η x₀ delays gBar (cumArrivals delays s.val) := by
      change twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ s.val =
        virtualProjSeq (shrunkenSet X r δ) η x₀ delays
          (twoPointSlotGrad X r δ α η x₀ m delays J u ξ₁ ξ₂) (cumArrivals delays s.val)
      rw [twoPointSlotGrad_def]
      exact twoPointIterate_eq_virtualProjSeq X r δ α η x₀ m delays J u ξ₁ ξ₂ s.isLt.le
    rw [← hx_virt] at hmis
    exact hcs.trans (mul_le_mul_of_nonneg_left hmis (NNReal.coe_nonneg L₀))
  let gTrue : Fin T → EuclideanSpace ℝ (Fin d) := fun s ↦
    NonsmoothOptimization.twoPointEstimator (cvarCost P α (J s)) δ (xSeq s.val)
      (u s : EuclideanSpace ℝ (Fin d))
  have hsum_decomp : (∑ τ : Fin L, ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ))
      (xSeq (virtualToReal delays τ).val), xVirt τ.val - yVirt τ⟫) =
      twoPointMartingaleSum P X r δ α η x₀ m delays J xStar u ξ₁ ξ₂ +
      (∑ τ : Fin L, ⟪gTrue (virtualToReal delays τ) - gBar (virtualToReal delays τ),
        xVirt τ.val - yVirt τ⟫) +
      (∑ τ : Fin L, ⟪gBar (virtualToReal delays τ), xVirt τ.val - yVirt τ⟫) := by
    rw [twoPointMartingaleSum_apply, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    change ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ)) (xSeq (virtualToReal delays τ).val),
          xVirt τ.val - yVirt τ⟫ =
        ⟪smoothedCvarGrad P α δ (J (virtualToReal delays τ)) (xSeq (virtualToReal delays τ).val) -
          gTrue (virtualToReal delays τ), xVirt τ.val - yVirt τ⟫ +
        ⟪gTrue (virtualToReal delays τ) - gBar (virtualToReal delays τ),
          xVirt τ.val - yVirt τ⟫ +
        ⟪gBar (virtualToReal delays τ), xVirt τ.val - yVirt τ⟫
    rw [← inner_add_left, ← inner_add_left]; congr 1; abel
  have hR22 : (∑ τ : Fin L, ⟪gTrue (virtualToReal delays τ) - gBar (virtualToReal delays τ),
      xVirt τ.val - yVirt τ⟫) ≤
      ((d : ℝ) * D_x / (2 * δ)) * ∑ τ : Fin L, err (virtualToReal delays τ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun τ _ ↦ ?_
    set s := virtualToReal delays τ
    have hu1 : ‖(u s : EuclideanSpace ℝ (Fin d))‖ = 1 := norm_eq_of_mem_sphere (u s)
    have hsub := twoPointGradEst_sub_true P α δ (J s) (xSeq s.val)
      (fun i ↦ J s (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ s) (ξ₁ s i))
      (fun i ↦ J s (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ s) (ξ₂ s i))
      (u s : EuclideanSpace ℝ (Fin d))
    have hnorm_diff : ‖gTrue s - gBar s‖ ≤ (d : ℝ) / (2 * δ) * err s := by
      simp only [gBar, twoPointSlotGrad, gTrue] at hsub ⊢
      rw [hsub, sub_add_cancel_left, norm_neg, norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) / (2 * δ))]
      dsimp only [err]
      rw [twoPointSlotError_apply, twoPointPlayedPlus_def, twoPointPlayedMinus_def]
      gcongr; exact abs_sub _ _
    have hdiam_τ := hdiam _ (shrunkenSet_subset X r δ (hxVirt_mem τ.val)) _
      (shrunkenSet_subset X r δ (hyVirt_mem τ))
    have hnn := mul_nonneg (by positivity : 0 ≤ (d : ℝ) / (2 * δ))
      (twoPointSlotError_nonneg P X r δ α η x₀ m delays J u ξ₁ ξ₂ s)
    exact (real_inner_le_norm _ _).trans ((mul_le_mul hnorm_diff hdiam_τ (norm_nonneg _)
      hnn).trans_eq (by ring))
  have hsum_ogd : (∑ τ : Fin L, ⟪gBar (virtualToReal delays τ), xVirt τ.val - yVirt τ⟫) ≤
      (∑ τ : Fin L, (‖xVirt τ.val - yVirt τ‖ ^ 2 - ‖xVirt (τ.val + 1) - yVirt τ‖ ^ 2) / (2 * η)) +
      (η / 2) * ∑ τ : Fin L, ‖gBar (virtualToReal delays τ)‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    have hgd := virtualProj_gd_step_le hCne hCcl hC hη (xVirt τ.val) (gBar (virtualToReal delays τ))
      (hyVirt_mem τ)
    rwa [← virtualProjSeq_succ_of_lt C η x₀ delays gBar τ.isLt] at hgd
  have htele := sum_telescoping_virtualProjSeq_le hX_cl hX_conv hball hr hδ0.le hδr hη hdiam
    hx₀ hd_le gBar hxStar
  dsimp only [gBar, err] at hR1 hR22 hsum_ogd htele
  linarith

/-- Deterministic pathwise upper bound on `twoPointDynamicRegret` for any `(u, ξ₁, ξ₂)`,
decomposing regret into smoothing and shrunken-comparator bias, unreceived horizon-tail batches,
delayed state mismatch with Cauchy–Schwarz empirical-error coupling, telescoping comparator
path-length, population and empirical gradient second moments, linear empirical gradient error, and
`twoPointMartingaleSum` (`3two-point.tex:225-343`). -/
theorem twoPointDynamicRegret_le_deterministic {d T dBar : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {r δ α η D_x U : ℝ} (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r) (hη : 0 < η)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D_x) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) {L₀ : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ shrunkenSet X r δ) (m : Fin T → ℕ)
    {delays : Fin T → ℕ} (hd_le : ∀ t : Fin T, delays t ≤ dBar)
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ : Ξ, |J t x ξ| ≤ U)
    (hJ_conv : ∀ t : Fin T, ∀ ξ : Ξ, ConvexOn ℝ X (fun x ↦ J t x ξ))
    (hJ_lip : ∀ t : Fin T, ∀ ξ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ) X)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)} (hxStar : ∀ t < T, xStar t ∈ X)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ) :
    twoPointDynamicRegret P X r δ α η x₀ m delays J xStar u ξ₁ ξ₂ ≤
      (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) + 2 * U * (dBar : ℝ) +
      (L₀ : ℝ) ^ 2 * (d : ℝ) * η * cumulativeDelay delays +
      ((L₀ : ℝ) * (d : ℝ) * η / (2 * δ)) *
        Real.sqrt (2 * (dBar : ℝ) * cumulativeDelay delays *
          ∑ τ : Fin (totalArrivals delays),
            twoPointSlotError P X r δ α η x₀ m delays J u ξ₁ ξ₂ (virtualToReal delays τ) ^ 2) +
      (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar) / (2 * η) +
      η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 * (T : ℝ) +
      (η * (d : ℝ) ^ 2 / (4 * δ ^ 2)) *
        (∑ τ : Fin (totalArrivals delays),
          twoPointSlotError P X r δ α η x₀ m delays J u ξ₁ ξ₂ (virtualToReal delays τ) ^ 2) +
      ((d : ℝ) * D_x / (2 * δ)) *
        (∑ τ : Fin (totalArrivals delays),
          twoPointSlotError P X r δ α η x₀ m delays J u ξ₁ ξ₂ (virtualToReal delays τ)) +
      twoPointMartingaleSum P X r δ α η x₀ m delays J xStar u ξ₁ ξ₂ := by
  have hbase := twoPointDynamicRegret_decomp_core (P := P) hd hX_cl hX_conv hball hr hδ0 hδr hη
    hdiam hα hU hx₀ m hd_le hJ_meas hJ_bound hJ_conv hJ_lip hxStar u ξ₁ ξ₂
  obtain ⟨hC_lip, _⟩ := cvarCost_lip_bound (P := P) hα hU hJ_meas hJ_bound hJ_lip
  set L := totalArrivals delays
  let xSeq := twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂
  let gBar := twoPointSlotGrad X r δ α η x₀ m delays J u ξ₁ ξ₂
  let err := twoPointSlotError P X r δ α η x₀ m delays J u ξ₁ ξ₂
  have hx_mem : ∀ s : Fin T, xSeq s.val ∈ shrunkenSet X r δ := fun s ↦
    twoPointIterate_mem_shrunkenSet hX_cl hX_conv hball hr hx₀ m delays J u ξ₁ ξ₂ s.isLt.le
  have hgBar_norm : ∀ s : Fin T,
      ‖gBar s‖ ≤ (L₀ : ℝ) * (d : ℝ) + (d : ℝ) / (2 * δ) * err s := fun s ↦ by
    have hp_mem : xSeq s.val + δ • (u s : EuclideanSpace ℝ (Fin d)) ∈ X :=
      add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0.le hδr (hx_mem s)
        (norm_eq_of_mem_sphere (u s)).le
    have hm_mem : xSeq s.val - δ • (u s : EuclideanSpace ℝ (Fin d)) ∈ X :=
      sub_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0.le hδr (hx_mem s)
        (norm_eq_of_mem_sphere (u s)).le
    have h := norm_twoPointGradEst_le hδ0 (hC_lip s) (norm_eq_of_mem_sphere (u s)) hp_mem hm_mem
      (fun i ↦ J s (twoPointPlayedPlus X r δ α η x₀ m delays J u ξ₁ ξ₂ s) (ξ₁ s i))
      (fun i ↦ J s (twoPointPlayedMinus X r δ α η x₀ m delays J u ξ₁ ξ₂ s) (ξ₂ s i))
    simpa [gBar, twoPointSlotGrad, err, twoPointSlotError_apply, twoPointPlayedPlus_def,
      twoPointPlayedMinus_def, xSeq] using h
  have hR1 : (L₀ : ℝ) * (∑ τ : Fin L,
        ∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
          if hj : j < L then η * ‖gBar (virtualToReal delays ⟨j, hj⟩)‖ else 0) ≤
      (L₀ : ℝ) ^ 2 * (d : ℝ) * η * cumulativeDelay delays +
      ((L₀ : ℝ) * (d : ℝ) * η / (2 * δ)) *
        Real.sqrt (2 * (dBar : ℝ) * cumulativeDelay delays *
          ∑ τ : Fin L, err (virtualToReal delays τ) ^ 2) := by
    have hpt : ∀ τ : Fin L,
        (∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
          if hj : j < L then η * ‖gBar (virtualToReal delays ⟨j, hj⟩)‖ else 0) ≤
        η * (L₀ : ℝ) * (d : ℝ) * (virtualDelayShift delays τ : ℝ) +
        (η * (d : ℝ) / (2 * δ)) *
          ∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
            if hj : j < L then err (virtualToReal delays ⟨j, hj⟩) else 0 := fun τ ↦ by
      have hcum := cumArrivals_virtualToReal_le delays τ
      have hc : (∑ _j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
            η * (L₀ : ℝ) * (d : ℝ)) =
          η * (L₀ : ℝ) * (d : ℝ) * (virtualDelayShift delays τ : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, virtualDelayShift_apply,
          Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ← Nat.cast_sub hcum]
        ring
      rw [← hc, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjL : j < L := lt_trans (Finset.mem_Ico.mp hj).2 τ.isLt
      rw [dite_eq_left hjL, dite_eq_left hjL]
      have hg := mul_le_mul_of_nonneg_left (hgBar_norm (virtualToReal delays ⟨j, hjL⟩)) hη.le
      rw [mul_add] at hg; exact hg.trans_eq (by ring)
    have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) ↦ hpt τ
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hcs := sum_Ico_cumArrivals_virtualToReal_le_sqrt hd_le
      (w := fun j : Fin L ↦ err (virtualToReal delays j))
      (fun j ↦ twoPointSlotError_nonneg P X r δ α η x₀ m delays J u ξ₁ ξ₂ _)
    have hdelay_eq : (L₀ : ℝ) * (η * (L₀ : ℝ) * (d : ℝ) *
          ∑ τ : Fin L, (virtualDelayShift delays τ : ℝ)) =
        (L₀ : ℝ) ^ 2 * (d : ℝ) * η * cumulativeDelay delays := by
      rw [cumulativeDelay_def]; ring
    have hcoeff_eq : (L₀ : ℝ) * (η * (d : ℝ) / (2 * δ)) = (L₀ : ℝ) * (d : ℝ) * η / (2 * δ) := by
      ring
    calc (L₀ : ℝ) * (∑ τ : Fin L,
          ∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
            if hj : j < L then η * ‖gBar (virtualToReal delays ⟨j, hj⟩)‖ else 0)
        ≤ (L₀ : ℝ) * (η * (L₀ : ℝ) * (d : ℝ) * ∑ τ : Fin L, (virtualDelayShift delays τ : ℝ) +
            (η * (d : ℝ) / (2 * δ)) * ∑ τ : Fin L,
              ∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
                if hj : j < L then err (virtualToReal delays ⟨j, hj⟩) else 0) :=
          mul_le_mul_of_nonneg_left hsum (NNReal.coe_nonneg L₀)
      _ = (L₀ : ℝ) ^ 2 * (d : ℝ) * η * cumulativeDelay delays +
            ((L₀ : ℝ) * (d : ℝ) * η / (2 * δ)) * ∑ τ : Fin L,
              ∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
                if hj : j < L then err (virtualToReal delays ⟨j, hj⟩) else 0 := by
          rw [mul_add, hdelay_eq, ← mul_assoc, hcoeff_eq]
      _ ≤ (L₀ : ℝ) ^ 2 * (d : ℝ) * η * cumulativeDelay delays +
            ((L₀ : ℝ) * (d : ℝ) * η / (2 * δ)) *
              Real.sqrt (2 * (dBar : ℝ) * cumulativeDelay delays *
                ∑ j : Fin L, err (virtualToReal delays j) ^ 2) := by
          gcongr
  have hsum_sq : (η / 2) * ∑ τ : Fin L, ‖gBar (virtualToReal delays τ)‖ ^ 2 ≤
      η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 * (T : ℝ) +
        (η * (d : ℝ) ^ 2 / (4 * δ ^ 2)) * ∑ τ : Fin L, err (virtualToReal delays τ) ^ 2 := by
    have hpt : (∑ τ : Fin L, (η / 2) * ‖gBar (virtualToReal delays τ)‖ ^ 2) ≤
        ∑ τ : Fin L, (η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 +
          (η * (d : ℝ) ^ 2 / (4 * δ ^ 2)) * err (virtualToReal delays τ) ^ 2) := by
      refine Finset.sum_le_sum fun τ _ ↦ ?_
      set A := (L₀ : ℝ) * (d : ℝ)
      set B := (d : ℝ) / (2 * δ) * err (virtualToReal delays τ)
      have hsq : ‖gBar (virtualToReal delays τ)‖ ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (hgBar_norm _) 2).trans (by nlinarith [sq_nonneg (A - B)])
      exact (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ η / 2)).trans_eq
        (by simp only [A, B]; field_simp [hδ0.ne']; ring)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hpt
    have hpop : (L : ℝ) * (η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2) ≤
        η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 * (T : ℝ) :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (totalArrivals_le_horizon delays))
        (by positivity : 0 ≤ η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2)).trans_eq (by ring)
    rw [Finset.mul_sum]
    calc ∑ τ : Fin L, (η / 2) * ‖gBar (virtualToReal delays τ)‖ ^ 2
        ≤ (L : ℝ) * (η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2) +
            ∑ τ : Fin L, (η * (d : ℝ) ^ 2 / (4 * δ ^ 2)) * err (virtualToReal delays τ) ^ 2 := hpt
      _ ≤ η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 * (T : ℝ) +
            (η * (d : ℝ) ^ 2 / (4 * δ ^ 2)) * ∑ τ : Fin L, err (virtualToReal delays τ) ^ 2 := by
          rw [Finset.mul_sum]; exact add_le_add hpop le_rfl
  dsimp only [gBar, err] at hR1 hsum_sq; linarith

/-- Refined deterministic pathwise upper bound on `twoPointDynamicRegret` when both perturbed
queries share common random samples `ξ : ∀ t : Fin T, Fin (m t) → Ξ` (Remark 4,
`3two-point.tex:419-440`). By `norm_twoPointGradEst_common_le`, the pathwise gradient norm is
bounded by `(L₀ : ℝ) * (d : ℝ)` without empirical CVaR residuals, eliminating both the
delayed empirical-error cross term in $R_1$ and the squared empirical-error variance term in
$R_2$. -/
theorem twoPointDynamicRegret_common_le_deterministic {d T dBar : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {r δ α η D_x U : ℝ} (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r) (hη : 0 < η)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D_x) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) {L₀ : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ shrunkenSet X r δ) (m : Fin T → ℕ)
    (hm_pos : ∀ t : Fin T, 0 < m t) {delays : Fin T → ℕ} (hd_le : ∀ t : Fin T, delays t ≤ dBar)
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_conv : ∀ t : Fin T, ∀ ξ₀ : Ξ, ConvexOn ℝ X (fun x ↦ J t x ξ₀))
    (hJ_lip : ∀ t : Fin T, ∀ ξ₀ : Ξ, LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)} (hxStar : ∀ t < T, xStar t ∈ X)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ : ∀ t : Fin T, Fin (m t) → Ξ) :
    twoPointDynamicRegret P X r δ α η x₀ m delays J xStar u ξ ξ ≤
      (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) + 2 * U * (dBar : ℝ) +
      (L₀ : ℝ) ^ 2 * (d : ℝ) * η * cumulativeDelay delays +
      (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar) / (2 * η) +
      (η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 / 2) * (T : ℝ) +
      ((d : ℝ) * D_x / (2 * δ)) *
        (∑ τ : Fin (totalArrivals delays),
          twoPointSlotError P X r δ α η x₀ m delays J u ξ ξ (virtualToReal delays τ)) +
      twoPointMartingaleSum P X r δ α η x₀ m delays J xStar u ξ ξ := by
  have hbase := twoPointDynamicRegret_decomp_core (P := P) hd hX_cl hX_conv hball hr hδ0 hδr hη
    hdiam hα hU hx₀ m hd_le hJ_meas hJ_bound hJ_conv hJ_lip hxStar u ξ ξ
  set L := totalArrivals delays
  let gBar := twoPointSlotGrad X r δ α η x₀ m delays J u ξ ξ
  have hgBar_norm : ∀ s : Fin T, ‖gBar s‖ ≤ (L₀ : ℝ) * (d : ℝ) := fun s ↦ by
    have hp_mem : twoPointPlayedPlus X r δ α η x₀ m delays J u ξ ξ s ∈ X :=
      twoPointPlayedPlus_mem_X hX_cl hX_conv hball hr hδ0.le hδr hx₀ m delays J u ξ ξ s
    have hm_mem : twoPointPlayedMinus X r δ α η x₀ m delays J u ξ ξ s ∈ X :=
      twoPointPlayedMinus_mem_X hX_cl hX_conv hball hr hδ0.le hδr hx₀ m delays J u ξ ξ s
    rw [twoPointPlayedPlus_def] at hp_mem
    rw [twoPointPlayedMinus_def] at hm_mem
    have h := norm_twoPointGradEst_common_le (hm_pos s) hδ0 hα (hJ_lip s)
      (norm_eq_of_mem_sphere (u s)) hp_mem hm_mem (ξ s)
    simpa [gBar, twoPointSlotGrad_apply, twoPointPlayedPlus_def, twoPointPlayedMinus_def] using h
  have hR1 : (L₀ : ℝ) * (∑ τ : Fin L,
        ∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
          if hj : j < L then η * ‖gBar (virtualToReal delays ⟨j, hj⟩)‖ else 0) ≤
      (L₀ : ℝ) ^ 2 * (d : ℝ) * η * cumulativeDelay delays := by
    have hpt : ∀ τ : Fin L,
        (∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
          if hj : j < L then η * ‖gBar (virtualToReal delays ⟨j, hj⟩)‖ else 0) ≤
        η * (L₀ : ℝ) * (d : ℝ) * (virtualDelayShift delays τ : ℝ) := fun τ ↦ by
      have hcum := cumArrivals_virtualToReal_le delays τ
      have hc : (∑ _j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
            η * (L₀ : ℝ) * (d : ℝ)) =
          η * (L₀ : ℝ) * (d : ℝ) * (virtualDelayShift delays τ : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, virtualDelayShift_apply,
          Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ← Nat.cast_sub hcum]
        ring
      rw [← hc]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjL : j < L := lt_trans (Finset.mem_Ico.mp hj).2 τ.isLt
      rw [dite_eq_left hjL]
      exact (mul_le_mul_of_nonneg_left (hgBar_norm (virtualToReal delays ⟨j, hjL⟩)) hη.le).trans_eq
        (by ring)
    calc (L₀ : ℝ) * (∑ τ : Fin L,
          ∑ j ∈ Finset.Ico (cumArrivals delays (virtualToReal delays τ).val) τ.val,
            if hj : j < L then η * ‖gBar (virtualToReal delays ⟨j, hj⟩)‖ else 0)
        ≤ (L₀ : ℝ) * ∑ τ : Fin L, η * (L₀ : ℝ) * (d : ℝ) * (virtualDelayShift delays τ : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦ hpt τ) (NNReal.coe_nonneg L₀)
      _ = (L₀ : ℝ) ^ 2 * (d : ℝ) * η * cumulativeDelay delays := by
          rw [← Finset.mul_sum, cumulativeDelay_def]; ring
  have hsum_sq : (η / 2) * ∑ τ : Fin L, ‖gBar (virtualToReal delays τ)‖ ^ 2 ≤
      (η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 / 2) * (T : ℝ) := by
    calc (η / 2) * ∑ τ : Fin L, ‖gBar (virtualToReal delays τ)‖ ^ 2
        ≤ (η / 2) * ∑ _τ : Fin L, ((L₀ : ℝ) * (d : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hgBar_norm (virtualToReal delays τ)) 2)
              (by positivity)
      _ = (L : ℝ) * (η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 / 2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ (T : ℝ) * (η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (totalArrivals_le_horizon delays))
            (by positivity)
      _ = (η * (L₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 / 2) * (T : ℝ) := by ring
  dsimp only [gBar] at hR1 hsum_sq; linarith

end DeterministicDecomposition

/-! ### 2. Canonical Product Space and Virtual-Timeline Causality Invariance -/

section ProductSpaceAndCausality

/-- Factor space at real slot `t` of the canonical two-point product sample space. -/
abbrev twoPointSlotSpace (d : ℕ) (Ξ : Type*) (m_t : ℕ) : Type _ :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ((Fin m_t → Ξ) × (Fin m_t → Ξ))

/-- Canonical product sample space across `t : Fin T` for the two-point algorithm. -/
abbrev twoPointSampleSpace (d T : ℕ) (Ξ : Type*) (m : Fin T → ℕ) : Type _ :=
  ∀ t : Fin T, twoPointSlotSpace d Ξ (m t)

/-- Canonical product probability measure across uniform spherical directions and dual sample
batches `(ξ₁, ξ₂)`. -/
def twoPointProductMeasure (d : ℕ) {T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) (m : Fin T → ℕ) : Measure (twoPointSampleSpace d T Ξ m) :=
  Measure.pi fun t : Fin T ↦
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
      ((Measure.pi fun _ : Fin (m t) ↦ P).prod (Measure.pi fun _ : Fin (m t) ↦ P))

lemma twoPointProductMeasure_def (d : ℕ) {T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (P : Measure Ξ) (m : Fin T → ℕ) :
    twoPointProductMeasure d P m =
      Measure.pi fun t : Fin T ↦
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
          ((Measure.pi fun _ : Fin (m t) ↦ P).prod (Measure.pi fun _ : Fin (m t) ↦ P)) := by rfl

/-- The canonical product measure `twoPointProductMeasure` is a probability measure whenever
`1 ≤ d` and `P` is a probability measure. -/
theorem isProbabilityMeasure_twoPointProductMeasure {d T : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P] (m : Fin T → ℕ) :
    IsProbabilityMeasure (twoPointProductMeasure d P m) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  rw [twoPointProductMeasure_def]; infer_instance

/-- Prefix congruence along `virtualTimeline delays` for `twoPointIterate`. -/
theorem virtualProjSeq_twoPoint_congr {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    {u u' : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ₁ ξ₁' ξ₂ ξ₂' : ∀ t : Fin T, Fin (m t) → Ξ} {n : ℕ} (hn : n ≤ totalArrivals delays)
    (h : ∀ (j : ℕ) (hj : j < totalArrivals delays), j < n →
      u' (virtualToReal delays ⟨j, hj⟩) = u (virtualToReal delays ⟨j, hj⟩) ∧
      ξ₁' (virtualToReal delays ⟨j, hj⟩) = ξ₁ (virtualToReal delays ⟨j, hj⟩) ∧
      ξ₂' (virtualToReal delays ⟨j, hj⟩) = ξ₂ (virtualToReal delays ⟨j, hj⟩)) :
    virtualProjSeq (shrunkenSet X r δ) η x₀ delays
        (twoPointSlotGrad X r δ α η x₀ m delays J u' ξ₁' ξ₂') n =
      virtualProjSeq (shrunkenSet X r δ) η x₀ delays
        (twoPointSlotGrad X r δ α η x₀ m delays J u ξ₁ ξ₂) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      have hk_lt : k < totalArrivals delays := Nat.lt_of_succ_le hn
      rw [virtualProjSeq_succ_of_lt _ _ _ _ _ hk_lt, virtualProjSeq_succ_of_lt _ _ _ _ _ hk_lt]
      have hprev := ih k (Nat.lt_succ_self k) (Nat.le_of_lt hk_lt)
        (fun j hj hjk ↦ h j hj (Nat.lt_succ_of_lt hjk))
      set s := virtualToReal delays ⟨k, hk_lt⟩
      have hs_eq := h k hk_lt (Nat.lt_succ_self k)
      have hcum : cumArrivals delays s.val ≤ k := cumArrivals_virtualToReal_le delays ⟨k, hk_lt⟩
      have hx_eq : twoPointIterate X r δ α η x₀ m delays J u' ξ₁' ξ₂' s.val =
          twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ s.val := by
        rw [twoPointIterate_eq_virtualProjSeq X r δ α η x₀ m delays J u' ξ₁' ξ₂'
            (le_of_lt s.isLt),
          twoPointIterate_eq_virtualProjSeq X r δ α η x₀ m delays J u ξ₁ ξ₂ (le_of_lt s.isLt)]
        exact ih (cumArrivals delays s.val) (Nat.lt_succ_of_le hcum)
          (hcum.trans (Nat.le_of_lt hk_lt))
          (fun j hj hjc ↦ h j hj (Nat.lt_succ_of_le (le_trans (le_of_lt hjc) hcum)))
      rw [hprev]; congr 2
      dsimp only [twoPointSlotGrad]
      rw [twoPointPlayedPlus_def, twoPointPlayedPlus_def,
        twoPointPlayedMinus_def, twoPointPlayedMinus_def, hx_eq, hs_eq.1, hs_eq.2.1, hs_eq.2.2]

/-- Real-slot causality invariance: for every `k ≤ s.val + delays s` with `k ≤ T`,
`twoPointIterate` at step `k` is invariant under updating `(u, ξ₁, ξ₂)` at slot `s`. -/
theorem twoPointSlotUpdate_invariant {d T : ℕ} {Ξ : Type*}
    (X : Set (EuclideanSpace ℝ (Fin d))) (r δ α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m delays : Fin T → ℕ)
    (J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (u : Fin T → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ξ₁ ξ₂ : ∀ t : Fin T, Fin (m t) → Ξ)
    (s : Fin T) (u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (b₁ b₂ : Fin (m s) → Ξ) {k : ℕ} (hk : k ≤ s.val + delays s) (hkT : k ≤ T) :
    twoPointIterate X r δ α η x₀ m delays J
        (Function.update u s u₀) (Function.update ξ₁ s b₁) (Function.update ξ₂ s b₂) k =
      twoPointIterate X r δ α η x₀ m delays J u ξ₁ ξ₂ k := by
  rw [twoPointIterate_eq_virtualProjSeq X r δ α η x₀ m delays J _ _ _ hkT,
    twoPointIterate_eq_virtualProjSeq X r δ α η x₀ m delays J _ _ _ hkT]
  have hcum_le : cumArrivals delays k ≤ totalArrivals delays := by
    rw [← cumArrivals_horizon]; exact cumArrivals_mono delays hkT
  refine virtualProjSeq_twoPoint_congr X r δ α η x₀ m delays J hcum_le fun j hj hjk ↦ ?_
  set q := virtualToReal delays ⟨j, hj⟩
  have hq_mem : q ∈ ((List.finRange T).take k).flatMap (sortedArrivals delays) := by
    have htake : (virtualTimeline delays).take (cumArrivals delays k) =
        ((List.finRange T).take k).flatMap (sortedArrivals delays) := by
      rw [show virtualTimeline delays =
          ((List.finRange T).take k).flatMap (sortedArrivals delays) ++
            ((List.finRange T).drop k).flatMap (sortedArrivals delays) by
          rw [virtualTimeline_def, ← List.flatMap_append, List.take_append_drop],
        cumArrivals_def, List.take_left]
    rw [← htake, List.mem_take_iff_getElem]
    exact ⟨j, by rw [← totalArrivals_def]; exact lt_min hjk hj, by simp [q, virtualToReal_def]⟩
  rcases List.mem_flatMap.mp hq_mem with ⟨t, ht, hqt⟩
  obtain ⟨idx, hidx, rfl⟩ := List.mem_take_iff_getElem.mp ht
  simp only [List.length_finRange, List.getElem_finRange] at hidx hqt
  have hidx_lt : idx < k := lt_of_lt_of_le hidx (Nat.min_le_left _ _)
  have hq_arr : q.val + delays q = idx := by simpa using mem_sortedArrivals_iff.mp hqt
  have hne : q ≠ s := by intro h; subst h; omega
  exact ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _,
    Function.update_of_ne hne _ _⟩

end ProductSpaceAndCausality

end Papers.arxiv_2409_16866
