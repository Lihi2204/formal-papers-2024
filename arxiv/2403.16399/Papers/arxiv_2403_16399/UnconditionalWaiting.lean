module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Fackrell, Hritika Gupta, Peter G.
   Taylor, "Performance Evaluation of Small Call Centres in a Transient Regime",
   arXiv:2403.16399, https://arxiv.org/abs/2403.16399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16399.FourLevelCost
public import Papers.arxiv_2403_16399.TaggedWaitingTime12

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Unconditional Waiting-Time Distributions, Infinite-Horizon Limits, and Optimal Thresholds

Formalizes the unconditional caller waiting-time cumulative distribution functions across all four
priority levels and overall arrival stream, infinite-horizon eventual-service and loss/abandonment
limits, admissible reservation threshold optimization, the shared-buffer capacity blocking
counterexample, and a joint intended-domain benchmark certification under standard Lean axioms.

## Main declarations

* Unconditional per-level and overall waiting-time CDFs:
  `Papers.arxiv_2403_16399.levelWaitingProb1`,
  `Papers.arxiv_2403_16399.levelWaitingProb2Proj`, `Papers.arxiv_2403_16399.levelWaitingProb2`,
  `Papers.arxiv_2403_16399.levelWaitingProb3Proj`, `Papers.arxiv_2403_16399.levelWaitingProb3`,
  `Papers.arxiv_2403_16399.levelWaitingProb4Proj`, `Papers.arxiv_2403_16399.levelWaitingProb4`,
  `Papers.arxiv_2403_16399.overallWaitingProbProj`,
  `Papers.arxiv_2403_16399.overallWaitingProb`.
* Boundary capacity identities, `[0, 1]` bounds, and `y`-monotonicity:
  `Papers.arxiv_2403_16399.levelWaitingProb2Proj_sub_levelWaitingProb2`,
  `Papers.arxiv_2403_16399.levelWaitingProb3Proj_sub_levelWaitingProb3`,
  `Papers.arxiv_2403_16399.levelWaitingProb4Proj_sub_levelWaitingProb4`,
  `Papers.arxiv_2403_16399.overallWaitingProb_le_overallWaitingProbProj`,
  `Papers.arxiv_2403_16399.overallWaitingProb_bounds`,
  `Papers.arxiv_2403_16399.monotoneOn_overallWaitingProb`.
* Infinite-horizon absorption limits (`y → ∞`):
  `Papers.arxiv_2403_16399.levelEventualServiceProb1`–`4`,
  `Papers.arxiv_2403_16399.levelEventualLossProb1`–`4`,
  `Papers.arxiv_2403_16399.overallEventualServiceProb`,
  `Papers.arxiv_2403_16399.overallEventualLossProb`,
  `Papers.arxiv_2403_16399.tendsto_overallWaitingProb_atTop`.
* Optimal admissible threshold existence and shared-buffer blocking counterexample:
  `Papers.arxiv_2403_16399.exists_optimal_overallWaitingProb_thresholds`,
  `Papers.arxiv_2403_16399.exists_worst_overallWaitingProb_thresholds`,
  `Papers.arxiv_2403_16399.reducedProjection_unblocked_at_capacity_table4Example1`,
  `Papers.arxiv_2403_16399.fourLevel_benchmark_suite_certified`.

## Source correspondence

* `main.tex`, Section 4.5.7 (Equations (27)–(31), lines 932–952):
  `levelWaitingProb1`, `levelWaitingProb2Proj`, `levelWaitingProb3Proj`, `levelWaitingProb4Proj`,
  `overallWaitingProbProj`, and shared-capacity-gated `levelWaitingProb2`, `levelWaitingProb3`,
  `levelWaitingProb4`, `overallWaitingProb`.
* `main.tex`, Section 4.6.1 (lines 957–1025):
  `levelEventualServiceProb1`–`4`, `levelEventualLossProb1`–`4`,
  `overallEventualServiceProb`, `overallEventualLossProb`,
  `tendsto_levelWaitingProb1_atTop`–`tendsto_levelWaitingProb4_atTop`,
  `tendsto_overallWaitingProb_atTop`.
* `main.tex`, Section 4.6.2 (Tables `\label{weg2t}`–`\label{t3w}`,
  lines 1026–1200): `exists_optimal_overallWaitingProb_thresholds`,
  `exists_worst_overallWaitingProb_thresholds`, `exists_optimal_overallWaitingProb_empty`,
  `exists_optimal_overallWaitingProb_table9Waiting`, `fourLevel_benchmark_suite_certified`.

## Formalization Notes

* In `arXiv:2403.16399`, Section 4.5.7 (Equations (28)–(30), lines 940–945), the unconditional
  waiting-time formulas apply the reduced-projection probabilities `Ξ^2(proj_2(s))`,
  `Ξ^3(proj_3(s))`, and `Ξ^4(proj_4(s))` over all `s ∈ FourLevelSpace P Θ` without gating on
  the shared buffer condition `a + b + c + d < ℓ`. When `a + b + c + d = ℓ` with idle
  higher-level agents, the full call centre blocks every arriving caller regardless of priority
  level (`a + b + c + d = ℓ`), whereas the reduced projections check only partial sums
  (`a₁ + b + c + d`, `b₁ + c + d`, `c₁ + d`) and falsely report immediate service (`1`). Theorem
  `reducedProjection_unblocked_at_capacity_table4Example1` constructs the reachable full-capacity
  state `⟨10, 2, 0, 0, 0, 0, 0⟩` on `table4Example1` with `Θ = (0, 0, 0)` and proves the strict
  inequalities `levelWaitingProbk < levelWaitingProbkProj` (`k = 2, 3, 4`) and
  `overallWaitingProb < overallWaitingProbProj` for every `T > 0` and `y ≥ 0`.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2403_16399

/-! ### 1. Unconditional per-level and overall caller waiting-time CDFs -/

section UnconditionalCDFs

variable (P : FourLevelCallCentre) (Θ : FourLevelThresholds)

/-- Unconditional probability `P¹` that a level-1 caller arriving uniformly in `(0, T)` from
initial state `ν₀` enters service within `y` time units. -/
noncomputable def levelWaitingProb1 (y T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ, taggedWaitingProb1 P Θ y s * fourLevelArrivalDist P Θ T ν₀ s

theorem levelWaitingProb1_def (y T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelWaitingProb1 P Θ y T ν₀ =
      ∑ s : FourLevelSpace P Θ, taggedWaitingProb1 P Θ y s * fourLevelArrivalDist P Θ T ν₀ s :=
  by rfl

/-- Explicit shared-capacity-gated form of `levelWaitingProb1`, coinciding identically with
`levelWaitingProb1` because `isBlocked1 P s.1 ↔ s.1.totalCallers = P.ℓ`. -/
theorem levelWaitingProb1_eq_gated (y T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelWaitingProb1 P Θ y T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        (if s.1.totalCallers < P.ℓ then taggedWaitingProb1 P Θ y s else 0) *
          fourLevelArrivalDist P Θ T ν₀ s := by
  rw [levelWaitingProb1_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmem := s.2
  rw [memFourLevelSpace_iff] at hmem
  by_cases hlt : s.1.totalCallers < P.ℓ
  · simp only [hlt, ↓reduceIte]
  · have hblk : isBlocked1 P s.1 := by rw [isBlocked1_iff]; omega
    simp only [hlt, ↓reduceIte, taggedWaitingProb1_of_isBlocked P Θ y hblk]

/-- Literal reduced-projection unconditional probability `P²` (without shared-buffer gating when
`a > a₁` pushes `a + b + c + d = ℓ` while `a₁ + b + c + d < ℓ`) for a level-2 caller. -/
noncomputable def levelWaitingProb2Proj (y T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    taggedWaitingProb2 P Θ y (projLevel2 s) * fourLevelArrivalDist P Θ T ν₀ s

theorem levelWaitingProb2Proj_def (y T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelWaitingProb2Proj P Θ y T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        taggedWaitingProb2 P Θ y (projLevel2 s) * fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Shared-capacity-gated unconditional probability `P²` that a level-2 caller arriving uniformly
in `(0, T)` from initial state `ν₀` enters service within `y` time units. -/
noncomputable def levelWaitingProb2 (y T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    (if s.1.totalCallers < P.ℓ then taggedWaitingProb2 P Θ y (projLevel2 s) else 0) *
      fourLevelArrivalDist P Θ T ν₀ s

theorem levelWaitingProb2_def (y T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelWaitingProb2 P Θ y T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        (if s.1.totalCallers < P.ℓ then taggedWaitingProb2 P Θ y (projLevel2 s) else 0) *
          fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Literal reduced-projection unconditional probability `P³` (without shared-buffer gating at
`a + b + c + d = ℓ`) for a level-3 caller. -/
noncomputable def levelWaitingProb3Proj (y T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    taggedWaitingProb3 P Θ y (projLevel3 s) * fourLevelArrivalDist P Θ T ν₀ s

theorem levelWaitingProb3Proj_def (y T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelWaitingProb3Proj P Θ y T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        taggedWaitingProb3 P Θ y (projLevel3 s) * fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Shared-capacity-gated unconditional probability `P³` that a level-3 caller arriving uniformly
in `(0, T)` from initial state `ν₀` enters service within `y` time units. -/
noncomputable def levelWaitingProb3 (y T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    (if s.1.totalCallers < P.ℓ then taggedWaitingProb3 P Θ y (projLevel3 s) else 0) *
      fourLevelArrivalDist P Θ T ν₀ s

theorem levelWaitingProb3_def (y T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelWaitingProb3 P Θ y T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        (if s.1.totalCallers < P.ℓ then taggedWaitingProb3 P Θ y (projLevel3 s) else 0) *
          fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Literal reduced-projection unconditional probability `P⁴` (without shared-buffer gating at
`a + b + c + d = ℓ`) for a level-4 caller. -/
noncomputable def levelWaitingProb4Proj (y T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    taggedWaitingProb4 P Θ y (projLevel4 s) * fourLevelArrivalDist P Θ T ν₀ s

theorem levelWaitingProb4Proj_def (y T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelWaitingProb4Proj P Θ y T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        taggedWaitingProb4 P Θ y (projLevel4 s) * fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Shared-capacity-gated unconditional probability `P⁴` that a level-4 caller arriving uniformly
in `(0, T)` from initial state `ν₀` enters service within `y` time units. -/
noncomputable def levelWaitingProb4 (y T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    (if s.1.totalCallers < P.ℓ then taggedWaitingProb4 P Θ y (projLevel4 s) else 0) *
      fourLevelArrivalDist P Θ T ν₀ s

theorem levelWaitingProb4_def (y T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelWaitingProb4 P Θ y T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        (if s.1.totalCallers < P.ℓ then taggedWaitingProb4 P Θ y (projLevel4 s) else 0) *
          fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Arrival-rate weighted overall waiting-time CDF using the literal reduced-projection formulas
at levels 2–4. -/
noncomputable def overallWaitingProbProj (y T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  (P.«λ₁» * levelWaitingProb1 P Θ y T ν₀ + P.«λ₂» * levelWaitingProb2Proj P Θ y T ν₀ +
    P.«λ₃» * levelWaitingProb3Proj P Θ y T ν₀ + P.«λ₄» * levelWaitingProb4Proj P Θ y T ν₀) /
    totalArrivalRate P

theorem overallWaitingProbProj_def (y T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    overallWaitingProbProj P Θ y T ν₀ =
      (P.«λ₁» * levelWaitingProb1 P Θ y T ν₀ + P.«λ₂» * levelWaitingProb2Proj P Θ y T ν₀ +
        P.«λ₃» * levelWaitingProb3Proj P Θ y T ν₀ + P.«λ₄» * levelWaitingProb4Proj P Θ y T ν₀) /
        totalArrivalRate P := by rfl

/-- Shared-capacity-gated overall probability `P` that an arbitrary caller arriving uniformly in
`(0, T)` from initial state `ν₀` enters service within `y` time units. -/
noncomputable def overallWaitingProb (y T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  (P.«λ₁» * levelWaitingProb1 P Θ y T ν₀ + P.«λ₂» * levelWaitingProb2 P Θ y T ν₀ +
    P.«λ₃» * levelWaitingProb3 P Θ y T ν₀ + P.«λ₄» * levelWaitingProb4 P Θ y T ν₀) /
    totalArrivalRate P

theorem overallWaitingProb_def (y T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    overallWaitingProb P Θ y T ν₀ =
      (P.«λ₁» * levelWaitingProb1 P Θ y T ν₀ + P.«λ₂» * levelWaitingProb2 P Θ y T ν₀ +
        P.«λ₃» * levelWaitingProb3 P Θ y T ν₀ + P.«λ₄» * levelWaitingProb4 P Θ y T ν₀) /
        totalArrivalRate P := by rfl

private lemma proj_sub_gated_eq_filter {P : FourLevelCallCentre} {Θ : FourLevelThresholds}
    (g : FourLevelSpace P Θ → ℝ) (w : FourLevelSpace P Θ → ℝ) :
    (∑ s : FourLevelSpace P Θ, g s * w s) -
        (∑ s : FourLevelSpace P Θ, (if s.1.totalCallers < P.ℓ then g s else 0) * w s) =
      ∑ s : FourLevelSpace P Θ with s.1.totalCallers = P.ℓ, g s * w s := by
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmem := s.2
  rw [memFourLevelSpace_iff, FourLevelState.totalCallers_apply] at hmem
  simp only [FourLevelState.totalCallers_apply]
  split_ifs <;> first | omega | ring

/-- Exact boundary-capacity discrepancy `levelWaitingProb2Proj - levelWaitingProb2`. -/
theorem levelWaitingProb2Proj_sub_levelWaitingProb2 (y T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelWaitingProb2Proj P Θ y T ν₀ - levelWaitingProb2 P Θ y T ν₀ =
      ∑ s : FourLevelSpace P Θ with s.1.totalCallers = P.ℓ,
        taggedWaitingProb2 P Θ y (projLevel2 s) * fourLevelArrivalDist P Θ T ν₀ s :=
  proj_sub_gated_eq_filter _ _

/-- Exact boundary-capacity discrepancy `levelWaitingProb3Proj - levelWaitingProb3`. -/
theorem levelWaitingProb3Proj_sub_levelWaitingProb3 (y T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelWaitingProb3Proj P Θ y T ν₀ - levelWaitingProb3 P Θ y T ν₀ =
      ∑ s : FourLevelSpace P Θ with s.1.totalCallers = P.ℓ,
        taggedWaitingProb3 P Θ y (projLevel3 s) * fourLevelArrivalDist P Θ T ν₀ s :=
  proj_sub_gated_eq_filter _ _

/-- Exact boundary-capacity discrepancy `levelWaitingProb4Proj - levelWaitingProb4`. -/
theorem levelWaitingProb4Proj_sub_levelWaitingProb4 (y T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelWaitingProb4Proj P Θ y T ν₀ - levelWaitingProb4 P Θ y T ν₀ =
      ∑ s : FourLevelSpace P Θ with s.1.totalCallers = P.ℓ,
        taggedWaitingProb4 P Θ y (projLevel4 s) * fourLevelArrivalDist P Θ T ν₀ s :=
  proj_sub_gated_eq_filter _ _

/-- Exact boundary-capacity discrepancy `overallWaitingProbProj - overallWaitingProb`. -/
theorem overallWaitingProbProj_sub_overallWaitingProb (y T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    overallWaitingProbProj P Θ y T ν₀ - overallWaitingProb P Θ y T ν₀ =
      (P.«λ₂» * (levelWaitingProb2Proj P Θ y T ν₀ - levelWaitingProb2 P Θ y T ν₀) +
        P.«λ₃» * (levelWaitingProb3Proj P Θ y T ν₀ - levelWaitingProb3 P Θ y T ν₀) +
        P.«λ₄» * (levelWaitingProb4Proj P Θ y T ν₀ - levelWaitingProb4 P Θ y T ν₀)) /
        totalArrivalRate P := by
  rw [overallWaitingProbProj_def, overallWaitingProb_def]; ring

private lemma sum_weighted_bounds {ι : Type*} (S : Finset ι) {f w : ι → ℝ}
    (hf : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) (hw : ∀ x ∈ S, 0 ≤ w x) (hwsum : ∑ x ∈ S, w x = 1) :
    0 ≤ ∑ x ∈ S, f x * w x ∧ ∑ x ∈ S, f x * w x ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun x hx ↦ mul_nonneg (hf x hx).1 (hw x hx), ?_⟩
  calc ∑ x ∈ S, f x * w x
      ≤ ∑ x ∈ S, 1 * w x :=
        Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right (hf x hx).2 (hw x hx)
    _ = 1 := by simpa only [one_mul] using hwsum

private lemma gated_waiting_bounds {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T) (ν₀ : FourLevelSpace P Θ)
    {g : FourLevelSpace P Θ → ℝ} (hg : ∀ s : FourLevelSpace P Θ, 0 ≤ g s ∧ g s ≤ 1) :
    0 ≤ ∑ s : FourLevelSpace P Θ,
        (if s.1.totalCallers < P.ℓ then g s else 0) * fourLevelArrivalDist P Θ T ν₀ s ∧
      ∑ s : FourLevelSpace P Θ,
        (if s.1.totalCallers < P.ℓ then g s else 0) * fourLevelArrivalDist P Θ T ν₀ s ≤ 1 :=
  sum_weighted_bounds Finset.univ
    (fun s _ ↦ by
      split_ifs
      · exact hg s
      · exact ⟨le_rfl, zero_le_one⟩)
    (fun s _ ↦ fourLevelArrivalDist_nonneg hP Θ hT ν₀ s)
    (sum_fourLevelArrivalDist_eq_one hP Θ hT ν₀)

/-- Probability bounds `0 ≤ levelWaitingProb1 ≤ 1` for `HasNonnegFourLevelParams P`, `0 ≤ y`, and
`0 < T`. -/
theorem levelWaitingProb1_bounds {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {y T : ℝ} (hy : 0 ≤ y) (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    0 ≤ levelWaitingProb1 P Θ y T ν₀ ∧ levelWaitingProb1 P Θ y T ν₀ ≤ 1 := by
  rw [levelWaitingProb1_def]
  exact sum_weighted_bounds Finset.univ
    (fun s _ ↦ taggedWaitingProb1_bounds hP Θ hy s)
    (fun s _ ↦ fourLevelArrivalDist_nonneg hP Θ hT ν₀ s)
    (sum_fourLevelArrivalDist_eq_one hP Θ hT ν₀)

/-- Probability bounds `0 ≤ levelWaitingProb2Proj ≤ 1` for `HasNonnegFourLevelParams P`, `0 ≤ y`,
and `0 < T`. -/
theorem levelWaitingProb2Proj_bounds {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {y T : ℝ} (hy : 0 ≤ y) (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    0 ≤ levelWaitingProb2Proj P Θ y T ν₀ ∧ levelWaitingProb2Proj P Θ y T ν₀ ≤ 1 := by
  rw [levelWaitingProb2Proj_def]
  exact sum_weighted_bounds Finset.univ
    (fun s _ ↦ taggedWaitingProb2_bounds hP Θ hy (projLevel2 s))
    (fun s _ ↦ fourLevelArrivalDist_nonneg hP Θ hT ν₀ s)
    (sum_fourLevelArrivalDist_eq_one hP Θ hT ν₀)

/-- Probability bounds `0 ≤ levelWaitingProb2 ≤ 1` for `HasNonnegFourLevelParams P`, `0 ≤ y`, and
`0 < T`. -/
theorem levelWaitingProb2_bounds {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {y T : ℝ} (hy : 0 ≤ y) (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    0 ≤ levelWaitingProb2 P Θ y T ν₀ ∧ levelWaitingProb2 P Θ y T ν₀ ≤ 1 := by
  rw [levelWaitingProb2_def]
  exact gated_waiting_bounds hP Θ hT ν₀ fun s ↦ taggedWaitingProb2_bounds hP Θ hy (projLevel2 s)

/-- Probability bounds `0 ≤ levelWaitingProb3Proj ≤ 1` for `HasNonnegFourLevelParams P`, `0 ≤ y`,
and `0 < T`. -/
theorem levelWaitingProb3Proj_bounds {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {y T : ℝ} (hy : 0 ≤ y) (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    0 ≤ levelWaitingProb3Proj P Θ y T ν₀ ∧ levelWaitingProb3Proj P Θ y T ν₀ ≤ 1 := by
  rw [levelWaitingProb3Proj_def]
  exact sum_weighted_bounds Finset.univ
    (fun s _ ↦ taggedWaitingProb3_bounds hP Θ hy (projLevel3 s))
    (fun s _ ↦ fourLevelArrivalDist_nonneg hP Θ hT ν₀ s)
    (sum_fourLevelArrivalDist_eq_one hP Θ hT ν₀)

/-- Probability bounds `0 ≤ levelWaitingProb3 ≤ 1` for `HasNonnegFourLevelParams P`, `0 ≤ y`, and
`0 < T`. -/
theorem levelWaitingProb3_bounds {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {y T : ℝ} (hy : 0 ≤ y) (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    0 ≤ levelWaitingProb3 P Θ y T ν₀ ∧ levelWaitingProb3 P Θ y T ν₀ ≤ 1 := by
  rw [levelWaitingProb3_def]
  exact gated_waiting_bounds hP Θ hT ν₀ fun s ↦ taggedWaitingProb3_bounds hP Θ hy (projLevel3 s)

/-- Probability bounds `0 ≤ levelWaitingProb4Proj ≤ 1` for `HasNonnegFourLevelParams P`, `0 ≤ y`,
and `0 < T`. -/
theorem levelWaitingProb4Proj_bounds {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {y T : ℝ} (hy : 0 ≤ y) (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    0 ≤ levelWaitingProb4Proj P Θ y T ν₀ ∧ levelWaitingProb4Proj P Θ y T ν₀ ≤ 1 := by
  rw [levelWaitingProb4Proj_def]
  exact sum_weighted_bounds Finset.univ
    (fun s _ ↦ taggedWaitingProb4_bounds hP Θ hy (projLevel4 s))
    (fun s _ ↦ fourLevelArrivalDist_nonneg hP Θ hT ν₀ s)
    (sum_fourLevelArrivalDist_eq_one hP Θ hT ν₀)

/-- Probability bounds `0 ≤ levelWaitingProb4 ≤ 1` for `HasNonnegFourLevelParams P`, `0 ≤ y`, and
`0 < T`. -/
theorem levelWaitingProb4_bounds {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {y T : ℝ} (hy : 0 ≤ y) (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    0 ≤ levelWaitingProb4 P Θ y T ν₀ ∧ levelWaitingProb4 P Θ y T ν₀ ≤ 1 := by
  rw [levelWaitingProb4_def]
  exact gated_waiting_bounds hP Θ hT ν₀ fun s ↦ taggedWaitingProb4_bounds hP Θ hy (projLevel4 s)

/-- Comparison `levelWaitingProb2 ≤ levelWaitingProb2Proj` for `HasNonnegFourLevelParams P`,
`0 ≤ y`, and `0 < T`. -/
theorem levelWaitingProb2_le_levelWaitingProb2Proj {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {y T : ℝ} (hy : 0 ≤ y)
    (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    levelWaitingProb2 P Θ y T ν₀ ≤ levelWaitingProb2Proj P Θ y T ν₀ := by
  have hdiff : 0 ≤ levelWaitingProb2Proj P Θ y T ν₀ - levelWaitingProb2 P Θ y T ν₀ := by
    rw [levelWaitingProb2Proj_sub_levelWaitingProb2]
    exact Finset.sum_nonneg fun s _ ↦
      mul_nonneg (taggedWaitingProb2_bounds hP Θ hy (projLevel2 s)).1
        (fourLevelArrivalDist_nonneg hP Θ hT ν₀ s)
  linarith

/-- Comparison `levelWaitingProb3 ≤ levelWaitingProb3Proj` for `HasNonnegFourLevelParams P`,
`0 ≤ y`, and `0 < T`. -/
theorem levelWaitingProb3_le_levelWaitingProb3Proj {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {y T : ℝ} (hy : 0 ≤ y)
    (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    levelWaitingProb3 P Θ y T ν₀ ≤ levelWaitingProb3Proj P Θ y T ν₀ := by
  have hdiff : 0 ≤ levelWaitingProb3Proj P Θ y T ν₀ - levelWaitingProb3 P Θ y T ν₀ := by
    rw [levelWaitingProb3Proj_sub_levelWaitingProb3]
    exact Finset.sum_nonneg fun s _ ↦
      mul_nonneg (taggedWaitingProb3_bounds hP Θ hy (projLevel3 s)).1
        (fourLevelArrivalDist_nonneg hP Θ hT ν₀ s)
  linarith

/-- Comparison `levelWaitingProb4 ≤ levelWaitingProb4Proj` for `HasNonnegFourLevelParams P`,
`0 ≤ y`, and `0 < T`. -/
theorem levelWaitingProb4_le_levelWaitingProb4Proj {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {y T : ℝ} (hy : 0 ≤ y)
    (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    levelWaitingProb4 P Θ y T ν₀ ≤ levelWaitingProb4Proj P Θ y T ν₀ := by
  have hdiff : 0 ≤ levelWaitingProb4Proj P Θ y T ν₀ - levelWaitingProb4 P Θ y T ν₀ := by
    rw [levelWaitingProb4Proj_sub_levelWaitingProb4]
    exact Finset.sum_nonneg fun s _ ↦
      mul_nonneg (taggedWaitingProb4_bounds hP Θ hy (projLevel4 s)).1
        (fourLevelArrivalDist_nonneg hP Θ hT ν₀ s)
  linarith

/-- Comparison `overallWaitingProb ≤ overallWaitingProbProj` for `HasNonnegFourLevelParams P`,
`0 ≤ y`, and `0 < T` (valid even when `totalArrivalRate P = 0` by `0 / 0 = 0`). -/
theorem overallWaitingProb_le_overallWaitingProbProj {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {y T : ℝ} (hy : 0 ≤ y)
    (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    overallWaitingProb P Θ y T ν₀ ≤ overallWaitingProbProj P Θ y T ν₀ := by
  rw [overallWaitingProb_def, overallWaitingProbProj_def]
  have hlam : 0 ≤ P.«λ₁» ∧ 0 ≤ P.«λ₂» ∧ 0 ≤ P.«λ₃» ∧ 0 ≤ P.«λ₄» := by
    rw [hasNonnegFourLevelParams_iff] at hP
    exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩
  have hnum : P.«λ₁» * levelWaitingProb1 P Θ y T ν₀ + P.«λ₂» * levelWaitingProb2 P Θ y T ν₀ +
      P.«λ₃» * levelWaitingProb3 P Θ y T ν₀ + P.«λ₄» * levelWaitingProb4 P Θ y T ν₀ ≤
      P.«λ₁» * levelWaitingProb1 P Θ y T ν₀ + P.«λ₂» * levelWaitingProb2Proj P Θ y T ν₀ +
      P.«λ₃» * levelWaitingProb3Proj P Θ y T ν₀ + P.«λ₄» * levelWaitingProb4Proj P Θ y T ν₀ := by
    gcongr
    · exact hlam.2.1
    · exact levelWaitingProb2_le_levelWaitingProb2Proj hP Θ hy hT ν₀
    · exact hlam.2.2.1
    · exact levelWaitingProb3_le_levelWaitingProb3Proj hP Θ hy hT ν₀
    · exact hlam.2.2.2
    · exact levelWaitingProb4_le_levelWaitingProb4Proj hP Θ hy hT ν₀
  exact div_le_div_of_nonneg_right hnum (totalArrivalRate_nonneg hP)

private lemma overall_bounds_aux {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    {p₁ p₂ p₃ p₄ : ℝ} (hp₁ : 0 ≤ p₁ ∧ p₁ ≤ 1) (hp₂ : 0 ≤ p₂ ∧ p₂ ≤ 1)
    (hp₃ : 0 ≤ p₃ ∧ p₃ ≤ 1) (hp₄ : 0 ≤ p₄ ∧ p₄ ≤ 1) :
    0 ≤ (P.«λ₁» * p₁ + P.«λ₂» * p₂ + P.«λ₃» * p₃ + P.«λ₄» * p₄) / totalArrivalRate P ∧
      (P.«λ₁» * p₁ + P.«λ₂» * p₂ + P.«λ₃» * p₃ + P.«λ₄» * p₄) / totalArrivalRate P ≤ 1 := by
  have hlam : 0 ≤ P.«λ₁» ∧ 0 ≤ P.«λ₂» ∧ 0 ≤ P.«λ₃» ∧ 0 ≤ P.«λ₄» := by
    rw [hasNonnegFourLevelParams_iff] at hP
    exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩
  have htot := totalArrivalRate_nonneg hP
  refine ⟨div_nonneg (by nlinarith [hp₁.1, hp₂.1, hp₃.1, hp₄.1, hlam.1, hlam.2.1, hlam.2.2.1,
    hlam.2.2.2]) htot, ?_⟩
  rcases htot.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos, totalArrivalRate_def]
    nlinarith [hp₁.2, hp₂.2, hp₃.2, hp₄.2, hlam.1, hlam.2.1, hlam.2.2.1, hlam.2.2.2]

/-- Probability bounds `0 ≤ overallWaitingProbProj ≤ 1` for `HasNonnegFourLevelParams P`,
`0 ≤ y`, and `0 < T`. -/
theorem overallWaitingProbProj_bounds {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {y T : ℝ} (hy : 0 ≤ y) (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    0 ≤ overallWaitingProbProj P Θ y T ν₀ ∧ overallWaitingProbProj P Θ y T ν₀ ≤ 1 := by
  rw [overallWaitingProbProj_def]
  exact overall_bounds_aux hP
    (levelWaitingProb1_bounds hP Θ hy hT ν₀) (levelWaitingProb2Proj_bounds hP Θ hy hT ν₀)
    (levelWaitingProb3Proj_bounds hP Θ hy hT ν₀) (levelWaitingProb4Proj_bounds hP Θ hy hT ν₀)

/-- Probability bounds `0 ≤ overallWaitingProb ≤ 1` for `HasNonnegFourLevelParams P`, `0 ≤ y`, and
`0 < T`. -/
theorem overallWaitingProb_bounds {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {y T : ℝ} (hy : 0 ≤ y) (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    0 ≤ overallWaitingProb P Θ y T ν₀ ∧ overallWaitingProb P Θ y T ν₀ ≤ 1 := by
  rw [overallWaitingProb_def]
  exact overall_bounds_aux hP
    (levelWaitingProb1_bounds hP Θ hy hT ν₀) (levelWaitingProb2_bounds hP Θ hy hT ν₀)
    (levelWaitingProb3_bounds hP Θ hy hT ν₀) (levelWaitingProb4_bounds hP Θ hy hT ν₀)

/-- Monotonicity of `y ↦ levelWaitingProb1 P Θ y T ν₀` on `[0, ∞)` for `0 < T`. -/
theorem monotoneOn_levelWaitingProb1 {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    MonotoneOn (fun y ↦ levelWaitingProb1 P Θ y T ν₀) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  simp only [levelWaitingProb1_def]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right ?_
    (fourLevelArrivalDist_nonneg hP Θ hT ν₀ s)
  exact monotoneOn_taggedWaitingProb1 hP Θ s hy₁ hy₂ hy

/-- Monotonicity of `y ↦ levelWaitingProb2Proj P Θ y T ν₀` on `[0, ∞)` for `0 < T`. -/
theorem monotoneOn_levelWaitingProb2Proj {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    MonotoneOn (fun y ↦ levelWaitingProb2Proj P Θ y T ν₀) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  simp only [levelWaitingProb2Proj_def]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right ?_
    (fourLevelArrivalDist_nonneg hP Θ hT ν₀ s)
  exact monotoneOn_taggedWaitingProb2 hP Θ (projLevel2 s) hy₁ hy₂ hy

/-- Monotonicity of `y ↦ levelWaitingProb2 P Θ y T ν₀` on `[0, ∞)` for `0 < T`. -/
theorem monotoneOn_levelWaitingProb2 {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    MonotoneOn (fun y ↦ levelWaitingProb2 P Θ y T ν₀) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  simp only [levelWaitingProb2_def]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right ?_
    (fourLevelArrivalDist_nonneg hP Θ hT ν₀ s)
  split_ifs
  · exact monotoneOn_taggedWaitingProb2 hP Θ (projLevel2 s) hy₁ hy₂ hy
  · exact le_rfl

/-- Monotonicity of `y ↦ levelWaitingProb3Proj P Θ y T ν₀` on `[0, ∞)` for `0 < T`. -/
theorem monotoneOn_levelWaitingProb3Proj {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    MonotoneOn (fun y ↦ levelWaitingProb3Proj P Θ y T ν₀) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  simp only [levelWaitingProb3Proj_def]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right ?_
    (fourLevelArrivalDist_nonneg hP Θ hT ν₀ s)
  exact monotoneOn_taggedWaitingProb3 hP Θ (projLevel3 s) hy₁ hy₂ hy

/-- Monotonicity of `y ↦ levelWaitingProb3 P Θ y T ν₀` on `[0, ∞)` for `0 < T`. -/
theorem monotoneOn_levelWaitingProb3 {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    MonotoneOn (fun y ↦ levelWaitingProb3 P Θ y T ν₀) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  simp only [levelWaitingProb3_def]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right ?_
    (fourLevelArrivalDist_nonneg hP Θ hT ν₀ s)
  split_ifs
  · exact monotoneOn_taggedWaitingProb3 hP Θ (projLevel3 s) hy₁ hy₂ hy
  · exact le_rfl

/-- Monotonicity of `y ↦ levelWaitingProb4Proj P Θ y T ν₀` on `[0, ∞)` for `0 < T`. -/
theorem monotoneOn_levelWaitingProb4Proj {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    MonotoneOn (fun y ↦ levelWaitingProb4Proj P Θ y T ν₀) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  simp only [levelWaitingProb4Proj_def]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right ?_
    (fourLevelArrivalDist_nonneg hP Θ hT ν₀ s)
  exact monotoneOn_taggedWaitingProb4 hP Θ (projLevel4 s) hy₁ hy₂ hy

/-- Monotonicity of `y ↦ levelWaitingProb4 P Θ y T ν₀` on `[0, ∞)` for `0 < T`. -/
theorem monotoneOn_levelWaitingProb4 {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    MonotoneOn (fun y ↦ levelWaitingProb4 P Θ y T ν₀) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  simp only [levelWaitingProb4_def]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right ?_
    (fourLevelArrivalDist_nonneg hP Θ hT ν₀ s)
  split_ifs
  · exact monotoneOn_taggedWaitingProb4 hP Θ (projLevel4 s) hy₁ hy₂ hy
  · exact le_rfl

/-- Monotonicity of `y ↦ overallWaitingProbProj P Θ y T ν₀` on `[0, ∞)` for `0 < T`. -/
theorem monotoneOn_overallWaitingProbProj {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    MonotoneOn (fun y ↦ overallWaitingProbProj P Θ y T ν₀) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  have hlam : 0 ≤ P.«λ₁» ∧ 0 ≤ P.«λ₂» ∧ 0 ≤ P.«λ₃» ∧ 0 ≤ P.«λ₄» := by
    rw [hasNonnegFourLevelParams_iff] at hP
    exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩
  simp only [overallWaitingProbProj_def]
  refine div_le_div_of_nonneg_right ?_ (totalArrivalRate_nonneg hP)
  gcongr
  · exact hlam.1
  · exact monotoneOn_levelWaitingProb1 hP Θ hT ν₀ hy₁ hy₂ hy
  · exact hlam.2.1
  · exact monotoneOn_levelWaitingProb2Proj hP Θ hT ν₀ hy₁ hy₂ hy
  · exact hlam.2.2.1
  · exact monotoneOn_levelWaitingProb3Proj hP Θ hT ν₀ hy₁ hy₂ hy
  · exact hlam.2.2.2
  · exact monotoneOn_levelWaitingProb4Proj hP Θ hT ν₀ hy₁ hy₂ hy

/-- Monotonicity of `y ↦ overallWaitingProb P Θ y T ν₀` on `[0, ∞)` for `0 < T`. -/
theorem monotoneOn_overallWaitingProb {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    MonotoneOn (fun y ↦ overallWaitingProb P Θ y T ν₀) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  have hlam : 0 ≤ P.«λ₁» ∧ 0 ≤ P.«λ₂» ∧ 0 ≤ P.«λ₃» ∧ 0 ≤ P.«λ₄» := by
    rw [hasNonnegFourLevelParams_iff] at hP
    exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩
  simp only [overallWaitingProb_def]
  refine div_le_div_of_nonneg_right ?_ (totalArrivalRate_nonneg hP)
  gcongr
  · exact hlam.1
  · exact monotoneOn_levelWaitingProb1 hP Θ hT ν₀ hy₁ hy₂ hy
  · exact hlam.2.1
  · exact monotoneOn_levelWaitingProb2 hP Θ hT ν₀ hy₁ hy₂ hy
  · exact hlam.2.2.1
  · exact monotoneOn_levelWaitingProb3 hP Θ hT ν₀ hy₁ hy₂ hy
  · exact hlam.2.2.2
  · exact monotoneOn_levelWaitingProb4 hP Θ hT ν₀ hy₁ hy₂ hy

end UnconditionalCDFs

/-! ### 2. Infinite-horizon absorption limits (`y → ∞`) and loss/abandonment complements -/

section InfiniteHorizonLimits

variable (P : FourLevelCallCentre) (Θ : FourLevelThresholds)

/-- Eventual service probability `lim_{y → ∞} P¹(Θ, y, T)` for level-1 callers. -/
noncomputable def levelEventualServiceProb1 (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    taggedEventualServiceProb1 P Θ s * fourLevelArrivalDist P Θ T ν₀ s

theorem levelEventualServiceProb1_def (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelEventualServiceProb1 P Θ T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        taggedEventualServiceProb1 P Θ s * fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Eventual loss-or-abandonment probability for level-1 callers arriving in `(0, T)`. -/
noncomputable def levelEventualLossProb1 (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    taggedEventualLossProb1 P Θ s * fourLevelArrivalDist P Θ T ν₀ s

theorem levelEventualLossProb1_def (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelEventualLossProb1 P Θ T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        taggedEventualLossProb1 P Θ s * fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Literal reduced-projection eventual service probability `lim_{y → ∞} P²_proj(Θ, y, T)`. -/
noncomputable def levelEventualServiceProb2Proj (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    taggedEventualServiceProb2 P Θ (projLevel2 s) * fourLevelArrivalDist P Θ T ν₀ s

theorem levelEventualServiceProb2Proj_def (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelEventualServiceProb2Proj P Θ T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        taggedEventualServiceProb2 P Θ (projLevel2 s) * fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Literal reduced-projection eventual loss-or-abandonment probability for level-2 callers. -/
noncomputable def levelEventualLossProb2Proj (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    taggedEventualLossProb2 P Θ (projLevel2 s) * fourLevelArrivalDist P Θ T ν₀ s

theorem levelEventualLossProb2Proj_def (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelEventualLossProb2Proj P Θ T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        taggedEventualLossProb2 P Θ (projLevel2 s) * fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Shared-capacity-gated eventual service probability `lim_{y → ∞} P²(Θ, y, T)` for level-2
callers. -/
noncomputable def levelEventualServiceProb2 (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    (if s.1.totalCallers < P.ℓ then taggedEventualServiceProb2 P Θ (projLevel2 s) else 0) *
      fourLevelArrivalDist P Θ T ν₀ s

theorem levelEventualServiceProb2_def (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelEventualServiceProb2 P Θ T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        (if s.1.totalCallers < P.ℓ then taggedEventualServiceProb2 P Θ (projLevel2 s) else 0) *
          fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Shared-capacity-gated eventual loss-or-abandonment probability for level-2 callers. -/
noncomputable def levelEventualLossProb2 (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    (if s.1.totalCallers < P.ℓ then taggedEventualLossProb2 P Θ (projLevel2 s) else 1) *
      fourLevelArrivalDist P Θ T ν₀ s

theorem levelEventualLossProb2_def (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelEventualLossProb2 P Θ T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        (if s.1.totalCallers < P.ℓ then taggedEventualLossProb2 P Θ (projLevel2 s) else 1) *
          fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Literal reduced-projection eventual service probability `lim_{y → ∞} P³_proj(Θ, y, T)`. -/
noncomputable def levelEventualServiceProb3Proj (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    taggedEventualServiceProb3 P Θ (projLevel3 s) * fourLevelArrivalDist P Θ T ν₀ s

theorem levelEventualServiceProb3Proj_def (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelEventualServiceProb3Proj P Θ T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        taggedEventualServiceProb3 P Θ (projLevel3 s) * fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Literal reduced-projection eventual loss-or-abandonment probability for level-3 callers. -/
noncomputable def levelEventualLossProb3Proj (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    taggedEventualLossProb3 P Θ (projLevel3 s) * fourLevelArrivalDist P Θ T ν₀ s

theorem levelEventualLossProb3Proj_def (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelEventualLossProb3Proj P Θ T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        taggedEventualLossProb3 P Θ (projLevel3 s) * fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Shared-capacity-gated eventual service probability `lim_{y → ∞} P³(Θ, y, T)` for level-3
callers. -/
noncomputable def levelEventualServiceProb3 (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    (if s.1.totalCallers < P.ℓ then taggedEventualServiceProb3 P Θ (projLevel3 s) else 0) *
      fourLevelArrivalDist P Θ T ν₀ s

theorem levelEventualServiceProb3_def (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelEventualServiceProb3 P Θ T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        (if s.1.totalCallers < P.ℓ then taggedEventualServiceProb3 P Θ (projLevel3 s) else 0) *
          fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Shared-capacity-gated eventual loss-or-abandonment probability for level-3 callers. -/
noncomputable def levelEventualLossProb3 (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    (if s.1.totalCallers < P.ℓ then taggedEventualLossProb3 P Θ (projLevel3 s) else 1) *
      fourLevelArrivalDist P Θ T ν₀ s

theorem levelEventualLossProb3_def (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelEventualLossProb3 P Θ T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        (if s.1.totalCallers < P.ℓ then taggedEventualLossProb3 P Θ (projLevel3 s) else 1) *
          fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Literal reduced-projection eventual service probability `lim_{y → ∞} P⁴_proj(Θ, y, T)`. -/
noncomputable def levelEventualServiceProb4Proj (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    taggedEventualServiceProb4 P Θ (projLevel4 s) * fourLevelArrivalDist P Θ T ν₀ s

theorem levelEventualServiceProb4Proj_def (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelEventualServiceProb4Proj P Θ T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        taggedEventualServiceProb4 P Θ (projLevel4 s) * fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Literal reduced-projection eventual loss-or-abandonment probability for level-4 callers. -/
noncomputable def levelEventualLossProb4Proj (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    taggedEventualLossProb4 P Θ (projLevel4 s) * fourLevelArrivalDist P Θ T ν₀ s

theorem levelEventualLossProb4Proj_def (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelEventualLossProb4Proj P Θ T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        taggedEventualLossProb4 P Θ (projLevel4 s) * fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Shared-capacity-gated eventual service probability `lim_{y → ∞} P⁴(Θ, y, T)` for level-4
callers. -/
noncomputable def levelEventualServiceProb4 (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    (if s.1.totalCallers < P.ℓ then taggedEventualServiceProb4 P Θ (projLevel4 s) else 0) *
      fourLevelArrivalDist P Θ T ν₀ s

theorem levelEventualServiceProb4_def (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelEventualServiceProb4 P Θ T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        (if s.1.totalCallers < P.ℓ then taggedEventualServiceProb4 P Θ (projLevel4 s) else 0) *
          fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Shared-capacity-gated eventual loss-or-abandonment probability for level-4 callers. -/
noncomputable def levelEventualLossProb4 (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  ∑ s : FourLevelSpace P Θ,
    (if s.1.totalCallers < P.ℓ then taggedEventualLossProb4 P Θ (projLevel4 s) else 1) *
      fourLevelArrivalDist P Θ T ν₀ s

theorem levelEventualLossProb4_def (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    levelEventualLossProb4 P Θ T ν₀ =
      ∑ s : FourLevelSpace P Θ,
        (if s.1.totalCallers < P.ℓ then taggedEventualLossProb4 P Θ (projLevel4 s) else 1) *
          fourLevelArrivalDist P Θ T ν₀ s := by rfl

/-- Literal reduced-projection overall eventual service probability `lim_{y → ∞} P_proj`. -/
noncomputable def overallEventualServiceProbProj (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  (P.«λ₁» * levelEventualServiceProb1 P Θ T ν₀ +
    P.«λ₂» * levelEventualServiceProb2Proj P Θ T ν₀ +
    P.«λ₃» * levelEventualServiceProb3Proj P Θ T ν₀ +
    P.«λ₄» * levelEventualServiceProb4Proj P Θ T ν₀) / totalArrivalRate P

theorem overallEventualServiceProbProj_def (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    overallEventualServiceProbProj P Θ T ν₀ =
      (P.«λ₁» * levelEventualServiceProb1 P Θ T ν₀ +
        P.«λ₂» * levelEventualServiceProb2Proj P Θ T ν₀ +
        P.«λ₃» * levelEventualServiceProb3Proj P Θ T ν₀ +
        P.«λ₄» * levelEventualServiceProb4Proj P Θ T ν₀) / totalArrivalRate P := by rfl

/-- Literal reduced-projection overall eventual loss-or-abandonment probability. -/
noncomputable def overallEventualLossProbProj (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  (P.«λ₁» * levelEventualLossProb1 P Θ T ν₀ +
    P.«λ₂» * levelEventualLossProb2Proj P Θ T ν₀ +
    P.«λ₃» * levelEventualLossProb3Proj P Θ T ν₀ +
    P.«λ₄» * levelEventualLossProb4Proj P Θ T ν₀) / totalArrivalRate P

theorem overallEventualLossProbProj_def (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    overallEventualLossProbProj P Θ T ν₀ =
      (P.«λ₁» * levelEventualLossProb1 P Θ T ν₀ +
        P.«λ₂» * levelEventualLossProb2Proj P Θ T ν₀ +
        P.«λ₃» * levelEventualLossProb3Proj P Θ T ν₀ +
        P.«λ₄» * levelEventualLossProb4Proj P Θ T ν₀) / totalArrivalRate P := by rfl

/-- Shared-capacity-gated overall eventual service probability `lim_{y → ∞} P(Θ, y, T)`. -/
noncomputable def overallEventualServiceProb (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  (P.«λ₁» * levelEventualServiceProb1 P Θ T ν₀ +
    P.«λ₂» * levelEventualServiceProb2 P Θ T ν₀ +
    P.«λ₃» * levelEventualServiceProb3 P Θ T ν₀ +
    P.«λ₄» * levelEventualServiceProb4 P Θ T ν₀) / totalArrivalRate P

theorem overallEventualServiceProb_def (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    overallEventualServiceProb P Θ T ν₀ =
      (P.«λ₁» * levelEventualServiceProb1 P Θ T ν₀ +
        P.«λ₂» * levelEventualServiceProb2 P Θ T ν₀ +
        P.«λ₃» * levelEventualServiceProb3 P Θ T ν₀ +
        P.«λ₄» * levelEventualServiceProb4 P Θ T ν₀) / totalArrivalRate P := by rfl

/-- Shared-capacity-gated overall eventual loss-or-abandonment probability. -/
noncomputable def overallEventualLossProb (T : ℝ) (ν₀ : FourLevelSpace P Θ) : ℝ :=
  (P.«λ₁» * levelEventualLossProb1 P Θ T ν₀ +
    P.«λ₂» * levelEventualLossProb2 P Θ T ν₀ +
    P.«λ₃» * levelEventualLossProb3 P Θ T ν₀ +
    P.«λ₄» * levelEventualLossProb4 P Θ T ν₀) / totalArrivalRate P

theorem overallEventualLossProb_def (T : ℝ) (ν₀ : FourLevelSpace P Θ) :
    overallEventualLossProb P Θ T ν₀ =
      (P.«λ₁» * levelEventualLossProb1 P Θ T ν₀ +
        P.«λ₂» * levelEventualLossProb2 P Θ T ν₀ +
        P.«λ₃» * levelEventualLossProb3 P Θ T ν₀ +
        P.«λ₄» * levelEventualLossProb4 P Θ T ν₀) / totalArrivalRate P := by rfl

private lemma gated_eventual_complement {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T) (ν₀ : FourLevelSpace P Θ)
    {svc loss : FourLevelSpace P Θ → ℝ} (hcomp : ∀ s, svc s = 1 - loss s) :
    ∑ s : FourLevelSpace P Θ,
        (if s.1.totalCallers < P.ℓ then svc s else 0) * fourLevelArrivalDist P Θ T ν₀ s =
      1 - ∑ s : FourLevelSpace P Θ,
        (if s.1.totalCallers < P.ℓ then loss s else 1) * fourLevelArrivalDist P Θ T ν₀ s := by
  have hsum :
      (∑ s : FourLevelSpace P Θ,
        (if s.1.totalCallers < P.ℓ then svc s else 0) * fourLevelArrivalDist P Θ T ν₀ s) +
      (∑ s : FourLevelSpace P Θ,
        (if s.1.totalCallers < P.ℓ then loss s else 1) * fourLevelArrivalDist P Θ T ν₀ s) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ s : FourLevelSpace P Θ,
          ((if s.1.totalCallers < P.ℓ then svc s else 0) * fourLevelArrivalDist P Θ T ν₀ s +
            (if s.1.totalCallers < P.ℓ then loss s else 1) * fourLevelArrivalDist P Θ T ν₀ s)
        = ∑ s : FourLevelSpace P Θ, fourLevelArrivalDist P Θ T ν₀ s :=
          Finset.sum_congr rfl fun s _ ↦ by
            split_ifs
            · rw [hcomp s]; ring
            · ring
      _ = 1 := sum_fourLevelArrivalDist_eq_one hP Θ hT ν₀
  linarith

private lemma proj_eventual_complement {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T) (ν₀ : FourLevelSpace P Θ)
    {svc loss : FourLevelSpace P Θ → ℝ} (hcomp : ∀ s, svc s = 1 - loss s) :
    ∑ s : FourLevelSpace P Θ, svc s * fourLevelArrivalDist P Θ T ν₀ s =
      1 - ∑ s : FourLevelSpace P Θ, loss s * fourLevelArrivalDist P Θ T ν₀ s := by
  have hsum :
      (∑ s : FourLevelSpace P Θ, svc s * fourLevelArrivalDist P Θ T ν₀ s) +
      (∑ s : FourLevelSpace P Θ, loss s * fourLevelArrivalDist P Θ T ν₀ s) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ s : FourLevelSpace P Θ,
          (svc s * fourLevelArrivalDist P Θ T ν₀ s + loss s * fourLevelArrivalDist P Θ T ν₀ s)
        = ∑ s : FourLevelSpace P Θ, fourLevelArrivalDist P Θ T ν₀ s :=
          Finset.sum_congr rfl fun s _ ↦ by rw [hcomp s]; ring
      _ = 1 := sum_fourLevelArrivalDist_eq_one hP Θ hT ν₀
  linarith

/-- Infinite-horizon convergence and complement identity for `levelWaitingProb1` when
`0 < P.θ₁` and `0 < T`. -/
theorem tendsto_levelWaitingProb1_atTop {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (hθ₁ : 0 < P.θ₁) (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    Tendsto (fun y ↦ levelWaitingProb1 P Θ y T ν₀) atTop
        (𝓝 (levelEventualServiceProb1 P Θ T ν₀)) ∧
      levelEventualServiceProb1 P Θ T ν₀ = 1 - levelEventualLossProb1 P Θ T ν₀ := by
  refine ⟨?_, ?_⟩
  · simp only [levelWaitingProb1_def, levelEventualServiceProb1_def]
    exact tendsto_finsetSum Finset.univ fun s _ ↦
      (tendsto_taggedWaitingProb1_atTop hP hθ₁ Θ s).1.mul_const _
  · rw [levelEventualServiceProb1_def, levelEventualLossProb1_def]
    exact proj_eventual_complement hP Θ hT ν₀ fun s ↦
      (tendsto_taggedWaitingProb1_atTop hP hθ₁ Θ s).2

/-- Infinite-horizon convergence and complement identity for `levelWaitingProb2Proj` when
`0 < P.θ₂` and `0 < T`. -/
theorem tendsto_levelWaitingProb2Proj_atTop {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (hθ₂ : 0 < P.θ₂) (Θ : FourLevelThresholds) {T : ℝ}
    (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    Tendsto (fun y ↦ levelWaitingProb2Proj P Θ y T ν₀) atTop
        (𝓝 (levelEventualServiceProb2Proj P Θ T ν₀)) ∧
      levelEventualServiceProb2Proj P Θ T ν₀ = 1 - levelEventualLossProb2Proj P Θ T ν₀ := by
  refine ⟨?_, ?_⟩
  · simp only [levelWaitingProb2Proj_def, levelEventualServiceProb2Proj_def]
    exact tendsto_finsetSum Finset.univ fun s _ ↦
      (tendsto_taggedWaitingProb2_atTop hP hθ₂ Θ (projLevel2 s)).1.mul_const _
  · rw [levelEventualServiceProb2Proj_def, levelEventualLossProb2Proj_def]
    exact proj_eventual_complement hP Θ hT ν₀ fun s ↦
      (tendsto_taggedWaitingProb2_atTop hP hθ₂ Θ (projLevel2 s)).2

/-- Infinite-horizon convergence and complement identity for `levelWaitingProb2` when
`0 < P.θ₂` and `0 < T`. -/
theorem tendsto_levelWaitingProb2_atTop {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (hθ₂ : 0 < P.θ₂) (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    Tendsto (fun y ↦ levelWaitingProb2 P Θ y T ν₀) atTop
        (𝓝 (levelEventualServiceProb2 P Θ T ν₀)) ∧
      levelEventualServiceProb2 P Θ T ν₀ = 1 - levelEventualLossProb2 P Θ T ν₀ := by
  refine ⟨?_, ?_⟩
  · simp only [levelWaitingProb2_def, levelEventualServiceProb2_def]
    refine tendsto_finsetSum Finset.univ fun s _ ↦ ?_
    by_cases hcap : s.1.totalCallers < P.ℓ
    · simp only [hcap, ↓reduceIte]
      exact (tendsto_taggedWaitingProb2_atTop hP hθ₂ Θ (projLevel2 s)).1.mul_const _
    · simp only [hcap, ↓reduceIte, zero_mul]
      exact tendsto_const_nhds
  · rw [levelEventualServiceProb2_def, levelEventualLossProb2_def]
    exact gated_eventual_complement hP Θ hT ν₀ fun s ↦
      (tendsto_taggedWaitingProb2_atTop hP hθ₂ Θ (projLevel2 s)).2

/-- Infinite-horizon convergence and complement identity for `levelWaitingProb3Proj` when
`0 < P.θ₃` and `0 < T`. -/
theorem tendsto_levelWaitingProb3Proj_atTop {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (hθ₃ : 0 < P.θ₃) (Θ : FourLevelThresholds) {T : ℝ}
    (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    Tendsto (fun y ↦ levelWaitingProb3Proj P Θ y T ν₀) atTop
        (𝓝 (levelEventualServiceProb3Proj P Θ T ν₀)) ∧
      levelEventualServiceProb3Proj P Θ T ν₀ = 1 - levelEventualLossProb3Proj P Θ T ν₀ := by
  refine ⟨?_, ?_⟩
  · simp only [levelWaitingProb3Proj_def, levelEventualServiceProb3Proj_def]
    exact tendsto_finsetSum Finset.univ fun s _ ↦
      (tendsto_taggedWaitingProb3_atTop hP hθ₃ Θ (projLevel3 s)).1.mul_const _
  · rw [levelEventualServiceProb3Proj_def, levelEventualLossProb3Proj_def]
    exact proj_eventual_complement hP Θ hT ν₀ fun s ↦
      (tendsto_taggedWaitingProb3_atTop hP hθ₃ Θ (projLevel3 s)).2

/-- Infinite-horizon convergence and complement identity for `levelWaitingProb3` when
`0 < P.θ₃` and `0 < T`. -/
theorem tendsto_levelWaitingProb3_atTop {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (hθ₃ : 0 < P.θ₃) (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    Tendsto (fun y ↦ levelWaitingProb3 P Θ y T ν₀) atTop
        (𝓝 (levelEventualServiceProb3 P Θ T ν₀)) ∧
      levelEventualServiceProb3 P Θ T ν₀ = 1 - levelEventualLossProb3 P Θ T ν₀ := by
  refine ⟨?_, ?_⟩
  · simp only [levelWaitingProb3_def, levelEventualServiceProb3_def]
    refine tendsto_finsetSum Finset.univ fun s _ ↦ ?_
    by_cases hcap : s.1.totalCallers < P.ℓ
    · simp only [hcap, ↓reduceIte]
      exact (tendsto_taggedWaitingProb3_atTop hP hθ₃ Θ (projLevel3 s)).1.mul_const _
    · simp only [hcap, ↓reduceIte, zero_mul]
      exact tendsto_const_nhds
  · rw [levelEventualServiceProb3_def, levelEventualLossProb3_def]
    exact gated_eventual_complement hP Θ hT ν₀ fun s ↦
      (tendsto_taggedWaitingProb3_atTop hP hθ₃ Θ (projLevel3 s)).2

/-- Infinite-horizon convergence and complement identity for `levelWaitingProb4Proj` when
`0 < P.θ₄` and `0 < T`. -/
theorem tendsto_levelWaitingProb4Proj_atTop {P : FourLevelCallCentre}
    (hP : HasNonnegFourLevelParams P) (hθ₄ : 0 < P.θ₄) (Θ : FourLevelThresholds) {T : ℝ}
    (hT : 0 < T) (ν₀ : FourLevelSpace P Θ) :
    Tendsto (fun y ↦ levelWaitingProb4Proj P Θ y T ν₀) atTop
        (𝓝 (levelEventualServiceProb4Proj P Θ T ν₀)) ∧
      levelEventualServiceProb4Proj P Θ T ν₀ = 1 - levelEventualLossProb4Proj P Θ T ν₀ := by
  refine ⟨?_, ?_⟩
  · simp only [levelWaitingProb4Proj_def, levelEventualServiceProb4Proj_def]
    exact tendsto_finsetSum Finset.univ fun s _ ↦
      (tendsto_taggedWaitingProb4_atTop hP hθ₄ Θ (projLevel4 s)).1.mul_const _
  · rw [levelEventualServiceProb4Proj_def, levelEventualLossProb4Proj_def]
    exact proj_eventual_complement hP Θ hT ν₀ fun s ↦
      (tendsto_taggedWaitingProb4_atTop hP hθ₄ Θ (projLevel4 s)).2

/-- Infinite-horizon convergence and complement identity for `levelWaitingProb4` when
`0 < P.θ₄` and `0 < T`. -/
theorem tendsto_levelWaitingProb4_atTop {P : FourLevelCallCentre} (hP : HasNonnegFourLevelParams P)
    (hθ₄ : 0 < P.θ₄) (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    Tendsto (fun y ↦ levelWaitingProb4 P Θ y T ν₀) atTop
        (𝓝 (levelEventualServiceProb4 P Θ T ν₀)) ∧
      levelEventualServiceProb4 P Θ T ν₀ = 1 - levelEventualLossProb4 P Θ T ν₀ := by
  refine ⟨?_, ?_⟩
  · simp only [levelWaitingProb4_def, levelEventualServiceProb4_def]
    refine tendsto_finsetSum Finset.univ fun s _ ↦ ?_
    by_cases hcap : s.1.totalCallers < P.ℓ
    · simp only [hcap, ↓reduceIte]
      exact (tendsto_taggedWaitingProb4_atTop hP hθ₄ Θ (projLevel4 s)).1.mul_const _
    · simp only [hcap, ↓reduceIte, zero_mul]
      exact tendsto_const_nhds
  · rw [levelEventualServiceProb4_def, levelEventualLossProb4_def]
    exact gated_eventual_complement hP Θ hT ν₀ fun s ↦
      (tendsto_taggedWaitingProb4_atTop hP hθ₄ Θ (projLevel4 s)).2

/-- Infinite-horizon convergence and complement identity for `overallWaitingProbProj` under
positive parameters and `0 < T`. -/
theorem tendsto_overallWaitingProbProj_atTop {P : FourLevelCallCentre}
    (hP : HasPositiveFourLevelParams P) (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    Tendsto (fun y ↦ overallWaitingProbProj P Θ y T ν₀) atTop
        (𝓝 (overallEventualServiceProbProj P Θ T ν₀)) ∧
      overallEventualServiceProbProj P Θ T ν₀ = 1 - overallEventualLossProbProj P Θ T ν₀ := by
  have hnn := hP.hasNonneg
  have htot := totalArrivalRate_pos hP
  rw [hasPositiveFourLevelParams_iff] at hP
  rcases hP with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hθ₁, hθ₂, hθ₃, hθ₄, _⟩
  obtain ⟨h1, hc1⟩ := tendsto_levelWaitingProb1_atTop hnn hθ₁ Θ hT ν₀
  obtain ⟨h2, hc2⟩ := tendsto_levelWaitingProb2Proj_atTop hnn hθ₂ Θ hT ν₀
  obtain ⟨h3, hc3⟩ := tendsto_levelWaitingProb3Proj_atTop hnn hθ₃ Θ hT ν₀
  obtain ⟨h4, hc4⟩ := tendsto_levelWaitingProb4Proj_atTop hnn hθ₄ Θ hT ν₀
  refine ⟨?_, ?_⟩
  · simp only [overallWaitingProbProj_def, overallEventualServiceProbProj_def]
    exact ((((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).add
      (h4.const_mul _)).div_const _
  · simp only [overallEventualServiceProbProj_def, overallEventualLossProbProj_def]
    rw [hc1, hc2, hc3, hc4]
    have hlam : totalArrivalRate P = P.«λ₁» + P.«λ₂» + P.«λ₃» + P.«λ₄» := totalArrivalRate_def P
    field_simp [htot.ne']; rw [hlam]; ring

/-- Infinite-horizon convergence and complement identity for `overallWaitingProb` under positive
parameters and `0 < T`. -/
theorem tendsto_overallWaitingProb_atTop {P : FourLevelCallCentre}
    (hP : HasPositiveFourLevelParams P) (Θ : FourLevelThresholds) {T : ℝ} (hT : 0 < T)
    (ν₀ : FourLevelSpace P Θ) :
    Tendsto (fun y ↦ overallWaitingProb P Θ y T ν₀) atTop
        (𝓝 (overallEventualServiceProb P Θ T ν₀)) ∧
      overallEventualServiceProb P Θ T ν₀ = 1 - overallEventualLossProb P Θ T ν₀ := by
  have hnn := hP.hasNonneg
  have htot := totalArrivalRate_pos hP
  rw [hasPositiveFourLevelParams_iff] at hP
  rcases hP with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hθ₁, hθ₂, hθ₃, hθ₄, _⟩
  obtain ⟨h1, hc1⟩ := tendsto_levelWaitingProb1_atTop hnn hθ₁ Θ hT ν₀
  obtain ⟨h2, hc2⟩ := tendsto_levelWaitingProb2_atTop hnn hθ₂ Θ hT ν₀
  obtain ⟨h3, hc3⟩ := tendsto_levelWaitingProb3_atTop hnn hθ₃ Θ hT ν₀
  obtain ⟨h4, hc4⟩ := tendsto_levelWaitingProb4_atTop hnn hθ₄ Θ hT ν₀
  refine ⟨?_, ?_⟩
  · simp only [overallWaitingProb_def, overallEventualServiceProb_def]
    exact ((((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).add
      (h4.const_mul _)).div_const _
  · simp only [overallEventualServiceProb_def, overallEventualLossProb_def]
    rw [hc1, hc2, hc3, hc4]
    have hlam : totalArrivalRate P = P.«λ₁» + P.«λ₂» + P.«λ₃» + P.«λ₄» := totalArrivalRate_def P
    field_simp [htot.ne']; rw [hlam]; ring

end InfiniteHorizonLimits

/-! ### 3. Optimal reservation threshold vectors for service-level maximization -/

section ThresholdOptimization

variable (P : FourLevelCallCentre)

/-- Existence of an admissible reservation threshold vector maximizing any real-valued service-level
objective `F : ∀ Θ, FourLevelSpace P Θ → ℝ` over any admissible initial state family `ν₀`. -/
theorem exists_max_thresholds_of_family (F : ∀ Θ, FourLevelSpace P Θ → ℝ)
    (ν₀ : ∀ Θ, IsAdmissibleThresholds P Θ → FourLevelSpace P Θ) :
    ∃ Θ_opt ∈ admissibleThresholdsFinset P, ∃ h_opt : IsAdmissibleThresholds P Θ_opt,
      ∀ Θ' (hΘ' : IsAdmissibleThresholds P Θ'), F Θ' (ν₀ Θ' hΘ') ≤ F Θ_opt (ν₀ Θ_opt h_opt) := by
  let g : FourLevelThresholds → ℝ := fun Θ ↦
    if hΘ : IsAdmissibleThresholds P Θ then F Θ (ν₀ Θ hΘ) else 0
  obtain ⟨Θ_opt, hmem, hmax⟩ :=
    Finset.exists_max_image (admissibleThresholdsFinset P) g (admissibleThresholdsFinset_nonempty P)
  have hopt : IsAdmissibleThresholds P Θ_opt := (mem_admissibleThresholdsFinset P Θ_opt).mp hmem
  refine ⟨Θ_opt, hmem, hopt, fun Θ' hΘ' ↦ ?_⟩
  have hle := hmax Θ' ((mem_admissibleThresholdsFinset P Θ').mpr hΘ')
  simpa only [g, hΘ', hopt, ↓reduceDIte] using hle

/-- Existence of an admissible reservation threshold vector minimizing any real-valued objective
`F : ∀ Θ, FourLevelSpace P Θ → ℝ` over any admissible initial state family `ν₀`. -/
theorem exists_min_thresholds_of_family (F : ∀ Θ, FourLevelSpace P Θ → ℝ)
    (ν₀ : ∀ Θ, IsAdmissibleThresholds P Θ → FourLevelSpace P Θ) :
    ∃ Θ_min ∈ admissibleThresholdsFinset P, ∃ h_min : IsAdmissibleThresholds P Θ_min,
      ∀ Θ' (hΘ' : IsAdmissibleThresholds P Θ'), F Θ_min (ν₀ Θ_min h_min) ≤ F Θ' (ν₀ Θ' hΘ') := by
  let g : FourLevelThresholds → ℝ := fun Θ ↦
    if hΘ : IsAdmissibleThresholds P Θ then F Θ (ν₀ Θ hΘ) else 0
  obtain ⟨Θ_min, hmem, hmin⟩ :=
    Finset.exists_min_image (admissibleThresholdsFinset P) g (admissibleThresholdsFinset_nonempty P)
  have hmin_adm : IsAdmissibleThresholds P Θ_min :=
    (mem_admissibleThresholdsFinset P Θ_min).mp hmem
  refine ⟨Θ_min, hmem, hmin_adm, fun Θ' hΘ' ↦ ?_⟩
  have hle := hmin Θ' ((mem_admissibleThresholdsFinset P Θ').mpr hΘ')
  simpa only [g, hΘ', hmin_adm, ↓reduceDIte] using hle

/-- Existence of an optimal admissible threshold vector maximizing `overallWaitingProb` for any
admissible initial state family `ν₀`. -/
theorem exists_optimal_overallWaitingProb_thresholds (y T : ℝ)
    (ν₀ : ∀ Θ, IsAdmissibleThresholds P Θ → FourLevelSpace P Θ) :
    ∃ Θ_opt ∈ admissibleThresholdsFinset P, ∃ h_opt : IsAdmissibleThresholds P Θ_opt,
      ∀ Θ' (hΘ' : IsAdmissibleThresholds P Θ'),
        overallWaitingProb P Θ' y T (ν₀ Θ' hΘ') ≤
          overallWaitingProb P Θ_opt y T (ν₀ Θ_opt h_opt) :=
  exists_max_thresholds_of_family P (fun Θ s ↦ overallWaitingProb P Θ y T s) ν₀

/-- Existence of a worst-case admissible threshold vector minimizing `overallWaitingProb` for any
admissible initial state family `ν₀`. -/
theorem exists_worst_overallWaitingProb_thresholds (y T : ℝ)
    (ν₀ : ∀ Θ, IsAdmissibleThresholds P Θ → FourLevelSpace P Θ) :
    ∃ Θ_min ∈ admissibleThresholdsFinset P, ∃ h_min : IsAdmissibleThresholds P Θ_min,
      ∀ Θ' (hΘ' : IsAdmissibleThresholds P Θ'),
        overallWaitingProb P Θ_min y T (ν₀ Θ_min h_min) ≤
          overallWaitingProb P Θ' y T (ν₀ Θ' hΘ') :=
  exists_min_thresholds_of_family P (fun Θ s ↦ overallWaitingProb P Θ y T s) ν₀

/-- Existence of an optimal admissible threshold vector maximizing `overallWaitingProbProj` for
any admissible initial state family `ν₀`. -/
theorem exists_optimal_overallWaitingProbProj_thresholds (y T : ℝ)
    (ν₀ : ∀ Θ, IsAdmissibleThresholds P Θ → FourLevelSpace P Θ) :
    ∃ Θ_opt ∈ admissibleThresholdsFinset P, ∃ h_opt : IsAdmissibleThresholds P Θ_opt,
      ∀ Θ' (hΘ' : IsAdmissibleThresholds P Θ'),
        overallWaitingProbProj P Θ' y T (ν₀ Θ' hΘ') ≤
          overallWaitingProbProj P Θ_opt y T (ν₀ Θ_opt h_opt) :=
  exists_max_thresholds_of_family P (fun Θ s ↦ overallWaitingProbProj P Θ y T s) ν₀

/-- Existence of optimal admissible thresholds for `levelWaitingProb1` through
`levelWaitingProb4`. -/
theorem exists_optimal_per_level_waiting_thresholds (y T : ℝ)
    (ν₀ : ∀ Θ, IsAdmissibleThresholds P Θ → FourLevelSpace P Θ) :
    (∃ Θ₁ ∈ admissibleThresholdsFinset P, ∃ h₁ : IsAdmissibleThresholds P Θ₁,
      ∀ Θ' (hΘ' : IsAdmissibleThresholds P Θ'),
        levelWaitingProb1 P Θ' y T (ν₀ Θ' hΘ') ≤ levelWaitingProb1 P Θ₁ y T (ν₀ Θ₁ h₁)) ∧
    (∃ Θ₂ ∈ admissibleThresholdsFinset P, ∃ h₂ : IsAdmissibleThresholds P Θ₂,
      ∀ Θ' (hΘ' : IsAdmissibleThresholds P Θ'),
        levelWaitingProb2 P Θ' y T (ν₀ Θ' hΘ') ≤ levelWaitingProb2 P Θ₂ y T (ν₀ Θ₂ h₂)) ∧
    (∃ Θ₃ ∈ admissibleThresholdsFinset P, ∃ h₃ : IsAdmissibleThresholds P Θ₃,
      ∀ Θ' (hΘ' : IsAdmissibleThresholds P Θ'),
        levelWaitingProb3 P Θ' y T (ν₀ Θ' hΘ') ≤ levelWaitingProb3 P Θ₃ y T (ν₀ Θ₃ h₃)) ∧
    (∃ Θ₄ ∈ admissibleThresholdsFinset P, ∃ h₄ : IsAdmissibleThresholds P Θ₄,
      ∀ Θ' (hΘ' : IsAdmissibleThresholds P Θ'),
        levelWaitingProb4 P Θ' y T (ν₀ Θ' hΘ') ≤ levelWaitingProb4 P Θ₄ y T (ν₀ Θ₄ h₄)) :=
  ⟨exists_max_thresholds_of_family P (fun Θ s ↦ levelWaitingProb1 P Θ y T s) ν₀,
   exists_max_thresholds_of_family P (fun Θ s ↦ levelWaitingProb2 P Θ y T s) ν₀,
   exists_max_thresholds_of_family P (fun Θ s ↦ levelWaitingProb3 P Θ y T s) ν₀,
   exists_max_thresholds_of_family P (fun Θ s ↦ levelWaitingProb4 P Θ y T s) ν₀⟩

/-- Specialization of `exists_optimal_overallWaitingProb_thresholds` starting from the empty
call centre state `emptyFourLevelSpaceState P Θ`. -/
theorem exists_optimal_overallWaitingProb_empty (y T : ℝ) :
    ∃ Θ_opt ∈ admissibleThresholdsFinset P, IsAdmissibleThresholds P Θ_opt ∧
      ∀ Θ', IsAdmissibleThresholds P Θ' →
        overallWaitingProb P Θ' y T (emptyFourLevelSpaceState P Θ') ≤
          overallWaitingProb P Θ_opt y T (emptyFourLevelSpaceState P Θ_opt) := by
  obtain ⟨Θ_opt, hmem, hopt, hmax⟩ := exists_optimal_overallWaitingProb_thresholds P y T
    (fun Θ _ ↦ emptyFourLevelSpaceState P Θ)
  exact ⟨Θ_opt, hmem, hopt, fun Θ' hΘ' ↦ hmax Θ' hΘ'⟩

/-- Specialization of `exists_worst_overallWaitingProb_thresholds` starting from the empty
call centre state `emptyFourLevelSpaceState P Θ`. -/
theorem exists_worst_overallWaitingProb_empty (y T : ℝ) :
    ∃ Θ_min ∈ admissibleThresholdsFinset P, IsAdmissibleThresholds P Θ_min ∧
      ∀ Θ', IsAdmissibleThresholds P Θ' →
        overallWaitingProb P Θ_min y T (emptyFourLevelSpaceState P Θ_min) ≤
          overallWaitingProb P Θ' y T (emptyFourLevelSpaceState P Θ') := by
  obtain ⟨Θ_min, hmem, hmin, hle⟩ := exists_worst_overallWaitingProb_thresholds P y T
    (fun Θ _ ↦ emptyFourLevelSpaceState P Θ)
  exact ⟨Θ_min, hmem, hmin, fun Θ' hΘ' ↦ hle Θ' hΘ'⟩

/-- Specialization of `exists_optimal_overallWaitingProb_thresholds` on `table9WaitingExample`
starting from the non-empty initial state `waitingInitialFourLevelSpaceState Θ hΘ`. -/
theorem exists_optimal_overallWaitingProb_table9Waiting (y T : ℝ) :
    ∃ Θ_opt ∈ admissibleThresholdsFinset table9WaitingExample,
      ∃ h_opt : IsAdmissibleThresholds table9WaitingExample Θ_opt,
      ∀ Θ' (hΘ' : IsAdmissibleThresholds table9WaitingExample Θ'),
        overallWaitingProb table9WaitingExample Θ' y T
            (waitingInitialFourLevelSpaceState Θ' hΘ') ≤
          overallWaitingProb table9WaitingExample Θ_opt y T
            (waitingInitialFourLevelSpaceState Θ_opt h_opt) :=
  exists_optimal_overallWaitingProb_thresholds table9WaitingExample y T
    waitingInitialFourLevelSpaceState

/-- Specialization of `exists_worst_overallWaitingProb_thresholds` on `table9WaitingExample`
starting from the non-empty initial state `waitingInitialFourLevelSpaceState Θ hΘ`. -/
theorem exists_worst_overallWaitingProb_table9Waiting (y T : ℝ) :
    ∃ Θ_min ∈ admissibleThresholdsFinset table9WaitingExample,
      ∃ h_min : IsAdmissibleThresholds table9WaitingExample Θ_min,
      ∀ Θ' (hΘ' : IsAdmissibleThresholds table9WaitingExample Θ'),
        overallWaitingProb table9WaitingExample Θ_min y T
            (waitingInitialFourLevelSpaceState Θ_min h_min) ≤
          overallWaitingProb table9WaitingExample Θ' y T
            (waitingInitialFourLevelSpaceState Θ' hΘ') :=
  exists_worst_overallWaitingProb_thresholds table9WaitingExample y T
    waitingInitialFourLevelSpaceState

end ThresholdOptimization

/-! ### 4. Shared-buffer capacity blocking counterexample and joint benchmark certification -/

section CounterexampleAndBenchmark

/-- For any conservative Markov generator `Q` on a finite state space `S` and `0 < T`, the
uniform-arrival probability `arrivalStateDist Q T s₀ s₀` of observing the initial state `s₀` is
strictly positive. -/
private lemma arrivalStateDist_diag_pos {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {T : ℝ} (hT : 0 < T) (s₀ : S) :
    0 < arrivalStateDist Q T s₀ s₀ := by
  rw [arrivalStateDist_def, occupationTime_def, Matrix.matrixIntervalIntegral_apply]
  have hcont : Continuous fun u : ℝ ↦ NormedSpace.exp (u • Q) s₀ s₀ :=
    (continuous_apply_apply s₀ s₀).comp (Matrix.continuous_exp_smul Q)
  have h0 : NormedSpace.exp ((0 : ℝ) • Q) s₀ s₀ = 1 := by
    simp [zero_smul, NormedSpace.exp_zero]
  have hnhds : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < NormedSpace.exp (u • Q) s₀ s₀ :=
    hcont.continuousAt.eventually (by dsimp only; rw [h0]; exact Ioi_mem_nhds zero_lt_one)
  rcases Metric.eventually_nhds_iff.mp hnhds with ⟨δ, hδ, hpos⟩
  let b := min T (δ / 2)
  have hb_pos : 0 < b := lt_min hT (half_pos hδ)
  have hb_le : b ≤ T := min_le_left T (δ / 2)
  have hsub_pos : 0 < ∫ u in (0 : ℝ)..b, NormedSpace.exp (u • Q) s₀ s₀ := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable 0 b)
      (fun u hu ↦ hpos ?_) hb_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
    exact lt_of_lt_of_le hu.2 ((min_le_right T (δ / 2)).trans (half_lt_self hδ).le)
  have htail_nonneg : 0 ≤ ∫ u in b..T, NormedSpace.exp (u • Q) s₀ s₀ := by
    refine intervalIntegral.integral_nonneg hb_le fun u hu ↦ ?_
    exact ((Matrix.isMetzler_iff_forall_exp_nonneg Q).mp hQ.isMetzler u
      (hb_pos.le.trans hu.1)).apply s₀ s₀
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 b) (hcont.intervalIntegrable b T)
  exact div_pos (by linarith [hsplit]) hT

/-- Shared-buffer capacity blocking counterexample on `table4Example1` (`ℓ = 10`) with zero
reservation `Θ = (0, 0, 0)`: at the reachable full-capacity state `sFull = (10, 2, 0, 0, 0, 0, 0)`,
all 10 callers are level-1 callers (3 in same-level service, 2 at level 2, and 5 queued), so
`sFull` is blocked at capacity (`isBlocked1`), yet its reduced projections `(2, 0, 0, 0, 0, 0)`,
`(0, 0, 0, 0)`, and `(0, 0)` see levels 3 and 4 completely idle, are not blocked under the
reduced-sum checks (`a₁ + b + c + d = 2 < 10`, `b₁ + c + d = 0 < 10`, `c₁ + d = 0 < 10`), and
report immediate service (`taggedWaitingProbk = 1` for `k = 2, 3, 4`). Because
`fourLevelArrivalDist table4Example1 Θ T sFull sFull > 0` for every `T > 0`, the literal
reduced-projection formulas strictly exceed the shared-capacity-gated probabilities
`levelWaitingProbk < levelWaitingProbkProj` (`k = 2, 3, 4`) and
`overallWaitingProb < overallWaitingProbProj` for every `T > 0` and `y ≥ 0`. -/
theorem reducedProjection_unblocked_at_capacity_table4Example1 :
    let P := table4Example1
    let Θ := zeroFourLevelThresholds
    ∃ hsFull : MemFourLevelSpace P Θ ⟨10, 2, 0, 0, 0, 0, 0⟩,
      let sFull : FourLevelSpace P Θ := ⟨⟨10, 2, 0, 0, 0, 0, 0⟩, hsFull⟩
      HasPositiveFourLevelParams P ∧ IsAdmissibleThresholds P Θ ∧
      sFull.1.totalCallers = P.ℓ ∧ isBlocked1 P sFull.1 ∧
      ¬ isBlocked2 P (projLevel2 sFull).1 ∧ isImmediate2 P Θ (projLevel2 sFull).1 ∧
      ¬ isBlocked3 P (projLevel3 sFull).1 ∧ isImmediate3 P Θ (projLevel3 sFull).1 ∧
      ¬ isBlocked4 P (projLevel4 sFull).1 ∧ isImmediate4 P (projLevel4 sFull).1 ∧
      (∀ y : ℝ,
        taggedWaitingProb2 P Θ y (projLevel2 sFull) = 1 ∧
        taggedWaitingProb3 P Θ y (projLevel3 sFull) = 1 ∧
        taggedWaitingProb4 P Θ y (projLevel4 sFull) = 1) ∧
      (∀ {T y : ℝ}, 0 < T → 0 ≤ y →
        0 < fourLevelArrivalDist P Θ T sFull sFull ∧
        levelWaitingProb2 P Θ y T sFull < levelWaitingProb2Proj P Θ y T sFull ∧
        levelWaitingProb3 P Θ y T sFull < levelWaitingProb3Proj P Θ y T sFull ∧
        levelWaitingProb4 P Θ y T sFull < levelWaitingProb4Proj P Θ y T sFull ∧
        overallWaitingProb P Θ y T sFull < overallWaitingProbProj P Θ y T sFull) := by
  let P := table4Example1
  let Θ := zeroFourLevelThresholds
  have hsFull : MemFourLevelSpace P Θ ⟨10, 2, 0, 0, 0, 0, 0⟩ := by
    rw [memFourLevelSpace_iff, FourLevelState.totalCallers_apply]
    simp [P, Θ, table4Example1_def, zeroFourLevelThresholds_def]
  let sFull : FourLevelSpace P Θ := ⟨⟨10, 2, 0, 0, 0, 0, 0⟩, hsFull⟩
  have hpos := hasPositiveFourLevelParams_table4Example1
  have hΘ := isAdmissibleThresholds_zero P
  have htot : sFull.1.totalCallers = P.ℓ := by
    simp [sFull, P, table4Example1_def, FourLevelState.totalCallers_apply]
  have hb1 : isBlocked1 P sFull.1 := (isBlocked1_iff P sFull.1).mpr htot
  have hnb2 : ¬ isBlocked2 P (projLevel2 sFull).1 := by
    simp [isBlocked2_iff, coe_projLevel2, sFull, P, table4Example1_def]
  have him2 : isImmediate2 P Θ (projLevel2 sFull).1 := by
    simp [isImmediate2_iff, coe_projLevel2, sFull, P, Θ, table4Example1_def,
      zeroFourLevelThresholds_def]
  have hnb3 : ¬ isBlocked3 P (projLevel3 sFull).1 := by
    simp [isBlocked3_iff, coe_projLevel3, sFull, P, table4Example1_def]
  have him3 : isImmediate3 P Θ (projLevel3 sFull).1 := by
    simp [isImmediate3_iff, coe_projLevel3, sFull, P, table4Example1_def]
  have hnb4 : ¬ isBlocked4 P (projLevel4 sFull).1 := by
    simp [isBlocked4_iff, coe_projLevel4, sFull, P, table4Example1_def]
  have him4 : isImmediate4 P (projLevel4 sFull).1 := by
    simp [isImmediate4_iff, coe_projLevel4, sFull, P, table4Example1_def]
  refine ⟨hsFull, hpos, hΘ, htot, hb1, hnb2, him2, hnb3, him3, hnb4, him4, fun y ↦ ?_, ?_⟩
  · exact ⟨taggedWaitingProb2_of_isImmediate P Θ y hnb2 him2,
      taggedWaitingProb3_of_isImmediate P Θ y hnb3 him3,
      taggedWaitingProb4_of_isImmediate P Θ y hnb4 him4⟩
  · intro T y hT hy
    have hdiag : 0 < fourLevelArrivalDist P Θ T sFull sFull := by
      rw [fourLevelArrivalDist_def]
      exact arrivalStateDist_diag_pos (isMarkovGenerator_fourLevelGenerator hpos.hasNonneg Θ) hT
        sFull
    have hsFull_mem : sFull ∈
        Finset.univ.filter (fun s : FourLevelSpace P Θ ↦ s.1.totalCallers = P.ℓ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ sFull, htot⟩
    have hlt2 : levelWaitingProb2 P Θ y T sFull < levelWaitingProb2Proj P Θ y T sFull := by
      have hdiff : 0 < levelWaitingProb2Proj P Θ y T sFull - levelWaitingProb2 P Θ y T sFull := by
        rw [levelWaitingProb2Proj_sub_levelWaitingProb2]
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun s _ ↦ mul_nonneg
          (taggedWaitingProb2_bounds hpos.hasNonneg Θ hy (projLevel2 s)).1
          (fourLevelArrivalDist_nonneg hpos.hasNonneg Θ hT sFull s)) hsFull_mem)
        rw [taggedWaitingProb2_of_isImmediate P Θ y hnb2 him2, one_mul]
        exact hdiag
      linarith
    have hlt3 : levelWaitingProb3 P Θ y T sFull < levelWaitingProb3Proj P Θ y T sFull := by
      have hdiff : 0 < levelWaitingProb3Proj P Θ y T sFull - levelWaitingProb3 P Θ y T sFull := by
        rw [levelWaitingProb3Proj_sub_levelWaitingProb3]
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun s _ ↦ mul_nonneg
          (taggedWaitingProb3_bounds hpos.hasNonneg Θ hy (projLevel3 s)).1
          (fourLevelArrivalDist_nonneg hpos.hasNonneg Θ hT sFull s)) hsFull_mem)
        rw [taggedWaitingProb3_of_isImmediate P Θ y hnb3 him3, one_mul]
        exact hdiag
      linarith
    have hlt4 : levelWaitingProb4 P Θ y T sFull < levelWaitingProb4Proj P Θ y T sFull := by
      have hdiff : 0 < levelWaitingProb4Proj P Θ y T sFull - levelWaitingProb4 P Θ y T sFull := by
        rw [levelWaitingProb4Proj_sub_levelWaitingProb4]
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun s _ ↦ mul_nonneg
          (taggedWaitingProb4_bounds hpos.hasNonneg Θ hy (projLevel4 s)).1
          (fourLevelArrivalDist_nonneg hpos.hasNonneg Θ hT sFull s)) hsFull_mem)
        rw [taggedWaitingProb4_of_isImmediate P Θ y hnb4 him4, one_mul]
        exact hdiag
      linarith
    have hlt_all : overallWaitingProb P Θ y T sFull < overallWaitingProbProj P Θ y T sFull := by
      rw [overallWaitingProb_def, overallWaitingProbProj_def]
      refine div_lt_div_of_pos_right ?_ (totalArrivalRate_pos hpos)
      rw [hasPositiveFourLevelParams_iff] at hpos
      rcases hpos with ⟨_, _, _, _, _, _, hl2, hl3, hl4, _⟩
      nlinarith
    exact ⟨hdiag, hlt2, hlt3, hlt4, hlt_all⟩

/-- Joint intended-domain non-vacuity certification across the paper's benchmark tables
`table4Example1`, `table8DistExample`, and `table9WaitingExample`: simultaneously certifies
Markov generator conservativity, rational Laplace equations and Euler inversion convergence for
expected cost, occupation conservation and uniform-arrival PMF normalization, piecewise rational
Laplace systems for all four tagged-caller levels, `[0, 1]` bounds, `y`-monotonicity, `y → ∞`
absorption convergence, and existence of optimal admissible reservation threshold vectors. -/
theorem fourLevel_benchmark_suite_certified :
    (∀ (P : FourLevelCallCentre),
      (P = table4Example1 ∨ P = table8DistExample ∨ P = table9WaitingExample) →
      ∀ (Θ : FourLevelThresholds), IsAdmissibleThresholds P Θ →
      (fourLevelGenerator P Θ).IsMarkovGenerator ∧
      (∀ s_lap > 0, ∀ s : FourLevelSpace P Θ,
        expectedAbandonLossLaplace P Θ s_lap s =
          fourLevelCostXi P Θ s_lap s / fourLevelCostPsi P s_lap s.1) ∧
      (∀ (a T : ℝ), 0 < a → 0 < T → ∀ M₁ : ℕ, ∀ s : FourLevelSpace P Θ,
        Tendsto (fun M₂ : ℕ ↦ expectedAbandonLossEulerApprox P Θ a M₁ M₂ T s) atTop
          (𝓝 (abateWhittDisc (fun u ↦ expectedAbandonLossCost P Θ u s) a T))) ∧
      (∀ T > 0, ∀ ν₀ : FourLevelSpace P Θ,
        ∑ s : FourLevelSpace P Θ, fourLevelOccupationTime P Θ T ν₀ s = T ∧
        ∑ s : FourLevelSpace P Θ, fourLevelArrivalDist P Θ T ν₀ s = 1 ∧
        ∀ hPnn : HasNonnegFourLevelParams P, ∀ hT : 0 < T, ∀ s : FourLevelSpace P Θ,
          fourLevelArrivalPMF hPnn Θ hT ν₀ s =
            ENNReal.ofReal (fourLevelArrivalDist P Θ T ν₀ s)) ∧
      (∀ s_lap > 0, ∀ (u₁ : FourLevelSpace P Θ) (u₂ : Level2Space P Θ)
        (u₃ : Level3Space P Θ) (u₄ : Level4Space P Θ),
        taggedWaitingLaplace1 P Θ s_lap u₁ =
          (if isBlocked1 P u₁.1 then 0
          else if isImmediate1 P Θ u₁.1 then 1 / s_lap
          else level1LaplaceNumer P Θ (taggedWaitingLaplace1 P Θ s_lap) u₁.1 /
            level1LaplaceDenom P s_lap u₁.1) ∧
        taggedWaitingLaplace2 P Θ s_lap u₂ =
          (if isBlocked2 P u₂.1 then 0
          else if isImmediate2 P Θ u₂.1 then 1 / s_lap
          else level2LaplaceNumer P Θ (taggedWaitingLaplace2 P Θ s_lap) u₂.1 /
            level2LaplaceDenom P s_lap u₂.1) ∧
        taggedWaitingLaplace3 P Θ s_lap u₃ =
          (if isBlocked3 P u₃.1 then 0
          else if isImmediate3 P Θ u₃.1 then 1 / s_lap
          else level3LaplaceNumer P Θ (taggedWaitingLaplace3 P Θ s_lap) u₃.1 /
            level3LaplaceDenom P s_lap u₃.1) ∧
        taggedWaitingLaplace4 P Θ s_lap u₄ =
          (if u₄.1.c₁ + u₄.1.d = P.ℓ then 0
          else if u₄.1.d < P.k₄ - u₄.1.c₁ then 1 / s_lap
          else
            ((u₄.1.c₁ : ℝ) * P.μ₃' *
                extendLevel4 P Θ (taggedWaitingLaplace4 P Θ s_lap) ⟨u₄.1.c₁ - 1, u₄.1.d⟩ +
              (((P.k₄ - u₄.1.c₁ : ℕ) : ℝ) * P.μ₄ +
                ((u₄.1.d - (P.k₄ - u₄.1.c₁) : ℕ) : ℝ) * P.θ₄) *
                extendLevel4 P Θ (taggedWaitingLaplace4 P Θ s_lap) ⟨u₄.1.c₁, u₄.1.d - 1⟩) /
            ((u₄.1.c₁ : ℝ) * P.μ₃' + ((P.k₄ - u₄.1.c₁ : ℕ) : ℝ) * P.μ₄ +
              ((u₄.1.d + 1 - (P.k₄ - u₄.1.c₁) : ℕ) : ℝ) * P.θ₄ + s_lap))) ∧
      (∀ (y T : ℝ), 0 ≤ y → 0 < T → ∀ ν₀ : FourLevelSpace P Θ,
        0 ≤ overallWaitingProb P Θ y T ν₀ ∧ overallWaitingProb P Θ y T ν₀ ≤ 1 ∧
        overallWaitingProb P Θ y T ν₀ ≤ overallWaitingProbProj P Θ y T ν₀) ∧
      (∀ T > 0, ∀ ν₀ : FourLevelSpace P Θ,
        MonotoneOn (fun y ↦ overallWaitingProb P Θ y T ν₀) (Ici 0) ∧
        Tendsto (fun y ↦ overallWaitingProb P Θ y T ν₀) atTop
          (𝓝 (overallEventualServiceProb P Θ T ν₀)) ∧
        overallEventualServiceProb P Θ T ν₀ = 1 - overallEventualLossProb P Θ T ν₀)) ∧
    (∃ Θ_empty ∈ admissibleThresholdsFinset table8DistExample,
      IsAdmissibleThresholds table8DistExample Θ_empty ∧
      ∀ Θ', IsAdmissibleThresholds table8DistExample Θ' →
        overallWaitingProb table8DistExample Θ' 1 60
            (emptyFourLevelSpaceState table8DistExample Θ') ≤
          overallWaitingProb table8DistExample Θ_empty 1 60
            (emptyFourLevelSpaceState table8DistExample Θ_empty)) ∧
    (∃ Θ_wait ∈ admissibleThresholdsFinset table9WaitingExample,
      ∃ h_wait : IsAdmissibleThresholds table9WaitingExample Θ_wait,
      ∀ Θ' (hΘ' : IsAdmissibleThresholds table9WaitingExample Θ'),
        overallWaitingProb table9WaitingExample Θ' (1 / 3) 60
            (waitingInitialFourLevelSpaceState Θ' hΘ') ≤
          overallWaitingProb table9WaitingExample Θ_wait (1 / 3) 60
            (waitingInitialFourLevelSpaceState Θ_wait h_wait)) ∧
    (∃ Θ_cost ∈ admissibleThresholdsFinset table4Example1,
      IsAdmissibleThresholds table4Example1 Θ_cost ∧
      ∀ Θ', IsAdmissibleThresholds table4Example1 Θ' →
        expectedAbandonLossCost table4Example1 Θ_cost 60
            (emptyFourLevelSpaceState table4Example1 Θ_cost) ≤
          expectedAbandonLossCost table4Example1 Θ' 60
            (emptyFourLevelSpaceState table4Example1 Θ')) := by
  refine ⟨fun P hP Θ _ ↦ ?_,
    exists_optimal_overallWaitingProb_empty table8DistExample 1 60,
    exists_optimal_overallWaitingProb_table9Waiting (1 / 3) 60,
    exists_optimal_cost_thresholds table4Example1 60⟩
  have hpos : HasPositiveFourLevelParams P := by
    rcases hP with rfl | rfl | rfl
    · exact hasPositiveFourLevelParams_table4Example1
    · exact hasPositiveFourLevelParams_table8DistExample
    · exact hasPositiveFourLevelParams_table9WaitingExample
  have hnn := hpos.hasNonneg
  refine ⟨isMarkovGenerator_fourLevelGenerator hnn Θ,
    fun s_lap hs s ↦ expectedAbandonLossLaplace_eq_xi_div_psi hnn Θ hs s,
    fun a T ha hT M₁ s ↦ tendsto_expectedAbandonLossEulerApprox_atTop hnn Θ ha hT M₁ s,
    fun T hT ν₀ ↦ ⟨sum_fourLevelOccupationTime_eq hnn Θ T ν₀,
      sum_fourLevelArrivalDist_eq_one hnn Θ hT ν₀,
      fun hPnn hT' s ↦ fourLevelArrivalPMF_apply hPnn Θ hT' ν₀ s⟩,
    fun s_lap hs u₁ u₂ u₃ u₄ ↦ ⟨taggedWaitingLaplace1_eq hnn Θ hs u₁,
      taggedWaitingLaplace2_eq hnn Θ hs u₂, taggedWaitingLaplace3_eq hnn Θ hs u₃,
      taggedWaitingLaplace4_eq hnn Θ hs u₄⟩,
    fun y T hy hT ν₀ ↦ ⟨(overallWaitingProb_bounds hnn Θ hy hT ν₀).1,
      (overallWaitingProb_bounds hnn Θ hy hT ν₀).2,
      overallWaitingProb_le_overallWaitingProbProj hnn Θ hy hT ν₀⟩,
    fun T hT ν₀ ↦ ⟨monotoneOn_overallWaitingProb hnn Θ hT ν₀,
      (tendsto_overallWaitingProb_atTop hpos Θ hT ν₀).1,
      (tendsto_overallWaitingProb_atTop hpos Θ hT ν₀).2⟩⟩

end CounterexampleAndBenchmark

end Papers.arxiv_2403_16399
