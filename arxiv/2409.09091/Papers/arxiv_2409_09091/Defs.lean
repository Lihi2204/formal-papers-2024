module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Lindskog, Mario V. Wüthrich, "Claims
   processing and costs under capacity constraints", arXiv:2409.09091 (v1),
   https://arxiv.org/abs/2409.09091. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# Claims Processing Systems Under Capacity Constraints: Core Definitions and Assumptions

This module formalizes the foundational aggregate processes, sufficient-capacity events,
conditional processing probabilities, natural $\sigma$-algebras, and standing assumptions for
discrete-time insurance claims processing under capacity constraints, following Lindskog and
Wüthrich (`arXiv:2409.09091v1`).

## Main declarations

- `Papers.«arxiv-2409.09091».reportedAgg`, `Papers.«arxiv-2409.09091».processedAgg`,
  `Papers.«arxiv-2409.09091».backlogAgg`, `Papers.«arxiv-2409.09091».totalExpectedReported`:
  calendar-period aggregate reported, processed, and backlog claims and total expected reportings.
- `Papers.«arxiv-2409.09091».scEvent`, `Papers.«arxiv-2409.09091».scbEvent`:
  sufficient-capacity events $\mathrm{SC}_t$ and $\mathrm{SCB}_t$.
- `Papers.«arxiv-2409.09091».backlogProcProb`, `Papers.«arxiv-2409.09091».reportedProcProb`,
  `Papers.«arxiv-2409.09091».reportedUnprocProb`, `Papers.«arxiv-2409.09091».unprocessedReported`,
  `Papers.«arxiv-2409.09091».backlogRetention`:
  backlog-first processing probabilities and auxiliary factors $F_t$ and $G_t$.
- `Papers.«arxiv-2409.09091».calE`, `Papers.«arxiv-2409.09091».calF`,
  `Papers.«arxiv-2409.09091».calG`, `Papers.«arxiv-2409.09091».calH`,
  `Papers.«arxiv-2409.09091».futureAggSigma`, `Papers.«arxiv-2409.09091».futureSystemSigma`,
  `Papers.«arxiv-2409.09091».presentCapFutureAggSigma`:
  generated $\sigma$-algebras of the claims processing system.
- `Papers.«arxiv-2409.09091».IsClaimsRunoff`,
  `Papers.«arxiv-2409.09091».IsBacklogFirstSharing`,
  `Papers.«arxiv-2409.09091».IsSplitBacklogFirstSharing`,
  `Papers.«arxiv-2409.09091».IsStationaryClaimsRunoff`:
  standing runoff, capacity-sharing, and stationarity assumptions.

## Source correspondence

- `Backlog_v5.tex:186-200`: `reportedAgg`, `processedAgg`, `backlogAgg`, `scEvent`.
- `Backlog_v5.tex:203-229` (`\label{assump:axioms}`): `IsClaimsRunoff`.
- `Backlog_v5.tex:233-240`: `calE`, `calF`, `calG`, `calH` and inclusion lattice.
- `Backlog_v5.tex:383-431` (`\label{assump:processing}`): `scbEvent`, `backlogProcProb`,
  `reportedProcProb`, `IsSplitBacklogFirstSharing`, `IsBacklogFirstSharing`.
- `Backlog_v5.tex:455-461` (`\label{assump:stationary_system}`): `IsStationaryClaimsRunoff`.
- `Backlog_v5.tex:494-498`: `unprocessedReported` ($F_t$), `backlogRetention` ($G_t$).
-/

public section

namespace Papers.arxiv_2409_09091

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### Aggregate processes, capacity events, and processing factors -/

section Aggregates

variable {Ω : Type*}

/-- Total reported claims during calendar period `t` across reporting delays `0, ..., J`. -/
def reportedAgg (J : ℕ) (R : ℤ → ℕ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), R (t - (j : ℤ)) j ω

/-- Unapplied definitional equation for `reportedAgg`. -/
theorem reportedAgg_def (J : ℕ) (R : ℤ → ℕ → Ω → ℝ) :
    reportedAgg J R = fun t ω ↦ ∑ j ∈ Finset.range (J + 1), R (t - (j : ℤ)) j ω := by rfl

@[simp, grind =]
theorem reportedAgg_apply (J : ℕ) (R : ℤ → ℕ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    reportedAgg J R t ω = ∑ j ∈ Finset.range (J + 1), R (t - (j : ℤ)) j ω := by rfl

/-- Reindexing `reportedAgg` over occurrence periods in `[t - J, t]`. -/
theorem reportedAgg_eq_sum_Icc (J : ℕ) (R : ℤ → ℕ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    reportedAgg J R t ω = ∑ i ∈ Finset.Icc (t - (J : ℤ)) t, R i (t - i).toNat ω := by
  rw [reportedAgg_apply]
  refine Finset.sum_nbij (fun j : ℕ ↦ t - (j : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    dsimp only at h
    omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi
    refine ⟨(t - i).toNat, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_range]; omega
    · dsimp only; omega
  · intro j _
    have hsub : t - (t - (j : ℤ)) = (j : ℤ) := by ring
    rw [hsub, Int.toNat_natCast]

/-- Total processed claims during calendar period `t` from occurrence periods `i₀, ..., t`. -/
def processedAgg (i₀ : ℤ) (P : ℤ → ℕ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc i₀ t, P i (t - i).toNat ω

/-- Unapplied definitional equation for `processedAgg`. -/
theorem processedAgg_def (i₀ : ℤ) (P : ℤ → ℕ → Ω → ℝ) :
    processedAgg i₀ P = fun t ω ↦ ∑ i ∈ Finset.Icc i₀ t, P i (t - i).toNat ω := by rfl

@[simp, grind =]
theorem processedAgg_apply (i₀ : ℤ) (P : ℤ → ℕ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    processedAgg i₀ P t ω = ∑ i ∈ Finset.Icc i₀ t, P i (t - i).toNat ω := by rfl

/-- Before the initial occurrence period `i₀`, total processed claims vanish. -/
theorem processedAgg_of_lt {i₀ t : ℤ} (P : ℤ → ℕ → Ω → ℝ) (ω : Ω) (ht : t < i₀) :
    processedAgg i₀ P t ω = 0 := by
  rw [processedAgg_apply, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Reindexing `processedAgg` over development delays `0, ..., t - i₀` when `i₀ ≤ t`. -/
theorem processedAgg_eq_sum_range {i₀ t : ℤ} (P : ℤ → ℕ → Ω → ℝ) (ω : Ω) (ht : i₀ ≤ t) :
    processedAgg i₀ P t ω = ∑ j ∈ Finset.range ((t - i₀).toNat + 1), P (t - (j : ℤ)) j ω := by
  rw [processedAgg_apply]
  refine Finset.sum_nbij (fun i : ℤ ↦ (t - i).toNat) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂
    dsimp only at h
    omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    refine ⟨t - (j : ℤ), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_Icc]; omega
    · dsimp only; omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hi' : t - ((t - i).toNat : ℤ) = i := by omega
    rw [hi']

/-- Total backlog claims at calendar period `t` from occurrence periods `i₀, ..., t`. -/
def backlogAgg (i₀ : ℤ) (B : ℤ → ℕ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc i₀ t, B i (t - i).toNat ω

/-- Unapplied definitional equation for `backlogAgg`. -/
theorem backlogAgg_def (i₀ : ℤ) (B : ℤ → ℕ → Ω → ℝ) :
    backlogAgg i₀ B = fun t ω ↦ ∑ i ∈ Finset.Icc i₀ t, B i (t - i).toNat ω := by rfl

@[simp, grind =]
theorem backlogAgg_apply (i₀ : ℤ) (B : ℤ → ℕ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    backlogAgg i₀ B t ω = ∑ i ∈ Finset.Icc i₀ t, B i (t - i).toNat ω := by rfl

/-- Before the initial occurrence period `i₀`, total backlog claims vanish. -/
theorem backlogAgg_of_lt {i₀ t : ℤ} (B : ℤ → ℕ → Ω → ℝ) (ω : Ω) (ht : t < i₀) :
    backlogAgg i₀ B t ω = 0 :=
  processedAgg_of_lt B ω ht

/-- Reindexing `backlogAgg` over development delays `0, ..., t - i₀` when `i₀ ≤ t`. -/
theorem backlogAgg_eq_sum_range {i₀ t : ℤ} (B : ℤ → ℕ → Ω → ℝ) (ω : Ω) (ht : i₀ ≤ t) :
    backlogAgg i₀ B t ω = ∑ j ∈ Finset.range ((t - i₀).toNat + 1), B (t - (j : ℤ)) j ω :=
  processedAgg_eq_sum_range B ω ht

/-- Event of sufficient processing capacity for both existing backlog and newly reported claims. -/
def scEvent (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) : Set Ω :=
  {ω | backlogAgg i₀ B t ω + reportedAgg J R t ω ≤ C t ω}

/-- Definitional equation for `scEvent`. -/
theorem scEvent_def (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) :
    scEvent i₀ J B R C t = {ω | backlogAgg i₀ B t ω + reportedAgg J R t ω ≤ C t ω} := by rfl

@[simp, grind =]
theorem mem_scEvent_iff (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    ω ∈ scEvent i₀ J B R C t ↔ backlogAgg i₀ B t ω + reportedAgg J R t ω ≤ C t ω := by rfl

/-- Event of sufficient processing capacity for existing backlog claims. -/
def scbEvent (i₀ : ℤ) (B : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) : Set Ω :=
  {ω | backlogAgg i₀ B t ω ≤ C t ω}

/-- Definitional equation for `scbEvent`. -/
theorem scbEvent_def (i₀ : ℤ) (B : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) :
    scbEvent i₀ B C t = {ω | backlogAgg i₀ B t ω ≤ C t ω} := by rfl

@[simp, grind =]
theorem mem_scbEvent_iff (i₀ : ℤ) (B : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    ω ∈ scbEvent i₀ B C t ↔ backlogAgg i₀ B t ω ≤ C t ω := by rfl

/-- Event where capacity covers the backlog but not all newly reported claims. -/
theorem scCompl_inter_scb_eq (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) :
    (scEvent i₀ J B R C t)ᶜ ∩ scbEvent i₀ B C t =
      {ω | backlogAgg i₀ B t ω ≤ C t ω ∧ C t ω < backlogAgg i₀ B t ω + reportedAgg J R t ω} := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, mem_scEvent_iff, mem_scbEvent_iff,
    Set.mem_ofPred, not_le, and_comm]

/-- Conditional probability that an individual claim in the backlog is processed in period `t`. -/
noncomputable def backlogProcProb (i₀ : ℤ) (B : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) : Ω → ℝ :=
  Set.indicator (scbEvent i₀ B C t) (fun _ ↦ (1 : ℝ)) +
    Set.indicator (scbEvent i₀ B C t)ᶜ (fun ω ↦ C t ω / backlogAgg i₀ B t ω)

/-- Unapplied definitional equation for `backlogProcProb`. -/
theorem backlogProcProb_def (i₀ : ℤ) (B : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) :
    backlogProcProb i₀ B C t =
      Set.indicator (scbEvent i₀ B C t) (fun _ ↦ (1 : ℝ)) +
        Set.indicator (scbEvent i₀ B C t)ᶜ (fun ω ↦ C t ω / backlogAgg i₀ B t ω) := by rfl

@[simp, grind =]
theorem backlogProcProb_apply (i₀ : ℤ) (B : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    backlogProcProb i₀ B C t ω =
      (scbEvent i₀ B C t).indicator (fun _ ↦ (1 : ℝ)) ω +
        (scbEvent i₀ B C t)ᶜ.indicator (fun ω' ↦ C t ω' / backlogAgg i₀ B t ω') ω := by rfl

/-- Conditional probability that a newly reported claim is processed in period `t`. -/
noncomputable def reportedProcProb (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ)
    (t : ℤ) : Ω → ℝ :=
  Set.indicator (scEvent i₀ J B R C t) (fun _ ↦ (1 : ℝ)) +
    Set.indicator ((scEvent i₀ J B R C t)ᶜ ∩ scbEvent i₀ B C t)
      (fun ω ↦ (C t ω - backlogAgg i₀ B t ω) / reportedAgg J R t ω)

/-- Unapplied definitional equation for `reportedProcProb`. -/
theorem reportedProcProb_def (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) :
    reportedProcProb i₀ J B R C t =
      Set.indicator (scEvent i₀ J B R C t) (fun _ ↦ (1 : ℝ)) +
        Set.indicator ((scEvent i₀ J B R C t)ᶜ ∩ scbEvent i₀ B C t)
          (fun ω ↦ (C t ω - backlogAgg i₀ B t ω) / reportedAgg J R t ω) := by rfl

@[simp, grind =]
theorem reportedProcProb_apply (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ)
    (ω : Ω) :
    reportedProcProb i₀ J B R C t ω =
      (scEvent i₀ J B R C t).indicator (fun _ ↦ (1 : ℝ)) ω +
        ((scEvent i₀ J B R C t)ᶜ ∩ scbEvent i₀ B C t).indicator
          (fun ω' ↦ (C t ω' - backlogAgg i₀ B t ω') / reportedAgg J R t ω') ω := by rfl

/-- Conditional probability that a newly reported claim remains unprocessed in period `t`. -/
noncomputable def reportedUnprocProb (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ)
    (t : ℤ) : Ω → ℝ :=
  Set.indicator (scbEvent i₀ B C t)ᶜ (fun _ ↦ (1 : ℝ)) +
    Set.indicator ((scEvent i₀ J B R C t)ᶜ ∩ scbEvent i₀ B C t)
      (fun ω ↦ 1 - (C t ω - backlogAgg i₀ B t ω) / reportedAgg J R t ω)

/-- Unapplied definitional equation for `reportedUnprocProb`. -/
theorem reportedUnprocProb_def (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) :
    reportedUnprocProb i₀ J B R C t =
      Set.indicator (scbEvent i₀ B C t)ᶜ (fun _ ↦ (1 : ℝ)) +
        Set.indicator ((scEvent i₀ J B R C t)ᶜ ∩ scbEvent i₀ B C t)
          (fun ω ↦ 1 - (C t ω - backlogAgg i₀ B t ω) / reportedAgg J R t ω) := by rfl

@[simp, grind =]
theorem reportedUnprocProb_apply (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ)
    (ω : Ω) :
    reportedUnprocProb i₀ J B R C t ω =
      (scbEvent i₀ B C t)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω +
        ((scEvent i₀ J B R C t)ᶜ ∩ scbEvent i₀ B C t).indicator
          (fun ω' ↦ 1 - (C t ω' - backlogAgg i₀ B t ω') / reportedAgg J R t ω') ω := by rfl

/-- Newly reported claims entering the backlog at the end of period `t` ($F_t$). -/
noncomputable def unprocessedReported (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ)
    (t : ℤ) (ω : Ω) : ℝ :=
  reportedAgg J R t ω * reportedUnprocProb i₀ J B R C t ω

/-- Unapplied definitional equation for `unprocessedReported`. -/
theorem unprocessedReported_def (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) :
    unprocessedReported i₀ J B R C t =
      fun ω ↦ reportedAgg J R t ω * reportedUnprocProb i₀ J B R C t ω := by rfl

@[simp, grind =]
theorem unprocessedReported_apply (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ)
    (ω : Ω) :
    unprocessedReported i₀ J B R C t ω =
      reportedAgg J R t ω * reportedUnprocProb i₀ J B R C t ω := by rfl

/-- Proportion of existing backlog claims retained in the backlog after period `t` ($G_t$). -/
noncomputable def backlogRetention (i₀ : ℤ) (B : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) :
    Ω → ℝ :=
  Set.indicator (scbEvent i₀ B C t)ᶜ (fun ω ↦ 1 - C t ω / backlogAgg i₀ B t ω)

/-- Unapplied definitional equation for `backlogRetention`. -/
theorem backlogRetention_def (i₀ : ℤ) (B : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) :
    backlogRetention i₀ B C t =
      Set.indicator (scbEvent i₀ B C t)ᶜ (fun ω ↦ 1 - C t ω / backlogAgg i₀ B t ω) := by rfl

@[simp, grind =]
theorem backlogRetention_apply (i₀ : ℤ) (B : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    backlogRetention i₀ B C t ω =
      (scbEvent i₀ B C t)ᶜ.indicator (fun ω' ↦ 1 - C t ω' / backlogAgg i₀ B t ω') ω := by rfl

/-- The backlog retention factor equals one minus the backlog processing probability. -/
theorem backlogRetention_eq_sub (i₀ : ℤ) (B : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    backlogRetention i₀ B C t ω = 1 - backlogProcProb i₀ B C t ω := by
  by_cases h : ω ∈ scbEvent i₀ B C t
  · have hc : ω ∉ (scbEvent i₀ B C t)ᶜ := Set.notMem_compl_iff.mpr h
    rw [backlogRetention_apply, backlogProcProb_apply, Set.indicator_of_mem h,
      Set.indicator_of_notMem hc, Set.indicator_of_notMem hc]
    ring
  · have hc : ω ∈ (scbEvent i₀ B C t)ᶜ := Set.mem_compl h
    rw [backlogRetention_apply, backlogProcProb_apply, Set.indicator_of_notMem h,
      Set.indicator_of_mem hc, Set.indicator_of_mem hc, zero_add]

end Aggregates

/-- Total expected reported claims across development delays `0, ..., J`. -/
def totalExpectedReported (J : ℕ) (μ_dev : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), μ_dev j

/-- Unapplied definitional equation for `totalExpectedReported`. -/
theorem totalExpectedReported_def :
    totalExpectedReported = fun J μ_dev ↦ ∑ j ∈ Finset.range (J + 1), μ_dev j := by rfl

@[simp, grind =]
theorem totalExpectedReported_apply (J : ℕ) (μ_dev : ℕ → ℝ) :
    totalExpectedReported J μ_dev = ∑ j ∈ Finset.range (J + 1), μ_dev j := by rfl

/-! ### Natural $\sigma$-algebras of the claims processing system -/

section SigmaAlgebras

variable {Ω : Type*}

/-- The $\sigma$-algebra generated by aggregate reported and backlog claims up to period `t`. -/
@[instance_reducible]
def calE (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (t : ℤ) : MeasurableSpace Ω :=
  ⨆ (s : ℤ) (_ : s ≤ t),
    MeasurableSpace.comap (reportedAgg J R s) inferInstance ⊔
      MeasurableSpace.comap (backlogAgg i₀ B s) inferInstance

/-- Definitional equation for `calE`. -/
theorem calE_def (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (t : ℤ) :
    calE i₀ J B R t =
      ⨆ (s : ℤ) (_ : s ≤ t),
        MeasurableSpace.comap (reportedAgg J R s) inferInstance ⊔
          MeasurableSpace.comap (backlogAgg i₀ B s) inferInstance := by rfl

@[simp, grind =]
theorem calE_le_iff (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (t : ℤ) (m : MeasurableSpace Ω) :
    calE i₀ J B R t ≤ m ↔
      ∀ s ≤ t, Measurable[m] (reportedAgg J R s) ∧ Measurable[m] (backlogAgg i₀ B s) := by
  simp only [calE_def, iSup_le_iff, sup_le_iff, ← measurable_iff_comap_le]

/-- The $\sigma$-algebra generated by aggregate reported, backlog, and processed claims up to
period `t`. -/
@[instance_reducible]
def calF (i₀ : ℤ) (J : ℕ) (B R P : ℤ → ℕ → Ω → ℝ) (t : ℤ) : MeasurableSpace Ω :=
  ⨆ (s : ℤ) (_ : s ≤ t),
    MeasurableSpace.comap (reportedAgg J R s) inferInstance ⊔
      MeasurableSpace.comap (backlogAgg i₀ B s) inferInstance ⊔
      MeasurableSpace.comap (processedAgg i₀ P s) inferInstance

/-- Definitional equation for `calF`. -/
theorem calF_def (i₀ : ℤ) (J : ℕ) (B R P : ℤ → ℕ → Ω → ℝ) (t : ℤ) :
    calF i₀ J B R P t =
      ⨆ (s : ℤ) (_ : s ≤ t),
        MeasurableSpace.comap (reportedAgg J R s) inferInstance ⊔
          MeasurableSpace.comap (backlogAgg i₀ B s) inferInstance ⊔
          MeasurableSpace.comap (processedAgg i₀ P s) inferInstance := by rfl

@[simp, grind =]
theorem calF_le_iff (i₀ : ℤ) (J : ℕ) (B R P : ℤ → ℕ → Ω → ℝ) (t : ℤ) (m : MeasurableSpace Ω) :
    calF i₀ J B R P t ≤ m ↔
      ∀ s ≤ t,
        (Measurable[m] (reportedAgg J R s) ∧ Measurable[m] (backlogAgg i₀ B s)) ∧
          Measurable[m] (processedAgg i₀ P s) := by
  simp only [calF_def, iSup_le_iff, sup_le_iff, ← measurable_iff_comap_le]

/-- The $\sigma$-algebra generated by cell-level reported and backlog claims observed by `t`. -/
@[instance_reducible]
def calG (B R : ℤ → ℕ → Ω → ℝ) (t : ℤ) : MeasurableSpace Ω :=
  ⨆ (i : ℤ) (j : ℕ) (_ : i + (j : ℤ) ≤ t),
    MeasurableSpace.comap (R i j) inferInstance ⊔
      MeasurableSpace.comap (B i j) inferInstance

/-- Definitional equation for `calG`. -/
theorem calG_def (B R : ℤ → ℕ → Ω → ℝ) (t : ℤ) :
    calG B R t =
      ⨆ (i : ℤ) (j : ℕ) (_ : i + (j : ℤ) ≤ t),
        MeasurableSpace.comap (R i j) inferInstance ⊔
          MeasurableSpace.comap (B i j) inferInstance := by rfl

@[simp, grind =]
theorem calG_le_iff (B R : ℤ → ℕ → Ω → ℝ) (t : ℤ) (m : MeasurableSpace Ω) :
    calG B R t ≤ m ↔
      ∀ (i : ℤ) (j : ℕ), i + (j : ℤ) ≤ t → Measurable[m] (R i j) ∧ Measurable[m] (B i j) := by
  simp only [calG_def, iSup_le_iff, sup_le_iff, ← measurable_iff_comap_le]

/-- The $\sigma$-algebra generated by cell-level reported, backlog, and processed claims by `t`. -/
@[instance_reducible]
def calH (B R P : ℤ → ℕ → Ω → ℝ) (t : ℤ) : MeasurableSpace Ω :=
  ⨆ (i : ℤ) (j : ℕ) (_ : i + (j : ℤ) ≤ t),
    MeasurableSpace.comap (R i j) inferInstance ⊔
      MeasurableSpace.comap (B i j) inferInstance ⊔
      MeasurableSpace.comap (P i j) inferInstance

/-- Definitional equation for `calH`. -/
theorem calH_def (B R P : ℤ → ℕ → Ω → ℝ) (t : ℤ) :
    calH B R P t =
      ⨆ (i : ℤ) (j : ℕ) (_ : i + (j : ℤ) ≤ t),
        MeasurableSpace.comap (R i j) inferInstance ⊔
          MeasurableSpace.comap (B i j) inferInstance ⊔
          MeasurableSpace.comap (P i j) inferInstance := by rfl

@[simp, grind =]
theorem calH_le_iff (B R P : ℤ → ℕ → Ω → ℝ) (t : ℤ) (m : MeasurableSpace Ω) :
    calH B R P t ≤ m ↔
      ∀ (i : ℤ) (j : ℕ), i + (j : ℤ) ≤ t →
        (Measurable[m] (R i j) ∧ Measurable[m] (B i j)) ∧ Measurable[m] (P i j) := by
  simp only [calH_def, iSup_le_iff, sup_le_iff, ← measurable_iff_comap_le]

/-- The $\sigma$-algebra generated by future aggregate reportings and capacities after `t`. -/
@[instance_reducible]
def futureAggSigma (J : ℕ) (R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) : MeasurableSpace Ω :=
  ⨆ (s : ℤ) (_ : t < s),
    MeasurableSpace.comap (reportedAgg J R s) inferInstance ⊔
      MeasurableSpace.comap (C s) inferInstance

/-- Definitional equation for `futureAggSigma`. -/
theorem futureAggSigma_def (J : ℕ) (R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) :
    futureAggSigma J R C t =
      ⨆ (s : ℤ) (_ : t < s),
        MeasurableSpace.comap (reportedAgg J R s) inferInstance ⊔
          MeasurableSpace.comap (C s) inferInstance := by rfl

@[simp, grind =]
theorem futureAggSigma_le_iff (J : ℕ) (R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ)
    (m : MeasurableSpace Ω) :
    futureAggSigma J R C t ≤ m ↔
      ∀ s > t, Measurable[m] (reportedAgg J R s) ∧ Measurable[m] (C s) := by
  simp only [futureAggSigma_def, gt_iff_lt, iSup_le_iff, sup_le_iff, ← measurable_iff_comap_le]

/-- The $\sigma$-algebra generated by future aggregate backlogs, reportings, and capacities
strictly after `t`. -/
@[instance_reducible]
def futureSystemSigma (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) :
    MeasurableSpace Ω :=
  ⨆ (s : ℤ) (_ : t < s),
    MeasurableSpace.comap (backlogAgg i₀ B s) inferInstance ⊔
      MeasurableSpace.comap (reportedAgg J R s) inferInstance ⊔
      MeasurableSpace.comap (C s) inferInstance

/-- Definitional equation for `futureSystemSigma`. -/
theorem futureSystemSigma_def (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) :
    futureSystemSigma i₀ J B R C t =
      ⨆ (s : ℤ) (_ : t < s),
        MeasurableSpace.comap (backlogAgg i₀ B s) inferInstance ⊔
          MeasurableSpace.comap (reportedAgg J R s) inferInstance ⊔
          MeasurableSpace.comap (C s) inferInstance := by rfl

@[simp, grind =]
theorem futureSystemSigma_le_iff (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ)
    (m : MeasurableSpace Ω) :
    futureSystemSigma i₀ J B R C t ≤ m ↔
      ∀ s > t,
        (Measurable[m] (backlogAgg i₀ B s) ∧ Measurable[m] (reportedAgg J R s)) ∧
          Measurable[m] (C s) := by
  simp only [futureSystemSigma_def, gt_iff_lt, iSup_le_iff, sup_le_iff,
    ← measurable_iff_comap_le]

/-- The $\sigma$-algebra generated by period-`t` capacity together with future reportings and
capacities. -/
@[instance_reducible]
def presentCapFutureAggSigma (J : ℕ) (R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (C t) inferInstance ⊔ futureAggSigma J R C t

/-- Definitional equation for `presentCapFutureAggSigma`. -/
theorem presentCapFutureAggSigma_def (J : ℕ) (R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ) :
    presentCapFutureAggSigma J R C t =
      MeasurableSpace.comap (C t) inferInstance ⊔ futureAggSigma J R C t := by rfl

@[simp, grind =]
theorem presentCapFutureAggSigma_le_iff (J : ℕ) (R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (t : ℤ)
    (m : MeasurableSpace Ω) :
    presentCapFutureAggSigma J R C t ≤ m ↔
      Measurable[m] (C t) ∧ ∀ s > t, Measurable[m] (reportedAgg J R s) ∧ Measurable[m] (C s) := by
  simp only [presentCapFutureAggSigma_def, sup_le_iff, ← measurable_iff_comap_le,
    futureAggSigma_le_iff]

/-- Generator measurability of `reportedAgg` with respect to `calE`. -/
theorem measurable_reportedAgg_calE (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) {s t : ℤ}
    (hst : s ≤ t) : Measurable[calE i₀ J B R t] (reportedAgg J R s) :=
  ((calE_le_iff i₀ J B R t _).mp le_rfl s hst).1

/-- Generator measurability of `backlogAgg` with respect to `calE`. -/
theorem measurable_backlogAgg_calE (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) {s t : ℤ}
    (hst : s ≤ t) : Measurable[calE i₀ J B R t] (backlogAgg i₀ B s) :=
  ((calE_le_iff i₀ J B R t _).mp le_rfl s hst).2

/-- Generator measurability of `reportedAgg` with respect to `calF`. -/
theorem measurable_reportedAgg_calF (i₀ : ℤ) (J : ℕ) (B R P : ℤ → ℕ → Ω → ℝ) {s t : ℤ}
    (hst : s ≤ t) : Measurable[calF i₀ J B R P t] (reportedAgg J R s) :=
  (((calF_le_iff i₀ J B R P t _).mp le_rfl s hst).1).1

/-- Generator measurability of `backlogAgg` with respect to `calF`. -/
theorem measurable_backlogAgg_calF (i₀ : ℤ) (J : ℕ) (B R P : ℤ → ℕ → Ω → ℝ) {s t : ℤ}
    (hst : s ≤ t) : Measurable[calF i₀ J B R P t] (backlogAgg i₀ B s) :=
  (((calF_le_iff i₀ J B R P t _).mp le_rfl s hst).1).2

/-- Generator measurability of `processedAgg` with respect to `calF`. -/
theorem measurable_processedAgg_calF (i₀ : ℤ) (J : ℕ) (B R P : ℤ → ℕ → Ω → ℝ) {s t : ℤ}
    (hst : s ≤ t) : Measurable[calF i₀ J B R P t] (processedAgg i₀ P s) :=
  ((calF_le_iff i₀ J B R P t _).mp le_rfl s hst).2

/-- Generator measurability of `R i j` with respect to `calG`. -/
theorem measurable_R_calG (B R : ℤ → ℕ → Ω → ℝ) {i : ℤ} {j : ℕ} {t : ℤ}
    (hij : i + (j : ℤ) ≤ t) : Measurable[calG B R t] (R i j) :=
  ((calG_le_iff B R t _).mp le_rfl i j hij).1

/-- Generator measurability of `B i j` with respect to `calG`. -/
theorem measurable_B_calG (B R : ℤ → ℕ → Ω → ℝ) {i : ℤ} {j : ℕ} {t : ℤ}
    (hij : i + (j : ℤ) ≤ t) : Measurable[calG B R t] (B i j) :=
  ((calG_le_iff B R t _).mp le_rfl i j hij).2

/-- Generator measurability of `R i j` with respect to `calH`. -/
theorem measurable_R_calH (B R P : ℤ → ℕ → Ω → ℝ) {i : ℤ} {j : ℕ} {t : ℤ}
    (hij : i + (j : ℤ) ≤ t) : Measurable[calH B R P t] (R i j) :=
  (((calH_le_iff B R P t _).mp le_rfl i j hij).1).1

/-- Generator measurability of `B i j` with respect to `calH`. -/
theorem measurable_B_calH (B R P : ℤ → ℕ → Ω → ℝ) {i : ℤ} {j : ℕ} {t : ℤ}
    (hij : i + (j : ℤ) ≤ t) : Measurable[calH B R P t] (B i j) :=
  (((calH_le_iff B R P t _).mp le_rfl i j hij).1).2

/-- Generator measurability of `P i j` with respect to `calH`. -/
theorem measurable_P_calH (B R P : ℤ → ℕ → Ω → ℝ) {i : ℤ} {j : ℕ} {t : ℤ}
    (hij : i + (j : ℤ) ≤ t) : Measurable[calH B R P t] (P i j) :=
  ((calH_le_iff B R P t _).mp le_rfl i j hij).2

/-- Monotonicity of the filtration `calE`. -/
theorem calE_mono (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) {s t : ℤ} (hst : s ≤ t) :
    calE i₀ J B R s ≤ calE i₀ J B R t := by
  rw [calE_le_iff]
  exact fun u hu ↦ ⟨measurable_reportedAgg_calE i₀ J B R (hu.trans hst),
    measurable_backlogAgg_calE i₀ J B R (hu.trans hst)⟩

/-- Monotonicity of the filtration `calF`. -/
theorem calF_mono (i₀ : ℤ) (J : ℕ) (B R P : ℤ → ℕ → Ω → ℝ) {s t : ℤ} (hst : s ≤ t) :
    calF i₀ J B R P s ≤ calF i₀ J B R P t := by
  rw [calF_le_iff]
  exact fun u hu ↦ ⟨⟨measurable_reportedAgg_calF i₀ J B R P (hu.trans hst),
    measurable_backlogAgg_calF i₀ J B R P (hu.trans hst)⟩,
    measurable_processedAgg_calF i₀ J B R P (hu.trans hst)⟩

/-- Monotonicity of the filtration `calG`. -/
theorem calG_mono (B R : ℤ → ℕ → Ω → ℝ) {s t : ℤ} (hst : s ≤ t) :
    calG B R s ≤ calG B R t := by
  rw [calG_le_iff]
  exact fun i j hij ↦ ⟨measurable_R_calG B R (hij.trans hst),
    measurable_B_calG B R (hij.trans hst)⟩

/-- Monotonicity of the filtration `calH`. -/
theorem calH_mono (B R P : ℤ → ℕ → Ω → ℝ) {s t : ℤ} (hst : s ≤ t) :
    calH B R P s ≤ calH B R P t := by
  rw [calH_le_iff]
  exact fun i j hij ↦ ⟨⟨measurable_R_calH B R P (hij.trans hst),
    measurable_B_calH B R P (hij.trans hst)⟩, measurable_P_calH B R P (hij.trans hst)⟩

/-- Inclusion `calE ≤ calF`. -/
theorem calE_le_calF (i₀ : ℤ) (J : ℕ) (B R P : ℤ → ℕ → Ω → ℝ) (t : ℤ) :
    calE i₀ J B R t ≤ calF i₀ J B R P t := by
  rw [calE_le_iff]
  exact fun s hs ↦ ⟨measurable_reportedAgg_calF i₀ J B R P hs,
    measurable_backlogAgg_calF i₀ J B R P hs⟩

/-- Inclusion `calG ≤ calH`. -/
theorem calG_le_calH (B R P : ℤ → ℕ → Ω → ℝ) (t : ℤ) : calG B R t ≤ calH B R P t := by
  rw [calG_le_iff]
  exact fun i j hij ↦ ⟨measurable_R_calH B R P hij, measurable_B_calH B R P hij⟩

/-- Inclusion `calE ≤ calG`. -/
theorem calE_le_calG (i₀ : ℤ) (J : ℕ) (B R : ℤ → ℕ → Ω → ℝ) (t : ℤ) :
    calE i₀ J B R t ≤ calG B R t := by
  rw [calE_le_iff]
  intro s hs
  refine ⟨?_, ?_⟩
  · rw [reportedAgg_def]
    exact Finset.measurable_sum _ fun j _ ↦ measurable_R_calG B R (by omega)
  · rw [backlogAgg_def]
    refine Finset.measurable_sum _ fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact measurable_B_calG B R (by omega)

/-- Inclusion `calF ≤ calH`. -/
theorem calF_le_calH (i₀ : ℤ) (J : ℕ) (B R P : ℤ → ℕ → Ω → ℝ) (t : ℤ) :
    calF i₀ J B R P t ≤ calH B R P t := by
  rw [calF_le_iff]
  intro s hs
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (measurable_reportedAgg_calE i₀ J B R hs).mono
      ((calE_le_calG i₀ J B R t).trans (calG_le_calH B R P t)) le_rfl
  · exact (measurable_backlogAgg_calE i₀ J B R hs).mono
      ((calE_le_calG i₀ J B R t).trans (calG_le_calH B R P t)) le_rfl
  · rw [processedAgg_def]
    refine Finset.measurable_sum _ fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact measurable_P_calH B R P (by omega)

end SigmaAlgebras

/-! ### Standing assumptions on claims runoff, capacity sharing, and stationarity -/

/-- Structural runoff axioms for reported, processed, and backlog claims under capacity limits. -/
structure IsClaimsRunoff {Ω : Type*} [MeasurableSpace Ω] (i₀ : ℤ) (J : ℕ)
    (B R P : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) : Prop where
  /-- Measurability of cell backlog counts `B i j`. -/
  measurable_B : ∀ i j, Measurable (B i j)
  /-- Measurability of cell reported claim counts `R i j`. -/
  measurable_R : ∀ i j, Measurable (R i j)
  /-- Measurability of cell processed claim counts `P i j`. -/
  measurable_P : ∀ i j, Measurable (P i j)
  /-- Measurability of calendar-period processing capacities `C t`. -/
  measurable_C : ∀ t, Measurable (C t)
  /-- Vanishing of claims before the initial occurrence period `i₀`. -/
  zero_before_i₀ : ∀ i < i₀, ∀ j ω, R i j ω = 0 ∧ B i j ω = 0 ∧ P i j ω = 0
  /-- Maximal reporting delay bound `J`: `R i j = 0` for `j > J`. -/
  reported_zero_gt_J : ∀ i j, J < j → ∀ ω, R i j ω = 0
  /-- Strict positivity of processing capacity `C t` for `t ≥ i₀`. -/
  capacity_pos : ∀ t ≥ i₀, ∀ ω, 0 < C t ω
  /-- Non-negativity of reported claims `R i j`. -/
  nonneg_R : ∀ i j ω, 0 ≤ R i j ω
  /-- Non-negativity of backlog claims `B i j`. -/
  nonneg_B : ∀ i j ω, 0 ≤ B i j ω
  /-- Zero initial backlog `B i 0 = 0` at the start of each occurrence period `i`. -/
  backlog_zero : ∀ i ω, B i 0 ω = 0
  /-- Non-negativity of processed claims `P i j`. -/
  nonneg_P : ∀ i j ω, 0 ≤ P i j ω
  /-- Runoff closure: all reported claims of occurrence period `i ≥ i₀` are eventually processed. -/
  closed_claims : ∀ i ≥ i₀, ∀ ω, (∑' j, R i j ω) = ∑' j, P i j ω
  /-- Cell-level backlog balance `B_{i,j+1} = B_{i,j} + R_{i,j} - P_{i,j}` for `i ≥ i₀`. -/
  backlog_dynamics : ∀ i ≥ i₀, ∀ j ω, B i (j + 1) ω = B i j ω + R i j ω - P i j ω
  /-- Aggregate processed claims `P_t = min(B_t + R_t, C_t)` for `t ≥ i₀`. -/
  processed_agg_eq :
    ∀ t ≥ i₀, ∀ ω,
      processedAgg i₀ P t ω = min (backlogAgg i₀ B t ω + reportedAgg J R t ω) (C t ω)

/-- Conditional expectation specification for backlog-first proportional capacity sharing. -/
structure IsBacklogFirstSharing {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (i₀ : ℤ)
    (J : ℕ) (B R P : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) : Prop where
  /-- Conditional expectation of processed claims given `calF_t ⊔ calG_t`. -/
  condExp_processed_eq :
    ∀ i ≥ i₀, ∀ t ≥ i,
      μ[P i (t - i).toNat | calF i₀ J B R P t ⊔ calG B R t] =ᵐ[μ] fun ω ↦
        B i (t - i).toNat ω * backlogProcProb i₀ B C t ω +
          R i (t - i).toNat ω * reportedProcProb i₀ J B R C t ω

@[simp, grind =]
theorem isBacklogFirstSharing_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (i₀ : ℤ)
    (J : ℕ) (B R P : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) :
    IsBacklogFirstSharing μ i₀ J B R P C ↔
      ∀ i ≥ i₀, ∀ t ≥ i,
        μ[P i (t - i).toNat | calF i₀ J B R P t ⊔ calG B R t] =ᵐ[μ] fun ω ↦
          B i (t - i).toNat ω * backlogProcProb i₀ B C t ω +
            R i (t - i).toNat ω * reportedProcProb i₀ J B R C t ω :=
  ⟨fun h ↦ h.condExp_processed_eq, fun h ↦ ⟨h⟩⟩

/-- Decomposed backlog-first capacity sharing into processed backlog claims and processed new
claims. -/
structure IsSplitBacklogFirstSharing {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (i₀ : ℤ)
    (J : ℕ) (B R P P_B P_R : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) : Prop where
  /-- Additive decomposition `P_{i,t-i} = P^B_{i,t-i} + P^R_{i,t-i}`. -/
  processed_eq_add :
    ∀ i ≥ i₀, ∀ t ≥ i, ∀ ω,
      P i (t - i).toNat ω = P_B i (t - i).toNat ω + P_R i (t - i).toNat ω
  /-- Conditional mean of processed backlog claims given `calF_t ⊔ calG_t`. -/
  condExp_processed_backlog :
    ∀ i ≥ i₀, ∀ t ≥ i,
      μ[P_B i (t - i).toNat | calF i₀ J B R P t ⊔ calG B R t] =ᵐ[μ] fun ω ↦
        B i (t - i).toNat ω * backlogProcProb i₀ B C t ω
  /-- Conditional mean of processed newly reported claims given `calF_t ⊔ calG_t`. -/
  condExp_processed_reported :
    ∀ i ≥ i₀, ∀ t ≥ i,
      μ[P_R i (t - i).toNat | calF i₀ J B R P t ⊔ calG B R t] =ᵐ[μ] fun ω ↦
        R i (t - i).toNat ω * reportedProcProb i₀ J B R C t ω

/-- Decomposed backlog-first sharing implies `IsBacklogFirstSharing` under integrability of the two
processed components. -/
theorem IsSplitBacklogFirstSharing.isBacklogFirstSharing {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {i₀ : ℤ} {J : ℕ} {B R P P_B P_R : ℤ → ℕ → Ω → ℝ} {C : ℤ → Ω → ℝ}
    (hSplit : IsSplitBacklogFirstSharing μ i₀ J B R P P_B P_R C)
    (hIntB : ∀ i ≥ i₀, ∀ j, Integrable (P_B i j) μ)
    (hIntR : ∀ i ≥ i₀, ∀ j, Integrable (P_R i j) μ) :
    IsBacklogFirstSharing μ i₀ J B R P C where
  condExp_processed_eq i hi t ht := by
    have hsum : P i (t - i).toNat = P_B i (t - i).toNat + P_R i (t - i).toNat :=
      funext (hSplit.processed_eq_add i hi t ht)
    rw [hsum]
    have hadd :=
      condExp_add (hIntB i hi (t - i).toNat) (hIntR i hi (t - i).toNat)
        (calF i₀ J B R P t ⊔ calG B R t)
    filter_upwards [hadd, hSplit.condExp_processed_backlog i hi t ht,
      hSplit.condExp_processed_reported i hi t ht] with ω h₁ h₂ h₃
    simp only [Pi.add_apply] at h₁
    rw [h₁, h₂, h₃]

/-- Stationarity, independence, stability, and proportional development mean conditions on the
claims runoff system from warm-up time `i₀ + J` onward. -/
structure IsStationaryClaimsRunoff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (i₀ : ℤ)
    (J : ℕ) (B R P : ℤ → ℕ → Ω → ℝ) (C : ℤ → Ω → ℝ) (μ_dev : ℕ → ℝ) : Prop where
  /-- Mutual independence of aggregate reportings `(R_t)_{t ≥ i₀ + J}`. -/
  reported_iid :
    iIndepFun (fun n : ℕ ↦ reportedAgg J R (i₀ + (J : ℤ) + n)) μ
  /-- Identical distribution of aggregate reportings `(R_t)_{t ≥ i₀ + J}`. -/
  reported_ident :
    ∀ n : ℕ, IdentDistrib
      (reportedAgg J R (i₀ + (J : ℤ) + n)) (reportedAgg J R (i₀ + (J : ℤ))) μ μ
  /-- Mutual independence of capacities `(C_t)_{t ≥ i₀ + J}`. -/
  capacity_iid :
    iIndepFun (fun n : ℕ ↦ C (i₀ + (J : ℤ) + n)) μ
  /-- Identical distribution of capacities `(C_t)_{t ≥ i₀ + J}`. -/
  capacity_ident :
    ∀ n : ℕ, IdentDistrib (C (i₀ + (J : ℤ) + n)) (C (i₀ + (J : ℤ))) μ μ
  /-- Independence between the aggregate reporting sequence and the capacity sequence. -/
  indep_reported_capacity :
    Indep
      (⨆ n : ℕ, MeasurableSpace.comap (reportedAgg J R (i₀ + (J : ℤ) + n)) inferInstance)
      (⨆ n : ℕ, MeasurableSpace.comap (C (i₀ + (J : ℤ) + n)) inferInstance) μ
  /-- Integrability of aggregate reported claims for all `t ≥ i₀`. -/
  integrable_reported_all : ∀ t ≥ i₀, Integrable (reportedAgg J R t) μ
  /-- Integrability of period processing capacity. -/
  integrable_capacity : Integrable (C (i₀ + (J : ℤ))) μ
  /-- Strict positivity of expected period reported claims. -/
  reported_mean_pos : 0 < ∫ ω, reportedAgg J R (i₀ + (J : ℤ)) ω ∂μ
  /-- Stability drift condition `𝔼[R_t] < 𝔼[C_t]`. -/
  reported_mean_lt_capacity :
    ∫ ω, reportedAgg J R (i₀ + (J : ℤ)) ω ∂μ < ∫ ω, C (i₀ + (J : ℤ)) ω ∂μ
  /-- Independence of cell-level history `calH_t` from strictly future `(R_s, C_s)_{s > t}`. -/
  indep_calH_futureAgg :
    ∀ t ≥ i₀ + (J : ℤ), Indep (calH B R P t) (futureAggSigma J R C t) μ
  /-- Independence of ingoing history `calG_t` from `(C_t, (R_s, C_s)_{s > t})`. -/
  indep_calG_presentCapFutureAgg :
    ∀ t ≥ i₀ + (J : ℤ), Indep (calG B R t) (presentCapFutureAggSigma J R C t) μ
  /-- Strict positivity of development expectations `μ_j > 0` for `0 ≤ j ≤ J`. -/
  mu_dev_pos : ∀ j ≤ J, 0 < μ_dev j
  /-- Vanishing of development expectations `μ_j = 0` beyond maximal delay `J`. -/
  mu_dev_zero_gt_J : ∀ j > J, μ_dev j = 0
  /-- Consistency `𝔼[R_t] = ∑_{j=0}^J μ_j`. -/
  reported_mean_eq_sum_mu :
    ∫ ω, reportedAgg J R (i₀ + (J : ℤ)) ω ∂μ = totalExpectedReported J μ_dev
  /-- Proportional conditional expectation of `R_{i,j}` given `calF_{i+j}`. -/
  condExp_reported_calF :
    ∀ i ≥ i₀, ∀ j ≤ J, i₀ + (J : ℤ) ≤ i + (j : ℤ) →
      μ[R i j | calF i₀ J B R P (i + (j : ℤ))] =ᵐ[μ] fun ω ↦
        (μ_dev j / totalExpectedReported J μ_dev) * reportedAgg J R (i + (j : ℤ)) ω
  /-- Proportional conditional expectation of `R_{i,j}` given `R_{i+j}`. -/
  condExp_reported_self :
    ∀ i ≥ i₀, ∀ j ≤ J, i₀ + (J : ℤ) ≤ i + (j : ℤ) →
      μ[R i j | MeasurableSpace.comap (reportedAgg J R (i + (j : ℤ))) inferInstance] =ᵐ[μ]
        fun ω ↦ (μ_dev j / totalExpectedReported J μ_dev) * reportedAgg J R (i + (j : ℤ)) ω

end Papers.arxiv_2409_09091
