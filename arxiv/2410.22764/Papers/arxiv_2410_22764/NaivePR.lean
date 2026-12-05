module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Martens, Anton Wijs, "An Evaluation of
   Massively Parallel Algorithms for DFA Minimization", arXiv:2410.22764,
   https://arxiv.org/abs/2410.22764, DOI: https://doi.org/10.4204/EPTCS.409.13. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22764.Defs

import Mathlib.Data.Finset.Card

/-!
# Naive Parallel Partition Refinement (`arXiv:2410.22764`, Section 3.2, Algorithms 2 and 3)

This module formalizes Algorithm 2 (`\label{alg:partref}`, `naivePR`, `main.tex:371-458`) and
Algorithm 3 (`\label{alg:partref-cas}`, `naivePR` with atomic compare-and-swap,
`main.tex:460-516`) of Martens and Wijs, *An Evaluation of Massively Parallel Algorithms for DFA
Minimization* (`arXiv:2410.22764`).

## Main definitions

* `Papers.arxiv_2410_22764.IsLeaderPartition`: leader-represented partition invariant.
* `Papers.arxiv_2410_22764.initLeaderBlock`: two-leader initialization (`main.tex:437-440`).
* `Papers.arxiv_2410_22764.NaiveSplits` and `Papers.arxiv_2410_22764.NaivePRStable`:
  transition-disagreement splitting predicate and fixpoint condition (`main.tex:445, 450`).
* `Papers.arxiv_2410_22764.IsValidElection` and `Papers.arxiv_2410_22764.naivePRStep`:
  CRCW concurrent-write leader election and parallel block-splitting step (`main.tex:444-454`).
* `Papers.arxiv_2410_22764.NaivePRRun` and `Papers.arxiv_2410_22764.NaivePRStrictRun`:
  multi-step executions of Algorithm 2.
* `Papers.arxiv_2410_22764.casAtomicOp`, `Papers.arxiv_2410_22764.casRunOrder`, and
  `Papers.arxiv_2410_22764.naivePRCasStep`: atomic compare-and-swap semantics of Algorithm 3
  (`main.tex:482-496`).

## Main results

* `Papers.arxiv_2410_22764.naivePRStep_isLeaderPartition`: invariant preservation under arbitrary
  CRCW leader election.
* `Papers.arxiv_2410_22764.naivePRStep_splits_into_at_most_two`: each iteration splits every
  block into at most two subblocks (`main.tex:523-524, 1159-1161`).
* `Papers.arxiv_2410_22764.naivePR_correct_of_stable`: soundness and completeness at fixpoint.
* `Papers.arxiv_2410_22764.naivePRStrictRun_length_le_card_sub_two`: linear iteration bound
  `k ≤ n - 2` (and `≤ n - 1` unconditionally).
* `Papers.arxiv_2410_22764.naivePRRun_coarser_kStepEquiv`: after `k` iterations of `naivePR`,
  `k`-step equivalent states still share the same block.
* `Papers.arxiv_2410_22764.naivePR_processor_card`: `n · |α|` parallel processors per round
  (`main.tex:376-378`).
* `Papers.arxiv_2410_22764.naivePRCasStep_iff_naivePRStep`: exact step-level equivalence between
  Algorithm 3 (atomic CAS) and Algorithm 2 (two-phase CRCW).
* `Papers.arxiv_2410_22764.naivePR_quotient_isMinimal`: minimality of the quotient DFA output by
  `naivePR` under `AllReachable`.
-/

public section

namespace Papers.arxiv_2410_22764

open Cslib Cslib.Automata

section NaivePRCore

universe u v

variable {Q : Type u} {α : Type v}

/-- Invariant for a leader-represented block array `b : Q → Q` in `naivePR`:
every block is represented by an idempotent leader state, respects acceptance, and never
separates language-equivalent states (`main.tex:386-399`). -/
structure IsLeaderPartition (A : DA.FinAcc Q α) (b : Q → Q) : Prop where
  /-- Every state's block representative is its own representative. -/
  idemp : ∀ q, b (b q) = b q
  /-- States in the same block agree on acceptance. -/
  respects_accept : ∀ q₁ q₂, b q₁ = b q₂ → (q₁ ∈ A.accept ↔ q₂ ∈ A.accept)
  /-- Equivalent states always reside in the same block. -/
  coarser_stateEquiv : ∀ q₁ q₂, StateEquiv A q₁ q₂ → b q₁ = b q₂

/-- Initial two-leader block array `block[q] := (q ∈ F ? q_f : q_n)` (`main.tex:437-440`). -/
noncomputable def initLeaderBlock (A : DA.FinAcc Q α) (qf qn : Q) (q : Q) : Q := by
  classical exact if q ∈ A.accept then qf else qn

@[simp]
theorem initLeaderBlock_of_mem (A : DA.FinAcc Q α) (qf qn : Q) {q : Q} (hq : q ∈ A.accept) :
    initLeaderBlock A qf qn q = qf := by
  classical
  simp only [initLeaderBlock, hq, ↓reduceIte]

@[simp]
theorem initLeaderBlock_of_not_mem (A : DA.FinAcc Q α) (qf qn : Q) {q : Q} (hq : q ∉ A.accept) :
    initLeaderBlock A qf qn q = qn := by
  classical
  simp only [initLeaderBlock, hq, ↓reduceIte]

/-- Two-leader initialization satisfies `IsLeaderPartition` when `qf ∈ A.accept` and
`qn ∉ A.accept`. -/
theorem initLeaderBlock_isLeaderPartition (A : DA.FinAcc Q α) {qf qn : Q}
    (hqf : qf ∈ A.accept) (hqn : qn ∉ A.accept) :
    IsLeaderPartition A (initLeaderBlock A qf qn) where
  idemp q := by
    by_cases hq : q ∈ A.accept
    · simp only [initLeaderBlock_of_mem A qf qn hq, initLeaderBlock_of_mem A qf qn hqf]
    · simp only [initLeaderBlock_of_not_mem A qf qn hq, initLeaderBlock_of_not_mem A qf qn hqn]
  respects_accept q₁ q₂ h := by
    have hne : qf ≠ qn := fun heq ↦ hqn (heq ▸ hqf)
    by_cases h1 : q₁ ∈ A.accept <;> by_cases h2 : q₂ ∈ A.accept
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · rw [initLeaderBlock_of_mem A qf qn h1, initLeaderBlock_of_not_mem A qf qn h2] at h
      exact (hne h).elim
    · rw [initLeaderBlock_of_not_mem A qf qn h1, initLeaderBlock_of_mem A qf qn h2] at h
      exact (hne h.symm).elim
    · exact ⟨fun hx ↦ (h1 hx).elim, fun hx ↦ (h2 hx).elim⟩
  coarser_stateEquiv q₁ q₂ h := by
    have hacc := h.accept_iff
    by_cases h1 : q₁ ∈ A.accept
    · rw [initLeaderBlock_of_mem A qf qn h1, initLeaderBlock_of_mem A qf qn (hacc.mp h1)]
    · rw [initLeaderBlock_of_not_mem A qf qn h1,
        initLeaderBlock_of_not_mem A qf qn (fun h2 ↦ h1 (hacc.mpr h2))]

/-- Constant single-block initialization for degenerate DFAs where `F = ∅` or `F = Q`. -/
def initConstLeaderBlock (q₀ : Q) : Q → Q := fun _ ↦ q₀

/-- Constant initialization satisfies `IsLeaderPartition` when acceptance is constant on `Q`. -/
theorem initConstLeaderBlock_isLeaderPartition (A : DA.FinAcc Q α) (q₀ : Q)
    (htriv : (∀ q, q ∈ A.accept) ∨ (∀ q, q ∉ A.accept)) :
    IsLeaderPartition A (initConstLeaderBlock q₀) where
  idemp _ := rfl
  respects_accept _ _ _ := by
    rcases htriv with hall | hnone
    · exact ⟨fun _ ↦ hall _, fun _ ↦ hall _⟩
    · exact ⟨fun h ↦ (hnone _ h).elim, fun h ↦ (hnone _ h).elim⟩
  coarser_stateEquiv _ _ _ := rfl

/-- `0`-step equivalence implies equality in `initLeaderBlock`. -/
theorem initLeaderBlock_of_kStepEquiv_zero (A : DA.FinAcc Q α) (qf qn : Q)
    {q₁ q₂ : Q} (h : KStepEquiv A 0 q₁ q₂) :
    initLeaderBlock A qf qn q₁ = initLeaderBlock A qf qn q₂ := by
  have hacc := (kStepEquiv_zero_iff A q₁ q₂).mp h
  by_cases h1 : q₁ ∈ A.accept
  · rw [initLeaderBlock_of_mem A qf qn h1, initLeaderBlock_of_mem A qf qn (hacc.mp h1)]
  · rw [initLeaderBlock_of_not_mem A qf qn h1,
      initLeaderBlock_of_not_mem A qf qn (fun h2 ↦ h1 (hacc.mpr h2))]

/-- A state `q` splits from its leader `b q` in Algorithm 2 iff some symbol `a` sends `q` and
`b q` to different blocks (`main.tex:445, 450`). -/
def NaiveSplits (A : DA.FinAcc Q α) (b : Q → Q) (q : Q) : Prop :=
  ∃ a : α, b (A.tr q a) ≠ b (A.tr (b q) a)

/-- Characterization of `NaiveSplits`. -/
theorem naiveSplits_iff (A : DA.FinAcc Q α) (b : Q → Q) (q : Q) :
    NaiveSplits A b q ↔ ∃ a : α, b (A.tr q a) ≠ b (A.tr (b q) a) := Iff.rfl

/-- An idempotent leader state never splits from itself. -/
theorem not_naiveSplits_of_leader (A : DA.FinAcc Q α) {b : Q → Q} {q : Q} (hl : b q = q) :
    ¬ NaiveSplits A b q := by
  rintro ⟨a, hne⟩
  exact hne (by rw [hl])

/-- Stability condition of Algorithm 2 (`stable = true`, `main.tex:442-455`): no state splits from
its leader. -/
def NaivePRStable (A : DA.FinAcc Q α) (b : Q → Q) : Prop :=
  ∀ q : Q, ¬ NaiveSplits A b q

/-- Characterization of `NaivePRStable`. -/
theorem naivePRStable_iff (A : DA.FinAcc Q α) (b : Q → Q) :
    NaivePRStable A b ↔ ∀ q a, b (A.tr q a) = b (A.tr (b q) a) := by
  constructor
  · intro h q a
    by_contra hne
    exact h q ⟨a, hne⟩
  · rintro h q ⟨a, hne⟩
    exact hne (h q a)

/-- Valid CRCW concurrent-write leader election (`main.tex:444-448`): for every block leader `L`
with at least one splitting member, `newLeader L` is one of the splitting members of block `L`. -/
structure IsValidElection (A : DA.FinAcc Q α) (b newLeader : Q → Q) : Prop where
  /-- Every elected leader belongs to the block being split. -/
  mem_block : ∀ L, (∃ q, b q = L ∧ NaiveSplits A b q) → b (newLeader L) = L
  /-- Every elected leader actually splits from its old leader. -/
  splits : ∀ L, (∃ q, b q = L ∧ NaiveSplits A b q) → NaiveSplits A b (newLeader L)

/-- Every block array admits a valid CRCW leader election. -/
theorem exists_validElection (A : DA.FinAcc Q α) (b : Q → Q) :
    ∃ newLeader : Q → Q, IsValidElection A b newLeader := by
  classical
  refine ⟨fun L ↦ if h : ∃ q, b q = L ∧ NaiveSplits A b q then Classical.choose h else L, ?_, ?_⟩
  · intro L h
    simp only [h, ↓reduceDIte]
    exact (Classical.choose_spec h).1
  · intro L h
    simp only [h, ↓reduceDIte]
    exact (Classical.choose_spec h).2

/-- One parallel block-update iteration of Algorithm 2 (`main.tex:449-454`): every splitting state
moves to `newLeader (b q)`, while non-splitting states keep `b q`. -/
noncomputable def naivePRStep (A : DA.FinAcc Q α) (b newLeader : Q → Q) (q : Q) : Q := by
  classical exact if NaiveSplits A b q then newLeader (b q) else b q

@[simp]
theorem naivePRStep_of_splits (A : DA.FinAcc Q α) (b newLeader : Q → Q) {q : Q}
    (hq : NaiveSplits A b q) :
    naivePRStep A b newLeader q = newLeader (b q) := by
  classical
  simp only [naivePRStep, hq, ↓reduceIte]

@[simp]
theorem naivePRStep_of_not_splits (A : DA.FinAcc Q α) (b newLeader : Q → Q) {q : Q}
    (hq : ¬ NaiveSplits A b q) :
    naivePRStep A b newLeader q = b q := by
  classical
  simp only [naivePRStep, hq, ↓reduceIte]

/-- Every state's new block representative still maps under `b` to its old block representative. -/
theorem apply_old_naivePRStep (A : DA.FinAcc Q α) {b newLeader : Q → Q}
    (hb : IsLeaderPartition A b) (he : IsValidElection A b newLeader) (q : Q) :
    b (naivePRStep A b newLeader q) = b q := by
  by_cases hq : NaiveSplits A b q
  · rw [naivePRStep_of_splits A b newLeader hq]
    exact he.mem_block (b q) ⟨q, rfl, hq⟩
  · rw [naivePRStep_of_not_splits A b newLeader hq]
    exact hb.idemp q

/-- One iteration of Algorithm 2 refines the current partition. -/
theorem naivePRStep_refines (A : DA.FinAcc Q α) {b newLeader : Q → Q}
    (hb : IsLeaderPartition A b) (he : IsValidElection A b newLeader) {q₁ q₂ : Q}
    (h : naivePRStep A b newLeader q₁ = naivePRStep A b newLeader q₂) :
    b q₁ = b q₂ := by
  have h1 := apply_old_naivePRStep A hb he q₁
  have h2 := apply_old_naivePRStep A hb he q₂
  rw [← h1, ← h2, h]

/-- Existing leaders remain leaders after one iteration of Algorithm 2. -/
theorem naivePRStep_leader_preserved (A : DA.FinAcc Q α) {b newLeader : Q → Q}
    {q : Q} (hl : b q = q) :
    naivePRStep A b newLeader q = q := by
  rw [naivePRStep_of_not_splits A b newLeader (not_naiveSplits_of_leader A hl), hl]

/-- One iteration of Algorithm 2 splits each existing block into at most two subblocks (the old
leader `b q` and the newly elected leader `newLeader (b q)`, `main.tex:523-524, 1159-1161`). -/
theorem naivePRStep_splits_into_at_most_two (A : DA.FinAcc Q α) (b newLeader : Q → Q) (q : Q) :
    naivePRStep A b newLeader q = b q ∨ naivePRStep A b newLeader q = newLeader (b q) := by
  by_cases hq : NaiveSplits A b q
  · exact Or.inr (naivePRStep_of_splits A b newLeader hq)
  · exact Or.inl (naivePRStep_of_not_splits A b newLeader hq)

/-- One iteration of Algorithm 2 preserves `IsLeaderPartition` for every valid CRCW election. -/
theorem naivePRStep_isLeaderPartition (A : DA.FinAcc Q α) {b newLeader : Q → Q}
    (hb : IsLeaderPartition A b) (he : IsValidElection A b newLeader) :
    IsLeaderPartition A (naivePRStep A b newLeader) where
  idemp q := by
    by_cases hq : NaiveSplits A b q
    · rw [naivePRStep_of_splits A b newLeader hq]
      have hmem : b (newLeader (b q)) = b q := he.mem_block (b q) ⟨q, rfl, hq⟩
      have hsp : NaiveSplits A b (newLeader (b q)) := he.splits (b q) ⟨q, rfl, hq⟩
      rw [naivePRStep_of_splits A b newLeader hsp, hmem]
    · rw [naivePRStep_of_not_splits A b newLeader hq]
      exact naivePRStep_leader_preserved A (hb.idemp q)
  respects_accept q₁ q₂ h :=
    hb.respects_accept q₁ q₂ (naivePRStep_refines A hb he h)
  coarser_stateEquiv q₁ q₂ h := by
    have hb_eq : b q₁ = b q₂ := hb.coarser_stateEquiv q₁ q₂ h
    have hsp_iff : NaiveSplits A b q₁ ↔ NaiveSplits A b q₂ := by
      constructor
      · rintro ⟨a, hne⟩
        refine ⟨a, ?_⟩
        rw [← hb_eq, ← hb.coarser_stateEquiv _ _ (h.tr a)]
        exact hne
      · rintro ⟨a, hne⟩
        refine ⟨a, ?_⟩
        rw [hb_eq, hb.coarser_stateEquiv _ _ (h.tr a)]
        exact hne
    by_cases h1 : NaiveSplits A b q₁
    · rw [naivePRStep_of_splits A b newLeader h1,
        naivePRStep_of_splits A b newLeader (hsp_iff.mp h1), hb_eq]
    · rw [naivePRStep_of_not_splits A b newLeader h1,
        naivePRStep_of_not_splits A b newLeader (mt hsp_iff.mpr h1), hb_eq]

/-- When `b` is already stable, `naivePRStep` leaves `b` unchanged. -/
theorem naivePRStep_eq_self_of_stable (A : DA.FinAcc Q α) {b newLeader : Q → Q}
    (hstable : NaivePRStable A b) :
    naivePRStep A b newLeader = b := by
  funext q
  exact naivePRStep_of_not_splits A b newLeader (hstable q)

/-- One step of `naivePR` preserves coarseness relative to `KStepEquiv`: if `k`-step equivalent
states share a block in `b`, then `(k + 1)`-step equivalent states share a block in `b'`. -/
theorem naivePRStep_coarser_kStepEquiv (A : DA.FinAcc Q α) {b newLeader : Q → Q} {k : ℕ}
    (hc : ∀ q₁ q₂, KStepEquiv A k q₁ q₂ → b q₁ = b q₂)
    {q₁ q₂ : Q} (h : KStepEquiv A (k + 1) q₁ q₂) :
    naivePRStep A b newLeader q₁ = naivePRStep A b newLeader q₂ := by
  have ⟨hk, htr⟩ := (kStepEquiv_succ_iff A k q₁ q₂).mp h
  have hb_eq : b q₁ = b q₂ := hc q₁ q₂ hk
  have hsp_iff : NaiveSplits A b q₁ ↔ NaiveSplits A b q₂ := by
    constructor
    · rintro ⟨a, hne⟩
      refine ⟨a, ?_⟩
      rw [← hb_eq, ← hc _ _ (htr a)]
      exact hne
    · rintro ⟨a, hne⟩
      refine ⟨a, ?_⟩
      rw [hb_eq, hc _ _ (htr a)]
      exact hne
  by_cases h1 : NaiveSplits A b q₁
  · rw [naivePRStep_of_splits A b newLeader h1,
      naivePRStep_of_splits A b newLeader (hsp_iff.mp h1), hb_eq]
  · rw [naivePRStep_of_not_splits A b newLeader h1,
      naivePRStep_of_not_splits A b newLeader (mt hsp_iff.mpr h1), hb_eq]

/-- Soundness and completeness of Algorithm 2 at fixpoint (`main.tex:381-382, 433`):
a stable leader partition identifies two states iff they are language-equivalent. -/
theorem naivePR_correct_of_stable (A : DA.FinAcc Q α) {b : Q → Q}
    (hb : IsLeaderPartition A b) (hstable : NaivePRStable A b) (q₁ q₂ : Q) :
    b q₁ = b q₂ ↔ StateEquiv A q₁ q₂ := by
  have hcong : IsCongruence A (fun x y ↦ b x = b y) := by
    refine ⟨⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩,
      hb.respects_accept, ?_⟩
    intro x y a hxy
    have hst := (naivePRStable_iff A b).mp hstable
    rw [hst x a, hst y a, hxy]
  exact ⟨fun h ↦ isCongruence_le_stateEquiv hcong h, hb.coarser_stateEquiv q₁ q₂⟩

/-- Number of active blocks (leaders `q` with `b q = q`) in a finite state space. -/
noncomputable def leaderCount [Fintype Q] (b : Q → Q) : ℕ := by
  classical exact (Finset.univ.filter fun q : Q ↦ b q = q).card

/-- `leaderCount` is bounded above by the total number of states. -/
theorem leaderCount_le_card [Fintype Q] (b : Q → Q) :
    leaderCount b ≤ Fintype.card Q := by
  classical
  simpa only [leaderCount, Fintype.card] using
    Finset.card_filter_le (Finset.univ : Finset Q) (fun q : Q ↦ b q = q)

/-- For a two-leader initial partition (`qf ∈ F`, `qn ∉ F`), `leaderCount` is exactly `2`. -/
theorem leaderCount_initLeaderBlock [Fintype Q] (A : DA.FinAcc Q α) {qf qn : Q}
    (hqf : qf ∈ A.accept) (hqn : qn ∉ A.accept) :
    leaderCount (initLeaderBlock A qf qn) = 2 := by
  classical
  have hne : qf ≠ qn := fun h ↦ hqn (h ▸ hqf)
  have hset : (Finset.univ.filter fun q : Q ↦ initLeaderBlock A qf qn q = q) = {qf, qn} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hq
      by_cases h : q ∈ A.accept
      · left; rw [initLeaderBlock_of_mem A qf qn h] at hq; exact hq.symm
      · right; rw [initLeaderBlock_of_not_mem A qf qn h] at hq; exact hq.symm
    · rintro (hq | hq)
      · rw [hq]; exact initLeaderBlock_of_mem A qf qn hqf
      · rw [hq]; exact initLeaderBlock_of_not_mem A qf qn hqn
  simp only [leaderCount, hset, Finset.card_pair hne]

/-- Every non-empty idempotent leader partition has at least one leader. -/
theorem one_le_leaderCount [Fintype Q] [Nonempty Q] {b : Q → Q} (hidemp : ∀ q, b (b q) = b q) :
    1 ≤ leaderCount b := by
  classical
  obtain ⟨q⟩ := ‹Nonempty Q›
  have hmem : b q ∈ Finset.univ.filter (fun x : Q ↦ b x = x) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hidemp q
  exact Finset.card_pos.mpr ⟨b q, hmem⟩

/-- Every non-stable iteration of Algorithm 2 strictly increases the number of leaders. -/
theorem leaderCount_lt_naivePRStep [Fintype Q] (A : DA.FinAcc Q α) {b newLeader : Q → Q}
    (he : IsValidElection A b newLeader) (hunstable : ¬ NaivePRStable A b) :
    leaderCount b < leaderCount (naivePRStep A b newLeader) := by
  classical
  unfold NaivePRStable at hunstable
  push Not at hunstable
  obtain ⟨q₀, hq₀⟩ := hunstable
  let qstar := newLeader (b q₀)
  have hmem : b qstar = b q₀ := he.mem_block (b q₀) ⟨q₀, rfl, hq₀⟩
  have hsp : NaiveSplits A b qstar := he.splits (b q₀) ⟨q₀, rfl, hq₀⟩
  have hnot_old : b qstar ≠ qstar := fun heq ↦ not_naiveSplits_of_leader A heq hsp
  have his_new : naivePRStep A b newLeader qstar = qstar := by
    rw [naivePRStep_of_splits A b newLeader hsp, hmem]
  simp only [leaderCount]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨qstar, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact his_new
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hnot_old
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact naivePRStep_leader_preserved A hx

/-- Multi-step execution relation of Algorithm 2 (`naivePR`), allowing any valid CRCW election at
each step. -/
inductive NaivePRRun (A : DA.FinAcc Q α) : ℕ → (Q → Q) → (Q → Q) → Prop where
  /-- Zero iterations leave the block array unchanged. -/
  | refl (b : Q → Q) : NaivePRRun A 0 b b
  /-- One additional parallel iteration with a valid CRCW leader election. -/
  | step {k : ℕ} {b₀ b₁ newLeader : Q → Q} :
      NaivePRRun A k b₀ b₁ →
      IsValidElection A b₁ newLeader →
      NaivePRRun A (k + 1) b₀ (naivePRStep A b₁ newLeader)

/-- Strict (non-stable) execution relation corresponding to iterations of the `while ¬stable` loop
that actually split at least one block. -/
inductive NaivePRStrictRun (A : DA.FinAcc Q α) : ℕ → (Q → Q) → (Q → Q) → Prop where
  /-- Zero splitting iterations. -/
  | refl (b : Q → Q) : NaivePRStrictRun A 0 b b
  /-- One splitting iteration from a non-stable block array. -/
  | step {k : ℕ} {b₀ b₁ newLeader : Q → Q} :
      NaivePRStrictRun A k b₀ b₁ →
      ¬ NaivePRStable A b₁ →
      IsValidElection A b₁ newLeader →
      NaivePRStrictRun A (k + 1) b₀ (naivePRStep A b₁ newLeader)

/-- Every strict execution is also a `NaivePRRun`. -/
theorem NaivePRStrictRun.toRun {A : DA.FinAcc Q α} {k : ℕ} {b₀ b : Q → Q}
    (h : NaivePRStrictRun A k b₀ b) : NaivePRRun A k b₀ b := by
  induction h with
  | refl b => exact .refl b
  | step _ _ he ih => exact .step ih he

/-- `IsLeaderPartition` is preserved by any multi-step `NaivePRRun`. -/
theorem naivePRRun_isLeaderPartition {A : DA.FinAcc Q α} {k : ℕ} {b₀ b : Q → Q}
    (hrun : NaivePRRun A k b₀ b) (hb₀ : IsLeaderPartition A b₀) :
    IsLeaderPartition A b := by
  induction hrun with
  | refl _ => exact hb₀
  | step _ he ih => exact naivePRStep_isLeaderPartition A (ih hb₀) he

/-- After `k` iterations of `naivePR` from any block array coarser than `KStepEquiv A 0`, any two
`k`-step equivalent states remain in the same block. -/
theorem naivePRRun_coarser_kStepEquiv_of_init {A : DA.FinAcc Q α} {k : ℕ} {b₀ b : Q → Q}
    (hrun : NaivePRRun A k b₀ b) (hinit : ∀ q₁ q₂, KStepEquiv A 0 q₁ q₂ → b₀ q₁ = b₀ q₂) :
    ∀ q₁ q₂, KStepEquiv A k q₁ q₂ → b q₁ = b q₂ := by
  induction hrun with
  | refl _ => exact hinit
  | step _ _ ih =>
    intro q₁ q₂ hk
    exact naivePRStep_coarser_kStepEquiv A (ih hinit) hk

/-- After `k` iterations of `naivePR` from `initLeaderBlock`, any two `k`-step equivalent states
remain in the same block (regardless of CRCW leader-election choices). -/
theorem naivePRRun_coarser_kStepEquiv {A : DA.FinAcc Q α} {qf qn : Q} {k : ℕ} {b : Q → Q}
    (hrun : NaivePRRun A k (initLeaderBlock A qf qn) b) :
    ∀ q₁ q₂, KStepEquiv A k q₁ q₂ → b q₁ = b q₂ :=
  naivePRRun_coarser_kStepEquiv_of_init hrun
    (fun _ _ h0 ↦ initLeaderBlock_of_kStepEquiv_zero A qf qn h0)

/-- Each strict splitting iteration increases `leaderCount` by at least `1`. -/
theorem leaderCount_add_le_of_strictRun [Fintype Q] {A : DA.FinAcc Q α} {k : ℕ} {b₀ b : Q → Q}
    (hrun : NaivePRStrictRun A k b₀ b) :
    leaderCount b₀ + k ≤ leaderCount b := by
  induction hrun with
  | refl _ => simp
  | step _ hunstable he ih =>
    have hlt := leaderCount_lt_naivePRStep A he hunstable
    omega

/-- Linear iteration bound for Algorithm 2 (`main.tex:376-390`): starting from a two-leader initial
partition, `naivePR` performs at most `n - 2` splitting iterations. -/
theorem naivePRStrictRun_length_le_card_sub_two [Fintype Q] {A : DA.FinAcc Q α} {qf qn : Q}
    (hqf : qf ∈ A.accept) (hqn : qn ∉ A.accept) {k : ℕ} {b : Q → Q}
    (hrun : NaivePRStrictRun A k (initLeaderBlock A qf qn) b) :
    k ≤ Fintype.card Q - 2 := by
  have h1 := leaderCount_add_le_of_strictRun hrun
  rw [leaderCount_initLeaderBlock A hqf hqn] at h1
  have h2 := leaderCount_le_card b
  omega

/-- Deterministic runner of Algorithm 2 parameterized by any valid election strategy `elect`. -/
noncomputable def naivePRIter (A : DA.FinAcc Q α) (elect : (Q → Q) → (Q → Q))
    (b₀ : Q → Q) : ℕ → Q → Q
  | 0 => b₀
  | k + 1 => naivePRStep A (naivePRIter A elect b₀ k) (elect (naivePRIter A elect b₀ k))

@[simp]
theorem naivePRIter_zero (A : DA.FinAcc Q α) (elect : (Q → Q) → (Q → Q)) (b₀ : Q → Q) :
    naivePRIter A elect b₀ 0 = b₀ := by rfl

@[simp]
theorem naivePRIter_succ (A : DA.FinAcc Q α) (elect : (Q → Q) → (Q → Q)) (b₀ : Q → Q) (k : ℕ) :
    naivePRIter A elect b₀ (k + 1) =
      naivePRStep A (naivePRIter A elect b₀ k) (elect (naivePRIter A elect b₀ k)) := by rfl

/-- `naivePRIter` realizes a valid `NaivePRRun`. -/
theorem naivePRIter_run (A : DA.FinAcc Q α) (elect : (Q → Q) → (Q → Q))
    (helect : ∀ b, IsValidElection A b (elect b)) (b₀ : Q → Q) (k : ℕ) :
    NaivePRRun A k b₀ (naivePRIter A elect b₀ k) := by
  induction k with
  | zero => exact .refl b₀
  | succ k ih => exact .step ih (helect _)

/-- Termination and correctness of Algorithm 2: for any valid election strategy `elect` on a finite
DFA `A`, `naivePRIter` stabilizes within at most `n - leaderCount b₀` iterations and computes
exact state equivalence. -/
theorem naivePRIter_terminates [Fintype Q] (A : DA.FinAcc Q α) (elect : (Q → Q) → (Q → Q))
    (helect : ∀ b, IsValidElection A b (elect b)) {b₀ : Q → Q}
    (hb₀ : IsLeaderPartition A b₀) :
    ∃ k ≤ Fintype.card Q - leaderCount b₀,
      NaivePRStable A (naivePRIter A elect b₀ k) ∧
      ∀ q₁ q₂, naivePRIter A elect b₀ k q₁ = naivePRIter A elect b₀ k q₂ ↔
        StateEquiv A q₁ q₂ := by
  have hst : ∃ k ≤ Fintype.card Q - leaderCount b₀,
      NaivePRStable A (naivePRIter A elect b₀ k) := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ j ≤ Fintype.card Q - leaderCount b₀ + 1,
        NaivePRStrictRun A j b₀ (naivePRIter A elect b₀ j) := by
      intro j hj
      induction j with
      | zero => exact .refl b₀
      | succ j ih =>
        exact .step (ih (by omega)) (hno j (by omega)) (helect _)
    have htop := leaderCount_add_le_of_strictRun
      (hstrict (Fintype.card Q - leaderCount b₀ + 1) (Nat.le_refl _))
    have hbound :=
      leaderCount_le_card (naivePRIter A elect b₀ (Fintype.card Q - leaderCount b₀ + 1))
    have hle0 := leaderCount_le_card b₀
    omega
  obtain ⟨k, hk, hstable⟩ := hst
  have hbk := naivePRRun_isLeaderPartition (naivePRIter_run A elect helect b₀ k) hb₀
  exact ⟨k, hk, hstable, naivePR_correct_of_stable A hbk hstable⟩

/-- The parallel loops of Algorithm 2 over `Q × α` use `n · |α|` processors
(`main.tex:376-378`). -/
theorem naivePR_processor_card [Fintype Q] [Fintype α] :
    Fintype.card (Q × α) = Fintype.card Q * Fintype.card α :=
  Fintype.card_prod Q α

end NaivePRCore

section NaivePRCas

universe u v

variable {Q : Type u} {α : Type v}

/-- Single atomic compare-and-swap (CAS) operation on `new_leader[leader]` (`main.tex:485-486`):
if `new_leader[leader] = none`, stores `some q` and returns `(none, updated)`; otherwise leaves
`new_leader` unchanged and returns `(new_leader[leader], new_leader)`. -/
def casAtomicOp [DecidableEq Q] (nl : Q → Option Q) (leader q : Q) :
    Option Q × (Q → Option Q) :=
  match nl leader with
  | none => (none, fun x ↦ if x = leader then some q else nl x)
  | some w => (some w, nl)

/-- Result of serializing atomic CAS writes for a list of splitting transitions `(q, a)` starting
from the reset table `fun _ ↦ none` (`main.tex:477, 485-486, 495`). -/
def casRunOrder [DecidableEq Q] (b : Q → Q) (writes : List Q) : Q → Option Q :=
  writes.foldl (fun nl q ↦ (casAtomicOp nl (b q) q).2) (fun _ ↦ none)

/-- Helper lemma: once `nl L = some w`, subsequent CAS operations never overwrite `nl L`. -/
private theorem casRunOrder_fold_preserves [DecidableEq Q] (b : Q → Q) (writes : List Q)
    (nl : Q → Option Q) {L w : Q} (hw : nl L = some w) :
    writes.foldl (fun m q ↦ (casAtomicOp m (b q) q).2) nl L = some w := by
  induction writes generalizing nl with
  | nil => exact hw
  | cons q rest ih =>
    apply ih
    simp only [casAtomicOp]
    cases h : nl (b q) with
    | none =>
      by_cases hEq : L = b q
      · subst hEq; rw [hw] at h; cases h
      · simp only [hEq, ↓reduceIte, hw]
    | some _ => exact hw

/-- Helper lemma: if `nl L = none` and no element `q ∈ writes` has `b q = L`, `nl L` stays `none`.
-/
private theorem casRunOrder_fold_none [DecidableEq Q] (b : Q → Q) (writes : List Q)
    (nl : Q → Option Q) {L : Q} (h0 : nl L = none) (hno : ∀ q ∈ writes, b q ≠ L) :
    writes.foldl (fun m q ↦ (casAtomicOp m (b q) q).2) nl L = none := by
  induction writes generalizing nl with
  | nil => exact h0
  | cons q rest ih =>
    apply ih
    · simp only [casAtomicOp]
      cases nl (b q) with
      | none =>
        have hne : L ≠ b q := (hno q List.mem_cons_self).symm
        simp only [hne, ↓reduceIte, h0]
      | some _ => exact h0
    · intro x hx
      exact hno x (List.mem_cons_of_mem q hx)

/-- Helper lemma: if some element of `writes` belongs to block `L`, then the CAS table ends with
`some w` for some `w ∈ writes` with `b w = L`. -/
private theorem casRunOrder_fold_some_mem [DecidableEq Q] (b : Q → Q) (writes : List Q)
    (nl : Q → Option Q) {L : Q} (h0 : nl L = none) (hex : ∃ q ∈ writes, b q = L) :
    ∃ w ∈ writes, b w = L ∧
      writes.foldl (fun m q ↦ (casAtomicOp m (b q) q).2) nl L = some w := by
  induction writes generalizing nl with
  | nil =>
    obtain ⟨q, hq, _⟩ := hex
    cases hq
  | cons q rest ih =>
    by_cases hqL : b q = L
    · refine ⟨q, List.mem_cons_self, hqL, ?_⟩
      apply casRunOrder_fold_preserves b rest
      simp only [casAtomicOp, hqL, h0, ↓reduceIte]
    · have hex' : ∃ x ∈ rest, b x = L := by
        obtain ⟨x, hx, hxL⟩ := hex
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact (hqL hxL).elim
        · exact ⟨x, hmem, hxL⟩
      have h0' : (casAtomicOp nl (b q) q).2 L = none := by
        simp only [casAtomicOp]
        cases nl (b q) with
        | none =>
          have hne : L ≠ b q := fun h ↦ hqL h.symm
          simp only [hne, ↓reduceIte, h0]
        | some _ => exact h0
      obtain ⟨w, hw_mem, hwL, hres⟩ := ih _ h0' hex'
      exact ⟨w, List.mem_cons_of_mem q hw_mem, hwL, hres⟩

/-- Valid atomic CAS outcome table `casWinner : Q → Option Q` for Algorithm 3
(`main.tex:485-487, 506-511`): `casWinner L = some w` iff block `L` has splitting states, in which
case `w` is one such splitting state in block `L`. -/
structure IsValidCasOutcome (A : DA.FinAcc Q α) (b : Q → Q) (casWinner : Q → Option Q) : Prop where
  /-- If `casWinner L = some w`, then `w` lies in block `L` and splits from `L`. -/
  of_some : ∀ L w, casWinner L = some w → b w = L ∧ NaiveSplits A b w
  /-- Whenever block `L` has a splitting state, `casWinner L` is `some w`. -/
  isSome_of_splits : ∀ L, (∃ q, b q = L ∧ NaiveSplits A b q) → (casWinner L).isSome

/-- Any CAS serialization over a list `writes` containing exactly the splitting states yields a
valid CAS outcome `IsValidCasOutcome`. -/
theorem casRunOrder_isValidCasOutcome [DecidableEq Q] (A : DA.FinAcc Q α) (b : Q → Q)
    (writes : List Q) (hwrites : ∀ q, q ∈ writes ↔ NaiveSplits A b q) :
    IsValidCasOutcome A b (casRunOrder b writes) where
  of_some L w h := by
    by_cases hex : ∃ q ∈ writes, b q = L
    · obtain ⟨w', hw'_mem, hw'L, hw'_eq⟩ :=
        casRunOrder_fold_some_mem b writes (fun _ ↦ none) rfl hex
      have heq : w' = w := Option.some.inj (hw'_eq.symm.trans h)
      subst heq
      exact ⟨hw'L, (hwrites w').mp hw'_mem⟩
    · push Not at hex
      have hnone : casRunOrder b writes L = none :=
        casRunOrder_fold_none b writes (fun _ ↦ none) rfl hex
      rw [hnone] at h
      cases h
  isSome_of_splits L := by
    rintro ⟨q, hqL, hqsp⟩
    obtain ⟨w, _, _, hw_eq⟩ :=
      casRunOrder_fold_some_mem b writes (fun _ ↦ none) rfl ⟨q, (hwrites q).mpr hqsp, hqL⟩
    unfold casRunOrder
    rw [hw_eq]
    rfl

/-- One parallel block-update step of Algorithm 3 (`alg:partref-cas`, `main.tex:482-490`):
every splitting state `q` updates `block[q]` to the winning CAS leader `casWinner (b q)` (falling
back to `q` only if `casWinner (b q) = none`, which occurs only for the winning writer itself). -/
noncomputable def naivePRCasStep (A : DA.FinAcc Q α) (b : Q → Q)
    (casWinner : Q → Option Q) (q : Q) : Q := by
  classical exact if NaiveSplits A b q then (casWinner (b q)).getD q else b q

/-- Exact step-level equivalence between Algorithm 3 (`alg:partref-cas`) and Algorithm 2
(`alg:partref`, `main.tex:502-512`): a block transition `b → b'` is realized by Algorithm 3 under
some valid CAS outcome iff it is realized by Algorithm 2 under some valid CRCW leader election. -/
theorem naivePRCasStep_iff_naivePRStep (A : DA.FinAcc Q α) (b b' : Q → Q) :
    (∃ casWinner, IsValidCasOutcome A b casWinner ∧ b' = naivePRCasStep A b casWinner) ↔
      (∃ newLeader, IsValidElection A b newLeader ∧ b' = naivePRStep A b newLeader) := by
  classical
  constructor
  · rintro ⟨casWinner, hcas, rfl⟩
    let nl : Q → Q := fun L ↦ (casWinner L).getD L
    refine ⟨nl, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro L hL
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hcas.isSome_of_splits L hL)
        simp only [nl, hw, Option.getD_some]
        exact (hcas.of_some L w hw).1
      · intro L hL
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hcas.isSome_of_splits L hL)
        simp only [nl, hw, Option.getD_some]
        exact (hcas.of_some L w hw).2
    · funext q
      by_cases hq : NaiveSplits A b q
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hcas.isSome_of_splits (b q) ⟨q, rfl, hq⟩)
        simp only [naivePRCasStep, naivePRStep, hq, ↓reduceIte, nl, hw, Option.getD_some]
      · simp only [naivePRCasStep, naivePRStep, hq, ↓reduceIte]
  · rintro ⟨newLeader, he, rfl⟩
    let cw : Q → Option Q :=
      fun L ↦ if ∃ q, b q = L ∧ NaiveSplits A b q then some (newLeader L) else none
    refine ⟨cw, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro L w hw
        by_cases hL : ∃ q, b q = L ∧ NaiveSplits A b q
        · simp only [cw, hL, ↓reduceIte, Option.some.injEq] at hw
          subst hw
          exact ⟨he.mem_block L hL, he.splits L hL⟩
        · simp only [cw, hL, ↓reduceIte] at hw
          cases hw
      · intro L hL
        simp only [cw, hL, ↓reduceIte, Option.isSome_some]
    · funext q
      by_cases hq : NaiveSplits A b q
      · have hL : ∃ x, b x = b q ∧ NaiveSplits A b x := ⟨q, rfl, hq⟩
        simp only [naivePRStep, naivePRCasStep, hq, cw, hL, ↓reduceIte, Option.getD_some]
      · simp only [naivePRStep, naivePRCasStep, hq, ↓reduceIte]

end NaivePRCas

section NaivePRMinimality

variable {Q : Type} {α : Type}

/-- Minimality of the quotient DFA output by Algorithm 2 (`naivePR`, `main.tex:433`) upon
termination, under `AllReachable A`. -/
theorem naivePR_quotient_isMinimal (A : DA.FinAcc Q α) (hreach : AllReachable A)
    {b : Q → Q} (hb : IsLeaderPartition A b) (hstable : NaivePRStable A b) :
    (quotientBy A (fun q₁ q₂ ↦ b q₁ = b q₂)
      (isCongruence_of_block_iff_stateEquiv A b
        (naivePR_correct_of_stable A hb hstable))).IsMinimalAutomaton (Acceptor.language A) :=
  block_quotient_isMinimal A hreach b (naivePR_correct_of_stable A hb hstable)

end NaivePRMinimality

end Papers.arxiv_2410_22764
