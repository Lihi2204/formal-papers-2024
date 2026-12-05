module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme Ramos, Diogo Poças, Sérgio
   Pequito, "Distributed Graph Augmentation Protocols to Achieve Strong Connectivity in
   Multi-Agent Networks", arXiv:2411.06880v1, https://arxiv.org/abs/2411.06880v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06880.Counterexamples
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Repaired Distributed Augmentation Protocol: Soundness and Complexity

Formalization of the repaired protocol (Phases 2–4, Theorem 1) and per-agent complexity analysis
(Section 3, Propositions 3–6, Theorem 2, and Corollary 1) of Ramos, Poças, and Pequito,
*"Distributed Graph Augmentation Protocols to Achieve Strong Connectivity in Multi-Agent Networks"*
(`arXiv:2411.06880v1`), in Lean with standard Lean axioms, building on
`Papers.arxiv_2411_06880.Phase1` and `Papers.arxiv_2411_06880.Counterexamples`:

1. **Repaired protocol (`RepairedDistributedProtocol`)**:
   - Phases 2–4 local actions: `phase2Proposals`, `phase3Targets`, `phase3DirectEdges`,
     `phase4DirectEdges`, `phase4CandidateTightArcs`, and synchronous round transition
     `repairedRoundEdges` (which selects the global lexicographic minimum over
     `phase4CandidateTightArcs` when `α > 1 ∧ β > 1`, abstracting away inter-target consensus,
     and guards Phase 4's `Else` branch with `∀ s ∈ S_t^\star, |P_s| ≤ 1`).
   - Multi-round execution and soundness: `repairedProtocolState`, `repairedProtocolEdges`,
     `repairedProtocolRounds`, `th_sound` (disjoint, loopless MCDAP solution of cardinality
     `G.augmentationNumber`), `repairedProtocol_rounds_le` (`≤ min α β` rounds),
     `repairedProtocolRounds_eq_one_of`, and benchmark verification `runningNetwork_repaired_sound`.
2. **Complexity analysis (`ComplexityAnalysis`)**:
   - Protocol-coupled operation counts `phase1PropagationWork`, `phase1Work`–`phase4Work` (where
     `phase4Work` counts per-target local candidate inspection rather than inter-target consensus),
     `roundWork`, and cumulative `totalProtocolWork` over evolving augmented digraphs.
   - Explicit bounds `prop_alg1_complexity`–`prop_alg4_complexity`, `th_complexity`
     (`O(|V| |E| min α β)`), and `cor_complexity` (`O(|V| |E|)` when `α = 1 ∨ β = 1`), together
     with uniform `Asymptotics.IsBigO` theorems `prop_alg1_isBigO`–`cor_complexity_isBigO`.

## Main declarations

- `Papers.arxiv_2411_06880.phase2Proposals`, `Papers.arxiv_2411_06880.phase3Targets`,
  `Papers.arxiv_2411_06880.phase3DirectEdges`, `Papers.arxiv_2411_06880.phase4DirectEdges`,
  `Papers.arxiv_2411_06880.phase4CandidateTightArcs`,
  `Papers.arxiv_2411_06880.repairedRoundEdges`
- `Papers.arxiv_2411_06880.repairedProtocolState`,
  `Papers.arxiv_2411_06880.repairedProtocolEdges`,
  `Papers.arxiv_2411_06880.repairedProtocolRounds`, `Papers.arxiv_2411_06880.th_sound`,
  `Papers.arxiv_2411_06880.repairedProtocol_rounds_le`,
  `Papers.arxiv_2411_06880.repairedProtocolRounds_eq_one_of`,
  `Papers.arxiv_2411_06880.runningNetwork_repaired_sound`
- `Papers.arxiv_2411_06880.phase1PropagationWork`, `Papers.arxiv_2411_06880.phase1Work`,
  `Papers.arxiv_2411_06880.phase2Work`, `Papers.arxiv_2411_06880.phase3Work`,
  `Papers.arxiv_2411_06880.phase4Work`, `Papers.arxiv_2411_06880.roundWork`,
  `Papers.arxiv_2411_06880.totalProtocolWork`
- `Papers.arxiv_2411_06880.prop_alg1_complexity`–`Papers.arxiv_2411_06880.cor_complexity`,
  `Papers.arxiv_2411_06880.prop_alg1_isBigO`–`Papers.arxiv_2411_06880.cor_complexity_isBigO`

## Source correspondence

- `root.tex`, Section 3:
  - Phases 2–4 and Theorem 1: `phase2Proposals`, `phase3Targets`, `phase3DirectEdges`,
    `phase4DirectEdges`, `phase4CandidateTightArcs`, `repairedRoundEdges`, `repairedProtocolEdges`,
    `th_sound`, `repairedProtocol_rounds_le` (see `README.md#formalization-notes` and
    `Papers.arxiv_2411_06880.Counterexamples`).
  - Propositions 3–6, Theorem 2, Corollary 1: `prop_alg1_complexity`–`prop_alg4_complexity`,
    `th_complexity`, `cor_complexity`, `prop_alg1_isBigO`–`cor_complexity_isBigO`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2411_06880

section RepairedDistributedProtocol
variable {V : Type*}

/-- Phase 2 proposal set at agent `t`: strict-source representatives reaching `t`. -/
noncomputable def phase2Proposals [Fintype V] [LinearOrder V] (G : Digraph V)
    (t : V) : Finset V := phase1LocalStrictSourceReps G t

/-- Definitional unfolding of `phase2Proposals`. -/
lemma phase2Proposals_def [Fintype V] [LinearOrder V] (G : Digraph V) (t : V) :
    phase2Proposals G t = phase1LocalStrictSourceReps G t := rfl

/-- Phase 3 reachable strict-sink target set `P_s` at source representative `s`. -/
noncomputable def phase3Targets [Fintype V] [LinearOrder V] (G : Digraph V)
    (s : V) : Finset V := rawPhase3Targets G s

/-- Definitional unfolding of `phase3Targets`. -/
lemma phase3Targets_def [Fintype V] [LinearOrder V] (G : Digraph V) (s : V) :
    phase3Targets G s = rawPhase3Targets G s := rfl

/-- Membership characterization for `phase3Targets`. -/
@[simp, grind =] theorem mem_phase3Targets_iff [Fintype V] [LinearOrder V]
    {G : Digraph V} {s t : V} :
    t ∈ phase3Targets G s ↔ t ∈ digraphTargetReps G ∧ s ∈ phase1LocalStrictSourceReps G t :=
  mem_rawPhase3Targets_iff

/-- Phase 3 direct edges added by source representative `s` (nonempty when `α = 1`). -/
noncomputable def phase3DirectEdges [Fintype V] [LinearOrder V] (G : Digraph V)
    (s : V) : Finset (V × V) := rawPhase3DirectEdges G s

/-- Definitional unfolding of `phase3DirectEdges`. -/
lemma phase3DirectEdges_def [Fintype V] [LinearOrder V] (G : Digraph V) (s : V) :
    phase3DirectEdges G s = by
      classical
      exact if ∃ t ∈ phase3Targets G s, 1 < (phase1LocalStrictSourceReps G t).card
        then ∅ else (phase3Targets G s).image fun t ↦ (t, s) :=
  rawPhase3DirectEdges_def G s

/-- Phase 4 direct edges added by target representative `t` when every strict source reaching `t`
has `|P_s| ≤ 1` and `1 < |S_t^\star|` (occurring iff `1 < α ∧ β = 1`). -/
noncomputable def phase4DirectEdges [Fintype V] [LinearOrder V] (G : Digraph V)
    (t : V) : Finset (V × V) := by
  classical
  let S := phase1LocalStrictSourceReps G t
  exact if 1 < S.card ∧ ∀ s ∈ S, (phase3Targets G s).card ≤ 1
    then S.image fun s ↦ (t, s) else ∅

/-- Definitional unfolding of `phase4DirectEdges`. -/
lemma phase4DirectEdges_def [Fintype V] [LinearOrder V] (G : Digraph V) (t : V) :
    phase4DirectEdges G t = by
      classical
      let S := phase1LocalStrictSourceReps G t
      exact if 1 < S.card ∧ ∀ s ∈ S, (phase3Targets G s).card ≤ 1
        then S.image fun s ↦ (t, s) else ∅ := rfl

/-- Candidate tight arcs `(t, s)` when `1 < α ∧ 1 < β`: both `1 < |S_t^\star|` and `1 < |P_s|`. -/
noncomputable def phase4CandidateTightArcs [Fintype V] [LinearOrder V]
    (G : Digraph V) : Finset (V × V) := by
  classical
  exact (digraphTargetReps G ×ˢ digraphSourceReps G).filter fun e ↦
    e.2 ∈ phase1LocalStrictSourceReps G e.1 ∧
      1 < (phase1LocalStrictSourceReps G e.1).card ∧ 1 < (phase3Targets G e.2).card

/-- Definitional unfolding of `phase4CandidateTightArcs`. -/
lemma phase4CandidateTightArcs_def [Fintype V] [LinearOrder V] (G : Digraph V) :
    phase4CandidateTightArcs G = by
      classical
      exact (digraphTargetReps G ×ˢ digraphSourceReps G).filter fun e ↦
        e.2 ∈ phase1LocalStrictSourceReps G e.1 ∧
          1 < (phase1LocalStrictSourceReps G e.1).card ∧
          1 < (phase3Targets G e.2).card := rfl

/-- Membership characterization for `phase4CandidateTightArcs`. -/
@[simp, grind =] theorem mem_phase4CandidateTightArcs_iff [Fintype V]
    [LinearOrder V] {G : Digraph V} {t s : V} :
    (t, s) ∈ phase4CandidateTightArcs G ↔
      t ∈ digraphTargetReps G ∧ s ∈ digraphSourceReps G ∧
        s ∈ phase1LocalStrictSourceReps G t ∧
        1 < (phase1LocalStrictSourceReps G t).card ∧ 1 < (phase3Targets G s).card := by
  classical simp [phase4CandidateTightArcs, and_assoc]

/-- Edges added in one synchronous round of the repaired distributed protocol. -/
noncomputable def repairedRoundEdges [Fintype V] [LinearOrder V]
    (G : Digraph V) : Finset (V × V) := by
  classical
  let dir3 := (digraphSourceReps G).biUnion (phase3DirectEdges G)
  let dir4 := (digraphTargetReps G).biUnion (phase4DirectEdges G)
  exact if G.IsStronglyConnected then ∅
    else if dir3 ≠ ∅ then dir3
    else if dir4 ≠ ∅ then dir4
    else if h : (phase4CandidateTightArcs G).Nonempty then
      {ofLex (((phase4CandidateTightArcs G).image toLex).min' (h.image toLex))}
    else ∅

/-- Definitional unfolding of `repairedRoundEdges`. -/
lemma repairedRoundEdges_def [Fintype V] [LinearOrder V] (G : Digraph V) :
    repairedRoundEdges G = by
      classical
      let dir3 := (digraphSourceReps G).biUnion (phase3DirectEdges G)
      let dir4 := (digraphTargetReps G).biUnion (phase4DirectEdges G)
      exact if G.IsStronglyConnected then ∅
        else if dir3 ≠ ∅ then dir3
        else if dir4 ≠ ∅ then dir4
        else if h : (phase4CandidateTightArcs G).Nonempty then
          {ofLex (((phase4CandidateTightArcs G).image toLex).min' (h.image toLex))}
        else ∅ := rfl

private lemma clopen_eq_univ_of_isWeaklyConnected {D : Digraph V} (hW : D.IsWeaklyConnected)
    {K : Set V} {v₀ : V} (hv₀ : v₀ ∈ K)
    (hcl : ∀ ⦃u v : V⦄, D.Adj u v → (u ∈ K ↔ v ∈ K)) (v : V) : v ∈ K := by
  obtain ⟨w⟩ := hW.preconnected v₀ v
  have hw : ∀ {a b : V}, D.toSimpleGraphInclusive.Walk a b → a ∈ K → b ∈ K := by
    intro a b p ha; induction p with
    | nil => exact ha
    | @cons x y _ hadj _ ih =>
      exact ih (hadj.2.elim (fun h ↦ (hcl h).mp ha) (fun h ↦ (hcl h).mpr ha))
  exact hw w hv₀

private lemma exists_sourceRep_reachable [Fintype V] [LinearOrder V] {D : Digraph V}
    (hW : D.IsWeaklyConnected) (hns : ¬ D.IsStronglyConnected) (v : V) :
    ∃ s ∈ digraphSourceReps D, ReflTransGen D.Adj s v := by
  obtain ⟨S, hS, hle⟩ := D.exists_isSource_le (D.toSCC v)
  have hnsink : ¬ S.IsSink := fun hk ↦
    hns ((Digraph.SCC.isIsolated_iff_isStronglyConnected hW S).mp ⟨hS, hk⟩)
  let s := agentIdMin S.finset S.finset_nonempty
  have hs_eq : D.toSCC s = S := Digraph.SCC.mem_finset.mp (agentIdMin_mem _ _)
  exact ⟨s, mem_digraphSourceReps_iff.mpr ⟨hs_eq ▸ ⟨hS, hnsink⟩, by rw [hs_eq]⟩,
    Digraph.toSCC_le_iff.mp (hs_eq.symm ▸ hle)⟩

private lemma exists_targetRep_reachable [Fintype V] [LinearOrder V] {D : Digraph V}
    (hW : D.IsWeaklyConnected) (hns : ¬ D.IsStronglyConnected) (v : V) :
    ∃ t ∈ digraphTargetReps D, ReflTransGen D.Adj v t := by
  obtain ⟨T, hT, hle⟩ := D.exists_isSink_le (D.toSCC v)
  have hnsrc : ¬ T.IsSource := fun hs ↦
    hns ((Digraph.SCC.isIsolated_iff_isStronglyConnected hW T).mp ⟨hs, hT⟩)
  let t := agentIdMin T.finset T.finset_nonempty
  have ht_eq : D.toSCC t = T := Digraph.SCC.mem_finset.mp (agentIdMin_mem _ _)
  exact ⟨t, mem_digraphTargetReps_iff.mpr ⟨ht_eq ▸ ⟨hT, hnsrc⟩, by rw [ht_eq]⟩,
    Digraph.toSCC_le_iff.mp (ht_eq.symm ▸ hle)⟩

private lemma exists_phase3Targets_nonempty [Fintype V] [LinearOrder V]
    {D : Digraph V} (hW : D.IsWeaklyConnected) {s : V}
    (hs : s ∈ digraphSourceReps D) : (phase3Targets D s).Nonempty := by
  have hns : ¬ D.IsStronglyConnected := fun hsc ↦
    (mem_digraphSourceReps_iff.mp hs).1.2
      ((Digraph.SCC.isIsolated_iff_isStronglyConnected hW (D.toSCC s)).mpr hsc).2
  obtain ⟨t, ht, hst⟩ := exists_targetRep_reachable hW hns s
  have hms := mem_digraphSourceReps_iff.mp hs
  exact ⟨t, mem_phase3Targets_iff.mpr ⟨ht, mem_phase1LocalStrictSourceReps_iff.mpr
    ⟨hms.1, Digraph.toSCC_le_iff.mpr hst, hms.2⟩⟩⟩

private lemma exists_phase2Proposals_nonempty [Fintype V] [LinearOrder V]
    {D : Digraph V} (hW : D.IsWeaklyConnected) {t : V}
    (ht : t ∈ digraphTargetReps D) : (phase1LocalStrictSourceReps D t).Nonempty := by
  have hns : ¬ D.IsStronglyConnected := fun hsc ↦
    (mem_digraphTargetReps_iff.mp ht).1.2
      ((Digraph.SCC.isIsolated_iff_isStronglyConnected hW (D.toSCC t)).mpr hsc).1
  obtain ⟨s, hs, hst⟩ := exists_sourceRep_reachable hW hns t
  have hms := mem_digraphSourceReps_iff.mp hs
  exact ⟨s, mem_phase1LocalStrictSourceReps_iff.mpr ⟨hms.1, Digraph.toSCC_le_iff.mpr hst, hms.2⟩⟩

private lemma no_shared_target_iff_sourceSCCCount_eq_one [Fintype V]
    [LinearOrder V] {D : Digraph V} (hW : D.IsWeaklyConnected) {s : V}
    (hs : s ∈ digraphSourceReps D) :
    (¬ ∃ t ∈ phase3Targets D s, 1 < (phase1LocalStrictSourceReps D t).card) ↔
      D.sourceSCCCount = 1 := by
  constructor
  · intro hnot
    have hns : ¬ D.IsStronglyConnected := fun hsc ↦ (mem_digraphSourceReps_iff.mp hs).1.2
      ((Digraph.SCC.isIsolated_iff_isStronglyConnected hW (D.toSCC s)).mpr hsc).2
    let K : Set V := {v | ∃ t ∈ digraphTargetReps D,
      s ∈ phase1LocalStrictSourceReps D t ∧ ReflTransGen D.Adj v t}
    have hsK : s ∈ K := by
      obtain ⟨t, ht⟩ := exists_phase3Targets_nonempty hW hs
      rw [mem_phase3Targets_iff] at ht
      exact ⟨t, ht.1, ht.2,
        Digraph.toSCC_le_iff.mp (mem_phase1LocalStrictSourceReps_iff.mp ht.2).2.1⟩
    have hcl : ∀ ⦃u v : V⦄, D.Adj u v → (u ∈ K ↔ v ∈ K) := by
      intro u v huv; refine ⟨fun ⟨t, ht, hst, hut⟩ ↦ ?_, fun ⟨t, ht, hst, hvt⟩ ↦
        ⟨t, ht, hst, .head huv hvt⟩⟩
      obtain ⟨s', hs', hs'u⟩ := exists_sourceRep_reachable hW hns u
      have hms' := mem_digraphSourceReps_iff.mp hs'
      have hs'S : s' ∈ phase1LocalStrictSourceReps D t := mem_phase1LocalStrictSourceReps_iff.mpr
        ⟨hms'.1, Digraph.toSCC_le_iff.mpr (hs'u.trans hut), hms'.2⟩
      have htP : t ∈ phase3Targets D s := mem_phase3Targets_iff.mpr ⟨ht, hst⟩
      have hle1 : (phase1LocalStrictSourceReps D t).card ≤ 1 := by
        by_contra hlt; exact hnot ⟨t, htP, Nat.lt_of_not_le hlt⟩
      have hseq : s' = s := card_le_one.mp hle1 s' hs'S s hst
      obtain ⟨t', ht', hvt'⟩ := exists_targetRep_reachable hW hns v
      have hms := mem_digraphSourceReps_iff.mp hs
      exact ⟨t', ht', mem_phase1LocalStrictSourceReps_iff.mpr
        ⟨hms.1, Digraph.toSCC_le_iff.mpr ((hseq ▸ hs'u).tail huv |>.trans hvt'), hms.2⟩, hvt'⟩
    have huniq : digraphSourceReps D = {s} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hs, fun s₁ hs₁ ↦ by
        obtain ⟨t, ht, hst, hs₁t⟩ := clopen_eq_univ_of_isWeaklyConnected hW hsK hcl s₁
        have hm₁ := mem_digraphSourceReps_iff.mp hs₁
        have hs₁S : s₁ ∈ phase1LocalStrictSourceReps D t := mem_phase1LocalStrictSourceReps_iff.mpr
          ⟨hm₁.1, Digraph.toSCC_le_iff.mpr hs₁t, hm₁.2⟩
        have htP : t ∈ phase3Targets D s := mem_phase3Targets_iff.mpr ⟨ht, hst⟩
        exact card_le_one.mp (by by_contra hlt; exact hnot ⟨t, htP, Nat.lt_of_not_le hlt⟩)
          s₁ hs₁S s hst⟩
    rw [← card_digraphSourceReps, huniq, card_singleton]
  · intro ha ⟨t, _, hlt⟩
    have hsub := Finset.card_le_card (phase1LocalStrictSourceReps_subset_digraphSourceReps D t)
    rw [card_digraphSourceReps, ha] at hsub; omega

private lemma all_unit_targets_iff_targetSCCCount_eq_one [Fintype V]
    [LinearOrder V] {D : Digraph V} (hW : D.IsWeaklyConnected) {t : V}
    (ht : t ∈ digraphTargetReps D) :
    (∀ s ∈ phase1LocalStrictSourceReps D t, (phase3Targets D s).card ≤ 1) ↔
      D.targetSCCCount = 1 := by
  constructor
  · intro hall
    have hns : ¬ D.IsStronglyConnected := fun hsc ↦ (mem_digraphTargetReps_iff.mp ht).1.2
      ((Digraph.SCC.isIsolated_iff_isStronglyConnected hW (D.toSCC t)).mpr hsc).1
    let K : Set V := {v | ∃ s ∈ digraphSourceReps D,
      s ∈ phase1LocalStrictSourceReps D t ∧ ReflTransGen D.Adj s v}
    have htK : t ∈ K := by
      obtain ⟨s, hs⟩ := exists_phase2Proposals_nonempty hW ht
      exact ⟨s, phase1LocalStrictSourceReps_subset_digraphSourceReps D t hs, hs,
        Digraph.toSCC_le_iff.mp (mem_phase1LocalStrictSourceReps_iff.mp hs).2.1⟩
    have hcl : ∀ ⦃u v : V⦄, D.Adj u v → (u ∈ K ↔ v ∈ K) := by
      intro u v huv; refine ⟨fun ⟨s, hs, hst, hsu⟩ ↦ ⟨s, hs, hst, hsu.tail huv⟩,
        fun ⟨s, hs, hst, hsv⟩ ↦ ?_⟩
      obtain ⟨t', ht', hvt'⟩ := exists_targetRep_reachable hW hns v
      have hms := mem_digraphSourceReps_iff.mp hs
      have ht'P : t' ∈ phase3Targets D s := mem_phase3Targets_iff.mpr
        ⟨ht', mem_phase1LocalStrictSourceReps_iff.mpr
          ⟨hms.1, Digraph.toSCC_le_iff.mpr (hsv.trans hvt'), hms.2⟩⟩
      have htP : t ∈ phase3Targets D s := mem_phase3Targets_iff.mpr ⟨ht, hst⟩
      have hteq : t' = t := card_le_one.mp (hall s hst) t' ht'P t htP
      obtain ⟨s', hs', hs'u⟩ := exists_sourceRep_reachable hW hns u
      have hms' := mem_digraphSourceReps_iff.mp hs'
      exact ⟨s', hs', mem_phase1LocalStrictSourceReps_iff.mpr ⟨hms'.1,
        Digraph.toSCC_le_iff.mpr ((hs'u.tail huv).trans (hteq ▸ hvt')), hms'.2⟩, hs'u⟩
    have huniq : digraphTargetReps D = {t} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨ht, fun t₁ ht₁ ↦ by
        obtain ⟨s, _, hst, hst₁⟩ := clopen_eq_univ_of_isWeaklyConnected hW htK hcl t₁
        have hms := mem_digraphSourceReps_iff.mp
          (phase1LocalStrictSourceReps_subset_digraphSourceReps D t hst)
        have ht₁P : t₁ ∈ phase3Targets D s := mem_phase3Targets_iff.mpr
          ⟨ht₁, mem_phase1LocalStrictSourceReps_iff.mpr
            ⟨hms.1, Digraph.toSCC_le_iff.mpr hst₁, hms.2⟩⟩
        have htP : t ∈ phase3Targets D s := mem_phase3Targets_iff.mpr ⟨ht, hst⟩
        exact card_le_one.mp (hall s hst) t₁ ht₁P t htP⟩
    rw [← card_digraphTargetReps, huniq, card_singleton]
  · intro hb s _
    have hsub : phase3Targets D s ⊆ digraphTargetReps D := fun x hx ↦
      (mem_phase3Targets_iff.mp hx).1
    have hc := (Finset.card_le_card hsub).trans_eq (card_digraphTargetReps D)
    omega

private lemma mem_phase4CandidateTightArcs_isTightArc [Fintype V] [LinearOrder V]
    {D : Digraph V} {t s : V}
    (h : (t, s) ∈ phase4CandidateTightArcs D) : D.IsTightArc t s := by
  rw [mem_phase4CandidateTightArcs_iff] at h
  obtain ⟨ht, hs, hst, hScard, hPcard⟩ := h
  have hms := mem_digraphSourceReps_iff.mp hs
  have hmt := mem_digraphTargetReps_iff.mp ht
  have hnadj : ¬ D.Adj t s := fun hadj ↦ hms.1.2
    ((show D.toSCC s = D.toSCC t from hmt.1.1.mem_carrier_of_adj rfl hadj) ▸ hmt.1.1)
  obtain ⟨s₁, hs₁, s₂, hs₂, hsne⟩ := one_lt_card.mp hScard
  have hex_s : ∃ s' : V, (D.toSCC s').IsStrictSource ∧ D.toSCC s' ≠ D.toSCC s ∧
      ReflTransGen D.Adj s' t := by
    by_cases h1 : s₁ = s
    · rw [mem_phase1LocalStrictSourceReps_iff] at hs₂
      refine ⟨s₂, hs₂.1, fun heq ↦ hsne (h1.trans (hs₂.2.2.trans ?_).symm),
        Digraph.toSCC_le_iff.mp hs₂.2.1⟩
      rw [heq]; exact hms.2.symm
    · rw [mem_phase1LocalStrictSourceReps_iff] at hs₁
      refine ⟨s₁, hs₁.1, fun heq ↦ h1 (hs₁.2.2.trans ?_), Digraph.toSCC_le_iff.mp hs₁.2.1⟩
      rw [heq]; exact hms.2.symm
  obtain ⟨t₁, ht₁, t₂, ht₂, htne⟩ := one_lt_card.mp hPcard
  have hex_t : ∃ t' : V, (D.toSCC t').IsStrictSink ∧ D.toSCC t' ≠ D.toSCC t ∧
      ReflTransGen D.Adj s t' := by
    by_cases h1 : t₁ = t
    · rw [mem_phase3Targets_iff, mem_digraphTargetReps_iff,
        mem_phase1LocalStrictSourceReps_iff] at ht₂
      refine ⟨t₂, ht₂.1.1, fun heq ↦ htne (h1.trans (ht₂.1.2.trans ?_).symm),
        Digraph.toSCC_le_iff.mp ht₂.2.2.1⟩
      rw [heq]; exact hmt.2.symm
    · rw [mem_phase3Targets_iff, mem_digraphTargetReps_iff,
        mem_phase1LocalStrictSourceReps_iff] at ht₁
      refine ⟨t₁, ht₁.1.1, fun heq ↦ h1 (ht₁.1.2.trans ?_), Digraph.toSCC_le_iff.mp ht₁.2.2.1⟩
      rw [heq]; exact hmt.2.symm
  exact ⟨hnadj, hms.1, hmt.1, .inr hex_s, .inr hex_t⟩

private lemma exists_phase4CandidateTightArc [Fintype V] [LinearOrder V]
    {D : Digraph V} (hW : D.IsWeaklyConnected)
    (ha : 1 < D.sourceSCCCount) (hb : 1 < D.targetSCCCount) :
    (phase4CandidateTightArcs D).Nonempty := by
  classical
  by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
  have hnot : ∀ t ∈ digraphTargetReps D, ∀ s ∈ digraphSourceReps D,
      s ∈ phase1LocalStrictSourceReps D t →
      (phase1LocalStrictSourceReps D t).card ≤ 1 ∨ (phase3Targets D s).card ≤ 1 := by
    intro t ht s hs hst; by_contra hboth; push Not at hboth
    have hm : (t, s) ∈ phase4CandidateTightArcs D :=
      mem_phase4CandidateTightArcs_iff.mpr ⟨ht, hs, hst, hboth.1, hboth.2⟩
    rw [hemp] at hm; simp at hm
  have hns : ¬ D.IsStronglyConnected := fun hsc ↦ by
    have h0 := (Digraph.augmentationNumber_eq_zero_iff_isStronglyConnected hW).mpr hsc
    rw [Digraph.augmentationNumber_def] at h0; omega
  by_cases hex_s : ∃ s₀ ∈ digraphSourceReps D, 1 < (phase3Targets D s₀).card
  · obtain ⟨s₀, hs₀, hP0⟩ := hex_s
    obtain ⟨s₁, hs₁, hs₁_ne⟩ : ∃ s₁ ∈ digraphSourceReps D, s₁ ≠ s₀ := by
      obtain ⟨a, haA, b, hbA, hab⟩ := one_lt_card.mp (by rwa [card_digraphSourceReps D])
      by_cases h : a = s₀
      · exact ⟨b, hbA, fun heq ↦ hab (h.trans heq.symm)⟩
      · exact ⟨a, haA, h⟩
    let K : Set V := {v | ∃ t ∈ digraphTargetReps D,
      s₀ ∈ phase1LocalStrictSourceReps D t ∧ ReflTransGen D.Adj v t}
    have hs₀K : s₀ ∈ K := by
      obtain ⟨t, ht, _, _, _⟩ := one_lt_card.mp hP0
      rw [mem_phase3Targets_iff] at ht
      exact ⟨t, ht.1, ht.2,
        Digraph.toSCC_le_iff.mp (mem_phase1LocalStrictSourceReps_iff.mp ht.2).2.1⟩
    have hcl : ∀ ⦃u v : V⦄, D.Adj u v → (u ∈ K ↔ v ∈ K) := by
      intro u v huv; refine ⟨fun ⟨t, ht, hst, hut⟩ ↦ ?_, fun ⟨t, ht, hst, hvt⟩ ↦
        ⟨t, ht, hst, .head huv hvt⟩⟩
      obtain ⟨s, hs, hsu⟩ := exists_sourceRep_reachable hW hns u
      have hms := mem_digraphSourceReps_iff.mp hs
      have hsS : s ∈ phase1LocalStrictSourceReps D t := mem_phase1LocalStrictSourceReps_iff.mpr
        ⟨hms.1, Digraph.toSCC_le_iff.mpr (hsu.trans hut), hms.2⟩
      have hScard : (phase1LocalStrictSourceReps D t).card ≤ 1 :=
        (hnot t ht s₀ hs₀ hst).resolve_right (not_le_of_gt hP0)
      have hseq : s = s₀ := card_le_one.mp hScard s hsS s₀ hst
      obtain ⟨t', ht', hvt'⟩ := exists_targetRep_reachable hW hns v
      have hms₀ := mem_digraphSourceReps_iff.mp hs₀
      exact ⟨t', ht', mem_phase1LocalStrictSourceReps_iff.mpr
        ⟨hms₀.1, Digraph.toSCC_le_iff.mpr ((hseq ▸ hsu).tail huv |>.trans hvt'), hms₀.2⟩, hvt'⟩
    obtain ⟨t, ht, hst, hs₁t⟩ := clopen_eq_univ_of_isWeaklyConnected hW hs₀K hcl s₁
    have hms₁ := mem_digraphSourceReps_iff.mp hs₁
    have hs₁S : s₁ ∈ phase1LocalStrictSourceReps D t := mem_phase1LocalStrictSourceReps_iff.mpr
      ⟨hms₁.1, Digraph.toSCC_le_iff.mpr hs₁t, hms₁.2⟩
    have hScard : (phase1LocalStrictSourceReps D t).card ≤ 1 :=
      (hnot t ht s₀ hs₀ hst).resolve_right (not_le_of_gt hP0)
    exact hs₁_ne (card_le_one.mp hScard s₁ hs₁S s₀ hst)
  · push Not at hex_s
    obtain ⟨t₀, ht₀⟩ : (digraphTargetReps D).Nonempty :=
      card_pos.mp (by rw [card_digraphTargetReps]; omega)
    exact absurd ((all_unit_targets_iff_targetSCCCount_eq_one hW ht₀).mp
      fun s hs ↦ hex_s s (phase1LocalStrictSourceReps_subset_digraphSourceReps D t₀ hs))
      (by omega)

private lemma alpha_eq_one_round_spec [Fintype V] [LinearOrder V]
    {D : Digraph V} (hW : D.IsWeaklyConnected) (hns : ¬ D.IsStronglyConnected)
    (ha : D.sourceSCCCount = 1) :
    let E₁ := repairedRoundEdges D
    E₁ ≠ ∅ ∧ Disjoint (E₁ : Set (V × V)) D.arcSet ∧ (∀ e ∈ E₁, e.1 ≠ e.2) ∧
      (D ⊔ Digraph.ofArcSet (E₁ : Set (V × V))).IsStronglyConnected ∧
      E₁.card = D.augmentationNumber := by
  classical
  obtain ⟨s₀, hs₀⟩ := card_eq_one.mp (by rw [card_digraphSourceReps D, ha])
  have hmem0 : s₀ ∈ digraphSourceReps D := hs₀ ▸ mem_singleton_self s₀
  have hP0 : phase3Targets D s₀ = digraphTargetReps D := by
    ext t; simp only [mem_phase3Targets_iff]
    refine ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, ?_⟩⟩
    obtain ⟨s, hs⟩ := exists_phase2Proposals_nonempty hW ht
    have hseq : s = s₀ := mem_singleton.mp
      (hs₀ ▸ phase1LocalStrictSourceReps_subset_digraphSourceReps D t hs)
    exact hseq ▸ hs
  have hdir3 : (digraphSourceReps D).biUnion (phase3DirectEdges D) =
      (digraphTargetReps D).image fun t ↦ (t, s₀) := by
    rw [hs₀, singleton_biUnion, phase3DirectEdges_def]
    split_ifs with h
    · exact absurd h ((no_shared_target_iff_sourceSCCCount_eq_one hW hmem0).mpr ha)
    · rw [hP0]
  have hne : ((digraphTargetReps D).image fun t ↦ (t, s₀)).Nonempty := by
    have hpos := Digraph.targetSCCCount_pos_of_not_isStronglyConnected hW hns
    rw [← card_digraphTargetReps D] at hpos
    obtain ⟨t, ht⟩ := card_pos.mp hpos
    exact ⟨(t, s₀), mem_image_of_mem _ ht⟩
  have hE₁ : repairedRoundEdges D = (digraphTargetReps D).image fun t ↦ (t, s₀) := by
    have hne3 : (digraphSourceReps D).biUnion (phase3DirectEdges D) ≠ ∅ := by
      rw [hdir3]; exact hne.ne_empty
    rw [repairedRoundEdges]; split_ifs; exact hdir3
  rw [hE₁]
  refine ⟨hne.ne_empty, Set.disjoint_left.mpr fun e he hadj ↦ ?_, fun e he ↦ ?_, ?_, ?_⟩
  · rw [mem_coe, mem_image] at he; obtain ⟨t', ht', rfl⟩ := he
    exact (mem_digraphSourceReps_iff.mp hmem0).1.2
      ((show D.toSCC s₀ = D.toSCC t' from
        (mem_digraphTargetReps_iff.mp ht').1.1.mem_carrier_of_adj rfl hadj) ▸
        (mem_digraphTargetReps_iff.mp ht').1.1)
  · rw [mem_image] at he; obtain ⟨t', ht', rfl⟩ := he; intro h; dsimp only at h
    exact (Finset.disjoint_left.mp (digraphSourceReps_disjoint_targetReps D) hmem0) (h ▸ ht')
  · intro u v
    obtain ⟨t, ht, hut⟩ := exists_targetRep_reachable hW hns u
    obtain ⟨s, hs, hsv⟩ := exists_sourceRep_reachable hW hns v
    have hseq : s = s₀ := mem_singleton.mp (hs₀ ▸ hs)
    have hadj : (D ⊔ Digraph.ofArcSet
        (((digraphTargetReps D).image fun t ↦ (t, s₀) : Finset (V × V)) : Set (V × V))).Adj t s₀ :=
      .inr ((Digraph.ofArcSet_adj _ _ _).mpr (mem_coe.mpr (mem_image_of_mem _ ht)))
    exact ((ReflTransGen.mono le_sup_left _ _ hut).tail hadj).trans
      (ReflTransGen.mono le_sup_left _ _ (hseq ▸ hsv))
  · rw [card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1, card_digraphTargetReps,
      Digraph.augmentationNumber_def, ha]
    have hbpos := Digraph.targetSCCCount_pos_of_not_isStronglyConnected hW hns
    omega

private lemma beta_eq_one_round_spec [Fintype V] [LinearOrder V]
    {D : Digraph V} (hW : D.IsWeaklyConnected) (hns : ¬ D.IsStronglyConnected)
    (ha : 1 < D.sourceSCCCount) (hb : D.targetSCCCount = 1) :
    let E₁ := repairedRoundEdges D
    E₁ ≠ ∅ ∧ Disjoint (E₁ : Set (V × V)) D.arcSet ∧ (∀ e ∈ E₁, e.1 ≠ e.2) ∧
      (D ⊔ Digraph.ofArcSet (E₁ : Set (V × V))).IsStronglyConnected ∧
      E₁.card = D.augmentationNumber := by
  classical
  have hdir3 : (digraphSourceReps D).biUnion (phase3DirectEdges D) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      rcases mem_biUnion.mp he with ⟨s, hs, hse⟩
      rw [phase3DirectEdges_def] at hse
      split_ifs at hse with h
      · exact Finset.notMem_empty _ hse
      · have ha1 := (no_shared_target_iff_sourceSCCCount_eq_one hW hs).mp h; omega
  obtain ⟨t₀, ht₀⟩ := card_eq_one.mp (by rw [card_digraphTargetReps D, hb])
  have hmem0 : t₀ ∈ digraphTargetReps D := ht₀ ▸ mem_singleton_self t₀
  have hS0 : phase1LocalStrictSourceReps D t₀ = digraphSourceReps D := by
    ext s; refine ⟨fun h ↦ phase1LocalStrictSourceReps_subset_digraphSourceReps D t₀ h, fun hs ↦ ?_⟩
    obtain ⟨t, ht, hst⟩ := exists_targetRep_reachable hW hns s
    have hteq : t = t₀ := mem_singleton.mp (ht₀ ▸ ht)
    have hms := mem_digraphSourceReps_iff.mp hs
    exact mem_phase1LocalStrictSourceReps_iff.mpr
      ⟨hms.1, Digraph.toSCC_le_iff.mpr (hteq ▸ hst), hms.2⟩
  have hdir4 : (digraphTargetReps D).biUnion (phase4DirectEdges D) =
      (digraphSourceReps D).image fun s ↦ (t₀, s) := by
    rw [ht₀, singleton_biUnion, phase4DirectEdges]
    split_ifs with h
    · rw [hS0]
    · exact absurd ⟨by rwa [hS0, card_digraphSourceReps],
        (all_unit_targets_iff_targetSCCCount_eq_one hW hmem0).mpr hb⟩ h
  have hne : ((digraphSourceReps D).image fun s ↦ (t₀, s)).Nonempty := by
    have hpos : 0 < (digraphSourceReps D).card := by rw [card_digraphSourceReps D]; omega
    obtain ⟨s, hs⟩ := card_pos.mp hpos
    exact ⟨(t₀, s), mem_image_of_mem _ hs⟩
  have hE₁ : repairedRoundEdges D = (digraphSourceReps D).image fun s ↦ (t₀, s) := by
    have hne4 : (digraphTargetReps D).biUnion (phase4DirectEdges D) ≠ ∅ := by
      rw [hdir4]; exact hne.ne_empty
    rw [repairedRoundEdges]; split_ifs <;> first | exact hdir4 | contradiction
  rw [hE₁]
  refine ⟨hne.ne_empty, Set.disjoint_left.mpr fun e he hadj ↦ ?_, fun e he ↦ ?_, ?_, ?_⟩
  · rw [mem_coe, mem_image] at he; obtain ⟨s', hs', rfl⟩ := he
    exact (mem_digraphSourceReps_iff.mp hs').1.2
      ((show D.toSCC s' = D.toSCC t₀ from
        (mem_digraphTargetReps_iff.mp hmem0).1.1.mem_carrier_of_adj rfl hadj) ▸
        (mem_digraphTargetReps_iff.mp hmem0).1.1)
  · rw [mem_image] at he; obtain ⟨s', hs', rfl⟩ := he; intro h; dsimp only at h
    exact (Finset.disjoint_left.mp (digraphSourceReps_disjoint_targetReps D) hs') (h ▸ hmem0)
  · intro u v
    obtain ⟨t, ht, hut⟩ := exists_targetRep_reachable hW hns u
    obtain ⟨s, hs, hsv⟩ := exists_sourceRep_reachable hW hns v
    have hteq : t = t₀ := mem_singleton.mp (ht₀ ▸ ht)
    have hadj : (D ⊔ Digraph.ofArcSet
        (((digraphSourceReps D).image fun s ↦ (t₀, s) : Finset (V × V)) : Set (V × V))).Adj t₀ s :=
      .inr ((Digraph.ofArcSet_adj _ _ _).mpr (mem_coe.mpr (mem_image_of_mem _ hs)))
    exact ((ReflTransGen.mono le_sup_left _ _ (hteq ▸ hut)).tail hadj).trans
      (ReflTransGen.mono le_sup_left _ _ hsv)
  · rw [card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).2, card_digraphSourceReps,
      Digraph.augmentationNumber_def, hb]; omega

private lemma tight_round_spec [Fintype V] [LinearOrder V]
    {D : Digraph V} (hW : D.IsWeaklyConnected) (hns : ¬ D.IsStronglyConnected)
    (ha : 1 < D.sourceSCCCount) (hb : 1 < D.targetSCCCount) :
    ∃ t s : V, repairedRoundEdges D = {(t, s)} ∧ D.IsTightArc t s := by
  classical
  have hdir3 : (digraphSourceReps D).biUnion (phase3DirectEdges D) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      rcases mem_biUnion.mp he with ⟨s, hs, hse⟩
      rw [phase3DirectEdges_def] at hse
      split_ifs at hse with h
      · exact Finset.notMem_empty _ hse
      · have ha1 := (no_shared_target_iff_sourceSCCCount_eq_one hW hs).mp h; omega
  have hdir4 : (digraphTargetReps D).biUnion (phase4DirectEdges D) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      rcases mem_biUnion.mp he with ⟨t, ht, hte⟩
      rw [phase4DirectEdges] at hte
      split_ifs at hte with h
      · have hb1 := (all_unit_targets_iff_targetSCCCount_eq_one hW ht).mp h.2; omega
      · exact Finset.notMem_empty _ hte
  have hne := exists_phase4CandidateTightArc hW ha hb
  have hm := min'_mem ((phase4CandidateTightArcs D).image toLex) (hne.image toLex)
  rw [mem_image] at hm; obtain ⟨⟨t, s⟩, hmem, heq⟩ := hm
  refine ⟨t, s, ?_, mem_phase4CandidateTightArcs_isTightArc hmem⟩
  rw [repairedRoundEdges]; split_ifs <;> first | (rw [← heq, ofLex_toLex]) | contradiction

private lemma sup_singleton_eq_insertArc {D : Digraph V} (t s : V) :
    D ⊔ Digraph.ofArcSet (({(t, s)} : Finset (V × V)) : Set (V × V)) = D.insertArc t s := by
  ext u v; simp [Digraph.sup_adj, Digraph.ofArcSet_adj, Digraph.insertArc_adj, Prod.mk.injEq]

/-- One round of `repairedRoundEdges` strictly decreases `augmentationNumber`. -/
lemma repairedRoundEdges_aug_lt [Fintype V] [LinearOrder V]
    {D : Digraph V} (hW : D.IsWeaklyConnected) (hns : ¬ D.IsStronglyConnected) :
    (D ⊔ Digraph.ofArcSet (repairedRoundEdges D : Set (V × V))).augmentationNumber <
      D.augmentationNumber := by
  have hpos := Digraph.augmentationNumber_pos_of_not_isStronglyConnected hW hns
  have hapos := Digraph.sourceSCCCount_pos_of_not_isStronglyConnected hW hns
  have hbpos := Digraph.targetSCCCount_pos_of_not_isStronglyConnected hW hns
  rcases Nat.eq_or_lt_of_le hapos with ha1 | hagt
  · obtain ⟨_, _, _, hsc, _⟩ := alpha_eq_one_round_spec hW hns ha1.symm
    have h0 := (Digraph.augmentationNumber_eq_zero_iff_isStronglyConnected
      (hW.mono le_sup_left)).mpr hsc
    rw [h0]; exact hpos
  · rcases Nat.eq_or_lt_of_le hbpos with hb1 | hbgt
    · obtain ⟨_, _, _, hsc, _⟩ := beta_eq_one_round_spec hW hns hagt hb1.symm
      have h0 := (Digraph.augmentationNumber_eq_zero_iff_isStronglyConnected
        (hW.mono le_sup_left)).mpr hsc
      rw [h0]; exact hpos
    · obtain ⟨t, s, hE, ht⟩ := tight_round_spec hW hns hagt hbgt
      rw [hE, sup_singleton_eq_insertArc, ht.augmentationNumber_insertArc hW]
      omega

/-- Joint execution of the repaired distributed protocol returning `(E_out, rounds)`. -/
noncomputable def repairedProtocolState [Fintype V] [LinearOrder V]
    (G : Digraph V) (hW : G.IsWeaklyConnected) : Finset (V × V) × ℕ := by
  classical
  if hsc : G.IsStronglyConnected then exact (∅, 0)
  else
    let E₁ := repairedRoundEdges G
    let G₁ := G ⊔ Digraph.ofArcSet (E₁ : Set (V × V))
    have hdec : G₁.augmentationNumber < G.augmentationNumber :=
      repairedRoundEdges_aug_lt hW hsc
    let res := repairedProtocolState G₁ (hW.mono le_sup_left)
    exact (E₁ ∪ res.1, res.2 + 1)
termination_by G.augmentationNumber

/-- Unfolding of `repairedProtocolState` when `G` is already strongly connected. -/
theorem repairedProtocolState_eq_of_isStronglyConnected [Fintype V] [LinearOrder V]
    {G : Digraph V} (hW : G.IsWeaklyConnected) (hsc : G.IsStronglyConnected) :
    repairedProtocolState G hW = (∅, 0) := by
  classical rw [repairedProtocolState]; split_ifs; rfl

/-- Recursive step unfolding of `repairedProtocolState` when `¬ G.IsStronglyConnected`. -/
theorem repairedProtocolState_eq_of_not_isStronglyConnected [Fintype V] [LinearOrder V]
    {G : Digraph V} (hW : G.IsWeaklyConnected) (hsc : ¬ G.IsStronglyConnected) :
    repairedProtocolState G hW =
      let E₁ := repairedRoundEdges G
      let res := repairedProtocolState (G ⊔ Digraph.ofArcSet (E₁ : Set (V × V)))
        (hW.mono le_sup_left)
      (E₁ ∪ res.1, res.2 + 1) := by
  classical rw [repairedProtocolState]; split_ifs; rfl

/-- Accumulated augmenting edge set produced by the repaired distributed protocol. -/
noncomputable def repairedProtocolEdges [Fintype V] [LinearOrder V]
    (G : Digraph V) (hW : G.IsWeaklyConnected) : Finset (V × V) :=
  (repairedProtocolState G hW).1

/-- Definitional unfolding of `repairedProtocolEdges`. -/
lemma repairedProtocolEdges_def [Fintype V] [LinearOrder V]
    (G : Digraph V) (hW : G.IsWeaklyConnected) :
    repairedProtocolEdges G hW = (repairedProtocolState G hW).1 := rfl

/-- Number of synchronous rounds executed by the repaired distributed protocol. -/
noncomputable def repairedProtocolRounds [Fintype V] [LinearOrder V]
    (G : Digraph V) (hW : G.IsWeaklyConnected) : ℕ :=
  (repairedProtocolState G hW).2

/-- Definitional unfolding of `repairedProtocolRounds`. -/
lemma repairedProtocolRounds_def [Fintype V] [LinearOrder V]
    (G : Digraph V) (hW : G.IsWeaklyConnected) :
    repairedProtocolRounds G hW = (repairedProtocolState G hW).2 := rfl

private lemma repairedProtocolState_spec : ∀ n : ℕ, ∀ {V : Type*} [Fintype V]
    [LinearOrder V] (G : Digraph V) (hW : G.IsWeaklyConnected), G.augmentationNumber = n →
    let res := repairedProtocolState G hW
    Disjoint (res.1 : Set (V × V)) G.arcSet ∧ (∀ e ∈ res.1, e.1 ≠ e.2) ∧
      G.IsAugmentingArcSet (res.1 : Set (V × V)) ∧
      res.1.card = G.augmentationNumber ∧
      res.2 ≤ min G.sourceSCCCount G.targetSCCCount := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro V _ _ G hW hn
  classical
  by_cases hsc : G.IsStronglyConnected
  · have h0 := (Digraph.augmentationNumber_eq_zero_iff_isStronglyConnected hW).mpr hsc
    rw [repairedProtocolState_eq_of_isStronglyConnected hW hsc]; dsimp only
    exact ⟨by simp, fun _ h' ↦ (Finset.notMem_empty _ h').elim,
      fun u v ↦ ReflTransGen.mono le_sup_left _ _ (hsc u v), by simp [h0], Nat.zero_le _⟩
  · have hpos := Digraph.augmentationNumber_pos_of_not_isStronglyConnected hW hsc
    have hapos := Digraph.sourceSCCCount_pos_of_not_isStronglyConnected hW hsc
    have hbpos := Digraph.targetSCCCount_pos_of_not_isStronglyConnected hW hsc
    let E₁ := repairedRoundEdges G
    let G₁ := G ⊔ Digraph.ofArcSet (E₁ : Set (V × V))
    have hW₁ : G₁.IsWeaklyConnected := hW.mono le_sup_left
    have hlt := repairedRoundEdges_aug_lt hW hsc
    obtain ⟨hdisj₂, hne₂, haug₂, hcard₂, hrounds₂⟩ :=
      ih G₁.augmentationNumber (hn ▸ hlt) G₁ hW₁ rfl
    have hunfold : repairedProtocolState G hW = (E₁ ∪ (repairedProtocolState G₁ hW₁).1,
        (repairedProtocolState G₁ hW₁).2 + 1) :=
      repairedProtocolState_eq_of_not_isStronglyConnected hW hsc
    rw [hunfold]; dsimp only
    have hsup_assoc : G ⊔ Digraph.ofArcSet ((E₁ ∪ (repairedProtocolState G₁ hW₁).1 :
        Finset (V × V)) : Set (V × V)) =
        G₁ ⊔ Digraph.ofArcSet ((repairedProtocolState G₁ hW₁).1 : Set (V × V)) := by
      ext u v; simp only [G₁, Digraph.sup_adj, Digraph.ofArcSet_adj, mem_coe, mem_union]; tauto
    rcases Nat.eq_or_lt_of_le hapos with ha1 | hagt
    · obtain ⟨_, hdisj₁, hne₁, hsc₁, hcard₁⟩ := alpha_eq_one_round_spec hW hsc ha1.symm
      have h0₁ := (Digraph.augmentationNumber_eq_zero_iff_isStronglyConnected hW₁).mpr hsc₁
      have he₂ : (repairedProtocolState G₁ hW₁).1 = ∅ := card_eq_zero.mp (hcard₂.trans h0₁)
      have hr₂ : (repairedProtocolState G₁ hW₁).2 = 0 := by
        rw [Digraph.augmentationNumber_def] at h0₁; omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [he₂, union_empty]; exact hdisj₁
      · rw [he₂, union_empty]; exact hne₁
      · intro u v; rw [hsup_assoc, he₂]
        exact ReflTransGen.mono le_sup_left _ _ (hsc₁ u v)
      · rw [he₂, union_empty]; exact hcard₁
      · rw [hr₂]; exact le_min hapos hbpos
    · rcases Nat.eq_or_lt_of_le hbpos with hb1 | hbgt
      · obtain ⟨_, hdisj₁, hne₁, hsc₁, hcard₁⟩ := beta_eq_one_round_spec hW hsc hagt hb1.symm
        have h0₁ := (Digraph.augmentationNumber_eq_zero_iff_isStronglyConnected hW₁).mpr hsc₁
        have he₂ : (repairedProtocolState G₁ hW₁).1 = ∅ := card_eq_zero.mp (hcard₂.trans h0₁)
        have hr₂ : (repairedProtocolState G₁ hW₁).2 = 0 := by
          rw [Digraph.augmentationNumber_def] at h0₁; omega
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [he₂, union_empty]; exact hdisj₁
        · rw [he₂, union_empty]; exact hne₁
        · intro u v; rw [hsup_assoc, he₂]
          exact ReflTransGen.mono le_sup_left _ _ (hsc₁ u v)
        · rw [he₂, union_empty]; exact hcard₁
        · rw [hr₂]; exact le_min hapos hbpos
      · obtain ⟨t, s, hE, ht⟩ := tight_round_spec hW hsc hagt hbgt
        have hE₁ : E₁ = {(t, s)} := hE
        have hG₁_eq : G₁ = G.insertArc t s := by
          dsimp [G₁]; rw [hE₁, sup_singleton_eq_insertArc]
        have haug_sub : G₁.augmentationNumber = G.augmentationNumber - 1 := by
          rw [hG₁_eq, ht.augmentationNumber_insertArc hW]
        have ha_sub : G₁.sourceSCCCount = G.sourceSCCCount - 1 := by
          rw [hG₁_eq, ht.sourceSCCCount_insertArc_of_one_lt hW hagt]
        have hb_sub : G₁.targetSCCCount = G.targetSCCCount - 1 := by
          rw [hG₁_eq, ht.targetSCCCount_insertArc_of_one_lt hW hbgt]
        have hts_not : (t, s) ∉ (repairedProtocolState G₁ hW₁).1 := fun hmem ↦
          Set.disjoint_left.mp hdisj₂ (mem_coe.mpr hmem) (by
            rw [hG₁_eq]; exact Or.inr ⟨rfl, rfl⟩)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hE₁, coe_union, coe_singleton, Set.disjoint_union_left, Set.disjoint_singleton_left]
          exact ⟨ht.1, Set.disjoint_of_subset_right (fun e he ↦ Or.inl he) hdisj₂⟩
        · intro e he; rw [hE₁, mem_union, mem_singleton] at he
          rcases he with rfl | he; exacts [ht.ne, hne₂ e he]
        · intro u v; rw [hsup_assoc]; exact haug₂ u v
        · rw [hE₁, singleton_union, card_insert_of_notMem hts_not, hcard₂, haug_sub]; omega
        · rw [ha_sub, hb_sub] at hrounds₂; omega

/-- **Repaired protocol soundness**: for every finite weakly connected digraph `G` over
linearly ordered vertices, `repairedProtocolEdges G hW` is a disjoint, loopless MCDAP solution of
cardinality `G.augmentationNumber`. -/
theorem th_sound [Fintype V] [LinearOrder V] (G : Digraph V)
    (hW : G.IsWeaklyConnected) :
    Disjoint (repairedProtocolEdges G hW : Set (V × V)) G.arcSet ∧
      (∀ e ∈ repairedProtocolEdges G hW, e.1 ≠ e.2) ∧
      isMCDAPSolution G (repairedProtocolEdges G hW) ∧
      (repairedProtocolEdges G hW).card = G.augmentationNumber := by
  obtain ⟨hdisj, hne, haug, hcard, _⟩ := repairedProtocolState_spec G.augmentationNumber G hW rfl
  exact ⟨hdisj, hne, (Digraph.isMinAugmentation_iff_card_eq_augmentationNumber hW _).mpr
    ⟨haug, hcard⟩, hcard⟩

/-- Round-count bound for the repaired distributed protocol: at most `min α β` rounds. -/
theorem repairedProtocol_rounds_le [Fintype V] [LinearOrder V]
    (G : Digraph V) (hW : G.IsWeaklyConnected) :
    repairedProtocolRounds G hW ≤ min G.sourceSCCCount G.targetSCCCount :=
  (repairedProtocolState_spec G.augmentationNumber G hW rfl).2.2.2.2

/-- Single-round termination when `¬ G.IsStronglyConnected` and `α = 1 ∨ β = 1`. -/
theorem repairedProtocolRounds_eq_one_of [Fintype V] [LinearOrder V]
    (G : Digraph V) (hW : G.IsWeaklyConnected)
    (hns : ¬ G.IsStronglyConnected) (h1 : G.sourceSCCCount = 1 ∨ G.targetSCCCount = 1) :
    repairedProtocolRounds G hW = 1 := by
  have hle := repairedProtocol_rounds_le G hW
  have hr : repairedProtocolRounds G hW ≠ 0 := fun h0 ↦ by
    rw [repairedProtocolRounds, repairedProtocolState_eq_of_not_isStronglyConnected hW hns] at h0
    simp at h0
  rcases h1 with h | h <;> rw [h] at hle <;> omega

/-- Benchmark verification on `runningNetwork`: `repairedProtocolEdges` computes a valid MCDAP
solution of cardinality `2` in at most `2` rounds. -/
theorem runningNetwork_repaired_sound :
    isMCDAPSolution runningNetwork.graph
        (repairedProtocolEdges runningNetwork.graph runningNetwork.weaklyConnected) ∧
      (repairedProtocolEdges runningNetwork.graph runningNetwork.weaklyConnected).card =
        runningNetwork.graph.augmentationNumber ∧
      repairedProtocolRounds runningNetwork.graph runningNetwork.weaklyConnected ≤ 2 := by
  have hsol := th_sound runningNetwork.graph runningNetwork.weaklyConnected
  have hle := repairedProtocol_rounds_le runningNetwork.graph runningNetwork.weaklyConnected
  have hm := runningNetwork_mcdap_solution.2
  change runningGraph.augmentationNumber = 2 at hm
  have hb : min runningNetwork.graph.sourceSCCCount runningNetwork.graph.targetSCCCount ≤ 2 := by
    have hdef := Digraph.augmentationNumber_def runningNetwork.graph
    change runningGraph.augmentationNumber =
      max runningNetwork.graph.sourceSCCCount runningNetwork.graph.targetSCCCount at hdef
    rw [hm] at hdef
    omega
  exact ⟨hsol.2.2.1, hsol.2.2.2, hle.trans hb⟩

end RepairedDistributedProtocol

section ComplexityAnalysis
variable {V : Type*}

/-- Total Phase 1 message-set increments received by agent `u` across propagation steps
`0 ≤ k < |V|`. -/
noncomputable def phase1PropagationWork [Fintype V] (G : Digraph V) (u : V) : ℕ := by
  classical
  exact ∑ k ∈ Finset.range (Fintype.card V), ∑ v ∈ inNeighborsFinset G u,
    (phase1Propagate G (k + 1) v \ phase1Propagate G k v).card

/-- Definitional unfolding of `phase1PropagationWork`. -/
lemma phase1PropagationWork_def [Fintype V] (G : Digraph V) (u : V) :
    phase1PropagationWork G u = by
      classical
      exact ∑ k ∈ Finset.range (Fintype.card V), ∑ v ∈ inNeighborsFinset G u,
        (phase1Propagate G (k + 1) v \ phase1Propagate G k v).card := rfl

private lemma sum_phase1Propagate_sdiff [Fintype V] (G : Digraph V) (n : ℕ) (v : V) :
    (by
      classical
      exact ∑ k ∈ Finset.range n, (phase1Propagate G (k + 1) v \ phase1Propagate G k v).card) =
      (phase1Propagate G n v).card := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_comm, Finset.card_sdiff_add_card_eq_card
      (phase1Propagate_monotone G (Nat.le_succ n) v)]

/-- Exact closed form for `phase1PropagationWork` after Phase 1 stabilization. -/
theorem phase1PropagationWork_eq_sum [Fintype V] (G : Digraph V) (u : V) :
    phase1PropagationWork G u =
      ∑ v ∈ inNeighborsFinset G u, (phase1Propagate G (Fintype.card V) v).card := by
  classical
  rw [phase1PropagationWork_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ sum_phase1Propagate_sdiff G (Fintype.card V) v

private lemma card_phase1Propagate_le_card_add_arcCount [Fintype V]
    (G : Digraph V) (u : V) :
    (phase1Propagate G (Fintype.card V) u).card ≤ Fintype.card V + G.arcCount := by
  classical
  let S := phase1Propagate G (Fintype.card V) u
  let S₁ := S.filter fun e : V × V ↦ e.1 = e.2
  let S₂ := S.filter fun e : V × V ↦ e.1 ≠ e.2
  have hsplit : (phase1Propagate G (Fintype.card V) u).card = S₁.card + S₂.card :=
    (Finset.card_filter_add_card_filter_not (s := S) fun e : V × V ↦ e.1 = e.2).symm
  have h1 : S₁.card ≤ Fintype.card V := by
    rw [← Finset.card_univ (α := V)]
    refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ mem_univ _)
      fun a ha b hb hab ↦ ?_
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    exact Prod.ext hab (ha'.symm.trans (hab.trans hb'))
  have h2 : S₂.card ≤ G.arcCount := by
    rw [G.arcCount_eq_card_filter]
    refine Finset.card_le_card fun e he ↦ ?_
    rcases mem_filter.mp he with ⟨heS, hne⟩
    have hconv := (phase1Propagate_converges G le_rfl u e.1 e.2).mp heS
    exact mem_filter.mpr ⟨mem_univ _, hconv.1.resolve_left hne⟩
  omega

private lemma card_phase1Propagate_le_two_mul_arcCount [Fintype V] {G : Digraph V}
    {u v : V} (hv : v ∈ inNeighborsFinset G u) :
    (phase1Propagate G (Fintype.card V) v).card ≤ 2 * G.arcCount := by
  classical
  have hvu : G.Adj v u := mem_inNeighborsFinset_iff.mp hv
  let S := phase1Propagate G (Fintype.card V) v
  let S₁ := S.filter fun e : V × V ↦ e.1 = e.2
  let S₂ := S.filter fun e : V × V ↦ e.1 ≠ e.2
  have hsplit : (phase1Propagate G (Fintype.card V) v).card = S₁.card + S₂.card :=
    (Finset.card_filter_add_card_filter_not (s := S) fun e : V × V ↦ e.1 = e.2).symm
  have hreach : ∀ a : V, ReflTransGen G.Adj a v → ∃ w : V, G.Adj a w := fun a hav ↦ by
    rcases ReflTransGen.cases_head hav with rfl | ⟨w, haw, _⟩
    exacts [⟨u, hvu⟩, ⟨w, haw⟩]
  have h1 : S₁.card ≤ G.arcCount := by
    rw [G.arcCount_eq_card_filter]
    let f : V × V → V × V := fun e ↦
      if h : ∃ w : V, G.Adj e.1 w then (e.1, Classical.choose h) else e
    refine Finset.card_le_card_of_injOn f (fun e he ↦ ?_) fun a ha b hb hab ↦ ?_
    · rcases mem_filter.mp he with ⟨heS, _⟩
      have hconv := (phase1Propagate_converges G le_rfl v e.1 e.2).mp heS
      have hex := hreach e.1 hconv.2
      simp only [f, dite_eq_left_of_eq_true (eq_true hex), mem_coe, mem_filter, mem_univ,
        true_and]
      exact Classical.choose_spec hex
    · have haS := (mem_filter.mp ha).1
      have haeq := (mem_filter.mp ha).2
      have hbS := (mem_filter.mp hb).1
      have hbeq := (mem_filter.mp hb).2
      have hexA := hreach a.1 ((phase1Propagate_converges G le_rfl v a.1 a.2).mp haS).2
      have hexB := hreach b.1 ((phase1Propagate_converges G le_rfl v b.1 b.2).mp hbS).2
      simp only [f, dite_eq_left_of_eq_true (eq_true hexA), dite_eq_left_of_eq_true (eq_true hexB),
        Prod.mk.injEq] at hab
      exact Prod.ext hab.1 (haeq.symm.trans (hab.1.trans hbeq))
  have h2 : S₂.card ≤ G.arcCount := by
    rw [G.arcCount_eq_card_filter]
    refine Finset.card_le_card fun e he ↦ ?_
    rcases mem_filter.mp he with ⟨heS, hne⟩
    have hconv := (phase1Propagate_converges G le_rfl v e.1 e.2).mp heS
    exact mem_filter.mpr ⟨mem_univ _, hconv.1.resolve_left hne⟩
  omega

/-- Per-agent operation count for Phase 1 at `u`: cumulative message increments received from
in-neighbors, Tarjan SCC scan on `phase1LocalGraph G u`, and local cut scan over
`phase1Propagate G (Fintype.card V) u`. -/
noncomputable def phase1Work [Fintype V] (G : Digraph V) (u : V) : ℕ :=
  phase1PropagationWork G u + (Fintype.card V + (phase1LocalGraph G u).arcCount) +
    (phase1Propagate G (Fintype.card V) u).card

/-- Definitional unfolding of `phase1Work`. -/
lemma phase1Work_def [Fintype V] (G : Digraph V) (u : V) :
    phase1Work G u =
      phase1PropagationWork G u + (Fintype.card V + (phase1LocalGraph G u).arcCount) +
        (phase1Propagate G (Fintype.card V) u).card := rfl

/-- Per-agent operation count for Phase 2 at `u`: reachable strict-source representatives
proposed to when `u` is a strict-sink representative. -/
noncomputable def phase2Work [Fintype V] [LinearOrder V] (G : Digraph V) (u : V) : ℕ :=
  if u ∈ digraphTargetReps G then (phase2Proposals G u).card else 0

/-- Definitional unfolding of `phase2Work`. -/
lemma phase2Work_def [Fintype V] [LinearOrder V] (G : Digraph V) (u : V) :
    phase2Work G u =
      if u ∈ digraphTargetReps G then (phase2Proposals G u).card else 0 := rfl

/-- Per-agent operation count for Phase 3 at `u`: reachable strict-sink representatives scanned
when `u` is a strict-source representative. -/
noncomputable def phase3Work [Fintype V] [LinearOrder V] (G : Digraph V) (u : V) : ℕ :=
  if u ∈ digraphSourceReps G then (phase3Targets G u).card else 0

/-- Definitional unfolding of `phase3Work`. -/
lemma phase3Work_def [Fintype V] [LinearOrder V] (G : Digraph V) (u : V) :
    phase3Work G u =
      if u ∈ digraphSourceReps G then (phase3Targets G u).card else 0 := rfl

/-- Per-agent operation count for Phase 4 at `u`: candidate strict-source representatives
inspected when `u` is a strict-sink representative. -/
noncomputable def phase4Work [Fintype V] [LinearOrder V] (G : Digraph V) (u : V) : ℕ :=
  if u ∈ digraphTargetReps G then (phase1LocalStrictSourceReps G u).card else 0

/-- Definitional unfolding of `phase4Work`. -/
lemma phase4Work_def [Fintype V] [LinearOrder V] (G : Digraph V) (u : V) :
    phase4Work G u =
      if u ∈ digraphTargetReps G then (phase1LocalStrictSourceReps G u).card else 0 := rfl

/-- Per-agent operation count for one full round of Phases 1–4. -/
noncomputable def roundWork [Fintype V] [LinearOrder V] (G : Digraph V) (u : V) : ℕ :=
  phase1Work G u + phase2Work G u + phase3Work G u + phase4Work G u

/-- Definitional unfolding of `roundWork`. -/
lemma roundWork_def [Fintype V] [LinearOrder V] (G : Digraph V) (u : V) :
    roundWork G u = phase1Work G u + phase2Work G u + phase3Work G u + phase4Work G u := rfl

/-- Cumulative per-agent operation count across all rounds of the repaired protocol, accumulating
`roundWork` over the evolving augmented digraphs. -/
noncomputable def totalProtocolWork [Fintype V] [LinearOrder V] (G : Digraph V)
    (hW : G.IsWeaklyConnected) (u : V) : ℕ := by
  classical
  if hsc : G.IsStronglyConnected then exact 0
  else
    let E₁ := repairedRoundEdges G
    let G₁ := G ⊔ Digraph.ofArcSet (E₁ : Set (V × V))
    have hdec : G₁.augmentationNumber < G.augmentationNumber :=
      repairedRoundEdges_aug_lt hW hsc
    exact roundWork G u + totalProtocolWork G₁ (hW.mono le_sup_left) u
termination_by G.augmentationNumber

/-- Zero cumulative work when `G` is already strongly connected. -/
theorem totalProtocolWork_eq_zero_of_isStronglyConnected [Fintype V] [LinearOrder V]
    {G : Digraph V} (hW : G.IsWeaklyConnected) (hsc : G.IsStronglyConnected) (u : V) :
    totalProtocolWork G hW u = 0 := by
  classical rw [totalProtocolWork]; split_ifs; rfl

/-- Recursive step unfolding of `totalProtocolWork` when `¬ G.IsStronglyConnected`. -/
theorem totalProtocolWork_eq_of_not_isStronglyConnected [Fintype V] [LinearOrder V]
    {G : Digraph V} (hW : G.IsWeaklyConnected) (hsc : ¬ G.IsStronglyConnected) (u : V) :
    totalProtocolWork G hW u = roundWork G u +
      totalProtocolWork (G ⊔ Digraph.ofArcSet (repairedRoundEdges G : Set (V × V)))
        (hW.mono le_sup_left) u := by
  classical rw [totalProtocolWork]; split_ifs; rfl

private lemma phase1PropagationWork_le [Fintype V] (G : Digraph V) (u : V) :
    phase1PropagationWork G u ≤ 2 * ((inNeighborsFinset G u).card * G.arcCount) := by
  rw [phase1PropagationWork_eq_sum]
  calc
    ∑ v ∈ inNeighborsFinset G u, (phase1Propagate G (Fintype.card V) v).card
        ≤ ∑ _ ∈ inNeighborsFinset G u, (2 * G.arcCount) :=
          Finset.sum_le_sum fun v hv ↦ card_phase1Propagate_le_two_mul_arcCount hv
    _ = 2 * ((inNeighborsFinset G u).card * G.arcCount) := by
          rw [Finset.sum_const, smul_eq_mul]; ring

/-- Worst-case Phase 1 operation count at `u`: bounded by
`4 * max (|N_u^-| |E|) (|V| + |E|)`. -/
theorem prop_alg1_complexity [Fintype V] (G : Digraph V) (u : V) :
    phase1Work G u ≤ 4 * max ((inNeighborsFinset G u).card * G.arcCount)
      (Fintype.card V + G.arcCount) := by
  have hprop := phase1PropagationWork_le G u
  have hloc : (phase1LocalGraph G u).arcCount ≤ G.arcCount :=
    Digraph.arcCount_mono (phase1LocalGraph_le G u)
  have hscan := card_phase1Propagate_le_card_add_arcCount G u
  have h1 := le_max_left ((inNeighborsFinset G u).card * G.arcCount) (Fintype.card V + G.arcCount)
  have h2 := le_max_right ((inNeighborsFinset G u).card * G.arcCount) (Fintype.card V + G.arcCount)
  rw [phase1Work_def]; omega

/-- Phase 2 operation count at agent `u` is bounded by `α` and `|V|`. -/
theorem prop_alg2_complexity [Fintype V] [LinearOrder V] (G : Digraph V) (u : V) :
    phase2Work G u ≤ G.sourceSCCCount ∧ phase2Work G u ≤ Fintype.card V := by
  rw [phase2Work_def, phase2Proposals_def]
  have hsub := Finset.card_le_card (phase1LocalStrictSourceReps_subset_digraphSourceReps G u)
  rw [card_digraphSourceReps] at hsub
  have hu := card_le_univ (phase1LocalStrictSourceReps G u)
  split_ifs
  exacts [⟨hsub, hu⟩, ⟨Nat.zero_le _, Nat.zero_le _⟩]

/-- Phase 3 operation count at agent `u` is bounded by `β` and `|V|`. -/
theorem prop_alg3_complexity [Fintype V] [LinearOrder V] (G : Digraph V) (u : V) :
    phase3Work G u ≤ G.targetSCCCount ∧ phase3Work G u ≤ Fintype.card V := by
  rw [phase3Work_def]
  have hsub : phase3Targets G u ⊆ digraphTargetReps G := fun _ ht ↦
    (mem_phase3Targets_iff.mp ht).1
  have hle := Finset.card_le_card hsub
  rw [card_digraphTargetReps] at hle
  have hu := card_le_univ (phase3Targets G u)
  split_ifs
  exacts [⟨hle, hu⟩, ⟨Nat.zero_le _, Nat.zero_le _⟩]

/-- Phase 4 operation count at agent `u` is bounded by `α` and `|V|`. -/
theorem prop_alg4_complexity [Fintype V] [LinearOrder V] (G : Digraph V) (u : V) :
    phase4Work G u ≤ G.sourceSCCCount ∧ phase4Work G u ≤ Fintype.card V := by
  simpa [phase4Work_def, phase2Work_def, phase2Proposals_def] using prop_alg2_complexity G u

private lemma card_le_arcCount_add_one [Fintype V] {G : Digraph V} (hW : G.IsWeaklyConnected) :
    Fintype.card V ≤ G.arcCount + 1 := by
  classical
  have : Nonempty V := hW.nonempty
  let H := G.toSimpleGraphInclusive
  let S : Set (SimpleGraph V) := {T | T ≤ H ∧ T.IsAcyclic}
  have hS_ne : S.Nonempty := ⟨⊥, bot_le, SimpleGraph.isAcyclic_bot⟩
  obtain ⟨T, hTmem, hTmax⟩ := Set.Finite.exists_maximal (S.toFinite) hS_ne
  have hConn : H.Connected := ⟨hW.preconnected⟩
  have hTtree : T.IsTree := (hConn.maximal_le_isAcyclic_iff_isTree hTmem.1).mp
    ⟨hTmem, fun G' hG' hle ↦ hTmax hG' hle⟩
  have hcardT : T.edgeFinset.card + 1 = Fintype.card V := hTtree.card_edgeFinset
  have hsub : T.edgeFinset ⊆ H.edgeFinset := by
    intro e he; rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hTmem.1 he
  have hTH : T.edgeFinset.card ≤ H.edgeFinset.card := card_le_card hsub
  have hH_le : H.edgeFinset.card ≤ G.arcCount := by
    rw [G.arcCount_eq_card_filter]
    refine Finset.card_le_card_of_surjOn (fun e : V × V ↦ s(e.1, e.2)) fun e he ↦ ?_
    rw [mem_coe, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with | _ a b =>
    rcases he with ⟨hne, hadj | hadj⟩
    · exact ⟨(a, b), mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hadj⟩), rfl⟩
    · exact ⟨(b, a), mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hadj⟩), Sym2.eq_swap⟩
  omega

private lemma not_sc_card_le_two_mul_arcCount [Fintype V] [LinearOrder V] {G : Digraph V}
    (hW : G.IsWeaklyConnected) (hsc : ¬ G.IsStronglyConnected) :
    2 ≤ Fintype.card V ∧ 1 ≤ G.arcCount ∧ Fintype.card V ≤ G.arcCount + 1 := by
  have ha_pos := Digraph.sourceSCCCount_pos_of_not_isStronglyConnected hW hsc
  have hb_pos := Digraph.targetSCCCount_pos_of_not_isStronglyConnected hW hsc
  obtain ⟨s, hs⟩ := card_pos.mp (by rw [card_digraphSourceReps G]; exact ha_pos)
  obtain ⟨t, ht⟩ := card_pos.mp (by rw [card_digraphTargetReps G]; exact hb_pos)
  have hne : s ≠ t := fun h ↦ Finset.disjoint_left.mp
    (digraphSourceReps_disjoint_targetReps G) hs (h ▸ ht)
  have hV2 : 2 ≤ Fintype.card V := by
    have : ({s, t} : Finset V).card = 2 := card_pair hne
    exact this ▸ card_le_univ _
  have hV_le : Fintype.card V ≤ G.arcCount + 1 := card_le_arcCount_add_one hW
  exact ⟨hV2, by omega, hV_le⟩

private lemma roundWork_le_eight_mul [Fintype V] [LinearOrder V] {G : Digraph V}
    (hW : G.IsWeaklyConnected) (hsc : ¬ G.IsStronglyConnected) (u : V) :
    roundWork G u ≤ 8 * (Fintype.card V * G.arcCount) := by
  obtain ⟨hV2, hE_pos, _⟩ := not_sc_card_le_two_mul_arcCount hW hsc
  have hV_le_mul : Fintype.card V ≤ Fintype.card V * G.arcCount :=
    Nat.le_mul_of_pos_right _ hE_pos
  have h2E : 2 * G.arcCount ≤ Fintype.card V * G.arcCount := Nat.mul_le_mul_right _ hV2
  have hprop : phase1PropagationWork G u ≤ 2 * (Fintype.card V * G.arcCount) :=
    (phase1PropagationWork_le G u).trans
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (card_le_univ _)))
  have hloc : (phase1LocalGraph G u).arcCount ≤ G.arcCount :=
    Digraph.arcCount_mono (phase1LocalGraph_le G u)
  have hscan := card_phase1Propagate_le_card_add_arcCount G u
  have hp2 := (prop_alg2_complexity G u).2
  have hp3 := (prop_alg3_complexity G u).2
  have hp4 := (prop_alg4_complexity G u).2
  rw [roundWork_def, phase1Work_def]
  omega

private lemma arcCount_insertArc_le [Fintype V] (G : Digraph V) (t s : V) :
    (G.insertArc t s).arcCount ≤ G.arcCount + 1 := by
  classical
  rw [Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter]
  refine (Finset.card_le_card (t := insert (t, s)
      ((Finset.univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2)) fun p hp ↦ ?_).trans
    (Finset.card_insert_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_insert, Digraph.insertArc_adj] at hp ⊢
  rcases hp with h | ⟨rfl, rfl⟩
  exacts [.inr h, .inl rfl]

private lemma totalProtocolWork_aux : ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [LinearOrder V]
    (G : Digraph V) (hW : G.IsWeaklyConnected) (u : V), G.augmentationNumber = n →
    totalProtocolWork G hW u ≤
      8 * (Fintype.card V * (G.arcCount + G.augmentationNumber) *
        min G.sourceSCCCount G.targetSCCCount) := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro V _ _ G hW u hn
  by_cases hsc : G.IsStronglyConnected
  · rw [totalProtocolWork_eq_zero_of_isStronglyConnected hW hsc]; exact Nat.zero_le _
  · have hpos := Digraph.augmentationNumber_pos_of_not_isStronglyConnected hW hsc
    have hapos := Digraph.sourceSCCCount_pos_of_not_isStronglyConnected hW hsc
    have hbpos := Digraph.targetSCCCount_pos_of_not_isStronglyConnected hW hsc
    let E₁ := repairedRoundEdges G
    let G₁ := G ⊔ Digraph.ofArcSet (E₁ : Set (V × V))
    have hW₁ : G₁.IsWeaklyConnected := hW.mono le_sup_left
    have hround := roundWork_le_eight_mul hW hsc u
    rw [totalProtocolWork_eq_of_not_isStronglyConnected hW hsc]
    have hM_ge : Fintype.card V * G.arcCount ≤
        Fintype.card V * (G.arcCount + G.augmentationNumber) :=
      Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    rcases Nat.eq_or_lt_of_le hapos with ha1 | hagt
    · obtain ⟨_, _, _, hsc₁, _⟩ := alpha_eq_one_round_spec hW hsc ha1.symm
      rw [totalProtocolWork_eq_zero_of_isStronglyConnected hW₁ hsc₁, add_zero]
      have hmin : min G.sourceSCCCount G.targetSCCCount = 1 := by omega
      rw [hmin, mul_one]
      exact hround.trans (Nat.mul_le_mul_left 8 hM_ge)
    · rcases Nat.eq_or_lt_of_le hbpos with hb1 | hbgt
      · obtain ⟨_, _, _, hsc₁, _⟩ := beta_eq_one_round_spec hW hsc hagt hb1.symm
        rw [totalProtocolWork_eq_zero_of_isStronglyConnected hW₁ hsc₁, add_zero]
        have hmin : min G.sourceSCCCount G.targetSCCCount = 1 := by omega
        rw [hmin, mul_one]
        exact hround.trans (Nat.mul_le_mul_left 8 hM_ge)
      · obtain ⟨t, s, hE, ht⟩ := tight_round_spec hW hsc hagt hbgt
        have hG₁_eq : G₁ = G.insertArc t s := by
          dsimp [G₁, E₁]; rw [hE, sup_singleton_eq_insertArc]
        have harc₁ : G₁.arcCount ≤ G.arcCount + 1 := by
          rw [hG₁_eq]; exact arcCount_insertArc_le G t s
        have haug₁ : G₁.augmentationNumber = G.augmentationNumber - 1 := by
          rw [hG₁_eq, ht.augmentationNumber_insertArc hW]
        have ha₁ : G₁.sourceSCCCount = G.sourceSCCCount - 1 := by
          rw [hG₁_eq, ht.sourceSCCCount_insertArc_of_one_lt hW hagt]
        have hb₁ : G₁.targetSCCCount = G.targetSCCCount - 1 := by
          rw [hG₁_eq, ht.targetSCCCount_insertArc_of_one_lt hW hbgt]
        have hlt : G₁.augmentationNumber < n := by rw [← hn, haug₁]; omega
        have hih := ih G₁.augmentationNumber hlt G₁ hW₁ u rfl
        have hsum₁ : G₁.arcCount + G₁.augmentationNumber ≤
            G.arcCount + G.augmentationNumber := by omega
        have hmin₁ : min G₁.sourceSCCCount G₁.targetSCCCount =
            min G.sourceSCCCount G.targetSCCCount - 1 := by omega
        have hmin_ge : 1 ≤ min G.sourceSCCCount G.targetSCCCount := by omega
        have hrec_le : totalProtocolWork G₁ hW₁ u ≤
            8 * (Fintype.card V * (G.arcCount + G.augmentationNumber) *
              (min G.sourceSCCCount G.targetSCCCount - 1)) := by
          refine hih.trans (Nat.mul_le_mul_left 8 ?_)
          rw [hmin₁]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsum₁)
        have hround' : roundWork G u ≤
            8 * (Fintype.card V * (G.arcCount + G.augmentationNumber)) :=
          hround.trans (Nat.mul_le_mul_left 8 hM_ge)
        calc
          roundWork G u + totalProtocolWork G₁ hW₁ u
              ≤ 8 * (Fintype.card V * (G.arcCount + G.augmentationNumber)) +
                  8 * (Fintype.card V * (G.arcCount + G.augmentationNumber) *
                    (min G.sourceSCCCount G.targetSCCCount - 1)) :=
                Nat.add_le_add hround' hrec_le
          _ = 8 * (Fintype.card V * (G.arcCount + G.augmentationNumber) *
                (1 + (min G.sourceSCCCount G.targetSCCCount - 1))) := by ring
          _ = 8 * (Fintype.card V * (G.arcCount + G.augmentationNumber) *
                min G.sourceSCCCount G.targetSCCCount) := by
                rw [Nat.add_sub_cancel' hmin_ge]

/-- Total per-agent worst-case time complexity is `O(|V| |E| min α β)` (explicitly bounded by
`24 * (|V| * |E| * min α β)`). -/
theorem th_complexity [Fintype V] [LinearOrder V] (G : Digraph V)
    (hW : G.IsWeaklyConnected) (u : V) :
    totalProtocolWork G hW u ≤
      24 * (Fintype.card V * G.arcCount * min G.sourceSCCCount G.targetSCCCount) := by
  by_cases hsc : G.IsStronglyConnected
  · rw [totalProtocolWork_eq_zero_of_isStronglyConnected hW hsc]; exact Nat.zero_le _
  · obtain ⟨_, hE_pos, hV_le⟩ := not_sc_card_le_two_mul_arcCount hW hsc
    have ha_le : G.sourceSCCCount ≤ Fintype.card V := by
      rw [← card_digraphSourceReps G]; exact card_le_univ _
    have hb_le : G.targetSCCCount ≤ Fintype.card V := by
      rw [← card_digraphTargetReps G]; exact card_le_univ _
    have haug_le : G.augmentationNumber ≤ 2 * G.arcCount := by
      rw [Digraph.augmentationNumber_def]; omega
    have hsum_le : G.arcCount + G.augmentationNumber ≤ 3 * G.arcCount := by omega
    calc
      totalProtocolWork G hW u
          ≤ 8 * (Fintype.card V * (G.arcCount + G.augmentationNumber) *
              min G.sourceSCCCount G.targetSCCCount) :=
            totalProtocolWork_aux G.augmentationNumber G hW u rfl
      _ ≤ 8 * (Fintype.card V * (3 * G.arcCount) *
            min G.sourceSCCCount G.targetSCCCount) :=
          Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsum_le))
      _ = 24 * (Fintype.card V * G.arcCount * min G.sourceSCCCount G.targetSCCCount) := by ring

/-- When `α = 1 ∨ β = 1`, total per-agent worst-case time complexity reduces to `O(|V| |E|)`
(explicitly bounded by `8 * (|V| * |E|)`). -/
theorem cor_complexity [Fintype V] [LinearOrder V] (G : Digraph V)
    (hW : G.IsWeaklyConnected) (h1 : G.sourceSCCCount = 1 ∨ G.targetSCCCount = 1) (u : V) :
    totalProtocolWork G hW u ≤ 8 * (Fintype.card V * G.arcCount) := by
  by_cases hsc : G.IsStronglyConnected
  · rw [totalProtocolWork_eq_zero_of_isStronglyConnected hW hsc]; exact Nat.zero_le _
  · rw [totalProtocolWork_eq_of_not_isStronglyConnected hW hsc]
    have hapos := Digraph.sourceSCCCount_pos_of_not_isStronglyConnected hW hsc
    have hsc₁ : (G ⊔ Digraph.ofArcSet (repairedRoundEdges G : Set (V × V))).IsStronglyConnected :=
      by
        rcases h1 with ha1 | hb1
        · exact (alpha_eq_one_round_spec hW hsc ha1).2.2.2.1
        · rcases Nat.eq_or_lt_of_le hapos with ha1 | hagt
          · exact (alpha_eq_one_round_spec hW hsc ha1.symm).2.2.2.1
          · exact (beta_eq_one_round_spec hW hsc hagt hb1).2.2.2.1
    rw [totalProtocolWork_eq_zero_of_isStronglyConnected (hW.mono le_sup_left) hsc₁, add_zero]
    exact roundWork_le_eight_mul hW hsc u

/-- Network-and-agent state carrier for uniform `Asymptotics.IsBigO` complexity theorems. -/
abbrev ProtocolComplexityState : Type := Σ n : ℕ, DistributedNetwork (Fin n) × Fin n

private lemma isBigO_nat_bound {α : Type*} (f g : α → ℕ) (c : ℕ) (h : ∀ x, f x ≤ c * g x) :
    (fun x ↦ (f x : ℝ)) =O[⊤] (fun x ↦ (g x : ℝ)) :=
  Asymptotics.IsBigO.of_bound (c : ℝ) (Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_natCast, Real.norm_natCast]
    exact_mod_cast h x)

/-- Uniform `Asymptotics.IsBigO` bound for Phase 1 (`O(max(|inNeighbors u| |E|, |V| + |E|))`). -/
theorem prop_alg1_isBigO :
    (fun x : ProtocolComplexityState ↦ (phase1Work x.2.1.graph x.2.2 : ℝ)) =O[⊤]
      (fun x ↦ ((max ((inNeighborsFinset x.2.1.graph x.2.2).card * x.2.1.graph.arcCount)
        (Fintype.card (Fin x.1) + x.2.1.graph.arcCount) : ℕ) : ℝ)) :=
  isBigO_nat_bound (α := ProtocolComplexityState) _ _ 4 fun x ↦
    prop_alg1_complexity x.2.1.graph x.2.2

/-- Uniform `Asymptotics.IsBigO` bound for Phase 2 (`O(α)`). -/
theorem prop_alg2_isBigO :
    (fun x : ProtocolComplexityState ↦ (phase2Work x.2.1.graph x.2.2 : ℝ)) =O[⊤]
      (fun x ↦ (x.2.1.graph.sourceSCCCount : ℝ)) :=
  isBigO_nat_bound (α := ProtocolComplexityState) _ _ 1 fun x ↦ by
    simpa using (prop_alg2_complexity x.2.1.graph x.2.2).1

/-- Uniform `Asymptotics.IsBigO` bound for Phase 3 (`O(β)`). -/
theorem prop_alg3_isBigO :
    (fun x : ProtocolComplexityState ↦ (phase3Work x.2.1.graph x.2.2 : ℝ)) =O[⊤]
      (fun x ↦ (x.2.1.graph.targetSCCCount : ℝ)) :=
  isBigO_nat_bound (α := ProtocolComplexityState) _ _ 1 fun x ↦ by
    simpa using (prop_alg3_complexity x.2.1.graph x.2.2).1

/-- Uniform `Asymptotics.IsBigO` bound for Phase 4 (`O(α)`). -/
theorem prop_alg4_isBigO :
    (fun x : ProtocolComplexityState ↦ (phase4Work x.2.1.graph x.2.2 : ℝ)) =O[⊤]
      (fun x ↦ (x.2.1.graph.sourceSCCCount : ℝ)) :=
  isBigO_nat_bound (α := ProtocolComplexityState) _ _ 1 fun x ↦ by
    simpa using (prop_alg4_complexity x.2.1.graph x.2.2).1

/-- Uniform `Asymptotics.IsBigO` bound for total protocol time (`O(|V| |E| min α β)`). -/
theorem th_complexity_isBigO :
    (fun x : ProtocolComplexityState ↦
        (totalProtocolWork x.2.1.graph x.2.1.weaklyConnected x.2.2 : ℝ)) =O[⊤]
      (fun x ↦ ((Fintype.card (Fin x.1) * x.2.1.graph.arcCount *
        min x.2.1.graph.sourceSCCCount x.2.1.graph.targetSCCCount : ℕ) : ℝ)) :=
  isBigO_nat_bound (α := ProtocolComplexityState) _ _ 24 fun x ↦
    th_complexity x.2.1.graph x.2.1.weaklyConnected x.2.2

/-- Uniform `Asymptotics.IsBigO` bound when `α = 1 ∨ β = 1` (`O(|V| |E|)`). -/
theorem cor_complexity_isBigO :
    (fun x : {y : ProtocolComplexityState //
        y.2.1.graph.sourceSCCCount = 1 ∨ y.2.1.graph.targetSCCCount = 1} ↦
        (totalProtocolWork x.1.2.1.graph x.1.2.1.weaklyConnected x.1.2.2 : ℝ)) =O[⊤]
      (fun x ↦ ((Fintype.card (Fin x.1.1) * x.1.2.1.graph.arcCount : ℕ) : ℝ)) :=
  isBigO_nat_bound (α := {y : ProtocolComplexityState //
    y.2.1.graph.sourceSCCCount = 1 ∨ y.2.1.graph.targetSCCCount = 1}) _ _ 8 fun x ↦
    cor_complexity x.1.2.1.graph x.1.2.1.weaklyConnected x.2 x.1.2.2

end ComplexityAnalysis

end Papers.arxiv_2411_06880
