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

public import Papers.arxiv_2411_06880.Phase1

/-!
# Original Protocol Execution and Soundness Counterexamples

Formalization of the raw Phases 2–4 protocol from Section 3 of Ramos, Poças, and Pequito,
*"Distributed Graph Augmentation Protocols to Achieve Strong Connectivity in Multi-Agent Networks"*
(`arXiv:2411.06880v1`), in Lean with standard Lean axioms, together with explicit counterexamples
to the uncoordinated protocol's soundness claim (Theorem 1):

1. **Global SCC representatives**: `digraphSourceReps`, `digraphTargetReps`, membership
   characterizations, disjointness (`digraphSourceReps_disjoint_targetReps`), and cardinality
   identities (`card_digraphSourceReps`, `card_digraphTargetReps`).
2. **Original Phases 2–4 model**: `rawPhase3Targets`, `rawPhase3DirectEdges`,
   `rawPhase4Received`, `rawPhase4Edges`, `originalProtocolRoundStep`, and
   `originalProtocolAdds`.
3. **Counterexamples**:
   - `th_sound_original_fin6_counterexample`: on a 6-vertex bipartite digraph with
     `augmentationNumber = 3`, valid simultaneous uncoordinated choices add `4` edges in two
     rounds.
   - `th_sound_original_fin7_else_counterexample`: on a 7-vertex bipartite digraph with
     `augmentationNumber = 4` and `targetSCCCount = 3`, valid choices trigger Phase 4's `Else`
     branch while `β = 3 > 1`, adding `5` edges in two rounds.

## Main declarations

- `Papers.arxiv_2411_06880.digraphSourceReps`, `Papers.arxiv_2411_06880.digraphTargetReps`,
  `Papers.arxiv_2411_06880.digraphSourceReps_disjoint_targetReps`,
  `Papers.arxiv_2411_06880.card_digraphSourceReps`,
  `Papers.arxiv_2411_06880.card_digraphTargetReps`
- `Papers.arxiv_2411_06880.rawPhase3Targets`, `Papers.arxiv_2411_06880.rawPhase3DirectEdges`,
  `Papers.arxiv_2411_06880.rawPhase4Received`, `Papers.arxiv_2411_06880.rawPhase4Edges`,
  `Papers.arxiv_2411_06880.originalProtocolRoundStep`,
  `Papers.arxiv_2411_06880.originalProtocolAdds`
- `Papers.arxiv_2411_06880.th_sound_original_fin6_counterexample`,
  `Papers.arxiv_2411_06880.th_sound_original_fin7_else_counterexample`

## Source correspondence

- `root.tex`, Section 3, Phases 2–4 and Theorem 1 (lines 744–949): `digraphSourceReps`,
  `digraphTargetReps`, `rawPhase3Targets`, `rawPhase3DirectEdges`, `rawPhase4Received`,
  `rawPhase4Edges`, `originalProtocolRoundStep`, `originalProtocolAdds`,
  `th_sound_original_fin6_counterexample`, `th_sound_original_fin7_else_counterexample`
  (see `README.md#formalization-notes`).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2411_06880

section OriginalProtocolCounterexamples
variable {V : Type*}

/-- Lowest-ID representatives of strict-source SCCs in `G`. -/
noncomputable def digraphSourceReps [Fintype V] [LinearOrder V] (G : Digraph V) : Finset V := by
  classical
  exact Finset.univ.filter fun s ↦
    (G.toSCC s).IsStrictSource ∧ s = agentIdMin (G.toSCC s).finset (G.toSCC s).finset_nonempty

/-- Definitional unfolding of `digraphSourceReps`. -/
lemma digraphSourceReps_def [Fintype V] [LinearOrder V] (G : Digraph V) :
    digraphSourceReps G = by
      classical
      exact Finset.univ.filter fun s ↦
        (G.toSCC s).IsStrictSource ∧
          s = agentIdMin (G.toSCC s).finset (G.toSCC s).finset_nonempty := rfl

/-- Lowest-ID representatives of strict-sink SCCs in `G`. -/
noncomputable def digraphTargetReps [Fintype V] [LinearOrder V] (G : Digraph V) : Finset V := by
  classical
  exact Finset.univ.filter fun t ↦
    (G.toSCC t).IsStrictSink ∧ t = agentIdMin (G.toSCC t).finset (G.toSCC t).finset_nonempty

/-- Definitional unfolding of `digraphTargetReps`. -/
lemma digraphTargetReps_def [Fintype V] [LinearOrder V] (G : Digraph V) :
    digraphTargetReps G = by
      classical
      exact Finset.univ.filter fun t ↦
        (G.toSCC t).IsStrictSink ∧
          t = agentIdMin (G.toSCC t).finset (G.toSCC t).finset_nonempty := rfl

/-- Membership characterization for `digraphSourceReps`. -/
@[simp, grind =] theorem mem_digraphSourceReps_iff [Fintype V] [LinearOrder V] {G : Digraph V}
    {s : V} : s ∈ digraphSourceReps G ↔ (G.toSCC s).IsStrictSource ∧
      s = agentIdMin (G.toSCC s).finset (G.toSCC s).finset_nonempty := by
  classical simp [digraphSourceReps]

/-- Membership characterization for `digraphTargetReps`. -/
@[simp, grind =] theorem mem_digraphTargetReps_iff [Fintype V] [LinearOrder V] {G : Digraph V}
    {t : V} : t ∈ digraphTargetReps G ↔ (G.toSCC t).IsStrictSink ∧
      t = agentIdMin (G.toSCC t).finset (G.toSCC t).finset_nonempty := by
  classical simp [digraphTargetReps]

/-- Strict-source and strict-sink representative sets are disjoint. -/
theorem digraphSourceReps_disjoint_targetReps [Fintype V] [LinearOrder V] (G : Digraph V) :
    Disjoint (digraphSourceReps G) (digraphTargetReps G) :=
  Finset.disjoint_left.mpr fun _ hs ht ↦
    (mem_digraphSourceReps_iff.mp hs).1.2 (mem_digraphTargetReps_iff.mp ht).1.1

/-- Local strict-source representatives reaching `t` are global strict-source representatives. -/
lemma phase1LocalStrictSourceReps_subset_digraphSourceReps
    [Fintype V] [LinearOrder V] (D : Digraph V) (t : V) :
    phase1LocalStrictSourceReps D t ⊆ digraphSourceReps D := fun _ hs ↦ by
  rw [mem_phase1LocalStrictSourceReps_iff] at hs; exact mem_digraphSourceReps_iff.mpr ⟨hs.1, hs.2.2⟩

private lemma card_sccReps_eq [Fintype V] [LinearOrder V] (G : Digraph V) (P : G.SCC → Prop)
    [DecidablePred fun x : V ↦ P (G.toSCC x) ∧
      x = agentIdMin (G.toSCC x).finset (G.toSCC x).finset_nonempty] :
    (Finset.univ.filter fun x ↦ P (G.toSCC x) ∧
      x = agentIdMin (G.toSCC x).finset (G.toSCC x).finset_nonempty).card =
      Nat.card {C : G.SCC // P C} := by
  classical
  let R := Finset.univ.filter fun x : V ↦ P (G.toSCC x) ∧
    x = agentIdMin (G.toSCC x).finset (G.toSCC x).finset_nonempty
  let f : {C : G.SCC // P C} → R := fun C ↦
    ⟨agentIdMin C.1.finset C.1.finset_nonempty, mem_filter.mpr ⟨mem_univ _, by
      have h := Digraph.SCC.mem_finset.mp (agentIdMin_mem C.1.finset C.1.finset_nonempty)
      exact ⟨by rw [h]; exact C.2, by rw [h]⟩⟩⟩
  have hbij : Function.Bijective f := ⟨fun C₁ C₂ heq ↦ by
    have h1 := Digraph.SCC.mem_finset.mp (agentIdMin_mem C₁.1.finset C₁.1.finset_nonempty)
    have h2 := Digraph.SCC.mem_finset.mp (agentIdMin_mem C₂.1.finset C₂.1.finset_nonempty)
    exact Subtype.ext (h1.symm.trans ((congrArg (fun x ↦ G.toSCC x.1) heq).trans h2)),
    fun ⟨x, hx⟩ ↦ let ⟨hP, hm⟩ := (mem_filter.mp hx).2; ⟨⟨G.toSCC x, hP⟩, Subtype.ext hm.symm⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The number of strict-source representatives equals `G.sourceSCCCount`. -/
theorem card_digraphSourceReps [Fintype V] [LinearOrder V] (G : Digraph V) :
    (digraphSourceReps G).card = G.sourceSCCCount := by
  classical rw [Digraph.sourceSCCCount_def, ← card_sccReps_eq G Digraph.SCC.IsStrictSource]; congr 1

/-- The number of strict-sink representatives equals `G.targetSCCCount`. -/
theorem card_digraphTargetReps [Fintype V] [LinearOrder V] (G : Digraph V) :
    (digraphTargetReps G).card = G.targetSCCCount := by
  classical rw [Digraph.targetSCCCount_def, ← card_sccReps_eq G Digraph.SCC.IsStrictSink]; congr 1

/-- The set `P_s` of strict-sink representatives reachable from `s`. -/
noncomputable def rawPhase3Targets [Fintype V] [LinearOrder V]
    (G : Digraph V) (s : V) : Finset V := by
  classical exact (digraphTargetReps G).filter fun t ↦ s ∈ phase1LocalStrictSourceReps G t

/-- Definitional unfolding of `rawPhase3Targets`. -/
lemma rawPhase3Targets_def [Fintype V] [LinearOrder V] (G : Digraph V) (s : V) :
    rawPhase3Targets G s = by
      classical
      exact (digraphTargetReps G).filter fun t ↦ s ∈ phase1LocalStrictSourceReps G t := rfl

/-- Membership characterization for `rawPhase3Targets`. -/
@[simp, grind =] theorem mem_rawPhase3Targets_iff [Fintype V] [LinearOrder V]
    {G : Digraph V} {s t : V} :
    t ∈ rawPhase3Targets G s ↔ t ∈ digraphTargetReps G ∧ s ∈ phase1LocalStrictSourceReps G t := by
  classical simp [rawPhase3Targets]

/-- Edges directly added in Phase 3 of the original protocol by source representative `s`. -/
noncomputable def rawPhase3DirectEdges [Fintype V] [LinearOrder V]
    (G : Digraph V) (s : V) : Finset (V × V) := by
  classical
  exact if ∃ t ∈ rawPhase3Targets G s, 1 < (phase1LocalStrictSourceReps G t).card
    then ∅ else (rawPhase3Targets G s).image fun t ↦ (t, s)

/-- Definitional unfolding of `rawPhase3DirectEdges`. -/
lemma rawPhase3DirectEdges_def [Fintype V] [LinearOrder V]
    (G : Digraph V) (s : V) :
    rawPhase3DirectEdges G s = by
      classical
      exact if ∃ t ∈ rawPhase3Targets G s, 1 < (phase1LocalStrictSourceReps G t).card
        then ∅ else (rawPhase3Targets G s).image fun t ↦ (t, s) :=
  rfl

/-- The set `P_t` (received proposals) at target representative `t` in Phase 4 under `choice₃`. -/
noncomputable def rawPhase4Received [Fintype V] [LinearOrder V]
    (G : Digraph V) (choice₃ : V → V) (t : V) : Finset V := by
  classical
  exact (digraphSourceReps G).filter fun s ↦
    (∃ t' ∈ rawPhase3Targets G s, 1 < (phase1LocalStrictSourceReps G t').card) ∧ choice₃ s = t

/-- Definitional unfolding of `rawPhase4Received`. -/
lemma rawPhase4Received_def [Fintype V] [LinearOrder V]
    (G : Digraph V) (choice₃ : V → V) (t : V) :
    rawPhase4Received G choice₃ t = by
      classical
      exact (digraphSourceReps G).filter fun s ↦
        (∃ t' ∈ rawPhase3Targets G s, 1 < (phase1LocalStrictSourceReps G t').card) ∧
          choice₃ s = t := rfl

/-- Membership characterization for `rawPhase4Received`. -/
@[simp, grind =] theorem mem_rawPhase4Received_iff [Fintype V] [LinearOrder V]
    {G : Digraph V} {choice₃ : V → V} {t s : V} :
    s ∈ rawPhase4Received G choice₃ t ↔ s ∈ digraphSourceReps G ∧
      (∃ t' ∈ rawPhase3Targets G s, 1 < (phase1LocalStrictSourceReps G t').card) ∧
      choice₃ s = t := by
  classical simp [rawPhase4Received]

/-- Edges added in Phase 4 of the original protocol by target representative `t`. -/
noncomputable def rawPhase4Edges [Fintype V] [LinearOrder V]
    (G : Digraph V) (choice₃ choice₄ : V → V) (t : V) : Finset (V × V) := by
  classical
  let Q := rawPhase4Received G choice₃ t
  exact if Q = ∅ then ∅
    else if ∃ s ∈ Q, 1 < (rawPhase3Targets G s).card then {(t, choice₄ t)}
    else Q.image fun s ↦ (t, s)

/-- Definitional unfolding of `rawPhase4Edges`. -/
lemma rawPhase4Edges_def [Fintype V] [LinearOrder V]
    (G : Digraph V) (choice₃ choice₄ : V → V) (t : V) :
    rawPhase4Edges G choice₃ choice₄ t = by
      classical
      let Q := rawPhase4Received G choice₃ t
      exact if Q = ∅ then ∅
        else if ∃ s ∈ Q, 1 < (rawPhase3Targets G s).card then {(t, choice₄ t)}
        else Q.image fun s ↦ (t, s) := rfl

/-- Valid one-round transition of the uncoordinated Phases 2–4 protocol. -/
def originalProtocolRoundStep [Fintype V] [LinearOrder V]
    (G : Digraph V) (E' : Finset (V × V)) : Prop :=
  ∃ choice₃ choice₄ : V → V,
    (∀ s ∈ digraphSourceReps G,
      (∃ t ∈ rawPhase3Targets G s, 1 < (phase1LocalStrictSourceReps G t).card) →
      choice₃ s ∈ rawPhase3Targets G s ∧ 1 < (phase1LocalStrictSourceReps G (choice₃ s)).card) ∧
    (∀ t ∈ digraphTargetReps G,
      (∃ s ∈ rawPhase4Received G choice₃ t, 1 < (rawPhase3Targets G s).card) →
      choice₄ t ∈ rawPhase4Received G choice₃ t ∧ 1 < (rawPhase3Targets G (choice₄ t)).card) ∧
    E' = (digraphSourceReps G).biUnion (rawPhase3DirectEdges G) ∪
      (digraphTargetReps G).biUnion (rawPhase4Edges G choice₃ choice₄)

/-- Definitional unfolding of `originalProtocolRoundStep`. -/
lemma originalProtocolRoundStep_def [Fintype V] [LinearOrder V]
    (G : Digraph V) (E' : Finset (V × V)) :
    originalProtocolRoundStep G E' =
      (∃ choice₃ choice₄ : V → V,
        (∀ s ∈ digraphSourceReps G,
          (∃ t ∈ rawPhase3Targets G s, 1 < (phase1LocalStrictSourceReps G t).card) →
          choice₃ s ∈ rawPhase3Targets G s ∧
            1 < (phase1LocalStrictSourceReps G (choice₃ s)).card) ∧
        (∀ t ∈ digraphTargetReps G,
          (∃ s ∈ rawPhase4Received G choice₃ t, 1 < (rawPhase3Targets G s).card) →
          choice₄ t ∈ rawPhase4Received G choice₃ t ∧ 1 < (rawPhase3Targets G (choice₄ t)).card) ∧
        E' = (digraphSourceReps G).biUnion (rawPhase3DirectEdges G) ∪
          (digraphTargetReps G).biUnion (rawPhase4Edges G choice₃ choice₄)) := rfl

/-- Valid `k`-round execution trace of the original Phases 2–4 protocol terminating in a strongly
connected digraph with accumulated edge set `E'`. -/
def originalProtocolAdds [Fintype V] [LinearOrder V] :
    Digraph V → ℕ → Finset (V × V) → Prop
  | G, 0, E' => G.IsStronglyConnected ∧ E' = ∅
  | G, k + 1, E' =>
    ¬ G.IsStronglyConnected ∧ ∃ E₁ E₂ : Finset (V × V),
      originalProtocolRoundStep G E₁ ∧
      originalProtocolAdds (G ⊔ Digraph.ofArcSet (E₁ : Set (V × V))) k E₂ ∧
      E' = E₁ ∪ E₂

@[simp] theorem originalProtocolAdds_zero [Fintype V] [LinearOrder V]
    (G : Digraph V) (E' : Finset (V × V)) :
    originalProtocolAdds G 0 E' ↔ G.IsStronglyConnected ∧ E' = ∅ := .rfl

/-- Step characterization of `originalProtocolAdds` at `k + 1`. -/
theorem originalProtocolAdds_succ [Fintype V] [LinearOrder V]
    (G : Digraph V) (k : ℕ) (E' : Finset (V × V)) :
    originalProtocolAdds G (k + 1) E' ↔
      ¬ G.IsStronglyConnected ∧ ∃ E₁ E₂ : Finset (V × V),
        originalProtocolRoundStep G E₁ ∧
        originalProtocolAdds (G ⊔ Digraph.ofArcSet (E₁ : Set (V × V))) k E₂ ∧
        E' = E₁ ∪ E₂ := .rfl

private lemma eq_singleton_of_mem_of_forall_ne {S : Finset V} {a : V}
    (ha : a ∈ S) (hnot : ∀ x, x ≠ a → x ∉ S) : S = {a} := by
  classical
  ext x; exact ⟨fun hx ↦ mem_singleton.mpr (by_contra fun hne ↦ hnot x hne hx),
    fun hx ↦ mem_singleton.mp hx ▸ ha⟩

private lemma agentIdMin_singleton [LinearOrder V] (x : V) :
    agentIdMin {x} (singleton_nonempty x) = x :=
  mem_singleton.mp (agentIdMin_mem {x} (singleton_nonempty x))

private def finBipSources {n : ℕ} (S : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun s ↦ (∀ u, (u, s) ∉ S) ∧ ∃ v, (s, v) ∈ S

private def finBipTargets {n : ℕ} (S : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun t ↦ (∀ v, (t, v) ∉ S) ∧ ∃ u, (u, t) ∈ S

private lemma finBip_props {n : ℕ} (S : Finset (Fin n × Fin n))
    (hmono : ∀ e ∈ S, e.1 < e.2) (hbip : ∀ e ∈ S, ∀ f ∈ S, e.2 ≠ f.1) :
    let G := Digraph.ofArcSet (S : Set (Fin n × Fin n))
    digraphSourceReps G = finBipSources S ∧ digraphTargetReps G = finBipTargets S ∧
      (∀ t ∈ finBipTargets S, phase1LocalStrictSourceReps G t =
        (finBipSources S).filter fun s ↦ (s, t) ∈ S) ∧
      (∀ s ∈ finBipSources S, rawPhase3Targets G s =
        (finBipTargets S).filter fun t ↦ (s, t) ∈ S) := by
  classical
  let G := Digraph.ofArcSet (S : Set (Fin n × Fin n))
  have hAdj : ∀ u v : Fin n, G.Adj u v ↔ (u, v) ∈ S := fun u v ↦
    Digraph.ofArcSet_adj (S : Set (Fin n × Fin n)) u v
  have hscc : ∀ u v : Fin n, G.toSCC u = G.toSCC v ↔ u = v :=
    fin_toSCC_eq_iff_of_lt fun u v huv ↦ hmono _ ((hAdj u v).mp huv)
  have hcar : ∀ x : Fin n, (G.toSCC x).carrier = {x} := fun x ↦ by
    ext y; rw [Digraph.SCC.mem_carrier, hscc, Set.mem_singleton_iff]
  have hmin : ∀ x : Fin n, agentIdMin (G.toSCC x).finset (G.toSCC x).finset_nonempty = x :=
    fun x ↦ by
      have hf : (G.toSCC x).finset = {x} := by
        ext y; rw [Digraph.SCC.mem_finset, hscc, mem_singleton]
      simp only [hf, agentIdMin_singleton]
  have hsrc_iff : ∀ x,
      (G.toSCC x).IsStrictSource ↔ (∀ u, (u, x) ∉ S) ∧ ∃ v, (x, v) ∈ S := fun x ↦
    ⟨fun ⟨hs, hns⟩ ↦ ⟨fun u hu ↦ by
        have hm := hs.mem_carrier_of_adj rfl ((hAdj u x).mpr hu)
        rw [hcar, Set.mem_singleton_iff] at hm; exact (hmono _ hu).ne hm,
      by by_contra hn; push Not at hn
         exact hns (Digraph.SCC.isSink_iff_forall_adj.mpr fun w hw y hwy ↦ by
           rw [hcar, Set.mem_singleton_iff] at hw; subst hw
           exact (hn y ((hAdj _ y).mp hwy)).elim)⟩,
      fun ⟨h1, v, hv⟩ ↦ toSCC_isStrictSource_of_isSource_of_adj
        (fun u hu ↦ h1 u ((hAdj u x).mp hu)) ((hAdj x v).mpr hv)
        (mt (hscc v x).mp (hmono _ hv).ne')⟩
  have hsink_iff : ∀ x,
      (G.toSCC x).IsStrictSink ↔ (∀ v, (x, v) ∉ S) ∧ ∃ u, (u, x) ∈ S := fun x ↦
    ⟨fun ⟨hs, hns⟩ ↦ ⟨fun v hv ↦ by
        have hm := hs.mem_carrier_of_adj rfl ((hAdj x v).mpr hv)
        rw [hcar, Set.mem_singleton_iff] at hm; exact (hmono _ hv).ne' hm,
      by by_contra hn; push Not at hn
         exact hns (Digraph.SCC.isSource_iff_forall_adj.mpr fun w hw u huw ↦ by
           rw [hcar, Set.mem_singleton_iff] at hw; subst hw
           exact (hn u ((hAdj u _).mp huw)).elim)⟩,
      fun ⟨h1, u, hu⟩ ↦ toSCC_isStrictSink_of_isSink_of_adj
        (fun v hv ↦ h1 v ((hAdj x v).mp hv)) ((hAdj u x).mpr hu)
        (mt (hscc u x).mp (hmono _ hu).ne)⟩
  have hreach : ∀ s t : Fin n, ReflTransGen G.Adj s t ↔ s = t ∨ (s, t) ∈ S := fun s t ↦ by
    refine ⟨fun hrt ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ .refl) (fun h ↦ .single ((hAdj _ _).mpr h))⟩
    rcases ReflTransGen.cases_head hrt with rfl | ⟨z, hsz, hzt⟩
    · exact .inl rfl
    · rcases ReflTransGen.cases_head hzt with rfl | ⟨w, hzw, _⟩
      exacts [.inr ((hAdj _ _).mp hsz),
        (hbip _ ((hAdj _ _).mp hsz) _ ((hAdj _ _).mp hzw) rfl).elim]
  have hsrc_eq : digraphSourceReps G = finBipSources S := by
    ext s
    rw [mem_digraphSourceReps_iff, hsrc_iff, hmin, finBipSources, mem_filter]
    simp only [mem_univ, true_and, and_true]
  have htgt_eq : digraphTargetReps G = finBipTargets S := by
    ext t
    rw [mem_digraphTargetReps_iff, hsink_iff, hmin, finBipTargets, mem_filter]
    simp only [mem_univ, true_and, and_true]
  have hS_eq : ∀ t ∈ finBipTargets S, phase1LocalStrictSourceReps G t =
      (finBipSources S).filter fun s ↦ (s, t) ∈ S := fun t ht ↦ by
    ext s
    rw [mem_phase1LocalStrictSourceReps_iff, Digraph.toSCC_le_iff, hsrc_iff, hmin, hreach,
      mem_filter, finBipSources, mem_filter]; simp only [mem_univ, true_and, and_true]
    exact ⟨fun ⟨hs, hst⟩ ↦ ⟨hs, hst.resolve_left fun heq ↦
        let ⟨v, hv⟩ := hs.2; (mem_filter.mp ht).2.1 v (heq ▸ hv)⟩,
      fun ⟨hs, hst⟩ ↦ ⟨hs, .inr hst⟩⟩
  refine ⟨hsrc_eq, htgt_eq, hS_eq, fun s hs ↦ ?_⟩
  ext t
  rw [mem_rawPhase3Targets_iff, htgt_eq, mem_filter]
  exact ⟨fun ⟨ht, hmem⟩ ↦ by rw [hS_eq t ht, mem_filter] at hmem; exact ⟨ht, hmem.2⟩,
    fun ⟨ht, hst⟩ ↦ ⟨ht, by rw [hS_eq t ht, mem_filter]; exact ⟨hs, hst⟩⟩⟩

private lemma finBip_rawPhase4Received_eq {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hmono : ∀ e ∈ S, e.1 < e.2) (hbip : ∀ e ∈ S, ∀ f ∈ S, e.2 ≠ f.1)
    (c₃ : Fin n → Fin n) (t : Fin n) :
    rawPhase4Received (Digraph.ofArcSet (S : Set (Fin n × Fin n))) c₃ t =
      (finBipSources S).filter fun s ↦
        (∃ t' ∈ (finBipTargets S).filter fun u ↦ (s, u) ∈ S,
          1 < ((finBipSources S).filter fun x ↦ (x, t') ∈ S).card) ∧ c₃ s = t := by
  obtain ⟨hsrc, _, hS, hP⟩ := finBip_props S hmono hbip
  ext s; rw [mem_rawPhase4Received_iff, mem_filter, hsrc]
  refine and_congr_right fun hs ↦ and_congr_left fun _ ↦ ?_
  rw [hP s hs]; constructor
  · rintro ⟨t', ht', hc⟩; exact ⟨t', ht', by rwa [← hS t' (mem_filter.mp ht').1]⟩
  · rintro ⟨t', ht', hc⟩; exact ⟨t', ht', by rwa [hS t' (mem_filter.mp ht').1]⟩

private lemma fin_rawPhase3DirectEdges_empty [Fintype V] [LinearOrder V]
    {D : Digraph V} (h : ∀ s ∈ digraphSourceReps D,
      ∃ t ∈ rawPhase3Targets D s, 1 < (phase1LocalStrictSourceReps D t).card) :
    (digraphSourceReps D).biUnion (rawPhase3DirectEdges D) = ∅ := by
  classical
  exact Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
    rcases mem_biUnion.mp he with ⟨s, hs, hse⟩
    rw [rawPhase3DirectEdges, ite_eq_left_iff.mpr fun hn ↦ (hn (h s hs)).elim] at hse; simp at hse

private lemma unique_source_round_step [Fintype V] [LinearOrder V]
    {D : Digraph V} {s₀ : V} {T : Finset V}
    (hsrc : digraphSourceReps D = {s₀}) (htgt : digraphTargetReps D = T)
    (hS : ∀ t ∈ T, phase1LocalStrictSourceReps D t = {s₀}) :
    originalProtocolRoundStep D (T.image fun t ↦ (t, s₀)) := by
  classical
  have hP : rawPhase3Targets D s₀ = T := by
    ext t; simp only [mem_rawPhase3Targets_iff, htgt]
    exact ⟨fun ⟨ht, _⟩ ↦ ht, fun ht ↦ ⟨ht, by rw [hS t ht]; exact mem_singleton_self s₀⟩⟩
  have hnot_src : ∀ s ∈ digraphSourceReps D,
      ¬ ∃ t ∈ rawPhase3Targets D s, 1 < (phase1LocalStrictSourceReps D t).card := by
    intro s hs ⟨t, ht, hc⟩
    rw [hsrc, mem_singleton] at hs; subst hs; rw [hP] at ht; rw [hS t ht] at hc; simp at hc
  have hQe : ∀ t : V, rawPhase4Received D (fun _ ↦ s₀) t = ∅ := fun t ↦
    Finset.eq_empty_iff_forall_notMem.mpr fun s hs ↦ by
      rw [mem_rawPhase4Received_iff] at hs; exact hnot_src s hs.1 hs.2.1
  refine ⟨fun _ ↦ s₀, fun _ ↦ s₀, fun s hs hex ↦ (hnot_src s hs hex).elim,
    fun t _ ⟨s, hsQ, _⟩ ↦ by rw [hQe t] at hsQ; simp at hsQ, ?_⟩
  have hdir : rawPhase3DirectEdges D s₀ = T.image fun t ↦ (t, s₀) := by
    rw [rawPhase3DirectEdges, ite_eq_right_iff.mpr fun h ↦
      (hnot_src s₀ (by rw [hsrc]; exact mem_singleton_self s₀) h).elim, hP]
  have h4 : (digraphTargetReps D).biUnion (rawPhase4Edges D (fun _ ↦ s₀) (fun _ ↦ s₀)) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      rcases mem_biUnion.mp he with ⟨t, _, hte⟩
      rw [rawPhase4Edges, ite_eq_left_iff.mpr fun hne ↦ (hne (hQe t)).elim] at hte; simp at hte
  rw [h4, union_empty, hsrc, singleton_biUnion, hdir]

private lemma isStrictSink_closed_pair [Fintype V] [LinearOrder V] {D : Digraph V} {a b c : V}
    (hlt : a < b) (hab : D.Adj a b) (hba : D.Adj b a)
    (hcl : ∀ u ∈ ({a, b} : Finset V), ∀ v : V, D.Adj u v → v ∈ ({a, b} : Finset V))
    (hc : c ∉ ({a, b} : Finset V)) (hca : D.Adj c a ∨ D.Adj c b) :
    (D.toSCC a).carrier = {a, b} ∧ (D.toSCC a).IsStrictSink ∧
      agentIdMin (D.toSCC a).finset (D.toSCC a).finset_nonempty = a := by
  have hstr : ∀ u ∈ ({a, b} : Set V), ∀ v ∈ ({a, b} : Set V), ReflTransGen D.Adj u v :=
    fun u hu v hv ↦ by
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      exacts [.refl, .single hab, .single hba, .refl]
  obtain ⟨hcar, hsink⟩ := Digraph.isSink_of_closed_adj hstr (fun u hu v huv ↦ by
    have hu' : u ∈ ({a, b} : Finset V) := by simpa using hu
    simpa using hcl u hu' v huv) (v := a) (.inl rfl)
  have hstrict : (D.toSCC a).IsStrictSink := ⟨hsink, fun hsrc ↦ by
    have hm := hca.elim (hsrc.mem_carrier_of_adj rfl)
      (hsrc.mem_carrier_of_adj (by rw [hcar]; exact .inr rfl))
    rw [hcar] at hm; exact hc (by simpa using hm)⟩
  have hm : agentIdMin (D.toSCC a).finset (D.toSCC a).finset_nonempty = a := by
    refine le_antisymm (agentIdMin_le _ _ (Digraph.SCC.mem_finset.mpr rfl)) ?_
    have hmem := agentIdMin_mem (D.toSCC a).finset (D.toSCC a).finset_nonempty
    rw [Digraph.SCC.mem_finset, ← Digraph.SCC.mem_carrier, hcar] at hmem
    exact hmem.elim (fun h ↦ h.ge) (fun h ↦ h ▸ hlt.le)
  exact ⟨hcar, hstrict, hm⟩

private lemma fin_closed_source_scc [Fintype V] [LinearOrder V]
    {D : Digraph V} {C : Finset V} {a vout : V} (ha : a ∈ C) (hmin : ∀ x ∈ C, a ≤ x)
    (hcl : ∀ v ∈ C, ∀ u, D.Adj u v → u ∈ C)
    (hstr : ∀ x ∈ C, ReflTransGen D.Adj x a ∧ ReflTransGen D.Adj a x)
    (hout : D.Adj a vout) (hvout : vout ∉ C) :
    (D.toSCC a).carrier = (C : Set V) ∧ (D.toSCC a).IsStrictSource ∧
      agentIdMin (D.toSCC a).finset (D.toSCC a).finset_nonempty = a := by
  have hrt : ∀ v ∈ C, ∀ u, ReflTransGen D.Adj u v → u ∈ C := fun v hv u huv ↦ by
    induction huv using ReflTransGen.head_induction_on with
    | refl => exact hv | head hxy _ ih => exact hcl _ ih _ hxy
  have hcar : (D.toSCC a).carrier = (C : Set V) := by
    ext u; simp only [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, mem_coe]
    exact ⟨fun ⟨hua, _⟩ ↦ hrt a ha u hua, fun hu ↦ hstr u hu⟩
  have hm : agentIdMin (D.toSCC a).finset (D.toSCC a).finset_nonempty = a := by
    refine le_antisymm (agentIdMin_le _ _ (Digraph.SCC.mem_finset.mpr rfl)) ?_
    have hmem := agentIdMin_mem (D.toSCC a).finset (D.toSCC a).finset_nonempty
    rw [Digraph.SCC.mem_finset, ← Digraph.SCC.mem_carrier, hcar, mem_coe] at hmem
    exact hmin _ hmem
  refine ⟨hcar, ⟨Digraph.SCC.isSource_iff_forall_adj.mpr fun v hv u huv ↦ ?_, fun hsink ↦ ?_⟩, hm⟩
  · rw [hcar, mem_coe] at hv ⊢; exact hcl v hv u huv
  · exact hvout (by simpa [hcar] using hsink.mem_carrier_of_adj rfl hout)

private lemma not_src_of_sink {D : Digraph V} {C : D.SCC} (h : C.IsSink) : ¬ C.IsStrictSource :=
  fun hs ↦ hs.2 h

private lemma not_sink_of_src {D : Digraph V} {C : D.SCC} (h : C.IsSource) : ¬ C.IsStrictSink :=
  fun hs ↦ hs.2 h

private lemma fin_not_min_of_scc_eq [Fintype V] [LinearOrder V] {D : Digraph V} {x a : V}
    (heq : D.toSCC x = D.toSCC a)
    (hm : agentIdMin (D.toSCC a).finset (D.toSCC a).finset_nonempty = a) (hne : x ≠ a) :
    x ≠ agentIdMin (D.toSCC x).finset (D.toSCC x).finset_nonempty := by
  rw [heq, hm]; exact hne

private lemma fin_stronglyConnected_via {D : Digraph V} (v₀ : V)
    (hto : ∀ x, ReflTransGen D.Adj x v₀) (hfrom : ∀ y, ReflTransGen D.Adj v₀ y) :
    D.IsStronglyConnected := fun u v ↦ (hto u).trans (hfrom v)

private lemma fin_rawPhase4Edges_choice [Fintype V] [LinearOrder V]
    {D : Digraph V} {c₃ c₄ : V → V} {t s : V}
    (hsQ : s ∈ rawPhase4Received D c₃ t) (hsP : 1 < (rawPhase3Targets D s).card) :
    rawPhase4Edges D c₃ c₄ t = {(t, c₄ t)} := by
  classical
  rw [rawPhase4Edges, ite_eq_right_iff.mpr fun he ↦ by rw [he] at hsQ; simp at hsQ,
    ite_eq_left_iff.mpr fun hn ↦ (hn ⟨s, hsQ, hsP⟩).elim]

private lemma fin_rawPhase4Edges_else_singleton [Fintype V] [LinearOrder V]
    {D : Digraph V} {c₃ c₄ : V → V} {t s : V}
    (hQ : rawPhase4Received D c₃ t = {s}) (hP : (rawPhase3Targets D s).card ≤ 1) :
    rawPhase4Edges D c₃ c₄ t = {(t, s)} := by
  classical
  rw [rawPhase4Edges, ite_eq_right_iff.mpr fun he ↦ by rw [hQ] at he; simp at he,
    ite_eq_right_iff.mpr fun ⟨s', hs', hc⟩ ↦ by
      rw [hQ, mem_singleton] at hs'; subst hs'; omega, hQ, image_singleton]

/-- **Original protocol counterexample (`Fin 6`, simultaneous non-tight choices)**: on the
6-vertex weakly connected digraph `{(0,3),(0,4),(0,5),(1,3),(1,4),(2,5)}` with
`augmentationNumber = 3`, a valid two-round execution of Phases 2–4 adds 4 edges
`{(3,0),(4,1),(5,2),(2,0)}`, so `E'.card = 4 ≠ 3` and `E'` is not an MCDAP solution. -/
theorem th_sound_original_fin6_counterexample :
    ∃ (G : Digraph (Fin 6)) (E' : Finset (Fin 6 × Fin 6)),
      G = Digraph.ofArcSet {(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (2, 5)} ∧
      G.IsWeaklyConnected ∧ G.augmentationNumber = 3 ∧ originalProtocolAdds G 2 E' ∧
      E' = {(3, 0), (4, 1), (5, 2), (2, 0)} ∧ E'.card = 4 ∧
      E'.card ≠ G.augmentationNumber ∧ ¬ isMCDAPSolution G E' := by
  classical
  let S : Finset (Fin 6 × Fin 6) := {(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (2, 5)}
  let G : Digraph (Fin 6) := Digraph.ofArcSet (S : Set (Fin 6 × Fin 6))
  have hG_adj : ∀ u v : Fin 6, G.Adj u v ↔ (u, v) ∈ S := fun u v ↦
    Digraph.ofArcSet_adj (S : Set (Fin 6 × Fin 6)) u v
  have hW : G.IsWeaklyConnected := ⟨fun u v ↦ by
    have hadj : ∀ a b : Fin 6, a ≠ b → (a, b) ∈ S → G.toSimpleGraphInclusive.Adj a b :=
      fun a b hne h ↦ ⟨hne, .inl ((hG_adj a b).mpr h)⟩
    have h0 : ∀ x : Fin 6, G.toSimpleGraphInclusive.Reachable x 0 := fun x ↦ by
      fin_cases x; exacts [.rfl,
        (hadj 1 3 (by decide) (by decide)).reachable.trans
          (hadj 0 3 (by decide) (by decide)).reachable.symm,
        (hadj 2 5 (by decide) (by decide)).reachable.trans
          (hadj 0 5 (by decide) (by decide)).reachable.symm,
        (hadj 0 3 (by decide) (by decide)).reachable.symm,
        (hadj 0 4 (by decide) (by decide)).reachable.symm,
        (hadj 0 5 (by decide) (by decide)).reachable.symm]
    exact (h0 u).trans (h0 v).symm⟩
  obtain ⟨hsrc_raw, htgt_raw, hS_raw, hP_raw⟩ := finBip_props S (by decide) (by decide)
  have hG_srcReps : digraphSourceReps G = {0, 1, 2} := by rw [hsrc_raw]; decide
  have hG_tgtReps : digraphTargetReps G = {3, 4, 5} := by rw [htgt_raw]; decide
  have hG_aug : G.augmentationNumber = 3 := by
    rw [Digraph.augmentationNumber_def, ← card_digraphSourceReps G, ← card_digraphTargetReps G,
      hG_srcReps, hG_tgtReps]; decide
  have hS3 : phase1LocalStrictSourceReps G 3 = {0, 1} := by rw [hS_raw 3 (by decide)]; decide
  have hS4 : phase1LocalStrictSourceReps G 4 = {0, 1} := by rw [hS_raw 4 (by decide)]; decide
  have hS5 : phase1LocalStrictSourceReps G 5 = {0, 2} := by rw [hS_raw 5 (by decide)]; decide
  have hP0 : rawPhase3Targets G 0 = {3, 4, 5} := by rw [hP_raw 0 (by decide)]; decide
  have hP1 : rawPhase3Targets G 1 = {3, 4} := by rw [hP_raw 1 (by decide)]; decide
  have hP2 : rawPhase3Targets G 2 = {5} := by rw [hP_raw 2 (by decide)]; decide
  let E₁ : Finset (Fin 6 × Fin 6) := {(3, 0), (4, 1), (5, 2)}
  let E₂ : Finset (Fin 6 × Fin 6) := {(2, 0)}
  let E' : Finset (Fin 6 × Fin 6) := {(3, 0), (4, 1), (5, 2), (2, 0)}
  have hstep1 : originalProtocolRoundStep G E₁ := by
    let c₃ : Fin 6 → Fin 6 := fun s ↦ if s = 0 then 3 else if s = 1 then 4 else 5
    let c₄ : Fin 6 → Fin 6 := fun t ↦ if t = 3 then 0 else if t = 4 then 1 else 2
    have hQ : rawPhase4Received G c₃ 3 = {0} ∧ rawPhase4Received G c₃ 4 = {1} ∧
        rawPhase4Received G c₃ 5 = {2} := by
      refine ⟨?_, ?_, ?_⟩ <;> · rw [finBip_rawPhase4Received_eq (by decide) (by decide)]; decide
    refine ⟨c₃, c₄, ?_, ?_, ?_⟩
    · intro s hs _; rw [hG_srcReps] at hs
      fin_cases s <;> simp [c₃, hP0, hP1, hP2, hS3, hS4, hS5] at hs ⊢
    · intro t ht ⟨s, hsQ, hsP⟩; rw [hG_tgtReps] at ht
      rcases mem_insert.mp ht with rfl | ht'
      · rw [hQ.1]; simp [c₄, hP0]
      · rcases mem_insert.mp ht' with rfl | ht''
        · rw [hQ.2.1]; simp [c₄, hP1]
        · rw [mem_singleton.mp ht'', hQ.2.2, mem_singleton] at hsQ; subst hsQ; simp [hP2] at hsP
    · have hdir := fin_rawPhase3DirectEdges_empty (D := G) fun s hs ↦ by
        rw [hG_srcReps] at hs; fin_cases s <;> simp at hs
        exacts [⟨3, by simp [hP0], by simp [hS3]⟩, ⟨3, by simp [hP1], by simp [hS3]⟩,
          ⟨5, by simp [hP2], by simp [hS5]⟩]
      have h4_3 : rawPhase4Edges G c₃ c₄ 3 = {(3, 0)} := by
        rw [fin_rawPhase4Edges_choice (by rw [hQ.1]; exact mem_singleton_self 0) (by simp [hP0])]
        simp [c₄]
      have h4_4 : rawPhase4Edges G c₃ c₄ 4 = {(4, 1)} := by
        rw [fin_rawPhase4Edges_choice (by rw [hQ.2.1]; exact mem_singleton_self 1) (by simp [hP1])]
        simp [c₄]
      have h4_5 := fin_rawPhase4Edges_else_singleton hQ.2.2 (by simp [hP2]) (c₄ := c₄)
      rw [hdir, hG_tgtReps, empty_union]; ext ⟨a, b⟩
      simp only [mem_biUnion, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left,
        h4_3, h4_4, h4_5, E₁]
  let G₁ := G ⊔ Digraph.ofArcSet (E₁ : Set (Fin 6 × Fin 6))
  have hG₁_adj : ∀ u v : Fin 6, G₁.Adj u v ↔
      (u, v) ∈ S ∨ (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 1) ∨ (u = 5 ∧ v = 2) := fun u v ↦ by
    simp [G₁, E₁, Digraph.sup_adj, Digraph.ofArcSet_adj, hG_adj, Prod.mk.injEq]
  have hG₁_src0 : (G₁.toSCC 0).carrier = ({0, 1, 3, 4} : Finset (Fin 6)) ∧
      (G₁.toSCC 0).IsStrictSource ∧
      agentIdMin (G₁.toSCC 0).finset (G₁.toSCC 0).finset_nonempty = 0 := by
    have h04 : G₁.Adj 0 4 := (hG₁_adj 0 4).mpr (by decide)
    have h41 : G₁.Adj 4 1 := (hG₁_adj 4 1).mpr (by decide)
    have h13 : G₁.Adj 1 3 := (hG₁_adj 1 3).mpr (by decide)
    have h30 : G₁.Adj 3 0 := (hG₁_adj 3 0).mpr (by decide)
    exact fin_closed_source_scc (C := {0, 1, 3, 4}) (a := 0) (vout := 5) (by decide)
      (fun x _ ↦ Fin.zero_le x) (fun v hv u huv ↦ by
        rw [hG₁_adj] at huv
        exact (by decide : ∀ v ∈ ({0, 1, 3, 4} : Finset (Fin 6)), ∀ u : Fin 6,
          ((u, v) ∈ S ∨ (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 1) ∨ (u = 5 ∧ v = 2)) →
          u ∈ ({0, 1, 3, 4} : Finset (Fin 6))) v hv u huv)
      (fun x hx ↦ by
        fin_cases x <;> simp at hx
        exacts [⟨.refl, .refl⟩,
          ⟨(ReflTransGen.single h13).tail h30, (ReflTransGen.single h04).tail h41⟩,
          ⟨.single h30, .single ((hG₁_adj 0 3).mpr (by decide))⟩,
          ⟨((ReflTransGen.single h41).tail h13).tail h30, .single h04⟩])
      ((hG₁_adj 0 5).mpr (by decide)) (by decide)
  have hG₁_sink2 := isStrictSink_closed_pair (by decide : (2 : Fin 6) < 5)
    ((hG₁_adj 2 5).mpr (by decide)) ((hG₁_adj 5 2).mpr (by decide)) (fun u hu v huv ↦ by
      rw [hG₁_adj] at huv
      exact (by decide : ∀ u ∈ ({2, 5} : Finset (Fin 6)), ∀ v : Fin 6,
        ((u, v) ∈ S ∨ (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 1) ∨ (u = 5 ∧ v = 2)) →
        v ∈ ({2, 5} : Finset (Fin 6))) u hu v huv)
    (by simp) (.inr ((hG₁_adj 0 5).mpr (by decide)))
  have hG₁_ns : ¬ G₁.IsStronglyConnected := fun hsc ↦ by
    have h0m := hG₁_sink2.2.1.1.mem_carrier_of_reflTransGen rfl (hsc 2 0)
    rw [hG₁_sink2.1] at h0m; simp at h0m
  have hG₁_eq0 : ∀ x ∈ ({0, 1, 3, 4} : Finset (Fin 6)), G₁.toSCC x = G₁.toSCC 0 :=
    fun x hx ↦ (hG₁_src0.1 ▸ mem_coe.mpr hx : x ∈ (G₁.toSCC 0).carrier)
  have hG₁_eq2 : G₁.toSCC 5 = G₁.toSCC 2 :=
    (hG₁_sink2.1 ▸ .inr rfl : (5 : Fin 6) ∈ (G₁.toSCC 2).carrier)
  have hG₁_srcReps : digraphSourceReps G₁ = {0} :=
    eq_singleton_of_mem_of_forall_ne
      (mem_digraphSourceReps_iff.mpr ⟨hG₁_src0.2.1, hG₁_src0.2.2.symm⟩) fun s hne h ↦ by
        have hm := mem_digraphSourceReps_iff.mp h; fin_cases s
        exacts [hne rfl,
          fin_not_min_of_scc_eq (hG₁_eq0 1 (by decide)) hG₁_src0.2.2 (by decide) hm.2,
          not_src_of_sink hG₁_sink2.2.1.1 hm.1,
          fin_not_min_of_scc_eq (hG₁_eq0 3 (by decide)) hG₁_src0.2.2 (by decide) hm.2,
          fin_not_min_of_scc_eq (hG₁_eq0 4 (by decide)) hG₁_src0.2.2 (by decide) hm.2,
          not_src_of_sink (hG₁_eq2 ▸ hG₁_sink2.2.1.1) hm.1]
  have hG₁_tgtReps : digraphTargetReps G₁ = {2} :=
    eq_singleton_of_mem_of_forall_ne
      (mem_digraphTargetReps_iff.mpr ⟨hG₁_sink2.2.1, hG₁_sink2.2.2.symm⟩) fun t hne h ↦ by
        have hm := mem_digraphTargetReps_iff.mp h; fin_cases t
        exacts [not_sink_of_src hG₁_src0.2.1.1 hm.1,
          not_sink_of_src (hG₁_eq0 1 (by decide) ▸ hG₁_src0.2.1.1) hm.1, hne rfl,
          not_sink_of_src (hG₁_eq0 3 (by decide) ▸ hG₁_src0.2.1.1) hm.1,
          not_sink_of_src (hG₁_eq0 4 (by decide) ▸ hG₁_src0.2.1.1) hm.1,
          fin_not_min_of_scc_eq hG₁_eq2 hG₁_sink2.2.2 (by decide) hm.2]
  have hG₁_S2 : phase1LocalStrictSourceReps G₁ 2 = {0} :=
    eq_singleton_of_mem_of_forall_ne (mem_phase1LocalStrictSourceReps_iff.mpr ⟨hG₁_src0.2.1,
        Digraph.toSCC_le_iff.mpr ((ReflTransGen.single ((hG₁_adj 0 5).mpr (by decide))).tail
          ((hG₁_adj 5 2).mpr (by decide))), hG₁_src0.2.2.symm⟩)
      fun s hne hs ↦ hne (mem_singleton.mp
        (hG₁_srcReps ▸ phase1LocalStrictSourceReps_subset_digraphSourceReps G₁ 2 hs))
  have hstep2 : originalProtocolRoundStep G₁ E₂ := by
    convert unique_source_round_step hG₁_srcReps hG₁_tgtReps
      (fun t ht ↦ by rw [mem_singleton.mp ht]; exact hG₁_S2)
    ext ⟨a, b⟩; simp [E₂]
  let G₂ := G₁ ⊔ Digraph.ofArcSet (E₂ : Set (Fin 6 × Fin 6))
  have hG₂_sc : G₂.IsStronglyConnected := by
    have h04 : G₂.Adj 0 4 := Or.inl ((hG₁_adj 0 4).mpr (by decide))
    have h41 : G₂.Adj 4 1 := Or.inl ((hG₁_adj 4 1).mpr (by decide))
    have h13 : G₂.Adj 1 3 := Or.inl ((hG₁_adj 1 3).mpr (by decide))
    have h30 : G₂.Adj 3 0 := Or.inl ((hG₁_adj 3 0).mpr (by decide))
    have h05 : G₂.Adj 0 5 := Or.inl ((hG₁_adj 0 5).mpr (by decide))
    have h52 : G₂.Adj 5 2 := Or.inl ((hG₁_adj 5 2).mpr (by decide))
    have h20 : G₂.Adj 2 0 := Or.inr ((Digraph.ofArcSet_adj _ _ _).mpr (by simp [E₂]))
    have h10 := (ReflTransGen.single h13).tail h30
    refine fin_stronglyConnected_via 0 (fun x ↦ by
      fin_cases x; exacts [.refl, h10, .single h20, .single h30,
        (ReflTransGen.single h41).trans h10, (ReflTransGen.single h52).tail h20])
      (fun y ↦ by
        fin_cases y; exacts [.refl, (ReflTransGen.single h04).tail h41,
          (ReflTransGen.single h05).tail h52,
          .single (Or.inl ((hG₁_adj 0 3).mpr (by decide))), .single h04, .single h05])
  have hG_ns : ¬ G.IsStronglyConnected := fun hsc ↦ by
    have h0 := (Digraph.augmentationNumber_eq_zero_iff_isStronglyConnected hW).mpr hsc; omega
  have hadds : originalProtocolAdds G 2 E' := by
    refine ⟨hG_ns, E₁, E₂, hstep1, ⟨hG₁_ns, E₂, ∅, hstep2, ⟨hG₂_sc, rfl⟩, by simp⟩, ?_⟩
    ext ⟨a, b⟩; simp only [mem_union, E₁, E₂, E', mem_insert, mem_singleton]; tauto
  have hcard : E'.card = 4 := by decide
  exact ⟨G, E', by simp [G, S], hW, hG_aug, hadds, rfl, hcard,
    by omega, fun hsol ↦ by have := lemma_s_t hW hsol; omega⟩

/-- **Original protocol counterexample (`Fin 7`, premature Phase 4 `Else` branch)**: on the
7-vertex weakly connected digraph `{(0,4),(1,4),(1,5),(1,6),(2,5),(3,6)}` with
`augmentationNumber = 4` and `targetSCCCount = 3`, a valid two-round execution triggers Phase 4's
`Else` branch at targets `4` and `5` in Round 1 despite `targetSCCCount = 3 > 1`, adding 5 edges
`{(4,0),(5,2),(6,1),(0,3),(2,3)}`, so `E'.card = 5 ≠ 4` and `E'` is not an MCDAP solution. -/
theorem th_sound_original_fin7_else_counterexample :
    ∃ (G : Digraph (Fin 7)) (E' : Finset (Fin 7 × Fin 7)),
      G = Digraph.ofArcSet {(0, 4), (1, 4), (1, 5), (1, 6), (2, 5), (3, 6)} ∧
      G.IsWeaklyConnected ∧ G.augmentationNumber = 4 ∧ G.targetSCCCount = 3 ∧
      (∃ choice₃ : Fin 7 → Fin 7,
        (∀ s ∈ digraphSourceReps G,
          (∃ t ∈ rawPhase3Targets G s, 1 < (phase1LocalStrictSourceReps G t).card) →
          choice₃ s ∈ rawPhase3Targets G s ∧
            1 < (phase1LocalStrictSourceReps G (choice₃ s)).card) ∧
        (rawPhase4Received G choice₃ 4).Nonempty ∧
        (∀ s ∈ rawPhase4Received G choice₃ 4, (rawPhase3Targets G s).card ≤ 1) ∧
        (rawPhase4Received G choice₃ 5).Nonempty ∧
        (∀ s ∈ rawPhase4Received G choice₃ 5, (rawPhase3Targets G s).card ≤ 1)) ∧
      originalProtocolAdds G 2 E' ∧ E' = {(4, 0), (5, 2), (6, 1), (0, 3), (2, 3)} ∧
      E'.card = 5 ∧ E'.card ≠ G.augmentationNumber ∧ ¬ isMCDAPSolution G E' := by
  classical
  let S : Finset (Fin 7 × Fin 7) := {(0, 4), (1, 4), (1, 5), (1, 6), (2, 5), (3, 6)}
  let G : Digraph (Fin 7) := Digraph.ofArcSet (S : Set (Fin 7 × Fin 7))
  have hG_adj : ∀ u v : Fin 7, G.Adj u v ↔ (u, v) ∈ S := fun u v ↦
    Digraph.ofArcSet_adj (S : Set (Fin 7 × Fin 7)) u v
  have hW : G.IsWeaklyConnected := ⟨fun u v ↦ by
    have hadj : ∀ a b : Fin 7, a ≠ b → (a, b) ∈ S → G.toSimpleGraphInclusive.Adj a b :=
      fun a b hne h ↦ ⟨hne, .inl ((hG_adj a b).mpr h)⟩
    have h1 : ∀ x : Fin 7, G.toSimpleGraphInclusive.Reachable x 1 := fun x ↦ by
      fin_cases x; exacts [
        (hadj 0 4 (by decide) (by decide)).reachable.trans
          (hadj 1 4 (by decide) (by decide)).reachable.symm, .rfl,
        (hadj 2 5 (by decide) (by decide)).reachable.trans
          (hadj 1 5 (by decide) (by decide)).reachable.symm,
        (hadj 3 6 (by decide) (by decide)).reachable.trans
          (hadj 1 6 (by decide) (by decide)).reachable.symm,
        (hadj 1 4 (by decide) (by decide)).reachable.symm,
        (hadj 1 5 (by decide) (by decide)).reachable.symm,
        (hadj 1 6 (by decide) (by decide)).reachable.symm]
    exact (h1 u).trans (h1 v).symm⟩
  obtain ⟨hsrc_raw, htgt_raw, hS_raw, hP_raw⟩ := finBip_props S (by decide) (by decide)
  have hG_srcReps : digraphSourceReps G = {0, 1, 2, 3} := by rw [hsrc_raw]; decide
  have hG_tgtReps : digraphTargetReps G = {4, 5, 6} := by rw [htgt_raw]; decide
  have hG_beta : G.targetSCCCount = 3 := by rw [← card_digraphTargetReps G, hG_tgtReps]; decide
  have hG_aug : G.augmentationNumber = 4 := by
    rw [Digraph.augmentationNumber_def, ← card_digraphSourceReps G, ← card_digraphTargetReps G,
      hG_srcReps, hG_tgtReps]; decide
  have hS4 : phase1LocalStrictSourceReps G 4 = {0, 1} := by rw [hS_raw 4 (by decide)]; decide
  have hS5 : phase1LocalStrictSourceReps G 5 = {1, 2} := by rw [hS_raw 5 (by decide)]; decide
  have hS6 : phase1LocalStrictSourceReps G 6 = {1, 3} := by rw [hS_raw 6 (by decide)]; decide
  have hP0 : rawPhase3Targets G 0 = {4} := by rw [hP_raw 0 (by decide)]; decide
  have hP1 : rawPhase3Targets G 1 = {4, 5, 6} := by rw [hP_raw 1 (by decide)]; decide
  have hP2 : rawPhase3Targets G 2 = {5} := by rw [hP_raw 2 (by decide)]; decide
  have hP3 : rawPhase3Targets G 3 = {6} := by rw [hP_raw 3 (by decide)]; decide
  let c₃ : Fin 7 → Fin 7 := fun s ↦ if s = 0 then 4 else if s = 2 then 5 else 6
  have hc₃_valid : ∀ s ∈ digraphSourceReps G,
      (∃ t ∈ rawPhase3Targets G s, 1 < (phase1LocalStrictSourceReps G t).card) →
      c₃ s ∈ rawPhase3Targets G s ∧ 1 < (phase1LocalStrictSourceReps G (c₃ s)).card := by
    intro s hs _; rw [hG_srcReps] at hs
    fin_cases s <;> simp [c₃, hP0, hP1, hP2, hP3, hS4, hS5, hS6] at hs ⊢
  have hQ4 : rawPhase4Received G c₃ 4 = {0} := by
    rw [finBip_rawPhase4Received_eq (by decide) (by decide)]; decide
  have hQ5 : rawPhase4Received G c₃ 5 = {2} := by
    rw [finBip_rawPhase4Received_eq (by decide) (by decide)]; decide
  have hQ6 : rawPhase4Received G c₃ 6 = {1, 3} := by
    rw [finBip_rawPhase4Received_eq (by decide) (by decide)]; decide
  have hElseWitness : ∃ choice₃ : Fin 7 → Fin 7,
      (∀ s ∈ digraphSourceReps G,
        (∃ t ∈ rawPhase3Targets G s, 1 < (phase1LocalStrictSourceReps G t).card) →
        choice₃ s ∈ rawPhase3Targets G s ∧
          1 < (phase1LocalStrictSourceReps G (choice₃ s)).card) ∧
      (rawPhase4Received G choice₃ 4).Nonempty ∧
      (∀ s ∈ rawPhase4Received G choice₃ 4, (rawPhase3Targets G s).card ≤ 1) ∧
      (rawPhase4Received G choice₃ 5).Nonempty ∧
      (∀ s ∈ rawPhase4Received G choice₃ 5, (rawPhase3Targets G s).card ≤ 1) := by
    refine ⟨c₃, hc₃_valid, by rw [hQ4]; exact singleton_nonempty 0,
      fun s hs ↦ by rw [hQ4, mem_singleton] at hs; subst hs; simp [hP0],
      by rw [hQ5]; exact singleton_nonempty 2,
      fun s hs ↦ by rw [hQ5, mem_singleton] at hs; subst hs; simp [hP2]⟩
  let E₁ : Finset (Fin 7 × Fin 7) := {(4, 0), (5, 2), (6, 1)}
  let E₂ : Finset (Fin 7 × Fin 7) := {(0, 3), (2, 3)}
  let E' : Finset (Fin 7 × Fin 7) := {(4, 0), (5, 2), (6, 1), (0, 3), (2, 3)}
  have hstep1 : originalProtocolRoundStep G E₁ := by
    let c₄ : Fin 7 → Fin 7 := fun _ ↦ 1
    refine ⟨c₃, c₄, hc₃_valid, ?_, ?_⟩
    · intro t ht ⟨s, hsQ, hsP⟩; rw [hG_tgtReps] at ht
      rcases mem_insert.mp ht with rfl | ht'
      · rw [hQ4, mem_singleton] at hsQ; subst hsQ; simp [hP0] at hsP
      · rcases mem_insert.mp ht' with rfl | ht''
        · rw [hQ5, mem_singleton] at hsQ; subst hsQ; simp [hP2] at hsP
        · rw [mem_singleton.mp ht'', hQ6]; exact ⟨by simp [c₄], by simp [c₄, hP1]⟩
    · have hdir := fin_rawPhase3DirectEdges_empty (D := G) fun s hs ↦ by
        rw [hG_srcReps] at hs; fin_cases s <;> simp at hs
        exacts [⟨4, by simp [hP0], by simp [hS4]⟩, ⟨4, by simp [hP1], by simp [hS4]⟩,
          ⟨5, by simp [hP2], by simp [hS5]⟩, ⟨6, by simp [hP3], by simp [hS6]⟩]
      have h4_4 := fin_rawPhase4Edges_else_singleton hQ4 (by simp [hP0]) (c₄ := c₄)
      have h4_5 := fin_rawPhase4Edges_else_singleton hQ5 (by simp [hP2]) (c₄ := c₄)
      have h4_6 : rawPhase4Edges G c₃ c₄ 6 = {(6, 1)} :=
        fin_rawPhase4Edges_choice (by rw [hQ6]; exact mem_insert_self 1 _) (by simp [hP1])
      rw [hdir, hG_tgtReps, empty_union]; ext ⟨a, b⟩
      simp only [mem_biUnion, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left,
        h4_4, h4_5, h4_6, E₁]
  let G₁ := G ⊔ Digraph.ofArcSet (E₁ : Set (Fin 7 × Fin 7))
  have hG₁_adj : ∀ u v : Fin 7, G₁.Adj u v ↔
      (u, v) ∈ S ∨ (u = 4 ∧ v = 0) ∨ (u = 5 ∧ v = 2) ∨ (u = 6 ∧ v = 1) := fun u v ↦ by
    simp [G₁, E₁, Digraph.sup_adj, Digraph.ofArcSet_adj, hG_adj, Prod.mk.injEq]
  have hG₁_src3 : (G₁.toSCC 3).carrier = {3} ∧ (G₁.toSCC 3).IsStrictSource ∧
      agentIdMin (G₁.toSCC 3).finset (G₁.toSCC 3).finset_nonempty = 3 := by
    have h3s : G₁.IsSource 3 := fun u hu ↦ by rw [hG₁_adj] at hu; revert u hu; decide
    have hcar := toSCC_carrier_singleton_of_isSource h3s
    have hf3 : (G₁.toSCC 3).finset = {3} := by
      ext y; rw [Digraph.SCC.mem_finset, ← Digraph.SCC.mem_carrier, hcar]; simp
    exact ⟨hcar, toSCC_isStrictSource_of_isSource_of_adj h3s ((hG₁_adj 3 6).mpr (by decide))
      (fun h ↦ by have hm : (6 : Fin 7) ∈ (G₁.toSCC 3).carrier := h; rw [hcar] at hm; simp at hm),
      by simp only [hf3, agentIdMin_singleton]⟩
  have hG₁_sink0 := isStrictSink_closed_pair (by decide : (0 : Fin 7) < 4)
    ((hG₁_adj 0 4).mpr (by decide)) ((hG₁_adj 4 0).mpr (by decide)) (fun u hu v huv ↦ by
      rw [hG₁_adj] at huv
      exact (by decide : ∀ u ∈ ({0, 4} : Finset (Fin 7)), ∀ v : Fin 7,
        ((u, v) ∈ S ∨ (u = 4 ∧ v = 0) ∨ (u = 5 ∧ v = 2) ∨ (u = 6 ∧ v = 1)) →
        v ∈ ({0, 4} : Finset (Fin 7))) u hu v huv)
    (by simp) (.inr ((hG₁_adj 1 4).mpr (by decide)))
  have hG₁_sink2 := isStrictSink_closed_pair (by decide : (2 : Fin 7) < 5)
    ((hG₁_adj 2 5).mpr (by decide)) ((hG₁_adj 5 2).mpr (by decide)) (fun u hu v huv ↦ by
      rw [hG₁_adj] at huv
      exact (by decide : ∀ u ∈ ({2, 5} : Finset (Fin 7)), ∀ v : Fin 7,
        ((u, v) ∈ S ∨ (u = 4 ∧ v = 0) ∨ (u = 5 ∧ v = 2) ∨ (u = 6 ∧ v = 1)) →
        v ∈ ({2, 5} : Finset (Fin 7))) u hu v huv)
    (by simp) (.inr ((hG₁_adj 1 5).mpr (by decide)))
  have hG₁_ns : ¬ G₁.IsStronglyConnected := fun hsc ↦ by
    have h3m := hG₁_sink0.2.1.1.mem_carrier_of_reflTransGen rfl (hsc 0 3)
    rw [hG₁_sink0.1] at h3m; simp at h3m
  have hG₁_mixed16 : (G₁.toSCC 1).carrier = {1, 6} ∧ ¬ (G₁.toSCC 1).IsSource ∧
      ¬ (G₁.toSCC 1).IsSink := by
    have hcar : (G₁.toSCC 1).carrier = {1, 6} := by
      ext x; simp only [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨hx1, h1x⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ ⟨.refl, .refl⟩) (fun h ↦ h ▸
        ⟨.single ((hG₁_adj 6 1).mpr (by decide)), .single ((hG₁_adj 1 6).mpr (by decide))⟩)⟩
      fin_cases x
      · have hm := hG₁_sink0.2.1.1.mem_carrier_of_reflTransGen rfl hx1
        rw [hG₁_sink0.1] at hm; simp at hm
      · exact .inl rfl
      · have hm := hG₁_sink2.2.1.1.mem_carrier_of_reflTransGen rfl hx1
        rw [hG₁_sink2.1] at hm; simp at hm
      · have hm := hG₁_src3.2.1.1.mem_carrier_of_reflTransGen rfl h1x
        rw [hG₁_src3.1] at hm; simp at hm
      · have hm := hG₁_sink0.2.1.1.mem_carrier_of_reflTransGen
          (by rw [hG₁_sink0.1]; exact .inr rfl) hx1
        rw [hG₁_sink0.1] at hm; simp at hm
      · have hm := hG₁_sink2.2.1.1.mem_carrier_of_reflTransGen
          (by rw [hG₁_sink2.1]; exact .inr rfl) hx1
        rw [hG₁_sink2.1] at hm; simp at hm
      · exact .inr rfl
    refine ⟨hcar, fun hsrc ↦ ?_, fun hsink ↦ ?_⟩
    · have hm := hsrc.mem_carrier_of_adj (by rw [hcar]; exact .inr rfl)
        ((hG₁_adj 3 6).mpr (by decide))
      rw [hcar] at hm; simp at hm
    · have hm := hsink.mem_carrier_of_adj rfl ((hG₁_adj 1 4).mpr (by decide))
      rw [hcar] at hm; simp at hm
  have hG₁_eq0 : G₁.toSCC 4 = G₁.toSCC 0 :=
    (hG₁_sink0.1 ▸ .inr rfl : (4 : Fin 7) ∈ (G₁.toSCC 0).carrier)
  have hG₁_eq2 : G₁.toSCC 5 = G₁.toSCC 2 :=
    (hG₁_sink2.1 ▸ .inr rfl : (5 : Fin 7) ∈ (G₁.toSCC 2).carrier)
  have hG₁_eq1 : G₁.toSCC 6 = G₁.toSCC 1 :=
    (hG₁_mixed16.1 ▸ .inr rfl : (6 : Fin 7) ∈ (G₁.toSCC 1).carrier)
  have hG₁_srcReps : digraphSourceReps G₁ = {3} :=
    eq_singleton_of_mem_of_forall_ne
      (mem_digraphSourceReps_iff.mpr ⟨hG₁_src3.2.1, hG₁_src3.2.2.symm⟩) fun s hne h ↦ by
        have hm := (mem_digraphSourceReps_iff.mp h).1; fin_cases s
        exacts [not_src_of_sink hG₁_sink0.2.1.1 hm, hG₁_mixed16.2.1 hm.1,
          not_src_of_sink hG₁_sink2.2.1.1 hm, hne rfl,
          not_src_of_sink (hG₁_eq0 ▸ hG₁_sink0.2.1.1) hm,
          not_src_of_sink (hG₁_eq2 ▸ hG₁_sink2.2.1.1) hm, hG₁_mixed16.2.1 (hG₁_eq1 ▸ hm.1)]
  have hG₁_tgtReps : digraphTargetReps G₁ = {0, 2} := by
    ext t; rw [mem_digraphTargetReps_iff]; fin_cases t
    exacts [iff_of_true ⟨hG₁_sink0.2.1, hG₁_sink0.2.2.symm⟩ (by decide),
      iff_of_false (fun h ↦ hG₁_mixed16.2.2 h.1.1) (by decide),
      iff_of_true ⟨hG₁_sink2.2.1, hG₁_sink2.2.2.symm⟩ (by decide),
      iff_of_false (fun h ↦ not_sink_of_src hG₁_src3.2.1.1 h.1) (by decide),
      iff_of_false (fun h ↦ fin_not_min_of_scc_eq hG₁_eq0 hG₁_sink0.2.2 (by decide) h.2)
        (by decide),
      iff_of_false (fun h ↦ fin_not_min_of_scc_eq hG₁_eq2 hG₁_sink2.2.2 (by decide) h.2)
        (by decide),
      iff_of_false (fun h ↦ hG₁_mixed16.2.2 (hG₁_eq1 ▸ h.1.1)) (by decide)]
  have hG₁_r0 : ReflTransGen G₁.Adj 3 0 :=
    (((ReflTransGen.single ((hG₁_adj 3 6).mpr (by decide))).tail
      ((hG₁_adj 6 1).mpr (by decide))).tail
      ((hG₁_adj 1 4).mpr (by decide))).tail ((hG₁_adj 4 0).mpr (by decide))
  have hG₁_r2 : ReflTransGen G₁.Adj 3 2 :=
    (((ReflTransGen.single ((hG₁_adj 3 6).mpr (by decide))).tail
      ((hG₁_adj 6 1).mpr (by decide))).tail
      ((hG₁_adj 1 5).mpr (by decide))).tail ((hG₁_adj 5 2).mpr (by decide))
  have hG₁_S0 : phase1LocalStrictSourceReps G₁ 0 = {3} :=
    eq_singleton_of_mem_of_forall_ne (mem_phase1LocalStrictSourceReps_iff.mpr
        ⟨hG₁_src3.2.1, Digraph.toSCC_le_iff.mpr hG₁_r0, hG₁_src3.2.2.symm⟩)
      fun s hne hs ↦ hne (mem_singleton.mp
        (hG₁_srcReps ▸ phase1LocalStrictSourceReps_subset_digraphSourceReps G₁ 0 hs))
  have hG₁_S2 : phase1LocalStrictSourceReps G₁ 2 = {3} :=
    eq_singleton_of_mem_of_forall_ne (mem_phase1LocalStrictSourceReps_iff.mpr
        ⟨hG₁_src3.2.1, Digraph.toSCC_le_iff.mpr hG₁_r2, hG₁_src3.2.2.symm⟩)
      fun s hne hs ↦ hne (mem_singleton.mp
        (hG₁_srcReps ▸ phase1LocalStrictSourceReps_subset_digraphSourceReps G₁ 2 hs))
  have hstep2 : originalProtocolRoundStep G₁ E₂ := by
    convert unique_source_round_step hG₁_srcReps hG₁_tgtReps (fun t ht ↦ by
      rcases mem_insert.mp ht with rfl | ht'
      · exact hG₁_S0
      · rw [mem_singleton.mp ht']; exact hG₁_S2)
    ext ⟨a, b⟩; simp [E₂]
  let G₂ := G₁ ⊔ Digraph.ofArcSet (E₂ : Set (Fin 7 × Fin 7))
  have hG₂_sc : G₂.IsStronglyConnected := by
    have h03 : G₂.Adj 0 3 := Or.inr ((Digraph.ofArcSet_adj _ _ _).mpr (by simp [E₂]))
    have h23 : G₂.Adj 2 3 := Or.inr ((Digraph.ofArcSet_adj _ _ _).mpr (by simp [E₂]))
    have h36 : G₂.Adj 3 6 := Or.inl ((hG₁_adj 3 6).mpr (by decide))
    have h61 : G₂.Adj 6 1 := Or.inl ((hG₁_adj 6 1).mpr (by decide))
    have h14 : G₂.Adj 1 4 := Or.inl ((hG₁_adj 1 4).mpr (by decide))
    have h40 : G₂.Adj 4 0 := Or.inl ((hG₁_adj 4 0).mpr (by decide))
    have h15 : G₂.Adj 1 5 := Or.inl ((hG₁_adj 1 5).mpr (by decide))
    have h52 : G₂.Adj 5 2 := Or.inl ((hG₁_adj 5 2).mpr (by decide))
    refine fin_stronglyConnected_via 3 (fun x ↦ by
      fin_cases x; exacts [.single h03, (ReflTransGen.single h14).tail h40 |>.tail h03, .single h23,
        .refl, (ReflTransGen.single h40).tail h03, (ReflTransGen.single h52).tail h23,
        (ReflTransGen.single h61).trans ((ReflTransGen.single h14).tail h40 |>.tail h03)])
      (fun y ↦ by
        fin_cases y; exacts [((ReflTransGen.single h36).tail h61).tail h14 |>.tail h40,
          (ReflTransGen.single h36).tail h61,
          ((ReflTransGen.single h36).tail h61).tail h15 |>.tail h52, .refl,
          (ReflTransGen.single h36).tail h61 |>.tail h14,
          (ReflTransGen.single h36).tail h61 |>.tail h15, .single h36])
  have hG_ns : ¬ G.IsStronglyConnected := fun hsc ↦ by
    have h0 := (Digraph.augmentationNumber_eq_zero_iff_isStronglyConnected hW).mpr hsc; omega
  have hadds : originalProtocolAdds G 2 E' := by
    refine ⟨hG_ns, E₁, E₂, hstep1, ⟨hG₁_ns, E₂, ∅, hstep2, ⟨hG₂_sc, rfl⟩, by simp⟩, ?_⟩
    ext ⟨a, b⟩; simp only [mem_union, E₁, E₂, E', mem_insert, mem_singleton]; tauto
  have hcard : E'.card = 5 := by decide
  exact ⟨G, E', by simp [G, S], hW, hG_aug, hG_beta, hElseWitness, hadds,
    rfl, hcard, by omega, fun hsol ↦ by have := lemma_s_t hW hsol; omega⟩

end OriginalProtocolCounterexamples

end Papers.arxiv_2411_06880
