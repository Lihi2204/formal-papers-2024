module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyue Liu, Jingze Li, Mathieu Dahan,
   Benoit Montreuil, "Multi-Period Stochastic Logistic Hub Capacity Planning for Relay
   Transportation", arXiv:2406.16010 (v1), https://arxiv.org/abs/2406.16010. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16010.Encoding
public import PaperLib.Computability.Complexity.SetCover

import Mathlib.Tactic.FinCases

/-!
# Unconditional $\mathrm{NP}$-Hardness of Multi-Period Stochastic Hub Capacity Planning

Formalizes the unconditional $\mathrm{NP}$-hardness of the multi-period stochastic logistic hub
capacity planning and relay routing decision problem (`mshcrpDecisionLanguage` and
`literalMSHCRPDecisionLanguage`) under standard Lean axioms for `arXiv:2406.16010v1`
(*Multi-Period Stochastic Logistic Hub Capacity Planning for Relay Transportation* by Xiaoyue Liu,
Jingze Li, Mathieu Dahan, and Benoit Montreuil):

1. Polynomial-time many-one reduction `setCoverToMSHCRP` mapping any `(SC, k)` in
   `Computability.SetCoverDecisionInstance` to a two-hop directed relay hub network (`0 → 1 + j
   → 1 + M + v`) with unit opening costs, throughput capacity `N`, and extra-capacity penalty
   `k + 1`.
2. Exact membership equivalences `setCoverToMSHCRP_mem_mshcrpDecisionLanguage_iff` and
   `setCoverToMSHCRP_mem_literalMSHCRPDecisionLanguage_iff` establishing soundness and
   completeness for both full node-balance (`IsMSHCRPFeasible`) and verbatim printed flow
   equations (`IsLiteralMSHCRPFeasible`).
3. Polynomial-time computability `computableInPolyTime_setCoverToMSHCRP`, many-one reductions
   `polyTimeManyOneReducible_setCover_mshcrp` and
   `polyTimeManyOneReducible_setCover_literalMSHCRP`, and unconditional $\mathrm{NP}$-hardness
   theorems `mshcrpDecisionLanguage_isNPHard` and `literalMSHCRPDecisionLanguage_isNPHard`.

## Source correspondence

Corresponds to `final_version.tex` (`arXiv:2406.16010v1`):
Abstract ($\mathrm{NP}$-hardness of MSHCRP) and `\label{Sec:model}`
(`\label{eq:1}`--`\label{eq:9}`). The Karp reduction `setCoverToMSHCRP` constructs a three-layer
relay DAG on which `origins`, `hubs`, and `destinations` partition the vertex set with
`inArcs = ∅` at origins and `outArcs = ∅` at destinations, so `mshcrpDecisionLanguage` and
`literalMSHCRPDecisionLanguage` coincide on all reduced instances.
-/

@[expose] public section

namespace Papers.arxiv_2406_16010

open Computability

/-! ### Polynomial-time Karp reduction from `SetCover` and $\mathrm{NP}$-hardness -/

/-- Two-hop directed relay hub instance associated with a Set Cover decision pair `(SC, k)`:
- Vertex `0` is the unique shipment origin;
- Vertices `1 + j` (`j : Fin SC.numSets`) are the `SC.numSets` candidate relay hubs;
- Vertices `1 + SC.numSets + v` (`v : Fin SC.numElems`) are the `SC.numElems` destinations;
- Directed arcs connect `0 → 1 + j` for every `j` and `1 + j → 1 + SC.numSets + v` whenever
  `v ∈ SC.sets j`. -/
def setCoverRelayInstance (SC : SetCoverInstance) (k : ℕ) : MSHCRPDecisionInstance :=
  let M := SC.numSets
  let N := SC.numElems
  let V := 1 + M + N
  let B := N + k + 2
  { numNodes := V
    numSeasonSteps := 0
    numCapLevels := 1
    numPeriods := 0
    numScenarios := 0
    entryBound := B
    origins := {⟨0, by omega⟩}
    destinations := Finset.univ.filter fun u : Fin V ↦ 1 + M ≤ u.1
    hubs := Finset.univ.filter fun u : Fin V ↦ 1 ≤ u.1 ∧ u.1 < 1 + M
    odPairs := Finset.univ.filter fun p : Fin V × Fin V ↦ p.1.1 = 0 ∧ 1 + M ≤ p.2.1
    arcs := Finset.univ.filter fun a : Fin V × Fin V ↦
      (a.1.1 = 0 ∧ 1 ≤ a.2.1 ∧ a.2.1 < 1 + M) ∨
        ∃ hj : 1 ≤ a.1.1 ∧ a.1.1 < 1 + M,
          ∃ hv : 1 + M ≤ a.2.1,
            (⟨a.2.1 - (1 + M), by omega⟩ : Fin N) ∈ SC.sets ⟨a.1.1 - 1, by omega⟩
    demand := fun _ _ _ o d ↦
      if o.1 = 0 ∧ 1 + M ≤ d.1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    travelTime := fun _ _ _ _ ↦ ⟨0, by omega⟩
    hubCost := fun h l₁ l₂ ↦
      if (1 ≤ h.1 ∧ h.1 < 1 + M) ∧ l₁.1 = 0 ∧ l₂.1 = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    flowUnitCost := ⟨0, by omega⟩
    extraCapPenalty := fun h ↦
      if 1 ≤ h.1 ∧ h.1 < 1 + M then ⟨k + 1, by omega⟩ else ⟨0, by omega⟩
    hubCap := fun h l ↦
      if (1 ≤ h.1 ∧ h.1 < 1 + M) ∧ l.1 = 1 then ⟨N, by omega⟩ else ⟨0, by omega⟩
    periodDaysMinusOne := 0
    probExtra := fun _ _ ↦ ⟨0, by omega⟩
    budget := k }

/-- Polynomial-time Karp reduction from `SetCoverDecisionInstance` to `MSHCRPDecisionInstance`. -/
def setCoverToMSHCRP (I : SetCoverDecisionInstance) : MSHCRPDecisionInstance :=
  setCoverRelayInstance I.1 I.2

lemma setCoverToMSHCRP_def (I : SetCoverDecisionInstance) :
    setCoverToMSHCRP I = setCoverRelayInstance I.1 I.2 := rfl

lemma setCoverRelayInstance_numNodes (SC : SetCoverInstance) (k : ℕ) :
    (setCoverRelayInstance SC k).numNodes = 1 + SC.numSets + SC.numElems := rfl

lemma setCoverRelayInstance_numSeasonSteps (SC : SetCoverInstance) (k : ℕ) :
    (setCoverRelayInstance SC k).numSeasonSteps = 0 := rfl

lemma setCoverRelayInstance_numCapLevels (SC : SetCoverInstance) (k : ℕ) :
    (setCoverRelayInstance SC k).numCapLevels = 1 := rfl

lemma setCoverRelayInstance_numPeriods (SC : SetCoverInstance) (k : ℕ) :
    (setCoverRelayInstance SC k).numPeriods = 0 := rfl

lemma setCoverRelayInstance_numScenarios (SC : SetCoverInstance) (k : ℕ) :
    (setCoverRelayInstance SC k).numScenarios = 0 := rfl

lemma setCoverRelayInstance_entryBound (SC : SetCoverInstance) (k : ℕ) :
    (setCoverRelayInstance SC k).entryBound = SC.numElems + k + 2 := rfl

lemma setCoverRelayInstance_periodDaysMinusOne (SC : SetCoverInstance) (k : ℕ) :
    (setCoverRelayInstance SC k).periodDaysMinusOne = 0 := rfl

lemma setCoverRelayInstance_budget (SC : SetCoverInstance) (k : ℕ) :
    (setCoverRelayInstance SC k).budget = k := rfl

lemma setCoverRelayInstance_toProgram_periodDays (SC : SetCoverInstance) (k : ℕ) :
    (setCoverRelayInstance SC k).toProgram.periodDays = 1 := by
  rw [MSHCRPDecisionInstance.toProgram_periodDays, setCoverRelayInstance_periodDaysMinusOne]
  norm_num

lemma setCoverRelayInstance_toProgram_flowUnitCost (SC : SetCoverInstance) (k : ℕ) :
    (setCoverRelayInstance SC k).toProgram.flowUnitCost = 0 := by
  rw [MSHCRPDecisionInstance.toProgram_flowUnitCost]
  change (((0 : Fin (SC.numElems + k + 2 + 1)) : ℕ) : ℝ) = 0
  norm_num

lemma setCoverRelayInstance_demand_apply (SC : SetCoverInstance) (k : ℕ)
    (t : Fin 1) (φ : Fin 1) (ω : Fin 1) (o d : Fin (1 + SC.numSets + SC.numElems)) :
    (setCoverRelayInstance SC k).demand t φ ω o d =
      if o.1 = 0 ∧ 1 + SC.numSets ≤ d.1 then
        ⟨1, by change 1 < SC.numElems + k + 2 + 1; omega⟩
      else ⟨0, by change 0 < SC.numElems + k + 2 + 1; omega⟩ := rfl

lemma setCoverRelayInstance_travelTime_apply (SC : SetCoverInstance) (k : ℕ)
    (t : Fin ((setCoverRelayInstance SC k).numSeasonSteps + 1))
    (φ : Fin ((setCoverRelayInstance SC k).numPeriods + 1))
    (ω : Fin ((setCoverRelayInstance SC k).numScenarios + 1))
    (a : Fin (setCoverRelayInstance SC k).numNodes ×
      Fin (setCoverRelayInstance SC k).numNodes) :
    (setCoverRelayInstance SC k).travelTime t φ ω a =
      ⟨0, by change 0 < SC.numElems + k + 2 + 1; omega⟩ := rfl

lemma setCoverRelayInstance_hubCost_apply (SC : SetCoverInstance) (k : ℕ)
    (h : Fin (1 + SC.numSets + SC.numElems)) (l₁ l₂ : Fin 2) :
    (setCoverRelayInstance SC k).hubCost h l₁ l₂ =
      if (1 ≤ h.1 ∧ h.1 < 1 + SC.numSets) ∧ l₁.1 = 0 ∧ l₂.1 = 1 then
        ⟨1, by change 1 < SC.numElems + k + 2 + 1; omega⟩
      else ⟨0, by change 0 < SC.numElems + k + 2 + 1; omega⟩ := rfl

lemma setCoverRelayInstance_extraCapPenalty_apply (SC : SetCoverInstance) (k : ℕ)
    (h : Fin (1 + SC.numSets + SC.numElems)) :
    (setCoverRelayInstance SC k).extraCapPenalty h =
      if 1 ≤ h.1 ∧ h.1 < 1 + SC.numSets then
        ⟨k + 1, by change k + 1 < SC.numElems + k + 2 + 1; omega⟩
      else ⟨0, by change 0 < SC.numElems + k + 2 + 1; omega⟩ := rfl

lemma setCoverRelayInstance_hubCap_apply (SC : SetCoverInstance) (k : ℕ)
    (h : Fin (1 + SC.numSets + SC.numElems)) (l : Fin 2) :
    (setCoverRelayInstance SC k).hubCap h l =
      if (1 ≤ h.1 ∧ h.1 < 1 + SC.numSets) ∧ l.1 = 1 then
        ⟨SC.numElems, by change SC.numElems < SC.numElems + k + 2 + 1; omega⟩
      else ⟨0, by change 0 < SC.numElems + k + 2 + 1; omega⟩ := rfl

lemma setCoverRelayInstance_probExtra_apply (SC : SetCoverInstance) (k : ℕ)
    (φ : Fin ((setCoverRelayInstance SC k).numPeriods + 1))
    (ω : Fin ((setCoverRelayInstance SC k).numScenarios + 1)) :
    (setCoverRelayInstance SC k).probExtra φ ω =
      ⟨0, by change 0 < SC.numElems + k + 2 + 1; omega⟩ := rfl

section SetCoverReductionProofs

/-- Unique shipment origin vertex `0` in `setCoverRelayInstance SC k`. -/
abbrev scOrig (SC : SetCoverInstance) (k : ℕ) :
    Fin (setCoverRelayInstance SC k).numNodes :=
  ⟨0, by dsimp [setCoverRelayInstance]; omega⟩

/-- Embedding of candidate set indices `Fin SC.numSets` into hub vertices `1 + j`. -/
def scHubEmb (SC : SetCoverInstance) (k : ℕ) :
    Fin SC.numSets ↪ Fin (setCoverRelayInstance SC k).numNodes :=
  ⟨fun j ↦ ⟨1 + j.1, by dsimp [setCoverRelayInstance]; omega⟩,
   fun _ _ h ↦ Fin.ext (by injection h with hv; omega)⟩

lemma scHubEmb_val (SC : SetCoverInstance) (k : ℕ) (j : Fin SC.numSets) :
    (scHubEmb SC k j).1 = 1 + j.1 := rfl

/-- Embedding of element indices `Fin SC.numElems` into destination vertices
`1 + SC.numSets + v`. -/
def scDestEmb (SC : SetCoverInstance) (k : ℕ) :
    Fin SC.numElems ↪ Fin (setCoverRelayInstance SC k).numNodes :=
  ⟨fun v ↦ ⟨1 + SC.numSets + v.1, by dsimp [setCoverRelayInstance]; omega⟩,
   fun _ _ h ↦ Fin.ext (by injection h with hv; omega)⟩

lemma hubs_setCoverRelayInstance (SC : SetCoverInstance) (k : ℕ) :
    (setCoverRelayInstance SC k).toProgram.net.hubs = Finset.univ.map (scHubEmb SC k) := by
  ext u
  rw [MSHCRPDecisionInstance.toProgram_net_hubs, Finset.mem_map]
  refine (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).trans ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨u.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    change 1 + (u.1 - 1) = u.1; omega
  · rintro ⟨j, _, rfl⟩
    change 1 ≤ 1 + j.1 ∧ 1 + j.1 < 1 + SC.numSets; omega

lemma odPairs_setCoverRelayInstance (SC : SetCoverInstance) (k : ℕ) :
    (setCoverRelayInstance SC k).toProgram.net.odPairs =
      Finset.univ.map ⟨fun v : Fin SC.numElems ↦ (scOrig SC k, scDestEmb SC k v),
        fun _ _ h ↦ (scDestEmb SC k).injective (Prod.mk.inj h).2⟩ := by
  ext ⟨o, d⟩
  rw [MSHCRPDecisionInstance.toProgram_net_odPairs, Finset.mem_map]
  refine (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).trans ?_
  constructor
  · rintro ⟨ho, hd⟩
    dsimp only at ho hd
    have hd2 : d.1 < 1 + SC.numSets + SC.numElems := d.2
    refine ⟨⟨d.1 - (1 + SC.numSets), by omega⟩, Finset.mem_univ _,
      Prod.ext (Fin.ext ho.symm) (Fin.ext ?_)⟩
    change 1 + SC.numSets + (d.1 - (1 + SC.numSets)) = d.1; omega
  · rintro ⟨v, _, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨rfl, by change 1 + SC.numSets ≤ 1 + SC.numSets + v.1; omega⟩

lemma mem_arcs_setCoverRelay (SC : SetCoverInstance) (k : ℕ)
    (u w : Fin (setCoverRelayInstance SC k).numNodes) :
    (u, w) ∈ (setCoverRelayInstance SC k).toProgram.net.arcs ↔
      (u.1 = 0 ∧ 1 ≤ w.1 ∧ w.1 < 1 + SC.numSets) ∨
        ∃ hj : 1 ≤ u.1 ∧ u.1 < 1 + SC.numSets,
          ∃ hv : 1 + SC.numSets ≤ w.1,
            (⟨w.1 - (1 + SC.numSets),
              by have hw2 : w.1 < 1 + SC.numSets + SC.numElems := w.2; omega⟩ : Fin SC.numElems) ∈
              SC.sets ⟨u.1 - 1, by omega⟩ := by
  rw [MSHCRPDecisionInstance.toProgram_net_arcs]
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

lemma inArcs_orig_setCoverRelayInstance (SC : SetCoverInstance) (k : ℕ) :
    (setCoverRelayInstance SC k).toProgram.net.inArcs (scOrig SC k) = ∅ := by
  ext ⟨u, w⟩
  rw [RelayNetwork.mem_inArcs_iff, mem_arcs_setCoverRelay]
  simp only [Finset.notMem_empty, iff_false, not_and]
  rintro (⟨_, h1, _⟩ | ⟨_, h2, _⟩) hw
  · have hw0 : w.1 = 0 := congrArg Fin.val hw; omega
  · have hw0 : w.1 = 0 := congrArg Fin.val hw; omega

lemma outArcs_orig_setCoverRelayInstance (SC : SetCoverInstance) (k : ℕ) :
    (setCoverRelayInstance SC k).toProgram.net.outArcs (scOrig SC k) =
      Finset.univ.map ⟨fun j : Fin SC.numSets ↦ (scOrig SC k, scHubEmb SC k j),
        fun _ _ h ↦ (scHubEmb SC k).injective (Prod.mk.inj h).2⟩ := by
  ext ⟨u, w⟩
  rw [RelayNetwork.mem_outArcs_iff, mem_arcs_setCoverRelay, Finset.mem_map]
  constructor
  · rintro ⟨(⟨_, h1, h2⟩ | ⟨⟨hu1, _⟩, _⟩), rfl⟩
    · refine ⟨⟨w.1 - 1, by omega⟩, Finset.mem_univ _, Prod.ext rfl (Fin.ext ?_)⟩
      change 1 + (w.1 - 1) = w.1; omega
    · change 1 ≤ 0 at hu1; omega
  · rintro ⟨j, _, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨Or.inl ⟨rfl, by change 1 ≤ 1 + j.1; omega,
      by change 1 + j.1 < 1 + SC.numSets; omega⟩, rfl⟩

lemma inArcs_hub_setCoverRelayInstance (SC : SetCoverInstance) (k : ℕ)
    (j : Fin SC.numSets) :
    (setCoverRelayInstance SC k).toProgram.net.inArcs (scHubEmb SC k j) =
      {(scOrig SC k, scHubEmb SC k j)} := by
  ext ⟨u, w⟩
  rw [RelayNetwork.mem_inArcs_iff, mem_arcs_setCoverRelay]
  simp only [Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨(⟨hu0, _, _⟩ | ⟨_, hwM, _⟩), rfl⟩
    · exact ⟨Fin.ext hu0, rfl⟩
    · change 1 + SC.numSets ≤ 1 + j.1 at hwM; omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨Or.inl ⟨rfl, by change 1 ≤ 1 + j.1; omega,
      by change 1 + j.1 < 1 + SC.numSets; omega⟩, rfl⟩

lemma outArcs_hub_setCoverRelayInstance (SC : SetCoverInstance) (k : ℕ)
    (j : Fin SC.numSets) :
    (setCoverRelayInstance SC k).toProgram.net.outArcs (scHubEmb SC k j) =
      (SC.sets j).map ⟨fun v : Fin SC.numElems ↦ (scHubEmb SC k j, scDestEmb SC k v),
        fun _ _ h ↦ (scDestEmb SC k).injective (Prod.mk.inj h).2⟩ := by
  ext ⟨u, w⟩
  rw [RelayNetwork.mem_outArcs_iff, mem_arcs_setCoverRelay, Finset.mem_map]
  constructor
  · rintro ⟨(⟨hu0, _⟩ | ⟨_, hwM, hmem⟩), rfl⟩
    · change 1 + j.1 = 0 at hu0; omega
    · have hw2 : w.1 < 1 + SC.numSets + SC.numElems := w.2
      refine ⟨⟨w.1 - (1 + SC.numSets), by omega⟩, ?_, Prod.ext rfl (Fin.ext ?_)⟩
      · have hj_eq : (⟨(scHubEmb SC k j).1 - 1, by omega⟩ : Fin SC.numSets) = j :=
          Fin.ext (by change 1 + j.1 - 1 = j.1; omega)
        rwa [hj_eq] at hmem
      · change 1 + SC.numSets + (w.1 - (1 + SC.numSets)) = w.1; omega
  · rintro ⟨v, hv, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨Or.inr ⟨⟨by change 1 ≤ 1 + j.1; omega, by change 1 + j.1 < 1 + SC.numSets; omega⟩,
      ⟨by change 1 + SC.numSets ≤ 1 + SC.numSets + v.1; omega, ?_⟩⟩, rfl⟩
    have hj_eq : (⟨(scHubEmb SC k j).1 - 1,
        by change 1 + j.1 - 1 < SC.numSets; omega⟩ : Fin SC.numSets) = j :=
      Fin.ext (by change 1 + j.1 - 1 = j.1; omega)
    have hv_eq : (⟨(scDestEmb SC k v).1 - (1 + SC.numSets),
        by change 1 + SC.numSets + v.1 - (1 + SC.numSets) < SC.numElems; omega⟩ :
        Fin SC.numElems) = v :=
      Fin.ext (by change 1 + SC.numSets + v.1 - (1 + SC.numSets) = v.1; omega)
    rwa [hj_eq, hv_eq]

lemma outArcs_dest_setCoverRelayInstance (SC : SetCoverInstance) (k : ℕ)
    (v : Fin SC.numElems) :
    (setCoverRelayInstance SC k).toProgram.net.outArcs (scDestEmb SC k v) = ∅ := by
  ext ⟨u, w⟩
  rw [RelayNetwork.mem_outArcs_iff, mem_arcs_setCoverRelay]
  simp only [Finset.notMem_empty, iff_false, not_and]
  rintro (⟨hu0, _⟩ | ⟨⟨_, huM⟩, _⟩) rfl
  · change 1 + SC.numSets + v.1 = 0 at hu0; omega
  · change 1 + SC.numSets + v.1 < 1 + SC.numSets at huM; omega

lemma inArcs_dest_setCoverRelayInstance (SC : SetCoverInstance) (k : ℕ)
    (v : Fin SC.numElems) :
    (setCoverRelayInstance SC k).toProgram.net.inArcs (scDestEmb SC k v) =
      (Finset.univ.filter fun j : Fin SC.numSets ↦ v ∈ SC.sets j).map
        ⟨fun j : Fin SC.numSets ↦ (scHubEmb SC k j, scDestEmb SC k v),
          fun _ _ h ↦ (scHubEmb SC k).injective (Prod.mk.inj h).1⟩ := by
  ext ⟨u, w⟩
  rw [RelayNetwork.mem_inArcs_iff, mem_arcs_setCoverRelay, Finset.mem_map]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨(⟨_, _, hwM⟩ | ⟨⟨hu1, huM⟩, _, hmem⟩), rfl⟩
    · change 1 + SC.numSets + v.1 < 1 + SC.numSets at hwM; omega
    · refine ⟨⟨u.1 - 1, by omega⟩, ?_, Prod.ext (Fin.ext ?_) rfl⟩
      · have hv_eq : (⟨(scDestEmb SC k v).1 - (1 + SC.numSets),
            by change 1 + SC.numSets + v.1 - (1 + SC.numSets) < SC.numElems; omega⟩ :
            Fin SC.numElems) = v :=
          Fin.ext (by change 1 + SC.numSets + v.1 - (1 + SC.numSets) = v.1; omega)
        rwa [hv_eq] at hmem
      · change 1 + (u.1 - 1) = u.1; omega
  · rintro ⟨j, hj, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨Or.inr ⟨⟨by change 1 ≤ 1 + j.1; omega, by change 1 + j.1 < 1 + SC.numSets; omega⟩,
      ⟨by change 1 + SC.numSets ≤ 1 + SC.numSets + v.1; omega, ?_⟩⟩, rfl⟩
    have hj_eq : (⟨(scHubEmb SC k j).1 - 1,
        by change 1 + j.1 - 1 < SC.numSets; omega⟩ : Fin SC.numSets) = j :=
      Fin.ext (by change 1 + j.1 - 1 = j.1; omega)
    have hv_eq : (⟨(scDestEmb SC k v).1 - (1 + SC.numSets),
        by change 1 + SC.numSets + v.1 - (1 + SC.numSets) < SC.numElems; omega⟩ :
        Fin SC.numElems) = v :=
      Fin.ext (by change 1 + SC.numSets + v.1 - (1 + SC.numSets) = v.1; omega)
    rwa [hj_eq, hv_eq]

lemma vertex_tripartition_setCoverRelay (SC : SetCoverInstance) (k : ℕ)
    (u : Fin (setCoverRelayInstance SC k).numNodes) :
    u = scOrig SC k ∨ (∃ j : Fin SC.numSets, u = scHubEmb SC k j) ∨
      (∃ v : Fin SC.numElems, u = scDestEmb SC k v) := by
  have hu2 : u.1 < 1 + SC.numSets + SC.numElems := u.2
  by_cases hu0 : u.1 = 0
  · exact Or.inl (Fin.ext hu0)
  · by_cases huM : u.1 < 1 + SC.numSets
    · refine Or.inr (Or.inl ⟨⟨u.1 - 1, by omega⟩, Fin.ext ?_⟩)
      change u.1 = 1 + (u.1 - 1); omega
    · refine Or.inr (Or.inr ⟨⟨u.1 - (1 + SC.numSets), by omega⟩, Fin.ext ?_⟩)
      change u.1 = 1 + SC.numSets + (u.1 - (1 + SC.numSets)); omega

lemma proper_implies_literal_setCoverRelay (SC : SetCoverInstance) (k : ℕ)
    {X : Fin (setCoverRelayInstance SC k).numNodes →
      Fin ((setCoverRelayInstance SC k).numCapLevels + 1) →
      Fin ((setCoverRelayInstance SC k).numCapLevels + 1) →
      Fin ((setCoverRelayInstance SC k).numSeasonSteps + 1) → ℝ}
    {rec : RecoursePlan (Fin (setCoverRelayInstance SC k).numNodes)
      (setCoverRelayInstance SC k).numSeasonSteps
      (fun _ ↦ Fin ((setCoverRelayInstance SC k).numPeriods + 1))
      (fun _ ↦ Fin ((setCoverRelayInstance SC k).numScenarios + 1))}
    (h : IsMSHCRPFeasible (setCoverRelayInstance SC k).toProgram X rec) :
    IsLiteralMSHCRPFeasible (setCoverRelayInstance SC k).toProgram X rec := by
  rw [isMSHCRPFeasible_iff] at h
  rw [isLiteralMSHCRPFeasible_iff]
  refine ⟨h.1, fun t φ ω ↦ ?_⟩
  have hp := h.2 t φ ω
  rw [isPeriodProperFeasible_iff, isProperFlowConserved_iff] at hp
  rw [isPeriodLiteralFeasible_iff, isLiteralFlowConserved_iff, isOriginOutflowEq_iff,
    isDestInflowEq_iff, isHubFlowBalanced_iff]
  refine ⟨⟨?_, ?_, ?_⟩, hp.2.1, hp.2.2⟩
  · intro p hp_od
    have hp' : p ∈ (setCoverRelayInstance SC k).toProgram.net.odPairs := hp_od
    rw [odPairs_setCoverRelayInstance] at hp'
    rcases Finset.mem_map.mp hp' with ⟨v, _, rfl⟩
    have hod_ne : scOrig SC k ≠ scDestEmb SC k v := fun heq ↦ by
      have hv : (0 : ℕ) = 1 + SC.numSets + v.1 := congrArg Fin.val heq; omega
    have hb := hp.1 (scOrig SC k, scDestEmb SC k v) hp_od (scOrig SC k)
    dsimp only at hb
    rw [netNodeFlow_apply, inArcs_orig_setCoverRelayInstance, Finset.sum_empty, sub_zero,
      nodeSupply_origin_of_ne hod_ne] at hb
    exact hb
  · intro p hp_od
    have hp' : p ∈ (setCoverRelayInstance SC k).toProgram.net.odPairs := hp_od
    rw [odPairs_setCoverRelayInstance] at hp'
    rcases Finset.mem_map.mp hp' with ⟨v, _, rfl⟩
    have hod_ne : scOrig SC k ≠ scDestEmb SC k v := fun heq ↦ by
      have hv : (0 : ℕ) = 1 + SC.numSets + v.1 := congrArg Fin.val heq; omega
    have hb := hp.1 (scOrig SC k, scDestEmb SC k v) hp_od (scDestEmb SC k v)
    dsimp only at hb
    rw [netNodeFlow_apply, outArcs_dest_setCoverRelayInstance, Finset.sum_empty, zero_sub,
      nodeSupply_dest_of_ne hod_ne] at hb
    change ∑ a ∈ (setCoverRelayInstance SC k).toProgram.net.inArcs (scDestEmb SC k v),
        (rec.atPeriod t φ ω).flow (scOrig SC k) (scDestEmb SC k v) a =
      (setCoverRelayInstance SC k).toProgram.demand t φ ω (scOrig SC k) (scDestEmb SC k v)
    linarith
  · intro u hu p hp_od
    have hu' : u ∈ (setCoverRelayInstance SC k).toProgram.net.hubs := hu
    rw [hubs_setCoverRelayInstance] at hu'
    rcases Finset.mem_map.mp hu' with ⟨j, _, rfl⟩
    have hp' : p ∈ (setCoverRelayInstance SC k).toProgram.net.odPairs := hp_od
    rw [odPairs_setCoverRelayInstance] at hp'
    rcases Finset.mem_map.mp hp' with ⟨v, _, rfl⟩
    have hj_orig : scHubEmb SC k j ≠ scOrig SC k := fun heq ↦ by
      have hv : 1 + j.1 = 0 := congrArg Fin.val heq; omega
    have hj_dest : scHubEmb SC k j ≠ scDestEmb SC k v := fun heq ↦ by
      have hv : 1 + j.1 = 1 + SC.numSets + v.1 := congrArg Fin.val heq; omega
    have hb := hp.1 (scOrig SC k, scDestEmb SC k v) hp_od (scHubEmb SC k j)
    dsimp only at hb
    rw [netNodeFlow_apply, nodeSupply_of_ne hj_orig hj_dest] at hb
    change ∑ a ∈ (setCoverRelayInstance SC k).toProgram.net.outArcs (scHubEmb SC k j),
        (rec.atPeriod t φ ω).flow (scOrig SC k) (scDestEmb SC k v) a =
      ∑ a ∈ (setCoverRelayInstance SC k).toProgram.net.inArcs (scHubEmb SC k j),
        (rec.atPeriod t φ ω).flow (scOrig SC k) (scDestEmb SC k v) a
    linarith

private lemma sum_fin_one_real (f : Fin (0 + 1) → ℝ) : ∑ i, f i = f 0 := Fin.sum_univ_one f

private lemma sum_fin_one_nat (f : Fin (0 + 1) → ℕ) : ∑ i, f i = f 0 := Fin.sum_univ_one f

private lemma sum2_fin_two_real (f : Fin (1 + 1) → Fin (1 + 1) → ℝ) :
    ∑ l₁, ∑ l₂, f l₁ l₂ = (f 0 0 + f 0 1) + (f 1 0 + f 1 1) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]

lemma setCoverRelayInstance_hubCost_hub_zero (SC : SetCoverInstance) (k : ℕ)
    (j : Fin SC.numSets) (l₁ l₂ : Fin 2) (h12 : ¬ (l₁.1 = 0 ∧ l₂.1 = 1)) :
    (setCoverRelayInstance SC k).hubCost (scHubEmb SC k j) l₁ l₂ = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h.2 h12

private lemma setCoverRelay_hubCost (SC : SetCoverInstance) (k : ℕ) (j : Fin SC.numSets)
    (l₁ l₂ : Fin ((setCoverRelayInstance SC k).numCapLevels + 1)) :
    (setCoverRelayInstance SC k).toProgram.hubCost (scHubEmb SC k j) l₁ l₂ =
      if l₁.1 = 0 ∧ l₂.1 = 1 then 1 else 0 := by
  rw [MSHCRPDecisionInstance.toProgram_hubCost]
  have hj_in : 1 ≤ (scHubEmb SC k j).1 ∧ (scHubEmb SC k j).1 < 1 + SC.numSets :=
    ⟨by change 1 ≤ 1 + j.1; omega, by change 1 + j.1 < 1 + SC.numSets; omega⟩
  by_cases h12 : l₁.1 = 0 ∧ l₂.1 = 1
  · have hpos : (1 ≤ (scHubEmb SC k j).1 ∧ (scHubEmb SC k j).1 < 1 + SC.numSets) ∧
        l₁.1 = 0 ∧ l₂.1 = 1 := ⟨hj_in, h12⟩
    have hite : ((setCoverRelayInstance SC k).hubCost (scHubEmb SC k j) l₁ l₂ : ℕ) = 1 := by
      have h1 : (setCoverRelayInstance SC k).hubCost (scHubEmb SC k j) l₁ l₂ =
          (1 : Fin ((setCoverRelayInstance SC k).entryBound + 1)) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hpos h
      rw [h1]
      exact Nat.mod_eq_of_lt (by change 1 < SC.numElems + k + 2 + 1; omega)
    rw [hite, ite_eq_left_iff.mpr fun h ↦ absurd h12 h]
    norm_num
  · have hite : (setCoverRelayInstance SC k).hubCost (scHubEmb SC k j) l₁ l₂ = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h.2 h12
    rw [hite, ite_eq_right_iff.mpr fun h ↦ absurd h h12]
    norm_num

/-- Forward soundness on `setCoverRelayInstance`: any literal-feasible MSHCRP solution of total
objective at most `k` induces a valid set cover `C` of cardinality at most `k`. -/
lemma isCover_of_mem_literal_setCoverRelay (SC : SetCoverInstance) (k : ℕ)
    (hmem : setCoverRelayInstance SC k ∈ literalMSHCRPDecisionLanguage) :
    ∃ C : Finset (Fin SC.numSets), SC.IsCover C ∧ C.card ≤ k := by
  classical
  rw [mem_literalMSHCRPDecisionLanguage_iff] at hmem
  rcases hmem with ⟨X, rec, ⟨hfs, hper⟩, hobj⟩
  have hX_cast : ∀ (X' : Fin (setCoverRelayInstance SC k).numNodes →
        Fin ((setCoverRelayInstance SC k).numCapLevels + 1) →
        Fin ((setCoverRelayInstance SC k).numCapLevels + 1) →
        Fin ((setCoverRelayInstance SC k).numSeasonSteps + 1) → ℝ)
      (rec' : RecoursePlan (Fin (setCoverRelayInstance SC k).numNodes)
        (setCoverRelayInstance SC k).numSeasonSteps
        (fun _ ↦ Fin ((setCoverRelayInstance SC k).numPeriods + 1))
        (fun _ ↦ Fin ((setCoverRelayInstance SC k).numScenarios + 1))),
      IsFirstStageFeasible (setCoverRelayInstance SC k).toProgram.net X' →
      (∀ t φ ω, IsPeriodLiteralFeasible (setCoverRelayInstance SC k).toProgram X' t φ ω
        (rec'.atPeriod t φ ω)) →
      totalObjective (setCoverRelayInstance SC k).toProgram X' rec' ≤
        ((setCoverRelayInstance SC k).budget : ℝ) →
      ∃ C : Finset (Fin SC.numSets), SC.IsCover C ∧ C.card ≤ k := by
    intro X' rec' hfs' hper' hobj'
    rw [isFirstStageFeasible_iff, isInitialCapEmpty_iff, isSingleStrategyPerSeason_iff] at hfs'
    rcases hfs' with ⟨hbin, hinit, hsingle, _⟩
    have hp0 := hper' 0 0 0
    rw [isPeriodLiteralFeasible_iff, isLiteralFlowConserved_iff, isDestInflowEq_iff,
      isHubFlowBalanced_iff, isHubCapSatisfied_iff, isPeriodRecourseNonneg_iff] at hp0
    rcases hp0 with ⟨⟨_, hdest, hbal⟩, hcap, hflow_nn, hextra_nn⟩
    have hj_hub : ∀ j : Fin SC.numSets,
        scHubEmb SC k j ∈ (setCoverRelayInstance SC k).toProgram.net.hubs := fun j ↦ by
      rw [hubs_setCoverRelayInstance]; exact Finset.mem_map_of_mem _ (Finset.mem_univ j)
    have hX1_zero : ∀ (j : Fin SC.numSets)
        (l : Fin ((setCoverRelayInstance SC k).numCapLevels + 1)),
        X' (scHubEmb SC k j) 1 l 0 = 0 := by
      intro j l
      have hi := hinit (scHubEmb SC k j) (hj_hub j)
      have hs := hsingle (scHubEmb SC k j) (hj_hub j) 0
      rw [show (∑ l, X' (scHubEmb SC k j) 0 l 0) =
          X' (scHubEmb SC k j) 0 0 0 + X' (scHubEmb SC k j) 0 1 0 from Fin.sum_univ_two _] at hi
      rw [show (∑ l₁, ∑ l₂, X' (scHubEmb SC k j) l₁ l₂ 0) =
          (X' (scHubEmb SC k j) 0 0 0 + X' (scHubEmb SC k j) 0 1 0) +
          (X' (scHubEmb SC k j) 1 0 0 + X' (scHubEmb SC k j) 1 1 0) from sum2_fin_two_real _] at hs
      have hb10 : 0 ≤ X' (scHubEmb SC k j) 1 0 0 := (hbin (scHubEmb SC k j) (hj_hub j) 1 0 0).nonneg
      have hb11 : 0 ≤ X' (scHubEmb SC k j) 1 1 0 := (hbin (scHubEmb SC k j) (hj_hub j) 1 1 0).nonneg
      have hl_cases : l = 0 ∨ l = 1 := by
        have hl2 : l.1 < 2 := l.2
        by_cases hl0 : l.1 = 0
        · left; exact Fin.ext hl0
        · right; exact Fin.ext (by change l.1 = 1; omega)
      rcases hl_cases with rfl | rfl <;> linarith
    let C : Finset (Fin SC.numSets) := Finset.univ.filter fun j ↦ X' (scHubEmb SC k j) 0 1 0 = 1
    have hX01_ind : ∀ j : Fin SC.numSets,
        X' (scHubEmb SC k j) 0 1 0 = if j ∈ C then 1 else 0 := fun j ↦ by
      rcases hbin (scHubEmb SC k j) (hj_hub j) 0 1 0 with h0 | h1
      · have hjC : j ∉ C := by simp [C, h0]
        simp [hjC, h0]
      · have hjC : j ∈ C := by simp [C, h1]
        simp [hjC, h1]
    have hfsc : firstStageHubCost (setCoverRelayInstance SC k).toProgram X' = (C.card : ℝ) := by
      rw [firstStageHubCost_def,
        show (∑ t, ∑ h ∈ (setCoverRelayInstance SC k).toProgram.net.hubs,
          ∑ l₁, ∑ l₂, (setCoverRelayInstance SC k).toProgram.hubCost h l₁ l₂ * X' h l₁ l₂ t) =
          ∑ h ∈ (setCoverRelayInstance SC k).toProgram.net.hubs,
            ∑ l₁, ∑ l₂, (setCoverRelayInstance SC k).toProgram.hubCost h l₁ l₂ * X' h l₁ l₂ 0 from
          sum_fin_one_real _,
        hubs_setCoverRelayInstance, Finset.sum_map]
      have hterm : ∀ j : Fin SC.numSets,
          (∑ l₁, ∑ l₂, (setCoverRelayInstance SC k).toProgram.hubCost (scHubEmb SC k j) l₁ l₂ *
            X' (scHubEmb SC k j) l₁ l₂ 0) = if j ∈ C then 1 else 0 := fun j ↦ by
        rw [show (∑ l₁, ∑ l₂,
            (setCoverRelayInstance SC k).toProgram.hubCost (scHubEmb SC k j) l₁ l₂ *
              X' (scHubEmb SC k j) l₁ l₂ 0) =
            ((setCoverRelayInstance SC k).toProgram.hubCost (scHubEmb SC k j) 0 0 *
                X' (scHubEmb SC k j) 0 0 0 +
              (setCoverRelayInstance SC k).toProgram.hubCost (scHubEmb SC k j) 0 1 *
                X' (scHubEmb SC k j) 0 1 0) +
            ((setCoverRelayInstance SC k).toProgram.hubCost (scHubEmb SC k j) 1 0 *
                X' (scHubEmb SC k j) 1 0 0 +
              (setCoverRelayInstance SC k).toProgram.hubCost (scHubEmb SC k j) 1 1 *
                X' (scHubEmb SC k j) 1 1 0) from sum2_fin_two_real _,
          setCoverRelay_hubCost, setCoverRelay_hubCost, setCoverRelay_hubCost,
              setCoverRelay_hubCost]
        have h0_val : ((0 : Fin ((setCoverRelayInstance SC k).numCapLevels + 1)) : ℕ) = 0 := rfl
        have h1_val : ((1 : Fin ((setCoverRelayInstance SC k).numCapLevels + 1)) : ℕ) = 1 := rfl
        simp only [h0_val, h1_val]
        norm_num
        exact hX01_ind j
      simp_rw [hterm]
      simp [C]
    have hprob : (setCoverRelayInstance SC k).toProgram.prob 0 0 = 1 := by
      rw [MSHCRPDecisionInstance.toProgram_prob, MSHCRPDecisionInstance.probDenom_apply,
        show (∑ ω, (setCoverRelayInstance SC k).probNum 0 ω) =
          (setCoverRelayInstance SC k).probNum 0 0 from sum_fin_one_nat _]
      have hp1 : (setCoverRelayInstance SC k).probNum 0 0 = 1 := rfl
      rw [hp1]; norm_num
    have htc : periodTransportCost (setCoverRelayInstance SC k).toProgram 0 0 0
        (rec'.atPeriod 0 0 0).flow = 0 := by
      rw [periodTransportCost_def]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
      have hfu : (setCoverRelayInstance SC k).toProgram.flowUnitCost = 0
          := by simp [setCoverRelayInstance]
      rw [hfu, zero_mul, zero_mul]
    have hesc : expectedSecondStageCost (setCoverRelayInstance SC k).toProgram rec' =
        ((k + 1 : ℕ) : ℝ) * ∑ j : Fin SC.numSets, (rec'.atPeriod 0 0 0).extraCap (scHubEmb SC k
            j) := by
      rw [expectedSecondStageCost_def,
        show (∑ t, ∑ ω, ∑ φ, (setCoverRelayInstance SC k).toProgram.prob t ω *
            periodRecourseCost (setCoverRelayInstance SC k).toProgram t φ ω (rec'.atPeriod t φ ω)) =
          (setCoverRelayInstance SC k).toProgram.prob 0 0 *
            periodRecourseCost
                (setCoverRelayInstance SC k).toProgram 0 0 0 (rec'.atPeriod 0 0 0) from
          (sum_fin_one_real _).trans ((sum_fin_one_real _).trans (sum_fin_one_real _)),
        hprob, one_mul, periodRecourseCost_def, htc, zero_add,
        periodExtraCapCost_def, hubs_setCoverRelayInstance, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hep : (setCoverRelayInstance SC k).toProgram.extraCapPenalty (scHubEmb SC k j) = ((k
          + 1 : ℕ) : ℝ) := by
        rw [MSHCRPDecisionInstance.toProgram_extraCapPenalty]
        have hpos : 1 ≤ (scHubEmb SC k j).1 ∧ (scHubEmb SC k j).1 < 1 + SC.numSets :=
          ⟨by change 1 ≤ 1 + j.1; omega, by change 1 + j.1 < 1 + SC.numSets; omega⟩
        have hite : (setCoverRelayInstance SC k).extraCapPenalty (scHubEmb SC k j) =
            ⟨k + 1, by change k + 1 < SC.numElems + k + 2 + 1; omega⟩ :=
          ite_eq_left_iff.mpr fun h ↦ absurd hpos h
        rw [hite]
      rw [hep]
    have hextra_sum_nn : 0 ≤ ∑ j : Fin SC.numSets,
        (rec'.atPeriod 0 0 0).extraCap (scHubEmb SC k j) :=
      Finset.sum_nonneg fun j _ ↦ hextra_nn (scHubEmb SC k j) (hj_hub j)
    have hesc_nn : 0 ≤ expectedSecondStageCost (setCoverRelayInstance SC k).toProgram rec' := by
      rw [hesc]; exact mul_nonneg (Nat.cast_nonneg _) hextra_sum_nn
    have hbud_eq : ((setCoverRelayInstance SC k).budget : ℝ) = (k : ℝ) := rfl
    have hC_card_le : C.card ≤ k := by
      rw [totalObjective_def, hfsc, hbud_eq] at hobj'
      exact_mod_cast (by linarith : (C.card : ℝ) ≤ (k : ℝ))
    refine ⟨C, fun v ↦ ?_, hC_card_le⟩
    by_contra hnotcov
    push Not at hnotcov
    let pv := (scOrig SC k, scDestEmb SC k v)
    have hpv_mem : pv ∈ (setCoverRelayInstance SC k).toProgram.net.odPairs := by
      rw [odPairs_setCoverRelayInstance]; exact Finset.mem_map_of_mem _ (Finset.mem_univ v)
    have hdem_v : (setCoverRelayInstance SC k).toProgram.demand 0 0 0 (scOrig SC k) (scDestEmb
        SC k v) = 1 := by
      rw [MSHCRPDecisionInstance.toProgram_demand]
      have hd1_val : ((setCoverRelayInstance SC k).demand 0 0 0 (scOrig SC k) (scDestEmb SC k v)
          : ℕ) = 1 := by
        have hd_ineq : 1 + SC.numSets ≤ (scDestEmb SC k v).1 := by
          change 1 + SC.numSets ≤ 1 + SC.numSets + v.1; omega
        have hcond : (scOrig SC k).1 = 0 ∧ 1 + SC.numSets ≤ (scDestEmb SC k v).1 := ⟨rfl, hd_ineq⟩
        have hite : (setCoverRelayInstance SC k).demand 0 0 0 (scOrig SC k) (scDestEmb SC k v) =
            (1 : Fin ((setCoverRelayInstance SC k).entryBound + 1)) :=
          ite_eq_left_iff.mpr fun h ↦ absurd hcond h
        rw [hite]
        exact Nat.mod_eq_of_lt (by change 1 < SC.numElems + k + 2 + 1; omega)
      rw [hd1_val]; norm_num
    have hdest_v := hdest pv hpv_mem
    dsimp only [pv] at hdest_v
    rw [hdem_v, inArcs_dest_setCoverRelayInstance, Finset.sum_map] at hdest_v
    let Jv : Finset (Fin SC.numSets) := Finset.univ.filter fun j ↦ v ∈ SC.sets j
    have hJv_sub : Jv ⊆ Finset.univ \ C := fun j hj ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjC ↦ hnotcov j hjC (Finset.mem_filter.mp hj).2⟩
    have hout_ge : ∀ j ∈ Jv,
        (rec'.atPeriod 0 0 0).flow (scOrig SC k) (scDestEmb SC k v)
          (scHubEmb SC k j, scDestEmb SC k v) ≤
        hubInflowVolume (setCoverRelayInstance SC k).toProgram.net
            (rec'.atPeriod 0 0 0).flow (scHubEmb SC k j) := by
      intro j hj
      have hvj : v ∈ SC.sets j := (Finset.mem_filter.mp hj).2
      have ha_out : (scHubEmb SC k j, scDestEmb SC k v) ∈
          (setCoverRelayInstance SC k).toProgram.net.outArcs (scHubEmb SC k j) := by
        rw [outArcs_hub_setCoverRelayInstance]; exact Finset.mem_map_of_mem _ hvj
      have h1 : (rec'.atPeriod 0 0 0).flow (scOrig SC k) (scDestEmb SC k v)
            (scHubEmb SC k j, scDestEmb SC k v) ≤
          ∑ a ∈ (setCoverRelayInstance SC k).toProgram.net.outArcs (scHubEmb SC k j),
            (rec'.atPeriod 0 0 0).flow (scOrig SC k) (scDestEmb SC k v) a :=
        Finset.single_le_sum
          (fun a ha ↦ hflow_nn pv hpv_mem a (RelayNetwork.outArcs_subset_arcs _ _ ha)) ha_out
      have h2 := hbal (scHubEmb SC k j) (hj_hub j) pv hpv_mem
      have h3 : ∑ a ∈ (setCoverRelayInstance SC k).toProgram.net.inArcs (scHubEmb SC k j),
            (rec'.atPeriod 0 0 0).flow (scOrig SC k) (scDestEmb SC k v) a ≤
          hubInflowVolume (setCoverRelayInstance SC k).toProgram.net
              (rec'.atPeriod 0 0 0).flow (scHubEmb SC k j) := by
        rw [hubInflowVolume_def]
        exact Finset.single_le_sum
          (fun p hp ↦ Finset.sum_nonneg fun a ha ↦
            hflow_nn p hp a (RelayNetwork.inArcs_subset_arcs _ _ ha)) hpv_mem
      linarith
    have hcap_uncov : ∀ j ∈ Finset.univ \ C,
        hubInflowVolume (setCoverRelayInstance SC k).toProgram.net
            (rec'.atPeriod 0 0 0).flow (scHubEmb SC k j) ≤
          (rec'.atPeriod 0 0 0).extraCap (scHubEmb SC k j) := by
      intro j hj
      have hj_notC : j ∉ C := (Finset.mem_sdiff.mp hj).2
      have hX01_0 : X' (scHubEmb SC k j) 0 1 0 = 0 := by
        rw [hX01_ind j]; simp [hj_notC]
      have hcc : contractedHubCap (setCoverRelayInstance SC k).toProgram X' (scHubEmb SC k j) 0
          = 0 := by
        rw [contractedHubCap_def,
          show (∑ l₁, ∑ l₂, (setCoverRelayInstance SC k).toProgram.hubCap (scHubEmb SC k j) l₂ *
              X' (scHubEmb SC k j) l₁ l₂ 0) =
            ((setCoverRelayInstance SC k).toProgram.hubCap (scHubEmb SC k j) 0 *
                X' (scHubEmb SC k j) 0 0 0 +
              (setCoverRelayInstance SC k).toProgram.hubCap (scHubEmb SC k j) 1 *
                X' (scHubEmb SC k j) 0 1 0) +
            ((setCoverRelayInstance SC k).toProgram.hubCap (scHubEmb SC k j) 0 *
                X' (scHubEmb SC k j) 1 0 0 +
              (setCoverRelayInstance SC k).toProgram.hubCap (scHubEmb SC k j) 1 *
                X' (scHubEmb SC k j) 1 1 0) from sum2_fin_two_real _]
        have hcap0 : (setCoverRelayInstance SC k).toProgram.hubCap (scHubEmb SC k j) 0 = 0 := by
          rw [MSHCRPDecisionInstance.toProgram_hubCap]
          have hc0 : (setCoverRelayInstance SC k).hubCap (scHubEmb SC k j) 0 = 0 := by
            have hne : ¬((1 ≤ (scHubEmb SC k j).1 ∧ (scHubEmb SC k j).1 < 1 + SC.numSets) ∧
                ((0 : Fin ((setCoverRelayInstance SC k).numCapLevels + 1)) : ℕ) = 1) := by
              intro h; have h01 : (0 : ℕ) = 1 := h.2; omega
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
          rw [hc0]; norm_num
        rw [hcap0, hX01_0, hX1_zero j 0, hX1_zero j 1]; ring
      have hc_j := hcap (scHubEmb SC k j) (hj_hub j)
      have hpd : (setCoverRelayInstance SC k).toProgram.periodDays = 1
          := by simp [setCoverRelayInstance]
      rw [hpd, hcc, zero_add, one_mul] at hc_j
      exact hc_j
    have hextra_ge_one :
        1 ≤ ∑ j : Fin SC.numSets, (rec'.atPeriod 0 0 0).extraCap (scHubEmb SC k j) := by
      have hs1 : (1 : ℝ) = ∑ j ∈ Jv,
          (rec'.atPeriod 0 0 0).flow (scOrig SC k) (scDestEmb SC k v)
            (scHubEmb SC k j, scDestEmb SC k v) := hdest_v.symm
      have hs2 : ∑ j ∈ Jv,
            (rec'.atPeriod 0 0 0).flow (scOrig SC k) (scDestEmb SC k v)
              (scHubEmb SC k j, scDestEmb SC k v) ≤
          ∑ j ∈ Jv, (rec'.atPeriod 0 0 0).extraCap (scHubEmb SC k j) :=
        Finset.sum_le_sum fun j hj ↦ (hout_ge j hj).trans (hcap_uncov j (hJv_sub hj))
      have hs3 : ∑ j ∈ Jv, (rec'.atPeriod 0 0 0).extraCap (scHubEmb SC k j) ≤
          ∑ j : Fin SC.numSets, (rec'.atPeriod 0 0 0).extraCap (scHubEmb SC k j) :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ hextra_nn (scHubEmb SC k j) (hj_hub j)
      linarith
    have hesc_ge : ((k + 1 : ℕ) : ℝ) ≤ expectedSecondStageCost
        (setCoverRelayInstance SC k).toProgram rec' := by
      rw [hesc]; nlinarith [show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) from Nat.cast_nonneg _]
    have hfsc_nn : 0 ≤ firstStageHubCost (setCoverRelayInstance SC k).toProgram X' := by
      rw [hfsc]; exact Nat.cast_nonneg _
    rw [totalObjective_def, hbud_eq] at hobj'
    have hk1 : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    linarith
  exact hX_cast X rec hfs hper hobj


/-- Forward soundness on `setCoverRelayInstance` for proper-flow feasible MSHCRP solutions. -/
lemma isCover_of_mem_setCoverRelay (SC : SetCoverInstance) (k : ℕ)
    (hmem : setCoverRelayInstance SC k ∈ mshcrpDecisionLanguage) :
    ∃ C : Finset (Fin SC.numSets), SC.IsCover C ∧ C.card ≤ k := by
  rw [mem_mshcrpDecisionLanguage_iff] at hmem
  rcases hmem with ⟨X, rec, hfeas, hobj⟩
  exact isCover_of_mem_literal_setCoverRelay SC k
    (mem_literalMSHCRPDecisionLanguage_iff.mpr
      ⟨X, rec, proper_implies_literal_setCoverRelay SC k hfeas, hobj⟩)

end SetCoverReductionProofs

end Papers.arxiv_2406_16010
