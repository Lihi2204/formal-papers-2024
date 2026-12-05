module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Radvand, Alireza Talebpour, Homa
   Khosravian, "A Quantum Optimization Algorithm for Optimal Electric Vehicle Charging Station
   Placement for Intercity Trips", arXiv:2410.16231 (v3), https://arxiv.org/abs/2410.16231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2410_16231.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Refueling Chains, Phase-Oracle Specification, and Four-Node Corridor Benchmark

Formalizes the round-trip refueling-chain equivalence for Section 3 (`sec:Problem Statement`),
the Boolean phase-oracle specification of Section 7 (`EQ:logicalExp`), the computable
natural-number threshold checker `checkTripHalfRange`, and the four-node corridor benchmark of
Section 6.1 (`sec:path`) of Tina Radvand, Alireza Talebpour, and Homa Khosravian, *"A Quantum
Optimization Algorithm for Optimal Electric Vehicle Charging Station Placement for Intercity
Trips"* (`arXiv:2410.16231v3`), under standard Lean axioms.

## Main declarations

- **Refueling-chain & round-trip equivalence**: `IsRefuelingChain`,
  `IsRefuelingChain.turnaround_le_range`, `IsRefuelingChain.return_origin_battery_ge_half`,
  `isFeasiblePlacement_iff_forall_exists_refuelingChain`.
- **Phase-oracle Boolean formula (Section 7, `EQ:logicalExp`)**: `literalPhaseOracleFormula`,
  `repairedPhaseOracleFormula`, `repairedPhaseOracleFormula_eq_true_iff`.
- **Integer-weight computability bridge & Section 6.1 corridor**: `checkTripHalfRange`,
  `isFeasiblePlacement_iff_checkTripHalfRange`, `corridorEdgeNat`, `corridorGraph`,
  `corridorTrip`, `corridorNetwork`, `corridor_table3_accessibleSets`,
  `corridor_strictAccessibleSet_node2_ne_table3`,
  `corridor_literalPhaseOracleFormula_false_placement`,
  `corridor_optimal_stationCount_eq_two`.

## Source correspondence

- `main.tex`, Section 3 (`sec:Problem Statement`, lines 105–147): round-trip refueling
  justification; line 115 writes `< R` whereas Section 6.1 (line 299) sets `A_2^{corr} = {3, 4}`
  at distance `70 + 30 = 100 = R` (`corridor_strictAccessibleSet_node2_ne_table3`).
- `main.tex`, Section 6.1 (`sec:path`, lines 242–385): `fig:Onepath`, `fig:Onepath+nodes`.
- `main.tex`, Section 7 (`EQ:logicalExp`, line 496): indexes `i ∈ N_q` rather than `N_q ∪ {O}`,
  so `S ≡ false` satisfies `literalPhaseOracleFormula` despite failing Constraint (2) at `O`
  (`corridor_literalPhaseOracleFormula_false_placement`), repaired in `repairedPhaseOracleFormula`.
-/

public section

namespace Papers.arxiv_2410_16231

/-! ### Section 1: Forward and Round-Trip Refueling Chains -/

/-- An ordered refueling chain `stops : List V` of open stations supporting round-trip travel along
`q`: either `dist(O, D) ≤ R / 2` (`stops = []`), or `stops` is a strictly forward subsequence of
open stations on `q` with initial leg `≤ R / 2`, inter-station legs `≤ R`, and terminal leg
`≤ R / 2`. -/
def IsRefuelingChain {V Q : Type*} [DecidableEq V] (N : TransportationNetwork V Q) (q : Q)
    (S : V → Bool) (stops : List V) : Prop :=
  (∀ v ∈ stops, v ∈ (N.trips q).nodes ∧ S v = true) ∧
  stops.Pairwise (fun u v ↦ (N.trips q).nodes.idxOf u < (N.trips q).nodes.idxOf v) ∧
  match stops with
  | [] => pathDist N.edgeLen (N.trips q) .origin .dest ≤ N.range / 2
  | s₁ :: rest =>
    pathDist N.edgeLen (N.trips q) .origin (.net s₁) ≤ N.range / 2 ∧
    (s₁ :: rest).IsChain (fun u v ↦ pathDist N.edgeLen (N.trips q) (.net u) (.net v) ≤ N.range) ∧
    pathDist N.edgeLen (N.trips q) (.net ((s₁ :: rest).getLast (List.cons_ne_nil _ _))) .dest ≤
      N.range / 2

/-- Round-trip turnaround guarantee (Section 3): departing the final station `sₘ` with a full
battery `R`, driving to `dest` and back to `sₘ` consumes `2 * dist(sₘ, D) ≤ R`. -/
theorem IsRefuelingChain.turnaround_le_range {V Q : Type*} [DecidableEq V]
    {N : TransportationNetwork V Q} {q : Q} {S : V → Bool} {s₁ : V} {rest : List V}
    (h : IsRefuelingChain N q S (s₁ :: rest)) :
    2 * pathDist N.edgeLen (N.trips q)
      (.net ((s₁ :: rest).getLast (List.cons_ne_nil _ _))) .dest ≤ N.range := by
  have hlast := h.2.2.2.2
  linarith

/-- Return-to-origin reserve guarantee (Section 3): departing the first station `s₁` with a full
battery `R` on the return trip arrives at `origin` with remaining charge `≥ R / 2`. -/
theorem IsRefuelingChain.return_origin_battery_ge_half {V Q : Type*} [DecidableEq V]
    {N : TransportationNetwork V Q} {q : Q} {S : V → Bool} {s₁ : V} {rest : List V}
    (h : IsRefuelingChain N q S (s₁ :: rest)) :
    N.range / 2 ≤ N.range - pathDist N.edgeLen (N.trips q) .origin (.net s₁) := by
  have hfirst := h.2.2.1
  linarith

private lemma exists_chain_from {V Q : Type*} [DecidableEq V]
    {N : TransportationNetwork V Q} {q : Q} {S : V → Bool}
    (hno : ∀ i ∈ (N.trips q).checkNodes, ¬ IsIsolatedNode N q (extPlacement S) i) :
    ∀ (fuel : ℕ) (v : V), v ∈ (N.trips q).nodes → S v = true →
      (N.trips q).nodes.length - (N.trips q).nodes.idxOf v ≤ fuel →
      ∃ tail : List V,
        (∀ w ∈ v :: tail, w ∈ (N.trips q).nodes ∧ S w = true) ∧
        (v :: tail).Pairwise
          (fun a b ↦ (N.trips q).nodes.idxOf a < (N.trips q).nodes.idxOf b) ∧
        (v :: tail).IsChain
          (fun a b ↦ pathDist N.edgeLen (N.trips q) (.net a) (.net b) ≤ N.range) ∧
        pathDist N.edgeLen (N.trips q)
          (.net ((v :: tail).getLast (List.cons_ne_nil _ _))) .dest ≤ N.range / 2
  | 0, v, hv, _, hfuel => by
    have hlt := List.idxOf_lt_length_of_mem hv
    omega
  | fuel + 1, v, hv, hSv, hfuel => by
    have hmem_chk : ExtNode.net v ∈ (N.trips q).checkNodes :=
      (TripPath.mem_checkNodes_iff (N.trips q) (.net v)).mpr (Or.inr ⟨v, hv, rfl⟩)
    have hnot := hno (.net v) hmem_chk
    rw [isIsolatedNode_iff, not_and, Classical.not_forall] at hnot
    obtain ⟨j, hj_acc⟩ := hnot (by simpa using hSv)
    rw [not_imp, Bool.not_eq_false, mem_accessibleSet_iff, appearsAfter_iff] at hj_acc
    rcases hj_acc with ⟨⟨⟨_, hj_mem, hidx_lt⟩, hdist⟩, hSj⟩
    rcases (TripPath.mem_extNodes_iff (N.trips q) j).mp hj_mem with rfl | ⟨w, hw, rfl⟩ | rfl
    · rw [idxOf_extNodes_net (N.trips q) hv, idxOf_extNodes_origin] at hidx_lt; omega
    · rw [idxOf_extNodes_net (N.trips q) hv, idxOf_extNodes_net (N.trips q) hw] at hidx_lt
      have hvw_lt : (N.trips q).nodes.idxOf v < (N.trips q).nodes.idxOf w := by omega
      have hSw : S w = true := by simpa using hSj
      have hfuel_w : (N.trips q).nodes.length - (N.trips q).nodes.idxOf w ≤ fuel := by omega
      obtain ⟨tail, hmem_t, hpw_t, hch_t, hlast_t⟩ :=
        exists_chain_from hno fuel w hw hSw hfuel_w
      refine ⟨w :: tail, ?_, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ⟨hv, hSv⟩
        · exact hmem_t z hz'
      · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hpw_t⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hvw_lt
        · exact lt_trans hvw_lt ((List.pairwise_cons.mp hpw_t).1 z hz')
      · exact List.IsChain.cons_cons (by simpa using hdist) hch_t
      · simpa using hlast_t
    · refine ⟨[], ?_, List.pairwise_singleton _ _, List.IsChain.singleton _, ?_⟩
      · intro z hz
        rcases List.mem_singleton.mp hz with rfl
        exact ⟨hv, hSv⟩
      · simpa using hdist

/-- **Refueling-Chain Equivalence Theorem**: `IsFeasiblePlacement N S` holds if and only if every
trip `q : Q` admits a valid `IsRefuelingChain N q S`. -/
theorem isFeasiblePlacement_iff_forall_exists_refuelingChain {V Q : Type*} [Fintype V]
    [DecidableEq V] (N : TransportationNetwork V Q) (S : V → Bool) :
    IsFeasiblePlacement N S ↔ ∀ q : Q, ∃ stops : List V, IsRefuelingChain N q S stops := by
  rw [isFeasiblePlacement_iff_no_isolated]
  constructor
  · intro hno q
    have hO := hno q .origin (by simp [TripPath.checkNodes_def])
    rw [isIsolatedNode_iff, not_and, Classical.not_forall] at hO
    obtain ⟨j, hj⟩ := hO rfl
    rw [not_imp, Bool.not_eq_false, mem_accessibleSet_iff, appearsAfter_iff] at hj
    rcases hj with ⟨⟨⟨_, hj_mem, hidx_lt⟩, hdist⟩, hSj⟩
    rcases (TripPath.mem_extNodes_iff (N.trips q) j).mp hj_mem with rfl | ⟨v, hv, rfl⟩ | rfl
    · simp at hidx_lt
    · have hSv : S v = true := by simpa using hSj
      obtain ⟨tail, hmem_t, hpw_t, hch_t, hlast_t⟩ :=
        exists_chain_from (hno q) (N.trips q).nodes.length v hv hSv (Nat.sub_le _ _)
      exact ⟨v :: tail, hmem_t, hpw_t, by simpa using hdist, hch_t, hlast_t⟩
    · exact ⟨[], by simp, List.Pairwise.nil, by simpa using hdist⟩
  · intro hchain q i hi hiso
    rw [isIsolatedNode_iff] at hiso
    rcases hiso with ⟨hSi, hall⟩
    obtain ⟨stops, hmem_s, hpw_s, hcond⟩ := hchain q
    have hi_ext : i ∈ (N.trips q).extNodes := by
      rcases (TripPath.mem_checkNodes_iff (N.trips q) i).mp hi with rfl | ⟨u, hu, rfl⟩
      · simp
      · exact (TripPath.mem_extNodes_iff (N.trips q) (.net u)).mpr (Or.inr (Or.inl ⟨u, hu, rfl⟩))
    rcases stops with _ | ⟨s₁, rest⟩
    · have hOD : pathDist N.edgeLen (N.trips q) .origin .dest ≤ N.range / 2 := hcond
      have happ : appearsAfter (N.trips q) i .dest := by
        rw [appearsAfter_iff]
        refine ⟨hi_ext, by simp, ?_⟩
        rcases (TripPath.mem_checkNodes_iff (N.trips q) i).mp hi with rfl | ⟨u, hu, rfl⟩
        · rw [idxOf_extNodes_origin, idxOf_extNodes_dest]; omega
        · rw [idxOf_extNodes_net (N.trips q) hu, idxOf_extNodes_dest]
          have := List.idxOf_lt_length_of_mem hu; omega
      have hOi : 0 ≤ extPos N.edgeLen (N.trips q) i := by
        rcases (TripPath.mem_checkNodes_iff (N.trips q) i).mp hi with rfl | ⟨u, _, rfl⟩
        · simp
        · simpa using stepPos_mono N.edgeLen_nonneg (N.trips q).nodes (Nat.zero_le _)
      have hiD : pathDist N.edgeLen (N.trips q) i .dest ≤ N.range / 2 := by
        simp only [pathDist_def, extPos_origin, sub_zero] at hOD ⊢
        linarith
      have hmemA : ExtNode.dest ∈ accessibleSet N q i :=
        mem_accessibleSet_iff.mpr ⟨happ, by simpa using hiD⟩
      exact Bool.noConfusion ((hall .dest hmemA).symm.trans rfl)
    · rcases hcond with ⟨hfirst, hch, hlast⟩
      rcases (TripPath.mem_checkNodes_iff (N.trips q) i).mp hi with rfl | ⟨u, hu, rfl⟩
      · obtain ⟨hs₁_mem, hs₁_true⟩ := hmem_s s₁ List.mem_cons_self
        have happ : appearsAfter (N.trips q) .origin (.net s₁) := by
          rw [appearsAfter_iff]
          refine ⟨by simp, ?_, ?_⟩
          · exact (TripPath.mem_extNodes_iff (N.trips q) (.net s₁)).mpr
              (Or.inr (Or.inl ⟨s₁, hs₁_mem, rfl⟩))
          · rw [idxOf_extNodes_origin, idxOf_extNodes_net (N.trips q) hs₁_mem]; omega
        have hmemA : ExtNode.net s₁ ∈ accessibleSet N q .origin :=
          mem_accessibleSet_iff.mpr ⟨happ, by simpa using hfirst⟩
        have hfalse := hall (.net s₁) hmemA
        simp [hs₁_true] at hfalse
      · by_cases hlt1 : (N.trips q).nodes.idxOf u < (N.trips q).nodes.idxOf s₁
        · obtain ⟨hs₁_mem, hs₁_true⟩ := hmem_s s₁ List.mem_cons_self
          have happ : appearsAfter (N.trips q) (.net u) (.net s₁) := by
            rw [appearsAfter_iff]
            refine ⟨hi_ext, ?_, ?_⟩
            · exact (TripPath.mem_extNodes_iff (N.trips q) (.net s₁)).mpr
                (Or.inr (Or.inl ⟨s₁, hs₁_mem, rfl⟩))
            · rw [idxOf_extNodes_net (N.trips q) hu, idxOf_extNodes_net (N.trips q) hs₁_mem]
              omega
          have hu_nonneg : 0 ≤ extPos N.edgeLen (N.trips q) (.net u) := by
            simpa using stepPos_mono N.edgeLen_nonneg (N.trips q).nodes (Nat.zero_le _)
          have hpos := N.range_pos
          have hus₁ : pathDist N.edgeLen (N.trips q) (.net u) (.net s₁) ≤ N.range := by
            simp only [pathDist_def, extPos_origin, sub_zero] at hfirst ⊢
            linarith
          have hmemA : ExtNode.net s₁ ∈ accessibleSet N q (.net u) :=
            mem_accessibleSet_iff.mpr ⟨happ, by simpa using hus₁⟩
          have hfalse := hall (.net s₁) hmemA
          simp [hs₁_true] at hfalse
        · let sLast := (s₁ :: rest).getLast (List.cons_ne_nil _ _)
          by_cases hge_last :
              (N.trips q).nodes.idxOf sLast ≤ (N.trips q).nodes.idxOf u
          · have hle_pos : extPos N.edgeLen (N.trips q) (.net sLast) ≤
                extPos N.edgeLen (N.trips q) (.net u) :=
              stepPos_mono N.edgeLen_nonneg (N.trips q).nodes hge_last
            have huD : pathDist N.edgeLen (N.trips q) (.net u) .dest ≤ N.range / 2 := by
              simp only [pathDist_def] at hlast ⊢
              linarith
            have happ : appearsAfter (N.trips q) (.net u) .dest := by
              rw [appearsAfter_iff]
              refine ⟨hi_ext, by simp, ?_⟩
              rw [idxOf_extNodes_net (N.trips q) hu, idxOf_extNodes_dest]
              have := List.idxOf_lt_length_of_mem hu; omega
            have hmemA : ExtNode.dest ∈ accessibleSet N q (.net u) :=
              mem_accessibleSet_iff.mpr ⟨happ, by simpa using huD⟩
            exact Bool.noConfusion ((hall .dest hmemA).symm.trans rfl)
          · have hex_adj : ∀ (L : List V) (hL : L ≠ []),
                (∀ w ∈ L, w ∈ (N.trips q).nodes ∧ S w = true) →
                L.Pairwise (fun a b ↦ (N.trips q).nodes.idxOf a < (N.trips q).nodes.idxOf b) →
                L.IsChain (fun a b ↦ pathDist N.edgeLen (N.trips q) (.net a) (.net b) ≤ N.range) →
                (N.trips q).nodes.idxOf (L.head hL) ≤ (N.trips q).nodes.idxOf u →
                (N.trips q).nodes.idxOf u < (N.trips q).nodes.idxOf (L.getLast hL) →
                ∃ a b : V, b ∈ L ∧
                  (N.trips q).nodes.idxOf a ≤ (N.trips q).nodes.idxOf u ∧
                  (N.trips q).nodes.idxOf u < (N.trips q).nodes.idxOf b ∧
                  pathDist N.edgeLen (N.trips q) (.net a) (.net b) ≤ N.range := by
              intro L
              induction L with
              | nil => intro hL; exact (hL rfl).elim
              | cons a tl ih =>
                rcases tl with _ | ⟨b, tl'⟩
                · intro _ _ _ _ h1 h2
                  simp at h1 h2; omega
                · intro _ hmemL hpwL hchL h1 h2
                  by_cases hub : (N.trips q).nodes.idxOf u < (N.trips q).nodes.idxOf b
                  · exact ⟨a, b, List.mem_cons_of_mem a List.mem_cons_self,
                      by simpa using h1, hub, (List.isChain_cons_cons.mp hchL).1⟩
                  · obtain ⟨a', b', hb', ha'u, hub', hab'⟩ :=
                      ih (List.cons_ne_nil _ _)
                        (fun w hw ↦ hmemL w (List.mem_cons_of_mem a hw))
                        (List.Pairwise.of_cons hpwL)
                        (List.isChain_cons_cons.mp hchL).2
                        (by simp; omega)
                        (by simpa using h2)
                    exact ⟨a', b', List.mem_cons_of_mem a hb', ha'u, hub', hab'⟩
            obtain ⟨a, b, hb_in, hau, hub, hab⟩ :=
              hex_adj (s₁ :: rest) (List.cons_ne_nil _ _) hmem_s hpw_s hch
                (by simp; omega) (by dsimp [sLast] at hge_last; omega)
            obtain ⟨hb_mem, hb_true⟩ := hmem_s b hb_in
            have hle_au : extPos N.edgeLen (N.trips q) (.net a) ≤
                extPos N.edgeLen (N.trips q) (.net u) :=
              stepPos_mono N.edgeLen_nonneg (N.trips q).nodes hau
            have hub_dist : pathDist N.edgeLen (N.trips q) (.net u) (.net b) ≤ N.range := by
              simp only [pathDist_def] at hab ⊢
              linarith
            have happ : appearsAfter (N.trips q) (.net u) (.net b) := by
              rw [appearsAfter_iff]
              refine ⟨hi_ext, ?_, ?_⟩
              · exact (TripPath.mem_extNodes_iff (N.trips q) (.net b)).mpr
                  (Or.inr (Or.inl ⟨b, hb_mem, rfl⟩))
              · rw [idxOf_extNodes_net (N.trips q) hu, idxOf_extNodes_net (N.trips q) hb_mem]
                omega
            have hmemA : ExtNode.net b ∈ accessibleSet N q (.net u) :=
              mem_accessibleSet_iff.mpr ⟨happ, by simpa using hub_dist⟩
            have hfalse := hall (.net b) hmemA
            simp [hb_true] at hfalse

/-! ### Section 2: Phase-Oracle Boolean Formula (Equation (33)) and Integer-Weight Bridge -/

/-- Literal Boolean expression written in Equation (33) (`\label{EQ:logicalExp}`, line 1083),
indexing $i \in \mathcal{N}_q$ and omitting the auxiliary origin $O$. -/
noncomputable def literalPhaseOracleFormula {V Q : Type*} [Fintype V] [Fintype Q] [DecidableEq V]
    (N : TransportationNetwork V Q) (S_ext : ExtNode V → Bool) : Bool := by
  classical
  exact (S_ext .origin && S_ext .dest) &&
    decide (∀ q : Q, ∀ v ∈ (N.trips q).nodes,
      S_ext (.net v) = false ∨ ∃ j ∈ accessibleFinset N q (.net v), S_ext j = true)

/-- Repaired Boolean expression for Equation (33), indexing $i \in \mathcal{N}_q \cup \{O\}$
(`checkNodes`) so that the origin constraint is enforced alongside intermediate nodes. -/
noncomputable def repairedPhaseOracleFormula {V Q : Type*} [Fintype V] [Fintype Q] [DecidableEq V]
    (N : TransportationNetwork V Q) (S_ext : ExtNode V → Bool) : Bool := by
  classical
  exact (S_ext .origin && S_ext .dest) &&
    decide (∀ q : Q, ∀ i ∈ (N.trips q).checkNodes,
      S_ext i = false ∨ ∃ j ∈ accessibleFinset N q i, S_ext j = true)

/-- Exact equivalence between `repairedPhaseOracleFormula` and Constraints (2)–(4). -/
theorem repairedPhaseOracleFormula_eq_true_iff {V Q : Type*} [Fintype V] [Fintype Q]
    [DecidableEq V] (N : TransportationNetwork V Q) (S_ext : ExtNode V → Bool) :
    repairedPhaseOracleFormula N S_ext = true ↔
      SatisfiesBoundary S_ext ∧ MeetsCoverageInequality N S_ext := by
  classical
  rw [meetsCoverageInequality_iff_no_isolated, satisfiesBoundary_iff]
  unfold repairedPhaseOracleFormula
  simp only [Bool.and_eq_true, decide_eq_true_eq, mem_accessibleFinset_iff, isIsolatedNode_iff]
  constructor
  · rintro ⟨hB, hall⟩
    refine ⟨hB, fun q i hi ⟨hSi, hiso⟩ ↦ ?_⟩
    rcases hall q i hi with hfalse | ⟨j, hj, hSj⟩
    · exact Bool.noConfusion (hfalse.symm.trans hSi)
    · exact Bool.noConfusion ((hiso j hj).symm.trans hSj)
  · rintro ⟨hB, hno⟩
    refine ⟨hB, fun q i hi ↦ ?_⟩
    cases hSi : S_ext i
    · exact Or.inl rfl
    · right
      have hnot := hno q i hi
      rw [not_and, Classical.not_forall] at hnot
      obtain ⟨j, hj⟩ := hnot hSi
      rw [not_imp, Bool.not_eq_false] at hj
      exact ⟨j, hj.1, hj.2⟩

end Papers.arxiv_2410_16231

end

@[expose] public section

namespace Papers.arxiv_2410_16231

/-- Computable per-trip feasibility checker for networks with natural-number edge lengths `wNat`
and even driving range `R = 2 * halfR`. -/
def checkTripHalfRange {V : Type*} [DecidableEq V] (wNat : V → V → ℕ) (halfR : ℕ)
    (p : TripPath V) (S : V → Bool) : Bool :=
  p.checkNodes.all fun i ↦
    !(extPlacement S i) ||
      p.extNodes.any fun j ↦
        decide (p.extNodes.idxOf i < p.extNodes.idxOf j) &&
        decide (extPos wNat p j - extPos wNat p i ≤
          match i, j with | .net _, .net _ => 2 * halfR | _, _ => halfR) &&
        extPlacement S j

lemma checkTripHalfRange_def {V : Type*} [DecidableEq V] (wNat : V → V → ℕ) (halfR : ℕ)
    (p : TripPath V) (S : V → Bool) :
    checkTripHalfRange wNat halfR p S =
      p.checkNodes.all fun i ↦
        !(extPlacement S i) ||
          p.extNodes.any fun j ↦
            decide (p.extNodes.idxOf i < p.extNodes.idxOf j) &&
            decide (extPos wNat p j - extPos wNat p i ≤
              match i, j with | .net _, .net _ => 2 * halfR | _, _ => halfR) &&
            extPlacement S j := by
  rfl

/-- Natural-number edge distances (in miles) on the four-node example corridor `1–2–3–4`
(`Fin 4` indexed `0, 1, 2, 3` for nodes `1, 2, 3, 4`): `d(1, 2) = 40`, `d(2, 3) = 70`,
`d(3, 4) = 30`. -/
def corridorEdgeNat (u v : Fin 4) : ℕ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 40
  else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 70
  else if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 30
  else 0

/-- The single predetermined route `[1, 2, 3, 4]` (`[0, 1, 2, 3]` in `Fin 4`) of Section 5.1. -/
def corridorTrip : TripPath (Fin 4) where
  nodes := [0, 1, 2, 3]
  nonempty := by decide
  nodup := by decide

end Papers.arxiv_2410_16231

end

public section

namespace Papers.arxiv_2410_16231

/-- Exact bridge from the real-valued `IsFeasiblePlacement` to the computable Boolean checker
`checkTripHalfRange` when `N.edgeLen u v = (wNat u v : ℝ)`, `N.range = (2 * halfR : ℝ)`, and
`N.trips = trips`. -/
theorem isFeasiblePlacement_iff_checkTripHalfRange {V Q : Type*} [Fintype V] [Fintype Q]
    [DecidableEq V] (N : TransportationNetwork V Q) (wNat : V → V → ℕ) (halfR : ℕ)
    (trips : Q → TripPath V) (hw : ∀ u v, N.edgeLen u v = (wNat u v : ℝ))
    (hR : N.range = (2 * halfR : ℝ)) (htrips : ∀ q, N.trips q = trips q) (S : V → Bool) :
    IsFeasiblePlacement N S ↔
      decide (∀ q : Q, checkTripHalfRange wNat halfR (trips q) S = true) = true := by
  have hextPos : ∀ (p : TripPath V) (x : ExtNode V),
      extPos N.edgeLen p x = ↑(extPos wNat p x) := by
    intro p x
    have hfun : N.edgeLen = fun u v ↦ (wNat u v : ℝ) := funext fun u ↦ funext fun v ↦ hw u v
    cases x <;> simp [hfun, stepPos_cast_nat]
  have hle_iff : ∀ (p : TripPath V) {i j : ExtNode V}, appearsAfter p i j →
      (pathDist N.edgeLen p i j ≤ pairThreshold N.range i j ↔
        extPos wNat p j - extPos wNat p i ≤
          match i, j with | .net _, .net _ => 2 * halfR | _, _ => halfR) := by
    intro p i j happ
    have hmon_real : extPos N.edgeLen p i ≤ extPos N.edgeLen p j :=
      extPos_le_of_appearsAfter N.edgeLen_nonneg happ
    rw [hextPos p i, hextPos p j] at hmon_real
    have hmon_nat : extPos wNat p i ≤ extPos wNat p j := Nat.cast_le.mp hmon_real
    rw [pathDist_def, hextPos p i, hextPos p j, hR]
    rcases i with _ | u | _ <;> rcases j with _ | v | _
    · simp only [pairThreshold_origin_left]
      have hhalf : (2 * (halfR : ℝ)) / 2 = (halfR : ℝ) := by ring
      rw [hhalf, ← Nat.cast_sub hmon_nat]; exact Nat.cast_le
    · simp only [pairThreshold_origin_left]
      have hhalf : (2 * (halfR : ℝ)) / 2 = (halfR : ℝ) := by ring
      rw [hhalf, ← Nat.cast_sub hmon_nat]; exact Nat.cast_le
    · simp only [pairThreshold_origin_left]
      have hhalf : (2 * (halfR : ℝ)) / 2 = (halfR : ℝ) := by ring
      rw [hhalf, ← Nat.cast_sub hmon_nat]; exact Nat.cast_le
    · simp only [pairThreshold_origin_right]
      have hhalf : (2 * (halfR : ℝ)) / 2 = (halfR : ℝ) := by ring
      rw [hhalf, ← Nat.cast_sub hmon_nat]; exact Nat.cast_le
    · simp only [pairThreshold_net_net]
      rw [← Nat.cast_sub hmon_nat, ← Nat.cast_two, ← Nat.cast_mul]; exact Nat.cast_le
    · simp only [pairThreshold_dest_right]
      have hhalf : (2 * (halfR : ℝ)) / 2 = (halfR : ℝ) := by ring
      rw [hhalf, ← Nat.cast_sub hmon_nat]; exact Nat.cast_le
    · exact (not_appearsAfter_dest_left p .origin happ).elim
    · exact (not_appearsAfter_dest_left p (.net v) happ).elim
    · exact (not_appearsAfter_dest_left p .dest happ).elim
  rw [isFeasiblePlacement_iff_no_isolated]
  simp only [decide_eq_true_eq, checkTripHalfRange, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true, isIsolatedNode_iff,
    mem_accessibleSet_iff, htrips]
  constructor
  · intro hno q i hi
    cases hSi : extPlacement S i
    · exact Or.inl rfl
    · right
      have hnot := hno q i hi
      rw [not_and, Classical.not_forall] at hnot
      obtain ⟨j, hj⟩ := hnot hSi
      rw [not_imp, Bool.not_eq_false] at hj
      rcases hj with ⟨⟨happ, hdist⟩, hSj⟩
      have happ' := appearsAfter_iff.mp happ
      exact ⟨j, happ'.2.1, ⟨happ'.2.2, (hle_iff (trips q) happ).mp hdist⟩, hSj⟩
  · intro hall q i hi ⟨hSi, hiso⟩
    have hi_ext : i ∈ (trips q).extNodes := by
      rcases (TripPath.mem_checkNodes_iff (trips q) i).mp hi with rfl | ⟨u, hu, rfl⟩
      · simp
      · exact (TripPath.mem_extNodes_iff (trips q) (.net u)).mpr (Or.inr (Or.inl ⟨u, hu, rfl⟩))
    rcases hall q i hi with hfalse | ⟨j, hj_mem, ⟨hlt, hdist_nat⟩, hSj⟩
    · exact Bool.noConfusion (hfalse.symm.trans hSi)
    · have happ : appearsAfter (trips q) i j :=
        appearsAfter_iff.mpr ⟨hi_ext, hj_mem, hlt⟩
      have hdist := (hle_iff (trips q) happ).mpr hdist_nat
      exact Bool.noConfusion ((hiso j ⟨happ, hdist⟩).symm.trans hSj)

/-! ### Section 3: Section 5.1 Four-Node Corridor Benchmark (Figures 8–9, Table 3) -/

/-- Underlying path graph `1–2–3–4` of Section 5.1 (`\label{fig:Onepath}`). -/
def corridorGraph : SimpleGraph (Fin 4) where
  Adj u v := (u.1 + 1 = v.1) ∨ (v.1 + 1 = u.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- The Section 5.1 four-node corridor `TransportationNetwork` with EV range `R = 100` miles. -/
def corridorNetwork : TransportationNetwork (Fin 4) Unit where
  graph := corridorGraph
  edgeLen u v := (corridorEdgeNat u v : ℝ)
  edgeLen_symm u v := by fin_cases u <;> fin_cases v <;> rfl
  edgeLen_nonneg _ _ := Nat.cast_nonneg _
  range := 100
  range_pos := by norm_num
  trips _ := corridorTrip
  trips_valid _ := by simp [corridorTrip, corridorGraph]

private lemma corridor_mem_accessibleSet_iff (i j : ExtNode (Fin 4)) :
    j ∈ accessibleSet corridorNetwork () i ↔
      (corridorTrip.extNodes.contains i && corridorTrip.extNodes.contains j &&
        decide (corridorTrip.extNodes.idxOf i < corridorTrip.extNodes.idxOf j) &&
        decide (extPos corridorEdgeNat corridorTrip j - extPos corridorEdgeNat corridorTrip i ≤
          match i, j with | .net _, .net _ => 100 | _, _ => 50)) = true := by
  have hext : ∀ x : ExtNode (Fin 4),
      extPos corridorNetwork.edgeLen corridorTrip x = ↑(extPos corridorEdgeNat corridorTrip x) := by
    intro x
    cases x <;> simp [corridorNetwork, stepPos_cast_nat]
  simp only [mem_accessibleSet_iff, appearsAfter_iff, corridorNetwork, Bool.and_eq_true,
    List.contains_iff_mem, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun hi ↦ and_congr_right fun hj ↦ and_congr_right fun hlt ↦ ?_
  have happ : appearsAfter corridorTrip i j :=
    appearsAfter_iff.mpr ⟨hi, hj, hlt⟩
  have hmon_real : extPos (fun u v ↦ (corridorEdgeNat u v : ℝ)) corridorTrip i ≤
      extPos (fun u v ↦ (corridorEdgeNat u v : ℝ)) corridorTrip j :=
    extPos_le_of_appearsAfter (fun _ _ ↦ Nat.cast_nonneg _) happ
  have hmon : extPos corridorEdgeNat corridorTrip i ≤ extPos corridorEdgeNat corridorTrip j := by
    have h1 := hext i; have h2 := hext j
    dsimp [corridorNetwork] at h1 h2
    rw [h1, h2] at hmon_real
    exact Nat.cast_le.mp hmon_real
  have h1 := hext i; have h2 := hext j
  dsimp [corridorNetwork] at h1 h2
  rw [pathDist_def, h1, h2, ← Nat.cast_sub hmon]
  rcases i with _ | u | _ <;> rcases j with _ | v | _
  · simp; norm_num
  · simp; norm_num
  · simp; norm_num
  · simp; norm_num
  · simp
  · simp; norm_num
  · exact (not_appearsAfter_dest_left corridorTrip .origin happ).elim
  · exact (not_appearsAfter_dest_left corridorTrip (.net v) happ).elim
  · exact (not_appearsAfter_dest_left corridorTrip .dest happ).elim

/-- Table 3 (`\label{tab:Ax}`) verification: accessible set of `origin` ($O$) is `{1, 2}`
(`{.net 0, .net 1}`), and accessible sets of `1, 2, 3, 4, D` match `{2}`, `{3, 4}`, `{4, D}`,
`{D}`, `∅`. -/
theorem corridor_table3_accessibleSets :
    accessibleSet corridorNetwork () .origin = {.net 0, .net 1} ∧
    accessibleSet corridorNetwork () (.net 0) = {.net 1} ∧
    accessibleSet corridorNetwork () (.net 1) = {.net 2, .net 3} ∧
    accessibleSet corridorNetwork () (.net 2) = {.net 3, .dest} ∧
    accessibleSet corridorNetwork () (.net 3) = {.dest} ∧
    accessibleSet corridorNetwork () .dest = ∅ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, accessibleSet_dest _ _⟩ <;>
  · ext j
    rw [corridor_mem_accessibleSet_iff]
    rcases j with _ | v | _
    · decide
    · fin_cases v <;> decide
    · decide

/-- Boundary discrepancy witness (`README.md#formalization-notes`): under strict `< R`, node `2`
(`Fin 4` index `1`)
excludes node `4` (`Fin 4` index `3`, at distance `70 + 30 = 100 = R`), contradicting Table 3
(`A_2 = {3, 4}`). -/
theorem corridor_strictAccessibleSet_node2_ne_table3 :
    ExtNode.net (3 : Fin 4) ∈ accessibleSet corridorNetwork () (.net 1) ∧
    ExtNode.net (3 : Fin 4) ∉ strictAccessibleSet corridorNetwork () (.net 1) := by
  constructor
  · rw [corridor_table3_accessibleSets.2.2.1]; simp
  · rw [mem_strictAccessibleSet_iff]
    rintro ⟨_, hlt⟩
    have hext1 : extPos corridorNetwork.edgeLen corridorTrip (.net 1) =
        ↑(extPos corridorEdgeNat corridorTrip (.net 1)) := by
      simp [corridorNetwork, stepPos_cast_nat]
    have hext3 : extPos corridorNetwork.edgeLen corridorTrip (.net 3) =
        ↑(extPos corridorEdgeNat corridorTrip (.net 3)) := by
      simp [corridorNetwork, stepPos_cast_nat]
    have hv1 : extPos corridorEdgeNat corridorTrip (.net 1) = 40 := by decide
    have hv3 : extPos corridorEdgeNat corridorTrip (.net 3) = 140 := by decide
    have hd :
        pathDist corridorNetwork.edgeLen (corridorNetwork.trips ()) (.net 1) (.net 3) = 100 := by
      change pathDist corridorNetwork.edgeLen corridorTrip (.net 1) (.net 3) = 100
      rw [pathDist_def, hext1, hext3, hv1, hv3]
      norm_num
    have ht : pairThreshold corridorNetwork.range (ExtNode.net (1 : Fin 4)) (.net 3) = 100 := by
      simp [corridorNetwork]
    linarith

/-- Equation (33) discrepancy witness (`README.md#formalization-notes`): the all-zeros station
placement `S ≡ false`
with `S_O = S_D = true` evaluates literal Equation (33) (`literalPhaseOracleFormula`) to `true`
on `corridorNetwork`, yet fails `IsFeasiblePlacement` (violating Constraint (2) at `origin`). -/
theorem corridor_literalPhaseOracleFormula_false_placement :
    literalPhaseOracleFormula corridorNetwork (extPlacement (fun _ : Fin 4 ↦ false)) = true ∧
    ¬ IsFeasiblePlacement corridorNetwork (fun _ : Fin 4 ↦ false) := by
  constructor
  · classical
    unfold literalPhaseOracleFormula
    simp
  · rw [isFeasiblePlacement_iff_checkTripHalfRange corridorNetwork corridorEdgeNat 50
      (fun _ ↦ corridorTrip) (fun _ _ ↦ rfl) (by dsimp [corridorNetwork]; norm_num)
      (fun _ ↦ rfl)]
    decide

/-- Optimal placement theorem on the Section 5.1 four-node corridor: `{2, 3}` (`![false, true,
true, false]`) and `{2, 4}` (`![false, true, false, true]`) are optimal feasible placements of
minimum station count `2`. -/
theorem corridor_optimal_stationCount_eq_two :
    IsOptimalPlacement corridorNetwork ![false, true, true, false] ∧
    IsOptimalPlacement corridorNetwork ![false, true, false, true] ∧
    stationCount (![false, true, true, false] : Fin 4 → Bool) = 2 := by
  have hbridge : ∀ S : Fin 4 → Bool,
      IsFeasiblePlacement corridorNetwork S ↔
        decide (∀ q : Unit,
          checkTripHalfRange corridorEdgeNat 50 corridorTrip S = true) = true :=
    isFeasiblePlacement_iff_checkTripHalfRange corridorNetwork corridorEdgeNat 50
      (fun _ ↦ corridorTrip) (fun _ _ ↦ rfl) (by dsimp [corridorNetwork]; norm_num)
      (fun _ ↦ rfl)
  have hmin : ∀ S : Fin 4 → Bool,
      decide (∀ q : Unit,
        checkTripHalfRange corridorEdgeNat 50 corridorTrip S = true) = true →
      2 ≤ stationCount S := by decide
  refine ⟨isOptimalPlacement_iff.mpr ⟨(hbridge _).mpr (by decide), fun S' hS' ↦ ?_⟩,
    isOptimalPlacement_iff.mpr ⟨(hbridge _).mpr (by decide), fun S' hS' ↦ ?_⟩, by decide⟩
  · calc
      stationCount (![false, true, true, false] : Fin 4 → Bool) = 2 := by decide
      _ ≤ stationCount S' := hmin S' ((hbridge S').mp hS')
  · calc
      stationCount (![false, true, false, true] : Fin 4 → Bool) = 2 := by decide
      _ ≤ stationCount S' := hmin S' ((hbridge S').mp hS')

end Papers.arxiv_2410_16231
