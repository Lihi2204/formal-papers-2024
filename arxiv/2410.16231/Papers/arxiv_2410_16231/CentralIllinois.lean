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

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Papers.arxiv_2410_16231.Corridor

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Central Illinois Seven-City Network, Shortest-Path Trips, and Optimal Placements

Formalizes Section 7 (`Analysis and Results`, `main.tex` lines 460–585) of Tina Radvand, Alireza
Talebpour, and Homa Khosravian, *"A Quantum Optimization Algorithm for Optimal Electric Vehicle
Charging Station Placement for Intercity Trips"* (`arXiv:2410.16231v3`), under standard Lean
axioms.

## Main declarations

- **Seven-city Central Illinois network & shortest paths**: `illinoisEdgeNat`, `illinoisGraph`,
  `isODCity`, `IllinoisOD`, `card_illinoisOD`, `illinoisShortestNodes`, `illinoisTrip`,
  `illinoisDist`, `walkWeight`, `illinoisNetwork`, `illinoisDist_le_walkWeight`,
  `illinoisTrip_is_shortest_walk`, `illinois_lincoln_hub_witness`.
- **Feasible & optimal station placements**:
  `placement_2_3_5`, `placement_1_3_5`, `placement_1_5_7`, `placement_2_3_5_7`,
  `placement_1_3_5_7`, `placement_1_2_5_fig21b`, `illinois_no_feasible_le_two`,
  `illinois_feasible_three_iff`, `illinois_optimal_iff`,
  `illinois_table4_suboptimal_four_stations`, `illinois_fig21b_shaded_1_2_5_not_feasible`,
  `illinois_repairedPhaseOracleFormula_iff`, `illinois_seven_trials_prob_gt_99_percent`.

## Source correspondence

- `main.tex`, Section 7 (lines 460–585):
  Central Illinois road map (`fig:roads`, line 464), 7-node network (`fig:Network`, lines
  469–490), logical expression (`EQ:logicalExp`, line 496), and optimal placement subfigures
  (`fig:ev_subfigs`, `fig:ev_2_3_5`, `fig:ev_1_3_5`, lines 523–574). (In `v3`, `fig:ev_1_3_5`
  already shades `{1, 3, 5}` matching its caption; `illinois_fig21b_shaded_1_2_5_not_feasible`
  is retained as a feasibility witness for `{1, 2, 5}` vs. `{1, 3, 5}`.)
-/

@[expose] public section

namespace Papers.arxiv_2410_16231

/-! ### Section 1: Seven-City Graph Distances, O-D Pairs, and Shortest-Path Routes -/

/-- Symmetric highway distances (in miles) for the 7-node Central Illinois network of Figure 20
(`\label{fig:Network}`, lines 1059–1068), indexed in `Fin 7` as `0`: Champaign (`1`),
`1`: Bloomington (`2`), `2`: Decatur (`3`), `3`: Lincoln (`4`), `4`: Peoria (`5`),
`5`: Galesburg (`6`), and `6`: Springfield (`7`). -/
def illinoisEdgeNat (u v : Fin 7) : ℕ :=
  match u.1, v.1 with
  | 0, 1 | 1, 0 => 82
  | 0, 2 | 2, 0 => 79
  | 1, 2 | 2, 1 => 74
  | 1, 4 | 4, 1 => 61
  | 4, 5 | 5, 4 => 77
  | 1, 3 | 3, 1 => 52
  | 3, 2 | 2, 3 => 55
  | 3, 6 | 6, 3 => 55
  | 3, 4 | 4, 3 => 72
  | 2, 6 | 6, 2 => 65
  | _, _ => 0

/-- Boolean indicator of the six populated origin-destination cities (Champaign, Bloomington,
Decatur, Peoria, Galesburg, Springfield), excluding the transfer hub Lincoln (`3`, node `4`). -/
def isODCity (v : Fin 7) : Bool :=
  v != 3

/-- Carrier of the 30 directed origin-destination city pairs `(origin, dest)` in Section 7
(line 1035), excluding Lincoln (`3`) as origin or destination and excluding self-trips. -/
abbrev IllinoisOD : Type :=
  {p : Fin 7 × Fin 7 // isODCity p.1 = true ∧ isODCity p.2 = true ∧ p.1 ≠ p.2}

/-- Ordered node sequence of the unique shortest road path between any two Central Illinois O-D
cities (with singleton `[u]` on diagonal or hub-endpoint pairs). -/
def illinoisShortestNodes (u v : Fin 7) : List (Fin 7) :=
  match u.1, v.1 with
  | 0, 1 => [0, 1]
  | 0, 2 => [0, 2]
  | 0, 4 => [0, 1, 4]
  | 0, 5 => [0, 1, 4, 5]
  | 0, 6 => [0, 2, 6]
  | 1, 0 => [1, 0]
  | 1, 2 => [1, 2]
  | 1, 4 => [1, 4]
  | 1, 5 => [1, 4, 5]
  | 1, 6 => [1, 3, 6]
  | 2, 0 => [2, 0]
  | 2, 1 => [2, 1]
  | 2, 4 => [2, 3, 4]
  | 2, 5 => [2, 3, 4, 5]
  | 2, 6 => [2, 6]
  | 4, 0 => [4, 1, 0]
  | 4, 1 => [4, 1]
  | 4, 2 => [4, 3, 2]
  | 4, 5 => [4, 5]
  | 4, 6 => [4, 3, 6]
  | 5, 0 => [5, 4, 1, 0]
  | 5, 1 => [5, 4, 1]
  | 5, 2 => [5, 4, 3, 2]
  | 5, 4 => [5, 4]
  | 5, 6 => [5, 4, 3, 6]
  | 6, 0 => [6, 2, 0]
  | 6, 1 => [6, 3, 1]
  | 6, 2 => [6, 2]
  | 6, 4 => [6, 3, 4]
  | 6, 5 => [6, 3, 4, 5]
  | _, _ => [u]

/-- Predetermined shortest-path route `TripPath (Fin 7)` for each directed O-D pair
`q : IllinoisOD`. -/
def illinoisTrip (q : IllinoisOD) : TripPath (Fin 7) where
  nodes := illinoisShortestNodes q.1.1 q.1.2
  nonempty := by revert q; decide
  nodup := by revert q; decide

/-- All-pairs shortest-path distance table (in miles) across all 7 Central Illinois nodes. -/
def illinoisDist (u v : Fin 7) : ℕ :=
  match u.1, v.1 with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => 0
  | 0, 1 | 1, 0 => 82
  | 0, 2 | 2, 0 => 79
  | 0, 3 | 3, 0 => 134
  | 0, 4 | 4, 0 => 143
  | 0, 5 | 5, 0 => 220
  | 0, 6 | 6, 0 => 144
  | 1, 2 | 2, 1 => 74
  | 1, 3 | 3, 1 => 52
  | 1, 4 | 4, 1 => 61
  | 1, 5 | 5, 1 => 138
  | 1, 6 | 6, 1 => 107
  | 2, 3 | 3, 2 => 55
  | 2, 4 | 4, 2 => 127
  | 2, 5 | 5, 2 => 204
  | 2, 6 | 6, 2 => 65
  | 3, 4 | 4, 3 => 72
  | 3, 5 | 5, 3 => 149
  | 3, 6 | 6, 3 => 55
  | 4, 5 | 5, 4 => 77
  | 4, 6 | 6, 4 => 127
  | 5, 6 | 6, 5 => 204
  | _, _ => 0

/-- Total edge-weight sum along a graph walk `p : G.Walk u v`. -/
def walkWeight {V : Type*} (wNat : V → V → ℕ) {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : ℕ :=
  (p.darts.map fun d ↦ wNat d.fst d.snd).sum

end Papers.arxiv_2410_16231

end

public section

namespace Papers.arxiv_2410_16231

/-! ### Section 2: Network Structure, Shortest-Walk Optimality, and Lincoln Hub Witness -/

lemma illinoisEdgeNat_symm (u v : Fin 7) : illinoisEdgeNat u v = illinoisEdgeNat v u := by
  fin_cases u <;> fin_cases v <;> rfl

/-- Underlying undirected 7-city Central Illinois road graph (`\label{fig:Network}`). -/
def illinoisGraph : SimpleGraph (Fin 7) where
  Adj u v := 0 < illinoisEdgeNat u v
  symm := ⟨fun u v h ↦ by rw [illinoisEdgeNat_symm v u]; exact h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

instance instDecidableRelIllinoisAdj : DecidableRel illinoisGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (0 < illinoisEdgeNat u v))

/-- There are exactly `6 × 5 = 30` directed O-D city pairs in `IllinoisOD`. -/
@[simp]
theorem card_illinoisOD : Fintype.card IllinoisOD = 30 := by decide

/-- The Central Illinois `TransportationNetwork` of Section 7 with EV driving range `R = 260`
miles (`halfR = 130` miles) and all 30 shortest-path intercity routes. -/
def illinoisNetwork : TransportationNetwork (Fin 7) IllinoisOD where
  graph := illinoisGraph
  edgeLen u v := (illinoisEdgeNat u v : ℝ)
  edgeLen_symm u v := by simp [illinoisEdgeNat_symm u v]
  edgeLen_nonneg _ _ := Nat.cast_nonneg _
  range := 260
  range_pos := by norm_num
  trips := illinoisTrip
  trips_valid q := by revert q; decide

@[simp]
lemma walkWeight_nil {V : Type*} (wNat : V → V → ℕ) {G : SimpleGraph V} (u : V) :
    walkWeight wNat (.nil : G.Walk u u) = 0 := by rfl

@[simp]
lemma walkWeight_cons {V : Type*} (wNat : V → V → ℕ) {G : SimpleGraph V} {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    walkWeight wNat (.cons h p) = wNat u v + walkWeight wNat p := by
  simp [walkWeight]

private lemma illinoisDist_self (u : Fin 7) : illinoisDist u u = 0 := by
  fin_cases u <;> rfl

private lemma illinoisDist_triangle :
    ∀ u v w : Fin 7, illinoisGraph.Adj u v →
      illinoisDist u w ≤ illinoisEdgeNat u v + illinoisDist v w := by
  decide

/-- Dynamic-programming / Bellman lower bound: `illinoisDist u w` lower-bounds the edge-weight sum
of every walk from `u` to `w` in `illinoisGraph`. -/
theorem illinoisDist_le_walkWeight {u w : Fin 7} (p : illinoisGraph.Walk u w) :
    illinoisDist u w ≤ walkWeight illinoisEdgeNat p := by
  induction p with
  | nil => simp [illinoisDist_self]
  | @cons a b c hadj tail ih =>
    calc
      illinoisDist a c ≤ illinoisEdgeNat a b + illinoisDist b c :=
        illinoisDist_triangle a b c hadj
      _ ≤ illinoisEdgeNat a b + walkWeight illinoisEdgeNat tail := Nat.add_le_add_left ih _
      _ = walkWeight illinoisEdgeNat (.cons hadj tail) := rfl

private lemma walkWeight_ofSupport_eq_stepPos {V : Type*} (wNat : V → V → ℕ) {G : SimpleGraph V} :
    ∀ (L : List V) (hne : L ≠ []) (hch : L.IsChain G.Adj),
      walkWeight wNat (SimpleGraph.Walk.ofSupport L hne hch) = stepPos wNat L (L.length - 1)
  | [], hne, _ => (hne rfl).elim
  | [_], _, _ => rfl
  | u :: v :: vs, _, hch => by
    change wNat u v +
      walkWeight wNat (SimpleGraph.Walk.ofSupport (v :: vs) (vs.cons_ne_nil v) hch.of_cons) = _
    rw [walkWeight_ofSupport_eq_stepPos wNat (v :: vs) (vs.cons_ne_nil v) hch.of_cons]
    rcases vs with _ | ⟨z, zs⟩ <;> rfl

/-- Canonical `illinoisGraph.Walk` traced by `illinoisTrip q` from `q.val.1` to `q.val.2`. -/
def illinoisTripWalk (q : IllinoisOD) : illinoisGraph.Walk q.val.1 q.val.2 :=
  have hhead : (illinoisTrip q).nodes.head (illinoisTrip q).nonempty = q.val.1 := by
    revert q; decide
  have hlast : (illinoisTrip q).nodes.getLast (illinoisTrip q).nonempty = q.val.2 := by
    revert q; decide
  hhead ▸ hlast ▸ SimpleGraph.Walk.ofSupport (illinoisTrip q).nodes (illinoisTrip q).nonempty
    (illinoisNetwork.trips_valid q)

/-- **Shortest-Path Optimality of `illinoisTrip`**: every predetermined route `illinoisTrip q`
starts at `q.val.1`, ends at `q.val.2`, achieves `illinoisDist q.val.1 q.val.2`, and has total road
length `≤` the edge-weight sum of every walk in `illinoisGraph` between `q.val.1` and `q.val.2`. -/
theorem illinoisTrip_is_shortest_walk (q : IllinoisOD) :
    (illinoisTrip q).nodes.head (illinoisTrip q).nonempty = q.val.1 ∧
    (illinoisTrip q).nodes.getLast (illinoisTrip q).nonempty = q.val.2 ∧
    extPos illinoisEdgeNat (illinoisTrip q) .dest = illinoisDist q.val.1 q.val.2 ∧
    walkWeight illinoisEdgeNat (illinoisTripWalk q) =
      extPos illinoisEdgeNat (illinoisTrip q) .dest ∧
    ∀ p : illinoisGraph.Walk q.val.1 q.val.2,
      extPos illinoisEdgeNat (illinoisTrip q) .dest ≤ walkWeight illinoisEdgeNat p := by
  have hmeta :
      (illinoisTrip q).nodes.head (illinoisTrip q).nonempty = q.val.1 ∧
      (illinoisTrip q).nodes.getLast (illinoisTrip q).nonempty = q.val.2 ∧
      extPos illinoisEdgeNat (illinoisTrip q) .dest = illinoisDist q.val.1 q.val.2 := by
    revert q; decide
  refine ⟨hmeta.1, hmeta.2.1, hmeta.2.2, ?_, fun p ↦ ?_⟩
  · unfold illinoisTripWalk
    have hsubst : ∀ {a b a' b' : Fin 7} (w : illinoisGraph.Walk a b) (ha : a = a') (hb : b = b'),
        walkWeight illinoisEdgeNat (ha ▸ hb ▸ w) = walkWeight illinoisEdgeNat w := by
      intro a b a' b' w ha hb; subst ha hb; rfl
    rw [hsubst]
    exact walkWeight_ofSupport_eq_stepPos illinoisEdgeNat (illinoisTrip q).nodes
      (illinoisTrip q).nonempty (illinoisNetwork.trips_valid q)
  · rw [hmeta.2.2]
    exact illinoisDist_le_walkWeight p

/-- **Lincoln Hub Witness** (Section 7, line 1035): no trip in `IllinoisOD` originates at or is
destined for Lincoln (`3`, node `4`), yet Lincoln lies on shortest intercity routes (e.g.
Bloomington–Springfield `[1, 3, 6]` of length `52 + 55 = 107 < 74 + 65 = 139`). -/
theorem illinois_lincoln_hub_witness :
    (∀ q : IllinoisOD, q.val.1 ≠ 3 ∧ q.val.2 ≠ 3) ∧
    ∃ q : IllinoisOD, (3 : Fin 7) ∈ (illinoisTrip q).nodes ∧
      extPos illinoisEdgeNat (illinoisTrip q) .dest = 107 := by
  refine ⟨by decide, ⟨⟨(1, 6), by decide⟩, by decide, by decide⟩⟩

/-! ### Section 3: Complete Classification of Feasible & Optimal Placements (Table 4 & Fig. 21) -/

/-- Optimal 3-station placement `0110100` at nodes `{2, 3, 5}` (Bloomington, Decatur, Peoria;
Table 4 Experiments 2 & 3, Figure 21(a) `\label{subfig:ev_2_3_5}`). -/
def placement_2_3_5 : Fin 7 → Bool :=
  ![false, true, true, false, true, false, false]

/-- Optimal 3-station placement `1010100` at nodes `{1, 3, 5}` (Champaign, Decatur, Peoria;
Table 4 Experiment 7, Figure 21(b) caption `\label{subfig:ev_1_3_5}`). -/
def placement_1_3_5 : Fin 7 → Bool :=
  ![true, false, true, false, true, false, false]

/-- Optimal 3-station placement `1000101` at nodes `{1, 5, 7}` (Champaign, Peoria, Springfield). -/
def placement_1_5_7 : Fin 7 → Bool :=
  ![true, false, false, false, true, false, true]

/-- Suboptimal 4-station placement `0110101` at nodes `{2, 3, 5, 7}` (Table 4 Experiment 1). -/
def placement_2_3_5_7 : Fin 7 → Bool :=
  ![false, true, true, false, true, false, true]

/-- Suboptimal 4-station placement `1010101` at nodes `{1, 3, 5, 7}` (Table 4 Experiments 5 & 6). -/
def placement_1_3_5_7 : Fin 7 → Bool :=
  ![true, false, true, false, true, false, true]

/-- Infeasible 3-station placement `1100100` at nodes `{1, 2, 5}` shaded in the TikZ diagram of
Figure 21(b) (lines 1149–1155, contradicting its caption `{1, 3, 5}`). -/
def placement_1_2_5_fig21b : Fin 7 → Bool :=
  ![true, true, false, false, true, false, false]

private def odPairsList : List (Fin 7 × Fin 7) :=
  ((List.finRange 7).flatMap fun u ↦
    (List.finRange 7).filterMap fun v ↦
      if isODCity u && isODCity v && decide (u ≠ v) then some (u, v) else none)

private lemma mem_odPairsList_iff (p : Fin 7 × Fin 7) :
    p ∈ odPairsList ↔ isODCity p.1 = true ∧ isODCity p.2 = true ∧ p.1 ≠ p.2 := by
  revert p; decide

private def checkIllinoisAll (S : Fin 7 → Bool) : Bool :=
  odPairsList.all fun p ↦
    checkTripHalfRange illinoisEdgeNat 130
      ⟨illinoisShortestNodes p.1 p.2,
        match p.1, p.2 with | ⟨a, ha⟩, ⟨b, hb⟩ => by revert a b ha hb; decide,
        match p.1, p.2 with | ⟨a, ha⟩, ⟨b, hb⟩ => by revert a b ha hb; decide⟩ S

private lemma isFeasiblePlacement_illinois_iff (S : Fin 7 → Bool) :
    IsFeasiblePlacement illinoisNetwork S ↔ checkIllinoisAll S = true := by
  rw [isFeasiblePlacement_iff_checkTripHalfRange illinoisNetwork illinoisEdgeNat 130 illinoisTrip
    (fun _ _ ↦ rfl) (by dsimp [illinoisNetwork]; norm_num) (fun _ ↦ rfl)]
  simp only [decide_eq_true_eq, checkIllinoisAll, List.all_eq_true]
  constructor
  · intro hall p hp
    have hmem := (mem_odPairsList_iff p).mp hp
    exact hall ⟨p, hmem⟩
  · intro hall q
    exact hall q.1 ((mem_odPairsList_iff q.1).mpr q.2)

private lemma vec7_eta (S : Fin 7 → Bool) :
    S = ![S 0, S 1, S 2, S 3, S 4, S 5, S 6] := by
  ext i; fin_cases i <;> rfl

private lemma stationCount_vec7 (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    stationCount (![b0, b1, b2, b3, b4, b5, b6] : Fin 7 → Bool) =
      (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
      (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
      (if b6 then 1 else 0) := by
  revert b0 b1 b2 b3 b4 b5 b6; decide

/-- **Impossibility of `≤ 2` Charging Stations** (Table 4 Experiment 4, initial threshold
`τ = 2`): every feasible station placement on `illinoisNetwork` installs at least `3` stations. -/
theorem illinois_no_feasible_le_two (S : Fin 7 → Bool)
    (hS : IsFeasiblePlacement illinoisNetwork S) :
    3 ≤ stationCount S := by
  have h7 : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
      checkIllinoisAll ![b0, b1, b2, b3, b4, b5, b6] = true →
      3 ≤ (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
          (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
          (if b6 then 1 else 0) := by decide
  have hchk : checkIllinoisAll ![S 0, S 1, S 2, S 3, S 4, S 5, S 6] = true := by
    rw [← vec7_eta S]; exact (isFeasiblePlacement_illinois_iff S).mp hS
  have hcnt : stationCount S =
      stationCount (![S 0, S 1, S 2, S 3, S 4, S 5, S 6] : Fin 7 → Bool) :=
    congrArg stationCount (vec7_eta S)
  rw [hcnt, stationCount_vec7]
  exact h7 (S 0) (S 1) (S 2) (S 3) (S 4) (S 5) (S 6) hchk

/-- Exact classification of 3-station feasible placements on `illinoisNetwork`. -/
theorem illinois_feasible_three_iff (S : Fin 7 → Bool) :
    (IsFeasiblePlacement illinoisNetwork S ∧ stationCount S = 3) ↔
      S = ![false, true, true, false, true, false, false] ∨
      S = ![true, false, true, false, true, false, false] ∨
      S = ![true, false, false, false, true, false, true] := by
  have h7 : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
      (checkIllinoisAll ![b0, b1, b2, b3, b4, b5, b6] &&
        decide ((cond b0 1 0 + cond b1 1 0 + cond b2 1 0 +
          cond b3 1 0 + cond b4 1 0 + cond b5 1 0 + cond b6 1 0) = 3)) =
        ((!b0 && b1 && b2 && !b3 && b4 && !b5 && !b6) ||
         (b0 && !b1 && b2 && !b3 && b4 && !b5 && !b6) ||
         (b0 && !b1 && !b2 && !b3 && b4 && !b5 && b6)) := by decide
  have hcond : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
      stationCount (![b0, b1, b2, b3, b4, b5, b6] : Fin 7 → Bool) =
        cond b0 1 0 + cond b1 1 0 + cond b2 1 0 +
        cond b3 1 0 + cond b4 1 0 + cond b5 1 0 + cond b6 1 0 := by
    revert h7; decide
  have hlhs : (IsFeasiblePlacement illinoisNetwork S ∧ stationCount S = 3) ↔
      (checkIllinoisAll ![S 0, S 1, S 2, S 3, S 4, S 5, S 6] &&
        decide ((cond (S 0) 1 0 + cond (S 1) 1 0 + cond (S 2) 1 0 +
          cond (S 3) 1 0 + cond (S 4) 1 0 + cond (S 5) 1 0 + cond (S 6) 1 0) = 3)) = true := by
    rw [isFeasiblePlacement_illinois_iff,
      show checkIllinoisAll S = checkIllinoisAll ![S 0, S 1, S 2, S 3, S 4, S 5, S 6] from
        congrArg checkIllinoisAll (vec7_eta S),
      show stationCount S = stationCount (![S 0, S 1, S 2, S 3, S 4, S 5, S 6] : Fin 7 → Bool) from
        congrArg stationCount (vec7_eta S),
      hcond]
    simp [Bool.and_eq_true, decide_eq_true_eq]
  rw [hlhs, h7 (S 0) (S 1) (S 2) (S 3) (S 4) (S 5) (S 6)]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', or_assoc, and_assoc]
  have evalVec : ∀ i : Fin 7,
      (![S 0, S 1, S 2, S 3, S 4, S 5, S 6] : Fin 7 → Bool) i = S i := by
    intro i; fin_cases i <;> rfl
  constructor
  · rintro (⟨h0, h1, h2, h3, h4, h5, h6⟩ | ⟨h0, h1, h2, h3, h4, h5, h6⟩ |
        ⟨h0, h1, h2, h3, h4, h5, h6⟩)
    · left; rw [vec7_eta S, h0, h1, h2, h3, h4, h5, h6]
    · right; left; rw [vec7_eta S, h0, h1, h2, h3, h4, h5, h6]
    · right; right; rw [vec7_eta S, h0, h1, h2, h3, h4, h5, h6]
  · rintro (h | h | h)
    · left
      have e := fun i ↦ (evalVec i).symm.trans (congrFun ((vec7_eta S).symm.trans h) i)
      exact ⟨e 0, e 1, e 2, e 3, e 4, e 5, e 6⟩
    · right; left
      have e := fun i ↦ (evalVec i).symm.trans (congrFun ((vec7_eta S).symm.trans h) i)
      exact ⟨e 0, e 1, e 2, e 3, e 4, e 5, e 6⟩
    · right; right
      have e := fun i ↦ (evalVec i).symm.trans (congrFun ((vec7_eta S).symm.trans h) i)
      exact ⟨e 0, e 1, e 2, e 3, e 4, e 5, e 6⟩

/-- **Complete Classification of Optimal Central Illinois Placements** (Table 4 & Figure 21):
`S` is an optimal placement on `illinoisNetwork` if and only if `S` is `{2, 3, 5}` (`0110100`,
Exps 2 & 3, Fig. 21(a)), `{1, 3, 5}` (`1010100`, Exp 7, Fig. 21(b) caption), or `{1, 5, 7}`
(`1000101`). -/
theorem illinois_optimal_iff (S : Fin 7 → Bool) :
    IsOptimalPlacement illinoisNetwork S ↔
      S = ![false, true, true, false, true, false, false] ∨
      S = ![true, false, true, false, true, false, false] ∨
      S = ![true, false, false, false, true, false, true] := by
  have h235_feas : IsFeasiblePlacement illinoisNetwork placement_2_3_5 :=
    (isFeasiblePlacement_illinois_iff placement_2_3_5).mpr (by decide)
  have h235_cnt : stationCount placement_2_3_5 = 3 := by decide
  rw [← illinois_feasible_three_iff S, isOptimalPlacement_iff]
  constructor
  · rintro ⟨hS, hmin⟩
    have hle : stationCount S ≤ 3 := h235_cnt ▸ hmin placement_2_3_5 h235_feas
    have hge : 3 ≤ stationCount S := illinois_no_feasible_le_two S hS
    exact ⟨hS, Nat.le_antisymm hle hge⟩
  · rintro ⟨hS, hcnt⟩
    refine ⟨hS, fun S' hS' ↦ ?_⟩
    rw [hcnt]
    exact illinois_no_feasible_le_two S' hS'

/-- **Table 4 Suboptimal Four-Station Verification**: `0110101` (`{2, 3, 5, 7}`, Experiment 1) and
`1010101` (`{1, 3, 5, 7}`, Experiments 5 & 6) are feasible with `stationCount = 4` (hence strictly
suboptimal). -/
theorem illinois_table4_suboptimal_four_stations :
    IsFeasiblePlacement illinoisNetwork placement_2_3_5_7 ∧
    stationCount placement_2_3_5_7 = 4 ∧
    ¬ IsOptimalPlacement illinoisNetwork placement_2_3_5_7 ∧
    IsFeasiblePlacement illinoisNetwork placement_1_3_5_7 ∧
    stationCount placement_1_3_5_7 = 4 ∧
    ¬ IsOptimalPlacement illinoisNetwork placement_1_3_5_7 := by
  refine ⟨(isFeasiblePlacement_illinois_iff _).mpr (by decide), by decide, ?_,
    (isFeasiblePlacement_illinois_iff _).mpr (by decide), by decide, ?_⟩
  · intro hopt
    have hcnt : stationCount placement_2_3_5_7 = 3 :=
      ((illinois_feasible_three_iff _).mpr ((illinois_optimal_iff _).mp hopt)).2
    have h4 : stationCount placement_2_3_5_7 = 4 := by decide
    omega
  · intro hopt
    have hcnt : stationCount placement_1_3_5_7 = 3 :=
      ((illinois_feasible_three_iff _).mpr ((illinois_optimal_iff _).mp hopt)).2
    have h4 : stationCount placement_1_3_5_7 = 4 := by decide
    omega

/-- Feasibility witness comparing `{1, 2, 5}` (`![true, true, false, false, true, false, false]`,
which was shaded in `v1` and is infeasible on `illinoisNetwork` because `origin` is isolated on
the Champaign–Springfield trip `(0, 6)` of distance `79 + 65 = 144 > 130 = R / 2`) against the
optimal `{1, 3, 5}` (`![true, false, true, false, true, false, false]`, `v3` `fig:ev_1_3_5`). -/
theorem illinois_fig21b_shaded_1_2_5_not_feasible :
    ¬ IsFeasiblePlacement illinoisNetwork ![true, true, false, false, true, false, false] ∧
    checkTripHalfRange illinoisEdgeNat 130
      (illinoisTrip ⟨(0, 6), by decide⟩)
      ![true, true, false, false, true, false, false] = false ∧
    IsOptimalPlacement illinoisNetwork ![true, false, true, false, true, false, false] := by
  refine ⟨?_, by decide, (illinois_optimal_iff _).mpr (Or.inr (Or.inl rfl))⟩
  rw [isFeasiblePlacement_illinois_iff]
  decide

/-- Repaired Equation (33) (`\label{EQ:logicalExp}`, line 1083) phase-oracle characterization on
`illinoisNetwork`: `repairedPhaseOracleFormula` accepts `extPlacement S` if and only if `S` is a
feasible placement on `illinoisNetwork`. -/
theorem illinois_repairedPhaseOracleFormula_iff (S : Fin 7 → Bool) :
    repairedPhaseOracleFormula illinoisNetwork (extPlacement S) = true ↔
      IsFeasiblePlacement illinoisNetwork S := by
  rw [repairedPhaseOracleFormula_eq_true_iff, isFeasiblePlacement_iff]
  exact and_iff_right (satisfiesBoundary_extPlacement S)

/-- **Seven-Trial Repetition Amplification Bound** (Section 7, line 1087): repeating an independent
success-probability-`1/2` trial `7` times yields success probability
`1 - (1 - 1/2)^7 = 127 / 128 > 0.99`. -/
theorem illinois_seven_trials_prob_gt_99_percent :
    (1 : ℝ) - (1 - (1 / 2 : ℝ)) ^ 7 = (127 / 128 : ℝ) ∧
    (99 / 100 : ℝ) < (1 : ℝ) - (1 - (1 / 2 : ℝ)) ^ 7 := by
  constructor <;> norm_num

end Papers.arxiv_2410_16231
