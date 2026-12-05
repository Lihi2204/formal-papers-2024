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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# Charging Station Location Problem: Network Carrier and Integer Program

Formalizes Section 3 (`sec:Problem Statement`, Equations (1)–(5), Appendix B `tab:model_parameters`)
and the isolated-station characterization of Section 6.1 of Tina Radvand, Alireza Talebpour, and
Homa Khosravian, *"A Quantum Optimization Algorithm for Optimal Electric Vehicle Charging Station
Placement for Intercity Trips"* (`arXiv:2410.16231v3`), under standard Lean axioms.

## Main declarations

- **Extended network carrier**: `ExtNode`, `extNodeEquiv`, `card_extNode`, `extPlacement`,
  `SatisfiesBoundary`, `TripPath`, `TripPath.extNodes`, `TripPath.checkNodes`, `stepPos`,
  `extPos`, `pathDist`, `TransportationNetwork`.
- **Accessible sets & integer program**: `pairThreshold`, `appearsAfter`, `accessibleSet`,
  `strictAccessibleSet`, `accessibleFinset`, `stationCount` (Eq. 1),
  `MeetsCoverageInequality` (Eq. 2), `IsIsolatedNode`,
  `meetsCoverageInequality_iff_no_isolated`, `IsFeasiblePlacement` (Eqs. 2–5),
  `isFeasiblePlacement_iff_no_isolated`, `IsOptimalPlacement` (Eqs. 1–5).

## Source correspondence

- `main.tex`, Section 3 (`sec:Problem Statement`, lines 105–147), Equations (1)–(5), Appendix B
  (`tab:model_parameters`).
- `main.tex`, Section 6.1 (lines 315–325), isolated-station equivalence for Constraint (2).
-/

@[expose] public section

namespace Papers.arxiv_2410_16231

/-! ### Section 1: Extended Nodes, Boundary Conditions, and Predetermined Trip Paths -/

/-- Extended node type adjoining the auxiliary origin `origin` ($O$) and auxiliary destination
`dest` ($D$) to the candidate network node type `V` ($\mathcal{N}$). -/
inductive ExtNode (V : Type*) : Type _
  | origin : ExtNode V
  | net (v : V) : ExtNode V
  | dest : ExtNode V
  deriving DecidableEq

/-- Canonical equivalence between `ExtNode V` and `Option (Option V)`. -/
def extNodeEquiv (V : Type*) : ExtNode V ≃ Option (Option V) where
  toFun
    | .origin => none
    | .dest => some none
    | .net v => some (some v)
  invFun
    | none => .origin
    | some none => .dest
    | some (some v) => .net v
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with _ | (_ | _) <;> rfl

/-- Finite enumeration of `ExtNode V` from `[Fintype V]`. -/
instance instFintypeExtNode {V : Type*} [Fintype V] : Fintype (ExtNode V) :=
  Fintype.ofEquiv (Option (Option V)) (extNodeEquiv V).symm

/-- Extension of a binary station placement `S : V → Bool` (Constraint 5) to `ExtNode V` enforcing
the origin/destination boundary conditions `S_O = 1` (Constraint 3) and `S_D = 1` (Constraint 4). -/
def extPlacement {V : Type*} (S : V → Bool) : ExtNode V → Bool
  | .origin => true
  | .net v => S v
  | .dest => true

/-- A predetermined simple origin-destination route `q` through network nodes `nodes : List V`. -/
structure TripPath (V : Type*) where
  /-- Ordered sequence of network nodes visited along the trip from origin city to destination
  city. -/
  nodes : List V
  /-- Every trip visits at least one network node. -/
  nonempty : nodes ≠ []
  /-- A predetermined simple route visits no network node twice. -/
  nodup : nodes.Nodup

/-- Extended node sequence `[O] ++ N_q ++ [D]` along `p : TripPath V`. -/
def TripPath.extNodes {V : Type*} (p : TripPath V) : List (ExtNode V) :=
  [.origin] ++ p.nodes.map ExtNode.net ++ [.dest]

/-- Checked node sequence `O :: N_q` (excluding `D`) appearing in Constraint (2). -/
def TripPath.checkNodes {V : Type*} (p : TripPath V) : List (ExtNode V) :=
  .origin :: p.nodes.map ExtNode.net

/-- Cumulative edge-weight sum from the start of `L` to list index `k`. -/
def stepPos {V R : Type*} [AddCommMonoid R] (w : V → V → R) : List V → ℕ → R
  | [], _ => 0
  | [_], _ => 0
  | _ :: _ :: _, 0 => 0
  | u :: v :: vs, k + 1 => w u v + stepPos w (v :: vs) k

/-- Cumulative position of an extended node `x : ExtNode V` along `p : TripPath V`, where edges
incident to `origin` and `dest` have length `0`. -/
def extPos {V R : Type*} [DecidableEq V] [AddCommMonoid R] (w : V → V → R) (p : TripPath V) :
    ExtNode V → R
  | .origin => 0
  | .net v => stepPos w p.nodes (p.nodes.idxOf v)
  | .dest => stepPos w p.nodes (p.nodes.length - 1)

/-- Objective function (Equation 1): total number of charging stations
$\sum_{i \in \mathcal{N}} S_i$ installed across network nodes. -/
def stationCount {V : Type*} [Fintype V] (S : V → Bool) : ℕ :=
  (Finset.univ.filter fun v ↦ S v = true).card

end Papers.arxiv_2410_16231

end

public section

namespace Papers.arxiv_2410_16231

@[simp]
lemma extNodeEquiv_origin (V : Type*) : extNodeEquiv V .origin = none := by rfl

@[simp]
lemma extNodeEquiv_dest (V : Type*) : extNodeEquiv V .dest = some none := by rfl

@[simp]
lemma extNodeEquiv_net {V : Type*} (v : V) : extNodeEquiv V (.net v) = some (some v) := by rfl

@[simp]
theorem card_extNode (V : Type*) [Fintype V] :
    Fintype.card (ExtNode V) = Fintype.card V + 2 := by
  rw [Fintype.card_congr (extNodeEquiv V), Fintype.card_option, Fintype.card_option]

lemma extPlacement_def {V : Type*} (S : V → Bool) (x : ExtNode V) :
    extPlacement S x = match x with
      | .origin => true
      | .net v => S v
      | .dest => true := by rfl

@[simp]
lemma extPlacement_origin {V : Type*} (S : V → Bool) : extPlacement S .origin = true := by rfl

@[simp]
lemma extPlacement_dest {V : Type*} (S : V → Bool) : extPlacement S .dest = true := by rfl

@[simp]
lemma extPlacement_net {V : Type*} (S : V → Bool) (v : V) : extPlacement S (.net v) = S v := by
  rfl

/-- Boundary predicate `S_O = 1 ∧ S_D = 1` (Constraints 3 and 4) on an arbitrary extended state
`S_ext : ExtNode V → Bool`. -/
def SatisfiesBoundary {V : Type*} (S_ext : ExtNode V → Bool) : Prop :=
  S_ext .origin = true ∧ S_ext .dest = true

@[simp]
lemma satisfiesBoundary_iff {V : Type*} {S_ext : ExtNode V → Bool} :
    SatisfiesBoundary S_ext ↔ S_ext .origin = true ∧ S_ext .dest = true := by rfl

lemma satisfiesBoundary_extPlacement {V : Type*} (S : V → Bool) :
    SatisfiesBoundary (extPlacement S) := ⟨extPlacement_origin S, extPlacement_dest S⟩

lemma extPlacement_restrict_eq {V : Type*} {S_ext : ExtNode V → Bool}
    (hB : SatisfiesBoundary S_ext) :
    extPlacement (fun v ↦ S_ext (.net v)) = S_ext := by
  funext x
  cases x
  · exact hB.1.symm
  · rfl
  · exact hB.2.symm

lemma TripPath.extNodes_def {V : Type*} (p : TripPath V) :
    p.extNodes = .origin :: (p.nodes.map ExtNode.net ++ [.dest]) := by rfl

lemma TripPath.checkNodes_def {V : Type*} (p : TripPath V) :
    p.checkNodes = .origin :: p.nodes.map ExtNode.net := by rfl

@[simp]
lemma TripPath.mem_checkNodes_iff {V : Type*} (p : TripPath V) (x : ExtNode V) :
    x ∈ p.checkNodes ↔ x = .origin ∨ ∃ v ∈ p.nodes, x = .net v := by
  simp [TripPath.checkNodes_def, eq_comm]

@[simp]
lemma TripPath.mem_extNodes_iff {V : Type*} (p : TripPath V) (x : ExtNode V) :
    x ∈ p.extNodes ↔ x = .origin ∨ (∃ v ∈ p.nodes, x = .net v) ∨ x = .dest := by
  simp [TripPath.extNodes_def, eq_comm]

lemma TripPath.extNodes_nodup {V : Type*} (p : TripPath V) : p.extNodes.Nodup := by
  rw [TripPath.extNodes_def, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp
  · rw [List.nodup_append]
    refine ⟨p.nodup.map (fun _ _ h ↦ by injection h), List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_map, List.mem_singleton] at hx hy
    rcases hx with ⟨v, _, rfl⟩
    subst hy
    cases hxy

lemma TripPath.checkNodes_nodup {V : Type*} (p : TripPath V) : p.checkNodes.Nodup := by
  rw [TripPath.checkNodes_def, List.nodup_cons]
  exact ⟨by simp, p.nodup.map (fun _ _ h ↦ by injection h)⟩

/-! ### Section 2: Cumulative Path Positions, Transportation Networks, and Accessible Sets -/

@[simp]
lemma stepPos_zero {V R : Type*} [AddCommMonoid R] (w : V → V → R) (L : List V) :
    stepPos w L 0 = 0 := by
  rcases L with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl

@[simp]
lemma stepPos_cons_cons {V R : Type*} [AddCommMonoid R] (w : V → V → R) (u v : V)
    (vs : List V) (k : ℕ) :
    stepPos w (u :: v :: vs) (k + 1) = w u v + stepPos w (v :: vs) k := by
  rfl

lemma stepPos_mono {V R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {w : V → V → R} (hw : ∀ u v, 0 ≤ w u v) :
    ∀ (L : List V) {i j : ℕ}, i ≤ j → stepPos w L i ≤ stepPos w L j
  | [], _, _, _ => le_rfl
  | [_], _, _, _ => le_rfl
  | u :: v :: vs, 0, 0, _ => le_rfl
  | u :: v :: vs, 0, j + 1, _ => by
    have h1 : (0 : R) ≤ w u v := hw u v
    have h2 : (0 : R) ≤ stepPos w (v :: vs) j := by
      simpa using stepPos_mono hw (v :: vs) (Nat.zero_le j)
    exact add_nonneg h1 h2
  | u :: v :: vs, i + 1, j + 1, hij =>
    add_le_add_right (stepPos_mono hw (v :: vs) (Nat.le_of_succ_le_succ hij)) (w u v)

lemma stepPos_eq_last_of_ge {V R : Type*} [AddCommMonoid R] (w : V → V → R) :
    ∀ (L : List V) {k : ℕ}, L.length - 1 ≤ k → stepPos w L k = stepPos w L (L.length - 1)
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | u :: v :: vs, 0, hk => by simp at hk
  | u :: v :: vs, k + 1, hk => by
    simp only [List.length_cons, Nat.add_sub_cancel] at hk ⊢
    exact congrArg (w u v + ·) (stepPos_eq_last_of_ge w (v :: vs) (Nat.le_of_succ_le_succ hk))

lemma stepPos_cast_nat {V : Type*} (w : V → V → ℕ) :
    ∀ (L : List V) (k : ℕ),
      stepPos (fun u v ↦ (w u v : ℝ)) L k = ↑(stepPos w L k)
  | [], _ => Nat.cast_zero.symm
  | [_], _ => Nat.cast_zero.symm
  | _ :: _ :: _, 0 => Nat.cast_zero.symm
  | u :: v :: vs, k + 1 => by
    rw [stepPos, stepPos, stepPos_cast_nat w (v :: vs) k, Nat.cast_add]

@[simp]
lemma extPos_origin {V R : Type*} [DecidableEq V] [AddCommMonoid R] (w : V → V → R)
    (p : TripPath V) : extPos w p .origin = 0 := by rfl

@[simp]
lemma extPos_net {V R : Type*} [DecidableEq V] [AddCommMonoid R] (w : V → V → R)
    (p : TripPath V) (v : V) :
    extPos w p (.net v) = stepPos w p.nodes (p.nodes.idxOf v) := by rfl

@[simp]
lemma extPos_dest {V R : Type*} [DecidableEq V] [AddCommMonoid R] (w : V → V → R)
    (p : TripPath V) :
    extPos w p .dest = stepPos w p.nodes (p.nodes.length - 1) := by rfl

/-- Directed path distance from `i` to `j` along `p : TripPath V` over an additive group `R`. -/
def pathDist {V R : Type*} [DecidableEq V] [AddCommGroup R] (w : V → V → R) (p : TripPath V)
    (i j : ExtNode V) : R :=
  extPos w p j - extPos w p i

lemma pathDist_def {V R : Type*} [DecidableEq V] [AddCommGroup R] (w : V → V → R)
    (p : TripPath V) (i j : ExtNode V) :
    pathDist w p i j = extPos w p j - extPos w p i := by rfl

lemma pathDist_trans {V R : Type*} [DecidableEq V] [AddCommGroup R] (w : V → V → R)
    (p : TripPath V) (i j k : ExtNode V) :
    pathDist w p i k = pathDist w p i j + pathDist w p j k := by
  simp [pathDist_def]

/-- Predicate asserting that `j` appears strictly after `i` along the extended route
`p.extNodes`. -/
def appearsAfter {V : Type*} [DecidableEq V] (p : TripPath V) (i j : ExtNode V) : Prop :=
  i ∈ p.extNodes ∧ j ∈ p.extNodes ∧ p.extNodes.idxOf i < p.extNodes.idxOf j

lemma appearsAfter_iff {V : Type*} [DecidableEq V] {p : TripPath V} {i j : ExtNode V} :
    appearsAfter p i j ↔
      i ∈ p.extNodes ∧ j ∈ p.extNodes ∧ p.extNodes.idxOf i < p.extNodes.idxOf j := by rfl

private lemma idxOf_map_net {V : Type*} [DecidableEq V] :
    ∀ (L : List V) (v : V), (L.map ExtNode.net).idxOf (.net v) = L.idxOf v
  | [], _ => rfl
  | u :: us, v => by
    by_cases huv : u = v
    · subst huv; simp
    · have hne : ExtNode.net u ≠ ExtNode.net v := fun h ↦ huv (by injection h)
      rw [List.map_cons, List.idxOf_cons_ne _ hne, List.idxOf_cons_ne _ huv, idxOf_map_net us v]

lemma idxOf_extNodes_origin {V : Type*} [DecidableEq V] (p : TripPath V) :
    p.extNodes.idxOf .origin = 0 := by
  simp [TripPath.extNodes_def]

lemma idxOf_extNodes_dest {V : Type*} [DecidableEq V] (p : TripPath V) :
    p.extNodes.idxOf .dest = p.nodes.length + 1 := by
  rw [TripPath.extNodes_def, List.idxOf_cons_ne _ (by rintro ⟨⟩)]
  rw [List.idxOf_append_of_notMem]
  · simp
  · simp

lemma idxOf_extNodes_net {V : Type*} [DecidableEq V] (p : TripPath V) {v : V}
    (hv : v ∈ p.nodes) :
    p.extNodes.idxOf (.net v) = p.nodes.idxOf v + 1 := by
  rw [TripPath.extNodes_def, List.idxOf_cons_ne _ (by rintro ⟨⟩)]
  have hmem : ExtNode.net v ∈ p.nodes.map ExtNode.net := List.mem_map_of_mem hv
  rw [List.idxOf_append_of_mem hmem, idxOf_map_net]

@[simp]
lemma not_appearsAfter_dest_left {V : Type*} [DecidableEq V] (p : TripPath V) (j : ExtNode V) :
    ¬ appearsAfter p .dest j := by
  rintro ⟨_, hj, hlt⟩
  rw [idxOf_extNodes_dest] at hlt
  have hlen : p.extNodes.length = p.nodes.length + 2 := by simp [TripPath.extNodes_def]
  have hj_lt : p.extNodes.idxOf j < p.extNodes.length := List.idxOf_lt_length_of_mem hj
  omega

lemma extPos_le_of_appearsAfter {V : Type*} [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, 0 ≤ w u v) {p : TripPath V} {i j : ExtNode V} (h : appearsAfter p i j) :
    extPos w p i ≤ extPos w p j := by
  rcases h with ⟨hi, hj, hlt⟩
  rcases (TripPath.mem_extNodes_iff p i).mp hi with rfl | ⟨u, hu, rfl⟩ | rfl
  · rcases (TripPath.mem_extNodes_iff p j).mp hj with rfl | ⟨v, _, rfl⟩ | rfl
    · simp at hlt
    · simpa using stepPos_mono hw p.nodes (Nat.zero_le _)
    · simpa using stepPos_mono hw p.nodes (Nat.zero_le _)
  · rcases (TripPath.mem_extNodes_iff p j).mp hj with rfl | ⟨v, hv, rfl⟩ | rfl
    · rw [idxOf_extNodes_net p hu, idxOf_extNodes_origin] at hlt; omega
    · rw [idxOf_extNodes_net p hu, idxOf_extNodes_net p hv] at hlt
      exact stepPos_mono hw p.nodes (by omega)
    · have hu_lt : p.nodes.idxOf u < p.nodes.length := List.idxOf_lt_length_of_mem hu
      exact stepPos_mono hw p.nodes (by omega)
  · exact (not_appearsAfter_dest_left p j ⟨hi, hj, hlt⟩).elim

lemma pathDist_nonneg_of_appearsAfter {V : Type*} [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, 0 ≤ w u v) {p : TripPath V} {i j : ExtNode V} (h : appearsAfter p i j) :
    0 ≤ pathDist w p i j :=
  sub_nonneg.mpr (extPos_le_of_appearsAfter hw h)

/-- A transportation network `G = (N, E)` with symmetric nonnegative edge lengths, positive EV
driving range `R`, and an indexed family `trips : Q → TripPath V` of valid simple routes. -/
structure TransportationNetwork (V Q : Type*) where
  /-- Underlying undirected road network graph `G = (N, E)`. -/
  graph : SimpleGraph V
  /-- Symmetric nonnegative road distance between network nodes. -/
  edgeLen : V → V → ℝ
  /-- Symmetry of road distances. -/
  edgeLen_symm : ∀ u v, edgeLen u v = edgeLen v u
  /-- Nonnegativity of road distances. -/
  edgeLen_nonneg : ∀ u v, 0 ≤ edgeLen u v
  /-- Full-battery EV driving range `R > 0`. -/
  range : ℝ
  /-- Positivity of driving range `R`. -/
  range_pos : 0 < range
  /-- Indexed family of predetermined origin-destination trips `q ∈ Q`. -/
  trips : Q → TripPath V
  /-- Every predetermined trip traverses edges of `graph`. -/
  trips_valid : ∀ q, (trips q).nodes.IsChain graph.Adj

/-- Effective battery-range threshold for moving from `i` to `j`: `R / 2` when departing `origin`
(initial half-full battery) or arriving at `dest` (half-full battery reserve for the return trip),
and `R` between intermediate charging stations. -/
noncomputable def pairThreshold {V : Type*} (R : ℝ) (i j : ExtNode V) : ℝ :=
  match i, j with
  | .net _, .net _ => R
  | _, _ => R / 2

@[simp]
lemma pairThreshold_origin_left {V : Type*} (R : ℝ) (j : ExtNode V) :
    pairThreshold R .origin j = R / 2 := by
  cases j <;> rfl

@[simp]
lemma pairThreshold_origin_right {V : Type*} (R : ℝ) (i : ExtNode V) :
    pairThreshold R i .origin = R / 2 := by
  cases i <;> rfl

@[simp]
lemma pairThreshold_dest_right {V : Type*} (R : ℝ) (i : ExtNode V) :
    pairThreshold R i .dest = R / 2 := by
  cases i <;> rfl

@[simp]
lemma pairThreshold_net_net {V : Type*} (R : ℝ) (u v : V) :
    pairThreshold R (.net u) (.net v) = R := by rfl

/-- Accessible set $A_i^q$ for node `i` on trip `q` (Section 3 and Section 5.1 Table 3): nodes
appearing strictly after `i` on `q` within distance `≤ pairThreshold N.range i j`. -/
def accessibleSet {V Q : Type*} [DecidableEq V] (N : TransportationNetwork V Q) (q : Q)
    (i : ExtNode V) : Set (ExtNode V) :=
  {j | appearsAfter (N.trips q) i j ∧
    pathDist N.edgeLen (N.trips q) i j ≤ pairThreshold N.range i j}

/-- Strict-inequality variant of $A_i^q$ (`< pairThreshold`) used to witness the boundary
comparison with Table 3 (`\label{tab:Ax}`). -/
def strictAccessibleSet {V Q : Type*} [DecidableEq V] (N : TransportationNetwork V Q) (q : Q)
    (i : ExtNode V) : Set (ExtNode V) :=
  {j | appearsAfter (N.trips q) i j ∧
    pathDist N.edgeLen (N.trips q) i j < pairThreshold N.range i j}

@[simp]
lemma mem_accessibleSet_iff {V Q : Type*} [DecidableEq V] {N : TransportationNetwork V Q}
    {q : Q} {i j : ExtNode V} :
    j ∈ accessibleSet N q i ↔
      appearsAfter (N.trips q) i j ∧
        pathDist N.edgeLen (N.trips q) i j ≤ pairThreshold N.range i j := by rfl

@[simp]
lemma mem_strictAccessibleSet_iff {V Q : Type*} [DecidableEq V] {N : TransportationNetwork V Q}
    {q : Q} {i j : ExtNode V} :
    j ∈ strictAccessibleSet N q i ↔
      appearsAfter (N.trips q) i j ∧
        pathDist N.edgeLen (N.trips q) i j < pairThreshold N.range i j := by rfl

/-- For every trip `q`, the accessible set of `dest` is empty ($A_D^q = \varnothing$). -/
@[simp]
theorem accessibleSet_dest {V Q : Type*} [DecidableEq V] (N : TransportationNetwork V Q) (q : Q) :
    accessibleSet N q .dest = ∅ := by
  ext j
  simp

/-- Finite accessible set `Finset (ExtNode V)` on a finite network `[Fintype V]`. -/
noncomputable def accessibleFinset {V Q : Type*} [Fintype V] [DecidableEq V]
    (N : TransportationNetwork V Q) (q : Q) (i : ExtNode V) : Finset (ExtNode V) := by
  classical
  exact Finset.univ.filter (fun j ↦ j ∈ accessibleSet N q i)

@[simp]
lemma mem_accessibleFinset_iff {V Q : Type*} [Fintype V] [DecidableEq V]
    {N : TransportationNetwork V Q} {q : Q} {i j : ExtNode V} :
    j ∈ accessibleFinset N q i ↔ j ∈ accessibleSet N q i := by
  classical
  simp [accessibleFinset]

@[simp]
lemma accessibleFinset_dest {V Q : Type*} [Fintype V] [DecidableEq V]
    (N : TransportationNetwork V Q) (q : Q) :
    accessibleFinset N q .dest = ∅ := by
  ext j
  simp

/-! ### Section 3: Integer Program (Equations 1–5) and Isolated Stations -/

lemma stationCount_def {V : Type*} [Fintype V] (S : V → Bool) :
    stationCount S = (Finset.univ.filter fun v ↦ S v = true).card := by rfl

lemma stationCount_eq_sum {V : Type*} [Fintype V] (S : V → Bool) :
    stationCount S = ∑ v : V, if S v then 1 else 0 := by
  rw [stationCount_def, Finset.card_filter]

@[simp]
lemma stationCount_false (V : Type*) [Fintype V] :
    stationCount (fun _ : V ↦ false) = 0 := by
  simp [stationCount_def]

@[simp]
lemma stationCount_true (V : Type*) [Fintype V] :
    stationCount (fun _ : V ↦ true) = Fintype.card V := by
  simp [stationCount_def]

lemma stationCount_le_card {V : Type*} [Fintype V] (S : V → Bool) :
    stationCount S ≤ Fintype.card V := by
  simpa [stationCount_def] using
    Finset.card_filter_le (Finset.univ : Finset V) (fun v ↦ S v = true)

/-- Constraint (2) (`\label{eq:2}`): for every trip `q ∈ Q` and every checked node
`i ∈ N_q ∪ {O}`, $(1 - S_i) + \sum_{j \in A_i^q} S_j \ge 1$. -/
def MeetsCoverageInequality {V Q : Type*} [Fintype V] [DecidableEq V]
    (N : TransportationNetwork V Q) (S_ext : ExtNode V → Bool) : Prop :=
  ∀ q : Q, ∀ i ∈ (N.trips q).checkNodes,
    1 ≤ (1 - if S_ext i then 1 else 0) +
      ∑ j ∈ accessibleFinset N q i, (if S_ext j then 1 else 0)

/-- Isolated-station predicate (Section 5.1.2): node `i` is in state `1` while every node in its
accessible set $A_i^q$ is in state `0`. -/
def IsIsolatedNode {V Q : Type*} [DecidableEq V] (N : TransportationNetwork V Q) (q : Q)
    (S_ext : ExtNode V → Bool) (i : ExtNode V) : Prop :=
  S_ext i = true ∧ ∀ j ∈ accessibleSet N q i, S_ext j = false

@[simp]
lemma isIsolatedNode_iff {V Q : Type*} [DecidableEq V] {N : TransportationNetwork V Q}
    {q : Q} {S_ext : ExtNode V → Bool} {i : ExtNode V} :
    IsIsolatedNode N q S_ext i ↔
      S_ext i = true ∧ ∀ j ∈ accessibleSet N q i, S_ext j = false := by rfl

/-- Equivalence between Constraint (2) and the absence of isolated nodes along every trip. -/
theorem meetsCoverageInequality_iff_no_isolated {V Q : Type*} [Fintype V] [DecidableEq V]
    (N : TransportationNetwork V Q) (S_ext : ExtNode V → Bool) :
    MeetsCoverageInequality N S_ext ↔
      ∀ q : Q, ∀ i ∈ (N.trips q).checkNodes, ¬ IsIsolatedNode N q S_ext i := by
  constructor
  · intro h q i hi ⟨hSi, hall⟩
    have h1 := h q i hi
    have hsum : (∑ j ∈ accessibleFinset N q i, (if S_ext j then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [mem_accessibleFinset_iff] at hj
      simp [hall j hj]
    rw [hSi, hsum] at h1
    simp at h1
  · intro h q i hi
    cases hSi : S_ext i
    · simp
    · have hnot := h q i hi
      rw [isIsolatedNode_iff, not_and, Classical.not_forall] at hnot
      obtain ⟨j, hj⟩ := hnot hSi
      rw [not_imp, Bool.not_eq_false] at hj
      have hj_fin : j ∈ accessibleFinset N q i := (mem_accessibleFinset_iff).mpr hj.1
      have hsplit := Finset.add_sum_erase (accessibleFinset N q i)
        (fun k ↦ if S_ext k then 1 else 0) hj_fin
      have hle : 1 ≤ ∑ k ∈ accessibleFinset N q i, (if S_ext k then 1 else 0) := by
        rw [← hsplit, hj.2]
        simp
      omega

/-- A binary placement `S : V → Bool` is feasible for `N` if it satisfies Constraints (2)–(5). -/
def IsFeasiblePlacement {V Q : Type*} [Fintype V] [DecidableEq V]
    (N : TransportationNetwork V Q) (S : V → Bool) : Prop :=
  MeetsCoverageInequality N (extPlacement S)

lemma isFeasiblePlacement_iff {V Q : Type*} [Fintype V] [DecidableEq V]
    {N : TransportationNetwork V Q} {S : V → Bool} :
    IsFeasiblePlacement N S ↔ MeetsCoverageInequality N (extPlacement S) := by rfl

lemma isFeasiblePlacement_iff_no_isolated {V Q : Type*} [Fintype V] [DecidableEq V]
    {N : TransportationNetwork V Q} {S : V → Bool} :
    IsFeasiblePlacement N S ↔
      ∀ q : Q, ∀ i ∈ (N.trips q).checkNodes, ¬ IsIsolatedNode N q (extPlacement S) i :=
  meetsCoverageInequality_iff_no_isolated N (extPlacement S)

/-- A binary placement `S : V → Bool` is optimal for `N` if it is feasible and minimizes
`stationCount` (Equations 1–5). -/
def IsOptimalPlacement {V Q : Type*} [Fintype V] [DecidableEq V]
    (N : TransportationNetwork V Q) (S : V → Bool) : Prop :=
  IsFeasiblePlacement N S ∧
    ∀ S' : V → Bool, IsFeasiblePlacement N S' → stationCount S ≤ stationCount S'

@[simp]
lemma isOptimalPlacement_iff {V Q : Type*} [Fintype V] [DecidableEq V]
    {N : TransportationNetwork V Q} {S : V → Bool} :
    IsOptimalPlacement N S ↔
      IsFeasiblePlacement N S ∧
        ∀ S' : V → Bool, IsFeasiblePlacement N S' → stationCount S ≤ stationCount S' := by rfl

end Papers.arxiv_2410_16231
