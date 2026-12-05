module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Multi-Slot Tag Assignment Problem in Billboard Advertisement", arXiv:2409.09623,
   https://arxiv.org/abs/2409.09623. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.PCP.Approximation.IndependentSet
public import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction
public import Papers.arxiv_2409_09623.GreedyAlgorithm

import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.PCP.Approximation.SetCover.LundYannakakis
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# NP-Hardness and Inapproximability of MSTA and Algorithm 1's Line-7 Subproblem

This module formalizes the computational-complexity results for `arXiv:2409.09623` inside
`Cslib.Complexity` (reusing `CslibFrontier`'s `IndependentSet_npHard`, `GapIndependentSet_npHard`,
and `GapSetCover_npHard`):

- `DiscreteMSTA`, `encDiscreteMSTA`, and `DiscreteMSTA.toMSTAInstance`: concrete binary-encodable
  finite `0`/`1`-probability MSTA instances embedding canonically into `MSTAInstance ℕ ℕ ℕ ℕ`.
- **Hardness of MSTA (`main.tex:56, 77`)**:
  - `mstaDecision_npHard`: `MSTA` is `NP`-hard via a polynomial-time reduction from
    `Cslib.Complexity.IndependentSet`.
  - `gapMSTA_npHard` and `gapMSTA_notMem_PromiseP`: for every `0 < s < 1`, the gap maximization
    problem `gapMSTA s` is `NP`-hard (via `GapIndependentSet_npHard`), so MSTA admits no
    polynomial-time constant-factor approximation algorithm unless `P = NP`.
- **Complexity-theoretic obstruction to polynomial-time exact Algorithm 1
  (`Th:Complexity`, `main.tex:283-285`; `TH2`, `main.tex:290-292`)**:
  - `gapLine7_npHard`: for every `c > 1`, approximating the exact Line-7 per-zone minimization
    subproblem (`main.tex:256`) within factor `c` is `NP`-hard (via `GapSetCover_npHard`), even
    on `1`-tag, `1`-zone, unit-cost, `0`/`1`-probability MSTA instances.
  - `line7Decision_npHard` and `line7Decision_notMem_P_of_P_ne_NP`: exact Line-7 minimization is
    `NP`-hard and lies outside `P` whenever `P ≠ NP`, formally refuting general-MSTA polynomial
    (and `O(k^2 · ℓ · m · t)`) runtime for exact Algorithm 1 unless `P = NP`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2409_09623

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Encodable Discrete MSTA Instances -/

/-- A finite binary-encodable `0`/`1`-probability MSTA instance with integer costs, demands, and
budget. Every `DiscreteMSTA` maps canonically to a genuine `MSTAInstance ℕ ℕ ℕ ℕ` via
`DiscreteMSTA.toMSTAInstance`. -/
@[ext]
structure DiscreteMSTA where
  /-- Available billboard slot IDs `S`. -/
  slots : List ℕ
  /-- Advertiser tag IDs `T`. -/
  tags : List ℕ
  /-- Demographic zone IDs `Z`. -/
  zones : List ℕ
  /-- `(slot, zone)` assignment pairs. -/
  slotZone : List (ℕ × ℕ)
  /-- `(zone, trajectory)` membership pairs. -/
  zoneTrajs : List (ℕ × ℕ)
  /-- `(slot, trajectory)` pairs with influence probability `1` (all other pairs have `0`). -/
  covers : List (ℕ × ℕ)
  /-- `((slot, tag), cost)` entries; total cost of `(s, t)` is the sum of matching entries. -/
  costs : List ((ℕ × ℕ) × ℕ)
  /-- `((tag, zone), demand)` entries; total demand of `(t, z)` is the sum of matching entries. -/
  demands : List ((ℕ × ℕ) × ℕ)
  /-- Total advertiser budget `B`. -/
  budget : ℕ
  deriving DecidableEq, Repr

/-- Underlying nested tuple type used for binary encoding of `DiscreteMSTA`. -/
abbrev DiscreteMSTATuple : Type :=
  List ℕ × List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) ×
    List ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ) × ℕ

/-- Canonical bijection between `DiscreteMSTA` and its nested field tuple. -/
def discreteMSTAEquiv : DiscreteMSTA ≃ DiscreteMSTATuple where
  toFun d := (d.slots, d.tags, d.zones, d.slotZone, d.zoneTrajs, d.covers, d.costs, d.demands,
    d.budget)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
    p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Framed binary encoding of `DiscreteMSTATuple`. -/
abbrev encDiscreteMSTATuple : DiscreteMSTATuple ↪ List Bool :=
  encPair (encList encNat)
    (encPair (encList encNat)
      (encPair (encList encNat)
        (encPair (encList (encPair encNat encNat))
          (encPair (encList (encPair encNat encNat))
            (encPair (encList (encPair encNat encNat))
              (encPair (encList (encPair (encPair encNat encNat) encNat))
                (encPair (encList (encPair (encPair encNat encNat) encNat))
                  encNat)))))))

/-- Framed binary encoding of `DiscreteMSTA`. -/
def encDiscreteMSTA : DiscreteMSTA ↪ List Bool :=
  discreteMSTAEquiv.toEmbedding.trans encDiscreteMSTATuple

/-- Framed binary encoding of `(DiscreteMSTA, target)` decision/gap instances. -/
abbrev encMSTADecision : DiscreteMSTA × ℕ ↪ List Bool :=
  encPair encDiscreteMSTA encNat

/-- Zone lookup function of a `DiscreteMSTA` instance (`0` if unlisted). -/
def DiscreteMSTA.zoneOfFn (d : DiscreteMSTA) (s : ℕ) : ℕ :=
  match d.slotZone.find? fun p ↦ p.1 == s with
  | some p => p.2
  | none => 0

/-- Natural-number slot-tag allocation cost in a `DiscreteMSTA` instance. -/
def DiscreteMSTA.natCost (d : DiscreteMSTA) (s t : ℕ) : ℕ :=
  ((d.costs.filter fun p ↦ p.1 == (s, t)).map Prod.snd).sum

/-- Natural-number zonal demand of tag `t` in zone `z` in a `DiscreteMSTA` instance. -/
def DiscreteMSTA.natDemand (d : DiscreteMSTA) (t z : ℕ) : ℕ :=
  ((d.demands.filter fun p ↦ p.1 == (t, z)).map Prod.snd).sum

/-- Canonical embedding of a `DiscreteMSTA` into a genuine `MSTAInstance ℕ ℕ ℕ ℕ`. -/
def DiscreteMSTA.toMSTAInstance (d : DiscreteMSTA) : MSTAInstance ℕ ℕ ℕ ℕ where
  slots := d.slots.toFinset
  tags := d.tags.toFinset
  zones := (d.zones ++ d.slots.map d.zoneOfFn).toFinset
  zoneOf := d.zoneOfFn
  zoneTrajs := fun z ↦ ((d.zoneTrajs.filter fun p ↦ p.1 == z).map Prod.snd).toFinset
  prob := fun s τ ↦ if (s, τ) ∈ d.covers then 1 else 0
  cost := fun s t ↦ (d.natCost s t : ℝ)
  demand := fun t z ↦ (d.natDemand t z : ℝ)
  budget := (d.budget : ℝ)
  slot_zone_mem := by
    intro s hs
    rw [List.mem_toFinset] at hs ⊢
    exact List.mem_append_right _ (List.mem_map_of_mem hs)
  prob_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
  prob_le_one := fun _ _ ↦ by split_ifs <;> norm_num
  cost_nonneg := fun _ _ ↦ Nat.cast_nonneg _
  demand_nonneg := fun _ _ ↦ Nat.cast_nonneg _
  budget_nonneg := Nat.cast_nonneg _

/-- Decision version of MSTA: `(d, K) ∈ mstaDecision` iff at least `K` tags can be handled
simultaneously within budget `d.budget`. -/
def mstaDecision : Set (DiscreteMSTA × ℕ) :=
  { p | p.2 ≤ optHandledCount p.1.toMSTAInstance }

/-- Gap maximization promise problem for MSTA with soundness parameter `s ∈ (0, 1)`:
yes-instances achieve `optHandledCount ≥ K`, while no-instances satisfy
`optHandledCount ≤ s * K < K`. -/
noncomputable def gapMSTA (s : ℝ) : PromiseProblem (DiscreteMSTA × ℕ) :=
  PromiseProblem.gapMax (fun p : DiscreteMSTA × ℕ ↦ (optHandledCount p.1.toMSTAInstance : ℝ))
    (fun p ↦ (p.2 : ℝ)) (fun p ↦ s * (p.2 : ℝ))

/-- Decision version of Algorithm 1's Line-7 per-zone minimization subproblem (`main.tex:256`)
for tag `0` and zone `0`: `(d, B) ∈ line7Decision` iff there exists a slot subset `S` feasible for
tag `0` in zone `0` of total allocation cost at most `B`. -/
def line7Decision : Set (DiscreteMSTA × ℕ) :=
  { p | ∃ S : Finset ℕ,
      ZoneFeasible p.1.toMSTAInstance p.1.toMSTAInstance.slots 0 0 S ∧
      p.1.toMSTAInstance.allocCost 0 S ≤ (p.2 : ℝ) }

/-- Feasibility predicate for tag `0`, zone `0` of a `DiscreteMSTA` instance. -/
def Line7Feasible (d : DiscreteMSTA) : Prop :=
  ∃ S : Finset ℕ, ZoneFeasible d.toMSTAInstance d.toMSTAInstance.slots 0 0 S

/-- Minimum integer allocation cost of a zone-`0` feasible subset for tag `0` (the optimal value
of Algorithm 1 Line 7, `main.tex:256`). -/
noncomputable def line7MinCost (d : DiscreteMSTA) : ℕ :=
  sInf { c : ℕ | ∃ S : Finset ℕ,
    ZoneFeasible d.toMSTAInstance d.toMSTAInstance.slots 0 0 S ∧
    d.toMSTAInstance.allocCost 0 S = (c : ℝ) }

/-- Gap minimization promise problem for Algorithm 1's Line-7 subproblem with ratio `c > 1`,
restricted to feasible instances. -/
noncomputable def gapLine7 (c : ℝ) : PromiseProblem (DiscreteMSTA × ℕ) :=
  (PromiseProblem.gapMin (fun p : DiscreteMSTA × ℕ ↦ (line7MinCost p.1 : ℝ))
    (fun p ↦ (p.2 : ℝ)) (fun p ↦ c * (p.2 : ℝ))).restrict { p | Line7Feasible p.1 }

private theorem computableInPolyTime_discreteMSTAMk {γ : Type} {enc : γ ↪ List Bool}
    {fSlots fTags fZones : γ → List ℕ}
    {fSlotZone fZoneTrajs fCovers : γ → List (ℕ × ℕ)}
    {fCosts fDemands : γ → List ((ℕ × ℕ) × ℕ)}
    {fBudget : γ → ℕ}
    (h1 : ComputableInPolyTime fSlots enc (encList encNat))
    (h2 : ComputableInPolyTime fTags enc (encList encNat))
    (h3 : ComputableInPolyTime fZones enc (encList encNat))
    (h4 : ComputableInPolyTime fSlotZone enc (encList (encPair encNat encNat)))
    (h5 : ComputableInPolyTime fZoneTrajs enc (encList (encPair encNat encNat)))
    (h6 : ComputableInPolyTime fCovers enc (encList (encPair encNat encNat)))
    (h7 : ComputableInPolyTime fCosts enc (encList (encPair (encPair encNat encNat) encNat)))
    (h8 : ComputableInPolyTime fDemands enc (encList (encPair (encPair encNat encNat) encNat)))
    (h9 : ComputableInPolyTime fBudget enc encNat) :
    ComputableInPolyTime
      (fun x ↦ DiscreteMSTA.mk (fSlots x) (fTags x) (fZones x) (fSlotZone x) (fZoneTrajs x)
        (fCovers x) (fCosts x) (fDemands x) (fBudget x))
      enc encDiscreteMSTA := by
  have hinv : ComputableInPolyTime discreteMSTAEquiv.symm encDiscreteMSTATuple encDiscreteMSTA :=
    ComputableInPolyTime.of_eq fun p ↦ by
      simp [encDiscreteMSTA, discreteMSTAEquiv]
  exact hinv.comp
    (h1.prod (h2.prod (h3.prod (h4.prod (h5.prod (h6.prod (h7.prod (h8.prod h9))))))))

/-! ### Reduction 1: `IndependentSet` & `GapIndependentSet` to `MSTA` (`main.tex:56, 77`) -/

/-- Non-loop declared edges of a `Cslib.Complexity.Graph`. -/
def nonLoopEdges (G : Graph) : List (ℕ × ℕ) :=
  (VertexCover.declaredEdges G).filter fun e ↦ decide (e.1 ≠ e.2)

/-- Polynomial-time reduction mapping a graph `G` to a `DiscreteMSTA` instance whose optimal
handled-tag count equals `G.indepNum` exactly:
- Tags are `G.vertices`;
- Each non-loop declared edge `e = (u, v)` at index `i` creates one slot `i`, one zone `i`, one
  trajectory `i` covered by slot `i`, and demand `1` in zone `i` for both endpoints `u` and `v`;
- All costs and the budget are `0`. -/
def graphToMSTA (G : Graph) : DiscreteMSTA :=
  let indexed := (nonLoopEdges G).zipIdx
  let idxList := indexed.map Prod.snd
  let diagPairs := indexed.map fun p ↦ (p.2, p.2)
  { slots := idxList
    tags := G.vertices
    zones := idxList
    slotZone := diagPairs
    zoneTrajs := diagPairs
    covers := diagPairs
    costs := []
    demands := indexed.flatMap fun p ↦ [((p.1.1, p.2), 1), ((p.1.2, p.2), 1)]
    budget := 0 }

/-- Reduction from `IndependentSetInstance` to `DiscreteMSTA × ℕ`. -/
def indepToMSTA (x : IndependentSetInstance) : DiscreteMSTA × ℕ :=
  (graphToMSTA x.graph, x.m)

private lemma mem_nonLoopEdges {G : Graph} {e : ℕ × ℕ} :
    e ∈ nonLoopEdges G ↔ e ∈ G.edges ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 := by
  simp only [nonLoopEdges, List.mem_filter, VertexCover.mem_declaredEdges, decide_eq_true_eq]
  exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩⟩

private lemma graphToMSTA_slots (G : Graph) :
    (graphToMSTA G).toMSTAInstance.slots = Finset.range (nonLoopEdges G).length := by
  ext i
  simp only [DiscreteMSTA.toMSTAInstance, graphToMSTA, List.mem_toFinset, List.mem_map,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨e, j⟩, hmem, rfl⟩
    exact (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)).1
  · intro hi
    refine ⟨((nonLoopEdges G)[i], i), ?_, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hi]

private lemma graphToMSTA_zoneOf (G : Graph) {i : ℕ} (hi : i < (nonLoopEdges G).length) :
    (graphToMSTA G).zoneOfFn i = i := by
  unfold DiscreteMSTA.zoneOfFn
  have hmem : (i, i) ∈ (graphToMSTA G).slotZone := by
    simp only [graphToMSTA, List.mem_map]
    refine ⟨((nonLoopEdges G)[i], i), ?_, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hi]
  cases hfind : (graphToMSTA G).slotZone.find? (fun p ↦ p.1 == i) with
  | none =>
    exfalso
    have hfalse := List.find?_eq_none.mp hfind (i, i) hmem
    simp at hfalse
  | some p =>
    have hp := List.find?_some hfind
    have hpMem := List.mem_of_find?_eq_some hfind
    simp only [graphToMSTA, List.mem_map] at hpMem
    obtain ⟨⟨_, j⟩, _, rfl⟩ := hpMem
    simp only [beq_iff_eq] at hp
    exact hp

private lemma graphToMSTA_zones (G : Graph) :
    (graphToMSTA G).toMSTAInstance.zones = Finset.range (nonLoopEdges G).length := by
  ext z
  simp only [DiscreteMSTA.toMSTAInstance, List.mem_toFinset, List.mem_append, List.mem_map]
  have hslots : ∀ s, s ∈ (graphToMSTA G).slots ↔ s < (nonLoopEdges G).length := by
    intro s
    have h := Finset.ext_iff.mp (graphToMSTA_slots G) s
    simpa [DiscreteMSTA.toMSTAInstance, List.mem_toFinset, Finset.mem_range] using h
  have hzones : ∀ s, s ∈ (graphToMSTA G).zones ↔ s < (nonLoopEdges G).length := hslots
  rw [Finset.mem_range]
  constructor
  · rintro (hz | ⟨s, hs, rfl⟩)
    · exact (hzones z).mp hz
    · have hs' := (hslots s).mp hs
      rwa [graphToMSTA_zoneOf G hs']
  · intro hz
    exact Or.inl ((hzones z).mpr hz)

private lemma graphToMSTA_zoneSlots (G : Graph) {i : ℕ} (hi : i < (nonLoopEdges G).length) :
    (graphToMSTA G).toMSTAInstance.zoneSlots i = {i} := by
  ext s
  rw [MSTAInstance.mem_zoneSlots, graphToMSTA_slots G, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, hzo⟩
    change (graphToMSTA G).zoneOfFn s = i at hzo
    rwa [graphToMSTA_zoneOf G hs] at hzo
  · rintro rfl
    exact ⟨hi, graphToMSTA_zoneOf G hi⟩

private lemma graphToMSTA_zoneTrajs (G : Graph) {i : ℕ} (hi : i < (nonLoopEdges G).length) :
    (graphToMSTA G).toMSTAInstance.zoneTrajs i = {i} := by
  ext τ
  simp only [DiscreteMSTA.toMSTAInstance, graphToMSTA, List.mem_toFinset, List.mem_map,
    List.mem_filter, beq_iff_eq, Finset.mem_singleton]
  constructor
  · rintro ⟨p, ⟨⟨⟨_, j⟩, _, rfl⟩, hp1⟩, rfl⟩
    exact hp1
  · rintro rfl
    refine ⟨(τ, τ), ⟨⟨((nonLoopEdges G)[τ], τ), ?_, rfl⟩, rfl⟩, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hi]

private lemma graphToMSTA_zonalInf_singleton (G : Graph) {i : ℕ}
    (hi : i < (nonLoopEdges G).length) :
    (graphToMSTA G).toMSTAInstance.zonalInfluence i {i} = 1 := by
  have hm : i ∈ (graphToMSTA G).toMSTAInstance.zoneSlots i := by
    rw [graphToMSTA_zoneSlots G hi]; exact Finset.mem_singleton_self i
  rw [(graphToMSTA G).toMSTAInstance.zonalInfluence_singleton_of_mem hm,
    graphToMSTA_zoneTrajs G hi, Finset.sum_singleton]
  have hcov : (i, i) ∈ (graphToMSTA G).covers := by
    simp only [graphToMSTA, List.mem_map]
    refine ⟨((nonLoopEdges G)[i], i), ?_, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hi]
  simp [DiscreteMSTA.toMSTAInstance, hcov]

private lemma graphToMSTA_demand_pos_iff (G : Graph) (v : ℕ) {i : ℕ}
    (hi : i < (nonLoopEdges G).length) :
    0 < (graphToMSTA G).natDemand v i ↔
      (nonLoopEdges G)[i].1 = v ∨ (nonLoopEdges G)[i].2 = v := by
  unfold DiscreteMSTA.natDemand
  constructor
  · intro hpos
    have hne : (((graphToMSTA G).demands.filter fun p ↦ p.1 == (v, i)).map Prod.snd) ≠ [] := by
      intro hemp; rw [hemp] at hpos; simp at hpos
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_map] at hw
    obtain ⟨p, hp, _⟩ := hw
    rw [List.mem_filter, beq_iff_eq] at hp
    simp only [graphToMSTA, List.mem_flatMap] at hp
    obtain ⟨⟨⟨e, j⟩, hmem, hpIn⟩, hpEq⟩ := hp
    have hget := List.mem_zipIdx_iff_getElem?.mp hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpIn
    rcases hpIn with rfl | rfl
    · have hv : e.1 = v := congrArg Prod.fst hpEq
      have hj : j = i := congrArg Prod.snd hpEq
      subst hj
      have hEq : (nonLoopEdges G)[j] = e := (List.getElem?_eq_some_iff.mp hget).2
      exact Or.inl (hEq ▸ hv)
    · have hv : e.2 = v := congrArg Prod.fst hpEq
      have hj : j = i := congrArg Prod.snd hpEq
      subst hj
      have hEq : (nonLoopEdges G)[j] = e := (List.getElem?_eq_some_iff.mp hget).2
      exact Or.inr (hEq ▸ hv)
  · intro hor
    have hmem : ((v, i), 1) ∈ (graphToMSTA G).demands := by
      simp only [graphToMSTA, List.mem_flatMap]
      refine ⟨((nonLoopEdges G)[i], i), ?_, ?_⟩
      · rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
      · rcases hor with h1 | h2
        · simp [h1]
        · simp [h2]
    have hmemF : ((v, i), 1) ∈ (graphToMSTA G).demands.filter (fun p ↦ p.1 == (v, i)) :=
      List.mem_filter.mpr ⟨hmem, by simp⟩
    have h1mem : 1 ∈ (((graphToMSTA G).demands.filter fun p ↦ p.1 == (v, i)).map Prod.snd) :=
      List.mem_map.mpr ⟨((v, i), 1), hmemF, rfl⟩
    have hle := List.le_sum_of_mem h1mem
    omega

private lemma graphToMSTA_demand_le_one (G : Graph) (v : ℕ) {i : ℕ}
    (hi : i < (nonLoopEdges G).length) :
    (graphToMSTA G).natDemand v i ≤ 1 := by
  unfold DiscreteMSTA.natDemand
  -- Only index `i` in `zipIdx` can match `(_, i)`, and its two endpoints are distinct.
  have hsub : ∀ p ∈ (graphToMSTA G).demands.filter (fun p ↦ p.1 == (v, i)), p.2 = 1 := by
    intro p hp
    have hm := (List.mem_filter.mp hp).1
    simp only [graphToMSTA, List.mem_flatMap] at hm
    obtain ⟨_, _, hpIn⟩ := hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpIn
    rcases hpIn with rfl | rfl <;> rfl
  -- Count matching elements in `indexed.flatMap ...` by induction on `zipIdx`.
  have hcount : ∀ (l : List ((ℕ × ℕ) × ℕ)),
      (∀ p ∈ l, p.1.1 ≠ p.1.2) → (l.map Prod.snd).Nodup →
      ((l.flatMap fun p ↦ [((p.1.1, p.2), 1), ((p.1.2, p.2), 1)]).filter
        fun q ↦ q.1 == (v, i)).length ≤ 1 := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons hd tl ih =>
      intro hne hnodup
      rw [List.map_cons, List.nodup_cons] at hnodup
      have hneHd : hd.1.1 ≠ hd.1.2 := hne hd List.mem_cons_self
      have htl := ih (fun p hp ↦ hne p (List.mem_cons_of_mem _ hp)) hnodup.2
      simp only [List.flatMap_cons, List.filter_append, List.length_append]
      by_cases hdi : hd.2 = i
      · subst hdi
        have htlNil :
            ((tl.flatMap fun p ↦ [((p.1.1, p.2), 1), ((p.1.2, p.2), 1)]).filter
              fun q ↦ q.1 == (v, hd.2)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro q hq
          rw [List.mem_flatMap] at hq
          obtain ⟨p, hp, hqIn⟩ := hq
          have hpne : p.2 ≠ hd.2 := fun h ↦ hnodup.1 (List.mem_map.mpr ⟨p, hp, h⟩)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hqIn
          rcases hqIn with rfl | rfl <;> simp [hpne]
        rw [htlNil, List.length_nil, add_zero]
        simp only [List.filter_cons, List.filter_nil, beq_iff_eq, Prod.mk.injEq]
        by_cases h1 : hd.1.1 = v
        · have h2 : hd.1.2 ≠ v := fun h ↦ hneHd (h1.trans h.symm)
          simp [h1, h2]
        · by_cases h2 : hd.1.2 = v <;> simp [h1, h2]
      · have hhdNil :
            (([((hd.1.1, hd.2), 1), ((hd.1.2, hd.2), 1)] : List ((ℕ × ℕ) × ℕ)).filter
              fun q ↦ q.1 == (v, i)) = [] := by
          simp [hdi]
        rw [hhdNil, List.length_nil, zero_add]
        exact htl
  have hneAll : ∀ p ∈ (nonLoopEdges G).zipIdx, p.1.1 ≠ p.1.2 := by
    intro p hp
    have ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)
    have hm : p.1 ∈ nonLoopEdges G := hget ▸ List.getElem_mem hlt
    exact (mem_nonLoopEdges.mp hm).2.2.2
  have hnodupIdx : ((nonLoopEdges G).zipIdx.map Prod.snd).Nodup := by
    have hmap : (nonLoopEdges G).zipIdx.map Prod.snd = List.range (nonLoopEdges G).length := by
      refine List.ext_getElem (by simp) fun j hj _ ↦ by simp
    rw [hmap]
    exact List.nodup_range
  have hlen := hcount (nonLoopEdges G).zipIdx hneAll hnodupIdx
  have hsum_le :
      (((graphToMSTA G).demands.filter fun p ↦ p.1 == (v, i)).map Prod.snd).sum ≤
        ((graphToMSTA G).demands.filter fun p ↦ p.1 == (v, i)).length := by
    have hmapEq :
        (((graphToMSTA G).demands.filter fun p ↦ p.1 == (v, i)).map Prod.snd) =
          List.replicate ((graphToMSTA G).demands.filter fun p ↦ p.1 == (v, i)).length 1 := by
      refine List.eq_replicate_iff.mpr ⟨by simp, fun x hx ↦ ?_⟩
      rw [List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact hsub p hp
    rw [hmapEq, List.sum_replicate, smul_eq_mul, mul_one]
  exact hsum_le.trans hlen

/-- Exact objective preservation of `graphToMSTA`: the optimal number of handled tags in
`(graphToMSTA G).toMSTAInstance` equals the independence number `G.indepNum` of `G`. -/
theorem optHandledCount_graphToMSTA (G : Graph) :
    optHandledCount (graphToMSTA G).toMSTAInstance = G.indepNum := by
  let inst := (graphToMSTA G).toMSTAInstance
  apply le_antisymm
  · rw [optHandledCount_le_iff]
    intro A
    have hmem : (⟨G, A.handled.card⟩ : IndependentSetInstance) ∈ IndependentSet := by
      rw [mem_IndependentSet_iff_mk]
      refine ⟨A.handled, fun v hv ↦ List.mem_toFinset.mp (A.handled_subset hv), ?_, rfl⟩
      intro u hu v hv hne hadj
      rw [Graph.toSimpleGraph_adj] at hadj
      have huV : u ∈ G.vertices := List.mem_toFinset.mp (A.handled_subset hu)
      have hvV : v ∈ G.vertices := List.mem_toFinset.mp (A.handled_subset hv)
      have hexEdge : ∃ e ∈ nonLoopEdges G, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u) := by
        rcases hadj.2 with huv | hvu
        · exact ⟨(u, v), mem_nonLoopEdges.mpr ⟨huv, huV, hvV, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨(v, u), mem_nonLoopEdges.mpr ⟨hvu, hvV, huV, hne.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      obtain ⟨e, heMem, heEnds⟩ := hexEdge
      obtain ⟨i, hi, heEq⟩ := List.mem_iff_getElem.mp heMem
      have hiZ : i ∈ inst.zones := by rw [graphToMSTA_zones G]; exact Finset.mem_range.mpr hi
      have hdemU : 0 < (graphToMSTA G).natDemand u i := by
        rw [graphToMSTA_demand_pos_iff G u hi, heEq]
        rcases heEnds with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
      have hdemV : 0 < (graphToMSTA G).natDemand v i := by
        rw [graphToMSTA_demand_pos_iff G v hi, heEq]
        rcases heEnds with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2; exact Or.inl h1]
      have hiU : i ∈ A.assigned u := by
        by_contra hnot
        have hdisj : Disjoint (A.assigned u) (inst.zoneSlots i) := by
          rw [graphToMSTA_zoneSlots G hi]; exact Finset.disjoint_singleton_right.mpr hnot
        have hsat := A.zonal_satisfied u hu i hiZ
        rw [inst.zonalInfluence_eq_zero_of_disjoint hdisj] at hsat
        change ((graphToMSTA G).natDemand u i : ℝ) ≤ 0 at hsat
        have hposR : (0 : ℝ) < ((graphToMSTA G).natDemand u i : ℝ) := by exact_mod_cast hdemU
        linarith
      have hiV : i ∈ A.assigned v := by
        by_contra hnot
        have hdisj : Disjoint (A.assigned v) (inst.zoneSlots i) := by
          rw [graphToMSTA_zoneSlots G hi]; exact Finset.disjoint_singleton_right.mpr hnot
        have hsat := A.zonal_satisfied v hv i hiZ
        rw [inst.zonalInfluence_eq_zero_of_disjoint hdisj] at hsat
        change ((graphToMSTA G).natDemand v i : ℝ) ≤ 0 at hsat
        have hposR : (0 : ℝ) < ((graphToMSTA G).natDemand v i : ℝ) := by exact_mod_cast hdemV
        linarith
      exact Finset.disjoint_left.mp (A.pairwise_disjoint hu hv hne) hiU hiV
    exact (Graph.le_indepNum_iff).mpr hmem
  · have hind := Graph.indepNum_mem_IndependentSet G
    rw [mem_IndependentSet_iff_mk] at hind
    obtain ⟨S, hSV, hInd, hCard⟩ := hind
    rw [le_optHandledCount_iff]
    refine ⟨{
      handled := S
      assigned := fun v ↦
        if v ∈ S then
          (Finset.range (nonLoopEdges G).length).filter fun i ↦
            if h : i < (nonLoopEdges G).length then
              (nonLoopEdges G)[i].1 = v ∨ (nonLoopEdges G)[i].2 = v
            else False
        else ∅
      handled_subset := fun v hv ↦ List.mem_toFinset.mpr (hSV v hv)
      assigned_subset := by
        intro v hv
        simp only [hv, ↓reduceIte]
        rw [graphToMSTA_slots G]
        exact Finset.filter_subset _ _
      assigned_empty_of_not_mem := fun v hv ↦ by simp [hv]
      pairwise_disjoint := by
        intro u hu v hv hne
        rw [Function.onFun, Finset.disjoint_left]
        intro i hiu hiv
        have hu' : u ∈ S := hu
        have hv' : v ∈ S := hv
        simp only [hu', hv', ↓reduceIte, Finset.mem_filter, Finset.mem_range] at hiu hiv
        have hi : i < (nonLoopEdges G).length := hiu.1
        have hiu' : (nonLoopEdges G)[i].1 = u ∨ (nonLoopEdges G)[i].2 = u := by
          simpa [hi] using hiu.2
        have hiv' : (nonLoopEdges G)[i].1 = v ∨ (nonLoopEdges G)[i].2 = v := by
          simpa [hi] using hiv.2
        have heMem := mem_nonLoopEdges.mp (List.getElem_mem hi)
        have hadj : G.toSimpleGraph.Adj u v := by
          rw [Graph.toSimpleGraph_adj]
          refine ⟨hne, ?_⟩
          rcases hiu' with h1 | h1 <;> rcases hiv' with h2 | h2
          · exact False.elim (hne (h1.symm.trans h2))
          · exact Or.inl (by rw [← h1, ← h2]; exact heMem.1)
          · exact Or.inr (by rw [← h1, ← h2]; exact heMem.1)
          · exact False.elim (hne (h1.symm.trans h2))
        exact hInd hu hv hne hadj
      zonal_satisfied := by
        intro v hv i hiZ
        rw [graphToMSTA_zones G, Finset.mem_range] at hiZ
        simp only [hv, ↓reduceIte]
        by_cases hpos : 0 < (graphToMSTA G).natDemand v i
        · have hor := (graphToMSTA_demand_pos_iff G v hiZ).mp hpos
          have hiMem : i ∈ (Finset.range (nonLoopEdges G).length).filter fun idx ↦
              if h : idx < (nonLoopEdges G).length then
                (nonLoopEdges G)[idx].1 = v ∨ (nonLoopEdges G)[idx].2 = v
              else False := by
            rw [Finset.mem_filter, Finset.mem_range]
            exact ⟨hiZ, by simpa [hiZ] using hor⟩
          have hinfGe := inst.zonalInfluence_monotone i (Finset.singleton_subset_iff.mpr hiMem)
          rw [graphToMSTA_zonalInf_singleton G hiZ] at hinfGe
          have hdemLe : ((graphToMSTA G).natDemand v i : ℝ) ≤ 1 := by
            exact_mod_cast graphToMSTA_demand_le_one G v hiZ
          exact hdemLe.trans hinfGe
        · have hzero : (graphToMSTA G).natDemand v i = 0 := by omega
          change ((graphToMSTA G).natDemand v i : ℝ) ≤ _
          rw [hzero, Nat.cast_zero]
          exact inst.zonalInfluence_nonneg i _
      budget_satisfied := by
        have hzero : ∀ t S', inst.allocCost t S' = 0 := by
          intro t S'
          have h1 : inst.allocCost t S' = inst.allocCost t (S'.filter fun _ ↦ True) := by simp
          rw [h1, inst.allocCost_filter]
          simp [inst, DiscreteMSTA.toMSTAInstance, DiscreteMSTA.natCost, graphToMSTA]
        change (∑ t ∈ S, inst.allocCost t _) ≤ inst.budget
        rw [Finset.sum_eq_zero fun t _ ↦ hzero t _]
        exact inst.budget_nonneg
    }, by simpa using hCard.ge⟩

private theorem computableInPolyTime_nonLoopEdges :
    ComputableInPolyTime nonLoopEdges encGraph (encList (encPair encNat encNat)) := by
  have hpred : ComputableInPolyTime (fun e : ℕ × ℕ ↦ decide (e.1 ≠ e.2))
      (encPair encNat encNat) encBool :=
    ComputableInPolyTime.decide_ne (fst encNat encNat) (snd encNat encNat)
  exact (ComputableInPolyTime.filter hpred).comp VertexCover.computableInPolyTime_declaredEdges

private theorem computableInPolyTime_graphToMSTA :
    ComputableInPolyTime graphToMSTA encGraph encDiscreteMSTA := by
  have hEdges := computableInPolyTime_nonLoopEdges
  have hIdx : ComputableInPolyTime (fun G ↦ (nonLoopEdges G).zipIdx) encGraph
      (encList (encPair (encPair encNat encNat) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hEdges
  have hIdxBin : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.2)
      (encPair (encPair encNat encNat) encUnary) encNat :=
    unary_to_binary.comp (snd (encPair encNat encNat) encUnary)
  have hIdxList : ComputableInPolyTime (fun G ↦ (nonLoopEdges G).zipIdx.map Prod.snd)
      encGraph (encList encNat) :=
    mapWith (hIdxBin.comp (snd encBool _)) (const true) hIdx
  have hDiag : ComputableInPolyTime (fun G ↦ (nonLoopEdges G).zipIdx.map fun p ↦ (p.2, p.2))
      encGraph (encList (encPair encNat encNat)) :=
    mapWith ((hIdxBin.prod hIdxBin).comp (snd encBool _)) (const true) hIdx
  have hVerts : ComputableInPolyTime Graph.vertices encGraph (encList encNat) :=
    encGraph_vertices_polyTime id'
  have hDemPair : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ ↦ [((p.1.1, p.2), 1), ((p.1.2, p.2), 1)])
      (encPair (encPair encNat encNat) encUnary)
      (encList (encPair (encPair encNat encNat) encNat)) := by
    have hp1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1)
        (encPair (encPair encNat encNat) encUnary) encNat :=
      (fst encNat encNat).comp' (fst (encPair encNat encNat) encUnary)
    have hp2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.1.2)
        (encPair (encPair encNat encNat) encUnary) encNat :=
      (snd encNat encNat).comp' (fst (encPair encNat encNat) encUnary)
    have h1 : ComputableInPolyTime (fun _ : (ℕ × ℕ) × ℕ ↦ (1 : ℕ))
        (encPair (encPair encNat encNat) encUnary) encNat := const 1
    have hitem1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ ((p.1.1, p.2), 1))
        (encPair (encPair encNat encNat) encUnary) (encPair (encPair encNat encNat) encNat) :=
      (hp1.prod hIdxBin).prod h1
    have hitem2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ ((p.1.2, p.2), 1))
        (encPair (encPair encNat encNat) encUnary) (encPair (encPair encNat encNat) encNat) :=
      (hp2.prod hIdxBin).prod h1
    have hnil : ComputableInPolyTime (fun _ : (ℕ × ℕ) × ℕ ↦ ([] : List ((ℕ × ℕ) × ℕ)))
        (encPair (encPair encNat encNat) encUnary)
        (encList (encPair (encPair encNat encNat) encNat)) := const []
    have htail : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ [((p.1.2, p.2), 1)])
        (encPair (encPair encNat encNat) encUnary)
        (encList (encPair (encPair encNat encNat) encNat)) :=
      ComputableInPolyTime.cons' hitem2 hnil
    exact ComputableInPolyTime.cons' hitem1 htail
  have hDemands : ComputableInPolyTime
      (fun G ↦ (nonLoopEdges G).zipIdx.flatMap fun p ↦ [((p.1.1, p.2), 1), ((p.1.2, p.2), 1)])
      encGraph (encList (encPair (encPair encNat encNat) encNat)) :=
    flatMapWith (hDemPair.comp' (snd encBool _)) (const true) hIdx
  have hCosts0 : ComputableInPolyTime (fun _ : Graph ↦ ([] : List ((ℕ × ℕ) × ℕ)))
      encGraph (encList (encPair (encPair encNat encNat) encNat)) := const []
  have hBud0 : ComputableInPolyTime (fun _ : Graph ↦ (0 : ℕ)) encGraph encNat := const 0
  have hmk := computableInPolyTime_discreteMSTAMk
    hIdxList hVerts hIdxList hDiag hDiag hDiag hCosts0 hDemands hBud0
  exact hmk

/-- Polynomial-time reduction from `GapIndependentSet s` to `gapMSTA s`. -/
theorem polyTimeReducible_GapIndependentSet_gapMSTA (s : ℝ) :
    PromiseProblem.PolyTimeReducible encIndependentSetInstance encMSTADecision
      (GapIndependentSet s) (gapMSTA s) := by
  refine ⟨indepToMSTA, ?_, ?_, ?_⟩
  · have hG : ComputableInPolyTime IndependentSetInstance.graph
        encIndependentSetInstance encGraph := by fun_prop
    have hm : ComputableInPolyTime IndependentSetInstance.m
        encIndependentSetInstance encNat := by fun_prop
    exact (computableInPolyTime_graphToMSTA.comp hG).prod hm
  · intro x hx
    rw [GapIndependentSet, PromiseProblem.mem_yes_gapMax] at hx
    rw [gapMSTA, PromiseProblem.mem_yes_gapMax]
    simpa [indepToMSTA, optHandledCount_graphToMSTA] using hx
  · intro x hx
    rw [GapIndependentSet, PromiseProblem.mem_no_gapMax] at hx
    rw [gapMSTA, PromiseProblem.mem_no_gapMax]
    simpa [indepToMSTA, optHandledCount_graphToMSTA] using hx

/-- **NP-hardness of MSTA (`main.tex:56, 77`)**: the MSTA decision problem `mstaDecision` is
`NP`-hard under polynomial-time many-one reductions. -/
theorem mstaDecision_npHard : NPHard encMSTADecision mstaDecision := by
  refine IndependentSet_npHard.trans ⟨indepToMSTA, ?_, ?_⟩
  · have hG : ComputableInPolyTime IndependentSetInstance.graph
        encIndependentSetInstance encGraph := by fun_prop
    have hm : ComputableInPolyTime IndependentSetInstance.m
        encIndependentSetInstance encNat := by fun_prop
    exact (computableInPolyTime_graphToMSTA.comp hG).prod hm
  · intro x
    change x ∈ IndependentSet ↔ x.m ≤ optHandledCount (graphToMSTA x.graph).toMSTAInstance
    rw [optHandledCount_graphToMSTA]
    cases x
    exact Graph.le_indepNum_iff.symm

/-- **Constant-factor inapproximability of MSTA (`main.tex:77`)**: for every `0 < s < 1`,
`gapMSTA s` is `NP`-hard. -/
theorem gapMSTA_npHard {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    PromiseProblem.NPHard encMSTADecision (gapMSTA s) :=
  (GapIndependentSet_npHard hs0 hs1).trans (polyTimeReducible_GapIndependentSet_gapMSTA s)

/-- Unless `P = NP`, no polynomial-time algorithm solves `gapMSTA s` for any `0 < s < 1`
(i.e. MSTA is hard to approximate within any constant factor `1 / s > 1`). -/
theorem gapMSTA_notMem_PromiseP {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {β : Type} {enc : β ↪ List Bool} (hPneNP : P enc ≠ NP enc) :
    gapMSTA s ∉ PromiseP encMSTADecision :=
  (gapMSTA_npHard hs0 hs1).notMem_PromiseP hPneNP

/-! ### Reduction 2: `GapSetCover` to Algorithm 1 Line 7 (`Th:Complexity`, `TH2`) -/

/-- Polynomial-time reduction mapping a `Cslib.Complexity.SetSystem` to a single-tag, single-zone,
unit-cost, `0`/`1`-probability `DiscreteMSTA` instance whose Line-7 minimum cost equals
`S.optCoverSize`. -/
def setSystemToLine7 (S : SetSystem) : DiscreteMSTA :=
  let distinctGround := (Graph.mk S.ground []).distinctVertices
  let indexedSets := S.sets.zipIdx
  let slotIds := indexedSets.map Prod.snd
  { slots := slotIds
    tags := [0]
    zones := [0]
    slotZone := slotIds.map fun i ↦ (i, 0)
    zoneTrajs := distinctGround.map fun u ↦ (0, u)
    covers := indexedSets.flatMap fun p ↦ p.1.map fun u ↦ (p.2, u)
    costs := slotIds.map fun i ↦ ((i, 0), 1)
    demands := [((0, 0), distinctGround.length)]
    budget := 0 }

/-- Reduction from `SetCover` / `GapSetCover` instances `(S, k)` to Line-7 instances `(d, k)`. -/
def setCoverToLine7 (p : SetSystem × ℕ) : DiscreteMSTA × ℕ :=
  (setSystemToLine7 p.1, p.2)

private lemma setSystemToLine7_slots (S : SetSystem) :
    (setSystemToLine7 S).toMSTAInstance.slots = Finset.range S.sets.length := by
  ext i
  simp only [DiscreteMSTA.toMSTAInstance, setSystemToLine7, List.mem_toFinset, List.mem_map,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨A, j⟩, hmem, rfl⟩
    exact (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)).1
  · intro hi
    refine ⟨(S.sets[i], i), ?_, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hi]

private lemma setSystemToLine7_zoneOf (S : SetSystem) (i : ℕ) :
    (setSystemToLine7 S).zoneOfFn i = 0 := by
  unfold DiscreteMSTA.zoneOfFn
  cases hfind : (setSystemToLine7 S).slotZone.find? (fun p ↦ p.1 == i) with
  | none => rfl
  | some p =>
    have hpMem := List.mem_of_find?_eq_some hfind
    simp only [setSystemToLine7, List.mem_map] at hpMem
    obtain ⟨_, _, rfl⟩ := hpMem
    rfl

private lemma setSystemToLine7_zoneSlots (S : SetSystem) :
    (setSystemToLine7 S).toMSTAInstance.zoneSlots 0 = Finset.range S.sets.length := by
  ext i
  rw [MSTAInstance.mem_zoneSlots, setSystemToLine7_slots S]
  simp [DiscreteMSTA.toMSTAInstance, setSystemToLine7_zoneOf]

private lemma setSystemToLine7_zoneTrajs (S : SetSystem) :
    (setSystemToLine7 S).toMSTAInstance.zoneTrajs 0 = S.ground.toFinset := by
  ext u
  simp only [DiscreteMSTA.toMSTAInstance, setSystemToLine7, List.mem_toFinset, List.mem_map,
    List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨p, ⟨⟨w, hw, rfl⟩, _⟩, rfl⟩
    exact (Graph.mem_distinctVertices (G := Graph.mk S.ground [])).mp hw
  · intro hu
    refine ⟨(0, u), ⟨⟨u, (Graph.mem_distinctVertices (G := Graph.mk S.ground [])).mpr hu, rfl⟩,
      rfl⟩, rfl⟩

private lemma setSystemToLine7_covers (S : SetSystem) {i u : ℕ} :
    (i, u) ∈ (setSystemToLine7 S).covers ↔ ∃ hi : i < S.sets.length, u ∈ S.sets[i]'hi := by
  simp only [setSystemToLine7, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨A, j⟩, hj, w, hw, heq⟩
    have h1 : j = i := congrArg Prod.fst heq
    have h2 : w = u := congrArg Prod.snd heq
    subst h1; subst h2
    obtain ⟨hi, hA⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hj)
    exact ⟨hi, hA ▸ hw⟩
  · rintro ⟨hi, hu⟩
    refine ⟨(S.sets[i]'hi, i), ?_, u, hu, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hi]

private lemma setSystemToLine7_natCost (S : SetSystem) {i : ℕ} (hi : i < S.sets.length) :
    (setSystemToLine7 S).natCost i 0 = 1 := by
  unfold DiscreteMSTA.natCost
  have hslotList : (setSystemToLine7 S).slots = List.range S.sets.length := by
    refine List.ext_getElem (by simp [setSystemToLine7]) fun j hj _ ↦ ?_
    simp [setSystemToLine7]
  have hcosts : (setSystemToLine7 S).costs =
    (List.range S.sets.length).map fun j ↦ ((j, 0), 1) := by
    change (setSystemToLine7 S).slots.map (fun j ↦ ((j, 0), 1)) = _
    rw [hslotList]
  rw [hcosts]
  have hfilt : (((List.range S.sets.length).map fun j ↦ ((j, 0), 1)).filter
      fun p ↦ p.1 == (i, 0)) = [((i, 0), 1)] := by
    have hsub : ∀ n : ℕ, i < n →
        (((List.range n).map fun j ↦ ((j, 0), 1)).filter fun p ↦ p.1 == (i, 0)) =
          [((i, 0), 1)] := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ m ih =>
        intro hlt
        rw [List.range_succ, List.map_append, List.filter_append, List.map_singleton,
          List.filter_cons, List.filter_nil]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
        · have hne : m ≠ i := by omega
          simp [ih hlt', hne]
        · have hnil : (((List.range i).map fun j ↦ ((j, 0), 1)).filter
              fun p ↦ p.1 == (i, 0)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp
            rw [List.mem_map] at hp
            obtain ⟨j, hj, rfl⟩ := hp
            have hji : j < i := List.mem_range.mp hj
            simp [show j ≠ i by omega]
          rw [hnil]
          simp
    exact hsub S.sets.length hi
  rw [hfilt]
  simp

private lemma setSystemToLine7_allocCost (S : SetSystem) {C : Finset ℕ}
    (hC : C ⊆ Finset.range S.sets.length) :
    (setSystemToLine7 S).toMSTAInstance.allocCost 0 C = (C.card : ℝ) := by
  have h1 : (setSystemToLine7 S).toMSTAInstance.allocCost 0 C =
      (setSystemToLine7 S).toMSTAInstance.allocCost 0 (C.filter fun _ ↦ True) := by simp
  rw [h1, (setSystemToLine7 S).toMSTAInstance.allocCost_filter]
  have hsum :
      (∑ s ∈ C, if True then (setSystemToLine7 S).toMSTAInstance.cost s 0 else 0) =
        ∑ _s ∈ C, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hlt : s < S.sets.length := Finset.mem_range.mp (hC hs)
    simp [DiscreteMSTA.toMSTAInstance, setSystemToLine7_natCost S hlt]
  rw [hsum]
  simp

private lemma setSystemToLine7_demand (S : SetSystem) :
    (setSystemToLine7 S).natDemand 0 0 = S.ground.toFinset.card := by
  unfold DiscreteMSTA.natDemand
  simp only [setSystemToLine7, List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
    List.map_singleton, List.sum_singleton]
  exact Graph.length_distinctVertices (G := Graph.mk S.ground [])

private lemma setSystemToLine7_zoneFeasible_iff (S : SetSystem) (C : Finset ℕ) :
    ZoneFeasible (setSystemToLine7 S).toMSTAInstance
        (setSystemToLine7 S).toMSTAInstance.slots 0 0 C ↔
      C ⊆ Finset.range S.sets.length ∧
        ∀ u ∈ S.ground, ∃ i ∈ C, ∃ hi : i < S.sets.length, u ∈ S.sets[i]'hi := by
  rw [zoneFeasible_iff, setSystemToLine7_slots S, setSystemToLine7_zoneSlots S, Finset.inter_self]
  constructor
  · rintro ⟨hC, hinf⟩
    refine ⟨hC, fun u hu ↦ ?_⟩
    have hsubZ : C ⊆ (setSystemToLine7 S).toMSTAInstance.zoneSlots 0 := by
      rwa [setSystemToLine7_zoneSlots S]
    rw [(setSystemToLine7 S).toMSTAInstance.zonalInfluence_eq_influence_of_subset hsubZ,
      setSystemToLine7_zoneTrajs S] at hinf
    have hzo : ∀ s τ, (setSystemToLine7 S).toMSTAInstance.prob s τ = 0 ∨
        (setSystemToLine7 S).toMSTAInstance.prob s τ = 1 := by
      intro s τ; simp only [DiscreteMSTA.toMSTAInstance]; split_ifs <;> simp
    rw [influence_eq_card_covered_of_zero_one hzo] at hinf
    change ((setSystemToLine7 S).natDemand 0 0 : ℝ) ≤ _ at hinf
    rw [setSystemToLine7_demand S] at hinf
    have hcard : S.ground.toFinset.card ≤
        (S.ground.toFinset.filter fun τ ↦
          ∃ s ∈ C, (setSystemToLine7 S).toMSTAInstance.prob s τ = 1).card := by
      exact_mod_cast hinf
    have hfilt_eq :
        (S.ground.toFinset.filter fun τ ↦
          ∃ s ∈ C, (setSystemToLine7 S).toMSTAInstance.prob s τ = 1) = S.ground.toFinset :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard
    have huMem : u ∈ S.ground.toFinset := List.mem_toFinset.mpr hu
    rw [← hfilt_eq, Finset.mem_filter] at huMem
    obtain ⟨s, hsC, hprob1⟩ := huMem.2
    have hcov : (s, u) ∈ (setSystemToLine7 S).covers := by
      simp only [DiscreteMSTA.toMSTAInstance] at hprob1
      by_contra hnot
      simp [hnot] at hprob1
    obtain ⟨hi, huS⟩ := (setSystemToLine7_covers S).mp hcov
    exact ⟨s, hsC, hi, huS⟩
  · rintro ⟨hC, hcov⟩
    refine ⟨hC, ?_⟩
    have hsubZ : C ⊆ (setSystemToLine7 S).toMSTAInstance.zoneSlots 0 := by
      rwa [setSystemToLine7_zoneSlots S]
    rw [(setSystemToLine7 S).toMSTAInstance.zonalInfluence_eq_influence_of_subset hsubZ,
      setSystemToLine7_zoneTrajs S]
    have hzo : ∀ s τ, (setSystemToLine7 S).toMSTAInstance.prob s τ = 0 ∨
        (setSystemToLine7 S).toMSTAInstance.prob s τ = 1 := by
      intro s τ; simp only [DiscreteMSTA.toMSTAInstance]; split_ifs <;> simp
    rw [influence_eq_card_covered_of_zero_one hzo]
    have hfilt_eq :
        (S.ground.toFinset.filter fun τ ↦
          ∃ s ∈ C, (setSystemToLine7 S).toMSTAInstance.prob s τ = 1) = S.ground.toFinset := by
      ext u
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hu
      obtain ⟨i, hiC, hi, huS⟩ := hcov u (List.mem_toFinset.mp hu)
      refine ⟨i, hiC, ?_⟩
      have hcm := (setSystemToLine7_covers S).mpr ⟨hi, huS⟩
      simp [DiscreteMSTA.toMSTAInstance, hcm]
    rw [hfilt_eq]
    change ((setSystemToLine7 S).natDemand 0 0 : ℝ) ≤ (S.ground.toFinset.card : ℝ)
    rw [setSystemToLine7_demand S]

private lemma line7Feasible_setSystemToLine7_iff (S : SetSystem) :
    Line7Feasible (setSystemToLine7 S) ↔ S.Coverable := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨hCsub, hcov⟩ := (setSystemToLine7_zoneFeasible_iff S C).mp hC
    refine ⟨Finset.univ.filter (fun i : Fin S.sets.length ↦ (i : ℕ) ∈ C), fun u hu ↦ ?_⟩
    obtain ⟨i, hiC, hi, huS⟩ := hcov u hu
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiC⟩, huS⟩
  · rintro ⟨C, hC⟩
    refine ⟨C.image Fin.val, (setSystemToLine7_zoneFeasible_iff S _).mpr ⟨?_, ?_⟩⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr i.2
    · intro u hu
      obtain ⟨i, hiC, huS⟩ := hC u hu
      exact ⟨i.1, Finset.mem_image_of_mem _ hiC, i.2, huS⟩

private lemma line7MinCost_setSystemToLine7 (S : SetSystem) (hcov : S.Coverable) :
    line7MinCost (setSystemToLine7 S) = S.optCoverSize := by
  let costSet : Set ℕ := { c : ℕ | ∃ C : Finset ℕ,
    ZoneFeasible (setSystemToLine7 S).toMSTAInstance
        (setSystemToLine7 S).toMSTAInstance.slots 0 0 C ∧
    (setSystemToLine7 S).toMSTAInstance.allocCost 0 C = (c : ℝ) }
  have hne : costSet.Nonempty := by
    obtain ⟨C, hC⟩ := (line7Feasible_setSystemToLine7_iff S).mpr hcov
    have hsub := ((setSystemToLine7_zoneFeasible_iff S C).mp hC).1
    exact ⟨C.card, C, hC, setSystemToLine7_allocCost S hsub⟩
  apply le_antisymm
  · obtain ⟨C, hCcov, hCcard⟩ := S.exists_isCover_optCoverSize hcov
    have hmem : S.optCoverSize ∈ costSet := by
      refine ⟨C.image Fin.val, (setSystemToLine7_zoneFeasible_iff S _).mpr ⟨?_, ?_⟩, ?_⟩
      · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_range.mpr i.2
      · intro u hu; obtain ⟨i, hiC, huS⟩ := hCcov u hu
        exact ⟨i.1, Finset.mem_image_of_mem _ hiC, i.2, huS⟩
      · rw [setSystemToLine7_allocCost S (fun x hx ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_range.mpr i.2),
          Finset.card_image_of_injective _ Fin.val_injective, hCcard]
    exact Nat.sInf_le hmem
  · refine le_csInf hne ?_
    rintro c ⟨C, hC, hcost⟩
    obtain ⟨hCsub, hCcov⟩ := (setSystemToLine7_zoneFeasible_iff S C).mp hC
    rw [setSystemToLine7_allocCost S hCsub] at hcost
    have hceq : C.card = c := by exact_mod_cast hcost
    let Cfin : Finset (Fin S.sets.length) := Finset.univ.filter fun i ↦ (i : ℕ) ∈ C
    have hIsCov : S.IsCover Cfin := by
      intro u hu
      obtain ⟨i, hiC, hi, huS⟩ := hCcov u hu
      exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiC⟩, huS⟩
    have hcardLe : Cfin.card ≤ C.card := by
      have hinj : Set.InjOn (Fin.val : Fin S.sets.length → ℕ) (Cfin : Set (Fin S.sets.length)) :=
        fun _ _ _ _ h ↦ Fin.ext h
      have hmaps : Set.MapsTo (Fin.val : Fin S.sets.length → ℕ)
          (Cfin : Set (Fin S.sets.length)) (C : Set ℕ) :=
        fun i hi ↦ (Finset.mem_filter.mp hi).2
      exact Finset.card_le_card_of_injOn Fin.val hmaps hinj
    exact (S.optCoverSize_le hIsCov).trans (hceq ▸ hcardLe)

private theorem computableInPolyTime_setSystemToLine7 :
    ComputableInPolyTime setSystemToLine7 encSetSystem encDiscreteMSTA := by
  have hGround : ComputableInPolyTime SetSystem.ground encSetSystem (encList encNat) :=
    computableInPolyTime_setSystemGround
  have hSets : ComputableInPolyTime SetSystem.sets encSetSystem (encList (encList encNat)) :=
    computableInPolyTime_setSystemSets
  have hEmptyEdges : ComputableInPolyTime (fun _ : SetSystem ↦ ([] : List (ℕ × ℕ)))
      encSetSystem (encList (encPair encNat encNat)) := const []
  have hGraphMk : ComputableInPolyTime (fun S : SetSystem ↦ Graph.mk S.ground [])
      encSetSystem encGraph :=
    encGraph_mk_polyTime hGround hEmptyEdges
  have hDist : ComputableInPolyTime (fun S : SetSystem ↦ (Graph.mk S.ground []).distinctVertices)
      encSetSystem (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hGraphMk
  have hIdxSets : ComputableInPolyTime (fun S : SetSystem ↦ S.sets.zipIdx)
      encSetSystem (encList (encPair (encList encNat) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encList encNat)).comp hSets
  have hIdxBin : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.2)
      (encPair (encList encNat) encUnary) encNat :=
    unary_to_binary.comp (snd (encList encNat) encUnary)
  have hSlotIds : ComputableInPolyTime (fun S : SetSystem ↦ S.sets.zipIdx.map Prod.snd)
      encSetSystem (encList encNat) :=
    mapWith (hIdxBin.comp (snd encBool _)) (const true) hIdxSets
  have hSlotZone : ComputableInPolyTime
      (fun S : SetSystem ↦ (S.sets.zipIdx.map Prod.snd).map fun i ↦ (i, 0))
      encSetSystem (encList (encPair encNat encNat)) :=
    mapWith (((id' (encIn := encNat)).prod (const (encOut := encNat) 0)).comp (snd encBool _))
      (const true) hSlotIds
  have hZoneTrajs : ComputableInPolyTime
      (fun S : SetSystem ↦ (Graph.mk S.ground []).distinctVertices.map fun u ↦ (0, u))
      encSetSystem (encList (encPair encNat encNat)) :=
    mapWith (((const (encOut := encNat) 0).prod (id' (encIn := encNat))).comp (snd encBool _))
      (const true) hDist
  have hCoverRow : ComputableInPolyTime
      (fun p : List ℕ × ℕ ↦ p.1.map fun u ↦ (p.2, u))
      (encPair (encList encNat) encUnary) (encList (encPair encNat encNat)) :=
    mapWith (id' (encIn := encPair encNat encNat)) hIdxBin (fst (encList encNat) encUnary)
  have hCovers : ComputableInPolyTime
      (fun S : SetSystem ↦ S.sets.zipIdx.flatMap fun p ↦ p.1.map fun u ↦ (p.2, u))
      encSetSystem (encList (encPair encNat encNat)) :=
    flatMapWith (hCoverRow.comp (snd encBool _)) (const true) hIdxSets
  have hCostItem : ComputableInPolyTime (fun i : ℕ ↦ ((i, 0), 1))
      encNat (encPair (encPair encNat encNat) encNat) :=
    ((id' (encIn := encNat)).prod (const (encOut := encNat) 0)).prod (const (encOut := encNat) 1)
  have hCosts : ComputableInPolyTime
      (fun S : SetSystem ↦ (S.sets.zipIdx.map Prod.snd).map fun i ↦ ((i, 0), 1))
      encSetSystem (encList (encPair (encPair encNat encNat) encNat)) :=
    mapWith (hCostItem.comp (snd encBool _)) (const true) hSlotIds
  have hDemLen : ComputableInPolyTime
      (fun S : SetSystem ↦ (Graph.mk S.ground []).distinctVertices.length)
      encSetSystem encNat :=
    ComputableInPolyTime.length_list_binary' hDist
  have hNilDem : ComputableInPolyTime (fun _ : SetSystem ↦ ([] : List ((ℕ × ℕ) × ℕ)))
      encSetSystem (encList (encPair (encPair encNat encNat) encNat)) := const []
  have hPair00 : ComputableInPolyTime (fun _ : SetSystem ↦ ((0, 0) : ℕ × ℕ))
      encSetSystem (encPair encNat encNat) := const (0, 0)
  have hDemands : ComputableInPolyTime
      (fun S : SetSystem ↦ [((0, 0), (Graph.mk S.ground []).distinctVertices.length)])
      encSetSystem (encList (encPair (encPair encNat encNat) encNat)) :=
    ComputableInPolyTime.cons' (hPair00.prod hDemLen) hNilDem
  have hTags0 : ComputableInPolyTime (fun _ : SetSystem ↦ ([0] : List ℕ))
      encSetSystem (encList encNat) := const [0]
  have hBud0 : ComputableInPolyTime (fun _ : SetSystem ↦ (0 : ℕ)) encSetSystem encNat := const 0
  exact computableInPolyTime_discreteMSTAMk
    hSlotIds hTags0 hTags0 hSlotZone hZoneTrajs hCovers hCosts hDemands hBud0

/-- Polynomial-time reduction from `GapSetCover c` to `gapLine7 c`. -/
theorem polyTimeReducible_GapSetCover_gapLine7 (c : ℝ) :
    PromiseProblem.PolyTimeReducible encSetCover encMSTADecision (GapSetCover c) (gapLine7 c) := by
  refine ⟨setCoverToLine7, ?_, ?_, ?_⟩
  · exact (computableInPolyTime_setSystemToLine7.comp (fst encSetSystem encNat)).prod
      (snd encSetSystem encNat)
  · intro ⟨S, k⟩ hx
    rw [GapSetCover, mem_yes_GapSetCoverFn] at hx
    rw [gapLine7, PromiseProblem.yes_restrict, Set.mem_inter_iff, PromiseProblem.mem_yes_gapMin]
    refine ⟨?_, (line7Feasible_setSystemToLine7_iff S).mpr hx.1⟩
    simp only [setCoverToLine7, line7MinCost_setSystemToLine7 S hx.1]
    exact_mod_cast hx.2
  · intro ⟨S, k⟩ hx
    rw [GapSetCover, mem_no_GapSetCoverFn] at hx
    rw [gapLine7, PromiseProblem.no_restrict, Set.mem_inter_iff, PromiseProblem.mem_no_gapMin]
    refine ⟨?_, (line7Feasible_setSystemToLine7_iff S).mpr hx.1⟩
    simp only [setCoverToLine7, line7MinCost_setSystemToLine7 S hx.1]
    exact ⟨hx.2.1, hx.2.2⟩

/-- **Constant-factor inapproximability of Algorithm 1's Line-7 subproblem**: for every `c > 1`,
`gapLine7 c` is `NP`-hard (even on `1`-tag, `1`-zone, unit-cost, `0`/`1`-probability MSTA
instances). -/
theorem gapLine7_npHard {c : ℝ} (hc : 1 < c) :
    PromiseProblem.NPHard encMSTADecision (gapLine7 c) :=
  (GapSetCover_npHard hc).trans (polyTimeReducible_GapSetCover_gapLine7 c)

/-- **NP-hardness of Algorithm 1's Line-7 subproblem (`main.tex:256`)**: deciding whether the
minimum-cost zone-feasible slot subset for a single tag and zone has cost at most `B` is
`NP`-hard. -/
theorem line7Decision_npHard : NPHard encMSTADecision line7Decision := by
  refine (gapLine7_npHard (c := 2) (by norm_num)).npHard_of_subset ?_ ?_
  · rintro ⟨d, B⟩ hyes
    rw [gapLine7, PromiseProblem.yes_restrict, Set.mem_inter_iff, PromiseProblem.mem_yes_gapMin]
      at hyes
    obtain ⟨hminLe, hfeas⟩ := hyes
    have hnatLe : line7MinCost d ≤ B := by exact_mod_cast hminLe
    let costSet : Set ℕ := { c : ℕ | ∃ S : Finset ℕ,
      ZoneFeasible d.toMSTAInstance d.toMSTAInstance.slots 0 0 S ∧
      d.toMSTAInstance.allocCost 0 S = (c : ℝ) }
    have hne : costSet.Nonempty := by
      obtain ⟨S, hS⟩ := hfeas
      have hcostNat : d.toMSTAInstance.allocCost 0 S = ((∑ s ∈ S, d.natCost s 0 : ℕ) : ℝ) := by
        have h1 : d.toMSTAInstance.allocCost 0 S =
            d.toMSTAInstance.allocCost 0 (S.filter fun _ ↦ True) := by simp
        rw [h1, d.toMSTAInstance.allocCost_filter]
        simp [DiscreteMSTA.toMSTAInstance]
      exact ⟨∑ s ∈ S, d.natCost s 0, S, hS, hcostNat⟩
    obtain ⟨S, hS, hScost⟩ := Nat.sInf_mem hne
    refine ⟨S, hS, ?_⟩
    rw [hScost]
    exact_mod_cast hnatLe
  · rw [Set.disjoint_left]
    rintro ⟨d, B⟩ hmem hno
    obtain ⟨S, hS, hScost⟩ := hmem
    rw [gapLine7, PromiseProblem.no_restrict, Set.mem_inter_iff,
      PromiseProblem.mem_no_gapMin] at hno
    obtain ⟨⟨hge, hlt⟩, _⟩ := hno
    have hcostNat : d.toMSTAInstance.allocCost 0 S = ((∑ s ∈ S, d.natCost s 0 : ℕ) : ℝ) := by
      have h1 : d.toMSTAInstance.allocCost 0 S =
          d.toMSTAInstance.allocCost 0 (S.filter fun _ ↦ True) := by simp
      rw [h1, d.toMSTAInstance.allocCost_filter]
      simp [DiscreteMSTA.toMSTAInstance]
    have hminLe : line7MinCost d ≤ ∑ s ∈ S, d.natCost s 0 :=
      Nat.sInf_le ⟨S, hS, hcostNat⟩
    have hminR : (line7MinCost d : ℝ) ≤ (B : ℝ) := by
      have h1 : (line7MinCost d : ℝ) ≤ ((∑ s ∈ S, d.natCost s 0 : ℕ) : ℝ) := by
        exact_mod_cast hminLe
      linarith
    linarith

/-- **Complexity-theoretic obstruction to polynomial-time exact Algorithm 1
(`Th:Complexity`, `main.tex:283-285`; `TH2`, `main.tex:290-292`)**: unless `P = NP`, exact
computation of Algorithm 1's Line-7 subproblem is not in `P` (and in particular cannot run in
`O(k^2 · ℓ · m · t)` time on general MSTA instances). -/
theorem line7Decision_notMem_P_of_P_ne_NP {β : Type} {enc : β ↪ List Bool}
    (hPneNP : P enc ≠ NP enc) :
    line7Decision ∉ P encMSTADecision := by
  intro hmem
  have hprom : PromiseProblem.ofSet line7Decision ∈ PromiseP encMSTADecision :=
    ofSet_mem_PromiseP.mpr hmem
  have hhard : PromiseProblem.NPHard encMSTADecision (PromiseProblem.ofSet line7Decision) :=
    PromiseProblem.npHard_ofSet_iff.mpr line7Decision_npHard
  exact hhard.notMem_PromiseP hPneNP hprom

/-- Unless `P = NP`, no polynomial-time algorithm approximates Algorithm 1's Line-7 subproblem
within any constant factor `c > 1`. -/
theorem gapLine7_notMem_PromiseP {c : ℝ} (hc : 1 < c) {β : Type} {enc : β ↪ List Bool}
    (hPneNP : P enc ≠ NP enc) :
    gapLine7 c ∉ PromiseP encMSTADecision :=
  (gapLine7_npHard hc).notMem_PromiseP hPneNP

end Papers.arxiv_2409_09623
