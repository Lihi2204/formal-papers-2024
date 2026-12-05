module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nagisa Sugishita, Margarida Carvalho, Ribal
   Atallah, "The Strength of Flow Refueling Location Problem Formulations and an Extension to
   Cyclic Routing", arXiv:2409.04554, https://arxiv.org/abs/2409.04554v2, DOI:
   https://doi.org/10.1007/s10288-026-00617-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Papers.arxiv_2409_04554.Defs

/-!
# FRLP Instances, Value Functions, and Mathematical Programming Formulations

Demands, FRLP instances (both symmetric deviation FRLP and cyclic FRLP), disaggregated and
aggregated LP value functions, the concave envelope class `KSet` and tightest extension `tightV`,
and MIP/LP/all-cover optimization formulations for `arXiv:2409.04554v2` under standard Lean
axioms. All declarations reside in `namespace Papers.arxiv_2409_04554`.

## Main declarations

- `FRLPDemand`, `CyclicDemand`, `FRLPDemand.toCyclicDemand`: original and cyclic OD demands
  together with the symmetric round-trip embedding.
- `FRLPInstance`, `CyclicFRLPInstance`, `FRLPInstance.toCyclicFRLPInstance`: original and cyclic
  FRLP problem instances.
- `disaggLPSet`, `disaggVal`, `aggLPSet`, `aggVal`, `KSet`, `tightV`: demand value functions and
  tightest concave extension.
- `FRLPInstance.disaggV`, `FRLPInstance.aggV`, `FRLPInstance.tightV`,
  `CyclicFRLPInstance.disaggV`, `CyclicFRLPInstance.aggV`, `CyclicFRLPInstance.tightV`.
- `FRLPInstance.{IsDisaggIPFeasible,disaggObj,IsAggIPFeasible,aggObj}`,
  `CyclicFRLPInstance.{IsDisaggIPFeasible,disaggObj,IsAggIPFeasible,aggObj}`,
  IP/LP optimal values, and all-demand minimum-cover formulations.

## Source correspondence

Foundational formulations for `main.tex` (`arXiv:2409.04554v2`):

- Section 2: `FRLPDemand`, `FRLPInstance`,
  `FRLPInstance.IsDisaggIPFeasible`, `FRLPInstance.disaggObj`, `FRLPInstance.IsAggIPFeasible`,
  `FRLPInstance.aggObj`, Formulations (1) and
  (2a)–(2b).
- Section 3: `disaggVal`, `aggVal`, `KSet`, `tightV`,
  `FRLPInstance.disaggV`, `FRLPInstance.aggV`, `FRLPInstance.tightV`, Equations (5)–(10),
  `FRLPInstance.disaggLPOptVal`, `FRLPInstance.aggLPOptVal`, `FRLPInstance.tightLPOptVal`.
- Section 4: `CyclicDemand`, `CyclicFRLPInstance`,
  `FRLPInstance.IsAllCoverFeasible`, `FRLPInstance.minCoverOptVal`,
  `CyclicFRLPInstance.IsAllCoverFeasible`, `CyclicFRLPInstance.minCoverOptVal`
  (Formulation (14)).

## Formalization Notes

None at the formulation layer; see `README.md#formalization-notes`.
-/

@[expose] public section

open TauCeti

namespace Papers.arxiv_2409_04554

/-! ### Demands and FRLP instances -/

section Instances

/-- An OD demand in the deviation FRLP with nonnegative flow volume and a nonempty finite set of
willing `origin`-to-`dest` paths. -/
structure FRLPDemand {V : Type*} (net : Network V) where
  /-- Origin vertex `o_q`. -/
  origin : V
  /-- Destination vertex `d_q`. -/
  dest : V
  /-- Flow volume `f_q ≥ 0`. -/
  flow : ℝ
  /-- Flow volumes are nonnegative. -/
  flow_nonneg : 0 ≤ flow
  /-- Allowable routes `R_q` from origin to destination. -/
  paths : Finset (net.graph.Walk origin dest)
  /-- Each active demand has at least one allowable route (`R_q ≠ ∅`). -/
  paths_nonempty : paths.Nonempty

/-- Disaggregated node-cut family `C^{\mathrm{disagg}}_{q r}` of route `r`. -/
noncomputable def FRLPDemand.disaggCutFamily {V : Type*} {net : Network V}
    (q : FRLPDemand net) (d : ℝ) (r : net.graph.Walk q.origin q.dest) : Finset (Finset V) :=
  net.walkCutFamily d r

lemma FRLPDemand.disaggCutFamily_def {V : Type*} {net : Network V} (q : FRLPDemand net)
    (d : ℝ) (r : net.graph.Walk q.origin q.dest) :
    q.disaggCutFamily d r = net.walkCutFamily d r :=
  rfl

@[simp, grind =]
lemma FRLPDemand.mem_disaggCutFamily_iff {V : Type*} {net : Network V} {q : FRLPDemand net}
    {d : ℝ} {r : net.graph.Walk q.origin q.dest} {S : Finset V} :
    S ∈ q.disaggCutFamily d r ↔ S ∈ net.walkCutFamily d r :=
  Iff.rfl

/-- Aggregated node-cut family `C^{\mathrm{agg}}_q` for demand `q`. -/
noncomputable def FRLPDemand.aggCutFamily {V : Type*} {net : Network V}
    (q : FRLPDemand net) (d : ℝ) : Finset (Finset V) :=
  aggCutFamilyOf q.paths (q.disaggCutFamily d)

lemma FRLPDemand.aggCutFamily_def {V : Type*} {net : Network V} (q : FRLPDemand net)
    (d : ℝ) : q.aggCutFamily d = aggCutFamilyOf q.paths (q.disaggCutFamily d) :=
  rfl

@[simp, grind =]
lemma FRLPDemand.mem_aggCutFamily_iff {V : Type*} {net : Network V} {q : FRLPDemand net}
    {d : ℝ} {S : Finset V} :
    S ∈ q.aggCutFamily d ↔ S ∈ aggCutFamilyOf q.paths (q.disaggCutFamily d) :=
  Iff.rfl

/-- Demand `q` is served by stations `S` under symmetric routing iff some allowable route in
`q.paths` is repeatedly traversable. -/
def FRLPDemand.IsServed {V : Type*} {net : Network V} (q : FRLPDemand net) (d : ℝ)
    (S : Set V) : Prop :=
  ∃ r ∈ q.paths, net.IsWalkTraversable d S r

lemma FRLPDemand.isServed_def {V : Type*} {net : Network V} (q : FRLPDemand net) (d : ℝ)
    (S : Set V) : q.IsServed d S = (∃ r ∈ q.paths, net.IsWalkTraversable d S r) :=
  rfl

@[simp, grind =]
lemma FRLPDemand.isServed_iff {V : Type*} {net : Network V} {q : FRLPDemand net} {d : ℝ}
    {S : Set V} : q.IsServed d S ↔ ∃ r ∈ q.paths, net.IsWalkTraversable d S r :=
  Iff.rfl

/-- A demand in the cyclic FRLP with nonnegative flow volume and a nonempty finite set of closed
directed walks from `origin` to `origin` that visit `dest`. -/
structure CyclicDemand {V : Type*} (dnet : DigraphNetwork V) where
  /-- Origin vertex `o_q`. -/
  origin : V
  /-- Destination vertex `d_q`. -/
  dest : V
  /-- Flow volume `f_q ≥ 0`. -/
  flow : ℝ
  /-- Flow volumes are nonnegative. -/
  flow_nonneg : 0 ≤ flow
  /-- Allowable cyclic round-trip walks `R_q` from `origin` to `origin`. -/
  cycles : Finset (ArrowWalk dnet.digraph.AdjHom origin origin)
  /-- Each demand has at least one allowable cycle (`R_q ≠ ∅`). -/
  cycles_nonempty : cycles.Nonempty
  /-- Every cycle in `R_q` visits the destination `dest`. -/
  dest_mem_cycles : ∀ c ∈ cycles, dest ∈ c.vertices

/-- Disaggregated node-cut family `C^{\mathrm{disagg}}_{q c}` of cycle `c`. -/
noncomputable def CyclicDemand.disaggCutFamily {V : Type*} {dnet : DigraphNetwork V}
    (q : CyclicDemand dnet) (d : ℝ) (c : ArrowWalk dnet.digraph.AdjHom q.origin q.origin) :
    Finset (Finset V) :=
  dnet.cycleCutFamily d c

lemma CyclicDemand.disaggCutFamily_def {V : Type*} {dnet : DigraphNetwork V}
    (q : CyclicDemand dnet) (d : ℝ) (c : ArrowWalk dnet.digraph.AdjHom q.origin q.origin) :
    q.disaggCutFamily d c = dnet.cycleCutFamily d c :=
  rfl

@[simp, grind =]
lemma CyclicDemand.mem_disaggCutFamily_iff {V : Type*} {dnet : DigraphNetwork V}
    {q : CyclicDemand dnet} {d : ℝ} {c : ArrowWalk dnet.digraph.AdjHom q.origin q.origin}
    {S : Finset V} :
    S ∈ q.disaggCutFamily d c ↔ S ∈ dnet.cycleCutFamily d c :=
  Iff.rfl

/-- Aggregated node-cut family `C^{\mathrm{agg}}_q` for cyclic demand `q`. -/
noncomputable def CyclicDemand.aggCutFamily {V : Type*} {dnet : DigraphNetwork V}
    (q : CyclicDemand dnet) (d : ℝ) : Finset (Finset V) :=
  aggCutFamilyOf q.cycles (q.disaggCutFamily d)

lemma CyclicDemand.aggCutFamily_def {V : Type*} {dnet : DigraphNetwork V}
    (q : CyclicDemand dnet) (d : ℝ) :
    q.aggCutFamily d = aggCutFamilyOf q.cycles (q.disaggCutFamily d) :=
  rfl

@[simp, grind =]
lemma CyclicDemand.mem_aggCutFamily_iff {V : Type*} {dnet : DigraphNetwork V}
    {q : CyclicDemand dnet} {d : ℝ} {S : Finset V} :
    S ∈ q.aggCutFamily d ↔ S ∈ aggCutFamilyOf q.cycles (q.disaggCutFamily d) :=
  Iff.rfl

/-- Cyclic demand `q` is served by stations `S` iff some cycle in `q.cycles` is repeatedly
traversable. -/
def CyclicDemand.IsServed {V : Type*} {dnet : DigraphNetwork V} (q : CyclicDemand dnet)
    (d : ℝ) (S : Set V) : Prop :=
  ∃ c ∈ q.cycles, dnet.IsCycleTraversable d S c

lemma CyclicDemand.isServed_def {V : Type*} {dnet : DigraphNetwork V} (q : CyclicDemand dnet)
    (d : ℝ) (S : Set V) : q.IsServed d S = (∃ c ∈ q.cycles, dnet.IsCycleTraversable d S c) :=
  rfl

@[simp, grind =]
lemma CyclicDemand.isServed_iff {V : Type*} {dnet : DigraphNetwork V} {q : CyclicDemand dnet}
    {d : ℝ} {S : Set V} : q.IsServed d S ↔ ∃ c ∈ q.cycles, dnet.IsCycleTraversable d S c :=
  Iff.rfl

/-- An instance of the deviation (original) Flow Refueling Location Problem. -/
structure FRLPInstance (V Q : Type*) where
  /-- Undirected transportation network `G = (N, A)`. -/
  net : Network V
  /-- Vehicle travel range `d ≥ 0`. -/
  travelRange : ℝ
  /-- Travel range is nonnegative. -/
  travelRange_nonneg : 0 ≤ travelRange
  /-- Every edge in the network has length at most `travelRange`. -/
  adj_edgeLen_le : ∀ {u v : V}, net.graph.Adj u v → net.edgeLen u v ≤ travelRange
  /-- Family of OD demands indexed by `Q`. -/
  demand : Q → FRLPDemand net
  /-- Polytope LP relaxation `\bar{X} ⊆ [0, 1]^{|N|}` of station placements. -/
  lpFeasible : Set (V → ℝ)
  /-- `\bar{X}` is a convex polytope. -/
  lpFeasible_polytope : Convex.IsPolytope lpFeasible
  /-- `\bar{X}` lies within `[0, 1]^V`. -/
  lpFeasible_subset_unitBox : lpFeasible ⊆ unitBox V

/-- Binary feasible charging-station placement set `X = \bar{X} ∩ {0, 1}^{|N|}`. -/
def FRLPInstance.feasiblePlacements {V Q : Type*} (inst : FRLPInstance V Q) : Set (V → ℝ) :=
  inst.lpFeasible ∩ binaryCube V

lemma FRLPInstance.feasiblePlacements_def {V Q : Type*} (inst : FRLPInstance V Q) :
    inst.feasiblePlacements = inst.lpFeasible ∩ binaryCube V :=
  rfl

@[simp, grind =]
lemma FRLPInstance.mem_feasiblePlacements_iff {V Q : Type*} {inst : FRLPInstance V Q}
    {x : V → ℝ} : x ∈ inst.feasiblePlacements ↔ x ∈ inst.lpFeasible ∧ x ∈ binaryCube V :=
  Iff.rfl

/-- An instance of the cyclic Flow Refueling Location Problem. -/
structure CyclicFRLPInstance (V Q : Type*) where
  /-- Directed transportation network `G = (N, A)`. -/
  dnet : DigraphNetwork V
  /-- Vehicle travel range `d ≥ 0`. -/
  travelRange : ℝ
  /-- Travel range is nonnegative. -/
  travelRange_nonneg : 0 ≤ travelRange
  /-- Family of cyclic demands indexed by `Q`. -/
  demand : Q → CyclicDemand dnet
  /-- Polytope LP relaxation `\bar{X} ⊆ [0, 1]^{|N|}` of station placements. -/
  lpFeasible : Set (V → ℝ)
  /-- `\bar{X}` is a convex polytope. -/
  lpFeasible_polytope : Convex.IsPolytope lpFeasible
  /-- `\bar{X}` lies within `[0, 1]^V`. -/
  lpFeasible_subset_unitBox : lpFeasible ⊆ unitBox V

/-- Binary feasible charging-station placement set `X = \bar{X} ∩ {0, 1}^{|N|}` for cyclic
FRLP. -/
def CyclicFRLPInstance.feasiblePlacements {V Q : Type*} (cinst : CyclicFRLPInstance V Q) :
    Set (V → ℝ) :=
  cinst.lpFeasible ∩ binaryCube V

lemma CyclicFRLPInstance.feasiblePlacements_def {V Q : Type*} (cinst : CyclicFRLPInstance V Q) :
    cinst.feasiblePlacements = cinst.lpFeasible ∩ binaryCube V :=
  rfl

@[simp, grind =]
lemma CyclicFRLPInstance.mem_feasiblePlacements_iff {V Q : Type*}
    {cinst : CyclicFRLPInstance V Q} {x : V → ℝ} :
    x ∈ cinst.feasiblePlacements ↔ x ∈ cinst.lpFeasible ∧ x ∈ binaryCube V :=
  Iff.rfl

/-- Convert an original `FRLPDemand` into a symmetric `CyclicDemand` via round-trip walks. -/
noncomputable def FRLPDemand.toCyclicDemand {V : Type*} {net : Network V}
    (q : FRLPDemand net) : CyclicDemand net.toDigraphNetwork where
  origin := q.origin
  dest := q.dest
  flow := q.flow
  flow_nonneg := q.flow_nonneg
  cycles := by
    classical
    exact q.paths.image net.roundTripArrowWalk
  cycles_nonempty := by
    classical
    exact q.paths_nonempty.image net.roundTripArrowWalk
  dest_mem_cycles := by
    classical
    intro c hc
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hc
    rw [Network.roundTripArrowWalk_vertices, SimpleGraph.Walk.support_append]
    exact List.mem_append.mpr (Or.inl w.end_mem_support)

@[simp]
lemma FRLPDemand.toCyclicDemand_origin {V : Type*} {net : Network V} (q : FRLPDemand net) :
    q.toCyclicDemand.origin = q.origin :=
  rfl

@[simp]
lemma FRLPDemand.toCyclicDemand_dest {V : Type*} {net : Network V} (q : FRLPDemand net) :
    q.toCyclicDemand.dest = q.dest :=
  rfl

@[simp]
lemma FRLPDemand.toCyclicDemand_flow {V : Type*} {net : Network V} (q : FRLPDemand net) :
    q.toCyclicDemand.flow = q.flow :=
  rfl

@[simp]
lemma FRLPDemand.mem_toCyclicDemand_cycles {V : Type*} {net : Network V} {q : FRLPDemand net}
    {c : ArrowWalk net.toDigraphNetwork.digraph.AdjHom q.origin q.origin} :
    c ∈ q.toCyclicDemand.cycles ↔ ∃ r ∈ q.paths, net.roundTripArrowWalk r = c := by
  classical
  change c ∈ q.paths.image net.roundTripArrowWalk ↔ _
  simp [Finset.mem_image]

@[simp]
lemma FRLPDemand.cycles_toCyclicDemand {V : Type*} {net : Network V} (q : FRLPDemand net)
    [DecidableEq (ArrowWalk net.toDigraphNetwork.digraph.AdjHom q.origin q.origin)] :
    q.toCyclicDemand.cycles = q.paths.image net.roundTripArrowWalk := by
  classical
  dsimp only [FRLPDemand.toCyclicDemand]
  ext c
  simp [Finset.mem_image]

theorem FRLPDemand.toCyclicDemand_isServed_iff {V : Type*} {net : Network V} {q : FRLPDemand net}
    {d : ℝ} {S : Set V} :
    q.toCyclicDemand.IsServed d S ↔ q.IsServed d S := by
  rw [CyclicDemand.isServed_iff, FRLPDemand.isServed_iff]
  constructor
  · rintro ⟨c, hc, htr⟩
    obtain ⟨r, hr, rfl⟩ := (FRLPDemand.mem_toCyclicDemand_cycles (q := q) (c := c)).mp hc
    exact ⟨r, hr, htr⟩
  · rintro ⟨r, hr, htr⟩
    exact ⟨net.roundTripArrowWalk r,
      (FRLPDemand.mem_toCyclicDemand_cycles (q := q)).mpr ⟨r, hr, rfl⟩, htr⟩

@[simp]
lemma FRLPDemand.toCyclicDemand_disaggCutFamily {V : Type*} {net : Network V}
    (q : FRLPDemand net) (d : ℝ) (r : net.graph.Walk q.origin q.dest) :
    q.toCyclicDemand.disaggCutFamily d (net.roundTripArrowWalk r) = q.disaggCutFamily d r :=
  rfl

/-- Aggregated node-cut families agree between an original demand and its symmetric cyclic
embedding. -/
@[simp]
theorem FRLPDemand.toCyclicDemand_aggCutFamily {V : Type*} {net : Network V}
    (q : FRLPDemand net) (d : ℝ) :
    q.toCyclicDemand.aggCutFamily d = q.aggCutFamily d := by
  classical
  ext S
  rw [CyclicDemand.mem_aggCutFamily_iff, mem_aggCutFamilyOf_iff,
    FRLPDemand.mem_aggCutFamily_iff, mem_aggCutFamilyOf_iff]
  constructor
  · rintro ⟨f, hf, hS⟩
    refine ⟨fun r hr ↦ f (net.roundTripArrowWalk r)
        ((FRLPDemand.mem_toCyclicDemand_cycles (q := q)).mpr ⟨r, hr, rfl⟩),
      fun r hr ↦ hf (net.roundTripArrowWalk r)
        ((FRLPDemand.mem_toCyclicDemand_cycles (q := q)).mpr ⟨r, hr, rfl⟩), fun v ↦ ?_⟩
    rw [hS v]
    constructor
    · rintro ⟨c, hc, hv⟩
      obtain ⟨r, hr, rfl⟩ := (FRLPDemand.mem_toCyclicDemand_cycles (q := q) (c := c)).mp hc
      exact ⟨r, hr, hv⟩
    · rintro ⟨r, hr, hv⟩
      exact ⟨net.roundTripArrowWalk r,
        (FRLPDemand.mem_toCyclicDemand_cycles (q := q)).mpr ⟨r, hr, rfl⟩, hv⟩
  · rintro ⟨f, hf, hS⟩
    have hpre : ∀ c : ArrowWalk net.toDigraphNetwork.digraph.AdjHom q.origin q.origin,
        c ∈ q.toCyclicDemand.cycles → ∃ r ∈ q.paths, net.roundTripArrowWalk r = c :=
      fun c hc ↦ (FRLPDemand.mem_toCyclicDemand_cycles (q := q) (c := c)).mp hc
    refine ⟨fun c hc ↦ f (hpre c hc).choose (hpre c hc).choose_spec.1,
      fun c hc ↦ ?_, fun v ↦ ?_⟩
    · have hspec := (hpre c hc).choose_spec
      have hcut_eq : net.toDigraphNetwork.cycleCutFamily d
          (net.roundTripArrowWalk (hpre c hc).choose) =
          net.toDigraphNetwork.cycleCutFamily d c :=
        congrArg (net.toDigraphNetwork.cycleCutFamily d) hspec.2
      exact (show f (hpre c hc).choose hspec.1 ∈
          net.toDigraphNetwork.cycleCutFamily d c from hcut_eq ▸ hf _ hspec.1)
    · rw [hS v]
      constructor
      · rintro ⟨r, hr, hv⟩
        have hc : net.roundTripArrowWalk r ∈ q.toCyclicDemand.cycles :=
          (FRLPDemand.mem_toCyclicDemand_cycles (q := q)).mpr ⟨r, hr, rfl⟩
        have hch : (hpre (net.roundTripArrowWalk r) hc).choose = r :=
          net.roundTripArrowWalk_injective (hpre (net.roundTripArrowWalk r) hc).choose_spec.2
        refine ⟨net.roundTripArrowWalk r, hc, ?_⟩
        simpa [hch] using hv
      · rintro ⟨c, hc, hv⟩
        exact ⟨(hpre c hc).choose, (hpre c hc).choose_spec.1, hv⟩

/-- Every original `FRLPInstance` embeds into `CyclicFRLPInstance` via symmetric round-trip
cycles. -/
noncomputable def FRLPInstance.toCyclicFRLPInstance {V Q : Type*} (inst : FRLPInstance V Q) :
    CyclicFRLPInstance V Q where
  dnet := inst.net.toDigraphNetwork
  travelRange := inst.travelRange
  travelRange_nonneg := inst.travelRange_nonneg
  demand := fun q ↦ (inst.demand q).toCyclicDemand
  lpFeasible := inst.lpFeasible
  lpFeasible_polytope := inst.lpFeasible_polytope
  lpFeasible_subset_unitBox := inst.lpFeasible_subset_unitBox

@[simp]
lemma FRLPInstance.toCyclicFRLPInstance_dnet {V Q : Type*} (inst : FRLPInstance V Q) :
    inst.toCyclicFRLPInstance.dnet = inst.net.toDigraphNetwork :=
  rfl

@[simp]
lemma FRLPInstance.toCyclicFRLPInstance_travelRange {V Q : Type*} (inst : FRLPInstance V Q) :
    inst.toCyclicFRLPInstance.travelRange = inst.travelRange :=
  rfl

@[simp]
lemma FRLPInstance.toCyclicFRLPInstance_demand {V Q : Type*} (inst : FRLPInstance V Q) (q : Q) :
    inst.toCyclicFRLPInstance.demand q = (inst.demand q).toCyclicDemand :=
  rfl

@[simp]
lemma FRLPInstance.toCyclicFRLPInstance_lpFeasible {V Q : Type*} (inst : FRLPInstance V Q) :
    inst.toCyclicFRLPInstance.lpFeasible = inst.lpFeasible :=
  rfl

@[simp]
lemma FRLPInstance.toCyclicFRLPInstance_feasiblePlacements {V Q : Type*}
    (inst : FRLPInstance V Q) :
    inst.toCyclicFRLPInstance.feasiblePlacements = inst.feasiblePlacements :=
  rfl

end Instances

/-! ### Value functions and optimization formulations -/

section ValueFunctions

/-- LP feasible vector set in `[0, 1]^{walks}` for the disaggregated demand value function. -/
def disaggLPSet {V α : Type*} (walks : Finset α) (cuts : α → Finset (Finset V))
    (x : V → ℝ) : Set (α → ℝ) :=
  {z | (∀ r ∈ walks, 0 ≤ z r ∧ z r ≤ 1) ∧
    (∑ r ∈ walks, z r ≤ 1) ∧
    (∀ r ∈ walks, ∀ S ∈ cuts r, z r ≤ ∑ j ∈ S, x j)}

lemma disaggLPSet_def {V α : Type*} (walks : Finset α) (cuts : α → Finset (Finset V))
    (x : V → ℝ) :
    disaggLPSet walks cuts x =
      {z | (∀ r ∈ walks, 0 ≤ z r ∧ z r ≤ 1) ∧
        (∑ r ∈ walks, z r ≤ 1) ∧
        (∀ r ∈ walks, ∀ S ∈ cuts r, z r ≤ ∑ j ∈ S, x j)} :=
  rfl

@[simp, grind =]
lemma mem_disaggLPSet_iff {V α : Type*} {walks : Finset α} {cuts : α → Finset (Finset V)}
    {x : V → ℝ} {z : α → ℝ} :
    z ∈ disaggLPSet walks cuts x ↔
      (∀ r ∈ walks, 0 ≤ z r ∧ z r ≤ 1) ∧
      (∑ r ∈ walks, z r ≤ 1) ∧
      (∀ r ∈ walks, ∀ S ∈ cuts r, z r ≤ ∑ j ∈ S, x j) :=
  Iff.rfl

/-- Disaggregated LP value function `v^{\mathrm{disagg}}(x)` for a demand. -/
noncomputable def disaggVal {V α : Type*} (walks : Finset α) (cuts : α → Finset (Finset V))
    (flow : ℝ) (x : V → ℝ) : ℝ :=
  sSup ((fun z : α → ℝ ↦ ∑ r ∈ walks, flow * z r) '' disaggLPSet walks cuts x)

lemma disaggVal_def {V α : Type*} (walks : Finset α) (cuts : α → Finset (Finset V))
    (flow : ℝ) (x : V → ℝ) :
    disaggVal walks cuts flow x =
      sSup ((fun z : α → ℝ ↦ ∑ r ∈ walks, flow * z r) '' disaggLPSet walks cuts x) :=
  rfl

/-- LP feasible scalar set in `[0, 1]` for the aggregated demand value function. -/
def aggLPSet {V : Type*} (aggCuts : Finset (Finset V)) (x : V → ℝ) : Set ℝ :=
  {y | 0 ≤ y ∧ y ≤ 1 ∧ ∀ S ∈ aggCuts, y ≤ ∑ j ∈ S, x j}

lemma aggLPSet_def {V : Type*} (aggCuts : Finset (Finset V)) (x : V → ℝ) :
    aggLPSet aggCuts x = {y | 0 ≤ y ∧ y ≤ 1 ∧ ∀ S ∈ aggCuts, y ≤ ∑ j ∈ S, x j} :=
  rfl

@[simp, grind =]
lemma mem_aggLPSet_iff {V : Type*} {aggCuts : Finset (Finset V)} {x : V → ℝ} {y : ℝ} :
    y ∈ aggLPSet aggCuts x ↔ 0 ≤ y ∧ y ≤ 1 ∧ ∀ S ∈ aggCuts, y ≤ ∑ j ∈ S, x j :=
  Iff.rfl

/-- Aggregated LP value function `v^{\mathrm{agg}}(x)` for a demand. -/
noncomputable def aggVal {V : Type*} (aggCuts : Finset (Finset V)) (flow : ℝ)
    (x : V → ℝ) : ℝ :=
  sSup ((fun y : ℝ ↦ flow * y) '' aggLPSet aggCuts x)

lemma aggVal_def {V : Type*} (aggCuts : Finset (Finset V)) (flow : ℝ) (x : V → ℝ) :
    aggVal aggCuts flow x = sSup ((fun y : ℝ ↦ flow * y) '' aggLPSet aggCuts x) :=
  rfl

/-- Family `K` of concave functions on `[0, 1]^V` agreeing with `v₀` on `{0, 1}^V`. -/
def KSet {V : Type*} (v₀ : (V → ℝ) → ℝ) : Set ((V → ℝ) → ℝ) :=
  {v | ConcaveOn ℝ (unitBox V) v ∧ ∀ x ∈ binaryCube V, v x = v₀ x}

lemma KSet_def {V : Type*} (v₀ : (V → ℝ) → ℝ) :
    KSet v₀ = {v | ConcaveOn ℝ (unitBox V) v ∧ ∀ x ∈ binaryCube V, v x = v₀ x} :=
  rfl

@[simp, grind =]
lemma mem_KSet_iff {V : Type*} {v₀ v : (V → ℝ) → ℝ} :
    v ∈ KSet v₀ ↔ ConcaveOn ℝ (unitBox V) v ∧ ∀ x ∈ binaryCube V, v x = v₀ x :=
  Iff.rfl

/-- Tightest concave extension `v^{\mathrm{tight}}(x) = \inf_{v \in K} v(x)`. -/
noncomputable def tightV {V : Type*} (v₀ : (V → ℝ) → ℝ) (x : V → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ KSet v₀, v x = r}

lemma tightV_def {V : Type*} (v₀ : (V → ℝ) → ℝ) (x : V → ℝ) :
    tightV v₀ x = sInf {r : ℝ | ∃ v ∈ KSet v₀, v x = r} :=
  rfl

/-- Disaggregated demand value function `v^{\mathrm{disagg}}_q(x)` of an original FRLP
instance. -/
noncomputable def FRLPInstance.disaggV {V Q : Type*} (inst : FRLPInstance V Q) (q : Q)
    (x : V → ℝ) : ℝ :=
  disaggVal (inst.demand q).paths ((inst.demand q).disaggCutFamily inst.travelRange)
    (inst.demand q).flow x

lemma FRLPInstance.disaggV_def {V Q : Type*} (inst : FRLPInstance V Q) (q : Q) (x : V → ℝ) :
    inst.disaggV q x =
      disaggVal (inst.demand q).paths ((inst.demand q).disaggCutFamily inst.travelRange)
        (inst.demand q).flow x :=
  rfl

/-- Aggregated demand value function `v^{\mathrm{agg}}_q(x)` of an original FRLP instance. -/
noncomputable def FRLPInstance.aggV {V Q : Type*} (inst : FRLPInstance V Q) (q : Q)
    (x : V → ℝ) : ℝ :=
  aggVal ((inst.demand q).aggCutFamily inst.travelRange) (inst.demand q).flow x

lemma FRLPInstance.aggV_def {V Q : Type*} (inst : FRLPInstance V Q) (q : Q) (x : V → ℝ) :
    inst.aggV q x =
      aggVal ((inst.demand q).aggCutFamily inst.travelRange) (inst.demand q).flow x :=
  rfl

/-- Tightest concave extension `v^{\mathrm{tight}}_q(x)` of an original FRLP instance. -/
noncomputable def FRLPInstance.tightV {V Q : Type*} (inst : FRLPInstance V Q) (q : Q)
    (x : V → ℝ) : ℝ :=
  arxiv_2409_04554.tightV (inst.aggV q) x

lemma FRLPInstance.tightV_def {V Q : Type*} (inst : FRLPInstance V Q) (q : Q) (x : V → ℝ) :
    inst.tightV q x = arxiv_2409_04554.tightV (inst.aggV q) x :=
  rfl

/-- Disaggregated demand value function `v^{\mathrm{disagg}}_q(x)` of a cyclic FRLP
instance. -/
noncomputable def CyclicFRLPInstance.disaggV {V Q : Type*} (cinst : CyclicFRLPInstance V Q)
    (q : Q) (x : V → ℝ) : ℝ :=
  disaggVal (cinst.demand q).cycles ((cinst.demand q).disaggCutFamily cinst.travelRange)
    (cinst.demand q).flow x

lemma CyclicFRLPInstance.disaggV_def {V Q : Type*} (cinst : CyclicFRLPInstance V Q) (q : Q)
    (x : V → ℝ) :
    cinst.disaggV q x =
      disaggVal (cinst.demand q).cycles ((cinst.demand q).disaggCutFamily cinst.travelRange)
        (cinst.demand q).flow x :=
  rfl

/-- Aggregated demand value function `v^{\mathrm{agg}}_q(x)` of a cyclic FRLP instance. -/
noncomputable def CyclicFRLPInstance.aggV {V Q : Type*} (cinst : CyclicFRLPInstance V Q)
    (q : Q) (x : V → ℝ) : ℝ :=
  aggVal ((cinst.demand q).aggCutFamily cinst.travelRange) (cinst.demand q).flow x

lemma CyclicFRLPInstance.aggV_def {V Q : Type*} (cinst : CyclicFRLPInstance V Q) (q : Q)
    (x : V → ℝ) :
    cinst.aggV q x =
      aggVal ((cinst.demand q).aggCutFamily cinst.travelRange) (cinst.demand q).flow x :=
  rfl

/-- Tightest concave extension `v^{\mathrm{tight}}_q(x)` of a cyclic FRLP instance. -/
noncomputable def CyclicFRLPInstance.tightV {V Q : Type*} (cinst : CyclicFRLPInstance V Q)
    (q : Q) (x : V → ℝ) : ℝ :=
  arxiv_2409_04554.tightV (cinst.aggV q) x

lemma CyclicFRLPInstance.tightV_def {V Q : Type*} (cinst : CyclicFRLPInstance V Q) (q : Q)
    (x : V → ℝ) :
    cinst.tightV q x = arxiv_2409_04554.tightV (cinst.aggV q) x :=
  rfl

@[simp]
lemma FRLPInstance.toCyclicFRLPInstance_aggV {V Q : Type*} (inst : FRLPInstance V Q)
    (q : Q) (x : V → ℝ) :
    inst.toCyclicFRLPInstance.aggV q x = inst.aggV q x := by
  rw [CyclicFRLPInstance.aggV_def, FRLPInstance.aggV_def]
  dsimp only [FRLPInstance.toCyclicFRLPInstance]
  rw [FRLPDemand.toCyclicDemand_aggCutFamily, FRLPDemand.toCyclicDemand_flow]

@[simp]
lemma FRLPInstance.toCyclicFRLPInstance_tightV {V Q : Type*} (inst : FRLPInstance V Q)
    (q : Q) (x : V → ℝ) :
    inst.toCyclicFRLPInstance.tightV q x = inst.tightV q x := by
  rw [CyclicFRLPInstance.tightV_def, FRLPInstance.tightV_def,
    show inst.toCyclicFRLPInstance.aggV q = inst.aggV q from
      funext fun y ↦ inst.toCyclicFRLPInstance_aggV q y]

@[simp]
theorem FRLPInstance.toCyclicFRLPInstance_disaggV {V Q : Type*} (inst : FRLPInstance V Q)
    (q : Q) (x : V → ℝ) :
    inst.toCyclicFRLPInstance.disaggV q x = inst.disaggV q x := by
  classical
  rw [CyclicFRLPInstance.disaggV_def, FRLPInstance.disaggV_def, disaggVal_def, disaggVal_def]
  dsimp only [FRLPInstance.toCyclicFRLPInstance]
  rw [FRLPDemand.toCyclicDemand_flow]
  congr 1
  ext val
  simp only [Set.mem_image]
  have hbij : ∀ f : ArrowWalk inst.net.toDigraphNetwork.digraph.AdjHom
      (inst.demand q).origin (inst.demand q).origin → ℝ,
      ∑ r ∈ (inst.demand q).paths, f (inst.net.roundTripArrowWalk r) =
        ∑ c ∈ (inst.demand q).toCyclicDemand.cycles, f c := by
    intro f
    refine Finset.sum_bij (fun r _ ↦ inst.net.roundTripArrowWalk r) ?_ ?_ ?_ ?_
    · intro r hr
      exact (FRLPDemand.mem_toCyclicDemand_cycles (q := inst.demand q)).mpr ⟨r, hr, rfl⟩
    · intro r₁ _ r₂ _ h
      exact inst.net.roundTripArrowWalk_injective h
    · intro c hc
      obtain ⟨r, hr, hrc⟩ :=
        (FRLPDemand.mem_toCyclicDemand_cycles (q := inst.demand q) (c := c)).mp hc
      exact ⟨r, hr, hrc⟩
    · intro _ _; rfl
  constructor
  · rintro ⟨z, ⟨hz01, hsum, hcut⟩, rfl⟩
    let w : inst.net.graph.Walk (inst.demand q).origin (inst.demand q).dest → ℝ :=
      fun r ↦ z (inst.net.roundTripArrowWalk r)
    refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro r hr
      exact hz01 _ ((FRLPDemand.mem_toCyclicDemand_cycles (q := inst.demand q)).mpr ⟨r, hr, rfl⟩)
    · rw [show ∑ r ∈ (inst.demand q).paths, w r =
          ∑ c ∈ (inst.demand q).toCyclicDemand.cycles, z c from hbij z]
      exact hsum
    · intro r hr S hS
      exact hcut (inst.net.roundTripArrowWalk r)
        ((FRLPDemand.mem_toCyclicDemand_cycles (q := inst.demand q)).mpr ⟨r, hr, rfl⟩) S hS
    · exact hbij (fun c ↦ (inst.demand q).flow * z c)
  · rintro ⟨w, ⟨hw01, hsum, hcut⟩, rfl⟩
    have hpre : ∀ c : ArrowWalk inst.net.toDigraphNetwork.digraph.AdjHom
        (inst.demand q).toCyclicDemand.origin (inst.demand q).toCyclicDemand.origin,
        c ∈ (inst.demand q).toCyclicDemand.cycles →
        ∃ r ∈ (inst.demand q).paths, inst.net.roundTripArrowWalk r = c :=
      fun c hc ↦ (FRLPDemand.mem_toCyclicDemand_cycles (q := inst.demand q) (c := c)).mp hc
    let z : ArrowWalk inst.net.toDigraphNetwork.digraph.AdjHom
        (inst.demand q).toCyclicDemand.origin (inst.demand q).toCyclicDemand.origin → ℝ :=
      fun c ↦ if hc : c ∈ (inst.demand q).toCyclicDemand.cycles then
        w (hpre c hc).choose else 0
    refine ⟨z, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro c hc
      simp only [z, hc, ↓reduceDIte]
      exact hw01 _ (hpre c hc).choose_spec.1
    · rw [← hbij z]
      have hsum_eq : ∑ r ∈ (inst.demand q).paths, z (inst.net.roundTripArrowWalk r) =
          ∑ r ∈ (inst.demand q).paths, w r := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hmem : inst.net.roundTripArrowWalk r ∈ (inst.demand q).toCyclicDemand.cycles :=
          (FRLPDemand.mem_toCyclicDemand_cycles (q := inst.demand q)).mpr ⟨r, hr, rfl⟩
        dsimp only [z]
        split_ifs with hc'
        · exact congrArg w (inst.net.roundTripArrowWalk_injective (hpre _ hc').choose_spec.2)
        · exact absurd hmem hc'
      exact hsum_eq.symm ▸ hsum
    · intro c hc S hS
      simp only [z, hc, ↓reduceDIte]
      have hspec := (hpre c hc).choose_spec
      have hcut_eq : inst.net.toDigraphNetwork.cycleCutFamily inst.travelRange
          (inst.net.roundTripArrowWalk (hpre c hc).choose) =
          inst.net.toDigraphNetwork.cycleCutFamily inst.travelRange c :=
        congrArg (inst.net.toDigraphNetwork.cycleCutFamily inst.travelRange) hspec.2
      have hS' : S ∈ inst.net.toDigraphNetwork.cycleCutFamily inst.travelRange
          (inst.net.roundTripArrowWalk (hpre c hc).choose) :=
        hcut_eq.symm ▸ (hS : S ∈ inst.net.toDigraphNetwork.cycleCutFamily inst.travelRange c)
      exact hcut _ hspec.1 S hS'
    · rw [← hbij (fun c ↦ (inst.demand q).flow * z c)]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hmem : inst.net.roundTripArrowWalk r ∈ (inst.demand q).toCyclicDemand.cycles :=
        (FRLPDemand.mem_toCyclicDemand_cycles (q := inst.demand q)).mpr ⟨r, hr, rfl⟩
      dsimp only [z]
      split_ifs with hc'
      · exact congrArg ((inst.demand q).flow * w ·)
          (inst.net.roundTripArrowWalk_injective (hpre _ hc').choose_spec.2)
      · exact absurd hmem hc'

section MIPFeasibility
variable {V Q : Type*}

/-- Feasibility for the disaggregated mixed-integer program on `FRLPInstance`. -/
def FRLPInstance.IsDisaggIPFeasible (inst : FRLPInstance V Q) (x : V → ℝ)
    (z : ∀ q : Q, (inst.demand q).paths → ℝ) : Prop :=
  x ∈ inst.feasiblePlacements ∧
    (∀ q r, z q r = 0 ∨ z q r = 1) ∧
    (∀ q, ∑ r : (inst.demand q).paths, z q r ≤ 1) ∧
    (∀ q (r : (inst.demand q).paths),
      ∀ S ∈ (inst.demand q).disaggCutFamily inst.travelRange r.1, z q r ≤ ∑ j ∈ S, x j)

lemma FRLPInstance.isDisaggIPFeasible_def (inst : FRLPInstance V Q) (x : V → ℝ)
    (z : ∀ q : Q, (inst.demand q).paths → ℝ) :
    inst.IsDisaggIPFeasible x z =
      (x ∈ inst.feasiblePlacements ∧
        (∀ q r, z q r = 0 ∨ z q r = 1) ∧
        (∀ q, ∑ r : (inst.demand q).paths, z q r ≤ 1) ∧
        (∀ q (r : (inst.demand q).paths),
          ∀ S ∈ (inst.demand q).disaggCutFamily inst.travelRange r.1, z q r ≤ ∑ j ∈ S, x j)) :=
  rfl

@[simp, grind =]
lemma FRLPInstance.isDisaggIPFeasible_iff {inst : FRLPInstance V Q} {x : V → ℝ}
    {z : ∀ q : Q, (inst.demand q).paths → ℝ} :
    inst.IsDisaggIPFeasible x z ↔
      x ∈ inst.feasiblePlacements ∧
        (∀ q r, z q r = 0 ∨ z q r = 1) ∧
        (∀ q, ∑ r : (inst.demand q).paths, z q r ≤ 1) ∧
        (∀ q (r : (inst.demand q).paths),
          ∀ S ∈ (inst.demand q).disaggCutFamily inst.travelRange r.1, z q r ≤ ∑ j ∈ S, x j) :=
  Iff.rfl

/-- Feasibility for the aggregated mixed-integer program on `FRLPInstance`. -/
def FRLPInstance.IsAggIPFeasible (inst : FRLPInstance V Q) (x : V → ℝ) (y : Q → ℝ) : Prop :=
  x ∈ inst.feasiblePlacements ∧
    (∀ q, y q = 0 ∨ y q = 1) ∧
    (∀ q, ∀ S ∈ (inst.demand q).aggCutFamily inst.travelRange, y q ≤ ∑ j ∈ S, x j)

lemma FRLPInstance.isAggIPFeasible_def (inst : FRLPInstance V Q) (x : V → ℝ) (y : Q → ℝ) :
    inst.IsAggIPFeasible x y =
      (x ∈ inst.feasiblePlacements ∧
        (∀ q, y q = 0 ∨ y q = 1) ∧
        (∀ q, ∀ S ∈ (inst.demand q).aggCutFamily inst.travelRange, y q ≤ ∑ j ∈ S, x j)) :=
  rfl

@[simp, grind =]
lemma FRLPInstance.isAggIPFeasible_iff {inst : FRLPInstance V Q} {x : V → ℝ} {y : Q → ℝ} :
    inst.IsAggIPFeasible x y ↔
      x ∈ inst.feasiblePlacements ∧
        (∀ q, y q = 0 ∨ y q = 1) ∧
        (∀ q, ∀ S ∈ (inst.demand q).aggCutFamily inst.travelRange, y q ≤ ∑ j ∈ S, x j) :=
  Iff.rfl

/-- Feasibility for the disaggregated mixed-integer program on `CyclicFRLPInstance`. -/
def CyclicFRLPInstance.IsDisaggIPFeasible (cinst : CyclicFRLPInstance V Q) (x : V → ℝ)
    (z : ∀ q : Q, (cinst.demand q).cycles → ℝ) : Prop :=
  x ∈ cinst.feasiblePlacements ∧
    (∀ q c, z q c = 0 ∨ z q c = 1) ∧
    (∀ q, ∑ c : (cinst.demand q).cycles, z q c ≤ 1) ∧
    (∀ q (c : (cinst.demand q).cycles),
      ∀ S ∈ (cinst.demand q).disaggCutFamily cinst.travelRange c.1, z q c ≤ ∑ j ∈ S, x j)

lemma CyclicFRLPInstance.isDisaggIPFeasible_def (cinst : CyclicFRLPInstance V Q) (x : V → ℝ)
    (z : ∀ q : Q, (cinst.demand q).cycles → ℝ) :
    cinst.IsDisaggIPFeasible x z =
      (x ∈ cinst.feasiblePlacements ∧
        (∀ q c, z q c = 0 ∨ z q c = 1) ∧
        (∀ q, ∑ c : (cinst.demand q).cycles, z q c ≤ 1) ∧
        (∀ q (c : (cinst.demand q).cycles),
          ∀ S ∈ (cinst.demand q).disaggCutFamily cinst.travelRange c.1, z q c ≤ ∑ j ∈ S, x j)) :=
  rfl

@[simp, grind =]
lemma CyclicFRLPInstance.isDisaggIPFeasible_iff {cinst : CyclicFRLPInstance V Q} {x : V → ℝ}
    {z : ∀ q : Q, (cinst.demand q).cycles → ℝ} :
    cinst.IsDisaggIPFeasible x z ↔
      x ∈ cinst.feasiblePlacements ∧
        (∀ q c, z q c = 0 ∨ z q c = 1) ∧
        (∀ q, ∑ c : (cinst.demand q).cycles, z q c ≤ 1) ∧
        (∀ q (c : (cinst.demand q).cycles),
          ∀ S ∈ (cinst.demand q).disaggCutFamily cinst.travelRange c.1, z q c ≤ ∑ j ∈ S, x j) :=
  Iff.rfl

/-- Feasibility for the aggregated mixed-integer program on `CyclicFRLPInstance`. -/
def CyclicFRLPInstance.IsAggIPFeasible (cinst : CyclicFRLPInstance V Q) (x : V → ℝ)
    (y : Q → ℝ) : Prop :=
  x ∈ cinst.feasiblePlacements ∧
    (∀ q, y q = 0 ∨ y q = 1) ∧
    (∀ q, ∀ S ∈ (cinst.demand q).aggCutFamily cinst.travelRange, y q ≤ ∑ j ∈ S, x j)

lemma CyclicFRLPInstance.isAggIPFeasible_def (cinst : CyclicFRLPInstance V Q) (x : V → ℝ)
    (y : Q → ℝ) :
    cinst.IsAggIPFeasible x y =
      (x ∈ cinst.feasiblePlacements ∧
        (∀ q, y q = 0 ∨ y q = 1) ∧
        (∀ q, ∀ S ∈ (cinst.demand q).aggCutFamily cinst.travelRange, y q ≤ ∑ j ∈ S, x j)) :=
  rfl

@[simp, grind =]
lemma CyclicFRLPInstance.isAggIPFeasible_iff {cinst : CyclicFRLPInstance V Q} {x : V → ℝ}
    {y : Q → ℝ} :
    cinst.IsAggIPFeasible x y ↔
      x ∈ cinst.feasiblePlacements ∧
        (∀ q, y q = 0 ∨ y q = 1) ∧
        (∀ q, ∀ S ∈ (cinst.demand q).aggCutFamily cinst.travelRange, y q ≤ ∑ j ∈ S, x j) :=
  Iff.rfl

/-- Feasibility for minimum-station all-demand covering in the original FRLP. -/
def FRLPInstance.IsAllCoverFeasible (inst : FRLPInstance V Q) (x : V → ℝ) : Prop :=
  x ∈ binaryCube V ∧
    ∀ q : Q, ∀ S ∈ (inst.demand q).aggCutFamily inst.travelRange, 1 ≤ ∑ j ∈ S, x j

lemma FRLPInstance.isAllCoverFeasible_def (inst : FRLPInstance V Q) (x : V → ℝ) :
    inst.IsAllCoverFeasible x =
      (x ∈ binaryCube V ∧
        ∀ q : Q, ∀ S ∈ (inst.demand q).aggCutFamily inst.travelRange, 1 ≤ ∑ j ∈ S, x j) :=
  rfl

@[simp, grind =]
lemma FRLPInstance.isAllCoverFeasible_iff {inst : FRLPInstance V Q} {x : V → ℝ} :
    inst.IsAllCoverFeasible x ↔
      x ∈ binaryCube V ∧
        ∀ q : Q, ∀ S ∈ (inst.demand q).aggCutFamily inst.travelRange, 1 ≤ ∑ j ∈ S, x j :=
  Iff.rfl

/-- Feasibility for minimum-station all-demand covering in the cyclic FRLP. -/
def CyclicFRLPInstance.IsAllCoverFeasible (cinst : CyclicFRLPInstance V Q) (x : V → ℝ) : Prop :=
  x ∈ binaryCube V ∧
    ∀ q : Q, ∀ S ∈ (cinst.demand q).aggCutFamily cinst.travelRange, 1 ≤ ∑ j ∈ S, x j

lemma CyclicFRLPInstance.isAllCoverFeasible_def (cinst : CyclicFRLPInstance V Q) (x : V → ℝ) :
    cinst.IsAllCoverFeasible x =
      (x ∈ binaryCube V ∧
        ∀ q : Q, ∀ S ∈ (cinst.demand q).aggCutFamily cinst.travelRange, 1 ≤ ∑ j ∈ S, x j) :=
  rfl

@[simp, grind =]
lemma CyclicFRLPInstance.isAllCoverFeasible_iff {cinst : CyclicFRLPInstance V Q} {x : V → ℝ} :
    cinst.IsAllCoverFeasible x ↔
      x ∈ binaryCube V ∧
        ∀ q : Q, ∀ S ∈ (cinst.demand q).aggCutFamily cinst.travelRange, 1 ≤ ∑ j ∈ S, x j :=
  Iff.rfl

/-- Minimum number of charging stations needed to serve all demands in the original FRLP. -/
noncomputable def FRLPInstance.minCoverOptVal [Fintype V] (inst : FRLPInstance V Q) : ℝ :=
  sInf ((fun x : V → ℝ ↦ ∑ j : V, x j) '' {x | inst.IsAllCoverFeasible x})

/-- Minimum number of charging stations needed to serve all demands in the cyclic FRLP. -/
noncomputable def CyclicFRLPInstance.minCoverOptVal [Fintype V]
    (cinst : CyclicFRLPInstance V Q) : ℝ :=
  sInf ((fun x : V → ℝ ↦ ∑ j : V, x j) '' {x | cinst.IsAllCoverFeasible x})

lemma FRLPInstance.minCoverOptVal_def [Fintype V] (inst : FRLPInstance V Q) :
    inst.minCoverOptVal =
      sInf ((fun x : V → ℝ ↦ ∑ j : V, x j) '' {x | inst.IsAllCoverFeasible x}) :=
  rfl

lemma CyclicFRLPInstance.minCoverOptVal_def [Fintype V] (cinst : CyclicFRLPInstance V Q) :
    cinst.minCoverOptVal =
      sInf ((fun x : V → ℝ ↦ ∑ j : V, x j) '' {x | cinst.IsAllCoverFeasible x}) :=
  rfl

end MIPFeasibility

section MIPObjectives
variable {V Q : Type*} [Fintype Q]

/-- Objective value of the disaggregated MIP formulation at `z` on `FRLPInstance`. -/
def FRLPInstance.disaggObj (inst : FRLPInstance V Q)
    (z : ∀ q : Q, (inst.demand q).paths → ℝ) : ℝ :=
  ∑ q : Q, ∑ r : (inst.demand q).paths, (inst.demand q).flow * z q r

lemma FRLPInstance.disaggObj_def (inst : FRLPInstance V Q)
    (z : ∀ q : Q, (inst.demand q).paths → ℝ) :
    inst.disaggObj z = ∑ q : Q, ∑ r : (inst.demand q).paths, (inst.demand q).flow * z q r :=
  rfl

/-- Objective value `∑ q, f_q * y_q` of the aggregated MIP formulation on `FRLPInstance`. -/
def FRLPInstance.aggObj (inst : FRLPInstance V Q) (y : Q → ℝ) : ℝ :=
  ∑ q : Q, (inst.demand q).flow * y q

lemma FRLPInstance.aggObj_def (inst : FRLPInstance V Q) (y : Q → ℝ) :
    inst.aggObj y = ∑ q : Q, (inst.demand q).flow * y q :=
  rfl

/-- Objective value of the cyclic disaggregated MIP formulation at `z` on `CyclicFRLPInstance`. -/
def CyclicFRLPInstance.disaggObj (cinst : CyclicFRLPInstance V Q)
    (z : ∀ q : Q, (cinst.demand q).cycles → ℝ) : ℝ :=
  ∑ q : Q, ∑ c : (cinst.demand q).cycles, (cinst.demand q).flow * z q c

lemma CyclicFRLPInstance.disaggObj_def (cinst : CyclicFRLPInstance V Q)
    (z : ∀ q : Q, (cinst.demand q).cycles → ℝ) :
    cinst.disaggObj z = ∑ q : Q, ∑ c : (cinst.demand q).cycles, (cinst.demand q).flow * z q c :=
  rfl

/-- Objective value `∑ q, f_q * y_q` of the cyclic aggregated MIP formulation on
`CyclicFRLPInstance`. -/
def CyclicFRLPInstance.aggObj (cinst : CyclicFRLPInstance V Q) (y : Q → ℝ) : ℝ :=
  ∑ q : Q, (cinst.demand q).flow * y q

lemma CyclicFRLPInstance.aggObj_def (cinst : CyclicFRLPInstance V Q) (y : Q → ℝ) :
    cinst.aggObj y = ∑ q : Q, (cinst.demand q).flow * y q :=
  rfl

/-- Optimal objective value of the disaggregated MIP formulation on `FRLPInstance`. -/
noncomputable def FRLPInstance.disaggIPOptVal (inst : FRLPInstance V Q) : ℝ :=
  sSup {r : ℝ | ∃ x z, inst.IsDisaggIPFeasible x z ∧ inst.disaggObj z = r}

/-- Optimal objective value of the aggregated MIP formulation on `FRLPInstance`. -/
noncomputable def FRLPInstance.aggIPOptVal (inst : FRLPInstance V Q) : ℝ :=
  sSup {r : ℝ | ∃ x y, inst.IsAggIPFeasible x y ∧ inst.aggObj y = r}

/-- Optimal objective value of the disaggregated value-function MIP on `FRLPInstance`. -/
noncomputable def FRLPInstance.disaggValIPOptVal (inst : FRLPInstance V Q) : ℝ :=
  sSup ((fun x ↦ ∑ q : Q, inst.disaggV q x) '' inst.feasiblePlacements)

/-- Optimal objective value of the aggregated value-function MIP on `FRLPInstance`. -/
noncomputable def FRLPInstance.aggValIPOptVal (inst : FRLPInstance V Q) : ℝ :=
  sSup ((fun x ↦ ∑ q : Q, inst.aggV q x) '' inst.feasiblePlacements)

lemma FRLPInstance.disaggIPOptVal_def (inst : FRLPInstance V Q) :
    inst.disaggIPOptVal =
      sSup {r : ℝ | ∃ x z, inst.IsDisaggIPFeasible x z ∧ inst.disaggObj z = r} :=
  rfl

lemma FRLPInstance.aggIPOptVal_def (inst : FRLPInstance V Q) :
    inst.aggIPOptVal =
      sSup {r : ℝ | ∃ x y, inst.IsAggIPFeasible x y ∧ inst.aggObj y = r} :=
  rfl

lemma FRLPInstance.disaggValIPOptVal_def (inst : FRLPInstance V Q) :
    inst.disaggValIPOptVal =
      sSup ((fun x ↦ ∑ q : Q, inst.disaggV q x) '' inst.feasiblePlacements) :=
  rfl

lemma FRLPInstance.aggValIPOptVal_def (inst : FRLPInstance V Q) :
    inst.aggValIPOptVal =
      sSup ((fun x ↦ ∑ q : Q, inst.aggV q x) '' inst.feasiblePlacements) :=
  rfl

/-- LP relaxation optimal value `\max_{x \in \bar{X}} \sum_q v^{\mathrm{disagg}}_q(x)`. -/
noncomputable def FRLPInstance.disaggLPOptVal (inst : FRLPInstance V Q) : ℝ :=
  sSup ((fun x ↦ ∑ q : Q, inst.disaggV q x) '' inst.lpFeasible)

/-- LP relaxation optimal value `\max_{x \in \bar{X}} \sum_q v^{\mathrm{agg}}_q(x)`. -/
noncomputable def FRLPInstance.aggLPOptVal (inst : FRLPInstance V Q) : ℝ :=
  sSup ((fun x ↦ ∑ q : Q, inst.aggV q x) '' inst.lpFeasible)

/-- LP relaxation optimal value `\max_{x \in \bar{X}} \sum_q v^{\mathrm{tight}}_q(x)`. -/
noncomputable def FRLPInstance.tightLPOptVal (inst : FRLPInstance V Q) : ℝ :=
  sSup ((fun x ↦ ∑ q : Q, inst.tightV q x) '' inst.lpFeasible)

lemma FRLPInstance.disaggLPOptVal_def (inst : FRLPInstance V Q) :
    inst.disaggLPOptVal = sSup ((fun x ↦ ∑ q : Q, inst.disaggV q x) '' inst.lpFeasible) :=
  rfl

lemma FRLPInstance.aggLPOptVal_def (inst : FRLPInstance V Q) :
    inst.aggLPOptVal = sSup ((fun x ↦ ∑ q : Q, inst.aggV q x) '' inst.lpFeasible) :=
  rfl

lemma FRLPInstance.tightLPOptVal_def (inst : FRLPInstance V Q) :
    inst.tightLPOptVal = sSup ((fun x ↦ ∑ q : Q, inst.tightV q x) '' inst.lpFeasible) :=
  rfl

/-- Optimal objective value of the cyclic disaggregated MIP formulation on `CyclicFRLPInstance`. -/
noncomputable def CyclicFRLPInstance.disaggIPOptVal (cinst : CyclicFRLPInstance V Q) : ℝ :=
  sSup {r : ℝ | ∃ x z, cinst.IsDisaggIPFeasible x z ∧ cinst.disaggObj z = r}

/-- Optimal objective value of the cyclic aggregated MIP formulation on `CyclicFRLPInstance`. -/
noncomputable def CyclicFRLPInstance.aggIPOptVal (cinst : CyclicFRLPInstance V Q) : ℝ :=
  sSup {r : ℝ | ∃ x y, cinst.IsAggIPFeasible x y ∧ cinst.aggObj y = r}

/-- Optimal objective value of the cyclic disaggregated value-function MIP on
`CyclicFRLPInstance`. -/
noncomputable def CyclicFRLPInstance.disaggValIPOptVal (cinst : CyclicFRLPInstance V Q) : ℝ :=
  sSup ((fun x ↦ ∑ q : Q, cinst.disaggV q x) '' cinst.feasiblePlacements)

/-- Optimal objective value of the cyclic aggregated value-function MIP on `CyclicFRLPInstance`. -/
noncomputable def CyclicFRLPInstance.aggValIPOptVal (cinst : CyclicFRLPInstance V Q) : ℝ :=
  sSup ((fun x ↦ ∑ q : Q, cinst.aggV q x) '' cinst.feasiblePlacements)

lemma CyclicFRLPInstance.disaggIPOptVal_def (cinst : CyclicFRLPInstance V Q) :
    cinst.disaggIPOptVal =
      sSup {r : ℝ | ∃ x z, cinst.IsDisaggIPFeasible x z ∧ cinst.disaggObj z = r} :=
  rfl

lemma CyclicFRLPInstance.aggIPOptVal_def (cinst : CyclicFRLPInstance V Q) :
    cinst.aggIPOptVal =
      sSup {r : ℝ | ∃ x y, cinst.IsAggIPFeasible x y ∧ cinst.aggObj y = r} :=
  rfl

lemma CyclicFRLPInstance.disaggValIPOptVal_def (cinst : CyclicFRLPInstance V Q) :
    cinst.disaggValIPOptVal =
      sSup ((fun x ↦ ∑ q : Q, cinst.disaggV q x) '' cinst.feasiblePlacements) :=
  rfl

lemma CyclicFRLPInstance.aggValIPOptVal_def (cinst : CyclicFRLPInstance V Q) :
    cinst.aggValIPOptVal =
      sSup ((fun x ↦ ∑ q : Q, cinst.aggV q x) '' cinst.feasiblePlacements) :=
  rfl

/-- LP relaxation optimal value `\max_{x \in \bar{X}} \sum_q v^{\mathrm{disagg}}_q(x)` for
cyclic FRLP. -/
noncomputable def CyclicFRLPInstance.disaggLPOptVal (cinst : CyclicFRLPInstance V Q) : ℝ :=
  sSup ((fun x ↦ ∑ q : Q, cinst.disaggV q x) '' cinst.lpFeasible)

/-- LP relaxation optimal value `\max_{x \in \bar{X}} \sum_q v^{\mathrm{agg}}_q(x)` for cyclic
FRLP. -/
noncomputable def CyclicFRLPInstance.aggLPOptVal (cinst : CyclicFRLPInstance V Q) : ℝ :=
  sSup ((fun x ↦ ∑ q : Q, cinst.aggV q x) '' cinst.lpFeasible)

/-- LP relaxation optimal value `\max_{x \in \bar{X}} \sum_q v^{\mathrm{tight}}_q(x)` for
cyclic FRLP. -/
noncomputable def CyclicFRLPInstance.tightLPOptVal (cinst : CyclicFRLPInstance V Q) : ℝ :=
  sSup ((fun x ↦ ∑ q : Q, cinst.tightV q x) '' cinst.lpFeasible)

lemma CyclicFRLPInstance.disaggLPOptVal_def (cinst : CyclicFRLPInstance V Q) :
    cinst.disaggLPOptVal = sSup ((fun x ↦ ∑ q : Q, cinst.disaggV q x) '' cinst.lpFeasible) :=
  rfl

lemma CyclicFRLPInstance.aggLPOptVal_def (cinst : CyclicFRLPInstance V Q) :
    cinst.aggLPOptVal = sSup ((fun x ↦ ∑ q : Q, cinst.aggV q x) '' cinst.lpFeasible) :=
  rfl

lemma CyclicFRLPInstance.tightLPOptVal_def (cinst : CyclicFRLPInstance V Q) :
    cinst.tightLPOptVal = sSup ((fun x ↦ ∑ q : Q, cinst.tightV q x) '' cinst.lpFeasible) :=
  rfl

end MIPObjectives

end ValueFunctions

end Papers.arxiv_2409_04554
