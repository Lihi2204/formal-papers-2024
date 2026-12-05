module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Brodskyi, Vitaliy Gyrya, Anatoly
   Zlotnik, "Simulation of Gas Mixture Dynamics in a Pipeline Network using Explicit
   Staggered-Grid Discretization", arXiv:2404.04451 (v1), https://arxiv.org/abs/2404.04451v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_04451.EquationOfState
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import TauCeti.Combinatorics.Network.Excess
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Pipeline Network Topology and Continuous Nodal Boundary Conditions

This module formalizes the directed metric-graph pipeline network topology, pipe cross-sectional
geometry, pipe endpoint evaluations, nodal Kirchhoff flow balance, instantaneous junction mixing,
compressor boost relations, initial-boundary value problem (IBVP) compatibility conditions, and
continuous global network mass conservation under standard Lean axioms.

A gas transmission network is modeled on a finite vertex type `V` by a directed graph
`G : Digraph V` whose edges `k = (i, j) ∈ edgeFinset G` represent oriented pipes equipped with
physical geometric parameters (`PipeGeometry`: length, internal diameter, and Darcy-Weisbach
friction factor) and derived circular cross-sectional area `crossSectionArea`. At each junction
`q : V`, incoming and outgoing pipe incidence sets `incomingEdges G q` and `outgoingEdges G q`
govern component-wise Kirchhoff mass-flow conservation, instantaneous mixing of incoming pipe and
external supply streams into a unique nodal mass-fraction vector `nodalMixedConcentration`
preserving the probability simplex, complementarity between external withdrawal and injection,
compressor suction-to-discharge pressure boosting, slack/flow nodal boundary prescriptions, and
initial-boundary compatibility at `t = 0`. Combining the Fundamental Theorem of Calculus along each
pipe with global fiberwise Kirchhoff cancellation yields exact rate-of-change identities for
constituent and total gas mass across the entire pipeline network. Finally, we instantiate the
carrier and boundary framework on the five-node, five-pipe diamond-plus-tail benchmark network with
heterogeneous natural-gas and hydrogen mixing.

## Main declarations

* `Papers.arxiv_2404_04451.edgeFinset`, `Papers.arxiv_2404_04451.incomingEdges`,
  `Papers.arxiv_2404_04451.outgoingEdges`, `Papers.arxiv_2404_04451.incidentEdges`,
  `Papers.arxiv_2404_04451.pipelineUnderlyingGraph`: directed pipeline edge finsets, nodal
  incidence finsets, loopless disjointness, fiberwise global summation identities, and the
  orientation-forgetting underlying simple graph.
* `Papers.arxiv_2404_04451.crossSectionArea`, `Papers.arxiv_2404_04451.PipeGeometry`,
  `Papers.arxiv_2404_04451.PipeGeometry.area`,
  `Papers.arxiv_2404_04451.PipeGeometry.IsPhysical`: circular pipe cross-sectional area and
  physical pipe geometry parameters.
* `Papers.arxiv_2404_04451.inletValue`, `Papers.arxiv_2404_04451.outletValue`,
  `Papers.arxiv_2404_04451.SatisfiesNetworkPipePDEs`: pipe boundary trace operators and indexed
  multi-gas non-ideal PDE conservation across all network edges.
* `Papers.arxiv_2404_04451.IsComplementaryNodalFlow`,
  `Papers.arxiv_2404_04451.netNodalWithdrawal`,
  `Papers.arxiv_2404_04451.SatisfiesNodalComponentBalance`,
  `Papers.arxiv_2404_04451.total_nodal_balance_of_component_balance`,
  `Papers.arxiv_2404_04451.steady_nodal_balance_eq_excessAt`: nodal withdrawal/injection
  complementarity, component and total Kirchhoff flow balance, and the bridge to
  `TauCeti.excessAt`.
* `Papers.arxiv_2404_04451.SatisfiesConcentrationContinuity`,
  `Papers.arxiv_2404_04451.nodalMixedConcentration`,
  `Papers.arxiv_2404_04451.eq_nodalMixedConcentration_of_balance_and_continuity`,
  `Papers.arxiv_2404_04451.sum_nodalMixedConcentration_eq_one`,
  `Papers.arxiv_2404_04451.nodalMixedConcentration_mem_Icc`: continuity of outgoing pipe inlet
  concentrations, explicit post-mixing nodal mass fraction, uniqueness, and simplex invariance.
* `Papers.arxiv_2404_04451.SatisfiesCompressorAction`,
  `Papers.arxiv_2404_04451.SatisfiesSlackFlowBoundaryConditions`,
  `Papers.arxiv_2404_04451.SatisfiesPipeInitialConditions`,
  `Papers.arxiv_2404_04451.SatisfiesInitialBoundaryCompatibility`: compressor pressure-boost
  action, slack and flow nodal boundary prescriptions, and `t = 0` initial-boundary compatibility.
* `Papers.arxiv_2404_04451.pipeComponentMass`,
  `Papers.arxiv_2404_04451.networkComponentMass`,
  `Papers.arxiv_2404_04451.pipe_mass_rate_eq_inlet_sub_outlet`,
  `Papers.arxiv_2404_04451.network_component_mass_balance_rate`,
  `Papers.arxiv_2404_04451.network_component_mass_integral_rate`: single-pipe spatial flux rate
  identity and global network mass conservation rate theorems.
* `Papers.arxiv_2404_04451.benchmarkDigraph`,
  `Papers.arxiv_2404_04451.benchmarkPipeGeometry`: five-node, five-pipe test network
  instantiating `PipeGeometry` and witnessing connectedness and joint nodal mixing satisfiability.

## Source correspondence

* `\label{sec:modeling}` (Section 2, Modeling of Gas Pipeline Flows, graph connectivity):
  `pipelineUnderlyingGraph`, `pipelineUnderlyingGraph_adj`, `benchmarkDigraph_connected`.
* `\label{sec:network}` (Section 2.3, Network Modeling and Boundary Conditions):
  - Directed graph edges and nodal incidence sets (`\partial^+ q`, `\partial^- q`, `\partial q`,
    also `\label{sec:Nodal_BC}`): `edgeFinset`, `incomingEdges`, `outgoingEdges`, `incidentEdges`,
    `disjoint_outgoingEdges_incomingEdges`, `sum_incidentEdges_eq_add`,
    `sum_incomingEdges_eq_sum_edgeFinset`, `sum_outgoingEdges_eq_sum_edgeFinset`,
    `sum_incoming_sub_outgoing_eq_zero`.
  - Pipe geometry and cross-sectional area `S_k = \pi (D_k / 2)^2`: `crossSectionArea`,
    `PipeGeometry`, `PipeGeometry.area`, `PipeGeometry.IsPhysical`.
  - `\label{eq:multigaspde3}`, `\label{eq:multigaspde3a}`–`\label{eq:multigaspde3c}` and endpoint
    shorthand `\underline{p}_k, \overline{p}_k, \underline{d}_k^\alpha, \overline{d}_k^\alpha,
    \underline{c}_k^\alpha, \overline{c}_k^\alpha, \underline{\phi}_k, \overline{\phi}_k`:
    `inletValue`, `outletValue`, `SatisfiesNetworkPipePDEs`.
  - `\label{eq:flow_balance_general_form}` and nodal withdrawal complementarity `F_q = F_q^d -
    F_q^s`: `IsComplementaryNodalFlow`, `netNodalWithdrawal`,
    `netNodalWithdrawal_nonpos_iff_eq_zero`, `SatisfiesNodalComponentBalance`,
    `total_nodal_balance_of_component_balance`, `steady_nodal_balance_eq_excessAt`.
  - `\label{eq:continuity_of_d}` and `\label{eq:explicit_nodal_density2_appendix_c}`:
    `SatisfiesConcentrationContinuity`, `nodalMixedConcentration`,
    `eq_nodalMixedConcentration_of_balance_and_continuity`,
    `sum_nodalMixedConcentration_eq_one`, `nodalMixedConcentration_mem_Icc`.
  - `\label{eq:pressure_and_flow_BC}`, `\label{eq:initial_conditions}`:
    `SatisfiesCompressorAction`, `inlet_pressure_eq_nodal_of_unit_compression`,
    `SatisfiesSlackFlowBoundaryConditions`, `supply_concentration_determined_by_other_constituents`,
    `SatisfiesPipeInitialConditions`, `SatisfiesInitialBoundaryCompatibility`,
    `initialBoundaryCompatibility_of_ibvp_at_zero`.
* `\label{sec:testnetwork_def}`, `\label{sec:testnetwork_eos}`
  (Section 5.2, continuous global mass balance and five-node benchmark network):
  `pipeComponentMass`, `networkComponentMass`, `pipe_mass_rate_eq_inlet_sub_outlet`,
  `network_component_mass_balance_rate`, `network_component_mass_integral_rate`,
  `network_total_mass_balance_rate`, `benchmarkDigraph`, `benchmarkPipeGeometry`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04451

/-! ### Directed Pipeline Graph Topology and Pipe Physical Geometry -/

section GraphTopologyAndGeometry

/-- Finite set of directed edges (pipes) `k = (i, j)` of a pipeline network digraph `G` on a finite
node type `V`. -/
noncomputable def edgeFinset {V : Type*} [Fintype V] (G : Digraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun k ↦ G.Adj k.1 k.2

/-- Membership in `edgeFinset G` holds precisely when `G.Adj k.1 k.2`. -/
@[simp, grind =]
theorem mem_edgeFinset {V : Type*} [Fintype V] {G : Digraph V} {k : V × V} :
    k ∈ edgeFinset G ↔ G.Adj k.1 k.2 := by
  classical
  simp [edgeFinset]

@[simp]
theorem edgeFinset_bot {V : Type*} [Fintype V] :
    edgeFinset (⊥ : Digraph V) = ∅ := by
  ext k
  simp

/-- Monotonicity of `edgeFinset` with respect to subgraph inclusion. -/
theorem edgeFinset_mono {V : Type*} [Fintype V] {G H : Digraph V} (h : G ≤ H) :
    edgeFinset G ⊆ edgeFinset H := by
  intro k hk
  rw [mem_edgeFinset] at hk ⊢
  exact h hk

/-- Finite set of directed pipes oriented as entering node `q`, i.e., edges `k = (i, q)` of `G`
whose target vertex is `q`. -/
noncomputable def incomingEdges {V : Type*} [Fintype V] (G : Digraph V) (q : V) :
    Finset (V × V) := by
  classical
  exact (edgeFinset G).filter fun k ↦ k.2 = q

/-- An ordered pair `k` is in `incomingEdges G q` iff `G.Adj k.1 q` and `k.2 = q`. -/
@[simp, grind =]
theorem mem_incomingEdges {V : Type*} [Fintype V] {G : Digraph V} {q : V} {k : V × V} :
    k ∈ incomingEdges G q ↔ G.Adj k.1 q ∧ k.2 = q := by
  classical
  simp only [incomingEdges, Finset.mem_filter, mem_edgeFinset]
  constructor
  · rintro ⟨hadj, rfl⟩
    exact ⟨hadj, rfl⟩
  · rintro ⟨hadj, heq⟩
    rw [heq]
    exact ⟨hadj, rfl⟩

/-- Characterization of `incomingEdges G q` as edges in `edgeFinset G` with target `q`. -/
theorem mem_incomingEdges_iff_mem_edgeFinset {V : Type*} [Fintype V] {G : Digraph V} {q : V}
    {k : V × V} :
    k ∈ incomingEdges G q ↔ k ∈ edgeFinset G ∧ k.2 = q := by
  rw [mem_incomingEdges, mem_edgeFinset]
  constructor
  · rintro ⟨hadj, heq⟩
    rw [heq]
    exact ⟨hadj, rfl⟩
  · rintro ⟨hadj, rfl⟩
    exact ⟨hadj, rfl⟩

/-- Every incoming pipe at `q` belongs to `edgeFinset G`. -/
theorem incomingEdges_subset_edgeFinset {V : Type*} [Fintype V] (G : Digraph V) (q : V) :
    incomingEdges G q ⊆ edgeFinset G := fun _ hk ↦
  (mem_incomingEdges_iff_mem_edgeFinset.mp hk).1

/-- Finite set of directed pipes oriented as leaving node `q`, i.e., edges `k = (q, j)` of `G`
whose source vertex is `q`. -/
noncomputable def outgoingEdges {V : Type*} [Fintype V] (G : Digraph V) (q : V) :
    Finset (V × V) := by
  classical
  exact (edgeFinset G).filter fun k ↦ k.1 = q

/-- An ordered pair `k` is in `outgoingEdges G q` iff `G.Adj q k.2` and `k.1 = q`. -/
@[simp, grind =]
theorem mem_outgoingEdges {V : Type*} [Fintype V] {G : Digraph V} {q : V} {k : V × V} :
    k ∈ outgoingEdges G q ↔ G.Adj q k.2 ∧ k.1 = q := by
  classical
  simp only [outgoingEdges, Finset.mem_filter, mem_edgeFinset]
  constructor
  · rintro ⟨hadj, rfl⟩
    exact ⟨hadj, rfl⟩
  · rintro ⟨hadj, heq⟩
    rw [heq]
    exact ⟨hadj, rfl⟩

/-- Characterization of `outgoingEdges G q` as edges in `edgeFinset G` with source `q`. -/
theorem mem_outgoingEdges_iff_mem_edgeFinset {V : Type*} [Fintype V] {G : Digraph V} {q : V}
    {k : V × V} :
    k ∈ outgoingEdges G q ↔ k ∈ edgeFinset G ∧ k.1 = q := by
  rw [mem_outgoingEdges, mem_edgeFinset]
  constructor
  · rintro ⟨hadj, heq⟩
    rw [heq]
    exact ⟨hadj, rfl⟩
  · rintro ⟨hadj, rfl⟩
    exact ⟨hadj, rfl⟩

/-- Every outgoing pipe at `q` belongs to `edgeFinset G`. -/
theorem outgoingEdges_subset_edgeFinset {V : Type*} [Fintype V] (G : Digraph V) (q : V) :
    outgoingEdges G q ⊆ edgeFinset G := fun _ hk ↦
  (mem_outgoingEdges_iff_mem_edgeFinset.mp hk).1

/-- Finite set of all pipes attached to node `q`, defined as the union of outgoing and incoming
pipes at `q`. -/
noncomputable def incidentEdges {V : Type*} [Fintype V] (G : Digraph V) (q : V) :
    Finset (V × V) := by
  classical
  exact outgoingEdges G q ∪ incomingEdges G q

/-- Membership in `incidentEdges G q` holds precisely when `k` is an outgoing or incoming pipe at
`q`. -/
@[simp, grind =]
theorem mem_incidentEdges {V : Type*} [Fintype V] {G : Digraph V} {q : V} {k : V × V} :
    k ∈ incidentEdges G q ↔ (G.Adj q k.2 ∧ k.1 = q) ∨ (G.Adj k.1 q ∧ k.2 = q) := by
  classical
  simp [incidentEdges]

/-- Union characterization of `incidentEdges G q` in terms of `outgoingEdges` and
`incomingEdges`. -/
theorem mem_incidentEdges_iff {V : Type*} [Fintype V] {G : Digraph V} {q : V} {k : V × V} :
    k ∈ incidentEdges G q ↔ k ∈ outgoingEdges G q ∨ k ∈ incomingEdges G q := by
  rw [mem_incidentEdges, mem_outgoingEdges, mem_incomingEdges]

/-- Every pipe incident to `q` belongs to `edgeFinset G`. -/
theorem incidentEdges_subset_edgeFinset {V : Type*} [Fintype V] (G : Digraph V) (q : V) :
    incidentEdges G q ⊆ edgeFinset G := by
  intro k hk
  rcases mem_incidentEdges_iff.mp hk with hout | hin
  · exact outgoingEdges_subset_edgeFinset G q hout
  · exact incomingEdges_subset_edgeFinset G q hin

/-- In a loopless pipeline digraph (`Std.Irrefl G.Adj`), the outgoing and incoming pipe sets at any
node `q` are disjoint. -/
theorem disjoint_outgoingEdges_incomingEdges {V : Type*} [Fintype V] (G : Digraph V)
    [Std.Irrefl G.Adj] (q : V) :
    Disjoint (outgoingEdges G q) (incomingEdges G q) := by
  rw [Finset.disjoint_left]
  intro k hk_out hk_in
  rw [mem_outgoingEdges] at hk_out
  rw [mem_incomingEdges] at hk_in
  have hloop : G.Adj q q := hk_in.2 ▸ hk_out.1
  exact irrefl q hloop

/-- In a loopless pipeline digraph, summing over `incidentEdges G q` splits additively into sums
over `outgoingEdges G q` and `incomingEdges G q`. -/
theorem sum_incidentEdges_eq_add {V : Type*} [Fintype V] {M : Type*} [AddCommMonoid M]
    (G : Digraph V) [Std.Irrefl G.Adj] (q : V) (f : V × V → M) :
    ∑ k ∈ incidentEdges G q, f k =
      (∑ k ∈ outgoingEdges G q, f k) + ∑ k ∈ incomingEdges G q, f k := by
  classical
  change ∑ k ∈ outgoingEdges G q ∪ incomingEdges G q, f k = _
  exact Finset.sum_union (disjoint_outgoingEdges_incomingEdges G q)

/-- Global fiberwise summation over target nodes: summing an edge quantity over `incomingEdges G q`
across all nodes `q : V` equals its sum over `edgeFinset G`. -/
theorem sum_incomingEdges_eq_sum_edgeFinset {V : Type*} [Fintype V] {M : Type*} [AddCommMonoid M]
    (G : Digraph V) (f : V × V → M) :
    (∑ q : V, ∑ k ∈ incomingEdges G q, f k) = ∑ k ∈ edgeFinset G, f k := by
  classical
  have hfib : ∀ q : V, incomingEdges G q = (edgeFinset G).filter (fun k ↦ k.2 = q) := by
    intro q
    ext k
    rw [Finset.mem_filter, mem_incomingEdges_iff_mem_edgeFinset]
  simp_rw [hfib]
  exact Finset.sum_fiberwise_of_maps_to (fun k _ ↦ Finset.mem_univ k.2) f

/-- Global fiberwise summation over source nodes: summing an edge quantity over `outgoingEdges G q`
across all nodes `q : V` equals its sum over `edgeFinset G`. -/
theorem sum_outgoingEdges_eq_sum_edgeFinset {V : Type*} [Fintype V] {M : Type*} [AddCommMonoid M]
    (G : Digraph V) (f : V × V → M) :
    (∑ q : V, ∑ k ∈ outgoingEdges G q, f k) = ∑ k ∈ edgeFinset G, f k := by
  classical
  have hfib : ∀ q : V, outgoingEdges G q = (edgeFinset G).filter (fun k ↦ k.1 = q) := by
    intro q
    ext k
    rw [Finset.mem_filter, mem_outgoingEdges_iff_mem_edgeFinset]
  simp_rw [hfib]
  exact Finset.sum_fiberwise_of_maps_to (fun k _ ↦ Finset.mem_univ k.1) f

/-- Global conservation cancellation: for any edge-assigned quantity `f : V × V → M` valued in an
additive commutative group (such as `ℝ`), the sum over all nodes of incoming minus outgoing edge
contributions vanishes identically. -/
theorem sum_incoming_sub_outgoing_eq_zero {V : Type*} [Fintype V] {M : Type*} [AddCommGroup M]
    (G : Digraph V) (f : V × V → M) :
    ∑ q : V, ((∑ k ∈ incomingEdges G q, f k) - ∑ k ∈ outgoingEdges G q, f k) = 0 := by
  rw [Finset.sum_sub_distrib, sum_incomingEdges_eq_sum_edgeFinset,
    sum_outgoingEdges_eq_sum_edgeFinset, sub_self]

/-- Underlying undirected simple graph of a pipeline network digraph `G`, joining distinct nodes
connected by a directed pipe in either orientation. -/
def pipelineUnderlyingGraph {V : Type*} (G : Digraph V) : SimpleGraph V :=
  SimpleGraph.fromRel G.Adj

lemma pipelineUnderlyingGraph_def {V : Type*} (G : Digraph V) :
    pipelineUnderlyingGraph G = SimpleGraph.fromRel G.Adj := by
  rfl

/-- Agreement between `pipelineUnderlyingGraph G` and `Digraph.toSimpleGraphInclusive G`. -/
lemma pipelineUnderlyingGraph_eq_toSimpleGraphInclusive {V : Type*} (G : Digraph V) :
    pipelineUnderlyingGraph G = G.toSimpleGraphInclusive := by
  rfl

/-- Two nodes are adjacent in `pipelineUnderlyingGraph G` if and only if they are distinct and
connected by a directed pipe in at least one direction. -/
@[simp, grind =]
theorem pipelineUnderlyingGraph_adj {V : Type*} {G : Digraph V} {u v : V} :
    (pipelineUnderlyingGraph G).Adj u v ↔ u ≠ v ∧ (G.Adj u v ∨ G.Adj v u) := by
  exact SimpleGraph.fromRel_adj ..

/-- Distinct nodes joined by a directed pipe `G.Adj u v` are adjacent in
`pipelineUnderlyingGraph G`. -/
theorem pipelineUnderlyingGraph_adj_of_adj {V : Type*} {G : Digraph V} {u v : V}
    (hne : u ≠ v) (h : G.Adj u v) :
    (pipelineUnderlyingGraph G).Adj u v :=
  pipelineUnderlyingGraph_adj.mpr ⟨hne, Or.inl h⟩

/-- Circular pipe cross-sectional area `S = π * (D / 2) ^ 2` for internal pipe diameter `D`. -/
noncomputable def crossSectionArea (D : ℝ) : ℝ :=
  Real.pi * (D / 2) ^ 2

lemma crossSectionArea_def (D : ℝ) :
    crossSectionArea D = Real.pi * (D / 2) ^ 2 := by
  rfl

@[simp]
lemma crossSectionArea_zero :
    crossSectionArea 0 = 0 := by
  simp [crossSectionArea]

/-- Nonnegativity of pipe cross-sectional area for any real diameter parameter `D`. -/
lemma crossSectionArea_nonneg (D : ℝ) :
    0 ≤ crossSectionArea D := by
  exact mul_nonneg Real.pi_pos.le (sq_nonneg (D / 2))

/-- Strict positivity of pipe cross-sectional area when internal pipe diameter is positive. -/
theorem crossSectionArea_pos {D : ℝ} (hD : 0 < D) :
    0 < crossSectionArea D := by
  exact mul_pos Real.pi_pos (pow_pos (half_pos hD) 2)

/-- Nonvanishing of pipe cross-sectional area when internal pipe diameter is positive. -/
theorem crossSectionArea_ne_zero {D : ℝ} (hD : 0 < D) :
    crossSectionArea D ≠ 0 :=
  (crossSectionArea_pos hD).ne'

/-- Physical geometric parameters associated with a single pipeline edge: length `L`, internal
diameter `D`, and dimensionless Darcy-Weisbach turbulent friction coefficient `λ`. -/
@[ext]
structure PipeGeometry where
  /-- Pipe length `L` (in meters). -/
  length : ℝ
  /-- Internal pipe diameter `D` (in meters). -/
  diameter : ℝ
  /-- Dimensionless Darcy-Weisbach turbulent friction factor `λ`. -/
  friction : ℝ

/-- Derived circular cross-sectional area `S = π * (D / 2) ^ 2` of a pipe from its geometry. -/
noncomputable def PipeGeometry.area (P : PipeGeometry) : ℝ :=
  crossSectionArea P.diameter

lemma PipeGeometry.area_def (P : PipeGeometry) :
    P.area = crossSectionArea P.diameter := by
  rfl

/-- Physical admissibility predicate for pipe geometry: positive length, positive internal diameter,
and nonnegative Darcy-Weisbach friction factor. -/
def PipeGeometry.IsPhysical (P : PipeGeometry) : Prop :=
  0 < P.length ∧ 0 < P.diameter ∧ 0 ≤ P.friction

@[simp, grind =]
lemma PipeGeometry.isPhysical_iff (P : PipeGeometry) :
    P.IsPhysical ↔ 0 < P.length ∧ 0 < P.diameter ∧ 0 ≤ P.friction := by
  rfl

/-- Cross-sectional area of any pipe geometry is nonnegative. -/
theorem PipeGeometry.area_nonneg (P : PipeGeometry) :
    0 ≤ P.area :=
  crossSectionArea_nonneg P.diameter

/-- Every physically admissible pipe has strictly positive cross-sectional area. -/
theorem PipeGeometry.area_pos {P : PipeGeometry} (hP : P.IsPhysical) :
    0 < P.area := by
  exact crossSectionArea_pos hP.2.1

/-- Every physically admissible pipe has nonzero cross-sectional area. -/
theorem PipeGeometry.area_ne_zero {P : PipeGeometry} (hP : P.IsPhysical) :
    P.area ≠ 0 :=
  (PipeGeometry.area_pos hP).ne'

end GraphTopologyAndGeometry

/-! ### Pipe Boundary Traces, Nodal Flow Balance, Instantaneous Mixing, and Compressors -/

section NodalBoundaryAndMixing

/-- Inlet boundary trace `u(t, 0)` of a space-time pipe variable `u : ℝ → ℝ → ℝ` at the pipe start
`x = 0`. -/
def inletValue (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  u t 0

lemma inletValue_def (u : ℝ → ℝ → ℝ) (t : ℝ) :
    inletValue u t = u t 0 := by
  rfl

@[simp, grind =]
lemma inletValue_apply (u : ℝ → ℝ → ℝ) (t : ℝ) :
    inletValue u t = u t 0 := by
  rfl

/-- Outlet boundary trace `u(t, L)` of a space-time pipe variable `u : ℝ → ℝ → ℝ` at the pipe end
`x = L`. -/
def outletValue (L : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  u t L

lemma outletValue_def (L : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    outletValue L u t = u t L := by
  rfl

@[simp, grind =]
lemma outletValue_apply (L : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    outletValue L u t = u t L := by
  rfl

/-- Network-wide edge PDE conservation system at time `t`: on every directed pipe
`k ∈ edgeFinset G` and every spatial point `x ∈ [0, L_k]`, the partial densities `d k`, total
per-area mass flux `φ k`, and pressure `p k` satisfy `SatisfiesNonIdealPipePDE` with pipe friction
`(geom k).friction` and diameter `(geom k).diameter`. -/
def SatisfiesNetworkPipePDEs {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (geom : V × V → PipeGeometry) (T : ℝ) (R a : Fin n → ℝ)
    (d : V × V → Fin n → ℝ → ℝ → ℝ) (φ p : V × V → ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ k ∈ edgeFinset G, ∀ x ∈ Set.Icc 0 (geom k).length,
    SatisfiesNonIdealPipePDE (geom k).friction (geom k).diameter T R a (d k) (φ k) (p k) t x

lemma satisfiesNetworkPipePDEs_def {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (geom : V × V → PipeGeometry) (T : ℝ) (R a : Fin n → ℝ)
    (d : V × V → Fin n → ℝ → ℝ → ℝ) (φ p : V × V → ℝ → ℝ → ℝ) (t : ℝ) :
    SatisfiesNetworkPipePDEs G geom T R a d φ p t ↔
      ∀ k ∈ edgeFinset G, ∀ x ∈ Set.Icc 0 (geom k).length,
        SatisfiesNonIdealPipePDE (geom k).friction (geom k).diameter T R a
          (d k) (φ k) (p k) t x := by
  rfl

/-- Under `SatisfiesNetworkPipePDEs`, every pipe `k ∈ edgeFinset G` satisfies the mass-flux
conservation system `SatisfiesMixtureFluxPDE` together with the linear-compressibility state law on
`[0, (geom k).length]`. -/
theorem satisfiesMixtureFluxPDE_of_satisfiesNetworkPipePDEs {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} {geom : V × V → PipeGeometry} {T : ℝ} {R a : Fin n → ℝ}
    {d : V × V → Fin n → ℝ → ℝ → ℝ} {φ p : V × V → ℝ → ℝ → ℝ} {t : ℝ}
    (hnet : SatisfiesNetworkPipePDEs G geom T R a d φ p t)
    {k : V × V} (hk : k ∈ edgeFinset G) {x : ℝ} (hx : x ∈ Set.Icc 0 (geom k).length) :
    SatisfiesMixtureFluxPDE (geom k).friction (geom k).diameter (d k) (φ k) (p k) t x ∧
      p k t x = linearMixturePressure R a T (fun α ↦ d k α t x) := by
  exact (satisfiesNonIdealPipePDE_iff_satisfiesMixtureFluxPDE
    (geom k).friction (geom k).diameter T R a (d k) (φ k) (p k) t x).mp (hnet k hk x hx)

/-- Complementarity condition for nodal withdrawal `Fd` and nodal supply injection `Fs`: both flows
are nonnegative and at most one is nonzero (`Fd * Fs = 0`). -/
def IsComplementaryNodalFlow (Fd Fs : ℝ) : Prop :=
  0 ≤ Fd ∧ 0 ≤ Fs ∧ Fd * Fs = 0

@[simp, grind =]
lemma isComplementaryNodalFlow_iff (Fd Fs : ℝ) :
    IsComplementaryNodalFlow Fd Fs ↔ 0 ≤ Fd ∧ 0 ≤ Fs ∧ Fd * Fs = 0 := by
  rfl

/-- Complementarity implies that either withdrawal `Fd = 0` or supply `Fs = 0`. -/
lemma IsComplementaryNodalFlow.eq_zero_or_eq_zero {Fd Fs : ℝ}
    (h : IsComplementaryNodalFlow Fd Fs) :
    Fd = 0 ∨ Fs = 0 := by
  exact mul_eq_zero.mp h.2.2

/-- Net nodal mass withdrawal `F_q = F_q^d - F_q^s` from node `q`. -/
def netNodalWithdrawal (Fd Fs : ℝ) : ℝ :=
  Fd - Fs

lemma netNodalWithdrawal_def (Fd Fs : ℝ) :
    netNodalWithdrawal Fd Fs = Fd - Fs := by
  rfl

@[simp]
lemma netNodalWithdrawal_zero_right (Fd : ℝ) :
    netNodalWithdrawal Fd 0 = Fd := by
  exact sub_zero Fd

@[simp]
lemma netNodalWithdrawal_zero_left (Fs : ℝ) :
    netNodalWithdrawal 0 Fs = -Fs := by
  exact zero_sub Fs

/-- Under withdrawal/injection complementarity, nonpositive net nodal withdrawal
`netNodalWithdrawal Fd Fs ≤ 0` is equivalent to zero withdrawal `Fd = 0` (the pure injection or
zero-flow regime where supply concentrations govern inflow). -/
theorem netNodalWithdrawal_nonpos_iff_eq_zero {Fd Fs : ℝ}
    (h : IsComplementaryNodalFlow Fd Fs) :
    netNodalWithdrawal Fd Fs ≤ 0 ↔ Fd = 0 := by
  rw [netNodalWithdrawal_def]
  rcases h with ⟨hFd, hFs, hmul⟩
  constructor
  · intro hle
    rcases mul_eq_zero.mp hmul with rfl | rfl
    · rfl
    · linarith
  · rintro rfl
    linarith

/-- Under withdrawal/injection complementarity, nonnegative net nodal withdrawal
`0 ≤ netNodalWithdrawal Fd Fs` is equivalent to zero supply injection `Fs = 0`. -/
theorem netNodalWithdrawal_nonneg_iff_eq_zero {Fd Fs : ℝ}
    (h : IsComplementaryNodalFlow Fd Fs) :
    0 ≤ netNodalWithdrawal Fd Fs ↔ Fs = 0 := by
  rw [netNodalWithdrawal_def]
  rcases h with ⟨hFd, hFs, hmul⟩
  constructor
  · intro hge
    rcases mul_eq_zero.mp hmul with rfl | rfl
    · linarith
    · rfl
  · rintro rfl
    linarith

/-- Under complementarity, the withdrawal component `Fd` is uniquely recovered from the scalar net
withdrawal `netNodalWithdrawal Fd Fs` as `max (netNodalWithdrawal Fd Fs) 0`. -/
theorem eq_max_netNodalWithdrawal_of_complementary {Fd Fs : ℝ}
    (h : IsComplementaryNodalFlow Fd Fs) :
    Fd = max (netNodalWithdrawal Fd Fs) 0 := by
  rw [netNodalWithdrawal_def]
  rcases h with ⟨hFd, hFs, hmul⟩
  rcases mul_eq_zero.mp hmul with rfl | rfl
  · symm
    exact max_eq_right (by linarith)
  · simp [max_eq_left hFd]

/-- Under complementarity, the supply injection component `Fs` is uniquely recovered from the
scalar net withdrawal `netNodalWithdrawal Fd Fs` as `max (-netNodalWithdrawal Fd Fs) 0`. -/
theorem eq_max_neg_netNodalWithdrawal_of_complementary {Fd Fs : ℝ}
    (h : IsComplementaryNodalFlow Fd Fs) :
    Fs = max (-netNodalWithdrawal Fd Fs) 0 := by
  rw [netNodalWithdrawal_def, neg_sub]
  rcases h with ⟨hFd, hFs, hmul⟩
  rcases mul_eq_zero.mp hmul with rfl | rfl
  · simp [max_eq_left hFs]
  · symm
    exact max_eq_right (by linarith)

/-- Component-wise Kirchhoff mass-flow conservation at junction `q`: for every gas constituent `α`,
the incoming pipe mass flow minus outgoing pipe mass flow equals nodal withdrawal of `α` minus
external supply injection of `α`. -/
def SatisfiesNodalComponentBalance {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (S : V × V → ℝ)
    (cOut cIn : V × V → Fin n → ℝ) (phiOut phiIn : V × V → ℝ)
    (cq cqs : Fin n → ℝ) (Fd Fs : ℝ) : Prop :=
  ∀ α : Fin n,
    (∑ k ∈ incomingEdges G q, S k * cOut k α * phiOut k) -
        (∑ k ∈ outgoingEdges G q, S k * cIn k α * phiIn k) =
      cq α * Fd - cqs α * Fs

lemma satisfiesNodalComponentBalance_def {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (S : V × V → ℝ)
    (cOut cIn : V × V → Fin n → ℝ) (phiOut phiIn : V × V → ℝ)
    (cq cqs : Fin n → ℝ) (Fd Fs : ℝ) :
    SatisfiesNodalComponentBalance G q S cOut cIn phiOut phiIn cq cqs Fd Fs ↔
      ∀ α : Fin n,
        (∑ k ∈ incomingEdges G q, S k * cOut k α * phiOut k) -
            (∑ k ∈ outgoingEdges G q, S k * cIn k α * phiIn k) =
          cq α * Fd - cqs α * Fs := by
  rfl

/-- **Total Nodal Mass Flow Balance**: summing component-wise Kirchhoff balance over all `n`
constituents when incoming pipe, outgoing pipe, mixed nodal, and supply mass fractions each sum to
`1` recovers total scalar Kirchhoff mass balance at node `q`. -/
theorem total_nodal_balance_of_component_balance {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} {q : V} {S : V × V → ℝ}
    {cOut cIn : V × V → Fin n → ℝ} {phiOut phiIn : V × V → ℝ}
    {cq cqs : Fin n → ℝ} {Fd Fs : ℝ}
    (hbal : SatisfiesNodalComponentBalance G q S cOut cIn phiOut phiIn cq cqs Fd Fs)
    (hcOut : ∀ k ∈ incomingEdges G q, ∑ α, cOut k α = 1)
    (hcIn : ∀ k ∈ outgoingEdges G q, ∑ α, cIn k α = 1)
    (hcq : ∑ α, cq α = 1)
    (hcqs : ∑ α, cqs α = 1) :
    (∑ k ∈ incomingEdges G q, S k * phiOut k) -
        (∑ k ∈ outgoingEdges G q, S k * phiIn k) =
      Fd - Fs := by
  have hsum := congrArg (fun g : Fin n → ℝ ↦ ∑ α : Fin n, g α) (funext hbal)
  simp only [Finset.sum_sub_distrib] at hsum
  have hin : (∑ x : Fin n, ∑ k ∈ incomingEdges G q, S k * cOut k x * phiOut k) =
      ∑ k ∈ incomingEdges G q, S k * phiOut k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    calc
      (∑ α : Fin n, S k * cOut k α * phiOut k) =
          S k * (∑ α : Fin n, cOut k α) * phiOut k := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ = S k * phiOut k := by rw [hcOut k hk, mul_one]
  have hout : (∑ x : Fin n, ∑ k ∈ outgoingEdges G q, S k * cIn k x * phiIn k) =
      ∑ k ∈ outgoingEdges G q, S k * phiIn k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    calc
      (∑ α : Fin n, S k * cIn k α * phiIn k) =
          S k * (∑ α : Fin n, cIn k α) * phiIn k := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ = S k * phiIn k := by rw [hcIn k hk, mul_one]
  have hrhs : (∑ x : Fin n, cq x * Fd) - (∑ x : Fin n, cqs x * Fs) = Fd - Fs := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, hcq, hcqs, one_mul, one_mul]
  linarith

private lemma sum_incomingEdges_eq_sum_adjHom {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (Q : V × V → ℝ) (q : V) :
    ∑ k ∈ incomingEdges G q, Q k = ∑ w : V, ∑ _e : G.AdjHom w q, Q (w, q) := by
  classical
  have himg : incomingEdges G q =
      (Finset.univ.filter fun w : V ↦ G.Adj w q).image (fun w ↦ (w, q)) := by
    ext ⟨v, u⟩
    simp [eq_comm]
  rw [himg, Finset.sum_image (fun w₁ _ w₂ _ h ↦ (Prod.mk.inj h).1), Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hadj : G.Adj w q
  · have huniq : Unique (G.AdjHom w q) := ⟨⟨⟨hadj⟩⟩, fun e ↦ Subsingleton.elim e ⟨hadj⟩⟩
    simp [hadj]
  · have hemp : IsEmpty (G.AdjHom w q) := ⟨fun e ↦ hadj e.down⟩
    simp [hadj]

private lemma sum_outgoingEdges_eq_sum_adjHom {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (Q : V × V → ℝ) (q : V) :
    ∑ k ∈ outgoingEdges G q, Q k = ∑ w : V, ∑ _e : G.AdjHom q w, Q (q, w) := by
  classical
  have himg : outgoingEdges G q =
      (Finset.univ.filter fun w : V ↦ G.Adj q w).image (fun w ↦ (q, w)) := by
    ext ⟨v, u⟩
    simp [eq_comm]
  rw [himg, Finset.sum_image (fun w₁ _ w₂ _ h ↦ (Prod.mk.inj h).2), Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hadj : G.Adj q w
  · have huniq : Unique (G.AdjHom q w) := ⟨⟨⟨hadj⟩⟩, fun e ↦ Subsingleton.elim e ⟨hadj⟩⟩
    simp [hadj]
  · have hemp : IsEmpty (G.AdjHom q w) := ⟨fun e ↦ hadj e.down⟩
    simp [hadj]

/-- Bridge between pipeline nodal flow balance and `TauCeti.excessAt`: for any steady or
edge-uniform mass flow assignment `Q : V × V → ℝ` on `G`, incoming minus outgoing pipe flow at node
`q` coincides with `TauCeti.excessAt` on the adjacency arrow family `G.AdjHom`. -/
theorem steady_nodal_balance_eq_excessAt {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (Q : V × V → ℝ) (q : V) :
    (∑ k ∈ incomingEdges G q, Q k) - (∑ k ∈ outgoingEdges G q, Q k) =
      TauCeti.excessAt (Q := G.AdjHom) (fun v w _ ↦ Q (v, w)) q := by
  rw [TauCeti.excessAt_def, sum_incomingEdges_eq_sum_adjHom, sum_outgoingEdges_eq_sum_adjHom]

/-- Continuity of outgoing pipe concentrations under instantaneous junction mixing: every pipe
`k ∈ outgoingEdges G q` leaving node `q` receives inlet mass fractions equal to the mixed nodal
concentration `cq`. -/
def SatisfiesConcentrationContinuity {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (cIn : V × V → Fin n → ℝ) (cq : Fin n → ℝ) : Prop :=
  ∀ k ∈ outgoingEdges G q, ∀ α : Fin n, cIn k α = cq α

lemma satisfiesConcentrationContinuity_def {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (cIn : V × V → Fin n → ℝ) (cq : Fin n → ℝ) :
    SatisfiesConcentrationContinuity G q cIn cq ↔
      ∀ k ∈ outgoingEdges G q, ∀ α : Fin n, cIn k α = cq α := by
  rfl

/-- Explicit post-mixing nodal mass fraction of constituent `α` at junction `q`, given by total
incoming pipe plus external supply mass flow of constituent `α` divided by total nodal withdrawal
plus outgoing pipe mass flow. -/
noncomputable def nodalMixedConcentration {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (S : V × V → ℝ)
    (cOut : V × V → Fin n → ℝ) (phiOut phiIn : V × V → ℝ)
    (cqs : Fin n → ℝ) (Fd Fs : ℝ) (α : Fin n) : ℝ :=
  ((∑ k ∈ incomingEdges G q, S k * cOut k α * phiOut k) + cqs α * Fs) /
    (Fd + ∑ k ∈ outgoingEdges G q, S k * phiIn k)

lemma nodalMixedConcentration_def {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (S : V × V → ℝ)
    (cOut : V × V → Fin n → ℝ) (phiOut phiIn : V × V → ℝ)
    (cqs : Fin n → ℝ) (Fd Fs : ℝ) (α : Fin n) :
    nodalMixedConcentration G q S cOut phiOut phiIn cqs Fd Fs α =
      ((∑ k ∈ incomingEdges G q, S k * cOut k α * phiOut k) + cqs α * Fs) /
        (Fd + ∑ k ∈ outgoingEdges G q, S k * phiIn k) := by
  rfl

/-- Linear post-mixing balance identity: under `SatisfiesNodalComponentBalance` and
`SatisfiesConcentrationContinuity`, the mixed concentration `cq α` multiplied by total nodal
outflow equals total incoming plus supply mass flow of constituent `α`. -/
theorem mul_outflow_eq_of_balance_and_continuity {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} {q : V} {S : V × V → ℝ}
    {cOut cIn : V × V → Fin n → ℝ} {phiOut phiIn : V × V → ℝ}
    {cq cqs : Fin n → ℝ} {Fd Fs : ℝ}
    (hbal : SatisfiesNodalComponentBalance G q S cOut cIn phiOut phiIn cq cqs Fd Fs)
    (hcont : SatisfiesConcentrationContinuity G q cIn cq)
    (α : Fin n) :
    cq α * (Fd + ∑ k ∈ outgoingEdges G q, S k * phiIn k) =
      (∑ k ∈ incomingEdges G q, S k * cOut k α * phiOut k) + cqs α * Fs := by
  have hbal_α := hbal α
  have hout_rw : (∑ k ∈ outgoingEdges G q, S k * cIn k α * phiIn k) =
      cq α * ∑ k ∈ outgoingEdges G q, S k * phiIn k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hcont k hk α]
    ring
  linarith

/-- Uniqueness of post-mixing nodal concentration: whenever component flow balance and outgoing
concentration continuity hold at `q` and total nodal outflow `Fd + ∑ k ∈ outgoingEdges G q, S k *
phiIn k` is nonzero, `cq α` is uniquely given by `nodalMixedConcentration`. -/
theorem eq_nodalMixedConcentration_of_balance_and_continuity {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} {q : V} {S : V × V → ℝ}
    {cOut cIn : V × V → Fin n → ℝ} {phiOut phiIn : V × V → ℝ}
    {cq cqs : Fin n → ℝ} {Fd Fs : ℝ}
    (hbal : SatisfiesNodalComponentBalance G q S cOut cIn phiOut phiIn cq cqs Fd Fs)
    (hcont : SatisfiesConcentrationContinuity G q cIn cq)
    (hout : Fd + ∑ k ∈ outgoingEdges G q, S k * phiIn k ≠ 0)
    (α : Fin n) :
    cq α = nodalMixedConcentration G q S cOut phiOut phiIn cqs Fd Fs α := by
  rw [nodalMixedConcentration_def, eq_div_iff hout]
  exact mul_outflow_eq_of_balance_and_continuity hbal hcont α

/-- **Simplex Sum Invariance of Instantaneous Mixing**: when incoming pipe and external supply
concentrations each sum to `1`, total nodal inflow equals total nodal outflow, and total nodal
outflow is nonzero, the post-mixing concentrations `nodalMixedConcentration` sum to `1`. -/
theorem sum_nodalMixedConcentration_eq_one {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} {q : V} {S : V × V → ℝ}
    {cOut : V × V → Fin n → ℝ} {phiOut phiIn : V × V → ℝ}
    {cqs : Fin n → ℝ} {Fd Fs : ℝ}
    (hcOut : ∀ k ∈ incomingEdges G q, ∑ α, cOut k α = 1)
    (hcqs : ∑ α, cqs α = 1)
    (htot : (∑ k ∈ incomingEdges G q, S k * phiOut k) + Fs =
      Fd + ∑ k ∈ outgoingEdges G q, S k * phiIn k)
    (hout : Fd + ∑ k ∈ outgoingEdges G q, S k * phiIn k ≠ 0) :
    ∑ α : Fin n, nodalMixedConcentration G q S cOut phiOut phiIn cqs Fd Fs α = 1 := by
  simp only [nodalMixedConcentration_def, ← Finset.sum_div]
  have hnum : (∑ α : Fin n, ((∑ k ∈ incomingEdges G q, S k * cOut k α * phiOut k) + cqs α * Fs)) =
      (∑ k ∈ incomingEdges G q, S k * phiOut k) + Fs := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcqs, one_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    calc
      (∑ α : Fin n, S k * cOut k α * phiOut k) =
          S k * (∑ α : Fin n, cOut k α) * phiOut k := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ = S k * phiOut k := by rw [hcOut k hk, mul_one]
  rw [hnum, htot]
  exact div_self hout

/-- **Simplex Bound Invariance of Instantaneous Mixing**: when incoming pipe mass flows and supply
injection are nonnegative, total nodal inflow equals total nodal outflow, total nodal outflow is
strictly positive, and incoming/supply concentrations of constituent `α` lie in `[0, 1]`, the mixed
nodal concentration `nodalMixedConcentration` lies in `[0, 1]`. -/
theorem nodalMixedConcentration_mem_Icc {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} {q : V} {S : V × V → ℝ}
    {cOut : V × V → Fin n → ℝ} {phiOut phiIn : V × V → ℝ}
    {cqs : Fin n → ℝ} {Fd Fs : ℝ}
    (hflow_in : ∀ k ∈ incomingEdges G q, 0 ≤ S k * phiOut k)
    (hFs : 0 ≤ Fs)
    (hcOut : ∀ k ∈ incomingEdges G q, ∀ α : Fin n, cOut k α ∈ Set.Icc 0 1)
    (hcqs : ∀ α : Fin n, cqs α ∈ Set.Icc 0 1)
    (htot : (∑ k ∈ incomingEdges G q, S k * phiOut k) + Fs =
      Fd + ∑ k ∈ outgoingEdges G q, S k * phiIn k)
    (hout : 0 < Fd + ∑ k ∈ outgoingEdges G q, S k * phiIn k)
    (α : Fin n) :
    nodalMixedConcentration G q S cOut phiOut phiIn cqs Fd Fs α ∈ Set.Icc 0 1 := by
  rw [nodalMixedConcentration_def, Set.mem_Icc]
  have hterm_nonneg : ∀ k ∈ incomingEdges G q, 0 ≤ S k * cOut k α * phiOut k := by
    intro k hk
    have h1 : 0 ≤ S k * phiOut k := hflow_in k hk
    have h2 : 0 ≤ cOut k α := (hcOut k hk α).1
    nlinarith
  have hterm_le : ∀ k ∈ incomingEdges G q, S k * cOut k α * phiOut k ≤ S k * phiOut k := by
    intro k hk
    have h1 : 0 ≤ S k * phiOut k := hflow_in k hk
    have h2 : cOut k α ≤ 1 := (hcOut k hk α).2
    nlinarith
  have hnum_nonneg :
      0 ≤ (∑ k ∈ incomingEdges G q, S k * cOut k α * phiOut k) + cqs α * Fs :=
    add_nonneg (Finset.sum_nonneg hterm_nonneg) (mul_nonneg (hcqs α).1 hFs)
  have hnum_le :
      (∑ k ∈ incomingEdges G q, S k * cOut k α * phiOut k) + cqs α * Fs ≤
        Fd + ∑ k ∈ outgoingEdges G q, S k * phiIn k := by
    rw [← htot]
    exact add_le_add (Finset.sum_le_sum hterm_le) (by nlinarith [(hcqs α).2])
  exact ⟨div_nonneg hnum_nonneg hout.le, (div_le_one hout).mpr hnum_le⟩

/-- Compressor action across all network pipes at time `t`: the inlet discharge pressure `pIn k t`
at the start of each directed pipe `k = (i, j) ∈ edgeFinset G` equals the compression ratio
`mu k t` multiplied by the suction pressure `pNode k.1 t` at its origin node `i`. -/
def SatisfiesCompressorAction {V : Type*} [Fintype V]
    (G : Digraph V) (pIn mu : V × V → ℝ → ℝ) (pNode : V → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ k ∈ edgeFinset G, pIn k t = mu k t * pNode k.1 t

lemma satisfiesCompressorAction_def {V : Type*} [Fintype V]
    (G : Digraph V) (pIn mu : V × V → ℝ → ℝ) (pNode : V → ℝ → ℝ) (t : ℝ) :
    SatisfiesCompressorAction G pIn mu pNode t ↔
      ∀ k ∈ edgeFinset G, pIn k t = mu k t * pNode k.1 t := by
  rfl

/-- On any pipe `k ∈ edgeFinset G` without an active compressor (`mu k t = 1`),
`SatisfiesCompressorAction` reduces to direct pressure continuity `pIn k t = pNode k.1 t`. -/
theorem inlet_pressure_eq_nodal_of_unit_compression {V : Type*} [Fintype V]
    {G : Digraph V} {pIn mu : V × V → ℝ → ℝ} {pNode : V → ℝ → ℝ} {t : ℝ} {k : V × V}
    (hcomp : SatisfiesCompressorAction G pIn mu pNode t)
    (hk : k ∈ edgeFinset G) (hmu : mu k t = 1) :
    pIn k t = pNode k.1 t := by
  rw [hcomp k hk, hmu, one_mul]

/-- Nodal pressure, flow, and supply-concentration boundary conditions at time `t` with slack node
set `slackNodes : Set V`:
* slack nodes prescribe nodal pressure `pNode j t = pSpec j t`;
* non-slack (flow) nodes prescribe scalar net withdrawal `netNodalWithdrawal (Fd q t) (Fs q t) =
  FSpec q t`;
* nodes in the injection/nonpositive-net-withdrawal regime (`netNodalWithdrawal (Fd q t) (Fs q t) ≤
  0`) prescribe supply mass fractions `cqs q α t = cSupplySpec q α t`. -/
def SatisfiesSlackFlowBoundaryConditions {V : Type*} {n : ℕ}
    (slackNodes : Set V) (pSpec FSpec : V → ℝ → ℝ) (cSupplySpec : V → Fin n → ℝ → ℝ)
    (pNode Fd Fs : V → ℝ → ℝ) (cqs : V → Fin n → ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ j ∈ slackNodes, pNode j t = pSpec j t) ∧
    (∀ q, q ∉ slackNodes → netNodalWithdrawal (Fd q t) (Fs q t) = FSpec q t) ∧
    (∀ q, netNodalWithdrawal (Fd q t) (Fs q t) ≤ 0 →
      ∀ α : Fin n, cqs q α t = cSupplySpec q α t)

lemma satisfiesSlackFlowBoundaryConditions_def {V : Type*} {n : ℕ}
    (slackNodes : Set V) (pSpec FSpec : V → ℝ → ℝ) (cSupplySpec : V → Fin n → ℝ → ℝ)
    (pNode Fd Fs : V → ℝ → ℝ) (cqs : V → Fin n → ℝ → ℝ) (t : ℝ) :
    SatisfiesSlackFlowBoundaryConditions slackNodes pSpec FSpec cSupplySpec pNode Fd Fs cqs t ↔
      (∀ j ∈ slackNodes, pNode j t = pSpec j t) ∧
        (∀ q, q ∉ slackNodes → netNodalWithdrawal (Fd q t) (Fs q t) = FSpec q t) ∧
        (∀ q, netNodalWithdrawal (Fd q t) (Fs q t) ≤ 0 →
          ∀ α : Fin n, cqs q α t = cSupplySpec q α t) := by
  rfl

/-- Specifying `n - 1` constituent supply mass fractions (all `α ≠ α₀`) uniquely determines the
entire `n`-component mass-fraction vector whenever its entries sum to `1`. -/
theorem supply_concentration_determined_by_other_constituents {n : ℕ}
    {c₁ c₂ : Fin n → ℝ} (α₀ : Fin n)
    (hsum₁ : ∑ α, c₁ α = 1) (hsum₂ : ∑ α, c₂ α = 1)
    (hother : ∀ α, α ≠ α₀ → c₁ α = c₂ α) :
    c₁ = c₂ := by
  ext α
  by_cases hα : α = α₀
  · subst hα
    have herase₁ : c₁ α + ∑ β ∈ Finset.univ.erase α, c₁ β = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ α), hsum₁]
    have herase₂ : c₂ α + ∑ β ∈ Finset.univ.erase α, c₂ β = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ α), hsum₂]
    have hsum_eq : ∑ β ∈ Finset.univ.erase α, c₁ β = ∑ β ∈ Finset.univ.erase α, c₂ β :=
      Finset.sum_congr rfl fun β hβ ↦ hother β (Finset.ne_of_mem_erase hβ)
    linarith
  · exact hother α hα

/-- Initial conditions at `t = 0` for partial densities and per-area total mass flux along every
pipe `k ∈ edgeFinset G` on `[0, (geom k).length]`. -/
def SatisfiesPipeInitialConditions {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (geom : V × V → PipeGeometry)
    (d : V × V → Fin n → ℝ → ℝ → ℝ) (φ : V × V → ℝ → ℝ → ℝ)
    (d₀ : V × V → Fin n → ℝ → ℝ) (φ₀ : V × V → ℝ → ℝ) : Prop :=
  ∀ k ∈ edgeFinset G, ∀ x ∈ Set.Icc 0 (geom k).length,
    (∀ α : Fin n, d k α 0 x = d₀ k α x) ∧ φ k 0 x = φ₀ k x

lemma satisfiesPipeInitialConditions_def {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (geom : V × V → PipeGeometry)
    (d : V × V → Fin n → ℝ → ℝ → ℝ) (φ : V × V → ℝ → ℝ → ℝ)
    (d₀ : V × V → Fin n → ℝ → ℝ) (φ₀ : V × V → ℝ → ℝ) :
    SatisfiesPipeInitialConditions G geom d φ d₀ φ₀ ↔
      ∀ k ∈ edgeFinset G, ∀ x ∈ Set.Icc 0 (geom k).length,
        (∀ α : Fin n, d k α 0 x = d₀ k α x) ∧ φ k 0 x = φ₀ k x := by
  rfl

/-- Initial-boundary compatibility of initial pipe density profiles `d₀` with initial nodal data at
`t = 0`:
* outgoing pipe inlet concentrations `massFraction (d₀ k · 0)` agree with `cq q · 0`;
* injection/nonpositive-withdrawal nodes match the prescribed initial supply concentrations
  `cSupplySpec q · 0`;
* initial pipe inlet pressures `linearMixturePressure R a T (d₀ k · 0)` satisfy the compressor
  boost relation `mu k 0 * pNode k.1 0`. -/
def SatisfiesInitialBoundaryCompatibility {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (T : ℝ) (R a : Fin n → ℝ)
    (d₀ : V × V → Fin n → ℝ → ℝ) (mu : V × V → ℝ → ℝ)
    (pNode Fd Fs : V → ℝ → ℝ) (cq cqs cSupplySpec : V → Fin n → ℝ → ℝ) : Prop :=
  (∀ q : V, ∀ k ∈ outgoingEdges G q, ∀ α : Fin n,
      massFraction (fun β ↦ d₀ k β 0) α = cq q α 0) ∧
    (∀ q : V, netNodalWithdrawal (Fd q 0) (Fs q 0) ≤ 0 →
      ∀ α : Fin n, cqs q α 0 = cSupplySpec q α 0) ∧
    (∀ k ∈ edgeFinset G,
      linearMixturePressure R a T (fun α ↦ d₀ k α 0) = mu k 0 * pNode k.1 0)

/-- Necessity of initial-boundary compatibility: any network state satisfying the pipe PDEs,
initial conditions, concentration continuity, supply concentration boundary condition, and
compressor action at `t = 0` on pipes of nonnegative length induces compatible initial data `d₀`. -/
theorem initialBoundaryCompatibility_of_ibvp_at_zero {V : Type*} [Fintype V] {n : ℕ}
    {G : Digraph V} {geom : V × V → PipeGeometry} {T : ℝ} {R a : Fin n → ℝ}
    {d : V × V → Fin n → ℝ → ℝ → ℝ} {φ p : V × V → ℝ → ℝ → ℝ}
    {d₀ : V × V → Fin n → ℝ → ℝ} {φ₀ : V × V → ℝ → ℝ} {mu : V × V → ℝ → ℝ}
    {slackNodes : Set V} {pSpec FSpec : V → ℝ → ℝ}
    {pNode Fd Fs : V → ℝ → ℝ} {cq cqs cSupplySpec : V → Fin n → ℝ → ℝ}
    (hL : ∀ k ∈ edgeFinset G, 0 ≤ (geom k).length)
    (hpde : SatisfiesNetworkPipePDEs G geom T R a d φ p 0)
    (hinit : SatisfiesPipeInitialConditions G geom d φ d₀ φ₀)
    (hcont : ∀ q : V, SatisfiesConcentrationContinuity G q
      (fun k α ↦ inletValue (fun t x ↦ massFraction (fun β ↦ d k β t x) α) 0) (fun α ↦ cq q α 0))
    (hbc : SatisfiesSlackFlowBoundaryConditions slackNodes pSpec FSpec cSupplySpec
      pNode Fd Fs cqs 0)
    (hcomp : SatisfiesCompressorAction G (fun k ↦ inletValue (p k)) mu pNode 0) :
    SatisfiesInitialBoundaryCompatibility G T R a d₀ mu pNode Fd Fs cq cqs cSupplySpec := by
  refine ⟨?_, hbc.2.2, ?_⟩
  · intro q k hk α
    have hk_edge : k ∈ edgeFinset G := outgoingEdges_subset_edgeFinset G q hk
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (geom k).length := ⟨le_rfl, hL k hk_edge⟩
    have hd0 : (fun β ↦ d₀ k β 0) = fun β ↦ d k β 0 0 :=
      funext fun β ↦ ((hinit k hk_edge 0 h0_mem).1 β).symm
    rw [hd0]
    exact hcont q k hk α
  · intro k hk
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (geom k).length := ⟨le_rfl, hL k hk⟩
    have hd0 : (fun α ↦ d₀ k α 0) = fun α ↦ d k α 0 0 :=
      funext fun α ↦ ((hinit k hk 0 h0_mem).1 α).symm
    have heos :=
      (satisfiesMixtureFluxPDE_of_satisfiesNetworkPipePDEs hpde hk h0_mem).2
    rw [hd0, ← heos]
    exact hcomp k hk

end NodalBoundaryAndMixing

/-! ### Continuous Global Network Mass Conservation -/

section GlobalMassConservation

/-- Total mass `S * ∫ x in 0..L, d(t, x) dx` of a single gas constituent contained in a pipe of
cross-sectional area `S` and length `L` at time `t`. -/
noncomputable def pipeComponentMass (S L : ℝ) (d : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  S * ∫ x in (0 : ℝ)..L, d t x

lemma pipeComponentMass_def (S L : ℝ) (d : ℝ → ℝ → ℝ) (t : ℝ) :
    pipeComponentMass S L d t = S * ∫ x in (0 : ℝ)..L, d t x := by
  rfl

@[simp]
lemma pipeComponentMass_zero_length (S : ℝ) (d : ℝ → ℝ → ℝ) (t : ℝ) :
    pipeComponentMass S 0 d t = 0 := by
  simp [pipeComponentMass]

@[simp]
lemma pipeComponentMass_zero_area (L : ℝ) (d : ℝ → ℝ → ℝ) (t : ℝ) :
    pipeComponentMass 0 L d t = 0 := by
  simp [pipeComponentMass]

/-- Total mass of gas constituent `α` across all pipes `k ∈ edgeFinset G` of a pipeline network at
time `t`. -/
noncomputable def networkComponentMass {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (S L : V × V → ℝ) (d : V × V → Fin n → ℝ → ℝ → ℝ)
    (α : Fin n) (t : ℝ) : ℝ :=
  ∑ k ∈ edgeFinset G, pipeComponentMass (S k) (L k) (d k α) t

lemma networkComponentMass_def {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (S L : V × V → ℝ) (d : V × V → Fin n → ℝ → ℝ → ℝ)
    (α : Fin n) (t : ℝ) :
    networkComponentMass G S L d α t =
      ∑ k ∈ edgeFinset G, pipeComponentMass (S k) (L k) (d k α) t := by
  rfl

/-- **Single-Pipe Spatial Flux Rate Identity**: if `∂_t d(t, x) + ∂_x f(t, x) = 0` along `[0, L]`
with integrable spatial flux derivative `df`, integrating `∂_t d(t, x)` over `0..L` yields the net
boundary influx `f(t, 0) - f(t, L)` by the Fundamental Theorem of Calculus. -/
theorem pipe_mass_rate_eq_inlet_sub_outlet {L t : ℝ} {d f : ℝ → ℝ → ℝ} {df : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.uIcc 0 L, HasDerivAt (f t) (df x) x)
    (hint : IntervalIntegrable df MeasureTheory.volume 0 L)
    (hpde : ∀ x ∈ Set.uIcc 0 L, deriv (fun s ↦ d s x) t + df x = 0) :
    (∫ x in (0 : ℝ)..L, deriv (fun s ↦ d s x) t) = f t 0 - f t L := by
  have hcongr : Set.EqOn (fun x ↦ deriv (fun s ↦ d s x) t) (fun x ↦ -df x) (Set.uIcc 0 L) := by
    intro x hx
    linarith [hpde x hx]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Cross-section-weighted single-pipe mass rate identity expressed via `inletValue` and
`outletValue`. -/
theorem area_mul_pipe_mass_rate_eq_inlet_sub_outlet {S L t : ℝ} {d f : ℝ → ℝ → ℝ} {df : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.uIcc 0 L, HasDerivAt (f t) (df x) x)
    (hint : IntervalIntegrable df MeasureTheory.volume 0 L)
    (hpde : ∀ x ∈ Set.uIcc 0 L, deriv (fun s ↦ d s x) t + df x = 0) :
    S * (∫ x in (0 : ℝ)..L, deriv (fun s ↦ d s x) t) =
      S * (inletValue f t - outletValue L f t) := by
  rw [pipe_mass_rate_eq_inlet_sub_outlet hderiv hint hpde, inletValue_apply, outletValue_apply]

/-- **Global Network Component Mass Balance Rate**: when component Kirchhoff flow balance holds at
every node `q : V`, summing the net pipe boundary influx `S_k (cIn_k^α φIn_k - cOut_k^α φOut_k)`
across all network pipes `k ∈ edgeFinset G` cancels all internal junction transfers and equals the
total network supply minus total network withdrawal of constituent `α`. -/
theorem network_component_mass_balance_rate {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (S : V × V → ℝ)
    (cOut cIn : V × V → Fin n → ℝ) (phiOut phiIn : V × V → ℝ)
    (cq cqs : V → Fin n → ℝ) (Fd Fs : V → ℝ)
    (hbal : ∀ q : V,
      SatisfiesNodalComponentBalance G q S cOut cIn phiOut phiIn (cq q) (cqs q) (Fd q) (Fs q))
    (α : Fin n) :
    (∑ k ∈ edgeFinset G, S k * (cIn k α * phiIn k - cOut k α * phiOut k)) =
      ∑ q : V, (cqs q α * Fs q - cq q α * Fd q) := by
  have hnode : ∀ q : V,
      (∑ k ∈ outgoingEdges G q, S k * cIn k α * phiIn k) -
          (∑ k ∈ incomingEdges G q, S k * cOut k α * phiOut k) =
        cqs q α * Fs q - cq q α * Fd q := by
    intro q
    linarith [hbal q α]
  have hsum := congrArg (fun g : V → ℝ ↦ ∑ q : V, g q) (funext hnode)
  simp only [Finset.sum_sub_distrib] at hsum
  rw [sum_outgoingEdges_eq_sum_edgeFinset, sum_incomingEdges_eq_sum_edgeFinset,
    ← Finset.sum_sub_distrib] at hsum
  rw [Finset.sum_sub_distrib, ← hsum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Continuous Global Network Component Mass Conservation**: combining single-pipe species
conservation `∂_t d_k^α + ∂_x (c_k^α φ_k) = 0` along each pipe `[0, L_k]` with nodal Kirchhoff
component balance at every junction `q : V` proves that the total integrated rate of change of
constituent `α` mass over all pipes equals total external supply minus total external withdrawal. -/
theorem network_component_mass_integral_rate {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (geom : V × V → PipeGeometry)
    (d : V × V → Fin n → ℝ → ℝ → ℝ) (φ : V × V → ℝ → ℝ → ℝ)
    (df : V × V → ℝ → ℝ)
    (cq cqs : V → Fin n → ℝ) (Fd Fs : V → ℝ) (α : Fin n) (t : ℝ)
    (hL : ∀ k ∈ edgeFinset G, 0 ≤ (geom k).length)
    (hderiv : ∀ k ∈ edgeFinset G, ∀ x ∈ Set.Icc 0 (geom k).length,
      HasDerivAt (fun y ↦ massFraction (fun β ↦ d k β t y) α * φ k t y) (df k x) x)
    (hint : ∀ k ∈ edgeFinset G,
      IntervalIntegrable (df k) MeasureTheory.volume 0 (geom k).length)
    (hpde : ∀ k ∈ edgeFinset G, ∀ x ∈ Set.Icc 0 (geom k).length,
      deriv (fun s ↦ d k α s x) t + df k x = 0)
    (hbal : ∀ q : V, SatisfiesNodalComponentBalance G q
      (fun k ↦ (geom k).area)
      (fun k β ↦ outletValue (geom k).length (fun s y ↦ massFraction (fun γ ↦ d k γ s y) β) t)
      (fun k β ↦ inletValue (fun s y ↦ massFraction (fun γ ↦ d k γ s y) β) t)
      (fun k ↦ outletValue (geom k).length (φ k) t)
      (fun k ↦ inletValue (φ k) t)
      (cq q) (cqs q) (Fd q) (Fs q)) :
    (∑ k ∈ edgeFinset G, (geom k).area *
        ∫ x in (0 : ℝ)..(geom k).length, deriv (fun s ↦ d k α s x) t) =
      ∑ q : V, (cqs q α * Fs q - cq q α * Fd q) := by
  have hpipe : ∀ k ∈ edgeFinset G,
      (geom k).area * (∫ x in (0 : ℝ)..(geom k).length, deriv (fun s ↦ d k α s x) t) =
        (geom k).area *
          (inletValue (fun s y ↦ massFraction (fun γ ↦ d k γ s y) α) t * inletValue (φ k) t -
            outletValue (geom k).length (fun s y ↦ massFraction (fun γ ↦ d k γ s y) α) t *
              outletValue (geom k).length (φ k) t) := by
    intro k hk
    have huIcc : Set.uIcc 0 (geom k).length = Set.Icc 0 (geom k).length :=
      Set.uIcc_of_le (hL k hk)
    have hderiv_k : ∀ x ∈ Set.uIcc 0 (geom k).length,
        HasDerivAt (fun y ↦ massFraction (fun β ↦ d k β t y) α * φ k t y) (df k x) x := by
      rw [huIcc]
      exact hderiv k hk
    have hpde_k : ∀ x ∈ Set.uIcc 0 (geom k).length,
        deriv (fun s ↦ d k α s x) t + df k x = 0 := by
      rw [huIcc]
      exact hpde k hk
    rw [pipe_mass_rate_eq_inlet_sub_outlet (f := fun s y ↦
      massFraction (fun β ↦ d k β s y) α * φ k s y) hderiv_k (hint k hk) hpde_k]
    simp
  rw [Finset.sum_congr rfl hpipe]
  exact network_component_mass_balance_rate G (fun k ↦ (geom k).area)
    (fun k β ↦ outletValue (geom k).length (fun s y ↦ massFraction (fun γ ↦ d k γ s y) β) t)
    (fun k β ↦ inletValue (fun s y ↦ massFraction (fun γ ↦ d k γ s y) β) t)
    (fun k ↦ outletValue (geom k).length (φ k) t)
    (fun k ↦ inletValue (φ k) t)
    cq cqs Fd Fs hbal α

/-- Summing `network_component_mass_balance_rate` over all constituents `α : Fin n` when pipe inlet,
pipe outlet, nodal mixed, and nodal supply mass fractions sum to `1` yields global scalar mass
conservation across the pipeline network. -/
theorem network_total_mass_balance_rate {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (S : V × V → ℝ)
    (cOut cIn : V × V → Fin n → ℝ) (phiOut phiIn : V × V → ℝ)
    (cq cqs : V → Fin n → ℝ) (Fd Fs : V → ℝ)
    (hbal : ∀ q : V,
      SatisfiesNodalComponentBalance G q S cOut cIn phiOut phiIn (cq q) (cqs q) (Fd q) (Fs q))
    (hcOut : ∀ k ∈ edgeFinset G, ∑ α, cOut k α = 1)
    (hcIn : ∀ k ∈ edgeFinset G, ∑ α, cIn k α = 1)
    (hcq : ∀ q : V, ∑ α, cq q α = 1)
    (hcqs : ∀ q : V, ∑ α, cqs q α = 1) :
    (∑ k ∈ edgeFinset G, S k * (phiIn k - phiOut k)) =
      ∑ q : V, (Fs q - Fd q) := by
  have hsum := congrArg (fun g : Fin n → ℝ ↦ ∑ α : Fin n, g α)
    (funext (network_component_mass_balance_rate G S cOut cIn phiOut phiIn cq cqs Fd Fs hbal))
  have hlhs : (∑ α : Fin n, ∑ k ∈ edgeFinset G, S k * (cIn k α * phiIn k - cOut k α * phiOut k)) =
      ∑ k ∈ edgeFinset G, S k * (phiIn k - phiOut k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ α : Fin n, S k * (cIn k α * phiIn k)) = S k * phiIn k := by
      calc
        (∑ α : Fin n, S k * (cIn k α * phiIn k)) =
            S k * (∑ α : Fin n, cIn k α) * phiIn k := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = S k * phiIn k := by rw [hcIn k hk, mul_one]
    have h2 : (∑ α : Fin n, S k * (cOut k α * phiOut k)) = S k * phiOut k := by
      calc
        (∑ α : Fin n, S k * (cOut k α * phiOut k)) =
            S k * (∑ α : Fin n, cOut k α) * phiOut k := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = S k * phiOut k := by rw [hcOut k hk, mul_one]
    rw [h1, h2]
  have hrhs : (∑ α : Fin n, ∑ q : V, (cqs q α * Fs q - cq q α * Fd q)) =
      ∑ q : V, (Fs q - Fd q) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hcqs q, hcq q,
      one_mul, one_mul]
  linarith

end GlobalMassConservation

/-! ### Five-Node Benchmark Pipeline Network Instantiation -/

section BenchmarkNetwork

/-- Directed graph of the five-node, five-pipe diamond-plus-tail gas transmission benchmark network
on `Fin 5` (nodes `0..4` corresponding to `N1..N5`), with directed pipes `(0, 1)`, `(1, 2)`,
`(2, 3)`, `(1, 3)`, and `(3, 4)`. -/
def benchmarkDigraph : Digraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 4)

@[simp]
lemma benchmarkDigraph_adj (i j : Fin 5) :
    benchmarkDigraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
        (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 4) := by
  rfl

instance instDecidableRelBenchmarkDigraph : DecidableRel benchmarkDigraph.Adj := by
  intro i j
  rw [benchmarkDigraph_adj]
  infer_instance

/-- Physical pipe geometry assignment (length in meters, internal diameter in meters, and
Darcy-Weisbach friction factor) for the five-node gas transmission benchmark network. -/
def benchmarkPipeGeometry (k : Fin 5 × Fin 5) : PipeGeometry :=
  if k = (0, 1) then ⟨20000, 0.9144, 0.01⟩
  else if k = (1, 2) then ⟨70000, 0.9144, 0.01⟩
  else if k = (2, 3) then ⟨10000, 0.9144, 0.01⟩
  else if k = (1, 3) then ⟨60000, 0.6350, 0.015⟩
  else ⟨80000, 0.9144, 0.01⟩

lemma benchmarkPipeGeometry_def (k : Fin 5 × Fin 5) :
    benchmarkPipeGeometry k =
      if k = (0, 1) then ⟨20000, 0.9144, 0.01⟩
      else if k = (1, 2) then ⟨70000, 0.9144, 0.01⟩
      else if k = (2, 3) then ⟨10000, 0.9144, 0.01⟩
      else if k = (1, 3) then ⟨60000, 0.6350, 0.015⟩
      else ⟨80000, 0.9144, 0.01⟩ := by
  rfl

lemma benchmarkPipeGeometry_01 : benchmarkPipeGeometry (0, 1) = ⟨20000, 0.9144, 0.01⟩ := by
  rfl

lemma benchmarkPipeGeometry_12 : benchmarkPipeGeometry (1, 2) = ⟨70000, 0.9144, 0.01⟩ := by
  rw [benchmarkPipeGeometry_def]; simp

lemma benchmarkPipeGeometry_23 : benchmarkPipeGeometry (2, 3) = ⟨10000, 0.9144, 0.01⟩ := by
  rw [benchmarkPipeGeometry_def]; simp

lemma benchmarkPipeGeometry_13 : benchmarkPipeGeometry (1, 3) = ⟨60000, 0.6350, 0.015⟩ := by
  rw [benchmarkPipeGeometry_def]; simp

lemma benchmarkPipeGeometry_34 : benchmarkPipeGeometry (3, 4) = ⟨80000, 0.9144, 0.01⟩ := by
  rw [benchmarkPipeGeometry_def]; simp

/-- The five-node benchmark pipeline digraph has no self-loops. -/
instance instIrreflBenchmarkDigraph : Std.Irrefl benchmarkDigraph.Adj where
  irrefl i := by
    fin_cases i <;> simp

/-- Every pipe of `benchmarkDigraph` has physically admissible positive length, positive diameter,
and nonnegative friction factor, instantiating `PipeGeometry` and `PipeGeometry.IsPhysical`. -/
theorem benchmarkPipeGeometry_isPhysical (k : Fin 5 × Fin 5) :
    (benchmarkPipeGeometry k).IsPhysical := by
  rw [benchmarkPipeGeometry_def, PipeGeometry.isPhysical_iff]
  split_ifs <;> norm_num

/-- The underlying undirected graph of the five-node benchmark pipeline network is connected. -/
theorem benchmarkDigraph_connected :
    (pipelineUnderlyingGraph benchmarkDigraph).Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hreach0 : ∀ w : Fin 5, (pipelineUnderlyingGraph benchmarkDigraph).Reachable 0 w := by
    have h01 : (pipelineUnderlyingGraph benchmarkDigraph).Adj 0 1 :=
      pipelineUnderlyingGraph_adj_of_adj (by decide) (by simp)
    have h12 : (pipelineUnderlyingGraph benchmarkDigraph).Adj 1 2 :=
      pipelineUnderlyingGraph_adj_of_adj (by decide) (by simp)
    have h13 : (pipelineUnderlyingGraph benchmarkDigraph).Adj 1 3 :=
      pipelineUnderlyingGraph_adj_of_adj (by decide) (by simp)
    have h34 : (pipelineUnderlyingGraph benchmarkDigraph).Adj 3 4 :=
      pipelineUnderlyingGraph_adj_of_adj (by decide) (by simp)
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans h13.reachable
    · exact (h01.reachable.trans h13.reachable).trans h34.reachable
  exact (hreach0 u).symm.trans (hreach0 v)

/-- Joint non-vacuity witness at the diamond-merge junction `q = 3` (`N4`, where two distinct
incoming pipes `(2, 3)` and `(1, 3)` of different diameters meet pure hydrogen injection `Fs = 2`
and exit into pipe `(3, 4)`): component balance, outgoing concentration continuity, flow
complementarity, and strict interior `[0, 1]` simplex mixing all hold simultaneously for a genuine
two-gas (`n = 2`, natural gas + hydrogen) state. -/
theorem benchmark_junction_mixing_nonvacuous :
    ∃ (cOut cIn : Fin 5 × Fin 5 → Fin 2 → ℝ) (phiOut phiIn : Fin 5 × Fin 5 → ℝ)
      (cq cqs : Fin 2 → ℝ) (Fd Fs : ℝ),
      IsComplementaryNodalFlow Fd Fs ∧
      netNodalWithdrawal Fd Fs < 0 ∧
      SatisfiesNodalComponentBalance benchmarkDigraph 3
        (fun k ↦ (benchmarkPipeGeometry k).area) cOut cIn phiOut phiIn cq cqs Fd Fs ∧
      SatisfiesConcentrationContinuity benchmarkDigraph 3 cIn cq ∧
      (∑ α : Fin 2, cq α = 1) ∧
      (∀ α : Fin 2, 0 < cq α ∧ cq α < 1) := by
  let S : Fin 5 × Fin 5 → ℝ := fun k ↦ (benchmarkPipeGeometry k).area
  have hS23 : 0 < S (2, 3) := PipeGeometry.area_pos (benchmarkPipeGeometry_isPhysical (2, 3))
  have hS13 : 0 < S (1, 3) := PipeGeometry.area_pos (benchmarkPipeGeometry_isPhysical (1, 3))
  have hS34 : 0 < S (3, 4) := PipeGeometry.area_pos (benchmarkPipeGeometry_isPhysical (3, 4))
  let phiOut : Fin 5 × Fin 5 → ℝ := fun k ↦
    if k = (2, 3) then 80 / S (2, 3)
    else if k = (1, 3) then 70 / S (1, 3)
    else 0
  let phiIn : Fin 5 × Fin 5 → ℝ := fun k ↦
    if k = (3, 4) then 152 / S (3, 4) else 0
  let cOut : Fin 5 × Fin 5 → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let cqs : Fin 2 → ℝ := ![0, 1]
  let cq : Fin 2 → ℝ := ![150 / 152, 2 / 152]
  let cIn : Fin 5 × Fin 5 → Fin 2 → ℝ := fun _ ↦ cq
  refine ⟨cOut, cIn, phiOut, phiIn, cq, cqs, 0, 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨le_rfl, by norm_num, by norm_num⟩
  · norm_num [netNodalWithdrawal]
  · intro α
    have hin_set : incomingEdges benchmarkDigraph 3 = {(2, 3), (1, 3)} := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp
    have hout_set : outgoingEdges benchmarkDigraph 3 = {(3, 4)} := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp
    rw [hin_set, hout_set, Finset.sum_pair (by decide), Finset.sum_singleton]
    have h1 : S (2, 3) * (80 / S (2, 3)) = 80 := mul_div_cancel₀ 80 hS23.ne'
    have h2 : S (1, 3) * (70 / S (1, 3)) = 70 := mul_div_cancel₀ 70 hS13.ne'
    have h3 : S (3, 4) * (152 / S (3, 4)) = 152 := mul_div_cancel₀ 152 hS34.ne'
    fin_cases α <;> simp [cOut, cIn, cq, cqs, phiOut, phiIn] <;> linarith
  · intro k _ α
    rfl
  · simp [Fin.sum_univ_two, cq]
    norm_num
  · intro α
    fin_cases α <;> simp [cq] <;> norm_num

end BenchmarkNetwork

end Papers.arxiv_2404_04451
