module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobrick, Florian G. Martin,
   "Well-posedness and long-term behaviour of buffered flows in infinite networks",
   arXiv:2404.14090, https://arxiv.org/abs/2404.14090. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuity
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Normed.Lp.ProdLp
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.MeasureTheory.Function.Lp.Order

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Buffered Network Model, Incidence Operators, and AL State Space

This module formalizes the buffered network flow model, incidence and transposed adjacency
operators on $\ell^1$, diagonal-perturbation invertibility, and the canonical abstract-$L$ state
space from Alexander Dobrick and Florian G. Martin,
*Well-posedness and long-term behaviour of buffered flows in infinite networks*
(`arXiv:2404.14090`):

1. **Buffered network data and edge-length rescaling (`BufferedNetwork`)**: loopless,
   out-locally-finite, non-degenerate countable directed graphs partitioned into unbuffered
   (`Unbuf`) and nonempty buffered (`Buf`) vertices, normalized routing weights $w_{ve}$,
   uniformly positive and $W^{1,1}$-bounded Sobolev edge velocities $c_e \in W^{1,1}((0, 1))$
   with boundary evaluations `velZero` and `velOne`, buffer rates $k_v > 0$, and the edge-length
   normalization `rescaleLength` ($\widetilde{c_e} = l_e c_e$).
2. **Incidence matrices and column-stochastic $\ell^1$ operators**: $\Phi^-$, $\Phi^+$,
   $\Phi_w^-$, block restrictions, transposed weighted adjacency matrices
   $\mathbb{B}_{\mathrm{NB}}$, $\mathbb{B}_{\mathrm{B}}$, and $\mathbb{B}$, and operators
   `adjOpNB`, `adjOpB`, `inflowOpB`, and `adjOp` satisfying
   $\mathbb{B} = \mathbb{B}_{\mathrm{NB}} + \mathbb{B}_{\mathrm{B}} (\Phi^+)_{\mathrm{B}}$ and
   $\|\mathbb{B}\| = 1$.
3. **Diagonal operators on $\ell^1$ and Neumann-series invertibility**: `diagL1` and
   invertibility of $\mathrm{diag}(f) - T$ when $\|T\| < \inf_i f_i$
   (`isUnit_diagL1_sub_of_norm_lt_sInf`).
4. **Canonical AL state space (`StateSpace`) and KB-space structure**: `EdgeFuncSpace`,
   `StateSpace`, `isKBSpace_of_hasALNorm`, and `norm_stateSpace_eq`.

## Main declarations

- `Papers.«arxiv-2404.14090».BufferedNetwork`,
  `Papers.«arxiv-2404.14090».BufferedNetwork.Edge`,
  `Papers.«arxiv-2404.14090».BufferedNetwork.Buf`,
  `Papers.«arxiv-2404.14090».BufferedNetwork.Unbuf`,
  `Papers.«arxiv-2404.14090».BufferedNetwork.velZero`,
  `Papers.«arxiv-2404.14090».BufferedNetwork.velOne`,
  `Papers.«arxiv-2404.14090».BufferedNetwork.rescaleLength`
- `Papers.«arxiv-2404.14090».BufferedNetwork.outgoingIncidence`,
  `Papers.«arxiv-2404.14090».BufferedNetwork.incomingIncidence`,
  `Papers.«arxiv-2404.14090».BufferedNetwork.weightedOutgoingIncidence`,
  `Papers.«arxiv-2404.14090».BufferedNetwork.adjMatrixNB`,
  `Papers.«arxiv-2404.14090».BufferedNetwork.adjMatrixB`,
  `Papers.«arxiv-2404.14090».BufferedNetwork.adjMatrix`,
  `Papers.«arxiv-2404.14090».BufferedNetwork.adjOpNB`,
  `Papers.«arxiv-2404.14090».BufferedNetwork.adjOpB`,
  `Papers.«arxiv-2404.14090».BufferedNetwork.inflowOpB`,
  `Papers.«arxiv-2404.14090».BufferedNetwork.adjOp`,
  `Papers.«arxiv-2404.14090».BufferedNetwork.adjOp_eq_add_comp`
- `Papers.«arxiv-2404.14090».diagL1`,
  `Papers.«arxiv-2404.14090».bddBelow_range_lp_infty`,
  `Papers.«arxiv-2404.14090».isUnit_diagL1_sub_of_norm_lt_sInf`
- `Papers.«arxiv-2404.14090».EdgeFuncSpace`,
  `Papers.«arxiv-2404.14090».edgeFuncSpace_eq_lp_Icc`,
  `Papers.«arxiv-2404.14090».StateSpace`,
  `Papers.«arxiv-2404.14090».isKBSpace_of_hasALNorm`,
  `Papers.«arxiv-2404.14090».norm_stateSpace_eq`

## Source correspondence

- Section 2 (`\label{section:a-model-for-a-buffered-transport-problem-on-a-graph}`), lines 188–314,
  and Section 4 normalization, lines 461–478: `BufferedNetwork`, `outgoingIncidence`
  (`\label{def:outgoing-incidence-matrix}`), `incomingIncidence`
  (`\label{def:incoming-incidence-matrix}`), `weightedOutgoingIncidence`, `adjMatrixNB`,
  `adjMatrixB`, `adjMatrix`, `adjOpNB`, `adjOpB`, `inflowOpB`, `adjOp`, `rescaleLength`,
  `EdgeFuncSpace`, `StateSpace`, `isKBSpace_of_hasALNorm`, `norm_stateSpace_eq`.
- Lemma 4.2 (`\label{lemma:bounded-below}`), lines 575–595: `diagL1`,
  `isUnit_diagL1_sub_of_norm_lt_sInf`.
-/

@[expose] public section

namespace Papers.arxiv_2404_14090

open Filter MeasureTheory Metric Relation Set Topology
open scoped ENNReal NNReal

private instance instIsFiniteMeasureUnitIoo :
    IsFiniteMeasure (volume.restrict
      ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-! ### 1. Buffered Network Structure, Neighborhood Finiteness, and Edge Velocities -/

/-- A buffered transport network on a countable, nonempty vertex type `V`, normalized to unit edge
lengths (`[0, 1]`) and bundling the standing graph, weight, Sobolev velocity, and buffer-rate
assumptions of the model. -/
structure BufferedNetwork (V : Type*) [Nonempty V] [Countable V] where
  /-- Underlying directed graph of the network. -/
  graph : Digraph V
  /-- Absence of self-loops (`e = (v₁, v₂)` satisfies `v₁ ≠ v₂`). -/
  loopless : graph.IsLoopless
  /-- Local finiteness of outgoing arcs at every vertex. -/
  locallyFiniteOut : ∀ v : V, (graph.outNeighborSet v).Finite
  /-- Every vertex has at least one incoming arc. -/
  hasIncoming : ∀ v : V, (graph.inNeighborSet v).Nonempty
  /-- Every vertex has at least one outgoing arc. -/
  hasOutgoing : ∀ v : V, (graph.outNeighborSet v).Nonempty
  /-- Subset `B ⊆ V` of vertices equipped with mass buffers. -/
  buffered : Set V
  /-- Existence of at least one buffered vertex (`B ≠ ∅`). -/
  buffered_nonempty : buffered.Nonempty
  /-- Outgoing routing weights `w_{v e}` indexed by vertices and directed arcs. -/
  weight : V → ↥graph.arcSet → ℝ
  /-- Routing weight `w_{v e}` vanishes whenever `v` is not the tail of `e`. -/
  weight_eq_zero_of_ne_tail : ∀ (v : V) (e : ↥graph.arcSet), v ≠ e.1.1 → weight v e = 0
  /-- Routing weight `w_{v e}` is strictly positive when `v` is the tail of `e`. -/
  weight_pos_of_eq_tail : ∀ e : ↥graph.arcSet, 0 < weight e.1.1 e
  /-- Every routing weight is bounded above by `1`. -/
  weight_le_one : ∀ (v : V) (e : ↥graph.arcSet), weight v e ≤ 1
  /-- Conservation of mass at each vertex: outgoing weights sum to `1`. -/
  tsum_weight_eq_one : ∀ v : V, ∑' e : ↥graph.arcSet, weight v e = 1
  /-- Position-dependent transport velocity profile `c_e ∈ W^{1,1}((0, 1))` on each arc. -/
  vel : ↥graph.arcSet → TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 1
  /-- Uniform positive lower bound `c_min` for all edge velocities. -/
  cMin : ℝ
  /-- Uniform upper bound `c_max` for all edge velocities. -/
  cMax : ℝ
  /-- Uniform `W^{1,1}((0, 1))` norm bound across all edge velocities. -/
  w11Bound : ℝ
  /-- Strict positivity of the uniform velocity lower bound `c_min`. -/
  cMin_pos : 0 < cMin
  /-- Pointwise lower bound `c_min ≤ c_e(x)` for the continuous representative on `[0, 1]`. -/
  cMin_le_vel : ∀ (e : ↥graph.arcSet) (x : Icc (0 : ℝ) 1),
    cMin ≤ TauCeti.W1p.intervalRepresentativeL zero_lt_one (vel e) x
  /-- Pointwise upper bound `c_e(x) ≤ c_max` for the continuous representative on `[0, 1]`. -/
  vel_le_cMax : ∀ (e : ↥graph.arcSet) (x : Icc (0 : ℝ) 1),
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (vel e) x ≤ cMax
  /-- Uniform Sobolev norm bound `‖c_e‖_{W^{1,1}} ≤ w11Bound`. -/
  norm_vel_le : ∀ e : ↥graph.arcSet, ‖vel e‖ ≤ w11Bound
  /-- Proportional release rate `k_v > 0` at each buffered vertex `v ∈ B`. -/
  rate : ↥buffered → ℝ
  /-- Strict positivity of every buffer release rate. -/
  rate_pos : ∀ v : ↥buffered, 0 < rate v

namespace BufferedNetwork

section BasicAPI

variable {V : Type*} [Nonempty V] [Countable V] (net : BufferedNetwork V)

/-- Complementary set `N = V \ B` of vertices without a buffer. -/
abbrev unbuffered : Set V := net.bufferedᶜ
/-- Type `E` of directed edges (arcs) of `net`. -/
abbrev Edge : Type _ := ↥net.graph.arcSet
/-- Subtype `B` of buffered vertices of `net`. -/
abbrev Buf : Type _ := ↥net.buffered
/-- Subtype `N` of unbuffered vertices of `net`. -/
abbrev Unbuf : Type _ := ↥net.bufferedᶜ
/-- Tail (starting vertex `v₁`, at `x = 1`) of a directed edge `e = (v₁, v₂)`. -/
abbrev tail (e : net.Edge) : V := e.1.1
/-- Head (ending vertex `v₂`, at `x = 0`) of a directed edge `e = (v₁, v₂)`. -/
abbrev head (e : net.Edge) : V := e.1.2

theorem unbuffered_def : net.unbuffered = net.bufferedᶜ := rfl

@[grind =]
theorem mem_unbuffered_iff {v : V} : v ∈ net.unbuffered ↔ v ∉ net.buffered := Iff.rfl

theorem disjoint_unbuffered_buffered : Disjoint net.unbuffered net.buffered := disjoint_compl_left

theorem unbuffered_union_buffered : net.unbuffered ∪ net.buffered = Set.univ :=
  compl_union_self net.buffered

@[simp, grind =] theorem tail_def (e : net.Edge) : net.tail e = e.1.1 := rfl
@[simp, grind =] theorem head_def (e : net.Edge) : net.head e = e.1.2 := rfl

/-- Every edge of `net` is a directed adjacency from its tail to its head. -/
theorem adj_tail_head (e : net.Edge) : net.graph.Adj (net.tail e) (net.head e) := e.2

/-- The tail and head of any edge in `net` are distinct vertices. -/
theorem tail_ne_head (e : net.Edge) : net.tail e ≠ net.head e := net.loopless.ne_of_adj e.2

instance instNonemptyEdge : Nonempty net.Edge := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀, hw₀⟩ := net.hasOutgoing v₀
  exact ⟨⟨(v₀, w₀), hw₀⟩⟩

/-- Every buffered network has at least two distinct vertices. -/
theorem nontrivial_vertex (net : BufferedNetwork V) : Nontrivial V := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨v₁, hv₁⟩ := net.hasOutgoing v₀
  exact ⟨v₀, v₁, net.loopless.ne_of_adj hv₁⟩

/-- Every buffered network has at least two distinct directed edges. -/
instance instNontrivialEdge : Nontrivial net.Edge := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨v₁, hv₁⟩ := net.hasOutgoing v₀
  obtain ⟨v₂, hv₂⟩ := net.hasOutgoing v₁
  refine ⟨⟨(v₀, v₁), hv₁⟩, ⟨(v₁, v₂), hv₂⟩, fun h ↦ ?_⟩
  exact net.loopless.ne_of_adj hv₁ (congrArg (fun e : net.Edge ↦ e.1.1) h)

instance instCountableEdge : Countable net.Edge := inferInstance
instance instNonemptyBuf : Nonempty net.Buf := net.buffered_nonempty.to_subtype
instance instCountableBuf : Countable net.Buf := inferInstance
instance instCountableUnbuf : Countable net.Unbuf := inferInstance

/-- Each vertex `v : V` is the tail of only finitely many edges in `net`. -/
theorem finite_edge_tail_eq (v : V) : {e : net.Edge | net.tail e = v}.Finite := by
  have _ : Finite ↥(net.graph.outNeighborSet v) := (net.locallyFiniteOut v).to_subtype
  let f : {e : net.Edge | net.tail e = v} → ↥(net.graph.outNeighborSet v) :=
    fun ⟨⟨⟨u, w⟩, huw⟩, (htv : u = v)⟩ ↦
      ⟨w, by rw [Digraph.mem_outNeighborSet_iff, ← htv]; exact huw⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨⟨u₁, w₁⟩, _⟩, rfl⟩ ⟨⟨⟨u₂, w₂⟩, _⟩, hu₂⟩ hfw
    change u₂ = u₁ at hu₂
    have hw : w₁ = w₂ := congrArg Subtype.val hfw
    subst hu₂ hw; rfl
  exact @Set.toFinite _ _ (Finite.of_injective f hinj)

/-- Every routing weight in `net` is nonnegative. -/
theorem weight_nonneg (v : V) (e : net.Edge) : 0 ≤ net.weight v e := by
  by_cases h : v = net.tail e
  · exact h ▸ (net.weight_pos_of_eq_tail e).le
  · rw [net.weight_eq_zero_of_ne_tail v e h]

/-- Routing weight `w_{v e}` is nonzero if and only if `v` is the tail of `e`. -/
theorem weight_ne_zero_iff {v : V} {e : net.Edge} : net.weight v e ≠ 0 ↔ v = net.tail e :=
  ⟨fun hne ↦ by_contra fun h ↦ hne (net.weight_eq_zero_of_ne_tail v e h),
    fun h ↦ h ▸ (net.weight_pos_of_eq_tail e).ne'⟩

/-- Routing weight `w_{v e}` is strictly positive if and only if `v` is the tail of `e`. -/
theorem weight_pos_iff {v : V} {e : net.Edge} : 0 < net.weight v e ↔ v = net.tail e :=
  ⟨fun h ↦ net.weight_ne_zero_iff.mp h.ne', fun h ↦ h ▸ net.weight_pos_of_eq_tail e⟩

theorem finite_support_weight (v : V) : (Function.support (net.weight v)).Finite :=
  (net.finite_edge_tail_eq v).subset fun _ he ↦ (net.weight_ne_zero_iff.mp he).symm

/-- Outgoing weights from any vertex `v : V` form a summable family over `net.Edge`. -/
theorem summable_weight (v : V) : Summable (net.weight v) := by
  classical
  exact summable_of_ne_finset_zero (s := (net.finite_support_weight v).toFinset) fun e he ↦
    Function.notMem_support.mp fun hmem ↦ he ((net.finite_support_weight v).mem_toFinset.mpr hmem)

theorem hasSum_weight (v : V) : HasSum (net.weight v) 1 :=
  net.tsum_weight_eq_one v ▸ (net.summable_weight v).hasSum

@[simp]
theorem tsum_weight_vertex (e : net.Edge) :
    (∑' v : V, net.weight v e) = net.weight (net.tail e) e :=
  tsum_eq_single (net.tail e) fun v hv ↦ net.weight_eq_zero_of_ne_tail v e hv

/-- Continuous representative on `[0, 1]` of the Sobolev velocity `net.vel e`. -/
noncomputable def velRep (e : net.Edge) : C(Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one (net.vel e)

theorem velRep_def (e : net.Edge) :
    net.velRep e = TauCeti.W1p.intervalRepresentativeL zero_lt_one (net.vel e) := rfl

/-- Velocity `c_e(0)` at the head endpoint `x = 0` of edge `e`. -/
noncomputable def velZero (e : net.Edge) : ℝ := net.velRep e ⟨0, left_mem_Icc.mpr zero_le_one⟩

/-- Velocity `c_e(1)` at the tail endpoint `x = 1` of edge `e`. -/
noncomputable def velOne (e : net.Edge) : ℝ := net.velRep e ⟨1, right_mem_Icc.mpr zero_le_one⟩

theorem velZero_def (e : net.Edge) :
    net.velZero e =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one (net.vel e)
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ := rfl

theorem velOne_def (e : net.Edge) :
    net.velOne e =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one (net.vel e)
        ⟨1, right_mem_Icc.mpr zero_le_one⟩ := rfl

theorem cMin_le_velZero (e : net.Edge) : net.cMin ≤ net.velZero e :=
  net.cMin_le_vel e ⟨0, left_mem_Icc.mpr zero_le_one⟩

theorem velZero_le_cMax (e : net.Edge) : net.velZero e ≤ net.cMax :=
  net.vel_le_cMax e ⟨0, left_mem_Icc.mpr zero_le_one⟩

theorem velZero_pos (e : net.Edge) : 0 < net.velZero e :=
  net.cMin_pos.trans_le (net.cMin_le_velZero e)

theorem cMin_le_velOne (e : net.Edge) : net.cMin ≤ net.velOne e :=
  net.cMin_le_vel e ⟨1, right_mem_Icc.mpr zero_le_one⟩

theorem velOne_le_cMax (e : net.Edge) : net.velOne e ≤ net.cMax :=
  net.vel_le_cMax e ⟨1, right_mem_Icc.mpr zero_le_one⟩

theorem velOne_pos (e : net.Edge) : 0 < net.velOne e :=
  net.cMin_pos.trans_le (net.cMin_le_velOne e)

theorem cMin_le_cMax : net.cMin ≤ net.cMax := by
  obtain ⟨e⟩ := (inferInstance : Nonempty net.Edge)
  exact (net.cMin_le_velZero e).trans (net.velZero_le_cMax e)

theorem cMax_pos : 0 < net.cMax := net.cMin_pos.trans_le net.cMin_le_cMax

theorem w11Bound_nonneg : 0 ≤ net.w11Bound := by
  obtain ⟨e⟩ := (inferInstance : Nonempty net.Edge)
  exact (norm_nonneg (net.vel e)).trans (net.norm_vel_le e)

/-- Rescale edge velocities by uniformly positive, bounded edge lengths `l_e ∈ [lMin, lMax]` via
`c̃_e = l_e • c_e`, normalizing general edge lengths `[0, l_e]` to `[0, 1]`. -/
noncomputable def rescaleLength (len : net.Edge → ℝ) (lMin lMax : ℝ)
    (hlMin : 0 < lMin) (hle_min : ∀ e, lMin ≤ len e) (hle_max : ∀ e, len e ≤ lMax) :
    BufferedNetwork V where
  graph := net.graph
  loopless := net.loopless
  locallyFiniteOut := net.locallyFiniteOut
  hasIncoming := net.hasIncoming
  hasOutgoing := net.hasOutgoing
  buffered := net.buffered
  buffered_nonempty := net.buffered_nonempty
  weight := net.weight
  weight_eq_zero_of_ne_tail := net.weight_eq_zero_of_ne_tail
  weight_pos_of_eq_tail := net.weight_pos_of_eq_tail
  weight_le_one := net.weight_le_one
  tsum_weight_eq_one := net.tsum_weight_eq_one
  vel e := len e • net.vel e
  cMin := lMin * net.cMin
  cMax := lMax * net.cMax
  w11Bound := lMax * net.w11Bound
  cMin_pos := by exact mul_pos hlMin net.cMin_pos
  cMin_le_vel e x := by
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_le_mul (hle_min e) (net.cMin_le_vel e x) net.cMin_pos.le
      (hlMin.le.trans (hle_min e))
  vel_le_cMax e x := by
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_le_mul (hle_max e) (net.vel_le_cMax e x)
      (net.cMin_pos.le.trans (net.cMin_le_vel e x))
      (hlMin.le.trans ((hle_min e).trans (hle_max e)))
  norm_vel_le e := by
    rw [norm_smul, Real.norm_of_nonneg (hlMin.le.trans (hle_min e))]
    exact mul_le_mul (hle_max e) (net.norm_vel_le e) (norm_nonneg _)
      (hlMin.le.trans ((hle_min e).trans (hle_max e)))
  rate := net.rate
  rate_pos := net.rate_pos

@[simp]
theorem velRep_rescaleLength (len : net.Edge → ℝ) (lMin lMax : ℝ)
    (hlMin : 0 < lMin) (hle_min : ∀ e, lMin ≤ len e) (hle_max : ∀ e, len e ≤ lMax)
    (e : net.Edge) (x : Icc (0 : ℝ) 1) :
    (net.rescaleLength len lMin lMax hlMin hle_min hle_max).velRep e x =
      len e * net.velRep e x := by
  change TauCeti.W1p.intervalRepresentativeL zero_lt_one (len e • net.vel e) x = _
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]; rfl

@[simp]
theorem velZero_rescaleLength (len : net.Edge → ℝ) (lMin lMax : ℝ)
    (hlMin : 0 < lMin) (hle_min : ∀ e, lMin ≤ len e) (hle_max : ∀ e, len e ≤ lMax)
    (e : net.Edge) :
    (net.rescaleLength len lMin lMax hlMin hle_min hle_max).velZero e = len e * net.velZero e :=
  net.velRep_rescaleLength len lMin lMax hlMin hle_min hle_max e _

@[simp]
theorem velOne_rescaleLength (len : net.Edge → ℝ) (lMin lMax : ℝ)
    (hlMin : 0 < lMin) (hle_min : ∀ e, lMin ≤ len e) (hle_max : ∀ e, len e ≤ lMax)
    (e : net.Edge) :
    (net.rescaleLength len lMin lMax hlMin hle_min hle_max).velOne e = len e * net.velOne e :=
  net.velRep_rescaleLength len lMin lMax hlMin hle_min hle_max e _

end BasicAPI

/-! ### 2. Incidence Matrices, Weighted Transposed Adjacency Matrices, and `ℓ¹` Operators -/

section IncidenceAndAdjacency

variable {V : Type*} [Nonempty V] [Countable V] (net : BufferedNetwork V)

/-- Outgoing incidence matrix `Φ⁻_{v e}`, equal to `1` if `v` is the tail of `e` and `0` otherwise.
-/
noncomputable def outgoingIncidence (v : V) (e : net.Edge) : ℝ :=
  @ite ℝ (v = net.tail e) (Classical.propDecidable _) 1 0

theorem outgoingIncidence_def (v : V) (e : net.Edge) :
    net.outgoingIncidence v e = @ite ℝ (v = net.tail e) (Classical.propDecidable _) 1 0 := rfl

theorem outgoingIncidence_of_eq {v : V} {e : net.Edge} (h : v = net.tail e) :
    net.outgoingIncidence v e = 1 := by
  classical
  rw [outgoingIncidence_def]
  exact ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

theorem outgoingIncidence_of_ne {v : V} {e : net.Edge} (h : v ≠ net.tail e) :
    net.outgoingIncidence v e = 0 := by
  classical
  rw [outgoingIncidence_def]
  exact ite_eq_right_iff.mpr fun heq ↦ (h heq).elim

@[simp, grind =]
theorem outgoingIncidence_tail (e : net.Edge) : net.outgoingIncidence (net.tail e) e = 1 :=
  net.outgoingIncidence_of_eq rfl

theorem outgoingIncidence_nonneg (v : V) (e : net.Edge) : 0 ≤ net.outgoingIncidence v e := by
  rw [outgoingIncidence_def]; split_ifs <;> norm_num

@[simp]
theorem tsum_outgoingIncidence_eq_one (e : net.Edge) :
    (∑' v : V, net.outgoingIncidence v e) = 1 := by
  rw [tsum_eq_single (net.tail e) fun v hv ↦ net.outgoingIncidence_of_ne hv,
    net.outgoingIncidence_tail]

/-- Incoming incidence matrix `Φ⁺_{v e}`, equal to `1` if `v` is the head of `e` and `0` otherwise.
-/
noncomputable def incomingIncidence (v : V) (e : net.Edge) : ℝ :=
  @ite ℝ (v = net.head e) (Classical.propDecidable _) 1 0

theorem incomingIncidence_def (v : V) (e : net.Edge) :
    net.incomingIncidence v e = @ite ℝ (v = net.head e) (Classical.propDecidable _) 1 0 := rfl

theorem incomingIncidence_of_eq {v : V} {e : net.Edge} (h : v = net.head e) :
    net.incomingIncidence v e = 1 := by
  classical
  rw [incomingIncidence_def]
  exact ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

theorem incomingIncidence_of_ne {v : V} {e : net.Edge} (h : v ≠ net.head e) :
    net.incomingIncidence v e = 0 := by
  classical
  rw [incomingIncidence_def]
  exact ite_eq_right_iff.mpr fun heq ↦ (h heq).elim

@[simp, grind =]
theorem incomingIncidence_head (e : net.Edge) : net.incomingIncidence (net.head e) e = 1 :=
  net.incomingIncidence_of_eq rfl

theorem incomingIncidence_nonneg (v : V) (e : net.Edge) : 0 ≤ net.incomingIncidence v e := by
  rw [incomingIncidence_def]; split_ifs <;> norm_num

@[simp]
theorem tsum_incomingIncidence_eq_one (e : net.Edge) :
    (∑' v : V, net.incomingIncidence v e) = 1 := by
  rw [tsum_eq_single (net.head e) fun v hv ↦ net.incomingIncidence_of_ne hv,
    net.incomingIncidence_head]

/-- Unbuffered block `(Φ⁻)_{NB}` of the outgoing incidence matrix. -/
noncomputable def outgoingIncidenceNB (v : net.Unbuf) (e : net.Edge) : ℝ :=
  net.outgoingIncidence v.1 e

/-- Buffered block `(Φ⁻)_B` of the outgoing incidence matrix. -/
noncomputable def outgoingIncidenceB (v : net.Buf) (e : net.Edge) : ℝ :=
  net.outgoingIncidence v.1 e

/-- Unbuffered block `(Φ⁺)_{NB}` of the incoming incidence matrix. -/
noncomputable def incomingIncidenceNB (v : net.Unbuf) (e : net.Edge) : ℝ :=
  net.incomingIncidence v.1 e

/-- Buffered block `(Φ⁺)_B` of the incoming incidence matrix. -/
noncomputable def incomingIncidenceB (v : net.Buf) (e : net.Edge) : ℝ :=
  net.incomingIncidence v.1 e

@[simp, grind =] theorem outgoingIncidenceNB_apply (v : net.Unbuf) (e : net.Edge) :
    net.outgoingIncidenceNB v e = net.outgoingIncidence v.1 e := rfl
@[simp, grind =] theorem outgoingIncidenceB_apply (v : net.Buf) (e : net.Edge) :
    net.outgoingIncidenceB v e = net.outgoingIncidence v.1 e := rfl
@[simp, grind =] theorem incomingIncidenceNB_apply (v : net.Unbuf) (e : net.Edge) :
    net.incomingIncidenceNB v e = net.incomingIncidence v.1 e := rfl
@[simp, grind =] theorem incomingIncidenceB_apply (v : net.Buf) (e : net.Edge) :
    net.incomingIncidenceB v e = net.incomingIncidence v.1 e := rfl

/-- Weighted outgoing incidence matrix `(Φ_w^-)_{v e}`, equal to `w_{v e}` when `v = tail e` and `0`
otherwise. -/
noncomputable def weightedOutgoingIncidence (v : V) (e : net.Edge) : ℝ :=
  @ite ℝ (v = net.tail e) (Classical.propDecidable _) (net.weight v e) 0

theorem weightedOutgoingIncidence_def (v : V) (e : net.Edge) :
    net.weightedOutgoingIncidence v e =
      @ite ℝ (v = net.tail e) (Classical.propDecidable _) (net.weight v e) 0 := rfl

@[simp, grind =]
theorem weightedOutgoingIncidence_eq_weight (v : V) (e : net.Edge) :
    net.weightedOutgoingIncidence v e = net.weight v e := by
  rw [weightedOutgoingIncidence_def]
  split_ifs with h
  · rfl
  · exact (net.weight_eq_zero_of_ne_tail v e h).symm

/-- Unbuffered block `(Φ_w^-)_{NB}` of the weighted outgoing incidence matrix. -/
noncomputable def weightedOutgoingIncidenceNB (v : net.Unbuf) (e : net.Edge) : ℝ :=
  net.weightedOutgoingIncidence v.1 e

/-- Buffered block `(Φ_w^-)_B` of the weighted outgoing incidence matrix. -/
noncomputable def weightedOutgoingIncidenceB (v : net.Buf) (e : net.Edge) : ℝ :=
  net.weightedOutgoingIncidence v.1 e

@[simp, grind =] theorem weightedOutgoingIncidenceNB_apply (v : net.Unbuf) (e : net.Edge) :
    net.weightedOutgoingIncidenceNB v e = net.weight v.1 e :=
  net.weightedOutgoingIncidence_eq_weight v.1 e

@[simp, grind =] theorem weightedOutgoingIncidenceB_apply (v : net.Buf) (e : net.Edge) :
    net.weightedOutgoingIncidenceB v e = net.weight v.1 e :=
  net.weightedOutgoingIncidence_eq_weight v.1 e

/-- Unbuffered transposed weighted adjacency matrix `𝔹_{NB} = ((Φ_w^-)_{NB})^T (Φ^+)_{NB}`. -/
noncomputable def adjMatrixNB (e k : net.Edge) : ℝ :=
  ∑' v : net.Unbuf, net.weightedOutgoingIncidenceNB v e * net.incomingIncidenceNB v k

/-- Buffered transposed weighted outgoing matrix `𝔹_B = ((Φ_w^-)_B)^T`. -/
noncomputable def adjMatrixB (e : net.Edge) (v : net.Buf) : ℝ :=
  net.weightedOutgoingIncidenceB v e

/-- Weighted transposed adjacency matrix `𝔹 = (Φ_w^-)^T Φ^+`, with `(e, k)`-entry `w_{head k, e}`
when `head k = tail e` and `0` otherwise. -/
noncomputable def adjMatrix (e k : net.Edge) : ℝ :=
  @ite ℝ (net.head k = net.tail e) (Classical.propDecidable _) (net.weight (net.head k) e) 0

theorem adjMatrixNB_def (e k : net.Edge) :
    net.adjMatrixNB e k =
      ∑' v : net.Unbuf, net.weightedOutgoingIncidenceNB v e * net.incomingIncidenceNB v k := rfl

theorem adjMatrixB_def (e : net.Edge) (v : net.Buf) :
    net.adjMatrixB e v = net.weightedOutgoingIncidenceB v e := rfl

theorem adjMatrix_def (e k : net.Edge) :
    net.adjMatrix e k =
      @ite ℝ (net.head k = net.tail e) (Classical.propDecidable _)
        (net.weight (net.head k) e) 0 := rfl

@[simp, grind =]
theorem adjMatrixB_eq_weight (e : net.Edge) (v : net.Buf) :
    net.adjMatrixB e v = net.weight v.1 e :=
  net.weightedOutgoingIncidenceB_apply v e

@[simp, grind =]
theorem adjMatrix_eq_weight_head (e k : net.Edge) :
    net.adjMatrix e k = net.weight (net.head k) e := by
  rw [adjMatrix_def]
  split_ifs with h
  · rfl
  · exact (net.weight_eq_zero_of_ne_tail (net.head k) e h).symm

/-- Matrix product representation `𝔹_{e k} = ∑' v : V, (Φ_w^-)_{v e} Φ^+_{v k}`. -/
theorem adjMatrix_eq_tsum (e k : net.Edge) :
    net.adjMatrix e k =
      ∑' v : V, net.weightedOutgoingIncidence v e * net.incomingIncidence v k := by
  rw [tsum_eq_single (net.head k) fun v hv ↦ by rw [net.incomingIncidence_of_ne hv, mul_zero]]
  simp

theorem adjMatrixNB_eq_ite (e k : net.Edge) :
    net.adjMatrixNB e k =
      @ite ℝ (net.head k ∈ net.buffered) (Classical.propDecidable _)
        0 (net.weight (net.head k) e) := by
  rw [adjMatrixNB_def]
  split_ifs with hbuf
  · refine (tsum_congr fun v ↦ ?_).trans tsum_zero
    have hne : v.1 ≠ net.head k := fun heq ↦ v.2 (heq ▸ hbuf)
    rw [incomingIncidenceNB_apply, net.incomingIncidence_of_ne hne, mul_zero]
  · let v₀ : net.Unbuf := ⟨net.head k, hbuf⟩
    rw [tsum_eq_single v₀ fun v hv ↦ ?_]
    · simp [v₀]
    · rw [incomingIncidenceNB_apply,
        net.incomingIncidence_of_ne (fun heq ↦ hv (Subtype.ext heq)), mul_zero]

theorem tsum_adjMatrixB_mul_incomingIncidence (e k : net.Edge) :
    (∑' v : net.Buf, net.adjMatrixB e v * net.incomingIncidence v.1 k) =
      @ite ℝ (net.head k ∈ net.buffered) (Classical.propDecidable _)
        (net.weight (net.head k) e) 0 := by
  split_ifs with hbuf
  · let v₀ : net.Buf := ⟨net.head k, hbuf⟩
    rw [tsum_eq_single v₀ fun v hv ↦ ?_]
    · simp [v₀]
    · rw [net.incomingIncidence_of_ne (fun heq ↦ hv (Subtype.ext heq)), mul_zero]
  · exact (tsum_congr fun v ↦ by
      rw [net.incomingIncidence_of_ne (fun heq ↦ hbuf (heq ▸ v.2)), mul_zero]).trans tsum_zero

/-- Block decomposition `𝔹 = 𝔹_{NB} + 𝔹_B (Φ^+)_B` at the matrix-entry level. -/
theorem adjMatrix_eq_adjMatrixNB_add_tsum (e k : net.Edge) :
    net.adjMatrix e k =
      net.adjMatrixNB e k +
        ∑' v : net.Buf, net.adjMatrixB e v * net.incomingIncidence v.1 k := by
  rw [net.adjMatrix_eq_weight_head, net.adjMatrixNB_eq_ite,
    net.tsum_adjMatrixB_mul_incomingIncidence]
  split_ifs <;> ring

theorem adjMatrix_nonneg (e k : net.Edge) : 0 ≤ net.adjMatrix e k :=
  net.adjMatrix_eq_weight_head e k ▸ net.weight_nonneg _ _

theorem adjMatrixNB_nonneg (e k : net.Edge) : 0 ≤ net.adjMatrixNB e k := by
  rw [net.adjMatrixNB_eq_ite]
  split_ifs
  · exact le_rfl
  · exact net.weight_nonneg _ _

theorem adjMatrixB_nonneg (e : net.Edge) (v : net.Buf) : 0 ≤ net.adjMatrixB e v :=
  net.adjMatrixB_eq_weight e v ▸ net.weight_nonneg _ _

theorem adjMatrixNB_le_adjMatrix (e k : net.Edge) : net.adjMatrixNB e k ≤ net.adjMatrix e k := by
  rw [net.adjMatrix_eq_adjMatrixNB_add_tsum]
  refine le_add_of_nonneg_right ?_
  rw [net.tsum_adjMatrixB_mul_incomingIncidence]
  split_ifs
  · exact net.weight_nonneg _ _
  · exact le_rfl

theorem summable_adjMatrix_col (k : net.Edge) : Summable (fun e ↦ net.adjMatrix e k) := by
  simp_rw [net.adjMatrix_eq_weight_head]; exact net.summable_weight (net.head k)

/-- Column-stochasticity `∑' e, 𝔹_{e k} = 1` of the transposed weighted adjacency matrix. -/
theorem tsum_adjMatrix_col (k : net.Edge) : (∑' e : net.Edge, net.adjMatrix e k) = 1 := by
  simp_rw [net.adjMatrix_eq_weight_head]; exact net.tsum_weight_eq_one (net.head k)

theorem summable_adjMatrixNB_col (k : net.Edge) : Summable (fun e ↦ net.adjMatrixNB e k) :=
  Summable.of_nonneg_of_le (fun e ↦ net.adjMatrixNB_nonneg e k)
    (fun e ↦ net.adjMatrixNB_le_adjMatrix e k) (net.summable_adjMatrix_col k)

theorem tsum_adjMatrixNB_col_le_one (k : net.Edge) :
    (∑' e : net.Edge, net.adjMatrixNB e k) ≤ 1 :=
  ((net.summable_adjMatrixNB_col k).tsum_le_tsum (fun e ↦ net.adjMatrixNB_le_adjMatrix e k)
    (net.summable_adjMatrix_col k)).trans_eq (net.tsum_adjMatrix_col k)

theorem summable_adjMatrixB_col (v : net.Buf) : Summable (fun e ↦ net.adjMatrixB e v) := by
  simp_rw [net.adjMatrixB_eq_weight]; exact net.summable_weight v.1

theorem tsum_adjMatrixB_col (v : net.Buf) : (∑' e : net.Edge, net.adjMatrixB e v) = 1 := by
  simp_rw [net.adjMatrixB_eq_weight]; exact net.tsum_weight_eq_one v.1

theorem summable_incomingIncidenceB_col (e : net.Edge) :
    Summable (fun v : net.Buf ↦ net.incomingIncidenceB v e) := by
  by_cases hbuf : net.head e ∈ net.buffered
  · exact summable_of_ne_finset_zero (s := {⟨net.head e, hbuf⟩}) fun v hv ↦
      net.incomingIncidence_of_ne fun heq ↦ hv (Finset.mem_singleton.mpr (Subtype.ext heq))
  · exact summable_of_ne_finset_zero (s := ∅) fun v _ ↦
      net.incomingIncidence_of_ne fun heq ↦ hbuf (heq ▸ v.2)

theorem tsum_incomingIncidenceB_col_le_one (e : net.Edge) :
    (∑' v : net.Buf, net.incomingIncidenceB v e) ≤ 1 := by
  by_cases hbuf : net.head e ∈ net.buffered
  · let v₀ : net.Buf := ⟨net.head e, hbuf⟩
    have hsum : (∑' v : net.Buf, net.incomingIncidenceB v e) = net.incomingIncidenceB v₀ e :=
      tsum_eq_single v₀ fun v hv ↦
        net.incomingIncidence_of_ne fun heq ↦ hv (Subtype.ext heq)
    rw [hsum]
    simp [v₀]
  · have hsum : (∑' v : net.Buf, net.incomingIncidenceB v e) = 0 :=
      (tsum_congr fun v ↦ net.incomingIncidence_of_ne fun heq ↦ hbuf (heq ▸ v.2)).trans tsum_zero
    rw [hsum]
    exact zero_le_one

end IncidenceAndAdjacency

end BufferedNetwork

section MatrixOpL1Helper

private lemma summable_norm_lp_one {α : Type*} (x : lp (fun _ : α ↦ ℝ) 1) :
    Summable (fun j : α ↦ ‖x j‖) := by
  simpa using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) x).summable

private lemma norm_lp_one_eq_tsum {α : Type*} (x : lp (fun _ : α ↦ ℝ) 1) :
    ‖x‖ = ∑' j : α, ‖x j‖ := by
  simpa using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) x).tsum_eq.symm

private lemma entry_le_one_of_col_tsum_le_one {α β : Type*} {M : α → β → ℝ}
    (hnonneg : ∀ i j, 0 ≤ M i j) (hsum : ∀ j, Summable (fun i ↦ M i j))
    (hle : ∀ j, (∑' i, M i j) ≤ 1) (i : α) (j : β) : M i j ≤ 1 :=
  ((hsum j).le_tsum i fun k _ ↦ hnonneg k j).trans (hle j)

private lemma summable_row_mul_lp_one {α β : Type*} {M : α → β → ℝ}
    (hnonneg : ∀ i j, 0 ≤ M i j) (hsum : ∀ j, Summable (fun i ↦ M i j))
    (hle : ∀ j, (∑' i, M i j) ≤ 1) (i : α) (x : lp (fun _ : β ↦ ℝ) 1) :
    Summable (fun j : β ↦ M i j * x j) := by
  refine Summable.of_norm_bounded (summable_norm_lp_one x) fun j ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (hnonneg i j)]
  exact mul_le_of_le_one_left (norm_nonneg (x j))
    (entry_le_one_of_col_tsum_le_one hnonneg hsum hle i j)

private lemma ennreal_tsum_row_norm_le {α β : Type*} {M : α → β → ℝ}
    (hnonneg : ∀ i j, 0 ≤ M i j) (hsum : ∀ j, Summable (fun i ↦ M i j))
    (hle : ∀ j, (∑' i, M i j) ≤ 1) (x : lp (fun _ : β ↦ ℝ) 1) :
    (∑' i : α, (‖∑' j : β, M i j * x j‖₊ : ℝ≥0∞)) ≤ ENNReal.ofReal ‖x‖ := by
  have hrow_abs : ∀ i : α, Summable (fun j : β ↦ M i j * ‖x j‖) := fun i ↦
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hnonneg i j) (norm_nonneg _))
      (fun j ↦ mul_le_of_le_one_left (norm_nonneg _)
        (entry_le_one_of_col_tsum_le_one hnonneg hsum hle i j))
      (summable_norm_lp_one x)
  have hstep : ∀ i : α, (‖∑' j : β, M i j * x j‖₊ : ℝ≥0∞) ≤
      ∑' j : β, ENNReal.ofReal (M i j * ‖x j‖) := fun i ↦ by
    have hns : Summable (fun j : β ↦ ‖M i j * x j‖) := by
      simpa [norm_mul, Real.norm_of_nonneg (hnonneg i _)] using hrow_abs i
    have h1 : ‖∑' j : β, M i j * x j‖ ≤ ∑' j : β, M i j * ‖x j‖ :=
      (norm_tsum_le_tsum_norm hns).trans_eq <| tsum_congr fun j ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hnonneg i j)]
    rw [← eNorm_eq_nnNorm, ← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal h1).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hnonneg i j) (norm_nonneg _))
        (hrow_abs i))
  calc (∑' i : α, (‖∑' j : β, M i j * x j‖₊ : ℝ≥0∞))
      ≤ ∑' i : α, ∑' j : β, ENNReal.ofReal (M i j * ‖x j‖) := tsum_le_tsum hstep
    _ = ∑' j : β, ∑' i : α, ENNReal.ofReal (M i j * ‖x j‖) := tsum_comm
    _ = ∑' j : β, ENNReal.ofReal ((∑' i : α, M i j) * ‖x j‖) := tsum_congr fun j ↦ by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hnonneg i j) (norm_nonneg _))
          ((hsum j).mul_right ‖x j‖), tsum_mul_right]
    _ ≤ ∑' j : β, ENNReal.ofReal ‖x j‖ := tsum_le_tsum fun j ↦
        ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) (hle j))
    _ = ENNReal.ofReal ‖x‖ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (summable_norm_lp_one x),
          ← norm_lp_one_eq_tsum]

private lemma summable_out_matrixOpL1 {α β : Type*} {M : α → β → ℝ}
    (hnonneg : ∀ i j, 0 ≤ M i j) (hsum : ∀ j, Summable (fun i ↦ M i j))
    (hle : ∀ j, (∑' i, M i j) ≤ 1) (x : lp (fun _ : β ↦ ℝ) 1) :
    Summable (fun i : α ↦ ‖∑' j : β, M i j * x j‖) := by
  have htop : (∑' i : α, (‖∑' j : β, M i j * x j‖₊ : ℝ≥0∞)) ≠ ∞ :=
    ((ennreal_tsum_row_norm_le hnonneg hsum hle x).trans_lt ENNReal.ofReal_lt_top).ne
  simpa only [coe_nnNorm] using
    NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp htop)

/-- Bounded `ℓ¹(β) →L[ℝ] ℓ¹(α)` operator defined by a nonnegative column-sub-stochastic matrix
`M : α → β → ℝ`. -/
noncomputable def matrixOpL1 {α β : Type*} (M : α → β → ℝ)
    (hnonneg : ∀ i j, 0 ≤ M i j) (hsum : ∀ j, Summable (fun i ↦ M i j))
    (hle : ∀ j, (∑' i, M i j) ≤ 1) :
    lp (fun _ : β ↦ ℝ) 1 →L[ℝ] lp (fun _ : α ↦ ℝ) 1 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ ∑' j : β, M i j * x j, by
        change Memℓp (fun i ↦ ∑' j : β, M i j * x j) 1
        rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
        simpa using summable_out_matrixOpL1 hnonneg hsum hle x⟩
      map_add' := fun x y ↦ by
        ext i
        change (∑' j, M i j * (x j + y j)) = (∑' j, M i j * x j) + ∑' j, M i j * y j
        simp_rw [mul_add]
        exact (summable_row_mul_lp_one hnonneg hsum hle i x).tsum_add
          (summable_row_mul_lp_one hnonneg hsum hle i y)
      map_smul' := fun c x ↦ by
        ext i
        change (∑' j, M i j * (c * x j)) = c * ∑' j, M i j * x j
        simp_rw [mul_left_comm (M i _) c (x _)]
        exact tsum_mul_left }
    1
    fun x ↦ by
      rw [one_mul, norm_lp_one_eq_tsum]
      refine (ENNReal.ofReal_le_ofReal_iff (norm_nonneg x)).mp ?_
      change ENNReal.ofReal (∑' i : α, ‖∑' j : β, M i j * x j‖) ≤ ENNReal.ofReal ‖x‖
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
        (summable_out_matrixOpL1 hnonneg hsum hle x)]
      refine (tsum_congr fun i ↦ ?_).trans_le (ennreal_tsum_row_norm_le hnonneg hsum hle x)
      rw [ofReal_norm, eNorm_eq_nnNorm]

theorem matrixOpL1_apply {α β : Type*} (M : α → β → ℝ)
    (hnonneg : ∀ i j, 0 ≤ M i j) (hsum : ∀ j, Summable (fun i ↦ M i j))
    (hle : ∀ j, (∑' i, M i j) ≤ 1) (x : lp (fun _ : β ↦ ℝ) 1) (i : α) :
    matrixOpL1 M hnonneg hsum hle x i = ∑' j : β, M i j * x j := rfl

theorem norm_matrixOpL1_le_one {α β : Type*} (M : α → β → ℝ)
    (hnonneg : ∀ i j, 0 ≤ M i j) (hsum : ∀ j, Summable (fun i ↦ M i j))
    (hle : ∀ j, (∑' i, M i j) ≤ 1) : ‖matrixOpL1 M hnonneg hsum hle‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem matrixOpL1_nonneg {α β : Type*} (M : α → β → ℝ)
    (hnonneg : ∀ i j, 0 ≤ M i j) (hsum : ∀ j, Summable (fun i ↦ M i j))
    (hle : ∀ j, (∑' i, M i j) ≤ 1) {x : lp (fun _ : β ↦ ℝ) 1} (hx : 0 ≤ x) :
    0 ≤ matrixOpL1 M hnonneg hsum hle x := fun i ↦ by
  change (0 : ℝ) ≤ ∑' j : β, M i j * x j
  exact tsum_nonneg fun j ↦ mul_nonneg (hnonneg i j) (hx j)

theorem matrixOpL1_single {α β : Type*} [DecidableEq β] (M : α → β → ℝ)
    (hnonneg : ∀ i j, 0 ≤ M i j) (hsum : ∀ j, Summable (fun i ↦ M i j))
    (hle : ∀ j, (∑' i, M i j) ≤ 1) (j : β) (r : ℝ) (i : α) :
    matrixOpL1 M hnonneg hsum hle (lp.single 1 j r) i = M i j * r := by
  rw [matrixOpL1_apply, tsum_eq_single j]
  · simp
  · intro k hkj
    rw [lp.single_apply_ne (E := fun _ : β ↦ ℝ) 1 j r hkj, mul_zero]

theorem norm_matrixOpL1_eq_of_nonneg {α β : Type*} (M : α → β → ℝ)
    (hnonneg : ∀ i j, 0 ≤ M i j) (hsum : ∀ j, Summable (fun i ↦ M i j))
    (heq : ∀ j, (∑' i, M i j) = 1) {x : lp (fun _ : β ↦ ℝ) 1} (hx : 0 ≤ x) :
    ‖matrixOpL1 M hnonneg hsum (fun j ↦ (heq j).le) x‖ = ‖x‖ := by
  let T := matrixOpL1 M hnonneg hsum (fun j ↦ (heq j).le)
  have hTx0 : 0 ≤ T x := matrixOpL1_nonneg M hnonneg hsum _ hx
  have hsum_out : Summable (fun i : α ↦ T x i) := by
    simpa [Real.norm_of_nonneg (hTx0 _)] using summable_norm_lp_one (T x)
  have hsum_in : Summable (fun j : β ↦ x j) := by
    simpa [Real.norm_of_nonneg (hx _)] using summable_norm_lp_one x
  refine (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_lp_one_eq_tsum (T x), norm_lp_one_eq_tsum x]
  simp_rw [Real.norm_of_nonneg (hTx0 _), Real.norm_of_nonneg (hx _)]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hTx0 i) hsum_out,
    ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hx j) hsum_in]
  change (∑' i : α, ENNReal.ofReal (∑' j : β, M i j * x j)) = ∑' j : β, ENNReal.ofReal (x j)
  calc (∑' i : α, ENNReal.ofReal (∑' j : β, M i j * x j))
      = ∑' i : α, ∑' j : β, ENNReal.ofReal (M i j * x j) := tsum_congr fun i ↦
          ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hnonneg i j) (hx j))
            (summable_row_mul_lp_one hnonneg hsum (fun j ↦ (heq j).le) i x)
    _ = ∑' j : β, ∑' i : α, ENNReal.ofReal (M i j * x j) := tsum_comm
    _ = ∑' j : β, ENNReal.ofReal ((∑' i : α, M i j) * x j) := tsum_congr fun j ↦ by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hnonneg i j) (hx j))
          ((hsum j).mul_right (x j)), tsum_mul_right]
    _ = ∑' j : β, ENNReal.ofReal (x j) := by simp_rw [heq, one_mul]

end MatrixOpL1Helper

namespace BufferedNetwork

section LpSpacesAndOperators

variable {V : Type*} [Nonempty V] [Countable V] (net : BufferedNetwork V)

/-- Sequence space `ℓ¹(E)` over the directed edges of `net`. -/
abbrev EdgeL1 : Type _ := lp (fun _ : net.Edge ↦ ℝ) 1
/-- Sequence space `ℓ^∞(E)` over the directed edges of `net`. -/
abbrev EdgeLInf : Type _ := lp (fun _ : net.Edge ↦ ℝ) ∞
/-- Sequence space `ℓ¹(B)` over the buffered vertices of `net`. -/
abbrev BufL1 : Type _ := lp (fun _ : net.Buf ↦ ℝ) 1

/-- Bounded vector `(c_e(0))_{e ∈ E} ∈ ℓ^∞(E)` of edge velocities at heads. -/
noncomputable def velZeroInfty : net.EdgeLInf :=
  ⟨net.velZero, memℓp_infty ⟨net.cMax, by
    rintro _ ⟨e, rfl⟩
    change ‖net.velZero e‖ ≤ net.cMax
    rw [Real.norm_of_nonneg (net.velZero_pos e).le]
    exact net.velZero_le_cMax e⟩⟩

/-- Bounded vector `(c_e(1))_{e ∈ E} ∈ ℓ^∞(E)` of edge velocities at tails. -/
noncomputable def velOneInfty : net.EdgeLInf :=
  ⟨net.velOne, memℓp_infty ⟨net.cMax, by
    rintro _ ⟨e, rfl⟩
    change ‖net.velOne e‖ ≤ net.cMax
    rw [Real.norm_of_nonneg (net.velOne_pos e).le]
    exact net.velOne_le_cMax e⟩⟩

@[simp, grind =]
theorem velZeroInfty_apply (e : net.Edge) : net.velZeroInfty e = net.velZero e := rfl
@[simp, grind =]
theorem velOneInfty_apply (e : net.Edge) : net.velOneInfty e = net.velOne e := rfl

/-- Bounded linear operator `𝔹_{NB} : ℓ¹(E) →L[ℝ] ℓ¹(E)` associated to `adjMatrixNB`. -/
noncomputable def adjOpNB : net.EdgeL1 →L[ℝ] net.EdgeL1 :=
  matrixOpL1 net.adjMatrixNB net.adjMatrixNB_nonneg net.summable_adjMatrixNB_col
    net.tsum_adjMatrixNB_col_le_one

/-- Bounded linear operator `𝔹_B : ℓ¹(B) →L[ℝ] ℓ¹(E)` associated to `adjMatrixB`. -/
noncomputable def adjOpB : net.BufL1 →L[ℝ] net.EdgeL1 :=
  matrixOpL1 net.adjMatrixB net.adjMatrixB_nonneg net.summable_adjMatrixB_col
    fun v ↦ (net.tsum_adjMatrixB_col v).le

/-- Bounded incoming-flow operator `(Φ^+)_B : ℓ¹(E) →L[ℝ] ℓ¹(B)` into buffered vertices. -/
noncomputable def inflowOpB : net.EdgeL1 →L[ℝ] net.BufL1 :=
  matrixOpL1 net.incomingIncidenceB (fun v e ↦ net.incomingIncidence_nonneg v.1 e)
    net.summable_incomingIncidenceB_col net.tsum_incomingIncidenceB_col_le_one

/-- Bounded column-stochastic transposed adjacency operator `𝔹 : ℓ¹(E) →L[ℝ] ℓ¹(E)`. -/
noncomputable def adjOp : net.EdgeL1 →L[ℝ] net.EdgeL1 :=
  matrixOpL1 net.adjMatrix net.adjMatrix_nonneg net.summable_adjMatrix_col
    fun k ↦ (net.tsum_adjMatrix_col k).le

@[simp, grind =] theorem adjOpNB_apply (x : net.EdgeL1) (e : net.Edge) :
    net.adjOpNB x e = ∑' k : net.Edge, net.adjMatrixNB e k * x k :=
  matrixOpL1_apply _ _ _ _ x e

@[simp, grind =] theorem adjOpB_apply (x : net.BufL1) (e : net.Edge) :
    net.adjOpB x e = ∑' v : net.Buf, net.adjMatrixB e v * x v :=
  matrixOpL1_apply _ _ _ _ x e

@[simp, grind =] theorem inflowOpB_apply (x : net.EdgeL1) (v : net.Buf) :
    net.inflowOpB x v = ∑' e : net.Edge, net.incomingIncidence v.1 e * x e :=
  matrixOpL1_apply _ _ _ _ x v

@[simp, grind =] theorem adjOp_apply (x : net.EdgeL1) (e : net.Edge) :
    net.adjOp x e = ∑' k : net.Edge, net.adjMatrix e k * x k :=
  matrixOpL1_apply _ _ _ _ x e

theorem summable_adjMatrix_mul (x : net.EdgeL1) (e : net.Edge) :
    Summable (fun k : net.Edge ↦ net.adjMatrix e k * x k) :=
  summable_row_mul_lp_one net.adjMatrix_nonneg net.summable_adjMatrix_col
    (fun k ↦ (net.tsum_adjMatrix_col k).le) e x

theorem summable_incomingIncidence_mul (x : net.EdgeL1) (v : V) :
    Summable (fun e : net.Edge ↦ net.incomingIncidence v e * x e) := by
  refine Summable.of_norm_bounded (summable_norm_lp_one x) fun e ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (net.incomingIncidence_nonneg v e)]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [incomingIncidence_def]; split_ifs <;> norm_num

/-- Explicit evaluation of `adjOpB x e` when `tail e` is buffered. -/
theorem adjOpB_apply_of_tail_mem (x : net.BufL1) {e : net.Edge} (h : net.tail e ∈ net.buffered) :
    net.adjOpB x e = net.weight (net.tail e) e * x ⟨net.tail e, h⟩ := by
  rw [adjOpB_apply, tsum_eq_single ⟨net.tail e, h⟩]
  · simp
  · intro v hv
    rw [adjMatrixB_eq_weight,
      net.weight_eq_zero_of_ne_tail v.1 e (fun heq ↦ hv (Subtype.ext heq)), zero_mul]

/-- `adjOpB x e` vanishes when `tail e` is unbuffered. -/
theorem adjOpB_apply_of_tail_notMem (x : net.BufL1) {e : net.Edge}
    (h : net.tail e ∉ net.buffered) : net.adjOpB x e = 0 := by
  rw [adjOpB_apply]
  refine (tsum_congr fun v ↦ ?_).trans tsum_zero
  have hne : v.1 ≠ net.tail e := fun heq ↦ h (heq ▸ v.2)
  rw [adjMatrixB_eq_weight, net.weight_eq_zero_of_ne_tail v.1 e hne, zero_mul]

/-- `adjOpNB x e` vanishes when `tail e` is buffered. -/
theorem adjOpNB_apply_of_tail_mem (x : net.EdgeL1) {e : net.Edge}
    (h : net.tail e ∈ net.buffered) : net.adjOpNB x e = 0 := by
  rw [adjOpNB_apply]
  refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  rw [net.adjMatrixNB_eq_ite]
  split_ifs with hk
  · exact zero_mul _
  · have hne : net.head k ≠ net.tail e := fun heq ↦ hk (heq ▸ h)
    rw [net.weight_eq_zero_of_ne_tail _ _ hne, zero_mul]

/-- Explicit evaluation of `adjOpNB x e` when `tail e` is unbuffered. -/
theorem adjOpNB_apply_of_tail_notMem (x : net.EdgeL1) {e : net.Edge}
    (h : net.tail e ∉ net.buffered) :
    net.adjOpNB x e =
      net.weight (net.tail e) e *
        ∑' k : net.Edge, net.incomingIncidence (net.tail e) k * x k := by
  classical
  rw [adjOpNB_apply, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [net.adjMatrixNB_eq_ite]
  by_cases hke : net.head k = net.tail e
  · rw [ite_eq_right_iff.mpr fun hbuf ↦ (h (hke ▸ hbuf)).elim, hke,
      net.incomingIncidence_of_eq hke.symm, one_mul]
  · rw [net.incomingIncidence_of_ne (Ne.symm hke), zero_mul, mul_zero]
    split_ifs
    · exact zero_mul _
    · rw [net.weight_eq_zero_of_ne_tail _ _ hke, zero_mul]

theorem norm_adjOpNB_le_one : ‖net.adjOpNB‖ ≤ 1 :=
  norm_matrixOpL1_le_one _ _ _ _

theorem adjOpNB_nonneg {x : net.EdgeL1} (hx : 0 ≤ x) : 0 ≤ net.adjOpNB x :=
  matrixOpL1_nonneg _ _ _ _ hx

theorem norm_adjOpB_le_one : ‖net.adjOpB‖ ≤ 1 :=
  norm_matrixOpL1_le_one _ _ _ _

theorem adjOpB_nonneg {x : net.BufL1} (hx : 0 ≤ x) : 0 ≤ net.adjOpB x :=
  matrixOpL1_nonneg _ _ _ _ hx

theorem norm_adjOpB_eq_of_nonneg {x : net.BufL1} (hx : 0 ≤ x) : ‖net.adjOpB x‖ = ‖x‖ :=
  norm_matrixOpL1_eq_of_nonneg net.adjMatrixB net.adjMatrixB_nonneg net.summable_adjMatrixB_col
    net.tsum_adjMatrixB_col hx

theorem norm_inflowOpB_le_one : ‖net.inflowOpB‖ ≤ 1 :=
  norm_matrixOpL1_le_one _ _ _ _

theorem inflowOpB_nonneg {x : net.EdgeL1} (hx : 0 ≤ x) : 0 ≤ net.inflowOpB x :=
  matrixOpL1_nonneg _ _ _ _ hx

theorem adjOp_nonneg {x : net.EdgeL1} (hx : 0 ≤ x) : 0 ≤ net.adjOp x :=
  matrixOpL1_nonneg _ _ _ _ hx

/-- `adjOp` is stochastic: `‖adjOp x‖ = ‖x‖` for every `0 ≤ x` in `ℓ¹(E)`. -/
theorem norm_adjOp_eq_of_nonneg {x : net.EdgeL1} (hx : 0 ≤ x) : ‖net.adjOp x‖ = ‖x‖ :=
  norm_matrixOpL1_eq_of_nonneg net.adjMatrix net.adjMatrix_nonneg net.summable_adjMatrix_col
    net.tsum_adjMatrix_col hx

theorem norm_adjOp_le_one : ‖net.adjOp‖ ≤ 1 :=
  norm_matrixOpL1_le_one _ _ _ _

/-- The operator norm of `adjOp` on `ℓ¹(E)` is `1`. -/
@[simp]
theorem norm_adjOp : ‖net.adjOp‖ = 1 := by
  classical
  refine le_antisymm net.norm_adjOp_le_one ?_
  obtain ⟨e₀⟩ := (inferInstance : Nonempty net.Edge)
  let x : net.EdgeL1 := lp.single 1 e₀ 1
  have hx0 : 0 ≤ x := (lp.single_nonneg_iff (E := fun _ : net.Edge ↦ ℝ)).mpr zero_le_one
  have hle := net.adjOp.le_opNorm x
  rwa [net.norm_adjOp_eq_of_nonneg hx0, show ‖x‖ = 1 by simp [x], mul_one] at hle

/-- Operator block decomposition `𝔹 = 𝔹_{NB} + 𝔹_B ∘ (Φ^+)_B` on `ℓ¹(E)`. -/
theorem adjOp_eq_add_comp : net.adjOp = net.adjOpNB + net.adjOpB.comp net.inflowOpB := by
  classical
  refine lp.ext_continuousLinearMap ENNReal.one_ne_top fun k ↦ ?_
  refine ContinuousLinearMap.ext fun r ↦ ?_
  ext e
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    lp.coeFn_add, Pi.add_apply, FunLike.coe_add]
  have h1 : net.adjOp (lp.single (E := fun _ : net.Edge ↦ ℝ) 1 k r) e =
      net.adjMatrix e k * r :=
    matrixOpL1_single net.adjMatrix _ _ _ k r e
  have h2 : net.adjOpNB (lp.single (E := fun _ : net.Edge ↦ ℝ) 1 k r) e =
      net.adjMatrixNB e k * r :=
    matrixOpL1_single net.adjMatrixNB _ _ _ k r e
  have h3 : net.adjOpB (net.inflowOpB (lp.single (E := fun _ : net.Edge ↦ ℝ) 1 k r)) e =
      (∑' v : net.Buf, net.adjMatrixB e v * net.incomingIncidence v.1 k) * r := by
    rw [adjOpB_apply, ← tsum_mul_right]
    refine tsum_congr fun v ↦ ?_
    have hv : net.inflowOpB (lp.single (E := fun _ : net.Edge ↦ ℝ) 1 k r) v =
        net.incomingIncidence v.1 k * r :=
      matrixOpL1_single net.incomingIncidenceB _ _ _ k r v
    rw [hv, mul_assoc]
  rw [h1, h2, h3, ← add_mul, ← net.adjMatrix_eq_adjMatrixNB_add_tsum]

end LpSpacesAndOperators

end BufferedNetwork

/-! ### 3. Diagonal Multiplication Operators on `ℓ¹` and Neumann-Series Invertibility -/

section DiagonalOperators

private lemma summable_diag_mul {ι : Type*} (y : lp (fun _ : ι ↦ ℝ) ∞)
    (x : lp (fun _ : ι ↦ ℝ) 1) : Summable (fun i : ι ↦ ‖y i * x i‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun i ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero y i)
        (norm_nonneg (x i)))
    ((summable_norm_lp_one x).mul_left ‖y‖)

/-- Diagonal multiplication operator `diag(y) : ℓ¹(ι) →L[ℝ] ℓ¹(ι)` associated to `y ∈ ℓ^∞(ι)`. -/
noncomputable def diagL1 {ι : Type*} (y : lp (fun _ : ι ↦ ℝ) ∞) :
    lp (fun _ : ι ↦ ℝ) 1 →L[ℝ] lp (fun _ : ι ↦ ℝ) 1 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ y i * x i, by
        change Memℓp (fun i ↦ y i * x i) 1
        rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
        simpa using summable_diag_mul y x⟩
      map_add' := fun x z ↦ by ext i; exact mul_add (y i) (x i) (z i)
      map_smul' := fun c x ↦ by ext i; exact mul_left_comm (y i) c (x i) }
    ‖y‖
    fun x ↦ by
      rw [norm_lp_one_eq_tsum, norm_lp_one_eq_tsum, ← tsum_mul_left]
      exact (summable_diag_mul y x).tsum_le_tsum
        (fun i ↦ by
          change ‖y i * x i‖ ≤ ‖y‖ * ‖x i‖
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero y i)
            (norm_nonneg (x i)))
        ((summable_norm_lp_one x).mul_left ‖y‖)

@[simp, grind =]
theorem diagL1_apply {ι : Type*} (y : lp (fun _ : ι ↦ ℝ) ∞)
    (x : lp (fun _ : ι ↦ ℝ) 1) (i : ι) : diagL1 y x i = y i * x i :=
  rfl

theorem norm_diagL1_le {ι : Type*} (y : lp (fun _ : ι ↦ ℝ) ∞) : ‖diagL1 y‖ ≤ ‖y‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg y) _

@[simp]
theorem norm_diagL1 {ι : Type*} (y : lp (fun _ : ι ↦ ℝ) ∞) : ‖diagL1 y‖ = ‖y‖ := by
  classical
  refine le_antisymm (norm_diagL1_le y) ?_
  refine lp.norm_le_of_forall_le (norm_nonneg (diagL1 y)) fun i ↦ ?_
  let e : lp (fun _ : ι ↦ ℝ) 1 := lp.single 1 i 1
  have hye : diagL1 y e = lp.single 1 i (y i) := by
    ext j
    rcases eq_or_ne j i with rfl | hji
    · simp [e]
    · simp [e, hji]
  have hle := (diagL1 y).le_opNorm e
  rw [hye] at hle
  rw [lp.norm_single (E := fun _ : ι ↦ ℝ) zero_lt_one i (y i), show ‖e‖ = 1 by simp [e],
    mul_one] at hle
  exact hle

@[simp] theorem diagL1_zero {ι : Type*} : diagL1 (0 : lp (fun _ : ι ↦ ℝ) ∞) = 0 := by
  ext x i; simp

@[simp] theorem diagL1_one {ι : Type*} :
    diagL1 (1 : lp (fun _ : ι ↦ ℝ) ∞) = ContinuousLinearMap.id ℝ (lp (fun _ : ι ↦ ℝ) 1) := by
  ext x i; simp

theorem diagL1_comp {ι : Type*} (y z : lp (fun _ : ι ↦ ℝ) ∞) :
    (diagL1 y).comp (diagL1 z) = diagL1 (y * z) := by
  ext x i; simp [mul_assoc]

theorem diagL1_nonneg {ι : Type*} {y : lp (fun _ : ι ↦ ℝ) ∞} {x : lp (fun _ : ι ↦ ℝ) 1}
    (hy : 0 ≤ y) (hx : 0 ≤ x) : 0 ≤ diagL1 y x := fun i ↦ by
  change (0 : ℝ) ≤ y i * x i
  exact mul_nonneg (hy i) (hx i)

/-- Every `f ∈ ℓ^∞(ι)` has coordinate range bounded below (by `-‖f‖`). -/
theorem bddBelow_range_lp_infty {ι : Type*} (f : lp (fun _ : ι ↦ ℝ) ∞) :
    BddBelow (Set.range (fun i : ι ↦ f i)) := by
  refine ⟨-‖f‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hle : |f i| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero f i
  exact (neg_le_neg hle).trans (neg_abs_le (f i))

/-- Invertibility criterion for diagonal perturbations on `ℓ¹`: if `T` is a bounded linear
operator on `ℓ¹(ι)` and `‖T‖ < sInf {f_i | i : ι}` for `f ∈ ℓ^∞(ι)` (note that `{f_i | i : ι}` is
nonempty whenever `[Nonempty ι]` holds and bounded below by `bddBelow_range_lp_infty`), then
`diag(f) - T` is an invertible element (`IsUnit`) of `ℓ¹(ι) →L[ℝ] ℓ¹(ι)`. -/
theorem isUnit_diagL1_sub_of_norm_lt_sInf {ι : Type*}
    (T : lp (fun _ : ι ↦ ℝ) 1 →L[ℝ] lp (fun _ : ι ↦ ℝ) 1)
    (f : lp (fun _ : ι ↦ ℝ) ∞)
    (hf : ‖T‖ < sInf (Set.range (fun i : ι ↦ f i))) :
    IsUnit (diagL1 f - T) := by
  set m : ℝ := sInf (Set.range (fun i : ι ↦ f i))
  have hm_pos : 0 < m := (norm_nonneg T).trans_lt hf
  have hle_f : ∀ i : ι, m ≤ f i := fun i ↦ csInf_le (bddBelow_range_lp_infty f) ⟨i, rfl⟩
  have hfi_pos : ∀ i : ι, 0 < f i := fun i ↦ hm_pos.trans_le (hle_f i)
  let finv : lp (fun _ : ι ↦ ℝ) ∞ :=
    ⟨fun i ↦ (f i)⁻¹, memℓp_infty ⟨m⁻¹, by
      rintro _ ⟨i, rfl⟩
      change ‖(f i)⁻¹‖ ≤ m⁻¹
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hfi_pos i).le)]
      exact inv_anti₀ hm_pos (hle_f i)⟩⟩
  have hfinv_norm : ‖finv‖ ≤ m⁻¹ :=
    lp.norm_le_of_forall_le (inv_nonneg.mpr hm_pos.le) fun i ↦ by
      change ‖(f i)⁻¹‖ ≤ m⁻¹
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hfi_pos i).le)]
      exact inv_anti₀ hm_pos (hle_f i)
  have hunit_f : IsUnit (diagL1 f) :=
    ⟨{ val := diagL1 f
       inv := diagL1 finv
       val_inv := by
         ext x i
         simp [finv, ← mul_assoc, mul_inv_cancel₀ (hfi_pos i).ne']
       inv_val := by
         ext x i
         simp [finv, ← mul_assoc, inv_mul_cancel₀ (hfi_pos i).ne'] }, rfl⟩
  have hnorm_lt : ‖diagL1 finv * T‖ < 1 := calc
    ‖diagL1 finv * T‖ ≤ ‖diagL1 finv‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖finv‖ * ‖T‖ := by rw [norm_diagL1]
    _ ≤ m⁻¹ * ‖T‖ := mul_le_mul_of_nonneg_right hfinv_norm (norm_nonneg T)
    _ < m⁻¹ * m := mul_lt_mul_of_pos_left hf (inv_pos.mpr hm_pos)
    _ = 1 := inv_mul_cancel₀ hm_pos.ne'
  have hfact : diagL1 f - T = diagL1 f * (1 - diagL1 finv * T) := by
    ext x i
    simp [finv, mul_sub, ← mul_assoc, mul_inv_cancel₀ (hfi_pos i).ne']
  rw [hfact]
  exact hunit_f.mul (isUnit_one_sub_of_norm_lt_one hnorm_lt)

/-- Combined nonemptiness, boundedness-below, and invertibility statement for `diagL1 f - T` over a
nonempty index type `ι`. -/
theorem bddBelow_and_isUnit_diagL1_sub_of_norm_lt_sInf {ι : Type*} [Nonempty ι]
    (T : lp (fun _ : ι ↦ ℝ) 1 →L[ℝ] lp (fun _ : ι ↦ ℝ) 1)
    (f : lp (fun _ : ι ↦ ℝ) ∞)
    (hf : ‖T‖ < sInf (Set.range (fun i : ι ↦ f i))) :
    (Set.range (fun i : ι ↦ f i)).Nonempty ∧ BddBelow (Set.range (fun i : ι ↦ f i)) ∧
      IsUnit (diagL1 f - T) :=
  ⟨Set.range_nonempty _, bddBelow_range_lp_infty f, isUnit_diagL1_sub_of_norm_lt_sInf T f hf⟩

end DiagonalOperators

/-! ### 4. Canonical AL State Space `StateSpace` and KB-Space Structure -/

section StateSpaceALAndKB

/-- Space `L¹((0, 1))` of integrable edge mass profiles. -/
abbrev EdgeFuncSpace : Type :=
  MeasureTheory.Lp ℝ 1 (volume.restrict (Ioo (0 : ℝ) 1))

/-- Identification `EdgeFuncSpace = L¹([0, 1])` via equality of restricted Lebesgue measures. -/
theorem edgeFuncSpace_eq_lp_Icc :
    EdgeFuncSpace = MeasureTheory.Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [EdgeFuncSpace, MeasureTheory.restrict_Ioo_eq_restrict_Icc]

/-- Canonical AL state space `X = ℓ¹(E; L¹((0, 1))) ⊕₁ ℓ¹(B)` for buffered network flows. -/
abbrev StateSpace {V : Type*} [Nonempty V] [Countable V] (net : BufferedNetwork V) : Type _ :=
  WithLp 1 (lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 × net.BufL1)

/-- `EdgeFuncSpace = L¹((0, 1))` carries an abstract `L`-norm (`‖f + g‖₁ = ‖f‖₁ + ‖g‖₁` for
`0 ≤ f, g`). -/
scoped instance instHasALNormEdgeFuncSpace : HasALNorm EdgeFuncSpace where
  norm_add_eq_add f g hf hg := by
    rw [MeasureTheory.L1.norm_eq_integral_of_nonneg (add_nonneg hf hg),
      MeasureTheory.L1.norm_eq_integral_of_nonneg hf,
      MeasureTheory.L1.norm_eq_integral_of_nonneg hg,
      ← integral_add (MeasureTheory.L1.integrable_coeFn f) (MeasureTheory.L1.integrable_coeFn g)]
    exact integral_congr_ae (MeasureTheory.Lp.coeFn_add f g)

/-- Two-factor `WithLp p (α × β)` products (`1 ≤ p`) inherit a solid norm from solid factors. -/
scoped instance instHasSolidNormWithLpProd {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β : Type*}
    [NormedAddCommGroup α] [Lattice α] [HasSolidNorm α]
    [NormedAddCommGroup β] [Lattice β] [HasSolidNorm β] :
    HasSolidNorm (WithLp p (α × β)) where
  solid x y hxy := by
    have hxy' : |x.ofLp| ≤ |y.ofLp| := hxy
    have h1 : 1 * ‖x.fst‖ ≤ 1 * ‖y.fst‖ := by
      rw [one_mul, one_mul]
      exact HasSolidNorm.solid hxy'.1
    have h2 : 1 * ‖x.snd‖ ≤ 1 * ‖y.snd‖ := by
      rw [one_mul, one_mul]
      exact HasSolidNorm.solid hxy'.2
    simpa only [one_mul] using WithLp.prod_mul_norm_le_mul_norm h1 h2

/-- Two-factor `ℓ¹` products `WithLp 1 (α × β)` inherit an abstract `L`-norm from `AL`-factors. -/
scoped instance instHasALNormWithLpOneProd {α β : Type*}
    [SeminormedAddCommGroup α] [Lattice α] [HasALNorm α]
    [SeminormedAddCommGroup β] [Lattice β] [HasALNorm β] :
    HasALNorm (WithLp 1 (α × β)) where
  norm_add_eq_add x y hx hy := by
    have hx' : (0 : α × β) ≤ x.ofLp := hx
    have hy' : (0 : α × β) ≤ y.ofLp := hy
    rw [WithLp.prod_norm_eq_of_L1, WithLp.prod_norm_eq_of_L1, WithLp.prod_norm_eq_of_L1]
    change ‖(x + y).ofLp.1‖ + ‖(x + y).ofLp.2‖ = ‖x.ofLp.1‖ + ‖x.ofLp.2‖ + (‖y.ofLp.1‖ + ‖y.ofLp.2‖)
    change ‖x.ofLp.1 + y.ofLp.1‖ + ‖x.ofLp.2 + y.ofLp.2‖ =
      ‖x.ofLp.1‖ + ‖x.ofLp.2‖ + (‖y.ofLp.1‖ + ‖y.ofLp.2‖)
    rw [HasALNorm.norm_add_eq_add hx'.1 hy'.1, HasALNorm.norm_add_eq_add hx'.2 hy'.2]
    ring

/-- Every Banach lattice (`HasSolidNorm` + `CompleteSpace`) equipped with an abstract `L`-norm
(`HasALNorm`) is a Kantorovich–Banach space (`IsKBSpace`). -/
theorem isKBSpace_of_hasALNorm {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] [HasALNorm E] [CompleteSpace E] :
    IsKBSpace E := by
  refine isKBSpace_of_forall_monotone_norm_bdd fun x hx_mono hx0 hbdd ↦ ?_
  have hsub_norm : ∀ {m n : ℕ}, m ≤ n → ‖x n - x m‖ = ‖x n‖ - ‖x m‖ := fun {m n} hmn ↦ by
    have hadd := norm_add_eq_add_of_nonneg (hx0 m) (sub_nonneg.mpr (hx_mono hmn))
    rw [add_sub_cancel] at hadd; linarith
  have hr_mono : Monotone (fun n : ℕ ↦ ‖x n‖) := fun m n hmn ↦
    norm_le_norm_of_nonneg_of_le (hx0 m) (hx_mono hmn)
  have hr_bdd : BddAbove (Set.range (fun n : ℕ ↦ ‖x n‖)) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    exact ⟨C, by rintro _ ⟨n, rfl⟩; exact hC (x n) ⟨n, rfl⟩⟩
  have hr_cauchy : CauchySeq (fun n : ℕ ↦ ‖x n‖) :=
    (tendsto_atTop_ciSup hr_mono hr_bdd).cauchySeq
  refine CompleteSpace.complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hr_cauchy ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · rw [dist_comm, dist_eq_norm, hsub_norm hmn]
    simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hr_mono hmn))] using hN n hn m hm
  · rw [dist_eq_norm, hsub_norm hnm]
    simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hr_mono hnm))] using hN m hm n hn

/-- Every Banach lattice with `HasALNorm` has order-continuous norm. -/
theorem hasOrderContinuousNorm_of_hasALNorm {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] [HasALNorm E] [CompleteSpace E] :
    HasOrderContinuousNorm E :=
  have : IsKBSpace E := isKBSpace_of_hasALNorm
  IsKBSpace.hasOrderContinuousNorm

scoped instance instIsKBSpaceStateSpace {V : Type*} [Nonempty V] [Countable V]
    (net : BufferedNetwork V) : IsKBSpace (StateSpace net) :=
  isKBSpace_of_hasALNorm

scoped instance instHasOrderContinuousNormStateSpace {V : Type*} [Nonempty V] [Countable V]
    (net : BufferedNetwork V) : HasOrderContinuousNorm (StateSpace net) :=
  hasOrderContinuousNorm_of_hasALNorm

/-- Explicit `AL`-norm formula `‖f‖ = ∑_{e ∈ E} ‖u_e‖₁ + ∑_{v ∈ B} |b_v|` on `StateSpace net`. -/
theorem norm_stateSpace_eq {V : Type*} [Nonempty V] [Countable V]
    {net : BufferedNetwork V} (f : StateSpace net) :
    ‖f‖ = (∑' e : net.Edge, ‖f.ofLp.1 e‖) + ∑' v : net.Buf, |f.ofLp.2 v| := by
  rw [WithLp.prod_norm_eq_of_L1]
  have h1 : ‖f.fst‖ = ∑' e : net.Edge, ‖f.ofLp.1 e‖ := by
    simpa using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) f.ofLp.1).tsum_eq.symm
  have h2 : ‖f.snd‖ = ∑' v : net.Buf, |f.ofLp.2 v| := by
    simpa [Real.norm_eq_abs] using
      (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) f.ofLp.2).tsum_eq.symm
  rw [h1, h2]

end StateSpaceALAndKB

end Papers.arxiv_2404_14090

end
