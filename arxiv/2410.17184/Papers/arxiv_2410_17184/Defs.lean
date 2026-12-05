module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kahlil Dozier, Justin Beltran, Kylie Berg,
   Hugo Matousek, Loqman Salamatian, Ethan Katz-Bassett, Dan Rubenstein, "Technical Report:
   Toward Applying Quantum Computing to Network Verification", arXiv:2410.17184,
   https://arxiv.org/abs/2410.17184, DOI: https://doi.org/10.1145/3696348.3696891. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch

/-!
# Core Network Verification Formalism and Oracle Interfaces

Core definitions for `arXiv:2410.17184` (*Technical Report: Toward Applying Quantum Computing to
Network Verification*):

- Sections 2 and 4 (`main.tex:178-194, 218-268`): the network verification (NWV) framework mapping
  an `n`-bit input instance through a Network Instance Generator, Protocol Implementer, and
  Property Checker to a Boolean verifier oracle for Grover's algorithm.
- Section 4.1 (`main.tex:240-252`): deterministic data plane forwarding with `n`-bit header
  modification and bounded-hop violation checking.
- Section 4.2 (`main.tex:255-268`): control plane link-failure verification on `SimpleGraph` with
  a walk-sound routing protocol, link-failure cutoff, and waypoint avoidance.

## Main definitions

- `Papers.arxiv_2410_17184.NWVInstance`: 4-component NWV-to-Grover verifier abstraction.
- `Papers.arxiv_2410_17184.DataPlaneNetwork`: deterministic data plane network with header
  modification.
- `Papers.arxiv_2410_17184.RoutingProtocol`, `Papers.arxiv_2410_17184.ControlPlaneNetwork`:
  walk-sound routing protocol and control plane topology with `n = |E|` indexed links.

## Main results

- `Papers.arxiv_2410_17184.NWVInstance.groverSuccessProb_eq_sin_sq`: exact Grover success
  probability `sin²((2t + 1) θ)` for any `NWVInstance`.
- `Papers.arxiv_2410_17184.DataPlaneNetwork.exceedsHops_eq_true_iff`: semantic equivalence
  between the data plane oracle and unreached destination after `maxHops` hops.
- `Papers.arxiv_2410_17184.ControlPlaneNetwork.avoidsWaypoint_eq_true_iff`: semantic equivalence
  between the control plane oracle, failure cutoff, and waypoint-avoiding route existence.
-/

public section

namespace Papers.arxiv_2410_17184

open Cslib.BitString Cslib.Quantum Finset

/-- A Network Verification (NWV) problem mapped to `n`-bit unstructured search
(Sections 2 and 4, `main.tex:181-191, 229-235`), comprising a Network Instance Generator,
a Protocol Implementer, and a Property Checker. -/
@[ext]
structure NWVInstance (Net Exec : Type*) (n : ℕ) where
  /-- Maps an `n`-bit input instance to a concrete network configuration. -/
  generate : Cslib.BitString n → Net
  /-- Emulates the routing protocol on the generated network instance. -/
  runProtocol : Net → Exec
  /-- Checks whether the target property is violated, given the input and protocol execution. -/
  checkProperty : Cslib.BitString n → Exec → Bool

namespace NWVInstance

variable {Net Exec : Type*} {n : ℕ}

/-- The Boolean verifier oracle `f : BitString n → Bool` induced by an `NWVInstance`
(`main.tex:229-235`). -/
def oracle (P : NWVInstance Net Exec n) (x : Cslib.BitString n) : Bool :=
  P.checkProperty x (P.runProtocol (P.generate x))

/-- The verifier oracle reindexed onto `Fin (2 ^ n)` via the canonical binary equivalence
`Cslib.BitString.equivFin n`, for direct invocation of `Cslib.Quantum.grover`. -/
def indexedOracle (P : NWVInstance Net Exec n) (i : Fin (2 ^ n)) : Bool :=
  P.oracle ((Cslib.BitString.equivFin n).symm i)

/-- The number `k` of `n`-bit inputs violating the verified property (`main.tex:206`). -/
def solutionCount (P : NWVInstance Net Exec n) : ℕ :=
  Cslib.BitString.weight P.oracle

/-- The Grover search angle `θ = arcsin(√(k / 2^n))` for `P`. -/
noncomputable def groverAngle (P : NWVInstance Net Exec n) : ℝ :=
  Cslib.Quantum.searchAngle (2 ^ n) P.solutionCount

/-- The optimal Grover iteration count `⌊π / (4θ)⌋` for `P`. -/
noncomputable def optimalGroverIterates (P : NWVInstance Net Exec n) : ℕ :=
  ⌊Real.pi / (4 * P.groverAngle)⌋₊

/-- The total probability that measuring the query register after `t` Grover iterates returns
an index whose `n`-bit input violates the property. -/
noncomputable def groverSuccessProb (P : NWVInstance Net Exec n) (t : ℕ) : ℝ :=
  ∑ i with P.indexedOracle i = true,
    Cslib.Quantum.regProb
      (Cslib.Quantum.run (Cslib.Quantum.grover (2 ^ n)) (Cslib.Quantum.uniform (2 ^ n))
        P.indexedOracle t)
      i

/-- Evaluating `P.indexedOracle` on the binary index of `x` recovers `P.oracle x`. -/
@[simp]
theorem indexedOracle_equivFin (P : NWVInstance Net Exec n) (x : Cslib.BitString n) :
    P.indexedOracle (Cslib.BitString.equivFin n x) = P.oracle x := by
  simp [indexedOracle]

/-- The Hamming weight of `P.indexedOracle` equals `P.solutionCount`. -/
@[simp]
theorem weight_indexedOracle (P : NWVInstance Net Exec n) :
    Cslib.BitString.weight P.indexedOracle = P.solutionCount :=
  Cslib.BitString.weight_comp_equiv P.oracle (Cslib.BitString.equivFin n).symm

/-- `P.solutionCount` is bounded by the input space size `2 ^ n`. -/
theorem solutionCount_le (P : NWVInstance Net Exec n) : P.solutionCount ≤ 2 ^ n := by
  rw [← weight_indexedOracle]
  exact Cslib.BitString.weight_le_length P.indexedOracle

/-- `P.solutionCount` equals the cardinality of the set of `n`-bit inputs accepted by `P.oracle`. -/
theorem solutionCount_eq_card_filter (P : NWVInstance Net Exec n) :
    P.solutionCount = #(Finset.univ.filter fun x : Cslib.BitString n => P.oracle x = true) := by
  rfl

/-- `P.solutionCount` is positive iff there exists an `n`-bit input accepted by `P.oracle`. -/
theorem solutionCount_pos_iff (P : NWVInstance Net Exec n) :
    0 < P.solutionCount ↔ ∃ x : Cslib.BitString n, P.oracle x = true := by
  simp [solutionCount, Cslib.BitString.weight, Finset.card_pos, Finset.Nonempty]

/-- There exists an index accepted by `P.indexedOracle` iff there exists an `n`-bit input accepted
by `P.oracle`. -/
theorem exists_indexedOracle_iff (P : NWVInstance Net Exec n) :
    (∃ i : Fin (2 ^ n), P.indexedOracle i = true) ↔
      ∃ x : Cslib.BitString n, P.oracle x = true := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨(Cslib.BitString.equivFin n).symm i, hi⟩
  · rintro ⟨x, hx⟩
    exact ⟨Cslib.BitString.equivFin n x, by simpa using hx⟩

/-- Exact sine of the Grover angle for `P`: `sin θ = √(k / 2^n)`. -/
theorem sin_groverAngle (P : NWVInstance Net Exec n) :
    Real.sin P.groverAngle = Real.sqrt ((P.solutionCount : ℝ) / (2 ^ n : ℕ)) :=
  Cslib.Quantum.sin_searchAngle P.solutionCount_le

/-- Exact cosine of the Grover angle for `P`: `cos θ = √(1 - k / 2^n)`. -/
theorem cos_groverAngle (P : NWVInstance Net Exec n) :
    Real.cos P.groverAngle = Real.sqrt (1 - (P.solutionCount : ℝ) / (2 ^ n : ℕ)) :=
  Cslib.Quantum.cos_searchAngle P.solutionCount

/-- The Grover angle of any `NWVInstance` is nonnegative. -/
theorem groverAngle_nonneg (P : NWVInstance Net Exec n) : 0 ≤ P.groverAngle :=
  Cslib.Quantum.searchAngle_nonneg _ _

/-- The Grover angle of any `NWVInstance` is at most `π / 2`. -/
theorem groverAngle_le_pi_div_two (P : NWVInstance Net Exec n) :
    P.groverAngle ≤ Real.pi / 2 :=
  Real.arcsin_le_pi_div_two _

/-- When `P` has at least one violating input, its Grover angle is strictly positive. -/
theorem groverAngle_pos (P : NWVInstance Net Exec n) (hk : 1 ≤ P.solutionCount) :
    0 < P.groverAngle := by
  apply Real.arcsin_pos.mpr
  apply Real.sqrt_pos.mpr
  have hk' : (0 : ℝ) < P.solutionCount := by exact_mod_cast hk
  positivity

/-- The optimal iteration count satisfies the floor bounds `π / (4θ) - 1 < T ≤ π / (4θ)`. -/
theorem optimalGroverIterates_le (P : NWVInstance Net Exec n) :
    (P.optimalGroverIterates : ℝ) ≤ Real.pi / (4 * P.groverAngle) :=
  Nat.floor_le (div_nonneg Real.pi_pos.le (mul_nonneg (by norm_num) P.groverAngle_nonneg))

/-- Upper floor bound: `π / (4θ) < T + 1`. -/
theorem lt_optimalGroverIterates_add_one (P : NWVInstance Net Exec n) :
    Real.pi / (4 * P.groverAngle) < (P.optimalGroverIterates : ℝ) + 1 :=
  Nat.lt_floor_add_one _

/-- Exact success probability of Grover's algorithm on any `NWVInstance` after `t` iterates:
`sin²((2t + 1) θ)` (`main.tex:215, 235`), lifted from `Cslib.Quantum.sum_regProb_run_grover`. -/
theorem groverSuccessProb_eq_sin_sq (P : NWVInstance Net Exec n) (t : ℕ) :
    P.groverSuccessProb t = Real.sin ((2 * t + 1) * P.groverAngle) ^ 2 := by
  have hN : 0 < 2 ^ n := by positivity
  rw [groverSuccessProb, Cslib.Quantum.sum_regProb_run_grover hN P.indexedOracle t,
    weight_indexedOracle, groverAngle]

/-- When `P` has a unique violating input `x`, `P.indexedOracle` coincides with `marked` at
`equivFin n x`. -/
theorem indexedOracle_eq_marked_of_unique (P : NWVInstance Net Exec n) {x : Cslib.BitString n}
    (hx : P.oracle x = true) (huniq : P.solutionCount = 1) :
    P.indexedOracle = Cslib.Quantum.marked (Cslib.BitString.equivFin n x) := by
  funext i
  have hcard : #(univ.filter fun j : Fin (2 ^ n) => P.indexedOracle j = true) = 1 := by
    simpa [Cslib.BitString.weight] using P.weight_indexedOracle.trans huniq
  have hmem : Cslib.BitString.equivFin n x ∈
      univ.filter (fun j : Fin (2 ^ n) => P.indexedOracle j = true) := by
    simp [hx]
  have hsingle : univ.filter (fun j : Fin (2 ^ n) => P.indexedOracle j = true) =
      {Cslib.BitString.equivFin n x} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun j hj => by
      have hsub : {Cslib.BitString.equivFin n x} ⊆
          univ.filter (fun j : Fin (2 ^ n) => P.indexedOracle j = true) :=
        Finset.singleton_subset_iff.mpr hmem
      have heq := Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
      exact Finset.mem_singleton.mp (heq ▸ hj)⟩
  by_cases hi : i = Cslib.BitString.equivFin n x
  · subst hi; simp [Cslib.Quantum.marked, hx]
  · have hnot : i ∉ univ.filter (fun j : Fin (2 ^ n) => P.indexedOracle j = true) := by
      rw [hsingle]; simpa using hi
    have hfalse : P.indexedOracle i = false := by
      cases hval : P.indexedOracle i
      · rfl
      · exact False.elim (hnot (by simp [hval]))
    simp [Cslib.Quantum.marked, hi, hfalse]

end NWVInstance

/-- A deterministic data plane network with `n`-bit packet headers and per-router forwarding
and header-modification rules (Section 4.1, `main.tex:240-252`). -/
@[ext]
structure DataPlaneNetwork (V : Type*) (n : ℕ) where
  /-- Source router `S`. -/
  src : V
  /-- Target destination router. -/
  dst : V
  /-- Deterministic per-router transfer rule producing `(nextHop, modifiedHeader)`. -/
  forward : V → Cslib.BitString n → V × Cslib.BitString n

namespace DataPlaneNetwork

variable {V : Type*} {n : ℕ}

/-- Unstopped `t`-hop trajectory of a packet starting at `net.src` with initial header `h`. -/
def rawTrace (net : DataPlaneNetwork V n) (h : Cslib.BitString n) : ℕ → V × Cslib.BitString n
  | 0 => (net.src, h)
  | t + 1 =>
    let st := net.rawTrace h t
    net.forward st.1 st.2

/-- The unstopped trajectory starts at `(net.src, h)`. -/
@[simp]
theorem rawTrace_zero (net : DataPlaneNetwork V n) (h : Cslib.BitString n) :
    net.rawTrace h 0 = (net.src, h) := by rfl

/-- One unstopped forwarding step applies `net.forward`. -/
@[simp]
theorem rawTrace_succ (net : DataPlaneNetwork V n) (h : Cslib.BitString n) (t : ℕ) :
    net.rawTrace h (t + 1) = net.forward (net.rawTrace h t).1 (net.rawTrace h t).2 := by rfl

/-- Single absorbing forwarding step: packets already at `net.dst` remain at `net.dst`. -/
def step [DecidableEq V] (net : DataPlaneNetwork V n) (st : V × Cslib.BitString n) :
    V × Cslib.BitString n :=
  if st.1 = net.dst then st else net.forward st.1 st.2

/-- Absorbing `t`-hop trajectory of a packet starting at `net.src` with initial header `h`
(`main.tex:250`). -/
def trace [DecidableEq V] (net : DataPlaneNetwork V n) (h : Cslib.BitString n) :
    ℕ → V × Cslib.BitString n
  | 0 => (net.src, h)
  | t + 1 => net.step (net.trace h t)

/-- The absorbing trajectory starts at `(net.src, h)`. -/
@[simp]
theorem trace_zero [DecidableEq V] (net : DataPlaneNetwork V n) (h : Cslib.BitString n) :
    net.trace h 0 = (net.src, h) := by rfl

/-- One absorbing forwarding step applies `net.step`. -/
@[simp]
theorem trace_succ [DecidableEq V] (net : DataPlaneNetwork V n) (h : Cslib.BitString n) (t : ℕ) :
    net.trace h (t + 1) = net.step (net.trace h t) := by rfl

/-- Once at `net.dst`, `net.step` leaves the packet state unchanged. -/
theorem step_of_eq_dst [DecidableEq V] (net : DataPlaneNetwork V n) {st : V × Cslib.BitString n}
    (h : st.1 = net.dst) : net.step st = st := by
  simp [step, h]

/-- Away from `net.dst`, `net.step` applies `net.forward`. -/
theorem step_of_ne_dst [DecidableEq V] (net : DataPlaneNetwork V n) {st : V × Cslib.BitString n}
    (h : st.1 ≠ net.dst) : net.step st = net.forward st.1 st.2 := by
  simp [step, h]

/-- Once the absorbing trajectory reaches `net.dst`, it remains at `net.dst` for all later hops. -/
theorem trace_eq_dst_of_le [DecidableEq V] (net : DataPlaneNetwork V n) (h : Cslib.BitString n)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (hdst : (net.trace h t₁).1 = net.dst) :
    (net.trace h t₂).1 = net.dst := by
  induction hle with
  | refl => exact hdst
  | step _ ih => rw [trace_succ, step_of_eq_dst net ih]; exact ih

/-- As long as `rawTrace` has not visited `net.dst` up through hop `t`, `trace` agrees with
`rawTrace` at hop `t`. -/
theorem trace_eq_rawTrace_of_forall_ne_dst [DecidableEq V] (net : DataPlaneNetwork V n)
    (h : Cslib.BitString n) {t : ℕ} (hno : ∀ s < t, (net.rawTrace h s).1 ≠ net.dst) :
    net.trace h t = net.rawTrace h t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have hk : net.trace h k = net.rawTrace h k :=
      ih (fun s hs => hno s (Nat.lt_succ_of_lt hs))
    rw [trace_succ, hk, step_of_ne_dst net (hno k (Nat.lt_succ_self k)), rawTrace_succ]

/-- The absorbing trajectory is at `net.dst` at hop `m` iff the unstopped trajectory visits
`net.dst` at some hop `t ≤ m`. -/
theorem trace_fst_eq_dst_iff [DecidableEq V] (net : DataPlaneNetwork V n) (h : Cslib.BitString n)
    (m : ℕ) : (net.trace h m).1 = net.dst ↔ ∃ t ≤ m, (net.rawTrace h t).1 = net.dst := by
  classical
  constructor
  · intro hdst
    by_contra hnone
    push Not at hnone
    have heq : net.trace h m = net.rawTrace h m :=
      trace_eq_rawTrace_of_forall_ne_dst net h (fun s hs => hnone s hs.le)
    exact hnone m le_rfl (heq ▸ hdst)
  · rintro ⟨t, htm, ht⟩
    have hEx : ∃ s, (net.rawTrace h s).1 = net.dst := ⟨t, ht⟩
    let t₀ := Nat.find hEx
    have ht₀_eq : (net.rawTrace h t₀).1 = net.dst := Nat.find_spec hEx
    have ht₀_le : t₀ ≤ m := (Nat.find_min' hEx ht).trans htm
    have hmin : ∀ s < t₀, (net.rawTrace h s).1 ≠ net.dst :=
      fun s hs => Nat.find_min hEx hs
    have htr : (net.trace h t₀).1 = net.dst := by
      rw [trace_eq_rawTrace_of_forall_ne_dst net h hmin, ht₀_eq]
    exact trace_eq_dst_of_le net h ht₀_le htr

/-- Data plane property checker (`main.tex:242-252`): returns `true` iff a packet with initial
header `h` has not reached `net.dst` within `maxHops` hops (thus traversing more than `maxHops`
hops; `maxHops = 100` in Section 4.1). -/
def exceedsHops [DecidableEq V] (net : DataPlaneNetwork V n) (maxHops : ℕ)
    (h : Cslib.BitString n) : Bool :=
  decide ((net.trace h maxHops).1 ≠ net.dst)

/-- Semantic characterization of `exceedsHops`: `true` iff the unstopped packet trajectory never
reaches `net.dst` in `≤ maxHops` hops. -/
theorem exceedsHops_eq_true_iff [DecidableEq V] (net : DataPlaneNetwork V n) (maxHops : ℕ)
    (h : Cslib.BitString n) :
    net.exceedsHops maxHops h = true ↔ ∀ t ≤ maxHops, (net.rawTrace h t).1 ≠ net.dst := by
  simp only [exceedsHops, decide_eq_true_eq, ne_eq, trace_fst_eq_dst_iff]
  push Not
  rfl

/-- The Section 4.1 data plane NWV problem realized as an `NWVInstance`:
the network instance pairs the fixed network with the `n`-bit header, the protocol implementer
emulates `maxHops` forwarding steps, and the property checker inspects whether `dst` was reached. -/
def toNWVInstance [DecidableEq V] (net : DataPlaneNetwork V n) (maxHops : ℕ) :
    NWVInstance (DataPlaneNetwork V n × Cslib.BitString n) (V × Cslib.BitString n) n where
  generate h := (net, h)
  runProtocol inst := inst.1.trace inst.2 maxHops
  checkProperty _ st := decide (st.1 ≠ net.dst)

/-- The `NWVInstance` oracle for `net.toNWVInstance maxHops` agrees identically with
`net.exceedsHops maxHops`. -/
@[simp]
theorem toNWVInstance_oracle [DecidableEq V] (net : DataPlaneNetwork V n) (maxHops : ℕ)
    (h : Cslib.BitString n) :
    (net.toNWVInstance maxHops).oracle h = net.exceedsHops maxHops h := by rfl

end DataPlaneNetwork

/-- A walk-sound routing protocol (e.g., BGP/IGP convergence) mapping any surviving network graph
`H` and source-destination pair `(u, v)` to either a valid route (the vertex support of a walk in
`H` from `u` to `v`) or `none` (Section 4.2, `main.tex:255-264`). -/
@[ext]
structure RoutingProtocol (V : Type*) where
  /-- Computes a route from `u` to `v` in graph `H`, or `none` if unreachable / unrouted. -/
  route : SimpleGraph V → V → V → Option (List V)
  /-- Soundness: every returned route is the vertex support of a valid walk in `H`. -/
  route_valid : ∀ (H : SimpleGraph V) (u v : V) (p : List V),
    route H u v = some p → ∃ w : H.Walk u v, w.support = p

/-- A control plane network topology `G = (V, E)` with `n = |E|` indexed links and distinguished
source `C`, destination `D`, and waypoint `E` (Section 4.2, `main.tex:255-264`). -/
@[ext]
structure ControlPlaneNetwork (V : Type*) (n : ℕ) where
  /-- Underlying network graph `G = (V, E)`. -/
  graph : SimpleGraph V
  /-- Injective indexing of the `n = |E|` network links. -/
  link : Fin n ↪ Sym2 V
  /-- Every indexed link is an edge of `graph`. -/
  link_mem : ∀ i, link i ∈ graph.edgeSet
  /-- Every edge of `graph` is indexed by some `i : Fin n`. -/
  link_surj : ∀ e ∈ graph.edgeSet, ∃ i, link i = e
  /-- Source router `C`. -/
  src : V
  /-- Destination router `D`. -/
  dst : V
  /-- Waypoint router `E` that paths from `C` to `D` are checked to traverse. -/
  waypoint : V

namespace ControlPlaneNetwork

variable {V : Type*} {n : ℕ}

/-- The set of edges marked as failed (`x i = true`) by the `n`-bit failure vector `x`
(`main.tex:259, 263`). -/
def failedEdges (net : ControlPlaneNetwork V n) (x : Cslib.BitString n) : Set (Sym2 V) :=
  {e | ∃ i, x i = true ∧ net.link i = e}

/-- The surviving subgraph obtained by deleting all failed links from `net.graph`
(`main.tex:259`). -/
def survivingGraph (net : ControlPlaneNetwork V n) (x : Cslib.BitString n) : SimpleGraph V :=
  net.graph.deleteEdges (net.failedEdges x)

/-- Membership characterization for `failedEdges`. -/
theorem mem_failedEdges_iff (net : ControlPlaneNetwork V n) (x : Cslib.BitString n)
    (e : Sym2 V) : e ∈ net.failedEdges x ↔ ∃ i, x i = true ∧ net.link i = e := by rfl

/-- Deleting failed links yields a subgraph of the underlying topology `net.graph`. -/
theorem survivingGraph_le (net : ControlPlaneNetwork V n) (x : Cslib.BitString n) :
    net.survivingGraph x ≤ net.graph :=
  SimpleGraph.deleteEdges_le _

/-- Adjacency characterization in `survivingGraph`: two vertices are adjacent iff their edge is
an operational (`x i = false`) link of `net`. -/
theorem survivingGraph_adj_iff (net : ControlPlaneNetwork V n) (x : Cslib.BitString n) (u v : V) :
    (net.survivingGraph x).Adj u v ↔ ∃ i, net.link i = s(u, v) ∧ x i = false := by
  rw [survivingGraph, SimpleGraph.deleteEdges_adj, mem_failedEdges_iff]
  constructor
  · rintro ⟨huv, hnot⟩
    obtain ⟨i, hi⟩ := net.link_surj s(u, v) huv
    refine ⟨i, hi, ?_⟩
    cases hxi : x i
    · rfl
    · exact False.elim (hnot ⟨i, hxi, hi⟩)
  · rintro ⟨i, hi, hxi⟩
    refine ⟨?_, ?_⟩
    · have hmem := net.link_mem i
      rw [hi] at hmem
      exact hmem
    · rintro ⟨j, hxj, hj⟩
      have hij : j = i := net.link.injective (hj.trans hi.symm)
      subst hij
      simp [hxi] at hxj

/-- Adjacency along a specifically indexed link `net.link i = s(u, v)` holds in `survivingGraph x`
iff link `i` is operational (`x i = false`). -/
theorem survivingGraph_adj_of_link (net : ControlPlaneNetwork V n) (x : Cslib.BitString n)
    {i : Fin n} {u v : V} (h : net.link i = s(u, v)) :
    (net.survivingGraph x).Adj u v ↔ x i = false := by
  rw [survivingGraph_adj_iff]
  constructor
  · rintro ⟨j, hj, hxj⟩
    have hji : j = i := net.link.injective (hj.trans h.symm)
    exact hji ▸ hxj
  · intro hxi
    exact ⟨i, h, hxi⟩

/-- With no link failures (`fun _ ↦ false`), the surviving graph is identically `net.graph`. -/
@[simp]
theorem survivingGraph_zero (net : ControlPlaneNetwork V n) :
    net.survivingGraph (fun _ ↦ false) = net.graph := by
  ext u v
  rw [survivingGraph, SimpleGraph.deleteEdges_adj, mem_failedEdges_iff]
  simp

/-- Control plane property checker (`main.tex:263`): returns `true` iff at most `maxFailures`
links fail (`maxFailures = 10` in Section 4.2) and the converged route from `src` to `dst` in
the surviving graph reaches `dst` without passing through `waypoint`. -/
def avoidsWaypoint [DecidableEq V] (net : ControlPlaneNetwork V n) (proto : RoutingProtocol V)
    (maxFailures : ℕ) (x : Cslib.BitString n) : Bool :=
  decide (Cslib.BitString.weight x ≤ maxFailures) &&
    match proto.route (net.survivingGraph x) net.src net.dst with
    | some p => decide (net.waypoint ∉ p)
    | none => false

/-- Semantic characterization of `avoidsWaypoint`: `true` iff at most `maxFailures` links fail
and `proto` produces a route from `src` to `dst` in `survivingGraph x` avoiding `waypoint`. -/
theorem avoidsWaypoint_eq_true_iff [DecidableEq V] (net : ControlPlaneNetwork V n)
    (proto : RoutingProtocol V) (maxFailures : ℕ) (x : Cslib.BitString n) :
    net.avoidsWaypoint proto maxFailures x = true ↔
      Cslib.BitString.weight x ≤ maxFailures ∧
        ∃ p, proto.route (net.survivingGraph x) net.src net.dst = some p ∧ net.waypoint ∉ p := by
  unfold avoidsWaypoint
  cases hr : proto.route (net.survivingGraph x) net.src net.dst with
  | none => simp
  | some p => simp

/-- The Section 4.2 control plane NWV problem realized as an `NWVInstance`:
the Network Instance Generator deletes failed links, the Protocol Implementer runs `proto`,
and the Property Checker enforces both the `maxFailures` cutoff and waypoint avoidance. -/
def toNWVInstance [DecidableEq V] (net : ControlPlaneNetwork V n) (proto : RoutingProtocol V)
    (maxFailures : ℕ) : NWVInstance (SimpleGraph V) (Option (List V)) n where
  generate x := net.survivingGraph x
  runProtocol H := proto.route H net.src net.dst
  checkProperty x r :=
    decide (Cslib.BitString.weight x ≤ maxFailures) &&
      match r with
      | some p => decide (net.waypoint ∉ p)
      | none => false

/-- The `NWVInstance` oracle for `net.toNWVInstance proto maxFailures` agrees identically with
`net.avoidsWaypoint proto maxFailures`. -/
@[simp]
theorem toNWVInstance_oracle [DecidableEq V] (net : ControlPlaneNetwork V n)
    (proto : RoutingProtocol V) (maxFailures : ℕ) (x : Cslib.BitString n) :
    (net.toNWVInstance proto maxFailures).oracle x =
      net.avoidsWaypoint proto maxFailures x := by rfl

end ControlPlaneNetwork

end Papers.arxiv_2410_17184
