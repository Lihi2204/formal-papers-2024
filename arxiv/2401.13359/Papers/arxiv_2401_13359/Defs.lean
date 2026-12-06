module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Kutner, Iain A. Stewart,
   "Reconfigurable routing in data center networks", arXiv:2401.13359,
   https://arxiv.org/abs/2401.13359, DOI: https://doi.org/10.1016/j.tcs.2025.115154. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import PaperLib.Computability.Complexity.MaxWeightMatching
import Mathlib.Data.List.GetD

/-!
# Hybrid Reconfigurable Networks and the Reconfigurable Routing Problem (RRP)

This module formalizes Section 2 (Definitions 1–7) and Section 4 (polynomial families of networks)
of Kutner and Stewart, *Reconfigurable routing in data center networks* (`arXiv:2401.13359`,
`IAIN-SAND-Jan-18.tex`), together with uniform `NP`-membership of `RRP` and its restricted
variants.

## Main definitions

* `Papers.arxiv_2401_13359.StaticLink`, `HybridNetwork`, `Demand`, `RRPInstance`:
  hardware, workloads, and instances of RRP (Definitions 1–4).
* `Papers.arxiv_2401_13359.AugmentedStep`, `FlowPath.IsValid`, `FlowPath.weight`,
  `FlowPath.alternations`, `FlowPath.dynamicCount`: flow-paths in an augmented network `G(N)`
  and their restriction parameters `Δ_S`, `σ`, `δ`, `λ` (Definitions 2, 5–7).
* `Papers.arxiv_2401_13359.RRP`: the decision problem `RRP(Δ_S, σ, δ, λ)`.
* `Papers.arxiv_2401_13359.PolyGraphFamily`: polynomial families of static networks
  (Section 4, Footnote 1), with concrete `hypercubeFamily` and `completeGraphFamily` instances.
* `Papers.arxiv_2401_13359.RRP2Switched`, `RRP3Switched`, `RRPHypercube`,
  `RRPSigmaZeroOneSwitch`, `RRPClique`: the exact restricted RRP problems studied in Theorems 9–12
  and Corollary 1.

## Main results

* `Papers.arxiv_2401_13359.RRP_mem_NP`: `RRP ΔS σ δ lam ∈ NP encRRPInstance`.
* `Papers.arxiv_2401_13359.PolyGraphFamily.computableInPolyTime_firstGraphGe`: computing the
  smallest network in a polynomial family of size at least `N` runs in polynomial time in unary `N`.
-/

public section

namespace Papers.arxiv_2401_13359

/-- Sum over `Finset.range m` equals the list sum over `List.range m`. -/
theorem sum_range_eq_list_sum {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.range m, f i = ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

/-! ### Definition 1: Hybrid network hardware -/

/-- An undirected static link between nodes `u` and `v` with rational weight `weight ≥ 0`. -/
@[ext]
structure StaticLink where
  /-- First endpoint node. -/
  u : ℕ
  /-- Second endpoint node. -/
  v : ℕ
  /-- Transmission cost weight in `ℚ₊`. -/
  weight : ℚ
  deriving DecidableEq, Repr

/-- Binary encoding of a `StaticLink`. -/
enc_structure encStaticLink : StaticLink where
  u : encNat, v : encNat, weight : encRat

attribute [local fun_prop] encStaticLink_u_polyTime encStaticLink_v_polyTime
  encStaticLink_weight_polyTime encStaticLink_mk_polyTime

/-- Canonical unordered endpoint pair of a static link. -/
@[expose]
def StaticLink.pairKey (e : StaticLink) : ℕ × ℕ :=
  (min e.u e.v, max e.u e.v)

theorem StaticLink.pairKey_eq (e : StaticLink) : e.pairKey = (min e.u e.v, max e.u e.v) := rfl

/-- A hybrid network `G(S)` (Definition 1, `def:hybridnet`): a static undirected graph on
`{0, …, numNodes - 1}` with weighted static links, a set of switches `{0, …, numSwitches - 1}`,
and a list of switch links `(node, switch)` bijectively pairing external ports with switch ports. -/
@[ext]
structure HybridNetwork where
  /-- Number of nodes `|V|` (encoded in unary). -/
  numNodes : ℕ
  /-- Weighted undirected static links `E` of the static network `G`. -/
  staticLinks : List StaticLink
  /-- Number of optical switches `|S|` (encoded in unary). -/
  numSwitches : ℕ
  /-- Switch links `(v, s)` pairing external ports of node `v` with switch ports of switch `s`. -/
  switchLinks : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- List encoding of static links for `enc_structure`. -/
abbrev encStaticLinkList : List StaticLink ↪ List Bool := encList encStaticLink

/-- List encoding of switch links for `enc_structure`. -/
abbrev encSwitchLinkList : List (ℕ × ℕ) ↪ List Bool := encList (encPair encNat encNat)

/-- Encoding of `HybridNetwork` with unary node and switch counts. -/
enc_structure encHybridNetwork : HybridNetwork where
  numNodes : encUnary, staticLinks : encStaticLinkList,
  numSwitches : encUnary, switchLinks : encSwitchLinkList

attribute [local fun_prop] encHybridNetwork_numNodes_polyTime encHybridNetwork_staticLinks_polyTime
  encHybridNetwork_numSwitches_polyTime encHybridNetwork_switchLinks_polyTime
  encHybridNetwork_mk_polyTime

/-- Number of external ports `ρ_e(v)` of node `v` in `G(S)`. -/
@[expose]
def HybridNetwork.extPortDegree (G : HybridNetwork) (v : ℕ) : ℕ :=
  (G.switchLinks.filter fun p => p.1 == v).length

/-- Number of switch ports `ρ_s(s)` of switch `s` in `G(S)`. -/
@[expose]
def HybridNetwork.switchPortDegree (G : HybridNetwork) (s : ℕ) : ℕ :=
  (G.switchLinks.filter fun p => p.2 == s).length

/-- Well-formedness of a hybrid network `G(S)` (Definition 1): static links are loopless, simple,
have nonnegative rational weights, switch links connect valid nodes and switches, and every switch
has at least 2 switch ports (`ρ_s(s) ∈ ℕ \ {0, 1}`). -/
@[expose]
def HybridNetwork.IsWellFormed (G : HybridNetwork) : Prop :=
  (∀ e ∈ G.staticLinks, e.u < G.numNodes ∧ e.v < G.numNodes ∧ e.u ≠ e.v ∧ 0 ≤ e.weight) ∧
    (G.staticLinks.map StaticLink.pairKey).Nodup ∧
    (∀ p ∈ G.switchLinks, p.1 < G.numNodes ∧ p.2 < G.numSwitches) ∧
    (∀ s < G.numSwitches, 2 ≤ G.switchPortDegree s)

/-- Static link weight lookup between `a` and `b` (returns `none` if no static link joins them). -/
@[expose]
def HybridNetwork.staticLinkWeight? (G : HybridNetwork) (a b : ℕ) : Option ℚ :=
  (G.staticLinks.find? fun e => (e.u == a && e.v == b) || (e.u == b && e.v == a)).map
    StaticLink.weight

/-- Predicate that a static link joins `a` and `b` with weight `w`. -/
@[expose]
def HybridNetwork.HasStaticLink (G : HybridNetwork) (a b : ℕ) (w : ℚ) : Prop :=
  ∃ e ∈ G.staticLinks, ((e.u = a ∧ e.v = b) ∨ (e.u = b ∧ e.v = a)) ∧ e.weight = w

/-! ### Definition 2: Configurations and augmented networks -/

/-- A configuration `N` of `G(S)` (Definition 2, `def:confighybridnet`): a set of unordered pairs
`(i, j)` (`i < j`) of switch-link indices such that each pair joins two distinct ports of the same
switch and all port indices involved across `N` are pairwise distinct. -/
@[expose]
def HybridNetwork.IsConfiguration (G : HybridNetwork) (N : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ N, p.1 < p.2 ∧ p.2 < G.switchLinks.length ∧
      (G.switchLinks.getD p.1 (0, 0)).2 = (G.switchLinks.getD p.2 (0, 0)).2) ∧
    ∀ p₁ ∈ N, ∀ p₂ ∈ N, p₁ ≠ p₂ →
      p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2

/-- Node `a` and node `b` are joined by a dynamic link under configuration `N`. -/
@[expose]
def HybridNetwork.HasDynamicLink (G : HybridNetwork) (N : Finset (ℕ × ℕ)) (a b : ℕ) : Prop :=
  ∃ p ∈ N,
    ((G.switchLinks.getD p.1 (0, 0)).1 = a ∧ (G.switchLinks.getD p.2 (0, 0)).1 = b) ∨
    ((G.switchLinks.getD p.1 (0, 0)).1 = b ∧ (G.switchLinks.getD p.2 (0, 0)).1 = a)

theorem HybridNetwork.extPortDegree_eq (G : HybridNetwork) (v : ℕ) :
    G.extPortDegree v = (G.switchLinks.filter fun p => p.1 == v).length := rfl
theorem HybridNetwork.switchPortDegree_eq (G : HybridNetwork) (s : ℕ) :
    G.switchPortDegree s = (G.switchLinks.filter fun p => p.2 == s).length := rfl
theorem HybridNetwork.isWellFormed_iff (G : HybridNetwork) :
    G.IsWellFormed ↔
      (∀ e ∈ G.staticLinks, e.u < G.numNodes ∧ e.v < G.numNodes ∧ e.u ≠ e.v ∧ 0 ≤ e.weight) ∧
      (G.staticLinks.map StaticLink.pairKey).Nodup ∧
      (∀ p ∈ G.switchLinks, p.1 < G.numNodes ∧ p.2 < G.numSwitches) ∧
      (∀ s < G.numSwitches, 2 ≤ G.switchPortDegree s) := by rfl
theorem HybridNetwork.staticLinkWeight?_eq (G : HybridNetwork) (a b : ℕ) :
    G.staticLinkWeight? a b =
      (G.staticLinks.find? fun e => (e.u == a && e.v == b) || (e.u == b && e.v == a)).map
        StaticLink.weight := rfl
theorem HybridNetwork.hasStaticLink_iff (G : HybridNetwork) (a b : ℕ) (w : ℚ) :
    G.HasStaticLink a b w ↔
      ∃ e ∈ G.staticLinks, ((e.u = a ∧ e.v = b) ∨ (e.u = b ∧ e.v = a)) ∧ e.weight = w := by rfl
theorem HybridNetwork.isConfiguration_iff (G : HybridNetwork) (N : Finset (ℕ × ℕ)) :
    G.IsConfiguration N ↔
      (∀ p ∈ N, p.1 < p.2 ∧ p.2 < G.switchLinks.length ∧
        (G.switchLinks.getD p.1 (0, 0)).2 = (G.switchLinks.getD p.2 (0, 0)).2) ∧
      ∀ p₁ ∈ N, ∀ p₂ ∈ N, p₁ ≠ p₂ →
        p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2 := by rfl
theorem HybridNetwork.hasDynamicLink_iff (G : HybridNetwork) (N : Finset (ℕ × ℕ)) (a b : ℕ) :
    G.HasDynamicLink N a b ↔
      ∃ p ∈ N,
        ((G.switchLinks.getD p.1 (0, 0)).1 = a ∧ (G.switchLinks.getD p.2 (0, 0)).1 = b) ∨
        ((G.switchLinks.getD p.1 (0, 0)).1 = b ∧ (G.switchLinks.getD p.2 (0, 0)).1 = a) := by rfl

/-- Under a configuration `N`, every node `v` is incident to at most `extPortDegree v` dynamic
links (counted by distinct port pairs in `N`). -/
theorem HybridNetwork.card_incident_dynamic_le {G : HybridNetwork} {N : Finset (ℕ × ℕ)}
    (hN : G.IsConfiguration N) (v : ℕ) :
    (N.filter fun p =>
      (G.switchLinks.getD p.1 (0, 0)).1 = v ∨ (G.switchLinks.getD p.2 (0, 0)).1 = v).card ≤
      G.extPortDegree v := by
  classical
  let portOf (p : ℕ × ℕ) : ℕ :=
    if (G.switchLinks.getD p.1 (0, 0)).1 = v then p.1 else p.2
  let ports : Finset ℕ := (Finset.range G.switchLinks.length).filter fun i =>
    (G.switchLinks.getD i (0, 0)).1 = v
  have hmaps : ∀ p ∈ N.filter (fun p =>
      (G.switchLinks.getD p.1 (0, 0)).1 = v ∨ (G.switchLinks.getD p.2 (0, 0)).1 = v),
      portOf p ∈ ports := by
    intro p hp
    have hpN := (Finset.mem_filter.mp hp).1
    have hinc := (Finset.mem_filter.mp hp).2
    have hlt := hN.1 p hpN
    simp only [portOf, ports, Finset.mem_filter, Finset.mem_range]
    rcases hinc with h1 | h2
    · simp only [h1, ↓reduceIte]; exact ⟨by omega, trivial⟩
    · by_cases h1 : (G.switchLinks.getD p.1 (0, 0)).1 = v
      · simp only [h1, ↓reduceIte]; exact ⟨by omega, trivial⟩
      · simp only [h1, ↓reduceIte]; exact ⟨hlt.2.1, h2⟩
  have hinj : Set.InjOn portOf
      ↑(N.filter fun p =>
        (G.switchLinks.getD p.1 (0, 0)).1 = v ∨ (G.switchLinks.getD p.2 (0, 0)).1 = v) := by
    intro p1 hp1 p2 hp2 hpeq
    by_contra hne
    have hd := hN.2 p1 (Finset.mem_filter.mp hp1).1 p2 (Finset.mem_filter.mp hp2).1 hne
    dsimp only [portOf] at hpeq
    split_ifs at hpeq <;> tauto
  have hcard_ports : ports.card = G.extPortDegree v := by
    unfold HybridNetwork.extPortDegree
    have hlist : (G.switchLinks.filter fun p => p.1 == v).length =
        ((List.range G.switchLinks.length).filter fun i =>
          (G.switchLinks.getD i (0, 0)).1 == v).length := by
      have hmap : (List.range G.switchLinks.length).map (fun i => G.switchLinks.getD i (0, 0)) =
          G.switchLinks := List.ext_getElem (by simp) fun i hi _ => by
        simp only [List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem _ _ (by simpa using hi)]
      conv_lhs => rw [← hmap, List.filter_map, List.length_map]
      rfl
    rw [hlist, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1; ext i; simp [ports]
  calc
    (N.filter fun p =>
        (G.switchLinks.getD p.1 (0, 0)).1 = v ∨ (G.switchLinks.getD p.2 (0, 0)).1 = v).card
        = ((N.filter fun p =>
            (G.switchLinks.getD p.1 (0, 0)).1 = v ∨
              (G.switchLinks.getD p.2 (0, 0)).1 = v).image portOf).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ ports.card := Finset.card_le_card fun i hi => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi; exact hmaps p hp
    _ = G.extPortDegree v := hcard_ports

/-! ### Definitions 3–7: Workloads, flow-paths, and problem RRP -/

/-- A positive entry `D[u, v] = amount > 0` of a workload matrix `D` (Definition 3). -/
@[ext]
structure Demand where
  /-- Source node `u`. -/
  u : ℕ
  /-- Destination node `v`. -/
  v : ℕ
  /-- Positive rational workload `D[u, v] > 0`. -/
  amount : ℚ
  deriving DecidableEq, Repr

/-- Binary encoding of a `Demand`. -/
enc_structure encDemand : Demand where
  u : encNat, v : encNat, amount : encRat

attribute [local fun_prop] encDemand_u_polyTime encDemand_v_polyTime
  encDemand_amount_polyTime encDemand_mk_polyTime

/-- An instance `(G(S), μ, D, κ)` of the Reconfigurable Routing Problem RRP (Definition 4). -/
@[ext]
structure RRPInstance where
  /-- The hybrid network `G(S)`. -/
  network : HybridNetwork
  /-- Fixed dynamic link weight `μ ∈ ℚ₊`. -/
  mu : ℚ
  /-- Sparse list of positive node-to-node workload entries `D[u, v] > 0`. -/
  demands : List Demand
  /-- Target upper bound `κ ≥ 0` on total workload cost. -/
  kappa : ℚ
  deriving DecidableEq, Repr

/-- List encoding of demands for `enc_structure`. -/
abbrev encDemandList : List Demand ↪ List Bool := encList encDemand

/-- Encoding of an `RRPInstance`. -/
enc_structure encRRPInstance : RRPInstance where
  network : encHybridNetwork, mu : encRat, demands : encDemandList, kappa : encRat

attribute [local fun_prop] encRRPInstance_network_polyTime encRRPInstance_mu_polyTime
  encRRPInstance_demands_polyTime encRRPInstance_kappa_polyTime encRRPInstance_mk_polyTime

/-- A single step along a flow-path in `G(N)`: moves to `next` using either a dynamic link
(`isDynamic = true`, weight `μ`) or a static link (`isDynamic = false`, weight from `G`). -/
@[ext]
structure AugmentedStep where
  /-- Next vertex visited by this step. -/
  next : ℕ
  /-- `true` if this step traverses a dynamic link, `false` if it traverses a static link. -/
  isDynamic : Bool
  deriving DecidableEq, Repr

/-- Binary encoding of an `AugmentedStep`. -/
enc_structure encAugmentedStep : AugmentedStep where
  next : encNat, isDynamic : encBool

attribute [local fun_prop] encAugmentedStep_next_polyTime encAugmentedStep_isDynamic_polyTime
  encAugmentedStep_mk_polyTime

namespace FlowPath

/-- Endpoint reached by starting at `cur` and following `steps`. -/
@[expose]
def endpoint (cur : ℕ) : List AugmentedStep → ℕ
  | [] => cur
  | s :: rest => endpoint s.next rest

/-- Number of alternations between static and dynamic links along `steps` (Definition 6). -/
@[expose]
def alternations : List AugmentedStep → ℕ
  | [] => 0
  | [_] => 0
  | s₁ :: s₂ :: rest =>
    (if s₁.isDynamic != s₂.isDynamic then 1 else 0) + alternations (s₂ :: rest)

/-- Number of dynamic links traversed along `steps` (Definition 7). -/
@[expose]
def dynamicCount (steps : List AugmentedStep) : ℕ :=
  (steps.filter AugmentedStep.isDynamic).length

/-- Whether `steps` is a valid walk from `u` to `v` in `G(N)`. -/
@[expose]
def IsValid (G : HybridNetwork) (N : Finset (ℕ × ℕ)) (u v : ℕ) : List AugmentedStep → Prop
  | [] => u = v
  | s :: rest =>
    (if s.isDynamic then G.HasDynamicLink N u s.next
     else ∃ w, G.HasStaticLink u s.next w) ∧
    IsValid G N s.next v rest

/-- Total link weight `wt_{G(N)}(p)` of a flow-path `p` starting at `cur`. -/
@[expose]
noncomputable def weight (G : HybridNetwork) (μ : ℚ) (cur : ℕ) : List AugmentedStep → ℚ
  | [] => 0
  | s :: rest =>
    (if s.isDynamic then μ else (G.staticLinkWeight? cur s.next).getD 0) +
      weight G μ s.next rest

/-- Policy bounds `(σ, δ, λ)` on a flow-path (Definitions 6–7): at most `σ` alternations, at most
`δ` dynamic links, and at most `λ` links in total. -/
@[expose]
def SatisfiesBounds (σ δ lam : WithTop ℕ) (steps : List AugmentedStep) : Prop :=
  (alternations steps : WithTop ℕ) ≤ σ ∧
    (dynamicCount steps : WithTop ℕ) ≤ δ ∧
    (steps.length : WithTop ℕ) ≤ lam

@[simp] theorem endpoint_nil (cur : ℕ) : endpoint cur [] = cur := rfl
@[simp] theorem endpoint_cons (cur : ℕ) (s : AugmentedStep) (rest : List AugmentedStep) :
    endpoint cur (s :: rest) = endpoint s.next rest := rfl

@[simp] theorem alternations_nil : alternations [] = 0 := rfl
@[simp] theorem alternations_singleton (s : AugmentedStep) : alternations [s] = 0 := rfl
@[simp] theorem alternations_cons_cons (s₁ s₂ : AugmentedStep) (rest : List AugmentedStep) :
    alternations (s₁ :: s₂ :: rest) =
      (if s₁.isDynamic != s₂.isDynamic then 1 else 0) + alternations (s₂ :: rest) := rfl

theorem dynamicCount_eq (steps : List AugmentedStep) :
    dynamicCount steps = (steps.filter AugmentedStep.isDynamic).length := rfl
@[simp] theorem dynamicCount_nil : dynamicCount [] = 0 := rfl
@[simp] theorem dynamicCount_cons (s : AugmentedStep) (rest : List AugmentedStep) :
    dynamicCount (s :: rest) = (if s.isDynamic then 1 else 0) + dynamicCount rest := by
  unfold dynamicCount; cases hs : s.isDynamic <;> simp [hs, Nat.add_comm]

@[simp] theorem isValid_nil (G : HybridNetwork) (N : Finset (ℕ × ℕ)) (u v : ℕ) :
    IsValid G N u v [] ↔ u = v := by rfl
@[simp] theorem isValid_cons (G : HybridNetwork) (N : Finset (ℕ × ℕ)) (u v : ℕ)
    (s : AugmentedStep) (rest : List AugmentedStep) :
    IsValid G N u v (s :: rest) ↔
      (if s.isDynamic then G.HasDynamicLink N u s.next else ∃ w, G.HasStaticLink u s.next w) ∧
      IsValid G N s.next v rest := by rfl

@[simp] theorem weight_nil (G : HybridNetwork) (μ : ℚ) (cur : ℕ) : weight G μ cur [] = 0 := rfl
@[simp] theorem weight_cons (G : HybridNetwork) (μ : ℚ) (cur : ℕ) (s : AugmentedStep)
    (rest : List AugmentedStep) :
    weight G μ cur (s :: rest) =
      (if s.isDynamic then μ else (G.staticLinkWeight? cur s.next).getD 0) +
        weight G μ s.next rest := rfl

theorem satisfiesBounds_iff (σ δ lam : WithTop ℕ) (steps : List AugmentedStep) :
    SatisfiesBounds σ δ lam steps ↔
      (alternations steps : WithTop ℕ) ≤ σ ∧ (dynamicCount steps : WithTop ℕ) ≤ δ ∧
      (steps.length : WithTop ℕ) ≤ lam := Iff.rfl

theorem weight_nonneg {G : HybridNetwork} {μ : ℚ} (hG : G.IsWellFormed) (hμ : 0 ≤ μ)
    (cur : ℕ) (steps : List AugmentedStep) : 0 ≤ weight G μ cur steps := by
  induction steps generalizing cur with
  | nil => simp [weight]
  | cons s rest ih =>
    simp only [weight]
    have hstep : 0 ≤ if s.isDynamic then μ else (G.staticLinkWeight? cur s.next).getD 0 := by
      split_ifs
      · exact hμ
      · unfold HybridNetwork.staticLinkWeight?
        cases hfind : G.staticLinks.find?
            (fun e => (e.u == cur && e.v == s.next) || (e.u == s.next && e.v == cur)) with
        | none => simp
        | some e =>
          simp only [Option.map_some, Option.getD_some]
          exact (hG.1 e (List.mem_of_find?_eq_some hfind)).2.2.2
    linarith [ih s.next]

theorem weight_append (G : HybridNetwork) (μ : ℚ) (cur : ℕ) (p q : List AugmentedStep) :
    weight G μ cur (p ++ q) = weight G μ cur p + weight G μ (endpoint cur p) q := by
  induction p generalizing cur with
  | nil => rw [List.nil_append, weight_nil G, zero_add]; rfl
  | cons s rest ih =>
    simp only [List.cons_append, weight, endpoint, ih, add_assoc]

theorem endpoint_append (cur : ℕ) (p q : List AugmentedStep) :
    endpoint cur (p ++ q) = endpoint (endpoint cur p) q := by
  induction p generalizing cur with
  | nil => rfl
  | cons s rest ih => exact ih s.next

theorem isValid_append {G : HybridNetwork} {N : Finset (ℕ × ℕ)} {u w v : ℕ}
    {p q : List AugmentedStep} :
    IsValid G N u w p → IsValid G N w v q → IsValid G N u v (p ++ q) := by
  induction p generalizing u with
  | nil =>
    intro h1 h2; simp only [IsValid] at h1; subst h1; exact h2
  | cons s rest ih =>
    intro ⟨hs, hr⟩ hq
    exact ⟨hs, ih hr hq⟩

theorem isValid_endpoint {G : HybridNetwork} {N : Finset (ℕ × ℕ)} {u v : ℕ}
    {p : List AugmentedStep} (h : IsValid G N u v p) : endpoint u p = v := by
  induction p generalizing u with
  | nil => exact h
  | cons s rest ih => exact ih h.2

theorem alternations_le_length (p : List AugmentedStep) :
    alternations p ≤ p.length := by
  induction p with
  | nil => simp [alternations]
  | cons s rest ih =>
    cases rest with
    | nil => simp [alternations]
    | cons s2 rest2 =>
      simp only [alternations, List.length_cons] at ih ⊢
      split_ifs <;> omega

theorem alternations_append_le (p q : List AugmentedStep) :
    alternations (p ++ q) ≤ alternations p + alternations q + 1 := by
  induction p with
  | nil => simp [alternations]
  | cons s rest ih =>
    cases rest with
    | nil =>
      cases q with
      | nil => simp [alternations]
      | cons t ts => simp only [List.singleton_append, alternations]; split_ifs <;> omega
    | cons s2 rest2 =>
      simp only [List.cons_append, alternations] at ih ⊢
      omega

/-- Splicing out a subwalk `q` starting and ending at the same vertex `w` preserves validity and
never increases weight, dynamic count, or length; moreover, if `q` is non-empty, the result is
strictly shorter. -/
theorem splice_cycle_le {G : HybridNetwork} {N : Finset (ℕ × ℕ)} {μ : ℚ}
    (hG : G.IsWellFormed) (hμ : 0 ≤ μ) {u v : ℕ} {p q r : List AugmentedStep}
    (hvalid : IsValid G N u v (p ++ q ++ r))
    (hcyc : endpoint (endpoint u p) q = endpoint u p) :
    IsValid G N u v (p ++ r) ∧
      weight G μ u (p ++ r) ≤ weight G μ u (p ++ q ++ r) ∧
      dynamicCount (p ++ r) ≤ dynamicCount (p ++ q ++ r) ∧
      (p ++ r).length ≤ (p ++ q ++ r).length := by
  have hsplit : ∀ {a b : ℕ} {l1 l2 : List AugmentedStep},
      IsValid G N a b (l1 ++ l2) →
      IsValid G N a (endpoint a l1) l1 ∧ IsValid G N (endpoint a l1) b l2 := by
    intro a b l1 l2 h
    induction l1 generalizing a with
    | nil => exact ⟨rfl, h⟩
    | cons s rest ih =>
      obtain ⟨hs, hr⟩ := h
      obtain ⟨h1, h2⟩ := ih hr
      exact ⟨⟨hs, h1⟩, h2⟩
  have h1 := hsplit hvalid
  have h2 := hsplit h1.1
  have hpr : IsValid G N u v (p ++ r) := by
    refine isValid_append h2.1 ?_
    rw [← hcyc, ← endpoint_append]
    exact h1.2
  have hwt : weight G μ u (p ++ r) ≤ weight G μ u (p ++ q ++ r) := by
    rw [weight_append, weight_append, weight_append, endpoint_append, hcyc]
    have hq0 := weight_nonneg hG hμ (endpoint u p) q
    linarith
  have hdyn : dynamicCount (p ++ r) ≤ dynamicCount (p ++ q ++ r) := by
    simp only [dynamicCount, List.filter_append, List.length_append]; omega
  have hlen : (p ++ r).length ≤ (p ++ q ++ r).length := by
    simp only [List.length_append]; omega
  exact ⟨hpr, hwt, hdyn, hlen⟩

private theorem alternations_append_eq (l1 l2 : List AugmentedStep)
    (h1 : l1 ≠ []) (h2 : l2 ≠ []) :
    alternations (l1 ++ l2) =
      alternations l1 + alternations l2 +
        (if (l1.getLast?.map (·.isDynamic)) != (l2.head?.map (·.isDynamic)) then 1 else 0) := by
  induction l1 with
  | nil => exact absurd rfl h1
  | cons s t ih =>
    cases t with
    | nil =>
      cases l2 with
      | nil => exact absurd rfl h2
      | cons t0 ts => simp [alternations, add_comm]
    | cons s2 t2 =>
      simp only [List.cons_append, alternations, List.getLast?_cons_cons] at ih ⊢
      rw [ih (List.cons_ne_nil _ _)]
      omega

private theorem alternations_const {l : List AugmentedStep} {b : Bool}
    (hl : ∀ s ∈ l, s.isDynamic = b) : alternations l = 0 := by
  induction l with
  | nil => rfl
  | cons s t ih =>
    cases t with
    | nil => rfl
    | cons s2 t2 =>
      simp only [alternations]
      have hs : s.isDynamic = b := hl s (List.mem_cons_self ..)
      have hs2 : s2.isDynamic = b := hl s2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rw [hs, hs2]; simp [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]

/-- Replacing a constant-type subwalk `q` with an empty list or another constant-type subwalk `q'`
of the same type never increases `alternations`. -/
private theorem alternations_replace_const {pre q q' suf : List AugmentedStep} {b : Bool}
    (hq : ∀ s ∈ q, s.isDynamic = b) (hq' : ∀ s ∈ q', s.isDynamic = b) (hqne : q ≠ []) :
    alternations (pre ++ q' ++ suf) ≤ alternations (pre ++ q ++ suf) := by
  have h1 : ∀ l : List AugmentedStep, l ≠ [] → (∀ s ∈ l, s.isDynamic = b) →
      l.head?.map (·.isDynamic) = some b ∧ l.getLast?.map (·.isDynamic) = some b := by
    intro l hl hlb
    have hsh : l.head? = some (l.head hl) := List.head?_eq_some_head hl
    have hsl : l.getLast? = some (l.getLast hl) := List.getLast?_eq_some_getLast hl
    exact ⟨by simp [hsh, hlb _ (List.head_mem hl)],
      by simp [hsl, hlb _ (List.getLast_mem hl)]⟩
  have hq_ends := h1 q hqne hq
  by_cases hq'e : q' = []
  · subst hq'e
    simp only [List.append_nil]
    by_cases hpre : pre = []
    · subst hpre; simp only [List.nil_append]
      by_cases hsuf : suf = []
      · subst hsuf; exact Nat.zero_le _
      · rw [alternations_append_eq q suf hqne hsuf, alternations_const hq]; omega
    · by_cases hsuf : suf = []
      · subst hsuf; simp only [List.append_nil]
        rw [alternations_append_eq pre q hpre hqne, alternations_const hq]; omega
      · rw [alternations_append_eq pre suf hpre hsuf,
          alternations_append_eq (pre ++ q) suf (List.append_ne_nil_of_right_ne_nil pre hqne) hsuf,
          alternations_append_eq pre q hpre hqne, alternations_const hq]
        have hlast : (pre ++ q).getLast? = q.getLast? := List.getLast?_append_of_ne_nil pre hqne
        rw [hlast, hq_ends.1, hq_ends.2, List.getLast?_eq_some_getLast hpre,
          List.head?_eq_some_head hsuf]
        simp only [Option.map_some]
        by_cases hbp : (pre.getLast hpre).isDynamic = true <;>
          by_cases hbs : (suf.head hsuf).isDynamic = true <;>
          cases b <;> simp [hbp, hbs] <;> omega
  · have hq'_ends := h1 q' hq'e hq'
    by_cases hpre : pre = []
    · subst hpre; simp only [List.nil_append]
      by_cases hsuf : suf = []
      · subst hsuf; simp only [List.append_nil]
        rw [alternations_const hq', alternations_const hq]
      · rw [alternations_append_eq q' suf hq'e hsuf, alternations_append_eq q suf hqne hsuf,
          alternations_const hq', alternations_const hq, hq'_ends.2, hq_ends.2]
    · by_cases hsuf : suf = []
      · subst hsuf; simp only [List.append_nil]
        rw [alternations_append_eq pre q' hpre hq'e, alternations_append_eq pre q hpre hqne,
          alternations_const hq', alternations_const hq, hq'_ends.1, hq_ends.1]
      · rw [alternations_append_eq (pre ++ q') suf (List.append_ne_nil_of_right_ne_nil pre hq'e)
        hsuf,
          alternations_append_eq pre q' hpre hq'e,
          alternations_append_eq (pre ++ q) suf (List.append_ne_nil_of_right_ne_nil pre hqne) hsuf,
          alternations_append_eq pre q hpre hqne,
          alternations_const hq', alternations_const hq,
          List.getLast?_append_of_ne_nil pre hq'e, List.getLast?_append_of_ne_nil pre hqne,
          hq'_ends.1, hq'_ends.2, hq_ends.1, hq_ends.2]

/-- Partition a list of steps into maximal runs of constant `isDynamic`. -/
private def constantBlocks : List AugmentedStep → List (List AugmentedStep)
  | [] => []
  | [s] => [[s]]
  | s₁ :: s₂ :: rest =>
    match constantBlocks (s₂ :: rest) with
    | b :: bs => if s₁.isDynamic == s₂.isDynamic then (s₁ :: b) :: bs else [s₁] :: b :: bs
    | [] => [[s₁]]

private theorem constantBlocks_spec (p : List AugmentedStep) :
    (constantBlocks p).flatten = p ∧
      (∀ b ∈ constantBlocks p, b ≠ [] ∧ ∃ c : Bool, ∀ s ∈ b, s.isDynamic = c) ∧
      (constantBlocks p).length ≤ alternations p + 1 := by
  induction p with
  | nil => simp [constantBlocks]
  | cons s rest ih =>
    cases rest with
    | nil =>
      refine ⟨by simp [constantBlocks], ?_, by simp [constantBlocks, alternations]⟩
      intro b hb; simp only [constantBlocks, List.mem_singleton] at hb; subst hb
      exact ⟨List.cons_ne_nil _ _, s.isDynamic, fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; rfl⟩
    | cons s2 rest2 =>
      obtain ⟨hflat, hall, hlen⟩ := ih
      have hne_rec : constantBlocks (s2 :: rest2) ≠ [] := by
        intro h; rw [h] at hflat; simp at hflat
      obtain ⟨b0, bs0, hcb⟩ := List.exists_cons_of_ne_nil hne_rec
      have hb0_info := hall b0 (hcb ▸ List.mem_cons_self ..)
      have hb0_head : b0.head? = some s2 := by
        have hfl2 : b0 ++ bs0.flatten = s2 :: rest2 := by
          simpa [hcb] using hflat
        cases b0 with
        | nil => exact absurd rfl hb0_info.1
        | cons x xs => simp at hfl2; simp [hfl2.1]
      have hs2_c : ∀ c, (∀ x ∈ b0, x.isDynamic = c) → s2.isDynamic = c := fun c hc =>
        hc s2 (List.mem_of_head? hb0_head)
      have hcb_len : (constantBlocks (s2 :: rest2)).length = bs0.length + 1 := by
        rw [hcb, List.length_cons]
      simp only [constantBlocks, hcb, alternations]
      by_cases heq : s.isDynamic = s2.isDynamic
      · have hb1 : (s.isDynamic == s2.isDynamic) = true := beq_iff_eq.mpr heq
        have hb2 : (s.isDynamic != s2.isDynamic) = false := by simp [heq]
        simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true]
        refine ⟨by simpa [hcb] using congrArg (s :: ·) hflat, ?_, ?_⟩
        · intro b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hbs
          · obtain ⟨c, hc⟩ := hb0_info.2
            refine ⟨List.cons_ne_nil _ _, c, fun x hx => ?_⟩
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · rw [heq, hs2_c c hc]
            · exact hc x hx
          · exact hall b (hcb ▸ List.mem_cons_of_mem _ hbs)
        · simp only [List.length_cons]; omega
      · have hb1 : (s.isDynamic == s2.isDynamic) = false := beq_false_of_ne heq
        have hb2 : (s.isDynamic != s2.isDynamic) = true := by simp [heq]
        simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true]
        refine ⟨by simpa [hcb] using congrArg (s :: ·) hflat, ?_, ?_⟩
        · intro b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | rfl | hbs
          · exact ⟨List.cons_ne_nil _ _, s.isDynamic, fun x hx => by
              simp only [List.mem_singleton] at hx; subst hx; rfl⟩
          · exact hb0_info
          · exact hall b (hcb ▸ List.mem_cons_of_mem _ hbs)
        · simp only [List.length_cons]; omega

/-- Any valid flow-path in a well-formed hybrid network can be shortened to have length at most
`G.numNodes * G.numNodes` without increasing weight, alternations, dynamic count, or length. -/
theorem exists_short_valid {G : HybridNetwork} {N : Finset (ℕ × ℕ)} {μ : ℚ}
    (hG : G.IsWellFormed) (hN : G.IsConfiguration N) (hμ : 0 ≤ μ)
    {σ δ lam : WithTop ℕ} {u v : ℕ} {p : List AugmentedStep}
    (hvalid : IsValid G N u v p) (hbounds : SatisfiesBounds σ δ lam p) :
    ∃ p' : List AugmentedStep,
      IsValid G N u v p' ∧ SatisfiesBounds σ δ lam p' ∧
      weight G μ u p' ≤ weight G μ u p ∧
      p'.length ≤ G.numNodes * G.numNodes := by
  have hverts_lt : ∀ (w1 w2 : ℕ) (l : List AugmentedStep),
      IsValid G N w1 w2 l → l ≠ [] → w1 < G.numNodes ∧ w2 < G.numNodes := by
    intro w1 w2 l hl hne
    induction l generalizing w1 with
    | nil => exact absurd rfl hne
    | cons s rest ih_l =>
      have hstep : w1 < G.numNodes ∧ s.next < G.numNodes := by
        rcases hl.1 with h
        split_ifs at h with hdyn
        · obtain ⟨q, hq, hq1 | hq2⟩ := h
          · have hql := hN.1 q hq
            have h1 := (hG.2.2.1 (G.switchLinks.getD q.1 (0, 0)) (by
              rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)).1
            have h2 := (hG.2.2.1 (G.switchLinks.getD q.2 (0, 0)) (by
              rw [List.getD_eq_getElem _ _ hql.2.1]; exact List.getElem_mem _)).1
            exact ⟨hq1.1 ▸ h1, hq1.2 ▸ h2⟩
          · have hql := hN.1 q hq
            have h1 := (hG.2.2.1 (G.switchLinks.getD q.1 (0, 0)) (by
              rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)).1
            have h2 := (hG.2.2.1 (G.switchLinks.getD q.2 (0, 0)) (by
              rw [List.getD_eq_getElem _ _ hql.2.1]; exact List.getElem_mem _)).1
            exact ⟨hq2.2 ▸ h2, hq2.1 ▸ h1⟩
        · obtain ⟨_, e, he, he1 | he2, _⟩ := h
          · have hwf_e := hG.1 e he; exact ⟨he1.1 ▸ hwf_e.1, he1.2 ▸ hwf_e.2.1⟩
          · have hwf_e := hG.1 e he; exact ⟨he2.2 ▸ hwf_e.2.1, he2.1 ▸ hwf_e.1⟩
      cases rest with
      | nil => exact ⟨hstep.1, (hl.2 : s.next = w2) ▸ hstep.2⟩
      | cons _ _ => exact ⟨hstep.1, (ih_l s.next hl.2 (List.cons_ne_nil _ _)).2⟩
  have hsplit_valid : ∀ {a b : ℕ} {l1 l2 : List AugmentedStep},
      IsValid G N a b (l1 ++ l2) →
      IsValid G N a (endpoint a l1) l1 ∧ IsValid G N (endpoint a l1) b l2 := by
    intro a b l1 l2 h
    induction l1 generalizing a with
    | nil => exact ⟨rfl, h⟩
    | cons s rest ih_l =>
      obtain ⟨h1, h2⟩ := ih_l h.2
      exact ⟨⟨h.1, h1⟩, h2⟩
  have hpigeon : ∀ {w1 w2 : ℕ} {l : List AugmentedStep},
      IsValid G N w1 w2 l → G.numNodes < l.length →
      ∃ i j, i < j ∧ j ≤ l.length ∧ endpoint w1 (l.take i) = endpoint w1 (l.take j) := by
    intro w1 w2 l hl hgt
    have hne_l : l ≠ [] := by intro h; subst h; simp at hgt
    let f : Fin (G.numNodes + 1) → Fin G.numNodes := fun i =>
      ⟨endpoint w1 (l.take i.1), by
        by_cases hi : i.1 = 0
        · simpa [hi, endpoint] using (hverts_lt w1 w2 l hl hne_l).1
        · have htake_ne : l.take i.1 ≠ [] := by
            intro h; have := congrArg List.length h
            have hi_le : i.1 ≤ l.length := by have := i.2; omega
            exact hi (by simpa [Nat.min_eq_left hi_le] using this)
          have h1 := (hsplit_valid (by rwa [List.take_append_drop] :
            IsValid G N w1 w2 (l.take i.1 ++ l.drop i.1))).1
          exact (hverts_lt _ _ _ h1 htake_ne).2⟩
    have hnotinj : ¬ Function.Injective f := by
      intro hinj; have := Fintype.card_le_of_injective f hinj; simp at this
    obtain ⟨i, j, hfeq, hij⟩ := Function.not_injective_iff.mp hnotinj
    have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := by
      have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega
    rcases hlt_or with hlt | hlt
    · exact ⟨i.1, j.1, hlt, by omega, congrArg Fin.val hfeq⟩
    · exact ⟨j.1, i.1, hlt, by omega, (congrArg Fin.val hfeq).symm⟩
  -- Case A: `G.numNodes ≤ σ` → repeatedly splice ANY cycle until length ≤ G.numNodes
  by_cases hσ : (G.numNodes : WithTop ℕ) ≤ σ
  · suffices ∀ m (w : List AugmentedStep), w.length = m → IsValid G N u v w →
        ∃ p', IsValid G N u v p' ∧ weight G μ u p' ≤ weight G μ u w ∧
          dynamicCount p' ≤ dynamicCount w ∧ p'.length ≤ w.length ∧ p'.length ≤ G.numNodes by
      obtain ⟨p', hv', hw', hd', hl', hle⟩ := this p.length p rfl hvalid
      refine ⟨p', hv', ⟨?_, ?_, ?_⟩, hw', hle.trans (Nat.le_mul_self _)⟩
      · exact le_trans (by exact_mod_cast (alternations_le_length p').trans hle) hσ
      · exact le_trans (by exact_mod_cast hd') hbounds.2.1
      · exact le_trans (by exact_mod_cast hl') hbounds.2.2
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro w hw_len hw_val
      by_cases hle : w.length ≤ G.numNodes
      · exact ⟨w, hw_val, le_rfl, le_rfl, le_rfl, hle⟩
      · obtain ⟨i, j, hij, hj, hveq⟩ := hpigeon hw_val (by omega)
        let p1 := w.take i
        let q := (w.drop i).take (j - i)
        let r := w.drop j
        have hw_eq : w = p1 ++ q ++ r := by
          have h1 : w.take j = p1 ++ q := by
            rw [← List.take_append_drop i (w.take j), List.take_take,
              Nat.min_eq_left (le_of_lt hij), List.drop_take]
          rw [← h1, List.take_append_drop]
        have hq_pos : 0 < q.length := by
          simp [q, List.length_take, List.length_drop]; omega
        have hcyc : endpoint (endpoint u p1) q = endpoint u p1 := by
          rw [← endpoint_append, show p1 ++ q = w.take j by
            rw [← List.take_append_drop i (w.take j), List.take_take,
              Nat.min_eq_left (le_of_lt hij), List.drop_take]]
          exact hveq.symm
        have hw_val' : IsValid G N u v (p1 ++ q ++ r) := hw_eq ▸ hw_val
        obtain ⟨hvr, hwr, hdr, hlr⟩ := splice_cycle_le hG hμ hw_val' hcyc
        have hlt_m : (p1 ++ r).length < m := by
          rw [← hw_len, hw_eq]; simp only [List.length_append] at *; omega
        obtain ⟨p', hv', hw', hd', hl', hle'⟩ := ih _ hlt_m (p1 ++ r) rfl hvr
        rw [← hw_eq] at hwr hdr hlr
        exact ⟨p', hv', hw'.trans hwr, hd'.trans hdr, hl'.trans hlr, hle'⟩
  · -- Case B: `σ < G.numNodes` → strong induction preserving `alternations p' ≤ alternations p`
    suffices ∀ m (w : List AugmentedStep), w.length = m → IsValid G N u v w →
        alternations w < G.numNodes →
        ∃ p', IsValid G N u v p' ∧ weight G μ u p' ≤ weight G μ u w ∧
          alternations p' ≤ alternations w ∧ dynamicCount p' ≤ dynamicCount w ∧
          p'.length ≤ w.length ∧ p'.length ≤ G.numNodes * G.numNodes by
      have halt_lt : alternations p < G.numNodes := by
        have hlt_wt : (alternations p : WithTop ℕ) < (G.numNodes : WithTop ℕ) :=
          lt_of_le_of_lt hbounds.1 (lt_of_not_ge hσ)
        exact_mod_cast hlt_wt
      obtain ⟨p', hv', hw', ha', hd', hl', hle⟩ := this p.length p rfl hvalid halt_lt
      exact ⟨p', hv',
        ⟨le_trans (by exact_mod_cast ha') hbounds.1,
         le_trans (by exact_mod_cast hd') hbounds.2.1,
         le_trans (by exact_mod_cast hl') hbounds.2.2⟩,
        hw', hle⟩
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro w hw_len hw_val halt_lt
      by_cases hle : w.length ≤ G.numNodes * G.numNodes
      · exact ⟨w, hw_val, le_rfl, le_rfl, le_rfl, le_rfl, hle⟩
      · -- Some block in `constantBlocks w` has length `> G.numNodes`
        obtain ⟨hflat, hall, hblen⟩ := constantBlocks_spec w
        have hnum_blocks : (constantBlocks w).length ≤ G.numNodes := by omega
        have hexists_big : ∃ b ∈ constantBlocks w, G.numNodes < b.length := by
          by_contra hnone
          push Not at hnone
          have hsum : ∀ (L : List (List AugmentedStep)),
              (∀ b ∈ L, b.length ≤ G.numNodes) → L.flatten.length ≤ L.length * G.numNodes := by
            intro L
            induction L with
            | nil => simp
            | cons x xs ihL =>
              intro hx
              simp only [List.flatten_cons, List.length_append, List.length_cons]
              have h1 := hx x (List.mem_cons_self ..)
              have h2 := ihL (fun b hb => hx b (List.mem_cons_of_mem _ hb))
              nlinarith
          have := hsum (constantBlocks w) hnone
          rw [hflat] at this
          have : w.length ≤ G.numNodes * G.numNodes :=
            this.trans (Nat.mul_le_mul_right _ hnum_blocks)
          omega
        obtain ⟨b, hb_mem, hb_big⟩ := hexists_big
        obtain ⟨hb_ne, c, hbc⟩ := hall b hb_mem
        obtain ⟨L1, L2, hcb_eq⟩ := List.append_of_mem hb_mem
        let pre := L1.flatten
        let suf := L2.flatten
        have hw_eq : w = pre ++ b ++ suf := by
          rw [← hflat, hcb_eq]
          simp [pre, suf, List.flatten_append, List.append_assoc]
        have hw_val' : IsValid G N u v (pre ++ b ++ suf) := hw_eq ▸ hw_val
        have hb_val : IsValid G N (endpoint u pre) (endpoint (endpoint u pre) b) b := by
          have h1 := (hsplit_valid (hsplit_valid hw_val').1).2
          rwa [endpoint_append] at h1
        obtain ⟨i, j, hij, hj, hveq⟩ := hpigeon hb_val hb_big
        let b1 := b.take i
        let q := (b.drop i).take (j - i)
        let b2 := b.drop j
        have hb_eq : b = b1 ++ q ++ b2 := by
          have h1 : b.take j = b1 ++ q := by
            rw [← List.take_append_drop i (b.take j), List.take_take,
              Nat.min_eq_left (le_of_lt hij), List.drop_take]
          rw [← h1, List.take_append_drop]
        have hq_pos : 0 < q.length := by
          simp [q, List.length_take, List.length_drop]; omega
        have hw_eq2 : w = (pre ++ b1) ++ q ++ (b2 ++ suf) := by
          rw [hw_eq, hb_eq]; simp [List.append_assoc]
        have hcyc : endpoint (endpoint u (pre ++ b1)) q = endpoint u (pre ++ b1) := by
          rw [endpoint_append, ← endpoint_append, show b1 ++ q = b.take j by
            rw [← List.take_append_drop i (b.take j), List.take_take,
              Nat.min_eq_left (le_of_lt hij), List.drop_take]]
          exact hveq.symm
        obtain ⟨hvr, hwr, hdr, hlr⟩ := splice_cycle_le hG hμ (hw_eq2 ▸ hw_val) hcyc
        have h_alt : alternations ((pre ++ b1) ++ (b2 ++ suf)) ≤ alternations w := by
          have h1 : (pre ++ b1) ++ (b2 ++ suf) = pre ++ (b1 ++ b2) ++ suf := by
            simp [List.append_assoc]
          rw [h1, hw_eq]
          refine alternations_replace_const hbc ?_ hb_ne
          intro s hs
          simp only [List.mem_append] at hs
          rcases hs with hs1 | hs2
          · exact hbc s (List.mem_of_mem_take hs1)
          · exact hbc s (List.mem_of_mem_drop hs2)
        have hlt_m : ((pre ++ b1) ++ (b2 ++ suf)).length < m := by
          rw [← hw_len, hw_eq2]; simp only [List.length_append] at *; omega
        obtain ⟨p', hv', hw', ha', hd', hl', hle'⟩ :=
          ih _ hlt_m _ rfl hvr (lt_of_le_of_lt h_alt halt_lt)
        rw [← hw_eq2] at hwr hdr hlr
        exact ⟨p', hv', hw'.trans hwr, ha'.trans h_alt, hd'.trans hdr, hl'.trans hlr, hle'⟩

end FlowPath

/-- Well-formedness of an `RRPInstance` under hardware external-port bound `ΔS` (Definition 5). -/
@[expose]
def RRPInstance.IsWellFormed (inst : RRPInstance) (ΔS : WithTop ℕ) : Prop :=
  inst.network.IsWellFormed ∧
    0 ≤ inst.mu ∧
    0 ≤ inst.kappa ∧
    (∀ v < inst.network.numNodes, (inst.network.extPortDegree v : WithTop ℕ) ≤ ΔS) ∧
    (∀ d ∈ inst.demands, d.u < inst.network.numNodes ∧ d.v < inst.network.numNodes ∧
      d.u ≠ d.v ∧ 0 < d.amount) ∧
    (inst.demands.map fun d => (d.u, d.v)).Nodup

/-- Total workload cost of a demand list under flow-path assignment `φ` (Definition 3). -/
@[expose]
noncomputable def totalWorkloadCost (inst : RRPInstance) (φ : ℕ → ℕ → List AugmentedStep) : ℚ :=
  (inst.demands.map fun d => d.amount * FlowPath.weight inst.network inst.mu d.u (φ d.u d.v)).sum

/-- The **Reconfigurable Routing Problem** `RRP(Δ_S, σ, δ, λ)` (Definitions 4–7):
well-formed instances admitting a configuration `N` and valid flow-paths `φ(u, v)` satisfying
the policy bounds `(σ, δ, λ)` with total workload cost at most `κ`. -/
@[expose]
def RRP (ΔS σ δ lam : WithTop ℕ) : Set RRPInstance :=
  {inst | inst.IsWellFormed ΔS ∧
    ∃ N : Finset (ℕ × ℕ), inst.network.IsConfiguration N ∧
      ∃ φ : ℕ → ℕ → List AugmentedStep,
        (∀ d ∈ inst.demands,
          FlowPath.IsValid inst.network N d.u d.v (φ d.u d.v) ∧
          FlowPath.SatisfiesBounds σ δ lam (φ d.u d.v)) ∧
        totalWorkloadCost inst φ ≤ inst.kappa}

/-! ### Polynomial families of networks (Section 4, Footnote 1) -/

/-- A **polynomial family of networks** `ℋ = {H_i : i ≥ 0}` (Section 4, L357 and Footnote 1):
an infinite sequence of simple undirected graphs on `{0, …, size i - 1}` with strictly increasing
sizes, polynomial size growth `size (i + 1) ≤ p(size i)`, and a polynomial-time step function
computing `H_{i+1}` from `H_i`. -/
structure PolyGraphFamily where
  /-- Vertex count `|H_i|` of the `i`-th network in the family. -/
  size : ℕ → ℕ
  /-- The `i`-th network `H_i` on vertex set `List.range (size i)`. -/
  graphs : ℕ → Graph
  /-- `H_i` has declared vertex list `List.range (size i)`. -/
  vertices_eq : ∀ i, (graphs i).vertices = List.range (size i)
  /-- All edge endpoints of `H_i` lie in `{0, …, size i - 1}` and are distinct. -/
  edges_valid : ∀ i, ∀ e ∈ (graphs i).edges, e.1 < size i ∧ e.2 < size i ∧ e.1 ≠ e.2
  /-- `H_i` has no duplicate edge entries (simple graph). -/
  edges_nodup : ∀ i, (graphs i).edges.Nodup
  /-- Strictly increasing sizes `|H_i| < |H_{i+1}|`. -/
  strictMono : ∀ i, size i < size (i + 1)
  /-- Polynomial growth bound `|H_{i+1}| ≤ p(|H_i|)`. -/
  polyBound : ∃ p : Polynomial ℕ, ∀ i, size (i + 1) ≤ p.eval (size i)
  /-- Polynomial-time successor machine computing `H_{i+1}` from `H_i` (Footnote 1). -/
  step : Graph → Graph
  /-- `step` is computable in polynomial time. -/
  step_polyTime : ComputableInPolyTime step encGraph encGraph
  /-- `step (H_i) = H_{i+1}` for every `i`. -/
  step_eq : ∀ i, step (graphs i) = graphs (i + 1)

/-- Convert a `Cslib.Complexity.Graph` on `List.range n` with unit static link weights and a single
switch `s = 0` having `deg` external ports per node into a `HybridNetwork`. -/
@[expose]
def singleSwitchHybrid (G : Graph) (deg : ℕ) : HybridNetwork :=
  let n := G.vertices.length
  let staticLinks := (G.edges.filter fun e => decide (e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)).map
    fun e => ⟨min e.1 e.2, max e.1 e.2, 1⟩
  let dedupStatic := staticLinks.eraseDupsBy (fun a b => decide (a = b))
  let switchLinks := (List.range n).flatMap fun v => (List.range deg).map fun _ => (v, 0)
  ⟨n, dedupStatic, 1, switchLinks⟩

/-- Index of the smallest network in `H` of size at least `N`. -/
@[expose]
def PolyGraphFamily.firstIndexGe (H : PolyGraphFamily) (N : ℕ) : ℕ :=
  (List.range (N + 1)).find? (fun i => decide (N ≤ H.size i)) |>.getD N

/-- The smallest network `H_i ∈ ℋ` of size at least `N`. -/
@[expose]
def PolyGraphFamily.firstGraphGe (H : PolyGraphFamily) (N : ℕ) : Graph :=
  H.graphs (H.firstIndexGe N)

theorem RRPInstance.isWellFormed_iff (inst : RRPInstance) (ΔS : WithTop ℕ) :
    inst.IsWellFormed ΔS ↔
      inst.network.IsWellFormed ∧ 0 ≤ inst.mu ∧ 0 ≤ inst.kappa ∧
      (∀ v < inst.network.numNodes, (inst.network.extPortDegree v : WithTop ℕ) ≤ ΔS) ∧
      (∀ d ∈ inst.demands, d.u < inst.network.numNodes ∧ d.v < inst.network.numNodes ∧
        d.u ≠ d.v ∧ 0 < d.amount) ∧
      (inst.demands.map fun d => (d.u, d.v)).Nodup := by rfl

theorem totalWorkloadCost_eq (inst : RRPInstance) (φ : ℕ → ℕ → List AugmentedStep) :
    totalWorkloadCost inst φ =
      (inst.demands.map fun d =>
        d.amount * FlowPath.weight inst.network inst.mu d.u (φ d.u d.v)).sum := rfl

theorem singleSwitchHybrid_eq (G : Graph) (deg : ℕ) :
    singleSwitchHybrid G deg =
      let n := G.vertices.length
      let staticLinks := (G.edges.filter fun e => decide (e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)).map
        fun e => ⟨min e.1 e.2, max e.1 e.2, 1⟩
      ⟨n, staticLinks.eraseDupsBy (fun a b => decide (a = b)), 1,
        (List.range n).flatMap fun v => (List.range deg).map fun _ => (v, 0)⟩ := rfl

@[simp] theorem singleSwitchHybrid_numNodes (G : Graph) (deg : ℕ) :
    (singleSwitchHybrid G deg).numNodes = G.vertices.length := rfl
@[simp] theorem singleSwitchHybrid_numSwitches (G : Graph) (deg : ℕ) :
    (singleSwitchHybrid G deg).numSwitches = 1 := rfl

theorem PolyGraphFamily.firstGraphGe_eq (H : PolyGraphFamily) (N : ℕ) :
    H.firstGraphGe N = H.graphs (H.firstIndexGe N) := rfl

/-! ### NP membership of `RRP` and restricted variants -/

/-- Intersecting a problem in `NP` with a polynomial-time computable predicate stays in `NP`. -/
theorem PolyGraphFamily.le_size (H : PolyGraphFamily) : ∀ i, i ≤ H.size i := fun i => by
  induction i with
  | zero => exact Nat.zero_le _
  | succ k ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (H.strictMono k))

/-- `H.firstIndexGe N` is the smallest index `i` with `N ≤ H.size i`. -/
theorem PolyGraphFamily.firstIndexGe_spec (H : PolyGraphFamily) (N : ℕ) :
    N ≤ H.size (H.firstIndexGe N) ∧ ∀ j < H.firstIndexGe N, H.size j < N := by
  unfold PolyGraphFamily.firstIndexGe
  have hex : ∃ i ∈ List.range (N + 1), decide (N ≤ H.size i) = true :=
    ⟨N, List.mem_range.mpr (Nat.lt_succ_self N), decide_eq_true (H.le_size N)⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  rw [hk, Option.getD_some]
  have h1 := List.find?_some hk
  have h2 := List.mem_of_find?_eq_some hk
  rw [decide_eq_true_eq] at h1
  refine ⟨h1, fun j hj => ?_⟩
  have hjmem : j ∈ List.range (N + 1) :=
    List.mem_range.mpr (by have := List.mem_range.mp h2; omega)
  by_contra hge
  push Not at hge
  obtain ⟨_, l1, l2, hrange, hnot⟩ := List.find?_eq_some_iff_append.mp hk
  have hj_l1 : j ∈ l1 := by
    have hmem_all : j ∈ l1 ++ k :: l2 := hrange ▸ hjmem
    simp only [List.mem_append, List.mem_cons] at hmem_all
    rcases hmem_all with h | rfl | h
    · exact h
    · omega
    · -- In `List.range (N + 1)`, elements are strictly increasing, so `k < j`!
      have hpw : (l1 ++ k :: l2).Pairwise (· < ·) := hrange ▸ List.pairwise_lt_range
      rw [List.pairwise_append] at hpw
      have := (List.pairwise_cons.mp hpw.2.1).1 j h
      omega
  have := hnot j hj_l1
  simp [hge] at this

/-- `H.firstGraphGe N` is computable in polynomial time from unary `N`. -/
theorem PolyGraphFamily.computableInPolyTime_firstGraphGe (H : PolyGraphFamily) :
    ComputableInPolyTime H.firstGraphGe encUnary encGraph := by
  let stepN (N : ℕ) (g : Graph) : Graph :=
    if N ≤ g.vertices.length then g else H.step g
  have hiter : ∀ N i, (stepN N)^[i] (H.graphs 0) = H.graphs (min i (H.firstIndexGe N)) := by
    intro N i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases hlt : i < H.firstIndexGe N
      · have hsz : H.size i < N := (H.firstIndexGe_spec N).2 i hlt
        have hlen : (H.graphs i).vertices.length = H.size i := by
          rw [H.vertices_eq, List.length_range]
        rw [Nat.min_eq_left (le_of_lt hlt)]
        simp only [stepN, hlen, show ¬ N ≤ H.size i by omega, ↓reduceIte, H.step_eq]
        congr 1; omega
      · have hge : H.firstIndexGe N ≤ i := by omega
        have hsz : N ≤ H.size (H.firstIndexGe N) := (H.firstIndexGe_spec N).1
        have hlen : (H.graphs (H.firstIndexGe N)).vertices.length = H.size (H.firstIndexGe N) := by
          rw [H.vertices_eq, List.length_range]
        rw [Nat.min_eq_right hge, Nat.min_eq_right (by omega)]
        simp [stepN, hlen, hsz]
  have hfirst_le : ∀ N, H.firstIndexGe N ≤ N := fun N => by
    by_contra h; have := (H.firstIndexGe_spec N).2 N (by omega); have := H.le_size N; omega
  have heq : ∀ N, (stepN N)^[N] (H.graphs 0) = H.firstGraphGe N := fun N => by
    rw [hiter, Nat.min_eq_right (hfirst_le N)]; rfl
  have hgraph_sz : ∀ k, (encGraph (H.graphs k)).length ≤
      2 * (H.size k * (2 * (2 * H.size k + 1) + 1)) + 1 +
      (H.size k * H.size k) * (2 * (2 * (2 * H.size k + 1) + 1 + (2 * H.size k + 1)) + 1) := by
    intro k
    have hNat_le : ∀ m, (encNat m).length ≤ 2 * m + 1 := fun m => by
      have hs := Nat.size_eq_bits_len m; have := Nat.size_le_self m
      simp only [encNat_apply]; omega
    have hv_enc : (encList encNat (H.graphs k).vertices).length ≤
        H.size k * (2 * (2 * H.size k + 1) + 1) := by
      refine (length_encList_le _ _ (b := 2 * H.size k + 1) fun v hv => ?_).trans
        (by rw [H.vertices_eq, List.length_range])
      rw [H.vertices_eq, List.mem_range] at hv; have := hNat_le v; omega
    have he_len : (H.graphs k).edges.length ≤ H.size k * H.size k := by
      rw [← List.toFinset_card_of_nodup (H.edges_nodup k)]
      have hsub : (H.graphs k).edges.toFinset ⊆
          Finset.range (H.size k) ×ˢ Finset.range (H.size k) := fun e he => by
        have hv := H.edges_valid k e (List.mem_toFinset.mp he)
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hv.1, Finset.mem_range.mpr hv.2.1⟩
      simpa using Finset.card_le_card hsub
    have he_enc : (encList (encPair encNat encNat) (H.graphs k).edges).length ≤
        (H.size k * H.size k) * (2 * (2 * (2 * H.size k + 1) + 1 + (2 * H.size k + 1)) + 1) := by
      refine (length_encList_le _ _ (b := 2 * (2 * H.size k + 1) + 1 + (2 * H.size k + 1))
        fun e he => ?_).trans (Nat.mul_le_mul_right _ he_len)
      have hv := H.edges_valid k e he; have := hNat_le e.1; have := hNat_le e.2
      rw [length_encPair]; omega
    change (encPair (encList encNat) (encList (encPair encNat encNat))
      ((H.graphs k).vertices, (H.graphs k).edges)).length ≤ _
    rw [length_encPair]; dsimp only; omega
  obtain ⟨p, hp⟩ := H.polyBound
  let Cp := (Finset.range (p.natDegree + 1)).sum (fun j => p.coeff j) + 1
  let dp := p.natDegree
  have hpeval : ∀ m, p.eval m ≤ Cp * (m + 1) ^ dp := fun m => by
    rw [Polynomial.eval_eq_sum_range]
    calc ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * m ^ j
        ≤ ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * (m + 1) ^ dp :=
          Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _
            (le_trans (Nat.pow_le_pow_left (Nat.le_succ m) j)
              (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
      _ = (∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j) * (m + 1) ^ dp := by rw [Finset.sum_mul]
      _ ≤ Cp * (m + 1) ^ dp := Nat.mul_le_mul_right _ (Nat.le_succ _)
  let M (N : ℕ) : ℕ := H.size 0 + Cp * (N + 1) ^ dp + N
  have hsz_le : ∀ N k, k ≤ H.firstIndexGe N → H.size k ≤ M N := fun N k hk => by
    cases k with
    | zero => dsimp [M]; omega
    | succ k' =>
      have hlt := (H.firstIndexGe_spec N).2 k' (by omega)
      have h1 := (hp k').trans (hpeval (H.size k'))
      have h3 := Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left (show H.size k' + 1 ≤
        N + 1 by omega) dp)
      dsimp [M]; omega
  let B (N : ℕ) : ℕ :=
    2 * (M N * (2 * (2 * M N + 1) + 1)) + 1 +
    (M N * M N) * (2 * (2 * (2 * M N + 1) + 1 + (2 * M N + 1)) + 1)
  have hB : PolyBounded (fun N : ℕ => (encUnary N).length) B := by
    have hself : PolyBounded (fun N : ℕ => (encUnary N).length) (fun N => N) := by
      simpa [encUnary_apply] using PolyBounded.self
    have hM : PolyBounded (fun N : ℕ => (encUnary N).length) M :=
      ((PolyBounded.const (H.size 0)).add ((PolyBounded.const Cp).mul
        ((hself.add (.const 1)).pow dp))).add hself
    have h2M1 := ((PolyBounded.const 2).mul hM).add (.const 1)
    have hp1 := (PolyBounded.const 2).mul (hM.mul (((PolyBounded.const 2).mul h2M1).add (.const 1)))
    have hp2 := (hM.mul hM).mul
      (((PolyBounded.const 2).mul ((((PolyBounded.const 2).mul h2M1).add (.const 1)).add
        h2M1)).add (.const 1))
    exact (hp1.add (.const 1)).add hp2
  have hstep_pt : ComputableInPolyTime (fun q : ℕ × Graph => stepN q.1 q.2)
      (encPair encUnary encGraph) encGraph := by
    open ComputableInPolyTime in
    have hstep' := H.step_polyTime; unfold stepN
    exact (ite (unary_le' (fst _ _) ((length_list encNat).comp'
      (encGraph_vertices_polyTime (snd _ _)))) (snd _ _) (hstep'.comp' (snd _ _))).of_enc_eq
      fun _ => by simp
  have hiter_pt : ComputableInPolyTime (fun N : ℕ => Nat.iterate (stepN N) N (H.graphs 0))
      encUnary encGraph := by
    refine ComputableInPolyTime.iterateWith (par := id) (count := id) (init := fun _ => H.graphs 0)
      (step := stepN) ComputableInPolyTime.id' ComputableInPolyTime.id'
      (ComputableInPolyTime.const _) hstep_pt hB fun N i _ => ?_
    rw [hiter]
    have hk_le : min i (H.firstIndexGe N) ≤ H.firstIndexGe N := Nat.min_le_right _ _
    have hsz := hsz_le N _ hk_le
    have hmono : ∀ a b, a ≤ b →
        2 * (a * (2 * (2 * a + 1) + 1)) + 1 +
          (a * a) * (2 * (2 * (2 * a + 1) + 1 + (2 * a + 1)) + 1) ≤
        2 * (b * (2 * (2 * b + 1) + 1)) + 1 +
          (b * b) * (2 * (2 * (2 * b + 1) + 1 + (2 * b + 1)) + 1) := by
      intro a b hab
      have hsq : a * a ≤ b * b := Nat.mul_le_mul hab hab
      nlinarith
    exact (hgraph_sz _).trans (hmono _ _ hsz)
  have hfun : (fun N : ℕ => Nat.iterate (stepN N) N (H.graphs 0)) = H.firstGraphGe :=
    funext heq
  exact hfun ▸ hiter_pt

private theorem computableInPolyTime_range_nat :
    ComputableInPolyTime List.range encUnary (encList encNat) := by
  have h := (ComputableInPolyTime.map (f := id) ComputableInPolyTime.unary_to_binary).comp'
    ComputableInPolyTime.range
  have heq : (fun a => (List.range a).map id) = List.range := funext fun _ => List.map_id _
  exact heq ▸ h

attribute [local irreducible] encGraph encHybridNetwork encStaticLink encNat encUnary encRat in
/-- `singleSwitchHybrid G deg` is computable in polynomial time for any fixed `deg`. -/
theorem computableInPolyTime_singleSwitchHybrid (deg : ℕ) :
    ComputableInPolyTime (fun G : Graph => singleSwitchHybrid G deg) encGraph encHybridNetwork := by
  open ComputableInPolyTime in
  unfold singleSwitchHybrid
  have hn_u : ComputableInPolyTime (fun G : Graph => G.vertices.length) encGraph encUnary :=
    (length_list encNat).comp' (encGraph_vertices_polyTime id')
  have hn_b : ComputableInPolyTime (fun G : Graph => G.vertices.length) encGraph encNat :=
    unary_to_binary.comp' hn_u
  have hedges := encGraph_edges_polyTime (id' (encIn := encGraph))
  have hflt : ComputableInPolyTime
      (fun G : Graph => G.edges.filter fun e =>
        decide (e.1 < G.vertices.length ∧ e.2 < G.vertices.length ∧ e.1 ≠ e.2))
      encGraph (encList (encPair encNat encNat)) := by
    refine filterWith (par := fun G : Graph => G.vertices.length) (list := fun G : Graph => G.edges)
      (test := fun p : ℕ × (ℕ × ℕ) => decide (p.2.1 < p.1 ∧ p.2.2 < p.1 ∧ p.2.1 ≠ p.2.2))
      ?_ hn_b hedges
    have h1 := binary_lt' (fst' (snd' (id' (encIn := encPair encNat (encPair encNat encNat)))))
      (fst' id')
    have h2 := binary_lt' (snd' (snd' (id' (encIn := encPair encNat (encPair encNat encNat)))))
      (fst' id')
    have h3 := decide_ne (fst' (snd' (id' (encIn := encPair encNat (encPair encNat encNat)))))
      (snd' (snd' id'))
    exact (bool_and' h1 (bool_and' h2 h3)).of_enc_eq fun _ => by simp
  have hstatic : ComputableInPolyTime
      (fun G : Graph => (G.edges.filter fun e =>
        decide (e.1 < G.vertices.length ∧ e.2 < G.vertices.length ∧ e.1 ≠ e.2)).map
        fun e => StaticLink.mk (min e.1 e.2) (max e.1 e.2) 1)
      encGraph (encList encStaticLink) := by
    refine (ComputableInPolyTime.map ?_).comp' hflt
    have hlt := binary_lt' (fst' (id' (encIn := encPair encNat encNat))) (snd' id')
    have hmin : ComputableInPolyTime (fun e : ℕ × ℕ => min e.1 e.2) (encPair encNat encNat)
        encNat :=
      (ite hlt (fst' id') (snd' id')).of_enc_eq fun e => by
        congr 1; simp only [decide_eq_true_eq]; split_ifs <;> omega
    have hmax : ComputableInPolyTime (fun e : ℕ × ℕ => max e.1 e.2) (encPair encNat encNat)
        encNat :=
      (ite hlt (snd' id') (fst' id')).of_enc_eq fun e => by
        congr 1; simp only [decide_eq_true_eq]; split_ifs <;> omega
    exact encStaticLink_mk_polyTime hmin hmax (const (1 : ℚ))
  have hdedup : ComputableInPolyTime
      (fun G : Graph => ((G.edges.filter fun e =>
        decide (e.1 < G.vertices.length ∧ e.2 < G.vertices.length ∧ e.1 ≠ e.2)).map
        fun e => StaticLink.mk (min e.1 e.2) (max e.1 e.2) 1).eraseDupsBy
        (fun a b => decide (a = b)))
      encGraph (encList encStaticLink) := by
    refine eraseDupsByWithInput (encA := encStaticLink) hstatic ?_
    have hne := decide_ne
      (snd' (fst' (id' (encIn := encPair (encPair encGraph encStaticLink) encStaticLink))))
      (snd' id')
    exact (bool_not.comp' hne).of_enc_eq fun _ => by simp
  have hsw : ComputableInPolyTime
      (fun G : Graph => (List.range G.vertices.length).flatMap fun v =>
        (List.range deg).map fun _ => (v, 0))
      encGraph (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (computableInPolyTime_range_nat.comp' hn_u) ?_
    exact mapWith (encA := encNat) (f := fun p : ℕ × ℕ => (p.1, 0)) (par :=
      fun q : Graph × ℕ => q.2)
      (list := fun _ : Graph × ℕ => List.range deg) ((fst' id').prod (const 0)) (snd' id') (const _)
  exact encHybridNetwork_mk_polyTime hn_u hdedup (const 1) hsw

/-! ### Concrete polynomial families: hypercubes and complete graphs -/

/-- Edges of the `d`-dimensional hypercube `Q_d` on `{0, …, 2^d - 1}` (directed with `u < v`). -/
@[expose]
def hypercubeEdges : ℕ → List (ℕ × ℕ)
  | 0 => []
  | d + 1 =>
    let n := 2 ^ d
    hypercubeEdges d ++
    (hypercubeEdges d).map (fun e => (e.1 + n, e.2 + n)) ++
    (List.range n).map (fun v => (v, v + n))

/-- The `d`-dimensional hypercube graph `Q_d`. -/
@[expose]
def hypercubeGraph (d : ℕ) : Graph :=
  ⟨List.range (2 ^ d), hypercubeEdges d⟩

@[simp] theorem hypercubeEdges_zero : hypercubeEdges 0 = [] := rfl
theorem hypercubeEdges_succ (d : ℕ) :
    hypercubeEdges (d + 1) =
      hypercubeEdges d ++ (hypercubeEdges d).map (fun e => (e.1 + 2 ^ d, e.2 + 2 ^ d)) ++
      (List.range (2 ^ d)).map (fun v => (v, v + 2 ^ d)) := rfl

theorem hypercubeGraph_eq (d : ℕ) : hypercubeGraph d = ⟨List.range (2 ^ d), hypercubeEdges d⟩ :=
  rfl
@[simp] theorem hypercubeGraph_vertices (d : ℕ) :
    (hypercubeGraph d).vertices = List.range (2 ^ d) := rfl
@[simp] theorem hypercubeGraph_edges (d : ℕ) : (hypercubeGraph d).edges = hypercubeEdges d := rfl

/-- Successor step for `hypercubeFamily`, computing `Q_{d+1}` from `Q_d`. -/
@[expose]
def hypercubeStep (G : Graph) : Graph :=
  let n := G.vertices.length
  ⟨List.range (2 * n),
    G.edges ++ G.edges.map (fun e => (e.1 + n, e.2 + n)) ++
    (List.range n).map (fun v => (v, v + n))⟩

attribute [local irreducible] encGraph encNat encUnary in
/-- The polynomial family `𝒬 = {Q_d : d ≥ 0}` of hypercubes (`|Q_{d+1}| = 2|Q_d|`). -/
@[expose]
def hypercubeFamily : PolyGraphFamily where
  size d := 2 ^ d
  graphs := hypercubeGraph
  vertices_eq _ := rfl
  edges_valid d := by
    induction d with
    | zero => simp [hypercubeGraph, hypercubeEdges]
    | succ d ih =>
      intro e he
      simp only [hypercubeGraph, hypercubeEdges, List.mem_append, List.mem_map,
        List.mem_range] at he
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      rw [hpow]
      rcases he with (h | ⟨e', he', rfl⟩) | ⟨v, hv, rfl⟩
      · have := ih e h; omega
      · have := ih e' he'; omega
      · omega
  edges_nodup d := by
    induction d with
    | zero => simp [hypercubeGraph, hypercubeEdges]
    | succ d ih =>
      have hv : ∀ k, ∀ e ∈ hypercubeEdges k, e.1 < 2 ^ k ∧ e.2 < 2 ^ k := by
        intro k
        induction k with
        | zero => intro e he; simp [hypercubeEdges] at he
        | succ k ihk =>
          intro e he
          simp only [hypercubeEdges, List.mem_append, List.mem_map, List.mem_range] at he
          rcases he with (h | ⟨e', he', rfl⟩) | ⟨v, hv, rfl⟩
          · have := ihk e h; rw [Nat.pow_succ]; omega
          · have := ihk e' he'; rw [Nat.pow_succ]; omega
          · rw [Nat.pow_succ]; omega
      simp only [hypercubeGraph, hypercubeEdges]
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨ih, ih.map (fun a b h => Prod.ext
          (by have := (Prod.mk.inj h).1; omega) (by have := (Prod.mk.inj h).2; omega)), ?_⟩,
        List.nodup_range.map (fun a b h => (Prod.mk.inj h).1), ?_⟩
      · intro e1 he1 e2 he2 heq; subst heq
        obtain ⟨e', _, heq'⟩ := List.mem_map.mp he2
        have := (hv d e1 he1).1
        have := (Prod.mk.inj heq').1
        omega
      · intro e1 he1 e2 he2 heq; subst heq
        obtain ⟨v, hv', rfl⟩ := List.mem_map.mp he2
        rw [List.mem_range] at hv'
        rcases List.mem_append.mp he1 with h | h
        · have := (hv d _ h).2; omega
        · obtain ⟨e', he', heq'⟩ := List.mem_map.mp h
          have := (hv d e' he').1; have := (Prod.mk.inj heq').1; omega
  strictMono d := by
    have := Nat.two_pow_pos d; rw [Nat.pow_succ]; omega
  polyBound := ⟨2 * Polynomial.X, fun d => by simp [Nat.pow_succ, mul_comm]⟩
  step := hypercubeStep
  step_polyTime := by
    open ComputableInPolyTime in
    unfold hypercubeStep
    have hn_u : ComputableInPolyTime (fun G : Graph => G.vertices.length) encGraph encUnary :=
      (length_list encNat).comp' (encGraph_vertices_polyTime id')
    have hn_b : ComputableInPolyTime (fun G : Graph => G.vertices.length) encGraph encNat :=
      unary_to_binary.comp' hn_u
    have hverts : ComputableInPolyTime (fun G : Graph => List.range (2 * G.vertices.length))
        encGraph (encList encNat) :=
      computableInPolyTime_range_nat.comp' (unary_mul' (const 2) hn_u)
    have hedges := encGraph_edges_polyTime (id' (encIn := encGraph))
    have hshift : ComputableInPolyTime
        (fun G : Graph => G.edges.map fun e => (e.1 + G.vertices.length, e.2 + G.vertices.length))
        encGraph (encList (encPair encNat encNat)) :=
      mapWith (par := fun G : Graph => G.vertices.length) (list := fun G : Graph => G.edges)
        (f := fun p : ℕ × (ℕ × ℕ) => (p.2.1 + p.1, p.2.2 + p.1))
        ((binary_add' (fst' (snd' id')) (fst' id')).prod
          (binary_add' (snd' (snd' id')) (fst' id'))) hn_b hedges
    have hcross : ComputableInPolyTime
        (fun G : Graph => (List.range G.vertices.length).map fun v => (v, v + G.vertices.length))
        encGraph (encList (encPair encNat encNat)) :=
      mapWith (par := fun G : Graph => G.vertices.length)
        (list := fun G : Graph => List.range G.vertices.length)
        (f := fun p : ℕ × ℕ => (p.2, p.2 + p.1))
        ((snd' id').prod (binary_add' (snd' id') (fst' id'))) hn_b
        (computableInPolyTime_range_nat.comp' hn_u)
    exact encGraph_mk_polyTime hverts (listAppend' (listAppend' hedges hshift) hcross)
  step_eq d := by
    simp only [hypercubeStep, hypercubeGraph, List.length_range, hypercubeEdges,
      show 2 * 2 ^ d = 2 ^ (d + 1) by ring]

attribute [local irreducible] encGraph encNat encUnary in
/-- The polynomial family `𝒦 = {K_{i+1} : i ≥ 0}` of complete graphs (`|K_{i+2}| = |K_{i+1}| +
  1`). -/
@[expose]
def completeGraphFamily : PolyGraphFamily where
  size i := i + 1
  graphs i := ⟨List.range (i + 1),
    (List.range (i + 1)).flatMap fun u =>
      ((List.range (i + 1)).filter fun v => decide (u < v)).map fun v => (u, v)⟩
  vertices_eq _ := rfl
  edges_valid i e he := by
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at he
    obtain ⟨u, hu, v, ⟨hv, huv⟩, rfl⟩ := he
    exact ⟨hu, hv, by omega⟩
  edges_nodup i := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2,
      List.nodup_range.pairwise_of_forall_ne fun u1 _ u2 _ hne p hp1 hp2 => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨_, _, h2⟩ := List.mem_map.mp hp2
    exact hne (Prod.mk.inj h2).1.symm
  strictMono _ := Nat.lt_succ_self _
  polyBound := ⟨Polynomial.X + 1, fun i => by simp⟩
  step G :=
    let n := G.vertices.length
    ⟨List.range (n + 1),
      (List.range (n + 1)).flatMap fun u =>
        ((List.range (n + 1)).filter fun v => decide (u < v)).map fun v => (u, v)⟩
  step_polyTime := by
    open ComputableInPolyTime in
    have hn_u : ComputableInPolyTime (fun G : Graph => G.vertices.length + 1) encGraph encUnary :=
      unary_add' ((length_list encNat).comp' (encGraph_vertices_polyTime id')) (const 1)
    have hverts : ComputableInPolyTime (fun G : Graph => List.range (G.vertices.length + 1))
        encGraph (encList encNat) := computableInPolyTime_range_nat.comp' hn_u
    have hedges : ComputableInPolyTime
        (fun G : Graph => (List.range (G.vertices.length + 1)).flatMap fun u =>
          ((List.range (G.vertices.length + 1)).filter fun v => decide (u < v)).map fun v => (u, v))
        encGraph (encList (encPair encNat encNat)) := by
      refine flatMapWithInput hverts ?_
      have hflt : ComputableInPolyTime
          (fun p : Graph × ℕ => (List.range (p.1.vertices.length + 1)).filter fun v =>
            decide (p.2 < v)) (encPair encGraph encNat) (encList encNat) :=
        filterWithInput (hverts.comp' (fst' id')) (binary_lt' (snd' (fst' id')) (snd' id'))
      exact mapWith (par := fun p : Graph × ℕ => p.2) (list := _) (f := fun q : ℕ × ℕ => (q.1, q.2))
        id' (snd' id') hflt
    exact encGraph_mk_polyTime hverts hedges
  step_eq i := by simp [List.length_range]

/-! ### Restricted RRP problem classes for Theorems 7, 9, 10, 11, 12 and Corollary 1 -/

/-- **Theorem 7 problem** (`thm:seven`, `[FPS19, Theorem 3.1]`): `RRP(σ = 0, δ = 1)` with a single
switch (`numSwitches = 1`, arbitrary `Δ_S`). -/
@[expose]
def RRPSigmaZeroDeltaOne : Set RRPInstance :=
  {inst | inst ∈ RRP ⊤ 0 1 ⊤ ∧ inst.network.numSwitches = 1}

/-- **Theorem 9 problem** (`thm:2switchedRRP`): `RRP(Δ_S = 2, σ)` restricted to instances
`(H(S), D, μ, κ)` with `H ∈ ℋ` of size `n_H`, single switch `S = {s}`, unit static weights,
sparse workload `|D| ≤ 2 n_H` with values `≤ 24 n_H^6`, `μ ∈ Θ(1/poly(n_H))` witnessed by
`1 / (6 n_H^2) ≤ μ ∧ μ ^ dμ * n_H ≤ Cμ`, and `κ ≤ 30 n_H^6`. -/
@[expose]
def RRP2Switched (H : PolyGraphFamily) (σ : WithTop ℕ) (dμ Cμ : ℕ) : Set RRPInstance :=
  {inst | inst ∈ RRP 2 σ ⊤ ⊤ ∧
    inst.network = singleSwitchHybrid (H.firstGraphGe inst.network.numNodes) 2 ∧
    inst.demands.length ≤ 2 * inst.network.numNodes ∧
    (∀ d ∈ inst.demands, d.amount ≤ 24 * (inst.network.numNodes : ℚ) ^ 6) ∧
    1 / (6 * (inst.network.numNodes : ℚ) ^ 2) ≤ inst.mu ∧
    inst.mu ^ dμ * (inst.network.numNodes : ℚ) ≤ Cμ ∧
    inst.kappa ≤ 30 * (inst.network.numNodes : ℚ) ^ 6}

/-- **Theorem 10 problem** (`thm:3switchedRRP`): `RRP(Δ_S = 3, σ)` restricted to instances
`(H(S), D, μ, κ)` with `H ∈ ℋ` of size `n_H`, single switch `S = {s}`, unit static weights,
sparse workload `|D| ≤ 2 n_H` with values `≤ 4 n_H^2`, `μ ∈ Θ(1/log(n_H))` witnessed by
`1 / (2 ⌈log₂ n_H⌉) ≤ μ ∧ μ * ⌈log₂ n_H⌉ ≤ Cμ`, and `κ ≤ 7 n_H^2`. -/
@[expose]
def RRP3Switched (H : PolyGraphFamily) (σ : WithTop ℕ) (Cμ : ℕ) : Set RRPInstance :=
  {inst | inst ∈ RRP 3 σ ⊤ ⊤ ∧
    inst.network = singleSwitchHybrid (H.firstGraphGe inst.network.numNodes) 3 ∧
    inst.demands.length ≤ 2 * inst.network.numNodes ∧
    (∀ d ∈ inst.demands, d.amount ≤ 4 * (inst.network.numNodes : ℚ) ^ 2) ∧
    1 / (2 * (Nat.clog 2 inst.network.numNodes : ℚ)) ≤ inst.mu ∧
    inst.mu * (Nat.clog 2 inst.network.numNodes : ℚ) ≤ Cμ ∧
    inst.kappa ≤ 7 * (inst.network.numNodes : ℚ) ^ 2}

/-- **Theorem 11 problem** (`thm:sigma0_poly`): `RRP(Δ_S = 1, σ = 0)` with one switch. -/
@[expose]
def RRPSigmaZeroOneSwitch : Set RRPInstance :=
  {inst | inst ∈ RRP 1 0 ⊤ ⊤ ∧ inst.network.numSwitches = 1}

/-- **Corollary 1 problem** (`cor:cliqueP`): `RRP(Δ_S = 1, σ)` with a single switch to which every
node is connected exactly once, when the static network is a complete graph with equal edge
weights. -/
@[expose]
def RRPClique (σ : WithTop ℕ) : Set RRPInstance :=
  {inst | inst ∈ RRP 1 σ ⊤ ⊤ ∧
    inst.network.numSwitches = 1 ∧
    (∀ v < inst.network.numNodes, inst.network.extPortDegree v = 1) ∧
    ∃ w : ℚ, 0 ≤ w ∧
      ∀ a < inst.network.numNodes, ∀ b < inst.network.numNodes, a ≠ b →
        inst.network.HasStaticLink a b w}

/-- **Theorem 12 problem** (`thm:hypercubeRRPsigma3`): `RRP(Δ_S = 1, σ = 3)` on the family of
hypercubes `𝒬` with single switch, unit static weights, fixed `μ ∈ (0, 1)`, sparse workload
`|D| ≤ 2 n_H` with values `≤ 20 (μ.den + 1)^2 n_H^2`, and `κ ≤ 40 (μ.den + 1)^2 n_H^3`. -/
@[expose]
def RRPHypercube (μ : ℚ) : Set RRPInstance :=
  {inst | inst ∈ RRP 1 3 ⊤ ⊤ ∧
    inst.network = singleSwitchHybrid (hypercubeFamily.firstGraphGe inst.network.numNodes) 1 ∧
    inst.mu = μ ∧
    inst.demands.length ≤ 2 * inst.network.numNodes ∧
    (∀ d ∈ inst.demands,
      d.amount ≤ 20 * ((μ.den + 1 : ℕ) : ℚ) ^ 2 * (inst.network.numNodes : ℚ) ^ 2) ∧
    inst.kappa ≤ 40 * ((μ.den + 1 : ℕ) : ℚ) ^ 2 * (inst.network.numNodes : ℚ) ^ 3}

@[simp] theorem hypercubeFamily_size (d : ℕ) : hypercubeFamily.size d = 2 ^ d := rfl
@[simp] theorem hypercubeFamily_graphs (d : ℕ) : hypercubeFamily.graphs d = hypercubeGraph d :=
  rfl

@[simp] theorem completeGraphFamily_size (i : ℕ) : completeGraphFamily.size i = i + 1 := rfl
theorem completeGraphFamily_graphs (i : ℕ) :
    completeGraphFamily.graphs i =
      ⟨List.range (i + 1), (List.range (i + 1)).flatMap fun u =>
        ((List.range (i + 1)).filter fun v => decide (u < v)).map fun v => (u, v)⟩ := rfl

theorem mem_RRP2Switched_iff (H : PolyGraphFamily) (σ : WithTop ℕ) (dμ Cμ : ℕ)
    (inst : RRPInstance) :
    inst ∈ RRP2Switched H σ dμ Cμ ↔
      inst ∈ RRP 2 σ ⊤ ⊤ ∧
      inst.network = singleSwitchHybrid (H.firstGraphGe inst.network.numNodes) 2 ∧
      inst.demands.length ≤ 2 * inst.network.numNodes ∧
      (∀ d ∈ inst.demands, d.amount ≤ 24 * (inst.network.numNodes : ℚ) ^ 6) ∧
      1 / (6 * (inst.network.numNodes : ℚ) ^ 2) ≤ inst.mu ∧
      inst.mu ^ dμ * (inst.network.numNodes : ℚ) ≤ Cμ ∧
      inst.kappa ≤ 30 * (inst.network.numNodes : ℚ) ^ 6 := by rfl

theorem mem_RRP3Switched_iff (H : PolyGraphFamily) (σ : WithTop ℕ) (Cμ : ℕ)
    (inst : RRPInstance) :
    inst ∈ RRP3Switched H σ Cμ ↔
      inst ∈ RRP 3 σ ⊤ ⊤ ∧
      inst.network = singleSwitchHybrid (H.firstGraphGe inst.network.numNodes) 3 ∧
      inst.demands.length ≤ 2 * inst.network.numNodes ∧
      (∀ d ∈ inst.demands, d.amount ≤ 4 * (inst.network.numNodes : ℚ) ^ 2) ∧
      1 / (2 * (Nat.clog 2 inst.network.numNodes : ℚ)) ≤ inst.mu ∧
      inst.mu * (Nat.clog 2 inst.network.numNodes : ℚ) ≤ Cμ ∧
      inst.kappa ≤ 7 * (inst.network.numNodes : ℚ) ^ 2 := by rfl

theorem mem_RRPHypercube_iff (μ : ℚ) (inst : RRPInstance) :
    inst ∈ RRPHypercube μ ↔
      inst ∈ RRP 1 3 ⊤ ⊤ ∧
      inst.network = singleSwitchHybrid (hypercubeFamily.firstGraphGe inst.network.numNodes) 1 ∧
      inst.mu = μ ∧ inst.demands.length ≤ 2 * inst.network.numNodes ∧
      (∀ d ∈ inst.demands,
        d.amount ≤ 20 * ((μ.den + 1 : ℕ) : ℚ) ^ 2 * (inst.network.numNodes : ℚ) ^ 2) ∧
      inst.kappa ≤ 40 * ((μ.den + 1 : ℕ) : ℚ) ^ 2 * (inst.network.numNodes : ℚ) ^ 3 := by rfl

end Papers.arxiv_2401_13359
