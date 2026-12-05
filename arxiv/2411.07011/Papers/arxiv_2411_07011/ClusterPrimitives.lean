module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabien Dufoulon, Gopal Pandurangan, Peter
   Robinson, Michele Scquizzato, "The Singular Optimality of Distributed Computation in LOCAL",
   arXiv:2411.07011, https://arxiv.org/abs/2411.07011. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07011.Model
import Mathlib.Tactic.Linarith

/-!
# Cluster Communication Primitives & Passive Multiplexing (`main.tex:311-326`)

This module formalizes Proposition `prop:broadcastConvergecast` (`main.tex:323-326`), induced
subgraph restrictions for active-vertex phases, and a passive-tag parallel multiplexing combinator
for `KT1` LOCAL protocols:

1. **Proposition 1 (`prop:broadcastConvergecast`, `main.tex:323-326`)**:
   - `clusterBroadcastProtocol`: broadcasts a root payload over a cluster tree `τ` of depth `≤ d`
     in `d` rounds using at most `|τ.verts| - 1` (`≤ |τ.verts|`) messages.
   - `clusterConvergecastProtocol`: convergecasts per-node payloads over `τ` of depth `≤ d` to
     `τ.root` in `d` rounds using at most `|τ.verts| - 1` (`≤ |τ.verts|`) messages.
2. **Induced subgraph restriction**: `restrictGraph G A` and `ClusterTree.liftOfLe`.
3. **Passive-tag multiplexing (`KT1Protocol.multiplex`)**: executes multiple independent tagged
   instances of a passive-until-received `KT1Protocol` concurrently in `KT1` LOCAL, with total
   message complexity bounded by the sum over active tags.

## Main definitions

- `Papers.arxiv_2411_07011.ClusterTreeLocal`
- `Papers.arxiv_2411_07011.clusterBroadcastProtocol`
- `Papers.arxiv_2411_07011.clusterConvergecastProtocol`
- `Papers.arxiv_2411_07011.restrictGraph`
- `Papers.arxiv_2411_07011.KT1Protocol.IsPassive`
- `Papers.arxiv_2411_07011.KT1Protocol.multiplex`

## Main results

- `Papers.arxiv_2411_07011.clusterBroadcast_run`
- `Papers.arxiv_2411_07011.clusterBroadcast_totalMessages_le`
- `Papers.arxiv_2411_07011.clusterConvergecast_run`
- `Papers.arxiv_2411_07011.clusterConvergecast_totalMessages_le`
- `Papers.arxiv_2411_07011.prop_broadcastConvergecast`
- `Papers.arxiv_2411_07011.KT1Protocol.multiplex_state`
- `Papers.arxiv_2411_07011.KT1Protocol.multiplex_totalMessages_le`
-/

public section

namespace Papers.arxiv_2411_07011

open Finset

/-! ### Distributed Local Representation of a Cluster Tree -/

/-- Local distributed representation of a cluster tree at a single vertex: whether the vertex is in
the cluster, whether it is the root, its parent ID (if any), and its set of child IDs. -/
@[ext]
structure ClusterTreeLocal where
  /-- Whether this vertex belongs to the cluster. -/
  inCluster : Bool
  /-- Whether this vertex is the root of the cluster tree. -/
  isRoot : Bool
  /-- Identifier of this vertex's parent in the cluster tree (`none` for root / outside). -/
  parentId : Option ℕ
  /-- Identifiers of this vertex's children in the cluster tree. -/
  childIds : Finset ℕ
  deriving DecidableEq

/-- The idle (outside-cluster) local view of a cluster tree. -/
def ClusterTreeLocal.outside : ClusterTreeLocal where
  inCluster := false
  isRoot := false
  parentId := none
  childIds := ∅

@[simp] theorem ClusterTreeLocal.outside_inCluster :
    ClusterTreeLocal.outside.inCluster = false := by rfl

@[simp] theorem ClusterTreeLocal.outside_isRoot :
    ClusterTreeLocal.outside.isRoot = false := by rfl

@[simp] theorem ClusterTreeLocal.outside_parentId :
    ClusterTreeLocal.outside.parentId = none := by rfl

@[simp] theorem ClusterTreeLocal.outside_childIds :
    ClusterTreeLocal.outside.childIds = ∅ := by rfl

/-- The singleton-root local view of `{r}`. -/
def ClusterTreeLocal.singletonRoot : ClusterTreeLocal where
  inCluster := true
  isRoot := true
  parentId := none
  childIds := ∅

@[simp] theorem ClusterTreeLocal.singletonRoot_inCluster :
    ClusterTreeLocal.singletonRoot.inCluster = true := by rfl

@[simp] theorem ClusterTreeLocal.singletonRoot_isRoot :
    ClusterTreeLocal.singletonRoot.isRoot = true := by rfl

@[simp] theorem ClusterTreeLocal.singletonRoot_parentId :
    ClusterTreeLocal.singletonRoot.parentId = none := by rfl

@[simp] theorem ClusterTreeLocal.singletonRoot_childIds :
    ClusterTreeLocal.singletonRoot.childIds = ∅ := by rfl

/-- Extract the distributed local view of a cluster tree `τ` at vertex `u` under `id`. -/
def ClusterTree.localView {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (τ : ClusterTree G) (id : V → ℕ) (u : V) : ClusterTreeLocal where
  inCluster := decide (u ∈ τ.verts)
  isRoot := decide (u = τ.root)
  parentId := (τ.parent u).map id
  childIds := (τ.children u).image id

@[simp] theorem ClusterTree.localView_inCluster {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (τ : ClusterTree G) (id : V → ℕ) (u : V) :
    (τ.localView id u).inCluster = decide (u ∈ τ.verts) := by rfl

@[simp] theorem ClusterTree.localView_isRoot {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (τ : ClusterTree G) (id : V → ℕ) (u : V) :
    (τ.localView id u).isRoot = decide (u = τ.root) := by rfl

@[simp] theorem ClusterTree.localView_parentId {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (τ : ClusterTree G) (id : V → ℕ) (u : V) :
    (τ.localView id u).parentId = (τ.parent u).map id := by rfl

@[simp] theorem ClusterTree.localView_childIds {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (τ : ClusterTree G) (id : V → ℕ) (u : V) :
    (τ.localView id u).childIds = (τ.children u).image id := by rfl

lemma ClusterTree.localView_singleton {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (r : V) (id : V → ℕ) (u : V) :
    (ClusterTree.singleton G r).localView id u =
      if u = r then ClusterTreeLocal.singletonRoot else ClusterTreeLocal.outside := by
  ext <;> by_cases h : u = r <;>
    simp [ClusterTreeLocal.singletonRoot, ClusterTreeLocal.outside, h]

/-! ### Induced Subgraph Restriction & Cluster-Tree Lifting -/

section RestrictGraph

variable {V : Type*}

/-- Induced subgraph of `G` on vertex subset `A` (keeping only edges with both endpoints in `A`). -/
def restrictGraph (G : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ A ∧ v ∈ A
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

lemma restrictGraph_adj_iff (G : SimpleGraph V) (A : Finset V) (u v : V) :
    (restrictGraph G A).Adj u v ↔ G.Adj u v ∧ u ∈ A ∧ v ∈ A := Iff.rfl

instance instDecidableRelRestrictGraph [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) : DecidableRel (restrictGraph G A).Adj :=
  fun u v ↦ decidable_of_iff (G.Adj u v ∧ u ∈ A ∧ v ∈ A) (restrictGraph_adj_iff G A u v).symm

lemma restrictGraph_le (G : SimpleGraph V) (A : Finset V) : restrictGraph G A ≤ G :=
  fun _ _ h ↦ h.1

lemma restrictGraph_mono (G : SimpleGraph V) {A B : Finset V} (h : A ⊆ B) :
    restrictGraph G A ≤ restrictGraph G B :=
  fun _ _ hadj ↦ ⟨hadj.1, h hadj.2.1, h hadj.2.2⟩

lemma restrictGraph_univ [Fintype V] (G : SimpleGraph V) : restrictGraph G Finset.univ = G := by
  ext u v; simp [restrictGraph_adj_iff]

lemma neighborFinset_restrictGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) {u : V} (hu : u ∈ A) :
    (restrictGraph G A).neighborFinset u = G.neighborFinset u ∩ A := by
  ext v
  simp [SimpleGraph.mem_neighborFinset, restrictGraph_adj_iff, hu]

/-- Lift any `ClusterTree H₁` to a `ClusterTree H₂` along a subgraph inclusion `H₁ ≤ H₂`. -/
def ClusterTree.liftOfLe {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) (τ : ClusterTree H₁) :
    ClusterTree H₂ where
  verts := τ.verts
  root := τ.root
  parent := τ.parent
  level := τ.level
  depth := τ.depth
  root_mem := τ.root_mem
  parent_root := τ.parent_root
  level_root := τ.level_root
  parent_of_notMem := τ.parent_of_notMem
  parent_spec v hv hne := by
    obtain ⟨p, hp, hpeq, hadj, hlev⟩ := τ.parent_spec v hv hne
    exact ⟨p, hp, hpeq, hle hadj, hlev⟩
  level_le_depth := τ.level_le_depth

@[simp] theorem ClusterTree.liftOfLe_verts {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂)
    (τ : ClusterTree H₁) : (τ.liftOfLe hle).verts = τ.verts := by rfl

@[simp] theorem ClusterTree.liftOfLe_root {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂)
    (τ : ClusterTree H₁) : (τ.liftOfLe hle).root = τ.root := by rfl

@[simp] theorem ClusterTree.liftOfLe_parent {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂)
    (τ : ClusterTree H₁) (v : V) : (τ.liftOfLe hle).parent v = τ.parent v := by rfl

@[simp] theorem ClusterTree.liftOfLe_level {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂)
    (τ : ClusterTree H₁) (v : V) : (τ.liftOfLe hle).level v = τ.level v := by rfl

@[simp] theorem ClusterTree.liftOfLe_depth {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂)
    (τ : ClusterTree H₁) : (τ.liftOfLe hle).depth = τ.depth := by rfl

lemma ClusterTree.localView_liftOfLe [DecidableEq V] {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂)
    (τ : ClusterTree H₁) (id : V → ℕ) (u : V) :
    (τ.liftOfLe hle).localView id u = τ.localView id u := by
  ext <;> simp [ClusterTree.mem_children_iff]

end RestrictGraph

/-! ### Proposition 1: Cluster Broadcast and Convergecast (`prop:broadcastConvergecast`) -/

section BroadcastConvergecast

/-- Local state for cluster broadcast of a payload of type `α`. -/
structure BroadcastState (α : Type*) where
  /-- Distributed cluster-tree neighborhood of this node. -/
  tree : ClusterTreeLocal
  /-- Payload received so far (`none` if not yet received). -/
  val : Option α
  /-- Whether this node has already forwarded `val` to its children. -/
  sent : Bool

/-- Synchronous `KT1` LOCAL broadcast over a cluster tree (`main.tex:321-326`).

The root holds `some m₀` initially; each node forwards the received payload once to all its tree
children (`childIds`). -/
noncomputable def clusterBroadcastProtocol (α : Type*) :
    KT1Protocol (ClusterTreeLocal × Option α) (BroadcastState α) α (Option α) where
  init _ _ x :=
    { tree := x.1
      val := if x.1.inCluster && x.1.isRoot then x.2 else none
      sent := false }
  send _ s dst :=
    if s.tree.inCluster && !s.sent && dst ∈ s.tree.childIds then s.val else none
  recv _ s ms :=
    let forwarded := s.sent || (s.tree.inCluster && s.val.isSome)
    let incoming :=
      if s.tree.inCluster && s.val.isNone then
        (ms.filterMap fun km ↦ if s.tree.parentId = some km.1 then some km.2 else none).toList.head?
      else none
    { s with
      val := s.val.or incoming
      sent := forwarded }
  output s := s.val

theorem clusterBroadcastProtocol_init (α : Type*) (myId : ℕ) (nbrs : Finset ℕ)
    (x : ClusterTreeLocal × Option α) :
    (clusterBroadcastProtocol α).init myId nbrs x =
      { tree := x.1
        val := if x.1.inCluster && x.1.isRoot then x.2 else none
        sent := false } := by rfl

theorem clusterBroadcastProtocol_send (α : Type*) (r : ℕ) (s : BroadcastState α) (dst : ℕ) :
    (clusterBroadcastProtocol α).send r s dst =
      if s.tree.inCluster && !s.sent && dst ∈ s.tree.childIds then s.val else none := by rfl

theorem clusterBroadcastProtocol_recv (α : Type*) (r : ℕ) (s : BroadcastState α)
    (ms : Multiset (ℕ × α)) :
    (clusterBroadcastProtocol α).recv r s ms =
      let forwarded := s.sent || (s.tree.inCluster && s.val.isSome)
      let incoming :=
        if s.tree.inCluster && s.val.isNone then
          (ms.filterMap fun km ↦
            if s.tree.parentId = some km.1 then some km.2 else none).toList.head?
        else none
      { s with val := s.val.or incoming, sent := forwarded } := by rfl

theorem clusterBroadcastProtocol_output (α : Type*) (s : BroadcastState α) :
    (clusterBroadcastProtocol α).output s = s.val := by rfl

section BroadcastProofs

variable {V α : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Outside `τ.verts`, broadcast nodes never change state and output `none`. -/
theorem broadcast_state_outside (τ : ClusterTree G) (id : V → ℕ)
    (payload : V → Option α) (r : ℕ) {u : V} (hu : u ∉ τ.verts) :
    (clusterBroadcastProtocol α).state G id (fun v ↦ (τ.localView id v, payload v)) r u =
      { tree := τ.localView id u, val := none, sent := false } := by
  induction r with
  | zero =>
    simp [KT1Protocol.state_zero, clusterBroadcastProtocol_init, hu]
  | succ r ih =>
    rw [KT1Protocol.state_succ, ih]
    simp [clusterBroadcastProtocol_recv, hu]

private theorem broadcast_state_inside (τ : ClusterTree G) {id : V → ℕ}
    (hid : Function.Injective id) (m₀ : α) (payload : V → Option α)
    (hroot : payload τ.root = some m₀) (r : ℕ) {u : V} (hu : u ∈ τ.verts) :
    (clusterBroadcastProtocol α).state G id (fun v ↦ (τ.localView id v, payload v)) r u =
      { tree := τ.localView id u
        val := if τ.level u ≤ r then some m₀ else none
        sent := decide (τ.level u < r) } := by
  induction r generalizing u with
  | zero =>
    rw [KT1Protocol.state_zero]
    simp only [clusterBroadcastProtocol_init, ClusterTree.localView_inCluster,
      ClusterTree.localView_isRoot, hu, decide_true, Bool.true_and, Nat.not_lt_zero, decide_false,
      Nat.le_zero]
    by_cases hur : u = τ.root
    · subst hur
      simp [τ.level_root, hroot]
    · have hpos : τ.level u ≠ 0 := by
        obtain ⟨_, _, _, _, hlev⟩ := τ.parent_spec u hu hur
        omega
      simp [hur, hpos]
  | succ r ih =>
    rw [KT1Protocol.state_succ, ih hu]
    simp only [clusterBroadcastProtocol_recv, ClusterTree.localView_inCluster,
      ClusterTree.localView_parentId, hu, decide_true, Bool.true_and]
    by_cases hle : τ.level u ≤ r
    · have hle' : τ.level u ≤ r + 1 := Nat.le_succ_of_le hle
      have hlt' : τ.level u < r + 1 := Nat.lt_succ_of_le hle
      simp [hle, hle', hlt']
    · have hgt : r < τ.level u := Nat.lt_of_not_ge hle
      have hnotlt : ¬ τ.level u < r := by omega
      have hne_root : u ≠ τ.root := by
        rintro rfl; rw [τ.level_root] at hgt; omega
      obtain ⟨p, hp_mem, hp_eq, hadj, hlev_u⟩ := τ.parent_spec u hu hne_root
      have hparentId : (τ.parent u).map id = some (id p) := by simp [hp_eq]
      have hp_child : id u ∈ (τ.children p).image id :=
        Finset.mem_image.mpr ⟨u, (τ.mem_children_iff p u).mpr ⟨hu, hp_eq⟩, rfl⟩
      have hinbox_filter :
          ((clusterBroadcastProtocol α).inbox G id r
              ((clusterBroadcastProtocol α).state G id
                (fun v ↦ (τ.localView id v, payload v)) r) u).filterMap
            (fun km ↦ if some (id p) = some km.1 then some km.2 else none) =
          if τ.level p = r then {m₀} else 0 := by
        simp only [KT1Protocol.inbox_eq, Multiset.filterMap_filterMap]
        have hstep :
            ((G.neighborFinset u).val.filterMap fun w ↦
              (Option.map (fun m ↦ (id w, m))
                ((clusterBroadcastProtocol α).send r
                  ((clusterBroadcastProtocol α).state G id
                    (fun v ↦ (τ.localView id v, payload v)) r w) (id u))).bind
                fun km ↦ if some (id p) = some km.1 then some km.2 else none) =
            ((G.neighborFinset u).filter (· = p)).val.filterMap fun _ ↦
              if τ.level p = r then some m₀ else none := by
          rw [Finset.filter_val, Multiset.filterMap_filter]
          have hcongr : ∀ w : V,
              ((Option.map (fun m ↦ (id w, m))
                ((clusterBroadcastProtocol α).send r
                  ((clusterBroadcastProtocol α).state G id
                    (fun v ↦ (τ.localView id v, payload v)) r w) (id u))).bind
                fun km ↦ if some (id p) = some km.1 then some km.2 else none) =
              (if decide (w = p) = true then if τ.level p = r then some m₀ else none
                else none) := by
            intro w
            by_cases hwp : w = p
            · subst hwp
              rw [ih hp_mem]
              simp only [clusterBroadcastProtocol_send, ClusterTree.localView_inCluster,
                ClusterTree.localView_childIds, hp_mem, decide_true, Bool.true_and, hp_child,
                ↓reduceIte]
              by_cases hpr : τ.level w = r
              · simp [hpr]
              · by_cases hltp : τ.level w < r
                · simp [hltp, hpr]
                · have hnotle : ¬ τ.level w ≤ r := by omega
                  simp [hltp, hnotle, hpr]
            · have hid_ne : id p ≠ id w := fun h ↦ hwp (hid h).symm
              cases hsend : (clusterBroadcastProtocol α).send r
                ((clusterBroadcastProtocol α).state G id
                  (fun v ↦ (τ.localView id v, payload v)) r w) (id u) <;>
                simp [hwp, hid_ne]
          induction (G.neighborFinset u).val using Quotient.inductionOn with
          | h l =>
            change Multiset.ofList (l.filterMap _) = Multiset.ofList (l.filterMap _)
            congr 1
            induction l with
            | nil => rfl
            | cons a t ih_l =>
              simp only [List.filterMap_cons, hcongr a, ih_l, decide_eq_true_eq]
        have hp_in : p ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u p).mpr hadj.symm
        have hfilt_eq : (G.neighborFinset u).filter (· = p) = {p} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hp_in, h⟩⟩
        rw [hstep, hfilt_eq]
        split_ifs <;> rfl
      by_cases heq : τ.level u = r + 1
      · have hpr : τ.level p = r := by omega
        have hle' : τ.level u ≤ r + 1 := by omega
        have hlt' : ¬ τ.level u < r + 1 := by omega
        simp only [hle, hnotlt, hle', hlt', decide_false, ↓reduceIte, Option.isSome_none,
          Bool.or_self, Option.isNone_none, hparentId, hinbox_filter, hpr,
          Multiset.toList_singleton, List.head?_cons, Option.or_some, Option.getD_none]
      · have hpr : τ.level p ≠ r := by omega
        have hle' : ¬ τ.level u ≤ r + 1 := by omega
        have hlt' : ¬ τ.level u < r + 1 := by omega
        simp only [hle, hnotlt, hle', hlt', decide_false, ↓reduceIte, Option.isSome_none,
          Bool.or_self, Option.isNone_none, hparentId, hinbox_filter, hpr,
          Multiset.toList_zero, List.head?_nil, Option.or_none]

/-- Broadcast correctness: after `d ≥ τ.depth` rounds, every cluster vertex receives `m₀`. -/
theorem clusterBroadcast_run (τ : ClusterTree G) {id : V → ℕ} (hid : Function.Injective id)
    (m₀ : α) (payload : V → Option α) (hroot : payload τ.root = some m₀)
    {d : ℕ} (hd : τ.depth ≤ d) {u : V} (hu : u ∈ τ.verts) :
    (clusterBroadcastProtocol α).run G id (fun v ↦ (τ.localView id v, payload v)) d u =
      some m₀ := by
  rw [KT1Protocol.run_eq, broadcast_state_inside τ hid m₀ payload hroot d hu]
  have hle : τ.level u ≤ d := (τ.level_le_depth u hu).trans hd
  simp [clusterBroadcastProtocol_output, hle]

/-- Broadcast message complexity: over ANY number of rounds `T`, broadcast over `τ` sends at most
`|τ.verts| - 1` (hence `≤ |τ.verts|`) messages. -/
theorem clusterBroadcast_totalMessages_le (τ : ClusterTree G) {id : V → ℕ}
    (hid : Function.Injective id) (m₀ : α) (payload : V → Option α)
    (hroot : payload τ.root = some m₀) (T : ℕ) :
    (clusterBroadcastProtocol α).totalMessages G id
        (fun v ↦ (τ.localView id v, payload v)) T ≤ τ.verts.card - 1 := by
  simp only [KT1Protocol.totalMessages_eq, KT1Protocol.roundMessages_eq]
  rw [Finset.sum_comm]
  have hterm : ∀ u : V,
      ∑ r ∈ Finset.range T,
        ((G.neighborFinset u).filter fun w ↦
          ((clusterBroadcastProtocol α).send r
            ((clusterBroadcastProtocol α).state G id
              (fun v ↦ (τ.localView id v, payload v)) r u) (id w)).isSome).card ≤
      if u ∈ τ.verts then (τ.children u).card else 0 := by
    intro u
    by_cases hu : u ∈ τ.verts
    · simp only [hu, ↓reduceIte]
      have hsingle : ∀ r ∈ Finset.range T,
          ((G.neighborFinset u).filter fun w ↦
            ((clusterBroadcastProtocol α).send r
              ((clusterBroadcastProtocol α).state G id
                (fun v ↦ (τ.localView id v, payload v)) r u) (id w)).isSome).card ≤
          if r = τ.level u then (τ.children u).card else 0 := by
        intro r _
        rw [broadcast_state_inside τ hid m₀ payload hroot r hu]
        by_cases hru : r = τ.level u
        · subst hru
          simp only [↓reduceIte]
          have hsub := (clusterBroadcastProtocol α).card_filter_send_le_of_subset G hid
            (τ.level u)
            (fun v ↦ { tree := τ.localView id v
                       val := if τ.level v ≤ τ.level u then some m₀ else none
                       sent := decide (τ.level v < τ.level u) })
            u ((τ.children u).image id)
            (fun w _ hsome ↦ by
              simp only [clusterBroadcastProtocol_send, ClusterTree.localView_inCluster,
                ClusterTree.localView_childIds, hu, decide_true, lt_self_iff_false, decide_false,
                Bool.not_false, Bool.true_and, le_refl, ↓reduceIte] at hsome
              by_cases hw : id w ∈ (τ.children u).image id
              · exact hw
              · simp [hw] at hsome)
          calc
            ((G.neighborFinset u).filter fun w ↦
              ((clusterBroadcastProtocol α).send (τ.level u)
                { tree := τ.localView id u,
                  val := if τ.level u ≤ τ.level u then some m₀ else none,
                  sent := decide (τ.level u < τ.level u) } (id w)).isSome).card
                ≤ ((τ.children u).image id).card := hsub
            _ = (τ.children u).card := Finset.card_image_of_injective _ hid
        · simp only [hru, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro w _
          by_cases hlt : τ.level u < r
          · simp [clusterBroadcastProtocol_send, hu, hlt]
          · have hnotle : ¬ τ.level u ≤ r := by omega
            simp [clusterBroadcastProtocol_send, hu, hlt, hnotle]
      calc
        ∑ r ∈ Finset.range T,
            ((G.neighborFinset u).filter fun w ↦
              ((clusterBroadcastProtocol α).send r
                ((clusterBroadcastProtocol α).state G id
                  (fun v ↦ (τ.localView id v, payload v)) r u) (id w)).isSome).card
            ≤ ∑ r ∈ Finset.range T, (if r = τ.level u then (τ.children u).card else 0) :=
              Finset.sum_le_sum hsingle
        _ ≤ (τ.children u).card := by
              rw [Finset.sum_ite_eq']
              split_ifs <;> omega
    · simp only [hu, ↓reduceIte, Nat.le_zero]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [broadcast_state_outside τ id payload r hu]
      simp [clusterBroadcastProtocol_send, hu]
  calc
    ∑ u : V, ∑ r ∈ Finset.range T,
        ((G.neighborFinset u).filter fun w ↦
          ((clusterBroadcastProtocol α).send r
            ((clusterBroadcastProtocol α).state G id
              (fun v ↦ (τ.localView id v, payload v)) r u) (id w)).isSome).card
        ≤ ∑ u : V, (if u ∈ τ.verts then (τ.children u).card else 0) :=
          Finset.sum_le_sum fun u _ ↦ hterm u
    _ = ∑ u ∈ τ.verts, (τ.children u).card := by
          rw [← Finset.sum_filter]
          congr 1; ext u; simp
    _ = τ.verts.card - 1 := τ.sum_card_children

end BroadcastProofs

/-- Local state for event-driven cluster convergecast aggregating `(nodeId, payload)` entries. -/
structure ConvergecastState (α : Type*) where
  /-- Local cluster-tree neighborhood of this node. -/
  tree : ClusterTreeLocal
  /-- Aggregated `(nodeId, payload)` entries from this node and received subtrees. -/
  acc : Finset (ℕ × α)
  /-- Set of child IDs from which this node has already received a convergecast message. -/
  heardFrom : Finset ℕ
  /-- Whether this node has already sent its aggregated message to its parent. -/
  sent : Bool

/-- Synchronous `KT1` LOCAL convergecast over a cluster tree (`main.tex:321-326`).

Each cluster node starts with `{(myId, val)}` and waits until it has received messages from all
children in `childIds`, then sends the union `acc` once to `parentId`. -/
def clusterConvergecastProtocol (α : Type*) [DecidableEq α] :
    KT1Protocol (ClusterTreeLocal × α) (ConvergecastState α) (Finset (ℕ × α)) (Finset (ℕ × α)) where
  init myId _ x :=
    { tree := x.1
      acc := if x.1.inCluster then {(myId, x.2)} else ∅
      heardFrom := ∅
      sent := false }
  send _ s dst :=
    if s.tree.inCluster && !s.sent && decide (s.tree.childIds ⊆ s.heardFrom) &&
        s.tree.parentId = some dst then
      some s.acc
    else none
  recv _ s ms :=
    let ready := s.tree.inCluster && !s.sent && decide (s.tree.childIds ⊆ s.heardFrom)
    let sent' := s.sent || (ready && s.tree.parentId.isSome)
    let childMsgs := ms.filter fun km ↦ km.1 ∈ s.tree.childIds
    let newHeard : Finset ℕ := (childMsgs.map Prod.fst).toFinset
    let newEntries : Finset (ℕ × α) :=
      (childMsgs.toFinset).biUnion Prod.snd
    { s with
      acc := if s.tree.inCluster then s.acc ∪ newEntries else ∅
      heardFrom := if s.tree.inCluster then s.heardFrom ∪ newHeard else ∅
      sent := sent' }
  output s := s.acc

theorem clusterConvergecastProtocol_init (α : Type*) [DecidableEq α] (myId : ℕ) (nbrs : Finset ℕ)
    (x : ClusterTreeLocal × α) :
    (clusterConvergecastProtocol α).init myId nbrs x =
      { tree := x.1
        acc := if x.1.inCluster then {(myId, x.2)} else ∅
        heardFrom := ∅
        sent := false } := by rfl

theorem clusterConvergecastProtocol_send (α : Type*) [DecidableEq α] (r : ℕ)
    (s : ConvergecastState α) (dst : ℕ) :
    (clusterConvergecastProtocol α).send r s dst =
      if s.tree.inCluster && !s.sent && decide (s.tree.childIds ⊆ s.heardFrom) &&
          s.tree.parentId = some dst then
        some s.acc
      else none := by rfl

theorem clusterConvergecastProtocol_recv (α : Type*) [DecidableEq α] (r : ℕ)
    (s : ConvergecastState α) (ms : Multiset (ℕ × Finset (ℕ × α))) :
    (clusterConvergecastProtocol α).recv r s ms =
      let ready := s.tree.inCluster && !s.sent && decide (s.tree.childIds ⊆ s.heardFrom)
      let sent' := s.sent || (ready && s.tree.parentId.isSome)
      let childMsgs := ms.filter fun km ↦ km.1 ∈ s.tree.childIds
      let newHeard : Finset ℕ := (childMsgs.map Prod.fst).toFinset
      let newEntries : Finset (ℕ × α) := (childMsgs.toFinset).biUnion Prod.snd
      { s with
        acc := if s.tree.inCluster then s.acc ∪ newEntries else ∅
        heardFrom := if s.tree.inCluster then s.heardFrom ∪ newHeard else ∅
        sent := sent' } := by rfl

theorem clusterConvergecastProtocol_output (α : Type*) [DecidableEq α] (s : ConvergecastState α) :
    (clusterConvergecastProtocol α).output s = s.acc := by rfl

section ConvergecastProofs

variable {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The set of vertices in the subtree of `τ` rooted at `u`, via bounded height recursion. -/
def ClusterTree.subtreeAux (τ : ClusterTree G) (d : ℕ) : ℕ → V → Finset V
  | 0, u => if u ∈ τ.verts then {u} else ∅
  | k + 1, u =>
    if u ∈ τ.verts then insert u ((τ.children u).biUnion fun c ↦ τ.subtreeAux d k c) else ∅

omit [Fintype V] [DecidableRel G.Adj] in
private lemma subtreeAux_root_eq_verts (τ : ClusterTree G) {d : ℕ} (hd : τ.depth ≤ d) :
    τ.subtreeAux d d τ.root = τ.verts := by
  have hsub : ∀ k, ∀ u ∈ τ.verts, τ.subtreeAux d k u ⊆ τ.verts := by
    intro k
    induction k with
    | zero =>
      intro u hu x hx
      simp only [ClusterTree.subtreeAux, hu, ↓reduceIte, Finset.mem_singleton] at hx
      exact hx ▸ hu
    | succ k ih =>
      intro u hu x hx
      simp only [ClusterTree.subtreeAux, hu, ↓reduceIte, Finset.mem_insert,
        Finset.mem_biUnion] at hx
      rcases hx with rfl | ⟨c, hc, hxc⟩
      · exact hu
      · exact ih c ((τ.mem_children_iff u c).mp hc).1 hxc
  have hself : ∀ u ∈ τ.verts, u ∈ τ.subtreeAux d (d - τ.level u) u := by
    intro u hu
    cases h : d - τ.level u <;> simp [ClusterTree.subtreeAux, hu]
  have hstep : ∀ u ∈ τ.verts, u ≠ τ.root →
      ∀ p, τ.parent u = some p → p ∈ τ.verts →
        τ.subtreeAux d (d - τ.level u) u ⊆ τ.subtreeAux d (d - τ.level p) p := by
    intro u hu _ p hp hp_mem x hx
    have hu_child : u ∈ τ.children p := (τ.mem_children_iff p u).mpr ⟨hu, hp⟩
    have hlev := (τ.child_adj_and_level hu_child).2
    have hu_le : τ.level u ≤ d := (τ.level_le_depth u hu).trans hd
    have hdp : d - τ.level p = (d - τ.level u) + 1 := by omega
    rw [hdp]
    simp only [ClusterTree.subtreeAux, hp_mem, ↓reduceIte, Finset.mem_insert,
      Finset.mem_biUnion]
    exact Or.inr ⟨u, hu_child, hx⟩
  have hreach : ∀ k, ∀ u ∈ τ.verts, τ.level u = k →
      τ.subtreeAux d (d - τ.level u) u ⊆ τ.subtreeAux d (d - τ.level τ.root) τ.root := by
    intro k
    induction k with
    | zero =>
      intro u hu hlev
      by_cases hur : u = τ.root
      · subst hur; exact Finset.Subset.refl _
      · obtain ⟨_, _, _, _, h⟩ := τ.parent_spec u hu hur
        omega
    | succ k ih =>
      intro u hu hlev
      have hur : u ≠ τ.root := by rintro rfl; rw [τ.level_root] at hlev; omega
      obtain ⟨p, hp_mem, hp_eq, _, hplev⟩ := τ.parent_spec u hu hur
      exact (hstep u hu hur p hp_eq hp_mem).trans (ih p hp_mem (by omega))
  apply Finset.Subset.antisymm (hsub d τ.root τ.root_mem)
  intro v hv
  have := hreach (τ.level v) v hv rfl (hself v hv)
  simpa [τ.level_root] using this

private theorem convergecast_tree_invariant (τ : ClusterTree G) (id : V → ℕ) (val : V → α)
    (r : ℕ) (u : V) :
    ((clusterConvergecastProtocol α).state G id (fun v ↦ (τ.localView id v, val v)) r u).tree =
      τ.localView id u := by
  induction r with
  | zero =>
    rw [KT1Protocol.state_zero]
    rfl
  | succ r ih =>
    rw [KT1Protocol.state_succ]
    simp [clusterConvergecastProtocol_recv, ih]

private theorem convergecast_sent_mono (τ : ClusterTree G) (id : V → ℕ) (val : V → α)
    {r : ℕ} {u : V}
    (hs : ((clusterConvergecastProtocol α).state G id
      (fun v ↦ (τ.localView id v, val v)) r u).sent = true) :
    ((clusterConvergecastProtocol α).state G id
      (fun v ↦ (τ.localView id v, val v)) (r + 1) u).sent = true := by
  rw [KT1Protocol.state_succ]
  simp [clusterConvergecastProtocol_recv, hs]

private theorem convergecast_sent_le {τ : ClusterTree G} {id : V → ℕ} {val : V → α}
    {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {u : V}
    (hs : ((clusterConvergecastProtocol α).state G id
      (fun v ↦ (τ.localView id v, val v)) r₁ u).sent = true) :
    ((clusterConvergecastProtocol α).state G id
      (fun v ↦ (τ.localView id v, val v)) r₂ u).sent = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact convergecast_sent_mono τ id val ih

private theorem convergecast_send_sets_sent (τ : ClusterTree G) (id : V → ℕ) (val : V → α)
    (r : ℕ) (u : V) (dst : ℕ)
    (hsome : ((clusterConvergecastProtocol α).send r
      ((clusterConvergecastProtocol α).state G id
        (fun v ↦ (τ.localView id v, val v)) r u) dst).isSome) :
    u ∈ τ.verts ∧ u ≠ τ.root ∧ (τ.parent u).map id = some dst ∧
    (τ.children u).image id ⊆ ((clusterConvergecastProtocol α).state G id
      (fun v ↦ (τ.localView id v, val v)) r u).heardFrom ∧
    ((clusterConvergecastProtocol α).state G id
      (fun v ↦ (τ.localView id v, val v)) r u).sent = false ∧
    ((clusterConvergecastProtocol α).state G id
      (fun v ↦ (τ.localView id v, val v)) (r + 1) u).sent = true := by
  have htree := convergecast_tree_invariant τ id val r u
  simp only [clusterConvergecastProtocol_send, htree, ClusterTree.localView_inCluster,
    ClusterTree.localView_childIds, ClusterTree.localView_parentId] at hsome
  split_ifs at hsome with hcond
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨hu, hnsent⟩, hsub⟩, hpar⟩
    have hne : u ≠ τ.root := by
      rintro rfl; rw [τ.parent_root] at hpar; simp at hpar
    refine ⟨hu, hne, hpar, hsub, hnsent, ?_⟩
    rw [KT1Protocol.state_succ]
    simp [clusterConvergecastProtocol_recv, htree, hu, hnsent, hsub, hpar]
  · simp at hsome

/-- Convergecast message complexity: over ANY number of rounds `T`, convergecast sends at most
`|τ.verts| - 1` (hence `≤ |τ.verts|`) messages. -/
theorem clusterConvergecast_totalMessages_le (τ : ClusterTree G) {id : V → ℕ}
    (hid : Function.Injective id) (val : V → α) (T : ℕ) :
    (clusterConvergecastProtocol α).totalMessages G id
        (fun v ↦ (τ.localView id v, val v)) T ≤ τ.verts.card - 1 := by
  simp only [KT1Protocol.totalMessages_eq, KT1Protocol.roundMessages_eq]
  rw [Finset.sum_comm]
  have hterm : ∀ u : V,
      ∑ r ∈ Finset.range T,
        ((G.neighborFinset u).filter fun w ↦
          ((clusterConvergecastProtocol α).send r
            ((clusterConvergecastProtocol α).state G id
              (fun v ↦ (τ.localView id v, val v)) r u) (id w)).isSome).card ≤
      if u ∈ τ.verts.erase τ.root then 1 else 0 := by
    intro u
    by_cases hu : u ∈ τ.verts.erase τ.root
    · simp only [hu, ↓reduceIte]
      have hround_le : ∀ r, ((G.neighborFinset u).filter fun w ↦
          ((clusterConvergecastProtocol α).send r
            ((clusterConvergecastProtocol α).state G id
              (fun v ↦ (τ.localView id v, val v)) r u) (id w)).isSome).card ≤ 1 := by
        intro r
        cases hpar_eq : (τ.parent u).map id with
        | none =>
          have hempty : ((G.neighborFinset u).filter fun w ↦
              ((clusterConvergecastProtocol α).send r
                ((clusterConvergecastProtocol α).state G id
                  (fun v ↦ (τ.localView id v, val v)) r u) (id w)).isSome) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro w _ hsome
            have ⟨_, _, hpm, _, _, _⟩ := convergecast_send_sets_sent τ id val r u (id w) hsome
            rw [hpar_eq] at hpm
            cases hpm
          simp [hempty]
        | some k =>
          have hle := (clusterConvergecastProtocol α).card_filter_send_le_of_subset G hid r
            ((clusterConvergecastProtocol α).state G id (fun v ↦ (τ.localView id v, val v)) r)
            u {k} (fun w _ hsome ↦ by
              have ⟨_, _, hpm, _, _, _⟩ := convergecast_send_sets_sent τ id val r u (id w) hsome
              rw [hpar_eq] at hpm
              simp [Option.some.inj hpm])
          simpa using hle
      have huniq : ∀ r₁ r₂, r₁ < r₂ →
          ((G.neighborFinset u).filter fun w ↦
            ((clusterConvergecastProtocol α).send r₁
              ((clusterConvergecastProtocol α).state G id
                (fun v ↦ (τ.localView id v, val v)) r₁ u) (id w)).isSome).card ≠ 0 →
          ((G.neighborFinset u).filter fun w ↦
            ((clusterConvergecastProtocol α).send r₂
              ((clusterConvergecastProtocol α).state G id
                (fun v ↦ (τ.localView id v, val v)) r₂ u) (id w)).isSome).card = 0 := by
        intro r₁ r₂ hlt hne
        obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        have ⟨_, _, _, _, _, hsent1⟩ :=
          convergecast_send_sets_sent τ id val r₁ u (id w₁) (Finset.mem_filter.mp hw₁).2
        have hsent2 : ((clusterConvergecastProtocol α).state G id
            (fun v ↦ (τ.localView id v, val v)) r₂ u).sent = true :=
          convergecast_sent_le (Nat.succ_le_of_lt hlt) hsent1
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w₂ _ hsome2
        have ⟨_, _, _, _, hnsent2, _⟩ :=
          convergecast_send_sets_sent τ id val r₂ u (id w₂) hsome2
        rw [hsent2] at hnsent2
        cases hnsent2
      by_cases hex : ∃ r₀ ∈ Finset.range T,
          ((G.neighborFinset u).filter fun w ↦
            ((clusterConvergecastProtocol α).send r₀
              ((clusterConvergecastProtocol α).state G id
                (fun v ↦ (τ.localView id v, val v)) r₀ u) (id w)).isSome).card ≠ 0
      · obtain ⟨r₀, hr₀_mem, hr₀_ne⟩ := hex
        have hzero_other : ∀ r ∈ Finset.range T, r ≠ r₀ →
            ((G.neighborFinset u).filter fun w ↦
              ((clusterConvergecastProtocol α).send r
                ((clusterConvergecastProtocol α).state G id
                  (fun v ↦ (τ.localView id v, val v)) r u) (id w)).isSome).card = 0 := by
          intro r _ hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · by_contra hcr
            exact hr₀_ne (huniq r r₀ hlt hcr)
          · exact huniq r₀ r hgt hr₀_ne
        rw [Finset.sum_eq_single r₀ (fun r hr hne ↦ hzero_other r hr hne)
          (fun h ↦ absurd hr₀_mem h)]
        exact hround_le r₀
      · push Not at hex
        rw [Finset.sum_eq_zero fun r hr ↦ hex r hr]
        omega
    · simp only [hu, ↓reduceIte, Nat.le_zero]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ hsome
      have ⟨hu_v, hu_ne, _, _, _, _⟩ := convergecast_send_sets_sent τ id val r u (id w) hsome
      exact hu (Finset.mem_erase.mpr ⟨hu_ne, hu_v⟩)
  calc
    ∑ u : V, ∑ r ∈ Finset.range T,
        ((G.neighborFinset u).filter fun w ↦
          ((clusterConvergecastProtocol α).send r
            ((clusterConvergecastProtocol α).state G id
              (fun v ↦ (τ.localView id v, val v)) r u) (id w)).isSome).card
        ≤ ∑ u : V, (if u ∈ τ.verts.erase τ.root then 1 else 0) :=
          Finset.sum_le_sum fun u _ ↦ hterm u
    _ = (τ.verts.erase τ.root).card := by
          simp only [Finset.sum_boole, Nat.cast_id]
          congr 1; ext x; simp
    _ = τ.verts.card - 1 := Finset.card_erase_of_mem τ.root_mem

private theorem convergecast_sent_implies_parent_heard (τ : ClusterTree G) {id : V → ℕ}
    (hid : Function.Injective id) (val : V → α) {u c : V} (hc : c ∈ τ.children u)
    (hu : u ∈ τ.verts) :
    ∀ r, ((clusterConvergecastProtocol α).state G id
        (fun v ↦ (τ.localView id v, val v)) r c).sent = true →
      id c ∈ ((clusterConvergecastProtocol α).state G id
        (fun v ↦ (τ.localView id v, val v)) r u).heardFrom := by
  set st := (clusterConvergecastProtocol α).state G id (fun v ↦ (τ.localView id v, val v))
  have hst_succ : ∀ r v, st (r + 1) v =
      (clusterConvergecastProtocol α).recv r (st r v)
        ((clusterConvergecastProtocol α).inbox G id r (st r) v) :=
    fun r v ↦ KT1Protocol.state_succ _ G id _ r v
  have hc_mem : c ∈ τ.verts := ((τ.mem_children_iff u c).mp hc).1
  have hc_par : τ.parent c = some u := ((τ.mem_children_iff u c).mp hc).2
  have hadj : G.Adj u c := (τ.child_adj_and_level hc).1
  have hheard_mono : ∀ r, (st r u).heardFrom ⊆ (st (r + 1) u).heardFrom := by
    intro r
    rw [hst_succ]
    have htree : (st r u).tree = τ.localView id u := convergecast_tree_invariant τ id val r u
    simp [clusterConvergecastProtocol_recv, htree, hu]
  intro r
  induction r with
  | zero =>
    simp [st, KT1Protocol.state_zero, clusterConvergecastProtocol_init]
  | succ r ih =>
    intro hsent_next
    by_cases hsent_r : (st r c).sent = true
    · exact hheard_mono r (ih hsent_r)
    · have htree_c : (st r c).tree = τ.localView id c := convergecast_tree_invariant τ id val r c
      have htree_u : (st r u).tree = τ.localView id u := convergecast_tree_invariant τ id val r u
      have hsent_eq := hsent_next
      rw [hst_succ] at hsent_eq
      simp only [clusterConvergecastProtocol_recv, htree_c, ClusterTree.localView_inCluster,
        ClusterTree.localView_childIds, ClusterTree.localView_parentId, hc_mem, decide_true,
        hsent_r, Bool.not_false, Bool.true_and, Bool.false_or, hc_par, Option.map_some,
        Option.isSome_some, Bool.and_true, decide_eq_true_eq] at hsent_eq
      have hsend_c :
          (clusterConvergecastProtocol α).send r (st r c) (id u) = some (st r c).acc := by
        simp [clusterConvergecastProtocol_send, htree_c, hc_mem, hsent_r, hsent_eq, hc_par]
      have hinbox : (id c, (st r c).acc) ∈
          (clusterConvergecastProtocol α).inbox G id r (st r) u :=
        (KT1Protocol.mem_inbox_iff_of_injective _ G hid r (st r) u c (st r c).acc).mpr
          ⟨hadj, hsend_c⟩
      rw [hst_succ]
      simp only [clusterConvergecastProtocol_recv, htree_u, ClusterTree.localView_inCluster,
        ClusterTree.localView_childIds, hu, decide_true, ↓reduceIte, Finset.mem_union,
        Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_filter]
      refine Or.inr ⟨(id c, (st r c).acc), ⟨hinbox, ?_⟩, rfl⟩
      exact Finset.mem_image.mpr ⟨c, hc, rfl⟩

private theorem convergecast_sound_and_complete (τ : ClusterTree G) {id : V → ℕ}
    (hid : Function.Injective id) (val : V → α) {d : ℕ} (hd : τ.depth ≤ d) :
    ∀ h : ℕ, ∀ u ∈ τ.verts, d - τ.level u ≤ h →
      let st := (clusterConvergecastProtocol α).state G id (fun v ↦ (τ.localView id v, val v))
      (∀ r,
        (st r u).acc ⊆ (τ.subtreeAux d (d - τ.level u) u).image (fun v ↦ (id v, val v)) ∧
        (st r u).heardFrom ⊆ (τ.children u).image id ∧
        ((τ.children u).image id ⊆ (st r u).heardFrom →
          (st r u).acc = (τ.subtreeAux d (d - τ.level u) u).image (fun v ↦ (id v, val v)))) ∧
      (∀ r, h ≤ r →
        (τ.children u).image id ⊆ (st r u).heardFrom ∧
        (st r u).acc = (τ.subtreeAux d (d - τ.level u) u).image (fun v ↦ (id v, val v)) ∧
        (u ≠ τ.root → (st (r + 1) u).sent = true)) := by
  set st := (clusterConvergecastProtocol α).state G id (fun v ↦ (τ.localView id v, val v))
  have hst_succ : ∀ r v, st (r + 1) v =
      (clusterConvergecastProtocol α).recv r (st r v)
        ((clusterConvergecastProtocol α).inbox G id r (st r) v) :=
    fun r v ↦ KT1Protocol.state_succ _ G id _ r v
  have hacc_mono : ∀ r u, u ∈ τ.verts → (st r u).acc ⊆ (st (r + 1) u).acc := by
    intro r u hu
    rw [hst_succ]
    have htree : (st r u).tree = τ.localView id u := convergecast_tree_invariant τ id val r u
    simp [clusterConvergecastProtocol_recv, htree, hu]
  have hself_mem : ∀ r u, u ∈ τ.verts → (id u, val u) ∈ (st r u).acc := by
    intro r u hu
    induction r with
    | zero =>
      simp [st, KT1Protocol.state_zero, clusterConvergecastProtocol_init, hu]
    | succ r ih => exact hacc_mono r u hu ih
  have hsent_of_ready : ∀ r u, u ∈ τ.verts → u ≠ τ.root →
      (τ.children u).image id ⊆ (st r u).heardFrom → (st (r + 1) u).sent = true := by
    intro r u hu hne hsub
    by_cases hs : (st r u).sent = true
    · exact convergecast_sent_mono τ id val hs
    · obtain ⟨p, _, hp_eq, _, _⟩ := τ.parent_spec u hu hne
      rw [hst_succ]
      have htree : (st r u).tree = τ.localView id u := convergecast_tree_invariant τ id val r u
      simp [clusterConvergecastProtocol_recv, htree, hu, hs, hsub, hp_eq]
  intro h
  induction h with
  | zero =>
    intro u hu hle
    have hno_child : τ.children u = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      have hcl := (τ.child_adj_and_level hc).2
      have hc_mem := ((τ.mem_children_iff u c).mp hc).1
      have hc_le := τ.level_le_depth c hc_mem
      omega
    have hsub_u : τ.subtreeAux d (d - τ.level u) u = {u} := by
      have : d - τ.level u = 0 := by omega
      simp [this, ClusterTree.subtreeAux, hu]
    have hacc_eq : ∀ r, (st r u).acc = {(id u, val u)} ∧ (st r u).heardFrom = ∅ := by
      intro r
      induction r with
      | zero =>
        simp [st, KT1Protocol.state_zero, clusterConvergecastProtocol_init, hu]
      | succ r ih_r =>
        rw [hst_succ]
        have htree : (st r u).tree = τ.localView id u := convergecast_tree_invariant τ id val r u
        simp [clusterConvergecastProtocol_recv, htree, hu, hno_child, ih_r.1, ih_r.2]
    refine ⟨fun r ↦ ?_, fun r _ ↦ ?_⟩
    · simp [(hacc_eq r).1, (hacc_eq r).2, hsub_u, hno_child]
    · refine ⟨by simp [hno_child], by simp [(hacc_eq r).1, hsub_u], fun hne ↦ ?_⟩
      exact hsent_of_ready r u hu hne (by simp [hno_child])
  | succ h ih =>
    intro u hu hle
    have hchild_ih : ∀ c ∈ τ.children u,
        (∀ r,
          (st r c).acc ⊆ (τ.subtreeAux d (d - τ.level c) c).image (fun v ↦ (id v, val v)) ∧
          (st r c).heardFrom ⊆ (τ.children c).image id ∧
          ((τ.children c).image id ⊆ (st r c).heardFrom →
            (st r c).acc = (τ.subtreeAux d (d - τ.level c) c).image (fun v ↦ (id v, val v)))) ∧
        (∀ r, h ≤ r →
          (τ.children c).image id ⊆ (st r c).heardFrom ∧
          (st r c).acc = (τ.subtreeAux d (d - τ.level c) c).image (fun v ↦ (id v, val v)) ∧
          (c ≠ τ.root → (st (r + 1) c).sent = true)) := by
      intro c hc
      have hc_mem := ((τ.mem_children_iff u c).mp hc).1
      have hcl := (τ.child_adj_and_level hc).2
      exact ih c hc_mem (by omega)
    have hsub_expand : τ.subtreeAux d (d - τ.level u) u =
        insert u ((τ.children u).biUnion fun c ↦ τ.subtreeAux d (d - τ.level c) c) := by
      by_cases h0 : d - τ.level u = 0
      · have hno_child : τ.children u = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          have hcl := (τ.child_adj_and_level hc).2
          have hc_mem := ((τ.mem_children_iff u c).mp hc).1
          have hc_le := τ.level_le_depth c hc_mem
          omega
        simp [h0, ClusterTree.subtreeAux, hu, hno_child]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [hm]
        simp only [ClusterTree.subtreeAux, hu, ↓reduceIte]
        congr 1
        refine Finset.biUnion_congr rfl fun c hc ↦ ?_
        have hcl := (τ.child_adj_and_level hc).2
        have hc_le := (τ.level_le_depth c ((τ.mem_children_iff u c).mp hc).1).trans hd
        have : d - τ.level c = m := by omega
        rw [this]
    have hpart1 : ∀ r,
        (st r u).acc ⊆ (τ.subtreeAux d (d - τ.level u) u).image (fun v ↦ (id v, val v)) ∧
        (st r u).heardFrom ⊆ (τ.children u).image id ∧
        (∀ c ∈ τ.children u, id c ∈ (st r u).heardFrom →
          (τ.subtreeAux d (d - τ.level c) c).image (fun v ↦ (id v, val v)) ⊆ (st r u).acc) := by
      intro r
      induction r with
      | zero =>
        refine ⟨?_, by simp [st, KT1Protocol.state_zero, clusterConvergecastProtocol_init],
          fun c _ hmem ↦ ?_⟩
        · simp only [st, KT1Protocol.state_zero, clusterConvergecastProtocol_init,
            ClusterTree.localView_inCluster, hu, decide_true, ↓reduceIte,
            Finset.singleton_subset_iff]
          rw [hsub_expand]
          exact Finset.mem_image.mpr ⟨u, Finset.mem_insert_self _ _, rfl⟩
        · simp [st, KT1Protocol.state_zero, clusterConvergecastProtocol_init] at hmem
      | succ r ih_r =>
        have htree : (st r u).tree = τ.localView id u := convergecast_tree_invariant τ id val r u
        have hmsg_spec : ∀ k entries,
            (k, entries) ∈ (clusterConvergecastProtocol α).inbox G id r (st r) u →
            k ∈ (τ.children u).image id →
            ∃ c ∈ τ.children u, id c = k ∧
              entries = (τ.subtreeAux d (d - τ.level c) c).image (fun v ↦ (id v, val v)) := by
          intro k entries hin hk
          rcases Finset.mem_image.mp hk with ⟨c, hc, rfl⟩
          rw [KT1Protocol.mem_inbox_iff_of_injective _ G hid] at hin
          have ⟨_, _, _, hready_c, _, _⟩ :=
            convergecast_send_sets_sent τ id val r c (id u) (by rw [hin.2]; rfl)
          have hentries : entries = (st r c).acc := by
            have hsend := hin.2
            simp only [clusterConvergecastProtocol_send] at hsend
            split_ifs at hsend
            exact (Option.some.inj hsend).symm
          exact ⟨c, hc, rfl, hentries.trans (((hchild_ih c hc).1 r).2.2 hready_c)⟩
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          rw [hst_succ] at hx
          simp only [clusterConvergecastProtocol_recv, htree, ClusterTree.localView_inCluster,
            ClusterTree.localView_childIds, hu, decide_true, ↓reduceIte, Finset.mem_union,
            Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_filter] at hx
          rcases hx with hx_old | ⟨⟨k, entries⟩, ⟨hin, hk⟩, hxe⟩
          · exact ih_r.1 hx_old
          · obtain ⟨c, hc, _, hentries⟩ := hmsg_spec k entries hin hk
            rw [hentries] at hxe
            rcases Finset.mem_image.mp hxe with ⟨v, hv, rfl⟩
            rw [hsub_expand]
            exact Finset.mem_image.mpr
              ⟨v, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hv⟩), rfl⟩
        · intro k hk
          rw [hst_succ] at hk
          simp only [clusterConvergecastProtocol_recv, htree, ClusterTree.localView_inCluster,
            ClusterTree.localView_childIds, hu, decide_true, ↓reduceIte, Finset.mem_union,
            Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_filter] at hk
          rcases hk with hk_old | ⟨⟨k', entries⟩, ⟨_, hk'⟩, rfl⟩
          · exact ih_r.2.1 hk_old
          · exact hk'
        · intro c hc hmem
          rw [hst_succ] at hmem
          simp only [clusterConvergecastProtocol_recv, htree, ClusterTree.localView_inCluster,
            ClusterTree.localView_childIds, hu, decide_true, ↓reduceIte, Finset.mem_union,
            Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_filter] at hmem
          rcases hmem with hmem_old | ⟨⟨k, entries⟩, ⟨hin, hk⟩, hkr⟩
          · exact (ih_r.2.2 c hc hmem_old).trans (hacc_mono r u hu)
          · obtain ⟨c', hc', heq, hentries⟩ := hmsg_spec k entries hin hk
            have hc_eq : c' = c := hid (heq.trans hkr)
            subst hc_eq
            intro x hx
            rw [hst_succ]
            simp only [clusterConvergecastProtocol_recv, htree, ClusterTree.localView_inCluster,
              ClusterTree.localView_childIds, hu, decide_true, ↓reduceIte, Finset.mem_union,
              Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_filter]
            exact Or.inr ⟨(k, entries), ⟨hin, hk⟩, hentries ▸ hx⟩
    have hready_eq : ∀ r, (τ.children u).image id ⊆ (st r u).heardFrom →
        (st r u).acc = (τ.subtreeAux d (d - τ.level u) u).image (fun v ↦ (id v, val v)) := by
      intro r hsub
      apply Finset.Subset.antisymm (hpart1 r).1
      intro x hx
      rw [hsub_expand] at hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      rcases Finset.mem_insert.mp hv with hvu | hv_bi
      · rw [hvu]; exact hself_mem r u hu
      · rcases Finset.mem_biUnion.mp hv_bi with ⟨c, hc, hvc⟩
        have hc_heard : id c ∈ (st r u).heardFrom := hsub (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
        exact (hpart1 r).2.2 c hc hc_heard (Finset.mem_image.mpr ⟨v, hvc, rfl⟩)
    refine ⟨fun r ↦ ⟨(hpart1 r).1, (hpart1 r).2.1, hready_eq r⟩, fun r hr ↦ ?_⟩
    have hheard_all : (τ.children u).image id ⊆ (st r u).heardFrom := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨c, hc, rfl⟩
      have hc_ne : c ≠ τ.root := by
        rintro rfl
        have hpar := ((τ.mem_children_iff u τ.root).mp hc).2
        rw [τ.parent_root] at hpar
        cases hpar
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
      have hsent_h1 : (st (h + 1) c).sent = true := ((hchild_ih c hc).2 h le_rfl).2.2 hc_ne
      have hsent_r : (st (h + 1 + m) c).sent = true :=
        convergecast_sent_le (Nat.le_add_right _ _) hsent_h1
      exact convergecast_sent_implies_parent_heard τ hid val hc hu (h + 1 + m) hsent_r
    exact ⟨hheard_all, hready_eq r hheard_all, fun hne ↦ hsent_of_ready r u hu hne hheard_all⟩

/-- Convergecast correctness: after `d ≥ τ.depth` rounds, `τ.root` holds the exact set of
`(id v, val v)` pairs for all `v ∈ τ.verts`. -/
theorem clusterConvergecast_run (τ : ClusterTree G) {id : V → ℕ}
    (hid : Function.Injective id) (val : V → α) {d : ℕ} (hd : τ.depth ≤ d) :
    (clusterConvergecastProtocol α).run G id (fun v ↦ (τ.localView id v, val v)) d τ.root =
      τ.verts.image (fun v ↦ (id v, val v)) := by
  rw [KT1Protocol.run_eq, clusterConvergecastProtocol_output]
  have hspec := (convergecast_sound_and_complete τ hid val hd d τ.root τ.root_mem
    (by simp [τ.level_root])).2 d le_rfl
  simpa [τ.level_root, subtreeAux_root_eq_verts τ hd] using hspec.2.1

/-- **Proposition 1 (`prop:broadcastConvergecast`, `main.tex:323-326`)**:
Over any cluster tree `τ` of depth `d` (`τ.depth ≤ d`), broadcast and convergecast in `KT1` LOCAL
each take `d` rounds and use at most `|τ.verts|` messages (in fact at most `|τ.verts| - 1`). -/
theorem prop_broadcastConvergecast (τ : ClusterTree G) {id : V → ℕ}
    (hid : Function.Injective id) {d : ℕ} (hd : τ.depth ≤ d)
    (m₀ : α) (bPayload : V → Option α) (hroot : bPayload τ.root = some m₀) (cVal : V → α) :
    ((∀ u ∈ τ.verts,
        (clusterBroadcastProtocol α).run G id (fun v ↦ (τ.localView id v, bPayload v)) d u =
          some m₀) ∧
      (clusterBroadcastProtocol α).totalMessages G id
        (fun v ↦ (τ.localView id v, bPayload v)) d ≤ τ.verts.card) ∧
    ((clusterConvergecastProtocol α).run G id (fun v ↦ (τ.localView id v, cVal v)) d τ.root =
        τ.verts.image (fun v ↦ (id v, cVal v)) ∧
      (clusterConvergecastProtocol α).totalMessages G id
        (fun v ↦ (τ.localView id v, cVal v)) d ≤ τ.verts.card) := by
  refine ⟨⟨fun u hu ↦ clusterBroadcast_run τ hid m₀ bPayload hroot hd hu,
      (clusterBroadcast_totalMessages_le τ hid m₀ bPayload hroot d).trans (Nat.sub_le _ _)⟩,
    ⟨clusterConvergecast_run τ hid cVal hd,
      (clusterConvergecast_totalMessages_le τ hid cVal d).trans (Nat.sub_le _ _)⟩⟩

end ConvergecastProofs

end BroadcastConvergecast

/-! ### Passive-Tag Parallel Multiplexing Combinator -/

section Multiplex

/-- A `KT1Protocol` is *passive* on a default local input `dflt` if, whenever a vertex starts at
`dflt` and receives an empty inbox `0`, it remains in its initial state and sends `none` to all
destinations in every round. -/
def KT1Protocol.IsPassive {I S M O : Type*} (P : KT1Protocol I S M O) (dflt : I) : Prop :=
  ∀ myId nbrs r,
    (∀ dst, P.send r (P.init myId nbrs dflt) dst = none) ∧
    P.recv r (P.init myId nbrs dflt) 0 = P.init myId nbrs dflt

theorem KT1Protocol.isPassive_iff {I S M O : Type*} (P : KT1Protocol I S M O) (dflt : I) :
    P.IsPassive dflt ↔
      ∀ myId nbrs r,
        (∀ dst, P.send r (P.init myId nbrs dflt) dst = none) ∧
        P.recv r (P.init myId nbrs dflt) 0 = P.init myId nbrs dflt := Iff.rfl

/-- Sequential composition preserves passivity whenever `B` is passive on `A`'s initial output. -/
theorem KT1Protocol.seq_isPassive {I₁ S₁ M₁ O₁ S₂ M₂ O₂ : Type*}
    (A : KT1Protocol I₁ S₁ M₁ O₁) (t : ℕ) (B : KT1Protocol O₁ S₂ M₂ O₂) (x₀ : I₁)
    (hA : A.IsPassive x₀) (hB : ∀ m n, B.IsPassive (A.output (A.init m n x₀))) :
    (A.seq t B).IsPassive x₀ := by
  intro m n r
  refine ⟨fun dst ↦ ?_, ?_⟩
  · simp only [KT1Protocol.seq_init, KT1Protocol.seq_send]
    split_ifs
    · rw [(hA m n r).1 dst]; rfl
    · rw [(hB m n m n (r - t)).1 dst]; rfl
  · simp only [KT1Protocol.seq_init, KT1Protocol.seq_recv]
    split_ifs
    · simp only [Multiset.filterMap_zero, (hA m n r).2]
    · simp only [Multiset.filterMap_zero, (hB m n m n (r - t)).2]

/-- Local state of the parallel-multiplexed protocol: each node tracks its `myId`, `nbrIds`,
the finite set `knownTags` of tags it initiated or received messages for, and a per-tag state
function `tagState : ℕ → S`. -/
structure MultiplexState (S : Type*) where
  /-- Node's own ID. -/
  myId : ℕ
  /-- Node's KT1 neighbor IDs. -/
  nbrIds : Finset ℕ
  /-- Finite set of active tags known to this node. -/
  knownTags : Finset ℕ
  /-- Per-tag protocol state. -/
  tagState : ℕ → S

/-- Execute multiple independent tagged copies of a `KT1Protocol` concurrently in `KT1` LOCAL.

Each node receives an initial finite set of active tags `x.1 : Finset ℕ`, per-tag initial inputs
`x.2.1 : ℕ → I`, and a local default passive input `x.2.2 : I` used for tags not in `x.1` (for
instance, a node's local active-neighbor mask or shared cover view), and outputs `ℕ → O`. In each
round, all non-empty tagged messages along an edge are bundled into a single LOCAL message (and
`none` is sent when no tag has a message on that edge). -/
def KT1Protocol.multiplex {I S M O : Type*} (P : KT1Protocol I S M O) :
    KT1Protocol (Finset ℕ × (ℕ → I) × I) (MultiplexState S) (Multiset (ℕ × M)) (ℕ → O) where
  init myId nbrs x :=
    { myId := myId
      nbrIds := nbrs
      knownTags := x.1
      tagState := fun k ↦ P.init myId nbrs (if k ∈ x.1 then x.2.1 k else x.2.2) }
  send r s dst :=
    let msgs := s.knownTags.val.filterMap fun k ↦ (P.send r (s.tagState k) dst).map (k, ·)
    if msgs.card = 0 then none else some msgs
  recv r s ms :=
    let flat : Multiset (ℕ × ℕ × M) :=
      ms.bind fun sm ↦ sm.2.map fun km ↦ (km.1, sm.1, km.2)
    let newTags : Finset ℕ := (flat.map Prod.fst).toFinset
    { s with
      knownTags := s.knownTags ∪ newTags
      tagState := fun k ↦
        let kInbox : Multiset (ℕ × M) :=
          flat.filterMap fun t ↦ if t.1 = k then some t.2 else none
        P.recv r (s.tagState k) kInbox }
  output s k := P.output (s.tagState k)

theorem KT1Protocol.multiplex_init {I S M O : Type*} (P : KT1Protocol I S M O)
    (myId : ℕ) (nbrs : Finset ℕ) (x : Finset ℕ × (ℕ → I) × I) :
    P.multiplex.init myId nbrs x =
      { myId := myId
        nbrIds := nbrs
        knownTags := x.1
        tagState := fun k ↦ P.init myId nbrs (if k ∈ x.1 then x.2.1 k else x.2.2) } := by rfl

theorem KT1Protocol.multiplex_send {I S M O : Type*} (P : KT1Protocol I S M O)
    (r : ℕ) (s : MultiplexState S) (dst : ℕ) :
    P.multiplex.send r s dst =
      let msgs := s.knownTags.val.filterMap fun k ↦ (P.send r (s.tagState k) dst).map (k, ·)
      if msgs.card = 0 then none else some msgs := by rfl

theorem KT1Protocol.multiplex_recv {I S M O : Type*} (P : KT1Protocol I S M O)
    (r : ℕ) (s : MultiplexState S) (ms : Multiset (ℕ × Multiset (ℕ × M))) :
    P.multiplex.recv r s ms =
      let flat : Multiset (ℕ × ℕ × M) :=
        ms.bind fun sm ↦ sm.2.map fun km ↦ (km.1, sm.1, km.2)
      let newTags : Finset ℕ := (flat.map Prod.fst).toFinset
      { s with
        knownTags := s.knownTags ∪ newTags
        tagState := fun k ↦
          let kInbox : Multiset (ℕ × M) :=
            flat.filterMap fun t ↦ if t.1 = k then some t.2 else none
          P.recv r (s.tagState k) kInbox } := by rfl

theorem KT1Protocol.multiplex_output {I S M O : Type*} (P : KT1Protocol I S M O)
    (s : MultiplexState S) (k : ℕ) :
    P.multiplex.output s k = P.output (s.tagState k) := by rfl

section MultiplexProofs

variable {V I S M O : Type*} [Fintype V]

private theorem flat_filterMap_eq_inbox {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : KT1Protocol I S M O)
    (id : V → ℕ) (r : ℕ) (st : V → MultiplexState S)
    (hknown : ∀ w k dst, (P.send r ((st w).tagState k) dst).isSome → k ∈ (st w).knownTags)
    (u : V) (k : ℕ) :
    let ms := P.multiplex.inbox G id r st u
    let flat : Multiset (ℕ × ℕ × M) := ms.bind fun sm ↦ sm.2.map fun km ↦ (km.1, sm.1, km.2)
    flat.filterMap (fun t ↦ if t.1 = k then some t.2 else none) =
      P.inbox G id r (fun w ↦ (st w).tagState k) u := by
  intro ms flat
  simp only [flat, ms, KT1Protocol.inbox_eq, KT1Protocol.multiplex_send, Multiset.filterMap_bind,
    Multiset.filterMap_map, Function.comp_def]
  have hstep :
      (((G.neighborFinset u).val.filterMap fun w ↦
          Option.map (fun m ↦ (id w, m))
            (if ((st w).knownTags.val.filterMap fun j ↦
                Option.map (j, ·) (P.send r ((st w).tagState j) (id u))).card = 0
              then none
              else some ((st w).knownTags.val.filterMap fun j ↦
                Option.map (j, ·) (P.send r ((st w).tagState j) (id u))))).bind
        fun sm ↦ sm.2.filterMap fun km ↦ if km.1 = k then some (sm.1, km.2) else none) =
      (G.neighborFinset u).val.bind fun w ↦
        ((P.send r ((st w).tagState k) (id u)).map fun m ↦ (id w, m)).toList := by
    induction (G.neighborFinset u).val using Multiset.induction_on with
    | empty => rfl
    | cons a t ih_l =>
      simp only [Multiset.filterMap_cons, Multiset.cons_bind]
      set aMsgs := (st a).knownTags.val.filterMap fun j ↦
        Option.map (j, ·) (P.send r ((st a).tagState j) (id u))
      have ha_extract :
          aMsgs.filterMap (fun km ↦ if km.1 = k then some (id a, km.2) else none) =
          ((P.send r ((st a).tagState k) (id u)).map fun m ↦ (id a, m)).toList := by
        simp only [aMsgs, Multiset.filterMap_filterMap]
        by_cases hk : k ∈ (st a).knownTags
        · have hsplit : (st a).knownTags = insert k ((st a).knownTags.erase k) :=
            (Finset.insert_erase hk).symm
          have hnot : k ∉ (st a).knownTags.erase k := Finset.notMem_erase k _
          rw [hsplit, Finset.insert_val_of_notMem hnot, Multiset.filterMap_cons]
          have hrest : (((st a).knownTags.erase k).val.filterMap fun j ↦
              (Option.map (j, ·) (P.send r ((st a).tagState j) (id u))).bind
                fun km ↦ if km.1 = k then some (id a, km.2) else none) = 0 := by
            rw [Multiset.eq_zero_iff_forall_notMem]
            intro x hx
            rw [Multiset.mem_filterMap] at hx
            rcases hx with ⟨j, hj, hopt⟩
            have hjne : j ≠ k := (Finset.mem_erase.mp (Finset.mem_val.mp hj)).1
            cases hsd : P.send r ((st a).tagState j) (id u) <;>
              simp [hsd, hjne] at hopt
          rw [hrest]
          cases P.send r ((st a).tagState k) (id u) <;> simp
        · have hnone : P.send r ((st a).tagState k) (id u) = none := by
            cases hs : P.send r ((st a).tagState k) (id u) with
            | none => rfl
            | some m => exact absurd (hknown a k (id u) (by simp [hs])) hk
          rw [hnone]
          simp only [Option.map_none, Option.toList_none, Multiset.coe_nil]
          rw [Multiset.eq_zero_iff_forall_notMem]
          intro x hx
          rw [Multiset.mem_filterMap] at hx
          rcases hx with ⟨j, hj, hopt⟩
          have hjne : j ≠ k := fun heq ↦ hk (heq ▸ Finset.mem_val.mp hj)
          cases hsd : P.send r ((st a).tagState j) (id u) <;>
            simp [hsd, hjne] at hopt
      by_cases h0 : aMsgs.card = 0
      · simp only [h0, ↓reduceIte, Option.map_none, Option.getD_none, zero_add]
        have h0' : aMsgs = 0 := Multiset.card_eq_zero.mp h0
        have ha_zero : ((((P.send r ((st a).tagState k) (id u)).map fun m ↦ (id a, m)).toList :
            List (ℕ × M)) : Multiset (ℕ × M)) = 0 := by
          rw [← ha_extract, h0', Multiset.filterMap_zero]
        rw [ha_zero, zero_add]
        exact ih_l
      · simp only [h0, ↓reduceIte, Option.map_some, Option.getD_some, Multiset.add_bind,
          Multiset.singleton_bind]
        rw [ha_extract, ih_l]
  rw [hstep]
  induction (G.neighborFinset u).val using Multiset.induction_on with
  | empty => rfl
  | cons a t ih_l =>
    simp only [Multiset.cons_bind, Multiset.filterMap_cons]
    cases P.send r ((st a).tagState k) (id u) <;> simp [ih_l]

/-- Exact state simulation of `P.multiplex`: for every tag `k`, `tagState k` evolves
identically to running `P` independently on input
`fun v ↦ if k ∈ (x v).1 then (x v).2.1 k else (x v).2.2`. -/
theorem KT1Protocol.multiplex_state {P : KT1Protocol I S M O}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (x : V → Finset ℕ × (ℕ → I) × I)
    (hpass : ∀ v, P.IsPassive (x v).2.2) (r : ℕ) :
    (∀ u k, (P.multiplex.state G id x r u).tagState k =
        P.state G id (fun v ↦ if k ∈ (x v).1 then (x v).2.1 k else (x v).2.2) r u) ∧
    (∀ u k, k ∉ (P.multiplex.state G id x r u).knownTags →
        (P.multiplex.state G id x r u).tagState k =
          P.init (id u) (KT1Protocol.neighborIds G id u) (x u).2.2) := by
  induction r with
  | zero =>
    refine ⟨fun u k ↦ by rw [KT1Protocol.state_zero, KT1Protocol.state_zero]; rfl, fun u k hk ↦ ?_⟩
    simp only [KT1Protocol.state_zero, KT1Protocol.multiplex_init] at hk ⊢
    simp [hk]
  | succ r ih =>
    rcases ih with ⟨ih_tag, ih_unk⟩
    have hknown : ∀ w k dst,
        (P.send r ((P.multiplex.state G id x r w).tagState k) dst).isSome →
        k ∈ (P.multiplex.state G id x r w).knownTags := by
      intro w k dst hsome
      by_contra hnot
      rw [ih_unk w k hnot, (hpass w (id w) (KT1Protocol.neighborIds G id w) r).1 dst] at hsome
      simp at hsome
    refine ⟨fun u k ↦ ?_, fun u k hk ↦ ?_⟩
    · rw [KT1Protocol.state_succ, KT1Protocol.state_succ]
      simp only [KT1Protocol.multiplex_recv]
      rw [flat_filterMap_eq_inbox P id r (P.multiplex.state G id x r) hknown u k,
        ih_tag u k]
      congr 1
      have hfun : (fun w ↦ (P.multiplex.state G id x r w).tagState k) =
          P.state G id (fun v ↦ if k ∈ (x v).1 then (x v).2.1 k else (x v).2.2) r :=
        funext fun w ↦ ih_tag w k
      rw [hfun]
    · rw [KT1Protocol.state_succ] at hk ⊢
      simp only [KT1Protocol.multiplex_recv, Finset.mem_union, not_or] at hk ⊢
      have hk_inbox :
          (((P.multiplex.inbox G id r (P.multiplex.state G id x r) u).bind
            fun sm ↦ sm.2.map fun km ↦ (km.1, sm.1, km.2)).filterMap
            fun t ↦ if t.1 = k then some t.2 else none) = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro y hy
        rw [Multiset.mem_filterMap] at hy
        rcases hy with ⟨t, ht, hopt⟩
        split_ifs at hopt with htk
        apply hk.2
        rw [Multiset.mem_toFinset]
        exact Multiset.mem_map.mpr ⟨t, ht, htk⟩
      rw [hk_inbox, ih_unk u k hk.1]
      exact (hpass u (id u) (KT1Protocol.neighborIds G id u) r).2

/-- Output correspondence for `P.multiplex`. -/
theorem KT1Protocol.multiplex_run {P : KT1Protocol I S M O}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (x : V → Finset ℕ × (ℕ → I) × I)
    (hpass : ∀ v, P.IsPassive (x v).2.2) (r : ℕ) (u : V) (k : ℕ) :
    P.multiplex.run G id x r u k =
      P.run G id (fun v ↦ if k ∈ (x v).1 then (x v).2.1 k else (x v).2.2) r u := by
  rw [KT1Protocol.run_eq, KT1Protocol.run_eq, KT1Protocol.multiplex_output,
    (P.multiplex_state G id x hpass r).1 u k]

/-- Message complexity of `P.multiplex`: if only tags in a finite set `activeTags : Finset ℕ`
are ever initiated (`∀ v, (x v).1 ⊆ activeTags`), then the total messages sent by `P.multiplex`
over `T` rounds is at most the sum of total messages of `P` over `k ∈ activeTags`. -/
theorem KT1Protocol.multiplex_totalMessages_le {P : KT1Protocol I S M O}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (x : V → Finset ℕ × (ℕ → I) × I)
    (hpass : ∀ v, P.IsPassive (x v).2.2) (activeTags : Finset ℕ)
    (hsub : ∀ v, (x v).1 ⊆ activeTags) (T : ℕ) :
    P.multiplex.totalMessages G id x T ≤
      ∑ k ∈ activeTags, P.totalMessages G id
        (fun v ↦ if k ∈ (x v).1 then (x v).2.1 k else (x v).2.2) T := by
  classical
  have hpassive_run : ∀ k, k ∉ activeTags → ∀ r v,
      P.state G id (fun v ↦ if k ∈ (x v).1 then (x v).2.1 k else (x v).2.2) r v =
        P.init (id v) (KT1Protocol.neighborIds G id v) (x v).2.2 := by
    intro k hk r
    induction r with
    | zero =>
      intro v
      have hv : k ∉ (x v).1 := fun h ↦ hk (hsub v h)
      simp [KT1Protocol.state_zero, hv]
    | succ r ih =>
      intro v
      rw [KT1Protocol.state_succ, ih v]
      have hinbox0 : P.inbox G id r
          (P.state G id (fun v ↦ if k ∈ (x v).1 then (x v).2.1 k else (x v).2.2) r) v = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        rintro ⟨k', m⟩ hmem
        rw [KT1Protocol.mem_inbox_iff] at hmem
        rcases hmem with ⟨w, _, _, hsend⟩
        rw [ih w, (hpass w (id w) (KT1Protocol.neighborIds G id w) r).1 (id v)] at hsend
        cases hsend
      rw [hinbox0]
      exact (hpass v (id v) (KT1Protocol.neighborIds G id v) r).2
  simp only [KT1Protocol.totalMessages_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  simp only [KT1Protocol.roundMessages_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hfilt_sub :
      ((G.neighborFinset u).filter fun w ↦
        (P.multiplex.send r (P.multiplex.state G id x r u) (id w)).isSome) ⊆
      activeTags.biUnion fun k ↦
        (G.neighborFinset u).filter fun w ↦
          (P.send r (P.state G id (fun v ↦ if k ∈ (x v).1 then (x v).2.1 k else (x v).2.2) r u)
            (id w)).isSome := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwN, hsome⟩
    simp only [KT1Protocol.multiplex_send] at hsome
    split_ifs at hsome with h0
    · simp at hsome
    · have hne0 : ((P.multiplex.state G id x r u).knownTags.val.filterMap fun k ↦
          Option.map (k, ·)
            (P.send r ((P.multiplex.state G id x r u).tagState k) (id w))) ≠ 0 :=
        fun h ↦ h0 (by simp [h])
      obtain ⟨⟨k, m⟩, hkm⟩ := Multiset.exists_mem_of_ne_zero hne0
      rw [Multiset.mem_filterMap] at hkm
      rcases hkm with ⟨j, _, hjopt⟩
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hjopt
      rcases hjopt with ⟨m', hsend, rfl, rfl⟩
      rw [(P.multiplex_state G id x hpass r).1 u j] at hsend
      have hj_act : j ∈ activeTags := by
        by_contra hnot
        rw [hpassive_run j hnot r u,
          (hpass u (id u) (KT1Protocol.neighborIds G id u) r).1 (id w)] at hsend
        cases hsend
      exact Finset.mem_biUnion.mpr ⟨j, hj_act, Finset.mem_filter.mpr ⟨hwN, by simp [hsend]⟩⟩
  exact (Finset.card_le_card hfilt_sub).trans Finset.card_biUnion_le

end MultiplexProofs

end Multiplex

end Papers.arxiv_2411_07011
