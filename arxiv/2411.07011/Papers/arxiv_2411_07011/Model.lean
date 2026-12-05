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

public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Sort
public import PaperLib.Combinatorics.SimpleGraph.Spanner.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.BFSTree
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Synchronous KT1 LOCAL Model, Gossip Model, Cluster Trees, and Sparse Neighborhood Covers

This module defines the distributed computing models and graph-theoretic structures used in
`arXiv:2411.07011` (*The Singular Optimality of Distributed Computation in LOCAL*):

1. **Synchronous `KT1` LOCAL model (`KT1Protocol`)**: point-to-point synchronous message-passing
   protocols on a finite simple graph `G : SimpleGraph V` with injective node identifiers
   `id : V → ℕ`. Each node starts knowing its own ID, the finset of its neighbors' IDs, and a
   local input; in each round it sends `Option M` to each neighbor (where `none` denotes silence),
   receives the multiset of `(senderID, msg)` pairs sent to it, and updates its local state.
   We track exact round and message complexity (`roundMessages`, `totalMessages`) and sequential
   composition (`KT1Protocol.seq`).
2. **Synchronous bidirectional Gossip model (`GossipProtocol`)**: in each round each node activates
   at most one incident link and performs bidirectional message exchange over every activated link.
   We prove an exact 2-round-per-step simulation (`GossipProtocol.toKT1Protocol`) in `KT1` LOCAL
   using at most `2 * |V|` messages per gossip round.
3. **Output graphs (`parentGraph`, `edgeOutputGraph`)**: bridges from distributed local parent-ID
   and incident-edge-ID outputs to Mathlib's `SimpleGraph`, `SimpleGraph.IsBFSTree`, and
   `SimpleGraph.IsMultSpanner`.
4. **Cluster trees (`ClusterTree`) and Sparse `(κ, W)`-Neighborhood Covers
   (`SparseNeighborhoodCover`, Definition `def:cover`, `main.tex:358-366`)**.

## Main definitions

- `Papers.arxiv_2411_07011.KT1Protocol`
- `Papers.arxiv_2411_07011.GossipProtocol`
- `Papers.arxiv_2411_07011.parentGraph`, `edgeOutputGraph`
- `Papers.arxiv_2411_07011.ClusterTree`
- `Papers.arxiv_2411_07011.SparseNeighborhoodCover`

## Main results

- `Papers.arxiv_2411_07011.KT1Protocol.seq_run`, `KT1Protocol.seq_totalMessages`
- `Papers.arxiv_2411_07011.GossipProtocol.toKT1Protocol_state`,
  `GossipProtocol.toKT1Protocol_totalMessages_le`
- `Papers.arxiv_2411_07011.isBFSTree_parentGraph_of_levels`
-/

public section

namespace Papers.arxiv_2411_07011

open Finset

private theorem multiset_filterMap_congr {α β : Type*} {s : Multiset α} {f g : α → Option β}
    (h : ∀ x ∈ s, f x = g x) : s.filterMap f = s.filterMap g := by
  induction s using Quotient.inductionOn with
  | h l =>
    change (l.filterMap f : Multiset β) = (l.filterMap g : Multiset β)
    congr 1
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filterMap_cons]
      rw [h a (by simp), ih fun x hx ↦
        h x (Multiset.mem_coe.mpr (List.mem_cons_of_mem a (Multiset.mem_coe.mp hx)))]

/-! ### Synchronous `KT1` LOCAL Protocols -/

/-- A deterministic synchronous point-to-point `KT1` LOCAL protocol.

In the `KT1` model, each node initially knows its own identifier `myId : ℕ`, the set of identifiers
of its neighbors `nbrIds : Finset ℕ`, and its local input `I`. In round `r`, each node in state `s`
decides for each neighbor identifier `dst : ℕ` whether to send a message (`some m`) or remain silent
(`none`), then updates its state from the incoming `(senderId, msg)` pairs. -/
structure KT1Protocol (I S M O : Type*) where
  /-- Initial local state from own ID, set of neighbor IDs, and local input. -/
  init : ℕ → Finset ℕ → I → S
  /-- Message sent in round `r` from state `s` to neighbor with ID `dst` (`none` = silent). -/
  send : ℕ → S → ℕ → Option M
  /-- State update after round `r` from current state and received `(senderId, msg)` pairs. -/
  recv : ℕ → S → Multiset (ℕ × M) → S
  /-- Local output extracted from a node's state. -/
  output : S → O

namespace KT1Protocol

section Exec

variable {V I S M O : Type*} [Fintype V]
  (P : KT1Protocol I S M O) (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The finset of neighbor IDs of vertex `u` in `G` under identifier assignment `id`. -/
def neighborIds (id : V → ℕ) (u : V) : Finset ℕ :=
  (G.neighborFinset u).image id

/-- Equation lemma for `neighborIds`. -/
theorem neighborIds_eq (id : V → ℕ) (u : V) :
    neighborIds G id u = (G.neighborFinset u).image id := by rfl

/-- Membership characterization of `neighborIds`. -/
lemma mem_neighborIds_iff (id : V → ℕ) (u : V) (k : ℕ) :
    k ∈ neighborIds G id u ↔ ∃ w, G.Adj u w ∧ id w = k := by
  simp only [neighborIds, Finset.mem_image, SimpleGraph.mem_neighborFinset]

/-- Incoming `(senderId, msg)` multiset received by `u` in round `r` from state profile `st`. -/
def inbox (id : V → ℕ) (r : ℕ) (st : V → S) (u : V) : Multiset (ℕ × M) :=
  (G.neighborFinset u).val.filterMap fun w ↦
    (P.send r (st w) (id u)).map fun m ↦ (id w, m)

/-- Equation lemma for `KT1Protocol.inbox`. -/
theorem inbox_eq (id : V → ℕ) (r : ℕ) (st : V → S) (u : V) :
    P.inbox G id r st u =
      (G.neighborFinset u).val.filterMap fun w ↦
        (P.send r (st w) (id u)).map fun m ↦ (id w, m) := by rfl

/-- Local state of vertex `u` after `r` synchronous rounds of `P` on `(G, id)` with input `x`. -/
def state (id : V → ℕ) (x : V → I) : ℕ → V → S
  | 0, u => P.init (id u) (neighborIds G id u) (x u)
  | r + 1, u => P.recv r (state id x r u) (P.inbox G id r (state id x r) u)

/-- Output of vertex `u` after `r` synchronous rounds of `P` on `(G, id)` with input `x`. -/
def run (id : V → ℕ) (x : V → I) (r : ℕ) (u : V) : O :=
  P.output (P.state G id x r u)

/-- Number of messages sent across all directed edges of `G` in round `r`. -/
def roundMessages (id : V → ℕ) (x : V → I) (r : ℕ) : ℕ :=
  ∑ u : V, ((G.neighborFinset u).filter fun w ↦
    (P.send r (P.state G id x r u) (id w)).isSome).card

/-- Equation lemma for `KT1Protocol.roundMessages`. -/
theorem roundMessages_eq (id : V → ℕ) (x : V → I) (r : ℕ) :
    P.roundMessages G id x r =
      ∑ u : V, ((G.neighborFinset u).filter fun w ↦
        (P.send r (P.state G id x r u) (id w)).isSome).card := by rfl

/-- Total number of messages sent by `P` during rounds `0, 1, ..., T - 1`. -/
def totalMessages (id : V → ℕ) (x : V → I) (T : ℕ) : ℕ :=
  ∑ r ∈ Finset.range T, P.roundMessages G id x r

/-- Equation lemma for `KT1Protocol.totalMessages`. -/
theorem totalMessages_eq (id : V → ℕ) (x : V → I) (T : ℕ) :
    P.totalMessages G id x T = ∑ r ∈ Finset.range T, P.roundMessages G id x r := by rfl

@[simp] theorem state_zero (id : V → ℕ) (x : V → I) (u : V) :
    P.state G id x 0 u = P.init (id u) (neighborIds G id u) (x u) := by rfl

theorem state_succ (id : V → ℕ) (x : V → I) (r : ℕ) (u : V) :
    P.state G id x (r + 1) u =
      P.recv r (P.state G id x r u) (P.inbox G id r (P.state G id x r) u) := by rfl

@[simp] theorem run_eq (id : V → ℕ) (x : V → I) (r : ℕ) (u : V) :
    P.run G id x r u = P.output (P.state G id x r u) := by rfl

@[simp] theorem totalMessages_zero (id : V → ℕ) (x : V → I) :
    P.totalMessages G id x 0 = 0 := by rfl

theorem totalMessages_succ (id : V → ℕ) (x : V → I) (T : ℕ) :
    P.totalMessages G id x (T + 1) =
      P.totalMessages G id x T + P.roundMessages G id x T := by
  simp only [totalMessages, Finset.sum_range_succ]

theorem totalMessages_add (id : V → ℕ) (x : V → I) (T₁ T₂ : ℕ) :
    P.totalMessages G id x (T₁ + T₂) =
      P.totalMessages G id x T₁ +
        ∑ k ∈ Finset.range T₂, P.roundMessages G id x (T₁ + k) := by
  simp only [totalMessages, Finset.sum_range_add]

/-- Membership in `inbox` in terms of neighbors sending messages. -/
theorem mem_inbox_iff (id : V → ℕ) (r : ℕ) (st : V → S) (u : V) (k : ℕ) (m : M) :
    (k, m) ∈ P.inbox G id r st u ↔
      ∃ w, G.Adj u w ∧ id w = k ∧ P.send r (st w) (id u) = some m := by
  simp only [inbox, Multiset.mem_filterMap, Finset.mem_val, SimpleGraph.mem_neighborFinset,
    Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨w, hadj, m', hsend, rfl, rfl⟩
    exact ⟨w, hadj, rfl, hsend⟩
  · rintro ⟨w, hadj, rfl, hsend⟩
    exact ⟨w, hadj, m, hsend, rfl, rfl⟩

/-- When `id` is injective, the message received from neighbor `w` is uniquely determined. -/
theorem mem_inbox_iff_of_injective {id : V → ℕ} (hid : Function.Injective id)
    (r : ℕ) (st : V → S) (u w : V) (m : M) :
    (id w, m) ∈ P.inbox G id r st u ↔ G.Adj u w ∧ P.send r (st w) (id u) = some m := by
  rw [mem_inbox_iff]
  constructor
  · rintro ⟨w', hadj, heq, hsend⟩
    cases hid heq
    exact ⟨hadj, hsend⟩
  · rintro ⟨hadj, hsend⟩
    exact ⟨w, hadj, rfl, hsend⟩

/-- If every node sends `none` to every neighbor in round `r`, then `roundMessages = 0`. -/
theorem roundMessages_eq_zero_of_silent (id : V → ℕ) (x : V → I) (r : ℕ)
    (hsilent : ∀ u w, G.Adj u w → P.send r (P.state G id x r u) (id w) = none) :
    P.roundMessages G id x r = 0 := by
  unfold roundMessages
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw
  simp [hsilent u w hw]

/-- If `P` sends zero messages in every round `r ≥ T`, then `totalMessages` stabilizes at `T`. -/
theorem totalMessages_eq_of_silent_ge (id : V → ℕ) (x : V → I) (T : ℕ)
    (hsilent : ∀ r ≥ T, P.roundMessages G id x r = 0) {t : ℕ} (ht : T ≤ t) :
    P.totalMessages G id x t = P.totalMessages G id x T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [totalMessages_add]
  have hzero : ∑ j ∈ Finset.range k, P.roundMessages G id x (T + j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hsilent (T + j) (Nat.le_add_right T j)
  omega

/-- Every round sends at most `2 * |E(G)|` messages. -/
theorem roundMessages_le_two_mul_edges (id : V → ℕ) (x : V → I) (r : ℕ) :
    P.roundMessages G id x r ≤ 2 * G.edgeFinset.card := by
  calc
    P.roundMessages G id x r ≤ ∑ u : V, (G.neighborFinset u).card :=
      Finset.sum_le_sum fun u _ ↦ Finset.card_filter_le _ _
    _ = ∑ u : V, G.degree u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [SimpleGraph.card_neighborFinset_eq_degree]
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

/-- Count of messages sent by vertex `u` in round `r` is bounded by any superset of active
target neighbor IDs. -/
theorem card_filter_send_le_of_subset {id : V → ℕ} (hid : Function.Injective id)
    (r : ℕ) (st : V → S) (u : V) (targets : Finset ℕ)
    (hsub : ∀ w, G.Adj u w → (P.send r (st u) (id w)).isSome → id w ∈ targets) :
    ((G.neighborFinset u).filter fun w ↦ (P.send r (st u) (id w)).isSome).card ≤
      targets.card := by
  have himg : (((G.neighborFinset u).filter fun w ↦
      (P.send r (st u) (id w)).isSome).image id) ⊆ targets := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨hadj, hsome⟩
    exact hsub w ((SimpleGraph.mem_neighborFinset G u w).mp hadj) hsome
  calc
    ((G.neighborFinset u).filter fun w ↦ (P.send r (st u) (id w)).isSome).card
        = (((G.neighborFinset u).filter fun w ↦
            (P.send r (st u) (id w)).isSome).image id).card :=
          (Finset.card_image_of_injective _ hid).symm
    _ ≤ targets.card := Finset.card_le_card himg

end Exec

section Seq

variable {V I S₁ M₁ O₁ S₂ M₂ O₂ : Type*} [Fintype V]

/-- Sequential composition of `KT1Protocol`s: run `A` for `t` rounds, then run `B` on the round-`t`
outputs of `A`. -/
def seq (A : KT1Protocol I S₁ M₁ O₁) (t : ℕ) (B : KT1Protocol O₁ S₂ M₂ O₂) :
    KT1Protocol I (ℕ × Finset ℕ × S₁ × S₂) (M₁ ⊕ M₂) O₂ where
  init myId nbrs x :=
    let s₁ := A.init myId nbrs x
    (myId, nbrs, s₁, B.init myId nbrs (A.output s₁))
  send r p dst :=
    if r < t then (A.send r p.2.2.1 dst).map Sum.inl
    else (B.send (r - t) p.2.2.2 dst).map Sum.inr
  recv r p ms :=
    if r < t then
      let s₁' := A.recv r p.2.2.1
        (ms.filterMap fun km ↦ km.2.getLeft?.map (km.1, ·))
      (p.1, p.2.1, s₁', B.init p.1 p.2.1 (A.output s₁'))
    else
      let s₂' := B.recv (r - t) p.2.2.2
        (ms.filterMap fun km ↦ km.2.getRight?.map (km.1, ·))
      (p.1, p.2.1, p.2.2.1, s₂')
  output p := B.output p.2.2.2

theorem seq_init (A : KT1Protocol I S₁ M₁ O₁) (t : ℕ) (B : KT1Protocol O₁ S₂ M₂ O₂)
    (myId : ℕ) (nbrs : Finset ℕ) (x : I) :
    (A.seq t B).init myId nbrs x =
      (myId, nbrs, A.init myId nbrs x, B.init myId nbrs (A.output (A.init myId nbrs x))) := by rfl

theorem seq_send (A : KT1Protocol I S₁ M₁ O₁) (t : ℕ) (B : KT1Protocol O₁ S₂ M₂ O₂)
    (r : ℕ) (p : ℕ × Finset ℕ × S₁ × S₂) (dst : ℕ) :
    (A.seq t B).send r p dst =
      if r < t then (A.send r p.2.2.1 dst).map Sum.inl
      else (B.send (r - t) p.2.2.2 dst).map Sum.inr := by rfl

theorem seq_recv (A : KT1Protocol I S₁ M₁ O₁) (t : ℕ) (B : KT1Protocol O₁ S₂ M₂ O₂)
    (r : ℕ) (p : ℕ × Finset ℕ × S₁ × S₂) (ms : Multiset (ℕ × (M₁ ⊕ M₂))) :
    (A.seq t B).recv r p ms =
      if r < t then
        let s₁' := A.recv r p.2.2.1
          (ms.filterMap fun km ↦ km.2.getLeft?.map (km.1, ·))
        (p.1, p.2.1, s₁', B.init p.1 p.2.1 (A.output s₁'))
      else
        let s₂' := B.recv (r - t) p.2.2.2
          (ms.filterMap fun km ↦ km.2.getRight?.map (km.1, ·))
        (p.1, p.2.1, p.2.2.1, s₂') := by rfl

theorem seq_output (A : KT1Protocol I S₁ M₁ O₁) (t : ℕ) (B : KT1Protocol O₁ S₂ M₂ O₂)
    (p : ℕ × Finset ℕ × S₁ × S₂) :
    (A.seq t B).output p = B.output p.2.2.2 := by rfl

private theorem filterMap_inl_inbox (A : KT1Protocol I S₁ M₁ O₁) (t : ℕ)
    (B : KT1Protocol O₁ S₂ M₂ O₂) (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (r : ℕ) (hr : r < t) (st₁ : V → S₁) (u : V) :
    ((A.seq t B).inbox G id r
        (fun w ↦ (id w, neighborIds G id w, st₁ w,
          B.init (id w) (neighborIds G id w) (A.output (st₁ w)))) u).filterMap
        (fun km ↦ km.2.getLeft?.map (km.1, ·)) =
      A.inbox G id r st₁ u := by
  simp only [inbox, seq, hr, ↓reduceIte, Multiset.filterMap_filterMap]
  refine multiset_filterMap_congr fun w _ ↦ ?_
  cases h : A.send r (st₁ w) (id u) <;> rfl

private theorem filterMap_inr_inbox (A : KT1Protocol I S₁ M₁ O₁) (t : ℕ)
    (B : KT1Protocol O₁ S₂ M₂ O₂) (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (r : ℕ) (hr : ¬ r < t) (st₁ : V → S₁) (st₂ : V → S₂) (u : V) :
    ((A.seq t B).inbox G id r
        (fun w ↦ (id w, neighborIds G id w, st₁ w, st₂ w)) u).filterMap
        (fun km ↦ km.2.getRight?.map (km.1, ·)) =
      B.inbox G id (r - t) st₂ u := by
  simp only [inbox, seq, hr, ↓reduceIte, Multiset.filterMap_filterMap]
  refine multiset_filterMap_congr fun w _ ↦ ?_
  cases h : B.send (r - t) (st₂ w) (id u) <;> rfl

theorem seq_state_le (A : KT1Protocol I S₁ M₁ O₁) {t : ℕ}
    (B : KT1Protocol O₁ S₂ M₂ O₂) (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (x : V → I) {k : ℕ} (hk : k ≤ t) (u : V) :
    (A.seq t B).state G id x k u =
      (id u, neighborIds G id u, A.state G id x k u,
        B.init (id u) (neighborIds G id u) (A.output (A.state G id x k u))) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    have hlt : k < t := by omega
    have hfun : (A.seq t B).state G id x k = fun w ↦
        (id w, neighborIds G id w, A.state G id x k w,
          B.init (id w) (neighborIds G id w) (A.output (A.state G id x k w))) :=
      funext fun w ↦ ih (by omega) w
    rw [state_succ, hfun]
    change (if k < t then _ else _) = _
    simp only [hlt, ↓reduceIte, filterMap_inl_inbox A t B G id k hlt, ← state_succ]

theorem seq_state_add (A : KT1Protocol I S₁ M₁ O₁) (t : ℕ)
    (B : KT1Protocol O₁ S₂ M₂ O₂) (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (x : V → I) (r : ℕ) (u : V) :
    (A.seq t B).state G id x (t + r) u =
      (id u, neighborIds G id u, A.state G id x t u,
        B.state G id (A.run G id x t) r u) := by
  induction r generalizing u with
  | zero =>
    rw [Nat.add_zero, seq_state_le A B G id x le_rfl u]
    rfl
  | succ r ih =>
    have hlt : ¬ t + r < t := by omega
    have hfun : (A.seq t B).state G id x (t + r) = fun w ↦
        (id w, neighborIds G id w, A.state G id x t w,
          B.state G id (A.run G id x t) r w) :=
      funext fun w ↦ ih w
    rw [← Nat.add_assoc, state_succ, hfun]
    change (if t + r < t then _ else _) = _
    simp only [hlt, ↓reduceIte, filterMap_inr_inbox A t B G id (t + r) hlt,
      Nat.add_sub_cancel_left, ← state_succ]

/-- Running `A.seq t B` for `t + r` rounds produces the same output as running `B` for `r` rounds
on the round-`t` outputs of `A`. -/
theorem seq_run (A : KT1Protocol I S₁ M₁ O₁) (t : ℕ)
    (B : KT1Protocol O₁ S₂ M₂ O₂) (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (x : V → I) (r : ℕ) (u : V) :
    (A.seq t B).run G id x (t + r) u = B.run G id (A.run G id x t) r u := by
  rw [run_eq, seq_state_add]
  rfl

/-- Round messages of `A.seq t B` during the first `t` rounds equal those of `A`. -/
theorem seq_roundMessages_lt (A : KT1Protocol I S₁ M₁ O₁) (t : ℕ)
    (B : KT1Protocol O₁ S₂ M₂ O₂) (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (x : V → I) {r : ℕ} (hr : r < t) :
    (A.seq t B).roundMessages G id x r = A.roundMessages G id x r := by
  unfold roundMessages
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  ext w
  rw [Finset.mem_filter, Finset.mem_filter, seq_state_le A B G id x (Nat.le_of_lt hr) u]
  simp only [seq, hr, ↓reduceIte, Option.isSome_map]

/-- Round messages of `A.seq t B` after `t` rounds equal those of `B`. -/
theorem seq_roundMessages_add (A : KT1Protocol I S₁ M₁ O₁) (t : ℕ)
    (B : KT1Protocol O₁ S₂ M₂ O₂) (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (x : V → I) (r : ℕ) :
    (A.seq t B).roundMessages G id x (t + r) =
      B.roundMessages G id (A.run G id x t) r := by
  have hlt : ¬ t + r < t := by omega
  unfold roundMessages
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  ext w
  rw [Finset.mem_filter, Finset.mem_filter, seq_state_add A t B G id x r u]
  simp only [seq, hlt, ↓reduceIte, Nat.add_sub_cancel_left, Option.isSome_map]

/-- Total messages of `A.seq t B` over `t + r` rounds is the sum of messages of `A` over `t` rounds
and `B` over `r` rounds. -/
theorem seq_totalMessages (A : KT1Protocol I S₁ M₁ O₁) (t : ℕ)
    (B : KT1Protocol O₁ S₂ M₂ O₂) (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (x : V → I) (r : ℕ) :
    (A.seq t B).totalMessages G id x (t + r) =
      A.totalMessages G id x t + B.totalMessages G id (A.run G id x t) r := by
  rw [totalMessages_add]
  congr 1
  · exact Finset.sum_congr rfl fun j hj ↦
      seq_roundMessages_lt A t B G id x (Finset.mem_range.mp hj)
  · exact Finset.sum_congr rfl fun j _ ↦ seq_roundMessages_add A t B G id x j

end Seq

end KT1Protocol

/-! ### Synchronous Bidirectional Gossip Model and `KT1` LOCAL Simulation -/

/-- A deterministic synchronous bidirectional gossip protocol in `KT1` (`main.tex:427-429`).

In each round `r`, each node `u` may activate at most one incident link `activate r s : Option ℕ`
(naming a neighbor's ID). An edge `{u, v}` is active in round `r` if either `u` activates `id v`
or `v` activates `id u`; both endpoints then exchange their round-`r` gossip messages
`payload r s : M` bidirectionally. -/
structure GossipProtocol (I S M O : Type*) where
  /-- Initial local state from own ID, neighbor IDs, and local input. -/
  init : ℕ → Finset ℕ → I → S
  /-- Optional single neighbor ID to activate in round `r`. -/
  activate : ℕ → S → Option ℕ
  /-- Bidirectional gossip message offered in round `r` along every activated incident link. -/
  payload : ℕ → S → M
  /-- State update after round `r` from own state and received `(neighborId, msg)` pairs across
  all activated incident links. -/
  recv : ℕ → S → Multiset (ℕ × M) → S
  /-- Output extracted from a node's state. -/
  output : S → O

namespace GossipProtocol

section Exec

variable {V I S M O : Type*} [Fintype V]
  (P : GossipProtocol I S M O) (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Whether edge `{u, w}` is activated by either endpoint in round `r`. -/
def isActiveLink (id : V → ℕ) (r : ℕ) (st : V → S) (u w : V) : Bool :=
  decide (P.activate r (st u) = some (id w) ∨ P.activate r (st w) = some (id u))

omit [Fintype V] in
/-- Characterization of `GossipProtocol.isActiveLink`. -/
theorem isActiveLink_eq_true (id : V → ℕ) (r : ℕ) (st : V → S) (u w : V) :
    P.isActiveLink id r st u w = true ↔
      P.activate r (st u) = some (id w) ∨ P.activate r (st w) = some (id u) := by
  simp only [isActiveLink, decide_eq_true_eq]

/-- Incoming `(neighborId, payload)` pairs received by `u` in gossip round `r`. -/
def inbox (id : V → ℕ) (r : ℕ) (st : V → S) (u : V) : Multiset (ℕ × M) :=
  ((G.neighborFinset u).filter fun w ↦ P.isActiveLink id r st u w).val.map fun w ↦
    (id w, P.payload r (st w))

/-- Equation lemma for `GossipProtocol.inbox`. -/
theorem inbox_eq (id : V → ℕ) (r : ℕ) (st : V → S) (u : V) :
    P.inbox G id r st u =
      ((G.neighborFinset u).filter fun w ↦ P.isActiveLink id r st u w).val.map fun w ↦
        (id w, P.payload r (st w)) := by rfl

/-- State of vertex `u` after `r` synchronous gossip rounds. -/
def state (id : V → ℕ) (x : V → I) : ℕ → V → S
  | 0, u => P.init (id u) (KT1Protocol.neighborIds G id u) (x u)
  | r + 1, u => P.recv r (state id x r u) (P.inbox G id r (state id x r) u)

/-- Output of vertex `u` after `r` synchronous gossip rounds. -/
def run (id : V → ℕ) (x : V → I) (r : ℕ) (u : V) : O :=
  P.output (P.state G id x r u)

@[simp] theorem run_eq (id : V → ℕ) (x : V → I) (r : ℕ) (u : V) :
    P.run G id x r u = P.output (P.state G id x r u) := by rfl

@[simp] theorem state_zero (id : V → ℕ) (x : V → I) (u : V) :
    P.state G id x 0 u = P.init (id u) (KT1Protocol.neighborIds G id u) (x u) := by rfl

theorem state_succ (id : V → ℕ) (x : V → I) (r : ℕ) (u : V) :
    P.state G id x (r + 1) u =
      P.recv r (P.state G id x r u) (P.inbox G id r (P.state G id x r) u) := by rfl

/-- Exact 2-round-per-gossip-round simulation of a bidirectional `GossipProtocol` in `KT1` LOCAL:
- Even round `2 r`: each node `u` sends `inl (payload r s)` to `activate r s` (at most 1 message).
- Odd round `2 r + 1`: each node `u` replies `inr (payload r s)` to every neighbor that activated
  `u` in round `2 r` (and was not already contacted by `u`), then updates its gossip state using
  all exchanges from rounds `2 r` and `2 r + 1`. -/
def toKT1Protocol :
    KT1Protocol I (S × Multiset (ℕ × M)) (M ⊕ M) O where
  init myId nbrs x := (P.init myId nbrs x, 0)
  send k p dst :=
    if k % 2 = 0 then
      if P.activate (k / 2) p.1 = some dst then some (Sum.inl (P.payload (k / 2) p.1)) else none
    else
      if dst ∈ p.2.map Prod.fst ∧ P.activate (k / 2) p.1 ≠ some dst then
        some (Sum.inr (P.payload (k / 2) p.1))
      else none
  recv k p ms :=
    if k % 2 = 0 then
      (p.1, ms.filterMap fun km ↦ km.2.getLeft?.map (km.1, ·))
    else
      let replies := ms.filterMap fun km ↦ km.2.getRight?.map (km.1, ·)
      (P.recv (k / 2) p.1 (p.2 + replies), 0)
  output p := P.output p.1

private theorem toKT1Protocol_even_inbox (id : V → ℕ) (r : ℕ) (st : V → S) (u : V) :
    (P.toKT1Protocol.inbox G id (2 * r) (fun w ↦ (st w, 0)) u).filterMap
        (fun km ↦ km.2.getLeft?.map (km.1, ·)) =
      ((G.neighborFinset u).filter fun w ↦ decide (P.activate r (st w) = some (id u))).val.map
        fun w ↦ (id w, P.payload r (st w)) := by
  have heven : (2 * r) % 2 = 0 := Nat.mul_mod_right 2 r
  have hdiv : (2 * r) / 2 = r := Nat.mul_div_right r two_pos
  simp only [KT1Protocol.inbox, toKT1Protocol, heven, ↓reduceIte, hdiv,
    Multiset.filterMap_filterMap, Finset.filter_val]
  rw [← Multiset.filterMap_eq_map, Multiset.filterMap_filter]
  refine multiset_filterMap_congr fun w _ ↦ ?_
  by_cases h : P.activate r (st w) = some (id u) <;> simp [h]

private theorem toKT1Protocol_odd_inbox {id : V → ℕ} (hid : Function.Injective id)
    (r : ℕ) (st : V → S) (u : V) :
    let buf : V → Multiset (ℕ × M) := fun v ↦
      ((G.neighborFinset v).filter fun w ↦ decide (P.activate r (st w) = some (id v))).val.map
        fun w ↦ (id w, P.payload r (st w))
    (P.toKT1Protocol.inbox G id (2 * r + 1) (fun w ↦ (st w, buf w)) u).filterMap
        (fun km ↦ km.2.getRight?.map (km.1, ·)) =
      ((G.neighborFinset u).filter fun w ↦
          decide (P.activate r (st u) = some (id w) ∧ P.activate r (st w) ≠ some (id u))).val.map
        fun w ↦ (id w, P.payload r (st w)) := by
  intro buf
  have hodd : ¬ (2 * r + 1) % 2 = 0 := by omega
  have hdiv : (2 * r + 1) / 2 = r := by omega
  simp only [KT1Protocol.inbox, toKT1Protocol, hodd, ↓reduceIte, hdiv,
    Multiset.filterMap_filterMap, Finset.filter_val]
  conv_rhs => rw [← Multiset.filterMap_eq_map, Multiset.filterMap_filter]
  refine multiset_filterMap_congr fun w hw ↦ ?_
  have hadj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_val.mp hw)
  have hmem : id u ∈ (buf w).map Prod.fst ↔ P.activate r (st u) = some (id w) := by
    simp only [buf, Multiset.mem_map, Finset.mem_val, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨k, m⟩, ⟨z, ⟨_, hact⟩, hpair⟩, rfl⟩
      simp only [Prod.mk.injEq] at hpair
      cases hid hpair.1
      exact hact
    · intro hact
      exact ⟨(id u, P.payload r (st u)), ⟨u, ⟨hadj.symm, hact⟩, rfl⟩, rfl⟩
  by_cases h1 : P.activate r (st u) = some (id w) <;>
    by_cases h2 : P.activate r (st w) = some (id u) <;>
    simp [hmem, h1, h2]

private theorem multiset_filter_or_disjoint {α : Type*} (s : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] :
    (s.filter p).val + (s.filter fun x ↦ q x ∧ ¬ p x).val =
      (s.filter fun x ↦ q x ∨ p x).val := by
  classical
  ext a
  simp only [Multiset.count_add, Finset.filter_val, Multiset.count_filter]
  by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq]

/-- After `2 * r` rounds of `P.toKT1Protocol`, every vertex holds the exact round-`r` state of
gossip protocol `P`. -/
theorem toKT1Protocol_state {id : V → ℕ} (hid : Function.Injective id)
    (x : V → I) (r : ℕ) (u : V) :
    P.toKT1Protocol.state G id x (2 * r) u = (P.state G id x r u, 0) := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    have heven : (2 * r) % 2 = 0 := Nat.mul_mod_right 2 r
    have hodd : ¬ (2 * r + 1) % 2 = 0 := by omega
    have hdiv_odd : (2 * r + 1) / 2 = r := by omega
    have hst_even : P.toKT1Protocol.state G id x (2 * r) =
        fun w ↦ (P.state G id x r w, 0) := funext ih
    have hmid : ∀ v, P.toKT1Protocol.state G id x (2 * r + 1) v =
        (P.state G id x r v,
          ((G.neighborFinset v).filter fun w ↦
            decide (P.activate r (P.state G id x r w) = some (id v))).val.map
            fun w ↦ (id w, P.payload r (P.state G id x r w))) := by
      intro v
      rw [KT1Protocol.state_succ, hst_even]
      change (if (2 * r) % 2 = 0 then _ else _) = _
      simp only [heven, ↓reduceIte, toKT1Protocol_even_inbox]
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, KT1Protocol.state_succ, funext hmid]
    change (if (2 * r + 1) % 2 = 0 then _ else _) = _
    simp only [hodd, ↓reduceIte, hdiv_odd, toKT1Protocol_odd_inbox P G hid]
    rw [state_succ]
    congr 2
    rw [← Multiset.map_add]
    have hcomb := multiset_filter_or_disjoint (G.neighborFinset u)
      (fun w ↦ P.activate r (P.state G id x r w) = some (id u))
      (fun w ↦ P.activate r (P.state G id x r u) = some (id w))
    simpa only [inbox, isActiveLink, decide_eq_true_eq] using
      congrArg (Multiset.map fun w ↦ (id w, P.payload r (P.state G id x r w))) hcomb

/-- After `2 * r` rounds, `P.toKT1Protocol` produces the exact same output as `P` after `r` gossip
rounds. -/
theorem toKT1Protocol_run {id : V → ℕ} (hid : Function.Injective id)
    (x : V → I) (r : ℕ) (u : V) :
    P.toKT1Protocol.run G id x (2 * r) u = P.run G id x r u := by
  rw [KT1Protocol.run_eq, toKT1Protocol_state P G hid]
  rfl

/-- Each gossip round `r` simulated in `KT1` LOCAL costs at most `|V|` messages in its even round
and at most `|V|` messages in its odd round, hence at most `2 * |V| * T` messages over `T` gossip
rounds. -/
theorem toKT1Protocol_totalMessages_le {id : V → ℕ} (hid : Function.Injective id)
    (x : V → I) (T : ℕ) :
    P.toKT1Protocol.totalMessages G id x (2 * T) ≤ 2 * Fintype.card V * T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [show 2 * (T + 1) = 2 * T + 1 + 1 by omega,
      KT1Protocol.totalMessages_succ, KT1Protocol.totalMessages_succ]
    have heven_msg : P.toKT1Protocol.roundMessages G id x (2 * T) ≤ Fintype.card V := by
      have heven : (2 * T) % 2 = 0 := Nat.mul_mod_right 2 T
      have hdiv : (2 * T) / 2 = T := Nat.mul_div_right T two_pos
      unfold KT1Protocol.roundMessages
      calc
        ∑ u : V, ((G.neighborFinset u).filter fun w ↦
            (P.toKT1Protocol.send (2 * T) (P.toKT1Protocol.state G id x (2 * T) u)
              (id w)).isSome).card
            ≤ ∑ _u : V, 1 := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              rw [toKT1Protocol_state P G hid]
              cases hact : P.activate T (P.state G id x T u) with
              | none =>
                have hempty : ((G.neighborFinset u).filter fun w ↦
                    (P.toKT1Protocol.send (2 * T) (P.state G id x T u, 0) (id w)).isSome) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro w _
                  simp [toKT1Protocol, heven, hdiv, hact]
                simp [hempty]
              | some k =>
                have hle := P.toKT1Protocol.card_filter_send_le_of_subset G hid (2 * T)
                  (fun v ↦ (P.state G id x T v, 0)) u {k} (fun w _ hsome ↦ by
                    simp only [toKT1Protocol, heven, ↓reduceIte, hdiv, hact] at hsome
                    by_cases heq : some k = some (id w)
                    · simp only [Finset.mem_singleton]
                      exact (Option.some.inj heq).symm
                    · simp [heq] at hsome)
                simpa using hle
        _ = Fintype.card V := by simp
    have hodd_msg : P.toKT1Protocol.roundMessages G id x (2 * T + 1) ≤ Fintype.card V := by
      have heven : (2 * T) % 2 = 0 := Nat.mul_mod_right 2 T
      have hodd : ¬ (2 * T + 1) % 2 = 0 := by omega
      have hdiv_odd : (2 * T + 1) / 2 = T := by omega
      have hst_even : P.toKT1Protocol.state G id x (2 * T) =
          fun w ↦ (P.state G id x T w, 0) := funext (toKT1Protocol_state P G hid x T)
      have hmid : ∀ v, P.toKT1Protocol.state G id x (2 * T + 1) v =
          (P.state G id x T v,
            ((G.neighborFinset v).filter fun w ↦
              decide (P.activate T (P.state G id x T w) = some (id v))).val.map
              fun w ↦ (id w, P.payload T (P.state G id x T w))) := by
        intro v
        rw [KT1Protocol.state_succ, hst_even]
        change (if (2 * T) % 2 = 0 then _ else _) = _
        simp only [heven, ↓reduceIte, toKT1Protocol_even_inbox]
      unfold KT1Protocol.roundMessages
      have hle_sum :
          ∑ u : V, ((G.neighborFinset u).filter fun w ↦
            (P.toKT1Protocol.send (2 * T + 1) (P.toKT1Protocol.state G id x (2 * T + 1) u)
              (id w)).isSome).card
          ≤ ∑ u : V, ((G.neighborFinset u).filter fun w ↦
              decide (P.activate T (P.state G id x T w) = some (id u))).card := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.card_le_card fun w hw ↦ ?_
        rcases Finset.mem_filter.mp hw with ⟨hwN, hsome⟩
        rw [hmid u] at hsome
        simp only [toKT1Protocol, hodd, ↓reduceIte, hdiv_odd, Option.isSome_ite,
          decide_eq_true_eq, Multiset.mem_map, Finset.mem_val, Finset.mem_filter,
          SimpleGraph.mem_neighborFinset] at hsome
        refine Finset.mem_filter.mpr ⟨hwN, ?_⟩
        rcases hsome.1 with ⟨⟨k, m⟩, ⟨z, ⟨_, hz⟩, hpair⟩, rfl⟩
        simp only [Prod.mk.injEq] at hpair
        cases hid hpair.1
        exact decide_eq_true hz
      have hbound :
          ∑ u : V, ((G.neighborFinset u).filter fun w ↦
            decide (P.activate T (P.state G id x T w) = some (id u))).card ≤ Fintype.card V := by
        have hstep :
            ∑ u : V, ((G.neighborFinset u).filter fun w ↦
              decide (P.activate T (P.state G id x T w) = some (id u))).card =
            ∑ w : V, ((G.neighborFinset w).filter fun u ↦
              decide (P.activate T (P.state G id x T w) = some (id u))).card := by
          calc
            ∑ u : V, ((G.neighborFinset u).filter fun w ↦
                decide (P.activate T (P.state G id x T w) = some (id u))).card
                = ∑ u : V, ∑ w : V,
                    if G.Adj u w ∧ P.activate T (P.state G id x T w) = some (id u)
                    then 1 else 0 := by
                  refine Finset.sum_congr rfl fun u _ ↦ ?_
                  rw [Finset.card_filter]
                  have hfilt : G.neighborFinset u = Finset.univ.filter (fun w ↦ G.Adj u w) := by
                    ext w; simp
                  rw [hfilt, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun w _ ↦ ?_
                  by_cases h1 : G.Adj u w <;>
                    by_cases h2 : P.activate T (P.state G id x T w) = some (id u) <;>
                    simp [h1, h2]
            _ = ∑ w : V, ∑ u : V,
                  if G.Adj w u ∧ P.activate T (P.state G id x T w) = some (id u)
                  then 1 else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
                simp [G.adj_comm]
            _ = ∑ w : V, ((G.neighborFinset w).filter fun u ↦
                  decide (P.activate T (P.state G id x T w) = some (id u))).card := by
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                rw [Finset.card_filter]
                have hfilt : G.neighborFinset w = Finset.univ.filter (fun u ↦ G.Adj w u) := by
                  ext u; simp
                rw [hfilt, Finset.sum_filter]
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                by_cases h1 : G.Adj w u <;>
                  by_cases h2 : P.activate T (P.state G id x T w) = some (id u) <;>
                  simp [h1, h2]
        rw [hstep]
        calc
          ∑ w : V, ((G.neighborFinset w).filter fun u ↦
              decide (P.activate T (P.state G id x T w) = some (id u))).card
              ≤ ∑ _w : V, 1 := by
                refine Finset.sum_le_sum fun w _ ↦ ?_
                cases hact : P.activate T (P.state G id x T w) with
                | none => simp
                | some k =>
                  have himg : (((G.neighborFinset w).filter fun u ↦
                      decide (some k = some (id u))).image id) ⊆ {k} := by
                    intro y hy
                    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
                    rcases Finset.mem_filter.mp hu with ⟨_, heq⟩
                    simp only [decide_eq_true_eq, Option.some.injEq] at heq
                    simp [heq]
                  calc
                    ((G.neighborFinset w).filter fun u ↦
                        decide (some k = some (id u))).card
                        = (((G.neighborFinset w).filter fun u ↦
                            decide (some k = some (id u))).image id).card :=
                          (Finset.card_image_of_injective _ hid).symm
                    _ ≤ ({k} : Finset ℕ).card := Finset.card_le_card himg
                    _ = 1 := Finset.card_singleton k
          _ = Fintype.card V := by simp
      exact hle_sum.trans hbound
    calc
      P.toKT1Protocol.totalMessages G id x (2 * T) +
          P.toKT1Protocol.roundMessages G id x (2 * T) +
          P.toKT1Protocol.roundMessages G id x (2 * T + 1)
          ≤ 2 * Fintype.card V * T + Fintype.card V + Fintype.card V := by omega
      _ = 2 * Fintype.card V * (T + 1) := by ring

end Exec

end GossipProtocol

/-! ### Output Graphs and BFS Tree Characterization -/

section OutputGraphs

variable {V : Type*}

/-- Undirected subgraph induced by distributed parent-ID pointers `parent : V → Option ℕ` under
identifier map `id : V → ℕ`. -/
def parentGraph (id : V → ℕ) (parent : V → Option ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (parent u = some (id v) ∨ parent v = some (id u))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma parentGraph_adj_iff (id : V → ℕ) (parent : V → Option ℕ) (u v : V) :
    (parentGraph id parent).Adj u v ↔
      u ≠ v ∧ (parent u = some (id v) ∨ parent v = some (id u)) := Iff.rfl

/-- Undirected subgraph induced by distributed incident-edge-ID lists `edges : V → Finset ℕ`. -/
def edgeOutputGraph (id : V → ℕ) (edges : V → Finset ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ id v ∈ edges u ∧ id u ∈ edges v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma edgeOutputGraph_adj_iff (id : V → ℕ) (edges : V → Finset ℕ) (u v : V) :
    (edgeOutputGraph id edges).Adj u v ↔ u ≠ v ∧ id v ∈ edges u ∧ id u ∈ edges v := Iff.rfl

/-- A distributed parent-ID assignment `parent : V → Option ℕ` defines a valid BFS spanning tree
`SimpleGraph.IsBFSTree G (parentGraph id parent) root` whenever:
1. `parent root = none`,
2. every `u ≠ root` has `parent u = some (id p)` for a `G`-neighbor `p` with
   `G.dist root u = G.dist root p + 1`, and
3. `G` is connected. -/
theorem isBFSTree_parentGraph_of_levels {G : SimpleGraph V} {id : V → ℕ}
    (hid : Function.Injective id) {parent : V → Option ℕ} {root : V}
    (hconn : G.Connected) (hroot : parent root = none)
    (hparent : ∀ u, u ≠ root →
      ∃ p, parent u = some (id p) ∧ G.Adj p u ∧ G.dist root u = G.dist root p + 1) :
    SimpleGraph.IsBFSTree G (parentGraph id parent) root := by
  classical
  set T := parentGraph id parent
  have hle : T ≤ G := by
    intro u v huv
    rcases huv with ⟨_, h | h⟩
    · have hu : u ≠ root := by
        intro heq; subst heq; rw [hroot] at h; cases h
      obtain ⟨p, hp, hadj, _⟩ := hparent u hu
      rw [hp] at h
      cases hid (Option.some.inj h)
      exact hadj.symm
    · have hv : v ≠ root := by
        intro heq; subst heq; rw [hroot] at h; cases h
      obtain ⟨p, hp, hadj, _⟩ := hparent v hv
      rw [hp] at h
      cases hid (Option.some.inj h)
      exact hadj
  have hwalk : ∀ d : ℕ, ∀ u : V, G.dist root u = d →
      ∃ w : T.Walk root u, w.length = d := by
    intro d
    induction d with
    | zero =>
      intro u hu
      have heq : root = u := (hconn.dist_eq_zero_iff).mp hu
      subst heq
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ d ih =>
      intro u hu
      have hne : u ≠ root := by
        rintro rfl
        simp at hu
      obtain ⟨p, hp, hadj, hdist⟩ := hparent u hne
      have hp_dist : G.dist root p = d := by omega
      obtain ⟨w, hw⟩ := ih p hp_dist
      have hTadj : T.Adj p u := ⟨hadj.ne, Or.inr hp⟩
      exact ⟨w.concat hTadj, by simp [hw]⟩
  have hreach : ∀ u, T.Reachable root u := fun u ↦ by
    obtain ⟨w, _⟩ := hwalk (G.dist root u) u rfl
    exact ⟨w⟩
  have : Nonempty V := hconn.nonempty
  have hTconn : T.Connected := SimpleGraph.Connected.mk fun u v ↦
    (hreach u).symm.trans (hreach v)
  have hdist_eq : ∀ u, T.dist root u = G.dist root u := by
    intro u
    apply le_antisymm
    · obtain ⟨w, hw⟩ := hwalk (G.dist root u) u rfl
      exact hw ▸ T.dist_le w
    · exact (hreach u).dist_anti hle
  have hacyc : T.IsAcyclic := by
    intro v c hc
    have hsup_ne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image c.support.toFinset (G.dist root) hsup_ne
    have hunique_lower : ∀ x y₁ y₂ : V, T.Adj x y₁ → T.Adj x y₂ →
        G.dist root y₁ < G.dist root x → G.dist root y₂ < G.dist root x → y₁ = y₂ := by
      intro x y₁ y₂ h1 h2 hd1 hd2
      have hpar_eq : ∀ y, T.Adj x y → G.dist root y < G.dist root x → parent x = some (id y) := by
        intro y hxy hdy
        rcases hxy with ⟨_, hpx | hpy⟩
        · exact hpx
        · have hyne : y ≠ root := by
            intro h; subst h; rw [hroot] at hpy; cases hpy
          obtain ⟨p, hp, _, hdp⟩ := hparent y hyne
          rw [hp] at hpy
          cases hid (Option.some.inj hpy)
          omega
      have e1 := hpar_eq y₁ h1 hd1
      have e2 := hpar_eq y₂ h2 hd2
      rw [e1] at e2
      exact hid (Option.some.inj e2)
    have hstep_ne : ∀ x y, T.Adj x y → G.dist root x ≠ G.dist root y := by
      intro x y hxy
      rcases hxy with ⟨_, hpx | hpy⟩
      · have hxne : x ≠ root := by
          intro h; subst h; rw [hroot] at hpx; cases hpx
        obtain ⟨p, hp, _, hdp⟩ := hparent x hxne
        rw [hp] at hpx
        cases hid (Option.some.inj hpx)
        omega
      · have hyne : y ≠ root := by
          intro h; subst h; rw [hroot] at hpy; cases hpy
        obtain ⟨p, hp, _, hdp⟩ := hparent y hyne
        rw [hp] at hpy
        cases hid (Option.some.inj hpy)
        omega
    have hm_sup : m ∈ c.support := List.mem_toFinset.mp hm_mem
    let c' := c.rotate m hm_sup
    have hc' : c'.IsCycle := hc.rotate hm_sup
    have hc'_sup : ∀ x ∈ c'.support, G.dist root x ≤ G.dist root m := by
      intro x hx
      have hhead : c'.support = m :: c'.support.tail := by cases c' <;> rfl
      rw [hhead] at hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact le_rfl
      · have hx' : x ∈ c.support :=
          List.mem_of_mem_tail ((c.support_rotate m hm_sup).mem_iff.mp htail)
        exact hm_max x (List.mem_toFinset.mpr hx')
    have hlen : 3 ≤ c'.length := hc'.three_le_length
    cases hcw : c' with
    | nil => simp [hcw] at hlen
    | cons hadj1 tail =>
      rename_i y₁
      have htail_nil : ¬ tail.Nil := by
        intro hnil
        rw [hcw] at hlen
        have := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil
        simp at hlen
        omega
      have hadj2 : T.Adj tail.penultimate m := tail.adj_penultimate htail_nil
      have hconcat : tail.dropLast.concat hadj2 = tail := tail.concat_dropLast hadj2
      have hy1_mem : y₁ ∈ c'.support := by
        rw [hcw]
        simp
      have hy2_mem : tail.penultimate ∈ c'.support := by
        rw [hcw, ← hconcat]
        simp
      have hd1 : G.dist root y₁ < G.dist root m :=
        lt_of_le_of_ne (hc'_sup y₁ hy1_mem) (hstep_ne m y₁ hadj1).symm
      have hd2 : G.dist root tail.penultimate < G.dist root m :=
        lt_of_le_of_ne (hc'_sup _ hy2_mem) (hstep_ne m _ hadj2.symm).symm
      have heq_y : y₁ = tail.penultimate :=
        hunique_lower m y₁ tail.penultimate hadj1 hadj2.symm hd1 hd2
      have hne_edges : s(m, y₁) ≠ s(tail.penultimate, m) := by
        have hnd := hc'.edges_nodup
        rw [hcw, SimpleGraph.Walk.edges_cons] at hnd
        have hmem_last : s(tail.penultimate, m) ∈ tail.edges := by
          rw [← hconcat, SimpleGraph.Walk.edges_concat]
          simp
        exact fun heq ↦ (List.nodup_cons.mp hnd).1 (heq ▸ hmem_last)
      apply hne_edges
      exact (congrArg (fun z ↦ s(m, z)) heq_y).trans Sym2.eq_swap
  exact ⟨⟨hTconn, hacyc⟩, hle, hdist_eq⟩

end OutputGraphs

/-! ### Cluster Trees and Sparse Neighborhood Covers (`def:cover`, `main.tex:358-366`) -/

section ClusterTreeBasic

variable {V : Type*}

/-- A rooted cluster tree inside a simple graph `G`: a nonempty vertex cluster `verts : Finset V`
with a root `root ∈ verts`, a parent pointer `parent : V → Option V` defining a spanning tree on
`verts` inside `G`, and a depth bound `depth`. -/
@[ext]
structure ClusterTree (G : SimpleGraph V) where
  /-- Vertices belonging to the cluster. -/
  verts : Finset V
  /-- Root vertex of the cluster tree. -/
  root : V
  /-- Parent pointer (`none` for `root` and vertices outside `verts`). -/
  parent : V → Option V
  /-- Depth of each cluster vertex from `root` in the cluster tree. -/
  level : V → ℕ
  /-- Upper bound on the depth of the cluster tree. -/
  depth : ℕ
  /-- The root lies in the cluster. -/
  root_mem : root ∈ verts
  /-- The root has no parent. -/
  parent_root : parent root = none
  /-- The root has level `0`. -/
  level_root : level root = 0
  /-- Vertices outside the cluster have no parent. -/
  parent_of_notMem : ∀ v, v ∉ verts → parent v = none
  /-- Every non-root cluster vertex has a parent in the cluster adjacent in `G` at level - 1. -/
  parent_spec : ∀ v ∈ verts, v ≠ root →
    ∃ p ∈ verts, parent v = some p ∧ G.Adj p v ∧ level v = level p + 1
  /-- Every cluster vertex has level at most `depth`. -/
  level_le_depth : ∀ v ∈ verts, level v ≤ depth

namespace ClusterTree

section General

variable {G : SimpleGraph V}

/-- The children of vertex `u` in cluster tree `τ`. -/
def children [DecidableEq V] (τ : ClusterTree G) (u : V) : Finset V :=
  τ.verts.filter fun v ↦ τ.parent v = some u

lemma mem_children_iff [DecidableEq V] (τ : ClusterTree G) (u v : V) :
    v ∈ τ.children u ↔ v ∈ τ.verts ∧ τ.parent v = some u := by
  simp only [children, Finset.mem_filter]

/-- Every child of `u` in `τ` is adjacent to `u` in `G` and has `level = level u + 1`. -/
lemma child_adj_and_level [DecidableEq V] (τ : ClusterTree G) {u v : V} (hv : v ∈ τ.children u) :
    G.Adj u v ∧ τ.level v = τ.level u + 1 := by
  rw [mem_children_iff] at hv
  have hvne : v ≠ τ.root := by
    intro h; subst h; rw [τ.parent_root] at hv; cases hv.2
  obtain ⟨p, _, hp, hadj, hlev⟩ := τ.parent_spec v hv.1 hvne
  rw [hp] at hv
  cases Option.some.inj hv.2
  exact ⟨hadj, hlev⟩

/-- Every vertex in `τ.verts` is reachable from `τ.root` in `G` by a walk of length `τ.level v`. -/
lemma exists_walk_to_root (τ : ClusterTree G) {v : V} (hv : v ∈ τ.verts) :
    ∃ w : G.Walk τ.root v, w.length = τ.level v := by
  suffices ∀ k, ∀ x ∈ τ.verts, τ.level x = k → ∃ w : G.Walk τ.root x, w.length = k from
    this (τ.level v) v hv rfl
  intro k
  induction k with
  | zero =>
    intro x hx hlev
    by_cases hxr : x = τ.root
    · subst hxr; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · obtain ⟨p, _, _, _, hp⟩ := τ.parent_spec x hx hxr
      omega
  | succ k ih =>
    intro x hx hlev
    have hxr : x ≠ τ.root := by
      rintro rfl; rw [τ.level_root] at hlev; omega
    obtain ⟨p, hp_mem, _, hadj, hplev⟩ := τ.parent_spec x hx hxr
    obtain ⟨w, hw⟩ := ih p hp_mem (by omega)
    exact ⟨w.concat hadj, by simp [hw]⟩

/-- Any two vertices in `τ.verts` have `G`-distance at most `2 * τ.depth`. -/
lemma dist_le_two_mul_depth (τ : ClusterTree G) {u v : V} (hu : u ∈ τ.verts) (hv : v ∈ τ.verts) :
    G.dist u v ≤ 2 * τ.depth := by
  obtain ⟨wu, hwu⟩ := τ.exists_walk_to_root hu
  obtain ⟨wv, hwv⟩ := τ.exists_walk_to_root hv
  have hle : G.dist u v ≤ (wu.reverse.append wv).length := G.dist_le _
  have hu_le := τ.level_le_depth u hu
  have hv_le := τ.level_le_depth v hv
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hwu, hwv] at hle
  omega

/-- The set of children across all vertices of `τ` is disjoint and sums to `|τ.verts| - 1`. -/
lemma sum_card_children [DecidableEq V] (τ : ClusterTree G) :
    ∑ u ∈ τ.verts, (τ.children u).card = τ.verts.card - 1 := by
  have hdisj : (τ.verts : Set V).PairwiseDisjoint τ.children := by
    intro u₁ _ u₂ _ hne
    change Disjoint (τ.children u₁) (τ.children u₂)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [mem_children_iff] at hv1 hv2
    rw [hv1.2] at hv2
    exact hne (Option.some.inj hv2.2)
  have hunion : τ.verts.biUnion τ.children = τ.verts.erase τ.root := by
    ext v
    simp only [Finset.mem_biUnion, mem_children_iff, Finset.mem_erase]
    constructor
    · rintro ⟨u, _, hv, hpar⟩
      refine ⟨?_, hv⟩
      rintro rfl
      rw [τ.parent_root] at hpar
      cases hpar
    · rintro ⟨hne, hv⟩
      obtain ⟨p, hp_mem, hp_eq, _, _⟩ := τ.parent_spec v hv hne
      exact ⟨p, hp_mem, hv, hp_eq⟩
  rw [← Finset.card_biUnion hdisj, hunion, Finset.card_erase_of_mem τ.root_mem]

/-- The single-vertex cluster tree `{r}` of depth `0`. -/
def singleton (G : SimpleGraph V) (r : V) : ClusterTree G where
  verts := {r}
  root := r
  parent := fun _ ↦ none
  level := fun _ ↦ 0
  depth := 0
  root_mem := Finset.mem_singleton_self r
  parent_root := rfl
  level_root := rfl
  parent_of_notMem _ _ := rfl
  parent_spec _ hv hne := absurd (Finset.mem_singleton.mp hv) hne
  level_le_depth _ _ := le_rfl

@[simp] theorem singleton_verts (G : SimpleGraph V) (r : V) : (singleton G r).verts = {r} := by rfl
@[simp] theorem singleton_root (G : SimpleGraph V) (r : V) : (singleton G r).root = r := by rfl
@[simp] theorem singleton_parent (G : SimpleGraph V) (r u : V) :
    (singleton G r).parent u = none := by rfl
@[simp] theorem singleton_level (G : SimpleGraph V) (r u : V) :
    (singleton G r).level u = 0 := by rfl
@[simp] theorem singleton_depth (G : SimpleGraph V) (r : V) : (singleton G r).depth = 0 := by rfl

@[simp] lemma children_singleton [DecidableEq V] (G : SimpleGraph V) (r u : V) :
    (singleton G r).children u = ∅ := by
  ext v
  simp [mem_children_iff, singleton_parent]

end General

section Boundary

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The outer boundary `B(C)` of cluster `τ.verts`: vertices outside `τ.verts` having at least one
`G`-neighbor inside `τ.verts` (`main.tex:328`). -/
def outerBoundary (τ : ClusterTree G) : Finset V :=
  Finset.univ.filter fun w ↦ w ∉ τ.verts ∧ ∃ u ∈ τ.verts, G.Adj u w

lemma mem_outerBoundary_iff (τ : ClusterTree G) (w : V) :
    w ∈ τ.outerBoundary ↔ w ∉ τ.verts ∧ ∃ u ∈ τ.verts, G.Adj u w := by
  simp only [outerBoundary, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The lexicographically-first minimal outgoing edge parent map for outer boundary `B` of `τ`,
sending each `w ∈ τ.outerBoundary` to the unique `u ∈ τ.verts` adjacent to `w` with minimum ID
`id u` (`main.tex:329`). -/
noncomputable def lexFirstParent (τ : ClusterTree G) (id : V → ℕ) (w : V) : Option V :=
  let cands := τ.verts.filter fun u ↦ G.Adj u w
  if h : cands.Nonempty then
    some (Classical.choose (Finset.exists_min_image cands id h))
  else none

/-- Every outer boundary vertex `w` gets a minimum-ID parent `u ∈ τ.verts` adjacent to `w`. -/
lemma lexFirstParent_spec (τ : ClusterTree G) (id : V → ℕ) {w : V} (hw : w ∈ τ.outerBoundary) :
    ∃ u ∈ τ.verts, τ.lexFirstParent id w = some u ∧ G.Adj u w ∧
      ∀ u' ∈ τ.verts, G.Adj u' w → id u ≤ id u' := by
  have hne : (τ.verts.filter fun u ↦ G.Adj u w).Nonempty := by
    rcases (mem_outerBoundary_iff τ w).mp hw with ⟨_, u, hu, hadj⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hadj⟩⟩
  set u := Classical.choose (Finset.exists_min_image (τ.verts.filter fun u ↦ G.Adj u w) id hne)
  obtain ⟨hu_mem, hu_min⟩ :=
    Classical.choose_spec (Finset.exists_min_image (τ.verts.filter fun u ↦ G.Adj u w) id hne)
  rcases Finset.mem_filter.mp hu_mem with ⟨hu_v, hu_adj⟩
  refine ⟨u, hu_v, by simp [lexFirstParent, hne, u], hu_adj, fun u' hu' hadj' ↦ ?_⟩
  exact hu_min u' (Finset.mem_filter.mpr ⟨hu', hadj'⟩)

/-- The augmented cluster tree `τ.augment id` obtained by attaching each outer boundary node `w` to
its lexicographically-first neighbor in `τ.verts` (`main.tex:328-334`). -/
noncomputable def augment (τ : ClusterTree G) (id : V → ℕ) : ClusterTree G where
  verts := τ.verts ∪ τ.outerBoundary
  root := τ.root
  parent := fun v ↦
    if v ∈ τ.verts then τ.parent v
    else if v ∈ τ.outerBoundary then τ.lexFirstParent id v
    else none
  level := fun v ↦
    if v ∈ τ.verts then τ.level v
    else match τ.lexFirstParent id v with
      | some p => τ.level p + 1
      | none => 0
  depth := τ.depth + 1
  root_mem := Finset.mem_union_left _ τ.root_mem
  parent_root := by simp [τ.root_mem, τ.parent_root]
  level_root := by simp [τ.root_mem, τ.level_root]
  parent_of_notMem v hv := by
    rw [Finset.mem_union, not_or] at hv
    simp [hv.1, hv.2]
  parent_spec v hv hne := by
    rcases Finset.mem_union.mp hv with hvC | hvB
    · obtain ⟨p, hp, hpeq, hadj, hlev⟩ := τ.parent_spec v hvC hne
      exact ⟨p, Finset.mem_union_left _ hp, by simp [hvC, hpeq], hadj, by simp [hvC, hp, hlev]⟩
    · have hvNotC : v ∉ τ.verts := ((mem_outerBoundary_iff τ v).mp hvB).1
      obtain ⟨p, hp, hpeq, hadj, _⟩ := τ.lexFirstParent_spec id hvB
      refine ⟨p, Finset.mem_union_left _ hp, by simp [hvNotC, hvB, hpeq], hadj, ?_⟩
      simp [hvNotC, hp, hpeq]
  level_le_depth v hv := by
    rcases Finset.mem_union.mp hv with hvC | hvB
    · simp only [hvC, ↓reduceIte]
      exact Nat.le_succ_of_le (τ.level_le_depth v hvC)
    · have hvNotC : v ∉ τ.verts := ((mem_outerBoundary_iff τ v).mp hvB).1
      obtain ⟨p, hp, hpeq, _, _⟩ := τ.lexFirstParent_spec id hvB
      simp only [hvNotC, ↓reduceIte, hpeq]
      exact Nat.succ_le_succ (τ.level_le_depth p hp)

/-- The vertices of `τ.verts` and `τ.outerBoundary` are disjoint. -/
lemma disjoint_verts_outerBoundary (τ : ClusterTree G) :
    Disjoint τ.verts τ.outerBoundary := by
  rw [Finset.disjoint_right]
  intro w hw
  exact ((mem_outerBoundary_iff τ w).mp hw).1

@[simp] theorem augment_verts (τ : ClusterTree G) (id : V → ℕ) :
    (τ.augment id).verts = τ.verts ∪ τ.outerBoundary := by rfl

@[simp] theorem augment_root (τ : ClusterTree G) (id : V → ℕ) :
    (τ.augment id).root = τ.root := by rfl

@[simp] theorem augment_depth (τ : ClusterTree G) (id : V → ℕ) :
    (τ.augment id).depth = τ.depth + 1 := by rfl

theorem augment_parent (τ : ClusterTree G) (id : V → ℕ) (v : V) :
    (τ.augment id).parent v =
      if v ∈ τ.verts then τ.parent v
      else if v ∈ τ.outerBoundary then τ.lexFirstParent id v
      else none := by rfl

theorem augment_level (τ : ClusterTree G) (id : V → ℕ) (v : V) :
    (τ.augment id).level v =
      if v ∈ τ.verts then τ.level v
      else match τ.lexFirstParent id v with
        | some p => τ.level p + 1
        | none => 0 := by rfl

lemma card_augment_verts (τ : ClusterTree G) (id : V → ℕ) :
    (τ.augment id).verts.card = τ.verts.card + τ.outerBoundary.card :=
  Finset.card_union_of_disjoint τ.disjoint_verts_outerBoundary

omit [Fintype V] [DecidableEq V] in
/-- Equation lemma for `ClusterTree.lexFirstParent` when `id` is injective: it is uniquely
determined by the adjacency and minimum-ID conditions. -/
lemma lexFirstParent_unique (τ : ClusterTree G) {id : V → ℕ} (hid : Function.Injective id)
    {w u : V} (hu : u ∈ τ.verts) (hadj : G.Adj u w)
    (hmin : ∀ u' ∈ τ.verts, G.Adj u' w → id u ≤ id u') :
    τ.lexFirstParent id w = some u := by
  have hne : (τ.verts.filter fun x ↦ G.Adj x w).Nonempty :=
    ⟨u, Finset.mem_filter.mpr ⟨hu, hadj⟩⟩
  simp only [lexFirstParent, hne, ↓reduceDIte, Option.some.injEq]
  obtain ⟨hc_mem, hc_min⟩ :=
    Classical.choose_spec (Finset.exists_min_image (τ.verts.filter fun x ↦ G.Adj x w) id hne)
  rcases Finset.mem_filter.mp hc_mem with ⟨hc_v, hc_adj⟩
  have h1 : id (Classical.choose _) ≤ id u := hc_min u (Finset.mem_filter.mpr ⟨hu, hadj⟩)
  have h2 : id u ≤ id (Classical.choose _) := hmin _ hc_v hc_adj
  exact hid (le_antisymm h1 h2)

end Boundary

end ClusterTree

/-- **Definition `def:cover` (`main.tex:358-366`)**: A sparse `(κ, W)`-neighborhood cover of a
simple graph `G` with explicit depth bound `depthBound` and vertex-overlap bound `overlapBound`.

- *Depth property*: every cluster tree `τ` in the cover has `τ.depth ≤ depthBound` (`O(W · κ)`).
- *Sparsity property*: every vertex `v` belongs to at most `overlapBound` clusters
  (`Õ(κ · n^{1/κ})`).
- *Neighborhood property*: for every vertex `v`, some cluster `τ` in the cover contains the entire
  `W`-neighborhood `G.metricBallFinset v W`. -/
structure SparseNeighborhoodCover [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (κ W depthBound overlapBound : ℕ) where
  /-- Number of cluster trees in the cover. -/
  numClusters : ℕ
  /-- The indexed family of cluster trees forming the cover. -/
  cluster : Fin numClusters → ClusterTree G
  /-- Depth property: every tree in the cover has depth at most `depthBound`. -/
  depth_le : ∀ i, (cluster i).depth ≤ depthBound
  /-- Sparsity property: each vertex appears in at most `overlapBound` trees. -/
  overlap_le : ∀ v : V,
    (Finset.univ.filter fun i : Fin numClusters ↦ v ∈ (cluster i).verts).card ≤ overlapBound
  /-- Neighborhood property: every vertex's `W`-neighborhood is contained in some tree. -/
  covers_ball : ∀ v : V, ∃ i : Fin numClusters, G.metricBallFinset v W ⊆ (cluster i).verts

end ClusterTreeBasic

end Papers.arxiv_2411_07011
