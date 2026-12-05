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

public import Papers.arxiv_2411_07011.NeighborhoodCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# BFS-on-Cover Protocol Definition and Stages 1–2a (`sec:singularlyOptimalBFS`)

This module defines the `KT1` LOCAL protocol `bfsOnCoverProtocol d` used in **Section 3
(`main.tex:393-411`)** of Dufoulon–Pandurangan–Robinson–Scquizzato to construct a BFS tree on top
of a precomputed `(κ, 2)`-sparse neighborhood cover of depth `≤ d`, proves its passivity on
`(covOut, false)` (required for Section 3 leader-election multiplexing), and establishes the
Stage 1 (ping) and Stage 2a (wake) invariants of a single phase.

## Main definitions

- `Papers.arxiv_2411_07011.BFSOnCoverMsg`
- `Papers.arxiv_2411_07011.BFSOnCoverState`
- `Papers.arxiv_2411_07011.bfsPhaseLen`
- `Papers.arxiv_2411_07011.bfsOnCoverProtocol`
- `Papers.arxiv_2411_07011.pingedClusters`
- `Papers.arxiv_2411_07011.PhaseStartInv`

## Main results

- `Papers.arxiv_2411_07011.bfsOnCoverProtocol_isPassive`
- `Papers.arxiv_2411_07011.bfsOnCover_immut`
- `Papers.arxiv_2411_07011.bfsOnCover_stage1`
- `Papers.arxiv_2411_07011.bfsOnCover_stage2a`
-/

public section

namespace Papers.arxiv_2411_07011

open Finset

/-! ### Protocol State, Messages, and Transition Equations -/

section BFSOnCoverDef

/-- Tagged message payload exchanged during `bfsOnCoverProtocol`. -/
inductive BFSOnCoverMsg where
  /-- Upward ping along cluster tree `tag`. -/
  | ping (tag : ℕ)
  /-- Downward wake signal along cluster tree `tag`. -/
  | wake (tag : ℕ)
  /-- Upward convergecast of `(id, inBFS, nbrIds)` entries along cluster tree `tag`. -/
  | conv (tag : ℕ) (tbl : Finset (ℕ × Bool × Finset ℕ))
  /-- Downward broadcast of aggregated `(id, inBFS, nbrIds)` table along cluster tree `tag`. -/
  | bcast (tag : ℕ) (tbl : Finset (ℕ × Bool × Finset ℕ))
  /-- Frontier BFS exploration message along a minimal outgoing edge. -/
  | join
  deriving DecidableEq

/-- Local state of `bfsOnCoverProtocol`. -/
@[ext]
structure BFSOnCoverState where
  /-- Node's own identifier. -/
  myId : ℕ
  /-- Node's `KT1` neighbor identifiers. -/
  nbrIds : Finset ℕ
  /-- Cover cluster tags containing this node. -/
  myClusters : Finset ℕ
  /-- Local cluster tree view for each tag. -/
  treeView : ℕ → ClusterTreeLocal
  /-- Whether this node has joined the BFS tree. -/
  inBFS : Bool
  /-- Whether this node is on the current BFS frontier layer. -/
  isFrontier : Bool
  /-- Current BFS parent ID (`none` for root and vertices not yet in the BFS tree). -/
  bfsParent : Option ℕ
  /-- Cluster tags pinged from a child during Stage 1 of the current phase. -/
  pinged : Finset ℕ
  /-- Cluster tags for which this node already sent a Stage-1 ping to its parent. -/
  pingSent : Finset ℕ
  /-- Cluster tags awakened from a parent during Stage 2a of the current phase. -/
  awake : Finset ℕ
  /-- Cluster tags for which this node already forwarded a Stage-2a wake to its children. -/
  wakeSent : Finset ℕ
  /-- Stage-2b convergecast accumulator per cluster tag (excluding own entry). -/
  convAcc : ℕ → Finset (ℕ × Bool × Finset ℕ)
  /-- Stage-2b children already heard from per cluster tag. -/
  convHeard : ℕ → Finset ℕ
  /-- Cluster tags for which this node already sent its Stage-2b convergecast upward. -/
  convSent : Finset ℕ
  /-- Stage-2c broadcasted table received from parent per cluster tag. -/
  bcastTable : ℕ → Option (Finset (ℕ × Bool × Finset ℕ))
  /-- Cluster tags for which this node already forwarded Stage-2c broadcast downward. -/
  bcastSent : Finset ℕ

/-- Phase length `4 * d + 1` for cluster depth bound `d`. -/
def bfsPhaseLen (d : ℕ) : ℕ := 4 * d + 1

lemma bfsPhaseLen_eq (d : ℕ) : bfsPhaseLen d = 4 * d + 1 := by rfl

/-- Whether node state `st` holds a ping for cluster `t` during Stage 1. -/
def BFSOnCoverState.hasPing (st : BFSOnCoverState) (t : ℕ) : Bool :=
  decide (t ∈ st.myClusters) && (st.isFrontier || decide (t ∈ st.pinged))

lemma BFSOnCoverState.hasPing_eq (st : BFSOnCoverState) (t : ℕ) :
    st.hasPing t = (decide (t ∈ st.myClusters) && (st.isFrontier || decide (t ∈ st.pinged))) := by
  rfl

/-- Whether node state `st` is awake for cluster `t` during Stages 2a–2c. -/
def BFSOnCoverState.isAwake (st : BFSOnCoverState) (t : ℕ) : Bool :=
  decide (t ∈ st.myClusters) &&
    (((st.treeView t).isRoot && st.hasPing t) || decide (t ∈ st.awake))

lemma BFSOnCoverState.isAwake_eq (st : BFSOnCoverState) (t : ℕ) :
    st.isAwake t =
      (decide (t ∈ st.myClusters) &&
        (((st.treeView t).isRoot && st.hasPing t) || decide (t ∈ st.awake))) := by rfl

/-- Own local topology and BFS-membership entry `(myId, inBFS, nbrIds)`. -/
def BFSOnCoverState.ownEntry (st : BFSOnCoverState) : ℕ × Bool × Finset ℕ :=
  (st.myId, st.inBFS, st.nbrIds)

lemma BFSOnCoverState.ownEntry_eq (st : BFSOnCoverState) :
    st.ownEntry = (st.myId, st.inBFS, st.nbrIds) := by rfl

/-- Current convergecast table at node `st` for cluster `t`. -/
def BFSOnCoverState.currentAcc (st : BFSOnCoverState) (t : ℕ) :
    Finset (ℕ × Bool × Finset ℕ) :=
  insert st.ownEntry (st.convAcc t)

lemma BFSOnCoverState.currentAcc_eq (st : BFSOnCoverState) (t : ℕ) :
    st.currentAcc t = insert st.ownEntry (st.convAcc t) := by rfl

/-- Broadcasted table known to node `st` for cluster `t` during Stage 2c and Stage 3. -/
def BFSOnCoverState.knownTable (st : BFSOnCoverState) (t : ℕ) :
    Option (Finset (ℕ × Bool × Finset ℕ)) :=
  if t ∈ st.myClusters ∧ (st.treeView t).isRoot = true ∧ st.isAwake t = true then
    some (st.currentAcc t)
  else st.bcastTable t

lemma BFSOnCoverState.knownTable_eq (st : BFSOnCoverState) (t : ℕ) :
    st.knownTable t =
      if t ∈ st.myClusters ∧ (st.treeView t).isRoot = true ∧ st.isAwake t = true then
        some (st.currentAcc t)
      else st.bcastTable t := by rfl

/-- Union of all cluster neighborhood tables received by node `st` in the current phase. -/
def BFSOnCoverState.unionTable (st : BFSOnCoverState) : Finset (ℕ × Bool × Finset ℕ) :=
  st.myClusters.biUnion fun t ↦ (st.knownTable t).getD ∅

lemma BFSOnCoverState.unionTable_eq (st : BFSOnCoverState) :
    st.unionTable = st.myClusters.biUnion fun t ↦ (st.knownTable t).getD ∅ := by rfl

/-- Local predicate deciding whether edge `(myId, dst)` lies in the lexicographically-first minimal
outgoing edge set `O_{p+1}` based on `st.unionTable`. -/
def BFSOnCoverState.isLexMinOutgoing (st : BFSOnCoverState) (dst : ℕ) : Bool :=
  let U := st.unionTable
  st.isFrontier && decide (dst ∈ st.nbrIds) &&
    decide (∃ eW ∈ U, eW.1 = dst ∧ eW.2.1 = false ∧
      ∀ e ∈ U, e.1 ∈ eW.2.2 → e.2.1 = true → st.myId ≤ e.1)

lemma BFSOnCoverState.isLexMinOutgoing_eq (st : BFSOnCoverState) (dst : ℕ) :
    st.isLexMinOutgoing dst =
      (st.isFrontier && decide (dst ∈ st.nbrIds) &&
        decide (∃ eW ∈ st.unionTable, eW.1 = dst ∧ eW.2.1 = false ∧
          ∀ e ∈ st.unionTable, e.1 ∈ eW.2.2 → e.2.1 = true → st.myId ≤ e.1)) := by rfl

/-- Flatten a multiset of bundled neighbor messages into `(senderId, msg)` pairs. -/
def flattenBFSMsgs (ms : Multiset (ℕ × Multiset BFSOnCoverMsg)) :
    Multiset (ℕ × BFSOnCoverMsg) :=
  ms.bind fun sm ↦ sm.2.map fun m ↦ (sm.1, m)

lemma flattenBFSMsgs_zero : flattenBFSMsgs 0 = 0 := by rfl

/-- Reset per-phase working fields at the end of Stage 3. -/
def BFSOnCoverState.resetPhase (st : BFSOnCoverState) (inBFS' isFrontier' : Bool)
    (bfsParent' : Option ℕ) : BFSOnCoverState :=
  { st with
    inBFS := inBFS'
    isFrontier := isFrontier'
    bfsParent := bfsParent'
    pinged := ∅
    pingSent := ∅
    awake := ∅
    wakeSent := ∅
    convAcc := fun _ ↦ ∅
    convHeard := fun _ ↦ ∅
    convSent := ∅
    bcastTable := fun _ ↦ none
    bcastSent := ∅ }

lemma BFSOnCoverState.resetPhase_eq (st : BFSOnCoverState) (inBFS' isFrontier' : Bool)
    (bfsParent' : Option ℕ) :
    st.resetPhase inBFS' isFrontier' bfsParent' =
      { st with
        inBFS := inBFS', isFrontier := isFrontier', bfsParent := bfsParent',
        pinged := ∅, pingSent := ∅, awake := ∅, wakeSent := ∅,
        convAcc := fun _ ↦ ∅, convHeard := fun _ ↦ ∅, convSent := ∅,
        bcastTable := fun _ ↦ none, bcastSent := ∅ } := by rfl

/-- Stage-specific multiset of messages sent by `st` to neighbor `dst` in round `r`. -/
def bfsOnCoverSendMsgs (d r : ℕ) (st : BFSOnCoverState) (dst : ℕ) : Multiset BFSOnCoverMsg :=
  let s := r % bfsPhaseLen d
  if s < d then
    st.myClusters.val.filterMap fun t ↦
      if st.hasPing t = true ∧ t ∉ st.pingSent ∧ (st.treeView t).parentId = some dst then
        some (BFSOnCoverMsg.ping t)
      else none
  else if s < 2 * d then
    st.myClusters.val.filterMap fun t ↦
      if st.isAwake t = true ∧ t ∉ st.wakeSent ∧ dst ∈ (st.treeView t).childIds then
        some (BFSOnCoverMsg.wake t)
      else none
  else if s < 3 * d then
    st.myClusters.val.filterMap fun t ↦
      if st.isAwake t = true ∧ t ∉ st.convSent ∧
          (st.treeView t).childIds ⊆ st.convHeard t ∧
          (st.treeView t).parentId = some dst then
        some (BFSOnCoverMsg.conv t (st.currentAcc t))
      else none
  else if s < 4 * d then
    st.myClusters.val.filterMap fun t ↦
      match st.knownTable t with
      | some tbl =>
        if t ∉ st.bcastSent ∧ dst ∈ (st.treeView t).childIds then
          some (BFSOnCoverMsg.bcast t tbl)
        else none
      | none => none
  else
    if st.isLexMinOutgoing dst = true then {BFSOnCoverMsg.join} else 0

lemma bfsOnCoverSendMsgs_stage1 {d r : ℕ} (h : r % bfsPhaseLen d < d)
    (st : BFSOnCoverState) (dst : ℕ) :
    bfsOnCoverSendMsgs d r st dst =
      st.myClusters.val.filterMap fun t ↦
        if st.hasPing t = true ∧ t ∉ st.pingSent ∧ (st.treeView t).parentId = some dst then
          some (BFSOnCoverMsg.ping t)
        else none := by
  unfold bfsOnCoverSendMsgs
  simp only [h, ↓reduceIte]

lemma bfsOnCoverSendMsgs_stage2a {d r : ℕ} (h1 : d ≤ r % bfsPhaseLen d)
    (h2 : r % bfsPhaseLen d < 2 * d) (st : BFSOnCoverState) (dst : ℕ) :
    bfsOnCoverSendMsgs d r st dst =
      st.myClusters.val.filterMap fun t ↦
        if st.isAwake t = true ∧ t ∉ st.wakeSent ∧ dst ∈ (st.treeView t).childIds then
          some (BFSOnCoverMsg.wake t)
        else none := by
  unfold bfsOnCoverSendMsgs
  have hlt1 : ¬ r % bfsPhaseLen d < d := by omega
  simp only [hlt1, h2, ↓reduceIte]

lemma bfsOnCoverSendMsgs_stage2b {d r : ℕ} (h1 : 2 * d ≤ r % bfsPhaseLen d)
    (h2 : r % bfsPhaseLen d < 3 * d) (st : BFSOnCoverState) (dst : ℕ) :
    bfsOnCoverSendMsgs d r st dst =
      st.myClusters.val.filterMap fun t ↦
        if st.isAwake t = true ∧ t ∉ st.convSent ∧
            (st.treeView t).childIds ⊆ st.convHeard t ∧
            (st.treeView t).parentId = some dst then
          some (BFSOnCoverMsg.conv t (st.currentAcc t))
        else none := by
  unfold bfsOnCoverSendMsgs
  have hlt1 : ¬ r % bfsPhaseLen d < d := by omega
  have hlt2 : ¬ r % bfsPhaseLen d < 2 * d := by omega
  simp only [hlt1, hlt2, h2, ↓reduceIte]

lemma bfsOnCoverSendMsgs_stage2c {d r : ℕ} (h1 : 3 * d ≤ r % bfsPhaseLen d)
    (h2 : r % bfsPhaseLen d < 4 * d) (st : BFSOnCoverState) (dst : ℕ) :
    bfsOnCoverSendMsgs d r st dst =
      st.myClusters.val.filterMap fun t ↦
        match st.knownTable t with
        | some tbl =>
          if t ∉ st.bcastSent ∧ dst ∈ (st.treeView t).childIds then
            some (BFSOnCoverMsg.bcast t tbl)
          else none
        | none => none := by
  unfold bfsOnCoverSendMsgs
  have hlt1 : ¬ r % bfsPhaseLen d < d := by omega
  have hlt2 : ¬ r % bfsPhaseLen d < 2 * d := by omega
  have hlt3 : ¬ r % bfsPhaseLen d < 3 * d := by omega
  simp only [hlt1, hlt2, hlt3, h2, ↓reduceIte]
  rfl

lemma bfsOnCoverSendMsgs_stage3 {d r : ℕ} (h : r % bfsPhaseLen d = 4 * d)
    (st : BFSOnCoverState) (dst : ℕ) :
    bfsOnCoverSendMsgs d r st dst =
      if st.isLexMinOutgoing dst = true then {BFSOnCoverMsg.join} else 0 := by
  unfold bfsOnCoverSendMsgs
  have h1 : ¬ r % bfsPhaseLen d < d := by omega
  have h2 : ¬ r % bfsPhaseLen d < 2 * d := by omega
  have h3 : ¬ r % bfsPhaseLen d < 3 * d := by omega
  have h4 : ¬ r % bfsPhaseLen d < 4 * d := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]

/-- The BFS-on-cover `KT1` LOCAL protocol (`main.tex:398-411`). Takes `(covOut, isRoot)` at each
vertex and outputs `Option ℕ` (BFS parent ID). -/
noncomputable def bfsOnCoverProtocol (d : ℕ) :
    KT1Protocol (CoverOutput × Bool) BFSOnCoverState (Multiset BFSOnCoverMsg) (Option ℕ) where
  init myId nbrs x :=
    { myId := myId
      nbrIds := nbrs
      myClusters := x.1.1
      treeView := x.1.2
      inBFS := x.2
      isFrontier := x.2
      bfsParent := none
      pinged := ∅
      pingSent := ∅
      awake := ∅
      wakeSent := ∅
      convAcc := fun _ ↦ ∅
      convHeard := fun _ ↦ ∅
      convSent := ∅
      bcastTable := fun _ ↦ none
      bcastSent := ∅ }
  send r st dst :=
    let msgs := bfsOnCoverSendMsgs d r st dst
    if msgs.card = 0 then none else some msgs
  recv r st ms :=
    let s := r % bfsPhaseLen d
    let flat := flattenBFSMsgs ms
    if s < d then
      let newPinged : Finset ℕ := (flat.filterMap fun pm ↦
        match pm.2 with
        | BFSOnCoverMsg.ping t =>
          if t ∈ st.myClusters ∧ pm.1 ∈ (st.treeView t).childIds then some t else none
        | _ => none).toFinset
      let newlySent : Finset ℕ := st.myClusters.filter fun t ↦ st.hasPing t = true
      { st with
        pinged := st.pinged ∪ newPinged
        pingSent := st.pingSent ∪ newlySent }
    else if s < 2 * d then
      let newAwake : Finset ℕ := (flat.filterMap fun pm ↦
        match pm.2 with
        | BFSOnCoverMsg.wake t =>
          if t ∈ st.myClusters ∧ (st.treeView t).parentId = some pm.1 then some t else none
        | _ => none).toFinset
      let newlySent : Finset ℕ := st.myClusters.filter fun t ↦ st.isAwake t = true
      { st with
        awake := st.awake ∪ newAwake
        wakeSent := st.wakeSent ∪ newlySent }
    else if s < 3 * d then
      let newlySent : Finset ℕ := st.myClusters.filter fun t ↦
        st.isAwake t = true ∧ (st.treeView t).childIds ⊆ st.convHeard t
      { st with
        convAcc := fun t ↦
          let fromKids : Finset (ℕ × Bool × Finset ℕ) :=
            ((flat.filterMap fun pm ↦
              match pm.2 with
              | BFSOnCoverMsg.conv t' tbl =>
                if t' = t ∧ t ∈ st.myClusters ∧ pm.1 ∈ (st.treeView t).childIds then some tbl
                else none
              | _ => none).toFinset).biUnion id
          st.convAcc t ∪ fromKids
        convHeard := fun t ↦
          let kids : Finset ℕ := (flat.filterMap fun pm ↦
            match pm.2 with
            | BFSOnCoverMsg.conv t' _ =>
              if t' = t ∧ t ∈ st.myClusters ∧ pm.1 ∈ (st.treeView t).childIds then some pm.1
              else none
            | _ => none).toFinset
          st.convHeard t ∪ kids
        convSent := st.convSent ∪ newlySent }
    else if s < 4 * d then
      let newlySent : Finset ℕ := st.myClusters.filter fun t ↦ (st.knownTable t).isSome
      { st with
        bcastTable := fun t ↦
          match st.bcastTable t with
          | some tbl => some tbl
          | none =>
            (flat.filterMap fun pm ↦
              match pm.2 with
              | BFSOnCoverMsg.bcast t' tbl =>
                if t' = t ∧ t ∈ st.myClusters ∧ (st.treeView t).parentId = some pm.1 then some tbl
                else none
              | _ => none).toList.head?
        bcastSent := st.bcastSent ∪ newlySent }
    else
      let joinSenders : Finset ℕ := (flat.filterMap fun pm ↦
        match pm.2 with
        | BFSOnCoverMsg.join => some pm.1
        | _ => none).toFinset
      if h : st.inBFS = false ∧ joinSenders.Nonempty then
        st.resetPhase true true (some (joinSenders.min' h.2))
      else
        st.resetPhase st.inBFS false st.bfsParent
  output st := st.bfsParent

lemma bfsOnCoverProtocol_init (d : ℕ) (m : ℕ) (n : Finset ℕ) (x : CoverOutput × Bool) :
    (bfsOnCoverProtocol d).init m n x =
      { myId := m, nbrIds := n, myClusters := x.1.1, treeView := x.1.2,
        inBFS := x.2, isFrontier := x.2, bfsParent := none,
        pinged := ∅, pingSent := ∅, awake := ∅, wakeSent := ∅,
        convAcc := fun _ ↦ ∅, convHeard := fun _ ↦ ∅, convSent := ∅,
        bcastTable := fun _ ↦ none, bcastSent := ∅ } := by rfl

lemma bfsOnCoverProtocol_send (d r : ℕ) (st : BFSOnCoverState) (dst : ℕ) :
    (bfsOnCoverProtocol d).send r st dst =
      let msgs := bfsOnCoverSendMsgs d r st dst
      if msgs.card = 0 then none else some msgs := by rfl

lemma bfsOnCoverProtocol_output (d : ℕ) (st : BFSOnCoverState) :
    (bfsOnCoverProtocol d).output st = st.bfsParent := by rfl

lemma bfsOnCoverProtocol_recv_stage1 {d r : ℕ} (h : r % bfsPhaseLen d < d)
    (st : BFSOnCoverState) (ms : Multiset (ℕ × Multiset BFSOnCoverMsg)) :
    (bfsOnCoverProtocol d).recv r st ms =
      { st with
        pinged := st.pinged ∪
          ((flattenBFSMsgs ms).filterMap fun pm ↦
            match pm.2 with
            | BFSOnCoverMsg.ping t =>
              if t ∈ st.myClusters ∧ pm.1 ∈ (st.treeView t).childIds then some t else none
            | _ => none).toFinset
        pingSent := st.pingSent ∪ (st.myClusters.filter fun t ↦ st.hasPing t = true) } := by
  dsimp only [bfsOnCoverProtocol]
  simp only [h, ↓reduceIte]
  rfl

lemma bfsOnCoverProtocol_recv_stage2a {d r : ℕ} (h1 : d ≤ r % bfsPhaseLen d)
    (h2 : r % bfsPhaseLen d < 2 * d) (st : BFSOnCoverState)
    (ms : Multiset (ℕ × Multiset BFSOnCoverMsg)) :
    (bfsOnCoverProtocol d).recv r st ms =
      { st with
        awake := st.awake ∪
          ((flattenBFSMsgs ms).filterMap fun pm ↦
            match pm.2 with
            | BFSOnCoverMsg.wake t =>
              if t ∈ st.myClusters ∧ (st.treeView t).parentId = some pm.1 then some t else none
            | _ => none).toFinset
        wakeSent := st.wakeSent ∪ (st.myClusters.filter fun t ↦ st.isAwake t = true) } := by
  dsimp only [bfsOnCoverProtocol]
  have hlt1 : ¬ r % bfsPhaseLen d < d := by omega
  simp only [hlt1, h2, ↓reduceIte]
  rfl

lemma bfsOnCoverProtocol_recv_stage2b {d r : ℕ} (h1 : 2 * d ≤ r % bfsPhaseLen d)
    (h2 : r % bfsPhaseLen d < 3 * d) (st : BFSOnCoverState)
    (ms : Multiset (ℕ × Multiset BFSOnCoverMsg)) :
    (bfsOnCoverProtocol d).recv r st ms =
      { st with
        convAcc := fun t ↦
          st.convAcc t ∪
            (((flattenBFSMsgs ms).filterMap fun pm ↦
              match pm.2 with
              | BFSOnCoverMsg.conv t' tbl =>
                if t' = t ∧ t ∈ st.myClusters ∧ pm.1 ∈ (st.treeView t).childIds then some tbl
                else none
              | _ => none).toFinset).biUnion id
        convHeard := fun t ↦
          st.convHeard t ∪
            ((flattenBFSMsgs ms).filterMap fun pm ↦
              match pm.2 with
              | BFSOnCoverMsg.conv t' _ =>
                if t' = t ∧ t ∈ st.myClusters ∧ pm.1 ∈ (st.treeView t).childIds then some pm.1
                else none
              | _ => none).toFinset
        convSent := st.convSent ∪
          (st.myClusters.filter fun t ↦
            st.isAwake t = true ∧ (st.treeView t).childIds ⊆ st.convHeard t) } := by
  dsimp only [bfsOnCoverProtocol]
  have hlt1 : ¬ r % bfsPhaseLen d < d := by omega
  have hlt2 : ¬ r % bfsPhaseLen d < 2 * d := by omega
  simp only [hlt1, hlt2, h2, ↓reduceIte]
  rfl

lemma bfsOnCoverProtocol_recv_stage2c {d r : ℕ} (h1 : 3 * d ≤ r % bfsPhaseLen d)
    (h2 : r % bfsPhaseLen d < 4 * d) (st : BFSOnCoverState)
    (ms : Multiset (ℕ × Multiset BFSOnCoverMsg)) :
    (bfsOnCoverProtocol d).recv r st ms =
      { st with
        bcastTable := fun t ↦
          match st.bcastTable t with
          | some tbl => some tbl
          | none =>
            ((flattenBFSMsgs ms).filterMap fun pm ↦
              match pm.2 with
              | BFSOnCoverMsg.bcast t' tbl =>
                if t' = t ∧ t ∈ st.myClusters ∧ (st.treeView t).parentId = some pm.1 then some tbl
                else none
              | _ => none).toList.head?
        bcastSent := st.bcastSent ∪
          (st.myClusters.filter fun t ↦ (st.knownTable t).isSome) } := by
  dsimp only [bfsOnCoverProtocol]
  have hlt1 : ¬ r % bfsPhaseLen d < d := by omega
  have hlt2 : ¬ r % bfsPhaseLen d < 2 * d := by omega
  have hlt3 : ¬ r % bfsPhaseLen d < 3 * d := by omega
  simp only [hlt1, hlt2, hlt3, h2, ↓reduceIte]
  rfl

lemma bfsOnCoverProtocol_recv_stage3 {d r : ℕ} (h : r % bfsPhaseLen d = 4 * d)
    (st : BFSOnCoverState) (ms : Multiset (ℕ × Multiset BFSOnCoverMsg)) :
    (bfsOnCoverProtocol d).recv r st ms =
      let joinSenders : Finset ℕ := ((flattenBFSMsgs ms).filterMap fun pm ↦
        match pm.2 with
        | BFSOnCoverMsg.join => some pm.1
        | _ => none).toFinset
      if hj : st.inBFS = false ∧ joinSenders.Nonempty then
        st.resetPhase true true (some (joinSenders.min' hj.2))
      else
        st.resetPhase st.inBFS false st.bfsParent := by
  dsimp only [bfsOnCoverProtocol]
  have h1 : ¬ r % bfsPhaseLen d < d := by omega
  have h2 : ¬ r % bfsPhaseLen d < 2 * d := by omega
  have h3 : ¬ r % bfsPhaseLen d < 3 * d := by omega
  have h4 : ¬ r % bfsPhaseLen d < 4 * d := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]
  rfl

/-- `bfsOnCoverProtocol d` is passive on `(covOut, false)` for every local cover view `covOut`,
with passive output `none`. -/
theorem bfsOnCoverProtocol_isPassive (d : ℕ) (covOut : CoverOutput) :
    (bfsOnCoverProtocol d).IsPassive (covOut, false) ∧
    ∀ m n, (bfsOnCoverProtocol d).output
      ((bfsOnCoverProtocol d).init m n (covOut, false)) = none := by
  refine ⟨?_, fun m n ↦ rfl⟩
  rw [KT1Protocol.isPassive_iff]
  intro m n r
  let s0 := (bfsOnCoverProtocol d).init m n (covOut, false)
  have hping : ∀ t, s0.hasPing t = false := fun t ↦ by
    rw [BFSOnCoverState.hasPing_eq]; simp [s0, bfsOnCoverProtocol_init]
  have hawake : ∀ t, s0.isAwake t = false := fun t ↦ by
    rw [BFSOnCoverState.isAwake_eq, hping t]; simp [s0, bfsOnCoverProtocol_init]
  have hknown : ∀ t, s0.knownTable t = none := fun t ↦ by
    rw [BFSOnCoverState.knownTable_eq, hawake t]; simp [s0, bfsOnCoverProtocol_init]
  have hlex : ∀ dst, s0.isLexMinOutgoing dst = false := fun dst ↦ by
    rw [BFSOnCoverState.isLexMinOutgoing_eq]; simp [s0, bfsOnCoverProtocol_init]
  have hmod_lt : r % bfsPhaseLen d < 4 * d + 1 := Nat.mod_lt r (by rw [bfsPhaseLen_eq]; omega)
  refine ⟨fun dst ↦ ?_, ?_⟩
  · have hzero : bfsOnCoverSendMsgs d r s0 dst = 0 := by
      have hfm0 : ∀ s : Multiset ℕ, (s.filterMap fun _ ↦ (none : Option BFSOnCoverMsg)) = 0 :=
        fun s ↦ by rw [Multiset.eq_zero_iff_forall_notMem]; simp
      by_cases h1 : r % bfsPhaseLen d < d
      · rw [bfsOnCoverSendMsgs_stage1 h1]; simp [hping, hfm0]
      · by_cases h2 : r % bfsPhaseLen d < 2 * d
        · rw [bfsOnCoverSendMsgs_stage2a (by omega) h2]; simp [hawake, hfm0]
        · by_cases h3 : r % bfsPhaseLen d < 3 * d
          · rw [bfsOnCoverSendMsgs_stage2b (by omega) h3]; simp [hawake, hfm0]
          · by_cases h4 : r % bfsPhaseLen d < 4 * d
            · rw [bfsOnCoverSendMsgs_stage2c (by omega) h4]; simp [hknown, hfm0]
            · rw [bfsOnCoverSendMsgs_stage3 (by omega)]; simp [hlex]
    change (bfsOnCoverProtocol d).send r s0 dst = none
    rw [bfsOnCoverProtocol_send, hzero]
    simp
  · change (bfsOnCoverProtocol d).recv r s0 0 = s0
    by_cases h1 : r % bfsPhaseLen d < d
    · rw [bfsOnCoverProtocol_recv_stage1 h1, flattenBFSMsgs_zero]
      ext <;> simp [hping]
    · by_cases h2 : r % bfsPhaseLen d < 2 * d
      · rw [bfsOnCoverProtocol_recv_stage2a (by omega) h2, flattenBFSMsgs_zero]
        ext <;> simp [hawake]
      · by_cases h3 : r % bfsPhaseLen d < 3 * d
        · rw [bfsOnCoverProtocol_recv_stage2b (by omega) h3, flattenBFSMsgs_zero]
          ext <;> simp [hawake]
        · by_cases h4 : r % bfsPhaseLen d < 4 * d
          · rw [bfsOnCoverProtocol_recv_stage2c (by omega) h4, flattenBFSMsgs_zero]
            have hb0 : ∀ t, s0.bcastTable t = none := fun _ ↦ rfl
            ext <;> simp [hknown, hb0]
          · rw [bfsOnCoverProtocol_recv_stage3 (by omega)]
            dsimp only
            split_ifs with hj
            · rw [flattenBFSMsgs_zero] at hj; simp at hj
            · rw [BFSOnCoverState.resetPhase_eq]
              ext <;> simp [s0, bfsOnCoverProtocol_init]

end BFSOnCoverDef

/-! ### Phase Helpers and Stages 1–2a Analysis -/

section BFSOnCoverEarlyStages

/-- Clean extraction lemma for flattened messages under injective IDs. -/
lemma mem_flattenBFSMsgs_inbox_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id)
    (d r : ℕ) (st : V → BFSOnCoverState) (u : V) (sid : ℕ) (msg : BFSOnCoverMsg) :
    (sid, msg) ∈ flattenBFSMsgs ((bfsOnCoverProtocol d).inbox G id r st u) ↔
      ∃ w : V, G.Adj u w ∧ id w = sid ∧ msg ∈ bfsOnCoverSendMsgs d r (st w) (id u) := by
  simp only [flattenBFSMsgs, Multiset.mem_bind, Multiset.mem_map]
  constructor
  · rintro ⟨⟨k, msgs⟩, hin, m', hm', heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [KT1Protocol.mem_inbox_iff] at hin
    rcases hin with ⟨w, hadj, rfl, hsend⟩
    simp only [bfsOnCoverProtocol_send] at hsend
    split_ifs at hsend with h0
    have hms := Option.some.inj hsend
    exact ⟨w, hadj, rfl, hms ▸ hm'⟩
  · rintro ⟨w, hadj, rfl, hmem⟩
    have hne0 : (bfsOnCoverSendMsgs d r (st w) (id u)).card ≠ 0 := by
      intro h0
      exact Multiset.notMem_zero msg (Multiset.card_eq_zero.mp h0 ▸ hmem)
    refine ⟨(id w, bfsOnCoverSendMsgs d r (st w) (id u)), ?_, msg, hmem, rfl⟩
    rw [KT1Protocol.mem_inbox_iff_of_injective _ G hid]
    refine ⟨hadj, ?_⟩
    simp [bfsOnCoverProtocol_send, hne0]

/-- Utility: summing a constant `c` over rounds `s ∈ range d` where a once-only condition `P s`
holds yields at most `c`. -/
lemma sum_ite_atMostOnce (d c : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (huniq : ∀ s₁ s₂, s₁ < d → s₂ < d → P s₁ → P s₂ → s₁ = s₂) :
    (∑ s ∈ Finset.range d, if P s then c else 0) ≤ c := by
  by_cases hex : ∃ s ∈ Finset.range d, P s
  · rcases hex with ⟨s₀, hs₀, hP₀⟩
    have hfilt : (Finset.range d).filter P = {s₀} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨hs, hP⟩ ↦ huniq s s₀ hs (Finset.mem_range.mp hs₀) hP hP₀,
        fun h ↦ h ▸ ⟨Finset.mem_range.mp hs₀, hP₀⟩⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
  · push Not at hex
    have hzero : (∑ s ∈ Finset.range d, if P s then c else 0) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by simp only [hex s hs, ↓reduceIte]
    omega

/-- Local recursive subtree helper on a `ClusterTree G`. -/
noncomputable def bfsSubtree {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (τ : ClusterTree G) : ℕ → V → Finset V
  | 0, u => if u ∈ τ.verts then {u} else ∅
  | k + 1, u =>
    if u ∈ τ.verts then insert u ((τ.children u).biUnion fun c ↦ bfsSubtree τ k c) else ∅

lemma bfsSubtree_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (τ : ClusterTree G) (u : V) :
    bfsSubtree τ 0 u = if u ∈ τ.verts then {u} else ∅ := by rfl

lemma bfsSubtree_succ {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (τ : ClusterTree G) (k : ℕ) (u : V) :
    bfsSubtree τ (k + 1) u =
      if u ∈ τ.verts then insert u ((τ.children u).biUnion fun c ↦ bfsSubtree τ k c) else ∅ := by
  rfl

lemma bfsSubtree_root_eq_verts {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (τ : ClusterTree G) {d : ℕ} (hd : τ.depth ≤ d) :
    bfsSubtree τ d τ.root = τ.verts := by
  have hsub : ∀ k u, u ∈ τ.verts → bfsSubtree τ k u ⊆ τ.verts := by
    intro k
    induction k with
    | zero =>
      intro u hu x hx
      simp only [bfsSubtree_zero, hu, ↓reduceIte, Finset.mem_singleton] at hx
      exact hx ▸ hu
    | succ k ih =>
      intro u hu x hx
      simp only [bfsSubtree_succ, hu, ↓reduceIte, Finset.mem_insert, Finset.mem_biUnion] at hx
      rcases hx with rfl | ⟨c, hc, hxc⟩
      · exact hu
      · exact ih c ((τ.mem_children_iff u c).mp hc).1 hxc
  have hself : ∀ u ∈ τ.verts, u ∈ bfsSubtree τ (d - τ.level u) u := by
    intro u hu
    cases h : d - τ.level u <;> simp [bfsSubtree_zero, bfsSubtree_succ, hu]
  have hstep : ∀ u ∈ τ.verts, u ≠ τ.root →
      ∀ p, τ.parent u = some p → p ∈ τ.verts →
        bfsSubtree τ (d - τ.level u) u ⊆ bfsSubtree τ (d - τ.level p) p := by
    intro u hu _ p hp hp_mem x hx
    have hu_child : u ∈ τ.children p := (τ.mem_children_iff p u).mpr ⟨hu, hp⟩
    have hlev := (τ.child_adj_and_level hu_child).2
    have hu_le : τ.level u ≤ d := (τ.level_le_depth u hu).trans hd
    have hdp : d - τ.level p = (d - τ.level u) + 1 := by omega
    rw [hdp]
    simp only [bfsSubtree_succ, hp_mem, ↓reduceIte, Finset.mem_insert, Finset.mem_biUnion]
    exact Or.inr ⟨u, hu_child, hx⟩
  have hreach : ∀ k, ∀ u ∈ τ.verts, τ.level u = k →
      bfsSubtree τ (d - τ.level u) u ⊆ bfsSubtree τ (d - τ.level τ.root) τ.root := by
    intro k
    induction k with
    | zero =>
      intro u hu hlev
      by_cases hur : u = τ.root
      · subst hur; exact Finset.Subset.refl _
      · obtain ⟨_, _, _, _, h⟩ := τ.parent_spec u hu hur; omega
    | succ k ih =>
      intro u hu hlev
      have hur : u ≠ τ.root := by rintro rfl; rw [τ.level_root] at hlev; omega
      obtain ⟨p, hp_mem, hp_eq, _, hplev⟩ := τ.parent_spec u hu hur
      exact (hstep u hu hur p hp_eq hp_mem).trans (ih p hp_mem (by omega))
  apply Finset.Subset.antisymm (hsub d τ.root τ.root_mem)
  intro v hv
  simpa [τ.level_root] using hreach (τ.level v) v hv rfl (hself v hv)

/-- Cover clusters pinged during BFS phase `p` (those containing at least one vertex at distance
`p` from `root`). -/
noncomputable def pingedClusters {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {κ d overlapBound : ℕ}
    (cov : SparseNeighborhoodCover G κ 2 d overlapBound) (root : V) (p : ℕ) :
    Finset (Fin cov.numClusters) :=
  Finset.univ.filter fun j ↦ ∃ v ∈ (cov.cluster j).verts, G.dist root v = p

lemma mem_pingedClusters_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {κ d overlapBound : ℕ}
    (cov : SparseNeighborhoodCover G κ 2 d overlapBound) (root : V) (p : ℕ)
    (j : Fin cov.numClusters) :
    j ∈ pingedClusters cov root p ↔ ∃ v ∈ (cov.cluster j).verts, G.dist root v = p := by
  simp [pingedClusters]

/-- Local topology & BFS-status entry `(id v, decide (G.dist root v ≤ p), neighborIds G id v)`. -/
noncomputable def bfsNodeEntry {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (root : V) (p : ℕ) (v : V) : ℕ × Bool × Finset ℕ :=
  (id v, decide (G.dist root v ≤ p), KT1Protocol.neighborIds G id v)

lemma bfsNodeEntry_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (root : V) (p : ℕ) (v : V) :
    bfsNodeEntry G id root p v =
      (id v, decide (G.dist root v ≤ p), KT1Protocol.neighborIds G id v) := by rfl

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Invariant satisfied at the start of phase `p` (`r = p * (4 * d + 1)`). -/
def PhaseStartInv {κ d overlapBound : ℕ}
    (_cov : SparseNeighborhoodCover G κ 2 d overlapBound) (covOut : V → CoverOutput)
    (id : V → ℕ) (root : V) (p : ℕ) (st : V → BFSOnCoverState) : Prop :=
  ∀ u : V,
    (st u).myId = id u ∧
    (st u).nbrIds = KT1Protocol.neighborIds G id u ∧
    (st u).myClusters = (covOut u).1 ∧
    (st u).treeView = (covOut u).2 ∧
    (st u).inBFS = decide (G.dist root u ≤ p) ∧
    (st u).isFrontier = decide (G.dist root u = p) ∧
    (u = root → (st u).bfsParent = none) ∧
    (u ≠ root → G.dist root u ≤ p →
      ∃ q : V, (st u).bfsParent = some (id q) ∧ G.Adj q u ∧
        G.dist root u = G.dist root q + 1) ∧
    (p < G.dist root u → (st u).bfsParent = none) ∧
    (st u).pinged = ∅ ∧ (st u).pingSent = ∅ ∧
    (st u).awake = ∅ ∧ (st u).wakeSent = ∅ ∧
    (st u).convAcc = (fun _ ↦ ∅) ∧ (st u).convHeard = (fun _ ↦ ∅) ∧ (st u).convSent = ∅ ∧
    (st u).bcastTable = (fun _ ↦ none) ∧ (st u).bcastSent = ∅

lemma phaseStartInv_iff {κ d overlapBound : ℕ}
    (cov : SparseNeighborhoodCover G κ 2 d overlapBound) (covOut : V → CoverOutput)
    (id : V → ℕ) (root : V) (p : ℕ) (st : V → BFSOnCoverState) :
    PhaseStartInv cov covOut id root p st ↔
      ∀ u : V,
        (st u).myId = id u ∧
        (st u).nbrIds = KT1Protocol.neighborIds G id u ∧
        (st u).myClusters = (covOut u).1 ∧
        (st u).treeView = (covOut u).2 ∧
        (st u).inBFS = decide (G.dist root u ≤ p) ∧
        (st u).isFrontier = decide (G.dist root u = p) ∧
        (u = root → (st u).bfsParent = none) ∧
        (u ≠ root → G.dist root u ≤ p →
          ∃ q : V, (st u).bfsParent = some (id q) ∧ G.Adj q u ∧
            G.dist root u = G.dist root q + 1) ∧
        (p < G.dist root u → (st u).bfsParent = none) ∧
        (st u).pinged = ∅ ∧ (st u).pingSent = ∅ ∧
        (st u).awake = ∅ ∧ (st u).wakeSent = ∅ ∧
        (st u).convAcc = (fun _ ↦ ∅) ∧ (st u).convHeard = (fun _ ↦ ∅) ∧ (st u).convSent = ∅ ∧
        (st u).bcastTable = (fun _ ↦ none) ∧ (st u).bcastSent = ∅ := by rfl

/-- Modular arithmetic helper for round offset `s < bfsPhaseLen d` inside phase `p`. -/
lemma bfsPhase_mod (d p s : ℕ) (hs : s < bfsPhaseLen d) :
    (p * bfsPhaseLen d + s) % bfsPhaseLen d = s := by
  rw [show p * bfsPhaseLen d + s = s + bfsPhaseLen d * p by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

omit [DecidableRel G.Adj] in
/-- Cluster membership characterization from `hcov1`. -/
lemma mem_coverOut_clusters_iff {κ d overlapBound : ℕ}
    {cov : SparseNeighborhoodCover G κ 2 d overlapBound}
    {tagOf : Fin cov.numClusters → ℕ} {covOut : V → CoverOutput}
    (hcov1 : ∀ u : V,
      (covOut u).1 = (Finset.univ.filter fun j ↦ u ∈ (cov.cluster j).verts).image tagOf)
    (u : V) (t : ℕ) :
    t ∈ (covOut u).1 ↔ ∃ j : Fin cov.numClusters, tagOf j = t ∧ u ∈ (cov.cluster j).verts := by
  rw [hcov1 u, Finset.mem_image]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, heq⟩ ↦ ⟨j, heq, hj⟩, fun ⟨j, heq, hj⟩ ↦ ⟨j, hj, heq⟩⟩

/-- Immutable fields throughout Stages 1–2c (`0 ≤ s ≤ 4 * d`) of phase `p`. -/
theorem bfsOnCover_immut {κ d overlapBound : ℕ}
    (cov : SparseNeighborhoodCover G κ 2 d overlapBound) (covOut : V → CoverOutput)
    (id : V → ℕ) (root : V) (p : ℕ)
    (hstart : PhaseStartInv cov covOut id root p
      ((bfsOnCoverProtocol d).state G id (fun v ↦ (covOut v, decide (v = root)))
        (p * bfsPhaseLen d))) :
    let inp : V → CoverOutput × Bool := fun v ↦ (covOut v, decide (v = root))
    let st := (bfsOnCoverProtocol d).state G id inp
    let base := p * bfsPhaseLen d
    ∀ s ≤ 4 * d, ∀ u : V,
      (st (base + s) u).myId = id u ∧
      (st (base + s) u).nbrIds = KT1Protocol.neighborIds G id u ∧
      (st (base + s) u).myClusters = (covOut u).1 ∧
      (st (base + s) u).treeView = (covOut u).2 ∧
      (st (base + s) u).inBFS = decide (G.dist root u ≤ p) ∧
      (st (base + s) u).isFrontier = decide (G.dist root u = p) ∧
      (st (base + s) u).bfsParent = (st base u).bfsParent := by
  dsimp only
  have hmod_all := bfsPhase_mod d p
  intro s
  induction s with
  | zero =>
    intro _ u
    have hu := (phaseStartInv_iff cov covOut id root p _).mp hstart u
    exact ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1, rfl⟩
  | succ s ih =>
    intro hs u
    have ihu := ih (by omega) u
    have hlt : s < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
    have hmod := hmod_all s hlt
    rw [← Nat.add_assoc, KT1Protocol.state_succ]
    by_cases h1 : s < d
    · rw [bfsOnCoverProtocol_recv_stage1 (by omega)]; exact ihu
    · by_cases h2 : s < 2 * d
      · rw [bfsOnCoverProtocol_recv_stage2a (by omega) (by omega)]; exact ihu
      · by_cases h3 : s < 3 * d
        · rw [bfsOnCoverProtocol_recv_stage2b (by omega) (by omega)]; exact ihu
        · rw [bfsOnCoverProtocol_recv_stage2c (by omega) (by omega)]; exact ihu

/-- Stage 1 (`0 ≤ s ≤ d`) invariants: ping soundness, ping reachability to every pinged cluster
root by round `base + d`, constancy of `pinged`/`hasPing` during Stages 2a–2c, and emptiness of
all later-stage fields at round `base + d`. -/
theorem bfsOnCover_stage1 {κ d overlapBound : ℕ}
    (cov : SparseNeighborhoodCover G κ 2 d overlapBound)
    (tagOf : Fin cov.numClusters → ℕ) (htagInj : Function.Injective tagOf)
    (covOut : V → CoverOutput) {id : V → ℕ}
    (hcov1 : ∀ u : V,
      (covOut u).1 = (Finset.univ.filter fun j ↦ u ∈ (cov.cluster j).verts).image tagOf)
    (hcov2 : ∀ (u : V) (j : Fin cov.numClusters),
      (covOut u).2 (tagOf j) = (cov.cluster j).localView id u)
    (hid : Function.Injective id) (root : V) (p : ℕ)
    (hstart : PhaseStartInv cov covOut id root p
      ((bfsOnCoverProtocol d).state G id (fun v ↦ (covOut v, decide (v = root)))
        (p * bfsPhaseLen d))) :
    let inp : V → CoverOutput × Bool := fun v ↦ (covOut v, decide (v = root))
    let st := (bfsOnCoverProtocol d).state G id inp
    let base := p * bfsPhaseLen d
    (∀ s ≤ d, ∀ u j, tagOf j ∈ (st (base + s) u).pingSent →
      u ∈ (cov.cluster j).verts ∧ j ∈ pingedClusters cov root p) ∧
    (∀ s ≤ d, ∀ u j, (st (base + s) u).hasPing (tagOf j) = true →
      u ∈ (cov.cluster j).verts ∧ j ∈ pingedClusters cov root p) ∧
    (∀ j ∈ pingedClusters cov root p,
      (st (base + d) (cov.cluster j).root).hasPing (tagOf j) = true) ∧
    (∀ s, d ≤ s → s ≤ 4 * d → ∀ u,
      (st (base + s) u).pinged = (st (base + d) u).pinged ∧
      (st (base + s) u).hasPing = (st (base + d) u).hasPing) ∧
    (∀ u,
      (st (base + d) u).awake = ∅ ∧ (st (base + d) u).wakeSent = ∅ ∧
      (st (base + d) u).convAcc = (fun _ ↦ ∅) ∧ (st (base + d) u).convHeard = (fun _ ↦ ∅) ∧
      (st (base + d) u).convSent = ∅ ∧ (st (base + d) u).bcastTable = (fun _ ↦ none) ∧
      (st (base + d) u).bcastSent = ∅) := by
  dsimp only
  have hmod_all : ∀ s < bfsPhaseLen d, (p * bfsPhaseLen d + s) % bfsPhaseLen d = s :=
    bfsPhase_mod d p
  have himmut := bfsOnCover_immut cov covOut id root p hstart
  dsimp only at *
  set inp : V → CoverOutput × Bool := fun v ↦ (covOut v, decide (v = root))
  set st := (bfsOnCoverProtocol d).state G id inp
  set base := p * bfsPhaseLen d
  have hst_succ : ∀ r v, st (r + 1) v =
      (bfsOnCoverProtocol d).recv r (st r v) ((bfsOnCoverProtocol d).inbox G id r (st r) v) :=
    fun r v ↦ KT1Protocol.state_succ _ G id inp r v
  have hmem_clusters_iff := mem_coverOut_clusters_iff hcov1
  have h12 : ∀ s ≤ d, ∀ u j,
      (tagOf j ∈ (st (base + s) u).pingSent →
        u ∈ (cov.cluster j).verts ∧ j ∈ pingedClusters cov root p) ∧
      ((st (base + s) u).hasPing (tagOf j) = true →
        u ∈ (cov.cluster j).verts ∧ j ∈ pingedClusters cov root p) := by
    intro s
    induction s with
    | zero =>
      intro _ u j
      have hu := (phaseStartInv_iff cov covOut id root p _).mp hstart u
      refine ⟨fun h ↦ by simp [hu.2.2.2.2.2.2.2.2.2.2.1] at h, fun h ↦ ?_⟩
      simp only [Nat.add_zero, BFSOnCoverState.hasPing_eq, hu.2.2.1, hu.2.2.2.2.2.1,
        hu.2.2.2.2.2.2.2.2.2.1, Finset.notMem_empty, decide_false, Bool.or_false,
        Bool.and_eq_true, decide_eq_true_eq, hmem_clusters_iff] at h
      rcases h.1 with ⟨j', hj', huj'⟩
      cases htagInj hj'
      exact ⟨huj', (mem_pingedClusters_iff cov root p j).mpr ⟨u, huj', h.2⟩⟩
    | succ s ih =>
      intro hs u j
      have hlt : s < d := by omega
      have hltL : s < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
      have hmod : (base + s) % bfsPhaseLen d = s := hmod_all s hltL
      have ih' := ih (by omega)
      have him := himmut s (by omega) u
      have hrecv := (hst_succ (base + s) u).trans
        (bfsOnCoverProtocol_recv_stage1 (by omega) _ _)
      have hps : tagOf j ∈ (st (base + (s + 1)) u).pingSent →
          u ∈ (cov.cluster j).verts ∧ j ∈ pingedClusters cov root p := by
        rw [← Nat.add_assoc, hrecv]
        intro hmem
        rcases Finset.mem_union.mp hmem with h_old | h_new
        · exact (ih' u j).1 h_old
        · exact (ih' u j).2 (Finset.mem_filter.mp h_new).2
      refine ⟨hps, fun hhp ↦ ?_⟩
      rw [BFSOnCoverState.hasPing_eq, ← Nat.add_assoc, hrecv] at hhp
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union,
        him.2.2.1, him.2.2.2.2.2.1, hmem_clusters_iff] at hhp
      rcases hhp.1 with ⟨j', hj', huj'⟩
      cases htagInj hj'
      refine ⟨huj', ?_⟩
      rcases hhp.2 with hfr | (hp_old | hp_new)
      · exact (mem_pingedClusters_iff cov root p j).mpr ⟨u, huj', hfr⟩
      · exact ((ih' u j).2 (by
          rw [BFSOnCoverState.hasPing_eq, him.2.2.1]
          simp only [hp_old, decide_true, Bool.or_true, Bool.and_true, decide_eq_true_eq,
            hmem_clusters_iff]
          exact ⟨j, rfl, huj'⟩)).2
      · rw [Multiset.mem_toFinset, Multiset.mem_filterMap] at hp_new
        rcases hp_new with ⟨⟨sid, msg⟩, hflat, hopt⟩
        cases msg with
        | ping t =>
          dsimp only at hopt
          split_ifs at hopt with hcond
          cases Option.some.inj hopt
          rw [mem_flattenBFSMsgs_inbox_iff hid] at hflat
          rcases hflat with ⟨w, _, rfl, hmsg⟩
          rw [bfsOnCoverSendMsgs_stage1 (by omega), Multiset.mem_filterMap] at hmsg
          rcases hmsg with ⟨t', _, hopt'⟩
          split_ifs at hopt' with hcond'
          cases BFSOnCoverMsg.ping.inj (Option.some.inj hopt')
          exact ((ih' w j).2 hcond'.1).2
        | wake _ => cases hopt
        | conv _ _ => cases hopt
        | bcast _ _ => cases hopt
        | join => cases hopt
  have hping_step_up : ∀ s < d, ∀ j : Fin cov.numClusters, ∀ c ∈ (cov.cluster j).verts,
      c ≠ (cov.cluster j).root → (st (base + s) c).hasPing (tagOf j) = true →
      ∀ q, (cov.cluster j).parent c = some q →
        (st (base + (s + 1)) q).hasPing (tagOf j) = true := by
    intro s hs j c hc hne hhp q hpar
    have hltL : s < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
    have hmono_pinged : ∀ s₁ s₂, s₁ ≤ s₂ → s₂ ≤ d → ∀ v,
        (st (base + s₁) v).pinged ⊆ (st (base + s₂) v).pinged := by
      intro s₁ s₂ hle hs₂ v
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction k with
      | zero => exact Finset.Subset.refl _
      | succ k ihk =>
        refine (ihk (by omega)).trans ?_
        have hlt_kL : s₁ + k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
        have hmod := hmod_all (s₁ + k) hlt_kL
        rw [show base + (s₁ + (k + 1)) = base + (s₁ + k) + 1 by omega,
          hst_succ, bfsOnCoverProtocol_recv_stage1 (by omega)]
        exact Finset.subset_union_left
    have hsent_implies_par : ∀ s' ≤ d, tagOf j ∈ (st (base + s') c).pingSent →
        tagOf j ∈ (st (base + s') q).pinged := by
      intro s'
      induction s' with
      | zero =>
        intro _ h
        simp [((phaseStartInv_iff cov covOut id root p _).mp hstart c).2.2.2.2.2.2.2.2.2.2.1] at h
      | succ s' ihs =>
        intro hs' hmem
        have hlt'L : s' < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
        have hmod := hmod_all s' hlt'L
        rw [← Nat.add_assoc, hst_succ,
          bfsOnCoverProtocol_recv_stage1 (by omega)] at hmem
        simp only [Finset.mem_union, Finset.mem_filter] at hmem
        rcases hmem with hold | ⟨hmyc, hhp'⟩
        · exact hmono_pinged s' (s' + 1) (Nat.le_succ s') hs' q (ihs (by omega) hold)
        · by_cases halready : tagOf j ∈ (st (base + s') c).pingSent
          · exact hmono_pinged s' (s' + 1) (Nat.le_succ s') hs' q (ihs (by omega) halready)
          · obtain ⟨q', hq'_mem, hq'_eq, hadj, _⟩ := (cov.cluster j).parent_spec c hc hne
            rw [hpar] at hq'_eq
            cases Option.some.inj hq'_eq
            have him_c := himmut s' (by omega) c
            have him_q := himmut s' (by omega) q
            have hsend_msg : BFSOnCoverMsg.ping (tagOf j) ∈
                bfsOnCoverSendMsgs d (base + s') (st (base + s') c) (id q) := by
              rw [bfsOnCoverSendMsgs_stage1 (by omega), Multiset.mem_filterMap]
              refine ⟨tagOf j, Finset.mem_val.mpr hmyc, ?_⟩
              have hpid : ((st (base + s') c).treeView (tagOf j)).parentId = some (id q) := by
                rw [him_c.2.2.2.1, hcov2 c j, ClusterTree.localView_parentId, hpar]; rfl
              simp [hhp', halready, hpid]
            have hflat : (id c, BFSOnCoverMsg.ping (tagOf j)) ∈
                flattenBFSMsgs ((bfsOnCoverProtocol d).inbox G id (base + s')
                  (st (base + s')) q) :=
              (mem_flattenBFSMsgs_inbox_iff hid d (base + s') (st (base + s')) q (id c) _).mpr
                ⟨c, hadj, rfl, hsend_msg⟩
            rw [← Nat.add_assoc, hst_succ, bfsOnCoverProtocol_recv_stage1 (by omega)]
            simp only [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_filterMap]
            refine Or.inr ⟨(id c, BFSOnCoverMsg.ping (tagOf j)), hflat, ?_⟩
            have hq_my : tagOf j ∈ (st (base + s') q).myClusters := by
              rw [him_q.2.2.1, hmem_clusters_iff]; exact ⟨j, rfl, hq'_mem⟩
            have hc_kid : id c ∈ ((st (base + s') q).treeView (tagOf j)).childIds := by
              rw [him_q.2.2.2.1, hcov2 q j, ClusterTree.localView_childIds]
              exact Finset.mem_image.mpr
                ⟨c, ((cov.cluster j).mem_children_iff q c).mpr ⟨hc, hpar⟩, rfl⟩
            simp [hq_my, hc_kid]
    have hps_next : tagOf j ∈ (st (base + (s + 1)) c).pingSent := by
      have him_c := himmut s (by omega) c
      have hmod := hmod_all s hltL
      rw [← Nat.add_assoc, hst_succ, bfsOnCoverProtocol_recv_stage1 (by omega)]
      simp only [Finset.mem_union, Finset.mem_filter]
      exact Or.inr ⟨by rw [him_c.2.2.1, hmem_clusters_iff]; exact ⟨j, rfl, hc⟩, hhp⟩
    have hq_pinged : tagOf j ∈ (st (base + (s + 1)) q).pinged :=
      hsent_implies_par (s + 1) (by omega) hps_next
    obtain ⟨q', hq'_mem, hq'_eq, _, _⟩ := (cov.cluster j).parent_spec c hc hne
    rw [hpar] at hq'_eq
    cases Option.some.inj hq'_eq
    have him_q := himmut (s + 1) (by omega) q
    rw [BFSOnCoverState.hasPing_eq, him_q.2.2.1]
    simp only [hq_pinged, decide_true, Bool.or_true, Bool.and_true, decide_eq_true_eq,
      hmem_clusters_iff]
    exact ⟨j, rfl, hq'_mem⟩
  have hping_root : ∀ j ∈ pingedClusters cov root p,
      (st (base + d) (cov.cluster j).root).hasPing (tagOf j) = true := by
    intro j hj
    rcases (mem_pingedClusters_iff cov root p j).mp hj with ⟨v, hv, hdist⟩
    have hmono_hp : ∀ s₁ s₂, s₁ ≤ s₂ → s₂ ≤ d → ∀ u,
        (st (base + s₁) u).hasPing (tagOf j) = true →
        (st (base + s₂) u).hasPing (tagOf j) = true := by
      intro s₁ s₂ hle hs₂ u hhp
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction k with
      | zero => exact hhp
      | succ k ihk =>
        have hprev := ihk (by omega)
        have hlt_kL : s₁ + k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
        have hmod := hmod_all (s₁ + k) hlt_kL
        have him1 := himmut (s₁ + k) (by omega) u
        have him2 := himmut (s₁ + (k + 1)) (by omega) u
        simp only [BFSOnCoverState.hasPing_eq, him1.2.2.1, him1.2.2.2.2.2.1, Bool.and_eq_true,
          Bool.or_eq_true, decide_eq_true_eq] at hprev
        simp only [BFSOnCoverState.hasPing_eq, him2.2.2.1, him2.2.2.2.2.2.1, Bool.and_eq_true,
          Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨hprev.1, hprev.2.imp (fun h ↦ h) fun hpin ↦ ?_⟩
        rw [show base + (s₁ + (k + 1)) = base + (s₁ + k) + 1 by omega,
          hst_succ, bfsOnCoverProtocol_recv_stage1 (by omega)]
        exact Finset.mem_union_left _ hpin
    have hwalk : ∀ k, ∀ x ∈ (cov.cluster j).verts, (cov.cluster j).level x = k →
        ∀ s, s + k ≤ d → (st (base + s) x).hasPing (tagOf j) = true →
          (st (base + (s + k)) (cov.cluster j).root).hasPing (tagOf j) = true := by
      intro k
      induction k with
      | zero =>
        intro x hx hlev s _ hhp
        by_cases hxr : x = (cov.cluster j).root
        · subst hxr; simpa using hhp
        · obtain ⟨_, _, _, _, h⟩ := (cov.cluster j).parent_spec x hx hxr; omega
      | succ k ih =>
        intro x hx hlev s hsk hhp
        have hxr : x ≠ (cov.cluster j).root := by
          rintro rfl; rw [(cov.cluster j).level_root] at hlev; omega
        obtain ⟨q, hq_mem, hq_eq, _, hq_lev⟩ := (cov.cluster j).parent_spec x hx hxr
        have hq_hp := hping_step_up s (by omega) j x hx hxr hhp q hq_eq
        have := ih q hq_mem (by omega) (s + 1) (by omega) hq_hp
        rwa [show s + 1 + k = s + (k + 1) by omega] at this
    have hv_hp0 : (st (base + 0) v).hasPing (tagOf j) = true := by
      have hu := (phaseStartInv_iff cov covOut id root p _).mp hstart v
      rw [Nat.add_zero, BFSOnCoverState.hasPing_eq, hu.2.2.1, hu.2.2.2.2.2.1]
      simp only [hdist, decide_true, Bool.true_or, Bool.and_true, decide_eq_true_eq,
        hmem_clusters_iff]
      exact ⟨j, rfl, hv⟩
    have hlev_le : (cov.cluster j).level v ≤ d :=
      ((cov.cluster j).level_le_depth v hv).trans (cov.depth_le j)
    have hreach := hwalk ((cov.cluster j).level v) v hv rfl 0 (by omega) hv_hp0
    exact hmono_hp (0 + (cov.cluster j).level v) d (by omega) le_rfl _ hreach
  have hpinged_const_ge_d : ∀ s, d ≤ s → s ≤ 4 * d → ∀ u,
      (st (base + s) u).pinged = (st (base + d) u).pinged ∧
      (st (base + s) u).hasPing = (st (base + d) u).hasPing := by
    intro s hs1 hs2 u
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs1
    clear hs1
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ihk =>
      have prev := ihk (by omega)
      have hltL : d + k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
      have hmod := hmod_all (d + k) hltL
      have hpeq : (st (base + (d + (k + 1))) u).pinged = (st (base + (d + k)) u).pinged := by
        rw [show base + (d + (k + 1)) = base + (d + k) + 1 by omega, hst_succ]
        by_cases h2 : d + k < 2 * d
        · rw [bfsOnCoverProtocol_recv_stage2a (by omega) (by omega)]
        · by_cases h3 : d + k < 3 * d
          · rw [bfsOnCoverProtocol_recv_stage2b (by omega) (by omega)]
          · rw [bfsOnCoverProtocol_recv_stage2c (by omega) (by omega)]
      refine ⟨hpeq.trans prev.1, ?_⟩
      funext t
      have him1 := himmut (d + (k + 1)) (by omega) u
      have him2 := himmut d (by omega) u
      rw [BFSOnCoverState.hasPing_eq, BFSOnCoverState.hasPing_eq, him1.2.2.1, him1.2.2.2.2.2.1,
        him2.2.2.1, him2.2.2.2.2.2.1, hpeq.trans prev.1]
  have hstage1_empty_rest : ∀ u,
      (st (base + d) u).awake = ∅ ∧ (st (base + d) u).wakeSent = ∅ ∧
      (st (base + d) u).convAcc = (fun _ ↦ ∅) ∧ (st (base + d) u).convHeard = (fun _ ↦ ∅) ∧
      (st (base + d) u).convSent = ∅ ∧ (st (base + d) u).bcastTable = (fun _ ↦ none) ∧
      (st (base + d) u).bcastSent = ∅ := by
    suffices ∀ s ≤ d, ∀ u,
        (st (base + s) u).awake = ∅ ∧ (st (base + s) u).wakeSent = ∅ ∧
        (st (base + s) u).convAcc = (fun _ ↦ ∅) ∧ (st (base + s) u).convHeard = (fun _ ↦ ∅) ∧
        (st (base + s) u).convSent = ∅ ∧ (st (base + s) u).bcastTable = (fun _ ↦ none) ∧
        (st (base + s) u).bcastSent = ∅ from this d le_rfl
    intro s
    induction s with
    | zero =>
      intro _ u
      have hu := (phaseStartInv_iff cov covOut id root p _).mp hstart u
      exact ⟨hu.2.2.2.2.2.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hu.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    | succ s ih =>
      intro hs u
      have hltL : s < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
      have hmod := hmod_all s hltL
      rw [← Nat.add_assoc, hst_succ, bfsOnCoverProtocol_recv_stage1 (by omega)]
      exact ih (by omega) u
  exact ⟨fun s hs u j ↦ (h12 s hs u j).1, fun s hs u j ↦ (h12 s hs u j).2,
    hping_root, hpinged_const_ge_d, hstage1_empty_rest⟩

/-- Stage 2a (`d ≤ s ≤ 2 * d`) invariants: wake soundness and completeness down every pinged
cluster tree, constancy of `awake`/`isAwake` during Stages 2b–2c, exact characterization at round
`base + 2 * d`, and emptiness of Stage 2b–2c working fields at round `base + 2 * d`. -/
theorem bfsOnCover_stage2a {κ d overlapBound : ℕ}
    (cov : SparseNeighborhoodCover G κ 2 d overlapBound)
    (tagOf : Fin cov.numClusters → ℕ) (htagInj : Function.Injective tagOf)
    (covOut : V → CoverOutput) {id : V → ℕ}
    (hcov1 : ∀ u : V,
      (covOut u).1 = (Finset.univ.filter fun j ↦ u ∈ (cov.cluster j).verts).image tagOf)
    (hcov2 : ∀ (u : V) (j : Fin cov.numClusters),
      (covOut u).2 (tagOf j) = (cov.cluster j).localView id u)
    (hid : Function.Injective id) (root : V) (p : ℕ)
    (hstart : PhaseStartInv cov covOut id root p
      ((bfsOnCoverProtocol d).state G id (fun v ↦ (covOut v, decide (v = root)))
        (p * bfsPhaseLen d))) :
    let inp : V → CoverOutput × Bool := fun v ↦ (covOut v, decide (v = root))
    let st := (bfsOnCoverProtocol d).state G id inp
    let base := p * bfsPhaseLen d
    (∀ k ≤ d, ∀ u j,
      (tagOf j ∈ (st (base + (d + k)) u).wakeSent →
        u ∈ (cov.cluster j).verts ∧ j ∈ pingedClusters cov root p) ∧
      ((st (base + (d + k)) u).isAwake (tagOf j) = true →
        u ∈ (cov.cluster j).verts ∧ j ∈ pingedClusters cov root p) ∧
      (j ∈ pingedClusters cov root p → u ∈ (cov.cluster j).verts →
        (cov.cluster j).level u ≤ k → (st (base + (d + k)) u).isAwake (tagOf j) = true)) ∧
    (∀ s, 2 * d ≤ s → s ≤ 4 * d → ∀ u,
      (st (base + s) u).awake = (st (base + 2 * d) u).awake ∧
      (st (base + s) u).isAwake = (st (base + 2 * d) u).isAwake) ∧
    (∀ u j, (st (base + 2 * d) u).isAwake (tagOf j) = true ↔
      u ∈ (cov.cluster j).verts ∧ j ∈ pingedClusters cov root p) ∧
    (∀ u,
      (st (base + 2 * d) u).convAcc = (fun _ ↦ ∅) ∧
      (st (base + 2 * d) u).convHeard = (fun _ ↦ ∅) ∧
      (st (base + 2 * d) u).convSent = ∅ ∧
      (st (base + 2 * d) u).bcastTable = (fun _ ↦ none) ∧
      (st (base + 2 * d) u).bcastSent = ∅) := by
  dsimp only
  have hmod_all : ∀ s < bfsPhaseLen d, (p * bfsPhaseLen d + s) % bfsPhaseLen d = s :=
    bfsPhase_mod d p
  have himmut := bfsOnCover_immut cov covOut id root p hstart
  rcases bfsOnCover_stage1 cov tagOf htagInj covOut hcov1 hcov2 hid root p hstart with
    ⟨_, hping_sound, hping_root, hpinged_const_ge_d, hstage1_empty_rest⟩
  dsimp only at *
  set inp : V → CoverOutput × Bool := fun v ↦ (covOut v, decide (v = root))
  set st := (bfsOnCoverProtocol d).state G id inp
  set base := p * bfsPhaseLen d
  have hst_succ : ∀ r v, st (r + 1) v =
      (bfsOnCoverProtocol d).recv r (st r v) ((bfsOnCoverProtocol d).inbox G id r (st r) v) :=
    fun r v ↦ KT1Protocol.state_succ _ G id inp r v
  have hmem_clusters_iff := mem_coverOut_clusters_iff hcov1
  have hawake_invar : ∀ k ≤ d, ∀ u j,
      (tagOf j ∈ (st (base + (d + k)) u).wakeSent →
        u ∈ (cov.cluster j).verts ∧ j ∈ pingedClusters cov root p) ∧
      ((st (base + (d + k)) u).isAwake (tagOf j) = true →
        u ∈ (cov.cluster j).verts ∧ j ∈ pingedClusters cov root p) ∧
      (j ∈ pingedClusters cov root p → u ∈ (cov.cluster j).verts →
        (cov.cluster j).level u ≤ k → (st (base + (d + k)) u).isAwake (tagOf j) = true) := by
    have hmono_aw : ∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ d → ∀ u,
        (st (base + (d + k₁)) u).awake ⊆ (st (base + (d + k₂)) u).awake := by
      intro k₁ k₂ hle hk₂ u
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction m with
      | zero => exact Finset.Subset.refl _
      | succ m ihm =>
        refine (ihm (by omega)).trans ?_
        have hltL : d + (k₁ + m) < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
        have hmod := hmod_all (d + (k₁ + m)) hltL
        rw [show base + (d + (k₁ + (m + 1))) = base + (d + (k₁ + m)) + 1 by omega,
          hst_succ, bfsOnCoverProtocol_recv_stage2a (by omega) (by omega)]
        exact Finset.subset_union_left
    have hsent_implies_kid : ∀ k ≤ d, ∀ j u c, c ∈ (cov.cluster j).children u →
        tagOf j ∈ (st (base + (d + k)) u).wakeSent →
        tagOf j ∈ (st (base + (d + k)) c).awake := by
      intro k
      induction k with
      | zero => intro _ j u c _ h; simp [(hstage1_empty_rest u).2.1] at h
      | succ k ihk =>
        intro hk j u c hc hmem
        have hltL : d + k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
        have hmod := hmod_all (d + k) hltL
        rw [show base + (d + (k + 1)) = base + (d + k) + 1 by omega,
          hst_succ, bfsOnCoverProtocol_recv_stage2a (by omega) (by omega)] at hmem
        simp only [Finset.mem_union, Finset.mem_filter] at hmem
        rcases hmem with hold | ⟨hmyu, haw⟩
        · exact hmono_aw k (k + 1) (Nat.le_succ k) hk c (ihk (by omega) j u c hc hold)
        · by_cases halready : tagOf j ∈ (st (base + (d + k)) u).wakeSent
          · exact hmono_aw k (k + 1) (Nat.le_succ k) hk c (ihk (by omega) j u c hc halready)
          · have ⟨hc_mem, hc_par⟩ := ((cov.cluster j).mem_children_iff u c).mp hc
            have hadj := ((cov.cluster j).child_adj_and_level hc).1
            have him_u := himmut (d + k) (by omega) u
            have him_c := himmut (d + k) (by omega) c
            have hsend : BFSOnCoverMsg.wake (tagOf j) ∈
                bfsOnCoverSendMsgs d (base + (d + k)) (st (base + (d + k)) u) (id c) := by
              rw [bfsOnCoverSendMsgs_stage2a (by omega) (by omega), Multiset.mem_filterMap]
              refine ⟨tagOf j, Finset.mem_val.mpr hmyu, ?_⟩
              have hcid : id c ∈ ((st (base + (d + k)) u).treeView (tagOf j)).childIds := by
                rw [him_u.2.2.2.1, hcov2 u j, ClusterTree.localView_childIds]
                exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
              simp [haw, halready, hcid]
            have hflat := (mem_flattenBFSMsgs_inbox_iff hid d (base + (d + k))
              (st (base + (d + k))) c (id u) _).mpr ⟨u, hadj.symm, rfl, hsend⟩
            rw [show base + (d + (k + 1)) = base + (d + k) + 1 by omega,
              hst_succ, bfsOnCoverProtocol_recv_stage2a (by omega) (by omega)]
            simp only [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_filterMap]
            refine Or.inr ⟨(id u, BFSOnCoverMsg.wake (tagOf j)), hflat, ?_⟩
            have hc_my : tagOf j ∈ (st (base + (d + k)) c).myClusters := by
              rw [him_c.2.2.1, hmem_clusters_iff]; exact ⟨j, rfl, hc_mem⟩
            have hc_pid : ((st (base + (d + k)) c).treeView (tagOf j)).parentId = some (id u) := by
              rw [him_c.2.2.2.1, hcov2 c j, ClusterTree.localView_parentId, hc_par]; rfl
            simp [hc_my, hc_pid]
    intro k
    induction k with
    | zero =>
      intro _ u j
      have him := himmut d (by omega) u
      have hrest := hstage1_empty_rest u
      refine ⟨fun h ↦ by simp [hrest.2.1] at h, fun haw ↦ ?_, fun hj hu hlev ↦ ?_⟩
      · simp only [Nat.add_zero, BFSOnCoverState.isAwake_eq, him.2.2.1, him.2.2.2.1, hrest.1,
          Finset.notMem_empty, decide_false, Bool.or_false, Bool.and_eq_true,
          decide_eq_true_eq, hmem_clusters_iff] at haw
        rcases haw.1 with ⟨j', hj', huj'⟩
        cases htagInj hj'
        exact hping_sound d le_rfl u j haw.2.2
      · have hur : u = (cov.cluster j).root := by
          by_contra hne
          obtain ⟨_, _, _, _, h⟩ := (cov.cluster j).parent_spec u hu hne
          omega
        subst hur
        have hpr := hping_root j hj
        rw [Nat.add_zero, BFSOnCoverState.isAwake_eq, him.2.2.1, him.2.2.2.1, hcov2, hpr]
        simp only [ClusterTree.localView_isRoot, decide_true, Bool.and_true, Bool.true_or,
          decide_eq_true_eq, hmem_clusters_iff]
        exact ⟨j, rfl, (cov.cluster j).root_mem⟩
    | succ k ih =>
      intro hk u j
      have hltL : d + k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
      have hmod := hmod_all (d + k) hltL
      have ih' := ih (by omega)
      have him := himmut (d + k) (by omega) u
      have him1 := himmut (d + (k + 1)) (by omega) u
      have hws : tagOf j ∈ (st (base + (d + (k + 1))) u).wakeSent →
          u ∈ (cov.cluster j).verts ∧ j ∈ pingedClusters cov root p := by
        rw [show base + (d + (k + 1)) = base + (d + k) + 1 by omega,
          hst_succ, bfsOnCoverProtocol_recv_stage2a (by omega) (by omega)]
        simp only [Finset.mem_union, Finset.mem_filter]
        rintro (hold | ⟨_, haw⟩)
        · exact (ih' u j).1 hold
        · exact (ih' u j).2.1 haw
      have haw_sound : (st (base + (d + (k + 1))) u).isAwake (tagOf j) = true →
          u ∈ (cov.cluster j).verts ∧ j ∈ pingedClusters cov root p := by
        intro haw
        rw [BFSOnCoverState.isAwake_eq,
          (hpinged_const_ge_d (d + (k + 1)) (by omega) (by omega) u).2] at haw
        simp only [him1.2.2.1, him1.2.2.2.1, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, hmem_clusters_iff] at haw
        rcases haw.1 with ⟨j', hj', huj'⟩
        cases htagInj hj'
        refine ⟨huj', ?_⟩
        rcases haw.2 with ⟨_, hhp⟩ | haw_mem
        · exact (hping_sound d le_rfl u j hhp).2
        · rw [show base + (d + (k + 1)) = base + (d + k) + 1 by omega,
            hst_succ, bfsOnCoverProtocol_recv_stage2a (by omega) (by omega)] at haw_mem
          simp only [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_filterMap] at haw_mem
          rcases haw_mem with hold | ⟨⟨sid, msg⟩, hflat, hopt⟩
          · exact ((ih' u j).2.1 (by
              rw [BFSOnCoverState.isAwake_eq, him.2.2.1]
              simp only [hold, decide_true, Bool.or_true, Bool.and_true, decide_eq_true_eq,
                hmem_clusters_iff]
              exact ⟨j, rfl, huj'⟩)).2
          · cases msg with
            | wake t =>
              dsimp only at hopt
              split_ifs at hopt with hcond
              cases Option.some.inj hopt
              rw [mem_flattenBFSMsgs_inbox_iff hid] at hflat
              rcases hflat with ⟨w, _, rfl, hmsg⟩
              rw [bfsOnCoverSendMsgs_stage2a (by omega) (by omega), Multiset.mem_filterMap] at hmsg
              rcases hmsg with ⟨t', _, hopt'⟩
              split_ifs at hopt' with hcond'
              cases BFSOnCoverMsg.wake.inj (Option.some.inj hopt')
              exact ((ih' w j).2.1 hcond'.1).2
            | ping _ => cases hopt
            | conv _ _ => cases hopt
            | bcast _ _ => cases hopt
            | join => cases hopt
      refine ⟨hws, haw_sound, fun hj hu hlev ↦ ?_⟩
      by_cases hur : u = (cov.cluster j).root
      · subst hur
        have hpr := hping_root j hj
        rw [BFSOnCoverState.isAwake_eq,
          (hpinged_const_ge_d (d + (k + 1)) (by omega) (by omega) _).2,
          him1.2.2.1, him1.2.2.2.1, hcov2, hpr]
        simp only [ClusterTree.localView_isRoot, decide_true, Bool.and_true, Bool.true_or,
          decide_eq_true_eq, hmem_clusters_iff]
        exact ⟨j, rfl, (cov.cluster j).root_mem⟩
      · obtain ⟨q, hq_mem, hq_eq, _, hq_lev⟩ := (cov.cluster j).parent_spec u hu hur
        have hq_aw : (st (base + (d + k)) q).isAwake (tagOf j) = true :=
          (ih' q j).2.2 hj hq_mem (by omega)
        have hq_ws : tagOf j ∈ (st (base + (d + (k + 1))) q).wakeSent := by
          have him_q := himmut (d + k) (by omega) q
          rw [show base + (d + (k + 1)) = base + (d + k) + 1 by omega,
            hst_succ, bfsOnCoverProtocol_recv_stage2a (by omega) (by omega)]
          simp only [Finset.mem_union, Finset.mem_filter]
          exact Or.inr ⟨by rw [him_q.2.2.1, hmem_clusters_iff]; exact ⟨j, rfl, hq_mem⟩, hq_aw⟩
        have hu_aw := hsent_implies_kid (k + 1) hk j q u
          (((cov.cluster j).mem_children_iff q u).mpr ⟨hu, hq_eq⟩) hq_ws
        rw [BFSOnCoverState.isAwake_eq, him1.2.2.1]
        simp only [hu_aw, decide_true, Bool.or_true, Bool.and_true, decide_eq_true_eq,
          hmem_clusters_iff]
        exact ⟨j, rfl, hu⟩
  have hawake_const_ge_2d : ∀ s, 2 * d ≤ s → s ≤ 4 * d → ∀ u,
      (st (base + s) u).awake = (st (base + 2 * d) u).awake ∧
      (st (base + s) u).isAwake = (st (base + 2 * d) u).isAwake := by
    intro s hs1 hs2 u
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs1
    clear hs1
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ihk =>
      have prev := ihk (by omega)
      have hltL : 2 * d + k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
      have hmod := hmod_all (2 * d + k) hltL
      have haeq : (st (base + (2 * d + (k + 1))) u).awake = (st (base + (2 * d + k)) u).awake := by
        rw [show base + (2 * d + (k + 1)) = base + (2 * d + k) + 1 by omega, hst_succ]
        by_cases h3 : 2 * d + k < 3 * d
        · rw [bfsOnCoverProtocol_recv_stage2b (by omega) (by omega)]
        · rw [bfsOnCoverProtocol_recv_stage2c (by omega) (by omega)]
      refine ⟨haeq.trans prev.1, ?_⟩
      funext t
      have him1 := himmut (2 * d + (k + 1)) (by omega) u
      have him2 := himmut (2 * d) (by omega) u
      have hp1 := (hpinged_const_ge_d (2 * d + (k + 1)) (by omega) (by omega) u).2
      have hp2 := (hpinged_const_ge_d (2 * d) (by omega) (by omega) u).2
      rw [BFSOnCoverState.isAwake_eq, BFSOnCoverState.isAwake_eq, him1.2.2.1, him1.2.2.2.1,
        him2.2.2.1, him2.2.2.2.1, hp1, hp2, haeq.trans prev.1]
  have hawake_at_2d : ∀ u j,
      (st (base + 2 * d) u).isAwake (tagOf j) = true ↔
        u ∈ (cov.cluster j).verts ∧ j ∈ pingedClusters cov root p := by
    intro u j
    have h2d : 2 * d = d + d := by ring
    rw [h2d]
    exact ⟨fun h ↦ (hawake_invar d le_rfl u j).2.1 h,
      fun ⟨hu, hj⟩ ↦ (hawake_invar d le_rfl u j).2.2 hj hu
        (((cov.cluster j).level_le_depth u hu).trans (cov.depth_le j))⟩
  have hstage2a_empty_rest : ∀ u,
      (st (base + 2 * d) u).convAcc = (fun _ ↦ ∅) ∧
      (st (base + 2 * d) u).convHeard = (fun _ ↦ ∅) ∧
      (st (base + 2 * d) u).convSent = ∅ ∧
      (st (base + 2 * d) u).bcastTable = (fun _ ↦ none) ∧
      (st (base + 2 * d) u).bcastSent = ∅ := by
    suffices ∀ k ≤ d, ∀ u,
        (st (base + (d + k)) u).convAcc = (fun _ ↦ ∅) ∧
        (st (base + (d + k)) u).convHeard = (fun _ ↦ ∅) ∧
        (st (base + (d + k)) u).convSent = ∅ ∧
        (st (base + (d + k)) u).bcastTable = (fun _ ↦ none) ∧
        (st (base + (d + k)) u).bcastSent = ∅ by
      simpa [show d + d = 2 * d by ring] using this d le_rfl
    intro k
    induction k with
    | zero =>
      intro _ u
      have h := hstage1_empty_rest u
      exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
    | succ k ihk =>
      intro hk u
      have hltL : d + k < bfsPhaseLen d := by rw [bfsPhaseLen_eq]; omega
      have hmod := hmod_all (d + k) hltL
      rw [show base + (d + (k + 1)) = base + (d + k) + 1 by omega,
        hst_succ, bfsOnCoverProtocol_recv_stage2a (by omega) (by omega)]
      exact ihk (by omega) u
  exact ⟨hawake_invar, hawake_const_ge_2d, hawake_at_2d, hstage2a_empty_rest⟩

end BFSOnCoverEarlyStages

end Papers.arxiv_2411_07011
