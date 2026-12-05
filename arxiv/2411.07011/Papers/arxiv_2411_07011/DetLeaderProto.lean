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

public import Papers.arxiv_2411_07011.DeterministicSpanner
public import Papers.arxiv_2411_07011.ProtocolCombinators
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic `KT0` Leader Election Protocol and 2-Cycle Halving (`sec:deterministicResults`)

This module defines the deterministic `KT0`-style spanner-edge leader election protocol
`detKT0LeaderProtocol` used in **Corollary `cor:deterministicLeader` (`main.tex:471-473`)** of
Dufoulon–Pandurangan–Robinson–Scquizzato, along with the combinatorial 2-cycle halving lemma
guaranteeing termination in at most `Nat.log 2 n + 1` levels (`O(D_H log n)` rounds and
`O(|E(H)| log n)` messages on any connected spanner `H` without knowing `D_H` or `n`).

## Main definitions

- `Papers.arxiv_2411_07011.DetLeaderMsg`
- `Papers.arxiv_2411_07011.LevelState`
- `Papers.arxiv_2411_07011.DetLeaderState`
- `Papers.arxiv_2411_07011.detKT0LeaderProtocol`

## Main results

- `Papers.arxiv_2411_07011.twoCycle_halving`
- `Papers.arxiv_2411_07011.mem_flattenDetLeaderMsgs_inbox_iff`
-/

public section

namespace Papers.arxiv_2411_07011

open Finset

/-! ### Combinatorial 2-Cycle Halving on Connected Fragment Graphs -/

section TwoCycleHalving

/-- Given any finite connected graph `H`, a nonempty set of active kings `A`, and a partition
assignment `king : V → V` into `A` with `∀ c ∈ A, king c = c`:
1. If `|A| = 1`, no king has any adjacent distinct king.
2. If `2 ≤ |A|`, every king `c ∈ A` has a nonempty set of adjacent distinct kings `adjKings c`;
   letting `f c` be the minimum-ID king in `adjKings c`, the promoted set
   `K' = { c ∈ A | f (f c) = c ∧ id c < id (f c) }` is nonempty and satisfies `2 * |K'| ≤ |A|`. -/
theorem twoCycle_halving {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected)
    {id : V → ℕ} (hid : Function.Injective id)
    (A : Finset V) (hAne : A.Nonempty) (king : V → V)
    (hking_mem : ∀ u, king u ∈ A) (hking_id : ∀ c ∈ A, king c = c) :
    let adjKings : V → Finset V := fun c ↦
      A.filter fun c' ↦ c' ≠ c ∧ ∃ u w : V, H.Adj u w ∧ king u = c ∧ king w = c'
    (A.card = 1 → ∀ c ∈ A, adjKings c = ∅) ∧
    (2 ≤ A.card →
      (∀ c ∈ A, (adjKings c).Nonempty) ∧
      ∀ f : V → V,
        (∀ c ∈ A, f c ∈ adjKings c ∧ ∀ c' ∈ adjKings c, id (f c) ≤ id c') →
        let K' := A.filter fun c ↦ f (f c) = c ∧ id c < id (f c)
        K'.Nonempty ∧ 2 * K'.card ≤ A.card) := by
  intro adjKings
  refine ⟨fun h1 c hc ↦ ?_, fun h2 ↦ ?_⟩
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro c' hc'
    rcases Finset.mem_filter.mp hc' with ⟨hc'A, hne, _⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    rw [ha, Finset.mem_singleton] at hc hc'A
    exact hne (hc'A.trans hc.symm)
  · have hadj_symm : ∀ c c', c ∈ A → c' ∈ adjKings c → c ∈ adjKings c' := by
      intro c c' hc hc'
      rcases Finset.mem_filter.mp hc' with ⟨_, hne, u, w, huw, hku, hkw⟩
      exact Finset.mem_filter.mpr ⟨hc, hne.symm, w, u, huw.symm, hkw, hku⟩
    have hadj_ne : ∀ c ∈ A, (adjKings c).Nonempty := by
      intro c hc
      have hex : ∃ c' ∈ A, c' ≠ c := by
        by_contra hall
        push Not at hall
        have hsub : A ⊆ {c} := fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
        have hle : A.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        omega
      rcases hex with ⟨c₁, hc₁A, hc₁ne⟩
      obtain ⟨walk⟩ := hconn c c₁
      -- Walk from `c` (with `king c = c`) to `c₁` (with `king c₁ = c₁ ≠ c`) crosses a boundary!
      have hcross : ∀ {a b : V} (p : H.Walk a b), king a = c → king b ≠ c →
          ∃ u w : V, H.Adj u w ∧ king u = c ∧ king w ≠ c := by
        intro a b p
        induction p with
        | nil => intro h1 h2; exact absurd h1 h2
        | @cons a b d hab p ih =>
          intro hka hkd
          by_cases hkb : king b = c
          · exact ih hkb hkd
          · exact ⟨a, b, hab, hka, hkb⟩
      obtain ⟨u, w, huw, hku, hkw⟩ :=
        hcross walk (hking_id c hc) (by rw [hking_id c₁ hc₁A]; exact hc₁ne)
      exact ⟨king w, Finset.mem_filter.mpr ⟨hking_mem w, hkw, u, w, huw, hku, rfl⟩⟩
    refine ⟨hadj_ne, fun f hf ↦ ?_⟩
    dsimp only
    let K' := A.filter fun c ↦ f (f c) = c ∧ id c < id (f c)
    -- Nonempty `K'`: global minimum-ID king `c* ∈ A` lies in `K'`:
    obtain ⟨c₀, hc₀A, hc₀_min⟩ := Finset.exists_min_image A id hAne
    have hfc₀_mem : f c₀ ∈ adjKings c₀ := (hf c₀ hc₀A).1
    have hfc₀A : f c₀ ∈ A := (Finset.mem_filter.mp hfc₀_mem).1
    have hfc₀_ne : f c₀ ≠ c₀ := (Finset.mem_filter.mp hfc₀_mem).2.1
    have hc₀_in_adj : c₀ ∈ adjKings (f c₀) := hadj_symm c₀ (f c₀) hc₀A hfc₀_mem
    have hffc₀ : f (f c₀) = c₀ := by
      have h1 : id (f (f c₀)) ≤ id c₀ := (hf (f c₀) hfc₀A).2 c₀ hc₀_in_adj
      have h2 : id c₀ ≤ id (f (f c₀)) :=
        hc₀_min (f (f c₀)) (Finset.mem_filter.mp (hf (f c₀) hfc₀A).1).1
      exact hid (le_antisymm h1 h2)
    have hlt₀ : id c₀ < id (f c₀) := by
      have hle : id c₀ ≤ id (f c₀) := hc₀_min (f c₀) hfc₀A
      have hne : id c₀ ≠ id (f c₀) := fun h ↦ hfc₀_ne (hid h).symm
      omega
    have hKne : K'.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨hc₀A, hffc₀, hlt₀⟩⟩
    -- Exact halving: `f` injects `K'` into `A \ K'`:
    have hf_maps : K'.image f ⊆ A \ K' := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨c, hcK, rfl⟩
      rcases Finset.mem_filter.mp hcK with ⟨hcA, hffc, hlt⟩
      have hfcA : f c ∈ A := (Finset.mem_filter.mp (hf c hcA).1).1
      refine Finset.mem_sdiff.mpr ⟨hfcA, fun hfcK ↦ ?_⟩
      have hlt2 := (Finset.mem_filter.mp hfcK).2.2
      rw [hffc] at hlt2
      omega
    have hf_inj : Set.InjOn f (K' : Set V) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have h1 := (Finset.mem_filter.mp hc₁).2.1
      have h2 := (Finset.mem_filter.mp hc₂).2.1
      rw [← h1, ← h2, heq]
    have hcard_img : (K'.image f).card = K'.card := Finset.card_image_of_injOn hf_inj
    have hsub_K : K' ⊆ A := Finset.filter_subset _ _
    have hle_diff : K'.card ≤ A.card - K'.card := by
      calc
        K'.card = (K'.image f).card := hcard_img.symm
        _ ≤ (A \ K').card := Finset.card_le_card hf_maps
        _ = A.card - K'.card := Finset.card_sdiff_of_subset hsub_K
    have hle_A : K'.card ≤ A.card := Finset.card_le_card hsub_K
    change K'.Nonempty ∧ 2 * K'.card ≤ A.card
    exact ⟨hKne, by omega⟩

end TwoCycleHalving

/-! ### Deterministic `KT0`-Style Multi-Level Leader Election Protocol on a Spanner `H` -/

section DetLeaderProtocolDef

/-- Messages exchanged by `detKT0LeaderProtocol` strictly along spanner `H`-edges. -/
inductive DetLeaderMsg where
  /-- Level-`ℓ` Voronoi flooding message carrying `(kingId, parentId)`. -/
  | flood (ℓ : ℕ) (kingId : ℕ) (parId : Option ℕ)
  /-- Level-`ℓ` upward convergecast of adjacent distinct king IDs along `T_c`. -/
  | conv (ℓ : ℕ) (adjKings : Finset ℕ)
  /-- Level-`ℓ` downward proposal broadcast `f(c)` along `T_c`. -/
  | propose (ℓ : ℕ) (targetKing : ℕ)
  /-- Level-`ℓ` cross-cluster boundary message `(myKingId, myProposal)` to other-king neighbors. -/
  | tell (ℓ : ℕ) (myKing : ℕ) (myTarget : ℕ)
  /-- Level-`ℓ` upward convergecast of reciprocity boolean `f(f(c)) = c` along `T_c`. -/
  | matchUp (ℓ : ℕ) (recip : Bool)
  /-- Level-`ℓ` downward leader announcement `leaderId` when `adjKings(c) = ∅`. -/
  | leader (ℓ : ℕ) (leaderId : ℕ)
  deriving DecidableEq

/-- Per-level local state of a vertex in `detKT0LeaderProtocol`. -/
@[ext]
structure LevelState where
  /-- Round in which this vertex joined level `ℓ` (`none` if not yet joined). -/
  joinRound : Option ℕ
  /-- Level-`ℓ` Voronoi king ID (`none` if not yet joined). -/
  king : Option ℕ
  /-- Level-`ℓ` parent ID in `T_c` (`none` for a king or before joining). -/
  par : Option ℕ
  /-- Whether this vertex already broadcast `flood` at level `ℓ`. -/
  floodSent : Bool
  /-- Discovered `T_c`-children IDs at level `ℓ` (exact for `r ≥ joinRound + 2`). -/
  children : Finset ℕ
  /-- Recorded `(nbrId, king_ℓ nbr)` pairs from level-`ℓ` `flood` messages. -/
  nbrKing : ℕ → Option ℕ
  /-- Recorded neighbor IDs from which a level-`ℓ` `flood` has arrived. -/
  nbrHeard : Finset ℕ
  /-- Accumulated adjacent distinct king IDs from `T_c`-children at level `ℓ`. -/
  convAcc : Finset ℕ
  /-- `T_c`-children from which a level-`ℓ` `conv` message arrived. -/
  convHeard : Finset ℕ
  /-- Whether this non-king vertex already sent `conv` at level `ℓ`. -/
  convSent : Bool
  /-- Proposal target `f(c)` received from `par` (or locally computed at king `c`). -/
  propTarget : Option ℕ
  /-- Whether this vertex already forwarded `propose` down `children` at level `ℓ`. -/
  propSent : Bool
  /-- Whether this vertex already sent `tell` to all other-king `H`-neighbors at level `ℓ`. -/
  tellSent : Bool
  /-- Neighbor IDs from which a level-`ℓ` `tell` arrived. -/
  tellHeard : Finset ℕ
  /-- Recorded `(senderKing, senderTarget)` pairs from level-`ℓ` `tell` messages. -/
  tellPairs : Finset (ℕ × ℕ)
  /-- Accumulated reciprocity OR from `T_c`-children at level `ℓ`. -/
  matchAcc : Bool
  /-- `T_c`-children from which a level-`ℓ` `matchUp` arrived. -/
  matchHeard : Finset ℕ
  /-- Whether this non-king vertex already sent `matchUp` at level `ℓ`. -/
  matchSent : Bool
  /-- Whether this king has already acted on its completed `matchUp` (promoted if reciprocal). -/
  promoDone : Bool
  /-- Announced unique leader ID at level `ℓ` (when `adjKings = ∅`). -/
  leaderVal : Option ℕ
  /-- Whether this vertex already forwarded `leader` down `children` at level `ℓ`. -/
  leaderSent : Bool

/-- Initial blank state for any level `ℓ ≥ 1`. -/
def LevelState.empty : LevelState where
  joinRound := none
  king := none
  par := none
  floodSent := false
  children := ∅
  nbrKing := fun _ ↦ none
  nbrHeard := ∅
  convAcc := ∅
  convHeard := ∅
  convSent := false
  propTarget := none
  propSent := false
  tellSent := false
  tellHeard := ∅
  tellPairs := ∅
  matchAcc := false
  matchHeard := ∅
  matchSent := false
  promoDone := false
  leaderVal := none
  leaderSent := false

/-- Full local state of `detKT0LeaderProtocol`. -/
@[ext]
structure DetLeaderState where
  /-- Node's own identifier. -/
  myId : ℕ
  /-- Spanner `H`-neighbor identifiers. -/
  hNbrs : Finset ℕ
  /-- Per-level Voronoi / 2-cycle state table. -/
  levels : ℕ → LevelState
  /-- Finite set of levels joined so far (bounds iteration in `send`). -/
  activeLevels : Finset ℕ
  /-- Globally discovered unique leader ID (`none` until `LEADER` arrives). -/
  globalLeader : Option ℕ

/-- Whether `ls` is a king at its level (`joinRound.isSome ∧ par = none`). -/
def LevelState.isKing (ls : LevelState) : Bool :=
  ls.joinRound.isSome && ls.par.isNone

/-- Distinct king IDs seen on direct `H`-neighbors of this node at level `ℓ`. -/
def LevelState.localOtherKings (ls : LevelState) (hNbrs : Finset ℕ) : Finset ℕ :=
  match ls.king with
  | some myK =>
    (hNbrs.val.filterMap fun w ↦
      match ls.nbrKing w with
      | some k' => if k' ≠ myK then some k' else none
      | none => none).toFinset
  | none => ∅

/-- `H`-neighbor IDs belonging to a different level-`ℓ` king. -/
def LevelState.otherKingNbrs (ls : LevelState) (hNbrs : Finset ℕ) : Finset ℕ :=
  match ls.king with
  | some myK =>
    hNbrs.filter fun w ↦
      (match ls.nbrKing w with
       | some k' => decide (k' ≠ myK)
       | none => false) = true
  | none => ∅

/-- Current aggregated adjacent distinct kings (`localOtherKings ∪ convAcc`). -/
def LevelState.ownAdjKings (ls : LevelState) (hNbrs : Finset ℕ) : Finset ℕ :=
  ls.localOtherKings hNbrs ∪ ls.convAcc

/-- Whether `ls` has finished child/neighbor discovery (`joinRound + 2 ≤ r`) and received `conv`
from all discovered `T_c`-children. -/
def LevelState.readyToConv (ls : LevelState) (r : ℕ) : Bool :=
  match ls.joinRound with
  | some t => decide (t + 2 ≤ r) && decide (ls.children ⊆ ls.convHeard)
  | none => false

/-- Known proposal target `f(c)` at level `ℓ` in round `r` (computed at king `c` once
`readyToConv r = true` and `ownAdjKings.Nonempty`, otherwise received via `propTarget`). -/
def LevelState.knownProp (ls : LevelState) (hNbrs : Finset ℕ) (r : ℕ) : Option ℕ :=
  if ls.isKing = true ∧ ls.readyToConv r = true then
    let ak := ls.ownAdjKings hNbrs
    if h : ak.Nonempty then some (ak.min' h) else none
  else ls.propTarget

/-- Known leader announcement at level `ℓ` in round `r` (computed at king `c` once
`readyToConv r = true` and `ownAdjKings = ∅`, otherwise received via `leaderVal`). -/
def LevelState.knownLeader (ls : LevelState) (myId : ℕ) (hNbrs : Finset ℕ) (r : ℕ) : Option ℕ :=
  if ls.isKing = true ∧ ls.readyToConv r = true ∧ ls.ownAdjKings hNbrs = ∅ then
    some myId
  else ls.leaderVal

/-- Whether this node saw a reciprocal boundary message `(f(c), myKing)` at level `ℓ`. -/
def LevelState.ownRecip (ls : LevelState) (hNbrs : Finset ℕ) (r : ℕ) : Bool :=
  match ls.king, ls.knownProp hNbrs r with
  | some myK, some fK => ls.matchAcc || decide ((fK, myK) ∈ ls.tellPairs)
  | _, _ => ls.matchAcc

/-- Whether `ls` is ready to send `matchUp` (or promote, if king): has `knownProp`, finished
neighbor discovery (`joinRound + 2 ≤ r`), received `tell` from all other-king `H`-neighbors, and
received `matchUp` from all `T_c`-children. -/
def LevelState.readyToMatch (ls : LevelState) (hNbrs : Finset ℕ) (r : ℕ) : Bool :=
  match ls.joinRound with
  | some t =>
    decide (t + 2 ≤ r) &&
    (ls.knownProp hNbrs r).isSome &&
    decide (ls.otherKingNbrs hNbrs ⊆ ls.tellHeard) &&
    decide (ls.children ⊆ ls.matchHeard)
  | none => false

/-- Whether king `ls` promotes to level `ℓ + 1` at round `r`: `isKing`, `readyToMatch`, not yet
promoted, `ownRecip = true`, and `myId < f(c)`. -/
def LevelState.shouldPromote (ls : LevelState) (myId : ℕ) (hNbrs : Finset ℕ) (r : ℕ) : Bool :=
  match ls.knownProp hNbrs r with
  | some fK =>
    ls.isKing && ls.readyToMatch hNbrs r && !ls.promoDone &&
    ls.ownRecip hNbrs r && decide (myId < fK)
  | none => false

/-- Flatten bundled neighbor messages into `(senderId, msg)` pairs. -/
def flattenDetLeaderMsgs (ms : Multiset (ℕ × Multiset DetLeaderMsg)) :
    Multiset (ℕ × DetLeaderMsg) :=
  ms.bind fun sm ↦ sm.2.map fun m ↦ (sm.1, m)

/-- Messages sent for a single level `ℓ` by node state `st` to neighbor `dst` in round `r`. -/
def detKT0LevelSendMsgs (r : ℕ) (st : DetLeaderState) (ℓ : ℕ) (dst : ℕ) :
    Multiset DetLeaderMsg :=
  let ls := st.levels ℓ
  let mFlood : Multiset DetLeaderMsg :=
    match ls.king with
    | some k =>
      if ls.joinRound.isSome ∧ ls.floodSent = false ∧ dst ∈ st.hNbrs then
        {DetLeaderMsg.flood ℓ k ls.par}
      else 0
    | none => 0
  let mConv : Multiset DetLeaderMsg :=
    if ls.isKing = false ∧ ls.readyToConv r = true ∧ ls.convSent = false ∧ ls.par = some dst then
      {DetLeaderMsg.conv ℓ (ls.ownAdjKings st.hNbrs)}
    else 0
  let mProp : Multiset DetLeaderMsg :=
    match ls.knownProp st.hNbrs r with
    | some fK =>
      if ls.propSent = false ∧ dst ∈ ls.children then {DetLeaderMsg.propose ℓ fK} else 0
    | none => 0
  let mTell : Multiset DetLeaderMsg :=
    match ls.king, ls.knownProp st.hNbrs r with
    | some myK, some fK =>
      if ls.joinRound.isSome ∧ ls.tellSent = false ∧
          (match ls.joinRound with | some t => decide (t + 2 ≤ r) | none => false) = true ∧
          dst ∈ ls.otherKingNbrs st.hNbrs then
        {DetLeaderMsg.tell ℓ myK fK}
      else 0
    | _, _ => 0
  let mMatch : Multiset DetLeaderMsg :=
    if ls.isKing = false ∧ ls.readyToMatch st.hNbrs r = true ∧ ls.matchSent = false ∧
        ls.par = some dst then
      {DetLeaderMsg.matchUp ℓ (ls.ownRecip st.hNbrs r)}
    else 0
  let mLeader : Multiset DetLeaderMsg :=
    match ls.knownLeader st.myId st.hNbrs r with
    | some lid =>
      if ls.leaderSent = false ∧ dst ∈ ls.children then {DetLeaderMsg.leader ℓ lid} else 0
    | none => 0
  mFlood + mConv + mProp + mTell + mMatch + mLeader

/-- Total multiset of messages sent by `st` to `dst` in round `r` across all active levels. -/
def detKT0LeaderSendMsgs (r : ℕ) (st : DetLeaderState) (dst : ℕ) : Multiset DetLeaderMsg :=
  st.activeLevels.val.bind fun ℓ ↦ detKT0LevelSendMsgs r st ℓ dst

/-- Per-level state transition at level `ℓ` in round `r` (given flattened inbox `flat` and boolean
`promotedFromPrev` indicating whether this node promoted from level `ℓ - 1` on round `r`). -/
noncomputable def updateLevelState (r : ℕ) (myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ)
    (ls : LevelState) (flat : Multiset (ℕ × DetLeaderMsg)) (promotedFromPrev : Bool) :
    LevelState :=
  let floodMsgs : Finset ℕ := (flat.filterMap fun pm ↦
    match pm.2 with
    | DetLeaderMsg.flood ℓ' k _ =>
      if ℓ' = ℓ ∧ pm.1 ∈ hNbrs then some (Nat.pair k pm.1) else none
    | _ => none).toFinset
  let newChildren : Finset ℕ := (flat.filterMap fun pm ↦
    match pm.2 with
    | DetLeaderMsg.flood ℓ' _ pid =>
      if ℓ' = ℓ ∧ pm.1 ∈ hNbrs ∧ pid = some myId then some pm.1 else none
    | _ => none).toFinset
  let newNbrKing : ℕ → Option ℕ := fun w ↦
    match ls.nbrKing w with
    | some k => some k
    | none =>
      (flat.filterMap fun pm ↦
        match pm.2 with
        | DetLeaderMsg.flood ℓ' k _ => if ℓ' = ℓ ∧ pm.1 = w ∧ w ∈ hNbrs then some k else none
        | _ => none).toList.head?
  let newNbrHeard : Finset ℕ := (flat.filterMap fun pm ↦
    match pm.2 with
    | DetLeaderMsg.flood ℓ' _ _ => if ℓ' = ℓ ∧ pm.1 ∈ hNbrs then some pm.1 else none
    | _ => none).toFinset
  let newConvAcc : Finset ℕ := ((flat.filterMap fun pm ↦
    match pm.2 with
    | DetLeaderMsg.conv ℓ' ak => if ℓ' = ℓ ∧ pm.1 ∈ hNbrs then some ak else none
    | _ => none).toFinset).biUnion id
  let newConvHeard : Finset ℕ := (flat.filterMap fun pm ↦
    match pm.2 with
    | DetLeaderMsg.conv ℓ' _ => if ℓ' = ℓ ∧ pm.1 ∈ hNbrs then some pm.1 else none
    | _ => none).toFinset
  let recProp : Option ℕ := (flat.filterMap fun pm ↦
    match pm.2 with
    | DetLeaderMsg.propose ℓ' fK => if ℓ' = ℓ ∧ ls.par = some pm.1 then some fK else none
    | _ => none).toList.head?
  let newTellHeard : Finset ℕ := (flat.filterMap fun pm ↦
    match pm.2 with
    | DetLeaderMsg.tell ℓ' _ _ => if ℓ' = ℓ ∧ pm.1 ∈ hNbrs then some pm.1 else none
    | _ => none).toFinset
  let newTellPairs : Finset (ℕ × ℕ) := (flat.filterMap fun pm ↦
    match pm.2 with
    | DetLeaderMsg.tell ℓ' k' t' => if ℓ' = ℓ ∧ pm.1 ∈ hNbrs then some (k', t') else none
    | _ => none).toFinset
  let newMatchRecip : Bool := decide (0 < (flat.filterMap fun pm ↦
    match pm.2 with
    | DetLeaderMsg.matchUp ℓ' b => if ℓ' = ℓ ∧ pm.1 ∈ hNbrs ∧ b = true then some () else none
    | _ => none).card)
  let newMatchHeard : Finset ℕ := (flat.filterMap fun pm ↦
    match pm.2 with
    | DetLeaderMsg.matchUp ℓ' _ => if ℓ' = ℓ ∧ pm.1 ∈ hNbrs then some pm.1 else none
    | _ => none).toFinset
  let recLeader : Option ℕ := (flat.filterMap fun pm ↦
    match pm.2 with
    | DetLeaderMsg.leader ℓ' lid => if ℓ' = ℓ ∧ ls.par = some pm.1 then some lid else none
    | _ => none).toList.head?
  let joinPair : Option ℕ × Option ℕ × Option ℕ :=
    match ls.joinRound with
    | some t => (some t, ls.king, ls.par)
    | none =>
      if promotedFromPrev = true then
        (some (r + 1), some myId, none)
      else if h : floodMsgs.Nonempty then
        let best := Nat.unpair (floodMsgs.min' h)
        (some (r + 1), some best.1, some best.2)
      else (none, none, none)
  let propTarget' : Option ℕ :=
    match ls.propTarget with
    | some fK => some fK
    | none =>
      match ls.knownProp hNbrs r with
      | some fK => some fK
      | none => recProp
  let leaderVal' : Option ℕ :=
    match ls.leaderVal with
    | some lid => some lid
    | none =>
      match ls.knownLeader myId hNbrs r with
      | some lid => some lid
      | none => recLeader
  let tellReady : Bool :=
    ls.king.isSome && (ls.knownProp hNbrs r).isSome &&
      (match ls.joinRound with | some t => decide (t + 2 ≤ r) | none => false)
  { joinRound := joinPair.1
    king := joinPair.2.1
    par := joinPair.2.2
    floodSent := ls.floodSent || ls.joinRound.isSome
    children := ls.children ∪ newChildren
    nbrKing := newNbrKing
    nbrHeard := ls.nbrHeard ∪ newNbrHeard
    convAcc := ls.convAcc ∪ newConvAcc
    convHeard := ls.convHeard ∪ newConvHeard
    convSent := ls.convSent || (ls.isKing = false && ls.readyToConv r)
    propTarget := propTarget'
    propSent := ls.propSent || (ls.knownProp hNbrs r).isSome
    tellSent := ls.tellSent || tellReady
    tellHeard := ls.tellHeard ∪ newTellHeard
    tellPairs := ls.tellPairs ∪ newTellPairs
    matchAcc := ls.matchAcc || newMatchRecip
    matchHeard := ls.matchHeard ∪ newMatchHeard
    matchSent := ls.matchSent || (ls.isKing = false && ls.readyToMatch hNbrs r)
    promoDone := ls.promoDone || ls.shouldPromote myId hNbrs r
    leaderVal := leaderVal'
    leaderSent := ls.leaderSent || (ls.knownLeader myId hNbrs r).isSome }

/-- Deterministic `KT0`-style leader election protocol running strictly on spanner `H`-edges
(input `hNbrs : Finset ℕ`, output `Bool` indicating whether this vertex is the elected leader). -/
noncomputable def detKT0LeaderProtocol :
    KT1Protocol (Finset ℕ) DetLeaderState (Multiset DetLeaderMsg) Bool where
  init myId _ hNbrs :=
    { myId := myId
      hNbrs := hNbrs
      levels := fun ℓ ↦
        if ℓ = 0 then
          { LevelState.empty with joinRound := some 0, king := some myId, par := none }
        else LevelState.empty
      activeLevels := {0}
      globalLeader := none }
  send r st dst :=
    let msgs := detKT0LeaderSendMsgs r st dst
    if msgs.card = 0 then none else some msgs
  recv r st ms :=
    let flat := flattenDetLeaderMsgs ms
    let promoLevels : Finset ℕ :=
      (st.activeLevels.filter fun ℓ ↦ (st.levels ℓ).shouldPromote st.myId st.hNbrs r = true).image
        (· + 1)
    let floodLevels : Finset ℕ := (flat.filterMap fun pm ↦
      match pm.2 with
      | DetLeaderMsg.flood ℓ _ _ => if pm.1 ∈ st.hNbrs then some ℓ else none
      | _ => none).toFinset
    let levels' : ℕ → LevelState := fun ℓ ↦
      let promoted : Bool :=
        match ℓ with
        | 0 => false
        | ℓ' + 1 => (st.levels ℓ').shouldPromote st.myId st.hNbrs r
      updateLevelState r st.myId st.hNbrs ℓ (st.levels ℓ) flat promoted
    let active' := st.activeLevels ∪ promoLevels ∪ floodLevels
    let leaderFromLevels : Option ℕ :=
      (active'.val.filterMap fun ℓ ↦ (levels' ℓ).leaderVal).toList.head?
    let globalLeader' : Option ℕ :=
      match st.globalLeader with
      | some lid => some lid
      | none => leaderFromLevels
    { st with
      levels := levels'
      activeLevels := active'
      globalLeader := globalLeader' }
  output st := decide (st.globalLeader = some st.myId)

lemma detKT0LeaderProtocol_init (m : ℕ) (n : Finset ℕ) (hNbrs : Finset ℕ) :
    detKT0LeaderProtocol.init m n hNbrs =
      { myId := m, hNbrs := hNbrs,
        levels := fun ℓ ↦
          if ℓ = 0 then
            { LevelState.empty with joinRound := some 0, king := some m, par := none }
          else LevelState.empty,
        activeLevels := {0}, globalLeader := none } := by rfl

lemma detKT0LeaderProtocol_send (r : ℕ) (st : DetLeaderState) (dst : ℕ) :
    detKT0LeaderProtocol.send r st dst =
      let msgs := detKT0LeaderSendMsgs r st dst
      if msgs.card = 0 then none else some msgs := by rfl

lemma detKT0LeaderProtocol_output (st : DetLeaderState) :
    detKT0LeaderProtocol.output st = decide (st.globalLeader = some st.myId) := by rfl

/-- Extraction lemma for flattened messages in `detKT0LeaderProtocol`. -/
lemma mem_flattenDetLeaderMsgs_inbox_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id)
    (r : ℕ) (st : V → DetLeaderState) (u : V) (sid : ℕ) (msg : DetLeaderMsg) :
    (sid, msg) ∈ flattenDetLeaderMsgs (detKT0LeaderProtocol.inbox G id r st u) ↔
      ∃ w : V, G.Adj u w ∧ id w = sid ∧ msg ∈ detKT0LeaderSendMsgs r (st w) (id u) := by
  simp only [flattenDetLeaderMsgs, Multiset.mem_bind, Multiset.mem_map]
  constructor
  · rintro ⟨⟨k, msgs⟩, hin, m', hm', heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [KT1Protocol.mem_inbox_iff] at hin
    rcases hin with ⟨w, hadj, rfl, hsend⟩
    simp only [detKT0LeaderProtocol_send] at hsend
    split_ifs at hsend with h0
    have hms := Option.some.inj hsend
    exact ⟨w, hadj, rfl, hms ▸ hm'⟩
  · rintro ⟨w, hadj, rfl, hmem⟩
    have hne0 : (detKT0LeaderSendMsgs r (st w) (id u)).card ≠ 0 := by
      intro h0
      exact Multiset.notMem_zero msg (Multiset.card_eq_zero.mp h0 ▸ hmem)
    refine ⟨(id w, detKT0LeaderSendMsgs r (st w) (id u)), ?_, msg, hmem, rfl⟩
    rw [KT1Protocol.mem_inbox_iff_of_injective _ G hid]
    refine ⟨hadj, ?_⟩
    simp [detKT0LeaderProtocol_send, hne0]

/-! ### Equation, Message-Membership, and Transition Lemmas for `detKT0LeaderProtocol` -/

lemma LevelState.empty_eq : LevelState.empty =
    { joinRound := none, king := none, par := none, floodSent := false, children := ∅,
      nbrKing := fun _ ↦ none, nbrHeard := ∅, convAcc := ∅, convHeard := ∅, convSent := false,
      propTarget := none, propSent := false, tellSent := false, tellHeard := ∅, tellPairs := ∅,
      matchAcc := false, matchHeard := ∅, matchSent := false, promoDone := false,
      leaderVal := none, leaderSent := false } := by rfl

lemma LevelState.isKing_eq (ls : LevelState) :
    ls.isKing = (ls.joinRound.isSome && ls.par.isNone) := by rfl

lemma LevelState.localOtherKings_eq (ls : LevelState) (hNbrs : Finset ℕ) :
    ls.localOtherKings hNbrs =
      match ls.king with
      | some myK =>
        (hNbrs.val.filterMap fun w ↦
          match ls.nbrKing w with
          | some k' => if k' ≠ myK then some k' else none
          | none => none).toFinset
      | none => ∅ := by rfl

lemma mem_localOtherKings_iff (ls : LevelState) (hNbrs : Finset ℕ) (k' : ℕ) :
    k' ∈ ls.localOtherKings hNbrs ↔
      ∃ myK w, ls.king = some myK ∧ w ∈ hNbrs ∧ ls.nbrKing w = some k' ∧ k' ≠ myK := by
  rw [LevelState.localOtherKings_eq]
  cases hk : ls.king with
  | none => simp
  | some myK =>
    simp only [Multiset.mem_toFinset, Multiset.mem_filterMap, Finset.mem_val]
    constructor
    · rintro ⟨w, hw, hopt⟩
      cases hnk : ls.nbrKing w with
      | none => simp [hnk] at hopt
      | some k'' =>
        simp only [hnk] at hopt
        split_ifs at hopt with hne
        cases Option.some.inj hopt
        exact ⟨myK, w, rfl, hw, hnk, hne⟩
    · rintro ⟨_, w, hmy, hw, hnk, hne⟩
      cases Option.some.inj hmy
      exact ⟨w, hw, by simp [hnk, hne]⟩

lemma mem_otherKingNbrs_iff (ls : LevelState) (hNbrs : Finset ℕ) (w : ℕ) :
    w ∈ ls.otherKingNbrs hNbrs ↔
      ∃ myK k', ls.king = some myK ∧ w ∈ hNbrs ∧ ls.nbrKing w = some k' ∧ k' ≠ myK := by
  unfold LevelState.otherKingNbrs
  cases hk : ls.king with
  | none => simp
  | some myK =>
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, hcond⟩
      cases hnk : ls.nbrKing w with
      | none => simp [hnk] at hcond
      | some k' =>
        simp only [hnk, decide_eq_true_eq] at hcond
        exact ⟨myK, k', rfl, hw, rfl, hcond⟩
    · rintro ⟨_, k', hmy, hw, hnk, hne⟩
      cases Option.some.inj hmy
      exact ⟨hw, by simp [hnk, hne]⟩

lemma LevelState.ownAdjKings_eq (ls : LevelState) (hNbrs : Finset ℕ) :
    ls.ownAdjKings hNbrs = ls.localOtherKings hNbrs ∪ ls.convAcc := by rfl

lemma LevelState.readyToConv_eq (ls : LevelState) (r : ℕ) :
    ls.readyToConv r =
      match ls.joinRound with
      | some t => decide (t + 2 ≤ r) && decide (ls.children ⊆ ls.convHeard)
      | none => false := by rfl

lemma LevelState.knownProp_eq (ls : LevelState) (hNbrs : Finset ℕ) (r : ℕ) :
    ls.knownProp hNbrs r =
      if ls.isKing = true ∧ ls.readyToConv r = true then
        let ak := ls.ownAdjKings hNbrs
        if h : ak.Nonempty then some (ak.min' h) else none
      else ls.propTarget := by rfl

lemma LevelState.knownLeader_eq (ls : LevelState) (myId : ℕ) (hNbrs : Finset ℕ) (r : ℕ) :
    ls.knownLeader myId hNbrs r =
      if ls.isKing = true ∧ ls.readyToConv r = true ∧ ls.ownAdjKings hNbrs = ∅ then
        some myId
      else ls.leaderVal := by rfl

lemma LevelState.ownRecip_eq (ls : LevelState) (hNbrs : Finset ℕ) (r : ℕ) :
    ls.ownRecip hNbrs r =
      match ls.king, ls.knownProp hNbrs r with
      | some myK, some fK => ls.matchAcc || decide ((fK, myK) ∈ ls.tellPairs)
      | _, _ => ls.matchAcc := by rfl

lemma LevelState.readyToMatch_eq (ls : LevelState) (hNbrs : Finset ℕ) (r : ℕ) :
    ls.readyToMatch hNbrs r =
      match ls.joinRound with
      | some t =>
        decide (t + 2 ≤ r) &&
        (ls.knownProp hNbrs r).isSome &&
        decide (ls.otherKingNbrs hNbrs ⊆ ls.tellHeard) &&
        decide (ls.children ⊆ ls.matchHeard)
      | none => false := by rfl

lemma LevelState.shouldPromote_eq (ls : LevelState) (myId : ℕ) (hNbrs : Finset ℕ) (r : ℕ) :
    ls.shouldPromote myId hNbrs r =
      match ls.knownProp hNbrs r with
      | some fK =>
        ls.isKing && ls.readyToMatch hNbrs r && !ls.promoDone &&
        ls.ownRecip hNbrs r && decide (myId < fK)
      | none => false := by rfl

private lemma mem_detKT0LevelSendMsgs_iff (r : ℕ) (st : DetLeaderState) (ℓ dst : ℕ)
    (m : DetLeaderMsg) :
    m ∈ detKT0LevelSendMsgs r st ℓ dst ↔
      (∃ k, (st.levels ℓ).king = some k ∧ (st.levels ℓ).joinRound.isSome ∧
        (st.levels ℓ).floodSent = false ∧ dst ∈ st.hNbrs ∧
        m = DetLeaderMsg.flood ℓ k (st.levels ℓ).par) ∨
      ((st.levels ℓ).isKing = false ∧ (st.levels ℓ).readyToConv r = true ∧
        (st.levels ℓ).convSent = false ∧ (st.levels ℓ).par = some dst ∧
        m = DetLeaderMsg.conv ℓ ((st.levels ℓ).ownAdjKings st.hNbrs)) ∨
      (∃ fK, (st.levels ℓ).knownProp st.hNbrs r = some fK ∧
        (st.levels ℓ).propSent = false ∧ dst ∈ (st.levels ℓ).children ∧
        m = DetLeaderMsg.propose ℓ fK) ∨
      (∃ myK fK, (st.levels ℓ).king = some myK ∧ (st.levels ℓ).knownProp st.hNbrs r = some fK ∧
        (st.levels ℓ).joinRound.isSome ∧ (st.levels ℓ).tellSent = false ∧
        (match (st.levels ℓ).joinRound with | some jt => decide (jt + 2 ≤ r) | none => false) =
          true ∧
        dst ∈ (st.levels ℓ).otherKingNbrs st.hNbrs ∧ m = DetLeaderMsg.tell ℓ myK fK) ∨
      ((st.levels ℓ).isKing = false ∧ (st.levels ℓ).readyToMatch st.hNbrs r = true ∧
        (st.levels ℓ).matchSent = false ∧ (st.levels ℓ).par = some dst ∧
        m = DetLeaderMsg.matchUp ℓ ((st.levels ℓ).ownRecip st.hNbrs r)) ∨
      (∃ lid, (st.levels ℓ).knownLeader st.myId st.hNbrs r = some lid ∧
        (st.levels ℓ).leaderSent = false ∧ dst ∈ (st.levels ℓ).children ∧
        m = DetLeaderMsg.leader ℓ lid) := by
  unfold detKT0LevelSendMsgs
  set ls := st.levels ℓ
  simp only [Multiset.mem_add, or_assoc]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))))
  · cases hk : ls.king with
    | none => simp
    | some k0 =>
      split_ifs with hc
      · simp [hc]
      · simp only [Multiset.notMem_zero, false_iff, not_exists, Option.some.injEq]
        rintro k ⟨rfl, h1, h2, h3, _⟩; exact hc ⟨h1, h2, h3⟩
  · split_ifs with hc
    · simp [hc]
    · simp only [Multiset.notMem_zero, false_iff]
      rintro ⟨h1, h2, h3, h4, _⟩; exact hc ⟨h1, h2, h3, h4⟩
  · cases hp : ls.knownProp st.hNbrs r with
    | none => simp
    | some f0 =>
      split_ifs with hc
      · simp [hc]
      · simp only [Multiset.notMem_zero, false_iff, not_exists, Option.some.injEq]
        rintro fK ⟨rfl, h1, h2, _⟩; exact hc ⟨h1, h2⟩
  · cases hk : ls.king with
    | none => simp
    | some k0 =>
      cases hp : ls.knownProp st.hNbrs r with
      | none => simp
      | some f0 =>
        split_ifs with hc
        · simp [hc]
        · simp only [Multiset.notMem_zero, false_iff, not_exists, Option.some.injEq]
          rintro myK fK ⟨rfl, rfl, h1, h2, h3, h4, _⟩; exact hc ⟨h1, h2, h3, h4⟩
  · split_ifs with hc
    · simp [hc]
    · simp only [Multiset.notMem_zero, false_iff]
      rintro ⟨h1, h2, h3, h4, _⟩; exact hc ⟨h1, h2, h3, h4⟩
  · cases hl : ls.knownLeader st.myId st.hNbrs r with
    | none => simp
    | some l0 =>
      split_ifs with hc
      · simp [hc]
      · simp only [Multiset.notMem_zero, false_iff, not_exists, Option.some.injEq]
        rintro lid ⟨rfl, h1, h2, _⟩; exact hc ⟨h1, h2⟩

lemma mem_detKT0LevelSendMsgs_flood_iff (r : ℕ) (st : DetLeaderState) (ℓ dst ℓ' k : ℕ)
    (pid : Option ℕ) :
    DetLeaderMsg.flood ℓ' k pid ∈ detKT0LevelSendMsgs r st ℓ dst ↔
      ℓ' = ℓ ∧ (st.levels ℓ).king = some k ∧ (st.levels ℓ).joinRound.isSome ∧
      (st.levels ℓ).floodSent = false ∧ dst ∈ st.hNbrs ∧ pid = (st.levels ℓ).par := by
  rw [mem_detKT0LevelSendMsgs_iff]
  simp only [DetLeaderMsg.flood.injEq, reduceCtorEq, and_false, exists_false, or_false]
  constructor
  · rintro ⟨k0, h1, h2, h3, h4, rfl, rfl, rfl⟩; exact ⟨rfl, h1, h2, h3, h4, rfl⟩
  · rintro ⟨rfl, h1, h2, h3, h4, rfl⟩; exact ⟨k, h1, h2, h3, h4, rfl, rfl, rfl⟩

lemma mem_detKT0LevelSendMsgs_conv_iff (r : ℕ) (st : DetLeaderState) (ℓ dst ℓ' : ℕ)
    (ak : Finset ℕ) :
    DetLeaderMsg.conv ℓ' ak ∈ detKT0LevelSendMsgs r st ℓ dst ↔
      ℓ' = ℓ ∧ (st.levels ℓ).isKing = false ∧ (st.levels ℓ).readyToConv r = true ∧
      (st.levels ℓ).convSent = false ∧ (st.levels ℓ).par = some dst ∧
      ak = (st.levels ℓ).ownAdjKings st.hNbrs := by
  rw [mem_detKT0LevelSendMsgs_iff]
  simp only [DetLeaderMsg.conv.injEq, reduceCtorEq, and_false, exists_false, false_or, or_false]
  tauto

lemma mem_detKT0LevelSendMsgs_propose_iff (r : ℕ) (st : DetLeaderState) (ℓ dst ℓ' fK : ℕ) :
    DetLeaderMsg.propose ℓ' fK ∈ detKT0LevelSendMsgs r st ℓ dst ↔
      ℓ' = ℓ ∧ (st.levels ℓ).knownProp st.hNbrs r = some fK ∧
      (st.levels ℓ).propSent = false ∧ dst ∈ (st.levels ℓ).children := by
  rw [mem_detKT0LevelSendMsgs_iff]
  simp only [DetLeaderMsg.propose.injEq, reduceCtorEq, and_false, exists_false, false_or, or_false]
  constructor
  · rintro ⟨f0, h1, h2, h3, rfl, rfl⟩; exact ⟨rfl, h1, h2, h3⟩
  · rintro ⟨rfl, h1, h2, h3⟩; exact ⟨fK, h1, h2, h3, rfl, rfl⟩

lemma mem_detKT0LevelSendMsgs_tell_iff (r : ℕ) (st : DetLeaderState) (ℓ dst ℓ' k t : ℕ) :
    DetLeaderMsg.tell ℓ' k t ∈ detKT0LevelSendMsgs r st ℓ dst ↔
      ℓ' = ℓ ∧ (st.levels ℓ).king = some k ∧ (st.levels ℓ).knownProp st.hNbrs r = some t ∧
      (st.levels ℓ).joinRound.isSome ∧ (st.levels ℓ).tellSent = false ∧
      (match (st.levels ℓ).joinRound with | some jt => decide (jt + 2 ≤ r) | none => false) = true ∧
      dst ∈ (st.levels ℓ).otherKingNbrs st.hNbrs := by
  rw [mem_detKT0LevelSendMsgs_iff]
  simp only [DetLeaderMsg.tell.injEq, reduceCtorEq, and_false, exists_false, false_or, or_false]
  constructor
  · rintro ⟨k0, t0, h1, h2, h3, h4, h5, h6, rfl, rfl, rfl⟩; exact ⟨rfl, h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨rfl, h1, h2, h3, h4, h5, h6⟩; exact ⟨k, t, h1, h2, h3, h4, h5, h6, rfl, rfl, rfl⟩

lemma mem_detKT0LevelSendMsgs_matchUp_iff (r : ℕ) (st : DetLeaderState) (ℓ dst ℓ' : ℕ)
    (b : Bool) :
    DetLeaderMsg.matchUp ℓ' b ∈ detKT0LevelSendMsgs r st ℓ dst ↔
      ℓ' = ℓ ∧ (st.levels ℓ).isKing = false ∧ (st.levels ℓ).readyToMatch st.hNbrs r = true ∧
      (st.levels ℓ).matchSent = false ∧ (st.levels ℓ).par = some dst ∧
      b = (st.levels ℓ).ownRecip st.hNbrs r := by
  rw [mem_detKT0LevelSendMsgs_iff]
  simp only [DetLeaderMsg.matchUp.injEq, reduceCtorEq, and_false, exists_false, false_or, or_false]
  tauto

lemma mem_detKT0LevelSendMsgs_leader_iff (r : ℕ) (st : DetLeaderState) (ℓ dst ℓ' lid : ℕ) :
    DetLeaderMsg.leader ℓ' lid ∈ detKT0LevelSendMsgs r st ℓ dst ↔
      ℓ' = ℓ ∧ (st.levels ℓ).knownLeader st.myId st.hNbrs r = some lid ∧
      (st.levels ℓ).leaderSent = false ∧ dst ∈ (st.levels ℓ).children := by
  rw [mem_detKT0LevelSendMsgs_iff]
  simp only [DetLeaderMsg.leader.injEq, reduceCtorEq, and_false, exists_false, false_or]
  constructor
  · rintro ⟨l0, h1, h2, h3, rfl, rfl⟩; exact ⟨rfl, h1, h2, h3⟩
  · rintro ⟨rfl, h1, h2, h3⟩; exact ⟨lid, h1, h2, h3, rfl, rfl⟩

lemma detKT0LevelSendMsgs_ne_zero_elim (r : ℕ) (st : DetLeaderState) (ℓ dst : ℕ)
    (hne : detKT0LevelSendMsgs r st ℓ dst ≠ 0) :
    ((st.levels ℓ).king.isSome ∧ (st.levels ℓ).joinRound.isSome ∧
      (st.levels ℓ).floodSent = false ∧ dst ∈ st.hNbrs) ∨
    ((st.levels ℓ).isKing = false ∧ (st.levels ℓ).readyToConv r = true ∧
      (st.levels ℓ).convSent = false ∧ (st.levels ℓ).par = some dst) ∨
    (((st.levels ℓ).knownProp st.hNbrs r).isSome ∧ (st.levels ℓ).propSent = false ∧
      dst ∈ (st.levels ℓ).children) ∨
    ((st.levels ℓ).king.isSome ∧ ((st.levels ℓ).knownProp st.hNbrs r).isSome ∧
      (st.levels ℓ).joinRound.isSome ∧ (st.levels ℓ).tellSent = false ∧
      (match (st.levels ℓ).joinRound with | some jt => decide (jt + 2 ≤ r) | none => false) = true ∧
      dst ∈ (st.levels ℓ).otherKingNbrs st.hNbrs) ∨
    ((st.levels ℓ).isKing = false ∧ (st.levels ℓ).readyToMatch st.hNbrs r = true ∧
      (st.levels ℓ).matchSent = false ∧ (st.levels ℓ).par = some dst) ∨
    (((st.levels ℓ).knownLeader st.myId st.hNbrs r).isSome ∧ (st.levels ℓ).leaderSent = false ∧
      dst ∈ (st.levels ℓ).children) := by
  obtain ⟨msg, hmsg⟩ := Multiset.exists_mem_of_ne_zero hne
  cases msg with
  | flood ℓ' k pid =>
    have h := (mem_detKT0LevelSendMsgs_flood_iff r st ℓ dst ℓ' k pid).mp hmsg
    exact Or.inl ⟨by simp [h.2.1], h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  | conv ℓ' ak =>
    have h := (mem_detKT0LevelSendMsgs_conv_iff r st ℓ dst ℓ' ak).mp hmsg
    exact Or.inr (Or.inl ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
  | propose ℓ' fK =>
    have h := (mem_detKT0LevelSendMsgs_propose_iff r st ℓ dst ℓ' fK).mp hmsg
    exact Or.inr (Or.inr (Or.inl ⟨by simp [h.2.1], h.2.2.1, h.2.2.2⟩))
  | tell ℓ' k t =>
    have h := (mem_detKT0LevelSendMsgs_tell_iff r st ℓ dst ℓ' k t).mp hmsg
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by simp [h.2.1], by simp [h.2.2.1], h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)))
  | matchUp ℓ' b =>
    have h := (mem_detKT0LevelSendMsgs_matchUp_iff r st ℓ dst ℓ' b).mp hmsg
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩))))
  | leader ℓ' lid =>
    have h := (mem_detKT0LevelSendMsgs_leader_iff r st ℓ dst ℓ' lid).mp hmsg
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [h.2.1], h.2.2.1, h.2.2.2⟩))))

lemma mem_detKT0LeaderSendMsgs_iff (r : ℕ) (st : DetLeaderState) (dst : ℕ) (m : DetLeaderMsg) :
    m ∈ detKT0LeaderSendMsgs r st dst ↔
      ∃ ℓ ∈ st.activeLevels, m ∈ detKT0LevelSendMsgs r st ℓ dst := by
  simp [detKT0LeaderSendMsgs]

lemma mem_detKT0LeaderSendMsgs_flood_iff (r : ℕ) (st : DetLeaderState) (dst ℓ k : ℕ)
    (pid : Option ℕ) :
    DetLeaderMsg.flood ℓ k pid ∈ detKT0LeaderSendMsgs r st dst ↔
      ℓ ∈ st.activeLevels ∧ (st.levels ℓ).king = some k ∧ (st.levels ℓ).joinRound.isSome ∧
      (st.levels ℓ).floodSent = false ∧ dst ∈ st.hNbrs ∧ pid = (st.levels ℓ).par := by
  rw [mem_detKT0LeaderSendMsgs_iff]
  simp only [mem_detKT0LevelSendMsgs_flood_iff]
  constructor
  · rintro ⟨ℓ', hact, rfl, h⟩; exact ⟨hact, h⟩
  · rintro ⟨hact, h⟩; exact ⟨ℓ, hact, rfl, h⟩

lemma mem_detKT0LeaderSendMsgs_conv_iff (r : ℕ) (st : DetLeaderState) (dst ℓ : ℕ)
    (ak : Finset ℕ) :
    DetLeaderMsg.conv ℓ ak ∈ detKT0LeaderSendMsgs r st dst ↔
      ℓ ∈ st.activeLevels ∧ (st.levels ℓ).isKing = false ∧ (st.levels ℓ).readyToConv r = true ∧
      (st.levels ℓ).convSent = false ∧ (st.levels ℓ).par = some dst ∧
      ak = (st.levels ℓ).ownAdjKings st.hNbrs := by
  rw [mem_detKT0LeaderSendMsgs_iff]
  simp only [mem_detKT0LevelSendMsgs_conv_iff]
  constructor
  · rintro ⟨ℓ', hact, rfl, h⟩; exact ⟨hact, h⟩
  · rintro ⟨hact, h⟩; exact ⟨ℓ, hact, rfl, h⟩

lemma mem_detKT0LeaderSendMsgs_propose_iff (r : ℕ) (st : DetLeaderState) (dst ℓ fK : ℕ) :
    DetLeaderMsg.propose ℓ fK ∈ detKT0LeaderSendMsgs r st dst ↔
      ℓ ∈ st.activeLevels ∧ (st.levels ℓ).knownProp st.hNbrs r = some fK ∧
      (st.levels ℓ).propSent = false ∧ dst ∈ (st.levels ℓ).children := by
  rw [mem_detKT0LeaderSendMsgs_iff]
  simp only [mem_detKT0LevelSendMsgs_propose_iff]
  constructor
  · rintro ⟨ℓ', hact, rfl, h⟩; exact ⟨hact, h⟩
  · rintro ⟨hact, h⟩; exact ⟨ℓ, hact, rfl, h⟩

lemma mem_detKT0LeaderSendMsgs_tell_iff (r : ℕ) (st : DetLeaderState) (dst ℓ k t : ℕ) :
    DetLeaderMsg.tell ℓ k t ∈ detKT0LeaderSendMsgs r st dst ↔
      ℓ ∈ st.activeLevels ∧ (st.levels ℓ).king = some k ∧
      (st.levels ℓ).knownProp st.hNbrs r = some t ∧ (st.levels ℓ).joinRound.isSome ∧
      (st.levels ℓ).tellSent = false ∧
      (match (st.levels ℓ).joinRound with | some jt => decide (jt + 2 ≤ r) | none => false) = true ∧
      dst ∈ (st.levels ℓ).otherKingNbrs st.hNbrs := by
  rw [mem_detKT0LeaderSendMsgs_iff]
  simp only [mem_detKT0LevelSendMsgs_tell_iff]
  constructor
  · rintro ⟨ℓ', hact, rfl, h⟩; exact ⟨hact, h⟩
  · rintro ⟨hact, h⟩; exact ⟨ℓ, hact, rfl, h⟩

lemma mem_detKT0LeaderSendMsgs_matchUp_iff (r : ℕ) (st : DetLeaderState) (dst ℓ : ℕ) (b : Bool) :
    DetLeaderMsg.matchUp ℓ b ∈ detKT0LeaderSendMsgs r st dst ↔
      ℓ ∈ st.activeLevels ∧ (st.levels ℓ).isKing = false ∧
      (st.levels ℓ).readyToMatch st.hNbrs r = true ∧ (st.levels ℓ).matchSent = false ∧
      (st.levels ℓ).par = some dst ∧ b = (st.levels ℓ).ownRecip st.hNbrs r := by
  rw [mem_detKT0LeaderSendMsgs_iff]
  simp only [mem_detKT0LevelSendMsgs_matchUp_iff]
  constructor
  · rintro ⟨ℓ', hact, rfl, h⟩; exact ⟨hact, h⟩
  · rintro ⟨hact, h⟩; exact ⟨ℓ, hact, rfl, h⟩

lemma mem_detKT0LeaderSendMsgs_leader_iff (r : ℕ) (st : DetLeaderState) (dst ℓ lid : ℕ) :
    DetLeaderMsg.leader ℓ lid ∈ detKT0LeaderSendMsgs r st dst ↔
      ℓ ∈ st.activeLevels ∧ (st.levels ℓ).knownLeader st.myId st.hNbrs r = some lid ∧
      (st.levels ℓ).leaderSent = false ∧ dst ∈ (st.levels ℓ).children := by
  rw [mem_detKT0LeaderSendMsgs_iff]
  simp only [mem_detKT0LevelSendMsgs_leader_iff]
  constructor
  · rintro ⟨ℓ', hact, rfl, h⟩; exact ⟨hact, h⟩
  · rintro ⟨hact, h⟩; exact ⟨ℓ, hact, rfl, h⟩

lemma detKT0LeaderProtocol_recv_myId (r : ℕ) (st : DetLeaderState)
    (ms : Multiset (ℕ × Multiset DetLeaderMsg)) :
    (detKT0LeaderProtocol.recv r st ms).myId = st.myId := by rfl

lemma detKT0LeaderProtocol_recv_hNbrs (r : ℕ) (st : DetLeaderState)
    (ms : Multiset (ℕ × Multiset DetLeaderMsg)) :
    (detKT0LeaderProtocol.recv r st ms).hNbrs = st.hNbrs := by rfl

lemma detKT0LeaderProtocol_recv_levels (r : ℕ) (st : DetLeaderState)
    (ms : Multiset (ℕ × Multiset DetLeaderMsg)) (ℓ : ℕ) :
    (detKT0LeaderProtocol.recv r st ms).levels ℓ =
      updateLevelState r st.myId st.hNbrs ℓ (st.levels ℓ) (flattenDetLeaderMsgs ms)
        (match ℓ with
         | 0 => false
         | ℓ' + 1 => (st.levels ℓ').shouldPromote st.myId st.hNbrs r) := by rfl

lemma mem_detKT0LeaderProtocol_recv_activeLevels_iff (r : ℕ) (st : DetLeaderState)
    (ms : Multiset (ℕ × Multiset DetLeaderMsg)) (ℓ : ℕ) :
    ℓ ∈ (detKT0LeaderProtocol.recv r st ms).activeLevels ↔
      ℓ ∈ st.activeLevels ∨
      (∃ ℓ' ∈ st.activeLevels, (st.levels ℓ').shouldPromote st.myId st.hNbrs r = true ∧
        ℓ = ℓ' + 1) ∨
      (∃ sid k pid,
        sid ∈ st.hNbrs ∧ (sid, DetLeaderMsg.flood ℓ k pid) ∈ flattenDetLeaderMsgs ms) := by
  dsimp only [detKT0LeaderProtocol]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Multiset.mem_toFinset,
    Multiset.mem_filterMap]
  constructor
  · rintro ((h1 | ⟨ℓ', ⟨hact, hsp⟩, rfl⟩) | ⟨⟨sid, msg⟩, hflat, hopt⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨ℓ', hact, hsp, rfl⟩)
    · cases msg with
      | flood ℓ' k pid =>
        dsimp only at hopt; split_ifs at hopt with hhn
        cases Option.some.inj hopt
        exact Or.inr (Or.inr ⟨sid, k, pid, hhn, hflat⟩)
      | conv _ _ => cases hopt
      | propose _ _ => cases hopt
      | tell _ _ _ => cases hopt
      | matchUp _ _ => cases hopt
      | leader _ _ => cases hopt
  · rintro (h1 | ⟨ℓ', hact, hsp, rfl⟩ | ⟨sid, k, pid, hhn, hflat⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ⟨ℓ', ⟨hact, hsp⟩, rfl⟩)
    · exact Or.inr ⟨(sid, DetLeaderMsg.flood ℓ k pid), hflat, by simp [hhn]⟩

lemma detKT0LeaderProtocol_recv_globalLeader_of_some (r : ℕ) (st : DetLeaderState)
    (ms : Multiset (ℕ × Multiset DetLeaderMsg)) (lid : ℕ) (h : st.globalLeader = some lid) :
    (detKT0LeaderProtocol.recv r st ms).globalLeader = some lid := by
  dsimp only [detKT0LeaderProtocol]
  simp [h]

lemma detKT0LeaderProtocol_recv_globalLeader_eq_some_elim (r : ℕ) (st : DetLeaderState)
    (ms : Multiset (ℕ × Multiset DetLeaderMsg)) (lid : ℕ)
    (h : (detKT0LeaderProtocol.recv r st ms).globalLeader = some lid) :
    st.globalLeader = some lid ∨
    ∃ ℓ ∈ (detKT0LeaderProtocol.recv r st ms).activeLevels,
      ((detKT0LeaderProtocol.recv r st ms).levels ℓ).leaderVal = some lid := by
  dsimp only [detKT0LeaderProtocol] at h ⊢
  cases hprev : st.globalLeader with
  | some lid0 =>
    simp only [hprev, Option.some.injEq] at h
    exact Or.inl (h ▸ rfl)
  | none =>
    simp only [hprev] at h
    have hmem := List.mem_of_head? h
    rw [Multiset.mem_toList, Multiset.mem_filterMap] at hmem
    rcases hmem with ⟨ℓ, hℓ, hval⟩
    exact Or.inr ⟨ℓ, Finset.mem_val.mp hℓ, hval⟩

lemma detKT0LeaderProtocol_recv_globalLeader_isSome_of_mem (r : ℕ) (st : DetLeaderState)
    (ms : Multiset (ℕ × Multiset DetLeaderMsg)) {ℓ lid : ℕ}
    (hℓ : ℓ ∈ (detKT0LeaderProtocol.recv r st ms).activeLevels)
    (hval : ((detKT0LeaderProtocol.recv r st ms).levels ℓ).leaderVal = some lid) :
    ∃ lid', (detKT0LeaderProtocol.recv r st ms).globalLeader = some lid' := by
  dsimp only [detKT0LeaderProtocol] at hℓ hval ⊢
  cases hprev : st.globalLeader with
  | some lid0 => exact ⟨lid0, rfl⟩
  | none =>
    refine Option.ne_none_iff_exists'.mp ?_
    rw [ne_eq, List.head?_eq_none_iff]
    intro hemp
    have hm : lid ∈ [] := by
      rw [← hemp, Multiset.mem_toList, Multiset.mem_filterMap]
      exact ⟨ℓ, Finset.mem_val.mpr hℓ, hval⟩
    cases hm

/-! ### `updateLevelState` Transition Lemmas -/

lemma updateLevelState_join_of_some (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ) (ls : LevelState)
    (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) {t : ℕ} (h : ls.joinRound = some t) :
    let ls' := updateLevelState r myId hNbrs ℓ ls flat prom
    ls'.joinRound = some t ∧ ls'.king = ls.king ∧ ls'.par = ls.par := by
  unfold updateLevelState; simp [h]

lemma updateLevelState_join_of_none_promoted (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ)
    (ls : LevelState) (flat : Multiset (ℕ × DetLeaderMsg)) (h : ls.joinRound = none) :
    let ls' := updateLevelState r myId hNbrs ℓ ls flat true
    ls'.joinRound = some (r + 1) ∧ ls'.king = some myId ∧ ls'.par = none := by
  unfold updateLevelState; simp [h]

lemma updateLevelState_join_of_none_no_flood (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ)
    (ls : LevelState) (flat : Multiset (ℕ × DetLeaderMsg)) (h : ls.joinRound = none)
    (hno : ∀ sid k pid, sid ∈ hNbrs → (sid, DetLeaderMsg.flood ℓ k pid) ∉ flat) :
    let ls' := updateLevelState r myId hNbrs ℓ ls flat false
    ls'.joinRound = none ∧ ls'.king = none ∧ ls'.par = none := by
  unfold updateLevelState
  have hemp : ¬ ((flat.filterMap fun pm ↦
      match pm.2 with
      | DetLeaderMsg.flood ℓ' k _ =>
        if ℓ' = ℓ ∧ pm.1 ∈ hNbrs then some (Nat.pair k pm.1) else none
      | _ => none).toFinset).Nonempty := by
    rintro ⟨x, hx⟩
    rw [Multiset.mem_toFinset, Multiset.mem_filterMap] at hx
    rcases hx with ⟨⟨sid, msg⟩, hflat, hopt⟩
    cases msg with
    | flood ℓ' k pid =>
      dsimp only at hopt; split_ifs at hopt with hc
      rcases hc with ⟨rfl, hhn⟩
      exact hno sid k pid hhn hflat
    | conv _ _ => cases hopt
    | propose _ _ => cases hopt
    | tell _ _ _ => cases hopt
    | matchUp _ _ => cases hopt
    | leader _ _ => cases hopt
  simp [h, hemp]

lemma updateLevelState_join_of_none_flood (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ)
    (ls : LevelState) (flat : Multiset (ℕ × DetLeaderMsg)) (h : ls.joinRound = none)
    (hex : ∃ sid k pid, sid ∈ hNbrs ∧ (sid, DetLeaderMsg.flood ℓ k pid) ∈ flat) :
    let ls' := updateLevelState r myId hNbrs ℓ ls flat false
    ls'.joinRound = some (r + 1) ∧
    ∃ sid k pid, ls'.king = some k ∧ ls'.par = some sid ∧
      sid ∈ hNbrs ∧ (sid, DetLeaderMsg.flood ℓ k pid) ∈ flat := by
  unfold updateLevelState
  rcases hex with ⟨sid0, k0, pid0, hhn0, hfl0⟩
  set fms := (flat.filterMap fun pm ↦
    match pm.2 with
    | DetLeaderMsg.flood ℓ' k _ =>
      if ℓ' = ℓ ∧ pm.1 ∈ hNbrs then some (Nat.pair k pm.1) else none
    | _ => none).toFinset
  have hne : fms.Nonempty := by
    refine ⟨Nat.pair k0 sid0, ?_⟩
    rw [Multiset.mem_toFinset, Multiset.mem_filterMap]
    exact ⟨(sid0, DetLeaderMsg.flood ℓ k0 pid0), hfl0, by simp [hhn0]⟩
  have hmin_mem : fms.min' hne ∈ fms := Finset.min'_mem fms hne
  rw [Multiset.mem_toFinset, Multiset.mem_filterMap] at hmin_mem
  rcases hmin_mem with ⟨⟨sid, msg⟩, hflat, hopt⟩
  cases msg with
  | flood ℓ' k pid =>
    dsimp only at hopt; split_ifs at hopt with hc
    rcases hc with ⟨rfl, hhn⟩
    have heq : Nat.pair k sid = fms.min' hne := Option.some.inj hopt
    have hunp : Nat.unpair (fms.min' hne) = (k, sid) := by rw [← heq, Nat.unpair_pair]
    simp only [h, Bool.false_eq_true, ↓reduceIte, hne, ↓reduceDIte, hunp, true_and]
    exact ⟨sid, k, pid, rfl, rfl, hhn, hflat⟩
  | _ => cases hopt

lemma updateLevelState_floodSent (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ) (ls : LevelState)
    (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) :
    (updateLevelState r myId hNbrs ℓ ls flat prom).floodSent =
      (ls.floodSent || ls.joinRound.isSome) := by rfl

lemma updateLevelState_convSent (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ) (ls : LevelState)
    (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) :
    (updateLevelState r myId hNbrs ℓ ls flat prom).convSent =
      (ls.convSent || (ls.isKing = false && ls.readyToConv r)) := by rfl

lemma updateLevelState_propSent (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ) (ls : LevelState)
    (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) :
    (updateLevelState r myId hNbrs ℓ ls flat prom).propSent =
      (ls.propSent || (ls.knownProp hNbrs r).isSome) := by rfl

lemma updateLevelState_tellSent (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ) (ls : LevelState)
    (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) :
    (updateLevelState r myId hNbrs ℓ ls flat prom).tellSent =
      (ls.tellSent || (ls.king.isSome && (ls.knownProp hNbrs r).isSome &&
        (match ls.joinRound with | some t => decide (t + 2 ≤ r) | none => false))) := by rfl

lemma updateLevelState_matchSent (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ) (ls : LevelState)
    (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) :
    (updateLevelState r myId hNbrs ℓ ls flat prom).matchSent =
      (ls.matchSent || (ls.isKing = false && ls.readyToMatch hNbrs r)) := by rfl

lemma updateLevelState_promoDone (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ) (ls : LevelState)
    (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) :
    (updateLevelState r myId hNbrs ℓ ls flat prom).promoDone =
      (ls.promoDone || ls.shouldPromote myId hNbrs r) := by rfl

lemma updateLevelState_leaderSent (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ) (ls : LevelState)
    (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) :
    (updateLevelState r myId hNbrs ℓ ls flat prom).leaderSent =
      (ls.leaderSent || (ls.knownLeader myId hNbrs r).isSome) := by rfl

lemma mem_updateLevelState_children_iff (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ) (ls : LevelState)
    (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) (sid : ℕ) :
    sid ∈ (updateLevelState r myId hNbrs ℓ ls flat prom).children ↔
      sid ∈ ls.children ∨
      (sid ∈ hNbrs ∧ ∃ k, (sid, DetLeaderMsg.flood ℓ k (some myId)) ∈ flat) := by
  unfold updateLevelState
  simp only [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_filterMap]
  constructor
  · rintro (h | ⟨⟨sid', msg⟩, hflat, hopt⟩)
    · exact Or.inl h
    · cases msg with
      | flood ℓ' k pid =>
        dsimp only at hopt; split_ifs at hopt with hc
        cases Option.some.inj hopt
        rcases hc with ⟨rfl, hhn, rfl⟩
        exact Or.inr ⟨hhn, k, hflat⟩
      | _ => cases hopt
  · rintro (h | ⟨hhn, k, hflat⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(sid, DetLeaderMsg.flood ℓ k (some myId)), hflat, by simp [hhn]⟩

lemma updateLevelState_nbrKing_of_some (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ) (ls : LevelState)
    (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) {w k : ℕ} (h : ls.nbrKing w = some k) :
    (updateLevelState r myId hNbrs ℓ ls flat prom).nbrKing w = some k := by
  unfold updateLevelState; simp [h]

private lemma mem_filterMap_of_head? {α β : Type} {s : Multiset α} {f : α → Option β} {y : β}
    (h : (s.filterMap f).toList.head? = some y) : ∃ x ∈ s, f x = some y := by
  have hmem := List.mem_of_head? h
  rwa [Multiset.mem_toList, Multiset.mem_filterMap] at hmem

lemma updateLevelState_nbrKing_eq_some_elim (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ)
    (ls : LevelState) (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) {w k : ℕ}
    (h : (updateLevelState r myId hNbrs ℓ ls flat prom).nbrKing w = some k) :
    ls.nbrKing w = some k ∨
    (ls.nbrKing w = none ∧ w ∈ hNbrs ∧ ∃ pid, (w, DetLeaderMsg.flood ℓ k pid) ∈ flat) := by
  unfold updateLevelState at h
  dsimp only at h
  cases hprev : ls.nbrKing w with
  | some k0 =>
    simp only [hprev, Option.some.injEq] at h
    exact Or.inl (h ▸ rfl)
  | none =>
    simp only [hprev] at h
    rcases mem_filterMap_of_head? h with ⟨⟨sid, msg⟩, hflat, hopt⟩
    cases msg with
    | flood ℓ' k' pid =>
      dsimp only at hopt; split_ifs at hopt with hc
      cases Option.some.inj hopt
      rcases hc with ⟨rfl, rfl, hhn⟩
      exact Or.inr ⟨rfl, hhn, pid, hflat⟩
    | _ => cases hopt

lemma updateLevelState_nbrKing_isSome_of_mem (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ)
    (ls : LevelState) (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) {w k : ℕ} {pid : Option ℕ}
    (hhn : w ∈ hNbrs) (hflat : (w, DetLeaderMsg.flood ℓ k pid) ∈ flat) :
    ∃ k', (updateLevelState r myId hNbrs ℓ ls flat prom).nbrKing w = some k' := by
  unfold updateLevelState; dsimp only
  cases hprev : ls.nbrKing w with
  | some k0 => exact ⟨k0, rfl⟩
  | none =>
    refine Option.ne_none_iff_exists'.mp ?_
    rw [ne_eq, List.head?_eq_none_iff]
    intro hemp
    have hm : k ∈ [] := by
      rw [← hemp, Multiset.mem_toList, Multiset.mem_filterMap]
      exact ⟨(w, DetLeaderMsg.flood ℓ k pid), hflat, by simp [hhn]⟩
    cases hm

lemma mem_updateLevelState_convAcc_iff (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ) (ls : LevelState)
    (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) (x : ℕ) :
    x ∈ (updateLevelState r myId hNbrs ℓ ls flat prom).convAcc ↔
      x ∈ ls.convAcc ∨
      ∃ sid ak, sid ∈ hNbrs ∧ (sid, DetLeaderMsg.conv ℓ ak) ∈ flat ∧ x ∈ ak := by
  unfold updateLevelState
  simp only [Finset.mem_union, Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_filterMap,
    id_eq]
  constructor
  · rintro (h | ⟨tbl, ⟨⟨sid, msg⟩, hflat, hopt⟩, hxt⟩)
    · exact Or.inl h
    · cases msg with
      | conv ℓ' ak =>
        dsimp only at hopt; split_ifs at hopt with hc
        cases Option.some.inj hopt
        exact Or.inr ⟨sid, tbl, hc.2, hc.1 ▸ hflat, hxt⟩
      | flood _ _ _ => cases hopt
      | propose _ _ => cases hopt
      | tell _ _ _ => cases hopt
      | matchUp _ _ => cases hopt
      | leader _ _ => cases hopt
  · rintro (h | ⟨sid, ak, hhn, hflat, hxt⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ak, ⟨(sid, DetLeaderMsg.conv ℓ ak), hflat, by simp [hhn]⟩, hxt⟩

lemma mem_updateLevelState_convHeard_iff (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ) (ls : LevelState)
    (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) (sid : ℕ) :
    sid ∈ (updateLevelState r myId hNbrs ℓ ls flat prom).convHeard ↔
      sid ∈ ls.convHeard ∨ (sid ∈ hNbrs ∧ ∃ ak, (sid, DetLeaderMsg.conv ℓ ak) ∈ flat) := by
  unfold updateLevelState
  simp only [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_filterMap]
  constructor
  · rintro (h | ⟨⟨sid', msg⟩, hflat, hopt⟩)
    · exact Or.inl h
    · cases msg with
      | conv ℓ' ak =>
        dsimp only at hopt; split_ifs at hopt with hc
        cases Option.some.inj hopt
        exact Or.inr ⟨hc.2, ak, hc.1 ▸ hflat⟩
      | flood _ _ _ => cases hopt
      | propose _ _ => cases hopt
      | tell _ _ _ => cases hopt
      | matchUp _ _ => cases hopt
      | leader _ _ => cases hopt
  · rintro (h | ⟨hhn, ak, hflat⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(sid, DetLeaderMsg.conv ℓ ak), hflat, by simp [hhn]⟩

lemma updateLevelState_propTarget_of_some (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ) (ls : LevelState)
    (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) {fK : ℕ} (h : ls.propTarget = some fK) :
    (updateLevelState r myId hNbrs ℓ ls flat prom).propTarget = some fK := by
  unfold updateLevelState; simp [h]

lemma updateLevelState_propTarget_of_knownProp (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ)
    (ls : LevelState) (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) {fK : ℕ}
    (hnone : ls.propTarget = none) (hkp : ls.knownProp hNbrs r = some fK) :
    (updateLevelState r myId hNbrs ℓ ls flat prom).propTarget = some fK := by
  unfold updateLevelState; simp [hnone, hkp]

lemma updateLevelState_propTarget_eq_some_elim (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ)
    (ls : LevelState) (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) {fK : ℕ}
    (h : (updateLevelState r myId hNbrs ℓ ls flat prom).propTarget = some fK) :
    ls.propTarget = some fK ∨
    ls.knownProp hNbrs r = some fK ∨
    (∃ sid, ls.par = some sid ∧ (sid, DetLeaderMsg.propose ℓ fK) ∈ flat) := by
  unfold updateLevelState at h; dsimp only at h
  cases hprev : ls.propTarget with
  | some f0 => simp only [hprev, Option.some.injEq] at h; exact Or.inl (h ▸ rfl)
  | none =>
    simp only [hprev] at h
    cases hkp : ls.knownProp hNbrs r with
    | some f0 => simp only [hkp, Option.some.injEq] at h; exact Or.inr (Or.inl (h ▸ rfl))
    | none =>
      simp only [hkp] at h
      rcases mem_filterMap_of_head? h with ⟨⟨sid, msg⟩, hflat, hopt⟩
      cases msg with
      | propose ℓ' f' =>
        dsimp only at hopt; split_ifs at hopt with hc
        cases Option.some.inj hopt
        exact Or.inr (Or.inr ⟨sid, hc.2, hc.1 ▸ hflat⟩)
      | _ => cases hopt

lemma updateLevelState_propTarget_isSome_of_mem (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ)
    (ls : LevelState) (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) {sid fK : ℕ}
    (hpar : ls.par = some sid) (hflat : (sid, DetLeaderMsg.propose ℓ fK) ∈ flat) :
    ∃ f', (updateLevelState r myId hNbrs ℓ ls flat prom).propTarget = some f' := by
  unfold updateLevelState; dsimp only
  cases hprev : ls.propTarget with
  | some f0 => exact ⟨f0, rfl⟩
  | none =>
    cases hkp : ls.knownProp hNbrs r with
    | some f0 => exact ⟨f0, rfl⟩
    | none =>
      refine Option.ne_none_iff_exists'.mp ?_
      rw [ne_eq, List.head?_eq_none_iff]
      intro hemp
      have hm : fK ∈ [] := by
        rw [← hemp, Multiset.mem_toList, Multiset.mem_filterMap]
        exact ⟨(sid, DetLeaderMsg.propose ℓ fK), hflat, by simp [hpar]⟩
      cases hm

lemma mem_updateLevelState_tellHeard_iff (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ) (ls : LevelState)
    (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) (sid : ℕ) :
    sid ∈ (updateLevelState r myId hNbrs ℓ ls flat prom).tellHeard ↔
      sid ∈ ls.tellHeard ∨ (sid ∈ hNbrs ∧ ∃ k t, (sid, DetLeaderMsg.tell ℓ k t) ∈ flat) := by
  unfold updateLevelState
  simp only [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_filterMap]
  constructor
  · rintro (h | ⟨⟨sid', msg⟩, hflat, hopt⟩)
    · exact Or.inl h
    · cases msg with
      | tell ℓ' k t =>
        dsimp only at hopt; split_ifs at hopt with hc
        cases Option.some.inj hopt
        exact Or.inr ⟨hc.2, k, t, hc.1 ▸ hflat⟩
      | flood _ _ _ => cases hopt
      | conv _ _ => cases hopt
      | propose _ _ => cases hopt
      | matchUp _ _ => cases hopt
      | leader _ _ => cases hopt
  · rintro (h | ⟨hhn, k, t, hflat⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(sid, DetLeaderMsg.tell ℓ k t), hflat, by simp [hhn]⟩

lemma mem_updateLevelState_tellPairs_iff (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ) (ls : LevelState)
    (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) (p : ℕ × ℕ) :
    p ∈ (updateLevelState r myId hNbrs ℓ ls flat prom).tellPairs ↔
      p ∈ ls.tellPairs ∨ (∃ sid ∈ hNbrs, (sid, DetLeaderMsg.tell ℓ p.1 p.2) ∈ flat) := by
  unfold updateLevelState
  simp only [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_filterMap]
  constructor
  · rintro (h | ⟨⟨sid, msg⟩, hflat, hopt⟩)
    · exact Or.inl h
    · cases msg with
      | tell ℓ' k t =>
        dsimp only at hopt; split_ifs at hopt with hc
        have heq := Option.some.inj hopt
        rw [← heq]
        exact Or.inr ⟨sid, hc.2, hc.1 ▸ hflat⟩
      | flood _ _ _ => cases hopt
      | conv _ _ => cases hopt
      | propose _ _ => cases hopt
      | matchUp _ _ => cases hopt
      | leader _ _ => cases hopt
  · rintro (h | ⟨sid, hhn, hflat⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(sid, DetLeaderMsg.tell ℓ p.1 p.2), hflat, by simp [hhn]⟩

lemma updateLevelState_matchAcc_eq_true_iff (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ)
    (ls : LevelState) (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) :
    (updateLevelState r myId hNbrs ℓ ls flat prom).matchAcc = true ↔
      ls.matchAcc = true ∨ (∃ sid ∈ hNbrs, (sid, DetLeaderMsg.matchUp ℓ true) ∈ flat) := by
  unfold updateLevelState
  simp only [Bool.or_eq_true, decide_eq_true_eq, Multiset.card_pos_iff_exists_mem,
    Multiset.mem_filterMap]
  constructor
  · rintro (h | ⟨_, ⟨sid, msg⟩, hflat, hopt⟩)
    · exact Or.inl h
    · cases msg with
      | matchUp ℓ' b =>
        dsimp only at hopt; split_ifs at hopt with hc
        rcases hc with ⟨rfl, hhn, rfl⟩
        exact Or.inr ⟨sid, hhn, hflat⟩
      | flood _ _ _ => cases hopt
      | conv _ _ => cases hopt
      | propose _ _ => cases hopt
      | tell _ _ _ => cases hopt
      | leader _ _ => cases hopt
  · rintro (h | ⟨sid, hhn, hflat⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(), (sid, DetLeaderMsg.matchUp ℓ true), hflat, by simp [hhn]⟩

lemma mem_updateLevelState_matchHeard_iff (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ) (ls : LevelState)
    (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) (sid : ℕ) :
    sid ∈ (updateLevelState r myId hNbrs ℓ ls flat prom).matchHeard ↔
      sid ∈ ls.matchHeard ∨ (sid ∈ hNbrs ∧ ∃ b, (sid, DetLeaderMsg.matchUp ℓ b) ∈ flat) := by
  unfold updateLevelState
  simp only [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_filterMap]
  constructor
  · rintro (h | ⟨⟨sid', msg⟩, hflat, hopt⟩)
    · exact Or.inl h
    · cases msg with
      | matchUp ℓ' b =>
        dsimp only at hopt; split_ifs at hopt with hc
        cases Option.some.inj hopt
        exact Or.inr ⟨hc.2, b, hc.1 ▸ hflat⟩
      | flood _ _ _ => cases hopt
      | conv _ _ => cases hopt
      | propose _ _ => cases hopt
      | tell _ _ _ => cases hopt
      | leader _ _ => cases hopt
  · rintro (h | ⟨hhn, b, hflat⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(sid, DetLeaderMsg.matchUp ℓ b), hflat, by simp [hhn]⟩

lemma updateLevelState_leaderVal_of_some (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ) (ls : LevelState)
    (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) {lid : ℕ} (h : ls.leaderVal = some lid) :
    (updateLevelState r myId hNbrs ℓ ls flat prom).leaderVal = some lid := by
  unfold updateLevelState; simp [h]

lemma updateLevelState_leaderVal_of_knownLeader (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ)
    (ls : LevelState) (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) {lid : ℕ}
    (hnone : ls.leaderVal = none) (hkl : ls.knownLeader myId hNbrs r = some lid) :
    (updateLevelState r myId hNbrs ℓ ls flat prom).leaderVal = some lid := by
  unfold updateLevelState; simp [hnone, hkl]

lemma updateLevelState_leaderVal_eq_some_elim (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ)
    (ls : LevelState) (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) {lid : ℕ}
    (h : (updateLevelState r myId hNbrs ℓ ls flat prom).leaderVal = some lid) :
    ls.leaderVal = some lid ∨
    ls.knownLeader myId hNbrs r = some lid ∨
    (∃ sid, ls.par = some sid ∧ (sid, DetLeaderMsg.leader ℓ lid) ∈ flat) := by
  unfold updateLevelState at h; dsimp only at h
  cases hprev : ls.leaderVal with
  | some l0 => simp only [hprev, Option.some.injEq] at h; exact Or.inl (h ▸ rfl)
  | none =>
    simp only [hprev] at h
    cases hkl : ls.knownLeader myId hNbrs r with
    | some l0 => simp only [hkl, Option.some.injEq] at h; exact Or.inr (Or.inl (h ▸ rfl))
    | none =>
      simp only [hkl] at h
      rcases mem_filterMap_of_head? h with ⟨⟨sid, msg⟩, hflat, hopt⟩
      cases msg with
      | leader ℓ' lid' =>
        dsimp only at hopt; split_ifs at hopt with hc
        cases Option.some.inj hopt
        exact Or.inr (Or.inr ⟨sid, hc.2, hc.1 ▸ hflat⟩)
      | _ => cases hopt

lemma updateLevelState_leaderVal_isSome_of_mem (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ)
    (ls : LevelState) (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool) {sid lid : ℕ}
    (hpar : ls.par = some sid) (hflat : (sid, DetLeaderMsg.leader ℓ lid) ∈ flat) :
    ∃ lid', (updateLevelState r myId hNbrs ℓ ls flat prom).leaderVal = some lid' := by
  unfold updateLevelState; dsimp only
  cases hprev : ls.leaderVal with
  | some l0 => exact ⟨l0, rfl⟩
  | none =>
    cases hkl : ls.knownLeader myId hNbrs r with
    | some l0 => exact ⟨l0, rfl⟩
    | none =>
      refine Option.ne_none_iff_exists'.mp ?_
      rw [ne_eq, List.head?_eq_none_iff]
      intro hemp
      have hm : lid ∈ [] := by
        rw [← hemp, Multiset.mem_toList, Multiset.mem_filterMap]
        exact ⟨(sid, DetLeaderMsg.leader ℓ lid), hflat, by simp [hpar]⟩
      cases hm

private lemma filterMap_eq_zero_of_none {α β : Type} {s : Multiset α} {f : α → Option β}
    (h : ∀ x ∈ s, f x = none) : s.filterMap f = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro y hy
  rw [Multiset.mem_filterMap] at hy
  rcases hy with ⟨x, hx, hfx⟩
  rw [h x hx] at hfx; cases hfx

lemma updateLevelState_empty_of_no_msg (r myId : ℕ) (hNbrs : Finset ℕ) (ℓ : ℕ)
    (flat : Multiset (ℕ × DetLeaderMsg)) (prom : Bool)
    (hno : ∀ sid msg, (sid, msg) ∈ flat →
      match msg with
      | DetLeaderMsg.flood ℓ' _ _ | DetLeaderMsg.conv ℓ' _ | DetLeaderMsg.propose ℓ' _
      | DetLeaderMsg.tell ℓ' _ _ | DetLeaderMsg.matchUp ℓ' _ | DetLeaderMsg.leader ℓ' _ =>
        ℓ' ≠ ℓ) :
    updateLevelState r myId hNbrs ℓ LevelState.empty flat prom =
      if prom = true then
        { LevelState.empty with joinRound := some (r + 1), king := some myId, par := none }
      else LevelState.empty := by
  have hzero : ∀ {β : Type} {f : ℕ × DetLeaderMsg → Option β},
      (∀ s m, (s, m) ∈ flat → f (s, m) = none) → flat.filterMap f = 0 :=
    fun hf ↦ filterMap_eq_zero_of_none fun ⟨s, m⟩ hm ↦ hf s m hm
  cases prom <;>
  · apply LevelState.ext
    all_goals
      simp only [updateLevelState, LevelState.empty_eq, LevelState.isKing_eq,
        LevelState.readyToConv_eq, LevelState.knownProp_eq, LevelState.knownLeader_eq,
        LevelState.readyToMatch_eq, LevelState.shouldPromote_eq]
    all_goals
      first
      | (simp; done)
      | (rw [hzero (fun s m hm ↦ by have h := hno s m hm; cases m <;> simp [h])]; simp)
      | (funext w; rw [hzero (fun s m hm ↦ by have h := hno s m hm; cases m <;> simp [h])]; simp)

end DetLeaderProtocolDef

end Papers.arxiv_2411_07011
