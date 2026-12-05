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

public import Papers.arxiv_2411_07011.DetLeaderProto

/-!
# Global Invariants, Voronoi Flooding, and Convergecast for `detKT0LeaderProtocol`

This module proves the global monotonicity and dormancy invariants of `detKT0LeaderProtocol`,
characterizes single-level Voronoi flooding (`joinTime`, `kingOf`, `parOf`, `children`,
`nbrKing`), and proves the bottom-up convergecast of adjacent king IDs (`conv`).

## Main definitions

- `Papers.arxiv_2411_07011.LevelEntry`

## Main results

- `Papers.arxiv_2411_07011.detLeader_dormant_level`
- `Papers.arxiv_2411_07011.detLeader_level_flood_conv`
-/

public section

namespace Papers.arxiv_2411_07011

open Finset

/-! ### Global Protocol Invariants -/

section GlobalInvariants

variable {V : Type*} [Fintype V]

lemma detLeader_immut (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (hNbrs : V → Finset ℕ) (r : ℕ) (u : V) :
    (detKT0LeaderProtocol.state G id hNbrs r u).myId = id u ∧
    (detKT0LeaderProtocol.state G id hNbrs r u).hNbrs = hNbrs u := by
  induction r with
  | zero =>
    rw [KT1Protocol.state_zero, detKT0LeaderProtocol_init]
    exact ⟨rfl, rfl⟩
  | succ r ih =>
    rw [KT1Protocol.state_succ, detKT0LeaderProtocol_recv_myId, detKT0LeaderProtocol_recv_hNbrs]
    exact ih

lemma detLeader_active_mono (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (hNbrs : V → Finset ℕ) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (u : V) :
    (detKT0LeaderProtocol.state G id hNbrs r₁ u).activeLevels ⊆
      (detKT0LeaderProtocol.state G id hNbrs r₂ u).activeLevels := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction m with
  | zero => exact Finset.Subset.refl _
  | succ m ihm =>
    refine ihm.trans fun ℓ hℓ ↦ ?_
    rw [← Nat.add_assoc, KT1Protocol.state_succ, mem_detKT0LeaderProtocol_recv_activeLevels_iff]
    exact Or.inl hℓ

lemma detLeader_join_mono (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (hNbrs : V → Finset ℕ) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (u : V) (ℓ t : ℕ)
    (hj : ((detKT0LeaderProtocol.state G id hNbrs r₁ u).levels ℓ).joinRound = some t) :
    ((detKT0LeaderProtocol.state G id hNbrs r₂ u).levels ℓ).joinRound = some t ∧
    ((detKT0LeaderProtocol.state G id hNbrs r₂ u).levels ℓ).king =
      ((detKT0LeaderProtocol.state G id hNbrs r₁ u).levels ℓ).king ∧
    ((detKT0LeaderProtocol.state G id hNbrs r₂ u).levels ℓ).par =
      ((detKT0LeaderProtocol.state G id hNbrs r₁ u).levels ℓ).par := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction m with
  | zero => exact ⟨hj, rfl, rfl⟩
  | succ m ihm =>
    rw [← Nat.add_assoc, KT1Protocol.state_succ, detKT0LeaderProtocol_recv_levels]
    refine ⟨(updateLevelState_join_of_some _ _ _ _ _ _ _ ihm.1).1,
      (updateLevelState_join_of_some _ _ _ _ _ _ _ ihm.1).2.1.trans ihm.2.1,
      (updateLevelState_join_of_some _ _ _ _ _ _ _ ihm.1).2.2.trans ihm.2.2⟩

lemma detLeader_join_implies_active (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (hNbrs : V → Finset ℕ) (r : ℕ) (u : V) (ℓ : ℕ)
    (hj : ((detKT0LeaderProtocol.state G id hNbrs r u).levels ℓ).joinRound.isSome = true) :
    ℓ ∈ (detKT0LeaderProtocol.state G id hNbrs r u).activeLevels := by
  induction r generalizing ℓ with
  | zero =>
    rw [KT1Protocol.state_zero, detKT0LeaderProtocol_init] at hj ⊢
    dsimp only at hj ⊢
    split_ifs at hj with h0
    · subst h0; exact Finset.mem_singleton_self 0
    · rw [LevelState.empty_eq] at hj; simp at hj
  | succ r ih =>
    rw [KT1Protocol.state_succ] at hj ⊢
    set st := detKT0LeaderProtocol.state G id hNbrs r
    set ms := detKT0LeaderProtocol.inbox G id r st u
    rw [detKT0LeaderProtocol_recv_levels] at hj
    cases hprev : ((st u).levels ℓ).joinRound with
    | some t =>
      rw [mem_detKT0LeaderProtocol_recv_activeLevels_iff]
      exact Or.inl (ih ℓ (by simp [st, hprev]))
    | none =>
      cases ℓ with
      | zero =>
        by_cases hex : ∃ sid k pid, sid ∈ (st u).hNbrs ∧
            (sid, DetLeaderMsg.flood 0 k pid) ∈ flattenDetLeaderMsgs ms
        · rw [mem_detKT0LeaderProtocol_recv_activeLevels_iff]
          exact Or.inr (Or.inr hex)
        · push Not at hex
          have hno := updateLevelState_join_of_none_no_flood r (st u).myId (st u).hNbrs 0
            ((st u).levels 0) (flattenDetLeaderMsgs ms) hprev hex
          rw [hno.1] at hj; simp at hj
      | succ ℓ' =>
        by_cases hprom : ((st u).levels ℓ').shouldPromote (st u).myId (st u).hNbrs r = true
        · have hj' : ((st u).levels ℓ').joinRound.isSome = true := by
            rw [LevelState.shouldPromote_eq] at hprom
            cases hkp : ((st u).levels ℓ').knownProp (st u).hNbrs r with
            | none => rw [hkp] at hprom; cases hprom
            | some fK =>
              rw [hkp] at hprom
              simp only [Bool.and_eq_true] at hprom
              have hisk := hprom.1.1.1.1
              rw [LevelState.isKing_eq, Bool.and_eq_true] at hisk
              exact hisk.1
          rw [mem_detKT0LeaderProtocol_recv_activeLevels_iff]
          exact Or.inr (Or.inl ⟨ℓ', ih ℓ' hj', hprom, rfl⟩)
        · have hpf : ((st u).levels ℓ').shouldPromote (st u).myId (st u).hNbrs r = false := by
            simpa using hprom
          by_cases hex : ∃ sid k pid, sid ∈ (st u).hNbrs ∧
              (sid, DetLeaderMsg.flood (ℓ' + 1) k pid) ∈ flattenDetLeaderMsgs ms
          · rw [mem_detKT0LeaderProtocol_recv_activeLevels_iff]
            exact Or.inr (Or.inr hex)
          · push Not at hex
            have hno := updateLevelState_join_of_none_no_flood r (st u).myId (st u).hNbrs (ℓ' + 1)
              ((st u).levels (ℓ' + 1)) (flattenDetLeaderMsgs ms) hprev hex
            dsimp only at hj
            rw [hpf] at hj
            rw [hno.1] at hj; simp at hj

/-- Dormancy lemma: if no vertex promotes from level `ℓ` before round `r_lim`, then at every round
`r ≤ r_lim`, level `ℓ + 1` is absent from `activeLevels` and equals `LevelState.empty` at every
vertex. -/
theorem detLeader_dormant_level (G : SimpleGraph V) [DecidableRel G.Adj]
    {id : V → ℕ} (hid : Function.Injective id) (hNbrs : V → Finset ℕ) (ℓ r_lim : ℕ)
    (hno_prom : ∀ r < r_lim, ∀ u : V,
      ((detKT0LeaderProtocol.state G id hNbrs r u).levels ℓ).shouldPromote
        (id u) (hNbrs u) r = false) :
    ∀ r ≤ r_lim, ∀ u : V,
      (ℓ + 1) ∉ (detKT0LeaderProtocol.state G id hNbrs r u).activeLevels ∧
      (detKT0LeaderProtocol.state G id hNbrs r u).levels (ℓ + 1) = LevelState.empty := by
  intro r
  induction r with
  | zero =>
    intro _ u
    rw [KT1Protocol.state_zero, detKT0LeaderProtocol_init]
    simp
  | succ r ih =>
    intro hr u
    have hprev := ih (by omega)
    set st := detKT0LeaderProtocol.state G id hNbrs r
    have hno_msg : ∀ (v : V) (sid : ℕ) (msg : DetLeaderMsg),
        (sid, msg) ∈ flattenDetLeaderMsgs (detKT0LeaderProtocol.inbox G id r st v) →
        match msg with
        | DetLeaderMsg.flood ℓ' _ _ => ℓ' ≠ ℓ + 1
        | DetLeaderMsg.conv ℓ' _ => ℓ' ≠ ℓ + 1
        | DetLeaderMsg.propose ℓ' _ => ℓ' ≠ ℓ + 1
        | DetLeaderMsg.tell ℓ' _ _ => ℓ' ≠ ℓ + 1
        | DetLeaderMsg.matchUp ℓ' _ => ℓ' ≠ ℓ + 1
        | DetLeaderMsg.leader ℓ' _ => ℓ' ≠ ℓ + 1 := by
      intro v sid msg hflat
      rw [mem_flattenDetLeaderMsgs_inbox_iff hid] at hflat
      rcases hflat with ⟨w, _, rfl, hsend⟩
      cases msg with
      | flood ℓ' k pid =>
        intro heq; subst heq
        exact (hprev w).1 ((mem_detKT0LeaderSendMsgs_flood_iff _ _ _ _ _ _).mp hsend).1
      | conv ℓ' ak =>
        intro heq; subst heq
        exact (hprev w).1 ((mem_detKT0LeaderSendMsgs_conv_iff _ _ _ _ _).mp hsend).1
      | propose ℓ' fK =>
        intro heq; subst heq
        exact (hprev w).1 ((mem_detKT0LeaderSendMsgs_propose_iff _ _ _ _ _).mp hsend).1
      | tell ℓ' k t =>
        intro heq; subst heq
        exact (hprev w).1 ((mem_detKT0LeaderSendMsgs_tell_iff _ _ _ _ _ _).mp hsend).1
      | matchUp ℓ' b =>
        intro heq; subst heq
        exact (hprev w).1 ((mem_detKT0LeaderSendMsgs_matchUp_iff _ _ _ _ _).mp hsend).1
      | leader ℓ' lid =>
        intro heq; subst heq
        exact (hprev w).1 ((mem_detKT0LeaderSendMsgs_leader_iff _ _ _ _ _).mp hsend).1
    have himu := detLeader_immut G id hNbrs r u
    have hprom_f : ((st u).levels ℓ).shouldPromote (st u).myId (st u).hNbrs r = false := by
      rw [himu.1, himu.2]; exact hno_prom r (by omega) u
    constructor
    · rw [KT1Protocol.state_succ, mem_detKT0LeaderProtocol_recv_activeLevels_iff]
      rintro (h1 | ⟨ℓ', _, hsp, heq⟩ | ⟨sid, k, pid, _, hflat⟩)
      · exact (hprev u).1 h1
      · have : ℓ' = ℓ := by omega
        subst this
        rw [hprom_f] at hsp; cases hsp
      · exact hno_msg u sid (DetLeaderMsg.flood (ℓ + 1) k pid) hflat rfl
    · rw [KT1Protocol.state_succ, detKT0LeaderProtocol_recv_levels]
      dsimp only
      rw [hprom_f, (hprev u).2, updateLevelState_empty_of_no_msg _ _ _ _ _ _ (hno_msg u)]
      rfl

end GlobalInvariants

/-! ### Single-Level Entry Invariant, Flooding, and Convergecast -/

section SingleLevelFloodConv

variable {V : Type*} [Fintype V]

/-- Entry condition for analyzing a single level `ℓ` starting at minimum king round `m`. -/
structure LevelEntry (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (hNbrs : V → Finset ℕ) (ℓ m : ℕ) : Prop where
  /-- Before round `m`, level `ℓ` has never been active and every node has `LevelState.empty`. -/
  dormant_before : ∀ r < m, ∀ u : V,
    ℓ ∉ (detKT0LeaderProtocol.state G id hNbrs r u).activeLevels ∧
    (detKT0LeaderProtocol.state G id hNbrs r u).levels ℓ = LevelState.empty
  /-- At round `m`, every vertex either equals `LevelState.empty` or is a freshly spawned king. -/
  at_start : ∀ u : V,
    (detKT0LeaderProtocol.state G id hNbrs m u).levels ℓ = LevelState.empty ∨
    (detKT0LeaderProtocol.state G id hNbrs m u).levels ℓ =
      { LevelState.empty with joinRound := some m, king := some (id u), par := none }
  /-- At least one vertex `c₀` starts as a king at round `m`. -/
  exists_king : ∃ c₀ : V,
    (detKT0LeaderProtocol.state G id hNbrs m c₀).levels ℓ =
      { LevelState.empty with joinRound := some m, king := some (id c₀), par := none }

/-- Level `0` satisfies `LevelEntry` at `m = 0` on any nonempty graph. -/
lemma levelEntry_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (hNbrs : V → Finset ℕ) [Nonempty V] :
    LevelEntry G id hNbrs 0 0 where
  dormant_before := fun r hr ↦ absurd hr (Nat.not_lt_zero r)
  at_start := fun u ↦ Or.inr (by rw [KT1Protocol.state_zero, detKT0LeaderProtocol_init]; simp)
  exists_king :=
    let ⟨c₀⟩ := ‹Nonempty V›
    ⟨c₀, by rw [KT1Protocol.state_zero, detKT0LeaderProtocol_init]; simp⟩

/-- Phase 1 (Flooding + Voronoi trees) and Phase 2 (`conv` bottom-up induction) for any level `ℓ`
satisfying `LevelEntry G id hNbrs ℓ m`. -/
theorem detLeader_level_flood_conv [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (hconnH : H.Connected) {id : V → ℕ} (hid : Function.Injective id)
    (hNbrs : V → Finset ℕ) (hhNbrs : ∀ u v, id v ∈ hNbrs u ↔ H.Adj u v)
    (D_H : ℕ) (hDH : ∀ u v : V, H.dist u v ≤ D_H)
    {ℓ m : ℕ} (hEntry : LevelEntry G id hNbrs ℓ m) :
    let st := detKT0LeaderProtocol.state G id hNbrs
    ∃ (joinTime : V → ℕ) (kingOf : V → V) (parOf : V → Option V),
      let A : Finset V := Finset.univ.filter fun u ↦ parOf u = none
      let kids : V → Finset V := fun u ↦ Finset.univ.filter fun c ↦ parOf c = some u
      let localKings : V → Finset ℕ := fun u ↦
        ((H.neighborFinset u).filter fun w ↦ kingOf w ≠ kingOf u).image (fun w ↦ id (kingOf w))
      let subTree : ℕ → V → Finset V :=
        Nat.rec (fun u ↦ {u}) (fun _ prev u ↦ insert u ((kids u).biUnion prev))
      -- (1) Voronoi timing and tree structure:
      A.Nonempty ∧
      (∀ u, m ≤ joinTime u ∧ joinTime u ≤ m + D_H) ∧
      (∀ u, parOf u = none → kingOf u = u) ∧
      (∀ u p, parOf u = some p → H.Adj p u ∧ joinTime u = joinTime p + 1 ∧ kingOf u = kingOf p) ∧
      (∀ u, kingOf u ∈ A) ∧
      (∀ u w, H.Adj u w → joinTime w ≤ joinTime u + 1) ∧
      (∀ c ∈ A, subTree (m + D_H - joinTime c) c = Finset.univ.filter fun v ↦ kingOf v = c) ∧
      -- (2) Exact joinRound / king / par / floodSent at every round `r`:
      (∀ r u,
        ((st r u).levels ℓ).joinRound = (if joinTime u ≤ r then some (joinTime u) else none) ∧
        ((st r u).levels ℓ).king = (if joinTime u ≤ r then some (id (kingOf u)) else none) ∧
        ((st r u).levels ℓ).par = (if joinTime u ≤ r then (parOf u).map id else none) ∧
        ((st r u).levels ℓ).floodSent = decide (joinTime u < r)) ∧
      -- (3) Exact `children`, `nbrKing`, `localOtherKings`, `otherKingNbrs`:
      (∀ r u, ((st r u).levels ℓ).children ⊆ (kids u).image id) ∧
      (∀ r u, joinTime u + 2 ≤ r → ((st r u).levels ℓ).children = (kids u).image id) ∧
      (∀ r u w k, ((st r u).levels ℓ).nbrKing (id w) = some k →
        H.Adj u w ∧ k = id (kingOf w)) ∧
      (∀ r u w, H.Adj u w → joinTime u + 2 ≤ r →
        ((st r u).levels ℓ).nbrKing (id w) = some (id (kingOf w))) ∧
      (∀ r u, ((st r u).levels ℓ).localOtherKings (hNbrs u) ⊆ localKings u) ∧
      (∀ r u, joinTime u + 2 ≤ r →
        ((st r u).levels ℓ).localOtherKings (hNbrs u) = localKings u) ∧
      (∀ r u, ((st r u).levels ℓ).otherKingNbrs (hNbrs u) ⊆
        ((H.neighborFinset u).filter fun w ↦ kingOf w ≠ kingOf u).image id) ∧
      (∀ r u, joinTime u + 2 ≤ r →
        ((st r u).levels ℓ).otherKingNbrs (hNbrs u) =
          ((H.neighborFinset u).filter fun w ↦ kingOf w ≠ kingOf u).image id) ∧
      -- (4) Convergecast soundness & completion:
      (∀ r u,
        ((st r u).levels ℓ).ownAdjKings (hNbrs u) ⊆
          (subTree (m + D_H - joinTime u) u).biUnion localKings ∧
        ((st r u).levels ℓ).convHeard ⊆ (kids u).image id ∧
        (((st r u).levels ℓ).readyToConv r = true →
          ((st r u).levels ℓ).ownAdjKings (hNbrs u) =
            (subTree (m + D_H - joinTime u) u).biUnion localKings)) ∧
      (∀ u r, m + 2 * D_H + 2 - (joinTime u - m) ≤ r →
        ((st r u).levels ℓ).readyToConv r = true ∧
        (parOf u ≠ none → ((st (r + 1) u).levels ℓ).convSent = true)) := by
  classical
  dsimp only
  set st := detKT0LeaderProtocol.state G id hNbrs
  have hst_succ : ∀ r v, st (r + 1) v =
      detKT0LeaderProtocol.recv r (st r v) (detKT0LeaderProtocol.inbox G id r (st r) v) :=
    fun r v ↦ KT1Protocol.state_succ _ G id hNbrs r v
  have himmut : ∀ r u, (st r u).myId = id u ∧ (st r u).hNbrs = hNbrs u :=
    detLeader_immut G id hNbrs
  -- Basic per-round structural invariant on `(joinRound, king, par, floodSent)`:
  have hbasic : ∀ r u,
      (((st r u).levels ℓ).joinRound = none →
        ((st r u).levels ℓ).king = none ∧ ((st r u).levels ℓ).par = none ∧
        ((st r u).levels ℓ).floodSent = false) ∧
      (∀ t, ((st r u).levels ℓ).joinRound = some t →
        m ≤ t ∧ t ≤ r ∧ ((st r u).levels ℓ).floodSent = decide (t < r) ∧
        (∃ c : V, ((st r u).levels ℓ).king = some (id c)) ∧
        (((st r u).levels ℓ).par = none → ((st r u).levels ℓ).king = some (id u)) ∧
        (∀ pid, ((st r u).levels ℓ).par = some pid →
          ∃ p : V, pid = id p ∧ H.Adj p u ∧
            ((st (t - 1) p).levels ℓ).joinRound = some (t - 1) ∧
            ((st (t - 1) p).levels ℓ).king = ((st r u).levels ℓ).king ∧ m < t)) := by
    intro r
    induction r with
    | zero =>
      intro u
      by_cases hm0 : m = 0
      · subst hm0
        rcases hEntry.at_start u with hemp | hking
        · rw [hemp, LevelState.empty_eq]; simp
        · rw [hking, LevelState.empty_eq]
          refine ⟨fun h ↦ (by cases h), fun t ht ↦ ?_⟩
          cases Option.some.inj ht
          exact ⟨le_rfl, le_rfl, rfl, ⟨u, rfl⟩, fun _ ↦ rfl, fun _ h ↦ by cases h⟩
      · have h0 := (hEntry.dormant_before 0 (by omega) u).2
        rw [h0, LevelState.empty_eq]; simp
    | succ r ih =>
      intro u
      by_cases hltm : r + 1 < m
      · have hd := (hEntry.dormant_before (r + 1) hltm u).2
        rw [hd, LevelState.empty_eq]; simp
      · by_cases heqm : r + 1 = m
        · rw [heqm]
          rcases hEntry.at_start u with hemp | hking
          · rw [hemp, LevelState.empty_eq]; simp
          · rw [hking, LevelState.empty_eq]
            refine ⟨fun h ↦ (by cases h), fun t ht ↦ ?_⟩
            cases Option.some.inj ht
            exact ⟨le_rfl, le_rfl, by simp, ⟨u, rfl⟩, fun _ ↦ rfl, fun _ h ↦ by cases h⟩
        · have hge_m : m ≤ r := by omega
          rw [hst_succ, detKT0LeaderProtocol_recv_levels]
          set flat := flattenDetLeaderMsgs (detKT0LeaderProtocol.inbox G id r (st r) u)
          suffices hprom : ∀ prom : Bool,
              let ls' := updateLevelState r (st r u).myId (st r u).hNbrs ℓ
                ((st r u).levels ℓ) flat prom
              (ls'.joinRound = none → ls'.king = none ∧ ls'.par = none ∧ ls'.floodSent = false) ∧
              (∀ t, ls'.joinRound = some t →
                m ≤ t ∧ t ≤ r + 1 ∧ ls'.floodSent = decide (t < r + 1) ∧
                (∃ c, ls'.king = some (id c)) ∧
                (ls'.par = none → ls'.king = some (id u)) ∧
                (∀ pid, ls'.par = some pid → ∃ p, pid = id p ∧ H.Adj p u ∧
                  ((st (t - 1) p).levels ℓ).joinRound = some (t - 1) ∧
                  ((st (t - 1) p).levels ℓ).king = ls'.king ∧ m < t)) from hprom _
          intro prom; dsimp only
          cases hprev : ((st r u).levels ℓ).joinRound with
          | some t =>
            have hstep := updateLevelState_join_of_some r (st r u).myId (st r u).hNbrs ℓ
              ((st r u).levels ℓ) flat prom hprev
            have hih := (ih u).2 t hprev
            refine ⟨fun h ↦ (by rw [hstep.1] at h; cases h), fun t' ht' ↦ ?_⟩
            rw [hstep.1] at ht'; cases Option.some.inj ht'
            rw [hstep.2.1, hstep.2.2, updateLevelState_floodSent, hprev]
            exact ⟨hih.1, by omega, by simp [show t < r + 1 by omega], hih.2.2.2.1, hih.2.2.2.2.1,
              hih.2.2.2.2.2⟩
          | none =>
            have hih0 := (ih u).1 hprev
            cases prom with
            | true =>
              have hstep := updateLevelState_join_of_none_promoted r (st r u).myId (st r u).hNbrs ℓ
                ((st r u).levels ℓ) flat hprev
              refine ⟨fun h ↦ (by rw [hstep.1] at h; cases h), fun t' ht' ↦ ?_⟩
              rw [hstep.1] at ht'; cases Option.some.inj ht'
              rw [hstep.2.1, hstep.2.2, (himmut r u).1, updateLevelState_floodSent, hprev,
                hih0.2.2]
              exact ⟨by omega, le_rfl, by simp, ⟨u, rfl⟩, fun _ ↦ rfl, fun _ h ↦ by cases h⟩
            | false =>
              by_cases hex : ∃ sid k pid, sid ∈ (st r u).hNbrs ∧
                  (sid, DetLeaderMsg.flood ℓ k pid) ∈ flat
              · obtain ⟨hjr, sid, k, pid, hk, hpar, hhn, hfl⟩ :=
                  updateLevelState_join_of_none_flood r (st r u).myId (st r u).hNbrs ℓ
                    ((st r u).levels ℓ) flat hprev hex
                rw [show flat = flattenDetLeaderMsgs (detKT0LeaderProtocol.inbox G id r (st r) u)
                  from rfl, mem_flattenDetLeaderMsgs_inbox_iff hid] at hfl
                rcases hfl with ⟨p, _, rfl, hsend⟩
                rcases (mem_detKT0LeaderSendMsgs_flood_iff r (st r p) (id u) ℓ k pid).mp hsend with
                  ⟨_, hpk, hpj, hpfs, _, _⟩
                obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.mp hpj
                have hihp := (ih p).2 tp htp
                have htp_eq : tp = r := by
                  rw [hihp.2.2.1, decide_eq_false_iff_not, not_lt] at hpfs
                  omega
                rcases htp_eq.symm with rfl
                rcases hihp.2.2.2.1 with ⟨c, hpc⟩
                rw [hpc] at hpk; cases Option.some.inj hpk
                have hpu : H.Adj p u := by
                  rw [(himmut r u).2, hhNbrs] at hhn; exact hhn.symm
                refine ⟨fun h ↦ (by rw [hjr] at h; cases h), fun t' ht' ↦ ?_⟩
                rw [hjr] at ht'; cases Option.some.inj ht'
                rw [hk, hpar, updateLevelState_floodSent, hprev, hih0.2.2]
                refine ⟨by omega, le_rfl, by simp, ⟨c, rfl⟩,
                  fun h ↦ (by cases h), fun pid' hpid' ↦ ?_⟩
                cases Option.some.inj hpid'
                exact ⟨p, rfl, hpu, htp, by rw [Nat.add_sub_cancel, hpc], by omega⟩
              · push Not at hex
                have hno := updateLevelState_join_of_none_no_flood r (st r u).myId (st r u).hNbrs ℓ
                  ((st r u).levels ℓ) flat hprev hex
                refine ⟨fun _ ↦ ⟨hno.2.1, hno.2.2, ?_⟩,
                  fun t' ht' ↦ (by rw [hno.1] at ht'; cases ht')⟩
                rw [updateLevelState_floodSent, hprev, hih0.2.2]; rfl
  -- Flooding propagates along every `H`-edge within `1` round:
  have hflood_step : ∀ u w t, H.Adj u w → ((st t u).levels ℓ).joinRound = some t →
      ((st (t + 1) w).levels ℓ).joinRound.isSome = true := by
    intro u w t huw hju
    have hbu := (hbasic t u).2 t hju
    rcases hbu.2.2.2.1 with ⟨c, hcu⟩
    have hact : ℓ ∈ (st t u).activeLevels :=
      detLeader_join_implies_active G id hNbrs t u ℓ
        (by change ((st t u).levels ℓ).joinRound.isSome = true; rw [hju]; rfl)
    have hsend : DetLeaderMsg.flood ℓ (id c) ((st t u).levels ℓ).par ∈
        detKT0LeaderSendMsgs t (st t u) (id w) := by
      rw [mem_detKT0LeaderSendMsgs_flood_iff]
      refine ⟨hact, hcu, by simp [hju], by rw [hbu.2.2.1]; simp,
        by rw [(himmut t u).2, hhNbrs]; exact huw, rfl⟩
    have hflat := (mem_flattenDetLeaderMsgs_inbox_iff hid t (st t) w (id u) _).mpr
      ⟨u, hHG huw.symm, rfl, hsend⟩
    rw [hst_succ, detKT0LeaderProtocol_recv_levels]
    suffices hprom : ∀ prom : Bool,
        (updateLevelState t (st t w).myId (st t w).hNbrs ℓ ((st t w).levels ℓ)
          (flattenDetLeaderMsgs (detKT0LeaderProtocol.inbox G id t (st t) w))
          prom).joinRound.isSome = true from hprom _
    intro prom
    cases hpw : ((st t w).levels ℓ).joinRound with
    | some tw =>
      rw [(updateLevelState_join_of_some t _ _ ℓ _ _ prom hpw).1]; rfl
    | none =>
      cases prom with
      | true => rw [(updateLevelState_join_of_none_promoted t _ _ ℓ _ _ hpw).1]; rfl
      | false =>
        have hex : ∃ sid k pid, sid ∈ (st t w).hNbrs ∧
            (sid, DetLeaderMsg.flood ℓ k pid) ∈
              flattenDetLeaderMsgs (detKT0LeaderProtocol.inbox G id t (st t) w) :=
          ⟨id u, id c, ((st t u).levels ℓ).par,
            by rw [(himmut t w).2, hhNbrs]; exact huw.symm, hflat⟩
        rw [(updateLevelState_join_of_none_flood t _ _ ℓ _ _ hpw hex).1]; rfl
  -- Helper: if `joinRound = some t` at some `s ≥ t`, then `joinRound = some t` already at `t`:
  have hjoin_at_exact : ∀ (u : V) (s t : ℕ), t ≤ s →
      ((st s u).levels ℓ).joinRound = some t → ((st t u).levels ℓ).joinRound = some t := by
    intro u s t hle hjs
    by_contra hne
    cases hprev : ((st t u).levels ℓ).joinRound with
    | some t' =>
      have hm := (detLeader_join_mono G id hNbrs hle u ℓ t' hprev).1
      rw [hjs] at hm; cases Option.some.inj hm; exact hne hprev
    | none =>
      have hrec : ∀ s', t ≤ s' → ((st s' u).levels ℓ).joinRound = some t → False := by
        intro s'
        induction s' with
        | zero =>
          intro hle' hj0
          have : t = 0 := Nat.le_zero.mp hle'
          subst this; rw [hprev] at hj0; cases hj0
        | succ s' ihs =>
          intro hle' hjs'
          by_cases heq : t = s' + 1
          · subst heq; rw [hprev] at hjs'; cases hjs'
          · rw [hst_succ, detKT0LeaderProtocol_recv_levels] at hjs'
            have hstep_s : ∀ prom : Bool,
                (updateLevelState s' (st s' u).myId (st s' u).hNbrs ℓ ((st s' u).levels ℓ)
                  (flattenDetLeaderMsgs (detKT0LeaderProtocol.inbox G id s' (st s') u))
                  prom).joinRound = some t → False := by
              intro prom hjs''
              cases hps : ((st s' u).levels ℓ).joinRound with
              | some ts =>
                rw [(updateLevelState_join_of_some s' _ _ ℓ _ _ prom hps).1] at hjs''
                cases Option.some.inj hjs''; exact ihs (by omega) hps
              | none =>
                cases prom with
                | true =>
                  rw [(updateLevelState_join_of_none_promoted s' _ _ ℓ _ _ hps).1] at hjs''
                  cases Option.some.inj hjs''; omega
                | false =>
                  by_cases hex : ∃ sid k pid, sid ∈ (st s' u).hNbrs ∧
                      (sid, DetLeaderMsg.flood ℓ k pid) ∈
                        flattenDetLeaderMsgs (detKT0LeaderProtocol.inbox G id s' (st s') u)
                  · rw [(updateLevelState_join_of_none_flood s' _ _ ℓ _ _ hps hex).1] at hjs''
                    cases Option.some.inj hjs''; omega
                  · push Not at hex
                    rw [(updateLevelState_join_of_none_no_flood s' _ _ ℓ _ _ hps hex).1] at hjs''
                    cases hjs''
            exact hstep_s _ hjs'
      exact hrec s hle hjs
  -- Every vertex joins by round `m + D_H`:
  rcases hEntry.exists_king with ⟨c₀, hc₀⟩
  have hjoined_by : ∀ k u, H.dist c₀ u ≤ k → ((st (m + k) u).levels ℓ).joinRound.isSome = true := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have huc : u = c₀ := by
        have h0 : H.dist c₀ u = 0 := Nat.le_zero.mp hu
        rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable] at h0
        exact h0.elim Eq.symm fun hnr ↦ absurd (hconnH c₀ u) hnr
      subst huc; simp only [Nat.add_zero, st]; rw [hc₀]; rfl
    | succ k ih =>
      intro u hu
      by_cases hlek : H.dist c₀ u ≤ k
      · obtain ⟨tu, htu⟩ := Option.isSome_iff_exists.mp (ih u hlek)
        rw [(detLeader_join_mono G id hNbrs (by omega : m + k ≤ m + (k + 1)) u ℓ tu htu).1]
        rfl
      · have hdu : H.dist c₀ u = k + 1 := by omega
        obtain ⟨walk, hlen⟩ := (hconnH c₀ u).exists_walk_length_eq_dist
        have hwnil : ¬ walk.Nil := by
          intro hnil; have := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil; omega
        let w := walk.penultimate
        have hwu : H.Adj w u := walk.adj_penultimate hwnil
        have hdw : H.dist c₀ w ≤ k := by
          dsimp only [w]
          have := H.dist_le walk.dropLast
          have hcat := congrArg SimpleGraph.Walk.length (walk.concat_dropLast hwu)
          rw [SimpleGraph.Walk.length_concat, hlen, hdu] at hcat
          omega
        obtain ⟨tw, htw⟩ := Option.isSome_iff_exists.mp (ih w hdw)
        have hbw := (hbasic (m + k) w).2 tw htw
        have htw_at := hjoin_at_exact w (m + k) tw hbw.2.1 htw
        obtain ⟨tu, htu⟩ := Option.isSome_iff_exists.mp (hflood_step w u tw hwu htw_at)
        rw [(detLeader_join_mono G id hNbrs (by omega : tw + 1 ≤ m + (k + 1)) u ℓ tu htu).1]
        rfl
  -- Extract frozen `(joinTime, kingOf, parOf)` from round `T_max := m + D_H`:
  let T_max := m + D_H
  have hex_T : ∀ u : V, ∃ t, ((st T_max u).levels ℓ).joinRound = some t := fun u ↦
    Option.isSome_iff_exists.mp (hjoined_by D_H u (hDH c₀ u))
  let joinTime : V → ℕ := fun u ↦ Classical.choose (hex_T u)
  have hjt_T : ∀ u, ((st T_max u).levels ℓ).joinRound = some (joinTime u) := fun u ↦
    Classical.choose_spec (hex_T u)
  have hjt_bounds : ∀ u, m ≤ joinTime u ∧ joinTime u ≤ T_max := fun u ↦
    ⟨((hbasic T_max u).2 (joinTime u) (hjt_T u)).1,
     ((hbasic T_max u).2 (joinTime u) (hjt_T u)).2.1⟩
  have hjt_at : ∀ u, ((st (joinTime u) u).levels ℓ).joinRound = some (joinTime u) := fun u ↦
    hjoin_at_exact u T_max (joinTime u) (hjt_bounds u).2 (hjt_T u)
  have hking_ex : ∀ u, ∃ c : V, ((st T_max u).levels ℓ).king = some (id c) := fun u ↦
    ((hbasic T_max u).2 (joinTime u) (hjt_T u)).2.2.2.1
  let kingOf : V → V := fun u ↦ Classical.choose (hking_ex u)
  have hking_T : ∀ u, ((st T_max u).levels ℓ).king = some (id (kingOf u)) := fun u ↦
    Classical.choose_spec (hking_ex u)
  let parOf : V → Option V := fun u ↦
    match h : ((st T_max u).levels ℓ).par with
    | none => none
    | some pid =>
      some (Classical.choose (((hbasic T_max u).2 (joinTime u) (hjt_T u)).2.2.2.2.2 pid h))
  have hpar_T : ∀ u, ((st T_max u).levels ℓ).par = (parOf u).map id := by
    intro u
    dsimp only [parOf]
    split
    · next h => exact h
    · next pid h =>
      have hspec := Classical.choose_spec
        (((hbasic T_max u).2 (joinTime u) (hjt_T u)).2.2.2.2.2 pid h)
      exact h.trans (congrArg some hspec.1)
  have hpar_none_king : ∀ u, parOf u = none → kingOf u = u := by
    intro u hp
    have hpn : ((st T_max u).levels ℓ).par = none := by rw [hpar_T u, hp]; rfl
    have hk := ((hbasic T_max u).2 (joinTime u) (hjt_T u)).2.2.2.2.1 hpn
    rw [hking_T u] at hk
    exact hid (Option.some.inj hk)
  have hpar_some_spec : ∀ u p, parOf u = some p →
      H.Adj p u ∧ joinTime u = joinTime p + 1 ∧ kingOf u = kingOf p := by
    intro u p hp
    have hpu : ((st T_max u).levels ℓ).par = some (id p) := by rw [hpar_T u, hp]; rfl
    obtain ⟨p', hp'id, hp'u, hjp', hkp', hgt⟩ :=
      ((hbasic T_max u).2 (joinTime u) (hjt_T u)).2.2.2.2.2 (id p) hpu
    cases hid hp'id
    have hbu := (hjt_bounds u).2
    have hjt_p : joinTime p = joinTime u - 1 := by
      have hm := (detLeader_join_mono G id hNbrs (by omega : joinTime u - 1 ≤ T_max) p ℓ _ hjp').1
      rw [hjt_T p] at hm; exact Option.some.inj hm
    have hkp_eq : kingOf u = kingOf p := by
      have hm := (detLeader_join_mono G id hNbrs (by omega : joinTime u - 1 ≤ T_max) p ℓ _ hjp').2.1
      rw [hking_T p] at hm
      rw [hking_T u] at hkp'
      exact hid (Option.some.inj (hkp'.symm.trans hm.symm))
    exact ⟨hp'u, by omega, hkp_eq⟩
  have hjoin_all : ∀ r u,
      ((st r u).levels ℓ).joinRound = (if joinTime u ≤ r then some (joinTime u) else none) ∧
      ((st r u).levels ℓ).king = (if joinTime u ≤ r then some (id (kingOf u)) else none) ∧
      ((st r u).levels ℓ).par = (if joinTime u ≤ r then (parOf u).map id else none) ∧
      ((st r u).levels ℓ).floodSent = decide (joinTime u < r) := by
    intro r u
    by_cases hle : joinTime u ≤ r
    · have hm := detLeader_join_mono G id hNbrs hle u ℓ (joinTime u) (hjt_at u)
      have hmT := detLeader_join_mono G id hNbrs (hjt_bounds u).2 u ℓ (joinTime u) (hjt_at u)
      have hbr := (hbasic r u).2 (joinTime u) hm.1
      simp only [hle, ↓reduceIte]
      exact ⟨hm.1, hm.2.1.trans (hmT.2.1.symm.trans (hking_T u)),
        hm.2.2.trans (hmT.2.2.symm.trans (hpar_T u)), hbr.2.2.1⟩
    · have hbu := (hjt_bounds u).2
      have hnone : ((st r u).levels ℓ).joinRound = none := by
        cases h : ((st r u).levels ℓ).joinRound with
        | none => rfl
        | some t =>
          have hm := (detLeader_join_mono G id hNbrs (by omega : r ≤ T_max) u ℓ t h).1
          rw [hjt_T u] at hm; cases Option.some.inj hm
          have := ((hbasic r u).2 (joinTime u) h).2.1; omega
      have hb0 := (hbasic r u).1 hnone
      simp only [hle, ↓reduceIte, hnone, hb0.1, hb0.2.1, hb0.2.2, true_and]
      have : ¬ joinTime u < r := by omega
      simp [this]
  let A : Finset V := Finset.univ.filter fun u ↦ parOf u = none
  have hAne : A.Nonempty := by
    refine ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h0 := hpar_T c₀
    have hj0 : ((st m c₀).levels ℓ).joinRound = some m := by dsimp only [st]; rw [hc₀]
    have hm := (detLeader_join_mono G id hNbrs (by omega : m ≤ T_max) c₀ ℓ m hj0).2.2
    rw [hc₀] at hm; dsimp only at hm; rw [hm] at h0
    cases h : parOf c₀ with
    | none => rfl
    | some _ => rw [h] at h0; simp at h0
  have hking_in_A : ∀ u, kingOf u ∈ A := by
    have hind : ∀ d u, joinTime u ≤ d → kingOf u ∈ A := by
      intro d
      induction d with
      | zero =>
        intro u hu
        cases hp : parOf u with
        | none =>
          rw [hpar_none_king u hp]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        | some p =>
          have := (hpar_some_spec u p hp).2.1; omega
      | succ d ih =>
        intro u hu
        cases hp : parOf u with
        | none =>
          rw [hpar_none_king u hp]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        | some p =>
          have hs := hpar_some_spec u p hp
          rw [hs.2.2]; exact ih p (by omega)
    intro u; exact hind (joinTime u) u le_rfl
  have hadj_jt : ∀ u w, H.Adj u w → joinTime w ≤ joinTime u + 1 := by
    intro u w huw
    have hjs := hflood_step u w (joinTime u) huw (hjt_at u)
    rw [(hjoin_all (joinTime u + 1) w).1] at hjs
    split_ifs at hjs with hle
    · exact hle
    · simp at hjs
  let kids : V → Finset V := fun u ↦ Finset.univ.filter fun c ↦ parOf c = some u
  let localKings : V → Finset ℕ := fun u ↦
    ((H.neighborFinset u).filter fun w ↦ kingOf w ≠ kingOf u).image (fun w ↦ id (kingOf w))
  let subTree : ℕ → V → Finset V :=
    Nat.rec (fun u ↦ {u}) (fun _ prev u ↦ insert u ((kids u).biUnion prev))
  -- Exact subtree equality for every king `c ∈ A`:
  have hsub_sub : ∀ h u, T_max - joinTime u ≤ h →
      ∀ v ∈ subTree (T_max - joinTime u) u, kingOf v = kingOf u := by
    intro h
    induction h with
    | zero =>
      intro u hu v hv
      have h0 : T_max - joinTime u = 0 := by omega
      rw [h0] at hv
      change v ∈ ({u} : Finset V) at hv
      rw [Finset.mem_singleton] at hv; subst hv; rfl
    | succ h ih =>
      intro u hu v hv
      by_cases h0 : T_max - joinTime u = 0
      · rw [h0] at hv
        change v ∈ ({u} : Finset V) at hv
        rw [Finset.mem_singleton] at hv; subst hv; rfl
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [hk] at hv
        rcases Finset.mem_insert.mp hv with rfl | hbi
        · rfl
        · rcases Finset.mem_biUnion.mp hbi with ⟨c, hc, hvc⟩
          have hpc : parOf c = some u := (Finset.mem_filter.mp hc).2
          have hs := hpar_some_spec c u hpc
          have hcb := (hjt_bounds c).2
          have hkeq : k = T_max - joinTime c := by omega
          rw [hkeq] at hvc
          exact (ih c (by omega) v hvc).trans hs.2.2
  have hsub_king : ∀ c ∈ A,
      subTree (T_max - joinTime c) c = Finset.univ.filter fun v ↦ kingOf v = c := by
    intro c hcA
    have hpc : parOf c = none := (Finset.mem_filter.mp hcA).2
    have hkc : kingOf c = c := hpar_none_king c hpc
    have hcb := (hjt_bounds c).1
    apply Finset.Subset.antisymm
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hsub_sub D_H c (by dsimp only [T_max]; omega) v hv).trans hkc⟩
    · intro v hv
      have hkv : kingOf v = c := (Finset.mem_filter.mp hv).2
      have hself : ∀ x : V, x ∈ subTree (T_max - joinTime x) x := fun x ↦ by
        cases h : T_max - joinTime x <;> simp [subTree]
      have hstep : ∀ x p, parOf x = some p →
          subTree (T_max - joinTime x) x ⊆ subTree (T_max - joinTime p) p := by
        intro x p hpx y hy
        have hs := hpar_some_spec x p hpx
        have hxb := (hjt_bounds x).2
        have heq : T_max - joinTime p = (T_max - joinTime x) + 1 := by omega
        rw [heq]
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpx⟩, hy⟩)
      have hwalk : ∀ d x, joinTime x ≤ d → kingOf x = c →
          subTree (T_max - joinTime x) x ⊆ subTree (T_max - joinTime c) c := by
        intro d
        induction d with
        | zero =>
          intro x hx hkx
          cases hpx : parOf x with
          | none =>
            have : x = c := (hpar_none_king x hpx).symm.trans hkx
            subst this; exact Finset.Subset.refl _
          | some p => have := (hpar_some_spec x p hpx).2.1; omega
        | succ d ih =>
          intro x hx hkx
          cases hpx : parOf x with
          | none =>
            have : x = c := (hpar_none_king x hpx).symm.trans hkx
            subst this; exact Finset.Subset.refl _
          | some p =>
            have hs := hpar_some_spec x p hpx
            exact (hstep x p hpx).trans (ih p (by omega) (hs.2.2.symm.trans hkx))
      exact hwalk (joinTime v) v le_rfl hkv (hself v)
  -- Helper: characterize level-`ℓ` flood messages in inbox:
  have hflood_inbox : ∀ r u sid k pid,
      (sid, DetLeaderMsg.flood ℓ k pid) ∈
        flattenDetLeaderMsgs (detKT0LeaderProtocol.inbox G id r (st r) u) ↔
      ∃ w : V, G.Adj u w ∧ H.Adj w u ∧ id w = sid ∧ joinTime w = r ∧
        k = id (kingOf w) ∧ pid = (parOf w).map id := by
    intro r u sid k pid
    rw [mem_flattenDetLeaderMsgs_inbox_iff hid]
    constructor
    · rintro ⟨w, hguw, rfl, hsend⟩
      rcases (mem_detKT0LeaderSendMsgs_flood_iff r (st r w) (id u) ℓ k pid).mp hsend with
        ⟨_, hwk, hwj, hwfs, hwhn, hwp⟩
      have hjw := hjoin_all r w
      rw [hjw.1] at hwj; rw [hjw.2.2.2] at hwfs
      split_ifs at hwj with hle
      · simp only [decide_eq_false_iff_not, not_lt] at hwfs
        have hrw : joinTime w = r := by omega
        rw [hjw.2.1] at hwk; simp only [hle, ↓reduceIte] at hwk
        rw [hjw.2.2.1] at hwp; simp only [hle, ↓reduceIte] at hwp
        rw [(himmut r w).2, hhNbrs] at hwhn
        exact ⟨w, hguw, hwhn, rfl, hrw, (Option.some.inj hwk).symm, hwp⟩
      · simp at hwj
    · rintro ⟨w, hguw, hhwu, rfl, hrw, rfl, rfl⟩
      refine ⟨w, hguw, rfl, ?_⟩
      have hjw := hjoin_all r w
      have hact : ℓ ∈ (st r w).activeLevels :=
        detLeader_join_implies_active G id hNbrs r w ℓ (by rw [hjw.1]; simp [hrw])
      rw [mem_detKT0LeaderSendMsgs_flood_iff]
      exact ⟨hact, by rw [hjw.2.1]; simp [hrw], by rw [hjw.1]; simp [hrw],
        by rw [hjw.2.2.2]; simp [hrw], by rw [(himmut r w).2, hhNbrs]; exact hhwu,
        by rw [hjw.2.2.1]; simp [hrw]⟩
  -- Exact `children` and `nbrKing`:
  have hkids_sub : ∀ r u, ((st r u).levels ℓ).children ⊆ (kids u).image id := by
    intro r
    induction r with
    | zero =>
      intro u
      by_cases hm0 : m = 0
      · subst hm0
        rcases hEntry.at_start u with h | h <;>
          (rw [h, LevelState.empty_eq]; exact Finset.empty_subset _)
      · rw [(hEntry.dormant_before 0 (by omega) u).2, LevelState.empty_eq]
        exact Finset.empty_subset _
    | succ r ih =>
      intro u cid hcid
      rw [hst_succ, detKT0LeaderProtocol_recv_levels, mem_updateLevelState_children_iff] at hcid
      rcases hcid with hold | ⟨_, k, hfl⟩
      · exact ih u hold
      · rw [(himmut r u).1, hflood_inbox] at hfl
        rcases hfl with ⟨c, _, _, rfl, _, _, hpc⟩
        cases h : parOf c with
        | none => rw [h] at hpc; simp at hpc
        | some q =>
          rw [h] at hpc; simp only [Option.map_some, Option.some.injEq] at hpc
          cases hid hpc.symm
          exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  have hkids_mono : ∀ r₁ r₂, r₁ ≤ r₂ → ∀ u,
      ((st r₁ u).levels ℓ).children ⊆ ((st r₂ u).levels ℓ).children := by
    intro r₁ r₂ hle u
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero => exact Finset.Subset.refl _
    | succ d ihd =>
      refine ihd.trans fun x hx ↦ ?_
      rw [← Nat.add_assoc, hst_succ, detKT0LeaderProtocol_recv_levels,
        mem_updateLevelState_children_iff]
      exact Or.inl hx
  have hkids_eq : ∀ r u, joinTime u + 2 ≤ r → ((st r u).levels ℓ).children = (kids u).image id := by
    intro r u hr
    apply Finset.Subset.antisymm (hkids_sub r u)
    intro cid hcid
    rcases Finset.mem_image.mp hcid with ⟨c, hc, rfl⟩
    have hpc : parOf c = some u := (Finset.mem_filter.mp hc).2
    have hs := hpar_some_spec c u hpc
    have hin : id c ∈ ((st (joinTime c + 1) u).levels ℓ).children := by
      rw [hst_succ, detKT0LeaderProtocol_recv_levels, mem_updateLevelState_children_iff]
      refine Or.inr ⟨by rw [(himmut _ u).2, hhNbrs]; exact hs.1, id (kingOf c), ?_⟩
      rw [(himmut _ u).1, hflood_inbox]
      exact ⟨c, hHG hs.1, hs.1.symm, rfl, rfl, rfl, by simp [hpc]⟩
    exact hkids_mono (joinTime c + 1) r (by omega) u hin
  have hnk_sound_gen : ∀ r u sid k, ((st r u).levels ℓ).nbrKing sid = some k →
      ∃ w : V, id w = sid ∧ H.Adj u w ∧ k = id (kingOf w) := by
    intro r
    induction r with
    | zero =>
      intro u sid k hk
      by_cases hm0 : m = 0
      · subst hm0
        rcases hEntry.at_start u with h | h <;> (rw [h, LevelState.empty_eq] at hk; simp at hk)
      · rw [(hEntry.dormant_before 0 (by omega) u).2, LevelState.empty_eq] at hk; simp at hk
    | succ r ih =>
      intro u sid k hk
      rw [hst_succ, detKT0LeaderProtocol_recv_levels] at hk
      rcases updateLevelState_nbrKing_eq_some_elim _ _ _ _ _ _ _ hk with
        hold | ⟨_, _, pid, hfl⟩
      · exact ih u sid k hold
      · rw [hflood_inbox] at hfl
        rcases hfl with ⟨w', _, hwu, rfl, _, rfl, _⟩
        exact ⟨w', rfl, hwu.symm, rfl⟩
  have hnk_sound : ∀ r u w k, ((st r u).levels ℓ).nbrKing (id w) = some k →
      H.Adj u w ∧ k = id (kingOf w) := fun r u w k hk ↦ by
    rcases hnk_sound_gen r u (id w) k hk with ⟨w', hw', hadj, hk'⟩
    cases hid hw'
    exact ⟨hadj, hk'⟩
  have hnk_mono : ∀ r₁ r₂, r₁ ≤ r₂ → ∀ u x k,
      ((st r₁ u).levels ℓ).nbrKing x = some k → ((st r₂ u).levels ℓ).nbrKing x = some k := by
    intro r₁ r₂ hle u x k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero => exact hk
    | succ d ihd =>
      rw [← Nat.add_assoc, hst_succ, detKT0LeaderProtocol_recv_levels]
      exact updateLevelState_nbrKing_of_some _ _ _ _ _ _ _ ihd
  have hnk_eq : ∀ r u w, H.Adj u w → joinTime u + 2 ≤ r →
      ((st r u).levels ℓ).nbrKing (id w) = some (id (kingOf w)) := by
    intro r u w huw hr
    have hjw : joinTime w ≤ joinTime u + 1 := hadj_jt u w huw
    have hex : ∃ k', ((st (joinTime w + 1) u).levels ℓ).nbrKing (id w) = some k' := by
      rw [hst_succ, detKT0LeaderProtocol_recv_levels]
      apply updateLevelState_nbrKing_isSome_of_mem _ _ _ _ _ _ _
        (by rw [(himmut _ u).2, hhNbrs]; exact huw)
      rw [hflood_inbox]
      exact ⟨w, hHG huw, huw.symm, rfl, rfl, rfl, rfl⟩
    rcases hex with ⟨k', hk'⟩
    have hkeq := (hnk_sound (joinTime w + 1) u w k' hk').2
    rw [hkeq] at hk'
    exact hnk_mono (joinTime w + 1) r (by omega) u (id w) _ hk'
  have hlok_sub : ∀ r u, ((st r u).levels ℓ).localOtherKings (hNbrs u) ⊆ localKings u := by
    intro r u k' hk'
    rw [mem_localOtherKings_iff] at hk'
    rcases hk' with ⟨myK, sid, hmyk, _, hnk, hne⟩
    have hj := hjoin_all r u
    rw [hj.2.1] at hmyk
    split_ifs at hmyk with hle
    cases Option.some.inj hmyk
    rcases hnk_sound_gen r u sid k' hnk with ⟨w, rfl, huw, rfl⟩
    refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
      ⟨(SimpleGraph.mem_neighborFinset H u w).mpr huw, fun h ↦ hne (congrArg id h)⟩, rfl⟩
  have hlok_eq : ∀ r u, joinTime u + 2 ≤ r →
      ((st r u).levels ℓ).localOtherKings (hNbrs u) = localKings u := by
    intro r u hr
    apply Finset.Subset.antisymm (hlok_sub r u)
    intro k' hk'
    rcases Finset.mem_image.mp hk' with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨huw, hne⟩
    rw [SimpleGraph.mem_neighborFinset] at huw
    rw [mem_localOtherKings_iff]
    refine ⟨id (kingOf u), id w, ?_, (hhNbrs u w).mpr huw, hnk_eq r u w huw hr,
      fun h ↦ hne (hid h)⟩
    rw [(hjoin_all r u).2.1]; simp [show joinTime u ≤ r by omega]
  have hokn_sub : ∀ r u, ((st r u).levels ℓ).otherKingNbrs (hNbrs u) ⊆
      ((H.neighborFinset u).filter fun w ↦ kingOf w ≠ kingOf u).image id := by
    intro r u sid hsid
    rw [mem_otherKingNbrs_iff] at hsid
    rcases hsid with ⟨myK, k', hmyk, _, hnk, hne⟩
    have hj := hjoin_all r u
    rw [hj.2.1] at hmyk
    split_ifs at hmyk with hle
    cases Option.some.inj hmyk
    rcases hnk_sound_gen r u sid k' hnk with ⟨w, rfl, huw, rfl⟩
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
      ⟨(SimpleGraph.mem_neighborFinset H u w).mpr huw, fun h ↦ hne (congrArg id h)⟩, rfl⟩
  have hokn_eq : ∀ r u, joinTime u + 2 ≤ r →
      ((st r u).levels ℓ).otherKingNbrs (hNbrs u) =
        ((H.neighborFinset u).filter fun w ↦ kingOf w ≠ kingOf u).image id := by
    intro r u hr
    apply Finset.Subset.antisymm (hokn_sub r u)
    intro sid hsid
    rcases Finset.mem_image.mp hsid with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨huw, hne⟩
    rw [SimpleGraph.mem_neighborFinset] at huw
    rw [mem_otherKingNbrs_iff]
    refine ⟨id (kingOf u), id (kingOf w), ?_, (hhNbrs u w).mpr huw, hnk_eq r u w huw hr,
      fun h ↦ hne (hid h)⟩
    rw [(hjoin_all r u).2.1]; simp [show joinTime u ≤ r by omega]
  -- Phase 2 (`conv` bottom-up induction on height `h ≥ T_max - joinTime u`):
  have hconv_mono : ∀ r₁ r₂, r₁ ≤ r₂ → ∀ u,
      ((st r₁ u).levels ℓ).convAcc ⊆ ((st r₂ u).levels ℓ).convAcc ∧
      ((st r₁ u).levels ℓ).convHeard ⊆ ((st r₂ u).levels ℓ).convHeard ∧
      (((st r₁ u).levels ℓ).convSent = true → ((st r₂ u).levels ℓ).convSent = true) := by
    intro r₁ r₂ hle u
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun h ↦ h⟩
    | succ d ihd =>
      rw [← Nat.add_assoc, hst_succ, detKT0LeaderProtocol_recv_levels]
      refine ⟨fun x hx ↦ (mem_updateLevelState_convAcc_iff _ _ _ _ _ _ _ _).mpr (Or.inl (ihd.1 hx)),
        fun x hx ↦ (mem_updateLevelState_convHeard_iff _ _ _ _ _ _ _ _).mpr (Or.inl (ihd.2.1 hx)),
        fun h ↦ by rw [updateLevelState_convSent]; simp [ihd.2.2 h]⟩
  have hconv_sent_implies_heard : ∀ r u c, c ∈ kids u →
      ((st r c).levels ℓ).convSent = true → id c ∈ ((st r u).levels ℓ).convHeard := by
    intro r
    induction r with
    | zero =>
      intro u c _ h
      by_cases hm0 : m = 0
      · subst hm0
        rcases hEntry.at_start c with h0 | h0 <;> (rw [h0, LevelState.empty_eq] at h; cases h)
      · rw [(hEntry.dormant_before 0 (by omega) c).2, LevelState.empty_eq] at h; cases h
    | succ r ih =>
      intro u c hc hsent
      rw [hst_succ, detKT0LeaderProtocol_recv_levels, updateLevelState_convSent] at hsent
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsent
      rcases hsent with hold | ⟨hnotk, hready⟩
      · exact (hconv_mono r (r + 1) (Nat.le_succ r) u).2.1 (ih u c hc hold)
      · by_cases halready : ((st r c).levels ℓ).convSent = true
        · exact (hconv_mono r (r + 1) (Nat.le_succ r) u).2.1 (ih u c hc halready)
        · have hpc : parOf c = some u := (Finset.mem_filter.mp hc).2
          have hs := hpar_some_spec c u hpc
          have hge_c : joinTime c + 2 ≤ r := by
            rw [LevelState.readyToConv_eq, (hjoin_all r c).1] at hready
            split_ifs at hready with hle
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hready; exact hready.1
          have hact : ℓ ∈ (st r c).activeLevels :=
            detLeader_join_implies_active G id hNbrs r c ℓ
              (by rw [(hjoin_all r c).1]; simp [show joinTime c ≤ r by omega])
          have hpar_c : ((st r c).levels ℓ).par = some (id u) := by
            rw [(hjoin_all r c).2.2.1]; simp [show joinTime c ≤ r by omega, hpc]
          have hsend : DetLeaderMsg.conv ℓ (((st r c).levels ℓ).ownAdjKings (hNbrs c)) ∈
              detKT0LeaderSendMsgs r (st r c) (id u) := by
            rw [mem_detKT0LeaderSendMsgs_conv_iff, (himmut r c).2]
            exact ⟨hact, hnotk, hready, by simpa using halready, hpar_c, rfl⟩
          have hflat := (mem_flattenDetLeaderMsgs_inbox_iff hid r (st r) u (id c) _).mpr
            ⟨c, hHG hs.1, rfl, hsend⟩
          rw [hst_succ, detKT0LeaderProtocol_recv_levels, mem_updateLevelState_convHeard_iff,
            (himmut r u).2]
          exact Or.inr ⟨(hhNbrs u c).mpr hs.1, _, hflat⟩
  have hconv_ind : ∀ h : ℕ, ∀ u : V, T_max - joinTime u ≤ h →
      (∀ r : ℕ,
        ((st r u).levels ℓ).ownAdjKings (hNbrs u) ⊆
          (subTree (T_max - joinTime u) u).biUnion localKings ∧
        ((st r u).levels ℓ).convHeard ⊆ (kids u).image id ∧
        (((st r u).levels ℓ).readyToConv r = true →
          ((st r u).levels ℓ).ownAdjKings (hNbrs u) =
            (subTree (T_max - joinTime u) u).biUnion localKings)) ∧
      (∀ r : ℕ, T_max + 2 + h ≤ r →
        ((st r u).levels ℓ).readyToConv r = true ∧
        (parOf u ≠ none → ((st (r + 1) u).levels ℓ).convSent = true)) := by
    intro h
    induction h with
    | zero =>
      intro u hle
      have hjt_eq : joinTime u = T_max := by have := (hjt_bounds u).2; omega
      have hno_kid : kids u = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        have hs := hpar_some_spec c u (Finset.mem_filter.mp hc).2
        have := (hjt_bounds c).2; omega
      have hsub0 : subTree (T_max - joinTime u) u = {u} := by
        have : T_max - joinTime u = 0 := by omega
        simp [this, subTree]
      have hconv0 : ∀ r, ((st r u).levels ℓ).convAcc = ∅ ∧ ((st r u).levels ℓ).convHeard = ∅ := by
        intro r
        induction r with
        | zero =>
          by_cases hm0 : m = 0
          · subst hm0
            rcases hEntry.at_start u with h0 | h0 <;>
              (rw [h0, LevelState.empty_eq]; exact ⟨rfl, rfl⟩)
          · rw [(hEntry.dormant_before 0 (by omega) u).2, LevelState.empty_eq]; exact ⟨rfl, rfl⟩
        | succ r ihr =>
          have hno_msg : ∀ sid ak, (sid, DetLeaderMsg.conv ℓ ak) ∉
              flattenDetLeaderMsgs (detKT0LeaderProtocol.inbox G id r (st r) u) := by
            intro sid ak hfl
            rw [mem_flattenDetLeaderMsgs_inbox_iff hid] at hfl
            rcases hfl with ⟨c, _, rfl, hsend⟩
            have hpar_c := ((mem_detKT0LeaderSendMsgs_conv_iff _ _ _ _ _).mp hsend).2.2.2.2.1
            rw [(hjoin_all r c).2.2.1] at hpar_c
            split_ifs at hpar_c with hlec
            cases hpc : parOf c with
            | none => rw [hpc] at hpar_c; simp at hpar_c
            | some q =>
              rw [hpc] at hpar_c; simp only [Option.map_some, Option.some.injEq] at hpar_c
              cases hid hpar_c
              have hc : c ∈ kids u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩
              rw [hno_kid] at hc; cases hc
          constructor
          · rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            rw [hst_succ, detKT0LeaderProtocol_recv_levels, mem_updateLevelState_convAcc_iff] at hx
            rcases hx with hold | ⟨sid, ak, _, hfl, _⟩
            · rw [ihr.1] at hold; cases hold
            · exact hno_msg sid ak hfl
          · rw [Finset.eq_empty_iff_forall_notMem]
            intro sid hsid
            rw [hst_succ, detKT0LeaderProtocol_recv_levels, mem_updateLevelState_convHeard_iff]
              at hsid
            rcases hsid with hold | ⟨_, ak, hfl⟩
            · rw [ihr.2] at hold; cases hold
            · exact hno_msg sid ak hfl
      refine ⟨fun r ↦ ⟨?_, ?_, ?_⟩, fun r hr ↦ ?_⟩
      · rw [LevelState.ownAdjKings_eq, (hconv0 r).1, Finset.union_empty, hsub0,
          Finset.singleton_biUnion]
        exact hlok_sub r u
      · rw [(hconv0 r).2]; exact Finset.empty_subset _
      · intro hready
        have hge : joinTime u + 2 ≤ r := by
          rw [LevelState.readyToConv_eq, (hjoin_all r u).1] at hready
          split_ifs at hready with hleu
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hready; exact hready.1
        rw [LevelState.ownAdjKings_eq, (hconv0 r).1, Finset.union_empty, hsub0,
          Finset.singleton_biUnion, hlok_eq r u hge]
      · have hready : ((st r u).levels ℓ).readyToConv r = true := by
          rw [LevelState.readyToConv_eq, (hjoin_all r u).1, hkids_eq r u (by omega), hno_kid,
            Finset.image_empty]
          simp [show joinTime u ≤ r by omega, show joinTime u + 2 ≤ r by omega]
        refine ⟨hready, fun hne ↦ ?_⟩
        rw [hst_succ, detKT0LeaderProtocol_recv_levels, updateLevelState_convSent]
        have hisk : ((st r u).levels ℓ).isKing = false := by
          rw [LevelState.isKing_eq, (hjoin_all r u).2.2.1]
          cases hp : parOf u with
          | none => exact absurd hp hne
          | some q => simp [show joinTime u ≤ r by omega]
        simp [hisk, hready]
    | succ h ih =>
      intro u hle
      have hchild_ih : ∀ c ∈ kids u,
          (∀ r : ℕ,
            ((st r c).levels ℓ).ownAdjKings (hNbrs c) ⊆
              (subTree (T_max - joinTime c) c).biUnion localKings ∧
            ((st r c).levels ℓ).convHeard ⊆ (kids c).image id ∧
            (((st r c).levels ℓ).readyToConv r = true →
              ((st r c).levels ℓ).ownAdjKings (hNbrs c) =
                (subTree (T_max - joinTime c) c).biUnion localKings)) ∧
          (∀ r : ℕ, T_max + 2 + h ≤ r →
            ((st r c).levels ℓ).readyToConv r = true ∧
            (parOf c ≠ none → ((st (r + 1) c).levels ℓ).convSent = true)) := by
        intro c hc
        have hs := hpar_some_spec c u (Finset.mem_filter.mp hc).2
        exact ih c (by omega)
      have hsub_exp : subTree (T_max - joinTime u) u =
          insert u ((kids u).biUnion fun c ↦ subTree (T_max - joinTime c) c) := by
        by_cases h0 : T_max - joinTime u = 0
        · have hno_kid : kids u = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro c hc
            have hs := hpar_some_spec c u (Finset.mem_filter.mp hc).2
            have := (hjt_bounds c).2; omega
          simp [h0, subTree, hno_kid]
        · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0
          rw [hd]
          change insert u ((kids u).biUnion fun c ↦ subTree d c) = _
          congr 1
          refine Finset.biUnion_congr rfl fun c hc ↦ ?_
          have hs := hpar_some_spec c u (Finset.mem_filter.mp hc).2
          have := (hjt_bounds c).2
          rw [show T_max - joinTime c = d by omega]
      have hpart1 : ∀ r,
          ((st r u).levels ℓ).convAcc ⊆
            ((kids u).biUnion fun c ↦ subTree (T_max - joinTime c) c).biUnion localKings ∧
          ((st r u).levels ℓ).convHeard ⊆ (kids u).image id ∧
          (∀ c ∈ kids u, id c ∈ ((st r u).levels ℓ).convHeard →
            (subTree (T_max - joinTime c) c).biUnion localKings ⊆ ((st r u).levels ℓ).convAcc) := by
        intro r
        induction r with
        | zero =>
          by_cases hm0 : m = 0
          · subst hm0
            rcases hEntry.at_start u with h0 | h0 <;>
              (rw [h0, LevelState.empty_eq]; exact ⟨Finset.empty_subset _, Finset.empty_subset _,
                fun _ _ hm ↦ by simp at hm⟩)
          · rw [(hEntry.dormant_before 0 (by omega) u).2, LevelState.empty_eq]
            exact ⟨Finset.empty_subset _, Finset.empty_subset _, fun _ _ hm ↦ by simp at hm⟩
        | succ r ihr =>
          have hmsg_eq : ∀ sid ak, (sid, DetLeaderMsg.conv ℓ ak) ∈
              flattenDetLeaderMsgs (detKT0LeaderProtocol.inbox G id r (st r) u) →
              ∃ c ∈ kids u, id c = sid ∧
                ak = (subTree (T_max - joinTime c) c).biUnion localKings := by
            intro sid ak hfl
            rw [mem_flattenDetLeaderMsgs_inbox_iff hid] at hfl
            rcases hfl with ⟨c, _, rfl, hsend⟩
            rcases (mem_detKT0LeaderSendMsgs_conv_iff r (st r c) (id u) ℓ ak).mp hsend with
              ⟨_, _, hready_c, _, hpar_c, rfl⟩
            rw [(hjoin_all r c).2.2.1] at hpar_c
            split_ifs at hpar_c with hlec
            cases hpc : parOf c with
            | none => rw [hpc] at hpar_c; simp at hpar_c
            | some q =>
              rw [hpc] at hpar_c; simp only [Option.map_some, Option.some.injEq] at hpar_c
              cases hid hpar_c
              have hc : c ∈ kids u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩
              rw [(himmut r c).2]
              exact ⟨c, hc, rfl, ((hchild_ih c hc).1 r).2.2 hready_c⟩
          refine ⟨?_, ?_, ?_⟩
          · intro x hx
            rw [hst_succ, detKT0LeaderProtocol_recv_levels, mem_updateLevelState_convAcc_iff] at hx
            rcases hx with hold | ⟨sid, ak, _, hfl, hxa⟩
            · exact ihr.1 hold
            · obtain ⟨c, hc, _, rfl⟩ := hmsg_eq sid ak hfl
              rcases Finset.mem_biUnion.mp hxa with ⟨v, hv, hxv⟩
              exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_biUnion.mpr ⟨c, hc, hv⟩, hxv⟩
          · intro sid hsid
            rw [hst_succ, detKT0LeaderProtocol_recv_levels, mem_updateLevelState_convHeard_iff]
              at hsid
            rcases hsid with hold | ⟨_, ak, hfl⟩
            · exact ihr.2.1 hold
            · obtain ⟨c, hc, rfl, _⟩ := hmsg_eq sid ak hfl
              exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
          · intro c hc hmem
            rw [hst_succ, detKT0LeaderProtocol_recv_levels, mem_updateLevelState_convHeard_iff]
              at hmem
            rcases hmem with hold | ⟨hhn, ak, hfl⟩
            · exact (ihr.2.2 c hc hold).trans (hconv_mono r (r + 1) (Nat.le_succ r) u).1
            · obtain ⟨c', _, heqc, hak⟩ := hmsg_eq (id c) ak hfl
              cases hid heqc
              intro x hx
              rw [hst_succ, detKT0LeaderProtocol_recv_levels, mem_updateLevelState_convAcc_iff]
              exact Or.inr ⟨id c, ak, hhn, hfl, hak ▸ hx⟩
      refine ⟨fun r ↦ ⟨?_, (hpart1 r).2.1, ?_⟩, fun r hr ↦ ?_⟩
      · rw [LevelState.ownAdjKings_eq, hsub_exp, Finset.biUnion_insert]
        exact Finset.union_subset_union (hlok_sub r u) (hpart1 r).1
      · intro hready
        have hge : joinTime u + 2 ≤ r := by
          rw [LevelState.readyToConv_eq, (hjoin_all r u).1] at hready
          split_ifs at hready with hleu
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hready; exact hready.1
        have hch_sub : (kids u).image id ⊆ ((st r u).levels ℓ).convHeard := by
          rw [LevelState.readyToConv_eq, (hjoin_all r u).1, hkids_eq r u hge] at hready
          simp only [show joinTime u ≤ r by omega, ↓reduceIte, Bool.and_eq_true,
            decide_eq_true_eq] at hready
          exact hready.2
        rw [LevelState.ownAdjKings_eq, hlok_eq r u hge, hsub_exp, Finset.biUnion_insert]
        congr 1
        apply Finset.Subset.antisymm (hpart1 r).1
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨v, hv, hxv⟩
        rcases Finset.mem_biUnion.mp hv with ⟨c, hc, hvc⟩
        exact (hpart1 r).2.2 c hc (hch_sub (Finset.mem_image.mpr ⟨c, hc, rfl⟩))
          (Finset.mem_biUnion.mpr ⟨v, hvc, hxv⟩)
      · have hheard : (kids u).image id ⊆ ((st r u).levels ℓ).convHeard := by
          intro sid hsid
          rcases Finset.mem_image.mp hsid with ⟨c, hc, rfl⟩
          have hpc : parOf c = some u := (Finset.mem_filter.mp hc).2
          have hcsent : ((st (T_max + 2 + h + 1) c).levels ℓ).convSent = true :=
            ((hchild_ih c hc).2 (T_max + 2 + h) le_rfl).2 (by simp [hpc])
          exact hconv_sent_implies_heard r u c hc
            ((hconv_mono (T_max + 2 + h + 1) r (by omega) c).2.2 hcsent)
        have hju_le := (hjt_bounds u).2
        have hready : ((st r u).levels ℓ).readyToConv r = true := by
          rw [LevelState.readyToConv_eq, (hjoin_all r u).1, hkids_eq r u (by omega)]
          simp [show joinTime u ≤ r by omega, show joinTime u + 2 ≤ r by omega, hheard]
        refine ⟨hready, fun hne ↦ ?_⟩
        rw [hst_succ, detKT0LeaderProtocol_recv_levels, updateLevelState_convSent]
        have hisk : ((st r u).levels ℓ).isKing = false := by
          rw [LevelState.isKing_eq, (hjoin_all r u).2.2.1]
          cases hp : parOf u with
          | none => exact absurd hp hne
          | some q => simp [show joinTime u ≤ r by omega]
        simp [hisk, hready]
  refine ⟨joinTime, kingOf, parOf, hAne, hjt_bounds, hpar_none_king, hpar_some_spec,
    hking_in_A, hadj_jt, hsub_king, hjoin_all, hkids_sub, hkids_eq, hnk_sound, hnk_eq,
    hlok_sub, hlok_eq, hokn_sub, hokn_eq, ?_, ?_⟩
  · intro r u
    exact (hconv_ind (T_max - joinTime u) u le_rfl).1 r
  · intro u r hr
    have hbounds := hjt_bounds u
    have hge : T_max + 2 + (T_max - joinTime u) ≤ r := by dsimp only [T_max]; omega
    exact (hconv_ind (T_max - joinTime u) u le_rfl).2 r hge


end SingleLevelFloodConv

end Papers.arxiv_2411_07011
