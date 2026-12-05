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

public import Papers.arxiv_2411_07011.DetLeaderFlood

/-!
# Single-Level Analysis of `detKT0LeaderProtocol` (Leader Broadcast vs. 2-Cycle Halving Promotion)

This module builds on `detLeader_level_flood_conv` to complete the single-level analysis of
`detKT0LeaderProtocol`:

1. **Case 1 (`|A_ℓ| = 1`, unique king `c₀`)**: proves that zero promotions occur from level `ℓ`,
   every `leaderVal` at level `ℓ` is `none` or `some (id c₀)`, and every vertex holds
   `leaderVal = some (id c₀)` with `ℓ ∈ activeLevels` for all rounds `r ≥ m + 3 * D_H + 3`.
2. **Case 2 (`2 ≤ |A_ℓ|`)**: applies `twoCycle_halving` to prove exact `propose`, `tell`, and
   `matchUp` invariants, shows zero `leaderVal` announcements occur at level `ℓ`, and constructs
   the next-level `LevelEntry G id hNbrs (ℓ + 1) m'` with `1 ≤ m' ≤ m + 4 * D_H + 5` and a
   nonempty promotion set `K' ⊆ A_ℓ` satisfying `2 * K'.card ≤ A_ℓ.card` that contains every
   level-`(ℓ + 1)` king.

## Main results

- `Papers.arxiv_2411_07011.detLeader_level_step`
-/

public section

namespace Papers.arxiv_2411_07011

open Finset

section SingleLevelStep

/-- Every vertex that joins level `ℓ + 1` as a king (`par = none`) at a round `t ≥ 1` must have
satisfied `shouldPromote = true` at level `ℓ` on round `t - 1`. -/
lemma detLeader_succ_king_promoted {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (hNbrs : V → Finset ℕ) (ℓ t : ℕ) (ht : 1 ≤ t) (u : V)
    (hnone : ((detKT0LeaderProtocol.state G id hNbrs (t - 1) u).levels (ℓ + 1)).joinRound = none)
    (hjoin : ((detKT0LeaderProtocol.state G id hNbrs t u).levels (ℓ + 1)).joinRound = some t)
    (hpar : ((detKT0LeaderProtocol.state G id hNbrs t u).levels (ℓ + 1)).par = none) :
    ((detKT0LeaderProtocol.state G id hNbrs (t - 1) u).levels ℓ).shouldPromote
      (id u) (hNbrs u) (t - 1) = true := by
  have hts : t = (t - 1) + 1 := by omega
  rw [hts] at hjoin hpar
  rw [KT1Protocol.state_succ, detKT0LeaderProtocol_recv_levels] at hjoin hpar
  dsimp only at hjoin hpar
  have him := detLeader_immut G id hNbrs (t - 1) u
  rw [him.1, him.2] at hjoin hpar
  cases hpr : ((detKT0LeaderProtocol.state G id hNbrs (t - 1) u).levels ℓ).shouldPromote
      (id u) (hNbrs u) (t - 1) with
  | true => rfl
  | false =>
    rw [hpr] at hjoin hpar
    set st := detKT0LeaderProtocol.state G id hNbrs (t - 1)
    set flat := flattenDetLeaderMsgs (detKT0LeaderProtocol.inbox G id (t - 1) st u)
    by_cases hex : ∃ sid k pid, sid ∈ hNbrs u ∧
        (sid, DetLeaderMsg.flood (ℓ + 1) k pid) ∈ flat
    · obtain ⟨_, sid, k, pid, _, hp', _, _⟩ :=
        updateLevelState_join_of_none_flood (t - 1) (id u) (hNbrs u) (ℓ + 1)
          ((st u).levels (ℓ + 1)) flat hnone hex
      rw [hp'] at hpar; cases hpar
    · push Not at hex
      have hno := updateLevelState_join_of_none_no_flood (t - 1) (id u) (hNbrs u) (ℓ + 1)
        ((st u).levels (ℓ + 1)) flat hnone hex
      rw [hno.1] at hjoin; cases hjoin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complete single-level step theorem for `detKT0LeaderProtocol` under `LevelEntry G id hNbrs ℓ m`.
-/
theorem detLeader_level_step (G H : SimpleGraph V) [DecidableRel G.Adj]
    (hHG : H ≤ G) (hconnH : H.Connected) {id : V → ℕ} (hid : Function.Injective id)
    (hNbrs : V → Finset ℕ) (hhNbrs : ∀ u v, id v ∈ hNbrs u ↔ H.Adj u v)
    (D_H : ℕ) (hDH : ∀ u v : V, H.dist u v ≤ D_H)
    {ℓ m : ℕ} (hEntry : LevelEntry G id hNbrs ℓ m) :
    let st := detKT0LeaderProtocol.state G id hNbrs
    ∃ (A : Finset V) (parOf : V → Option V),
      A.Nonempty ∧
      (∀ r u, ((st r u).levels ℓ).children ⊆
        (Finset.univ.filter fun c ↦ parOf c = some u).image id) ∧
      (∀ u ∈ A, ∃ t, m ≤ t ∧
        ((st t u).levels ℓ).joinRound = some t ∧ ((st t u).levels ℓ).par = none ∧
        (1 ≤ t → ((st (t - 1) u).levels ℓ).joinRound = none)) ∧
      ((∃ c₀ : V, A = {c₀} ∧
        (∀ r u, ((st r u).levels ℓ).shouldPromote (id u) (hNbrs u) r = false) ∧
        (∀ r u lid, ((st r u).levels ℓ).leaderVal = some lid → lid = id c₀) ∧
        (∀ r u, m + 3 * D_H + 3 ≤ r →
          ℓ ∈ (st r u).activeLevels ∧ ((st r u).levels ℓ).leaderVal = some (id c₀))) ∨
       (∃ (K' : Finset V) (m' : ℕ),
        K' ⊆ A ∧ K'.Nonempty ∧ 2 * K'.card ≤ A.card ∧ 1 ≤ m' ∧ m' ≤ m + 4 * D_H + 5 ∧
        LevelEntry G id hNbrs (ℓ + 1) m' ∧
        (∀ r u, ((st r u).levels ℓ).leaderVal = none) ∧
        (∀ r u, ((st r u).levels ℓ).shouldPromote (id u) (hNbrs u) r = true → u ∈ K'))) := by
  classical
  dsimp only
  set st := detKT0LeaderProtocol.state G id hNbrs
  have hst_succ : ∀ r v, st (r + 1) v =
      detKT0LeaderProtocol.recv r (st r v) (detKT0LeaderProtocol.inbox G id r (st r) v) :=
    fun r v ↦ KT1Protocol.state_succ _ G id hNbrs r v
  have himmut : ∀ r u, (st r u).myId = id u ∧ (st r u).hNbrs = hNbrs u :=
    detLeader_immut G id hNbrs
  obtain ⟨joinTime, kingOf, parOf, hAne, hjt_bounds, hpar_none_king, hpar_some_spec,
    hking_in_A, hadj_jt, hsub_king, hjoin_all, hkids_sub, hkids_eq, hnk_sound, hnk_eq,
    hlok_sub, hlok_eq, hokn_sub, hokn_eq, hconv_sound, hconv_complete⟩ :=
    detLeader_level_flood_conv G H hHG hconnH hid hNbrs hhNbrs D_H hDH hEntry
  dsimp only at hAne hjt_bounds hpar_none_king hpar_some_spec hking_in_A hadj_jt hsub_king
  dsimp only at hjoin_all hkids_sub hkids_eq hnk_sound hnk_eq hlok_sub hlok_eq
  dsimp only at hokn_sub hokn_eq hconv_sound hconv_complete
  let T_max := m + D_H
  let A : Finset V := Finset.univ.filter fun u ↦ parOf u = none
  let kids : V → Finset V := fun u ↦ Finset.univ.filter fun c ↦ parOf c = some u
  let localKings : V → Finset ℕ := fun u ↦
    ((H.neighborFinset u).filter fun w ↦ kingOf w ≠ kingOf u).image (fun w ↦ id (kingOf w))
  let subTree : ℕ → V → Finset V :=
    Nat.rec (fun u ↦ {u}) (fun _ prev u ↦ insert u ((kids u).biUnion prev))
  let adjKings : V → Finset V := fun c ↦
    A.filter fun c' ↦ c' ≠ c ∧ ∃ u w : V, H.Adj u w ∧ kingOf u = c ∧ kingOf w = c'
  have hking_id : ∀ c ∈ A, kingOf c = c := fun c hc ↦
    hpar_none_king c (Finset.mem_filter.mp hc).2
  have hisKing_iff : ∀ r u, ((st r u).levels ℓ).isKing = true ↔ joinTime u ≤ r ∧ u ∈ A := by
    intro r u
    rw [LevelState.isKing_eq, (hjoin_all r u).1, (hjoin_all r u).2.2.1]
    by_cases hle : joinTime u ≤ r
    · simp only [hle, ↓reduceIte, Option.isSome_some, Bool.true_and, Option.isNone_iff_eq_none,
        Option.map_eq_none_iff, true_and, A, Finset.mem_filter, Finset.mem_univ]
    · simp [hle]
  have hking_adj_eq : ∀ c ∈ A,
      (subTree (T_max - joinTime c) c).biUnion localKings = (adjKings c).image id := by
    intro c hcA
    dsimp only [T_max, subTree]
    rw [hsub_king c hcA]
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, localKings,
      Finset.mem_image, SimpleGraph.mem_neighborFinset, adjKings]
    constructor
    · rintro ⟨u, hku, w, ⟨huw, hne⟩, rfl⟩
      exact ⟨kingOf w, ⟨hking_in_A w, hku ▸ hne, u, w, huw, hku, rfl⟩, rfl⟩
    · rintro ⟨c', ⟨_, hne, u, w, huw, hku, hkw⟩, rfl⟩
      exact ⟨u, hku, w, ⟨huw, by rw [hkw, hku]; exact hne⟩, by rw [hkw]⟩
  have hA_join : ∀ u ∈ A, ∃ t, m ≤ t ∧
      ((st t u).levels ℓ).joinRound = some t ∧ ((st t u).levels ℓ).par = none ∧
      (1 ≤ t → ((st (t - 1) u).levels ℓ).joinRound = none) := by
    intro u huA
    have hpu : parOf u = none := (Finset.mem_filter.mp huA).2
    refine ⟨joinTime u, (hjt_bounds u).1, by rw [(hjoin_all _ u).1]; simp,
      by rw [(hjoin_all _ u).2.2.1]; simp [hpu], fun h1 ↦ ?_⟩
    rw [(hjoin_all (joinTime u - 1) u).1]
    simp [show ¬ joinTime u ≤ joinTime u - 1 by omega]
  have hlevel0_empty : ∀ u, ((st 0 u).levels ℓ).propTarget = none ∧
      ((st 0 u).levels ℓ).leaderVal = none ∧ ((st 0 u).levels ℓ).tellHeard = ∅ ∧
      ((st 0 u).levels ℓ).tellPairs = ∅ ∧ ((st 0 u).levels ℓ).matchAcc = false ∧
      ((st 0 u).levels ℓ).matchHeard = ∅ ∧ ((st 0 u).levels ℓ).matchSent = false ∧
      ((st 0 u).levels ℓ).promoDone = false ∧ ((st 0 u).levels ℓ).leaderSent = false ∧
      ((st 0 u).levels ℓ).propSent = false ∧ ((st 0 u).levels ℓ).tellSent = false := by
    intro u
    by_cases hm0 : m = 0
    · subst hm0
      rcases hEntry.at_start u with h0 | h0 <;> (rw [h0, LevelState.empty_eq]; simp)
    · rw [(hEntry.dormant_before 0 (by omega) u).2, LevelState.empty_eq]; simp
  refine ⟨A, parOf, hAne, hkids_sub, hA_join, ?_⟩
  by_cases hcard1 : A.card = 1
  · -- Case 1: Unique king `c₀` (`A = {c₀}`).
    left
    rcases Finset.card_eq_one.mp hcard1 with ⟨c₀, hc₀_eq⟩
    have hking_all : ∀ u : V, kingOf u = c₀ := fun u ↦ by
      have hmem : kingOf u ∈ ({c₀} : Finset V) := hc₀_eq ▸ hking_in_A u
      exact Finset.mem_singleton.mp hmem
    have hloc_empty : ∀ u : V, localKings u = ∅ := fun u ↦ by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨w, hw, _⟩
      exact (Finset.mem_filter.mp hw).2 (by rw [hking_all w, hking_all u])
    have hownAdj_empty : ∀ r u, ((st r u).levels ℓ).ownAdjKings (hNbrs u) = ∅ := fun r u ↦ by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hmem := (hconv_sound r u).1 hx
      rcases Finset.mem_biUnion.mp hmem with ⟨v, _, hxv⟩
      change x ∈ localKings v at hxv
      rw [hloc_empty v] at hxv; cases hxv
    have hno_prop : ∀ r u,
        ((st r u).levels ℓ).propTarget = none ∧
        ((st r u).levels ℓ).knownProp (hNbrs u) r = none := by
      intro r
      induction r with
      | zero =>
        intro u
        have h0 := (hlevel0_empty u).1
        refine ⟨h0, ?_⟩
        rw [LevelState.knownProp_eq]
        split_ifs <;> simp [hownAdj_empty 0 u, h0]
      | succ r ih =>
        intro u
        have hpt : ((st (r + 1) u).levels ℓ).propTarget = none := by
          cases h : ((st (r + 1) u).levels ℓ).propTarget with
          | none => rfl
          | some fK =>
            rw [hst_succ, detKT0LeaderProtocol_recv_levels] at h
            rcases updateLevelState_propTarget_eq_some_elim _ _ _ _ _ _ _ h with
              h1 | h2 | ⟨sid, _, hfl⟩
            · rw [(ih u).1] at h1; cases h1
            · rw [(himmut r u).2, (ih u).2] at h2; cases h2
            · rw [mem_flattenDetLeaderMsgs_inbox_iff hid] at hfl
              rcases hfl with ⟨w, _, rfl, hsend⟩
              have hkp := ((mem_detKT0LeaderSendMsgs_propose_iff _ _ _ _ _).mp hsend).2.1
              rw [(himmut r w).2, (ih w).2] at hkp; cases hkp
        refine ⟨hpt, ?_⟩
        rw [LevelState.knownProp_eq]
        split_ifs <;> simp [hownAdj_empty (r + 1) u, hpt]
    have hno_prom : ∀ r u, ((st r u).levels ℓ).shouldPromote (id u) (hNbrs u) r = false := by
      intro r u
      rw [LevelState.shouldPromote_eq, (hno_prop r u).2]
    have hlead_mono : ∀ r₁ r₂, r₁ ≤ r₂ → ∀ u lid,
        ((st r₁ u).levels ℓ).leaderVal = some lid → ((st r₂ u).levels ℓ).leaderVal = some lid := by
      intro r₁ r₂ hle u lid hl
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction d with
      | zero => exact hl
      | succ d ihd =>
        rw [← Nat.add_assoc, hst_succ, detKT0LeaderProtocol_recv_levels]
        exact updateLevelState_leaderVal_of_some _ _ _ _ _ _ _ ihd
    have hlead_sound : ∀ r u lid,
        (((st r u).levels ℓ).leaderVal = some lid → lid = id c₀) ∧
        (((st r u).levels ℓ).knownLeader (id u) (hNbrs u) r = some lid → lid = id c₀) := by
      intro r
      induction r with
      | zero =>
        intro u lid
        have h0 := (hlevel0_empty u).2.1
        refine ⟨fun h ↦ (by rw [h0] at h; cases h), fun h ↦ ?_⟩
        rw [LevelState.knownLeader_eq] at h
        split_ifs at h with hc
        · cases Option.some.inj h
          have huA := ((hisKing_iff 0 u).mp hc.1).2
          rw [hc₀_eq, Finset.mem_singleton] at huA; rw [huA]
        · rw [h0] at h; cases h
      | succ r ih =>
        intro u lid
        have hlv : ((st (r + 1) u).levels ℓ).leaderVal = some lid → lid = id c₀ := by
          intro h
          rw [hst_succ, detKT0LeaderProtocol_recv_levels] at h
          rcases updateLevelState_leaderVal_eq_some_elim _ _ _ _ _ _ _ h with
            h1 | h2 | ⟨sid, _, hfl⟩
          · exact (ih u lid).1 h1
          · rw [(himmut r u).1, (himmut r u).2] at h2
            exact (ih u lid).2 h2
          · rw [mem_flattenDetLeaderMsgs_inbox_iff hid] at hfl
            rcases hfl with ⟨w, _, rfl, hsend⟩
            have hkl := ((mem_detKT0LeaderSendMsgs_leader_iff _ _ _ _ _).mp hsend).2.1
            rw [(himmut r w).1, (himmut r w).2] at hkl
            exact (ih w lid).2 hkl
        refine ⟨hlv, fun h ↦ ?_⟩
        rw [LevelState.knownLeader_eq] at h
        split_ifs at h with hc
        · cases Option.some.inj h
          have huA := ((hisKing_iff (r + 1) u).mp hc.1).2
          rw [hc₀_eq, Finset.mem_singleton] at huA; rw [huA]
        · exact hlv h
    have hkl_ge : ∀ r u, (((st r u).levels ℓ).knownLeader (id u) (hNbrs u) r).isSome = true →
        joinTime u + 2 ≤ r := by
      intro r
      induction r with
      | zero =>
        intro u hu
        rw [LevelState.knownLeader_eq] at hu
        split_ifs at hu with hc
        · have hr := hc.2.1
          rw [LevelState.readyToConv_eq, (hjoin_all 0 u).1] at hr
          split_ifs at hr; simp at hr
        · rw [(hlevel0_empty u).2.1] at hu; simp at hu
      | succ r ih =>
        intro u hu
        rw [LevelState.knownLeader_eq] at hu
        split_ifs at hu with hc
        · have hr := hc.2.1
          rw [LevelState.readyToConv_eq, (hjoin_all (r + 1) u).1] at hr
          split_ifs at hr with hle
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; exact hr.1
        · obtain ⟨lid, hlid⟩ := Option.isSome_iff_exists.mp hu
          rw [hst_succ, detKT0LeaderProtocol_recv_levels] at hlid
          rcases updateLevelState_leaderVal_eq_some_elim _ _ _ _ _ _ _ hlid with
            h1 | h2 | ⟨sid, hpar, hfl⟩
          · have hprev : (((st r u).levels ℓ).knownLeader (id u) (hNbrs u) r).isSome = true := by
              rw [LevelState.knownLeader_eq]; split_ifs <;> simp [h1]
            have := ih u hprev; omega
          · rw [(himmut r u).1, (himmut r u).2] at h2
            have := ih u (by simp [h2]); omega
          · rw [mem_flattenDetLeaderMsgs_inbox_iff hid] at hfl
            rcases hfl with ⟨w, _, rfl, hsend⟩
            have hkl := ((mem_detKT0LeaderSendMsgs_leader_iff _ _ _ _ _).mp hsend).2.1
            rw [(himmut r w).1, (himmut r w).2] at hkl
            have hw := ih w (by simp [hkl])
            rw [(hjoin_all r u).2.2.1] at hpar
            split_ifs at hpar with hleu
            cases hpu : parOf u with
            | none => rw [hpu] at hpar; simp at hpar
            | some p =>
              rw [hpu] at hpar; simp only [Option.map_some, Option.some.injEq] at hpar
              rcases hid hpar with rfl
              have hs := hpar_some_spec u p hpu
              omega
    have hlead_complete : ∀ k u, joinTime u - m ≤ k →
        ((st (m + 2 * D_H + 3 + k) u).levels ℓ).leaderVal = some (id c₀) := by
      intro k
      induction k with
      | zero =>
        intro u hu
        have hpu : parOf u = none := by
          cases hp : parOf u with
          | none => rfl
          | some p =>
            have hs := hpar_some_spec u p hp
            have hbp := (hjt_bounds p).1
            have hbu := (hjt_bounds u).1
            omega
        have huc : u = c₀ := (hpar_none_king u hpu).symm.trans (hking_all u)
        rcases huc.symm with rfl
        have hrc : ((st (m + 2 * D_H + 2) c₀).levels ℓ).readyToConv (m + 2 * D_H + 2) = true :=
          (hconv_complete c₀ (m + 2 * D_H + 2) (by omega)).1
        have hkl : ((st (m + 2 * D_H + 2) c₀).levels ℓ).knownLeader (id c₀) (hNbrs c₀)
            (m + 2 * D_H + 2) = some (id c₀) := by
          rw [LevelState.knownLeader_eq]
          have hisk : ((st (m + 2 * D_H + 2) c₀).levels ℓ).isKing = true :=
            (hisKing_iff _ c₀).mpr ⟨by have := (hjt_bounds c₀).2; omega,
              by rw [hc₀_eq]; exact Finset.mem_singleton_self c₀⟩
          simp [hisk, hrc, hownAdj_empty]
        rw [show m + 2 * D_H + 3 + 0 = (m + 2 * D_H + 2) + 1 by omega, hst_succ,
          detKT0LeaderProtocol_recv_levels]
        cases hprev : ((st (m + 2 * D_H + 2) c₀).levels ℓ).leaderVal with
        | some lid0 =>
          rw [updateLevelState_leaderVal_of_some _ _ _ _ _ _ _ hprev,
            (hlead_sound _ c₀ lid0).1 hprev]
        | none =>
          rw [updateLevelState_leaderVal_of_knownLeader _ _ _ _ _ _ _ hprev
            (by rw [(himmut _ c₀).1, (himmut _ c₀).2]; exact hkl)]
      | succ k ih =>
        intro u hu
        by_cases hlek : joinTime u - m ≤ k
        · exact hlead_mono (m + 2 * D_H + 3 + k) (m + 2 * D_H + 3 + (k + 1)) (by omega) u _
            (ih u hlek)
        · cases hpu : parOf u with
          | none =>
            have huc : u = c₀ := (hpar_none_king u hpu).symm.trans (hking_all u)
            rcases huc.symm with rfl
            have hrc :
                ((st (m + 2 * D_H + 2) c₀).levels ℓ).readyToConv (m + 2 * D_H + 2) = true :=
              (hconv_complete c₀ (m + 2 * D_H + 2) (by omega)).1
            have hkl : ((st (m + 2 * D_H + 2) c₀).levels ℓ).knownLeader (id c₀) (hNbrs c₀)
                (m + 2 * D_H + 2) = some (id c₀) := by
              rw [LevelState.knownLeader_eq]
              have hisk : ((st (m + 2 * D_H + 2) c₀).levels ℓ).isKing = true :=
                (hisKing_iff _ c₀).mpr ⟨by have := (hjt_bounds c₀).2; omega,
                  by rw [hc₀_eq]; exact Finset.mem_singleton_self c₀⟩
              simp [hisk, hrc, hownAdj_empty]
            have hlv1 : ((st (m + 2 * D_H + 3) c₀).levels ℓ).leaderVal = some (id c₀) := by
              rw [hst_succ, detKT0LeaderProtocol_recv_levels]
              cases hprev : ((st (m + 2 * D_H + 2) c₀).levels ℓ).leaderVal with
              | some lid0 =>
                rw [updateLevelState_leaderVal_of_some _ _ _ _ _ _ _ hprev,
                  (hlead_sound _ c₀ lid0).1 hprev]
              | none =>
                rw [updateLevelState_leaderVal_of_knownLeader _ _ _ _ _ _ _ hprev
                  (by rw [(himmut _ c₀).1, (himmut _ c₀).2]; exact hkl)]
            exact hlead_mono (m + 2 * D_H + 3) (m + 2 * D_H + 3 + (k + 1)) (by omega) c₀ _ hlv1
          | some p =>
            have hs := hpar_some_spec u p hpu
            have hbp := (hjt_bounds p).1
            have hp_lv := ih p (by omega)
            have hlsent_imp : ∀ r, ((st r p).levels ℓ).leaderSent = true →
                ∃ lid, ((st r u).levels ℓ).leaderVal = some lid := by
              intro r
              induction r with
              | zero => intro h; rw [(hlevel0_empty p).2.2.2.2.2.2.2.2.1] at h; cases h
              | succ r ihr =>
                intro h
                rw [hst_succ, detKT0LeaderProtocol_recv_levels, updateLevelState_leaderSent] at h
                simp only [Bool.or_eq_true] at h
                rcases h with hold | hsome
                · obtain ⟨lid, hlid⟩ := ihr hold
                  exact ⟨lid, hlead_mono r (r + 1) (Nat.le_succ r) u lid hlid⟩
                · by_cases hal : ((st r p).levels ℓ).leaderSent = true
                  · obtain ⟨lid, hlid⟩ := ihr hal
                    exact ⟨lid, hlead_mono r (r + 1) (Nat.le_succ r) u lid hlid⟩
                  · rw [(himmut r p).1, (himmut r p).2] at hsome
                    obtain ⟨lid, hlid⟩ := Option.isSome_iff_exists.mp hsome
                    have hge_p := hkl_ge r p hsome
                    have hact : ℓ ∈ (st r p).activeLevels :=
                      detLeader_join_implies_active G id hNbrs r p ℓ
                        (by rw [(hjoin_all r p).1]; simp [show joinTime p ≤ r by omega])
                    have hu_kid : id u ∈ ((st r p).levels ℓ).children := by
                      rw [hkids_eq r p hge_p]
                      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu⟩,
                        rfl⟩
                    have hsend : DetLeaderMsg.leader ℓ lid ∈
                        detKT0LeaderSendMsgs r (st r p) (id u) := by
                      rw [mem_detKT0LeaderSendMsgs_leader_iff, (himmut r p).1, (himmut r p).2]
                      exact ⟨hact, hlid, by simpa using hal, hu_kid⟩
                    have hflat := (mem_flattenDetLeaderMsgs_inbox_iff hid r (st r) u (id p) _).mpr
                      ⟨p, hHG hs.1.symm, rfl, hsend⟩
                    have hu_par : ((st r u).levels ℓ).par = some (id p) := by
                      rw [(hjoin_all r u).2.2.1]; simp [show joinTime u ≤ r by omega, hpu]
                    rw [hst_succ, detKT0LeaderProtocol_recv_levels]
                    exact updateLevelState_leaderVal_isSome_of_mem _ _ _ _ _ _ _ hu_par hflat
            have hp_lsent : ((st (m + 2 * D_H + 3 + (k + 1)) p).levels ℓ).leaderSent = true := by
              rw [show m + 2 * D_H + 3 + (k + 1) = (m + 2 * D_H + 3 + k) + 1 by omega, hst_succ,
                detKT0LeaderProtocol_recv_levels, updateLevelState_leaderSent]
              have hpk : (((st (m + 2 * D_H + 3 + k) p).levels ℓ).knownLeader
                  (st (m + 2 * D_H + 3 + k) p).myId (st (m + 2 * D_H + 3 + k) p).hNbrs
                  (m + 2 * D_H + 3 + k)).isSome = true := by
                rw [LevelState.knownLeader_eq]; split_ifs <;> simp [hp_lv]
              simp [hpk]
            obtain ⟨lid, hlid⟩ := hlsent_imp (m + 2 * D_H + 3 + (k + 1)) hp_lsent
            rw [(hlead_sound _ u lid).1 hlid] at hlid
            exact hlid
    refine ⟨c₀, hc₀_eq, hno_prom, fun r u lid h ↦ (hlead_sound r u lid).1 h, fun r u hr ↦ ?_⟩
    have hact : ℓ ∈ (st r u).activeLevels :=
      detLeader_join_implies_active G id hNbrs r u ℓ
        (by rw [(hjoin_all r u).1]; have := (hjt_bounds u).2; simp [show joinTime u ≤ r by omega])
    have hbu := hjt_bounds u
    have hlv := hlead_mono (m + 2 * D_H + 3 + D_H) r (by omega) u (id c₀)
      (hlead_complete D_H u (by omega))
    exact ⟨hact, hlv⟩
  · -- Case 2: `2 ≤ A.card` — apply `twoCycle_halving`, analyze `propose`, `tell`, `matchUp`:
    right
    have hcard2 : 2 ≤ A.card := by
      have hpos : 0 < A.card := Finset.card_pos.mpr hAne
      omega
    obtain ⟨hadj_ne, hhalf⟩ :=
      (twoCycle_halving H hconnH hid A hAne kingOf hking_in_A hking_id).2 hcard2
    let f : V → V := fun c ↦
      if h : c ∈ A then Classical.choose (Finset.exists_min_image (adjKings c) id (hadj_ne c h))
      else c
    have hf_spec : ∀ c ∈ A, f c ∈ adjKings c ∧ ∀ c' ∈ adjKings c, id (f c) ≤ id c' := fun c hc ↦ by
      simp only [f, hc, ↓reduceDIte]
      exact Classical.choose_spec (Finset.exists_min_image (adjKings c) id (hadj_ne c hc))
    obtain ⟨hK'_ne, hK'_half⟩ := hhalf f hf_spec
    let K' : Finset V := A.filter fun c ↦ f (f c) = c ∧ id c < id (f c)
    -- Helper: at king `c ∈ A`, `min' (ownAdjKings) = id (f c)` whenever `readyToConv r = true`:
    have hking_kp_eq : ∀ r c, c ∈ A → ((st r c).levels ℓ).readyToConv r = true →
        ((st r c).levels ℓ).knownProp (hNbrs c) r = some (id (f c)) := by
      intro r c hcA hrc
      have hge : joinTime c + 2 ≤ r := by
        rw [LevelState.readyToConv_eq, (hjoin_all r c).1] at hrc
        split_ifs at hrc with hle
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrc; exact hrc.1
      have hisk : ((st r c).levels ℓ).isKing = true :=
        (hisKing_iff r c).mpr ⟨by omega, hcA⟩
      have hoak : ((st r c).levels ℓ).ownAdjKings (hNbrs c) = (adjKings c).image id :=
        ((hconv_sound r c).2.2 hrc).trans (hking_adj_eq c hcA)
      rw [LevelState.knownProp_eq]
      simp only [hisk, hrc, and_self, ↓reduceIte, hoak]
      have hne_im : ((adjKings c).image id).Nonempty := (hadj_ne c hcA).image id
      simp only [hne_im, ↓reduceDIte, Option.some.injEq]
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨f c, (hf_spec c hcA).1, rfl⟩)
      · have hm := Finset.min'_mem _ hne_im
        rcases Finset.mem_image.mp hm with ⟨c', hc', hcid⟩
        rw [← hcid]
        exact (hf_spec c hcA).2 c' hc'
    -- Zero `leaderVal` announcements ever occur at level `ℓ`:
    have hno_leader : ∀ r u,
        ((st r u).levels ℓ).leaderVal = none ∧
        ((st r u).levels ℓ).knownLeader (id u) (hNbrs u) r = none := by
      intro r
      induction r with
      | zero =>
        intro u
        have h0 := (hlevel0_empty u).2.1
        refine ⟨h0, ?_⟩
        rw [LevelState.knownLeader_eq]
        split_ifs with hc
        · exfalso
          have huA := ((hisKing_iff 0 u).mp hc.1).2
          have hoak := ((hconv_sound 0 u).2.2 hc.2.1).trans (hking_adj_eq u huA)
          rw [hoak] at hc
          exact ((hadj_ne u huA).image id).ne_empty hc.2.2
        · exact h0
      | succ r ih =>
        intro u
        have hlv : ((st (r + 1) u).levels ℓ).leaderVal = none := by
          cases h : ((st (r + 1) u).levels ℓ).leaderVal with
          | none => rfl
          | some lid =>
            rw [hst_succ, detKT0LeaderProtocol_recv_levels] at h
            rcases updateLevelState_leaderVal_eq_some_elim _ _ _ _ _ _ _ h with
              h1 | h2 | ⟨sid, _, hfl⟩
            · rw [(ih u).1] at h1; cases h1
            · rw [(himmut r u).1, (himmut r u).2, (ih u).2] at h2; cases h2
            · rw [mem_flattenDetLeaderMsgs_inbox_iff hid] at hfl
              rcases hfl with ⟨w, _, rfl, hsend⟩
              have hkl := ((mem_detKT0LeaderSendMsgs_leader_iff _ _ _ _ _).mp hsend).2.1
              rw [(himmut r w).1, (himmut r w).2, (ih w).2] at hkl; cases hkl
        refine ⟨hlv, ?_⟩
        rw [LevelState.knownLeader_eq]
        split_ifs with hc
        · exfalso
          have huA := ((hisKing_iff (r + 1) u).mp hc.1).2
          have hoak := ((hconv_sound (r + 1) u).2.2 hc.2.1).trans (hking_adj_eq u huA)
          rw [hoak] at hc
          exact ((hadj_ne u huA).image id).ne_empty hc.2.2
        · exact hlv
    -- Phase 3 (`propose`): monotonicity, soundness, `joinTime + 2 ≤ r`, completion by `m+3*D_H+3`:
    have hprop_mono : ∀ r₁ r₂, r₁ ≤ r₂ → ∀ u x,
        ((st r₁ u).levels ℓ).propTarget = some x → ((st r₂ u).levels ℓ).propTarget = some x := by
      intro r₁ r₂ hle u x hx
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction d with
      | zero => exact hx
      | succ d ihd =>
        rw [← Nat.add_assoc, hst_succ, detKT0LeaderProtocol_recv_levels]
        exact updateLevelState_propTarget_of_some _ _ _ _ _ _ _ ihd
    have hprop_sound : ∀ r u x,
        (((st r u).levels ℓ).propTarget = some x → x = id (f (kingOf u))) ∧
        (((st r u).levels ℓ).knownProp (hNbrs u) r = some x → x = id (f (kingOf u))) := by
      intro r
      induction r with
      | zero =>
        intro u x
        have h0 := (hlevel0_empty u).1
        refine ⟨fun h ↦ (by rw [h0] at h; cases h), fun h ↦ ?_⟩
        rw [LevelState.knownProp_eq] at h
        split_ifs at h with hc
        · have huA := ((hisKing_iff 0 u).mp hc.1).2
          have hkp := hking_kp_eq 0 u huA hc.2
          rw [LevelState.knownProp_eq, ite_eq_left_iff.mpr fun h' ↦ absurd hc h'] at hkp
          rw [hkp] at h; cases Option.some.inj h; rw [hking_id u huA]
        · rw [h0] at h; cases h
      | succ r ih =>
        intro u x
        have hpt : ((st (r + 1) u).levels ℓ).propTarget = some x → x = id (f (kingOf u)) := by
          intro h
          rw [hst_succ, detKT0LeaderProtocol_recv_levels] at h
          rcases updateLevelState_propTarget_eq_some_elim _ _ _ _ _ _ _ h with
            h1 | h2 | ⟨sid, hpar, hfl⟩
          · exact (ih u x).1 h1
          · rw [(himmut r u).2] at h2; exact (ih u x).2 h2
          · rw [mem_flattenDetLeaderMsgs_inbox_iff hid] at hfl
            rcases hfl with ⟨w, _, rfl, hsend⟩
            have hkp := ((mem_detKT0LeaderSendMsgs_propose_iff _ _ _ _ _).mp hsend).2.1
            rw [(himmut r w).2] at hkp
            have hxw := (ih w x).2 hkp
            rw [(hjoin_all r u).2.2.1] at hpar
            split_ifs at hpar with hleu
            cases hpu : parOf u with
            | none => rw [hpu] at hpar; simp at hpar
            | some p =>
              rw [hpu] at hpar; simp only [Option.map_some, Option.some.injEq] at hpar
              rcases hid hpar with rfl
              rw [(hpar_some_spec u p hpu).2.2]; exact hxw
        refine ⟨hpt, fun h ↦ ?_⟩
        by_cases hc : ((st (r + 1) u).levels ℓ).isKing = true ∧
            ((st (r + 1) u).levels ℓ).readyToConv (r + 1) = true
        · have huA := ((hisKing_iff (r + 1) u).mp hc.1).2
          rw [hking_kp_eq (r + 1) u huA hc.2] at h
          cases Option.some.inj h; rw [hking_id u huA]
        · rw [LevelState.knownProp_eq, ite_eq_right_iff.mpr fun h' ↦ absurd h' hc] at h
          exact hpt h
    have hkp_ge : ∀ r u, (((st r u).levels ℓ).knownProp (hNbrs u) r).isSome = true →
        joinTime u + 2 ≤ r := by
      intro r
      induction r with
      | zero =>
        intro u hu
        rw [LevelState.knownProp_eq] at hu
        split_ifs at hu with hc
        · have hr := hc.2
          rw [LevelState.readyToConv_eq, (hjoin_all 0 u).1] at hr
          split_ifs at hr; simp at hr
        · rw [(hlevel0_empty u).1] at hu; simp at hu
      | succ r ih =>
        intro u hu
        rw [LevelState.knownProp_eq] at hu
        split_ifs at hu with hc
        · have hr := hc.2
          rw [LevelState.readyToConv_eq, (hjoin_all (r + 1) u).1] at hr
          split_ifs at hr with hle
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; exact hr.1
        · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hu
          rw [hst_succ, detKT0LeaderProtocol_recv_levels] at hx
          rcases updateLevelState_propTarget_eq_some_elim _ _ _ _ _ _ _ hx with
            h1 | h2 | ⟨sid, hpar, hfl⟩
          · have hprev : (((st r u).levels ℓ).knownProp (hNbrs u) r).isSome = true := by
              by_cases hc' : ((st r u).levels ℓ).isKing = true ∧
                  ((st r u).levels ℓ).readyToConv r = true
              · have huA := ((hisKing_iff r u).mp hc'.1).2
                rw [hking_kp_eq r u huA hc'.2]; rfl
              · rw [LevelState.knownProp_eq, ite_eq_right_iff.mpr fun h' ↦ absurd h' hc', h1]; rfl
            have := ih u hprev; omega
          · rw [(himmut r u).2] at h2
            have := ih u (by simp [h2]); omega
          · rw [mem_flattenDetLeaderMsgs_inbox_iff hid] at hfl
            rcases hfl with ⟨w, _, rfl, hsend⟩
            have hkp := ((mem_detKT0LeaderSendMsgs_propose_iff _ _ _ _ _).mp hsend).2.1
            rw [(himmut r w).2] at hkp
            have hw := ih w (by simp [hkp])
            rw [(hjoin_all r u).2.2.1] at hpar
            split_ifs at hpar with hleu
            cases hpu : parOf u with
            | none => rw [hpu] at hpar; simp at hpar
            | some p =>
              rw [hpu] at hpar; simp only [Option.map_some, Option.some.injEq] at hpar
              rcases hid hpar with rfl
              have hs := hpar_some_spec u p hpu
              omega
    have hprop_complete : ∀ k u, joinTime u - m ≤ k →
        ((st (m + 2 * D_H + 3 + k) u).levels ℓ).propTarget = some (id (f (kingOf u))) := by
      intro k
      induction k with
      | zero =>
        intro u hu
        have hpu : parOf u = none := by
          cases hp : parOf u with
          | none => rfl
          | some p =>
            have hs := hpar_some_spec u p hp
            have hbp := (hjt_bounds p).1; have hbu := (hjt_bounds u).1; omega
        have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu⟩
        have hrc := (hconv_complete u (m + 2 * D_H + 2) (by omega)).1
        have hkp := hking_kp_eq (m + 2 * D_H + 2) u huA hrc
        rw [show m + 2 * D_H + 3 + 0 = (m + 2 * D_H + 2) + 1 by omega, hst_succ,
          detKT0LeaderProtocol_recv_levels, hking_id u huA]
        cases hprev : ((st (m + 2 * D_H + 2) u).levels ℓ).propTarget with
        | some x0 =>
          rw [updateLevelState_propTarget_of_some _ _ _ _ _ _ _ hprev,
            (hprop_sound _ u x0).1 hprev, hking_id u huA]
        | none =>
          rw [updateLevelState_propTarget_of_knownProp _ _ _ _ _ _ _ hprev
            (by rw [(himmut _ u).2]; exact hkp)]
      | succ k ih =>
        intro u hu
        by_cases hlek : joinTime u - m ≤ k
        · exact hprop_mono (m + 2 * D_H + 3 + k) (m + 2 * D_H + 3 + (k + 1)) (by omega) u _
            (ih u hlek)
        · cases hpu : parOf u with
          | none =>
            have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu⟩
            have hrc := (hconv_complete u (m + 2 * D_H + 2) (by omega)).1
            have hkp := hking_kp_eq (m + 2 * D_H + 2) u huA hrc
            have hpt1 :
                ((st (m + 2 * D_H + 3) u).levels ℓ).propTarget = some (id (f (kingOf u))) := by
              rw [hst_succ, detKT0LeaderProtocol_recv_levels, hking_id u huA]
              cases hprev : ((st (m + 2 * D_H + 2) u).levels ℓ).propTarget with
              | some x0 =>
                rw [updateLevelState_propTarget_of_some _ _ _ _ _ _ _ hprev,
                  (hprop_sound _ u x0).1 hprev, hking_id u huA]
              | none =>
                rw [updateLevelState_propTarget_of_knownProp _ _ _ _ _ _ _ hprev
                  (by rw [(himmut _ u).2]; exact hkp)]
            exact hprop_mono (m + 2 * D_H + 3) (m + 2 * D_H + 3 + (k + 1)) (by omega) u _ hpt1
          | some p =>
            have hs := hpar_some_spec u p hpu
            have hbp := (hjt_bounds p).1
            have hp_pt := ih p (by omega)
            have hpsent_imp : ∀ r, ((st r p).levels ℓ).propSent = true →
                ∃ x, ((st r u).levels ℓ).propTarget = some x := by
              intro r
              induction r with
              | zero => intro h; rw [(hlevel0_empty p).2.2.2.2.2.2.2.2.2.1] at h; cases h
              | succ r ihr =>
                intro h
                rw [hst_succ, detKT0LeaderProtocol_recv_levels, updateLevelState_propSent] at h
                simp only [Bool.or_eq_true] at h
                rcases h with hold | hsome
                · obtain ⟨x, hx⟩ := ihr hold
                  exact ⟨x, hprop_mono r (r + 1) (Nat.le_succ r) u x hx⟩
                · by_cases hal : ((st r p).levels ℓ).propSent = true
                  · obtain ⟨x, hx⟩ := ihr hal
                    exact ⟨x, hprop_mono r (r + 1) (Nat.le_succ r) u x hx⟩
                  · rw [(himmut r p).2] at hsome
                    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
                    have hge_p := hkp_ge r p hsome
                    have hact : ℓ ∈ (st r p).activeLevels :=
                      detLeader_join_implies_active G id hNbrs r p ℓ
                        (by rw [(hjoin_all r p).1]; simp [show joinTime p ≤ r by omega])
                    have hu_kid : id u ∈ ((st r p).levels ℓ).children := by
                      rw [hkids_eq r p hge_p]
                      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu⟩,
                        rfl⟩
                    have hsend : DetLeaderMsg.propose ℓ x ∈
                        detKT0LeaderSendMsgs r (st r p) (id u) := by
                      rw [mem_detKT0LeaderSendMsgs_propose_iff, (himmut r p).2]
                      exact ⟨hact, hx, by simpa using hal, hu_kid⟩
                    have hflat := (mem_flattenDetLeaderMsgs_inbox_iff hid r (st r) u (id p) _).mpr
                      ⟨p, hHG hs.1.symm, rfl, hsend⟩
                    have hu_par : ((st r u).levels ℓ).par = some (id p) := by
                      rw [(hjoin_all r u).2.2.1]; simp [show joinTime u ≤ r by omega, hpu]
                    rw [hst_succ, detKT0LeaderProtocol_recv_levels]
                    exact updateLevelState_propTarget_isSome_of_mem _ _ _ _ _ _ _ hu_par hflat
            have hp_psent : ((st (m + 2 * D_H + 3 + (k + 1)) p).levels ℓ).propSent = true := by
              rw [show m + 2 * D_H + 3 + (k + 1) = (m + 2 * D_H + 3 + k) + 1 by omega, hst_succ,
                detKT0LeaderProtocol_recv_levels, updateLevelState_propSent, (himmut _ p).2]
              have hpk : (((st (m + 2 * D_H + 3 + k) p).levels ℓ).knownProp (hNbrs p)
                  (m + 2 * D_H + 3 + k)).isSome = true := by
                by_cases hc' : ((st (m + 2 * D_H + 3 + k) p).levels ℓ).isKing = true ∧
                    ((st (m + 2 * D_H + 3 + k) p).levels ℓ).readyToConv (m + 2 * D_H + 3 + k) = true
                · have hpA := ((hisKing_iff _ p).mp hc'.1).2
                  rw [hking_kp_eq _ p hpA hc'.2]; rfl
                · rw [LevelState.knownProp_eq, ite_eq_right_iff.mpr fun h' ↦ absurd h' hc', hp_pt]
                  rfl
              simp [hpk]
            obtain ⟨x, hx⟩ := hpsent_imp (m + 2 * D_H + 3 + (k + 1)) hp_psent
            rw [(hprop_sound _ u x).1 hx] at hx
            exact hx
    have hkp_at_rprop : ∀ r u, m + 3 * D_H + 3 ≤ r →
        ((st r u).levels ℓ).knownProp (hNbrs u) r = some (id (f (kingOf u))) := by
      intro r u hr
      have hbu := hjt_bounds u
      have hpt := hprop_mono (m + 2 * D_H + 3 + D_H) r (by omega) u _
        (hprop_complete D_H u (by omega))
      by_cases hc : ((st r u).levels ℓ).isKing = true ∧ ((st r u).levels ℓ).readyToConv r = true
      · have huA := ((hisKing_iff r u).mp hc.1).2
        rw [hking_kp_eq r u huA hc.2, hking_id u huA]
      · rw [LevelState.knownProp_eq, ite_eq_right_iff.mpr fun h' ↦ absurd h' hc, hpt]
    -- Phase 4 (`tell`): monotonicity, soundness, `tellHeard ↔ tellPairs`, completion:
    have htell_mono : ∀ r₁ r₂, r₁ ≤ r₂ → ∀ u,
        ((st r₁ u).levels ℓ).tellHeard ⊆ ((st r₂ u).levels ℓ).tellHeard ∧
        ((st r₁ u).levels ℓ).tellPairs ⊆ ((st r₂ u).levels ℓ).tellPairs ∧
        (((st r₁ u).levels ℓ).tellSent = true → ((st r₂ u).levels ℓ).tellSent = true) := by
      intro r₁ r₂ hle u
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction d with
      | zero => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun h ↦ h⟩
      | succ d ihd =>
        rw [← Nat.add_assoc, hst_succ, detKT0LeaderProtocol_recv_levels]
        refine ⟨fun x hx ↦
            (mem_updateLevelState_tellHeard_iff _ _ _ _ _ _ _ _).mpr (Or.inl (ihd.1 hx)),
          fun x hx ↦
            (mem_updateLevelState_tellPairs_iff _ _ _ _ _ _ _ _).mpr (Or.inl (ihd.2.1 hx)),
          fun h ↦ by rw [updateLevelState_tellSent]; simp [ihd.2.2 h]⟩
    have htell_msg_spec : ∀ r u sid k t,
        (sid, DetLeaderMsg.tell ℓ k t) ∈
          flattenDetLeaderMsgs (detKT0LeaderProtocol.inbox G id r (st r) u) →
        ∃ w : V, id w = sid ∧ H.Adj u w ∧ kingOf w ≠ kingOf u ∧
          k = id (kingOf w) ∧ t = id (f (kingOf w)) := by
      intro r u sid k t hfl
      rw [mem_flattenDetLeaderMsgs_inbox_iff hid] at hfl
      rcases hfl with ⟨w, _, rfl, hsend⟩
      rcases (mem_detKT0LeaderSendMsgs_tell_iff r (st r w) (id u) ℓ k t).mp hsend with
        ⟨_, hwk, hwkp, hwj, _, _, hwokn⟩
      rw [(himmut r w).2] at hwkp hwokn
      have hkt := (hprop_sound r w t).2 hwkp
      have hjw := hjoin_all r w
      rw [hjw.1] at hwj; rw [hjw.2.1] at hwk
      split_ifs at hwj with hle
      · simp only [hle, ↓reduceIte, Option.some.injEq] at hwk
        have hmem := hokn_sub r w hwokn
        rcases Finset.mem_image.mp hmem with ⟨u', hu', hu'id⟩
        cases hid hu'id
        rcases Finset.mem_filter.mp hu' with ⟨hwu, hne⟩
        rw [SimpleGraph.mem_neighborFinset] at hwu
        exact ⟨w, rfl, hwu.symm, hne.symm, hwk.symm, hkt⟩
      · simp at hwj
    have htell_sound : ∀ r u,
        (∀ p ∈ ((st r u).levels ℓ).tellPairs,
          ∃ w : V, H.Adj u w ∧ kingOf w ≠ kingOf u ∧ p = (id (kingOf w), id (f (kingOf w)))) ∧
        (∀ w : V, id w ∈ ((st r u).levels ℓ).tellHeard →
          (id (kingOf w), id (f (kingOf w))) ∈ ((st r u).levels ℓ).tellPairs) := by
      intro r
      induction r with
      | zero =>
        intro u
        have h0 := hlevel0_empty u
        exact ⟨fun p hp ↦ (by rw [h0.2.2.2.1] at hp; cases hp),
          fun w hw ↦ (by rw [h0.2.2.1] at hw; cases hw)⟩
      | succ r ih =>
        intro u
        refine ⟨?_, ?_⟩
        · intro p hp
          rw [hst_succ, detKT0LeaderProtocol_recv_levels, mem_updateLevelState_tellPairs_iff] at hp
          rcases hp with hold | ⟨sid, _, hfl⟩
          · exact (ih u).1 p hold
          · rcases htell_msg_spec r u sid p.1 p.2 hfl with ⟨w, _, huw, hne, hp1, hp2⟩
            exact ⟨w, huw, hne, Prod.ext hp1 hp2⟩
        · intro w hw
          rw [hst_succ, detKT0LeaderProtocol_recv_levels, mem_updateLevelState_tellHeard_iff] at hw
          rcases hw with hold | ⟨hhn, k, t, hfl⟩
          · exact (htell_mono r (r + 1) (Nat.le_succ r) u).2.1 ((ih u).2 w hold)
          · rcases htell_msg_spec r u (id w) k t hfl with ⟨w', hwid, _, _, rfl, rfl⟩
            cases hid hwid
            rw [hst_succ, detKT0LeaderProtocol_recv_levels, mem_updateLevelState_tellPairs_iff]
            exact Or.inr ⟨id w, hhn, hfl⟩
    have htell_sent_imp : ∀ r u w, H.Adj u w → kingOf w ≠ kingOf u →
        ((st r w).levels ℓ).tellSent = true → id w ∈ ((st r u).levels ℓ).tellHeard := by
      intro r
      induction r with
      | zero => intro u w _ _ h; rw [(hlevel0_empty w).2.2.2.2.2.2.2.2.2.2] at h; cases h
      | succ r ih =>
        intro u w huw hne hts
        rw [hst_succ, detKT0LeaderProtocol_recv_levels, updateLevelState_tellSent] at hts
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hts
        rcases hts with hold | ⟨⟨hwk, hwkp⟩, hge⟩
        · exact (htell_mono r (r + 1) (Nat.le_succ r) u).1 (ih u w huw hne hold)
        · by_cases hal : ((st r w).levels ℓ).tellSent = true
          · exact (htell_mono r (r + 1) (Nat.le_succ r) u).1 (ih u w huw hne hal)
          · rw [(himmut r w).2] at hwkp
            obtain ⟨kw, hkw⟩ := Option.isSome_iff_exists.mp hwk
            obtain ⟨tw, htw⟩ := Option.isSome_iff_exists.mp hwkp
            have hjw_ge : joinTime w + 2 ≤ r := by
              rw [(hjoin_all r w).1] at hge
              split_ifs at hge with hle
              exact decide_eq_true_eq.mp hge
            have hact : ℓ ∈ (st r w).activeLevels :=
              detLeader_join_implies_active G id hNbrs r w ℓ
                (by rw [(hjoin_all r w).1]; simp [show joinTime w ≤ r by omega])
            have hu_okn : id u ∈ ((st r w).levels ℓ).otherKingNbrs (hNbrs w) := by
              rw [hokn_eq r w hjw_ge]
              exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
                ⟨(SimpleGraph.mem_neighborFinset H w u).mpr huw.symm, hne.symm⟩, rfl⟩
            have hsend : DetLeaderMsg.tell ℓ kw tw ∈ detKT0LeaderSendMsgs r (st r w) (id u) := by
              rw [mem_detKT0LeaderSendMsgs_tell_iff, (himmut r w).2]
              exact ⟨hact, hkw, htw, by rw [(hjoin_all r w).1]; simp [show joinTime w ≤ r by omega],
                by simpa using hal, hge, hu_okn⟩
            have hflat := (mem_flattenDetLeaderMsgs_inbox_iff hid r (st r) u (id w) _).mpr
              ⟨w, hHG huw, rfl, hsend⟩
            rw [hst_succ, detKT0LeaderProtocol_recv_levels, mem_updateLevelState_tellHeard_iff,
              (himmut r u).2]
            exact Or.inr ⟨(hhNbrs u w).mpr huw, kw, tw, hflat⟩
    let r_tell := m + 3 * D_H + 4
    have htell_complete : ∀ r u, r_tell ≤ r →
        ((st r u).levels ℓ).otherKingNbrs (hNbrs u) ⊆ ((st r u).levels ℓ).tellHeard := by
      intro r u hr
      have hts : ∀ w : V, ((st r_tell w).levels ℓ).tellSent = true := fun w ↦ by
        have hbw := hjt_bounds w
        rw [show r_tell = (m + 3 * D_H + 3) + 1 from rfl, hst_succ,
          detKT0LeaderProtocol_recv_levels, updateLevelState_tellSent, (himmut _ w).2]
        have hkpw := hkp_at_rprop (m + 3 * D_H + 3) w le_rfl
        have hkw : (((st (m + 3 * D_H + 3) w).levels ℓ).king).isSome = true := by
          rw [(hjoin_all _ w).2.1]; simp [show joinTime w ≤ m + 3 * D_H + 3 by omega]
        rw [(hjoin_all _ w).1]
        simp [hkw, hkpw, show joinTime w ≤ m + 3 * D_H + 3 by omega,
          show joinTime w + 2 ≤ m + 3 * D_H + 3 by omega]
      intro sid hsid
      rcases Finset.mem_image.mp (hokn_sub r u hsid) with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.mp hw with ⟨huw, hne⟩
      rw [SimpleGraph.mem_neighborFinset] at huw
      exact htell_sent_imp r u w huw hne ((htell_mono r_tell r hr w).2.2 (hts w))
    -- Phase 5 (`matchUp`): bottom-up induction on height `h ≥ T_max - joinTime u`:
    let hasRecipEdge : V → Prop := fun x ↦
      ∃ w : V, H.Adj x w ∧ kingOf w = f (kingOf x) ∧ f (f (kingOf x)) = kingOf x
    have hmatch_mono : ∀ r₁ r₂, r₁ ≤ r₂ → ∀ u,
        (((st r₁ u).levels ℓ).matchAcc = true → ((st r₂ u).levels ℓ).matchAcc = true) ∧
        ((st r₁ u).levels ℓ).matchHeard ⊆ ((st r₂ u).levels ℓ).matchHeard ∧
        (((st r₁ u).levels ℓ).matchSent = true → ((st r₂ u).levels ℓ).matchSent = true) := by
      intro r₁ r₂ hle u
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction d with
      | zero => exact ⟨fun h ↦ h, Finset.Subset.refl _, fun h ↦ h⟩
      | succ d ihd =>
        rw [← Nat.add_assoc, hst_succ, detKT0LeaderProtocol_recv_levels]
        refine ⟨fun h ↦
            (updateLevelState_matchAcc_eq_true_iff _ _ _ _ _ _ _).mpr (Or.inl (ihd.1 h)),
          fun x hx ↦
            (mem_updateLevelState_matchHeard_iff _ _ _ _ _ _ _ _).mpr (Or.inl (ihd.2.1 hx)),
          fun h ↦ by rw [updateLevelState_matchSent]; simp [ihd.2.2 h]⟩
    have hmatch_sent_imp : ∀ r u c, c ∈ kids u →
        ((st r c).levels ℓ).matchSent = true → id c ∈ ((st r u).levels ℓ).matchHeard := by
      intro r
      induction r with
      | zero => intro u c _ h; rw [(hlevel0_empty c).2.2.2.2.2.2.1] at h; cases h
      | succ r ih =>
        intro u c hc hms
        rw [hst_succ, detKT0LeaderProtocol_recv_levels, updateLevelState_matchSent] at hms
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hms
        rcases hms with hold | ⟨hnotk, hrm⟩
        · exact (hmatch_mono r (r + 1) (Nat.le_succ r) u).2.1 (ih u c hc hold)
        · by_cases hal : ((st r c).levels ℓ).matchSent = true
          · exact (hmatch_mono r (r + 1) (Nat.le_succ r) u).2.1 (ih u c hc hal)
          · have hpc : parOf c = some u := (Finset.mem_filter.mp hc).2
            have hs := hpar_some_spec c u hpc
            have hge_c : joinTime c + 2 ≤ r := by
              rw [LevelState.readyToMatch_eq, (hjoin_all r c).1] at hrm
              split_ifs at hrm with hle
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hrm; exact hrm.1.1.1
            have hact : ℓ ∈ (st r c).activeLevels :=
              detLeader_join_implies_active G id hNbrs r c ℓ
                (by rw [(hjoin_all r c).1]; simp [show joinTime c ≤ r by omega])
            have hpar_c : ((st r c).levels ℓ).par = some (id u) := by
              rw [(hjoin_all r c).2.2.1]; simp [show joinTime c ≤ r by omega, hpc]
            have hsend : DetLeaderMsg.matchUp ℓ (((st r c).levels ℓ).ownRecip (hNbrs c) r) ∈
                detKT0LeaderSendMsgs r (st r c) (id u) := by
              rw [mem_detKT0LeaderSendMsgs_matchUp_iff, (himmut r c).2]
              exact ⟨hact, hnotk, by rw [← (himmut r c).2]; exact hrm, by simpa using hal, hpar_c,
                rfl⟩
            have hflat := (mem_flattenDetLeaderMsgs_inbox_iff hid r (st r) u (id c) _).mpr
              ⟨c, hHG hs.1, rfl, hsend⟩
            rw [hst_succ, detKT0LeaderProtocol_recv_levels, mem_updateLevelState_matchHeard_iff,
              (himmut r u).2]
            exact Or.inr ⟨(hhNbrs u c).mpr hs.1, _, hflat⟩
    have hlocal_pair_iff : ∀ r u, ((st r u).levels ℓ).readyToMatch (hNbrs u) r = true →
        ((id (f (kingOf u)), id (kingOf u)) ∈ ((st r u).levels ℓ).tellPairs ↔ hasRecipEdge u) := by
      intro r u hrm
      rw [LevelState.readyToMatch_eq, (hjoin_all r u).1] at hrm
      split_ifs at hrm with hle
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrm
      constructor
      · intro hp
        rcases (htell_sound r u).1 _ hp with ⟨w, huw, _, heq⟩
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        have hkw : kingOf w = f (kingOf u) := hid h1.symm
        have hff : f (f (kingOf u)) = kingOf u := by rw [← hkw]; exact hid h2.symm
        exact ⟨w, huw, hkw, hff⟩
      · rintro ⟨w, huw, hkw, hff⟩
        have hne : kingOf w ≠ kingOf u := by
          rw [hkw]; exact (Finset.mem_filter.mp (hf_spec (kingOf u) (hking_in_A u)).1).2.1
        have hw_okn : id w ∈ ((st r u).levels ℓ).otherKingNbrs (hNbrs u) := by
          rw [hokn_eq r u hrm.1.1.1]
          exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset H u w).mpr huw, hne⟩, rfl⟩
        have hpair := (htell_sound r u).2 w (hrm.1.2 hw_okn)
        rwa [hkw, hff] at hpair
    have hmatch_ind : ∀ h : ℕ, ∀ u : V, T_max - joinTime u ≤ h →
        (∀ r : ℕ,
          (((st r u).levels ℓ).ownRecip (hNbrs u) r = true →
            ∃ x ∈ subTree (T_max - joinTime u) u, hasRecipEdge x) ∧
          ((st r u).levels ℓ).matchHeard ⊆ (kids u).image id ∧
          (((st r u).levels ℓ).readyToMatch (hNbrs u) r = true →
            (((st r u).levels ℓ).ownRecip (hNbrs u) r = true ↔
              ∃ x ∈ subTree (T_max - joinTime u) u, hasRecipEdge x))) ∧
        (∀ r : ℕ, r_tell + h ≤ r →
          ((st r u).levels ℓ).readyToMatch (hNbrs u) r = true ∧
          (parOf u ≠ none → ((st (r + 1) u).levels ℓ).matchSent = true)) := by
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
        have hm0 : ∀ r, ((st r u).levels ℓ).matchAcc = false ∧
            ((st r u).levels ℓ).matchHeard = ∅ := by
          intro r
          induction r with
          | zero => exact ⟨(hlevel0_empty u).2.2.2.2.1, (hlevel0_empty u).2.2.2.2.2.1⟩
          | succ r ihr =>
            have hno_msg : ∀ sid b, (sid, DetLeaderMsg.matchUp ℓ b) ∉
                flattenDetLeaderMsgs (detKT0LeaderProtocol.inbox G id r (st r) u) := by
              intro sid b hfl
              rw [mem_flattenDetLeaderMsgs_inbox_iff hid] at hfl
              rcases hfl with ⟨c, _, rfl, hsend⟩
              have hpar_c := ((mem_detKT0LeaderSendMsgs_matchUp_iff _ _ _ _ _).mp hsend).2.2.2.2.1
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
            · cases h : ((st (r + 1) u).levels ℓ).matchAcc with
              | false => rfl
              | true =>
                rw [hst_succ, detKT0LeaderProtocol_recv_levels,
                  updateLevelState_matchAcc_eq_true_iff] at h
                rcases h with hold | ⟨sid, _, hfl⟩
                · rw [ihr.1] at hold; cases hold
                · exact absurd hfl (hno_msg sid true)
            · rw [Finset.eq_empty_iff_forall_notMem]
              intro sid hsid
              rw [hst_succ, detKT0LeaderProtocol_recv_levels, mem_updateLevelState_matchHeard_iff]
                at hsid
              rcases hsid with hold | ⟨_, b, hfl⟩
              · rw [ihr.2] at hold; cases hold
              · exact hno_msg sid b hfl
        refine ⟨fun r ↦ ⟨?_, ?_, ?_⟩, fun r hr ↦ ?_⟩
        · intro hor
          rw [LevelState.ownRecip_eq, (hm0 r).1] at hor
          cases hk : ((st r u).levels ℓ).king with
          | none => rw [hk] at hor; cases hor
          | some myK =>
            cases hkp : ((st r u).levels ℓ).knownProp (hNbrs u) r with
            | none => rw [hk, hkp] at hor; cases hor
            | some fK =>
              rw [hk, hkp] at hor
              simp only [Bool.false_or, decide_eq_true_eq] at hor
              have hmyK : myK = id (kingOf u) := by
                rw [(hjoin_all r u).2.1] at hk; split_ifs at hk; exact (Option.some.inj hk).symm
              have hfK : fK = id (f (kingOf u)) := (hprop_sound r u fK).2 hkp
              rw [hmyK, hfK] at hor
              rcases (htell_sound r u).1 _ hor with ⟨w, huw, _, heq⟩
              rcases Prod.mk.inj heq with ⟨h1, h2⟩
              have hkw : kingOf w = f (kingOf u) := hid h1.symm
              have hff : f (f (kingOf u)) = kingOf u := by rw [← hkw]; exact hid h2.symm
              rw [hsub0]; exact ⟨u, Finset.mem_singleton_self u, w, huw, hkw, hff⟩
        · rw [(hm0 r).2]; exact Finset.empty_subset _
        · intro hrm
          rw [hsub0]
          simp only [Finset.mem_singleton, exists_eq_left]
          have hge : joinTime u + 2 ≤ r := by
            rw [LevelState.readyToMatch_eq, (hjoin_all r u).1] at hrm
            split_ifs at hrm with hleu
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrm; exact hrm.1.1.1
          have hks : (((st r u).levels ℓ).knownProp (hNbrs u) r).isSome = true := by
            rw [LevelState.readyToMatch_eq, (hjoin_all r u).1] at hrm
            split_ifs at hrm with hleu
            simp only [Bool.and_eq_true] at hrm; exact hrm.1.1.2
          obtain ⟨fK, hfK⟩ := Option.isSome_iff_exists.mp hks
          have hfK_eq := (hprop_sound r u fK).2 hfK
          rw [LevelState.ownRecip_eq, (hm0 r).1, (hjoin_all r u).2.1,
            ite_eq_left_iff.mpr fun h' ↦ absurd (show joinTime u ≤ r by omega) h', hfK, hfK_eq]
          simp only [Bool.false_or, decide_eq_true_eq]
          exact hlocal_pair_iff r u hrm
        · have hrm : ((st r u).levels ℓ).readyToMatch (hNbrs u) r = true := by
            have hch : ((st r u).levels ℓ).children = (kids u).image id :=
              hkids_eq r u (by dsimp only [r_tell, T_max] at hr hjt_eq ⊢; omega)
            rw [LevelState.readyToMatch_eq, (hjoin_all r u).1, hch, hno_kid, Finset.image_empty]
            have hkp := hkp_at_rprop r u (by dsimp only [r_tell] at hr ⊢; omega)
            have htc := htell_complete r u (by omega)
            simp [show joinTime u ≤ r by dsimp only [r_tell, T_max] at hr hjt_eq ⊢; omega,
              show joinTime u + 2 ≤ r by dsimp only [r_tell, T_max] at hr hjt_eq ⊢; omega, hkp, htc]
          refine ⟨hrm, fun hne ↦ ?_⟩
          rw [hst_succ, detKT0LeaderProtocol_recv_levels, updateLevelState_matchSent,
            (himmut r u).2]
          have hisk : ((st r u).levels ℓ).isKing = false := by
            rw [LevelState.isKing_eq, (hjoin_all r u).2.2.1]
            cases hp : parOf u with
            | none => exact absurd hp hne
            | some q =>
              simp [show joinTime u ≤ r by dsimp only [r_tell, T_max] at hr hjt_eq ⊢; omega]
          simp [hisk, hrm]
      | succ h ih =>
        intro u hle
        have hchild_ih : ∀ c ∈ kids u,
            (∀ r : ℕ,
              (((st r c).levels ℓ).ownRecip (hNbrs c) r = true →
                ∃ x ∈ subTree (T_max - joinTime c) c, hasRecipEdge x) ∧
              ((st r c).levels ℓ).matchHeard ⊆ (kids c).image id ∧
              (((st r c).levels ℓ).readyToMatch (hNbrs c) r = true →
                (((st r c).levels ℓ).ownRecip (hNbrs c) r = true ↔
                  ∃ x ∈ subTree (T_max - joinTime c) c, hasRecipEdge x))) ∧
            (∀ r : ℕ, r_tell + h ≤ r →
              ((st r c).levels ℓ).readyToMatch (hNbrs c) r = true ∧
              (parOf c ≠ none → ((st (r + 1) c).levels ℓ).matchSent = true)) := by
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
            (((st r u).levels ℓ).matchAcc = true →
              ∃ c ∈ kids u, ∃ x ∈ subTree (T_max - joinTime c) c, hasRecipEdge x) ∧
            ((st r u).levels ℓ).matchHeard ⊆ (kids u).image id ∧
            (∀ c ∈ kids u, id c ∈ ((st r u).levels ℓ).matchHeard →
              (∃ x ∈ subTree (T_max - joinTime c) c, hasRecipEdge x) →
              ((st r u).levels ℓ).matchAcc = true) := by
          intro r
          induction r with
          | zero =>
            have h0 := hlevel0_empty u
            exact ⟨fun h ↦ (by rw [h0.2.2.2.2.1] at h; cases h),
              (by rw [h0.2.2.2.2.2.1]; exact Finset.empty_subset _),
              fun _ _ hm _ ↦ (by rw [h0.2.2.2.2.2.1] at hm; cases hm)⟩
          | succ r ihr =>
            have hmsg_eq : ∀ sid b, (sid, DetLeaderMsg.matchUp ℓ b) ∈
                flattenDetLeaderMsgs (detKT0LeaderProtocol.inbox G id r (st r) u) →
                ∃ c ∈ kids u, id c = sid ∧
                  (b = true ↔ ∃ x ∈ subTree (T_max - joinTime c) c, hasRecipEdge x) := by
              intro sid b hfl
              rw [mem_flattenDetLeaderMsgs_inbox_iff hid] at hfl
              rcases hfl with ⟨c, _, rfl, hsend⟩
              rcases (mem_detKT0LeaderSendMsgs_matchUp_iff r (st r c) (id u) ℓ b).mp hsend with
                ⟨_, _, hrm_c, _, hpar_c, rfl⟩
              rw [(himmut r c).2] at hrm_c ⊢
              rw [(hjoin_all r c).2.2.1] at hpar_c
              split_ifs at hpar_c with hlec
              cases hpc : parOf c with
              | none => rw [hpc] at hpar_c; simp at hpar_c
              | some q =>
                rw [hpc] at hpar_c; simp only [Option.map_some, Option.some.injEq] at hpar_c
                cases hid hpar_c
                have hc : c ∈ kids u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩
                exact ⟨c, hc, rfl, ((hchild_ih c hc).1 r).2.2 hrm_c⟩
            refine ⟨?_, ?_, ?_⟩
            · intro hma
              rw [hst_succ, detKT0LeaderProtocol_recv_levels, updateLevelState_matchAcc_eq_true_iff]
                at hma
              rcases hma with hold | ⟨sid, _, hfl⟩
              · exact ihr.1 hold
              · obtain ⟨c, hc, _, hiff⟩ := hmsg_eq sid true hfl
                exact ⟨c, hc, hiff.mp rfl⟩
            · intro sid hsid
              rw [hst_succ, detKT0LeaderProtocol_recv_levels, mem_updateLevelState_matchHeard_iff]
                at hsid
              rcases hsid with hold | ⟨_, b, hfl⟩
              · exact ihr.2.1 hold
              · obtain ⟨c, hc, rfl, _⟩ := hmsg_eq sid b hfl
                exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
            · intro c hc hmem hex
              rw [hst_succ, detKT0LeaderProtocol_recv_levels, mem_updateLevelState_matchHeard_iff]
                at hmem
              rcases hmem with hold | ⟨hhn, b, hfl⟩
              · exact (hmatch_mono r (r + 1) (Nat.le_succ r) u).1 (ihr.2.2 c hc hold hex)
              · obtain ⟨c', _, heqc, hiff⟩ := hmsg_eq (id c) b hfl
                cases hid heqc
                have hb : b = true := hiff.mpr hex
                subst hb
                rw [hst_succ, detKT0LeaderProtocol_recv_levels,
                  updateLevelState_matchAcc_eq_true_iff]
                exact Or.inr ⟨id c, hhn, hfl⟩
        refine ⟨fun r ↦ ⟨?_, (hpart1 r).2.1, ?_⟩, fun r hr ↦ ?_⟩
        · intro hor
          rw [LevelState.ownRecip_eq] at hor
          cases hk : ((st r u).levels ℓ).king with
          | none =>
            rw [hk] at hor
            obtain ⟨c, hc, x, hx, hre⟩ := (hpart1 r).1 hor
            rw [hsub_exp]
            exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hx⟩), hre⟩
          | some myK =>
            cases hkp : ((st r u).levels ℓ).knownProp (hNbrs u) r with
            | none =>
              rw [hk, hkp] at hor
              obtain ⟨c, hc, x, hx, hre⟩ := (hpart1 r).1 hor
              rw [hsub_exp]
              exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hx⟩), hre⟩
            | some fK =>
              rw [hk, hkp] at hor
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hor
              rcases hor with hma | hp
              · obtain ⟨c, hc, x, hx, hre⟩ := (hpart1 r).1 hma
                rw [hsub_exp]
                exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hx⟩), hre⟩
              · have hmyK : myK = id (kingOf u) := by
                  rw [(hjoin_all r u).2.1] at hk; split_ifs at hk; exact (Option.some.inj hk).symm
                have hfK : fK = id (f (kingOf u)) := (hprop_sound r u fK).2 hkp
                rw [hmyK, hfK] at hp
                rcases (htell_sound r u).1 _ hp with ⟨w, huw, _, heq⟩
                rcases Prod.mk.inj heq with ⟨h1, h2⟩
                have hkw : kingOf w = f (kingOf u) := hid h1.symm
                have hff : f (f (kingOf u)) = kingOf u := by rw [← hkw]; exact hid h2.symm
                rw [hsub_exp]; exact ⟨u, Finset.mem_insert_self _ _, w, huw, hkw, hff⟩
        · intro hrm
          have hrm' := hrm
          rw [LevelState.readyToMatch_eq, (hjoin_all r u).1] at hrm'
          split_ifs at hrm' with hleu
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrm'
          obtain ⟨fK, hfK⟩ := Option.isSome_iff_exists.mp hrm'.1.1.2
          have hfK_eq := (hprop_sound r u fK).2 hfK
          have hch_sub : (kids u).image id ⊆ ((st r u).levels ℓ).matchHeard := by
            rw [← hkids_eq r u hrm'.1.1.1]; exact hrm'.2
          rw [LevelState.ownRecip_eq, (hjoin_all r u).2.1,
            ite_eq_left_iff.mpr fun h' ↦ absurd hleu h', hfK, hfK_eq, Bool.or_eq_true,
            decide_eq_true_eq, hlocal_pair_iff r u hrm, hsub_exp]
          constructor
          · rintro (hma | hloc)
            · obtain ⟨c, hc, x, hx, hre⟩ := (hpart1 r).1 hma
              exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hx⟩), hre⟩
            · exact ⟨u, Finset.mem_insert_self _ _, hloc⟩
          · rintro ⟨x, hx, hre⟩
            rcases Finset.mem_insert.mp hx with rfl | hbi
            · exact Or.inr hre
            · rcases Finset.mem_biUnion.mp hbi with ⟨c, hc, hxc⟩
              exact Or.inl ((hpart1 r).2.2 c hc (hch_sub (Finset.mem_image.mpr ⟨c, hc, rfl⟩))
                ⟨x, hxc, hre⟩)
        · have hheard : (kids u).image id ⊆ ((st r u).levels ℓ).matchHeard := by
            intro sid hsid
            rcases Finset.mem_image.mp hsid with ⟨c, hc, rfl⟩
            have hpc : parOf c = some u := (Finset.mem_filter.mp hc).2
            have hcsent : ((st (r_tell + h + 1) c).levels ℓ).matchSent = true :=
              ((hchild_ih c hc).2 (r_tell + h) le_rfl).2 (by simp [hpc])
            exact hmatch_sent_imp r u c hc
              ((hmatch_mono (r_tell + h + 1) r (by omega) c).2.2 hcsent)
          have hju_le := (hjt_bounds u).2
          have hrm : ((st r u).levels ℓ).readyToMatch (hNbrs u) r = true := by
            have hch : ((st r u).levels ℓ).children = (kids u).image id :=
              hkids_eq r u (by dsimp only [r_tell, T_max] at hr hju_le ⊢; omega)
            rw [LevelState.readyToMatch_eq, (hjoin_all r u).1, hch]
            have hkp := hkp_at_rprop r u (by dsimp only [r_tell] at hr ⊢; omega)
            have htc := htell_complete r u (by omega)
            simp [show joinTime u ≤ r by dsimp only [r_tell, T_max] at hr hju_le ⊢; omega,
              show joinTime u + 2 ≤ r by dsimp only [r_tell, T_max] at hr hju_le ⊢; omega,
              hkp, htc, hheard]
          refine ⟨hrm, fun hne ↦ ?_⟩
          rw [hst_succ, detKT0LeaderProtocol_recv_levels, updateLevelState_matchSent,
            (himmut r u).2]
          have hisk : ((st r u).levels ℓ).isKing = false := by
            rw [LevelState.isKing_eq, (hjoin_all r u).2.2.1]
            cases hp : parOf u with
            | none => exact absurd hp hne
            | some q =>
              simp [show joinTime u ≤ r by dsimp only [r_tell, T_max] at hr hju_le ⊢; omega]
          simp [hisk, hrm]
    -- Exact promotion characterization: `shouldPromote = true → u ∈ K'`, and every `c ∈ K'`
    -- promotes by round `m + 4 * D_H + 4`:
    have hprom_sound : ∀ r u,
        ((st r u).levels ℓ).shouldPromote (id u) (hNbrs u) r = true → u ∈ K' := by
      intro r u hsp
      rw [LevelState.shouldPromote_eq] at hsp
      cases hkp : ((st r u).levels ℓ).knownProp (hNbrs u) r with
      | none => rw [hkp] at hsp; cases hsp
      | some fK =>
        rw [hkp] at hsp
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsp
        have huA := ((hisKing_iff r u).mp hsp.1.1.1.1).2
        have hfK_eq : fK = id (f u) := by
          rw [← hking_id u huA]; exact (hprop_sound r u fK).2 hkp
        have hex_re := ((hmatch_ind (T_max - joinTime u) u le_rfl).1 r).1 hsp.1.2
        rcases hex_re with ⟨x, hx, w, _, _, hff⟩
        have hkx : kingOf x = u := by
          dsimp only [T_max, subTree] at hx
          rw [hsub_king u huA] at hx; exact (Finset.mem_filter.mp hx).2
        rw [hkx] at hff
        rw [hfK_eq] at hsp
        exact Finset.mem_filter.mpr ⟨huA, hff, hsp.2⟩
    have hprom_exists : ∀ c ∈ K', ∃ r ≤ m + 4 * D_H + 4,
        ((st r c).levels ℓ).shouldPromote (id c) (hNbrs c) r = true := by
      intro c hcK
      rcases Finset.mem_filter.mp hcK with ⟨hcA, hff, hlt⟩
      have hcb := hjt_bounds c
      have hrm_end : ((st (m + 4 * D_H + 4) c).levels ℓ).readyToMatch (hNbrs c)
          (m + 4 * D_H + 4) = true :=
        ((hmatch_ind (T_max - joinTime c) c le_rfl).2 (m + 4 * D_H + 4)
          (by dsimp only [r_tell, T_max]; omega)).1
      let S : Finset ℕ := (Finset.range (m + 4 * D_H + 5)).filter fun r ↦
        ((st r c).levels ℓ).readyToMatch (hNbrs c) r = true
      have hSne : S.Nonempty := ⟨m + 4 * D_H + 4, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hrm_end⟩⟩
      let r₀ := S.min' hSne
      have hr₀_mem := Finset.min'_mem S hSne
      have hr₀_le : r₀ ≤ m + 4 * D_H + 4 := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hr₀_mem).1; omega
      have hr₀_rm : ((st r₀ c).levels ℓ).readyToMatch (hNbrs c) r₀ = true :=
        (Finset.mem_filter.mp hr₀_mem).2
      have hr₀_notdone : ((st r₀ c).levels ℓ).promoDone = false := by
        have hpd : ∀ r ≤ r₀, ((st r c).levels ℓ).promoDone = false := by
          intro r
          induction r with
          | zero => intro _; exact (hlevel0_empty c).2.2.2.2.2.2.2.1
          | succ r ihr =>
            intro hle
            have hprev := ihr (by omega)
            have hrm_false : ((st r c).levels ℓ).readyToMatch (hNbrs c) r = false := by
              cases h : ((st r c).levels ℓ).readyToMatch (hNbrs c) r with
              | false => rfl
              | true =>
                have hr_in : r ∈ S := Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr (by omega), h⟩
                have := Finset.min'_le S r hr_in; omega
            rw [hst_succ, detKT0LeaderProtocol_recv_levels, updateLevelState_promoDone,
              (himmut r c).1, (himmut r c).2, hprev, LevelState.shouldPromote_eq]
            cases ((st r c).levels ℓ).knownProp (hNbrs c) r <;> simp [hrm_false]
        exact hpd r₀ le_rfl
      have hge0 : joinTime c + 2 ≤ r₀ := by
        rw [LevelState.readyToMatch_eq, (hjoin_all r₀ c).1] at hr₀_rm
        split_ifs at hr₀_rm with hle
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr₀_rm; exact hr₀_rm.1.1.1
      have hks0 : (((st r₀ c).levels ℓ).knownProp (hNbrs c) r₀).isSome = true := by
        rw [LevelState.readyToMatch_eq, (hjoin_all r₀ c).1] at hr₀_rm
        split_ifs at hr₀_rm with hle
        simp only [Bool.and_eq_true] at hr₀_rm; exact hr₀_rm.1.1.2
      obtain ⟨fK, hfK⟩ := Option.isSome_iff_exists.mp hks0
      have hfK_eq : fK = id (f c) := by
        rw [← hking_id c hcA]; exact (hprop_sound r₀ c fK).2 hfK
      have hor0 : ((st r₀ c).levels ℓ).ownRecip (hNbrs c) r₀ = true := by
        rw [((hmatch_ind (T_max - joinTime c) c le_rfl).1 r₀).2.2 hr₀_rm]
        dsimp only [T_max, subTree]
        rw [hsub_king c hcA]
        rcases (Finset.mem_filter.mp (hf_spec c hcA).1).2.2 with ⟨x, w, hxw, hkx, hkw⟩
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkx⟩, w, hxw, hkx ▸ hkw, hkx ▸ hff⟩
      have hisk0 : ((st r₀ c).levels ℓ).isKing = true :=
        (hisKing_iff r₀ c).mpr ⟨by omega, hcA⟩
      refine ⟨r₀, hr₀_le, ?_⟩
      rw [LevelState.shouldPromote_eq, hfK, hfK_eq]
      simp [hisk0, hr₀_rm, hr₀_notdone, hor0, hlt]
    -- Choose the earliest promotion round `r_min` across all `c ∈ K'`:
    let Prounds : Finset ℕ := (Finset.range (m + 4 * D_H + 5)).filter fun r ↦
      ∃ u : V, ((st r u).levels ℓ).shouldPromote (id u) (hNbrs u) r = true
    have hPne : Prounds.Nonempty := by
      rcases hK'_ne with ⟨c, hcK⟩
      rcases hprom_exists c hcK with ⟨r, hrle, hsp⟩
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), c, hsp⟩⟩
    let r_min := Prounds.min' hPne
    have hr_min_mem := Finset.min'_mem Prounds hPne
    have hr_min_le : r_min ≤ m + 4 * D_H + 4 := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hr_min_mem).1; omega
    obtain ⟨c_min, hc_min_sp⟩ := (Finset.mem_filter.mp hr_min_mem).2
    have hno_before : ∀ r < r_min, ∀ u : V,
        ((st r u).levels ℓ).shouldPromote (id u) (hNbrs u) r = false := by
      intro r hr u
      cases h : ((st r u).levels ℓ).shouldPromote (id u) (hNbrs u) r with
      | false => rfl
      | true =>
        have hmem : r ∈ Prounds := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), u, h⟩
        have := Finset.min'_le Prounds r hmem; omega
    have hdorm := detLeader_dormant_level G hid hNbrs ℓ r_min hno_before
    have hEntry_next : LevelEntry G id hNbrs (ℓ + 1) (r_min + 1) := by
      have hno_msg : ∀ (v : V) (sid : ℕ) (msg : DetLeaderMsg),
          (sid, msg) ∈ flattenDetLeaderMsgs (detKT0LeaderProtocol.inbox G id r_min (st r_min) v) →
          match msg with
          | DetLeaderMsg.flood ℓ' _ _ => ℓ' ≠ ℓ + 1
          | DetLeaderMsg.conv ℓ' _ => ℓ' ≠ ℓ + 1
          | DetLeaderMsg.propose ℓ' _ => ℓ' ≠ ℓ + 1
          | DetLeaderMsg.tell ℓ' _ _ => ℓ' ≠ ℓ + 1
          | DetLeaderMsg.matchUp ℓ' _ => ℓ' ≠ ℓ + 1
          | DetLeaderMsg.leader ℓ' _ => ℓ' ≠ ℓ + 1 := by
        intro v sid msg hfl
        rw [mem_flattenDetLeaderMsgs_inbox_iff hid] at hfl
        rcases hfl with ⟨w, _, rfl, hsend⟩
        cases msg with
        | flood ℓ' k pid =>
          intro heq; subst heq
          exact (hdorm r_min le_rfl w).1
            ((mem_detKT0LeaderSendMsgs_flood_iff _ _ _ _ _ _).mp hsend).1
        | conv ℓ' ak =>
          intro heq; subst heq
          exact (hdorm r_min le_rfl w).1
            ((mem_detKT0LeaderSendMsgs_conv_iff _ _ _ _ _).mp hsend).1
        | propose ℓ' fK =>
          intro heq; subst heq
          exact (hdorm r_min le_rfl w).1
            ((mem_detKT0LeaderSendMsgs_propose_iff _ _ _ _ _).mp hsend).1
        | tell ℓ' k t =>
          intro heq; subst heq
          exact (hdorm r_min le_rfl w).1
            ((mem_detKT0LeaderSendMsgs_tell_iff _ _ _ _ _ _).mp hsend).1
        | matchUp ℓ' b =>
          intro heq; subst heq
          exact (hdorm r_min le_rfl w).1
            ((mem_detKT0LeaderSendMsgs_matchUp_iff _ _ _ _ _).mp hsend).1
        | leader ℓ' lid =>
          intro heq; subst heq
          exact (hdorm r_min le_rfl w).1
            ((mem_detKT0LeaderSendMsgs_leader_iff _ _ _ _ _).mp hsend).1
      have hupd_step : ∀ u : V,
          (st (r_min + 1) u).levels (ℓ + 1) =
            if ((st r_min u).levels ℓ).shouldPromote (id u) (hNbrs u) r_min = true then
              { LevelState.empty with
                joinRound := some (r_min + 1), king := some (id u), par := none }
            else LevelState.empty := by
        intro u
        rw [hst_succ, detKT0LeaderProtocol_recv_levels]
        dsimp only
        rw [(himmut r_min u).1, (himmut r_min u).2, (hdorm r_min le_rfl u).2,
          updateLevelState_empty_of_no_msg _ _ _ _ _ _ (hno_msg u)]
      exact
        { dormant_before := fun r hr u ↦ hdorm r (by omega) u
          at_start := fun u ↦ by
            rw [hupd_step u]
            split_ifs
            · exact Or.inr rfl
            · exact Or.inl rfl
          exists_king := ⟨c_min, by
            rw [hupd_step c_min, ite_eq_left_iff.mpr fun h ↦ absurd hc_min_sp h]⟩ }
    exact ⟨K', r_min + 1, Finset.filter_subset _ _, hK'_ne, hK'_half, by omega, by omega,
      hEntry_next, fun r u ↦ (hno_leader r u).1, hprom_sound⟩

end SingleLevelStep

end Papers.arxiv_2411_07011
