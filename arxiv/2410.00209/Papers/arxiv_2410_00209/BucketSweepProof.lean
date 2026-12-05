module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Closed Repeats",
   arXiv:2410.00209, https://arxiv.org/abs/2410.00209. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00209.BucketSweepAux

import Mathlib.Tactic.Linarith

/-!
# Offline Zero-Merge Bucket Sweep: Main Invariant Proof

This internal module completes the proof of `BucketSweep.runSweepPrefix_inv` and
`BucketSweep.runSweep_inv` for the zero-merge bucket sweep simulator defined in
`Papers.arxiv_2410_00209.BucketSweep` (building on `BucketSweepAux`).

## Main results

* `Papers.arxiv_2410_00209.BucketSweep.runSweepPrefix_inv`: `SweepInv w events m
  (runSweepPrefix w events m)` for every `m ≤ events.length` when `4 ≤ w` and
  `ValidEvents w events`.
* `Papers.arxiv_2410_00209.BucketSweep.runSweep_inv`: full sweep invariant at `m = events.length`.
-/

public section

namespace Papers.arxiv_2410_00209

namespace BucketSweep

private theorem stepSweep_inv {P : Type} {w m : ℕ} {events : List (SweepEvent P)}
    (hw : 4 ≤ w) (hvalid : ValidEvents w events) (hm : m < events.length)
    (inv : SweepInv w events m (runSweepPrefix w events m)) :
    SweepInv w events (m + 1) (runSweepPrefix w events (m + 1)) := by
  set st := runSweepPrefix w events m
  set ev := events[m]'hm
  have hrun_succ : runSweepPrefix w events (m + 1) = stepSweep w st ev :=
    runSweepPrefix_succ_of_lt w hm
  set k := ev.key
  set idx := findSlotIdx st.live k
  obtain ⟨hidx_lt, hidx_iv⟩ := findSlotIdx_spec inv.live_ne inv.head_sep k
  set sl := st.live[idx]'hidx_lt
  have hsl_mem : sl ∈ st.live := List.getElem_mem hidx_lt
  set pre := st.live.take idx
  set post := st.live.drop (idx + 1)
  have hlive_split : st.live = pre ++ [sl] ++ post := list_split_at st.live hidx_lt
  have hpre_len : pre.length = idx := List.length_take_of_le (le_of_lt hidx_lt)
  have hpost_len : post.length = st.live.length - (idx + 1) := List.length_drop
  have hpre_sub : ∀ a ∈ pre, a ∈ st.live := fun a ha => List.mem_of_mem_take ha
  have hpost_sub : ∀ a ∈ post, a ∈ st.live := fun a ha => List.mem_of_mem_drop ha
  have hpre_get : ∀ (j : ℕ) (hj : j < pre.length), pre[j]'hj = st.live[j]'(by omega) :=
    fun j hj => List.getElem_take
  have hpost_get : ∀ (j : ℕ) (hj : j < post.length),
      post[j]'hj = st.live[idx + 1 + j]'(by omega) := fun j hj => List.getElem_drop
  have hsep_sl_le_k : sl.sep ≤ k := hidx_iv.2.1
  have hk_lt_next : ∀ hi1 : idx + 1 < st.live.length, k < (st.live[idx + 1]'hi1).sep := hidx_iv.2.2
  have hflat_split : (st.live.map LiveSlot.active).flatten =
      (pre.map LiveSlot.active).flatten ++ sl.active ++ (post.map LiveSlot.active).flatten := by
    conv_lhs => rw [hlive_split]
    simp [List.map_append, List.flatten_append]
  have hpre_act_lt : ∀ x ∈ (pre.map LiveSlot.active).flatten, x < sl.sep := by
    intro x hx
    rw [List.mem_flatten] at hx
    obtain ⟨as, has, hxas⟩ := hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp has
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have hpb := inv.partition_bounds j (by omega) x (by rwa [← hpre_get j hj])
    have hj1 : j + 1 < st.live.length := by omega
    exact lt_of_lt_of_le (hpb.2.2 hj1) (sep_le_of_le inv.sep_strict hj1 hidx_lt (by omega))
  have hpost_act_gt : ∀ x ∈ (post.map LiveSlot.active).flatten, k < x := by
    intro x hx
    rw [List.mem_flatten] at hx
    obtain ⟨as, has, hxas⟩ := hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp has
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have hpb := inv.partition_bounds (idx + 1 + j) (by omega) x (by rwa [← hpost_get j hj])
    have hi1 : idx + 1 < st.live.length := by omega
    exact lt_of_lt_of_le (hk_lt_next hi1)
      (le_trans (sep_le_of_le inv.sep_strict hi1 (by omega) (by omega)) hpb.2.1)
  have hsum_total : (pre.map LiveSlot.totalUpd).sum + sl.totalUpd +
      (post.map LiveSlot.totalUpd).sum = (st.live.map LiveSlot.totalUpd).sum := by
    conv_rhs => rw [hlive_split]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  have hsum_epoch : (pre.map LiveSlot.epochUpd).sum + sl.epochUpd +
      (post.map LiveSlot.epochUpd).sum = (st.live.map LiveSlot.epochUpd).sum := by
    conv_rhs => rw [hlive_split]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  set newActive :=
    match ev with
    | .insert _ k' _ => sortedInsert k' sl.active
    | .delete _ k' => sortedErase k' sl.active
  set newTotal := sl.totalUpd + 1
  set newEpochUpd := sl.epochUpd + 1
  by_cases hsplit : 4 * w < newActive.length
  · exact stepSweep_split_inv hw hvalid hm inv hsplit
  have hnewAct_sorted : newActive.Pairwise (· < ·) := by
    cases hev : ev with
    | insert _ k' _ =>
      simpa [newActive, hev] using pairwise_sortedInsert (inv.active_sorted sl hsl_mem) k'
    | delete _ k' =>
      simpa [newActive, hev] using pairwise_sortedErase (inv.active_sorted sl hsl_mem) k'
  have hnewAct_sub : ∀ x ∈ newActive, x = k ∨ x ∈ sl.active := by
    intro x hx
    cases hev : ev with
    | insert _ k' _ =>
      have hk' : k' = k := by simp [k, hev]
      rw [← hk']
      exact (mem_sortedInsert_iff k' x sl.active).mp (by simpa [newActive, hev] using hx)
    | delete _ k' =>
      exact Or.inr ((mem_sortedErase_iff (inv.active_sorted sl hsl_mem) k' x).mp
        (by simpa [newActive, hev] using hx)).1
  have hnewAct_iv : ∀ x ∈ newActive, InSlotInterval st.live idx x := fun x hx => by
    rcases hnewAct_sub x hx with rfl | hmem
    · exact hidx_iv
    · exact inv.partition_bounds idx hidx_lt x hmem
  have hnewAct_len_le : newActive.length ≤ sl.active.length + 1 := by
    cases hev : ev with
    | insert _ k' _ => simpa [newActive, hev] using length_sortedInsert_le k' sl.active
    | delete _ k' =>
      have := length_sortedErase_le k' sl.active
      simpa [newActive, hev] using Nat.le_succ_of_le this
  have hnewAct_len_ge : sl.active.length ≤ newActive.length + 1 := by
    cases hev : ev with
    | insert _ k' _ =>
      have := length_le_sortedInsert k' sl.active
      simpa [newActive, hev] using Nat.le_succ_of_le this
    | delete _ k' => simpa [newActive, hev] using length_le_sortedErase_succ k' sl.active
  have hnewAct_up : newActive.length ≤ sl.initSize + newTotal := by
    have := inv.drift_up sl hsl_mem; omega
  have hnewAct_down : sl.initSize ≤ newActive.length + newTotal := by
    have := inv.drift_down sl hsl_mem; omega
  have hflat_new : (pre.map LiveSlot.active).flatten ++ newActive ++
      (post.map LiveSlot.active).flatten = activeKeysAt events (m + 1) := by
    rw [activeKeysAt_succ hm, ← inv.partition_flatten, hflat_split]
    cases hev : ev with
    | insert t k' p =>
      have hk' : k' = k := by simp [k, hev]
      subst hk'
      simpa [newActive, hev, ev] using append_sortedInsert_append
        (fun x hx => lt_of_lt_of_le (hpre_act_lt x hx) hsep_sl_le_k)
        hpost_act_gt (inv.active_sorted sl hsl_mem)
    | delete t k' =>
      have hk' : k' = k := by simp [k, hev]
      subst hk'
      simpa [newActive, hev, ev] using append_sortedErase_append
        (fun x hx => ne_of_lt (lt_of_lt_of_le (hpre_act_lt x hx) hsep_sl_le_k))
        (fun x hx => ne_of_gt (hpost_act_gt x hx))
  have hsid_split_nd : (pre.map LiveSlot.sid ++ sl.sid :: post.map LiveSlot.sid).Nodup := by
    have h := inv.sid_nodup; conv at h => rw [hlive_split]
    simpa [List.map_append] using h
  have hsid_sp := List.nodup_append.mp hsid_split_nd
  have hsid_cons := List.nodup_cons.mp hsid_sp.2.1
  have hebid_split_nd : (pre.map LiveSlot.ebid ++ sl.ebid :: post.map LiveSlot.ebid).Nodup := by
    have h := inv.ebid_nodup; conv at h => rw [hlive_split]
    simpa [List.map_append] using h
  have hebid_sp := List.nodup_append.mp hebid_split_nd
  have hebid_cons := List.nodup_cons.mp hebid_sp.2.1
  have hsep_split_pw :
      (pre.map LiveSlot.sep ++ sl.sep :: post.map LiveSlot.sep).Pairwise (· < ·) := by
    have h := inv.sep_strict; conv at h => rw [hlive_split]
    simpa [List.map_append] using h
  have hget_ev : st.live[findSlotIdx st.live ev.key]? = some sl := List.getElem?_eq_getElem hidx_lt
  -- Branch 2: Drop empty non-head slot (`newActive.isEmpty ∧ 0 < sl.sep`)
  by_cases hdrop : newActive.isEmpty ∧ 0 < sl.sep
  · have hnewAct_nil : newActive = [] := List.isEmpty_iff.mp hdrop.1
    have hsl_sep_pos : 0 < sl.sep := hdrop.2
    have hidx_pos : 0 < idx := by
      by_contra h0
      have hidx0 : idx = 0 := by omega
      have := inv.head_sep (by omega : 0 < st.live.length)
      have : sl.sep = 0 := by simpa [sl, hidx0] using this
      omega
    have htotal_ge : 2 * w ≤ newTotal := by
      have h1 := inv.nonhead_initSize sl hsl_mem hsl_sep_pos
      rw [hnewAct_nil, List.length_nil, Nat.zero_add] at hnewAct_down
      omega
    set newLive := pre ++ post
    set ph :=
      match pre.getLast?, post.head? with
      | some slPrev, some slNext => assocPush slNext.sid (m + 1) (some slPrev.sid) st.prevHist
      | _, _ => st.prevHist
    set xf := pushXFast w (m + 1) sl.sep newLive st.xFastLogs
    have hstep_eq : runSweepPrefix w events (m + 1) =
        { step := m + 1, live := newLive, nextSid := st.nextSid, epochs := st.epochs,
          epochHist := st.epochHist, prevHist := ph, xFastLogs := xf,
          numStruct := st.numStruct + 1, numRefresh := st.numRefresh } := by
      rw [hrun_succ, stepSweep_drop hget_ev hsplit hdrop, inv.step_eq]; rfl
    rw [hstep_eq]
    have hpre_ne : pre ≠ [] := by intro h; rw [h] at hpre_len; simp at hpre_len; omega
    have hpre_last : pre.getLast? = some (st.live[idx - 1]'(by omega)) := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_take]
      congr 2; omega
    have hnewLive_len : newLive.length = st.live.length - 1 := by
      simp [newLive, hpre_len, hpost_len]; omega
    have hnewLive_get_pre : ∀ (j : ℕ) (hj : j < idx),
        newLive[j]'(by omega) = st.live[j]'(by omega) := fun j hj => by
      simp only [newLive]
      rw [List.getElem_append_left (by omega), hpre_get j (by omega)]
    have hnewLive_get_post : ∀ (j : ℕ) (hj : j < post.length),
        newLive[idx + j]'(by omega) = st.live[idx + 1 + j]'(by omega) := fun j hj => by
      simp only [newLive]
      rw [List.getElem_append_right (by omega)]
      simp only [show idx + j - pre.length = j by omega, hpost_get j hj]
    have hxf_valid : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ w),
        let lvl := xf[ℓ]'(by rw [pushXFast_len]; omega)
        (lvl.map Prod.fst).Nodup ∧
          ∀ p ∈ lvl, p.1 < 2 ^ w ∧ (p.2.map Prod.fst).Pairwise (· > ·) ∧
            ∀ q ∈ p.2, q.1 ≤ m + 1 := by
      intro ℓ hℓ
      rw [pushXFast_getElem inv.xFast_len hℓ]
      obtain ⟨hnd, hval⟩ := inv.xFast_valid ℓ hℓ
      refine ⟨nodup_assocPush hnd _ _ _, fun p hp => ?_⟩
      have hval' := assocPush_valid (Q := fun _ => True)
        (fun e he => ⟨(hval e he).1, (hval e he).2.1,
          fun q hq => ⟨Nat.le_succ_of_le ((hval e he).2.2 q hq), trivial⟩⟩)
        (fun q hq => by obtain ⟨e, he, _, hqe⟩ := mem_assocGet_imp hq; exact (hval e he).2.2 q hqe)
        (lt_of_le_of_lt (Nat.div_le_self _ _) (inv.sep_bound sl hsl_mem)) trivial p hp
      exact ⟨hval'.1, hval'.2.1, fun q hq => (hval'.2.2 q hq).1⟩
    refine
      { step_eq := rfl
        live_ne := by intro h; simp only [newLive, List.append_eq_nil_iff] at h; exact hpre_ne h.1
        head_sep := by
          intro h0; dsimp only; rw [hnewLive_get_pre 0 hidx_pos]; exact inv.head_sep (by omega)
        sep_strict := by
          dsimp only
          simp only [newLive, List.map_append]
          rw [List.pairwise_append] at hsep_split_pw ⊢
          have hcons_pw := List.pairwise_cons.mp hsep_split_pw.2.1
          exact ⟨hsep_split_pw.1, hcons_pw.2, fun a ha b hb =>
            hsep_split_pw.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
        sep_bound := fun a ha => by
          rcases List.mem_append.mp ha with h | h
          · exact inv.sep_bound a (hpre_sub a h)
          · exact inv.sep_bound a (hpost_sub a h)
        sid_lt := fun a ha => by
          rcases List.mem_append.mp ha with h | h
          · exact inv.sid_lt a (hpre_sub a h)
          · exact inv.sid_lt a (hpost_sub a h)
        sid_nodup := by
          dsimp only
          simp only [newLive, List.map_append]
          rw [List.nodup_append] at hsid_split_nd ⊢
          have hcons_nd := List.nodup_cons.mp hsid_split_nd.2.1
          exact ⟨hsid_split_nd.1, hcons_nd.2, fun a ha b hb =>
            hsid_split_nd.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
        ebid_lt := fun a ha => by
          rcases List.mem_append.mp ha with h | h
          · exact inv.ebid_lt a (hpre_sub a h)
          · exact inv.ebid_lt a (hpost_sub a h)
        ebid_nodup := by
          dsimp only
          simp only [newLive, List.map_append]
          rw [List.nodup_append] at hebid_split_nd ⊢
          have hcons_nd := List.nodup_cons.mp hebid_split_nd.2.1
          exact ⟨hebid_split_nd.1, hcons_nd.2, fun a ha b hb =>
            hebid_split_nd.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
        nonhead_nonempty := fun a ha hpos => by
          rcases List.mem_append.mp ha with h | h
          · exact inv.nonhead_nonempty a (hpre_sub a h) hpos
          · exact inv.nonhead_nonempty a (hpost_sub a h) hpos
        active_sorted := fun a ha => by
          rcases List.mem_append.mp ha with h | h
          · exact inv.active_sorted a (hpre_sub a h)
          · exact inv.active_sorted a (hpost_sub a h)
        active_le_4w := fun a ha => by
          rcases List.mem_append.mp ha with h | h
          · exact inv.active_le_4w a (hpre_sub a h)
          · exact inv.active_le_4w a (hpost_sub a h)
        epochUpd_lt := fun a ha => by
          rcases List.mem_append.mp ha with h | h
          · exact inv.epochUpd_lt a (hpre_sub a h)
          · exact inv.epochUpd_lt a (hpost_sub a h)
        initSize_le := fun a ha => by
          rcases List.mem_append.mp ha with h | h
          · exact inv.initSize_le a (hpre_sub a h)
          · exact inv.initSize_le a (hpost_sub a h)
        nonhead_initSize := fun a ha hpos => by
          rcases List.mem_append.mp ha with h | h
          · exact inv.nonhead_initSize a (hpre_sub a h) hpos
          · exact inv.nonhead_initSize a (hpost_sub a h) hpos
        drift_up := fun a ha => by
          rcases List.mem_append.mp ha with h | h
          · exact inv.drift_up a (hpre_sub a h)
          · exact inv.drift_up a (hpost_sub a h)
        drift_down := fun a ha => by
          rcases List.mem_append.mp ha with h | h
          · exact inv.drift_down a (hpre_sub a h)
          · exact inv.drift_down a (hpost_sub a h)
        partition_flatten := by
          dsimp only
          simp only [newLive, List.map_append, List.flatten_append]
          rw [hnewAct_nil, List.append_nil] at hflat_new
          exact hflat_new
        partition_bounds := by
          dsimp only
          intro j hj x hx
          by_cases hj1 : j < idx
          · rw [hnewLive_get_pre j hj1] at hx
            have hpb := inv.partition_bounds j (by omega) x hx
            refine ⟨hj, ?_, fun hj' => ?_⟩
            · rw [hnewLive_get_pre j hj1]; exact hpb.2.1
            · by_cases hjeq : j + 1 = idx
              · have hpost0 : 0 < post.length := by omega
                have hget0 := hnewLive_get_post 0 hpost0
                simp only [Nat.add_zero] at hget0
                have hget_j1 : newLive[j + 1]'hj' = st.live[idx + 1]'(by omega) := by
                  simpa [← hjeq] using hget0
                rw [hget_j1]
                exact lt_trans (hpb.2.2 (by omega))
                  (sep_lt_of_lt inv.sep_strict (by omega) (by omega) (by omega))
              · rw [hnewLive_get_pre (j + 1) (by omega)]
                exact hpb.2.2 (by omega)
          · set j' := j - idx
            have hj_eq : j = idx + j' := by omega
            have hj'lt : j' < post.length := by omega
            have hgetj : newLive[j]'hj = st.live[idx + 1 + j']'(by omega) := by
              simpa [← hj_eq] using hnewLive_get_post j' hj'lt
            rw [hgetj] at hx
            have hpb := inv.partition_bounds (idx + 1 + j') (by omega) x hx
            refine ⟨hj, ?_, fun hj' => ?_⟩
            · rw [hgetj]; exact hpb.2.1
            · have hget' : newLive[j + 1]'hj' = st.live[idx + 1 + (j' + 1)]'(by omega) := by
                have h1 : j + 1 = idx + (j' + 1) := by omega
                simpa [← h1] using hnewLive_get_post (j' + 1) (by omega)
              rw [hget']
              simpa [Nat.add_assoc] using hpb.2.2 (by omega)
        cur_epoch_snaps := fun a ha => by
          rcases List.mem_append.mp ha with h | h
          · exact inv.cur_epoch_snaps a (hpre_sub a h)
          · exact inv.cur_epoch_snaps a (hpost_sub a h)
        all_epochs_valid := fun el hel => by
          obtain ⟨h1, h2, h3, h4, h5⟩ := inv.all_epochs_valid el hel
          exact ⟨h1, h2, h3, h4, fun p hp => ⟨Nat.le_succ_of_le (h5 p hp).1, (h5 p hp).2⟩⟩
        hist_nodup_e := inv.hist_nodup_e
        hist_nodup_p := by
          dsimp only [ph]; rw [hpre_last]
          cases post.head? with
          | none => exact inv.hist_nodup_p
          | some slN => exact nodup_assocPush inv.hist_nodup_p slN.sid (m + 1) _
        hist_steps_e := fun p hp =>
          ⟨(inv.hist_steps_e p hp).1, (inv.hist_steps_e p hp).2.1,
            fun q hq => ⟨Nat.le_succ_of_le ((inv.hist_steps_e p hp).2.2 q hq).1,
              ((inv.hist_steps_e p hp).2.2 q hq).2⟩⟩
        hist_steps_p := by
          dsimp only
          dsimp only [ph]; rw [hpre_last]
          cases hhd : post.head? with
          | none =>
            intro p hp
            exact ⟨(inv.hist_steps_p p hp).1, (inv.hist_steps_p p hp).2.1,
              fun q hq => ⟨Nat.le_succ_of_le ((inv.hist_steps_p p hp).2.2 q hq).1,
                ((inv.hist_steps_p p hp).2.2 q hq).2⟩⟩
          | some slN =>
            exact assocPush_valid (bound := st.nextSid) (m := m)
              (Q := fun opt => ∀ psid, opt = some psid → psid < st.nextSid)
              (fun p hp => ⟨(inv.hist_steps_p p hp).1, (inv.hist_steps_p p hp).2.1,
                fun q hq => ⟨Nat.le_succ_of_le ((inv.hist_steps_p p hp).2.2 q hq).1,
                  ((inv.hist_steps_p p hp).2.2 q hq).2⟩⟩)
              (fun q hq => by
                obtain ⟨e, he, _, hqe⟩ := mem_assocGet_imp hq
                exact ((inv.hist_steps_p e he).2.2 q hqe).1)
              (inv.sid_lt slN (hpost_sub slN (List.mem_of_head? hhd)))
              (fun psid hps => by
                obtain rfl := Option.some.inj hps; exact inv.sid_lt _ (List.getElem_mem _))
        xFast_len := pushXFast_len
        xFast_valid := hxf_valid
        hist_replay := by
          dsimp only
          intro t ht
          rcases eq_or_lt_of_le ht with rfl | ht_lt
          · simp only [hstep_eq]
            obtain ⟨hrep_e, hrep_p, hrep_xf⟩ := inv.hist_replay m le_rfl
            refine ⟨?_, ?_, ?_⟩
            · intro a ha
              have ha_mem : a ∈ st.live := by
                rcases List.mem_append.mp ha with h | h
                · exact hpre_sub a h
                · exact hpost_sub a h
              obtain ⟨he_old, he_lt, hsn⟩ := hrep_e a ha_mem
              refine ⟨?_, ⟨he_lt, ?_⟩⟩
              · rw [histLatest_assocGet_mono
                  (fun p hp q hq => ((inv.hist_steps_e p hp).2.2 q hq).1)]
                exact he_old
              · rw [histLatest_eq_of_all_le_mono (fun q hq =>
                  ((inv.all_epochs_valid _ (List.getElem_mem he_lt)).2.2.2.2 q hq).1)
                  (Nat.le_succ m)]
                exact hsn
            · intro j hj
              have hph_other : ∀ sid, (∀ slN, post.head? = some slN → sid ≠ slN.sid) →
                  histLatest (assocGet sid ph) (m + 1) =
                    histLatest (assocGet sid st.prevHist) m := by
                intro sid hneN
                have hget_eq : assocGet sid ph = assocGet sid st.prevHist := by
                  dsimp only [ph]; rw [hpre_last]
                  cases hhd : post.head? with
                  | none => rfl
                  | some slN => simp [assocGet_assocPush, hneN slN hhd]
                rw [hget_eq]
                exact histLatest_assocGet_mono
                  (fun p hp q hq => ((inv.hist_steps_p p hp).2.2 q hq).1) sid
              by_cases hj1 : j < idx
              · rw [hnewLive_get_pre j hj1]
                have hneN : ∀ slN, post.head? = some slN →
                    (st.live[j]'(by omega)).sid ≠ slN.sid := by
                  intro slN hhd heq
                  have hj_mem : (st.live[j]'(by omega)).sid ∈ pre.map LiveSlot.sid :=
                    List.mem_map.mpr
                      ⟨st.live[j]'(by omega), hpre_get j (by omega) ▸ List.getElem_mem _, rfl⟩
                  exact hsid_sp.2.2 _ hj_mem _
                    (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_of_head? hhd))) heq
                rw [hph_other _ hneN, hrep_p j (by change j < st.live.length; omega)]
                split_ifs with h0
                · rw [hnewLive_get_pre (j - 1) (by omega)]
                · rfl
              · set j' := j - idx
                have hj_eq : j = idx + j' := by omega
                have hj'lt : j' < post.length := by omega
                have hgetj : newLive[j]'hj = st.live[idx + 1 + j']'(by omega) := by
                  simpa [← hj_eq] using hnewLive_get_post j' hj'lt
                have hpos : 0 < j := by omega
                rw [hgetj]
                simp only [hpos, ↓reduceDIte]
                rcases Nat.eq_zero_or_pos j' with hj'0 | hj'pos
                · have hhd : post.head? = some (st.live[idx + 1]'(by omega)) := by
                    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega),
                      hpost_get 0 (by omega)]
                  have hjm1 : newLive[j - 1]'(by omega) = st.live[idx - 1]'(by omega) := by
                    have h1 : j - 1 = idx - 1 := by omega
                    simpa [← h1] using hnewLive_get_pre (idx - 1) (by omega)
                  simp only [hj'0, Nat.add_zero, hjm1]
                  have hget_ph : assocGet (st.live[idx + 1]'(by omega)).sid ph =
                      (m + 1, some (st.live[idx - 1]'(by omega)).sid) ::
                        assocGet (st.live[idx + 1]'(by omega)).sid st.prevHist := by
                    simp [ph, hpre_last, hhd, assocGet_assocPush]
                  rw [hget_ph, histLatest_cons_of_le le_rfl]
                · have hjm1 : newLive[j - 1]'(by omega) =
                      st.live[idx + 1 + (j' - 1)]'(by omega) := by
                    have h1 : j - 1 = idx + (j' - 1) := by omega
                    simpa [← h1] using hnewLive_get_post (j' - 1) (by omega)
                  rw [hjm1]
                  have hneN : ∀ slN, post.head? = some slN →
                      (st.live[idx + 1 + j']'(by omega)).sid ≠ slN.sid := by
                    intro slN hhd heq
                    have hhd_eq : slN = st.live[idx + 1]'(by omega) := by
                      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega),
                        hpost_get 0 (by omega)] at hhd
                      exact (Option.some.inj hhd).symm
                    rw [hhd_eq] at heq
                    have h0 := List.pairwise_iff_getElem.mp
                      (List.nodup_iff_pairwise_ne.mp hsid_cons.2)
                      0 j' (by simp; omega) (by simp; omega) hj'pos
                    simp only [List.getElem_map, hpost_get 0 (by omega),
                      hpost_get j' hj'lt, Nat.add_zero] at h0
                    exact h0 heq.symm
                  rw [hph_other _ hneN,
                    hrep_p (idx + 1 + j') (by change idx + 1 + j' < st.live.length; omega)]
                  have hpos' : 0 < idx + 1 + j' := by omega
                  simp only [hpos', ↓reduceDIte,
                    show idx + 1 + j' - 1 = idx + 1 + (j' - 1) by omega]
                  rfl
            · intro ℓ hℓ pref
              rw [pushXFast_getElem inv.xFast_len hℓ, assocGet_assocPush]
              by_cases hp : pref = sl.sep / 2 ^ (w - ℓ)
              · subst hp; simp only [↓reduceIte, histLatest_cons_of_le le_rfl, Option.join_some]
              · simp only [hp, ↓reduceIte]
                rw [histLatest_assocGet_mono
                  (fun p hp' q hq => ((inv.xFast_valid ℓ hℓ).2 p hp').2.2 q hq),
                  hrep_xf ℓ hℓ pref]
                refine (xFastSummaryAt_eq_of_filter_map_eq ?_).symm
                conv_rhs => rw [hlive_split]
                simp only [newLive, List.filter_append, List.filter_cons, List.filter_nil,
                  List.map_append]
                have hnot : decide (sl.sep / 2 ^ (w - ℓ) = pref) = false := by simp [Ne.symm hp]
                simp [hnot]
          · have ht_le : t ≤ m := by omega
            obtain ⟨hrep_e, hrep_p, hrep_xf⟩ := inv.hist_replay t ht_le
            refine ⟨hrep_e, ?_, ?_⟩
            · intro j hj
              have hph_le :
                  histLatest (assocGet ((runSweepPrefix w events t).live[j]'hj).sid ph) t =
                  histLatest (assocGet ((runSweepPrefix w events t).live[j]'hj).sid st.prevHist)
                    t := by
                dsimp only [ph]; rw [hpre_last]
                cases post.head? with
                | none => rfl
                | some _ => exact assocPush_histLatest_le ht_le
              rw [hph_le]; exact hrep_p j hj
            · intro ℓ hℓ pref
              rw [pushXFast_getElem inv.xFast_len hℓ, assocPush_histLatest_le ht_le]
              exact hrep_xf ℓ hℓ pref
        pot_struct := by
          dsimp only
          have hsum_new : (newLive.map LiveSlot.totalUpd).sum =
              (pre.map LiveSlot.totalUpd).sum + (post.map LiveSlot.totalUpd).sum := by
            simp [newLive, List.map_append, List.sum_append]
          have hpot := inv.pot_struct
          have htot : 2 * w ≤ sl.totalUpd + 1 := htotal_ge
          linarith
        pot_refresh := by
          dsimp only
          have hsum_new : (newLive.map LiveSlot.epochUpd).sum =
              (pre.map LiveSlot.epochUpd).sum + (post.map LiveSlot.epochUpd).sum := by
            simp [newLive, List.map_append, List.sum_append]
          have hpot := inv.pot_refresh
          omega
        nextSid_le := by dsimp only; have := inv.nextSid_le; omega
        epochs_le := by dsimp only; have := inv.epochs_le; omega
        epochHist_tot := by dsimp only; have := inv.epochHist_tot; omega
        prevHist_tot := by
          dsimp only
          have hle : assocTotalLen ph ≤ assocTotalLen st.prevHist + 1 := by
            dsimp only [ph]; rw [hpre_last]
            cases post.head? with
            | none => exact Nat.le_succ _
            | some _ => rw [assocTotalLen_assocPush]
          have := inv.prevHist_tot; omega
        xFast_tot := by
          dsimp only
          intro ℓ hℓ
          rw [pushXFast_getElem inv.xFast_len hℓ, assocTotalLen_assocPush]
          have := inv.xFast_tot ℓ hℓ; omega }
  -- Branches 3 & 4 share `newLive = pre ++ [sl'] ++ post` with same `sid` and `sep`.
  have hnewAct_le_4w : newActive.length ≤ 4 * w := by omega
  have hnonhead_ne : 0 < sl.sep → newActive ≠ [] := fun hpos hnil =>
    hdrop ⟨by simp [hnil], hpos⟩
  by_cases hrefresh : w ≤ newEpochUpd
  -- Branch 3: Refresh epoch (`w ≤ newEpochUpd`)
  · set ebidNew := st.epochs.length
    set sl' : LiveSlot :=
      { sl with epochUpd := 0, ebid := ebidNew, active := newActive, totalUpd := newTotal }
    set newLive := pre ++ [sl'] ++ post
    set newEpochs := st.epochs ++ [{ keys := newActive, snaps := [(m + 1, newActive)] }]
    set eh := assocPush sl.sid (m + 1) ebidNew st.epochHist
    have hstep_eq : runSweepPrefix w events (m + 1) =
        { step := m + 1, live := newLive, nextSid := st.nextSid, epochs := newEpochs,
          epochHist := eh, prevHist := st.prevHist, xFastLogs := st.xFastLogs,
          numStruct := st.numStruct, numRefresh := st.numRefresh + 1 } := by
      rw [hrun_succ, stepSweep_refresh hget_ev hsplit hdrop hrefresh, inv.step_eq]; rfl
    rw [hstep_eq]
    have hnewLive_len : newLive.length = st.live.length := by
      simp [newLive, hpre_len, hpost_len]; omega
    have hnewLive_get_pre : ∀ (j : ℕ) (hj : j < idx),
        newLive[j]'(by omega) = st.live[j]'(by omega) := fun j hj => by
      simp only [newLive, List.append_assoc]
      rw [List.getElem_append_left (by omega), hpre_get j (by omega)]
    have hnewLive_get_mid : newLive[idx]'(by omega) = sl' := by
      simp only [newLive, List.append_assoc]
      rw [List.getElem_append_right (by omega)]; simp [hpre_len]
    have hnewLive_get_post : ∀ (j : ℕ) (hj : j < post.length),
        newLive[idx + 1 + j]'(by omega) = st.live[idx + 1 + j]'(by omega) := fun j hj => by
      simp only [newLive]
      rw [List.getElem_append_right (by simp [hpre_len])]
      have heq : idx + 1 + j - (pre ++ [sl']).length = j := by simp [hpre_len]
      simp only [heq, hpost_get j hj]
    have hsep_map_eq : newLive.map LiveSlot.sep = st.live.map LiveSlot.sep := by
      conv_rhs => rw [hlive_split]
      simp [newLive, sl']
    have hsid_map_eq : newLive.map LiveSlot.sid = st.live.map LiveSlot.sid := by
      conv_rhs => rw [hlive_split]
      simp [newLive, sl']
    have hget_sep : ∀ (j : ℕ) (hj : j < newLive.length),
        (newLive[j]'hj).sep = (st.live[j]'(by omega)).sep := fun j hj => by
      have := congrArg (fun l => l[j]?) hsep_map_eq
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have hget_sid : ∀ (j : ℕ) (hj : j < newLive.length),
        (newLive[j]'hj).sid = (st.live[j]'(by omega)).sid := fun j hj => by
      have := congrArg (fun l => l[j]?) hsid_map_eq
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have hxf_same : ∀ ℓ pref,
        xFastSummaryAt w ℓ pref newLive = xFastSummaryAt w ℓ pref st.live := by
      intro ℓ pref
      refine xFastSummaryAt_eq_of_filter_map_eq ?_
      conv_rhs => rw [hlive_split]
      simp only [newLive, sl', List.filter_append, List.filter_cons, List.filter_nil,
        List.map_append]
      cases decide (sl.sep / 2 ^ (w - ℓ) = pref) <;> simp
    refine
      { step_eq := rfl
        live_ne := by intro h; simp [newLive] at h
        head_sep := fun h0 => by rw [hget_sep 0 h0]; exact inv.head_sep (by omega)
        sep_strict := hsep_map_eq ▸ inv.sep_strict
        sep_bound := fun a ha => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.sep_bound a (hpre_sub a h)
          · exact inv.sep_bound sl hsl_mem
          · exact inv.sep_bound a (hpost_sub a h)
        sid_lt := fun a ha => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.sid_lt a (hpre_sub a h)
          · exact inv.sid_lt sl hsl_mem
          · exact inv.sid_lt a (hpost_sub a h)
        sid_nodup := hsid_map_eq ▸ inv.sid_nodup
        ebid_lt := fun a ha => by
          dsimp only at ha ⊢
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · have := inv.ebid_lt a (hpre_sub a h); simp [newEpochs]; omega
          · simp [newEpochs, sl', ebidNew]
          · have := inv.ebid_lt a (hpost_sub a h); simp [newEpochs]; omega
        ebid_nodup := by
          dsimp only
          simp only [newLive, List.map_append, List.map_singleton]
          rw [List.nodup_append] at hebid_split_nd ⊢
          have hcons_nd := List.nodup_cons.mp hebid_split_nd.2.1
          refine ⟨?_, hcons_nd.2, ?_⟩
          · rw [List.nodup_append]
            refine ⟨hebid_split_nd.1, by simp, fun a ha b hb => ?_⟩
            obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
            simp only [List.mem_singleton] at hb; subst hb
            have := inv.ebid_lt a' (hpre_sub a' ha'); dsimp only [sl', ebidNew]; omega
          · intro a ha b hb
            obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
            simp only [List.mem_append, List.mem_singleton] at ha
            rcases ha with hapre | rfl
            · exact hebid_split_nd.2.2 a hapre b'.ebid
                (List.mem_cons_of_mem _ (List.mem_map_of_mem hb'))
            · have := inv.ebid_lt b' (hpost_sub b' hb'); dsimp only [sl', ebidNew]; omega
        nonhead_nonempty := fun a ha hpos => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.nonhead_nonempty a (hpre_sub a h) hpos
          · exact hnonhead_ne hpos
          · exact inv.nonhead_nonempty a (hpost_sub a h) hpos
        active_sorted := fun a ha => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.active_sorted a (hpre_sub a h)
          · exact hnewAct_sorted
          · exact inv.active_sorted a (hpost_sub a h)
        active_le_4w := fun a ha => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.active_le_4w a (hpre_sub a h)
          · exact hnewAct_le_4w
          · exact inv.active_le_4w a (hpost_sub a h)
        epochUpd_lt := fun a ha => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.epochUpd_lt a (hpre_sub a h)
          · dsimp only [sl']; omega
          · exact inv.epochUpd_lt a (hpost_sub a h)
        initSize_le := fun a ha => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.initSize_le a (hpre_sub a h)
          · exact inv.initSize_le sl hsl_mem
          · exact inv.initSize_le a (hpost_sub a h)
        nonhead_initSize := fun a ha hpos => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.nonhead_initSize a (hpre_sub a h) hpos
          · exact inv.nonhead_initSize sl hsl_mem hpos
          · exact inv.nonhead_initSize a (hpost_sub a h) hpos
        drift_up := fun a ha => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.drift_up a (hpre_sub a h)
          · exact hnewAct_up
          · exact inv.drift_up a (hpost_sub a h)
        drift_down := fun a ha => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.drift_down a (hpre_sub a h)
          · exact hnewAct_down
          · exact inv.drift_down a (hpost_sub a h)
        partition_flatten := by
          simp only [newLive, List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_singleton, sl']
          exact hflat_new
        partition_bounds := by
          dsimp only
          intro j hj x hx
          have hiv : InSlotInterval st.live j x := by
            by_cases hj1 : j < idx
            · rw [hnewLive_get_pre j hj1] at hx; exact inv.partition_bounds j (by omega) x hx
            · by_cases hj2 : j = idx
              · subst hj2; rw [hnewLive_get_mid] at hx; exact hnewAct_iv x hx
              · set j' := j - (idx + 1)
                have hj_eq : j = idx + 1 + j' := by omega
                have hgetj : newLive[j]'hj = st.live[idx + 1 + j']'(by omega) := by
                  simpa [← hj_eq] using hnewLive_get_post j' (by omega)
                rw [hgetj] at hx
                simpa [← hj_eq] using inv.partition_bounds (idx + 1 + j') (by omega) x hx
          refine ⟨hj, ?_, fun hj1 => ?_⟩
          · rw [hget_sep j hj]; exact hiv.2.1
          · rw [hget_sep (j + 1) hj1]; exact hiv.2.2 (by omega)
        cur_epoch_snaps := fun a ha => by
          dsimp only at ha ⊢
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · obtain ⟨he, h1, h2⟩ := inv.cur_epoch_snaps a (hpre_sub a h)
            refine ⟨by simp [newEpochs]; omega, ?_⟩
            rw [List.getElem_append_left he]; exact ⟨h1, h2⟩
          · refine ⟨by simp [newEpochs, sl', ebidNew], ?_⟩
            have hget : newEpochs[ebidNew]'(by simp [newEpochs, ebidNew]) =
                { keys := newActive, snaps := [(m + 1, newActive)] } := by
              simp [newEpochs, ebidNew]
            dsimp only [sl']
            rw [hget]; exact ⟨by simp [hnewAct_le_4w], by simp⟩
          · obtain ⟨he, h1, h2⟩ := inv.cur_epoch_snaps a (hpost_sub a h)
            refine ⟨by simp [newEpochs]; omega, ?_⟩
            rw [List.getElem_append_left he]; exact ⟨h1, h2⟩
        all_epochs_valid := fun el hel => by
          dsimp only at hel ⊢
          simp only [newEpochs, List.mem_append, List.mem_singleton] at hel
          rcases hel with hold | rfl
          · obtain ⟨h1, h2, h3, h4, h5⟩ := inv.all_epochs_valid el hold
            exact ⟨h1, h2, h3, h4, fun p hp => ⟨Nat.le_succ_of_le (h5 p hp).1, (h5 p hp).2⟩⟩
          · refine ⟨hnewAct_sorted, by dsimp only; omega, by simp; omega, by simp, fun p hp => ?_⟩
            simp only [List.mem_singleton] at hp; subst hp
            exact ⟨le_rfl, hnewAct_sorted, fun x hx => hx⟩
        hist_nodup_e := nodup_assocPush inv.hist_nodup_e sl.sid (m + 1) ebidNew
        hist_nodup_p := inv.hist_nodup_p
        hist_steps_e := by
          dsimp only [eh]
          exact assocPush_valid (bound := st.nextSid) (m := m)
            (Q := fun e => e < newEpochs.length)
            (fun p hp => ⟨(inv.hist_steps_e p hp).1, (inv.hist_steps_e p hp).2.1,
              fun q hq => ⟨Nat.le_succ_of_le ((inv.hist_steps_e p hp).2.2 q hq).1,
                by have := ((inv.hist_steps_e p hp).2.2 q hq).2; simp [newEpochs]; omega⟩⟩)
            (fun q hq => by
              obtain ⟨e, he, _, hqe⟩ := mem_assocGet_imp hq
              exact ((inv.hist_steps_e e he).2.2 q hqe).1)
            (inv.sid_lt sl hsl_mem) (by simp [newEpochs, ebidNew])
        hist_steps_p := fun p hp =>
          ⟨(inv.hist_steps_p p hp).1, (inv.hist_steps_p p hp).2.1,
            fun q hq => ⟨Nat.le_succ_of_le ((inv.hist_steps_p p hp).2.2 q hq).1,
              ((inv.hist_steps_p p hp).2.2 q hq).2⟩⟩
        xFast_len := inv.xFast_len
        xFast_valid := fun ℓ hℓ =>
          ⟨(inv.xFast_valid ℓ hℓ).1, fun p hp =>
            ⟨((inv.xFast_valid ℓ hℓ).2 p hp).1, ((inv.xFast_valid ℓ hℓ).2 p hp).2.1,
              fun q hq => Nat.le_succ_of_le (((inv.xFast_valid ℓ hℓ).2 p hp).2.2 q hq)⟩⟩
        hist_replay := by
          dsimp only
          intro t ht
          rcases eq_or_lt_of_le ht with rfl | ht_lt
          · simp only [hstep_eq]
            obtain ⟨hrep_e, hrep_p, hrep_xf⟩ := inv.hist_replay m le_rfl
            refine ⟨?_, ?_, ?_⟩
            · intro a ha
              simp only [newLive, List.mem_append, List.mem_singleton] at ha
              rcases ha with (h | rfl) | h
              · have ha_mem := hpre_sub a h
                have hne : a.sid ≠ sl.sid :=
                  hsid_sp.2.2 a.sid (List.mem_map_of_mem h) sl.sid List.mem_cons_self
                obtain ⟨he_old, he_lt, hsn⟩ := hrep_e a ha_mem
                refine ⟨?_, ⟨by simp [newEpochs]; omega, ?_⟩⟩
                · simp only [eh, assocGet_assocPush, hne, ↓reduceIte]
                  rw [histLatest_assocGet_mono
                    (fun p hp q hq => ((inv.hist_steps_e p hp).2.2 q hq).1)]
                  exact he_old
                · rw [List.getElem_append_left he_lt,
                    histLatest_eq_of_all_le_mono (fun q hq =>
                      ((inv.all_epochs_valid _ (List.getElem_mem he_lt)).2.2.2.2 q hq).1)
                      (Nat.le_succ m)]
                  exact hsn
              · dsimp only [sl']
                refine ⟨?_, ⟨by simp [newEpochs, ebidNew], ?_⟩⟩
                · simp only [eh, assocGet_assocPush, ↓reduceIte]
                  exact histLatest_cons_of_le le_rfl
                · have hget : newEpochs[ebidNew]'(by simp [newEpochs, ebidNew]) =
                      { keys := newActive, snaps := [(m + 1, newActive)] } := by
                    simp [newEpochs, ebidNew]
                  rw [hget]; exact histLatest_cons_of_le le_rfl
              · have ha_mem := hpost_sub a h
                have hne : a.sid ≠ sl.sid := fun heq =>
                  hsid_cons.1 (heq ▸ List.mem_map_of_mem (f := LiveSlot.sid) h)
                obtain ⟨he_old, he_lt, hsn⟩ := hrep_e a ha_mem
                refine ⟨?_, ⟨by simp [newEpochs]; omega, ?_⟩⟩
                · simp only [eh, assocGet_assocPush, hne, ↓reduceIte]
                  rw [histLatest_assocGet_mono
                    (fun p hp q hq => ((inv.hist_steps_e p hp).2.2 q hq).1)]
                  exact he_old
                · rw [List.getElem_append_left he_lt,
                    histLatest_eq_of_all_le_mono (fun q hq =>
                      ((inv.all_epochs_valid _ (List.getElem_mem he_lt)).2.2.2.2 q hq).1)
                      (Nat.le_succ m)]
                  exact hsn
            · intro j hj
              rw [hget_sid j hj,
                histLatest_assocGet_mono (fun p hp q hq => ((inv.hist_steps_p p hp).2.2 q hq).1),
                hrep_p j (by change j < st.live.length; omega)]
              split_ifs with h0
              · rw [hget_sid (j - 1) (by omega)]
              · rfl
            · intro ℓ hℓ pref
              rw [histLatest_assocGet_mono
                (fun p hp q hq => ((inv.xFast_valid ℓ hℓ).2 p hp).2.2 q hq),
                hrep_xf ℓ hℓ pref, hxf_same ℓ pref]
          · have ht_le : t ≤ m := by omega
            obtain ⟨hrep_e, hrep_p, hrep_xf⟩ := inv.hist_replay t ht_le
            refine ⟨fun a ha => ?_, hrep_p, hrep_xf⟩
            obtain ⟨he_old, he_lt, hsn⟩ := hrep_e a ha
            refine ⟨?_, ⟨by simp [newEpochs]; omega, ?_⟩⟩
            · rw [assocPush_histLatest_le ht_le]; exact he_old
            · rw [List.getElem_append_left he_lt]; exact hsn
        pot_struct := by
          dsimp only
          have hsum_new : (newLive.map LiveSlot.totalUpd).sum =
              (st.live.map LiveSlot.totalUpd).sum + 1 := by
            have h1 : (newLive.map LiveSlot.totalUpd).sum =
                (pre.map LiveSlot.totalUpd).sum + (sl.totalUpd + 1) +
                  (post.map LiveSlot.totalUpd).sum := by
              simp only [newLive, sl', newTotal, List.map_append, List.map_singleton,
                List.sum_append, List.sum_singleton]
            omega
          have := inv.pot_struct; omega
        pot_refresh := by
          dsimp only
          have hsum_new : (newLive.map LiveSlot.epochUpd).sum =
              (pre.map LiveSlot.epochUpd).sum + (post.map LiveSlot.epochUpd).sum := by
            simp [newLive, sl', List.map_append, List.sum_append]
          have hpot := inv.pot_refresh
          have hepoch : w ≤ sl.epochUpd + 1 := hrefresh
          linarith
        nextSid_le := inv.nextSid_le
        epochs_le := by dsimp only; simp [newEpochs]; have := inv.epochs_le; omega
        epochHist_tot := by
          dsimp only; rw [assocTotalLen_assocPush]; have := inv.epochHist_tot; omega
        prevHist_tot := inv.prevHist_tot
        xFast_tot := inv.xFast_tot }
  -- Branch 4: Normal update within current epoch (`newEpochUpd < w`)
  · have hnewEpochUpd_lt : newEpochUpd < w := by omega
    set sl' : LiveSlot :=
      { sl with epochUpd := newEpochUpd, active := newActive, totalUpd := newTotal }
    set newLive := pre ++ [sl'] ++ post
    set newEpochs := updateEpochLog st.epochs sl.ebid (m + 1) k newActive
    have hstep_eq : runSweepPrefix w events (m + 1) =
        { step := m + 1, live := newLive, nextSid := st.nextSid, epochs := newEpochs,
          epochHist := st.epochHist, prevHist := st.prevHist, xFastLogs := st.xFastLogs,
          numStruct := st.numStruct, numRefresh := st.numRefresh } := by
      rw [hrun_succ, stepSweep_inplace hget_ev hsplit hdrop hrefresh, inv.step_eq]; rfl
    rw [hstep_eq]
    have hnewLive_len : newLive.length = st.live.length := by
      simp [newLive, hpre_len, hpost_len]; omega
    have hnewLive_get_pre : ∀ (j : ℕ) (hj : j < idx),
        newLive[j]'(by omega) = st.live[j]'(by omega) := fun j hj => by
      simp only [newLive, List.append_assoc]
      rw [List.getElem_append_left (by omega), hpre_get j (by omega)]
    have hnewLive_get_mid : newLive[idx]'(by omega) = sl' := by
      simp only [newLive, List.append_assoc]
      rw [List.getElem_append_right (by omega)]; simp [hpre_len]
    have hnewLive_get_post : ∀ (j : ℕ) (hj : j < post.length),
        newLive[idx + 1 + j]'(by omega) = st.live[idx + 1 + j]'(by omega) := fun j hj => by
      simp only [newLive]
      rw [List.getElem_append_right (by simp [hpre_len])]
      have heq : idx + 1 + j - (pre ++ [sl']).length = j := by simp [hpre_len]
      simp only [heq, hpost_get j hj]
    have hsep_map_eq : newLive.map LiveSlot.sep = st.live.map LiveSlot.sep := by
      conv_rhs => rw [hlive_split]
      simp [newLive, sl']
    have hsid_map_eq : newLive.map LiveSlot.sid = st.live.map LiveSlot.sid := by
      conv_rhs => rw [hlive_split]
      simp [newLive, sl']
    have hebid_map_eq : newLive.map LiveSlot.ebid = st.live.map LiveSlot.ebid := by
      conv_rhs => rw [hlive_split]
      simp [newLive, sl']
    have hget_sep : ∀ (j : ℕ) (hj : j < newLive.length),
        (newLive[j]'hj).sep = (st.live[j]'(by omega)).sep := fun j hj => by
      have := congrArg (fun l => l[j]?) hsep_map_eq
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have hget_sid : ∀ (j : ℕ) (hj : j < newLive.length),
        (newLive[j]'hj).sid = (st.live[j]'(by omega)).sid := fun j hj => by
      have := congrArg (fun l => l[j]?) hsid_map_eq
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have hxf_same : ∀ ℓ pref,
        xFastSummaryAt w ℓ pref newLive = xFastSummaryAt w ℓ pref st.live := by
      intro ℓ pref
      refine xFastSummaryAt_eq_of_filter_map_eq ?_
      conv_rhs => rw [hlive_split]
      simp only [newLive, sl', List.filter_append, List.filter_cons, List.filter_nil,
        List.map_append]
      cases decide (sl.sep / 2 ^ (w - ℓ) = pref) <;> simp
    have hnewEpochs_len : newEpochs.length = st.epochs.length :=
      length_updateEpochLog st.epochs sl.ebid (m + 1) k newActive
    have hsl_ebid_lt : sl.ebid < st.epochs.length := inv.ebid_lt sl hsl_mem
    set oldEl := st.epochs[sl.ebid]'hsl_ebid_lt
    have hnewEpochs_eq : newEpochs[sl.ebid]'(by omega) =
        { keys := sortedInsert k oldEl.keys, snaps := (m + 1, newActive) :: oldEl.snaps } :=
      getElem_updateEpochLog_self hsl_ebid_lt
    have hnewEpochs_ne : ∀ (j : ℕ) (hj : j < st.epochs.length), j ≠ sl.ebid →
        newEpochs[j]'(by omega) = st.epochs[j]'hj := fun j hj hne =>
      getElem_updateEpochLog_ne hj hne
    obtain ⟨_, hold_keys_le, hold_snaps_eq⟩ := inv.cur_epoch_snaps sl hsl_mem
    change oldEl.keys.length ≤ 4 * w + sl.epochUpd at hold_keys_le
    change oldEl.snaps.length = sl.epochUpd + 1 at hold_snaps_eq
    obtain ⟨hold_k_pw, _, _, hold_sn_pw, hold_sn_all⟩ :=
      inv.all_epochs_valid oldEl (List.getElem_mem hsl_ebid_lt)
    have hsl_act_sub : ∀ x ∈ sl.active, x ∈ oldEl.keys := by
      obtain ⟨_, he_lt, hsn⟩ := (inv.hist_replay m le_rfl).1 sl hsl_mem
      obtain ⟨s0, hs0⟩ := histLatest_mem hsn
      exact (hold_sn_all (s0, sl.active) hs0).2.2
    refine
      { step_eq := rfl
        live_ne := by intro h; simp [newLive] at h
        head_sep := fun h0 => by rw [hget_sep 0 h0]; exact inv.head_sep (by omega)
        sep_strict := hsep_map_eq ▸ inv.sep_strict
        sep_bound := fun a ha => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.sep_bound a (hpre_sub a h)
          · exact inv.sep_bound sl hsl_mem
          · exact inv.sep_bound a (hpost_sub a h)
        sid_lt := fun a ha => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.sid_lt a (hpre_sub a h)
          · exact inv.sid_lt sl hsl_mem
          · exact inv.sid_lt a (hpost_sub a h)
        sid_nodup := hsid_map_eq ▸ inv.sid_nodup
        ebid_lt := fun a ha => by
          dsimp only at ha ⊢
          rw [hnewEpochs_len]
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.ebid_lt a (hpre_sub a h)
          · exact hsl_ebid_lt
          · exact inv.ebid_lt a (hpost_sub a h)
        ebid_nodup := hebid_map_eq ▸ inv.ebid_nodup
        nonhead_nonempty := fun a ha hpos => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.nonhead_nonempty a (hpre_sub a h) hpos
          · exact hnonhead_ne hpos
          · exact inv.nonhead_nonempty a (hpost_sub a h) hpos
        active_sorted := fun a ha => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.active_sorted a (hpre_sub a h)
          · exact hnewAct_sorted
          · exact inv.active_sorted a (hpost_sub a h)
        active_le_4w := fun a ha => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.active_le_4w a (hpre_sub a h)
          · exact hnewAct_le_4w
          · exact inv.active_le_4w a (hpost_sub a h)
        epochUpd_lt := fun a ha => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.epochUpd_lt a (hpre_sub a h)
          · exact hnewEpochUpd_lt
          · exact inv.epochUpd_lt a (hpost_sub a h)
        initSize_le := fun a ha => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.initSize_le a (hpre_sub a h)
          · exact inv.initSize_le sl hsl_mem
          · exact inv.initSize_le a (hpost_sub a h)
        nonhead_initSize := fun a ha hpos => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.nonhead_initSize a (hpre_sub a h) hpos
          · exact inv.nonhead_initSize sl hsl_mem hpos
          · exact inv.nonhead_initSize a (hpost_sub a h) hpos
        drift_up := fun a ha => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.drift_up a (hpre_sub a h)
          · exact hnewAct_up
          · exact inv.drift_up a (hpost_sub a h)
        drift_down := fun a ha => by
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · exact inv.drift_down a (hpre_sub a h)
          · exact hnewAct_down
          · exact inv.drift_down a (hpost_sub a h)
        partition_flatten := by
          simp only [newLive, List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_singleton, sl']
          exact hflat_new
        partition_bounds := by
          dsimp only
          intro j hj x hx
          have hiv : InSlotInterval st.live j x := by
            by_cases hj1 : j < idx
            · rw [hnewLive_get_pre j hj1] at hx; exact inv.partition_bounds j (by omega) x hx
            · by_cases hj2 : j = idx
              · subst hj2; rw [hnewLive_get_mid] at hx; exact hnewAct_iv x hx
              · set j' := j - (idx + 1)
                have hj_eq : j = idx + 1 + j' := by omega
                have hgetj : newLive[j]'hj = st.live[idx + 1 + j']'(by omega) := by
                  simpa [← hj_eq] using hnewLive_get_post j' (by omega)
                rw [hgetj] at hx
                simpa [← hj_eq] using inv.partition_bounds (idx + 1 + j') (by omega) x hx
          refine ⟨hj, ?_, fun hj1 => ?_⟩
          · rw [hget_sep j hj]; exact hiv.2.1
          · rw [hget_sep (j + 1) hj1]; exact hiv.2.2 (by omega)
        cur_epoch_snaps := fun a ha => by
          dsimp only at ha ⊢
          simp only [newLive, List.mem_append, List.mem_singleton] at ha
          rcases ha with (h | rfl) | h
          · obtain ⟨he, h1, h2⟩ := inv.cur_epoch_snaps a (hpre_sub a h)
            have hne : a.ebid ≠ sl.ebid :=
              hebid_sp.2.2 a.ebid (List.mem_map_of_mem h) sl.ebid List.mem_cons_self
            refine ⟨by omega, ?_⟩
            rw [hnewEpochs_ne a.ebid he hne]; exact ⟨h1, h2⟩
          · refine ⟨by dsimp only [sl']; omega, ?_⟩
            dsimp only [sl']
            rw [hnewEpochs_eq]
            have hlen_ins := length_sortedInsert_le k oldEl.keys
            dsimp only [newEpochUpd]
            simp only [List.length_cons]
            exact ⟨by omega, by omega⟩
          · obtain ⟨he, h1, h2⟩ := inv.cur_epoch_snaps a (hpost_sub a h)
            have hne : a.ebid ≠ sl.ebid := fun heq =>
              hebid_cons.1 (heq ▸ List.mem_map_of_mem (f := LiveSlot.ebid) h)
            refine ⟨by omega, ?_⟩
            rw [hnewEpochs_ne a.ebid he hne]; exact ⟨h1, h2⟩
        all_epochs_valid := fun el hel => by
          dsimp only at hel ⊢
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hel
          have hj' : j < st.epochs.length := by omega
          by_cases hjeq : j = sl.ebid
          · subst hjeq
            rw [hnewEpochs_eq]
            have hlen_ins := length_sortedInsert_le k oldEl.keys
            refine ⟨pairwise_sortedInsert hold_k_pw k, by dsimp only; omega,
              by simp; omega, ?_, ?_⟩
            · rw [List.map_cons, List.pairwise_cons]
              refine ⟨fun s hs => ?_, hold_sn_pw⟩
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
              have := (hold_sn_all q hq).1; omega
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hrest
              · refine ⟨le_rfl, hnewAct_sorted, fun x hx => ?_⟩
                rw [mem_sortedInsert_iff]
                rcases hnewAct_sub x hx with rfl | hmem
                · exact Or.inl rfl
                · exact Or.inr (hsl_act_sub x hmem)
              · obtain ⟨h1, h2, h3⟩ := hold_sn_all p hrest
                exact ⟨Nat.le_succ_of_le h1, h2, fun x hx =>
                  (mem_sortedInsert_iff k x oldEl.keys).mpr (Or.inr (h3 x hx))⟩
          · rw [hnewEpochs_ne j hj' hjeq]
            obtain ⟨h1, h2, h3, h4, h5⟩ := inv.all_epochs_valid _ (List.getElem_mem hj')
            exact ⟨h1, h2, h3, h4, fun p hp => ⟨Nat.le_succ_of_le (h5 p hp).1, (h5 p hp).2⟩⟩
        hist_nodup_e := inv.hist_nodup_e
        hist_nodup_p := inv.hist_nodup_p
        hist_steps_e := fun p hp =>
          ⟨(inv.hist_steps_e p hp).1, (inv.hist_steps_e p hp).2.1,
            fun q hq => ⟨Nat.le_succ_of_le ((inv.hist_steps_e p hp).2.2 q hq).1,
              by dsimp only; rw [hnewEpochs_len]; exact ((inv.hist_steps_e p hp).2.2 q hq).2⟩⟩
        hist_steps_p := fun p hp =>
          ⟨(inv.hist_steps_p p hp).1, (inv.hist_steps_p p hp).2.1,
            fun q hq => ⟨Nat.le_succ_of_le ((inv.hist_steps_p p hp).2.2 q hq).1,
              ((inv.hist_steps_p p hp).2.2 q hq).2⟩⟩
        xFast_len := inv.xFast_len
        xFast_valid := fun ℓ hℓ =>
          ⟨(inv.xFast_valid ℓ hℓ).1, fun p hp =>
            ⟨((inv.xFast_valid ℓ hℓ).2 p hp).1, ((inv.xFast_valid ℓ hℓ).2 p hp).2.1,
              fun q hq => Nat.le_succ_of_le (((inv.xFast_valid ℓ hℓ).2 p hp).2.2 q hq)⟩⟩
        hist_replay := by
          dsimp only
          intro t ht
          rcases eq_or_lt_of_le ht with rfl | ht_lt
          · simp only [hstep_eq]
            obtain ⟨hrep_e, hrep_p, hrep_xf⟩ := inv.hist_replay m le_rfl
            refine ⟨?_, ?_, ?_⟩
            · intro a ha
              simp only [newLive, List.mem_append, List.mem_singleton] at ha
              rcases ha with (h | rfl) | h
              · have ha_mem := hpre_sub a h
                have hne : a.ebid ≠ sl.ebid :=
                  hebid_sp.2.2 a.ebid (List.mem_map_of_mem h) sl.ebid List.mem_cons_self
                obtain ⟨he_old, he_lt, hsn⟩ := hrep_e a ha_mem
                refine ⟨?_, ⟨by omega, ?_⟩⟩
                · rw [histLatest_assocGet_mono
                    (fun p hp q hq => ((inv.hist_steps_e p hp).2.2 q hq).1)]
                  exact he_old
                · rw [hnewEpochs_ne a.ebid he_lt hne,
                    histLatest_eq_of_all_le_mono (fun q hq =>
                      ((inv.all_epochs_valid _ (List.getElem_mem he_lt)).2.2.2.2 q hq).1)
                      (Nat.le_succ m)]
                  exact hsn
              · obtain ⟨he_old, _, _⟩ := hrep_e sl hsl_mem
                dsimp only [sl']
                refine ⟨?_, ⟨by omega, ?_⟩⟩
                · rw [histLatest_assocGet_mono
                      (fun p hp q hq => ((inv.hist_steps_e p hp).2.2 q hq).1)]
                  exact he_old
                · rw [hnewEpochs_eq]
                  exact histLatest_cons_of_le le_rfl
              · have ha_mem := hpost_sub a h
                have hne : a.ebid ≠ sl.ebid := fun heq =>
                  hebid_cons.1 (heq ▸ List.mem_map_of_mem (f := LiveSlot.ebid) h)
                obtain ⟨he_old, he_lt, hsn⟩ := hrep_e a ha_mem
                refine ⟨?_, ⟨by omega, ?_⟩⟩
                · rw [histLatest_assocGet_mono
                    (fun p hp q hq => ((inv.hist_steps_e p hp).2.2 q hq).1)]
                  exact he_old
                · rw [hnewEpochs_ne a.ebid he_lt hne,
                    histLatest_eq_of_all_le_mono (fun q hq =>
                      ((inv.all_epochs_valid _ (List.getElem_mem he_lt)).2.2.2.2 q hq).1)
                      (Nat.le_succ m)]
                  exact hsn
            · intro j hj
              rw [hget_sid j hj,
                histLatest_assocGet_mono (fun p hp q hq => ((inv.hist_steps_p p hp).2.2 q hq).1),
                hrep_p j (by change j < st.live.length; omega)]
              split_ifs with h0
              · rw [hget_sid (j - 1) (by omega)]
              · rfl
            · intro ℓ hℓ pref
              rw [histLatest_assocGet_mono
                (fun p hp q hq => ((inv.xFast_valid ℓ hℓ).2 p hp).2.2 q hq),
                hrep_xf ℓ hℓ pref, hxf_same ℓ pref]
          · have ht_le : t ≤ m := by omega
            obtain ⟨hrep_e, hrep_p, hrep_xf⟩ := inv.hist_replay t ht_le
            refine ⟨fun a ha => ?_, hrep_p, hrep_xf⟩
            obtain ⟨he_old, he_lt, hsn⟩ := hrep_e a ha
            refine ⟨he_old, ⟨by omega, ?_⟩⟩
            by_cases hjeq : a.ebid = sl.ebid
            · have hget_a : newEpochs[a.ebid]'(by omega) =
                  { keys := sortedInsert k oldEl.keys,
                    snaps := (m + 1, newActive) :: oldEl.snaps } := by
                simpa [← hjeq] using hnewEpochs_eq
              rw [hget_a, histLatest_cons_of_gt (by omega)]
              simpa [oldEl, hjeq] using hsn
            · rw [hnewEpochs_ne a.ebid he_lt hjeq]; exact hsn
        pot_struct := by
          dsimp only
          have hsum_new : (newLive.map LiveSlot.totalUpd).sum =
              (st.live.map LiveSlot.totalUpd).sum + 1 := by
            have h1 : (newLive.map LiveSlot.totalUpd).sum =
                (pre.map LiveSlot.totalUpd).sum + (sl.totalUpd + 1) +
                  (post.map LiveSlot.totalUpd).sum := by
              simp only [newLive, sl', newTotal, List.map_append, List.map_singleton,
                List.sum_append, List.sum_singleton]
            omega
          have := inv.pot_struct; omega
        pot_refresh := by
          dsimp only
          have hsum_new : (newLive.map LiveSlot.epochUpd).sum =
              (st.live.map LiveSlot.epochUpd).sum + 1 := by
            have h1 : (newLive.map LiveSlot.epochUpd).sum =
                (pre.map LiveSlot.epochUpd).sum + (sl.epochUpd + 1) +
                  (post.map LiveSlot.epochUpd).sum := by
              simp only [newLive, sl', newEpochUpd, List.map_append, List.map_singleton,
                List.sum_append, List.sum_singleton]
            omega
          have := inv.pot_refresh; omega
        nextSid_le := inv.nextSid_le
        epochs_le := by dsimp only; rw [hnewEpochs_len]; exact inv.epochs_le
        epochHist_tot := inv.epochHist_tot
        prevHist_tot := inv.prevHist_tot
        xFast_tot := inv.xFast_tot }

/-- Master invariant theorem for all prefixes `m ≤ events.length` of `runSweepPrefix`. -/
theorem runSweepPrefix_inv {P : Type} {w : ℕ} (hw : 4 ≤ w) {events : List (SweepEvent P)}
    (hvalid : ValidEvents w events) :
    ∀ m ≤ events.length, SweepInv w events m (runSweepPrefix w events m) := by
  intro m hm
  induction m with
  | zero => exact initState_inv hw events
  | succ m ih => exact stepSweep_inv hw hvalid (by omega) (ih (by omega))

/-- Full sweep invariant for `runSweep w events`. -/
theorem runSweep_inv {P : Type} {w : ℕ} (hw : 4 ≤ w) {events : List (SweepEvent P)}
    (hvalid : ValidEvents w events) :
    SweepInv w events events.length (runSweep w events) :=
  runSweepPrefix_inv hw hvalid events.length le_rfl

end BucketSweep

end Papers.arxiv_2410_00209
