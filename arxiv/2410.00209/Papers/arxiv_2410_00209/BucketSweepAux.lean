module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Closed Repeats",
   arXiv:2410.00209, https://arxiv.org/abs/2410.00209. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00209.BucketSweep

import Mathlib.Tactic.Linarith

/-!
# Offline Zero-Merge Bucket Sweep: Auxiliary Lemmas, Base Case, and Split Branch

This internal module provides the shared helper lemmas, the base case `initState_inv`, and the
split branch `stepSweep_split_inv` for `Papers.arxiv_2410_00209.BucketSweepProof`.
-/

public section

namespace Papers.arxiv_2410_00209

namespace BucketSweep

/-! ## General Helper Lemmas -/

theorem mem_activeKeysAt_lt {P : Type} {w : ℕ} {events : List (SweepEvent P)}
    (hbd : ∀ e ∈ events, e.key < 2 ^ w) :
    ∀ m x, x ∈ activeKeysAt events m → x < 2 ^ w := by
  intro m
  induction m with
  | zero => intro x hx; simp [activeKeysAt_zero] at hx
  | succ m ih =>
    intro x hx
    by_cases hm : m < events.length
    · rw [activeKeysAt_succ hm] at hx
      have hev : events[m]'hm ∈ events := List.getElem_mem hm
      cases hget : events[m]'hm with
      | insert t k p =>
        rw [hget, mem_sortedInsert_iff] at hx
        rcases hx with rfl | hprev
        · simpa [hget] using hbd _ hev
        · exact ih x hprev
      | delete t k =>
        rw [hget, mem_sortedErase_iff (pairwise_activeKeysAt events m)] at hx
        exact ih x hx.1
    · rw [activeKeysAt_succ_of_ge (by omega)] at hx
      exact ih x hx

theorem findSlotIdx_spec {live : List LiveSlot}
    (hne : live ≠ []) (h0 : ∀ h : 0 < live.length, (live[0]'h).sep = 0) (k : ℕ) :
    let idx := findSlotIdx live k
    idx < live.length ∧ InSlotInterval live idx k := by
  have hpos : 0 < live.length := List.length_pos_of_ne_nil hne
  set idxs := (List.range live.length).filter fun i =>
    match live[i]? with
    | some sl => decide (sl.sep ≤ k)
    | none => false
  have h0_mem : 0 ∈ idxs := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hpos, ?_⟩
    rw [List.getElem?_eq_getElem hpos]
    dsimp only
    rw [h0 hpos]
    simp
  have hid_ne : idxs ≠ [] := List.ne_nil_of_mem h0_mem
  have hid_pw : idxs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hlast_eq : idxs.getLastD 0 = idxs.getLast hid_ne := by
    have hgen : ∀ (l : List ℕ) (hl : l ≠ []), l.getLastD 0 = l.getLast hl := by
      intro l
      induction l with
      | nil => intro hl; exact absurd rfl hl
      | cons a rest ih =>
        intro _
        cases rest with
        | nil => rfl
        | cons b tl => simpa using ih (List.cons_ne_nil b tl)
    exact hgen idxs hid_ne
  set idx := idxs.getLastD 0
  have hidx_mem : idx ∈ idxs := hlast_eq ▸ List.getLast_mem hid_ne
  obtain ⟨hidx_rng, hidx_dec⟩ := List.mem_filter.mp hidx_mem
  have hidx_lt : idx < live.length := List.mem_range.mp hidx_rng
  rw [List.getElem?_eq_getElem hidx_lt] at hidx_dec
  have hsep_le : (live[idx]'hidx_lt).sep ≤ k := by simpa using hidx_dec
  refine ⟨hidx_lt, hidx_lt, hsep_le, fun hi1 => ?_⟩
  by_contra hge
  have hi1' : idx + 1 < live.length := hi1
  have hnext_mem : idx + 1 ∈ idxs := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hi1', ?_⟩
    rw [List.getElem?_eq_getElem hi1']
    dsimp only
    exact decide_eq_true (Nat.le_of_not_lt hge)
  obtain ⟨pos, hpos_id, hget_pos⟩ := List.getElem_of_mem hnext_mem
  have hidx_get : idx = idxs[idxs.length - 1]'(by
      cases hid : idxs with | nil => exact absurd hid hid_ne | cons _ _ => simp) := by
    rw [hlast_eq, List.getLast_eq_getElem]
  have hle : idx + 1 ≤ idx := by
    rw [← hget_pos, hidx_get]
    rcases eq_or_lt_of_le (show pos ≤ idxs.length - 1 by omega) with heq | hlt
    · simp [heq]
    · exact le_of_lt (List.pairwise_iff_getElem.mp hid_pw pos (idxs.length - 1) hpos_id
        (by omega) hlt)
  omega

theorem list_split_at {α : Type} (l : List α) {idx : ℕ} (hidx : idx < l.length) :
    l = l.take idx ++ [l[idx]'hidx] ++ l.drop (idx + 1) := by
  have h1 : l.take idx ++ l.drop idx = l := List.take_append_drop idx l
  have h2 : l.drop idx = l[idx]'hidx :: l.drop (idx + 1) := List.drop_eq_getElem_cons hidx
  conv_lhs => rw [← h1]
  rw [h2, List.append_assoc, List.singleton_append]

theorem sep_lt_of_lt {live : List LiveSlot}
    (hstrict : (live.map LiveSlot.sep).Pairwise (· < ·))
    {i j : ℕ} (hi : i < live.length) (hj : j < live.length) (hij : i < j) :
    (live[i]'hi).sep < (live[j]'hj).sep := by
  have h := List.pairwise_iff_getElem.mp hstrict i j (by simpa using hi) (by simpa using hj) hij
  simpa [List.getElem_map] using h

theorem sep_le_of_le {live : List LiveSlot}
    (hstrict : (live.map LiveSlot.sep).Pairwise (· < ·))
    {i j : ℕ} (hi : i < live.length) (hj : j < live.length) (hij : i ≤ j) :
    (live[i]'hi).sep ≤ (live[j]'hj).sep := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (sep_lt_of_lt hstrict hi hj hlt)

theorem assocGet_pairwise {α : Type} {l : List (ℕ × List (ℕ × α))}
    (hpw : ∀ p ∈ l, (p.2.map Prod.fst).Pairwise (· > ·)) (k : ℕ) :
    ((assocGet k l).map Prod.fst).Pairwise (· > ·) := by
  induction l with
  | nil => simp
  | cons hd rest ih =>
    rcases hd with ⟨a, h⟩
    rw [assocGet_cons]
    split_ifs
    · exact hpw (a, h) List.mem_cons_self
    · exact ih fun p hp => hpw p (List.mem_cons_of_mem _ hp)

theorem assocPush_valid {α : Type} {l : List (ℕ × List (ℕ × α))} {bound m k : ℕ}
    {v : α} {Q : α → Prop}
    (hprev : ∀ p ∈ l, p.1 < bound ∧ (p.2.map Prod.fst).Pairwise (· > ·) ∧
      ∀ q ∈ p.2, q.1 ≤ m + 1 ∧ Q q.2)
    (hkey_le : ∀ q ∈ assocGet k l, q.1 ≤ m)
    (hk : k < bound) (hv : Q v) :
    ∀ p ∈ assocPush k (m + 1) v l,
      p.1 < bound ∧ (p.2.map Prod.fst).Pairwise (· > ·) ∧
        ∀ q ∈ p.2, q.1 ≤ m + 1 ∧ Q q.2 := by
  intro p hp
  rcases mem_assocPush_cases hp with ⟨hp1, hp2⟩ | hmem
  · rw [hp1, hp2]
    refine ⟨hk, ?_, ?_⟩
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun s hs => ?_, assocGet_pairwise (fun e he => (hprev e he).2.1) k⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
      have := hkey_le q hq; omega
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hrest
      · exact ⟨le_rfl, hv⟩
      · obtain ⟨e, he, _, hqe⟩ := mem_assocGet_imp hrest
        exact (hprev e he).2.2 q hqe
  · exact hprev p hmem

theorem assocPush_histLatest_le {α : Type} {l : List (ℕ × List (ℕ × α))} {k k' m t : ℕ}
    {v : α} (ht : t ≤ m) :
    histLatest (assocGet k' (assocPush k (m + 1) v l)) t = histLatest (assocGet k' l) t := by
  rw [assocGet_assocPush]
  split_ifs with h
  · subst h; exact histLatest_cons_of_gt (by omega)
  · rfl

theorem histLatest_assocGet_mono {α : Type} {l : List (ℕ × List (ℕ × α))} {m : ℕ}
    (hall : ∀ p ∈ l, ∀ q ∈ p.2, q.1 ≤ m) (k : ℕ) :
    histLatest (assocGet k l) (m + 1) = histLatest (assocGet k l) m := by
  refine histLatest_eq_of_all_le_mono (fun q hq => ?_) (Nat.le_succ m)
  obtain ⟨e, he, _, hqe⟩ := mem_assocGet_imp hq
  exact hall e he q hqe

/-! ## Base Case (`m = 0`) -/

theorem initState_inv {P : Type} {w : ℕ} (hw : 4 ≤ w) (events : List (SweepEvent P)) :
    SweepInv w events 0 (initState w) where
  step_eq := rfl
  live_ne := by simp
  head_sep := fun _ => rfl
  sep_strict := by simp
  sep_bound := by
    intro sl hsl
    simp only [initState_live, List.mem_singleton] at hsl
    subst hsl
    exact Nat.pow_pos (by omega)
  sid_lt := by
    intro sl hsl; simp only [initState_live, List.mem_singleton] at hsl; subst hsl; simp
  sid_nodup := by simp
  ebid_lt := by
    intro sl hsl; simp only [initState_live, List.mem_singleton] at hsl; subst hsl; simp
  ebid_nodup := by simp
  nonhead_nonempty := by
    intro sl hsl hpos
    simp only [initState_live, List.mem_singleton] at hsl; subst hsl; simp at hpos
  active_sorted := by
    intro sl hsl; simp only [initState_live, List.mem_singleton] at hsl; subst hsl; simp
  active_le_4w := by
    intro sl hsl; simp only [initState_live, List.mem_singleton] at hsl; subst hsl; simp
  epochUpd_lt := by
    intro sl hsl
    simp only [initState_live, List.mem_singleton] at hsl; subst hsl; dsimp only; omega
  initSize_le := by
    intro sl hsl
    simp only [initState_live, List.mem_singleton] at hsl; subst hsl; dsimp only; omega
  nonhead_initSize := by
    intro sl hsl hpos
    simp only [initState_live, List.mem_singleton] at hsl; subst hsl; simp at hpos
  drift_up := by
    intro sl hsl; simp only [initState_live, List.mem_singleton] at hsl; subst hsl; simp
  drift_down := by
    intro sl hsl; simp only [initState_live, List.mem_singleton] at hsl; subst hsl; simp
  partition_flatten := rfl
  partition_bounds := by
    intro i hi x hx
    simp only [initState_live, List.length_singleton] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp at hx
  cur_epoch_snaps := by
    intro sl hsl
    simp only [initState_live, List.mem_singleton] at hsl
    subst hsl
    exact ⟨by simp, by simp, by simp⟩
  all_epochs_valid := by
    intro el hel
    simp only [initState_epochs, List.mem_singleton] at hel
    subst hel
    refine ⟨by simp, by simp, by simp; omega, by simp, ?_⟩
    intro p hp; simp only [List.mem_singleton] at hp; subst hp; simp
  hist_nodup_e := by simp
  hist_nodup_p := by simp
  hist_steps_e := by
    intro p hp; simp only [initState_epochHist, List.mem_singleton] at hp; subst hp
    exact ⟨by simp, by simp, fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq; simp⟩
  hist_steps_p := by
    intro p hp; simp only [initState_prevHist, List.mem_singleton] at hp; subst hp
    exact ⟨by simp, by simp, fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq; exact ⟨le_rfl, fun _ h => by cases h⟩⟩
  xFast_len := by simp
  xFast_valid := by
    intro ℓ hℓ
    simp only [initState_xFastLogs, List.getElem_map]
    refine ⟨by simp, fun p hp => ?_⟩
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨Nat.pow_pos (by omega), by simp, fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq; exact le_rfl⟩
  hist_replay := by
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    refine ⟨?_, ?_, ?_⟩
    · intro sl hsl
      simp only [runSweepPrefix_zero, initState_live, List.mem_singleton] at hsl
      subst hsl
      exact ⟨by simp [histLatest_cons_of_le le_rfl],
        ⟨by simp, by simp [histLatest_cons_of_le le_rfl]⟩⟩
    · intro i hi
      simp only [runSweepPrefix_zero, initState_live, List.length_singleton] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp [histLatest_cons_of_le le_rfl]
    · intro ℓ hℓ pref
      simp only [runSweepPrefix_zero, initState_xFastLogs, initState_live, List.getElem_map,
        assocGet_cons, assocGet_nil, xFastSummaryAt_singleton, Nat.zero_div]
      by_cases h0 : 0 = pref
      · subst h0
        simp [histLatest_cons_of_le le_rfl]
      · simp [h0]
  pot_struct := by simp
  pot_refresh := by simp
  nextSid_le := by simp
  epochs_le := by simp
  epochHist_tot := by simp
  prevHist_tot := by simp
  xFast_tot := by
    intro ℓ hℓ
    simp

/-! ## Branch 1: Split (`4 * w < newActive.length`) -/

theorem stepSweep_split_inv {P : Type} {w m : ℕ} {events : List (SweepEvent P)}
    (hw : 4 ≤ w) (hvalid : ValidEvents w events) (hm : m < events.length)
    (inv : SweepInv w events m (runSweepPrefix w events m))
    (hsplit :
      let st := runSweepPrefix w events m
      let ev := events[m]'hm
      let idx := findSlotIdx st.live ev.key
      let sl := st.live[idx]'(findSlotIdx_spec inv.live_ne inv.head_sep ev.key).1
      let newActive := match ev with
        | .insert _ k' _ => sortedInsert k' sl.active
        | .delete _ k' => sortedErase k' sl.active
      4 * w < newActive.length) :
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
  have hsplit' : 4 * w < newActive.length := hsplit
  set newTotal := sl.totalUpd + 1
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
  have hnewAct_up : newActive.length ≤ sl.initSize + newTotal := by
    have := inv.drift_up sl hsl_mem; omega
  have hlen_eq : newActive.length = 4 * w + 1 := by
    have := inv.active_le_4w sl hsl_mem; omega
  have htotal_ge : 2 * w ≤ newTotal := by have := inv.initSize_le sl hsl_mem; omega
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
  have hnewAct_lt_2w : ∀ x ∈ newActive, x < 2 ^ w := fun x hx => by
    apply mem_activeKeysAt_lt hvalid.1 (m + 1) x
    rw [← hflat_new]; simp [hx]
  have hsid_split_nd : (pre.map LiveSlot.sid ++ sl.sid :: post.map LiveSlot.sid).Nodup := by
    have h := inv.sid_nodup; conv at h => rw [hlive_split]
    simpa [List.map_append] using h
  have hebid_split_nd : (pre.map LiveSlot.ebid ++ sl.ebid :: post.map LiveSlot.ebid).Nodup := by
    have h := inv.ebid_nodup; conv at h => rw [hlive_split]
    simpa [List.map_append] using h
  have hsep_split_pw :
      (pre.map LiveSlot.sep ++ sl.sep :: post.map LiveSlot.sep).Pairwise (· < ·) := by
    have h := inv.sep_strict; conv at h => rw [hlive_split]
    simpa [List.map_append] using h
  set leftAct := newActive.take (2 * w)
  set rightAct := newActive.drop (2 * w)
  set sepR := rightAct.headD 0
  set sidR := st.nextSid
  set ebidL := st.epochs.length
  set ebidR := st.epochs.length + 1
  set slL : LiveSlot :=
    { sid := sl.sid, sep := sl.sep, initSize := leftAct.length,
      totalUpd := 0, epochUpd := 0, ebid := ebidL, active := leftAct }
  set slR : LiveSlot :=
    { sid := sidR, sep := sepR, initSize := rightAct.length,
      totalUpd := 0, epochUpd := 0, ebid := ebidR, active := rightAct }
  set newLive := pre ++ [slL, slR] ++ post
  set newEpochs := st.epochs ++
    [{ keys := leftAct, snaps := [(m + 1, leftAct)] },
     { keys := rightAct, snaps := [(m + 1, rightAct)] }]
  set eh1 := assocPush sl.sid (m + 1) ebidL st.epochHist
  set eh2 := assocPush sidR (m + 1) ebidR eh1
  set ph1 := assocPush sidR (m + 1) (some sl.sid) st.prevHist
  set ph2 :=
    match post.head? with
    | some slNext => assocPush slNext.sid (m + 1) (some sidR) ph1
    | none => ph1
  set xf := pushXFast w (m + 1) sepR newLive st.xFastLogs
  have hstep_eq : runSweepPrefix w events (m + 1) =
      { step := m + 1, live := newLive, nextSid := sidR + 1, epochs := newEpochs,
        epochHist := eh2, prevHist := ph2, xFastLogs := xf,
        numStruct := st.numStruct + 1, numRefresh := st.numRefresh } := by
    rw [hrun_succ, stepSweep_split (List.getElem?_eq_getElem hidx_lt) hsplit', inv.step_eq]
    rfl
  rw [hstep_eq]
  have hleft_len : leftAct.length = 2 * w := by simp [leftAct]; omega
  have hright_len : rightAct.length = 2 * w + 1 := by simp [rightAct]; omega
  have hright_ne : rightAct ≠ [] := by intro h; rw [h] at hright_len; simp at hright_len
  have hleft_ne : leftAct ≠ [] := by intro h; rw [h] at hleft_len; simp at hleft_len; omega
  have hsepR_eq : sepR = newActive[2 * w]'(by omega) := by
    have hdrop : rightAct = newActive[2 * w]'(by omega) :: newActive.drop (2 * w + 1) :=
      List.drop_eq_getElem_cons (by omega)
    change rightAct.headD 0 = newActive[2 * w]'(by omega)
    rw [hdrop]; rfl
  have hsepR_mem : sepR ∈ newActive := by rw [hsepR_eq]; exact List.getElem_mem _
  have hsepR_lt_2w : sepR < 2 ^ w := hnewAct_lt_2w sepR hsepR_mem
  have hleft_lt_sepR : ∀ x ∈ leftAct, x < sepR := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hjw : j < 2 * w := by omega
    have hget : leftAct[j]'hj = newActive[j]'(by omega) := List.getElem_take
    rw [hget, hsepR_eq]
    exact List.pairwise_iff_getElem.mp hnewAct_sorted j (2 * w) (by omega) (by omega) hjw
  have hsepR_le_right : ∀ x ∈ rightAct, sepR ≤ x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hget : rightAct[j]'hj = newActive[2 * w + j]'(by omega) := List.getElem_drop
    rw [hget, hsepR_eq]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp
    · exact le_of_lt (List.pairwise_iff_getElem.mp hnewAct_sorted (2 * w) (2 * w + j)
        (by omega) (by omega) (by omega))
  have hsl_lt_sepR : sl.sep < sepR := by
    have h0_mem : leftAct[0]'(by omega) ∈ leftAct := List.getElem_mem _
    have h0_ge : sl.sep ≤ leftAct[0]'(by omega) :=
      (hnewAct_iv _ (List.mem_of_mem_take h0_mem)).2.1
    exact lt_of_le_of_lt h0_ge (hleft_lt_sepR _ h0_mem)
  have hsepR_lt_post : ∀ a ∈ post, sepR < a.sep := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    rw [hpost_get j hj]
    have hi1 : idx + 1 < st.live.length := by omega
    exact lt_of_lt_of_le ((hnewAct_iv sepR hsepR_mem).2.2 hi1)
      (sep_le_of_le inv.sep_strict hi1 (by omega) (by omega))
  have hpre_lt_sl : ∀ a ∈ pre, a.sep < sl.sep := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    rw [hpre_get j hj]
    exact sep_lt_of_lt inv.sep_strict (by omega) hidx_lt (by omega)
  have hnewLive_len : newLive.length = st.live.length + 1 := by
    simp [newLive, hpre_len, hpost_len]; omega
  have hnewLive_get_pre : ∀ (j : ℕ) (hj : j < idx),
      newLive[j]'(by omega) = st.live[j]'(by omega) := fun j hj => by
    simp only [newLive, List.append_assoc]
    rw [List.getElem_append_left (by omega), hpre_get j (by omega)]
  have hnewLive_get_L : newLive[idx]'(by omega) = slL := by
    simp only [newLive, List.append_assoc]
    rw [List.getElem_append_right (by omega)]; simp [hpre_len]
  have hnewLive_get_R : newLive[idx + 1]'(by omega) = slR := by
    simp only [newLive, List.append_assoc]
    rw [List.getElem_append_right (by omega)]; simp [hpre_len]
  have hnewLive_get_post : ∀ (j : ℕ) (hj : j < post.length),
      newLive[idx + 2 + j]'(by omega) = st.live[idx + 1 + j]'(by omega) := fun j hj => by
    simp only [newLive]
    rw [List.getElem_append_right (by simp [hpre_len])]
    have heq : idx + 2 + j - (pre ++ [slL, slR]).length = j := by simp [hpre_len]
    simp only [heq, hpost_get j hj]
  have hsid_ne : sl.sid ≠ sidR := ne_of_lt (inv.sid_lt sl hsl_mem)
  have hnewEpochs_len : newEpochs.length = st.epochs.length + 2 := by simp [newEpochs]
  have hxf_valid : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ w),
      let lvl := xf[ℓ]'(by rw [pushXFast_len]; omega)
      (lvl.map Prod.fst).Nodup ∧
        ∀ p ∈ lvl, p.1 < 2 ^ w ∧ (p.2.map Prod.fst).Pairwise (· > ·) ∧
          ∀ q ∈ p.2, q.1 ≤ m + 1 := by
    intro ℓ hℓ
    rw [pushXFast_getElem (s := m + 1) (u := sepR) (live := newLive) inv.xFast_len hℓ]
    obtain ⟨hnd, hval⟩ := inv.xFast_valid ℓ hℓ
    refine ⟨nodup_assocPush hnd _ _ _, fun p hp => ?_⟩
    have hval' := assocPush_valid (Q := fun _ => True)
      (fun e he => ⟨(hval e he).1, (hval e he).2.1,
        fun q hq => ⟨Nat.le_succ_of_le ((hval e he).2.2 q hq), trivial⟩⟩)
      (fun q hq => by obtain ⟨e, he, _, hqe⟩ := mem_assocGet_imp hq; exact (hval e he).2.2 q hqe)
      (lt_of_le_of_lt (Nat.div_le_self _ _) hsepR_lt_2w) trivial p hp
    exact ⟨hval'.1, hval'.2.1, fun q hq => (hval'.2.2 q hq).1⟩
  refine
    { step_eq := rfl
      live_ne := by intro h; simp [newLive] at h
      head_sep := by
        intro h0
        dsimp only
        rcases Nat.eq_zero_or_pos idx with hidx0 | hidxpos
        · have hget0 : newLive[0]'h0 = slL := by
            have := hnewLive_get_L
            simpa [hidx0] using this
          have hst0 := inv.head_sep (by omega)
          have hsl0 : sl = st.live[0]'(by omega) := by
            change st.live[idx]'hidx_lt = st.live[0]'(by omega)
            simp [hidx0]
          rw [hget0]; change sl.sep = 0; rw [hsl0]; exact hst0
        · rw [hnewLive_get_pre 0 hidxpos]; exact inv.head_sep (by omega)
      sep_strict := by
        dsimp only
        simp only [newLive, List.map_append, List.map_cons, List.map_nil]
        rw [List.pairwise_append] at hsep_split_pw ⊢
        have hcons_pw := List.pairwise_cons.mp hsep_split_pw.2.1
        refine ⟨?_, hcons_pw.2, ?_⟩
        · rw [List.pairwise_append]
          refine ⟨hsep_split_pw.1, by simp [slL, slR, hsl_lt_sepR], fun a ha b hb => ?_⟩
          obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
          have hlt := hpre_lt_sl a' ha'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact hlt
          · exact lt_trans hlt hsl_lt_sepR
        · intro a ha b hb
          obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with hapre | rfl | rfl
          · exact hsep_split_pw.2.2 a hapre b'.sep
              (List.mem_cons_of_mem _ (List.mem_map_of_mem hb'))
          · exact lt_trans hsl_lt_sepR (hsepR_lt_post b' hb')
          · exact hsepR_lt_post b' hb'
      sep_bound := fun a ha => by
        dsimp only at ha
        simp only [newLive, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with (h | rfl | rfl) | h
        · exact inv.sep_bound a (hpre_sub a h)
        · exact inv.sep_bound sl hsl_mem
        · exact hsepR_lt_2w
        · exact inv.sep_bound a (hpost_sub a h)
      sid_lt := fun a ha => by
        dsimp only at ha ⊢
        simp only [newLive, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with (h | rfl | rfl) | h
        · exact Nat.lt_succ_of_lt (inv.sid_lt a (hpre_sub a h))
        · exact Nat.lt_succ_of_lt (inv.sid_lt sl hsl_mem)
        · exact Nat.lt_succ_self sidR
        · exact Nat.lt_succ_of_lt (inv.sid_lt a (hpost_sub a h))
      sid_nodup := by
        dsimp only
        simp only [newLive, List.map_append, List.map_cons, List.map_nil]
        rw [List.nodup_append] at hsid_split_nd ⊢
        have hcons_nd := List.nodup_cons.mp hsid_split_nd.2.1
        have hsidR_not : ∀ a ∈ st.live, a.sid ≠ sidR := fun a ha => ne_of_lt (inv.sid_lt a ha)
        refine ⟨?_, hcons_nd.2, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hsid_split_nd.1, by simp [slL, slR, hsid_ne], fun a ha b hb => ?_⟩
          obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact hsid_split_nd.2.2 a'.sid (List.mem_map_of_mem ha') sl.sid List.mem_cons_self
          · exact hsidR_not a' (hpre_sub a' ha')
        · intro a ha b hb
          obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with hapre | rfl | rfl
          · exact hsid_split_nd.2.2 a hapre b'.sid
              (List.mem_cons_of_mem _ (List.mem_map_of_mem hb'))
          · intro heq; exact hcons_nd.1 (heq ▸ List.mem_map_of_mem hb')
          · exact Ne.symm (hsidR_not b' (hpost_sub b' hb'))
      ebid_lt := fun a ha => by
        dsimp only at ha ⊢
        simp only [newLive, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with (h | rfl | rfl) | h
        · have := inv.ebid_lt a (hpre_sub a h); omega
        · dsimp only [slL, ebidL]; omega
        · dsimp only [slR, ebidR]; omega
        · have := inv.ebid_lt a (hpost_sub a h); omega
      ebid_nodup := by
        dsimp only
        simp only [newLive, List.map_append, List.map_cons, List.map_nil]
        rw [List.nodup_append] at hebid_split_nd ⊢
        have hcons_nd := List.nodup_cons.mp hebid_split_nd.2.1
        have hold_lt : ∀ a ∈ st.live, a.ebid < st.epochs.length := inv.ebid_lt
        refine ⟨?_, hcons_nd.2, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hebid_split_nd.1, by simp [slL, slR, ebidL, ebidR], fun a ha b hb => ?_⟩
          obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
          have ha'lt := hold_lt a' (hpre_sub a' ha')
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> (dsimp only [slL, slR, ebidL, ebidR]; omega)
        · intro a ha b hb
          obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
          have hb'lt := hold_lt b' (hpost_sub b' hb')
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with hapre | rfl | rfl
          · exact hebid_split_nd.2.2 a hapre b'.ebid
              (List.mem_cons_of_mem _ (List.mem_map_of_mem hb'))
          · dsimp only [slL, ebidL]; omega
          · dsimp only [slR, ebidR]; omega
      nonhead_nonempty := fun a ha hpos => by
        simp only [newLive, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with (h | rfl | rfl) | h
        · exact inv.nonhead_nonempty a (hpre_sub a h) hpos
        · exact hleft_ne
        · exact hright_ne
        · exact inv.nonhead_nonempty a (hpost_sub a h) hpos
      active_sorted := fun a ha => by
        simp only [newLive, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with (h | rfl | rfl) | h
        · exact inv.active_sorted a (hpre_sub a h)
        · exact hnewAct_sorted.take
        · exact hnewAct_sorted.drop
        · exact inv.active_sorted a (hpost_sub a h)
      active_le_4w := fun a ha => by
        simp only [newLive, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with (h | rfl | rfl) | h
        · exact inv.active_le_4w a (hpre_sub a h)
        · dsimp only [slL]; omega
        · dsimp only [slR]; omega
        · exact inv.active_le_4w a (hpost_sub a h)
      epochUpd_lt := fun a ha => by
        simp only [newLive, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with (h | rfl | rfl) | h
        · exact inv.epochUpd_lt a (hpre_sub a h)
        · dsimp only [slL]; omega
        · dsimp only [slR]; omega
        · exact inv.epochUpd_lt a (hpost_sub a h)
      initSize_le := fun a ha => by
        simp only [newLive, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with (h | rfl | rfl) | h
        · exact inv.initSize_le a (hpre_sub a h)
        · dsimp only [slL]; omega
        · dsimp only [slR]; omega
        · exact inv.initSize_le a (hpost_sub a h)
      nonhead_initSize := fun a ha hpos => by
        simp only [newLive, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with (h | rfl | rfl) | h
        · exact inv.nonhead_initSize a (hpre_sub a h) hpos
        · dsimp only [slL]; omega
        · dsimp only [slR]; omega
        · exact inv.nonhead_initSize a (hpost_sub a h) hpos
      drift_up := fun a ha => by
        simp only [newLive, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with (h | rfl | rfl) | h
        · exact inv.drift_up a (hpre_sub a h)
        · simp [slL]
        · simp [slR]
        · exact inv.drift_up a (hpost_sub a h)
      drift_down := fun a ha => by
        simp only [newLive, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with (h | rfl | rfl) | h
        · exact inv.drift_down a (hpre_sub a h)
        · simp [slL]
        · simp [slR]
        · exact inv.drift_down a (hpost_sub a h)
      partition_flatten := by
        dsimp only
        simp only [newLive, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
          List.flatten_cons, List.flatten_nil, List.append_nil, slL, slR]
        rw [show leftAct ++ rightAct = newActive from List.take_append_drop (2 * w) newActive]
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
            · have hgetL : newLive[j + 1]'hj' = slL := by
                have := hnewLive_get_L
                simpa [hjeq] using this
              rw [hgetL]
              simpa [slL, sl, hjeq] using hpb.2.2 (by omega)
            · rw [hnewLive_get_pre (j + 1) (by omega)]
              exact hpb.2.2 (by omega)
        · by_cases hj2 : j = idx
          · subst hj2
            rw [hnewLive_get_L] at hx
            refine ⟨hj, ?_, fun hj' => ?_⟩
            · rw [hnewLive_get_L]; exact (hnewAct_iv x (List.mem_of_mem_take hx)).2.1
            · rw [hnewLive_get_R]; exact hleft_lt_sepR x hx
          · by_cases hj3 : j = idx + 1
            · subst hj3
              rw [hnewLive_get_R] at hx
              refine ⟨hj, ?_, fun hj' => ?_⟩
              · rw [hnewLive_get_R]; exact hsepR_le_right x hx
              · have hpost0 : 0 < post.length := by omega
                have hnext := hnewLive_get_post 0 hpost0
                simp only [Nat.add_zero] at hnext
                have hget2 : newLive[idx + 1 + 1]'hj' = st.live[idx + 1]'(by omega) := by
                  simpa [Nat.add_assoc] using hnext
                rw [hget2]
                exact (hnewAct_iv x (List.mem_of_mem_drop hx)).2.2 (by omega)
            · set j' := j - (idx + 2)
              have hj_eq : j = idx + 2 + j' := by omega
              have hj'lt : j' < post.length := by omega
              have hgetj : newLive[j]'hj = st.live[idx + 1 + j']'(by omega) := by
                simpa [← hj_eq] using hnewLive_get_post j' hj'lt
              rw [hgetj] at hx
              have hpb := inv.partition_bounds (idx + 1 + j') (by omega) x hx
              refine ⟨hj, ?_, fun hjn => ?_⟩
              · rw [hgetj]; exact hpb.2.1
              · have hjn' : j' + 1 < post.length := by omega
                have hget' : newLive[j + 1]'hjn = st.live[idx + 1 + (j' + 1)]'(by omega) := by
                  have h1 : j + 1 = idx + 2 + (j' + 1) := by omega
                  simpa [← h1] using hnewLive_get_post (j' + 1) hjn'
                rw [hget']
                simpa [Nat.add_assoc] using hpb.2.2 (by omega)
      cur_epoch_snaps := fun a ha => by
        dsimp only at ha ⊢
        simp only [newLive, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with (h | rfl | rfl) | h
        · obtain ⟨he, h1, h2⟩ := inv.cur_epoch_snaps a (hpre_sub a h)
          refine ⟨by omega, ?_⟩
          rw [List.getElem_append_left he]; exact ⟨h1, h2⟩
        · refine ⟨by dsimp only [slL, ebidL]; omega, ?_⟩
          have hget : newEpochs[ebidL]'(by omega) =
              { keys := leftAct, snaps := [(m + 1, leftAct)] } := by
            simp [newEpochs, ebidL]
          dsimp only [slL]
          rw [hget]; exact ⟨by simp; omega, by simp⟩
        · refine ⟨by dsimp only [slR, ebidR]; omega, ?_⟩
          have hget : newEpochs[ebidR]'(by omega) =
              { keys := rightAct, snaps := [(m + 1, rightAct)] } := by
            simp [newEpochs, ebidR]
          dsimp only [slR]
          rw [hget]; exact ⟨by simp; omega, by simp⟩
        · obtain ⟨he, h1, h2⟩ := inv.cur_epoch_snaps a (hpost_sub a h)
          refine ⟨by omega, ?_⟩
          rw [List.getElem_append_left he]; exact ⟨h1, h2⟩
      all_epochs_valid := fun el hel => by
        dsimp only at hel ⊢
        simp only [newEpochs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hel
        rcases hel with hold | rfl | rfl
        · obtain ⟨h1, h2, h3, h4, h5⟩ := inv.all_epochs_valid el hold
          exact ⟨h1, h2, h3, h4, fun p hp => ⟨Nat.le_succ_of_le (h5 p hp).1, (h5 p hp).2⟩⟩
        · refine ⟨hnewAct_sorted.take, by dsimp only; omega, by simp; omega, by simp, ?_⟩
          intro p hp
          simp only [List.mem_singleton] at hp; subst hp
          exact ⟨le_rfl, hnewAct_sorted.take, fun x hx => hx⟩
        · refine ⟨hnewAct_sorted.drop, by dsimp only; omega, by simp; omega, by simp, ?_⟩
          intro p hp
          simp only [List.mem_singleton] at hp; subst hp
          exact ⟨le_rfl, hnewAct_sorted.drop, fun x hx => hx⟩
      hist_nodup_e := nodup_assocPush (nodup_assocPush inv.hist_nodup_e _ _ _) _ _ _
      hist_nodup_p := by
        dsimp only
        have h1 := nodup_assocPush inv.hist_nodup_p sidR (m + 1) (some sl.sid)
        dsimp only [ph2]; cases post.head? with
        | none => exact h1
        | some slN => exact nodup_assocPush h1 slN.sid (m + 1) (some sidR)
      hist_steps_e := by
        dsimp only
        have heh1 := assocPush_valid (bound := sidR + 1) (m := m) (v := ebidL)
          (Q := fun e => e < newEpochs.length)
          (fun p hp => ⟨Nat.lt_succ_of_lt (inv.hist_steps_e p hp).1, (inv.hist_steps_e p hp).2.1,
            fun q hq => ⟨Nat.le_succ_of_le ((inv.hist_steps_e p hp).2.2 q hq).1,
              by have := ((inv.hist_steps_e p hp).2.2 q hq).2; omega⟩⟩)
          (fun q hq => by
            obtain ⟨e, he, _, hqe⟩ := mem_assocGet_imp hq
            exact ((inv.hist_steps_e e he).2.2 q hqe).1)
          (Nat.lt_succ_of_lt (inv.sid_lt sl hsl_mem)) (by omega)
        dsimp only [eh2]
        exact assocPush_valid (bound := sidR + 1) (m := m)
          (Q := fun e => e < newEpochs.length) heh1 (fun q hq => by
          simp only [eh1, assocGet_assocPush, Ne.symm hsid_ne, ↓reduceIte] at hq
          obtain ⟨e, he, _, hqe⟩ := mem_assocGet_imp hq
          exact ((inv.hist_steps_e e he).2.2 q hqe).1)
          (Nat.lt_succ_self sidR) (by dsimp only [ebidR]; omega)
      hist_steps_p := by
        dsimp only
        have hph1 := assocPush_valid (bound := sidR + 1) (m := m)
          (Q := fun opt => ∀ psid, opt = some psid → psid < sidR + 1)
          (fun p hp => ⟨Nat.lt_succ_of_lt (inv.hist_steps_p p hp).1, (inv.hist_steps_p p hp).2.1,
            fun q hq => ⟨Nat.le_succ_of_le ((inv.hist_steps_p p hp).2.2 q hq).1,
              fun psid hps => Nat.lt_succ_of_lt (((inv.hist_steps_p p hp).2.2 q hq).2 psid hps)⟩⟩)
          (fun q hq => by
            obtain ⟨e, he, _, hqe⟩ := mem_assocGet_imp hq
            exact ((inv.hist_steps_p e he).2.2 q hqe).1)
          (Nat.lt_succ_self sidR) (fun psid hps => by
            obtain rfl := Option.some.inj hps; exact Nat.lt_succ_of_lt (inv.sid_lt sl hsl_mem))
        dsimp only [ph2]
        cases hhd : post.head? with
        | none => exact hph1
        | some slN =>
          have hslN_mem : slN ∈ st.live := hpost_sub slN (List.mem_of_head? hhd)
          have hslN_ne : slN.sid ≠ sidR := ne_of_lt (inv.sid_lt slN hslN_mem)
          exact assocPush_valid (bound := sidR + 1) (m := m)
            (Q := fun opt => ∀ psid, opt = some psid → psid < sidR + 1) hph1 (fun q hq => by
            simp only [ph1, assocGet_assocPush, hslN_ne, ↓reduceIte] at hq
            obtain ⟨e, he, _, hqe⟩ := mem_assocGet_imp hq
            exact ((inv.hist_steps_p e he).2.2 q hqe).1)
            (Nat.lt_succ_of_lt (inv.sid_lt slN hslN_mem))
            (fun psid hps => by obtain rfl := Option.some.inj hps; exact Nat.lt_succ_self sidR)
      xFast_len := pushXFast_len
      xFast_valid := hxf_valid
      hist_replay := by
        dsimp only
        have hsid_sp := List.nodup_append.mp hsid_split_nd
        have hsid_cons := List.nodup_cons.mp hsid_sp.2.1
        intro t ht
        rcases eq_or_lt_of_le ht with rfl | ht_lt
        · simp only [hstep_eq]
          obtain ⟨hrep_e, hrep_p, hrep_xf⟩ := inv.hist_replay m le_rfl
          refine ⟨?_, ?_, ?_⟩
          · intro a ha
            simp only [newLive, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with (h | rfl | rfl) | h
            · have ha_mem : a ∈ st.live := hpre_sub a h
              have hne1 : a.sid ≠ sidR := ne_of_lt (inv.sid_lt a ha_mem)
              have hne2 : a.sid ≠ sl.sid :=
                hsid_sp.2.2 a.sid (List.mem_map_of_mem h) sl.sid List.mem_cons_self
              obtain ⟨he_old, he_lt, hsn⟩ := hrep_e a ha_mem
              refine ⟨?_, ⟨by omega, ?_⟩⟩
              · simp only [eh2, eh1, assocGet_assocPush, hne1, hne2, ↓reduceIte]
                rw [histLatest_assocGet_mono
                  (fun p hp q hq => ((inv.hist_steps_e p hp).2.2 q hq).1)]
                exact he_old
              · rw [List.getElem_append_left he_lt,
                  histLatest_eq_of_all_le_mono (fun q hq =>
                    ((inv.all_epochs_valid _ (List.getElem_mem he_lt)).2.2.2.2 q hq).1)
                    (Nat.le_succ m)]
                exact hsn
            · dsimp only [slL]
              refine ⟨?_, ⟨by dsimp only [ebidL]; omega, ?_⟩⟩
              · simp only [eh2, eh1, assocGet_assocPush, hsid_ne, ↓reduceIte]
                exact histLatest_cons_of_le le_rfl
              · have hget : newEpochs[ebidL]'(by omega) =
                    { keys := leftAct, snaps := [(m + 1, leftAct)] } := by
                  simp [newEpochs, ebidL]
                rw [hget]; exact histLatest_cons_of_le le_rfl
            · dsimp only [slR]
              refine ⟨?_, ⟨by dsimp only [ebidR]; omega, ?_⟩⟩
              · simp only [eh2, assocGet_assocPush, ↓reduceIte]
                exact histLatest_cons_of_le le_rfl
              · have hget : newEpochs[ebidR]'(by omega) =
                    { keys := rightAct, snaps := [(m + 1, rightAct)] } := by
                  simp [newEpochs, ebidR]
                rw [hget]; exact histLatest_cons_of_le le_rfl
            · have ha_mem : a ∈ st.live := hpost_sub a h
              have hne1 : a.sid ≠ sidR := ne_of_lt (inv.sid_lt a ha_mem)
              have hne2 : a.sid ≠ sl.sid := fun heq =>
                hsid_cons.1 (heq ▸ List.mem_map_of_mem (f := LiveSlot.sid) h)
              obtain ⟨he_old, he_lt, hsn⟩ := hrep_e a ha_mem
              refine ⟨?_, ⟨by omega, ?_⟩⟩
              · simp only [eh2, eh1, assocGet_assocPush, hne1, hne2, ↓reduceIte]
                rw [histLatest_assocGet_mono
                  (fun p hp q hq => ((inv.hist_steps_e p hp).2.2 q hq).1)]
                exact he_old
              · rw [List.getElem_append_left he_lt,
                  histLatest_eq_of_all_le_mono (fun q hq =>
                    ((inv.all_epochs_valid _ (List.getElem_mem he_lt)).2.2.2.2 q hq).1)
                    (Nat.le_succ m)]
                exact hsn
          · intro j hj
            have hph2_other : ∀ sid, sid ≠ sidR →
                (∀ slN, post.head? = some slN → sid ≠ slN.sid) →
                histLatest (assocGet sid ph2) (m + 1) =
                  histLatest (assocGet sid st.prevHist) m := by
              intro sid hneR hneN
              have hget_eq : assocGet sid ph2 = assocGet sid st.prevHist := by
                dsimp only [ph2]
                cases hhd : post.head? with
                | none => simp [ph1, assocGet_assocPush, hneR]
                | some slN => simp [ph1, assocGet_assocPush, hneR, hneN slN hhd]
              rw [hget_eq]
              exact histLatest_assocGet_mono
                (fun p hp q hq => ((inv.hist_steps_p p hp).2.2 q hq).1) sid
            by_cases hj1 : j < idx
            · rw [hnewLive_get_pre j hj1]
              have hsid_neR : (st.live[j]'(by omega)).sid ≠ sidR :=
                ne_of_lt (inv.sid_lt _ (List.getElem_mem _))
              have hsid_neN : ∀ slN, post.head? = some slN →
                  (st.live[j]'(by omega)).sid ≠ slN.sid := by
                intro slN hhd heq
                have hj_mem : (st.live[j]'(by omega)).sid ∈ pre.map LiveSlot.sid :=
                  List.mem_map.mpr
                    ⟨st.live[j]'(by omega), hpre_get j (by omega) ▸ List.getElem_mem _, rfl⟩
                have hn_mem : slN.sid ∈ post.map LiveSlot.sid :=
                  List.mem_map_of_mem (List.mem_of_head? hhd)
                exact hsid_sp.2.2 _ hj_mem _ (List.mem_cons_of_mem _ hn_mem) heq
              rw [hph2_other _ hsid_neR hsid_neN, hrep_p j (by change j < st.live.length; omega)]
              split_ifs with h0
              · rw [hnewLive_get_pre (j - 1) (by omega)]
              · rfl
            · by_cases hj2 : j = idx
              · subst hj2
                rw [hnewLive_get_L]
                have hsid_neN : ∀ slN, post.head? = some slN → sl.sid ≠ slN.sid :=
                  fun slN hhd heq =>
                    hsid_cons.1
                      (heq ▸ List.mem_map_of_mem (f := LiveSlot.sid) (List.mem_of_head? hhd))
                rw [show slL.sid = sl.sid from rfl, hph2_other sl.sid hsid_ne hsid_neN,
                  hrep_p idx hidx_lt]
                split_ifs with h0
                · rw [hnewLive_get_pre (idx - 1) (by omega)]
                · rfl
              · by_cases hj3 : j = idx + 1
                · subst hj3
                  rw [hnewLive_get_R]
                  have hpos : 0 < idx + 1 := by omega
                  simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel, hnewLive_get_L]
                  have hneN : ∀ slN, post.head? = some slN → sidR ≠ slN.sid := fun slN hhd =>
                    Ne.symm (ne_of_lt (inv.sid_lt slN (hpost_sub slN (List.mem_of_head? hhd))))
                  have hget_ph : assocGet sidR ph2 =
                      (m + 1, some sl.sid) :: assocGet sidR st.prevHist := by
                    dsimp only [ph2]
                    cases hhd : post.head? with
                    | none => simp [ph1, assocGet_assocPush]
                    | some slN => simp [ph1, assocGet_assocPush, hneN slN hhd]
                  rw [show slR.sid = sidR from rfl, hget_ph, histLatest_cons_of_le le_rfl]
                · set j' := j - (idx + 2)
                  have hj_eq : j = idx + 2 + j' := by omega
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
                    have hjm1 : newLive[j - 1]'(by omega) = slR := by
                      have h1 : j - 1 = idx + 1 := by omega
                      simpa [← h1] using hnewLive_get_R
                    simp only [hj'0, Nat.add_zero, hjm1]
                    have hget_ph : assocGet (st.live[idx + 1]'(by omega)).sid ph2 =
                        (m + 1, some sidR) :: assocGet (st.live[idx + 1]'(by omega)).sid ph1 := by
                      simp [ph2, hhd, assocGet_assocPush]
                    rw [hget_ph, histLatest_cons_of_le le_rfl]
                  · have hjm1 : newLive[j - 1]'(by omega) =
                        st.live[idx + 1 + (j' - 1)]'(by omega) := by
                      have h1 : j - 1 = idx + 2 + (j' - 1) := by omega
                      simpa [← h1] using hnewLive_get_post (j' - 1) (by omega)
                    rw [hjm1]
                    have hneR : (st.live[idx + 1 + j']'(by omega)).sid ≠ sidR :=
                      ne_of_lt (inv.sid_lt _ (List.getElem_mem _))
                    have hneN : ∀ slN, post.head? = some slN →
                        (st.live[idx + 1 + j']'(by omega)).sid ≠ slN.sid := by
                      intro slN hhd heq
                      have hhd_eq : slN = st.live[idx + 1]'(by omega) := by
                        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega),
                          hpost_get 0 (by omega)] at hhd
                        exact (Option.some.inj hhd).symm
                      rw [hhd_eq] at heq
                      have hnd_post := hsid_cons.2
                      have h0 := List.pairwise_iff_getElem.mp
                        (List.nodup_iff_pairwise_ne.mp hnd_post)
                        0 j' (by simp; omega) (by simp; omega) hj'pos
                      simp only [List.getElem_map, hpost_get 0 (by omega),
                        hpost_get j' hj'lt, Nat.add_zero] at h0
                      exact h0 heq.symm
                    rw [hph2_other _ hneR hneN,
                      hrep_p (idx + 1 + j') (by change idx + 1 + j' < st.live.length; omega)]
                    have hpos' : 0 < idx + 1 + j' := by omega
                    simp only [hpos', ↓reduceDIte,
                      show idx + 1 + j' - 1 = idx + 1 + (j' - 1) by omega]
                    rfl
          · intro ℓ hℓ pref
            rw [pushXFast_getElem inv.xFast_len hℓ, assocGet_assocPush]
            by_cases hp : pref = sepR / 2 ^ (w - ℓ)
            · subst hp
              simp only [↓reduceIte, histLatest_cons_of_le le_rfl, Option.join_some]
            · simp only [hp, ↓reduceIte]
              rw [histLatest_assocGet_mono
                (fun p hp' q hq => ((inv.xFast_valid ℓ hℓ).2 p hp').2.2 q hq),
                hrep_xf ℓ hℓ pref]
              refine (xFastSummaryAt_eq_of_filter_map_eq ?_).symm
              conv_rhs => rw [hlive_split]
              simp only [newLive, List.filter_append, List.filter_cons, List.filter_nil,
                List.map_append, slL, slR]
              have hnot : decide (sepR / 2 ^ (w - ℓ) = pref) = false := by simp [Ne.symm hp]
              simp only [hnot]
              cases decide (sl.sep / 2 ^ (w - ℓ) = pref) <;> simp
        · have ht_le : t ≤ m := by omega
          obtain ⟨hrep_e, hrep_p, hrep_xf⟩ := inv.hist_replay t ht_le
          refine ⟨?_, ?_, ?_⟩
          · intro a ha
            obtain ⟨he_old, he_lt, hsn⟩ := hrep_e a ha
            refine ⟨?_, ⟨by omega, ?_⟩⟩
            · rw [assocPush_histLatest_le ht_le, assocPush_histLatest_le ht_le]; exact he_old
            · rw [List.getElem_append_left he_lt]; exact hsn
          · intro j hj
            have hph2_le :
                histLatest (assocGet ((runSweepPrefix w events t).live[j]'hj).sid ph2) t =
                histLatest
                  (assocGet ((runSweepPrefix w events t).live[j]'hj).sid st.prevHist) t := by
              dsimp only [ph2]
              cases post.head? with
              | none => exact assocPush_histLatest_le ht_le
              | some slN =>
                rw [assocPush_histLatest_le ht_le, assocPush_histLatest_le ht_le]
            rw [hph2_le]; exact hrep_p j hj
          · intro ℓ hℓ pref
            rw [pushXFast_getElem inv.xFast_len hℓ, assocPush_histLatest_le ht_le]
            exact hrep_xf ℓ hℓ pref
      pot_struct := by
        dsimp only
        have hsum_new : (newLive.map LiveSlot.totalUpd).sum =
            (pre.map LiveSlot.totalUpd).sum + (post.map LiveSlot.totalUpd).sum := by
          simp [newLive, slL, slR, List.map_append, List.sum_append]
        have hpot := inv.pot_struct
        have htot : 2 * w ≤ sl.totalUpd + 1 := htotal_ge
        linarith
      pot_refresh := by
        dsimp only
        have hsum_new : (newLive.map LiveSlot.epochUpd).sum =
            (pre.map LiveSlot.epochUpd).sum + (post.map LiveSlot.epochUpd).sum := by
          simp [newLive, slL, slR, List.map_append, List.sum_append]
        have hpot := inv.pot_refresh
        omega
      nextSid_le := by dsimp only; have := inv.nextSid_le; omega
      epochs_le := by dsimp only; have := inv.epochs_le; omega
      epochHist_tot := by
        dsimp only
        simp only [eh2, eh1, assocTotalLen_assocPush]; have := inv.epochHist_tot; omega
      prevHist_tot := by
        dsimp only
        have h1 : assocTotalLen ph1 = assocTotalLen st.prevHist + 1 :=
          assocTotalLen_assocPush _ _ _ _
        have h2 : assocTotalLen ph2 ≤ assocTotalLen ph1 + 1 := by
          dsimp only [ph2]; cases post.head? with
          | none => exact Nat.le_succ _
          | some _ => rw [assocTotalLen_assocPush]
        have := inv.prevHist_tot; omega
      xFast_tot := by
        dsimp only
        intro ℓ hℓ
        rw [pushXFast_getElem inv.xFast_len hℓ, assocTotalLen_assocPush]
        have := inv.xFast_tot ℓ hℓ; omega }

end BucketSweep

end Papers.arxiv_2410_00209
