module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Closed Repeats",
   arXiv:2410.00209, https://arxiv.org/abs/2410.00209. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00209.PersistentPred

import Papers.arxiv_2410_00209.BucketSweepProof

/-!
# Exact Correctness of Linear-Space Persistent Predecessor

This module proves `PersistentPred.pred_build_spec`: for any valid monotone event stream
`events`, `PersistentPred.build w wT events` answers every timed predecessor query `(t, b)` with
the exact maximum active key `y ≤ b` at timestamp `t` and its exact active payload.

## Main results

* `Papers.arxiv_2410_00209.PersistentPred.pred_build_spec`: exact persistent predecessor and
  payload specification.
-/

public section

namespace Papers.arxiv_2410_00209

namespace PersistentPred

open Cslib.Algorithms.Lean
open BucketSweep
open PersistentPredAux

private theorem assocGet_eq_nil_of_forall_ne {α : Type} {y : ℕ}
    {l : List (ℕ × List (ℕ × α))} (hno : ∀ p ∈ l, p.1 ≠ y) : assocGet y l = [] := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨k', h⟩
    have hne : k' ≠ y := hno (k', h) List.mem_cons_self
    simp [hne, ih (fun p hp => hno p (List.mem_cons_of_mem _ hp))]

private theorem lowerBound_congr {f g : ℕ → Bool} {lo hi : ℕ}
    (hfg : ∀ m, lo ≤ m → m < hi → f m = g m) :
    lowerBound f lo hi = lowerBound g lo hi := by
  fun_induction lowerBound g lo hi with
  | case1 lo hi hlt hmid ih =>
    have hmeq : f ((lo + hi) / 2) = g ((lo + hi) / 2) := hfg _ (by omega) (by omega)
    rw [lowerBound]
    simp only [hlt, ↓reduceDIte, hmeq, hmid, ↓reduceIte]
    exact ih fun m h1 h2 => hfg m (by omega) h2
  | case2 lo hi hlt hmid ih =>
    have hmeq : f ((lo + hi) / 2) = g ((lo + hi) / 2) := hfg _ (by omega) (by omega)
    rw [lowerBound]
    simp only [hlt, ↓reduceDIte, hmeq, hmid, Bool.false_eq_true, ↓reduceIte]
    exact ih fun m h1 h2 => hfg m h1 (by omega)
  | case3 lo hi hge =>
    rw [lowerBound]; simp only [hge, ↓reduceDIte]

private theorem queryXFast_build_eq {P : Type} {wEff : ℕ} (hwEff : 4 ≤ wEff)
    {events : List (SweepEvent P)} (hvalid : ValidEvents wEff events)
    (step : ℕ) (hstep : step ≤ events.length) (ℓ : ℕ) (hℓ : ℓ ≤ wEff) (pref : ℕ) :
    (queryXFast
      ((runSweep wEff events).xFastLogs.map fun lvl =>
        StaticDict.build (2 ^ wEff)
          (lvl.map fun p => (p.1, StaticYFast.build (Nat.log 2 (events.length + 1) + 1)
            p.2.reverse))).toArray
      ℓ pref step).ret =
      xFastSummaryAt wEff ℓ pref (runSweepPrefix wEff events step).live := by
  set wE := Nat.log 2 (events.length + 1) + 1
  have hwE : 1 ≤ wE := by omega
  have h2wE : events.length < 2 ^ wE :=
    lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (events.length + 1))
  set st := runSweep wEff events
  have inv : SweepInv wEff events events.length st := runSweep_inv hwEff hvalid
  set xf := (st.xFastLogs.map fun lvl =>
    StaticDict.build (2 ^ wEff)
      (lvl.map fun p => (p.1, StaticYFast.build wE p.2.reverse))).toArray
  have hxf_sz : xf.size = wEff + 1 := by simp [xf, inv.xFast_len]
  have hℓ_lt : ℓ < xf.size := by omega
  have hℓ_st : ℓ < st.xFastLogs.length := by rw [inv.xFast_len]; omega
  set lvl := st.xFastLogs[ℓ]'hℓ_st
  obtain ⟨hlvl_nd, hlvl_val⟩ := inv.xFast_valid ℓ hℓ
  have hget_xf : xf[ℓ]'hℓ_lt = StaticDict.build (2 ^ wEff)
      (lvl.map fun p => (p.1, StaticYFast.build wE p.2.reverse)) := by
    simp [xf, lvl]
  rw [queryXFast_ret_of_lt _ hℓ_lt pref step, hget_xf]
  set entries := lvl.map fun p => (p.1, StaticYFast.build wE p.2.reverse)
  have hnd_ent : (entries.map Prod.fst).Nodup := by
    simpa [entries, Function.comp_def] using hlvl_nd
  have hbd_ent : ∀ e ∈ entries, e.1 < 2 ^ wEff := by
    intro e he; simp only [entries, List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he; exact (hlvl_val p hp).1
  rw [StaticDict.lookup_build_eq hnd_ent hbd_ent pref]
  have hrep_xf := (inv.hist_replay step hstep).2.2 ℓ hℓ pref
  rw [← hrep_xf]
  cases hfind : entries.find? (fun e => decide (e.1 = pref)) with
  | none =>
    simp only [Option.map_none]
    have hno : ∀ p ∈ lvl, p.1 ≠ pref := by
      intro p hp heq
      have hmem : (p.1, StaticYFast.build wE p.2.reverse) ∈ entries :=
        List.mem_map.mpr ⟨p, hp, rfl⟩
      have := List.find?_eq_none.mp hfind _ hmem
      simp [heq] at this
    rw [assocGet_eq_nil_of_forall_ne hno]; rfl
  | some e =>
    simp only [Option.map_some]
    have he_mem := List.mem_of_find?_eq_some hfind
    have he_key : e.1 = pref := by simpa using List.find?_some hfind
    simp only [entries, List.mem_map] at he_mem
    obtain ⟨p, hp, rfl⟩ := he_mem
    dsimp only at he_key
    have hget_p : assocGet pref lvl = p.2 := by
      rw [← he_key]; exact assocGet_eq_of_nodup hlvl_nd hp
    have hyf := yfast_pred_reverse_eq_histLatest hwE (hlvl_val p hp).2.1
      (fun q hq => lt_of_le_of_lt ((hlvl_val p hp).2.2 q hq) h2wE) step
    rw [hget_p, ← hyf]
    cases ((StaticYFast.build wE p.2.reverse).pred step).ret with
    | none => rfl
    | some q => rfl

private theorem xFastPredSlot_build_eq {P : Type} {wEff : ℕ} (hwEff : 4 ≤ wEff)
    {events : List (SweepEvent P)} (hvalid : ValidEvents wEff events)
    (step : ℕ) (hstep : step ≤ events.length) (b : ℕ) :
    (xFastPredSlot wEff
      ((runSweep wEff events).xFastLogs.map fun lvl =>
        StaticDict.build (2 ^ wEff)
          (lvl.map fun p => (p.1, StaticYFast.build (Nat.log 2 (events.length + 1) + 1)
            p.2.reverse))).toArray
      ((List.range (runSweep wEff events).nextSid).map fun sid =>
        StaticYFast.build (Nat.log 2 (events.length + 1) + 1)
          (assocGet sid (runSweep wEff events).prevHist).reverse).toArray
      step b).ret =
      some ((runSweepPrefix wEff events step).live[
        findSlotIdx (runSweepPrefix wEff events step).live b]'(findSlotIdx_spec
        (runSweepPrefix_inv hwEff hvalid step hstep).live_ne
        (runSweepPrefix_inv hwEff hvalid step hstep).head_sep b).1).sid := by
  set wE := Nat.log 2 (events.length + 1) + 1
  have hwE : 1 ≤ wE := by omega
  have h2wE : events.length < 2 ^ wE :=
    lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (events.length + 1))
  set st := runSweep wEff events
  have inv : SweepInv wEff events events.length st := runSweep_inv hwEff hvalid
  set ph := ((List.range st.nextSid).map fun sid =>
    StaticYFast.build wE (assocGet sid st.prevHist).reverse).toArray
  set xf := (st.xFastLogs.map fun lvl =>
    StaticDict.build (2 ^ wEff)
      (lvl.map fun p => (p.1, StaticYFast.build wE p.2.reverse))).toArray
  have inv_t : SweepInv wEff events step (runSweepPrefix wEff events step) :=
    runSweepPrefix_inv hwEff hvalid step hstep
  set live := (runSweepPrefix wEff events step).live
  set idx := findSlotIdx live b
  have hidx_spec : idx < live.length ∧ InSlotInterval live idx b :=
    findSlotIdx_spec inv_t.live_ne inv_t.head_sep b
  obtain ⟨hidx_lt, hidx_iv⟩ := hidx_spec
  have hqx : ∀ ℓ ≤ wEff, ∀ pref,
      (queryXFast xf ℓ pref step).ret = xFastSummaryAt wEff ℓ pref live :=
    queryXFast_build_eq hwEff hvalid step hstep
  have hph_eq : ∀ (j : ℕ) (hj : j < live.length),
      (querySlotHist ph (live[j]'hj).sid step).ret =
        if h0 : 0 < j then some (some (live[j - 1]'(by omega)).sid) else some none := by
    intro j hj
    have hrep_p := (inv.hist_replay step hstep).2.1 j hj
    have hne_p : histLatest (assocGet (live[j]'hj).sid st.prevHist) step ≠ none := by
      rw [hrep_p]; split_ifs <;> simp
    have hex_p : ∃ s0 v0, (s0, v0) ∈ assocGet (live[j]'hj).sid st.prevHist := by
      cases hopt : histLatest (assocGet (live[j]'hj).sid st.prevHist) step with
      | none => exact absurd hopt hne_p
      | some v0 =>
        obtain ⟨s0, hs0⟩ := histLatest_mem hopt
        exact ⟨s0, v0, hs0⟩
    obtain ⟨s0, v0, hmem0⟩ := hex_p
    obtain ⟨e, he, hek, _⟩ := mem_assocGet_imp hmem0
    have hsid_lt : (live[j]'hj).sid < st.nextSid := by rw [← hek]; exact (inv.hist_steps_p e he).1
    have hph_sz : ph.size = st.nextSid := by simp [ph]
    have hlt_ph : (live[j]'hj).sid < ph.size := by omega
    have hget_ph : ph[(live[j]'hj).sid]'hlt_ph =
        StaticYFast.build wE (assocGet (live[j]'hj).sid st.prevHist).reverse := by
      simp [ph]
    have hdesc_p : ((assocGet (live[j]'hj).sid st.prevHist).map Prod.fst).Pairwise (· > ·) := by
      have heq := assocGet_eq_of_nodup inv.hist_nodup_p he
      rw [hek] at heq; rw [heq]; exact (inv.hist_steps_p e he).2.1
    have hbd_p : ∀ q ∈ assocGet (live[j]'hj).sid st.prevHist, q.1 < 2 ^ wE := by
      intro q hq
      obtain ⟨e', he', _, hqe'⟩ := mem_assocGet_imp hq
      exact lt_of_le_of_lt ((inv.hist_steps_p e' he').2.2 q hqe').1 h2wE
    have hyf := yfast_pred_reverse_eq_histLatest hwE hdesc_p hbd_p step
    rw [querySlotHist_ret ph _ step hlt_ph, hget_ph, hyf, hrep_p]
  have hsep_strict : (live.map LiveSlot.sep).Pairwise (· < ·) := inv_t.sep_strict
  have hsep_mono : ∀ {i j : ℕ} (hi : i < live.length) (hj : j < live.length),
      i < j → (live[i]'hi).sep < (live[j]'hj).sep := fun hi hj hij =>
    sep_lt_of_lt hsep_strict hi hj hij
  have hfind_uniq : ∀ (i : ℕ) (hi : i < live.length),
      (live[i]'hi).sep ≤ b → (∀ hi1 : i + 1 < live.length, b < (live[i + 1]'hi1).sep) →
      i = idx := by
    intro i hi hle hgt
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hi1 : i + 1 < live.length := by omega
      have h1 := hgt hi1
      have h2 := sep_le_of_le hsep_strict hi1 hidx_lt (by omega)
      have h3 := hidx_iv.2.1
      omega
    · have hidx1 : idx + 1 < live.length := by omega
      have h1 := hidx_iv.2.2 hidx1
      have h2 := sep_le_of_le hsep_strict hidx1 hi (by omega)
      omega
  change (xFastPredSlot wEff xf ph step b).ret = some (live[idx]'hidx_lt).sid
  by_cases hb_lt : b < 2 ^ wEff
  · rw [xFastPredSlot_ret_of_lt xf ph step b hb_lt]
    dsimp only
    set f : ℕ → Bool := fun ℓ =>
      if ℓ ≤ wEff then (xFastSummaryAt wEff ℓ (b / 2 ^ (wEff - ℓ)) live).isSome else false
    rw [lowerBound_congr (g := f) (fun m _ hm => by
      have hm_le : m ≤ wEff := by omega
      simp only [hqx m hm_le, f, hm_le, ↓reduceIte])]
    have hsum_isSome : ∀ ℓ pref,
        (xFastSummaryAt wEff ℓ pref live).isSome ↔
          ∃ sl ∈ live, sl.sep / 2 ^ (wEff - ℓ) = pref := by
      intro ℓ pref
      unfold xFastSummaryAt
      set ms := live.filter fun sl => decide (sl.sep / 2 ^ (wEff - ℓ) = pref)
      cases hms : ms with
      | nil =>
        simp only [List.head?_nil, List.getLast?_nil, Option.isSome_none, Bool.false_eq_true,
          false_iff, not_exists, not_and]
        intro sl hsl heq
        have : sl ∈ ms := List.mem_filter.mpr ⟨hsl, by simp [heq]⟩
        rw [hms] at this; simp at this
      | cons a rest =>
        have hgl : (a :: rest).getLast?.isSome := by simp [List.getLast?_isSome]
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hgl
        simp only [List.head?_cons, hc, Option.isSome_some, true_iff]
        have ha : a ∈ ms := hms ▸ List.mem_cons_self
        exact ⟨a, (List.mem_filter.mp ha).1, by simpa using (List.mem_filter.mp ha).2⟩
    have hanti : ∀ m m', 0 ≤ m → m ≤ m' → m' < wEff + 1 → f m' = true → f m = true := by
      intro m m' _ hmm' hm' hfm'
      have hm_le : m ≤ wEff := by omega
      have hm'_le : m' ≤ wEff := by omega
      simp only [f, hm_le, hm'_le, ↓reduceIte, hsum_isSome] at hfm' ⊢
      obtain ⟨sl, hsl, hdiv'⟩ := hfm'
      refine ⟨sl, hsl, ?_⟩
      have hexp : wEff - m = (wEff - m') + (m' - m) := by omega
      rw [hexp, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv']
    have hspec := lowerBound_spec f hanti
    set r := lowerBound f 0 (wEff + 1)
    have hr_le : r ≤ wEff + 1 := by simpa using hspec.2.1
    have hf0 : f 0 = true := by
      simp only [f, Nat.zero_le, ↓reduceIte, Nat.sub_zero, hsum_isSome]
      have h0lt : 0 < live.length := List.length_pos_of_ne_nil inv_t.live_ne
      exact ⟨live[0]'h0lt, List.getElem_mem h0lt, by
        rw [inv_t.head_sep h0lt, Nat.zero_div, Nat.div_eq_of_lt hb_lt]⟩
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      have := hspec.2.2.2 0 (by omega) (by omega)
      rw [hf0] at this; exact Bool.noConfusion this
    have hr0_ne : r ≠ 0 := by omega
    simp only [hr0_ne, ↓reduceIte]
    set ℓ := r - 1
    have hℓ_le : ℓ ≤ wEff := by omega
    set p := b / 2 ^ (wEff - ℓ)
    have hℓ_true : f ℓ = true := hspec.2.2.1 ℓ (Nat.zero_le _) (by omega)
    simp only [f, hℓ_le, ↓reduceIte] at hℓ_true
    rw [hqx ℓ hℓ_le p]
    set ms := live.filter fun sl => decide (sl.sep / 2 ^ (wEff - ℓ) = p)
    have hms_ne : ms ≠ [] := by
      intro hnil
      have := hℓ_true
      unfold xFastSummaryAt at this
      change (match ms.head?, ms.getLast? with | some a, some c => _ | _, _ => none).isSome = true
        at this
      rw [hnil] at this; simp at this
    obtain ⟨aMin, restMin, hms_cons⟩ := List.exists_cons_of_ne_nil hms_ne
    have haMin : ms.head? = some aMin := by simp [hms_cons]
    obtain ⟨aMax, haMax⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hms_ne)
    have hsum_eq : xFastSummaryAt wEff ℓ p live =
        some (aMin.sep, aMin.sid, aMax.sep, aMax.sid) := by
      unfold xFastSummaryAt
      change (match ms.head?, ms.getLast? with | some a, some c => _ | _, _ => none) = _
      rw [haMin, haMax]
    rw [hsum_eq]
    have hms_sub : ∀ x ∈ ms, x ∈ live ∧ x.sep / 2 ^ (wEff - ℓ) = p := fun x hx =>
      ⟨(List.mem_filter.mp hx).1, by simpa using (List.mem_filter.mp hx).2⟩
    have haMin_ms : aMin ∈ ms := List.mem_of_head? haMin
    have haMax_ms : aMax ∈ ms := List.mem_of_getLast? haMax
    obtain ⟨iMin, hiMin, hgetMin⟩ := List.getElem_of_mem (hms_sub aMin haMin_ms).1
    obtain ⟨iMax, hiMax, hgetMax⟩ := List.getElem_of_mem (hms_sub aMax haMax_ms).1
    have hms_pw : (ms.map LiveSlot.sep).Pairwise (· < ·) := by
      have hsubl : ms.Sublist live := List.filter_sublist
      exact inv_t.sep_strict.sublist (hsubl.map LiveSlot.sep)
    have haMin_le : ∀ x ∈ ms, aMin.sep ≤ x.sep := by
      intro x hx
      cases hms_eq : ms with
      | nil => exact absurd hms_eq hms_ne
      | cons hd rest =>
        rw [hms_eq] at haMin hx hms_pw
        have hhd : hd = aMin := Option.some.inj haMin
        subst hhd
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp (by simpa using hms_pw)).1 x.sep
            (List.mem_map_of_mem hrest))
    have haMax_ge : ∀ x ∈ ms, x.sep ≤ aMax.sep := by
      intro x hx
      have hpw_rev : (ms.reverse.map LiveSlot.sep).Pairwise (· > ·) := by
        rw [List.map_reverse, List.pairwise_reverse]; simpa [gt_iff_lt] using hms_pw
      have hx_rev : x ∈ ms.reverse := List.mem_reverse.mpr hx
      obtain ⟨r', t', hr'⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hms_ne)
      have haMax_hd : ms.reverse.head? = some aMax := by
        rw [List.head?_reverse]; exact haMax
      rw [hr'] at haMax_hd hx_rev hpw_rev
      have heq_hd : r' = aMax := Option.some.inj haMax_hd
      subst heq_hd
      rcases List.mem_cons.mp hx_rev with rfl | hrest
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hpw_rev).1 x.sep
          (List.mem_map_of_mem hrest))
    dsimp only
    by_cases hℓ_eq : ℓ = wEff
    · simp only [hℓ_eq, ↓reduceIte]
      have hmax_sep : aMax.sep = b := by
        have h := (hms_sub aMax haMax_ms).2
        simp only [p, hℓ_eq, Nat.sub_self, pow_zero, Nat.div_one] at h
        exact h
      have hiMax_eq : iMax = idx := hfind_uniq iMax hiMax (by rw [hgetMax, hmax_sep]) fun hi1 => by
        rw [← hmax_sep, ← hgetMax]; exact hsep_mono hiMax hi1 (by omega)
      rw [← hgetMax]; simp only [hiMax_eq]
    · simp only [hℓ_eq, ↓reduceIte]
      have hℓ1_le : ℓ + 1 ≤ wEff := by omega
      have hℓ1_false : f (ℓ + 1) = false := hspec.2.2.2 (ℓ + 1) (by omega) (by omega)
      simp only [f, hℓ1_le, ↓reduceIte, Bool.eq_false_iff, ne_eq, hsum_isSome, not_exists,
        not_and] at hℓ1_false
      set d := wEff - (ℓ + 1)
      have hd1 : wEff - ℓ = d + 1 := by omega
      have hpow2 : 2 ^ (wEff - ℓ) = 2 ^ d * 2 := by rw [hd1, pow_succ]
      set qB := b / 2 ^ d
      have hqB_div : qB / 2 = p := by
        dsimp only [qB, p]; rw [hpow2, ← Nat.div_div_eq_div_mul]
      set bit := qB % 2
      have hqB_eq : qB = 2 * p + bit := by omega
      have hms_opp : ∀ x ∈ ms, x.sep / 2 ^ d = 2 * p + (1 - bit) := by
        intro x hx
        have hxp : x.sep / 2 ^ d / 2 = p := by
          rw [Nat.div_div_eq_div_mul, ← hpow2]; exact (hms_sub x hx).2
        have hne : x.sep / 2 ^ d ≠ qB := hℓ1_false x (hms_sub x hx).1
        omega
      by_cases hbit1 : bit = 1
      · simp only [hbit1, ↓reduceIte]
        have haMax_lt : aMax.sep < b := by
          have h1 := hms_opp aMax haMax_ms
          have h2 : aMax.sep / 2 ^ d < b / 2 ^ d := by omega
          by_contra hge
          have hle : b ≤ aMax.sep := by omega
          have := Nat.div_le_div_right (c := 2 ^ d) hle
          omega
        have hiMax_eq : iMax = idx := hfind_uniq iMax hiMax (by rw [hgetMax]; omega) fun hi1 => by
          by_contra hle
          have hnext_le : (live[iMax + 1]'hi1).sep ≤ b := by omega
          have hnext_p : (live[iMax + 1]'hi1).sep / 2 ^ (wEff - ℓ) = p := by
            have h1 := Nat.div_le_div_right (c := 2 ^ (wEff - ℓ))
              (le_of_lt (hsep_mono hiMax hi1 (by omega)))
            have h2 := Nat.div_le_div_right (c := 2 ^ (wEff - ℓ)) hnext_le
            rw [hgetMax, (hms_sub aMax haMax_ms).2] at h1
            omega
          have hnext_ms : live[iMax + 1]'hi1 ∈ ms :=
            List.mem_filter.mpr ⟨List.getElem_mem hi1, by simp [hnext_p]⟩
          have := haMax_ge _ hnext_ms
          have := hsep_mono hiMax hi1 (by omega)
          rw [hgetMax] at this
          omega
        rw [← hgetMax]; simp only [hiMax_eq]
      · simp only [hbit1, ↓reduceIte]
        have hbit0 : bit = 0 := by omega
        have hb_lt_aMin : b < aMin.sep := by
          have h1 := hms_opp aMin haMin_ms
          have h2 : b / 2 ^ d < aMin.sep / 2 ^ d := by omega
          by_contra hge
          have hle : aMin.sep ≤ b := by omega
          have := Nat.div_le_div_right (c := 2 ^ d) hle
          omega
        have hiMin_pos : 0 < iMin := by
          by_contra h0
          have hi0 : iMin = 0 := by omega
          have h0_sep := inv_t.head_sep (by omega : 0 < live.length)
          have : aMin.sep = 0 := by rw [← hgetMin]; simpa [hi0] using h0_sep
          omega
        have hprev_eq : iMin - 1 = idx := hfind_uniq (iMin - 1) (by omega) (by
          have hlt_min : (live[iMin - 1]'(by omega)).sep < aMin.sep := by
            rw [← hgetMin]; exact hsep_mono (by omega) hiMin (by omega)
          have hdiv_lt : (live[iMin - 1]'(by omega)).sep / 2 ^ (wEff - ℓ) < p := by
            have hle := Nat.div_le_div_right (c := 2 ^ (wEff - ℓ)) (le_of_lt hlt_min)
            rw [(hms_sub aMin haMin_ms).2] at hle
            by_contra hge
            have heq : (live[iMin - 1]'(by omega)).sep / 2 ^ (wEff - ℓ) = p := by omega
            have hmem_ms : live[iMin - 1]'(by omega) ∈ ms :=
              List.mem_filter.mpr ⟨List.getElem_mem _, by simp [heq]⟩
            have := haMin_le _ hmem_ms
            omega
          by_contra hgt
          have hle : b ≤ (live[iMin - 1]'(by omega)).sep := by omega
          have := Nat.div_le_div_right (c := 2 ^ (wEff - ℓ)) hle
          omega) (fun hi1 => by
            have h1 : iMin - 1 + 1 = iMin := by omega
            have hget : live[iMin - 1 + 1]'hi1 = aMin := by simp only [h1]; exact hgetMin
            rw [hget]; exact hb_lt_aMin)
        rw [← hgetMin, hph_eq iMin hiMin]
        simp only [hiMin_pos, ↓reduceDIte, hprev_eq]
  · rw [xFastPredSlot_ret_of_ge xf ph step b (Nat.not_lt.mp hb_lt), hqx 0 (Nat.zero_le _) 0]
    have hall0 : live.filter (fun sl => decide (sl.sep / 2 ^ (wEff - 0) = 0)) = live := by
      refine List.filter_eq_self.mpr fun sl hsl => ?_
      simp [Nat.div_eq_of_lt (inv_t.sep_bound sl hsl)]
    have h0lt : 0 < live.length := List.length_pos_of_ne_nil inv_t.live_ne
    have hhd : live.head? = some (live[0]'h0lt) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0lt]
    have hlast : live.getLast? = some (live[live.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    have hsum0 : xFastSummaryAt wEff 0 0 live =
        some ((live[0]'h0lt).sep, (live[0]'h0lt).sid,
          (live[live.length - 1]'(by omega)).sep, (live[live.length - 1]'(by omega)).sid) := by
      unfold xFastSummaryAt
      simp only [hall0, hhd, hlast]
    rw [hsum0]
    have hlast_idx : live.length - 1 = idx :=
      hfind_uniq (live.length - 1) (by omega)
        (le_of_lt (lt_of_lt_of_le (inv_t.sep_bound _ (List.getElem_mem _)) (by omega)))
        (fun hi1 => by omega)
    simp only [hlast_idx]

/-- Exact persistent predecessor and payload specification for `PersistentPred.build`. -/
theorem pred_build_spec {P : Type} {w wT : ℕ} (_hw : 1 ≤ w) (hwT : 1 ≤ wT)
    {events : List (SweepEvent P)}
    (hvalid : ValidEvents w events)
    (hmono : (events.map SweepEvent.time).Pairwise (· ≤ ·))
    (hbdT : ∀ e ∈ events, e.time < 2 ^ wT) (t b : ℕ) :
    let step := stepAtTime events t
    let act := activeKeysAt events step
    (∀ y p, ((build w wT events).pred t b).ret = some (y, p) ↔
      y ∈ act ∧ y ≤ b ∧ (∀ z ∈ act, z ≤ b → z ≤ y) ∧
        activePayloadAt events step y = some p) ∧
    (((build w wT events).pred t b).ret = none ↔ ∀ z ∈ act, b < z) := by
  dsimp only
  set E := events.length
  set wEff := max w 4
  have hwEff : 4 ≤ wEff := le_max_right w 4
  set wE := Nat.log 2 (E + 1) + 1
  have hwE : 1 ≤ wE := by omega
  have h2wE : E < 2 ^ wE :=
    lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (E + 1))
  have hvalidEff : ValidEvents wEff events := validEvents_wEff hvalid
  set step := stepAtTime events t
  have hstep_le : step ≤ E := stepAtTime_le events t
  set act := activeKeysAt events step
  rw [pred_ret_eq, build_timeToStep, build_payloadDict]
  dsimp only
  have hts_eq :
      (((StaticYFast.build wT (buildTimeSteps events)).pred t).ret.map Prod.snd).getD 0 = step :=
    timeToStep_pred_eq hwT hmono hbdT t
  rw [hts_eq]
  by_cases hstep0 : step = 0
  · have hact0 : act = [] := by simp [act, hstep0, activeKeysAt_zero]
    simp only [hstep0, ↓reduceIte, hact0]
    refine ⟨fun y p => by simp, by simp⟩
  · simp only [hstep0, ↓reduceIte]
    have hcore_spec :
        (∀ y, (predKey (build w wT events).core step b).ret = some y ↔
          y ∈ act ∧ y ≤ b ∧ ∀ z ∈ act, z ≤ b → z ≤ y) ∧
        ((predKey (build w wT events).core step b).ret = none ↔ ∀ z ∈ act, b < z) := by
      by_cases hsmall : E ≤ 4 * wEff
      · rw [build_core_of_le hsmall, predKey_small]
        obtain ⟨hkpw, _, _, hspw, hsall, hrep⟩ := buildSmallEpochLog_spec events
        have hspec := EpochBucket.pred_build_spec hkpw hspw
          (fun p hp => (hsall p hp).2) step b
        rw [hrep step hstep_le] at hspec
        exact hspec
      · rw [build_core_of_gt (Nat.lt_of_not_ge hsmall)]
        dsimp only
        set st := runSweep wEff events
        have inv : SweepInv wEff events E st := runSweep_inv hwEff hvalidEff
        have inv_t : SweepInv wEff events step (runSweepPrefix wEff events step) :=
          runSweepPrefix_inv hwEff hvalidEff step hstep_le
        set live := (runSweepPrefix wEff events step).live
        set ebs := (st.epochs.map EpochBucket.build).toArray
        set eh := ((List.range st.nextSid).map fun sid =>
          StaticYFast.build wE (assocGet sid st.epochHist).reverse).toArray
        set ph := ((List.range st.nextSid).map fun sid =>
          StaticYFast.build wE (assocGet sid st.prevHist).reverse).toArray
        set xf := (st.xFastLogs.map fun lvl =>
          StaticDict.build (2 ^ wEff)
            (lvl.map fun p => (p.1, StaticYFast.build wE p.2.reverse))).toArray
        set idx := findSlotIdx live b
        have hidx_spec : idx < live.length ∧ InSlotInterval live idx b :=
          findSlotIdx_spec inv_t.live_ne inv_t.head_sep b
        obtain ⟨hidx_lt, hidx_iv⟩ := hidx_spec
        have hsep_strict : (live.map LiveSlot.sep).Pairwise (· < ·) := inv_t.sep_strict
        have hpart_bounds : ∀ (j : ℕ) (hj : j < live.length),
            ∀ k ∈ (live[j]'hj).active, InSlotInterval live j k := inv_t.partition_bounds
        have hhead_sep : ∀ h0 : 0 < live.length, (live[0]'h0).sep = 0 := inv_t.head_sep
        have hslot : (xFastPredSlot wEff xf ph step b).ret = some (live[idx]'hidx_lt).sid :=
          xFastPredSlot_build_eq hwEff hvalidEff step hstep_le b
        have heh_slot : ∀ sl ∈ live,
            (querySlotHist eh sl.sid step).ret = some sl.ebid ∧
              ∃ (he : sl.ebid < st.epochs.length),
                histLatest (st.epochs[sl.ebid]'he).snaps step = some sl.active := by
          intro sl hsl
          obtain ⟨he_old, he_lt, hsn⟩ := (inv.hist_replay step hstep_le).1 sl hsl
          obtain ⟨s0, hs0⟩ := histLatest_mem he_old
          obtain ⟨e, he, hek, _⟩ := mem_assocGet_imp hs0
          have hsid_lt : sl.sid < st.nextSid := by rw [← hek]; exact (inv.hist_steps_e e he).1
          have heh_sz : eh.size = st.nextSid := by simp [eh]
          have hlt_eh : sl.sid < eh.size := by omega
          have hget_eh : eh[sl.sid]'hlt_eh =
              StaticYFast.build wE (assocGet sl.sid st.epochHist).reverse := by simp [eh]
          have hdesc_e : ((assocGet sl.sid st.epochHist).map Prod.fst).Pairwise (· > ·) := by
            have heq := assocGet_eq_of_nodup inv.hist_nodup_e he
            rw [hek] at heq; rw [heq]; exact (inv.hist_steps_e e he).2.1
          have hbd_e : ∀ q ∈ assocGet sl.sid st.epochHist, q.1 < 2 ^ wE := fun q hq => by
            obtain ⟨e', he', _, hqe'⟩ := mem_assocGet_imp hq
            exact lt_of_le_of_lt ((inv.hist_steps_e e' he').2.2 q hqe').1 h2wE
          have hyf := yfast_pred_reverse_eq_histLatest hwE hdesc_e hbd_e step
          refine ⟨?_, ⟨he_lt, hsn⟩⟩
          rw [querySlotHist_ret eh _ step hlt_eh, hget_eh, hyf, he_old]
        have hph_slot : ∀ (j : ℕ) (hj : j < live.length),
            (querySlotHist ph (live[j]'hj).sid step).ret =
              if h0 : 0 < j then some (some (live[j - 1]'(by omega)).sid) else some none := by
          intro j hj
          have hrep_p := (inv.hist_replay step hstep_le).2.1 j hj
          have hne_p : histLatest (assocGet (live[j]'hj).sid st.prevHist) step ≠ none := by
            rw [hrep_p]; split_ifs <;> simp
          have hex_p : ∃ s0 v0, (s0, v0) ∈ assocGet (live[j]'hj).sid st.prevHist := by
            cases hopt : histLatest (assocGet (live[j]'hj).sid st.prevHist) step with
            | none => exact absurd hopt hne_p
            | some v0 => obtain ⟨s0, hs0⟩ := histLatest_mem hopt; exact ⟨s0, v0, hs0⟩
          obtain ⟨s0, _, hs0⟩ := hex_p
          obtain ⟨e, he, hek, _⟩ := mem_assocGet_imp hs0
          have hsid_lt : (live[j]'hj).sid < st.nextSid := by
            rw [← hek]; exact (inv.hist_steps_p e he).1
          have hph_sz : ph.size = st.nextSid := by simp [ph]
          have hlt_ph : (live[j]'hj).sid < ph.size := by omega
          have hget_ph : ph[(live[j]'hj).sid]'hlt_ph =
              StaticYFast.build wE (assocGet (live[j]'hj).sid st.prevHist).reverse := by simp [ph]
          have hdesc_p :
              ((assocGet (live[j]'hj).sid st.prevHist).map Prod.fst).Pairwise (· > ·) := by
            have heq := assocGet_eq_of_nodup inv.hist_nodup_p he
            rw [hek] at heq; rw [heq]; exact (inv.hist_steps_p e he).2.1
          have hbd_p : ∀ q ∈ assocGet (live[j]'hj).sid st.prevHist, q.1 < 2 ^ wE := fun q hq => by
            obtain ⟨e', he', _, hqe'⟩ := mem_assocGet_imp hq
            exact lt_of_le_of_lt ((inv.hist_steps_p e' he').2.2 q hqe').1 h2wE
          have hyf := yfast_pred_reverse_eq_histLatest hwE hdesc_p hbd_p step
          rw [querySlotHist_ret ph _ step hlt_ph, hget_ph, hyf, hrep_p]
        have hmem_act_iff : ∀ z, z ∈ act ↔ ∃ (j : ℕ) (hj : j < live.length),
            z ∈ (live[j]'hj).active := by
          intro z
          rw [show act = (live.map LiveSlot.active).flatten from inv_t.partition_flatten.symm,
            List.mem_flatten]
          constructor
          · rintro ⟨as, has, hzas⟩
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp has
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
            exact ⟨j, hj, hzas⟩
          · rintro ⟨j, hj, hz⟩
            exact ⟨(live[j]'hj).active, List.mem_map_of_mem (List.getElem_mem hj), hz⟩
        have hgt_idx_gt_b : ∀ (j : ℕ) (hj : j < live.length), idx < j →
            ∀ z ∈ (live[j]'hj).active, b < z := by
          intro j hj hlt z hz
          have hpb := inv_t.partition_bounds j hj z hz
          have hi1 : idx + 1 < live.length := by omega
          exact lt_of_lt_of_le (hidx_iv.2.2 hi1)
            (le_trans (sep_le_of_le inv_t.sep_strict hi1 hj (by omega)) hpb.2.1)
        have hlt_slot_lt : ∀ {j₁ j₂ : ℕ} (hj₁ : j₁ < live.length) (hj₂ : j₂ < live.length),
            j₁ < j₂ → ∀ z₁ ∈ (live[j₁]'hj₁).active, ∀ z₂ ∈ (live[j₂]'hj₂).active, z₁ < z₂ := by
          intro j₁ j₂ hj₁ hj₂ hlt z₁ hz₁ z₂ hz₂
          have hpb1 := inv_t.partition_bounds j₁ hj₁ z₁ hz₁
          have hpb2 := inv_t.partition_bounds j₂ hj₂ z₂ hz₂
          have hj1' : j₁ + 1 < live.length := by omega
          exact lt_of_lt_of_le (hpb1.2.2 hj1')
            (le_trans (sep_le_of_le inv_t.sep_strict hj1' hj₂ (by omega)) hpb2.2.1)
        set sl := live[idx]'hidx_lt
        obtain ⟨heh_sl, heb_lt, hsn_sl⟩ := heh_slot sl (List.getElem_mem hidx_lt)
        have hebs_sz : ebs.size = st.epochs.length := by simp [ebs]
        have heb_sz : sl.ebid < ebs.size := by omega
        have hget_eb : ebs[sl.ebid]'heb_sz = EpochBucket.build (st.epochs[sl.ebid]'heb_lt) := by
          simp [ebs]
        have hev_sl := inv.all_epochs_valid _ (List.getElem_mem heb_lt)
        have hpred_sl := EpochBucket.pred_build_spec hev_sl.1 hev_sl.2.2.2.1
          (fun p hp => (hev_sl.2.2.2.2 p hp).2.2) step b
        rw [hsn_sl] at hpred_sl
        have hpk_unfold := predKey_large_ret_of_slot (wE := wE) hslot heh_sl heb_sz
        rw [hget_eb] at hpk_unfold
        change (∀ y, (predKey (.large wEff wE ebs eh ph xf) step b).ret = some y ↔ _) ∧
          ((predKey (.large wEff wE ebs eh ph xf) step b).ret = none ↔ _)
        rw [hpk_unfold]
        cases hres_sl : ((EpochBucket.build (st.epochs[sl.ebid]'heb_lt)).pred step b).ret with
        | some y =>
          obtain ⟨hy_mem, hy_le, hy_max⟩ := (hpred_sl.1 y).mp hres_sl
          have hy_act : y ∈ act := (hmem_act_iff y).mpr ⟨idx, hidx_lt, hy_mem⟩
          have hy_best : ∀ z ∈ act, z ≤ b → z ≤ y := by
            intro z hz hzb
            obtain ⟨j, hj, hzj⟩ := (hmem_act_iff z).mp hz
            rcases lt_trichotomy j idx with hlt | rfl | hgt
            · exact le_of_lt (hlt_slot_lt hj hidx_lt hlt z hzj y hy_mem)
            · exact hy_max z hzj hzb
            · have := hgt_idx_gt_b j hj hgt z hzj; omega
          refine ⟨fun y' => ?_, ?_⟩
          · constructor
            · intro h; obtain rfl := Option.some.inj h; exact ⟨hy_act, hy_le, hy_best⟩
            · rintro ⟨hy'_act, hy'_le, hy'_best⟩
              have h1 := hy_best y' hy'_act hy'_le
              have h2 := hy'_best y hy_act hy_le
              exact congrArg some (le_antisymm h2 h1)
          · simp only [reduceCtorEq, false_iff, not_forall, not_lt]
            exact ⟨y, hy_act, hy_le⟩
        | none =>
          have hno_sl : ∀ z ∈ sl.active, b < z := hpred_sl.2.mp hres_sl
          rw [show sl.sid = (live[idx]'hidx_lt).sid from rfl, hph_slot idx hidx_lt]
          by_cases hidx_pos : 0 < idx
          · simp only [hidx_pos, ↓reduceDIte]
            set slP := live[idx - 1]'(by omega)
            obtain ⟨heh_P, hebP_lt, hsn_P⟩ := heh_slot slP (List.getElem_mem _)
            have hebP_sz : slP.ebid < ebs.size := by omega
            have hget_ebP : ebs[slP.ebid]'hebP_sz =
                EpochBucket.build (st.epochs[slP.ebid]'hebP_lt) := by simp [ebs]
            have hev_P := inv.all_epochs_valid _ (List.getElem_mem hebP_lt)
            have hmax_P := EpochBucket.maxKey_build_spec hev_P.1 hev_P.2.2.2.1
              (fun p hp => (hev_P.2.2.2.2 p hp).2.2) step
            rw [hsn_P] at hmax_P
            simp only [heh_P, hebP_sz, ↓reduceDIte, hget_ebP]
            have hP_lt_b : ∀ z ∈ slP.active, z < b := fun z hz => by
              have hpb := hpart_bounds (idx - 1) (by omega) z hz
              have h1 : idx - 1 + 1 = idx := by omega
              have h2 := hpb.2.2 (by omega)
              have hget_idx : live[idx - 1 + 1]'(by omega) = sl := by
                change live[idx - 1 + 1]'(by omega) = live[idx]'hidx_lt; simp [h1]
              rw [hget_idx] at h2
              exact lt_of_lt_of_le h2 hidx_iv.2.1
            cases hres_P : ((EpochBucket.build (st.epochs[slP.ebid]'hebP_lt)).maxKey step).ret with
            | some y =>
              obtain ⟨hy_mem, hy_max⟩ := (hmax_P.1 y).mp hres_P
              have hy_act : y ∈ act := (hmem_act_iff y).mpr ⟨idx - 1, by omega, hy_mem⟩
              have hy_le : y ≤ b := le_of_lt (hP_lt_b y hy_mem)
              have hy_best : ∀ z ∈ act, z ≤ b → z ≤ y := by
                intro z hz hzb
                obtain ⟨j, hj, hzj⟩ := (hmem_act_iff z).mp hz
                by_cases hj1 : j < idx - 1
                · exact le_of_lt (hlt_slot_lt hj (by omega) hj1 z hzj y hy_mem)
                · by_cases hj2 : j = idx - 1
                  · subst hj2; exact hy_max z hzj
                  · by_cases hj3 : j = idx
                    · subst hj3; have := hno_sl z hzj; omega
                    · have := hgt_idx_gt_b j hj (by omega) z hzj; omega
              refine ⟨fun y' => ?_, ?_⟩
              · constructor
                · intro h; obtain rfl := Option.some.inj h; exact ⟨hy_act, hy_le, hy_best⟩
                · rintro ⟨hy'_act, hy'_le, hy'_best⟩
                  have h1 := hy_best y' hy'_act hy'_le
                  have h2 := hy'_best y hy_act hy_le
                  exact congrArg some (le_antisymm h2 h1)
              · simp only [reduceCtorEq, false_iff, not_forall, not_lt]
                exact ⟨y, hy_act, hy_le⟩
            | none =>
              have hP_nil : slP.active = [] := hmax_P.2.mp hres_P
              have hidx1 : idx - 1 = 0 := by
                by_contra hne0
                have hsep_pos : 0 < slP.sep := by
                  have h0sep := hhead_sep (by omega : 0 < live.length)
                  have hlt_sep := sep_lt_of_lt hsep_strict (by omega : 0 < live.length) (by omega)
                    (by omega : 0 < idx - 1)
                  change 0 < (live[idx - 1]'(by omega)).sep
                  omega
                exact inv_t.nonhead_nonempty slP (List.getElem_mem _) hsep_pos hP_nil
              have hno_all : ∀ z ∈ act, b < z := by
                intro z hz
                obtain ⟨j, hj, hzj⟩ := (hmem_act_iff z).mp hz
                by_cases hj0 : j = 0
                · subst hj0
                  have : live[0]'hj = slP := by
                    change live[0]'hj = live[idx - 1]'(by omega); simp [hidx1]
                  rw [this, hP_nil] at hzj; simp at hzj
                · by_cases hj_idx : j = idx
                  · subst hj_idx; exact hno_sl z hzj
                  · exact hgt_idx_gt_b j hj (by omega) z hzj
              refine ⟨fun y' => ?_, by simp only [true_iff]; exact hno_all⟩
              simp only [reduceCtorEq, false_iff, not_and]
              intro hy' hle; have := hno_all y' hy'; omega
          · simp only [hidx_pos, ↓reduceDIte]
            have hidx0 : idx = 0 := by omega
            have hno_all : ∀ z ∈ act, b < z := by
              intro z hz
              obtain ⟨j, hj, hzj⟩ := (hmem_act_iff z).mp hz
              by_cases hj0 : j = 0
              · subst hj0
                have : live[0]'hj = sl := by
                  change live[0]'hj = live[idx]'hidx_lt; simp [hidx0]
                rw [this] at hzj; exact hno_sl z hzj
              · exact hgt_idx_gt_b j hj (by omega) z hzj
            refine ⟨fun y' => ?_, by simp only [true_iff]; exact hno_all⟩
            simp only [reduceCtorEq, false_iff, not_and]
            intro hy' hle; have := hno_all y' hy'; omega
    -- Step B: combine `core.predKey` with `payloadDict`
    obtain ⟨hpl_nd, _, _, _, hpl_val, hpl_rep⟩ := buildPayloadLogs_spec hvalidEff.1 (fun _ : P => 0)
    set pLogs := buildPayloadLogs events
    set pEntries := pLogs.map fun e => (e.1, StaticYFast.build wE e.2.reverse)
    have hpnd_ent : (pEntries.map Prod.fst).Nodup := by
      simpa [pEntries, Function.comp_def] using hpl_nd
    have hpbd_ent : ∀ e ∈ pEntries, e.1 < 2 ^ wEff := by
      intro e he; simp only [pEntries, List.mem_map] at he
      obtain ⟨q, hq, rfl⟩ := he; exact (hpl_val q hq).1
    have hpay_eq : ∀ y,
        (match ((StaticDict.build (2 ^ wEff) pEntries).lookup y).ret with
        | none => none
        | some trie =>
          match (trie.pred step).ret with
          | some (_, some p) => some (y, p)
          | _ => none) =
        (activePayloadAt events step y).map (fun p => (y, p)) := by
      intro y
      rw [StaticDict.lookup_build_eq hpnd_ent hpbd_ent y, ← hpl_rep step hstep_le y]
      cases hfind : pEntries.find? (fun e => decide (e.1 = y)) with
      | none =>
        simp only [Option.map_none]
        have hno : ∀ e ∈ pLogs, e.1 ≠ y := by
          intro e he heq
          have hmem : (e.1, StaticYFast.build wE e.2.reverse) ∈ pEntries :=
            List.mem_map.mpr ⟨e, he, rfl⟩
          have := List.find?_eq_none.mp hfind _ hmem
          simp [heq] at this
        rw [assocGet_eq_nil_of_forall_ne hno]; rfl
      | some e =>
        simp only [Option.map_some]
        have he_mem := List.mem_of_find?_eq_some hfind
        have he_key : e.1 = y := by simpa using List.find?_some hfind
        simp only [pEntries, List.mem_map] at he_mem
        obtain ⟨q, hq, rfl⟩ := he_mem
        dsimp only at he_key
        have hget_q : assocGet y pLogs = q.2 := by
          rw [← he_key]; exact assocGet_eq_of_nodup hpl_nd hq
        have hyf := yfast_pred_reverse_eq_histLatest hwE (hpl_val q hq).2.1
          (fun r hr => lt_of_le_of_lt ((hpl_val q hq).2.2 r hr) h2wE) step
        rw [hget_q, ← hyf]
        cases ((StaticYFast.build wE q.2.reverse).pred step).ret with
        | none => rfl
        | some r => rcases r with ⟨_, o⟩; cases o <;> rfl
    cases hk : (predKey _ step b).ret with
    | none =>
      have hno := hcore_spec.2.mp hk
      refine ⟨fun y p => ?_, ⟨fun _ => hno, fun _ => rfl⟩⟩
      simp only [reduceCtorEq, false_iff, not_and]
      intro hy hle; have := hno y hy; omega
    | some y =>
      obtain ⟨hy_act, hy_le, hy_best⟩ := (hcore_spec.1 y).mp hk
      have hpay_some : (activePayloadAt events step y).isSome :=
        (activePayloadAt_isSome_iff hstep_le y).mpr hy_act
      obtain ⟨p0, hp0⟩ := Option.isSome_iff_exists.mp hpay_some
      have hret_final :
          (match ((StaticDict.build (2 ^ wEff) pEntries).lookup y).ret with
          | none => none
          | some trie =>
            match (trie.pred step).ret with
            | some (_, some p) => some (y, p)
            | _ => none) = some (y, p0) := by
        rw [hpay_eq y, hp0]; rfl
      change (∀ y' p', (match ((StaticDict.build (2 ^ wEff) pEntries).lookup y).ret with
            | none => none
            | some trie =>
              match (trie.pred step).ret with
              | some (_, some p) => some (y, p)
              | _ => none) = some (y', p') ↔ _) ∧
        ((match ((StaticDict.build (2 ^ wEff) pEntries).lookup y).ret with
            | none => none
            | some trie =>
              match (trie.pred step).ret with
              | some (_, some p) => some (y, p)
              | _ => none) = none ↔ _)
      rw [hret_final]
      refine ⟨fun y' p' => ?_, ?_⟩
      · constructor
        · intro h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨hy_act, hy_le, hy_best, hp0⟩
        · rintro ⟨hy'_act, hy'_le, hy'_best, hp'⟩
          have hy_eq : y' = y := by
            have h1 := hy_best y' hy'_act hy'_le
            have h2 := hy'_best y hy_act hy_le
            omega
          subst hy_eq
          rw [hp0] at hp'
          obtain rfl := Option.some.inj hp'
          rfl
      · simp only [reduceCtorEq, false_iff, not_forall, not_lt]
        exact ⟨y, hy_act, hy_le⟩

end PersistentPred

end Papers.arxiv_2410_00209
