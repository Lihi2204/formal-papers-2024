module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Canh V. Pham, "Enhanced Deterministic
   Approximation Algorithm for Non-monotone Submodular Maximization under Knapsack Constraint
   with Linear Query Complexity", arXiv:2405.12252, https://arxiv.org/abs/2405.12252. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12252.Algorithm
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace Helpers and Small-Cost Regime Analysis (Lemma 1)

This module formalizes the trace-prefix helper lemmas and **Lemma 1 (`lem:r-small`,
`main.tex:273-429`)** of Canh V. Pham, *Enhanced Deterministic Approximation Algorithm for
Non-monotone Submodular Maximization under Knapsack Constraint with Linear Query Complexity*
(`arXiv:2405.12252`): when the maximum-cost element `r ∈ O` satisfies `c r < (1 - \epsilon') B`,
repaired Algorithm 1 (`\EDL^+`, which includes the best singleton `{e*}` in the final candidate
maximum so `f {r} ≤ f S`) achieves `f O ≤ (5 + \epsilon) f S`.

The proof repairs two proof-level gaps in `main.tex:300` (splitting `O' \ Y^q` at `ev_y.xBefore`)
and `main.tex:403` (keeping `O ∩ X` and `X^{t+1} \ O'` disjoint by casing on `r ∈ X^{t+1}`)
without strengthening any theorem hypothesis.

## Main results

* `Papers.arxiv_2405_12252.lemma_r_small_of_trace`: Lemma 1 (`lem:r-small`) parameterized by
  any Step-2 execution trace with `M ≤ f O ≤ 19 M` and `f {r} ≤ S_val`.
* `Papers.arxiv_2405_12252.lemma_r_small`: Lemma 1 (`lem:r-small`) for repaired Algorithm 1
  (`edl`).
-/

public section

open Cslib.Algorithms.Lean.Submodular

namespace Papers.arxiv_2405_12252

section TraceHelpers

variable {α : Type*} [DecidableEq α]

/-- Sum of `marginalGain` along `xListOf st.events` over a subset `A ⊆ X^{idx+1}` bounded below
by `modularSum c A * θ_{ev.iter}`. -/
private theorem sum_gain_prefix_ge_mul_threshold
    {f : Finset α → ℝ} {c : α → ℝ} {M B ε : ℝ} {V : Finset α} {k : ℕ} {st : EDLState α}
    (htr : EDLTraceSpec f c M B ε V k st)
    (hc_pos : ∀ e ∈ V, 0 < c e) (hM : 0 ≤ M) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    {idx : ℕ} (hidx : idx < st.events.length) (hside : st.events[idx].side = .left)
    {A : Finset α} (hA : A ⊆ insert st.events[idx].elem st.events[idx].xBefore) :
    modularSum c A * edlThreshold M B ε st.events[idx].iter ≤
      ∑ e ∈ A, marginalGain f (beforeSet (xListOf st.events) e) e := by
  rw [modularSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  have he_mem : e = st.events[idx].elem ∨ e ∈ st.events[idx].xBefore :=
    Finset.mem_insert.mp (hA he)
  have hterm : ∃ (ie : ℕ) (hie : ie < st.events.length),
      ie ≤ idx ∧ st.events[ie].elem = e ∧ st.events[ie].side = .left := by
    rcases he_mem with rfl | he_bef
    · exact ⟨idx, hidx, le_rfl, rfl, hside⟩
    · rw [(htr.snapshots idx hidx).1, List.mem_toFinset, mem_xListOf_iff] at he_bef
      obtain ⟨ev, hev_take, hs, hev_eq⟩ := he_bef
      obtain ⟨ie, hie_take, rfl⟩ := List.getElem_of_mem hev_take
      have hie_lt_idx : ie < idx := by simp at hie_take; omega
      have hie_len : ie < st.events.length := Nat.lt_trans hie_lt_idx hidx
      have hget : (st.events.take idx)[ie] = st.events[ie] := by simp
      rw [hget] at hev_eq hs
      exact ⟨ie, hie_len, hie_lt_idx.le, hev_eq, hs⟩
  obtain ⟨ie, hie, hie_le, helem, hside_e⟩ := hterm
  have hbef := htr.beforeSet_eq_xBefore hie hside_e
  rw [helem] at hbef
  rw [hbef]
  have hspec := (htr.left_spec st.events[ie] (List.getElem_mem hie) hside_e).1
  rw [helem] at hspec
  have hiter_le : st.events[ie].iter ≤ st.events[idx].iter := by
    rcases eq_or_lt_of_le hie_le with rfl | hlt
    · exact le_rfl
    · have hp := List.pairwise_iff_getElem.mp htr.iter_mono ie idx
        (by simpa using hie) (by simpa using hidx) hlt
      simpa using hp
  have hth_le : edlThreshold M B ε st.events[idx].iter ≤ edlThreshold M B ε st.events[ie].iter :=
    edlThreshold_antitone hM hB hε0 hε1 hiter_le
  have heV : e ∈ V := by
    apply htr.subX
    rw [htr.setX_eq, List.mem_toFinset, mem_xListOf_iff]
    exact ⟨st.events[ie], List.getElem_mem hie, hside_e, helem⟩
  exact (mul_le_mul_of_nonneg_left hth_le (hc_pos e heV).le).trans hspec

/-- Sum of `marginalGain` along `xListOf st.events` over `xAfterIter st.events j` is at least
`modularSum c (xAfterIter st.events j) * θ_j`. -/
theorem val_xAfterIter_ge_mul_threshold
    {f : Finset α → ℝ} (h0 : f ∅ = 0)
    {c : α → ℝ} {M B ε : ℝ} {V : Finset α} {k : ℕ} {st : EDLState α}
    (htr : EDLTraceSpec f c M B ε V k st)
    (hc_pos : ∀ e ∈ V, 0 < c e) (hM : 0 ≤ M) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (j : ℕ) :
    modularSum c (xAfterIter st.events j) * edlThreshold M B ε j ≤ f (xAfterIter st.events j) := by
  obtain ⟨m, hm⟩ := htr.xAfterIter_eq_take j
  have hnd_take : ((xListOf st.events).take m).Nodup := htr.xList_nodup.take
  have hsum_eq : f (xAfterIter st.events j) =
      ∑ e ∈ xAfterIter st.events j, marginalGain f (beforeSet (xListOf st.events) e) e := by
    rw [hm, ← sum_marginalGain_beforeSet_eq f h0 hnd_take]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [beforeSet_take_eq (List.mem_toFinset.mp he)]
  rw [hsum_eq, modularSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨ev, hev_mem, hside, hiter_le, rfl⟩ := mem_xAfterIter_iff.mp he
  obtain ⟨ie, hie, rfl⟩ := List.getElem_of_mem hev_mem
  have hbef := htr.beforeSet_eq_xBefore hie hside
  rw [hbef]
  have hspec := (htr.left_spec st.events[ie] (List.getElem_mem hie) hside).1
  have hth_le : edlThreshold M B ε j ≤ edlThreshold M B ε st.events[ie].iter :=
    edlThreshold_antitone hM hB hε0 hε1 hiter_le
  have heV : st.events[ie].elem ∈ V := by
    apply htr.subX
    rw [htr.setX_eq, List.mem_toFinset, mem_xListOf_iff]
    exact ⟨st.events[ie], List.getElem_mem hie, hside, rfl⟩
  exact (mul_le_mul_of_nonneg_left hth_le (hc_pos _ heV).le).trans hspec

/-- If `modularSum c st.setX + c r > B`, there exists a first threshold-crossing `left` event
`idx` (corresponding to `x_{t+1}` in `main.tex:264`) such that `c(ev.xBefore) + c r ≤ B` and
`B < c(insert ev.elem ev.xBefore) + c r`. -/
theorem exists_first_exceed_left
    {f : Finset α → ℝ} {c : α → ℝ} {M B ε : ℝ} {V : Finset α} {k : ℕ} {st : EDLState α}
    (htr : EDLTraceSpec f c M B ε V k st)
    {r : α} (hcr_le : c r ≤ B) (hgt : B < modularSum c st.setX + c r) :
    ∃ (idx : ℕ) (hidx : idx < st.events.length),
      st.events[idx].side = .left ∧
      modularSum c st.events[idx].xBefore + c r ≤ B ∧
      B < modularSum c (insert st.events[idx].elem st.events[idx].xBefore) + c r ∧
      (∃ m : ℕ, st.events[idx].xBefore = ((xListOf st.events).take m).toFinset ∧
        insert st.events[idx].elem st.events[idx].xBefore =
          ((xListOf st.events).take (m + 1)).toFinset) := by
  classical
  set xL := xListOf st.events
  have hex : ∃ n : ℕ, B < modularSum c (xL.take n).toFinset + c r :=
    ⟨xL.length, by simpa [xL, ← htr.setX_eq] using hgt⟩
  let n := Nat.find hex
  have hn_gt : B < modularSum c (xL.take n).toFinset + c r := Nat.find_spec hex
  have hn_ne0 : n ≠ 0 := by
    intro h0
    rw [h0] at hn_gt
    simp [modularSum] at hn_gt
    linarith
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne0
  have ht_le : modularSum c (xL.take t).toFinset + c r ≤ B :=
    le_of_not_gt (Nat.find_min hex (by omega))
  have ht_lt : t < xL.length := by
    by_contra hge
    have hle : xL.length ≤ t := Nat.le_of_not_lt hge
    have htake : xL.take t = xL := List.take_of_length_le hle
    rw [htake, ← htr.setX_eq] at ht_le
    linarith
  have hxt_mem : xL[t] ∈ st.setX := by
    rw [htr.setX_eq, List.mem_toFinset]
    exact List.getElem_mem ht_lt
  obtain ⟨idx, hidx, helem, hside⟩ := htr.exists_left_event hxt_mem
  have hbef_eq_take : beforeSet xL xL[t] = (xL.take t).toFinset := by
    set e0 := xL[t]
    have hsplit : xL = xL.take t ++ e0 :: xL.drop (t + 1) := by
      have h1 := (List.take_append_drop t xL).symm
      rwa [List.drop_eq_getElem_cons ht_lt] at h1
    have hnd := htr.xList_nodup
    change xL.Nodup at hnd
    rw [hsplit] at hnd
    have hnot : e0 ∉ xL.take t := fun hm =>
      (List.nodup_append.mp hnd).2.2 _ hm _ List.mem_cons_self rfl
    conv_lhs => rw [hsplit]
    rw [beforeSet_append_right hnot, beforeSet_cons_eq, Finset.union_empty]
  have hxBefore_eq : st.events[idx].xBefore = (xL.take t).toFinset := by
    have h1 := htr.beforeSet_eq_xBefore hidx hside
    rw [helem] at h1
    exact h1.symm.trans hbef_eq_take
  have hins_eq :
      insert st.events[idx].elem st.events[idx].xBefore = (xL.take (t + 1)).toFinset := by
    rw [helem, hxBefore_eq, List.take_succ_eq_append_getElem ht_lt]
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      Finset.union_insert, Finset.union_empty]
  refine ⟨idx, hidx, hside, ?_, ?_, ⟨t, hxBefore_eq, hins_eq⟩⟩
  · rwa [hxBefore_eq]
  · simpa [hins_eq, ht] using hn_gt

/-- Value of any prefix of `xListOf st.events` is at most `f st.setX`. -/
theorem val_prefix_le_setX
    {f : Finset α → ℝ} {c : α → ℝ} {M B ε : ℝ} {V : Finset α} {k : ℕ} {st : EDLState α}
    (htr : EDLTraceSpec f c M B ε V k st)
    (hc_pos : ∀ e ∈ V, 0 < c e) (hM : 0 ≤ M) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (m : ℕ) :
    f ((xListOf st.events).take m).toFinset ≤ f st.setX := by
  rw [htr.setX_eq]
  exact prefix_value_le_full f htr.xList_nodup (htr.xList_gain_nonneg hc_pos hM hB hε0 hε1) m

/-- For any event index `idx`, `ev.yBefore` is a prefix of `yListOf st.events`, so
`f ev.yBefore ≤ f st.setY`. -/
private theorem val_yBefore_le_setY
    {f : Finset α → ℝ} {c : α → ℝ} {M B ε : ℝ} {V : Finset α} {k : ℕ} {st : EDLState α}
    (htr : EDLTraceSpec f c M B ε V k st)
    (hc_pos : ∀ e ∈ V, 0 < c e) (hM : 0 ≤ M) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    {idx : ℕ} (hidx : idx < st.events.length) :
    f st.events[idx].yBefore ≤ f st.setY := by
  have hsnap := (htr.snapshots idx hidx).2
  have hsplit : yListOf st.events =
      yListOf (st.events.take idx) ++ yListOf (st.events.drop idx) := by
    conv_lhs => rw [← List.take_append_drop idx st.events]
    exact yListOf_append _ _
  have htake : (yListOf st.events).take (yListOf (st.events.take idx)).length =
      yListOf (st.events.take idx) := by
    rw [hsplit, List.take_left]
  rw [hsnap, ← htake, htr.setY_eq]
  have hgainY :
      ∀ e ∈ yListOf st.events, 0 ≤ marginalGain f (beforeSet (yListOf st.events) e) e := by
    simpa [EDLState.swap_events, xListOf_map_swap] using
      htr.swap.xList_gain_nonneg hc_pos hM hB hε0 hε1
  exact prefix_value_le_full f htr.yList_nodup hgainY _

/-- Value of a prefix `L.take m` equals the sum of sequential marginal gains along `L` over that
prefix. -/
private theorem val_take_eq_sum_gain
    {f : Finset α → ℝ} (h0 : f ∅ = 0) {L : List α} (hnd : L.Nodup) (m : ℕ) :
    f (L.take m).toFinset = ∑ e ∈ (L.take m).toFinset, marginalGain f (beforeSet L e) e := by
  rw [← sum_marginalGain_beforeSet_eq f h0 hnd.take]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [beforeSet_take_eq (List.mem_toFinset.mp he)]

/-- Reusable bound when `c(X) + c(r) ≤ B`: for any `Q ⊆ O`,
`f (Q ∪ X) - f X ≤ ∑_{e ∈ Q ∩ Y} gain_Y(e) + c(Q) * θ_L`. -/
theorem union_sub_le_of_cost_le
    {f : Finset α → ℝ} (hf : IsSubmodular f)
    {c : α → ℝ} {M B ε : ℝ} {V : Finset α} {st : EDLState α}
    (htr : EDLTraceSpec f c M B ε V (edlLastIter ε + 1) st)
    (hc_pos : ∀ e ∈ V, 0 < c e) (hM : 0 ≤ M) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    {O Q : Finset α} {r : α} (hO_sub : O ⊆ V) (hQ_sub : Q ⊆ O)
    (hr_max : IsMaxCostElem c O r)
    (hX_small : modularSum c st.setX + c r ≤ B) :
    f (Q ∪ st.setX) - f st.setX ≤
      (∑ e ∈ Q ∩ st.setY, marginalGain f (beforeSet (yListOf st.events) e) e) +
      modularSum c Q * edlThreshold M B ε (edlLastIter ε) := by
  have h1 := hf.sub_le_sum_marginalGain_sdiff st.setX Q
  rw [Finset.union_comm] at h1
  have hpart : Q \ st.setX = (Q ∩ st.setY) ∪ (Q \ (st.setX ∪ st.setY)) := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨heQ, heX⟩
      by_cases heY : e ∈ st.setY
      · exact Or.inl ⟨heQ, heY⟩
      · exact Or.inr ⟨heQ, fun h => h.elim heX heY⟩
    · rintro (⟨heQ, heY⟩ | ⟨heQ, heXY⟩)
      · exact ⟨heQ, fun heX => Finset.disjoint_left.mp htr.disj heX heY⟩
      · exact ⟨heQ, fun heX => heXY (Or.inl heX)⟩
  have hdisj : Disjoint (Q ∩ st.setY) (Q \ (st.setX ∪ st.setY)) :=
    Finset.disjoint_left.mpr fun e h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ (Finset.mem_inter.mp h1).2)
  rw [hpart, Finset.sum_union hdisj] at h1
  have hsumY : ∑ e ∈ Q ∩ st.setY, marginalGain f st.setX e ≤
      ∑ e ∈ Q ∩ st.setY, marginalGain f (beforeSet (yListOf st.events) e) e := by
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨heQ, heY⟩ := Finset.mem_inter.mp he
    have heX : e ∉ st.setX := fun h => Finset.disjoint_left.mp htr.disj h heY
    obtain ⟨idx, hidx, helem, hside⟩ := htr.swap.exists_left_event (by simpa using heY)
    simp only [EDLState.swap_events, List.length_map] at hidx
    simp only [EDLState.swap_events, List.getElem_map, EDLEvent.swap_elem,
      EDLEvent.swap_side] at helem hside
    have hside_r : st.events[idx].side = .right := by
      cases hs : st.events[idx].side <;> simp [hs] at hside ⊢
    have hsub_xBef : st.events[idx].xBefore ⊆ st.setX := by
      rw [(htr.snapshots idx hidx).1, htr.setX_eq]
      intro x hx
      rw [List.mem_toFinset, mem_xListOf_iff] at hx ⊢
      obtain ⟨ev, hm, hs, rfl⟩ := hx
      exact ⟨ev, List.mem_of_mem_take hm, hs, rfl⟩
    have hfitX : modularSum c st.events[idx].xBefore + c e ≤ B := by
      have hcost_le : modularSum c st.events[idx].xBefore ≤ modularSum c st.setX :=
        modularSum_le_of_subset hsub_xBef fun x hx => (hc_pos x (htr.subX hx)).le
      have hce_le : c e ≤ c r := hr_max.cost_le (hQ_sub heQ)
      linarith
    have hcmp := (htr.right_spec st.events[idx] (List.getElem_mem hidx) hside_r).2
    rw [helem] at hcmp
    have hbef_y : beforeSet (yListOf st.events) e = st.events[idx].yBefore := by
      have hb := htr.swap.beforeSet_eq_xBefore (by simpa using hidx)
        (by simp [hside_r])
      simpa [xListOf_map_swap, helem] using hb
    rw [hbef_y]
    exact (hf.marginalGain_le e hsub_xBef heX).trans (hcmp hfitX)
  have hsumRem : ∑ e ∈ Q \ (st.setX ∪ st.setY), marginalGain f st.setX e ≤
      modularSum c Q * edlThreshold M B ε (edlLastIter ε) := by
    have hlast : xAfterIter st.events (edlLastIter ε) = st.setX ∧
        yAfterIter st.events (edlLastIter ε) = st.setY := by
      simpa using htr.afterIter_last_eq (Nat.succ_pos _)
    have hterm : ∀ e ∈ Q \ (st.setX ∪ st.setY),
        marginalGain f st.setX e ≤ c e * edlThreshold M B ε (edlLastIter ε) := by
      intro e he
      obtain ⟨heQ, heXY⟩ := Finset.mem_sdiff.mp he
      have heX : e ∉ st.setX := fun h => heXY (Finset.mem_union_left _ h)
      have heY : e ∉ st.setY := fun h => heXY (Finset.mem_union_right _ h)
      have hrej := (htr.rej_after (edlLastIter ε) (Nat.lt_succ_self _) e (hO_sub (hQ_sub heQ))
        (hlast.1.symm ▸ heX) (hlast.2.symm ▸ heY)).1
      rw [hlast.1] at hrej
      have hce_le : c e ≤ c r := hr_max.cost_le (hQ_sub heQ)
      exact (hrej (by linarith)).le
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hcost_sub : modularSum c (Q \ (st.setX ∪ st.setY)) ≤ modularSum c Q :=
      modularSum_le_of_subset Finset.sdiff_subset fun e he => (hc_pos e (hO_sub (hQ_sub he))).le
    exact mul_le_mul_of_nonneg_right hcost_sub (edlThreshold_nonneg hM hB hε0 hε1 _)
  linarith

/-- Early-exit bound: if `x_{t+1}` is added in iteration `0` and `c r < (1 - ε') B`, then
`f O ≤ 5 * f st.setX`. -/
private theorem opt_le_five_mul_of_iter_zero
    {f : Finset α → ℝ} (h0 : f ∅ = 0)
    {c : α → ℝ} {M B ε : ℝ} {V : Finset α} {k : ℕ} {st : EDLState α}
    (htr : EDLTraceSpec f c M B ε V k st)
    (hc_pos : ∀ e ∈ V, 0 < c e) (hM : 0 ≤ M) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    {O : Finset α} {r : α} (hopt_le : f O ≤ 19 * M)
    (hr_small : c r < (1 - epsPrime ε) * B)
    {idx : ℕ} (hidx : idx < st.events.length) (hside : st.events[idx].side = .left)
    (hiter0 : st.events[idx].iter = 0)
    (hexceed : B < modularSum c (insert st.events[idx].elem st.events[idx].xBefore) + c r)
    {m : ℕ} (hins_eq : insert st.events[idx].elem st.events[idx].xBefore =
      ((xListOf st.events).take (m + 1)).toFinset) :
    f O ≤ 5 * f st.setX := by
  set Xt1 := insert st.events[idx].elem st.events[idx].xBefore
  have hcost_gt : epsPrime ε * B < modularSum c Xt1 := by
    have : epsPrime ε * B = B - (1 - epsPrime ε) * B := by ring
    linarith
  have hval_ge : modularSum c Xt1 * edlThreshold M B ε 0 ≤ f Xt1 := by
    have hsum := sum_gain_prefix_ge_mul_threshold htr hc_pos hM hB hε0 hε1 hidx hside
      (Finset.Subset.refl Xt1)
    rw [hiter0] at hsum
    have hval_eq : f Xt1 = ∑ e ∈ Xt1, marginalGain f (beforeSet (xListOf st.events) e) e := by
      rw [hins_eq]
      exact val_take_eq_sum_gain h0 htr.xList_nodup (m + 1)
    linarith
  have hXt1_le : f Xt1 ≤ f st.setX := by
    rw [hins_eq]
    exact val_prefix_le_setX htr hc_pos hM hB hε0 hε1 (m + 1)
  have hth0 : f O / (5 * epsPrime ε * B) ≤ edlThreshold M B ε 0 := by
    rw [edlThreshold_zero]
    have hep : 0 < epsPrime ε := epsPrime_pos hε0
    exact div_le_div_of_nonneg_right hopt_le (by positivity)
  have hep : 0 < epsPrime ε := epsPrime_pos hε0
  have hth0_nn : 0 ≤ edlThreshold M B ε 0 := edlThreshold_nonneg hM hB hε0 hε1 0
  have hmul : (epsPrime ε * B) * (f O / (5 * epsPrime ε * B)) ≤ f Xt1 := by
    calc (epsPrime ε * B) * (f O / (5 * epsPrime ε * B))
        ≤ (epsPrime ε * B) * edlThreshold M B ε 0 :=
          mul_le_mul_of_nonneg_left hth0 (by positivity)
      _ ≤ modularSum c Xt1 * edlThreshold M B ε 0 :=
          mul_le_mul_of_nonneg_right hcost_gt.le hth0_nn
      _ ≤ f Xt1 := hval_ge
  have hcancel : (epsPrime ε * B) * (f O / (5 * epsPrime ε * B)) = f O / 5 := by
    field_simp [hep.ne', hB.ne']
  linarith

end TraceHelpers

/-! ## Lemma 1 (`lem:r-small`, `main.tex:273-429`) -/

section Lemma1

variable {α : Type*} [DecidableEq α]

/-- Lemma 1, Case 1 (asymmetric half): both `c(X) + c(r) > B` and `c(Y) + c(r) > B`, with
`y_{u+1}` inserted before `x_{t+1}` (`iy < ix`). -/
private theorem lemma_r_small_case1_asym
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0)
    {c : α → ℝ} {M B ε S_val : ℝ} {V : Finset α} {st : EDLState α}
    (htr : EDLTraceSpec f c M B ε V (edlLastIter ε + 1) st)
    (hc_pos : ∀ e ∈ V, 0 < c e) (hM : 0 ≤ M) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    {O : Finset α} {r : α} (hO : IsFeasible V c B O) (hr_max : IsMaxCostElem c O r)
    (hopt_le : f O ≤ 19 * M) (hr_small : c r < (1 - epsPrime ε) * B)
    (hSX : f st.setX ≤ S_val) (hSY : f st.setY ≤ S_val) (hSr : f {r} ≤ S_val)
    {ix iy : ℕ} (hix : ix < st.events.length) (hiy : iy < st.events.length)
    (hsideX : st.events[ix].side = .left) (hsideY : st.events[iy].side = .right)
    (hXt_le : modularSum c st.events[ix].xBefore + c r ≤ B)
    (hXt1_gt : B < modularSum c (insert st.events[ix].elem st.events[ix].xBefore) + c r)
    (hYu_le : modularSum c st.events[iy].yBefore + c r ≤ B)
    (hYu1_gt : B < modularSum c (insert st.events[iy].elem st.events[iy].yBefore) + c r)
    {mx my : ℕ}
    (hXt1_eq : insert st.events[ix].elem st.events[ix].xBefore =
      ((xListOf st.events).take (mx + 1)).toFinset)
    (hYu1_eq : insert st.events[iy].elem st.events[iy].yBefore =
      ((yListOf st.events).take (my + 1)).toFinset)
    (hiy_lt_ix : iy < ix) :
    f O ≤ (5 + ε) * S_val := by
  have hS_nn : 0 ≤ S_val := (hnonneg st.setX).trans hSX
  -- Early exit if `x_{t+1}` or `y_{u+1}` was inserted at iteration 0
  by_cases hix0 : st.events[ix].iter = 0
  · have h5 := opt_le_five_mul_of_iter_zero h0 htr hc_pos hM hB hε0 hε1 hopt_le hr_small
      hix hsideX hix0 hXt1_gt hXt1_eq
    nlinarith
  by_cases hiy0 : st.events[iy].iter = 0
  · have h5 := opt_le_five_mul_of_iter_zero h0 htr.swap hc_pos hM hB hε0 hε1 hopt_le hr_small
      (by simpa using hiy) (by simp [hsideY]) (by simpa using hiy0)
      (by simpa using hYu1_gt) (m := my) (by simpa [xListOf_map_swap] using hYu1_eq)
    simp only [EDLState.swap_setX] at h5
    nlinarith
  -- Both `ix` and `iy` occurred at iteration ≥ 1
  obtain ⟨jx, hjx_eq⟩ := Nat.exists_eq_succ_of_ne_zero hix0
  obtain ⟨jy, hjy_eq⟩ := Nat.exists_eq_succ_of_ne_zero hiy0
  have hjx_lt : jx < edlLastIter ε + 1 := by
    have := htr.iter_lt st.events[ix] (List.getElem_mem hix); omega
  have hjy_lt : jy < edlLastIter ε + 1 := by
    have := htr.iter_lt st.events[iy] (List.getElem_mem hiy); omega
  set O' := O.erase r
  set Xt := st.events[ix].xBefore
  set Xt1 := insert st.events[ix].elem Xt
  set Yq := st.events[ix].yBefore
  set Yu := st.events[iy].yBefore
  set Yu1 := insert st.events[iy].elem Yu
  set xL := xListOf st.events
  set yL := yListOf st.events
  have h1m0 : 0 < 1 - epsPrime ε := one_sub_epsPrime_pos hε1
  have hep_lt : epsPrime ε < 1 / 14 := epsPrime_lt_inv_14 hε1
  have hO'_cost : modularSum c O' ≤ B - c r := by
    have hsplit : modularSum c O' + c r = modularSum c O := by
      have h := Finset.sum_erase_add O c hr_max.mem
      simpa [modularSum, O'] using h
    linarith [hO.cost_le]
  have hYu1_sub_Yq : Yu1 ⊆ Yq := by
    have hmono := (htr.snapshots_mono hiy hix hiy_lt_ix.le).2
    have hmem_y : st.events[iy].elem ∈ Yq := by
      have hm := htr.swap.mem_xBefore_of_lt (by simpa using hiy) (by simpa using hix)
        hiy_lt_ix (by simp [hsideY])
      simpa using hm
    exact Finset.insert_subset hmem_y hmono
  have hXt1_sub_X : Xt1 ⊆ st.setX := by
    rw [hXt1_eq, htr.setX_eq]
    intro e he; exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp he))
  have hYq_sub_Y : Yq ⊆ st.setY := by
    dsimp only [Yq]
    rw [(htr.snapshots ix hix).2, htr.setY_eq]
    intro e he
    rw [List.mem_toFinset, mem_yListOf_iff] at he ⊢
    obtain ⟨ev, hm, hs, rfl⟩ := he
    exact ⟨ev, List.mem_of_mem_take hm, hs, rfl⟩
  have hdisj_Xt1_Yq : Disjoint Xt1 Yq :=
    htr.disj.mono hXt1_sub_X hYq_sub_Y
  have hYq_prefix : Yq = (yL.take (yListOf (st.events.take ix)).length).toFinset := by
    dsimp only [Yq]
    have hsnap := (htr.snapshots ix hix).2
    have hsplit : yL = yListOf (st.events.take ix) ++ yListOf (st.events.drop ix) := by
      dsimp only [yL]
      conv_lhs => rw [← List.take_append_drop ix st.events]
      exact yListOf_append _ _
    rw [hsnap, hsplit, List.take_left]
  have hgainY_nn : ∀ e ∈ yL, 0 ≤ marginalGain f (beforeSet yL e) e := by
    simpa [yL, EDLState.swap_events, xListOf_map_swap] using
      htr.swap.xList_gain_nonneg hc_pos hM hB hε0 hε1
  -- Bound 1: `f (O' ∪ Xt1) - f Xt1`
  have hB1 : f (O' ∪ Xt1) - f Xt1 ≤
      (∑ e ∈ O' ∩ Yq, marginalGain f (beforeSet yL e) e) +
      (1 / (1 - epsPrime ε)) * ∑ e ∈ Xt1 \ O', marginalGain f (beforeSet xL e) e := by
    have hsub := hf.sub_le_sum_marginalGain_sdiff Xt1 O'
    rw [Finset.union_comm] at hsub
    have hpart : O' \ Xt1 = (O' ∩ Yq) ∪ (O' \ (Xt1 ∪ Yq)) := by
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨heO, heX⟩
        by_cases heY : e ∈ Yq
        · exact Or.inl ⟨heO, heY⟩
        · exact Or.inr ⟨heO, fun h => h.elim heX heY⟩
      · rintro (⟨heO, heY⟩ | ⟨heO, heXY⟩)
        · exact ⟨heO, fun heX => Finset.disjoint_left.mp hdisj_Xt1_Yq heX heY⟩
        · exact ⟨heO, fun heX => heXY (Or.inl heX)⟩
    have hdisj_p : Disjoint (O' ∩ Yq) (O' \ (Xt1 ∪ Yq)) :=
      Finset.disjoint_left.mpr fun e h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ (Finset.mem_inter.mp h1).2)
    rw [hpart, Finset.sum_union hdisj_p] at hsub
    have hpart1 : ∑ e ∈ O' ∩ Yq, marginalGain f Xt1 e ≤
        ∑ e ∈ O' ∩ Yq, marginalGain f (beforeSet yL e) e := by
      refine Finset.sum_le_sum fun e he => ?_
      obtain ⟨heO', heYq⟩ := Finset.mem_inter.mp he
      have heX' : e ∉ Xt1 := fun h => Finset.disjoint_left.mp hdisj_Xt1_Yq h heYq
      dsimp only [Yq] at heYq
      rw [(htr.snapshots ix hix).2, List.mem_toFinset, mem_yListOf_iff] at heYq
      obtain ⟨ev, hev_take, hside_ev, rfl⟩ := heYq
      obtain ⟨ie, hie_take, rfl⟩ := List.getElem_of_mem hev_take
      have hie_lt : ie < ix := by simp at hie_take; omega
      have hie_len : ie < st.events.length := Nat.lt_trans hie_lt hix
      have hget : (st.events.take ix)[ie] = st.events[ie] := by simp
      rw [hget] at hside_ev heO' heX' ⊢
      have hxBef_sub_Xt : st.events[ie].xBefore ⊆ Xt := (htr.snapshots_mono hie_len hix hie_lt.le).1
      have hxBef_sub_Xt1 : st.events[ie].xBefore ⊆ Xt1 :=
        hxBef_sub_Xt.trans (Finset.subset_insert _ _)
      have hfitX : modularSum c st.events[ie].xBefore + c st.events[ie].elem ≤ B := by
        have hc_sub : modularSum c st.events[ie].xBefore ≤ modularSum c Xt :=
          modularSum_le_of_subset hxBef_sub_Xt fun x hx =>
            (hc_pos x (htr.subX (hXt1_sub_X (Finset.mem_insert_of_mem hx)))).le
        have hce_le : c st.events[ie].elem ≤ c r := hr_max.cost_le (Finset.erase_subset r O heO')
        linarith
      have hcmp := (htr.right_spec st.events[ie] (List.getElem_mem hie_len) hside_ev).2 hfitX
      have hbef_y : beforeSet yL st.events[ie].elem = st.events[ie].yBefore := by
        have hb := htr.swap.beforeSet_eq_xBefore (by simpa using hie_len) (by simp [hside_ev])
        simpa [yL, xListOf_map_swap] using hb
      rw [hbef_y]
      exact (hf.marginalGain_le _ hxBef_sub_Xt1 heX').trans hcmp
    have hpart2 : ∑ e ∈ O' \ (Xt1 ∪ Yq), marginalGain f Xt1 e ≤
        (1 / (1 - epsPrime ε)) * ∑ e ∈ Xt1 \ O', marginalGain f (beforeSet xL e) e := by
      have hafter := htr.afterIter_subset_before hix (j := jx) (by omega)
      have hterm : ∀ e ∈ O' \ (Xt1 ∪ Yq),
          marginalGain f Xt1 e ≤ c e * edlThreshold M B ε jx := by
        intro e he
        obtain ⟨heO', heXY⟩ := Finset.mem_sdiff.mp he
        have heX1 : e ∉ Xt1 := fun h => heXY (Finset.mem_union_left _ h)
        have heYq : e ∉ Yq := fun h => heXY (Finset.mem_union_right _ h)
        have heXj : e ∉ xAfterIter st.events jx :=
          fun h => heX1 (Finset.mem_insert_of_mem (hafter.1 h))
        have heYj : e ∉ yAfterIter st.events jx := fun h => heYq (hafter.2 h)
        have hfit : modularSum c (xAfterIter st.events jx) + c e ≤ B := by
          have hc_sub : modularSum c (xAfterIter st.events jx) ≤ modularSum c Xt :=
            modularSum_le_of_subset hafter.1 fun x hx =>
              (hc_pos x (htr.subX (hXt1_sub_X (Finset.mem_insert_of_mem hx)))).le
          have hce_le : c e ≤ c r := hr_max.cost_le (Finset.erase_subset r O heO')
          linarith
        have hrej :=
          (htr.rej_after jx hjx_lt e (hO.subset (Finset.erase_subset r O heO')) heXj heYj).1 hfit
        exact (hf.marginalGain_le e (hafter.1.trans (Finset.subset_insert _ _)) heX1).trans hrej.le
      have hsum_le : ∑ e ∈ O' \ (Xt1 ∪ Yq), marginalGain f Xt1 e ≤
          modularSum c (O' \ (Xt1 ∪ Yq)) * edlThreshold M B ε jx := by
        rw [modularSum, Finset.sum_mul]; exact Finset.sum_le_sum hterm
      have hcost_cmp : modularSum c (O' \ (Xt1 ∪ Yq)) ≤ modularSum c (Xt1 \ O') := by
        have h1 : modularSum c (O' \ (Xt1 ∪ Yq)) ≤ modularSum c (O' \ Xt1) :=
          modularSum_le_of_subset (fun e he => by
            obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
            exact Finset.mem_sdiff.mpr ⟨h1, fun h => h2 (Finset.mem_union_left _ h)⟩)
            fun e he =>
              (hc_pos e (hO.subset (Finset.erase_subset r O (Finset.mem_sdiff.mp he).1))).le
        have h2 : modularSum c (O' \ Xt1) ≤ modularSum c (Xt1 \ O') :=
          modularSum_sdiff_le_of_le c (by linarith)
        exact h1.trans h2
      have hth_rel : edlThreshold M B ε jx =
          (1 / (1 - epsPrime ε)) * edlThreshold M B ε st.events[ix].iter := by
        rw [hjx_eq, edlThreshold_succ]
        field_simp [h1m0.ne']
      have hsum_ge := sum_gain_prefix_ge_mul_threshold htr hc_pos hM hB hε0 hε1 hix hsideX
        (Finset.sdiff_subset (s := Xt1) (t := O'))
      calc ∑ e ∈ O' \ (Xt1 ∪ Yq), marginalGain f Xt1 e
          ≤ modularSum c (O' \ (Xt1 ∪ Yq)) * edlThreshold M B ε jx := hsum_le
        _ ≤ modularSum c (Xt1 \ O') * edlThreshold M B ε jx :=
            mul_le_mul_of_nonneg_right hcost_cmp (edlThreshold_nonneg hM hB hε0 hε1 jx)
        _ = (1 / (1 - epsPrime ε)) *
              (modularSum c (Xt1 \ O') * edlThreshold M B ε st.events[ix].iter) := by
            rw [hth_rel]; ring
        _ ≤ (1 / (1 - epsPrime ε)) * ∑ e ∈ Xt1 \ O', marginalGain f (beforeSet xL e) e :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    linarith
  -- Bound 2: `f (O' ∪ Yq) - f Yq` (splitting `O' \ Yq` at `ev_y.xBefore`)
  have hB2 : f (O' ∪ Yq) - f Yq ≤
      (∑ e ∈ O' ∩ Xt1, marginalGain f (beforeSet xL e) e) +
      (1 / (1 - epsPrime ε)) * ∑ e ∈ Yq \ O', marginalGain f (beforeSet yL e) e := by
    have hsub := hf.sub_le_sum_marginalGain_sdiff Yq O'
    rw [Finset.union_comm] at hsub
    set A1 := (O' ∩ Xt1).filter (fun e => e ∈ st.events[iy].xBefore)
    set A2 := (O' \ Yq) \ A1
    have hA1_sub : A1 ⊆ O' \ Yq := by
      intro e he
      obtain ⟨heOX, _⟩ := Finset.mem_filter.mp he
      obtain ⟨heO', heX1⟩ := Finset.mem_inter.mp heOX
      exact Finset.mem_sdiff.mpr ⟨heO', fun heY => Finset.disjoint_left.mp hdisj_Xt1_Yq heX1 heY⟩
    have hpart : O' \ Yq = A1 ∪ A2 := (Finset.union_sdiff_of_subset hA1_sub).symm
    have hdisj_A : Disjoint A1 A2 := Finset.disjoint_sdiff
    rw [hpart, Finset.sum_union hdisj_A] at hsub
    have hpart1 : ∑ e ∈ A1, marginalGain f Yq e ≤
        ∑ e ∈ O' ∩ Xt1, marginalGain f (beforeSet xL e) e := by
      have hterm : ∑ e ∈ A1, marginalGain f Yq e ≤
          ∑ e ∈ A1, marginalGain f (beforeSet xL e) e := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨heOX, he_xBefY⟩ := Finset.mem_filter.mp he
        obtain ⟨heO', heX1⟩ := Finset.mem_inter.mp heOX
        have heYq : e ∉ Yq := fun h => Finset.disjoint_left.mp hdisj_Xt1_Yq heX1 h
        rw [(htr.snapshots iy hiy).1, List.mem_toFinset, mem_xListOf_iff] at he_xBefY
        obtain ⟨ev, hev_take, hside_l, rfl⟩ := he_xBefY
        obtain ⟨ie, hie_take, rfl⟩ := List.getElem_of_mem hev_take
        have hie_lt : ie < iy := by simp at hie_take; omega
        have hie_len : ie < st.events.length := Nat.lt_trans hie_lt hiy
        have hget : (st.events.take iy)[ie] = st.events[ie] := by simp
        rw [hget] at hside_l heO' heYq ⊢
        have hyBef_sub_Yu : st.events[ie].yBefore ⊆ Yu :=
          (htr.snapshots_mono hie_len hiy hie_lt.le).2
        have hyBef_sub_Yq : st.events[ie].yBefore ⊆ Yq :=
          (htr.snapshots_mono hie_len hix (Nat.lt_trans hie_lt hiy_lt_ix).le).2
        have hfitY : modularSum c st.events[ie].yBefore + c st.events[ie].elem ≤ B := by
          have hc_sub : modularSum c st.events[ie].yBefore ≤ modularSum c Yu :=
            modularSum_le_of_subset hyBef_sub_Yu fun x hx =>
              (hc_pos x (htr.subY (hYq_sub_Y (hYu1_sub_Yq (Finset.mem_insert_of_mem hx))))).le
          have hce_le : c st.events[ie].elem ≤ c r := hr_max.cost_le (Finset.erase_subset r O heO')
          linarith
        have hcmp := (htr.left_spec st.events[ie] (List.getElem_mem hie_len) hside_l).2 hfitY
        have hbef_x := htr.beforeSet_eq_xBefore hie_len hside_l
        rw [hbef_x]
        exact (hf.marginalGain_le _ hyBef_sub_Yq heYq).trans hcmp
      refine hterm.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
      intro e he _
      have heX : e ∈ xL :=
        List.mem_toFinset.mp (htr.setX_eq ▸ hXt1_sub_X (Finset.mem_inter.mp he).2)
      exact htr.xList_gain_nonneg hc_pos hM hB hε0 hε1 e heX
    have hpart2 : ∑ e ∈ A2, marginalGain f Yq e ≤
        (1 / (1 - epsPrime ε)) * ∑ e ∈ Yq \ O', marginalGain f (beforeSet yL e) e := by
      have hafter := htr.afterIter_subset_before hiy (j := jy) (by omega)
      have hxBefY_sub_Xt1 : st.events[iy].xBefore ⊆ Xt1 :=
        (htr.snapshots_mono hiy hix hiy_lt_ix.le).1.trans (Finset.subset_insert _ _)
      have hterm : ∀ e ∈ A2, marginalGain f Yq e ≤ c e * edlThreshold M B ε jy := by
        intro e he
        obtain ⟨heO_Yq, heNotA1⟩ := Finset.mem_sdiff.mp he
        obtain ⟨heO', heYq⟩ := Finset.mem_sdiff.mp heO_Yq
        have heYj : e ∉ yAfterIter st.events jy :=
          fun h => heYq (hYu1_sub_Yq (Finset.mem_insert_of_mem (hafter.2 h)))
        have heXj : e ∉ xAfterIter st.events jy := by
          intro h
          have he_xBefY : e ∈ st.events[iy].xBefore := hafter.1 h
          exact heNotA1 (Finset.mem_filter.mpr
            ⟨Finset.mem_inter.mpr ⟨heO', hxBefY_sub_Xt1 he_xBefY⟩, he_xBefY⟩)
        have hfit : modularSum c (yAfterIter st.events jy) + c e ≤ B := by
          have hc_sub : modularSum c (yAfterIter st.events jy) ≤ modularSum c Yu :=
            modularSum_le_of_subset hafter.2 fun x hx =>
              (hc_pos x (htr.subY (hYq_sub_Y (hYu1_sub_Yq (Finset.mem_insert_of_mem hx))))).le
          have hce_le : c e ≤ c r := hr_max.cost_le (Finset.erase_subset r O heO')
          linarith
        have hrej :=
          (htr.rej_after jy hjy_lt e (hO.subset (Finset.erase_subset r O heO')) heXj heYj).2 hfit
        exact (hf.marginalGain_le e (hafter.2.trans ((Finset.subset_insert _ _).trans hYu1_sub_Yq))
          heYq).trans hrej.le
      have hsum_le : ∑ e ∈ A2, marginalGain f Yq e ≤
          modularSum c A2 * edlThreshold M B ε jy := by
        rw [modularSum, Finset.sum_mul]; exact Finset.sum_le_sum hterm
      have hcost_cmp : modularSum c A2 ≤ modularSum c (Yu1 \ O') := by
        have hA2_sub : A2 ⊆ O' \ Yu1 := by
          intro e he
          obtain ⟨heO', heYq⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1
          exact Finset.mem_sdiff.mpr ⟨heO', fun h => heYq (hYu1_sub_Yq h)⟩
        have h1 : modularSum c A2 ≤ modularSum c (O' \ Yu1) :=
          modularSum_le_of_subset hA2_sub fun e he =>
            (hc_pos e (hO.subset (Finset.erase_subset r O (Finset.mem_sdiff.mp he).1))).le
        have h2 : modularSum c (O' \ Yu1) ≤ modularSum c (Yu1 \ O') :=
          modularSum_sdiff_le_of_le c (by linarith)
        exact h1.trans h2
      have hth_rel : edlThreshold M B ε jy =
          (1 / (1 - epsPrime ε)) * edlThreshold M B ε st.events[iy].iter := by
        rw [hjy_eq, edlThreshold_succ]
        field_simp [h1m0.ne']
      have hsum_ge_Yu1 : modularSum c (Yu1 \ O') * edlThreshold M B ε st.events[iy].iter ≤
          ∑ e ∈ Yu1 \ O', marginalGain f (beforeSet yL e) e := by
        have h := sum_gain_prefix_ge_mul_threshold htr.swap hc_pos hM hB hε0 hε1
          (by simpa using hiy) (by simp [hsideY])
          (A := Yu1 \ O') (by simp [Yu1, Yu])
        simpa [xListOf_map_swap, yL, Yu1, Yu] using h
      have hYu1_to_Yq : ∑ e ∈ Yu1 \ O', marginalGain f (beforeSet yL e) e ≤
          ∑ e ∈ Yq \ O', marginalGain f (beforeSet yL e) e := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff hYu1_sub_Yq le_rfl)
          fun e he _ => ?_
        have heY : e ∈ yL :=
          List.mem_toFinset.mp (htr.setY_eq ▸ hYq_sub_Y (Finset.mem_sdiff.mp he).1)
        exact hgainY_nn e heY
      calc ∑ e ∈ A2, marginalGain f Yq e
          ≤ modularSum c A2 * edlThreshold M B ε jy := hsum_le
        _ ≤ modularSum c (Yu1 \ O') * edlThreshold M B ε jy :=
            mul_le_mul_of_nonneg_right hcost_cmp (edlThreshold_nonneg hM hB hε0 hε1 jy)
        _ = (1 / (1 - epsPrime ε)) *
              (modularSum c (Yu1 \ O') * edlThreshold M B ε st.events[iy].iter) := by
            rw [hth_rel]; ring
        _ ≤ (1 / (1 - epsPrime ε)) * ∑ e ∈ Yq \ O', marginalGain f (beforeSet yL e) e :=
            mul_le_mul_of_nonneg_left (hsum_ge_Yu1.trans hYu1_to_Yq) (by positivity)
    linarith
  -- Combine Bounds 1 and 2 via telescoping on `Xt1` and `Yq`
  have h1_le_inv : (1 : ℝ) ≤ 1 / (1 - epsPrime ε) :=
    (one_le_div h1m0).mpr (one_sub_epsPrime_lt_one hε0).le
  have hsumX_le : (∑ e ∈ O' ∩ Xt1, marginalGain f (beforeSet xL e) e) +
      (1 / (1 - epsPrime ε)) * (∑ e ∈ Xt1 \ O', marginalGain f (beforeSet xL e) e) ≤
      (1 / (1 - epsPrime ε)) * f Xt1 := by
    have hnn1 : 0 ≤ ∑ e ∈ O' ∩ Xt1, marginalGain f (beforeSet xL e) e :=
      Finset.sum_nonneg fun e he => htr.xList_gain_nonneg hc_pos hM hB hε0 hε1 e
        (List.mem_toFinset.mp (htr.setX_eq ▸ hXt1_sub_X (Finset.mem_inter.mp he).2))
    have hmul : ∑ e ∈ O' ∩ Xt1, marginalGain f (beforeSet xL e) e ≤
        (1 / (1 - epsPrime ε)) * ∑ e ∈ O' ∩ Xt1, marginalGain f (beforeSet xL e) e := by
      simpa using mul_le_mul_of_nonneg_right h1_le_inv hnn1
    have hpart : (O' ∩ Xt1) ∪ (Xt1 \ O') = Xt1 := by
      rw [Finset.union_comm, Finset.inter_comm, Finset.sdiff_union_inter]
    have hdisj_OX : Disjoint (O' ∩ Xt1) (Xt1 \ O') :=
      Finset.disjoint_left.mpr fun e h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have htot : (∑ e ∈ O' ∩ Xt1, marginalGain f (beforeSet xL e) e) +
        (∑ e ∈ Xt1 \ O', marginalGain f (beforeSet xL e) e) = f Xt1 := by
      rw [← Finset.sum_union hdisj_OX, hpart, hXt1_eq]
      exact (val_take_eq_sum_gain h0 htr.xList_nodup (mx + 1)).symm
    linarith [show (1 / (1 - epsPrime ε)) *
        ((∑ e ∈ O' ∩ Xt1, marginalGain f (beforeSet xL e) e) +
          ∑ e ∈ Xt1 \ O', marginalGain f (beforeSet xL e) e) =
        (1 / (1 - epsPrime ε)) * f Xt1 by rw [htot]]
  have hsumY_le : (∑ e ∈ O' ∩ Yq, marginalGain f (beforeSet yL e) e) +
      (1 / (1 - epsPrime ε)) * (∑ e ∈ Yq \ O', marginalGain f (beforeSet yL e) e) ≤
      (1 / (1 - epsPrime ε)) * f Yq := by
    have hnn1 : 0 ≤ ∑ e ∈ O' ∩ Yq, marginalGain f (beforeSet yL e) e :=
      Finset.sum_nonneg fun e he => hgainY_nn e
        (List.mem_toFinset.mp (htr.setY_eq ▸ hYq_sub_Y (Finset.mem_inter.mp he).2))
    have hmul : ∑ e ∈ O' ∩ Yq, marginalGain f (beforeSet yL e) e ≤
        (1 / (1 - epsPrime ε)) * ∑ e ∈ O' ∩ Yq, marginalGain f (beforeSet yL e) e := by
      simpa using mul_le_mul_of_nonneg_right h1_le_inv hnn1
    have hpart : (O' ∩ Yq) ∪ (Yq \ O') = Yq := by
      rw [Finset.union_comm, Finset.inter_comm, Finset.sdiff_union_inter]
    have hdisj_OY : Disjoint (O' ∩ Yq) (Yq \ O') :=
      Finset.disjoint_left.mpr fun e h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have htot : (∑ e ∈ O' ∩ Yq, marginalGain f (beforeSet yL e) e) +
        (∑ e ∈ Yq \ O', marginalGain f (beforeSet yL e) e) = f Yq := by
      rw [← Finset.sum_union hdisj_OY, hpart, hYq_prefix]
      exact (val_take_eq_sum_gain h0 htr.yList_nodup _).symm
    linarith [show (1 / (1 - epsPrime ε)) *
        ((∑ e ∈ O' ∩ Yq, marginalGain f (beforeSet yL e) e) +
          ∑ e ∈ Yq \ O', marginalGain f (beforeSet yL e) e) =
        (1 / (1 - epsPrime ε)) * f Yq by rw [htot]]
  have hO_le : f O ≤ f (O' ∪ Xt1) + f (O' ∪ Yq) + f {r} := by
    have h1 : f O ≤ f O' + f {r} := by
      have heq : insert r O' = O := Finset.insert_erase hr_max.mem
      rw [← heq]; exact insert_le_add_singleton hf hnonneg r O'
    have h2 : f O' ≤ f (O' ∪ Xt1) + f (O' ∪ Yq) :=
      le_union_add_union_of_disjoint hf hnonneg O' Xt1 Yq hdisj_Xt1_Yq
    linarith
  have hXt1_le_S : f Xt1 ≤ S_val :=
    le_trans (by rw [hXt1_eq]; exact val_prefix_le_setX htr hc_pos hM hB hε0 hε1 (mx + 1)) hSX
  have hYq_le_S : f Yq ≤ S_val :=
    (val_yBefore_le_setY htr hc_pos hM hB hε0 hε1 hix).trans hSY
  have hcoeff : 1 + 1 / (1 - epsPrime ε) > 0 := by positivity
  have hcomb : f O ≤ (2 * (1 + 1 / (1 - epsPrime ε)) + 1) * S_val := by
    have hmulX : (1 + 1 / (1 - epsPrime ε)) * f Xt1 ≤ (1 + 1 / (1 - epsPrime ε)) * S_val :=
      mul_le_mul_of_nonneg_left hXt1_le_S hcoeff.le
    have hmulY : (1 + 1 / (1 - epsPrime ε)) * f Yq ≤ (1 + 1 / (1 - epsPrime ε)) * S_val :=
      mul_le_mul_of_nonneg_left hYq_le_S hcoeff.le
    linarith
  have hfac : 2 * (1 + 1 / (1 - epsPrime ε)) + 1 ≤ 5 + ε := by
    have heq : 2 * (1 + 1 / (1 - epsPrime ε)) + 1 = 5 + 2 * epsPrime ε / (1 - epsPrime ε) := by
      field_simp [h1m0.ne']; ring
    rw [heq]
    have hdiv : 2 * epsPrime ε / (1 - epsPrime ε) ≤ ε := by
      rw [div_le_iff₀ h1m0]
      have hε_eq : ε = 14 * epsPrime ε := (epsPrime_mul_14 ε).symm
      nlinarith [epsPrime_pos hε0]
    linarith
  exact hcomb.trans (mul_le_mul_of_nonneg_right hfac hS_nn)

/-- Lemma 1, Case 2 (asymmetric half): `c(X) + c(r) > B` and `c(Y) + c(r) ≤ B`. -/
private theorem lemma_r_small_case2_asym
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0)
    {c : α → ℝ} {M B ε S_val : ℝ} {V : Finset α} {st : EDLState α}
    (htr : EDLTraceSpec f c M B ε V (edlLastIter ε + 1) st)
    (hc_pos : ∀ e ∈ V, 0 < c e) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    {O : Finset α} {r : α} (hO : IsFeasible V c B O) (hr_max : IsMaxCostElem c O r)
    (hM_le : M ≤ f O) (hopt_le : f O ≤ 19 * M) (hr_small : c r < (1 - epsPrime ε) * B)
    (hSX : f st.setX ≤ S_val) (hSY : f st.setY ≤ S_val) (hSr : f {r} ≤ S_val)
    (hX_gt : B < modularSum c st.setX + c r)
    (hY_le : modularSum c st.setY + c r ≤ B) :
    f O ≤ (5 + ε) * S_val := by
  have hM : 0 ≤ M := by linarith [hnonneg O]
  have hS_nn : 0 ≤ S_val := (hnonneg st.setX).trans hSX
  have hcr_le : c r ≤ B := (modularSum_le_of_subset (Finset.singleton_subset_iff.mpr hr_max.mem)
    fun x hx => (hc_pos x (hO.subset hx)).le).trans hO.cost_le |> fun h => by
      simpa [modularSum] using h
  obtain ⟨ix, hix, hsideX, hXt_le, hXt1_gt, ⟨mx, _, hXt1_eq⟩⟩ :=
    exists_first_exceed_left htr hcr_le hX_gt
  by_cases hix0 : st.events[ix].iter = 0
  · have h5 := opt_le_five_mul_of_iter_zero h0 htr hc_pos hM hB hε0 hε1 hopt_le hr_small
      hix hsideX hix0 hXt1_gt hXt1_eq
    nlinarith
  obtain ⟨jx, hjx_eq⟩ := Nat.exists_eq_succ_of_ne_zero hix0
  have hjx_lt : jx < edlLastIter ε + 1 := by
    have := htr.iter_lt st.events[ix] (List.getElem_mem hix); omega
  set O' := O.erase r
  set Xt := st.events[ix].xBefore
  set Xt1 := insert st.events[ix].elem Xt
  set Yq := st.events[ix].yBefore
  set xL := xListOf st.events
  set yL := yListOf st.events
  have h1m0 : 0 < 1 - epsPrime ε := one_sub_epsPrime_pos hε1
  have hep0 : 0 < epsPrime ε := epsPrime_pos hε0
  have hep_lt : epsPrime ε < 1 / 14 := epsPrime_lt_inv_14 hε1
  have hXt1_sub_X : Xt1 ⊆ st.setX := by
    rw [hXt1_eq, htr.setX_eq]
    intro e he; exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp he))
  have hYq_sub_Y : Yq ⊆ st.setY := by
    dsimp only [Yq]
    rw [(htr.snapshots ix hix).2, htr.setY_eq]
    intro e he
    rw [List.mem_toFinset, mem_yListOf_iff] at he ⊢
    obtain ⟨ev, hm, hs, rfl⟩ := he
    exact ⟨ev, List.mem_of_mem_take hm, hs, rfl⟩
  have hdisj_Xt1_Y : Disjoint Xt1 st.setY := htr.disj.mono_left hXt1_sub_X
  have hdisj_Xt1_Yq : Disjoint Xt1 Yq := hdisj_Xt1_Y.mono_right hYq_sub_Y
  have hgainY_nn : ∀ e ∈ yL, 0 ≤ marginalGain f (beforeSet yL e) e := by
    simpa [yL, EDLState.swap_events, xListOf_map_swap] using
      htr.swap.xList_gain_nonneg hc_pos hM hB hε0 hε1
  -- Bound on `f (O ∪ Y) - f Y`
  have hBY : f (O ∪ st.setY) - f st.setY ≤
      (∑ e ∈ O ∩ st.setX, marginalGain f (beforeSet xL e) e) +
      epsPrime ε * (1 - epsPrime ε) * f O := by
    have h := union_sub_le_of_cost_le hf htr.swap hc_pos hM hB hε0 hε1 hO.subset
      (Finset.Subset.refl O) hr_max hY_le
    simp only [EDLState.swap_setX, EDLState.swap_setY, EDLState.swap_events, yListOf_map_swap] at h
    have hlast_le : modularSum c O * edlThreshold M B ε (edlLastIter ε) ≤
        epsPrime ε * (1 - epsPrime ε) * f O := by
      have hth := edlThreshold_last_le hM hB hε0 hε1
      have hth_nn := edlThreshold_nonneg hM hB hε0 hε1 (edlLastIter ε)
      have h1 : modularSum c O * edlThreshold M B ε (edlLastIter ε) ≤
          B * (epsPrime ε * (1 - epsPrime ε) * M / (5 * B)) :=
        (mul_le_mul_of_nonneg_right hO.cost_le hth_nn).trans (mul_le_mul_of_nonneg_left hth hB.le)
      have hcancel : B * (epsPrime ε * (1 - epsPrime ε) * M / (5 * B)) =
          epsPrime ε * (1 - epsPrime ε) * M / 5 := by field_simp [hB.ne']
      have hprod_nn : 0 ≤ epsPrime ε * (1 - epsPrime ε) := by positivity
      have hM_fO : epsPrime ε * (1 - epsPrime ε) * M / 5 ≤ epsPrime ε * (1 - epsPrime ε) * f O := by
        have : epsPrime ε * (1 - epsPrime ε) * M ≤ epsPrime ε * (1 - epsPrime ε) * f O :=
          mul_le_mul_of_nonneg_left hM_le hprod_nn
        linarith [mul_nonneg hprod_nn hM]
      linarith
    linarith
  -- Bound on `f (O' ∪ Xt1) - f Xt1`
  have hBX : f (O' ∪ Xt1) - f Xt1 ≤
      f st.setY + (1 / (1 - epsPrime ε)) * ∑ e ∈ Xt1 \ O', marginalGain f (beforeSet xL e) e := by
    have hsub := hf.sub_le_sum_marginalGain_sdiff Xt1 O'
    rw [Finset.union_comm] at hsub
    have hpart : O' \ Xt1 = (O' ∩ Yq) ∪ (O' \ (Xt1 ∪ Yq)) := by
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨heO, heX⟩
        by_cases heY : e ∈ Yq
        · exact Or.inl ⟨heO, heY⟩
        · exact Or.inr ⟨heO, fun h => h.elim heX heY⟩
      · rintro (⟨heO, heY⟩ | ⟨heO, heXY⟩)
        · exact ⟨heO, fun heX => Finset.disjoint_left.mp hdisj_Xt1_Yq heX heY⟩
        · exact ⟨heO, fun heX => heXY (Or.inl heX)⟩
    have hdisj_p : Disjoint (O' ∩ Yq) (O' \ (Xt1 ∪ Yq)) :=
      Finset.disjoint_left.mpr fun e h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ (Finset.mem_inter.mp h1).2)
    rw [hpart, Finset.sum_union hdisj_p] at hsub
    have hpart1 : ∑ e ∈ O' ∩ Yq, marginalGain f Xt1 e ≤ f st.setY := by
      have hterm : ∑ e ∈ O' ∩ Yq, marginalGain f Xt1 e ≤
          ∑ e ∈ O' ∩ Yq, marginalGain f (beforeSet yL e) e := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨heO', heYq⟩ := Finset.mem_inter.mp he
        have heX' : e ∉ Xt1 := fun h => Finset.disjoint_left.mp hdisj_Xt1_Yq h heYq
        dsimp only [Yq] at heYq
        rw [(htr.snapshots ix hix).2, List.mem_toFinset, mem_yListOf_iff] at heYq
        obtain ⟨ev, hev_take, hside_r, rfl⟩ := heYq
        obtain ⟨ie, hie_take, rfl⟩ := List.getElem_of_mem hev_take
        have hie_lt : ie < ix := by simp at hie_take; omega
        have hie_len : ie < st.events.length := Nat.lt_trans hie_lt hix
        have hget : (st.events.take ix)[ie] = st.events[ie] := by simp
        rw [hget] at hside_r heO' heX' ⊢
        have hxBef_sub_Xt : st.events[ie].xBefore ⊆ Xt :=
          (htr.snapshots_mono hie_len hix hie_lt.le).1
        have hfitX : modularSum c st.events[ie].xBefore + c st.events[ie].elem ≤ B := by
          have hc_sub : modularSum c st.events[ie].xBefore ≤ modularSum c Xt :=
            modularSum_le_of_subset hxBef_sub_Xt fun x hx =>
              (hc_pos x (htr.subX (hXt1_sub_X (Finset.mem_insert_of_mem hx)))).le
          have hce_le : c st.events[ie].elem ≤ c r := hr_max.cost_le (Finset.erase_subset r O heO')
          linarith
        have hcmp := (htr.right_spec st.events[ie] (List.getElem_mem hie_len) hside_r).2 hfitX
        have hbef_y : beforeSet yL st.events[ie].elem = st.events[ie].yBefore := by
          have hb := htr.swap.beforeSet_eq_xBefore (by simpa using hie_len) (by simp [hside_r])
          simpa [yL, xListOf_map_swap] using hb
        rw [hbef_y]
        exact (hf.marginalGain_le _ (hxBef_sub_Xt.trans (Finset.subset_insert _ _)) heX').trans hcmp
      refine hterm.trans ?_
      rw [htr.setY_eq]
      exact sum_marginalGain_beforeSet_subset_le f h0 htr.yList_nodup hgainY_nn
        (htr.setY_eq ▸ Finset.inter_subset_right.trans hYq_sub_Y)
    have hO'_cost : modularSum c O' ≤ B - c r := by
      have hsplit := Finset.sum_erase_add O c hr_max.mem
      change modularSum c O' + c r = modularSum c O at hsplit
      linarith [hO.cost_le]
    have hpart2 : ∑ e ∈ O' \ (Xt1 ∪ Yq), marginalGain f Xt1 e ≤
        (1 / (1 - epsPrime ε)) * ∑ e ∈ Xt1 \ O', marginalGain f (beforeSet xL e) e := by
      have hafter := htr.afterIter_subset_before hix (j := jx) (by omega)
      have hterm : ∀ e ∈ O' \ (Xt1 ∪ Yq),
          marginalGain f Xt1 e ≤ c e * edlThreshold M B ε jx := by
        intro e he
        obtain ⟨heO', heXY⟩ := Finset.mem_sdiff.mp he
        have heX1 : e ∉ Xt1 := fun h => heXY (Finset.mem_union_left _ h)
        have heYq : e ∉ Yq := fun h => heXY (Finset.mem_union_right _ h)
        have heXj : e ∉ xAfterIter st.events jx :=
          fun h => heX1 (Finset.mem_insert_of_mem (hafter.1 h))
        have heYj : e ∉ yAfterIter st.events jx := fun h => heYq (hafter.2 h)
        have hfit : modularSum c (xAfterIter st.events jx) + c e ≤ B := by
          have hc_sub : modularSum c (xAfterIter st.events jx) ≤ modularSum c Xt :=
            modularSum_le_of_subset hafter.1 fun x hx =>
              (hc_pos x (htr.subX (hXt1_sub_X (Finset.mem_insert_of_mem hx)))).le
          have hce_le : c e ≤ c r := hr_max.cost_le (Finset.erase_subset r O heO')
          linarith
        have hrej :=
          (htr.rej_after jx hjx_lt e (hO.subset (Finset.erase_subset r O heO')) heXj heYj).1 hfit
        exact (hf.marginalGain_le e (hafter.1.trans (Finset.subset_insert _ _)) heX1).trans hrej.le
      have hsum_le : ∑ e ∈ O' \ (Xt1 ∪ Yq), marginalGain f Xt1 e ≤
          modularSum c (O' \ (Xt1 ∪ Yq)) * edlThreshold M B ε jx := by
        rw [modularSum, Finset.sum_mul]; exact Finset.sum_le_sum hterm
      have hcost_cmp : modularSum c (O' \ (Xt1 ∪ Yq)) ≤ modularSum c (Xt1 \ O') := by
        have h1 : modularSum c (O' \ (Xt1 ∪ Yq)) ≤ modularSum c (O' \ Xt1) :=
          modularSum_le_of_subset (fun e he => by
            obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
            exact Finset.mem_sdiff.mpr ⟨h1, fun h => h2 (Finset.mem_union_left _ h)⟩)
            fun e he =>
              (hc_pos e (hO.subset (Finset.erase_subset r O (Finset.mem_sdiff.mp he).1))).le
        exact h1.trans (modularSum_sdiff_le_of_le c (by linarith))
      have hth_rel : edlThreshold M B ε jx =
          (1 / (1 - epsPrime ε)) * edlThreshold M B ε st.events[ix].iter := by
        rw [hjx_eq, edlThreshold_succ]; field_simp [h1m0.ne']
      have hsum_ge := sum_gain_prefix_ge_mul_threshold htr hc_pos hM hB hε0 hε1 hix hsideX
        (Finset.sdiff_subset (s := Xt1) (t := O'))
      calc ∑ e ∈ O' \ (Xt1 ∪ Yq), marginalGain f Xt1 e
          ≤ modularSum c (O' \ (Xt1 ∪ Yq)) * edlThreshold M B ε jx := hsum_le
        _ ≤ modularSum c (Xt1 \ O') * edlThreshold M B ε jx :=
            mul_le_mul_of_nonneg_right hcost_cmp (edlThreshold_nonneg hM hB hε0 hε1 jx)
        _ = (1 / (1 - epsPrime ε)) *
              (modularSum c (Xt1 \ O') * edlThreshold M B ε st.events[ix].iter) := by
            rw [hth_rel]; ring
        _ ≤ (1 / (1 - epsPrime ε)) * ∑ e ∈ Xt1 \ O', marginalGain f (beforeSet xL e) e :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    linarith
  -- Disjoint-sum combination fixing the missing `f X^{t+1}` accounting from `main.tex:403`
  have h1_le_inv : (1 : ℝ) ≤ 1 / (1 - epsPrime ε) :=
    (one_le_div h1m0).mpr (one_sub_epsPrime_lt_one hε0).le
  have hgainX_nn := htr.xList_gain_nonneg hc_pos hM hB hε0 hε1
  have hmain : f O ≤ 2 * f st.setY + f Xt1 + (1 / (1 - epsPrime ε)) * f st.setX + f {r} +
      epsPrime ε * (1 - epsPrime ε) * f O := by
    have hO_split : f O ≤ f (O ∪ Xt1) + f (O ∪ st.setY) :=
      le_union_add_union_of_disjoint hf hnonneg O Xt1 st.setY hdisj_Xt1_Y
    by_cases hr_in : r ∈ Xt1
    · have hOX_eq : O ∪ Xt1 = O' ∪ Xt1 := by
        ext e
        simp only [Finset.mem_union, O', Finset.mem_erase]
        constructor
        · rintro (heO | heX)
          · by_cases her : e = r
            · exact Or.inr (her ▸ hr_in)
            · exact Or.inl ⟨her, heO⟩
          · exact Or.inr heX
        · rintro (⟨_, heO⟩ | heX)
          · exact Or.inl heO
          · exact Or.inr heX
      have hr_in_OX : r ∈ O ∩ st.setX := Finset.mem_inter.mpr ⟨hr_max.mem, hXt1_sub_X hr_in⟩
      have hsplit_r : ∑ e ∈ O ∩ st.setX, marginalGain f (beforeSet xL e) e =
          marginalGain f (beforeSet xL r) r +
            ∑ e ∈ (O ∩ st.setX).erase r, marginalGain f (beforeSet xL e) e := by
        rw [add_comm]
        exact (Finset.sum_erase_add (O ∩ st.setX) _ hr_in_OX).symm
      have hdisj_rem : Disjoint ((O ∩ st.setX).erase r) (Xt1 \ O') := by
        refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        obtain ⟨hne, heOX⟩ := Finset.mem_erase.mp h1
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_erase.mpr ⟨hne, (Finset.mem_inter.mp heOX).1⟩)
      have hunion_sub : ((O ∩ st.setX).erase r) ∪ (Xt1 \ O') ⊆ st.setX :=
        Finset.union_subset ((Finset.erase_subset _ _).trans Finset.inter_subset_right)
          (Finset.sdiff_subset.trans hXt1_sub_X)
      have hsum_comb : (∑ e ∈ (O ∩ st.setX).erase r, marginalGain f (beforeSet xL e) e) +
          (1 / (1 - epsPrime ε)) * (∑ e ∈ Xt1 \ O', marginalGain f (beforeSet xL e) e) ≤
          (1 / (1 - epsPrime ε)) * f st.setX := by
        have hnn1 : 0 ≤ ∑ e ∈ (O ∩ st.setX).erase r, marginalGain f (beforeSet xL e) e :=
          Finset.sum_nonneg fun e he => hgainX_nn e
            (List.mem_toFinset.mp
              (htr.setX_eq ▸ (Finset.mem_inter.mp (Finset.erase_subset _ _ he)).2))
        have hmul1 : ∑ e ∈ (O ∩ st.setX).erase r, marginalGain f (beforeSet xL e) e ≤
            (1 / (1 - epsPrime ε)) *
              ∑ e ∈ (O ∩ st.setX).erase r, marginalGain f (beforeSet xL e) e := by
          simpa using mul_le_mul_of_nonneg_right h1_le_inv hnn1
        have hsum_tot : (∑ e ∈ (O ∩ st.setX).erase r, marginalGain f (beforeSet xL e) e) +
            (∑ e ∈ Xt1 \ O', marginalGain f (beforeSet xL e) e) ≤ f st.setX := by
          rw [← Finset.sum_union hdisj_rem, htr.setX_eq]
          exact sum_marginalGain_beforeSet_subset_le f h0 htr.xList_nodup hgainX_nn
            (htr.setX_eq ▸ hunion_sub)
        have hmul_tot :=
          mul_le_mul_of_nonneg_left hsum_tot (by positivity : (0 : ℝ) ≤ 1 / (1 - epsPrime ε))
        linarith
      have hmr : marginalGain f (beforeSet xL r) r ≤ f {r} :=
        marginalGain_le_singleton hf hnonneg h0 _ r
      rw [hOX_eq] at hO_split
      linarith
    · have hOX_le : f (O ∪ Xt1) ≤ f (O' ∪ Xt1) + f {r} := by
        have heq : insert r (O' ∪ Xt1) = O ∪ Xt1 := by
          rw [← Finset.insert_union, Finset.insert_erase hr_max.mem]
        rw [← heq]
        exact insert_le_add_singleton hf hnonneg r (O' ∪ Xt1)
      have hdisj_rem : Disjoint (O ∩ st.setX) (Xt1 \ O') := by
        refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        obtain ⟨heO, _⟩ := Finset.mem_inter.mp h1
        obtain ⟨heX1, heNotO'⟩ := Finset.mem_sdiff.mp h2
        have her : e = r := by
          by_contra hne
          exact heNotO' (Finset.mem_erase.mpr ⟨hne, heO⟩)
        exact hr_in (her ▸ heX1)
      have hunion_sub : (O ∩ st.setX) ∪ (Xt1 \ O') ⊆ st.setX :=
        Finset.union_subset Finset.inter_subset_right (Finset.sdiff_subset.trans hXt1_sub_X)
      have hsum_comb : (∑ e ∈ O ∩ st.setX, marginalGain f (beforeSet xL e) e) +
          (1 / (1 - epsPrime ε)) * (∑ e ∈ Xt1 \ O', marginalGain f (beforeSet xL e) e) ≤
          (1 / (1 - epsPrime ε)) * f st.setX := by
        have hnn1 : 0 ≤ ∑ e ∈ O ∩ st.setX, marginalGain f (beforeSet xL e) e :=
          Finset.sum_nonneg fun e he => hgainX_nn e
            (List.mem_toFinset.mp (htr.setX_eq ▸ (Finset.mem_inter.mp he).2))
        have hmul1 : ∑ e ∈ O ∩ st.setX, marginalGain f (beforeSet xL e) e ≤
            (1 / (1 - epsPrime ε)) * ∑ e ∈ O ∩ st.setX, marginalGain f (beforeSet xL e) e := by
          simpa using mul_le_mul_of_nonneg_right h1_le_inv hnn1
        have hsum_tot : (∑ e ∈ O ∩ st.setX, marginalGain f (beforeSet xL e) e) +
            (∑ e ∈ Xt1 \ O', marginalGain f (beforeSet xL e) e) ≤ f st.setX := by
          rw [← Finset.sum_union hdisj_rem, htr.setX_eq]
          exact sum_marginalGain_beforeSet_subset_le f h0 htr.xList_nodup hgainX_nn
            (htr.setX_eq ▸ hunion_sub)
        have hmul_tot :=
          mul_le_mul_of_nonneg_left hsum_tot (by positivity : (0 : ℝ) ≤ 1 / (1 - epsPrime ε))
        linarith
      linarith
  have hXt1_le_S : f Xt1 ≤ S_val :=
    le_trans (by rw [hXt1_eq]; exact val_prefix_le_setX htr hc_pos hM hB hε0 hε1 (mx + 1)) hSX
  have hmulX : (1 / (1 - epsPrime ε)) * f st.setX ≤ (1 / (1 - epsPrime ε)) * S_val :=
    mul_le_mul_of_nonneg_left hSX (by positivity)
  have hcomb : (1 - epsPrime ε * (1 - epsPrime ε)) * f O ≤
      ((5 - 4 * epsPrime ε) / (1 - epsPrime ε)) * S_val := by
    have heq : 4 * S_val + 1 / (1 - epsPrime ε) * S_val =
        ((5 - 4 * epsPrime ε) / (1 - epsPrime ε)) * S_val := by
      field_simp [h1m0.ne']; ring
    linarith
  have hden_pos : 0 < 1 - epsPrime ε * (1 - epsPrime ε) := by nlinarith
  have hfac : (5 - 4 * epsPrime ε) / (1 - epsPrime ε) ≤
      (5 + ε) * (1 - epsPrime ε * (1 - epsPrime ε)) := by
    rw [div_le_iff₀ h1m0]
    have hlhs : (5 + ε) * (1 - epsPrime ε * (1 - epsPrime ε)) * (1 - epsPrime ε) =
        (5 + 14 * epsPrime ε) * (1 - epsPrime ε * (1 - epsPrime ε)) * (1 - epsPrime ε) := by
      rw [epsPrime_mul_14 ε]
    have hpoly : (5 + 14 * epsPrime ε) * (1 - epsPrime ε * (1 - epsPrime ε)) * (1 - epsPrime ε) -
        (5 - 4 * epsPrime ε) =
        epsPrime ε * (8 - 18 * epsPrime ε + 23 * epsPrime ε ^ 2 - 14 * epsPrime ε ^ 3) := by ring
    have hpos_inner : 0 < 8 - 18 * epsPrime ε + 23 * epsPrime ε ^ 2 - 14 * epsPrime ε ^ 3 := by
      nlinarith [sq_nonneg (epsPrime ε)]
    nlinarith
  have hmul_S : (1 - epsPrime ε * (1 - epsPrime ε)) * f O ≤
      (1 - epsPrime ε * (1 - epsPrime ε)) * ((5 + ε) * S_val) := by
    calc (1 - epsPrime ε * (1 - epsPrime ε)) * f O
        ≤ ((5 - 4 * epsPrime ε) / (1 - epsPrime ε)) * S_val := hcomb
      _ ≤ (5 + ε) * (1 - epsPrime ε * (1 - epsPrime ε)) * S_val :=
          mul_le_mul_of_nonneg_right hfac hS_nn
      _ = (1 - epsPrime ε * (1 - epsPrime ε)) * ((5 + ε) * S_val) := by ring
  exact le_of_mul_le_mul_left hmul_S hden_pos

/-- **Lemma 1 (`lem:r-small`, `main.tex:273-275`, trace form)**: for any Step-2 execution trace
whose preprocessing value satisfies `M ≤ f O ≤ 19 * M`, and any candidate value `S_val`
dominating `f X`, `f Y`, and `f {r}`, if `c r < (1 - \epsilon') B` then
`f O ≤ (5 + \epsilon) S_val`. -/
theorem lemma_r_small_of_trace
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0)
    {c : α → ℝ} {M B ε S_val : ℝ} {V : Finset α} {st : EDLState α}
    (htr : EDLTraceSpec f c M B ε V (edlLastIter ε + 1) st)
    (hc_pos : ∀ e ∈ V, 0 < c e) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    {O : Finset α} {r : α} (hO : IsFeasible V c B O) (hr_max : IsMaxCostElem c O r)
    (hM_le : M ≤ f O) (hopt_le : f O ≤ 19 * M)
    (hr_small : c r < (1 - epsPrime ε) * B)
    (hSX : f st.setX ≤ S_val) (hSY : f st.setY ≤ S_val) (hSr : f {r} ≤ S_val) :
    f O ≤ (5 + ε) * S_val := by
  have hM : 0 ≤ M := by linarith [hnonneg O]
  have hS_nn : 0 ≤ S_val := (hnonneg st.setX).trans hSX
  have hcr_le : c r ≤ B := (modularSum_le_of_subset (Finset.singleton_subset_iff.mpr hr_max.mem)
    fun x hx => (hc_pos x (hO.subset hx)).le).trans hO.cost_le |> fun h => by
      simpa [modularSum] using h
  by_cases hX : B < modularSum c st.setX + c r
  · by_cases hY : B < modularSum c st.setY + c r
    · -- Case 1: both exceed `B - c r`
      obtain ⟨ix, hix, hsideX, hXt_le, hXt1_gt, ⟨mx, _, hXt1_eq⟩⟩ :=
        exists_first_exceed_left htr hcr_le hX
      obtain ⟨iy, hiy_sw, hsideY_sw, hYu_le, hYu1_gt, ⟨my, _, hYu1_eq⟩⟩ :=
        exists_first_exceed_left htr.swap hcr_le hY
      simp only [EDLState.swap_events, List.length_map] at hiy_sw
      simp only [EDLState.swap_events, List.getElem_map, EDLEvent.swap_elem, EDLEvent.swap_side,
        EDLEvent.swap_xBefore, xListOf_map_swap] at hsideY_sw hYu_le hYu1_gt hYu1_eq
      have hsideY : st.events[iy].side = .right := by
        cases hs : st.events[iy].side <;> simp [hs] at hsideY_sw ⊢
      have hne_ixy : ix ≠ iy := by
        intro heq; subst heq; rw [hsideX] at hsideY; cases hsideY
      rcases lt_or_gt_of_ne hne_ixy with hix_lt_iy | hiy_lt_ix
      · -- Symmetric case `ix < iy`: apply `case1_asym` to `htr.swap`
        exact lemma_r_small_case1_asym hf hnonneg h0 htr.swap hc_pos hM hB hε0 hε1
          hO hr_max hopt_le hr_small hSY hSX hSr
          (by simpa using hiy_sw) (by simpa using hix)
          (by simp [hsideY]) (by simp [hsideX])
          (by simpa using hYu_le) (by simpa using hYu1_gt)
          (by simpa using hXt_le) (by simpa using hXt1_gt)
          (mx := my) (my := mx)
          (by simpa [xListOf_map_swap] using hYu1_eq)
          (by simpa [yListOf_map_swap] using hXt1_eq)
          hix_lt_iy
      · exact lemma_r_small_case1_asym hf hnonneg h0 htr hc_pos hM hB hε0 hε1
          hO hr_max hopt_le hr_small hSX hSY hSr hix hiy_sw hsideX hsideY
          hXt_le hXt1_gt hYu_le hYu1_gt hXt1_eq hYu1_eq hiy_lt_ix
    · -- Case 2: `X` exceeds, `Y` does not
      exact lemma_r_small_case2_asym hf hnonneg h0 htr hc_pos hB hε0 hε1
        hO hr_max hM_le hopt_le hr_small hSX hSY hSr hX (le_of_not_gt hY)
  · by_cases hY : B < modularSum c st.setY + c r
    · -- Case 2 (symmetric): `Y` exceeds, `X` does not
      exact lemma_r_small_case2_asym hf hnonneg h0 htr.swap hc_pos hB hε0 hε1
        hO hr_max hM_le hopt_le hr_small hSY hSX hSr hY (le_of_not_gt hX)
    · -- Case 3: both `c(X) ≤ B - c r` and `c(Y) ≤ B - c r`
      have hX_le : modularSum c st.setX + c r ≤ B := le_of_not_gt hX
      have hY_le : modularSum c st.setY + c r ≤ B := le_of_not_gt hY
      have hBX := union_sub_le_of_cost_le hf htr hc_pos hM hB hε0 hε1 hO.subset
        (Finset.Subset.refl O) hr_max hX_le
      have hBY := union_sub_le_of_cost_le hf htr.swap hc_pos hM hB hε0 hε1 hO.subset
        (Finset.Subset.refl O) hr_max hY_le
      simp only [EDLState.swap_setX, EDLState.swap_setY, EDLState.swap_events,
        yListOf_map_swap] at hBY
      have hgainY_nn : ∀ e ∈ yListOf st.events,
          0 ≤ marginalGain f (beforeSet (yListOf st.events) e) e := by
        simpa [EDLState.swap_events, xListOf_map_swap] using
          htr.swap.xList_gain_nonneg hc_pos hM hB hε0 hε1
      have hsumY_le : ∑ e ∈ O ∩ st.setY, marginalGain f (beforeSet (yListOf st.events) e) e ≤
          f st.setY := by
        rw [htr.setY_eq]
        exact sum_marginalGain_beforeSet_subset_le f h0 htr.yList_nodup hgainY_nn
          (htr.setY_eq ▸ Finset.inter_subset_right)
      have hsumX_le : ∑ e ∈ O ∩ st.setX,
          marginalGain f (beforeSet (xListOf st.events) e) e ≤ f st.setX := by
        rw [htr.setX_eq]
        exact sum_marginalGain_beforeSet_subset_le f h0 htr.xList_nodup
          (htr.xList_gain_nonneg hc_pos hM hB hε0 hε1)
          (htr.setX_eq ▸ Finset.inter_subset_right)
      have hlast_le : modularSum c O * edlThreshold M B ε (edlLastIter ε) ≤
          epsPrime ε * (1 - epsPrime ε) * f O := by
        have hth := edlThreshold_last_le hM hB hε0 hε1
        have hth_nn := edlThreshold_nonneg hM hB hε0 hε1 (edlLastIter ε)
        have h1 : modularSum c O * edlThreshold M B ε (edlLastIter ε) ≤
            B * (epsPrime ε * (1 - epsPrime ε) * M / (5 * B)) :=
          (mul_le_mul_of_nonneg_right hO.cost_le hth_nn).trans (mul_le_mul_of_nonneg_left hth hB.le)
        have hcancel : B * (epsPrime ε * (1 - epsPrime ε) * M / (5 * B)) =
            epsPrime ε * (1 - epsPrime ε) * M / 5 := by field_simp [hB.ne']
        have hprod_nn : 0 ≤ epsPrime ε * (1 - epsPrime ε) := by
          have := epsPrime_pos hε0; have := one_sub_epsPrime_pos hε1; positivity
        have hM_fO :
            epsPrime ε * (1 - epsPrime ε) * M / 5 ≤ epsPrime ε * (1 - epsPrime ε) * f O := by
          have : epsPrime ε * (1 - epsPrime ε) * M ≤ epsPrime ε * (1 - epsPrime ε) * f O :=
            mul_le_mul_of_nonneg_left hM_le hprod_nn
          linarith [mul_nonneg hprod_nn hM]
        linarith
      have hO_union := le_union_add_union_of_disjoint hf hnonneg O st.setX st.setY htr.disj
      have hcomb : (1 - 2 * epsPrime ε * (1 - epsPrime ε)) * f O ≤ 4 * S_val := by linarith
      have hep_lt : epsPrime ε < 1 / 14 := epsPrime_lt_inv_14 hε1
      have hep0 : 0 < epsPrime ε := epsPrime_pos hε0
      have hden_ge : (4 / 5 : ℝ) ≤ 1 - 2 * epsPrime ε * (1 - epsPrime ε) := by nlinarith
      have hfO_nn : 0 ≤ f O := hnonneg O
      nlinarith

/-- **Lemma 1 (`lem:r-small`, `main.tex:273-275`, repaired `\EDL^+`)**: for any `SMK` instance,
`ε ∈ (0, 1)`, optimal solution `O`, and max-cost item `r ∈ O` with `c r < (1 - \epsilon') B`,
repaired `\EDL^+` (`edl`) satisfies `f O ≤ (5 + \epsilon) f S`. -/
theorem lemma_r_small
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hnonneg : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0)
    {c : α → ℝ} {B ε : ℝ} (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (xs : List α)
    (hc_pos : ∀ e ∈ xs.toFinset, 0 < c e) (hc_le : ∀ e ∈ xs.toFinset, c e ≤ B)
    {O : Finset α} {r : α} (hO : IsOptimal xs.toFinset f c B O)
    (hr_max : IsMaxCostElem c O r)
    (hr_small : c r < (1 - epsPrime ε) * B) :
    f O ≤ (5 + ε) * f (edl f c B ε xs) := by
  set u := xs.eraseDups
  have hu_fin : u.toFinset = xs.toFinset := List.toFinset_eraseDups xs
  by_cases hemp : u.isEmpty = true
  · have hV : xs.toFinset = ∅ := by
      rw [← hu_fin, List.isEmpty_iff.mp hemp, List.toFinset_nil]
    have hO_eq : O = ∅ := Finset.subset_empty.mp (hV ▸ hO.feasible.subset)
    exact (Finset.notMem_empty r (hO_eq ▸ hr_max.mem)).elim
  · have hne_u : u.isEmpty = false := Bool.eq_false_iff.mpr hemp
    have hc_pos_u : ∀ e ∈ u.toFinset, 0 < c e := fun e he => hc_pos e (hu_fin ▸ he)
    have hc_le_u : ∀ e ∈ u.toFinset, c e ≤ B := fun e he => hc_le e (hu_fin ▸ he)
    have hO_u : IsOptimal u.toFinset f c B O := by simpa [hu_fin] using hO
    have hout := la17WithBest_spec hf hnonneg h0 hB u hc_pos_u hc_le_u
    set out := la17WithBest f c B u
    set st := edlLoop f c out.solVal B ε u (edlLastIter ε + 1)
    have htr := edlLoop_traceSpec (M := out.solVal) (ε := ε) hf h0 hB u hc_pos_u
      (edlLastIter ε + 1)
    have hM_le : out.solVal ≤ f O := hout.2.1 ▸ hO_u.le_of_feasible hout.1
    have hopt_le : f O ≤ 19 * out.solVal := by
      have h17 := hout.2.2.2.2.2.2 O hO_u.feasible
      have hnn : 0 ≤ out.solVal := hout.2.1 ▸ hnonneg out.sol
      linarith
    have hed_eq : edl f c B ε xs = edlSelect st out.bestSingle out.bestSingleVal :=
      edl_eq_select_of_nonempty f c B ε hne_u
    have hsel := edlSelect_spec f htr.valX_eq htr.valY_eq hout.2.2.2.1
    rw [hed_eq]
    have hSr : f {r} ≤ f (edlSelect st out.bestSingle out.bestSingleVal) :=
      ((hout.2.2.2.2.1 r (hO_u.feasible.subset hr_max.mem)).trans_eq hout.2.2.2.1).trans
        hsel.2.2.2
    exact lemma_r_small_of_trace hf hnonneg h0 htr hc_pos_u hB hε0 hε1
      hO_u.feasible hr_max hM_le hopt_le hr_small hsel.2.1 hsel.2.2.1 hSr

end Lemma1

end Papers.arxiv_2405_12252
