module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Martín Costa, Ermiya
   Farokhnejad, Silvio Lattanzi, Nikos Parotsidis, "Almost Optimal Fully Dynamic $k$-Center
   Clustering with Recourse", arXiv:2410.11470, https://arxiv.org/abs/2410.11470. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2410_11470.DynamicMIS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executable Dynamic MIS Algorithm and Expected Update Time (`lem:soheil`, Part 2)

This module provides a concrete executable vertex-update algorithm (`stepMISDelete`,
`stepMISInsert`) maintaining `lexMIS G π` and earlier-neighbor blocker counts, proving exact
invariant preservation and operational work bounds. Together with `DynamicMIS.lean`, this
unconditionally proves Lemma 2.1 (`lem:soheil`) of `arXiv:2410.11470`: expected worst-case
recourse at most `1` and expected worst-case update time `O(n)` (hence `O(n log⁴ n)`).

## Main definitions

* `Papers.arxiv_2410_11470.MISState`, `MISState.Valid`: priority ordering, maintained MIS, and
  earlier-neighbor blocker count invariant.
* `Papers.arxiv_2410_11470.stepMISDelete`, `stepMISInsert`: executable single-vertex deletion
  and insertion routines returning `(newState, workCost)`.
* `Papers.arxiv_2410_11470.mkMISState`: canonical `MISState` for a priority ordering.

## Main results

* `stepMISDelete_spec`, `stepMISInsert_spec`: invariant preservation and deterministic work bound
  `work ≤ 3 * (n + 1) * (1 + |I ∆ I'|)`.
* `lem_soheil_delete`, `lem_soheil_insert`: Lemma 2.1 (`lem:soheil`) — expected worst-case
  recourse `≤ 1` and expected worst-case update time `≤ 6 * (n + 1)`.
-/

public section

namespace Papers.arxiv_2410_11470

open scoped symmDiff

variable {V : Type*} [DecidableEq V]

/-- State of the executable dynamic lexicographically-first MIS algorithm, storing the active
vertex priority list `order`, current MIS `mis`, and for each vertex `w` the count `blockers w`
of neighbors earlier in `order` that belong to `mis`. -/
structure MISState (V : Type*) where
  /-- Active vertices ordered by priority. -/
  order : List V
  /-- Maintained maximal independent set `lexMIS G order`. -/
  mis : Finset V
  /-- Count of MIS neighbors appearing strictly earlier in `order`. -/
  blockers : V → ℕ

/-- Representation invariant for `MISState`: `order` has no duplicates, `mis = lexMIS G order`,
and `blockers` tracks the exact count of earlier MIS neighbors for every vertex in `order`. -/
structure MISState.Valid (G : SimpleGraph V) [DecidableRel G.Adj] (st : MISState V) : Prop where
  /-- The priority ordering contains each active vertex at most once. -/
  nodup : st.order.Nodup
  /-- The maintained independent set equals `lexMIS G st.order`. -/
  mis_eq : st.mis = lexMIS G st.order
  /-- For every vertex at index `i`, `blockers` equals its count of earlier MIS neighbors. -/
  blockers_eq : ∀ (i : ℕ) (hi : i < st.order.length),
    st.blockers st.order[i] =
      ((st.order.take i).filter fun u => decide (u ∈ st.mis ∧ G.Adj u st.order[i])).length

/-- Update `blockers` across a suffix `suff` after `w` either enters (`entered = true`) or leaves
(`entered = false`) the MIS, returning the updated blocker function and scan work `suff.length`. -/
def updateBlockersOnSuffix (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V) (entered : Bool) (blockers : V → ℕ) (suff : List V) : (V → ℕ) × ℕ :=
  (fun z =>
    if z ∈ suff ∧ G.Adj w z then
      if entered then blockers z + 1 else blockers z - 1
    else blockers z,
   suff.length)

/-- Sweep a suffix `suff` in priority order, flipping each vertex `w` whose current membership in
`curMis` disagrees with `curBlockers w == 0`, updating `curBlockers` across the remaining suffix
only on flipped vertices, and accumulating the exact operational work count. -/
def sweepRepair (G : SimpleGraph V) [DecidableRel G.Adj]
    (curMis : Finset V) (curBlockers : V → ℕ) : List V → Finset V × (V → ℕ) × ℕ
  | [] => (curMis, curBlockers, 0)
  | w :: rest =>
    let shouldBeIn : Bool := decide (curBlockers w = 0)
    let isIn : Bool := decide (w ∈ curMis)
    if isIn = shouldBeIn then
      let (m', b', cost) := sweepRepair G curMis curBlockers rest
      (m', b', cost + 1)
    else
      let nextMis := if shouldBeIn then insert w curMis else curMis.erase w
      let (nextBlockers, scanCost) := updateBlockersOnSuffix G w shouldBeIn curBlockers rest
      let (m', b', cost) := sweepRepair G nextMis nextBlockers rest
      (m', b', cost + 1 + scanCost)

/-- Executable vertex deletion in `SimpleDynamicLexMIS`: removes `v` from `st.order`, repairs the
suffix after `v` only if `v ∈ st.mis`, and returns `(newState, workCost)`. -/
def stepMISDelete (G : SimpleGraph V) [DecidableRel G.Adj] (st : MISState V) (v : V) :
    MISState V × ℕ :=
  let pref := st.order.takeWhile (· != v)
  let tail := st.order.dropWhile (· != v)
  let suff := tail.tail
  let newOrder := pref ++ suff
  if v ∉ st.mis then
    (⟨newOrder, st.mis, st.blockers⟩, st.order.length + 1)
  else
    let mis0 := st.mis.erase v
    let (blockers0, initScan) := updateBlockersOnSuffix G v false st.blockers suff
    let (finalMis, finalBlockers, repairCost) := sweepRepair G mis0 blockers0 suff
    (⟨newOrder, finalMis, finalBlockers⟩, st.order.length + 1 + initScan + repairCost)

/-- Executable vertex insertion in `SimpleDynamicLexMIS`: inserts `v` at position `pos` in
`st.order`, counts its earlier MIS neighbors in `pref`, and if unblocked repairs `suff`, returning
`(newState, workCost)`. -/
def stepMISInsert (G : SimpleGraph V) [DecidableRel G.Adj] (st : MISState V) (v : V) (pos : ℕ) :
    MISState V × ℕ :=
  let pref := st.order.take pos
  let suff := st.order.drop pos
  let newOrder := pref ++ v :: suff
  let bv := (pref.filter fun u => decide (u ∈ st.mis ∧ G.Adj u v)).length
  let blockers0 := Function.update st.blockers v bv
  if bv > 0 then
    (⟨newOrder, st.mis, blockers0⟩, newOrder.length + pref.length + 1)
  else
    let mis0 := insert v st.mis
    let (blockers1, initScan) := updateBlockersOnSuffix G v true blockers0 suff
    let (finalMis, finalBlockers, repairCost) := sweepRepair G mis0 blockers1 suff
    (⟨newOrder, finalMis, finalBlockers⟩,
      newOrder.length + pref.length + 1 + initScan + repairCost)

private theorem lexMIS_mem_iff_no_earlier_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (pref suff : List V) (w : V) (hw : w ∉ pref) (hnd : (pref ++ w :: suff).Nodup) :
    w ∈ lexMIS G (pref ++ w :: suff) ↔
      ∀ u ∈ pref, u ∈ lexMIS G pref → ¬ G.Adj u w := by
  have hprefix : ∀ (a b : List V) (x : V), x ∉ b →
      (x ∈ (a ++ b).foldl (lexMISStep G) ∅ ↔ x ∈ a.foldl (lexMISStep G) ∅) := by
    intro a b x hxb
    rw [List.foldl_append]
    constructor
    · intro hx
      have hsub := foldl_lexMISStep_subset_union G (a.foldl (lexMISStep G) ∅) b hx
      rcases Finset.mem_union.1 hsub with h | h
      · exact h
      · exact absurd (List.mem_toFinset.1 h) hxb
    · intro hx
      exact subset_foldl_lexMISStep G _ b hx
  have hwnot_suff : w ∉ suff := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  rw [lexMIS_eq_foldl]
  have h1 : w ∈ (pref ++ w :: suff).foldl (lexMISStep G) ∅ ↔
      w ∈ (pref ++ [w]).foldl (lexMISStep G) ∅ := by
    have hassoc : pref ++ w :: suff = (pref ++ [w]) ++ suff := by simp
    rw [hassoc]
    exact hprefix (pref ++ [w]) suff w hwnot_suff
  rw [h1, List.foldl_append, List.foldl_cons, List.foldl_nil, lexMISStep_eq]
  have hwnot_pref : w ∉ pref.foldl (lexMISStep G) ∅ := fun hm =>
    hw (List.mem_toFinset.1 (lexMIS_subset G pref hm))
  split_ifs with h
  · constructor
    · intro _ u _ hu; exact h u hu
    · intro _; exact Finset.mem_insert_self w _
  · constructor
    · intro hm; exact absurd hm hwnot_pref
    · intro hno
      exfalso
      apply h
      intro u hu
      exact hno u (List.mem_toFinset.1 (lexMIS_subset G pref hu)) hu

private theorem length_filter_update_insert {l : List V} (hnd : l.Nodup) {I : Finset V} {w : V}
    (hwl : w ∈ l) (hwI : w ∉ I) (P : V → Prop) [DecidablePred P] :
    (l.filter fun u => decide (u ∈ insert w I ∧ P u)).length =
      (l.filter fun u => decide (u ∈ I ∧ P u)).length + (if P w then 1 else 0) := by
  have htoFin : ∀ (q : V → Bool),
      (l.filter q).length = (l.toFinset.filter fun u => q u = true).card := fun q => by
    have hndf : (l.filter q).Nodup := hnd.filter q
    rw [← List.toFinset_card_of_nodup hndf]
    congr 1; ext u; simp
  rw [htoFin, htoFin]
  by_cases hPw : P w
  · have hEq : (l.toFinset.filter fun u => decide (u ∈ insert w I ∧ P u) = true) =
        insert w (l.toFinset.filter fun u => decide (u ∈ I ∧ P u) = true) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, List.mem_toFinset, decide_eq_true_eq]
      by_cases huw : u = w
      · subst huw; simp [hwl, hPw]
      · simp [huw]
    rw [hEq, Finset.card_insert_of_notMem (by simp [hwI])]
    simp [hPw]
  · have hEq : (l.toFinset.filter fun u => decide (u ∈ insert w I ∧ P u) = true) =
        (l.toFinset.filter fun u => decide (u ∈ I ∧ P u) = true) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, List.mem_toFinset, decide_eq_true_eq]
      by_cases huw : u = w
      · subst huw; simp [hPw]
      · simp [huw]
    rw [hEq]
    simp [hPw]

private theorem length_filter_update_erase {l : List V} (hnd : l.Nodup) {I : Finset V} {w : V}
    (hwl : w ∈ l) (hwI : w ∈ I) (P : V → Prop) [DecidablePred P] :
    (l.filter fun u => decide (u ∈ I.erase w ∧ P u)).length =
      (l.filter fun u => decide (u ∈ I ∧ P u)).length - (if P w then 1 else 0) := by
  have h := length_filter_update_insert hnd hwl (Finset.notMem_erase w I) P
  rw [Finset.insert_erase hwI] at h
  omega

private theorem sweepRepair_blockers_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : Finset V) (b : V → ℕ) (l : List V) {u : V} (hu : u ∉ l) :
    (sweepRepair G m b l).2.1 u = b u := by
  induction l generalizing m b with
  | nil => rfl
  | cons a t iht =>
    have hut : u ∉ t := fun h => hu (List.mem_cons_of_mem a h)
    simp only [sweepRepair]
    split_ifs
    · exact iht m b hut
    · rw [iht _ _ hut]
      simp [updateBlockersOnSuffix, hut]
    · rw [iht _ _ hut]
      simp [updateBlockersOnSuffix, hut]

private theorem lexMIS_mem_append_iff_left (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : List V} {u : V} (hub : u ∉ b) :
    u ∈ lexMIS G (a ++ b) ↔ u ∈ lexMIS G a := by
  rw [lexMIS_eq_foldl, lexMIS_eq_foldl, List.foldl_append]
  constructor
  · intro hx
    rcases Finset.mem_union.1 (foldl_lexMISStep_subset_union G _ b hx) with h | h
    · exact h
    · exact absurd (List.mem_toFinset.1 h) hub
  · intro hx; exact subset_foldl_lexMISStep G _ _ hx

/-- Core correctness and work-accounting invariant for `sweepRepair`. -/
private theorem sweepRepair_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    (pref suff : List V) (hnd : (pref ++ suff).Nodup)
    (curMis : Finset V) (curBlockers : V → ℕ)
    (hpref : ∀ u ∈ pref, u ∈ curMis ↔ u ∈ lexMIS G pref)
    (hsub : curMis ⊆ (pref ++ suff).toFinset)
    (hblock : ∀ (j : ℕ) (hj : j < suff.length),
      curBlockers suff[j] =
        ((pref ++ suff.take j).filter fun u => decide (u ∈ curMis ∧ G.Adj u suff[j])).length) :
    let res := sweepRepair G curMis curBlockers suff
    res.1 = lexMIS G (pref ++ suff) ∧
    (∀ (j : ℕ) (hj : j < suff.length),
      res.2.1 suff[j] =
        ((pref ++ suff.take j).filter fun u => decide (u ∈ res.1 ∧ G.Adj u suff[j])).length) ∧
    res.2.2 ≤ suff.length + suff.length * (curMis ∆ res.1).card := by
  induction suff generalizing pref curMis curBlockers with
  | nil =>
    simp only [sweepRepair, List.append_nil, List.length_nil, zero_mul, add_zero, le_refl, and_true]
    refine ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    ext x
    constructor
    · intro hx
      have hxpref : x ∈ pref := by simpa using hsub hx
      exact (hpref x hxpref).1 hx
    · intro hx
      have hxpref : x ∈ pref := List.mem_toFinset.1 (lexMIS_subset G pref hx)
      exact (hpref x hxpref).2 hx
  | cons w rest ih =>
    have hnd_app : (pref ++ [w] ++ rest).Nodup := by simpa using hnd
    have hwnot_pref : w ∉ pref := fun hm =>
      (List.nodup_append.1 hnd).2.2 w hm w List.mem_cons_self rfl
    have hwnot_rest : w ∉ rest := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
    have hbw : curBlockers w =
        (pref.filter fun u => decide (u ∈ curMis ∧ G.Adj u w)).length := by
      simpa using hblock 0 (Nat.zero_lt_succ _)
    have hbw_iff : curBlockers w = 0 ↔ ∀ u ∈ pref, u ∈ lexMIS G pref → ¬ G.Adj u w := by
      rw [hbw, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      constructor
      · intro h u hu hulex hadj
        have h' := h u hu
        simp only [decide_eq_true_eq, not_and] at h'
        exact h' ((hpref u hu).2 hulex) hadj
      · intro h u hu
        simp only [decide_eq_true_eq, not_and]
        intro hum hadj
        exact h u hu ((hpref u hu).1 hum) hadj
    have hw_lex : w ∈ lexMIS G (pref ++ [w]) ↔ curBlockers w = 0 := by
      have hsub_nd : (pref ++ [w]).Nodup :=
        List.nodup_append.2 ⟨(List.nodup_append.1 hnd).1, List.nodup_singleton w,
          fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb; exact fun h => hwnot_pref (h ▸ ha)⟩
      simpa [hbw_iff] using lexMIS_mem_iff_no_earlier_adj G pref [] w hwnot_pref hsub_nd
    have hpref_w : ∀ u ∈ pref, u ∈ lexMIS G (pref ++ [w]) ↔ u ∈ lexMIS G pref := by
      intro u hu
      have huw : u ∉ [w] := by
        simp only [List.mem_singleton]
        exact fun h => hwnot_pref (h ▸ hu)
      exact lexMIS_mem_append_iff_left G huw
    simp only [sweepRepair]
    by_cases hmatch : decide (w ∈ curMis) = decide (curBlockers w = 0)
    · simp only [hmatch, ↓reduceIte]
      have hw_cur : w ∈ curMis ↔ w ∈ lexMIS G (pref ++ [w]) := by
        rw [hw_lex]; simpa [decide_eq_decide] using hmatch
      have hpref' : ∀ u ∈ pref ++ [w], u ∈ curMis ↔ u ∈ lexMIS G (pref ++ [w]) := by
        intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · rw [hpref_w u hu]; exact hpref u hu
        · simp only [List.mem_singleton] at hu; subst hu; exact hw_cur
      have hsub' : curMis ⊆ (pref ++ [w] ++ rest).toFinset := by simpa using hsub
      have hblock' : ∀ (j : ℕ) (hj : j < rest.length),
          curBlockers rest[j] =
            ((pref ++ [w] ++ rest.take j).filter
              fun u => decide (u ∈ curMis ∧ G.Adj u rest[j])).length := by
        intro j hj
        have h := hblock (j + 1) (Nat.succ_lt_succ hj)
        simpa [List.take_succ_cons, List.append_assoc] using h
      obtain ⟨hres_mis, hres_blk, hres_cost⟩ := ih (pref ++ [w]) hnd_app curMis curBlockers
        hpref' hsub' hblock'
      have hres_mis' : (sweepRepair G curMis curBlockers rest).1 =
          lexMIS G (pref ++ w :: rest) := by
        simpa [List.append_assoc] using hres_mis
      refine ⟨hres_mis', ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
          rw [List.getElem_cons_zero, List.take_zero, List.append_nil,
            sweepRepair_blockers_of_notMem G curMis curBlockers rest hwnot_rest, hbw]
          congr 1
          refine List.filter_congr fun u hu => ?_
          have hu_not : u ∉ w :: rest := fun hm => (List.nodup_append.1 hnd).2.2 u hu u hm rfl
          have hux : u ∈ curMis ↔ u ∈ (sweepRepair G curMis curBlockers rest).1 := by
            rw [hres_mis', hpref u hu, lexMIS_mem_append_iff_left G hu_not]
          simp [hux]
        | succ j' =>
          have h := hres_blk j' (Nat.lt_of_succ_lt_succ hj)
          simpa [List.take_succ_cons, List.append_assoc] using h
      · calc (sweepRepair G curMis curBlockers rest).2.2 + 1
            ≤ rest.length + rest.length *
                (curMis ∆ (sweepRepair G curMis curBlockers rest).1).card + 1 :=
              Nat.add_le_add_right hres_cost 1
          _ ≤ (rest.length + 1) + (rest.length + 1) *
                (curMis ∆ (sweepRepair G curMis curBlockers rest).1).card := by
            have hmul := Nat.mul_le_mul_right
              (curMis ∆ (sweepRepair G curMis curBlockers rest).1).card (Nat.le_succ rest.length)
            linarith
    · simp only [hmatch, ↓reduceIte]
      set shouldBeIn := decide (curBlockers w = 0)
      set nextMis := if shouldBeIn then insert w curMis else curMis.erase w
      set nextBlockers := (updateBlockersOnSuffix G w shouldBeIn curBlockers rest).1
      have hw_next : w ∈ nextMis ↔ w ∈ lexMIS G (pref ++ [w]) := by
        rw [hw_lex]
        by_cases h0 : curBlockers w = 0 <;> simp [nextMis, shouldBeIn, h0]
      have hpref' : ∀ u ∈ pref ++ [w], u ∈ nextMis ↔ u ∈ lexMIS G (pref ++ [w]) := by
        intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · have huw : u ≠ w := fun h => hwnot_pref (h ▸ hu)
          rw [hpref_w u hu, ← hpref u hu]
          by_cases h0 : curBlockers w = 0 <;> simp [nextMis, shouldBeIn, h0, huw]
        · simp only [List.mem_singleton] at hu; subst hu; exact hw_next
      have hsub' : nextMis ⊆ (pref ++ [w] ++ rest).toFinset := by
        intro x hx
        by_cases h0 : curBlockers w = 0
        · simp only [nextMis, shouldBeIn, decide_eq_true h0, ↓reduceIte, Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · simp
          · simpa using hsub hx
        · simp only [nextMis, shouldBeIn, decide_eq_false h0, Bool.false_eq_true, ↓reduceIte,
            Finset.mem_erase] at hx
          simpa using hsub hx.2
      have hblock' : ∀ (j : ℕ) (hj : j < rest.length),
          nextBlockers rest[j] =
            ((pref ++ [w] ++ rest.take j).filter
              fun u => decide (u ∈ nextMis ∧ G.Adj u rest[j])).length := by
        intro j hj
        have hmem_rest : rest[j] ∈ rest := List.getElem_mem hj
        have hprev := hblock (j + 1) (Nat.succ_lt_succ hj)
        have hnd_take : (pref ++ [w] ++ rest.take j).Nodup := by
          have hsubl : List.Sublist (pref ++ [w] ++ rest.take j) (pref ++ [w] ++ rest) :=
            List.Sublist.append_left (List.take_sublist j rest) (pref ++ [w])
          exact hnd_app.sublist hsubl
        have hwl : w ∈ pref ++ [w] ++ rest.take j := by simp
        simp only [List.getElem_cons_succ, List.take_succ_cons] at hprev
        have hprev' : curBlockers rest[j] =
            ((pref ++ [w] ++ rest.take j).filter
              fun u => decide (u ∈ curMis ∧ G.Adj u rest[j])).length := by
          simpa [List.append_assoc] using hprev
        by_cases h0 : curBlockers w = 0
        · have hwnot : w ∉ curMis := fun hm =>
            hmatch (by simp [shouldBeIn, hm, h0])
          have hnb : nextBlockers rest[j] =
              curBlockers rest[j] + (if G.Adj w rest[j] then 1 else 0) := by
            simp only [nextBlockers, updateBlockersOnSuffix, shouldBeIn, decide_eq_true h0,
              ↓reduceIte, hmem_rest, true_and]
            split_ifs <;> rfl
          rw [hnb, hprev']
          have hnm : nextMis = insert w curMis := by simp [nextMis, shouldBeIn, h0]
          rw [hnm, length_filter_update_insert hnd_take hwl hwnot (fun u => G.Adj u rest[j])]
        · have hwin : w ∈ curMis := by
            by_contra hm
            exact hmatch (by simp [shouldBeIn, hm, h0])
          have hnb : nextBlockers rest[j] =
              curBlockers rest[j] - (if G.Adj w rest[j] then 1 else 0) := by
            simp only [nextBlockers, updateBlockersOnSuffix, shouldBeIn, decide_eq_false h0,
              Bool.false_eq_true, ↓reduceIte, hmem_rest, true_and]
            split_ifs <;> rfl
          rw [hnb, hprev']
          have hnm : nextMis = curMis.erase w := by simp [nextMis, shouldBeIn, h0]
          rw [hnm, length_filter_update_erase hnd_take hwl hwin (fun u => G.Adj u rest[j])]
      obtain ⟨hres_mis, hres_blk, hres_cost⟩ := ih (pref ++ [w]) hnd_app nextMis nextBlockers
        hpref' hsub' hblock'
      have hres_mis' : (sweepRepair G nextMis nextBlockers rest).1 = lexMIS G (pref ++ w :: rest) :=
        by simpa [List.append_assoc] using hres_mis
      have hw_final : w ∈ (sweepRepair G nextMis nextBlockers rest).1 ↔ w ∈ nextMis := by
        rw [hres_mis', hw_next]
        have hassoc : pref ++ w :: rest = (pref ++ [w]) ++ rest := by simp
        rw [hassoc]
        exact lexMIS_mem_append_iff_left G hwnot_rest
      have hdiff_card : (nextMis ∆ (sweepRepair G nextMis nextBlockers rest).1).card + 1 =
          (curMis ∆ (sweepRepair G nextMis nextBlockers rest).1).card := by
        set F := (sweepRepair G nextMis nextBlockers rest).1
        have hw_flip : (w ∈ curMis) ↔ (w ∉ nextMis) := by
          by_cases h0 : curBlockers w = 0
          · have hwnot : w ∉ curMis := fun hm =>
              hmatch (by simp [shouldBeIn, hm, h0])
            simp [nextMis, shouldBeIn, h0, hwnot]
          · have hwin : w ∈ curMis := by
              by_contra hm
              exact hmatch (by simp [shouldBeIn, hm, h0])
            simp [nextMis, shouldBeIn, h0, hwin]
        have hEq : curMis ∆ F = insert w (nextMis ∆ F) := by
          ext x
          simp only [Finset.mem_symmDiff, Finset.mem_insert]
          by_cases hxw : x = w
          · subst x
            constructor
            · intro _; exact Or.inl rfl
            · intro _; by_cases hF : w ∈ F
              · right; exact ⟨hF, fun hc => (hw_flip.1 hc) (hw_final.1 hF)⟩
              · left; exact ⟨by_contra fun hc => hF (hw_final.2 (by
                  by_contra hn; exact hc (hw_flip.2 hn))), hF⟩
          · have hmem : x ∈ curMis ↔ x ∈ nextMis := by
              by_cases h0 : curBlockers w = 0 <;> simp [nextMis, shouldBeIn, h0, hxw]
            simp [hxw, hmem]
        have hwnot_diff : w ∉ nextMis ∆ F := by simp [Finset.mem_symmDiff, hw_final]
        rw [hEq, Finset.card_insert_of_notMem hwnot_diff]
      refine ⟨hres_mis', ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
          have h1 : nextBlockers w = curBlockers w := by
            simp [nextBlockers, updateBlockersOnSuffix, hwnot_rest]
          rw [List.getElem_cons_zero, List.take_zero, List.append_nil,
            sweepRepair_blockers_of_notMem G nextMis nextBlockers rest hwnot_rest, h1, hbw]
          congr 1
          refine List.filter_congr fun u hu => ?_
          have hu_not : u ∉ w :: rest := fun hm => (List.nodup_append.1 hnd).2.2 u hu u hm rfl
          have hux : u ∈ curMis ↔ u ∈ (sweepRepair G nextMis nextBlockers rest).1 := by
            rw [hres_mis', hpref u hu, lexMIS_mem_append_iff_left G hu_not]
          simp [hux]
        | succ j' =>
          have h := hres_blk j' (Nat.lt_of_succ_lt_succ hj)
          simpa [List.take_succ_cons, List.append_assoc] using h
      · have hscan : (updateBlockersOnSuffix G w shouldBeIn curBlockers rest).2 = rest.length := rfl
        rw [hscan]
        set F := (sweepRepair G nextMis nextBlockers rest).1
        calc (sweepRepair G nextMis nextBlockers rest).2.2 + 1 + rest.length
            ≤ rest.length + rest.length * (nextMis ∆ F).card + 1 + rest.length := by omega
          _ = (rest.length + 1) + rest.length * ((nextMis ∆ F).card + 1) := by ring
          _ = (rest.length + 1) + rest.length * (curMis ∆ F).card := by rw [hdiff_card]
          _ ≤ (rest.length + 1) + (rest.length + 1) * (curMis ∆ F).card := by
            have hmul := Nat.mul_le_mul_right (curMis ∆ F).card (Nat.le_succ rest.length)
            linarith

/-- Splitting a duplicate-free list `l` around a member `v ∈ l` using `takeWhile`/`dropWhile`. -/
theorem split_takeWhile_dropWhile {l : List V} {v : V} (hnd : l.Nodup) (hv : v ∈ l) :
    l = l.takeWhile (· != v) ++ v :: (l.dropWhile (· != v)).tail ∧
    l.filter (fun z => decide (z ≠ v)) =
      l.takeWhile (· != v) ++ (l.dropWhile (· != v)).tail := by
  induction l with
  | nil => simp at hv
  | cons a t ih =>
    obtain ⟨ha_not, hnd_t⟩ := List.nodup_cons.1 hnd
    by_cases hav : a = v
    · subst hav
      have hf : t.filter (fun z => decide (z ≠ a)) = t :=
        List.filter_eq_self.2 fun z hz => by
          simp only [decide_eq_true_eq]; exact fun h => ha_not (h ▸ hz)
      simp only [List.takeWhile_cons, List.dropWhile_cons, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, List.tail_cons, List.nil_append, List.filter_cons, ne_eq, not_true_eq_false,
        decide_false, hf, and_self]
    · have hv_t : v ∈ t := (List.mem_cons.1 hv).resolve_left (Ne.symm hav)
      obtain ⟨h1, h2⟩ := ih hnd_t hv_t
      have hne : (a != v) = true := bne_iff_ne.2 hav
      simp only [List.takeWhile_cons, List.dropWhile_cons, hne, ↓reduceIte,
        List.filter_cons, decide_eq_true hav, List.cons_append]
      exact ⟨congrArg (a :: ·) h1, congrArg (a :: ·) h2⟩

/-- Correctness and deterministic work bound for `stepMISDelete`. -/
theorem stepMISDelete_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : MISState V) (hst : st.Valid G) {v : V} (hv : v ∈ st.order) :
    let res := stepMISDelete G st v
    res.1.Valid G ∧
    res.1.order = st.order.filter (fun z => decide (z ≠ v)) ∧
    res.2 ≤ 3 * (st.order.length + 1) * (1 + (st.mis ∆ res.1.mis).card) := by
  obtain ⟨hfull, hfilt⟩ := split_takeWhile_dropWhile hst.nodup hv
  set pref := st.order.takeWhile (· != v)
  set suff := (st.order.dropWhile (· != v)).tail
  have hnd_full : (pref ++ v :: suff).Nodup := hfull ▸ hst.nodup
  have hnd_new : (pref ++ suff).Nodup := by rw [← hfilt]; exact hst.nodup.filter _
  have hlen_full : st.order.length = pref.length + 1 + suff.length := by
    rw [hfull]; simp; omega
  have hpref_mis : ∀ u ∈ pref, u ∈ st.mis ↔ u ∈ lexMIS G pref := by
    intro u hu
    rw [hst.mis_eq]
    conv_lhs => rw [hfull]
    have hu_not : u ∉ v :: suff := fun hm => (List.nodup_append.1 hnd_full).2.2 u hu u hm rfl
    exact lexMIS_mem_append_iff_left G hu_not
  simp only [stepMISDelete]
  by_cases hvnot : v ∉ st.mis
  · simp only [hvnot]
    have hmis_eq : st.mis = lexMIS G (pref ++ suff) := by
      rw [hst.mis_eq]
      have hvnot_lex : v ∉ lexMIS G (pref ++ v :: suff) := hfull ▸ (hst.mis_eq ▸ hvnot)
      have hstep_v : lexMISStep G (pref.foldl (lexMISStep G) ∅) v =
          pref.foldl (lexMISStep G) ∅ := by
        rw [lexMISStep_eq]
        split_ifs with h
        · exfalso; apply hvnot_lex; rw [lexMIS_eq_foldl, List.foldl_append, List.foldl_cons]
          have hmem : v ∈ lexMISStep G (pref.foldl (lexMISStep G) ∅) v := by
            rw [lexMISStep_eq]
            split_ifs
            exact Finset.mem_insert_self v _
          exact subset_foldl_lexMISStep G _ suff hmem
        · rfl
      conv_lhs => rw [hfull]
      rw [lexMIS_eq_foldl, lexMIS_eq_foldl, List.foldl_append, List.foldl_cons, hstep_v,
        ← List.foldl_append]
    refine ⟨⟨hnd_new, hmis_eq, ?_⟩, hfilt.symm, ?_⟩
    · intro i hi
      change i < (pref ++ suff).length at hi
      by_cases hip : i < pref.length
      · have hi' : i < st.order.length := by omega
        have hget1 : (pref ++ suff)[i] = pref[i] := List.getElem_append_left hip
        have hget2 : st.order[i] = pref[i] := by
          rw [List.getElem_of_eq hfull hi']; exact List.getElem_append_left hip
        have htake1 : (pref ++ suff).take i = pref.take i := List.take_append_of_le_length hip.le
        have htake2 : st.order.take i = pref.take i := by
          rw [hfull]; exact List.take_append_of_le_length hip.le
        have hblk := hst.blockers_eq i hi'
        change st.blockers (pref ++ suff)[i] =
          (((pref ++ suff).take i).filter fun u =>
            decide (u ∈ st.mis ∧ G.Adj u (pref ++ suff)[i])).length
        rw [hget1, htake1, ← hget2, ← htake2]
        exact hblk
      · have hi' : i + 1 < st.order.length := by rw [List.length_append] at hi; omega
        have hget1 : (pref ++ suff)[i] = suff[i - pref.length] :=
          List.getElem_append_right (Nat.le_of_not_lt hip)
        have hget2 : st.order[i + 1] = suff[i - pref.length] := by
          have hidx : i + 1 - pref.length = (i - pref.length) + 1 := by omega
          rw [List.getElem_of_eq hfull hi', List.getElem_append_right (by omega)]
          simp [hidx]
        have htake1 : (pref ++ suff).take i = pref ++ suff.take (i - pref.length) := by
          rw [List.take_append, List.take_of_length_le (Nat.le_of_not_lt hip)]
        have htake2 : st.order.take (i + 1) = pref ++ v :: suff.take (i - pref.length) := by
          rw [hfull, List.take_append, List.take_of_length_le (by omega)]
          have hidx : i + 1 - pref.length = (i - pref.length) + 1 := by omega
          rw [hidx, List.take_succ_cons]
        have hblk := hst.blockers_eq (i + 1) hi'
        change st.blockers (pref ++ suff)[i] =
          (((pref ++ suff).take i).filter fun u =>
            decide (u ∈ st.mis ∧ G.Adj u (pref ++ suff)[i])).length
        rw [hget1, ← hget2, hblk, htake1, htake2]
        simp [List.filter_append, hvnot]
    · change st.order.length + 1 ≤
          3 * (st.order.length + 1) * (1 + (st.mis ∆ st.mis).card)
      nlinarith
  · simp only [hvnot, ↓reduceIte]
    have hvin : v ∈ st.mis := not_not.1 hvnot
    set mis0 := st.mis.erase v
    set blockers0 := (updateBlockersOnSuffix G v false st.blockers suff).1
    have hpref0 : ∀ u ∈ pref, u ∈ mis0 ↔ u ∈ lexMIS G pref := by
      intro u hu
      have huv : u ≠ v := fun h => (List.nodup_append.1 hnd_full).2.2 u hu v List.mem_cons_self h
      simp [mis0, huv, hpref_mis u hu]
    have hsub0 : mis0 ⊆ (pref ++ suff).toFinset := by
      intro x hx
      obtain ⟨hxv, hxmis⟩ := Finset.mem_erase.1 hx
      have hxin : x ∈ st.order :=
        List.mem_toFinset.1 (lexMIS_subset G st.order (hst.mis_eq ▸ hxmis))
      rw [hfull] at hxin
      rcases List.mem_append.1 hxin with h | h
      · exact List.mem_toFinset.2 (List.mem_append_left suff h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact absurd rfl hxv
        · exact List.mem_toFinset.2 (List.mem_append_right pref h)
    have hblock0 : ∀ (j : ℕ) (hj : j < suff.length),
        blockers0 suff[j] =
          ((pref ++ suff.take j).filter fun u => decide (u ∈ mis0 ∧ G.Adj u suff[j])).length := by
      intro j hj
      have hj_full : pref.length + 1 + j < st.order.length := by omega
      have hget : st.order[pref.length + 1 + j] = suff[j] := by
        rw [List.getElem_of_eq hfull hj_full, List.getElem_append_right (by omega)]
        have hidx : pref.length + 1 + j - pref.length = j + 1 := by omega
        simp [hidx]
      have htake : st.order.take (pref.length + 1 + j) = pref ++ v :: suff.take j := by
        rw [hfull, List.take_append, List.take_of_length_le (by omega)]
        have hidx : pref.length + 1 + j - pref.length = j + 1 := by omega
        rw [hidx, List.take_succ_cons]
      have hblk := hst.blockers_eq (pref.length + 1 + j) hj_full
      rw [hget, htake] at hblk
      have hmem_s : suff[j] ∈ suff := List.getElem_mem hj
      have hnd_t : (pref ++ v :: suff.take j).Nodup := by
        have hsubl : List.Sublist (pref ++ v :: suff.take j) (pref ++ v :: suff) :=
          List.Sublist.append_left (List.Sublist.cons_cons v (List.take_sublist j suff)) pref
        exact hnd_full.sublist hsubl
      have hvl : v ∈ pref ++ v :: suff.take j := by simp
      have hnb : blockers0 suff[j] =
          st.blockers suff[j] - (if G.Adj v suff[j] then 1 else 0) := by
        simp only [blockers0, updateBlockersOnSuffix, Bool.false_eq_true, ↓reduceIte,
          hmem_s, true_and]
        split_ifs <;> rfl
      rw [hnb, hblk]
      have hcard_er := length_filter_update_erase hnd_t hvl hvin (fun u => G.Adj u suff[j])
      rw [← hcard_er]
      have hve : v ∉ mis0 := Finset.notMem_erase v st.mis
      simp [mis0, List.filter_append]
    obtain ⟨hres_mis, hres_blk, hres_cost⟩ :=
      sweepRepair_spec G pref suff hnd_new mis0 blockers0 hpref0 hsub0 hblock0
    set finalMis := (sweepRepair G mis0 blockers0 suff).1
    set finalBlockers := (sweepRepair G mis0 blockers0 suff).2.1
    have hvnot_final : v ∉ finalMis := by
      rw [hres_mis]
      intro hm
      have hvin2 := List.mem_toFinset.1 (lexMIS_subset G (pref ++ suff) hm)
      rw [← hfilt] at hvin2
      simp at hvin2
    have hdiff_eq : (mis0 ∆ finalMis).card + 1 = (st.mis ∆ finalMis).card := by
      have hEq : st.mis ∆ finalMis = insert v (mis0 ∆ finalMis) := by
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_insert, mis0, Finset.mem_erase]
        by_cases hxv : x = v
        · subst hxv; simp [hvin, hvnot_final]
        · simp [hxv]
      have hvnot_d : v ∉ mis0 ∆ finalMis := by simp [Finset.mem_symmDiff, mis0, hvnot_final]
      rw [hEq, Finset.card_insert_of_notMem hvnot_d]
    have hnoop_pref : ∀ u ∈ pref, finalBlockers u = st.blockers u := by
      intro u hu
      have hu_not_suff : u ∉ suff := fun hm => (List.nodup_append.1 hnd_new).2.2 u hu u hm rfl
      have h1 := sweepRepair_blockers_of_notMem G mis0 blockers0 suff hu_not_suff
      rw [show finalBlockers u = (sweepRepair G mis0 blockers0 suff).2.1 u from rfl, h1]
      simp [blockers0, updateBlockersOnSuffix, hu_not_suff]
    refine ⟨⟨hnd_new, hres_mis, ?_⟩, hfilt.symm, ?_⟩
    · intro i hi
      change i < (pref ++ suff).length at hi
      change finalBlockers (pref ++ suff)[i] =
        (((pref ++ suff).take i).filter fun u =>
          decide (u ∈ finalMis ∧ G.Adj u (pref ++ suff)[i])).length
      by_cases hip : i < pref.length
      · have hi' : i < st.order.length := by omega
        have hget1 : (pref ++ suff)[i] = pref[i] := List.getElem_append_left hip
        have hget2 : st.order[i] = pref[i] := by
          rw [List.getElem_of_eq hfull hi']; exact List.getElem_append_left hip
        have htake1 : (pref ++ suff).take i = pref.take i := List.take_append_of_le_length hip.le
        have htake2 : st.order.take i = pref.take i := by
          rw [hfull]; exact List.take_append_of_le_length hip.le
        have hblk := hst.blockers_eq i hi'
        rw [hget1, htake1, hnoop_pref pref[i] (List.getElem_mem hip), ← hget2, hblk, htake2]
        congr 1
        refine List.filter_congr fun u hu => ?_
        have hupref : u ∈ pref := List.mem_of_mem_take hu
        have hu_not_suff : u ∉ suff := fun hm =>
          (List.nodup_append.1 hnd_new).2.2 u hupref u hm rfl
        have huf : u ∈ st.mis ↔ u ∈ finalMis := by
          rw [hpref_mis u hupref, hres_mis, lexMIS_mem_append_iff_left G hu_not_suff]
        simp [huf]
      · have hj : i - pref.length < suff.length := by rw [List.length_append] at hi; omega
        have hget : (pref ++ suff)[i] = suff[i - pref.length] :=
          List.getElem_append_right (Nat.le_of_not_lt hip)
        have htake : (pref ++ suff).take i = pref ++ suff.take (i - pref.length) := by
          rw [List.take_append, List.take_of_length_le (Nat.le_of_not_lt hip)]
        rw [hget, htake]
        exact hres_blk (i - pref.length) hj
    · have hinit : (updateBlockersOnSuffix G v false st.blockers suff).2 = suff.length := rfl
      rw [hinit]
      have hsle : suff.length ≤ st.order.length := by omega
      have hmul : suff.length * (mis0 ∆ finalMis).card ≤
          (st.order.length + 1) * (st.mis ∆ finalMis).card := by
        calc suff.length * (mis0 ∆ finalMis).card
            ≤ (st.order.length + 1) * (mis0 ∆ finalMis).card := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (st.order.length + 1) * (st.mis ∆ finalMis).card := Nat.mul_le_mul_left _ (by omega)
      nlinarith

/-- Correctness and deterministic work bound for `stepMISInsert`. -/
theorem stepMISInsert_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : MISState V) (hst : st.Valid G) {v : V} (hv : v ∉ st.order) (pos : ℕ) :
    let res := stepMISInsert G st v pos
    res.1.Valid G ∧
    res.1.order = st.order.take pos ++ v :: st.order.drop pos ∧
    res.2 ≤ 3 * (res.1.order.length + 1) * (1 + (st.mis ∆ res.1.mis).card) := by
  set pref := st.order.take pos
  set suff := st.order.drop pos
  set newOrder := pref ++ v :: suff
  have hfull : st.order = pref ++ suff := (List.take_append_drop pos st.order).symm
  have hnd_ps : (pref ++ suff).Nodup := hfull ▸ hst.nodup
  have hwnot_pref : v ∉ pref := fun hm => hv (hfull ▸ List.mem_append_left suff hm)
  have hwnot_suff : v ∉ suff := fun hm => hv (hfull ▸ List.mem_append_right pref hm)
  have hnd_new : newOrder.Nodup := by
    refine List.nodup_append.2 ⟨(List.nodup_append.1 hnd_ps).1,
      List.nodup_cons.2 ⟨hwnot_suff, (List.nodup_append.1 hnd_ps).2.1⟩, ?_⟩
    intro a ha b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact fun h => hwnot_pref (h ▸ ha)
    · exact (List.nodup_append.1 hnd_ps).2.2 a ha b hb
  have hlen_new : newOrder.length = pref.length + 1 + suff.length := by simp [newOrder]; omega
  have hlen_old : st.order.length = pref.length + suff.length := by
    conv_lhs => rw [hfull]; simp
  have hpref_mis : ∀ u ∈ pref, u ∈ st.mis ↔ u ∈ lexMIS G pref := by
    intro u hu
    rw [hst.mis_eq]
    conv_lhs => rw [hfull]
    exact lexMIS_mem_append_iff_left G (fun hm => (List.nodup_append.1 hnd_ps).2.2 u hu u hm rfl)
  set bv := (pref.filter fun u => decide (u ∈ st.mis ∧ G.Adj u v)).length
  have hbv_iff : bv = 0 ↔ ∀ u ∈ pref, u ∈ lexMIS G pref → ¬ G.Adj u v := by
    simp only [bv, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    constructor
    · intro h u hu hulex hadj
      have h' := h u hu
      simp only [decide_eq_true_eq, not_and] at h'
      exact h' ((hpref_mis u hu).2 hulex) hadj
    · intro h u hu
      simp only [decide_eq_true_eq, not_and]
      intro hum hadj
      exact h u hu ((hpref_mis u hu).1 hum) hadj
  simp only [stepMISInsert]
  by_cases hbv : bv > 0
  · simp only [show (List.filter (fun u => decide (u ∈ st.mis ∧ G.Adj u v))
        (List.take pos st.order)).length > 0 from hbv, ↓reduceIte]
    have hvnot_mis : v ∉ st.mis := fun hm =>
      hv (List.mem_toFinset.1 (lexMIS_subset G st.order (hst.mis_eq ▸ hm)))
    have hstep_v : lexMISStep G (pref.foldl (lexMISStep G) ∅) v =
        pref.foldl (lexMISStep G) ∅ := by
      rw [lexMISStep_eq]
      have hnot : ¬ ∀ u ∈ pref.foldl (lexMISStep G) ∅, ¬ G.Adj u v := fun hall => by
        have h0 : bv = 0 := hbv_iff.2 fun u _ hulex => hall u hulex
        omega
      split_ifs
      rfl
    have hmis_eq : st.mis = lexMIS G newOrder := by
      rw [hst.mis_eq]
      conv_lhs => rw [hfull]
      rw [lexMIS_eq_foldl, lexMIS_eq_foldl]
      simp only [newOrder, List.foldl_append, List.foldl_cons, hstep_v]
    refine ⟨⟨hnd_new, hmis_eq, ?_⟩, rfl, ?_⟩
    · intro i hi
      change i < newOrder.length at hi
      change Function.update st.blockers v bv newOrder[i] =
        ((newOrder.take i).filter fun u => decide (u ∈ st.mis ∧ G.Adj u newOrder[i])).length
      by_cases hip : i < pref.length
      · have hi' : i < st.order.length := by omega
        have hget1 : newOrder[i] = pref[i] := List.getElem_append_left hip
        have hget2 : st.order[i] = pref[i] := by
          rw [List.getElem_of_eq hfull hi']; exact List.getElem_append_left hip
        have hne : pref[i] ≠ v := fun h => hwnot_pref (h ▸ List.getElem_mem hip)
        have htake1 : newOrder.take i = pref.take i := List.take_append_of_le_length hip.le
        have htake2 : st.order.take i = pref.take i := by
          rw [hfull]; exact List.take_append_of_le_length hip.le
        have hblk := hst.blockers_eq i hi'
        rw [hget1, Function.update_of_ne hne, htake1, ← hget2, hblk, htake2]
      · by_cases heq : i = pref.length
        · subst heq
          have hget : newOrder[pref.length] = v := by simp [newOrder]
          have htake : newOrder.take pref.length = pref := by simp [newOrder]
          rw [hget, Function.update_self, htake]
        · have hj : i - 1 < st.order.length := by omega
          have hget1 : newOrder[i] = suff[i - pref.length - 1] := by
            have hle : pref.length ≤ i := by omega
            have hidx : i - pref.length = (i - pref.length - 1) + 1 := by omega
            simp only [newOrder, List.getElem_append_right hle]
            have hstep : (v :: suff)[i - pref.length]'(by simp; omega) =
                (v :: suff)[(i - pref.length - 1) + 1]'(by simp; omega) := by congr 1
            exact hstep.trans rfl
          have hget2 : st.order[i - 1] = suff[i - pref.length - 1] := by
            have hle : pref.length ≤ i - 1 := by omega
            have hidx : i - 1 - pref.length = i - pref.length - 1 := by omega
            rw [List.getElem_of_eq hfull hj, List.getElem_append_right hle]
            simp only [hidx]
          have hne : suff[i - pref.length - 1] ≠ v := fun h =>
            hwnot_suff (h ▸ List.getElem_mem (by omega))
          have htake1 : newOrder.take i = pref ++ v :: suff.take (i - pref.length - 1) := by
            have hle : pref.length ≤ i := by omega
            have hidx : i - pref.length = (i - pref.length - 1) + 1 := by omega
            simp only [newOrder, List.take_append, List.take_of_length_le hle]
            conv_lhs => rw [hidx]
            rw [List.take_succ_cons]
          have htake2 : st.order.take (i - 1) = pref ++ suff.take (i - pref.length - 1) := by
            rw [hfull, List.take_append, List.take_of_length_le (by omega)]
            have hidx : i - 1 - pref.length = i - pref.length - 1 := by omega
            rw [hidx]
          have hblk := hst.blockers_eq (i - 1) hj
          rw [hget1, Function.update_of_ne hne, ← hget2, hblk, htake1, htake2]
          simp [List.filter_append, hvnot_mis]
    · change newOrder.length + pref.length + 1 ≤
          3 * (newOrder.length + 1) * (1 + (st.mis ∆ st.mis).card)
      have hpl : pref.length ≤ newOrder.length := by omega
      nlinarith
  · simp only [show ¬ ((List.filter (fun u => decide (u ∈ st.mis ∧ G.Adj u v))
        (List.take pos st.order)).length > 0) from hbv, ↓reduceIte]
    have hbv0 : bv = 0 := by omega
    have hvnot_mis : v ∉ st.mis := fun hm =>
      hv (List.mem_toFinset.1 (lexMIS_subset G st.order (hst.mis_eq ▸ hm)))
    set mis0 := insert v st.mis
    set blockers0 := Function.update st.blockers v bv
    set blockers1 := (updateBlockersOnSuffix G v true blockers0 suff).1
    have hnd_app : (pref ++ [v] ++ suff).Nodup := by simpa [newOrder] using hnd_new
    have hpref_v : ∀ u ∈ pref, u ∈ lexMIS G (pref ++ [v]) ↔ u ∈ lexMIS G pref := by
      intro u hu
      have huv : u ∉ [v] := by
        simp only [List.mem_singleton]
        exact fun h => hwnot_pref (h ▸ hu)
      exact lexMIS_mem_append_iff_left G huv
    have hv_lex : v ∈ lexMIS G (pref ++ [v]) := by
      rw [lexMIS_eq_foldl, List.foldl_append, List.foldl_cons, List.foldl_nil, lexMISStep_eq]
      have hall : ∀ u ∈ pref.foldl (lexMISStep G) ∅, ¬ G.Adj u v := fun u hu =>
        hbv_iff.1 hbv0 u (List.mem_toFinset.1 (lexMIS_subset G pref hu)) hu
      split_ifs
      exact Finset.mem_insert_self v _
    have hpref0 : ∀ u ∈ pref ++ [v], u ∈ mis0 ↔ u ∈ lexMIS G (pref ++ [v]) := by
      intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · have huv : u ≠ v := fun h => hwnot_pref (h ▸ hu)
        rw [hpref_v u hu]
        simp [mis0, huv, hpref_mis u hu]
      · simp only [List.mem_singleton] at hu; subst hu
        simp [mis0, hv_lex]
    have hsub0 : mis0 ⊆ (pref ++ [v] ++ suff).toFinset := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · simp
      · have hxord : x ∈ st.order :=
          List.mem_toFinset.1 (lexMIS_subset G st.order (hst.mis_eq ▸ hx))
        rw [hfull] at hxord
        rcases List.mem_append.1 hxord with h | h <;> simp [h]
    have hblock0 : ∀ (j : ℕ) (hj : j < suff.length),
        blockers1 suff[j] =
          ((pref ++ [v] ++ suff.take j).filter
            fun u => decide (u ∈ mis0 ∧ G.Adj u suff[j])).length := by
      intro j hj
      have hj_old : pref.length + j < st.order.length := by omega
      have hget : st.order[pref.length + j] = suff[j] := by
        rw [List.getElem_of_eq hfull hj_old, List.getElem_append_right (by omega)]; simp
      have htake : st.order.take (pref.length + j) = pref ++ suff.take j := by
        rw [hfull, List.take_append, List.take_of_length_le (Nat.le_add_right pref.length j)]; simp
      have hblk := hst.blockers_eq (pref.length + j) hj_old
      rw [hget, htake] at hblk
      have hmem_s : suff[j] ∈ suff := List.getElem_mem hj
      have hne : suff[j] ≠ v := fun h => hwnot_suff (h ▸ hmem_s)
      have hnd_t : (pref ++ [v] ++ suff.take j).Nodup := by
        have hsubl : List.Sublist (pref ++ [v] ++ suff.take j) (pref ++ [v] ++ suff) :=
          List.Sublist.append_left (List.take_sublist j suff) (pref ++ [v])
        exact hnd_app.sublist hsubl
      have hvl : v ∈ pref ++ [v] ++ suff.take j := by simp
      have hnb : blockers1 suff[j] =
          st.blockers suff[j] + (if G.Adj v suff[j] then 1 else 0) := by
        simp only [blockers1, updateBlockersOnSuffix, blockers0, ↓reduceIte, hmem_s, true_and,
          Function.update_of_ne hne]
        split_ifs <;> rfl
      have hEq1 : ((pref ++ [v] ++ suff.take j).filter
            fun u => decide (u ∈ st.mis ∧ G.Adj u suff[j])).length =
          ((pref ++ suff.take j).filter
            fun u => decide (u ∈ st.mis ∧ G.Adj u suff[j])).length := by
        simp [List.filter_append, hvnot_mis]
      rw [hnb, hblk, ← hEq1, ← length_filter_update_insert hnd_t hvl hvnot_mis
        (fun u => G.Adj u suff[j])]
    obtain ⟨hres_mis, hres_blk, hres_cost⟩ :=
      sweepRepair_spec G (pref ++ [v]) suff hnd_app mis0 blockers1 hpref0 hsub0 hblock0
    set finalMis := (sweepRepair G mis0 blockers1 suff).1
    set finalBlockers := (sweepRepair G mis0 blockers1 suff).2.1
    have hres_mis' : finalMis = lexMIS G newOrder := by simpa [newOrder] using hres_mis
    have hv_final : v ∈ finalMis := by
      rw [hres_mis']
      have hassoc : newOrder = (pref ++ [v]) ++ suff := by simp [newOrder]
      rw [hassoc]
      exact (lexMIS_mem_append_iff_left G hwnot_suff).2 hv_lex
    have hdiff_eq : (mis0 ∆ finalMis).card + 1 = (st.mis ∆ finalMis).card := by
      have hEq : st.mis ∆ finalMis = insert v (mis0 ∆ finalMis) := by
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_insert, mis0]
        by_cases hxv : x = v
        · subst hxv; simp [hvnot_mis, hv_final]
        · simp [hxv]
      have hvnot_d : v ∉ mis0 ∆ finalMis := by simp [Finset.mem_symmDiff, mis0, hv_final]
      rw [hEq, Finset.card_insert_of_notMem hvnot_d]
    have hnoop : ∀ u, u ∉ suff → finalBlockers u = blockers0 u := by
      intro u hu
      have h1 := sweepRepair_blockers_of_notMem G mis0 blockers1 suff hu
      rw [show finalBlockers u = (sweepRepair G mis0 blockers1 suff).2.1 u from rfl, h1]
      simp [blockers1, updateBlockersOnSuffix, hu]
    refine ⟨⟨hnd_new, hres_mis', ?_⟩, rfl, ?_⟩
    · intro i hi
      change i < newOrder.length at hi
      change finalBlockers newOrder[i] =
        ((newOrder.take i).filter fun u => decide (u ∈ finalMis ∧ G.Adj u newOrder[i])).length
      by_cases hip : i < pref.length
      · have hi' : i < st.order.length := by omega
        have hget1 : newOrder[i] = pref[i] := List.getElem_append_left hip
        have hget2 : st.order[i] = pref[i] := by
          rw [List.getElem_of_eq hfull hi']; exact List.getElem_append_left hip
        have hup : pref[i] ∈ pref := List.getElem_mem hip
        have hu_not_suff : pref[i] ∉ suff := fun hm =>
          (List.nodup_append.1 hnd_ps).2.2 pref[i] hup pref[i] hm rfl
        have hne : pref[i] ≠ v := fun h => hwnot_pref (h ▸ hup)
        have htake1 : newOrder.take i = pref.take i := List.take_append_of_le_length hip.le
        have htake2 : st.order.take i = pref.take i := by
          rw [hfull]; exact List.take_append_of_le_length hip.le
        have hblk := hst.blockers_eq i hi'
        rw [hget1, hnoop _ hu_not_suff, show blockers0 pref[i] = st.blockers pref[i] from
          Function.update_of_ne hne _ _, ← hget2, hblk, htake1, htake2]
        congr 1
        refine List.filter_congr fun u hu => ?_
        have hup2 : u ∈ pref := List.mem_of_mem_take hu
        have hu_not : u ∉ v :: suff := fun hm => (List.nodup_append.1 hnd_new).2.2 u hup2 u hm rfl
        have huf : u ∈ st.mis ↔ u ∈ finalMis := by
          rw [hpref_mis u hup2, hres_mis', lexMIS_mem_append_iff_left G hu_not]
        simp [huf]
      · by_cases heq : i = pref.length
        · subst heq
          have hget : newOrder[pref.length] = v := by simp [newOrder]
          have htake : newOrder.take pref.length = pref := by simp [newOrder]
          rw [hget, hnoop v hwnot_suff, show blockers0 v = bv by simp [blockers0], htake]
          simp only [bv]
          congr 1
          refine List.filter_congr fun u hu => ?_
          have hu_not : u ∉ v :: suff := fun hm => (List.nodup_append.1 hnd_new).2.2 u hu u hm rfl
          have huf : u ∈ st.mis ↔ u ∈ finalMis := by
            rw [hpref_mis u hu, hres_mis', lexMIS_mem_append_iff_left G hu_not]
          simp [huf]
        · have hj : i - pref.length - 1 < suff.length := by omega
          have hget : newOrder[i] = suff[i - pref.length - 1] := by
            have hle : pref.length ≤ i := by omega
            have hidx : i - pref.length = (i - pref.length - 1) + 1 := by omega
            simp only [newOrder, List.getElem_append_right hle]
            have hstep : (v :: suff)[i - pref.length]'(by simp; omega) =
                (v :: suff)[(i - pref.length - 1) + 1]'(by simp; omega) := by congr 1
            exact hstep.trans rfl
          have htake : newOrder.take i = pref ++ [v] ++ suff.take (i - pref.length - 1) := by
            rw [List.take_append, List.take_of_length_le (by omega)]
            have hidx : i - pref.length = (i - pref.length - 1) + 1 := by omega
            rw [hidx, List.take_succ_cons]
            simp [List.append_assoc]
          rw [hget, htake]
          exact hres_blk (i - pref.length - 1) hj
    · have hinit : (updateBlockersOnSuffix G v true blockers0 suff).2 = suff.length := rfl
      rw [hinit]
      have hpl : pref.length ≤ newOrder.length := by omega
      have hsl : suff.length ≤ newOrder.length := by omega
      have hmul : suff.length * (mis0 ∆ finalMis).card ≤
          (newOrder.length + 1) * (st.mis ∆ finalMis).card := by
        calc suff.length * (mis0 ∆ finalMis).card
            ≤ (newOrder.length + 1) * (mis0 ∆ finalMis).card := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (newOrder.length + 1) * (st.mis ∆ finalMis).card := Nat.mul_le_mul_left _ (by omega)
      nlinarith

/-- Canonical valid `MISState` constructed from a duplicate-free vertex ordering `π`. -/
def mkMISState (G : SimpleGraph V) [DecidableRel G.Adj] (π : List V) : MISState V where
  order := π
  mis := lexMIS G π
  blockers := fun w =>
    ((π.takeWhile (· != w)).filter fun u => decide (u ∈ lexMIS G π ∧ G.Adj u w)).length

/-- The priority ordering stored in `mkMISState G π` is `π`. -/
@[simp]
theorem mkMISState_order (G : SimpleGraph V) [DecidableRel G.Adj] (π : List V) :
    (mkMISState G π).order = π := by
  rfl

/-- The independent set stored in `mkMISState G π` is `lexMIS G π`. -/
@[simp]
theorem mkMISState_mis (G : SimpleGraph V) [DecidableRel G.Adj] (π : List V) :
    (mkMISState G π).mis = lexMIS G π := by
  rfl

/-- `mkMISState G π` satisfies `MISState.Valid G` whenever `π` is duplicate-free. -/
theorem mkMISState_valid (G : SimpleGraph V) [DecidableRel G.Adj] {π : List V} (hnd : π.Nodup) :
    (mkMISState G π).Valid G := by
  refine ⟨hnd, rfl, fun i hi => ?_⟩
  have hi' : i < π.length := hi
  have htw : π.takeWhile (· != π[i]) = π.take i := by
    have hsplit : π = π.take i ++ π[i] :: π.drop (i + 1) := by
      have h1 := (List.take_append_drop i π).symm
      have h2 : π.drop i = π[i] :: π.drop (i + 1) := List.drop_eq_getElem_cons hi'
      rw [h2] at h1
      exact h1
    have hnot : π[i] ∉ π.take i := by
      have hnd' : (π.take i ++ π[i] :: π.drop (i + 1)).Nodup := hsplit ▸ hnd
      exact fun hm => (List.nodup_append.1 hnd').2.2 π[i] hm π[i] List.mem_cons_self rfl
    have htw_app : ∀ (l₁ l₂ : List V) (x : V), x ∉ l₁ →
        (l₁ ++ x :: l₂).takeWhile (· != x) = l₁ := by
      intro l₁ l₂ x hx
      induction l₁ with
      | nil => simp
      | cons a t ih =>
        have hax : a ≠ x := fun h => hx (h ▸ List.mem_cons_self)
        have hxt : x ∉ t := fun h => hx (List.mem_cons_of_mem a h)
        simp [bne_iff_ne.2 hax, ih hxt]
    exact (congrArg (fun l => l.takeWhile (· != π[i])) hsplit).trans
      (htw_app (π.take i) (π.drop (i + 1)) π[i] hnot)
  change ((π.takeWhile (· != π[i])).filter fun u => decide (u ∈ lexMIS G π ∧ G.Adj u π[i])).length =
    ((π.take i).filter fun u => decide (u ∈ lexMIS G π ∧ G.Adj u π[i])).length
  rw [htw]

/-- **Lemma 2.1 (`lem:soheil`) — Deletion case**: On any graph `G` with active set `S` and fixed
deleted vertex `v ∈ S`, `stepMISDelete` preserves the MIS invariant, has expected worst-case
recourse at most `1`, and has expected worst-case update time at most `6 * (|S| + 1)` (`O(n)`,
hence `O(n log⁴ n)`). -/
theorem lem_soheil_delete (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V}
    (hv : v ∈ S) :
    (∀ π ∈ permsFinset S,
      ((stepMISDelete G (mkMISState G π) v).1).Valid G ∧
      ((stepMISDelete G (mkMISState G π) v).1).order = π.filter (fun z => decide (z ≠ v))) ∧
    avgPerm S (fun π =>
      (((mkMISState G π).mis ∆ (stepMISDelete G (mkMISState G π) v).1.mis).card : ℝ)) ≤ 1 ∧
    avgPerm S (fun π => ((stepMISDelete G (mkMISState G π) v).2 : ℝ)) ≤ 6 * ((S.card : ℝ) + 1) := by
  have hspec : ∀ π ∈ permsFinset S,
      ((stepMISDelete G (mkMISState G π) v).1).Valid G ∧
      ((stepMISDelete G (mkMISState G π) v).1).order = π.filter (fun z => decide (z ≠ v)) ∧
      (stepMISDelete G (mkMISState G π) v).2 ≤
        3 * (S.card + 1) *
          (1 + ((mkMISState G π).mis ∆ (stepMISDelete G (mkMISState G π) v).1.mis).card) := by
    intro π hπ
    obtain ⟨hnd, hfin⟩ := (mem_permsFinset_iff S π).1 hπ
    have hvπ : v ∈ π := List.mem_toFinset.1 (hfin.symm ▸ hv)
    have hlen : π.length = S.card := by rw [← List.toFinset_card_of_nodup hnd, hfin]
    have hs := stepMISDelete_spec G (mkMISState G π) (mkMISState_valid G hnd) hvπ
    refine ⟨hs.1, hs.2.1, ?_⟩
    simpa [mkMISState, hlen] using hs.2.2
  have hrec : avgPerm S (fun π =>
      (((mkMISState G π).mis ∆ (stepMISDelete G (mkMISState G π) v).1.mis).card : ℝ)) ≤ 1 := by
    have hcongr : avgPerm S (fun π =>
        (((mkMISState G π).mis ∆ (stepMISDelete G (mkMISState G π) v).1.mis).card : ℝ)) =
        avgPerm S (fun π =>
          ((lexMIS G π ∆ lexMIS G (π.filter fun z => decide (z ≠ v))).card : ℝ)) := by
      refine avgPerm_congr fun π hπ => ?_
      have h1 := (hspec π hπ).1.mis_eq
      have h2 := (hspec π hπ).2.1
      rw [h1, h2]
      rfl
    rw [hcongr]
    exact avgPerm_lexMIS_delete_recourse_le_one G S hv
  refine ⟨fun π hπ => ⟨(hspec π hπ).1, (hspec π hπ).2.1⟩, hrec, ?_⟩
  calc avgPerm S (fun π => ((stepMISDelete G (mkMISState G π) v).2 : ℝ))
      ≤ avgPerm S (fun π =>
          3 * ((S.card : ℝ) + 1) *
            (1 + (((mkMISState G π).mis ∆
              (stepMISDelete G (mkMISState G π) v).1.mis).card : ℝ))) := by
        refine avgPerm_mono fun π hπ => ?_
        exact_mod_cast (hspec π hπ).2.2
    _ = 3 * ((S.card : ℝ) + 1) *
          (1 + avgPerm S (fun π =>
            (((mkMISState G π).mis ∆
              (stepMISDelete G (mkMISState G π) v).1.mis).card : ℝ))) := by
        rw [avgPerm_const_mul, avgPerm_add, avgPerm_const]
    _ ≤ 3 * ((S.card : ℝ) + 1) * (1 + 1) := by
        have hpos : (0 : ℝ) ≤ 3 * ((S.card : ℝ) + 1) := by positivity
        nlinarith
    _ = 6 * ((S.card : ℝ) + 1) := by ring

/-- **Lemma 2.1 (`lem:soheil`) — Insertion case**: Given a uniform random permutation `π'` of
`insert v S` (`v ∉ S`), inserting `v` into `π = π'.filter (· ≠ v)` preserves the MIS invariant,
has expected worst-case recourse at most `1`, and has expected worst-case update time at most
`6 * (|insert v S| + 1)` (`O(n)`, hence `O(n log⁴ n)`). -/
theorem lem_soheil_insert (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    let S' := insert v S
    (∀ π' ∈ permsFinset S',
      let π := π'.filter fun z => decide (z ≠ v)
      let pos := (π'.takeWhile (· != v)).length
      let res := stepMISInsert G (mkMISState G π) v pos
      res.1.Valid G ∧ res.1.order = π') ∧
    avgPerm S' (fun π' =>
      let π := π'.filter fun z => decide (z ≠ v)
      let pos := (π'.takeWhile (· != v)).length
      (((mkMISState G π).mis ∆ (stepMISInsert G (mkMISState G π) v pos).1.mis).card : ℝ)) ≤ 1 ∧
    avgPerm S' (fun π' =>
      let π := π'.filter fun z => decide (z ≠ v)
      let pos := (π'.takeWhile (· != v)).length
      ((stepMISInsert G (mkMISState G π) v pos).2 : ℝ)) ≤ 6 * ((S'.card : ℝ) + 1) := by
  set S' := insert v S
  have hvS' : v ∈ S' := Finset.mem_insert_self v S
  have hspec : ∀ π' ∈ permsFinset S',
      let π := π'.filter fun z => decide (z ≠ v)
      let pos := (π'.takeWhile (· != v)).length
      let res := stepMISInsert G (mkMISState G π) v pos
      res.1.Valid G ∧ res.1.order = π' ∧
      res.2 ≤ 3 * (S'.card + 1) * (1 + ((mkMISState G π).mis ∆ res.1.mis).card) := by
    intro π' hπ'
    obtain ⟨hnd', hfin'⟩ := (mem_permsFinset_iff S' π').1 hπ'
    have hvπ' : v ∈ π' := List.mem_toFinset.1 (hfin'.symm ▸ hvS')
    obtain ⟨hfull, hfilt⟩ := split_takeWhile_dropWhile hnd' hvπ'
    set π := π'.filter fun z => decide (z ≠ v)
    set pos := (π'.takeWhile (· != v)).length
    have hnd : π.Nodup := hnd'.filter _
    have hvnot : v ∉ π := by simp [π]
    have htake : π.take pos = π'.takeWhile (· != v) := by rw [hfilt]; simp [pos]
    have hdrop : π.drop pos = (π'.dropWhile (· != v)).tail := by rw [hfilt]; simp [pos]
    have hs := stepMISInsert_spec G (mkMISState G π) (mkMISState_valid G hnd) hvnot pos
    have hord : (stepMISInsert G (mkMISState G π) v pos).1.order = π' := by
      rw [hs.2.1, show (mkMISState G π).order = π from rfl, htake, hdrop, ← hfull]
    have hlen' : π'.length = S'.card := by rw [← List.toFinset_card_of_nodup hnd', hfin']
    refine ⟨hs.1, hord, ?_⟩
    simpa [hord, hlen'] using hs.2.2
  have hrec : avgPerm S' (fun π' =>
      let π := π'.filter fun z => decide (z ≠ v)
      let pos := (π'.takeWhile (· != v)).length
      (((mkMISState G π).mis ∆ (stepMISInsert G (mkMISState G π) v pos).1.mis).card : ℝ)) ≤ 1 := by
    have hcongr : avgPerm S' (fun π' =>
        let π := π'.filter fun z => decide (z ≠ v)
        let pos := (π'.takeWhile (· != v)).length
        (((mkMISState G π).mis ∆ (stepMISInsert G (mkMISState G π) v pos).1.mis).card : ℝ)) =
        avgPerm S' (fun π' =>
          ((lexMIS G π' ∆ lexMIS G (π'.filter fun z => decide (z ≠ v))).card : ℝ)) := by
      refine avgPerm_congr fun π' hπ' => ?_
      have h1 := (hspec π' hπ').1.mis_eq
      have h2 := (hspec π' hπ').2.1
      dsimp only
      rw [h1, h2, symmDiff_comm]
      rfl
    rw [hcongr]
    exact avgPerm_lexMIS_delete_recourse_le_one G S' hvS'
  refine ⟨fun π' hπ' => ⟨(hspec π' hπ').1, (hspec π' hπ').2.1⟩, hrec, ?_⟩
  calc avgPerm S' (fun π' =>
          let π := π'.filter fun z => decide (z ≠ v)
          let pos := (π'.takeWhile (· != v)).length
          ((stepMISInsert G (mkMISState G π) v pos).2 : ℝ))
      ≤ avgPerm S' (fun π' =>
          3 * ((S'.card : ℝ) + 1) *
            (1 + (((mkMISState G (π'.filter fun z => decide (z ≠ v))).mis ∆
              (stepMISInsert G (mkMISState G (π'.filter fun z => decide (z ≠ v))) v
                ((π'.takeWhile (· != v)).length)).1.mis).card : ℝ))) := by
        refine avgPerm_mono fun π' hπ' => ?_
        dsimp only
        exact_mod_cast (hspec π' hπ').2.2
    _ = 3 * ((S'.card : ℝ) + 1) *
          (1 + avgPerm S' (fun π' =>
            (((mkMISState G (π'.filter fun z => decide (z ≠ v))).mis ∆
              (stepMISInsert G (mkMISState G (π'.filter fun z => decide (z ≠ v))) v
                ((π'.takeWhile (· != v)).length)).1.mis).card : ℝ))) := by
        rw [avgPerm_const_mul, avgPerm_add, avgPerm_const]
    _ ≤ 3 * ((S'.card : ℝ) + 1) * (1 + 1) := by
        have hpos : (0 : ℝ) ≤ 3 * ((S'.card : ℝ) + 1) := by positivity
        nlinarith
    _ = 6 * ((S'.card : ℝ) + 1) := by ring

end Papers.arxiv_2410_11470
