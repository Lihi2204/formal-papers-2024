module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Allocation of
   Indivisible Items with a Common Preference Graph: Minimizing Total Dissatisfaction",
   arXiv:2402.00921, https://arxiv.org/abs/2402.00921. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.DFS.Programs
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2402_00921.Defs
public import Papers.arxiv_2402_00921.Preliminaries
public import Papers.arxiv_2402_00921.OutTree
public import Papers.arxiv_2402_00921.LinearTime
import CslibFrontier.Algorithms.WordRAM.DFS.CSR
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD

/-!
# Linear-Time Word-RAM Solver for Out-Trees (Observation 12)

Formalizes the `O(|V|)` linear-time Word-RAM BFS algorithm for **Observation
`th:same-tree-const-MINSUM`** (Observation 12) from Section 4 of `arXiv:2402.00921`.

## Main definitions

* `Papers.arxiv_2402_00921.outTreeBFSWords`, `outTreeBFSCode`, `outTreeBFSProgram`: flat
  2-branch linear-time Word-RAM BFS solver on CSR-plus-`k` inputs `encodeCSRK (G, k)`.

## Main results

* `Papers.arxiv_2402_00921.outTreeBFSWords_eq_outTreeAllocation`: on any finite out-tree
  `csrDigraph G`, `outTreeBFSWords (G, k)` encodes `outTreeAllocation (csrDigraph G) k` (good and
  optimal).
* `Papers.arxiv_2402_00921.computesListInTime_outTreeBFSProgram`,
  `Papers.arxiv_2402_00921.executesList_outTreeBFSProgram_linear`: `outTreeBFSProgram` runs in
  `≤ 64 * (G.n + G.m + 1)` instructions (`≤ 128 * (G.n + 1)` on simple out-trees).

## References

* N. Chiarelli, C. Dallard, A. Darmann, S. Lendl, M. Milanič, P. Muršič, U. Pferschy,
  *Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total
  Dissatisfaction*, arXiv:2402.00921, Section 4.
-/

namespace Papers.arxiv_2402_00921

open Relation Cslib.WordRAM Cslib.Algorithms.WordRAM.DFS Cslib.Algorithms.WordRAM.DFS.Reg

private abbrev rM : Fin 28 := ⟨2, by decide⟩
private abbrev rK : Fin 28 := ⟨4, by decide⟩
private abbrev rAux : Fin 28 := ⟨5, by decide⟩

public section

/-! ### Pure-Lean flat BFS model for Observation 12 -/

/-- Pure-Lean state of the flat 2-branch BFS from a root vertex `r` on a CSR graph. -/
private structure BFSState (N : ℕ) where
  queue : List (Fin N)
  head : ℕ
  curEdge : ℕ
  vis : Fin N → Bool
  depth : Fin N → ℕ

/-- First vertex with no incoming arc (source), defaulting to `0` if none exists. -/
private def firstSource (G : Cslib.Algorithms.WordRAM.DFS.Graph) (hN : 0 < G.n) : Fin G.n :=
  ((List.finRange G.n).find? fun v =>
    !((List.finRange G.n).any fun u => decide (v ∈ G.adj u))).getD ⟨0, hN⟩

private theorem firstSource_eq_root (G : Cslib.Algorithms.WordRAM.DFS.Graph) {r : Fin G.n}
    (hT : IsOutTree (csrDigraph G) r) :
    firstSource G (Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt) = r := by
  have huniq : ∀ v : Fin G.n,
      (!((List.finRange G.n).any fun u => decide (v ∈ G.adj u))) = true ↔ v = r := by
    intro v
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
    constructor
    · intro hno
      have hsrc : IsSource (csrDigraph G) v := (isSource_csrDigraph_iff G v).mpr fun u =>
        hno u (List.mem_finRange u)
      rcases reflTransGen_iff_eq_or_transGen.mp ((isOutTree_iff.mp hT).2 v) with rfl | htr
      · rfl
      · cases htr with
        | single e => exact ((isSource_iff.mp hsrc) _ e).elim
        | tail _ e => exact ((isSource_iff.mp hsrc) _ e).elim
    · rintro rfl u _
      exact (isSource_csrDigraph_iff G v).mp (isOutTree_isSource hT) u
  have hfind : ((List.finRange G.n).find? fun v =>
      !((List.finRange G.n).any fun u => decide (v ∈ G.adj u))) = some r := by
    cases hf : (List.finRange G.n).find? (fun v =>
        !((List.finRange G.n).any fun u => decide (v ∈ G.adj u))) with
    | none =>
      have := List.find?_eq_none.mp hf r (List.mem_finRange r)
      exact (this ((huniq r).mpr rfl)).elim
    | some v =>
      have hv := @List.find?_some _ (fun v =>
        !((List.finRange G.n).any fun u => decide (v ∈ G.adj u))) _ _ hf
      rw [(huniq v).mp hv]
  simp [firstSource, hfind]

/-- One atomic step of the flat 2-branch BFS on CSR graph `G`. -/
private def bfsStep (G : Cslib.Algorithms.WordRAM.DFS.Graph) (st : BFSState G.n) : BFSState G.n :=
  if hlt : st.head < st.queue.length then
    let u := st.queue[st.head]
    if hcur : st.curEdge < csrOffset G.adj (u.val + 1) then
      let idx := st.curEdge - csrOffset G.adj u.val
      let v := (G.adj u).getD idx u
      if !st.vis v then
        { queue := st.queue ++ [v]
          head := st.head
          curEdge := st.curEdge + 1
          vis := Function.update st.vis v true
          depth := Function.update st.depth v (st.depth u + 1) }
      else
        { st with curEdge := st.curEdge + 1 }
    else
      let h' := st.head + 1
      let nextCur :=
        if hlt' : h' < st.queue.length then csrOffset G.adj (st.queue[h']).val else 0
      { st with head := h', curEdge := nextCur }
  else st

private def bfsInit (G : Cslib.Algorithms.WordRAM.DFS.Graph) (r : Fin G.n) : BFSState G.n where
  queue := [r]
  head := 0
  curEdge := csrOffset G.adj r.val
  vis := Function.update (fun _ => false) r true
  depth := fun _ => 0

private def bfsFinal (G : Cslib.Algorithms.WordRAM.DFS.Graph) (hN : 0 < G.n) : BFSState G.n :=
  (bfsStep G)^[G.n + G.m] (bfsInit G (firstSource G hN))

/-- Output word list of the linear-time out-tree BFS solver for Observation 12:
1-indexed `Option (Fin k)` encoding (`depth + 1` if `depth < k`, else `0`). -/
def outTreeBFSWords (p : Cslib.Algorithms.WordRAM.DFS.Graph × ℕ) : List ℕ :=
  if hN : 0 < p.1.n then
    let st := bfsFinal p.1 hN
    (List.finRange p.1.n).map fun v => if st.depth v < p.2 then st.depth v + 1 else 0
  else []

theorem length_outTreeBFSWords (p : Cslib.Algorithms.WordRAM.DFS.Graph × ℕ) :
    (outTreeBFSWords p).length = p.1.n := by
  unfold outTreeBFSWords; split_ifs <;> simp; omega

/-- Structural invariant of `bfsStep` on an arbitrary CSR graph `G`, showing termination within
`G.n + G.m` steps and exact depth computation on out-trees. -/
private structure BFSInv (G : Cslib.Algorithms.WordRAM.DFS.Graph) (r : Fin G.n)
    (st : BFSState G.n) : Prop where
  head_le : st.head ≤ st.queue.length
  queue_nodup : st.queue.Nodup
  vis_iff : ∀ v : Fin G.n, st.vis v = true ↔ v ∈ st.queue
  cur_bounds : ∀ hlt : st.head < st.queue.length,
    csrOffset G.adj (st.queue[st.head]).val ≤ st.curEdge ∧
    st.curEdge ≤ csrOffset G.adj ((st.queue[st.head]).val + 1)
  r_vis : st.vis r = true
  popped_closed : ∀ i, i < st.head → ∀ (hiq : i < st.queue.length),
    ∀ v ∈ G.adj st.queue[i], st.vis v = true
  cur_closed : ∀ (hlt : st.head < st.queue.length) (k : ℕ)
    (hk : k < (G.adj st.queue[st.head]).length),
    csrOffset G.adj (st.queue[st.head]).val + k < st.curEdge →
    st.vis ((G.adj st.queue[st.head])[k]) = true
  depth_root : st.depth r = 0
  depth_lt : ∀ v : Fin G.n, st.depth v < st.queue.length
  depth_step : ∀ v : Fin G.n, st.vis v = true →
    v = r ∨ ∃ u : Fin G.n, st.vis u = true ∧ v ∈ G.adj u ∧ st.depth v = st.depth u + 1

private def bfsRank (G : Cslib.Algorithms.WordRAM.DFS.Graph) (st : BFSState G.n) : ℕ :=
  (G.n - st.head) +
  (∑ u : Fin G.n, if u ∈ st.queue.take st.head then 0 else (G.adj u).length) -
  (if hlt : st.head < st.queue.length then
    st.curEdge - csrOffset G.adj (st.queue[st.head]).val else 0)

private theorem bfsInit_inv (G : Cslib.Algorithms.WordRAM.DFS.Graph) (r : Fin G.n) :
    BFSInv G r (bfsInit G r) where
  head_le := by simp [bfsInit]
  queue_nodup := by simp [bfsInit]
  vis_iff v := by
    simp only [bfsInit, List.mem_singleton]
    by_cases hvr : v = r
    · subst hvr; simp
    · simp only [Function.update_of_ne hvr, Bool.false_eq_true, false_iff]; exact hvr
  cur_bounds hlt := by
    simp only [bfsInit, List.getElem_cons_zero]
    exact ⟨le_rfl, csrOffset_mono G.adj (Nat.le_succ _)⟩
  r_vis := by simp [bfsInit]
  popped_closed i hi := by simp [bfsInit] at hi
  cur_closed hlt k _ hlt' := by simp [bfsInit] at hlt'
  depth_root := rfl
  depth_lt _ := by simp [bfsInit]
  depth_step v hv := by
    simp only [bfsInit] at hv
    by_cases hvr : v = r
    · exact Or.inl hvr
    · simp [Function.update_of_ne hvr] at hv

private theorem bfsStep_preserves (G : Cslib.Algorithms.WordRAM.DFS.Graph) (r : Fin G.n)
    {st : BFSState G.n} (hinv : BFSInv G r st) (hlt : st.head < st.queue.length) :
    BFSInv G r (bfsStep G st) ∧ bfsRank G (bfsStep G st) < bfsRank G st := by
  set u := st.queue[st.head] with hu_def
  have hcur_b : csrOffset G.adj u.val ≤ st.curEdge ∧
      st.curEdge ≤ csrOffset G.adj (u.val + 1) := hinv.cur_bounds hlt
  have hoff_succ : csrOffset G.adj (u.val + 1) = csrOffset G.adj u.val + (G.adj u).length := by
    simpa [Fin.eta] using csrOffset_succ G.adj u.isLt
  have hu_not_take : u ∉ st.queue.take st.head := by
    intro hmem
    obtain ⟨i, hi_len, hi_eq⟩ := List.getElem_of_mem hmem
    have hi_lt : i < st.head := by rw [List.length_take] at hi_len; omega
    have hi_q : i < st.queue.length := lt_trans hi_lt hlt
    rw [List.getElem_take] at hi_eq
    have hinj := List.nodup_iff_injective_getElem.mp hinv.queue_nodup
    have hfin : (⟨i, hi_q⟩ : Fin st.queue.length) = ⟨st.head, hlt⟩ := hinj hi_eq
    have : i = st.head := congrArg Fin.val hfin
    omega
  have hqlen_le : st.queue.length ≤ G.n := by
    have hsub : st.queue.toFinset ⊆ Finset.univ := Finset.subset_univ _
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hinv.queue_nodup, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hu_vis : st.vis u = true := (hinv.vis_iff u).mpr (List.getElem_mem hlt)
  by_cases hcur : st.curEdge < csrOffset G.adj (u.val + 1)
  · set idx := st.curEdge - csrOffset G.adj u.val
    have hidx_lt : idx < (G.adj u).length := by omega
    set v := (G.adj u).getD idx u
    have hv_eq : v = (G.adj u)[idx] := List.getD_eq_getElem (G.adj u) u hidx_lt
    have hv_mem : v ∈ G.adj u := hv_eq ▸ List.getElem_mem hidx_lt
    have hstep_sum_ge : (G.adj u).length ≤
        ∑ w : Fin G.n, if w ∈ st.queue.take st.head then 0 else (G.adj w).length := by
      have hle := Finset.single_le_sum (f := fun w : Fin G.n =>
        if w ∈ st.queue.take st.head then 0 else (G.adj w).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      simpa [hu_not_take] using hle
    by_cases hvis : st.vis v = false
    · have hv_not_q : v ∉ st.queue := fun h => by
        have := (hinv.vis_iff v).mpr h; rw [hvis] at this; exact Bool.false_ne_true this
      have hvr : v ≠ r := fun h => by
        rw [h, hinv.r_vis] at hvis; exact Bool.noConfusion hvis
      have hst' : bfsStep G st =
          { queue := st.queue ++ [v]
            head := st.head
            curEdge := st.curEdge + 1
            vis := Function.update st.vis v true
            depth := Function.update st.depth v (st.depth u + 1) } := by
        simp only [bfsStep, hlt, ↓reduceDIte, ← hu_def, hcur]
        change (if !st.vis v then _ else _) = _
        simp only [hvis, Bool.not_false, ↓reduceIte]
        rfl
      rw [hst']
      refine ⟨?_, ?_⟩
      · refine ⟨by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          exact ⟨hinv.queue_nodup, List.nodup_singleton v, fun x hx y hy heq => by
            simp only [List.mem_singleton] at hy; subst hy; exact hv_not_q (heq ▸ hx)⟩
        · intro w
          dsimp only
          simp only [List.mem_append, List.mem_singleton]
          by_cases hwv : w = v
          · subst hwv; simp
          · simp [hinv.vis_iff w, hwv]
        · intro hlt'
          dsimp only
          have hget : (st.queue ++ [v])[st.head]'hlt' = u := List.getElem_append_left hlt
          rw [hget]; omega
        · dsimp only; simp [Function.update_of_ne hvr.symm, hinv.r_vis]
        · intro i hi hiq w hw
          dsimp only at hi hiq hw ⊢
          have hiq' : i < st.queue.length := lt_trans hi hlt
          have hget : (st.queue ++ [v])[i]'hiq = st.queue[i]'hiq' := List.getElem_append_left hiq'
          rw [hget] at hw
          by_cases hwv : w = v
          · subst hwv; simp
          · rw [Function.update_of_ne hwv]; exact hinv.popped_closed i hi hiq' w hw
        · intro hlt' k hk hklt
          dsimp only at hlt' hk hklt ⊢
          have hget : (st.queue ++ [v])[st.head]'hlt' = u := List.getElem_append_left hlt
          simp only [hget] at hk hklt ⊢
          by_cases hkidx : k = idx
          · subst hkidx; rw [← hv_eq, Function.update_self]
          · have hprev : st.vis ((G.adj u)[k]) = true := by
              have hc := hinv.cur_closed hlt k (by simpa [← hu_def] using hk)
                (by simp only [← hu_def]; omega)
              simpa [← hu_def] using hc
            by_cases hwv : (G.adj u)[k] = v
            · rw [hwv, Function.update_self]
            · rw [Function.update_of_ne hwv]; exact hprev
        · dsimp only; rw [Function.update_of_ne hvr.symm, hinv.depth_root]
        · intro w
          dsimp only
          simp only [List.length_append, List.length_singleton]
          by_cases hwv : w = v
          · subst hwv; rw [Function.update_self]; have := hinv.depth_lt u; omega
          · rw [Function.update_of_ne hwv]; have := hinv.depth_lt w; omega
        · intro w hw
          dsimp only at hw ⊢
          by_cases hwv : w = v
          · subst hwv
            right
            have huv : u ≠ v := fun h => hv_not_q (h ▸ List.getElem_mem hlt)
            refine ⟨u, ?_, hv_mem, ?_⟩
            · rw [Function.update_of_ne huv]; exact hu_vis
            · rw [Function.update_self, Function.update_of_ne huv]
          · rw [Function.update_of_ne hwv] at hw
            rcases hinv.depth_step w hw with rfl | ⟨p, hpv, hpw, hdep⟩
            · exact Or.inl rfl
            · right
              have hpne : p ≠ v := fun h => by
                rw [h, hvis] at hpv; exact Bool.false_ne_true hpv
              refine ⟨p, by rw [Function.update_of_ne hpne]; exact hpv, hpw, ?_⟩
              rw [Function.update_of_ne hwv, Function.update_of_ne hpne, hdep]
      · have hlt' : st.head < (st.queue ++ [v]).length := by simp; omega
        have hget : (st.queue ++ [v])[st.head]'hlt' = u := List.getElem_append_left hlt
        have htake : (st.queue ++ [v]).take st.head = st.queue.take st.head :=
          List.take_append_of_le_length (by omega)
        simp only [bfsRank, hlt, hlt', ↓reduceDIte, hget, htake, ← hu_def]
        omega
    · have hvis_t : st.vis v = true := Bool.eq_true_of_not_eq_false hvis
      have hst' : bfsStep G st = { st with curEdge := st.curEdge + 1 } := by
        simp only [bfsStep, hlt, ↓reduceDIte, ← hu_def, hcur]
        change (if !st.vis v then _ else _) = _
        simp only [hvis_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hst']
      refine ⟨?_, ?_⟩
      · refine ⟨hinv.head_le, hinv.queue_nodup, hinv.vis_iff, fun hlt' => by
            dsimp only; simp only [← hu_def]; omega,
          hinv.r_vis, hinv.popped_closed, ?_, hinv.depth_root, hinv.depth_lt, hinv.depth_step⟩
        intro hlt' k hk hklt
        dsimp only at hklt
        simp only [← hu_def] at hk hklt ⊢
        by_cases hkidx : k = idx
        · subst hkidx; exact hv_eq ▸ hvis_t
        · have hc := hinv.cur_closed hlt k (by simpa [← hu_def] using hk)
            (by simp only [← hu_def]; omega)
          simpa [← hu_def] using hc
      · simp only [bfsRank, hlt, ↓reduceDIte, ← hu_def]
        omega
  · -- Branch 2: pop `u` (`st.curEdge = csrOffset G.adj (u.val + 1)`)
    have hcur_eq : st.curEdge = csrOffset G.adj (u.val + 1) := by omega
    have hst' : bfsStep G st =
        { st with
          head := st.head + 1
          curEdge := if hlt' : st.head + 1 < st.queue.length then
            csrOffset G.adj (st.queue[st.head + 1]).val else 0 } := by
      simp only [bfsStep, hlt, ↓reduceDIte, ← hu_def, hcur]
    rw [hst']
    have htake : st.queue.take (st.head + 1) = st.queue.take st.head ++ [u] :=
      List.take_succ_eq_append_getElem hlt
    have hsum_drop : (∑ w : Fin G.n,
        if w ∈ st.queue.take (st.head + 1) then 0 else (G.adj w).length) + (G.adj u).length =
        ∑ w : Fin G.n, if w ∈ st.queue.take st.head then 0 else (G.adj w).length := by
      have hterm : ∀ w : Fin G.n,
          (if w ∈ st.queue.take st.head then 0 else (G.adj w).length) =
          (if w ∈ st.queue.take (st.head + 1) then 0 else (G.adj w).length) +
          (if w = u then (G.adj w).length else 0) := by
        intro w
        by_cases hwu : w = u
        · subst hwu; simp [htake, hu_not_take]
        · simp [htake, hwu]
      have hcongr : (∑ w : Fin G.n, if w ∈ st.queue.take st.head then 0 else (G.adj w).length) =
          ∑ w : Fin G.n, ((if w ∈ st.queue.take (st.head + 1) then 0 else (G.adj w).length) +
            if w = u then (G.adj w).length else 0) :=
        Finset.sum_congr rfl fun w _ => hterm w
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    refine ⟨?_, ?_⟩
    · refine ⟨by dsimp only; omega, hinv.queue_nodup, hinv.vis_iff, ?_, hinv.r_vis, ?_, ?_,
        hinv.depth_root, hinv.depth_lt, hinv.depth_step⟩
      · intro hlt'
        dsimp only at hlt' ⊢
        simp only [hlt', ↓reduceDIte]
        exact ⟨le_rfl, csrOffset_mono G.adj (Nat.le_succ _)⟩
      · intro i hi hiq v hv
        dsimp only at hi hiq hv ⊢
        by_cases hih : i = st.head
        · subst hih
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hv
          rw [← hget]
          exact hinv.cur_closed hlt k hk (by simp only [← hu_def] at hk ⊢; omega)
        · exact hinv.popped_closed i (by omega) hiq v hv
      · intro hlt' k _ hklt
        dsimp only at hlt' hklt
        simp only [hlt', ↓reduceDIte] at hklt
        omega
    · simp only [bfsRank, hlt, ↓reduceDIte, ← hu_def]
      split_ifs with hlt'
      · simp only [Nat.sub_self, Nat.sub_zero]; omega
      · simp only [Nat.sub_zero]; omega

private theorem bfs_iter_inv (G : Cslib.Algorithms.WordRAM.DFS.Graph) (r : Fin G.n) (t : ℕ) :
    BFSInv G r ((bfsStep G)^[t] (bfsInit G r)) := by
  induction t with
  | zero => exact bfsInit_inv G r
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set st := (bfsStep G)^[t] (bfsInit G r)
    by_cases hlt : st.head < st.queue.length
    · exact (bfsStep_preserves G r ih hlt).1
    · simpa [bfsStep, hlt] using ih

private theorem bfs_terminates (G : Cslib.Algorithms.WordRAM.DFS.Graph) (r : Fin G.n) :
    ((bfsStep G)^[G.n + G.m] (bfsInit G r)).head =
      ((bfsStep G)^[G.n + G.m] (bfsInit G r)).queue.length := by
  have hrank0 : bfsRank G (bfsInit G r) ≤ G.n + G.m := by
    simp [bfsRank, bfsInit, csr_m_eq_sum_length]
  have hdrop : ∀ t, bfsRank G ((bfsStep G)^[t] (bfsInit G r)) ≤ bfsRank G (bfsInit G r) - t ∨
      ((bfsStep G)^[t] (bfsInit G r)).head = ((bfsStep G)^[t] (bfsInit G r)).queue.length := by
    intro t
    induction t with
    | zero => left; simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have hinv := bfs_iter_inv G r t
      by_cases hlt : ((bfsStep G)^[t] (bfsInit G r)).head <
          ((bfsStep G)^[t] (bfsInit G r)).queue.length
      · rcases ih with hle | heq
        · left; have := (bfsStep_preserves G r hinv hlt).2; omega
        · omega
      · right
        have heq : ((bfsStep G)^[t] (bfsInit G r)).head =
            ((bfsStep G)^[t] (bfsInit G r)).queue.length := by
          have := hinv.head_le; omega
        simpa [bfsStep, hlt] using heq
  rcases hdrop (G.n + G.m) with hle | heq
  · have hinv := bfs_iter_inv G r (G.n + G.m)
    by_contra hne
    have hlt : ((bfsStep G)^[G.n + G.m] (bfsInit G r)).head <
        ((bfsStep G)^[G.n + G.m] (bfsInit G r)).queue.length := by
      have := hinv.head_le; omega
    have hpos : 0 < bfsRank G ((bfsStep G)^[G.n + G.m] (bfsInit G r)) := by
      have := (bfsStep_preserves G r hinv hlt).2; omega
    omega
  · exact heq

/-- **Semantic soundness of Observation 12 BFS**: on any finite out-tree `csrDigraph G` rooted at
`r`, `outTreeBFSWords (G, k)` encodes `outTreeAllocation (csrDigraph G) k` (hence is good and
optimal). -/
theorem outTreeBFSWords_eq_outTreeAllocation (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    {r : Fin G.n} (hT : IsOutTree (csrDigraph G) r) (k : ℕ) :
    let π : Allocation (Fin G.n) (Fin k) :=
      Allocation.ofLabeling fun v =>
        let w := (outTreeBFSWords (G, k))[v.val]'(by
          have hN : 0 < G.n := Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
          simp [outTreeBFSWords, hN])
        if hw : 0 < w ∧ w - 1 < k then some ⟨w - 1, hw.2⟩ else none
    π = outTreeAllocation (csrDigraph G) k ∧
      IsGood (csrDigraph G) π ∧ IsOptimal (csrDigraph G) π := by
  have hN : 0 < G.n := Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
  have hr : firstSource G hN = r := firstSource_eq_root G hT
  set st := bfsFinal G hN
  have hst_eq : st = (bfsStep G)^[G.n + G.m] (bfsInit G r) := by simp [st, bfsFinal, hr]
  have hinv : BFSInv G r st := hst_eq ▸ bfs_iter_inv G r (G.n + G.m)
  have hterm : st.head = st.queue.length := hst_eq ▸ bfs_terminates G r
  -- Every vertex is visited (since `r` reaches all `v` and all popped vertices are out-closed).
  have hall_vis : ∀ v : Fin G.n, st.vis v = true := by
    intro v
    have hreach : ReflTransGen (csrDigraph G).Adj r v := (isOutTree_iff.mp hT).2 v
    induction hreach with
    | refl => exact hinv.r_vis
    | @tail a b _ hab ih =>
      obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ((hinv.vis_iff a).mp ih)
      exact hinv.popped_closed i (hterm ▸ hi) hi b (hia ▸ (csrDigraph_adj G a b).mp hab)
  -- `st.depth v = outTreeDepth (csrDigraph G) v` by well-founded induction along the DAG.
  have hdepth : ∀ v : Fin G.n, st.depth v = outTreeDepth (csrDigraph G) v := by
    have hwf := ((isOutTree_iff.mp hT).1.isDAG).wellFounded_transGen
    intro v
    induction v using hwf.induction with
    | h v ih =>
      rcases hinv.depth_step v (hall_vis v) with rfl | ⟨u, -, huv, hdep⟩
      · rw [hinv.depth_root, outTreeDepth_root hT]
      · have hadj : (csrDigraph G).Adj u v := (csrDigraph_adj G u v).mpr huv
        rw [hdep, ih u (TransGen.single hadj), outTreeDepth_succ hT hadj]
  dsimp only
  have heq : Allocation.ofLabeling (fun v : Fin G.n =>
      let w := (outTreeBFSWords (G, k))[v.val]'(by simp [outTreeBFSWords, hN])
      if hw : 0 < w ∧ w - 1 < k then some ⟨w - 1, hw.2⟩ else none) =
      outTreeAllocation (csrDigraph G) k := by
    rw [← Allocation.ofLabeling_toLabeling (outTreeAllocation (csrDigraph G) k)]
    congr 1
    funext v
    rw [outTreeAllocation_toLabeling]
    have hw_eq : (outTreeBFSWords (G, k))[v.val]'(by simp [outTreeBFSWords, hN]) =
        if outTreeDepth (csrDigraph G) v < k then outTreeDepth (csrDigraph G) v + 1 else 0 := by
      simp [outTreeBFSWords, hN, st, hdepth v]
    dsimp only
    rw [hw_eq]
    by_cases hlt : outTreeDepth (csrDigraph G) v < k
    · simp only [hlt, ↓reduceIte, Nat.add_sub_cancel, Nat.zero_lt_succ, and_self, ↓reduceDIte]
    · simp [hlt]
  exact ⟨heq, heq ▸ outTreeAllocation_isGood hT k, heq ▸ outTreeAllocation_isOptimal hT k⟩

/-! ### Linear-time Word-RAM implementation of `outTreeBFSWords` -/

-- Memory layout for `outTreeBFSCode` (based at `wb = 4`, input `k :: G.encodeCSR`):
--   mem[1] = k, mem[2] = N, mem[3] = M
--   offB   = 4                      (N + 1 words)
--   edgeB  = 4 + N + 1              (M words)
--   visB   = edgeB + M              (N words: reused first as nonSrc, then as BFS vis!)
--   ordB   = visB + N               (N words: BFS depth[])
--   stkB   = ordB + N               (N words: BFS queue[])
--   compB  = stkB + N               (N + 1 words: output list [N, out_0, ..., out_{N-1}])

private def bfsVisAddr (N M : ℕ) : ℕ := kEdgeAddr 4 N + M
private def bfsDepthAddr (N M : ℕ) : ℕ := bfsVisAddr N M + N
private def bfsQueueAddr (N M : ℕ) : ℕ := bfsDepthAddr N M + N
private def bfsOutAddr (N M : ℕ) : ℕ := bfsQueueAddr N M + N

private def outTreeSetup : Code .standard 28 := ram[
  cZero ← #0; cOne ← #1;
  rK ← *cOne; addr ← cOne + cOne; nVerts ← *addr; addr ← addr + cOne; rM ← *addr;
  offB ← #4; edgeB ← offB + nVerts; edgeB ← edgeB + cOne;
  visB ← edgeB + rM; ordB ← visB + nVerts; stkB ← ordB + nVerts; compB ← stkB + nVerts;
  outReg ← compB ]

private def outTreeZeroVisBody : Code .standard 28 := ram[
  addr ← visB + iReg; *addr ← cZero;
  addr ← ordB + iReg; *addr ← cZero;
  iReg ← iReg + cOne ]

private def outTreeMarkNonSrcBody : Code .standard 28 := ram[
  addr ← edgeB + iReg; vReg ← *addr;
  addr ← visB + vReg; *addr ← cOne;
  iReg ← iReg + cOne ]

-- Find first `v` with `visB[v] == 0` (using `uReg` = found flag, `rAux` = root).
private def outTreeFindRootBody : Code .standard 28 :=
  (ram[ addr ← visB + iReg; vReg ← *addr ]).seq
    (Code.branch (.eq uReg cZero)
      (Code.branch (.eq vReg cZero)
        (ram[ rAux ← iReg; uReg ← cOne ])
        (ram[ vReg ← vReg ]))
      (ram[ vReg ← vReg ]))
  |>.seq (ram[ iReg ← iReg + cOne ])

private def outTreeZeroVisOnlyBody : Code .standard 28 := ram[
  addr ← visB + iReg; *addr ← cZero; iReg ← iReg + cOne ]

-- One atomic step of the flat 2-branch BFS loop:
-- `pReg` = head, `finCnt` = tail, `jReg` = curEdge.
private def outTreeBFSBody : Code .standard 28 :=
  (ram[ addr ← stkB + pReg; uReg ← *addr;
        addr ← offB + uReg; addr ← addr + cOne; jEndReg ← *addr ]).seq
    (Code.branch (.lt jReg jEndReg)
      ((ram[ addr ← edgeB + jReg; vReg ← *addr; jReg ← jReg + cOne;
             addr ← visB + vReg; compIdxReg ← *addr ]).seq
        (Code.branch (.eq compIdxReg cZero)
          (ram[ *addr ← cOne;
                addr ← ordB + uReg; oldFinReg ← *addr; oldFinReg ← oldFinReg + cOne;
                addr ← ordB + vReg; *addr ← oldFinReg;
                addr ← stkB + finCnt; *addr ← vReg;
                finCnt ← finCnt + cOne ])
          (ram[ vReg ← vReg ])))
      ((ram[ pReg ← pReg + cOne ]).seq
        (Code.branch (.lt pReg finCnt)
          (ram[ addr ← stkB + pReg; uReg ← *addr; addr ← offB + uReg; jReg ← *addr ])
          (ram[ jReg ← cZero ]))))

-- Format output: `out[1 + i] := if depth[i] < k then depth[i] + 1 else 0`.
private def outTreeFormatBody : Code .standard 28 :=
  (ram[ addr ← ordB + iReg; vReg ← *addr;
        addr ← outReg + cOne; addr ← addr + iReg ]).seq
    (Code.branch (.lt vReg rK)
      (ram[ vReg ← vReg + cOne; *addr ← vReg ])
      (ram[ *addr ← cZero ]))
  |>.seq (ram[ iReg ← iReg + cOne ])

private def outTreePhases1To4Code : Code .standard 28 :=
  (ram[ iReg ← cZero ]).seq
    ((Code.loop (.lt iReg nVerts) outTreeZeroVisBody).seq
      ((ram[ iReg ← cZero ]).seq
        ((Code.loop (.lt iReg rM) outTreeMarkNonSrcBody).seq
          ((ram[ iReg ← cZero; uReg ← cZero; rAux ← cZero ]).seq
            ((Code.loop (.lt iReg nVerts) outTreeFindRootBody).seq
              ((ram[ iReg ← cZero ]).seq
                (Code.loop (.lt iReg nVerts) outTreeZeroVisOnlyBody)))))))

private def outTreeBFSPhaseCode : Code .standard 28 :=
  (ram[ addr ← visB + rAux; *addr ← cOne;
        *stkB ← rAux; pReg ← cZero; finCnt ← cOne;
        addr ← offB + rAux; jReg ← *addr ]).seq
    (Code.loop (.lt pReg finCnt) outTreeBFSBody)

private def outTreeFormatPhaseCode : Code .standard 28 :=
  (ram[ *outReg ← nVerts; iReg ← cZero ]).seq
    (Code.loop (.lt iReg nVerts) outTreeFormatBody)

/-- Linear-time `O(|V| + |A|)` Word-RAM code for Observation 12 (`th:same-tree-const-MINSUM`). -/
def outTreeBFSCode : Code .standard 28 :=
  outTreeSetup.seq
    (Code.branch (.eq nVerts cZero)
      (ram[ *outReg ← cZero ])
      (outTreePhases1To4Code.seq (outTreeBFSPhaseCode.seq outTreeFormatPhaseCode)))

/-- Flat linear-time Word-RAM program for Observation 12 (`th:same-tree-const-MINSUM`). -/
def outTreeBFSProgram : Program .standard 28 := outTreeBFSCode.program outReg

theorem not_readsWidth_outTreeBFSProgram : ¬ outTreeBFSProgram.ReadsWidth :=
  Code.not_readsWidth_program (c := outTreeBFSCode) (by decide +kernel) outReg

theorem isRandFree_outTreeBFSProgram : outTreeBFSProgram.IsRandFree :=
  Code.isRandFree_program.2 (by decide +kernel)

private structure OTBase (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k : ℕ)
    (x : Data 28) : Prop where
  c0 : x.regs cZero = 0
  c1 : x.regs cOne = 1
  rk : x.regs rK = k
  nv : x.regs nVerts = G.n
  rm : x.regs rM = G.m
  off : x.regs offB = kOffAddr 4
  edge : x.regs edgeB = kEdgeAddr 4 G.n
  vis : x.regs visB = bfsVisAddr G.n G.m
  ord : x.regs ordB = bfsDepthAddr G.n G.m
  stk : x.regs stkB = bfsQueueAddr G.n G.m
  out : x.regs outReg = bfsOutAddr G.n G.m

private theorem OTBase.of_eq {G : Cslib.Algorithms.WordRAM.DFS.Graph} {k : ℕ}
    {x y : Data 28} (hx : OTBase G k x)
    (h : ∀ r : Fin 28, r.val < 18 → r ≠ rAux → y.regs r = x.regs r) :
    OTBase G k y where
  c0 := (h cZero (by decide) (by decide)).trans hx.c0
  c1 := (h cOne (by decide) (by decide)).trans hx.c1
  rk := (h rK (by decide) (by decide)).trans hx.rk
  nv := (h nVerts (by decide) (by decide)).trans hx.nv
  rm := (h rM (by decide) (by decide)).trans hx.rm
  off := (h offB (by decide) (by decide)).trans hx.off
  edge := (h edgeB (by decide) (by decide)).trans hx.edge
  vis := (h visB (by decide) (by decide)).trans hx.vis
  ord := (h ordB (by decide) (by decide)).trans hx.ord
  stk := (h stkB (by decide) (by decide)).trans hx.stk
  out := (h outReg (by decide) (by decide)).trans hx.out

private theorem OTBase.st {G : Cslib.Algorithms.WordRAM.DFS.Graph} {k : ℕ}
    {x : Data 28} {r : Fin 28} {v : ℕ} (hx : OTBase G k x)
    (hr : 18 ≤ r.val ∨ r = rAux := by decide) : OTBase G k (x.set r v) :=
  hx.of_eq fun q hq hne => by
    have hqr : q ≠ r := by
      rcases hr with hge | rfl
      · intro heq; subst heq; omega
      · exact hne
    simp [Data.set, Function.update_of_ne hqr]

private theorem OTBase.wr {G : Cslib.Algorithms.WordRAM.DFS.Graph} {k : ℕ}
    {x : Data 28} {a v : ℕ} (hx : OTBase G k x) : OTBase G k (x.write a v) :=
  hx.of_eq fun _ _ _ => rfl

private theorem outTreePhases1To4_spec (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k w : ℕ)
    (hN : 0 < G.n) (hfit : Fits w (wordBoundK (G, k))) {s₀ : Data 28}
    (hb0 : OTBase G k s₀)
    (hmem0 : s₀.mem = (Data.init (encodeCSRK (G, k)) : Data 28).mem) :
    let Vb := bfsVisAddr G.n G.m
    let Db := bfsDepthAddr G.n G.m
    ∃ s₈, ExecWithin w outTreePhases1To4Code s₀ s₈ (21 * G.n + 7 * G.m + 14) ∧
      OTBase G k s₈ ∧
      s₈.regs rAux = (firstSource G hN).val ∧
      (∀ i < G.n, s₈.mem (Vb + i) = 0) ∧
      (∀ i < G.n, s₈.mem (Db + i) = 0) ∧
      (∀ a, a < Vb → s₈.mem a = (Data.init (encodeCSRK (G, k)) : Data 28).mem a) := by
  set E := kEdgeAddr 4 G.n; set Vb := bfsVisAddr G.n G.m; set Db := bfsDepthAddr G.n G.m
  have hfitTop : Fits w (bfsOutAddr G.n G.m + G.n + k + 4) := fits_of_fits_wordBoundK hfit (by
    simp only [bfsOutAddr, bfsQueueAddr, bfsDepthAddr, bfsVisAddr, kEdgeAddr]; omega)
  have hcsr := csrAt_initK (G, k)
  -- Phase 1: zero `visB[0..N)` and `ordB[0..N)`
  let s₁ := s₀.set iReg 0
  have hs₁_ex : ExecWithin (B := .standard) w (ram[ iReg ← cZero ]) s₀ s₁ 1 := by wram_exec [hb0.c0]
  have hb1 : OTBase G k s₁ := hb0.st
  have hs₁_i : s₁.regs iReg = 0 := by wram_simp [s₁]
  have hs₁_mem : s₁.mem = s₀.mem := rfl
  let P1 (j : ℕ) (x : Data 28) : Prop :=
    OTBase G k x ∧
    (∀ i < j, x.mem (Vb + i) = 0 ∧ x.mem (Db + i) = 0) ∧
    (∀ a, a < Vb → x.mem a = (Data.init (encodeCSRK (G, k)) : Data 28).mem a)
  obtain ⟨s₂, hs₂_ex, hs₂_P, -⟩ := ExecWithin.loop_count (w := w) (body := outTreeZeroVisBody)
    (T := 5) (index := iReg) (limit := nVerts) P1 (fun z hz => hz.1.nv)
    (fun z hz hlt => by
      obtain ⟨hb, hzd, hlow⟩ := hz
      unfold outTreeZeroVisBody
      have hve : z.regs visB = Vb := hb.vis; have hde : z.regs ordB = Db := hb.ord
      wram_exec [hb.c0, hb.c1, hve, hde]
      · refine ⟨⟨by repeat first | exact hb | apply OTBase.wr | apply OTBase.st | decide,
          ?_, ?_⟩, by wram_simp⟩
        · intro i hi
          simp only [Data.set_mem, Data.write_mem]
          have hneDV : Vb + i ≠ Db + z.regs iReg := by simp [Db, bfsDepthAddr]; omega
          by_cases hij : i = z.regs iReg
          · subst hij
            exact ⟨by rw [Function.update_of_ne hneDV, Function.update_self],
              Function.update_self _ _ _⟩
          · rw [Function.update_of_ne hneDV, Function.update_of_ne (by omega),
              Function.update_of_ne (by omega),
              Function.update_of_ne (by simp [Db, bfsDepthAddr]; omega)]
            exact hzd i (by omega)
        · intro a ha
          simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne (by simp [Db, bfsDepthAddr]; omega),
            Function.update_of_ne (by omega)]
          exact hlow a ha
      all_goals exact hfitTop.of_le (by
        simp only [Vb, Db, bfsOutAddr, bfsQueueAddr, bfsDepthAddr, bfsVisAddr]; omega))
    (x := s₁) (by omega)
    ⟨hb1, fun _ hi => by omega, fun a _ => by rw [hs₁_mem, hmem0]⟩
  -- Phase 2: mark non-sources in `visB[0..N)`
  let s₃ := s₂.set iReg 0
  have hs₃_ex : ExecWithin (B := .standard) w (ram[ iReg ← cZero ]) s₂ s₃ 1 := by
    wram_exec [hs₂_P.1.c0]
  have hb3 : OTBase G k s₃ := hs₂_P.1.st
  have hs₃_i : s₃.regs iReg = 0 := by wram_simp [s₃]
  have hs₃_mem : s₃.mem = s₂.mem := rfl
  have hedge_val : ∀ i < G.m, ∃ v : Fin G.n,
      (Data.init (encodeCSRK (G, k)) : Data 28).mem (E + i) = v.val ∧
        ∃ u : Fin G.n, v ∈ G.adj u := by
    intro i hi
    obtain ⟨u, j, hj, hij⟩ := exists_csr_index_of_lt_m G hi
    refine ⟨(G.adj u)[j], ?_, u, List.getElem_mem hj⟩
    have hm := hcsr.2 u j hj
    rw [← hij, ← Nat.add_assoc]; exact hm
  let P2 (j : ℕ) (x : Data 28) : Prop :=
    OTBase G k x ∧
    (∀ v : Fin G.n, x.mem (Vb + v.val) =
      if ∃ i < j, (Data.init (encodeCSRK (G, k)) : Data 28).mem (E + i) = v.val then 1 else 0) ∧
    (∀ i < G.n, x.mem (Db + i) = 0) ∧
    (∀ a, a < Vb → x.mem a = (Data.init (encodeCSRK (G, k)) : Data 28).mem a)
  obtain ⟨s₄, hs₄_ex, hs₄_P, -⟩ := ExecWithin.loop_count (w := w) (body := outTreeMarkNonSrcBody)
    (T := 5) (index := iReg) (limit := rM) P2 (fun z hz => hz.1.rm)
    (fun z hz hlt => by
      obtain ⟨hb, hmark, hd0, hlow⟩ := hz
      obtain ⟨v₀, hv₀_mem, -⟩ := hedge_val (z.regs iReg) hlt
      have hz_edge : z.mem (kEdgeAddr 4 G.n + z.regs iReg) = v₀.val := by
        rw [hlow _ (by simp [Vb, bfsVisAddr, kEdgeAddr]; omega), hv₀_mem]
      have hv0_lt := v₀.isLt
      unfold outTreeMarkNonSrcBody
      have hve : z.regs visB = Vb := hb.vis
      wram_exec [hb.c1, hb.edge, hve, hz_edge]
      · refine ⟨⟨by repeat first | exact hb | apply OTBase.wr | apply OTBase.st | decide,
          ?_, ?_, ?_⟩, by wram_simp⟩
        · intro v; simp only [Data.set_mem, Data.write_mem]
          by_cases hvv : v = v₀
          · subst hvv; rw [Function.update_self]
            have hex : ∃ i < z.regs iReg + 1,
                (Data.init (encodeCSRK (G, k)) : Data 28).mem (E + i) = v.val :=
              ⟨z.regs iReg, by omega, hv₀_mem⟩
            simp only [hex, ↓reduceIte]
          · have hne : Vb + v.val ≠ Vb + v₀.val := fun h => hvv (Fin.ext (by omega))
            rw [Function.update_of_ne hne, hmark v]
            have hiff : (∃ i < z.regs iReg + 1,
                (Data.init (encodeCSRK (G, k)) : Data 28).mem (E + i) = v.val) ↔
                (∃ i < z.regs iReg,
                (Data.init (encodeCSRK (G, k)) : Data 28).mem (E + i) = v.val) := by
              constructor
              · rintro ⟨i, hi, him⟩
                by_cases hil : i = z.regs iReg
                · subst hil; exfalso; exact hvv (Fin.ext (by omega))
                · exact ⟨i, by omega, him⟩
              · rintro ⟨i, hi, him⟩; exact ⟨i, by omega, him⟩
            simp only [hiff]
        · intro i hi; simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne (by simp [Db, Vb, bfsDepthAddr]; omega)]; exact hd0 i hi
        · intro a ha; simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne (by omega)]; exact hlow a ha
      all_goals exact hfitTop.of_le (by
        simp only [Vb, bfsOutAddr, bfsQueueAddr, bfsDepthAddr, bfsVisAddr, kEdgeAddr]; omega))
    (x := s₃) (by omega)
    ⟨hb3, fun v => by rw [hs₃_mem]; simp [hs₂_P.2.1 v.val v.isLt, hs₃_i],
      fun i hi => by rw [hs₃_mem]; exact (hs₂_P.2.1 i hi).2,
      fun a ha => by rw [hs₃_mem]; exact hs₂_P.2.2 a ha⟩
  let srcPred (v : Fin G.n) : Bool := !((List.finRange G.n).any fun u => decide (v ∈ G.adj u))
  have hnonSrc_iff : ∀ v : Fin G.n, s₄.mem (Vb + v.val) = 0 ↔ srcPred v = true := by
    intro v
    rw [hs₄_P.2.1 v]
    have hiff : (∃ i < G.m, (Data.init (encodeCSRK (G, k)) : Data 28).mem (E + i) = v.val) ↔
        (List.finRange G.n).any (fun u => decide (v ∈ G.adj u)) = true := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨i, hi, him⟩
        obtain ⟨v', hv'_mem, u, hu⟩ := hedge_val i hi
        have hvv : v' = v := Fin.ext (hv'_mem.symm.trans him)
        exact ⟨u, List.mem_finRange u, decide_eq_true (hvv ▸ hu)⟩
      · rintro ⟨u, -, hu⟩
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (of_decide_eq_true hu)
        refine ⟨csrOffset G.adj u.val + j, ?_, ?_⟩
        · have h1 := csrOffset_succ G.adj u.isLt
          simp only [Fin.eta] at h1
          have h2 := csrOffset_mono G.adj (by omega : u.val + 1 ≤ G.n)
          unfold Cslib.Algorithms.WordRAM.DFS.Graph.m; omega
        · rw [← Nat.add_assoc]; simpa [E, hget] using hcsr.2 u j hj
    dsimp only [srcPred]
    split_ifs with h
    · simp [hiff.mp h]
    · simp [show (List.finRange G.n).any (fun u => decide (v ∈ G.adj u)) = false from
        Bool.eq_false_iff.mpr fun ht => h (hiff.mpr ht)]
  -- Phase 3: find first source (`rAux = (firstSource G hN).val`)
  obtain ⟨s₅, hs₅_ex, hb5, hs₅_i, hs₅_u, hs₅_r, hs₅_mem⟩ :
      ∃ s₅, ExecWithin (B := .standard) w
          (ram[ iReg ← cZero; uReg ← cZero; rAux ← cZero ]) s₄ s₅ 3 ∧
        OTBase G k s₅ ∧ s₅.regs iReg = 0 ∧ s₅.regs uReg = 0 ∧
        s₅.regs rAux = 0 ∧ s₅.mem = s₄.mem := by
    wram_exec [hs₄_P.1.c0]
    exact ⟨by repeat first | exact hs₄_P.1 | apply OTBase.st | decide,
      by wram_simp, by wram_simp, by wram_simp, rfl⟩
  let P3 (j : ℕ) (x : Data 28) : Prop :=
    OTBase G k x ∧ x.mem = s₄.mem ∧
    (match ((List.finRange G.n).take j).find? srcPred with
      | some r => x.regs uReg = 1 ∧ x.regs rAux = r.val
      | none => x.regs uReg = 0 ∧ x.regs rAux = 0)
  obtain ⟨s₆, hs₆_ex, hs₆_P, -⟩ := ExecWithin.loop_count (w := w) (body := outTreeFindRootBody)
    (T := 7) (index := iReg) (limit := nVerts) P3 (fun z hz => hz.1.nv)
    (fun z hz hlt => by
      obtain ⟨hb, hmem, hfind⟩ := hz
      let v₀ : Fin G.n := ⟨z.regs iReg, hlt⟩
      have htake : (List.finRange G.n).take (z.regs iReg + 1) =
          (List.finRange G.n).take (z.regs iReg) ++ [v₀] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp [v₀]
      obtain ⟨z₁, hz₁_ex, hb1', hz₁_i, hz₁_u, hz₁_r, hz₁_v, hz₁_mem⟩ :
          ∃ z₁, ExecWithin (B := .standard) w (ram[ addr ← visB + iReg; vReg ← *addr ]) z z₁ 2 ∧
            OTBase G k z₁ ∧ z₁.regs iReg = z.regs iReg ∧ z₁.regs uReg = z.regs uReg ∧
            z₁.regs rAux = z.regs rAux ∧ z₁.regs vReg = s₄.mem (Vb + z.regs iReg) ∧
            z₁.mem = s₄.mem := by
        have hve : z.regs visB = Vb := hb.vis
        wram_exec [hve, hmem]
        · exact ⟨by repeat first | exact hb | apply OTBase.st | decide,
            by wram_simp, by wram_simp, by wram_simp, by wram_simp, hmem⟩
        · exact hfitTop.of_le (by simp [bfsOutAddr, bfsQueueAddr, bfsDepthAddr]; omega)
      cases hf : ((List.finRange G.n).take (z.regs iReg)).find? srcPred with
      | some r₀ =>
        rw [hf] at hfind
        have hcond : ¬ (Cond.eq uReg cZero).Holds z₁ := by
          rw [Cond.holds_eq, hz₁_u, hfind.1, hb1'.c0]; omega
        obtain ⟨z₂, hz₂_ex, hb2', hz₂_i, hz₂_u, hz₂_r, hz₂_mem⟩ :
            ∃ z₂, ExecWithin (B := .standard) w (ram[ vReg ← vReg ]) z₁ z₂ 1 ∧
              OTBase G k z₂ ∧ z₂.regs iReg = z.regs iReg ∧ z₂.regs uReg = 1 ∧
              z₂.regs rAux = r₀.val ∧ z₂.mem = s₄.mem := by
          wram_exec
          exact ⟨by repeat first | exact hb1' | apply OTBase.st | decide,
            by wram_simp [hz₁_i], by wram_simp [hz₁_u, hfind.1], by wram_simp [hz₁_r, hfind.2],
            hz₁_mem⟩
        let z₃ := z₂.set iReg (z.regs iReg + 1)
        have hz₃_ex : ExecWithin (B := .standard) w (ram[ iReg ← iReg + cOne ]) z₂ z₃ 1 := by
          wram_exec [hb2'.c1, hz₂_i]
        refine ⟨z₃, ((hz₁_ex.seq (hz₂_ex.branch_neg hcond)).seq hz₃_ex).mono (by omega),
          ⟨hb2'.st, hz₂_mem, ?_⟩, by wram_simp [z₃]⟩
        rw [htake, List.find?_append, hf]
        exact ⟨by wram_simp [z₃, hz₂_u], by wram_simp [z₃, hz₂_r]⟩
      | none =>
        rw [hf] at hfind
        have hcond : (Cond.eq uReg cZero).Holds z₁ := by
          rw [Cond.holds_eq, hz₁_u, hfind.1, hb1'.c0]
        by_cases hv0 : s₄.mem (Vb + v₀.val) = 0
        · have hcond2 : (Cond.eq vReg cZero).Holds z₁ := by
            rw [Cond.holds_eq, hz₁_v, hb1'.c0]; exact hv0
          obtain ⟨z₂, hz₂_ex, hb2', hz₂_i, hz₂_u, hz₂_r, hz₂_mem⟩ :
              ∃ z₂, ExecWithin (B := .standard) w (ram[ rAux ← iReg; uReg ← cOne ]) z₁ z₂ 2 ∧
                OTBase G k z₂ ∧ z₂.regs iReg = z.regs iReg ∧ z₂.regs uReg = 1 ∧
                z₂.regs rAux = v₀.val ∧ z₂.mem = s₄.mem := by
            wram_exec [hb1'.c1, hz₁_i]
            exact ⟨by repeat first | exact hb1' | apply OTBase.st | decide,
              by wram_simp [hz₁_i], by wram_simp, by wram_simp [v₀], hz₁_mem⟩
          let z₃ := z₂.set iReg (z.regs iReg + 1)
          have hz₃_ex : ExecWithin (B := .standard) w (ram[ iReg ← iReg + cOne ]) z₂ z₃ 1 := by
            wram_exec [hb2'.c1, hz₂_i]
          have hsp : srcPred v₀ = true := (hnonSrc_iff v₀).mp hv0
          refine ⟨z₃, ((hz₁_ex.seq ((hz₂_ex.branch_pos hcond2).branch_pos hcond)).seq hz₃_ex).mono
              (by omega), ⟨hb2'.st, hz₂_mem, ?_⟩, by wram_simp [z₃]⟩
          rw [htake, List.find?_append, hf]
          simp only [Option.none_or, List.find?_singleton, hsp, ↓reduceIte]
          exact ⟨by wram_simp [z₃, hz₂_u], by wram_simp [z₃, hz₂_r]⟩
        · have hcond2 : ¬ (Cond.eq vReg cZero).Holds z₁ := by
            rw [Cond.holds_eq, hz₁_v, hb1'.c0]; exact hv0
          obtain ⟨z₂, hz₂_ex, hb2', hz₂_i, hz₂_u, hz₂_r, hz₂_mem⟩ :
              ∃ z₂, ExecWithin (B := .standard) w (ram[ vReg ← vReg ]) z₁ z₂ 1 ∧
                OTBase G k z₂ ∧ z₂.regs iReg = z.regs iReg ∧ z₂.regs uReg = 0 ∧
                z₂.regs rAux = 0 ∧ z₂.mem = s₄.mem := by
            wram_exec
            exact ⟨by repeat first | exact hb1' | apply OTBase.st | decide,
              by wram_simp [hz₁_i], by wram_simp [hz₁_u, hfind.1], by wram_simp [hz₁_r, hfind.2],
              hz₁_mem⟩
          let z₃ := z₂.set iReg (z.regs iReg + 1)
          have hz₃_ex : ExecWithin (B := .standard) w (ram[ iReg ← iReg + cOne ]) z₂ z₃ 1 := by
            wram_exec [hb2'.c1, hz₂_i]
          have hsp : srcPred v₀ = false :=
            Bool.eq_false_iff.mpr fun ht => hv0 ((hnonSrc_iff v₀).mpr ht)
          refine ⟨z₃, ((hz₁_ex.seq ((hz₂_ex.branch_neg hcond2).branch_pos hcond)).seq hz₃_ex).mono
              (by omega), ⟨hb2'.st, hz₂_mem, ?_⟩, by wram_simp [z₃]⟩
          rw [htake, List.find?_append, hf]
          simp only [Option.none_or, List.find?_singleton, hsp, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by wram_simp [z₃, hz₂_u], by wram_simp [z₃, hz₂_r]⟩)
    (x := s₅) (by omega)
    ⟨hb5, hs₅_mem, by simp [hs₅_i, hs₅_u, hs₅_r]⟩
  set r₀ := firstSource G hN
  have hr₀_reg : s₆.regs rAux = r₀.val := by
    have htake : (List.finRange G.n).take G.n = List.finRange G.n :=
      List.take_of_length_le (by simp)
    have h := hs₆_P.2.2
    rw [htake] at h
    unfold r₀ firstSource
    cases hf : (List.finRange G.n).find? srcPred with
    | some r => rw [hf] at h; simpa [srcPred] using h.2
    | none => rw [hf] at h; simpa [srcPred] using h.2
  -- Phase 4: re-zero `visB[0..N)`
  let s₇ := s₆.set iReg 0
  have hs₇_ex : ExecWithin (B := .standard) w (ram[ iReg ← cZero ]) s₆ s₇ 1 := by
    wram_exec [hs₆_P.1.c0]
  have hs₇_i : s₇.regs iReg = 0 := by wram_simp [s₇]
  let P4 (j : ℕ) (x : Data 28) : Prop :=
    OTBase G k x ∧ x.regs rAux = r₀.val ∧
    (∀ i < j, x.mem (Vb + i) = 0) ∧
    (∀ i < G.n, x.mem (Db + i) = 0) ∧
    (∀ a, a < Vb → x.mem a = (Data.init (encodeCSRK (G, k)) : Data 28).mem a)
  obtain ⟨s₈, hs₈_ex, hs₈_P, -⟩ := ExecWithin.loop_count (w := w) (body := outTreeZeroVisOnlyBody)
    (T := 3) (index := iReg) (limit := nVerts) P4 (fun z hz => hz.1.nv)
    (fun z hz hlt => by
      obtain ⟨hb, hr, hv0, hd0, hlow⟩ := hz
      unfold outTreeZeroVisOnlyBody
      have hve : z.regs visB = Vb := hb.vis
      wram_exec [hb.c0, hb.c1, hve]
      · refine ⟨⟨by repeat first | exact hb | apply OTBase.wr | apply OTBase.st | decide,
          by wram_simp [hr], ?_, ?_, ?_⟩, by wram_simp⟩
        · intro i hi; simp only [Data.set_mem, Data.write_mem]
          by_cases hij : i = z.regs iReg
          · subst hij; exact Function.update_self _ _ _
          · rw [Function.update_of_ne (by omega)]; exact hv0 i (by omega)
        · intro i hi; simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne (by simp [Db, Vb, bfsDepthAddr]; omega)]; exact hd0 i hi
        · intro a ha; simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne (by omega)]; exact hlow a ha
      exact hfitTop.of_le (by
        simp [bfsOutAddr, bfsQueueAddr, bfsDepthAddr]; omega))
    (x := s₇) (by omega)
    ⟨hs₆_P.1.st, by wram_simp [s₇, hr₀_reg], fun _ h => by omega,
      fun i hi => by rw [show s₇.mem = s₄.mem from hs₆_P.2.1]; exact hs₄_P.2.2.1 i hi,
      fun a ha => by rw [show s₇.mem = s₄.mem from hs₆_P.2.1]; exact hs₄_P.2.2.2 a ha⟩
  have hchain := hs₁_ex.seq (hs₂_ex.seq (hs₃_ex.seq (hs₄_ex.seq (hs₅_ex.seq
    (hs₆_ex.seq (hs₇_ex.seq hs₈_ex))))))
  rw [hs₁_i, hs₃_i, hs₅_i, hs₇_i] at hchain
  exact ⟨s₈, hchain.mono (by omega), hs₈_P.1, hs₈_P.2.1, hs₈_P.2.2.1, hs₈_P.2.2.2.1,
    hs₈_P.2.2.2.2⟩

private theorem outTreeBFSPhase_spec (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k w : ℕ)
    (hN : 0 < G.n) (hfit : Fits w (wordBoundK (G, k))) {s₈ : Data 28}
    (hb8 : OTBase G k s₈) (hr8 : s₈.regs rAux = (firstSource G hN).val)
    (hvis8 : ∀ i < G.n, s₈.mem (bfsVisAddr G.n G.m + i) = 0)
    (hdep8 : ∀ i < G.n, s₈.mem (bfsDepthAddr G.n G.m + i) = 0)
    (hlow8 : ∀ a, a < bfsVisAddr G.n G.m →
      s₈.mem a = (Data.init (encodeCSRK (G, k)) : Data 28).mem a) :
    ∃ s₁₀, ExecWithin w outTreeBFSPhaseCode s₈ s₁₀ (23 * (G.n + G.m) + 9) ∧
      OTBase G k s₁₀ ∧
      (∀ v : Fin G.n, s₁₀.mem (bfsDepthAddr G.n G.m + v.val) = (bfsFinal G hN).depth v) := by
  set O := kOffAddr 4; set E := kEdgeAddr 4 G.n; set Vb := bfsVisAddr G.n G.m
  set Db := bfsDepthAddr G.n G.m; set Qb := bfsQueueAddr G.n G.m
  have hfitTop : Fits w (bfsOutAddr G.n G.m + G.n + k + 4) := fits_of_fits_wordBoundK hfit (by
    simp only [bfsOutAddr, bfsQueueAddr, bfsDepthAddr, bfsVisAddr, kEdgeAddr]; omega)
  have hcsr := csrAt_initK (G, k)
  set r₀ := firstSource G hN
  have hr0_off : s₈.mem (O + r₀.val) = csrOffset G.adj r₀.val := by
    rw [hlow8 _ (by simp [Vb, bfsVisAddr, kEdgeAddr, O, kOffAddr]; have := r₀.isLt; omega)]
    exact hcsr.1 r₀.val (le_of_lt r₀.isLt)
  obtain ⟨s₉, hs₉_ex, hs₉_base, hs₉_p, hs₉_t, hs₉_j, hs₉_vis, hs₉_dep, hs₉_q, hs₉_low⟩ :
      ∃ s₉, ExecWithin (B := .standard) w
          (ram[ addr ← visB + rAux; *addr ← cOne;
                *stkB ← rAux; pReg ← cZero; finCnt ← cOne;
                addr ← offB + rAux; jReg ← *addr ]) s₈ s₉ 7 ∧
        OTBase G k s₉ ∧ s₉.regs pReg = 0 ∧ s₉.regs finCnt = 1 ∧
        s₉.regs jReg = csrOffset G.adj r₀.val ∧
        (∀ v : Fin G.n, s₉.mem (Vb + v.val) = if (bfsInit G r₀).vis v then 1 else 0) ∧
        (∀ v : Fin G.n, s₉.mem (Db + v.val) = (bfsInit G r₀).depth v) ∧
        (∀ i (hi : i < (bfsInit G r₀).queue.length),
          s₉.mem (Qb + i) = ((bfsInit G r₀).queue[i]).val) ∧
        (∀ a, a < Vb → s₉.mem a = (Data.init (encodeCSRK (G, k)) : Data 28).mem a) := by
    have hr0_lt := r₀.isLt
    have h1 : s₈.regs offB = O := hb8.off; have h2 : s₈.regs visB = Vb := hb8.vis
    have h3 : s₈.regs stkB = Qb := hb8.stk
    wram_exec [hb8.c0, hb8.c1, h1, h2, h3, hr8]
    · refine ⟨by repeat first | exact hb8 | apply OTBase.wr | apply OTBase.st | decide,
        by wram_simp, by wram_simp, ?_, ?_, ?_, ?_, ?_⟩
      · wram_simp; simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by
            simp [Qb, bfsQueueAddr, bfsDepthAddr, bfsVisAddr, kEdgeAddr, O, kOffAddr]; omega),
          Function.update_of_ne (by simp [Vb, bfsVisAddr, kEdgeAddr, O, kOffAddr]; omega), hr0_off]
      · intro v; simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by
          simp [Qb, bfsQueueAddr, bfsDepthAddr]; have := v.isLt; omega)]
        by_cases hvr : v = r₀
        · subst hvr; simp [bfsInit]
        · have hne : Vb + v.val ≠ Vb + r₀.val := fun h => hvr (Fin.ext (by omega))
          rw [Function.update_of_ne hne, hvis8 v.val v.isLt]
          simp [bfsInit, Function.update_of_ne hvr]
      · intro v; simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by simp [Qb, bfsQueueAddr]; have := v.isLt; omega),
          Function.update_of_ne (by simp [Db, bfsDepthAddr]; omega)]
        exact hdep8 v.val v.isLt
      · intro i hi; simp only [bfsInit, List.length_singleton] at hi
        have hi0 : i = 0 := by omega
        subst hi0; simp only [Data.set_mem, Data.write_mem]; simp [bfsInit]
      · intro a ha; simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by simp [Qb, bfsQueueAddr, bfsDepthAddr]; omega),
          Function.update_of_ne (by omega)]
        exact hlow8 a ha
    all_goals exact hfitTop.of_le (by
      simp only [O, Vb, bfsOutAddr, bfsQueueAddr, bfsDepthAddr, bfsVisAddr, kEdgeAddr, kOffAddr]
      omega)
  let I_bfs (st : BFSState G.n) (x : Data 28) : Prop :=
    OTBase G k x ∧ BFSInv G r₀ st ∧
    (∃ t : ℕ, st = (bfsStep G)^[t] (bfsInit G r₀)) ∧
    x.regs pReg = st.head ∧ x.regs finCnt = st.queue.length ∧ x.regs jReg = st.curEdge ∧
    (∀ v : Fin G.n, x.mem (Vb + v.val) = if st.vis v then 1 else 0) ∧
    (∀ v : Fin G.n, x.mem (Db + v.val) = st.depth v) ∧
    (∀ i (hi : i < st.queue.length), x.mem (Qb + i) = (st.queue[i]).val) ∧
    (∀ a, a < Vb → x.mem a = (Data.init (encodeCSRK (G, k)) : Data 28).mem a)
  obtain ⟨stF, s₁₀, hs₁₀_ex, hs₁₀_I, hs₁₀_stop⟩ :=
    ExecWithin.loop_potential_state I_bfs (fun st => 23 * bfsRank G st)
      (cond := .lt pReg finCnt) (body := outTreeBFSBody)
      (fun st x hI hcond => by
        obtain ⟨hb, hinv, ⟨t, ht⟩, hp, htl, hj, hvis, hdep, hq, hlow⟩ := hI
        have hlt : st.head < st.queue.length := by
          rw [Cond.holds_lt, hp, htl] at hcond; exact hcond
        set u := st.queue[st.head] with hu_def
        have hu_lt := u.isLt
        have hqlen_le : st.queue.length ≤ G.n := by
          have hsub : st.queue.toFinset ⊆ Finset.univ := Finset.subset_univ _
          have hc := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup hinv.queue_nodup, Finset.card_univ,
            Fintype.card_fin] at hc
          exact hc
        have hx_u : x.mem (Qb + st.head) = u.val := hq st.head hlt
        have hx_end : x.mem (O + u.val + 1) = csrOffset G.adj (u.val + 1) := by
          rw [hlow _ (by simp [Vb, bfsVisAddr, kEdgeAddr, O, kOffAddr]; omega), Nat.add_assoc]
          exact hcsr.1 (u.val + 1) hu_lt
        have hcur_b : csrOffset G.adj u.val ≤ st.curEdge ∧
            st.curEdge ≤ csrOffset G.adj (u.val + 1) := hinv.cur_bounds hlt
        have hcur_le_m : st.curEdge ≤ G.m :=
          hcur_b.2.trans (csrOffset_mono G.adj hu_lt)
        have hdep_le : ∀ v : Fin G.n, st.vis v = true → st.depth v ≤ G.n := fun v _ =>
          (le_of_lt (hinv.depth_lt v)).trans hqlen_le
        -- Prelude: load `uReg = u.val`, `jEndReg = csrOffset G.adj (u.val + 1)`
        obtain ⟨x₁, hx₁_ex, hb1, hx₁_p, hx₁_t, hx₁_j, hx₁_u, hx₁_je, hx₁_mem⟩ :
            ∃ x₁, ExecWithin (B := .standard) w
                (ram[ addr ← stkB + pReg; uReg ← *addr;
                      addr ← offB + uReg; addr ← addr + cOne; jEndReg ← *addr ]) x x₁ 5 ∧
              OTBase G k x₁ ∧ x₁.regs pReg = st.head ∧
              x₁.regs finCnt = st.queue.length ∧ x₁.regs jReg = st.curEdge ∧
              x₁.regs uReg = u.val ∧ x₁.regs jEndReg = csrOffset G.adj (u.val + 1) ∧
              x₁.mem = x.mem := by
          have h1 : x.regs offB = O := hb.off; have h2 : x.regs stkB = Qb := hb.stk
          wram_exec [hb.c1, h1, h2, hp, hx_u, hx_end]
          · exact ⟨by repeat first | exact hb | apply OTBase.st | decide,
              by wram_simp [hp], by wram_simp [htl], by wram_simp [hj],
              by wram_simp, by wram_simp, rfl⟩
          all_goals exact hfitTop.of_le (by
            simp [O, Qb, bfsOutAddr, bfsQueueAddr, bfsDepthAddr, bfsVisAddr, kOffAddr]; omega)
        have ⟨hinv', hrank'⟩ := bfsStep_preserves G r₀ hinv hlt
        by_cases hcur : st.curEdge < csrOffset G.adj (u.val + 1)
        · have hbr1 : (Cond.lt jReg jEndReg).Holds x₁ := by
            rw [Cond.holds_lt, hx₁_j, hx₁_je]; exact hcur
          set idx := st.curEdge - csrOffset G.adj u.val
          have hoff_succ : csrOffset G.adj (u.val + 1) =
              csrOffset G.adj u.val + (G.adj u).length := by
            simpa [Fin.eta] using csrOffset_succ G.adj hu_lt
          have hidx_lt : idx < (G.adj u).length := by omega
          set v := (G.adj u).getD idx u
          have hv_eq : v = (G.adj u)[idx] := List.getD_eq_getElem (G.adj u) u hidx_lt
          have hv_lt := v.isLt
          have hcur_lt_m : st.curEdge < G.m := lt_of_lt_of_le hcur (csrOffset_mono G.adj hu_lt)
          have hx₁_edge : x₁.mem (E + st.curEdge) = v.val := by
            have heq : E + st.curEdge = E + csrOffset G.adj u.val + idx := by omega
            rw [hx₁_mem, hlow _ (by simp only [Vb, bfsVisAddr, E]; omega), heq, hv_eq]
            exact hcsr.2 u idx hidx_lt
          have hx₁_vis : x₁.mem (Vb + v.val) = if st.vis v then 1 else 0 := by
            rw [hx₁_mem]; exact hvis v
          obtain ⟨x₂, hx₂_ex, hb2, hx₂_p, hx₂_t, hx₂_j, hx₂_u, hx₂_v, hx₂_addr, hx₂_ci, hx₂_mem⟩ :
              ∃ x₂, ExecWithin (B := .standard) w
                  (ram[ addr ← edgeB + jReg; vReg ← *addr; jReg ← jReg + cOne;
                        addr ← visB + vReg; compIdxReg ← *addr ]) x₁ x₂ 5 ∧
                OTBase G k x₂ ∧ x₂.regs pReg = st.head ∧
                x₂.regs finCnt = st.queue.length ∧ x₂.regs jReg = st.curEdge + 1 ∧
                x₂.regs uReg = u.val ∧ x₂.regs vReg = v.val ∧ x₂.regs addr = Vb + v.val ∧
                x₂.regs compIdxReg = (if st.vis v then 1 else 0) ∧ x₂.mem = x.mem := by
            have h1 : x₁.regs edgeB = E := hb1.edge; have h2 : x₁.regs visB = Vb := hb1.vis
            wram_exec [hb1.c1, h1, h2, hx₁_j, hx₁_edge, hx₁_vis]
            · exact ⟨by repeat first | exact hb1 | apply OTBase.st | decide,
                by wram_simp [hx₁_p], by wram_simp [hx₁_t], by wram_simp,
                by wram_simp [hx₁_u], by wram_simp, by wram_simp, by wram_simp, hx₁_mem⟩
            all_goals exact hfitTop.of_le (by
              simp [E, Vb, bfsOutAddr, bfsQueueAddr, bfsDepthAddr, bfsVisAddr]; omega)
          by_cases hvv : st.vis v = false
          · have hbr2 : (Cond.eq compIdxReg cZero).Holds x₂ := by
              rw [Cond.holds_eq, hx₂_ci, hb2.c0, hvv]; rfl
            have hx₂_du : x₂.mem (Db + u.val) = st.depth u := by rw [hx₂_mem]; exact hdep u
            have hdu_lt : st.depth u ≤ G.n :=
              hdep_le u ((hinv.vis_iff u).mpr (List.getElem_mem hlt))
            have hqlen_lt : st.queue.length < G.n := by
              have hv_not : v ∉ st.queue := fun h => by
                have := (hinv.vis_iff v).mpr h; rw [hvv] at this; exact Bool.false_ne_true this
              have hss : st.queue.toFinset ⊂ Finset.univ := by
                rw [Finset.ssubset_iff_subset_ne]
                exact ⟨Finset.subset_univ _,
                  fun h => hv_not (List.mem_toFinset.mp (h ▸ Finset.mem_univ v))⟩
              have hc := Finset.card_lt_card hss
              rw [List.toFinset_card_of_nodup hinv.queue_nodup, Finset.card_univ,
                Fintype.card_fin] at hc
              exact hc
            obtain ⟨y, hy_b, hy_base, hy_p, hy_t, hy_j, hy_vis, hy_dep, hy_q, hy_low⟩ :
                ∃ y, ExecWithin (B := .standard) w
                    (ram[ *addr ← cOne;
                          addr ← ordB + uReg; oldFinReg ← *addr; oldFinReg ← oldFinReg + cOne;
                          addr ← ordB + vReg; *addr ← oldFinReg;
                          addr ← stkB + finCnt; *addr ← vReg;
                          finCnt ← finCnt + cOne ]) x₂ y 9 ∧
                  OTBase G k y ∧ y.regs pReg = st.head ∧
                  y.regs finCnt = st.queue.length + 1 ∧ y.regs jReg = st.curEdge + 1 ∧
                  (∀ w' : Fin G.n, y.mem (Vb + w'.val) =
                    if Function.update st.vis v true w' then 1 else 0) ∧
                  (∀ w' : Fin G.n, y.mem (Db + w'.val) =
                    Function.update st.depth v (st.depth u + 1) w') ∧
                  (∀ i (hi : i < (st.queue ++ [v]).length), y.mem (Qb + i) =
                    ((st.queue ++ [v])[i]).val) ∧
                  (∀ a, a < Vb → y.mem a = (Data.init (encodeCSRK (G, k)) : Data 28).mem a) := by
              have hmem_du : Function.update x₂.mem (Vb + v.val) 1 (Db + u.val) = st.depth u := by
                rw [Function.update_of_ne (by simp [Db, bfsDepthAddr]; omega), hx₂_du]
              have h1 : x₂.regs ordB = Db := hb2.ord; have h2 : x₂.regs stkB = Qb := hb2.stk
              wram_exec [hb2.c1, h1, h2, hx₂_t, hx₂_u, hx₂_v, hx₂_addr, hmem_du]
              · refine ⟨by repeat first | exact hb2 | apply OTBase.wr | apply OTBase.st | decide,
                  by wram_simp [hx₂_p], by wram_simp, by wram_simp [hx₂_j], ?_, ?_, ?_, ?_⟩
                · intro w'; simp only [Data.set_mem, Data.write_mem]
                  rw [Function.update_of_ne (by
                      simp [Qb, bfsQueueAddr, bfsDepthAddr]; have := w'.isLt; omega),
                    Function.update_of_ne (by simp [Db, bfsDepthAddr]; have := w'.isLt; omega)]
                  by_cases hww : w' = v
                  · subst hww; simp
                  · have hne : Vb + w'.val ≠ Vb + v.val := fun h => hww (Fin.ext (by omega))
                    rw [Function.update_of_ne hne, Function.update_of_ne hww, hx₂_mem]
                    exact hvis w'
                · intro w'; simp only [Data.set_mem, Data.write_mem]
                  rw [Function.update_of_ne (by simp [Qb, bfsQueueAddr]; have := w'.isLt; omega)]
                  by_cases hww : w' = v
                  · subst hww; simp [hmem_du]
                  · have hne : Db + w'.val ≠ Db + v.val := fun h => hww (Fin.ext (by omega))
                    rw [Function.update_of_ne hne,
                      Function.update_of_ne (by simp [Db, bfsDepthAddr]; omega),
                      Function.update_of_ne hww, hx₂_mem]
                    exact hdep w'
                · intro i hi; simp only [Data.set_mem, Data.write_mem]
                  simp only [List.length_append, List.length_singleton] at hi
                  by_cases hil : i = st.queue.length
                  · subst hil; rw [Function.update_self, List.getElem_append_right le_rfl]; simp
                  · rw [Function.update_of_ne (by omega),
                      Function.update_of_ne (by simp [Qb, bfsQueueAddr]; omega),
                      Function.update_of_ne (by simp [Qb, bfsQueueAddr, bfsDepthAddr]; omega),
                      List.getElem_append_left (by omega), hx₂_mem]
                    exact hq i (by omega)
                · intro a ha; simp only [Data.set_mem, Data.write_mem]
                  rw [Function.update_of_ne (by simp [Qb, bfsQueueAddr, bfsDepthAddr]; omega),
                    Function.update_of_ne (by simp [Db, bfsDepthAddr]; omega),
                    Function.update_of_ne (by omega), hx₂_mem]
                  exact hlow a ha
              all_goals exact hfitTop.of_le (by
                try (simp only [Data.write_mem]; rw [hmem_du])
                simp only [Db, Qb, bfsOutAddr, bfsQueueAddr, bfsDepthAddr, bfsVisAddr]; omega)
            have hstep_eq : bfsStep G st =
                { queue := st.queue ++ [v]
                  head := st.head
                  curEdge := st.curEdge + 1
                  vis := Function.update st.vis v true
                  depth := Function.update st.depth v (st.depth u + 1) } := by
              simp only [bfsStep, hlt, ↓reduceDIte, ← hu_def, hcur]
              change (if !st.vis v then _ else _) = _
              simp only [hvv, Bool.not_false, ↓reduceIte]
              rfl
            refine ⟨bfsStep G st, y, 21,
              (hx₁_ex.seq ((hx₂_ex.seq (hy_b.branch_pos hbr2)).branch_pos hbr1)).mono (by omega),
              ?_, by omega⟩
            refine ⟨hy_base, hinv', ⟨t + 1, by rw [Function.iterate_succ_apply', ht]⟩, ?_, ?_, ?_,
              ?_, ?_, ?_, hy_low⟩ <;> simp only [hstep_eq]
            · exact hy_p
            · simpa using hy_t
            · exact hy_j
            · exact hy_vis
            · exact hy_dep
            · exact hy_q
          · have hvv_t : st.vis v = true := Bool.eq_true_of_not_eq_false hvv
            have hbr2 : ¬ (Cond.eq compIdxReg cZero).Holds x₂ := by
              rw [Cond.holds_eq, hx₂_ci, hb2.c0, hvv_t]; simp
            let y := x₂.set vReg (x₂.regs vReg)
            have hy_b : ExecWithin (B := .standard) w (ram[ vReg ← vReg ]) x₂ y 1 := by wram_exec
            have hstep_eq : bfsStep G st = { st with curEdge := st.curEdge + 1 } := by
              simp only [bfsStep, hlt, ↓reduceDIte, ← hu_def, hcur]
              change (if !st.vis v then _ else _) = _
              simp only [hvv_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            refine ⟨bfsStep G st, y, 21,
              (hx₁_ex.seq ((hx₂_ex.seq (hy_b.branch_neg hbr2)).branch_pos hbr1)).mono (by omega),
              ?_, by omega⟩
            have hym : y.mem = x.mem := hx₂_mem
            refine ⟨hb2.st, hinv', ⟨t + 1, by rw [Function.iterate_succ_apply', ht]⟩,
              by simp only [hstep_eq]; wram_simp [y, hx₂_p],
              by simp only [hstep_eq]; wram_simp [y, hx₂_t],
              by simp only [hstep_eq]; wram_simp [y, hx₂_j],
              fun w' => by simp only [hstep_eq]; rw [hym]; exact hvis w',
              fun w' => by simp only [hstep_eq]; rw [hym]; exact hdep w',
              fun i hi => by simp only [hstep_eq] at hi ⊢; rw [hym]; exact hq i hi,
              fun a ha => by rw [hym]; exact hlow a ha⟩
        · -- Branch 2: pop `u` (`pReg += 1`)
          have hbr1 : ¬ (Cond.lt jReg jEndReg).Holds x₁ := by
            rw [Cond.holds_lt, hx₁_j, hx₁_je]; exact hcur
          obtain ⟨x₂, hx₂_ex, hb2, hx₂_p, hx₂_t, hx₂_mem⟩ :
              ∃ x₂, ExecWithin (B := .standard) w (ram[ pReg ← pReg + cOne ]) x₁ x₂ 1 ∧
                OTBase G k x₂ ∧ x₂.regs pReg = st.head + 1 ∧
                x₂.regs finCnt = st.queue.length ∧ x₂.mem = x.mem := by
            wram_exec [hb1.c1, hx₁_p]
            exact ⟨by repeat first | exact hb1 | apply OTBase.st | decide,
              by wram_simp, by wram_simp [hx₁_t], hx₁_mem⟩
          have hstep_eq : bfsStep G st =
              { st with
                head := st.head + 1
                curEdge := if hlt' : st.head + 1 < st.queue.length then
                  csrOffset G.adj (st.queue[st.head + 1]).val else 0 } := by
            simp only [bfsStep, hlt, ↓reduceDIte, ← hu_def, hcur]
          by_cases hlt' : st.head + 1 < st.queue.length
          · have hbr2 : (Cond.lt pReg finCnt).Holds x₂ := by
              rw [Cond.holds_lt, hx₂_p, hx₂_t]; exact hlt'
            set u' := st.queue[st.head + 1]
            have hx₂_u' : x₂.mem (Qb + (st.head + 1)) = u'.val := by
              rw [hx₂_mem]; exact hq (st.head + 1) hlt'
            have hx₂_off : x₂.mem (O + u'.val) = csrOffset G.adj u'.val := by
              rw [hx₂_mem, hlow _ (by
                simp [Vb, bfsVisAddr, kEdgeAddr, O, kOffAddr]; have := u'.isLt; omega)]
              exact hcsr.1 u'.val (le_of_lt u'.isLt)
            obtain ⟨y, hy_b, hy_base, hy_p, hy_t, hy_j, hy_mem⟩ :
                ∃ y, ExecWithin (B := .standard) w
                    (ram[ addr ← stkB + pReg; uReg ← *addr; addr ← offB + uReg; jReg ← *addr ])
                    x₂ y 4 ∧
                  OTBase G k y ∧ y.regs pReg = st.head + 1 ∧
                  y.regs finCnt = st.queue.length ∧ y.regs jReg = csrOffset G.adj u'.val ∧
                  y.mem = x.mem := by
              have h1 : x₂.regs offB = O := hb2.off; have h2 : x₂.regs stkB = Qb := hb2.stk
              wram_exec [h1, h2, hx₂_p, hx₂_u', hx₂_off]
              · exact ⟨by repeat first | exact hb2 | apply OTBase.st | decide,
                  by wram_simp [hx₂_p], by wram_simp [hx₂_t], by wram_simp, hx₂_mem⟩
              all_goals exact hfitTop.of_le (by
                have := u'.isLt
                simp [O, Qb, bfsOutAddr, bfsQueueAddr, bfsDepthAddr, bfsVisAddr, kOffAddr]; omega)
            refine ⟨bfsStep G st, y, 21,
              (hx₁_ex.seq ((hx₂_ex.seq (hy_b.branch_pos hbr2)).branch_neg hbr1)).mono (by omega),
              ?_, by omega⟩
            refine ⟨hy_base, hinv', ⟨t + 1, by rw [Function.iterate_succ_apply', ht]⟩,
              by simp only [hstep_eq]; exact hy_p,
              by simp only [hstep_eq]; exact hy_t,
              by simp only [hstep_eq, hlt', ↓reduceDIte]; exact hy_j,
              fun w' => by simp only [hstep_eq]; rw [hy_mem]; exact hvis w',
              fun w' => by simp only [hstep_eq]; rw [hy_mem]; exact hdep w',
              fun i hi => by simp only [hstep_eq] at hi ⊢; rw [hy_mem]; exact hq i hi,
              fun a ha => by rw [hy_mem]; exact hlow a ha⟩
          · have hbr2 : ¬ (Cond.lt pReg finCnt).Holds x₂ := by
              rw [Cond.holds_lt, hx₂_p, hx₂_t]; exact hlt'
            let y := x₂.set jReg 0
            have hy_b : ExecWithin (B := .standard) w (ram[ jReg ← cZero ]) x₂ y 1 := by
              wram_exec [hb2.c0]
            refine ⟨bfsStep G st, y, 21,
              (hx₁_ex.seq ((hx₂_ex.seq (hy_b.branch_neg hbr2)).branch_neg hbr1)).mono (by omega),
              ?_, by omega⟩
            have hym : y.mem = x.mem := hx₂_mem
            refine ⟨hb2.st, hinv', ⟨t + 1, by rw [Function.iterate_succ_apply', ht]⟩,
              by simp only [hstep_eq]; wram_simp [y, hx₂_p],
              by simp only [hstep_eq]; wram_simp [y, hx₂_t],
              by simp only [hstep_eq, hlt', ↓reduceDIte]; wram_simp [y],
              fun w' => by simp only [hstep_eq]; rw [hym]; exact hvis w',
              fun w' => by simp only [hstep_eq]; rw [hym]; exact hdep w',
              fun i hi => by simp only [hstep_eq] at hi ⊢; rw [hym]; exact hq i hi,
              fun a ha => by rw [hym]; exact hlow a ha⟩)
      (s := bfsInit G r₀) (x := s₉)
      ⟨hs₉_base, bfsInit_inv G r₀, ⟨0, rfl⟩, hs₉_p, hs₉_t, hs₉_j, hs₉_vis, hs₉_dep, hs₉_q, hs₉_low⟩
  have hstF_eq : stF = bfsFinal G hN := by
    obtain ⟨t, ht⟩ := hs₁₀_I.2.2.1
    have hstop : stF.head = stF.queue.length := by
      have h1 := hs₁₀_I.2.1.head_le
      rw [Cond.holds_lt, hs₁₀_I.2.2.2.1, hs₁₀_I.2.2.2.2.1] at hs₁₀_stop
      omega
    have hfixed : ∀ d, (bfsStep G)^[d] stF = stF := by
      intro d; induction d with
      | zero => rfl
      | succ d ih => rw [Function.iterate_succ_apply', ih]; simp [bfsStep, hstop]
    have hfixed_fin : ∀ d, (bfsStep G)^[d] (bfsFinal G hN) = bfsFinal G hN := by
      intro d; induction d with
      | zero => rfl
      | succ d ih =>
        rw [Function.iterate_succ_apply', ih]
        have htf : (bfsFinal G hN).head = (bfsFinal G hN).queue.length := bfs_terminates G r₀
        simp [bfsStep, htf]
    by_cases hle : t ≤ G.n + G.m
    · have h1 := hfixed (G.n + G.m - t)
      rw [ht, ← Function.iterate_add_apply, show G.n + G.m - t + t = G.n + G.m by omega] at h1
      exact ht.trans (by unfold bfsFinal; exact h1.symm)
    · have h1 := hfixed_fin (t - (G.n + G.m))
      unfold bfsFinal at h1
      rw [← Function.iterate_add_apply, show t - (G.n + G.m) + (G.n + G.m) = t by omega,
        ← ht] at h1
      exact h1
  have hrank0 : bfsRank G (bfsInit G r₀) ≤ G.n + G.m := by
    simp [bfsRank, bfsInit, csr_m_eq_sum_length]
  refine ⟨s₁₀, (hs₉_ex.seq hs₁₀_ex).mono (by omega), hs₁₀_I.1, ?_⟩
  intro v; rw [← hstF_eq]; exact hs₁₀_I.2.2.2.2.2.2.2.1 v

private theorem outTreeFormatPhase_spec (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k w : ℕ)
    (hN : 0 < G.n) (hfit : Fits w (wordBoundK (G, k))) {s₁₀ : Data 28}
    (hb10 : OTBase G k s₁₀)
    (hdep10 : ∀ v : Fin G.n,
      s₁₀.mem (bfsDepthAddr G.n G.m + v.val) = (bfsFinal G hN).depth v) :
    ∃ y, ExecWithin w outTreeFormatPhaseCode s₁₀ y (10 * G.n + 4) ∧
      outputList y.mem (y.regs outReg) = outTreeBFSWords (G, k) ∧
      Fits w (y.regs outReg + (outTreeBFSWords (G, k)).length) := by
  set Db := bfsDepthAddr G.n G.m; set Pb := bfsOutAddr G.n G.m
  have hfitTop : Fits w (Pb + G.n + k + 4) := fits_of_fits_wordBoundK hfit (by
    simp only [Pb, bfsOutAddr, bfsQueueAddr, bfsDepthAddr, bfsVisAddr, kEdgeAddr]; omega)
  obtain ⟨s₁₁, hs₁₁_ex, hb11, hs₁₁_i, hs₁₁_mp, hs₁₁_dep⟩ :
      ∃ s₁₁, ExecWithin (B := .standard) w (ram[ *outReg ← nVerts; iReg ← cZero ]) s₁₀ s₁₁ 2 ∧
        OTBase G k s₁₁ ∧ s₁₁.regs iReg = 0 ∧ s₁₁.mem Pb = G.n ∧
        (∀ v : Fin G.n, s₁₁.mem (Db + v.val) = (bfsFinal G hN).depth v) := by
    have h1 : s₁₀.regs outReg = Pb := hb10.out
    wram_exec [hb10.c0, hb10.nv, h1]
    refine ⟨by repeat first | exact hb10 | apply OTBase.wr | apply OTBase.st | decide, by wram_simp,
      by simp [Data.set_mem, Data.write_mem], fun v => by
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by
          simp only [Pb, Db, bfsOutAddr, bfsQueueAddr]; have := v.isLt; omega)]
        exact hdep10 v⟩
  let P6 (j : ℕ) (x : Data 28) : Prop :=
    OTBase G k x ∧ x.mem Pb = G.n ∧
    (∀ v : Fin G.n, x.mem (Db + v.val) = (bfsFinal G hN).depth v) ∧
    (∀ i (hi : i < j) (hin : i < G.n),
      x.mem (Pb + 1 + i) =
        if (bfsFinal G hN).depth ⟨i, hin⟩ < k then (bfsFinal G hN).depth ⟨i, hin⟩ + 1 else 0)
  obtain ⟨y, hy_ex, hy_P, -⟩ := ExecWithin.loop_count (w := w) (body := outTreeFormatBody)
    (T := 8) (index := iReg) (limit := nVerts) P6 (fun z hz => hz.1.nv)
    (fun z hz hlt => by
      obtain ⟨hb, hmp, hdep, hout⟩ := hz
      let v₀ : Fin G.n := ⟨z.regs iReg, hlt⟩
      have hdv : z.mem (Db + z.regs iReg) = (bfsFinal G hN).depth v₀ := hdep v₀
      obtain ⟨z₁, hz₁_ex, hb1, hz₁_i, hz₁_v, hz₁_a, hz₁_mem⟩ :
          ∃ z₁, ExecWithin (B := .standard) w
              (ram[ addr ← ordB + iReg; vReg ← *addr;
                    addr ← outReg + cOne; addr ← addr + iReg ]) z z₁ 4 ∧
            OTBase G k z₁ ∧ z₁.regs iReg = z.regs iReg ∧
            z₁.regs vReg = (bfsFinal G hN).depth v₀ ∧ z₁.regs addr = Pb + 1 + z.regs iReg ∧
            z₁.mem = z.mem := by
        have h1 : z.regs ordB = Db := hb.ord; have h2 : z.regs outReg = Pb := hb.out
        wram_exec [hb.c1, h1, h2, hdv]
        · exact ⟨by repeat first | exact hb | apply OTBase.st | decide,
            by wram_simp, by wram_simp, by wram_simp, rfl⟩
        exact hfitTop.of_le (by simp [Pb, bfsOutAddr, bfsQueueAddr]; omega)
      by_cases hlt_k : (bfsFinal G hN).depth v₀ < k
      · have hcond : (Cond.lt vReg rK).Holds z₁ := by
          rw [Cond.holds_lt, hz₁_v, hb1.rk]; exact hlt_k
        obtain ⟨z₂, hz₂_ex, hb2, hz₂_i, hz₂_mem⟩ :
            ∃ z₂, ExecWithin (B := .standard) w (ram[ vReg ← vReg + cOne; *addr ← vReg ]) z₁ z₂ 2 ∧
              OTBase G k z₂ ∧ z₂.regs iReg = z.regs iReg ∧
              z₂.mem = Function.update z.mem (Pb + 1 + z.regs iReg)
                ((bfsFinal G hN).depth v₀ + 1) := by
          wram_exec [hb1.c1, hz₁_v, hz₁_a]
          exact ⟨by repeat first | exact hb1 | apply OTBase.wr | apply OTBase.st | decide,
            by wram_simp [hz₁_i], by simp [Data.set_mem, Data.write_mem, hz₁_mem]⟩
        let z₃ := z₂.set iReg (z.regs iReg + 1)
        have hz₃_ex : ExecWithin (B := .standard) w (ram[ iReg ← iReg + cOne ]) z₂ z₃ 1 := by
          wram_exec [hb2.c1, hz₂_i]
        refine ⟨z₃, ((hz₁_ex.seq (hz₂_ex.branch_pos hcond)).seq hz₃_ex).mono (by omega),
          ⟨hb2.st, ?_, ?_, ?_⟩, by wram_simp [z₃]⟩
        · simp only [z₃, Data.set_mem, hz₂_mem]; rw [Function.update_of_ne (by omega), hmp]
        · intro v; simp only [z₃, Data.set_mem, hz₂_mem]
          rw [Function.update_of_ne (by
            simp only [Pb, Db, bfsOutAddr, bfsQueueAddr]; have := v.isLt; omega)]
          exact hdep v
        · intro i hi hin; simp only [z₃, Data.set_mem, hz₂_mem]
          by_cases hij : i = z.regs iReg
          · subst hij; rw [Function.update_self]; simp [v₀, hlt_k]
          · rw [Function.update_of_ne (by omega)]; exact hout i (by omega) hin
      · have hcond : ¬ (Cond.lt vReg rK).Holds z₁ := by
          rw [Cond.holds_lt, hz₁_v, hb1.rk]; exact hlt_k
        obtain ⟨z₂, hz₂_ex, hb2, hz₂_i, hz₂_mem⟩ :
            ∃ z₂, ExecWithin (B := .standard) w (ram[ *addr ← cZero ]) z₁ z₂ 1 ∧
              OTBase G k z₂ ∧ z₂.regs iReg = z.regs iReg ∧
              z₂.mem = Function.update z.mem (Pb + 1 + z.regs iReg) 0 := by
          wram_exec [hb1.c0, hz₁_a]
          exact ⟨hb1.wr,
            by wram_simp [hz₁_i], by simp [Data.write_mem, hz₁_mem]⟩
        let z₃ := z₂.set iReg (z.regs iReg + 1)
        have hz₃_ex : ExecWithin (B := .standard) w (ram[ iReg ← iReg + cOne ]) z₂ z₃ 1 := by
          wram_exec [hb2.c1, hz₂_i]
        refine ⟨z₃, ((hz₁_ex.seq (hz₂_ex.branch_neg hcond)).seq hz₃_ex).mono (by omega),
          ⟨hb2.st, ?_, ?_, ?_⟩, by wram_simp [z₃]⟩
        · simp only [z₃, Data.set_mem, hz₂_mem]; rw [Function.update_of_ne (by omega), hmp]
        · intro v; simp only [z₃, Data.set_mem, hz₂_mem]
          rw [Function.update_of_ne (by
            simp only [Pb, Db, bfsOutAddr, bfsQueueAddr]; have := v.isLt; omega)]
          exact hdep v
        · intro i hi hin; simp only [z₃, Data.set_mem, hz₂_mem]
          by_cases hij : i = z.regs iReg
          · subst hij; rw [Function.update_self]; simp [v₀, hlt_k]
          · rw [Function.update_of_ne (by omega)]; exact hout i (by omega) hin)
    (x := s₁₁) (by omega)
    ⟨hb11, hs₁₁_mp, hs₁₁_dep, fun _ hi _ => by omega⟩
  have hchain := hs₁₁_ex.seq hy_ex
  rw [hs₁₁_i] at hchain
  have hlen : (outTreeBFSWords (G, k)).length = G.n := by simp [outTreeBFSWords, hN]
  refine ⟨y, hchain.mono (by omega), ?_, ?_⟩
  · rw [hy_P.1.out, outputList_eq_iff]
    refine ⟨by rw [hy_P.2.1, hlen], fun i => ?_⟩
    have hin : i.val < G.n := by simpa [hlen] using i.isLt
    change y.mem (Pb + 1 + i.val) = (outTreeBFSWords (G, k))[i.val]
    rw [hy_P.2.2.2 i.val hin hin]
    simp [outTreeBFSWords, hN]
  · rw [hy_P.1.out, hlen]
    exact hfitTop.of_le (by omega)

/-- Correctness and linear-time bound (`≤ 64 * (G.n + G.m + 1) - 1` instructions) for
`outTreeBFSCode`. -/
theorem outTreeBFSCode_spec (p : Cslib.Algorithms.WordRAM.DFS.Graph × ℕ) {w : ℕ}
    (hfit : Fits w (wordBoundK p)) :
    ∃ y, ExecWithin w outTreeBFSCode (Data.init (encodeCSRK p)) y
        (64 * (p.1.n + p.1.m + 1) - 1) ∧
      outputList y.mem (y.regs outReg) = outTreeBFSWords p ∧
      Fits w (y.regs outReg + (outTreeBFSWords p).length) := by
  rcases p with ⟨G, k⟩
  have hm1 : (Data.init (encodeCSRK (G, k)) : Data 28).mem 1 = k := rfl
  have hm2 : (Data.init (encodeCSRK (G, k)) : Data 28).mem 2 = G.n := rfl
  have hm3 : (Data.init (encodeCSRK (G, k)) : Data 28).mem 3 = G.m := rfl
  have hfitTop : Fits w (bfsOutAddr G.n G.m + G.n + k + 4) := fits_of_fits_wordBoundK hfit (by
    simp only [bfsOutAddr, bfsQueueAddr, bfsDepthAddr, bfsVisAddr, kEdgeAddr]; omega)
  obtain ⟨s₀, hs₀_ex, hb0, hs₀_mem⟩ :
      ∃ s₀, ExecWithin w outTreeSetup (Data.init (encodeCSRK (G, k))) s₀ 15 ∧
        OTBase G k s₀ ∧
        s₀.mem = (Data.init (encodeCSRK (G, k)) : Data 28).mem := by
    unfold outTreeSetup
    wram_exec [Data.init_regs, hm1, hm2, hm3]
    · refine ⟨⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp; rfl, by wram_simp; simp [kEdgeAddr],
        by wram_simp; simp [bfsVisAddr, kEdgeAddr],
        by wram_simp; simp [bfsDepthAddr, bfsVisAddr, kEdgeAddr],
        by wram_simp; simp [bfsQueueAddr, bfsDepthAddr, bfsVisAddr, kEdgeAddr],
        by wram_simp; simp [bfsOutAddr, bfsQueueAddr, bfsDepthAddr, bfsVisAddr, kEdgeAddr]⟩, rfl⟩
    all_goals exact hfitTop.of_le (by
      simp only [bfsOutAddr, bfsQueueAddr, bfsDepthAddr, bfsVisAddr, kEdgeAddr]; omega)
  by_cases hn0 : G.n = 0
  · have hcond : (Cond.eq nVerts cZero).Holds s₀ := by
      rw [Cond.holds_eq, hb0.nv, hb0.c0, hn0]
    let y := s₀.write (bfsOutAddr G.n G.m) 0
    have hy_ex : ExecWithin (B := .standard) w (ram[ *outReg ← cZero ]) s₀ y 1 := by
      wram_exec [hb0.out, hb0.c0]
    refine ⟨y, (hs₀_ex.seq (hy_ex.branch_pos hcond)).mono (by omega), ?_, ?_⟩
    · have hout : outTreeBFSWords (G, k) = [] := by simp [outTreeBFSWords, hn0]
      rw [hout, show y.regs outReg = bfsOutAddr G.n G.m from hb0.out, outputList_eq_iff]
      exact ⟨Data.write_mem_self _ _ _, Block.holdsList_nil _ _⟩
    · simp only [outTreeBFSWords, hn0, lt_self_iff_false, ↓reduceDIte, List.length_nil,
        Nat.add_zero, show y.regs outReg = bfsOutAddr G.n G.m from hb0.out]
      rw [← hn0]; exact hfitTop.of_le (by omega)
  have hN : 0 < G.n := Nat.pos_of_ne_zero hn0
  have hncond : ¬ (Cond.eq nVerts cZero).Holds s₀ := by
    rw [Cond.holds_eq, hb0.nv, hb0.c0]; exact hn0
  obtain ⟨s₈, hs₈_ex, hb8, hr8, hvis8, hdep8, hlow8⟩ :=
    outTreePhases1To4_spec G k w hN hfit hb0 hs₀_mem
  obtain ⟨s₁₀, hs₁₀_ex, hb10, hdep10⟩ :=
    outTreeBFSPhase_spec G k w hN hfit hb8 hr8 hvis8 hdep8 hlow8
  obtain ⟨y, hy_ex, hy_out, hy_fit⟩ :=
    outTreeFormatPhase_spec G k w hN hfit hb10 hdep10
  exact ⟨y, (hs₀_ex.seq ((hs₈_ex.seq (hs₁₀_ex.seq hy_ex)).branch_neg hncond)).mono (by
    dsimp only; omega),
    hy_out, hy_fit⟩

/-- **Observation `th:same-tree-const-MINSUM` (linear-time Word RAM)**: `outTreeBFSProgram`
computes `outTreeBFSWords (G, k)` in `64 * (G.n + G.m + 1)` instructions (`O(|V| + |A|)`, hence
`≤ 128 * (G.n + 1) = O(|V|)` on any out-tree by `isPolytree_csr_m_eq_pred`). -/
theorem computesListInTime_outTreeBFSProgram :
    outTreeBFSProgram.ComputesListInTime (fun _ p => encodeCSRK p)
      (fun p _ => 64 * (p.1.n + p.1.m + 1)) (fun p w => Fits w (wordBoundK p)) outTreeBFSWords := by
  intro p w hfit _
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, hylist, hyfit⟩ := outTreeBFSCode_spec p hfit
  exact ⟨steps + 1, hylist ▸ hexec.executesList outReg (by rwa [hylist]), by dsimp only; omega⟩

/-- On any simple CSR out-tree `(G, k)`, `outTreeBFSProgram` executes in `≤ 128 * (G.n + 1)`
Word-RAM instructions (`O(|V|)`). -/
theorem executesList_outTreeBFSProgram_linear (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (hnodup : ∀ u : Fin G.n, (G.adj u).Nodup) {r : Fin G.n}
    (hT : IsOutTree (csrDigraph G) r) (k w : ℕ) (hfit : Fits w (wordBoundK (G, k))) :
    ∃ steps, ExecutesList w outTreeBFSProgram (.init (encodeCSRK (G, k)))
        (outTreeBFSWords (G, k)) steps ∧
      steps ≤ 128 * (G.n + 1) := by
  obtain ⟨steps, hex, hle⟩ := computesListInTime_outTreeBFSProgram (G, k) w hfit
    (inputFits_encodeCSRK (G, k) hfit)
  have hm := isPolytree_csr_m_eq_pred G hnodup (isOutTree_iff.mp hT).1
  exact ⟨steps, hex, by dsimp only at hle; omega⟩

end

end Papers.arxiv_2402_00921
