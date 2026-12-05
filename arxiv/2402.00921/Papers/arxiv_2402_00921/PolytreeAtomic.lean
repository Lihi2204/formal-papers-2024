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
public import Papers.arxiv_2402_00921.Defs
public import Papers.arxiv_2402_00921.Preliminaries
public import Papers.arxiv_2402_00921.OutTree
public import Papers.arxiv_2402_00921.Polytree
public import Papers.arxiv_2402_00921.LinearTime
public import CslibFrontier.Algorithms.Lean.DFS.SCC
public import CslibFrontier.Algorithms.WordRAM.DFS.CSR
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD

/-!
# Atomic Deque Model and Refinement for Algorithm 1 (Claim 8 / Theorem 13)

Formalizes the CSR-based atomic 3-branch deque refinement of Algorithm 1 (`MINSUM oriented trees`,
Section 4, Claim `lem:linear-time` of `arXiv:2402.00921`), proves unconditional termination in at
most `G.n + 2 * G.m` atomic steps on any CSR graph `G`, and establishes exact big-step simulation
against `polytreeIter` on every duplicate-free DAG (hence every polytree).

## Main definitions

* `Papers.arxiv_2402_00921.csrAdjLists`: duplicate-free `AdjLists (csrDigraph G)` built from
  forward CSR adjacency lists and `Cslib.Algorithms.Lean.DFS.transposeAdj`.
* `Papers.arxiv_2402_00921.AtomicPTState`, `atomicPTInit`, `atomicPTStep`, `atomicPTFinal`,
  `polytreeWords`: atomic 3-branch deque implementation of Algorithm 1 matching the Word-RAM
  execution in `PolytreeLinearTime`.

## Main results

* `Papers.arxiv_2402_00921.atomicPT_terminates`: `atomicPTStep` terminates within
  `G.n + 2 * G.m` steps on every CSR graph `G`.
* `Papers.arxiv_2402_00921.polytreeWords_decode_isOptimal`: on every duplicate-free CSR
  polytree, decoding `polytreeWords (G, k)` produces `polytreeAllocation`, which is good and
  optimal (**Theorem `thm:forests`**).

## References

* N. Chiarelli, C. Dallard, A. Darmann, S. Lendl, M. Milanič, P. Muršič, U. Pferschy,
  *Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total
  Dissatisfaction*, arXiv:2402.00921, Section 4.
-/

namespace Papers.arxiv_2402_00921

open Cslib.Algorithms.WordRAM.DFS Cslib.Algorithms.Lean.DFS

public section

/-! ### Duplicate-free CSR transpose adjacency lists -/

private theorem foldl_transpose_nodup {V : Type*} [DecidableEq V] (u : V) :
    ∀ (l : List V) (rev : V → List V),
      l.Nodup → (∀ w, (rev w).Nodup) → (∀ w ∈ l, u ∉ rev w) →
      (∀ w, ((l.foldl (fun r v => Function.update r v (u :: r v)) rev) w).Nodup) ∧
      (∀ w x, x ∈ (l.foldl (fun r v => Function.update r v (u :: r v)) rev) w →
        x ∈ rev w ∨ x = u)
  | [], rev, _, hnd, _ => ⟨hnd, fun _ _ hx => Or.inl hx⟩
  | v :: l, rev, hl, hnd, hu => by
    rw [List.nodup_cons] at hl
    have hnd1 : ∀ w, (Function.update rev v (u :: rev v) w).Nodup := by
      intro w
      by_cases hwv : w = v
      · subst hwv; rw [Function.update_self]
        exact List.nodup_cons.mpr ⟨hu w List.mem_cons_self, hnd w⟩
      · rw [Function.update_of_ne hwv]; exact hnd w
    have hu1 : ∀ w ∈ l, u ∉ Function.update rev v (u :: rev v) w := by
      intro w hw
      have hne : w ≠ v := fun h => hl.1 (h ▸ hw)
      rw [Function.update_of_ne hne]; exact hu w (List.mem_cons_of_mem v hw)
    have ih := foldl_transpose_nodup u l (Function.update rev v (u :: rev v)) hl.2 hnd1 hu1
    refine ⟨ih.1, fun w x hx => ?_⟩
    rcases ih.2 w x hx with h | rfl
    · by_cases hwv : w = v
      · subst hwv; rw [Function.update_self, List.mem_cons] at h
        rcases h with rfl | h'
        · exact Or.inr rfl
        · exact Or.inl h'
      · rw [Function.update_of_ne hwv] at h; exact Or.inl h
    · exact Or.inr rfl

private theorem foldl_vs_transpose_nodup {V : Type*} [DecidableEq V] (adj : V → List V)
    (hadj : ∀ u, (adj u).Nodup) :
    ∀ (vs : List V) (rev : V → List V),
      vs.Nodup → (∀ w, (rev w).Nodup) → (∀ w x, x ∈ rev w → x ∉ vs) →
      ∀ w, ((vs.foldl (fun r u =>
        (adj u).foldl (fun r v => Function.update r v (u :: r v)) r) rev) w).Nodup
  | [], rev, _, hnd, _ => hnd
  | u :: vs, rev, hvs, hnd, hdisj => by
    rw [List.nodup_cons] at hvs
    have hu_not : ∀ w ∈ adj u, u ∉ rev w := fun w _ h => hdisj w u h List.mem_cons_self
    have hstep := foldl_transpose_nodup u (adj u) rev (hadj u) hnd hu_not
    refine foldl_vs_transpose_nodup adj hadj vs _ hvs.2 hstep.1 fun w x hx hmem => ?_
    rcases hstep.2 w x hx with hprev | rfl
    · exact hdisj w x hprev (List.mem_cons_of_mem u hmem)
    · exact hvs.1 hmem

theorem nodup_transposeAdj {N : ℕ} (adj : Fin N → List (Fin N))
    (hnodup : ∀ u : Fin N, (adj u).Nodup) (w : Fin N) :
    (transposeAdj adj (List.finRange N) w).Nodup :=
  foldl_vs_transpose_nodup adj hnodup (List.finRange N) (fun _ => [])
    (List.nodup_finRange N) (fun _ => List.nodup_nil) (fun _ _ h => (List.not_mem_nil h).elim) w

/-- Duplicate-free `AdjLists (csrDigraph G)` constructed from `G.adj` and its CSR transpose. -/
def csrAdjLists (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (hnodup : ∀ u : Fin G.n, (G.adj u).Nodup) : AdjLists (csrDigraph G) where
  inList := transposeAdj G.adj (List.finRange G.n)
  outList := G.adj
  in_nodup := nodup_transposeAdj G.adj hnodup
  out_nodup := hnodup
  mem_inList u v := by simp [mem_transposeAdj, csrDigraph_adj]
  mem_outList v u := by simp [csrDigraph_adj]

theorem csrOffset_rev_eq_m (G : Cslib.Algorithms.WordRAM.DFS.Graph) :
    csrOffset (transposeAdj G.adj (List.finRange G.n)) G.n = G.m := by
  rw [csrOffset_eq_sum _ _ G.n le_rfl]
  have h1 : (∑ i : Fin G.n, if i.val < G.n then (transposeAdj G.adj (List.finRange G.n) i).length
      else 0) = ∑ i : Fin G.n, (transposeAdj G.adj (List.finRange G.n) i).length :=
    Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  rw [h1, sum_length_transposeAdj, ← csrOffset_eq_outDegreeSum]
  rfl

/-! ### Atomic 3-branch deque model of Algorithm 1 -/

/-- Pure-Lean state of the CSR-based atomic 3-branch deque implementation of Algorithm 1. -/
structure AtomicPTState (N : ℕ) where
  /-- Deque backing buffer holding active vertices. -/
  deq : ℕ → Fin N
  /-- Inclusive front index of the active deque slice. -/
  head : ℕ
  /-- Exclusive rear index of the active deque slice. -/
  tail : ℕ
  /-- Next in-neighbor CSR cursor for each vertex. -/
  inPtr : Fin N → ℕ
  /-- Next out-neighbor CSR cursor for each vertex. -/
  outPtr : Fin N → ℕ
  /-- Current assigned 1-indexed agent label (0 while unassigned) for each vertex. -/
  q : Fin N → ℕ
  /-- Next cyclic agent label to assign when exploring neighbors of each vertex. -/
  lab : Fin N → ℕ

/-- Active vertex deque slice `deq[head .. tail)`. -/
def activeList {N : ℕ} (st : AtomicPTState N) : List (Fin N) :=
  (List.range (st.tail - st.head)).map fun i => st.deq (st.head + i)

/-- Cyclic 1-indexed increment on `{1, …, k}` matching `(a + 1) % k` in 0-indexed `Fin k`. -/
@[expose] def nextCyclic (k qv : ℕ) : ℕ :=
  if qv = k then 1 else qv + 1

/-- Decode a 1-indexed word (`0` = `none`, `1..k` = `some (w - 1)`) into `Option (Fin k)`. -/
@[expose] def decodeOpt (k w : ℕ) : Option (Fin k) :=
  if h : 0 < w ∧ w - 1 < k then some ⟨w - 1, h.2⟩ else none

theorem decodeOpt_zero (k : ℕ) : decodeOpt k 0 = none := by
  simp [decodeOpt]

theorem decodeOpt_pos {k w : ℕ} (hw1 : 0 < w) (hw2 : w ≤ k) :
    decodeOpt k w = some ⟨w - 1, by omega⟩ := by
  have h : 0 < w ∧ w - 1 < k := ⟨hw1, by omega⟩
  simp [decodeOpt, h]

theorem decodeOpt_nextCyclic {k qv : ℕ} (hk : 0 < k) (h1 : 0 < qv) (h2 : qv ≤ k) :
    decodeOpt k (nextCyclic k qv) =
      (decodeOpt k qv).map fun a => ⟨(a.val + 1) % k, Nat.mod_lt _ hk⟩ := by
  rw [decodeOpt_pos h1 h2]
  simp only [Option.map_some, nextCyclic]
  by_cases hq : qv = k
  · simp only [hq, ↓reduceIte, decodeOpt_pos Nat.zero_lt_one hk, Option.some.injEq, Fin.ext_iff]
    have : k - 1 + 1 = k := by omega
    simp [this]
  · have hlt : qv + 1 ≤ k := by omega
    simp only [hq, ↓reduceIte, decodeOpt_pos (Nat.succ_pos qv) hlt, Option.some.injEq, Fin.ext_iff]
    have h1' : qv - 1 + 1 = qv := by omega
    rw [h1', Nat.mod_eq_of_lt (by omega)]
    omega

/-- Initial atomic state starting from vertex `0` with `head = N`, `tail = N + 1`, `q[0] = k`. -/
@[expose] def atomicPTInit (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k : ℕ) (hN : 0 < G.n) :
    AtomicPTState G.n where
  deq := fun _ => ⟨0, hN⟩
  head := G.n
  tail := G.n + 1
  inPtr := fun v => csrOffset (transposeAdj G.adj (List.finRange G.n)) v.val
  outPtr := fun v => csrOffset G.adj v.val
  q := Function.update (fun _ => 0) ⟨0, hN⟩ k
  lab := fun _ => 0

/-- One atomic step of the 3-branch Algorithm 1 loop on CSR graph `G`. -/
@[expose] def atomicPTStep (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k : ℕ)
    (st : AtomicPTState G.n) : AtomicPTState G.n :=
  if st.head < st.tail then
    let v := st.deq st.head
    let revAdj := transposeAdj G.adj (List.finRange G.n)
    if st.inPtr v < csrOffset revAdj (v.val + 1) then
      let idx := st.inPtr v - csrOffset revAdj v.val
      let u := (revAdj v).getD idx v
      let inPtr' := Function.update st.inPtr v (st.inPtr v + 1)
      if st.q u = 0 then
        { st with
          deq := Function.update st.deq (st.head - 1) u
          head := st.head - 1
          inPtr := inPtr'
          q := Function.update st.q u (st.q v) }
      else
        { st with inPtr := inPtr' }
    else if st.outPtr v < csrOffset G.adj (v.val + 1) then
      let idx := st.outPtr v - csrOffset G.adj v.val
      let u := (G.adj v).getD idx v
      let outPtr' := Function.update st.outPtr v (st.outPtr v + 1)
      let nq := nextCyclic k (st.q v)
      let q' := Function.update st.q u nq
      if st.q u = 0 then
        { st with
          deq := Function.update st.deq st.tail u
          tail := st.tail + 1
          outPtr := outPtr'
          q := q' }
      else
        { st with outPtr := outPtr', q := q' }
    else
      { st with
        head := st.head + 1
        lab := Function.update st.lab v (st.q v) }
  else st

/-- Final atomic state after `G.n + 2 * G.m` steps. -/
@[expose] def atomicPTFinal (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k : ℕ) (hN : 0 < G.n) :
    AtomicPTState G.n :=
  (atomicPTStep G k)^[G.n + 2 * G.m] (atomicPTInit G k hN)

/-- Output word list of the linear-time Algorithm 1 solver (`0` = unassigned, `1..k` = agent). -/
@[expose] def polytreeWords (p : Cslib.Algorithms.WordRAM.DFS.Graph × ℕ) : List ℕ :=
  if hN : 0 < p.1.n then
    if 0 < p.2 then
      let st := atomicPTFinal p.1 p.2 hN
      (List.finRange p.1.n).map fun v => st.lab v
    else List.replicate p.1.n 0
  else []

theorem atomicPTInit_deq (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k : ℕ) (hN : 0 < G.n) (i : ℕ) :
    (atomicPTInit G k hN).deq i = ⟨0, hN⟩ := rfl

theorem atomicPTInit_head (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k : ℕ) (hN : 0 < G.n) :
    (atomicPTInit G k hN).head = G.n := rfl

theorem atomicPTInit_tail (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k : ℕ) (hN : 0 < G.n) :
    (atomicPTInit G k hN).tail = G.n + 1 := rfl

theorem atomicPTInit_inPtr (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k : ℕ) (hN : 0 < G.n)
    (v : Fin G.n) :
    (atomicPTInit G k hN).inPtr v =
      csrOffset (transposeAdj G.adj (List.finRange G.n)) v.val := rfl

theorem atomicPTInit_outPtr (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k : ℕ) (hN : 0 < G.n)
    (v : Fin G.n) :
    (atomicPTInit G k hN).outPtr v = csrOffset G.adj v.val := rfl

theorem atomicPTInit_q (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k : ℕ) (hN : 0 < G.n)
    (v : Fin G.n) :
    (atomicPTInit G k hN).q v = Function.update (fun _ => 0) ⟨0, hN⟩ k v := rfl

theorem atomicPTInit_lab (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k : ℕ) (hN : 0 < G.n)
    (v : Fin G.n) :
    (atomicPTInit G k hN).lab v = 0 := rfl

theorem atomicPTStep_of_not_lt {G : Cslib.Algorithms.WordRAM.DFS.Graph} {k : ℕ}
    {st : AtomicPTState G.n} (h : ¬ st.head < st.tail) :
    atomicPTStep G k st = st := by
  simp [atomicPTStep, h]

theorem atomicPTStep_of_in_zero {G : Cslib.Algorithms.WordRAM.DFS.Graph} {k : ℕ}
    {st : AtomicPTState G.n} (hlt : st.head < st.tail)
    {v : Fin G.n} (hv : v = st.deq st.head)
    (hin : st.inPtr v < csrOffset (transposeAdj G.adj (List.finRange G.n)) (v.val + 1))
    {u : Fin G.n}
    (hu : u = (transposeAdj G.adj (List.finRange G.n) v).getD
      (st.inPtr v - csrOffset (transposeAdj G.adj (List.finRange G.n)) v.val) v)
    (hqu : st.q u = 0) :
    atomicPTStep G k st =
      { st with
        deq := Function.update st.deq (st.head - 1) u
        head := st.head - 1
        inPtr := Function.update st.inPtr v (st.inPtr v + 1)
        q := Function.update st.q u (st.q v) } := by
  subst hv hu
  simp only [atomicPTStep, hlt, ↓reduceIte, hin, hqu]

theorem atomicPTStep_of_in_ne_zero {G : Cslib.Algorithms.WordRAM.DFS.Graph} {k : ℕ}
    {st : AtomicPTState G.n} (hlt : st.head < st.tail)
    {v : Fin G.n} (hv : v = st.deq st.head)
    (hin : st.inPtr v < csrOffset (transposeAdj G.adj (List.finRange G.n)) (v.val + 1))
    {u : Fin G.n}
    (hu : u = (transposeAdj G.adj (List.finRange G.n) v).getD
      (st.inPtr v - csrOffset (transposeAdj G.adj (List.finRange G.n)) v.val) v)
    (hqu : st.q u ≠ 0) :
    atomicPTStep G k st =
      { st with inPtr := Function.update st.inPtr v (st.inPtr v + 1) } := by
  subst hv hu
  simp only [atomicPTStep, hlt, ↓reduceIte, hin, hqu]

theorem atomicPTStep_of_out_zero {G : Cslib.Algorithms.WordRAM.DFS.Graph} {k : ℕ}
    {st : AtomicPTState G.n} (hlt : st.head < st.tail)
    {v : Fin G.n} (hv : v = st.deq st.head)
    (hin : ¬ st.inPtr v < csrOffset (transposeAdj G.adj (List.finRange G.n)) (v.val + 1))
    (hout : st.outPtr v < csrOffset G.adj (v.val + 1))
    {u : Fin G.n}
    (hu : u = (G.adj v).getD (st.outPtr v - csrOffset G.adj v.val) v)
    (hqu : st.q u = 0) :
    atomicPTStep G k st =
      { st with
        deq := Function.update st.deq st.tail u
        tail := st.tail + 1
        outPtr := Function.update st.outPtr v (st.outPtr v + 1)
        q := Function.update st.q u (nextCyclic k (st.q v)) } := by
  subst hv hu
  simp only [atomicPTStep, hlt, ↓reduceIte, hin, hout, hqu]

theorem atomicPTStep_of_out_ne_zero {G : Cslib.Algorithms.WordRAM.DFS.Graph} {k : ℕ}
    {st : AtomicPTState G.n} (hlt : st.head < st.tail)
    {v : Fin G.n} (hv : v = st.deq st.head)
    (hin : ¬ st.inPtr v < csrOffset (transposeAdj G.adj (List.finRange G.n)) (v.val + 1))
    (hout : st.outPtr v < csrOffset G.adj (v.val + 1))
    {u : Fin G.n}
    (hu : u = (G.adj v).getD (st.outPtr v - csrOffset G.adj v.val) v)
    (hqu : st.q u ≠ 0) :
    atomicPTStep G k st =
      { st with
        outPtr := Function.update st.outPtr v (st.outPtr v + 1)
        q := Function.update st.q u (nextCyclic k (st.q v)) } := by
  subst hv hu
  simp only [atomicPTStep, hlt, ↓reduceIte, hin, hout, hqu]

theorem atomicPTStep_of_pop {G : Cslib.Algorithms.WordRAM.DFS.Graph} {k : ℕ}
    {st : AtomicPTState G.n} (hlt : st.head < st.tail)
    {v : Fin G.n} (hv : v = st.deq st.head)
    (hin : ¬ st.inPtr v < csrOffset (transposeAdj G.adj (List.finRange G.n)) (v.val + 1))
    (hout : ¬ st.outPtr v < csrOffset G.adj (v.val + 1)) :
    atomicPTStep G k st =
      { st with
        head := st.head + 1
        lab := Function.update st.lab v (st.q v) } := by
  subst hv
  simp only [atomicPTStep, hlt, ↓reduceIte, hin, hout]

theorem atomicPTFinal_eq_iterate (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k : ℕ) (hN : 0 < G.n) :
    atomicPTFinal G k hN = (atomicPTStep G k)^[G.n + 2 * G.m] (atomicPTInit G k hN) := rfl

theorem length_polytreeWords (p : Cslib.Algorithms.WordRAM.DFS.Graph × ℕ) :
    (polytreeWords p).length = p.1.n := by
  unfold polytreeWords
  split_ifs <;> simp; omega

theorem polytreeWords_of_zero_n {G : Cslib.Algorithms.WordRAM.DFS.Graph} {k : ℕ} (hn0 : G.n = 0) :
    polytreeWords (G, k) = [] := by
  simp [polytreeWords, hn0]

theorem polytreeWords_getElem_of_zero_k {G : Cslib.Algorithms.WordRAM.DFS.Graph} {k : ℕ}
    (hN : 0 < G.n) (hk0 : k = 0) {i : ℕ} (hi : i < (polytreeWords (G, k)).length) :
    (polytreeWords (G, k))[i]'hi = 0 := by
  simp [polytreeWords, hN, hk0]

theorem polytreeWords_getElem_of_pos {G : Cslib.Algorithms.WordRAM.DFS.Graph} {k : ℕ}
    (hN : 0 < G.n) (hk : 0 < k) {i : ℕ} (hi : i < (polytreeWords (G, k)).length) :
    (polytreeWords (G, k))[i]'hi =
      (atomicPTFinal G k hN).lab ⟨i, (length_polytreeWords (G, k)) ▸ hi⟩ := by
  simp [polytreeWords, hN, hk]

/-! ### Unconditional invariant and `O(|V| + |A|)` termination on any CSR graph -/

/-- Number of vertices with nonzero `q` value. -/
@[expose] def visitedCount {N : ℕ} (st : AtomicPTState N) : ℕ :=
  (Finset.univ.filter fun w : Fin N => st.q w ≠ 0).card

/-- Structural invariant of `atomicPTStep` holding on every CSR graph `G` with `0 < k`. -/
structure AtomicPTInv (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k : ℕ)
    (st : AtomicPTState G.n) : Prop where
  head_plus_vis : G.n + 1 ≤ st.head + visitedCount st
  head_le : st.head ≤ st.tail
  tail_le : st.tail ≤ G.n + visitedCount st
  in_bounds : ∀ v : Fin G.n,
    csrOffset (transposeAdj G.adj (List.finRange G.n)) v.val ≤ st.inPtr v ∧
    st.inPtr v ≤ csrOffset (transposeAdj G.adj (List.finRange G.n)) (v.val + 1)
  out_bounds : ∀ v : Fin G.n,
    csrOffset G.adj v.val ≤ st.outPtr v ∧ st.outPtr v ≤ csrOffset G.adj (v.val + 1)
  q_le : ∀ v : Fin G.n, st.q v ≤ k
  lab_le : ∀ v : Fin G.n, st.lab v ≤ k
  active_q_pos : ∀ i, st.head ≤ i → i < st.tail → 0 < st.q (st.deq i)

/-- Strictly decreasing termination potential bounded by `G.n + 2 * G.m`. -/
@[expose] def atomicRank (G : Cslib.Algorithms.WordRAM.DFS.Graph) (st : AtomicPTState G.n) : ℕ :=
  (∑ v : Fin G.n,
    (csrOffset (transposeAdj G.adj (List.finRange G.n)) (v.val + 1) - st.inPtr v)) +
  (∑ v : Fin G.n, (csrOffset G.adj (v.val + 1) - st.outPtr v)) +
  (G.n - visitedCount st) + (st.tail - st.head)

theorem visitedCount_le {N : ℕ} (st : AtomicPTState N) : visitedCount st ≤ N := by
  have h := Finset.card_le_card (Finset.filter_subset (fun w : Fin N => st.q w ≠ 0) Finset.univ)
  simpa [visitedCount] using h

private theorem visitedCount_update_zero {N : ℕ} (st : AtomicPTState N) (u : Fin N) (val : ℕ)
    (h0 : st.q u = 0) (hval : val ≠ 0) :
    (Finset.univ.filter fun w : Fin N => Function.update st.q u val w ≠ 0).card =
      visitedCount st + 1 := by
  have heq : (Finset.univ.filter fun w : Fin N => Function.update st.q u val w ≠ 0) =
      insert u (Finset.univ.filter fun w : Fin N => st.q w ≠ 0) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hwu : w = u
    · subst hwu; simp [hval]
    · rw [Function.update_of_ne hwu]; simp [hwu]
  rw [heq, Finset.card_insert_of_notMem (by simp [h0])]
  rfl

private theorem visitedCount_update_nonzero {N : ℕ} (st : AtomicPTState N) (u : Fin N) (val : ℕ)
    (hn0 : st.q u ≠ 0) (hval : val ≠ 0) :
    (Finset.univ.filter fun w : Fin N => Function.update st.q u val w ≠ 0).card =
      visitedCount st := by
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hwu : w = u
  · subst hwu; simp [hn0, hval]
  · simp [Function.update_of_ne hwu]

theorem visitedCount_lt_of_zero {N : ℕ} (st : AtomicPTState N) (u : Fin N)
    (h0 : st.q u = 0) : visitedCount st < N := by
  have hss : (Finset.univ.filter fun w : Fin N => st.q w ≠ 0) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun h => ?_⟩
    have : u ∈ Finset.univ.filter fun w : Fin N => st.q w ≠ 0 := by rw [h]; exact Finset.mem_univ u
    simp [h0] at this
  simpa [visitedCount, Fintype.card_fin] using Finset.card_lt_card hss

private theorem sum_sub_update_succ {N : ℕ} (hi f : Fin N → ℕ) (v : Fin N) (hlt : f v < hi v) :
    (∑ w : Fin N, (hi w - Function.update f v (f v + 1) w)) + 1 =
      ∑ w : Fin N, (hi w - f w) := by
  have hterm : ∀ w : Fin N,
      hi w - f w = (hi w - Function.update f v (f v + 1) w) + if w = v then 1 else 0 := by
    intro w
    by_cases hwv : w = v
    · subst hwv; simp; omega
    · simp only [Function.update_of_ne hwv, hwv, ↓reduceIte, Nat.add_zero]
  have hcongr : (∑ w : Fin N, (hi w - f w)) =
      ∑ w : Fin N, ((hi w - Function.update f v (f v + 1) w) + if w = v then 1 else 0) :=
    Finset.sum_congr rfl fun w _ => hterm w
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private theorem visitedCount_init (G : Cslib.Algorithms.WordRAM.DFS.Graph) {k : ℕ} (hk : 0 < k)
    (hN : 0 < G.n) : visitedCount (atomicPTInit G k hN) = 1 := by
  have heq : (Finset.univ.filter fun w : Fin G.n => (atomicPTInit G k hN).q w ≠ 0) =
      {⟨0, hN⟩} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    dsimp only [atomicPTInit]
    by_cases hw : w = ⟨0, hN⟩
    · rw [hw, Function.update_self]; simp [Nat.ne_of_gt hk]
    · rw [Function.update_of_ne hw]; simp [hw]
  simp [visitedCount, heq]

theorem atomicPTInit_inv (G : Cslib.Algorithms.WordRAM.DFS.Graph) {k : ℕ} (hk : 0 < k)
    (hN : 0 < G.n) : AtomicPTInv G k (atomicPTInit G k hN) := by
  have hvis := visitedCount_init G hk hN
  refine ⟨by rw [hvis]; simp [atomicPTInit], by simp [atomicPTInit],
    by rw [hvis]; simp [atomicPTInit],
    fun v => ⟨le_rfl, csrOffset_mono _ (Nat.le_succ _)⟩,
    fun v => ⟨le_rfl, csrOffset_mono _ (Nat.le_succ _)⟩,
    fun v => by
      simp only [atomicPTInit]
      by_cases hv : v = ⟨0, hN⟩
      · rw [hv, Function.update_self]
      · simp [Function.update_of_ne hv],
    fun _ => Nat.zero_le k,
    fun i h1 h2 => by
      simp only [atomicPTInit] at h1 h2 ⊢
      simpa using hk⟩

theorem atomicRank_init_le (G : Cslib.Algorithms.WordRAM.DFS.Graph) {k : ℕ} (hk : 0 < k)
    (hN : 0 < G.n) : atomicRank G (atomicPTInit G k hN) ≤ G.n + 2 * G.m := by
  have hvis := visitedCount_init G hk hN
  have hrev : (∑ v : Fin G.n,
      (csrOffset (transposeAdj G.adj (List.finRange G.n)) (v.val + 1) -
        csrOffset (transposeAdj G.adj (List.finRange G.n)) v.val)) = G.m := by
    have h1 : ∀ v : Fin G.n,
        csrOffset (transposeAdj G.adj (List.finRange G.n)) (v.val + 1) -
          csrOffset (transposeAdj G.adj (List.finRange G.n)) v.val =
        (transposeAdj G.adj (List.finRange G.n) v).length := fun v => by
      have hs := csrOffset_succ (transposeAdj G.adj (List.finRange G.n)) v.isLt
      simp only [Fin.eta] at hs; omega
    simp_rw [h1]
    rw [sum_length_transposeAdj, ← csrOffset_eq_outDegreeSum]; rfl
  have hfwd : (∑ v : Fin G.n, (csrOffset G.adj (v.val + 1) - csrOffset G.adj v.val)) = G.m := by
    have h1 : ∀ v : Fin G.n,
        csrOffset G.adj (v.val + 1) - csrOffset G.adj v.val = (G.adj v).length := fun v => by
      have hs := csrOffset_succ G.adj v.isLt
      simp only [Fin.eta] at hs; omega
    simp_rw [h1]; exact (csr_m_eq_sum_length G).symm
  rw [atomicRank, hvis]
  simp only [atomicPTInit, hrev, hfwd]
  omega

theorem atomicPTStep_preserves (G : Cslib.Algorithms.WordRAM.DFS.Graph) {k : ℕ} (hk : 0 < k)
    {st : AtomicPTState G.n} (hinv : AtomicPTInv G k st) (hlt : st.head < st.tail) :
    AtomicPTInv G k (atomicPTStep G k st) ∧
      atomicRank G (atomicPTStep G k st) + 1 = atomicRank G st := by
  set v := st.deq st.head with hv_def
  set revAdj := transposeAdj G.adj (List.finRange G.n) with hrev_def
  have hqv_pos : 0 < st.q v := hinv.active_q_pos st.head le_rfl hlt
  have hqv_le : st.q v ≤ k := hinv.q_le v
  have hvis_le : visitedCount st ≤ G.n := visitedCount_le st
  by_cases hin : st.inPtr v < csrOffset revAdj (v.val + 1)
  · set idx := st.inPtr v - csrOffset revAdj v.val
    set u := (revAdj v).getD idx v
    have hsum_in := sum_sub_update_succ
      (fun w : Fin G.n => csrOffset revAdj (w.val + 1)) st.inPtr v hin
    by_cases hqu : st.q u = 0
    · have hst' : atomicPTStep G k st =
          { st with
            deq := Function.update st.deq (st.head - 1) u
            head := st.head - 1
            inPtr := Function.update st.inPtr v (st.inPtr v + 1)
            q := Function.update st.q u (st.q v) } := by
        simp only [atomicPTStep, hlt, ↓reduceIte, ← hv_def, ← hrev_def, hin]
        change (if st.q u = 0 then _ else _) = _
        simp only [hqu, ↓reduceIte]; rfl
      rw [hst']
      have hvis_lt := visitedCount_lt_of_zero st u hqu
      have hvis' : visitedCount { st with
            deq := Function.update st.deq (st.head - 1) u
            head := st.head - 1
            inPtr := Function.update st.inPtr v (st.inPtr v + 1)
            q := Function.update st.q u (st.q v) } = visitedCount st + 1 :=
        visitedCount_update_zero st u (st.q v) hqu (Nat.ne_of_gt hqv_pos)
      have hhead2 : 2 ≤ st.head := by have := hinv.head_plus_vis; omega
      refine ⟨⟨by dsimp only; rw [hvis']; have := hinv.head_plus_vis; omega,
          by dsimp only; omega,
          by dsimp only; rw [hvis']; have := hinv.tail_le; omega,
          fun w => by
            dsimp only
            by_cases hwv : w = v
            · subst hwv; rw [Function.update_self]
              have := hinv.in_bounds v; simp only [← hrev_def] at this ⊢; omega
            · rw [Function.update_of_ne hwv]; exact hinv.in_bounds w,
          hinv.out_bounds,
          fun w => by
            dsimp only
            by_cases hwu : w = u
            · subst hwu; rw [Function.update_self]; exact hqv_le
            · rw [Function.update_of_ne hwu]; exact hinv.q_le w,
          hinv.lab_le,
          fun i h1 h2 => by
            dsimp only at h1 h2 ⊢
            by_cases hi : i = st.head - 1
            · subst hi; rw [Function.update_self, Function.update_self]; exact hqv_pos
            · rw [Function.update_of_ne hi]
              by_cases hdu : st.deq i = u
              · rw [hdu, Function.update_self]; exact hqv_pos
              · rw [Function.update_of_ne hdu]; exact hinv.active_q_pos i (by omega) h2⟩, ?_⟩
      rw [atomicRank, atomicRank, hvis']
      dsimp only; simp only [← hrev_def] at hsum_in ⊢
      omega
    · have hst' : atomicPTStep G k st =
          { st with inPtr := Function.update st.inPtr v (st.inPtr v + 1) } := by
        simp only [atomicPTStep, hlt, ↓reduceIte, ← hv_def, ← hrev_def, hin]
        change (if st.q u = 0 then _ else _) = _
        simp only [hqu, ↓reduceIte]
      rw [hst']
      refine ⟨⟨hinv.head_plus_vis, hinv.head_le, hinv.tail_le,
          fun w => by
            dsimp only
            by_cases hwv : w = v
            · subst hwv; rw [Function.update_self]
              have := hinv.in_bounds v; simp only [← hrev_def] at this ⊢; omega
            · rw [Function.update_of_ne hwv]; exact hinv.in_bounds w,
          hinv.out_bounds, hinv.q_le, hinv.lab_le, hinv.active_q_pos⟩, ?_⟩
      have hvis' : visitedCount { st with inPtr := Function.update st.inPtr v (st.inPtr v + 1) } =
          visitedCount st := rfl
      rw [atomicRank, atomicRank, hvis']
      dsimp only; simp only [← hrev_def] at hsum_in ⊢
      omega
  · by_cases hout : st.outPtr v < csrOffset G.adj (v.val + 1)
    · set idx := st.outPtr v - csrOffset G.adj v.val
      set u := (G.adj v).getD idx v
      set nq := nextCyclic k (st.q v)
      have hnq_pos : 0 < nq := by simp only [nq, nextCyclic]; split_ifs <;> omega
      have hnq_le : nq ≤ k := by simp only [nq, nextCyclic]; split_ifs <;> omega
      have hsum_out := sum_sub_update_succ
        (fun w : Fin G.n => csrOffset G.adj (w.val + 1)) st.outPtr v hout
      by_cases hqu : st.q u = 0
      · have hst' : atomicPTStep G k st =
            { st with
              deq := Function.update st.deq st.tail u
              tail := st.tail + 1
              outPtr := Function.update st.outPtr v (st.outPtr v + 1)
              q := Function.update st.q u nq } := by
          simp only [atomicPTStep, hlt, ↓reduceIte, ← hv_def, ← hrev_def, hin, hout]
          change (if st.q u = 0 then _ else _) = _
          simp only [hqu, ↓reduceIte]; rfl
        rw [hst']
        have hvis_lt := visitedCount_lt_of_zero st u hqu
        have hvis' : visitedCount { st with
              deq := Function.update st.deq st.tail u
              tail := st.tail + 1
              outPtr := Function.update st.outPtr v (st.outPtr v + 1)
              q := Function.update st.q u nq } = visitedCount st + 1 :=
          visitedCount_update_zero st u nq hqu (Nat.ne_of_gt hnq_pos)
        refine ⟨⟨by dsimp only; rw [hvis']; have := hinv.head_plus_vis; omega,
            by dsimp only; omega,
            by dsimp only; rw [hvis']; have := hinv.tail_le; omega,
            hinv.in_bounds,
            fun w => by
              dsimp only
              by_cases hwv : w = v
              · subst hwv; rw [Function.update_self]; have := hinv.out_bounds v; omega
              · rw [Function.update_of_ne hwv]; exact hinv.out_bounds w,
            fun w => by
              dsimp only
              by_cases hwu : w = u
              · subst hwu; rw [Function.update_self]; exact hnq_le
              · rw [Function.update_of_ne hwu]; exact hinv.q_le w,
            hinv.lab_le,
            fun i h1 h2 => by
              dsimp only at h1 h2 ⊢
              by_cases hi : i = st.tail
              · subst hi; rw [Function.update_self, Function.update_self]; exact hnq_pos
              · rw [Function.update_of_ne hi]
                by_cases hdu : st.deq i = u
                · rw [hdu, Function.update_self]; exact hnq_pos
                · rw [Function.update_of_ne hdu]; exact hinv.active_q_pos i h1 (by omega)⟩, ?_⟩
        rw [atomicRank, atomicRank, hvis']
        dsimp only; omega
      · have hst' : atomicPTStep G k st =
            { st with
              outPtr := Function.update st.outPtr v (st.outPtr v + 1)
              q := Function.update st.q u nq } := by
          simp only [atomicPTStep, hlt, ↓reduceIte, ← hv_def, ← hrev_def, hin, hout]
          change (if st.q u = 0 then _ else _) = _
          simp only [hqu, ↓reduceIte]; rfl
        rw [hst']
        have hvis' : visitedCount { st with
              outPtr := Function.update st.outPtr v (st.outPtr v + 1)
              q := Function.update st.q u nq } = visitedCount st :=
          visitedCount_update_nonzero st u nq hqu (Nat.ne_of_gt hnq_pos)
        refine ⟨⟨by dsimp only; rw [hvis']; exact hinv.head_plus_vis,
            hinv.head_le,
            by dsimp only; rw [hvis']; exact hinv.tail_le,
            hinv.in_bounds,
            fun w => by
              dsimp only
              by_cases hwv : w = v
              · subst hwv; rw [Function.update_self]; have := hinv.out_bounds v; omega
              · rw [Function.update_of_ne hwv]; exact hinv.out_bounds w,
            fun w => by
              dsimp only
              by_cases hwu : w = u
              · subst hwu; rw [Function.update_self]; exact hnq_le
              · rw [Function.update_of_ne hwu]; exact hinv.q_le w,
            hinv.lab_le,
            fun i h1 h2 => by
              dsimp only at h1 h2 ⊢
              by_cases hdu : st.deq i = u
              · rw [hdu, Function.update_self]; exact hnq_pos
              · rw [Function.update_of_ne hdu]; exact hinv.active_q_pos i h1 h2⟩, ?_⟩
        rw [atomicRank, atomicRank, hvis']
        dsimp only; omega
    · -- Branch 3: pop `v` and write `lab[v] := q[v]`
      have hst' : atomicPTStep G k st =
          { st with head := st.head + 1, lab := Function.update st.lab v (st.q v) } := by
        simp only [atomicPTStep, hlt, ↓reduceIte, ← hv_def, ← hrev_def, hin, hout]
      rw [hst']
      have hvis' : visitedCount
          { st with head := st.head + 1, lab := Function.update st.lab v (st.q v) } =
          visitedCount st := rfl
      refine ⟨⟨by rw [hvis']; dsimp only; have := hinv.head_plus_vis; omega,
          by dsimp only; omega, by rw [hvis']; exact hinv.tail_le,
          hinv.in_bounds, hinv.out_bounds, hinv.q_le,
          fun w => by
            dsimp only
            by_cases hwv : w = v
            · subst hwv; rw [Function.update_self]; exact hqv_le
            · rw [Function.update_of_ne hwv]; exact hinv.lab_le w,
          fun i h1 h2 => by dsimp only at h1 h2; exact hinv.active_q_pos i (by omega) h2⟩, ?_⟩
      rw [atomicRank, atomicRank, hvis']
      dsimp only; omega

theorem atomicPT_iter_inv (G : Cslib.Algorithms.WordRAM.DFS.Graph) {k : ℕ} (hk : 0 < k)
    (hN : 0 < G.n) (t : ℕ) :
    AtomicPTInv G k ((atomicPTStep G k)^[t] (atomicPTInit G k hN)) := by
  induction t with
  | zero => exact atomicPTInit_inv G hk hN
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    by_cases hlt : ((atomicPTStep G k)^[t] (atomicPTInit G k hN)).head <
        ((atomicPTStep G k)^[t] (atomicPTInit G k hN)).tail
    · exact (atomicPTStep_preserves G hk ih hlt).1
    · simpa [atomicPTStep, hlt] using ih

theorem atomicPT_terminates (G : Cslib.Algorithms.WordRAM.DFS.Graph) {k : ℕ} (hk : 0 < k)
    (hN : 0 < G.n) :
    (atomicPTFinal G k hN).head = (atomicPTFinal G k hN).tail := by
  have hrank0 := atomicRank_init_le G hk hN
  have hdrop : ∀ t,
      atomicRank G ((atomicPTStep G k)^[t] (atomicPTInit G k hN)) ≤
        atomicRank G (atomicPTInit G k hN) - t ∨
      ((atomicPTStep G k)^[t] (atomicPTInit G k hN)).head =
        ((atomicPTStep G k)^[t] (atomicPTInit G k hN)).tail := by
    intro t
    induction t with
    | zero => left; simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have hinv := atomicPT_iter_inv G hk hN t
      by_cases hlt : ((atomicPTStep G k)^[t] (atomicPTInit G k hN)).head <
          ((atomicPTStep G k)^[t] (atomicPTInit G k hN)).tail
      · rcases ih with hle | heq
        · left; have := (atomicPTStep_preserves G hk hinv hlt).2; omega
        · omega
      · right
        have heq : ((atomicPTStep G k)^[t] (atomicPTInit G k hN)).head =
            ((atomicPTStep G k)^[t] (atomicPTInit G k hN)).tail := by
          have := hinv.head_le; omega
        simpa [atomicPTStep, hlt] using heq
  rcases hdrop (G.n + 2 * G.m) with hle | heq
  · have hinv := atomicPT_iter_inv G hk hN (G.n + 2 * G.m)
    by_contra hne
    have hlt : (atomicPTFinal G k hN).head < (atomicPTFinal G k hN).tail := by
      have := hinv.head_le; unfold atomicPTFinal at hne ⊢; omega
    have hpos : 0 < atomicRank G (atomicPTFinal G k hN) := by
      have := (atomicPTStep_preserves G hk hinv hlt).2; omega
    unfold atomicPTFinal at hpos; omega
  · exact heq

/-! ### Big-step simulation against `polytreeIter` on simple DAGs -/

private theorem activeList_eq_nil_iff {N : ℕ} {st : AtomicPTState N} (hle : st.head ≤ st.tail) :
    activeList st = [] ↔ st.head = st.tail := by
  simp only [activeList, List.map_eq_nil_iff, List.range_eq_nil]
  omega

private theorem activeList_cons {N : ℕ} {st : AtomicPTState N} (hlt : st.head < st.tail) :
    activeList st = st.deq st.head ::
      ((List.range (st.tail - (st.head + 1))).map fun i => st.deq (st.head + 1 + i)) := by
  have hsub : st.tail - st.head = (st.tail - (st.head + 1)) + 1 := by omega
  rw [activeList, hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero, List.cons.injEq, true_and]
  refine List.map_congr_left fun i _ => ?_
  dsimp only [Function.comp]; congr 1; omega

private theorem activeList_pushFront {N : ℕ} {st : AtomicPTState N} (hpos : 0 < st.head)
    (hle : st.head ≤ st.tail) (u : Fin N) :
    activeList { st with deq := Function.update st.deq (st.head - 1) u, head := st.head - 1 } =
      u :: activeList st := by
  have hlt : st.head - 1 < st.tail := by omega
  rw [activeList_cons hlt]
  simp only [Function.update_self, List.cons.injEq, true_and]
  have h1 : st.head - 1 + 1 = st.head := by omega
  rw [h1]
  refine List.map_congr_left fun i _ => ?_
  exact Function.update_of_ne (by omega) _ _

private theorem activeList_pushBack {N : ℕ} {st : AtomicPTState N} (hle : st.head ≤ st.tail)
    (u : Fin N) :
    activeList { st with deq := Function.update st.deq st.tail u, tail := st.tail + 1 } =
      activeList st ++ [u] := by
  have hsub : st.tail + 1 - st.head = (st.tail - st.head) + 1 := by omega
  simp only [activeList, hsub, List.range_succ, List.map_append, List.map_singleton]
  have hlast : st.head + (st.tail - st.head) = st.tail := by omega
  rw [hlast, Function.update_self]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  exact Function.update_of_ne (by omega) _ _

/-- Synchronization invariant between an atomic state at the start of a vertex's step and
Algorithm 1's abstract `PolytreeState`. -/
private structure PhaseA (G : Cslib.Algorithms.WordRAM.DFS.Graph) {k : ℕ}
    (st : AtomicPTState G.n) (ps : PolytreeState (Fin G.n) k) : Prop where
  inv : AtomicPTInv G k st
  list_eq : activeList st = ps.list
  list_nodup : ps.list.Nodup
  q_eq : ∀ w : Fin G.n, decodeOpt k (st.q w) = ps.q w
  lab_eq : ∀ w : Fin G.n, decodeOpt k (st.lab w) = ps.label w
  in_done : ∀ (w : Fin G.n) (i : ℕ)
    (_ : i < st.inPtr w - csrOffset (transposeAdj G.adj (List.finRange G.n)) w.val)
    (hl : i < (transposeAdj G.adj (List.finRange G.n) w).length),
    st.q ((transposeAdj G.adj (List.finRange G.n) w)[i]) ≠ 0
  out_fresh_zero : ∀ w : Fin G.n, st.q w = 0 → st.outPtr w = csrOffset G.adj w.val
  out_fresh_active : ∀ w : Fin G.n, w ∈ ps.list → st.outPtr w = csrOffset G.adj w.val

private theorem find?_eq_drop {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (n : ℕ),
      (∀ i, i < n → ∀ (hl : i < l.length), p l[i] = false) →
      l.find? p = (l.drop n).find? p
  | [], _, _ => by simp
  | a :: l, 0, _ => by simp
  | a :: l, n + 1, h => by
    have ha : p a = false := h 0 (Nat.zero_lt_succ n) (Nat.zero_lt_succ _)
    simp only [List.find?_cons, ha, List.drop_succ_cons]
    exact find?_eq_drop p l n fun i hi hl => h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hl)

private theorem outScan_steps (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (hnodup : ∀ u : Fin G.n, (G.adj u).Nodup) (hdag : IsDAG (csrDigraph G))
    {k : ℕ} (hk : 0 < k) (v : Fin G.n) :
    ∀ (d j : ℕ) (st : AtomicPTState G.n),
      j + d = (G.adj v).length →
      AtomicPTInv G k st →
      st.head < st.tail →
      st.deq st.head = v →
      st.inPtr v = csrOffset (transposeAdj G.adj (List.finRange G.n)) (v.val + 1) →
      st.outPtr v = csrOffset G.adj v.val + j →
      let st' := (atomicPTStep G k)^[d] st
      st'.head = st.head ∧
      st'.head < st'.tail ∧
      st'.deq st'.head = v ∧
      st'.inPtr = st.inPtr ∧
      st'.lab = st.lab ∧
      st'.outPtr = Function.update st.outPtr v (csrOffset G.adj (v.val + 1)) ∧
      activeList st' = activeList st ++ ((G.adj v).drop j).filter (fun u => decide (st.q u = 0)) ∧
      (∀ w : Fin G.n, st'.q w =
        if w ∈ (G.adj v).drop j then nextCyclic k (st.q v) else st.q w) ∧
      AtomicPTInv G k st'
  | 0, j, st, hjd, hinv, hlt, hdv, _, hout => by
    have hj : j = (G.adj v).length := by omega
    have hoff : csrOffset G.adj (v.val + 1) = csrOffset G.adj v.val + (G.adj v).length := by
      simpa [Fin.eta] using csrOffset_succ G.adj v.isLt
    have hupd : Function.update st.outPtr v (csrOffset G.adj (v.val + 1)) = st.outPtr := by
      funext w
      by_cases hwv : w = v
      · subst hwv; rw [Function.update_self]; omega
      · rw [Function.update_of_ne hwv]
    simp [hj, hupd, hlt, hdv, hinv]
  | d + 1, j, st, hjd, hinv, hlt, hdv, hin_done, hout => by
    have hj_lt : j < (G.adj v).length := by omega
    have hoff : csrOffset G.adj (v.val + 1) = csrOffset G.adj v.val + (G.adj v).length := by
      simpa [Fin.eta] using csrOffset_succ G.adj v.isLt
    have hout_lt : st.outPtr v < csrOffset G.adj (v.val + 1) := by omega
    have hin_not : ¬ st.inPtr v < csrOffset (transposeAdj G.adj (List.finRange G.n)) (v.val + 1) :=
      by omega
    set u := (G.adj v)[j]
    have hu_getD : (G.adj v).getD (st.outPtr v - csrOffset G.adj v.val) v = u := by
      have : st.outPtr v - csrOffset G.adj v.val = j := by omega
      rw [this, List.getD_eq_getElem _ _ hj_lt]
    have hdrop : (G.adj v).drop j = u :: (G.adj v).drop (j + 1) :=
      (List.cons_getElem_drop_succ (h := hj_lt)).symm
    have hu_not_drop : u ∉ (G.adj v).drop (j + 1) := by
      have hnd := (hnodup v).sublist (List.drop_sublist j (G.adj v))
      rw [hdrop, List.nodup_cons] at hnd
      exact hnd.1
    have huv_ne : u ≠ v := fun h => by
      have hmem : u ∈ G.adj v := List.getElem_mem hj_lt
      rw [h] at hmem
      exact hdag.ne_of_adj ((csrDigraph_adj G v v).mpr hmem) rfl
    set st1 := atomicPTStep G k st
    have hinv1 : AtomicPTInv G k st1 := (atomicPTStep_preserves G hk hinv hlt).1
    have hst1_props : st1.head = st.head ∧ st1.head < st1.tail ∧ st1.deq st1.head = v ∧
        st1.inPtr = st.inPtr ∧ st1.lab = st.lab ∧
        st1.outPtr = Function.update st.outPtr v (csrOffset G.adj v.val + (j + 1)) ∧
        st1.q = Function.update st.q u (nextCyclic k (st.q v)) ∧
        activeList st1 = activeList st ++ (if st.q u = 0 then [u] else []) := by
      by_cases hqu : st.q u = 0
      · have hst1_eq : st1 =
            { st with
              deq := Function.update st.deq st.tail u
              tail := st.tail + 1
              outPtr := Function.update st.outPtr v (st.outPtr v + 1)
              q := Function.update st.q u (nextCyclic k (st.q v)) } := by
          simp only [st1, atomicPTStep, hlt, ↓reduceIte, hdv, hin_not, hout_lt, hu_getD, hqu]
        rw [hst1_eq]
        refine ⟨rfl, by dsimp only; omega, by
            dsimp only; rw [Function.update_of_ne (by omega)]; exact hdv,
          rfl, rfl, by dsimp only; congr 1; omega, rfl, ?_⟩
        simp only [hqu, ↓reduceIte]
        simpa [activeList] using activeList_pushBack hinv.head_le u
      · have hst1_eq : st1 =
            { st with
              outPtr := Function.update st.outPtr v (st.outPtr v + 1)
              q := Function.update st.q u (nextCyclic k (st.q v)) } := by
          simp only [st1, atomicPTStep, hlt, ↓reduceIte, hdv, hin_not, hout_lt, hu_getD, hqu]
        rw [hst1_eq]
        refine ⟨rfl, hlt, hdv, rfl, rfl, by dsimp only; congr 1; omega, rfl, by
          simp [hqu, activeList]⟩
    obtain ⟨h1_h, h1_lt, h1_dv, h1_in, h1_lab, h1_out, h1_q, h1_act⟩ := hst1_props
    have ih := outScan_steps G hnodup hdag hk v d (j + 1) st1 (by omega) hinv1 h1_lt h1_dv
      (by rw [h1_in, hin_done]) (by rw [h1_out, Function.update_self])
    dsimp only
    rw [Function.iterate_succ_apply]
    obtain ⟨ih_h, ih_lt, ih_dv, ih_in, ih_lab, ih_out, ih_act, ih_q, ih_inv⟩ := ih
    have hqv1 : st1.q v = st.q v := by rw [h1_q, Function.update_of_ne huv_ne.symm]
    refine ⟨ih_h.trans h1_h, ih_lt, ih_dv, ih_in.trans h1_in, ih_lab.trans h1_lab, ?_, ?_, ?_,
      ih_inv⟩
    · rw [ih_out, h1_out, Function.update_idem]
    · rw [ih_act, h1_act, hdrop, List.filter_cons, List.append_assoc]
      have hfilt : ((G.adj v).drop (j + 1)).filter (fun x => decide (st1.q x = 0)) =
          ((G.adj v).drop (j + 1)).filter (fun x => decide (st.q x = 0)) := by
        refine List.filter_congr fun x hx => ?_
        have hxu : x ≠ u := fun h => hu_not_drop (h ▸ hx)
        simp only [h1_q, Function.update_of_ne hxu]
      rw [hfilt]
      by_cases hqu : st.q u = 0 <;> simp [hqu]
    · intro w
      rw [ih_q w, hqv1, hdrop]
      by_cases hwu : w = u
      · subst hwu; simp [hu_not_drop, h1_q]
      · simp [hwu, h1_q]

private theorem phaseA_simulates (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (hnodup : ∀ u : Fin G.n, (G.adj u).Nodup) (hdag : IsDAG (csrDigraph G))
    {k : ℕ} (hk : 0 < k) :
    ∀ (r : ℕ) (st : AtomicPTState G.n) (ps : PolytreeState (Fin G.n) k),
      atomicRank G st ≤ r → PhaseA G st ps →
      ∃ m t : ℕ,
        ((atomicPTStep G k)^[m] st).head = ((atomicPTStep G k)^[m] st).tail ∧
        ((polytreeStep (csrAdjLists G hnodup) hk)^[t] ps).list = [] ∧
        ∀ w : Fin G.n,
          decodeOpt k (((atomicPTStep G k)^[m] st).lab w) =
            ((polytreeStep (csrAdjLists G hnodup) hk)^[t] ps).label w := by
  intro r
  induction r with
  | zero =>
    intro st ps hrank hA
    have hstop : st.head = st.tail := by
      by_contra hne
      have hlt : st.head < st.tail := by have := hA.inv.head_le; omega
      have := (atomicPTStep_preserves G hk hA.inv hlt).2
      omega
    have hnil : ps.list = [] := by
      rw [← hA.list_eq, activeList_eq_nil_iff hA.inv.head_le]; exact hstop
    exact ⟨0, 0, hstop, hnil, hA.lab_eq⟩
  | succ r ih =>
    intro st ps hrank hA
    by_cases hlt : st.head < st.tail
    · set v := st.deq st.head with hv_def
      set revAdj := transposeAdj G.adj (List.finRange G.n) with hrev_def
      have hlist_cons : ∃ rest, ps.list = v :: rest ∧
          rest = (List.range (st.tail - (st.head + 1))).map fun i => st.deq (st.head + 1 + i) := by
        refine ⟨_, ?_, rfl⟩
        rw [← hA.list_eq, activeList_cons hlt, ← hv_def]
      obtain ⟨rest, hps_list, hrest_def⟩ := hlist_cons
      have hqv_pos : 0 < st.q v := hA.inv.active_q_pos st.head le_rfl hlt
      have hqv_le : st.q v ≤ k := hA.inv.q_le v
      by_cases hin : st.inPtr v < csrOffset revAdj (v.val + 1)
      · set idx := st.inPtr v - csrOffset revAdj v.val
        have hidx_lt : idx < (revAdj v).length := by
          have hs := csrOffset_succ revAdj v.isLt; simp only [Fin.eta] at hs
          have hb := hA.inv.in_bounds v; simp only [← hrev_def] at hb; omega
        set u := (revAdj v)[idx]
        have hu_getD : (revAdj v).getD idx v = u := List.getD_eq_getElem _ _ hidx_lt
        have ⟨hinv1, hrank1⟩ := atomicPTStep_preserves G hk hA.inv hlt
        by_cases hqu : st.q u = 0
        · -- Subcase 1a: unvisited in-neighbor `u` matches `polytreeStep_cons_some`
          have hfind : ((csrAdjLists G hnodup).inList v).find? (fun x => (ps.q x).isNone) =
              some u := by
            change (revAdj v).find? (fun x => (ps.q x).isNone) = some u
            rw [find?_eq_drop _ (revAdj v) idx (fun i hi hl => by
              have hnz := hA.in_done v i (by simp only [← hrev_def]; omega) hl
              have hle := hA.inv.q_le (revAdj v)[i]
              rw [← hA.q_eq, decodeOpt_pos (Nat.pos_of_ne_zero hnz) hle]; rfl),
              (List.cons_getElem_drop_succ (h := hidx_lt)).symm, List.find?_cons]
            have hnone : (ps.q u).isNone = true := by rw [← hA.q_eq, hqu, decodeOpt_zero]; rfl
            simp [hnone, u]
          have hst1 : atomicPTStep G k st =
              { st with
                deq := Function.update st.deq (st.head - 1) u
                head := st.head - 1
                inPtr := Function.update st.inPtr v (st.inPtr v + 1)
                q := Function.update st.q u (st.q v) } := by
            simp only [atomicPTStep, hlt, ↓reduceIte, ← hv_def, ← hrev_def, hin, idx, hu_getD, hqu]
          have hps1 := polytreeStep_cons_some (csrAdjLists G hnodup) hk hps_list hfind
          have hhead_pos : 0 < st.head := by
            have := hA.inv.head_plus_vis; have := visitedCount_le st; omega
          have hA1 : PhaseA G (atomicPTStep G k st)
              (polytreeStep (csrAdjLists G hnodup) hk ps) := by
            rw [hst1, hps1]
            refine ⟨hst1 ▸ hinv1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · dsimp only
              have hact := activeList_pushFront hhead_pos hA.inv.head_le u
              rw [hA.list_eq, hps_list] at hact
              exact hact
            · dsimp only
              rw [List.nodup_cons]
              refine ⟨fun hmem => ?_, hps_list ▸ hA.list_nodup⟩
              have hmem' : u ∈ activeList st := by rw [hA.list_eq, hps_list]; exact hmem
              simp only [activeList, List.mem_map, List.mem_range] at hmem'
              obtain ⟨i, hi, heq⟩ := hmem'
              have := hA.inv.active_q_pos (st.head + i) (by omega) (by omega)
              rw [heq] at this; omega
            · intro w; dsimp only
              by_cases hwu : w = u
              · subst hwu; rw [Function.update_self, Function.update_self, hA.q_eq]
              · rw [Function.update_of_ne hwu, Function.update_of_ne hwu, hA.q_eq]
            · exact hA.lab_eq
            · intro w i hi hl; dsimp only at hi ⊢
              by_cases hwv : w = v
              · subst hwv; rw [Function.update_self] at hi
                by_cases hi_idx : i = idx
                · subst hi_idx
                  have : (revAdj v)[idx] = u := rfl
                  simp only [← hrev_def]
                  rw [this, Function.update_self]; exact Nat.ne_of_gt hqv_pos
                · have hprev := hA.in_done v i (by simp only [← hrev_def] at hi ⊢; omega) hl
                  by_cases heq : (revAdj v)[i] = u
                  · simp only [← hrev_def]
                    rw [heq, Function.update_self]; exact Nat.ne_of_gt hqv_pos
                  · simp only [← hrev_def]; rw [Function.update_of_ne heq]; exact hprev
              · rw [Function.update_of_ne hwv] at hi
                have hprev := hA.in_done w i hi hl
                by_cases heq : (revAdj w)[i] = u
                · rw [heq, Function.update_self]; exact Nat.ne_of_gt hqv_pos
                · rw [Function.update_of_ne heq]; exact hprev
            · intro w hw0; dsimp only at hw0 ⊢
              by_cases hwu : w = u
              · subst hwu; rw [Function.update_self] at hw0; omega
              · rw [Function.update_of_ne hwu] at hw0; exact hA.out_fresh_zero w hw0
            · intro w hw; dsimp only at hw ⊢
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact hA.out_fresh_zero u hqu
              · exact hA.out_fresh_active w (hps_list ▸ hw')
          obtain ⟨m, t, hm, ht, hlab⟩ := ih _ _ (by omega) hA1
          exact ⟨m + 1, t + 1, by rwa [Function.iterate_succ_apply],
            by rwa [Function.iterate_succ_apply],
            fun w => by rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact hlab w⟩
        · -- Subcase 1b: already-visited in-neighbor `u` is a silent stuttering step
          have hst1 : atomicPTStep G k st =
              { st with inPtr := Function.update st.inPtr v (st.inPtr v + 1) } := by
            simp only [atomicPTStep, hlt, ↓reduceIte, ← hv_def, ← hrev_def, hin, idx, hu_getD, hqu]
          have hA1 : PhaseA G (atomicPTStep G k st) ps := by
            rw [hst1]
            refine ⟨hst1 ▸ hinv1, hA.list_eq, hA.list_nodup, hA.q_eq, hA.lab_eq, ?_,
              hA.out_fresh_zero, hA.out_fresh_active⟩
            intro w i hi hl; dsimp only at hi ⊢
            by_cases hwv : w = v
            · subst hwv; rw [Function.update_self] at hi
              by_cases hi_idx : i = idx
              · subst hi_idx; exact hqu
              · exact hA.in_done v i (by simp only [← hrev_def] at hi ⊢; omega) hl
            · rw [Function.update_of_ne hwv] at hi; exact hA.in_done w i hi hl
          obtain ⟨m, t, hm, ht, hlab⟩ := ih _ _ (by omega) hA1
          exact ⟨m + 1, t, by rwa [Function.iterate_succ_apply], ht,
            fun w => by rw [Function.iterate_succ_apply]; exact hlab w⟩
      · -- Case 2: all in-neighbors of `v` already visited; run `(G.adj v).length` out-scan steps
        -- followed by 1 pop step to match `polytreeStep_cons_none`
        have hin_eq : st.inPtr v = csrOffset revAdj (v.val + 1) := by
          have := hA.inv.in_bounds v; simp only [← hrev_def] at this; omega
        have hout_eq : st.outPtr v = csrOffset G.adj v.val + 0 := by
          rw [Nat.add_zero]; exact hA.out_fresh_active v (hps_list ▸ List.mem_cons_self)
        have hfind : ((csrAdjLists G hnodup).inList v).find? (fun x => (ps.q x).isNone) =
            none := by
          change (revAdj v).find? (fun x => (ps.q x).isNone) = none
          rw [List.find?_eq_none]
          intro x hx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          have hs := csrOffset_succ revAdj v.isLt; simp only [Fin.eta] at hs
          have hnz := hA.in_done v i (by simp only [← hrev_def, hin_eq]; omega) hi
          have hle := hA.inv.q_le (revAdj v)[i]
          rw [← hA.q_eq, decodeOpt_pos (Nat.pos_of_ne_zero hnz) hle]
          simp
        set d := (G.adj v).length
        obtain ⟨hs_h, hs_lt, hs_dv, hs_in, hs_lab, hs_out, hs_act, hs_q, hs_inv⟩ :=
          outScan_steps G hnodup hdag hk v d 0 st (Nat.zero_add d) hA.inv hlt hv_def.symm
            hin_eq hout_eq
        set stMid := (atomicPTStep G k)^[d] st
        have hrank_mid : atomicRank G stMid ≤ atomicRank G st := by
          have hmono : ∀ n, atomicRank G ((atomicPTStep G k)^[n] st) ≤ atomicRank G st := by
            intro n; induction n with
            | zero => exact le_rfl
            | succ n ihn =>
              rw [Function.iterate_succ_apply']
              have hinv_n : AtomicPTInv G k ((atomicPTStep G k)^[n] st) := by
                clear ihn
                induction n with
                | zero => exact hA.inv
                | succ n ihn' =>
                  rw [Function.iterate_succ_apply']
                  by_cases hl : ((atomicPTStep G k)^[n] st).head <
                      ((atomicPTStep G k)^[n] st).tail
                  · exact (atomicPTStep_preserves G hk ihn' hl).1
                  · simpa [atomicPTStep, hl] using ihn'
              by_cases hl : ((atomicPTStep G k)^[n] st).head <
                  ((atomicPTStep G k)^[n] st).tail
              · have := (atomicPTStep_preserves G hk hinv_n hl).2; omega
              · simpa [atomicPTStep, hl] using ihn
          exact hmono d
        have ⟨hinv_pop, hrank_pop⟩ := atomicPTStep_preserves G hk hs_inv hs_lt
        have hmid_in : ¬ stMid.inPtr v < csrOffset revAdj (v.val + 1) := by
          rw [hs_in, hin_eq]; omega
        have hmid_out : ¬ stMid.outPtr v < csrOffset G.adj (v.val + 1) := by
          rw [hs_out, Function.update_self]; omega
        have hpop_eq : atomicPTStep G k stMid =
            { stMid with
              head := stMid.head + 1
              lab := Function.update stMid.lab v (stMid.q v) } := by
          simp only [atomicPTStep, hs_lt, ↓reduceIte, hs_dv, ← hrev_def, hmid_in, hmid_out]
        have hvv_not : v ∉ G.adj v := fun h =>
          hdag.ne_of_adj ((csrDigraph_adj G v v).mpr h) rfl
        have hmid_qv : stMid.q v = st.q v := by
          have h := hs_q v; simpa [hvv_not] using h
        have hps1 := polytreeStep_cons_none (csrAdjLists G hnodup) hk hps_list hfind
        have hfilt_eq : (G.adj v).filter (fun u => decide (st.q u = 0)) =
            (G.adj v).filter (fun u => (ps.q u).isNone) := by
          refine List.filter_congr fun u _ => ?_
          rw [← hA.q_eq u]
          by_cases hu0 : st.q u = 0
          · simp [hu0, decodeOpt_zero]
          · simp [hu0, decodeOpt_pos (Nat.pos_of_ne_zero hu0) (hA.inv.q_le u)]
        have hA1 : PhaseA G (atomicPTStep G k stMid)
            (polytreeStep (csrAdjLists G hnodup) hk ps) := by
          rw [hpop_eq, hps1]
          have hnd_vr : (v :: rest).Nodup := hps_list ▸ hA.list_nodup
          rw [List.nodup_cons] at hnd_vr
          refine ⟨hpop_eq ▸ hinv_pop, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only
            have hcons := activeList_cons hs_lt
            rw [hs_act, hA.list_eq, hps_list, List.drop_zero, hfilt_eq, hs_dv] at hcons
            exact (List.cons.inj hcons).2.symm
          · dsimp only
            rw [List.nodup_append]
            refine ⟨hnd_vr.2, (hnodup v).filter _, fun x hx y hy heq => ?_⟩
            subst heq
            have hmem' : x ∈ activeList st := by
              rw [hA.list_eq, hps_list]; exact List.mem_cons_of_mem v hx
            simp only [activeList, List.mem_map, List.mem_range] at hmem'
            obtain ⟨i, hi, rfl⟩ := hmem'
            have hpos := hA.inv.active_q_pos (st.head + i) (by omega) (by omega)
            have hnone := (List.mem_filter.mp hy).2
            rw [← hA.q_eq, decodeOpt_pos hpos (hA.inv.q_le _)] at hnone
            simp at hnone
          · intro w; dsimp only
            rw [hs_q w, List.drop_zero]
            by_cases hw : w ∈ G.adj v
            · simp only [hw, ↓reduceIte, csrAdjLists]
              rw [← hA.q_eq v]
              exact decodeOpt_nextCyclic hk hqv_pos hqv_le
            · simp [hw, csrAdjLists, hA.q_eq w]
          · intro w; dsimp only
            by_cases hwv : w = v
            · subst hwv; rw [Function.update_self, Function.update_self, hmid_qv, hA.q_eq]
            · rw [Function.update_of_ne hwv, Function.update_of_ne hwv, hs_lab, hA.lab_eq]
          · intro w i hi hl; dsimp only at hi ⊢
            rw [hs_in] at hi
            have hprev := hA.in_done w i hi hl
            rw [hs_q]
            split_ifs
            · simp only [nextCyclic]; split_ifs <;> omega
            · exact hprev
          · intro w hw0; dsimp only at hw0 ⊢
            rw [hs_q w, List.drop_zero] at hw0
            have hw_not : w ∉ G.adj v := by
              intro hmem; simp only [hmem, ↓reduceIte, nextCyclic] at hw0
              split_ifs at hw0
            simp only [hw_not, ↓reduceIte] at hw0
            have hwv : w ≠ v := fun h => by subst h; omega
            rw [hs_out, Function.update_of_ne hwv]
            exact hA.out_fresh_zero w hw0
          · intro w hw; dsimp only at hw ⊢
            rw [List.mem_append] at hw
            have hwv : w ≠ v := by
              rintro rfl
              rcases hw with hrest | hnew
              · exact hnd_vr.1 hrest
              · exact hvv_not (List.mem_filter.mp hnew).1
            rw [hs_out, Function.update_of_ne hwv]
            rcases hw with hrest | hnew
            · exact hA.out_fresh_active w (hps_list ▸ List.mem_cons_of_mem v hrest)
            · have hq0 : st.q w = 0 := by
                have hnone := (List.mem_filter.mp hnew).2
                rw [← hA.q_eq w] at hnone
                by_contra hnz
                rw [decodeOpt_pos (Nat.pos_of_ne_zero hnz) (hA.inv.q_le w)] at hnone
                simp at hnone
              exact hA.out_fresh_zero w hq0
        obtain ⟨m, t, hm, ht, hlab⟩ := ih _ _ (by omega) hA1
        refine ⟨m + (d + 1), t + 1, ?_, by rwa [Function.iterate_succ_apply], fun w => ?_⟩
        · rw [Function.iterate_add_apply, Function.iterate_succ_apply']; exact hm
        · rw [Function.iterate_add_apply, Function.iterate_succ_apply',
            Function.iterate_succ_apply]
          exact hlab w
    · have hstop : st.head = st.tail := by have := hA.inv.head_le; omega
      have hnil : ps.list = [] := by
        rw [← hA.list_eq, activeList_eq_nil_iff hA.inv.head_le]; exact hstop
      exact ⟨0, 0, hstop, hnil, hA.lab_eq⟩

/-- **Semantic soundness of Algorithm 1 atomic deque**: on any duplicate-free CSR polytree `G`
(`0 < G.n`), decoding `polytreeWords (G, k)` produces `polytreeAllocation (csrAdjLists G hnodup)
⟨0, hN⟩ k`, hence a good and optimal allocation (**Theorem `thm:forests`**). -/
theorem polytreeWords_decode_isOptimal (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (hnodup : ∀ u : Fin G.n, (G.adj u).Nodup) (hT : IsPolytree (csrDigraph G))
    (hN : 0 < G.n) (k : ℕ) :
    let π : Allocation (Fin G.n) (Fin k) :=
      Allocation.ofLabeling fun v =>
        decodeOpt k ((polytreeWords (G, k))[v.val]'(by
          simp only [polytreeWords, hN, ↓reduceDIte]
          split_ifs <;> simp))
    π = polytreeAllocation (csrAdjLists G hnodup) ⟨0, hN⟩ k ∧
      IsGood (csrDigraph G) π ∧ IsOptimal (csrDigraph G) π := by
  dsimp only
  by_cases hk : 0 < k
  · have hA0 : PhaseA G (atomicPTInit G k hN) (polytreeInit ⟨0, hN⟩ k hk) := by
      refine ⟨atomicPTInit_inv G hk hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [activeList, atomicPTInit, polytreeInit_list]
      · rw [polytreeInit_list]; exact List.nodup_singleton _
      · intro w
        rw [polytreeInit_q]
        simp only [atomicPTInit]
        by_cases hw : w = ⟨0, hN⟩
        · subst hw; rw [Function.update_self, Function.update_self, decodeOpt_pos hk le_rfl]
        · rw [Function.update_of_ne hw, Function.update_of_ne hw, decodeOpt_zero]
      · intro w; rw [polytreeInit_label]; simp [atomicPTInit, decodeOpt_zero]
      · intro w i hi; simp [atomicPTInit] at hi
      · intro w _; rfl
      · intro w _; rfl
    obtain ⟨m, t, hm, ht, hlab⟩ := phaseA_simulates G hnodup hT.isDAG hk
      (atomicRank G (atomicPTInit G k hN)) _ _ le_rfl hA0
    have hatom_eq : (atomicPTStep G k)^[m] (atomicPTInit G k hN) = atomicPTFinal G k hN := by
      have hfix1 : ∀ d, (atomicPTStep G k)^[d] ((atomicPTStep G k)^[m] (atomicPTInit G k hN)) =
          (atomicPTStep G k)^[m] (atomicPTInit G k hN) := by
        intro d; induction d with
        | zero => rfl
        | succ d ih => rw [Function.iterate_succ_apply', ih]; simp [atomicPTStep, hm]
      have hfix2 : ∀ d, (atomicPTStep G k)^[d] (atomicPTFinal G k hN) = atomicPTFinal G k hN := by
        intro d; induction d with
        | zero => rfl
        | succ d ih =>
          rw [Function.iterate_succ_apply', ih]
          simp [atomicPTStep, atomicPT_terminates G hk hN]
      by_cases hle : m ≤ G.n + 2 * G.m
      · have h1 := hfix1 (G.n + 2 * G.m - m)
        rw [← Function.iterate_add_apply, show G.n + 2 * G.m - m + m = G.n + 2 * G.m by omega] at h1
        exact h1.symm
      · have h1 := hfix2 (m - (G.n + 2 * G.m))
        unfold atomicPTFinal at h1
        rw [← Function.iterate_add_apply,
          show m - (G.n + 2 * G.m) + (G.n + 2 * G.m) = m by omega] at h1
        exact h1
    have hiter_eq : ∀ n, polytreeIter (csrAdjLists G hnodup) hk ⟨0, hN⟩ n =
        (polytreeStep (csrAdjLists G hnodup) hk)^[n] (polytreeInit ⟨0, hN⟩ k hk) := by
      intro n; induction n with
      | zero => exact polytreeIter_zero _ _ _
      | succ n ih => rw [polytreeIter_succ, ih, Function.iterate_succ_apply']
    have hps_eq : (polytreeStep (csrAdjLists G hnodup) hk)^[t] (polytreeInit ⟨0, hN⟩ k hk) =
        polytreeIter (csrAdjLists G hnodup) hk ⟨0, hN⟩ (2 * Fintype.card (Fin G.n)) := by
      rw [hiter_eq]
      have hcomp := polytree_claim4_complete_allocation hT (csrAdjLists G hnodup) ⟨0, hN⟩ hk
      have hnil2 : ((polytreeStep (csrAdjLists G hnodup) hk)^[2 * Fintype.card (Fin G.n)]
          (polytreeInit ⟨0, hN⟩ k hk)).list = [] := hiter_eq _ ▸ hcomp.1
      have hfix1 : ∀ d, (polytreeStep (csrAdjLists G hnodup) hk)^[d]
          ((polytreeStep (csrAdjLists G hnodup) hk)^[t] (polytreeInit ⟨0, hN⟩ k hk)) =
          (polytreeStep (csrAdjLists G hnodup) hk)^[t] (polytreeInit ⟨0, hN⟩ k hk) := by
        intro d; induction d with
        | zero => rfl
        | succ d ih =>
          rw [Function.iterate_succ_apply', ih]
          exact polytreeStep_nil (csrAdjLists G hnodup) hk ht
      have hfix2 : ∀ d, (polytreeStep (csrAdjLists G hnodup) hk)^[d]
          ((polytreeStep (csrAdjLists G hnodup) hk)^[2 * Fintype.card (Fin G.n)]
            (polytreeInit ⟨0, hN⟩ k hk)) =
          (polytreeStep (csrAdjLists G hnodup) hk)^[2 * Fintype.card (Fin G.n)]
            (polytreeInit ⟨0, hN⟩ k hk) := by
        intro d; induction d with
        | zero => rfl
        | succ d ih =>
          rw [Function.iterate_succ_apply', ih]
          exact polytreeStep_nil (csrAdjLists G hnodup) hk hnil2
      by_cases hle : t ≤ 2 * Fintype.card (Fin G.n)
      · have h1 := hfix1 (2 * Fintype.card (Fin G.n) - t)
        rw [← Function.iterate_add_apply,
          show 2 * Fintype.card (Fin G.n) - t + t = 2 * Fintype.card (Fin G.n) by omega] at h1
        exact h1.symm
      · have h1 := hfix2 (t - 2 * Fintype.card (Fin G.n))
        rw [← Function.iterate_add_apply,
          show t - 2 * Fintype.card (Fin G.n) + 2 * Fintype.card (Fin G.n) = t by omega] at h1
        exact h1
    have heq : Allocation.ofLabeling (fun v : Fin G.n =>
        decodeOpt k ((polytreeWords (G, k))[v.val]'(by
          simp only [polytreeWords, hN, hk, ↓reduceDIte, ↓reduceIte, List.length_map,
            List.length_finRange]; exact v.isLt))) =
        polytreeAllocation (csrAdjLists G hnodup) ⟨0, hN⟩ k := by
      rw [← Allocation.ofLabeling_toLabeling (polytreeAllocation (csrAdjLists G hnodup) ⟨0, hN⟩ k)]
      congr 1; funext v
      rw [polytreeAllocation_toLabeling_of_pos (csrAdjLists G hnodup) ⟨0, hN⟩ hk]
      have hget : (polytreeWords (G, k))[v.val]'(by
          simp only [polytreeWords, hN, hk, ↓reduceDIte, ↓reduceIte, List.length_map,
            List.length_finRange]; exact v.isLt) =
          (atomicPTFinal G k hN).lab v := by
        simp [polytreeWords, hN, hk]
      rw [hget, ← hatom_eq, ← hps_eq]
      exact hlab v
    exact ⟨heq, heq ▸ polytreeAllocation_isGood hT (csrAdjLists G hnodup) ⟨0, hN⟩ k,
      heq ▸ polytreeAllocation_isOptimal hT (csrAdjLists G hnodup) ⟨0, hN⟩ k⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    have heq : Allocation.ofLabeling (fun v : Fin G.n =>
        decodeOpt 0 ((polytreeWords (G, 0))[v.val]'(by
          simp only [polytreeWords, hN, ↓reduceDIte, lt_self_iff_false, ↓reduceIte,
            List.length_replicate]; exact v.isLt))) =
        polytreeAllocation (csrAdjLists G hnodup) ⟨0, hN⟩ 0 := by
      ext i v; exact i.elim0
    exact ⟨heq, heq ▸ polytreeAllocation_isGood hT (csrAdjLists G hnodup) ⟨0, hN⟩ 0,
      heq ▸ polytreeAllocation_isOptimal hT (csrAdjLists G hnodup) ⟨0, hN⟩ 0⟩

end

end Papers.arxiv_2402_00921
