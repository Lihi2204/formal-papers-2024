module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Petruschka, "Fault-Equivalent Lowest
   Common Ancestors", arXiv:2411.11049, https://arxiv.org/abs/2411.11049. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import Papers.arxiv_2411_11049.LinearDP
import CslibFrontier.Tactic.Realize
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Linear-Time `O(n)` Word-RAM Instance, Program, and Realization Certificates

Concrete CSR input encoding (`FLCAInstance`), `Memory.Prog` definitions for the four linear-time
passes (BFS, marking, reverse bottom-up DP, forward top-down budget propagation), and `realize`
compilation certificates for Theorem 1(3) (first statement, `main.tex:195` & `main.tex:390`) of
Asaf Petruschka, *"Fault-Equivalent Lowest Common Ancestors"* (`arXiv:2411.11049`).

## Main definitions

* `Papers.arxiv_2411_11049.FLCAInstance`: concrete finite rooted tree, CSR adjacency list,
  marked vertex list, and fault parameter `f ≥ 1`, together with `encode` and `wordBound`.
-/

namespace Papers.arxiv_2411_11049

open SimpleGraph
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec

public section

/-- Concrete input instance for the `O(n)` Word-RAM FLCA algorithm: an `n`-vertex tree `T`
on `Fin n`, root `s`, CSR adjacency lists `adj`, an arbitrary nonempty duplicate-free marked
vertex list `markedList`, and a fault parameter `f ≥ 1`. -/
structure FLCAInstance where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Nonemptiness of the vertex set. -/
  hn : 0 < n
  /-- Undirected tree graph on `Fin n`. -/
  T : SimpleGraph (Fin n)
  /-- Tree proof. -/
  hT : T.IsTree
  /-- Root vertex `s`. -/
  s : Fin n
  /-- Duplicate-free adjacency list representation of `T`. -/
  adj : Fin n → List (Fin n)
  /-- Adjacency lists match `T.Adj`. -/
  mem_adj_iff : ∀ u v : Fin n, v ∈ adj u ↔ T.Adj u v
  /-- Each adjacency list has no duplicates. -/
  nodup_adj : ∀ u : Fin n, (adj u).Nodup
  /-- Unsorted duplicate-free list of marked vertices. -/
  markedList : List (Fin n)
  /-- The marked list is nonempty. -/
  markedList_ne_nil : markedList ≠ []
  /-- The marked list has no duplicates. -/
  markedList_nodup : markedList.Nodup
  /-- Fault parameter `f`. -/
  f : ℕ
  /-- `1 ≤ f`. -/
  hf : 1 ≤ f

namespace FLCAInstance

/-- The marked vertex finset of an `FLCAInstance`. -/
@[expose] def markedSet (inst : FLCAInstance) : Finset (Fin inst.n) :=
  inst.markedList.toFinset

/-- Membership in `markedSet` coincides with membership in `markedList`. -/
theorem mem_markedSet_iff (inst : FLCAInstance) {v : Fin inst.n} :
    v ∈ inst.markedSet ↔ v ∈ inst.markedList :=
  List.mem_toFinset

/-- The marked set of an `FLCAInstance` is nonempty. -/
theorem markedSet_nonempty (inst : FLCAInstance) : inst.markedSet.Nonempty := by
  obtain ⟨v, vs, h⟩ := List.exists_cons_of_ne_nil inst.markedList_ne_nil
  exact ⟨v, by simp [markedSet, h]⟩

/-- Prefix sum of adjacency-list lengths for CSR encoding. -/
@[expose] def csrOffset {n : ℕ} (adj : Fin n → List (Fin n)) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if h : i < n then (adj ⟨i, h⟩).length else 0

/-- Sum of adjacency list lengths equals `csrOffset adj n`. -/
theorem sum_adj_length_eq_csrOffset {n : ℕ} (adj : Fin n → List (Fin n)) :
    ∑ u : Fin n, (adj u).length = csrOffset adj n := by
  rw [csrOffset, ← Fin.sum_univ_eq_sum_range (fun i ↦ if h : i < n then (adj ⟨i, h⟩).length else 0)]
  exact Finset.sum_congr rfl fun u _ ↦ by simp [u.isLt]

/-- `csrOffset` at `0` is `0`. -/
@[simp]
theorem csrOffset_zero {n : ℕ} (adj : Fin n → List (Fin n)) : csrOffset adj 0 = 0 := by
  simp [csrOffset]

/-- Step equation for `csrOffset`. -/
theorem csrOffset_succ {n : ℕ} (adj : Fin n → List (Fin n)) {k : ℕ} (hk : k < n) :
    csrOffset adj (k + 1) = csrOffset adj k + (adj ⟨k, hk⟩).length := by
  simp [csrOffset, Finset.sum_range_succ, hk]

/-- Monotonicity of `csrOffset`. -/
theorem csrOffset_mono {n : ℕ} (adj : Fin n → List (Fin n)) {a b : ℕ} (hab : a ≤ b) :
    csrOffset adj a ≤ csrOffset adj b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hab)

/-- Total number of directed edges in a tree CSR equals `2 * (n - 1)`. -/
theorem csrOffset_total (inst : FLCAInstance) :
    csrOffset inst.adj inst.n = 2 * (inst.n - 1) := by
  classical
  have hsum_fin : csrOffset inst.adj inst.n = ∑ u : Fin inst.n, (inst.adj u).length := by
    rw [csrOffset, ← Fin.sum_univ_eq_sum_range (fun i ↦ if h : i < inst.n then
      (inst.adj ⟨i, h⟩).length else 0)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [u.isLt]
  have hdeg : ∀ u : Fin inst.n, (inst.adj u).length = inst.T.degree u := by
    intro u
    rw [← List.toFinset_card_of_nodup (inst.nodup_adj u), ← card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp [inst.mem_adj_iff]
  have htwice : ∑ u : Fin inst.n, inst.T.degree u = 2 * inst.T.edgeFinset.card :=
    sum_degrees_eq_twice_card_edges inst.T
  have hedges : inst.T.edgeFinset.card + 1 = inst.n := by
    have hcard := inst.hT.card_edgeFinset
    have hnat : Fintype.card (Fin inst.n) = inst.n := Fintype.card_fin inst.n
    omega
  rw [hsum_fin]
  simp_rw [hdeg]
  rw [htwice]
  omega

/-- Length of `markedList` is at most `n`. -/
theorem markedList_length_le (inst : FLCAInstance) : inst.markedList.length ≤ inst.n := by
  calc
    inst.markedList.length = inst.markedSet.card :=
      (List.toFinset_card_of_nodup inst.markedList_nodup).symm
    _ ≤ Fintype.card (Fin inst.n) := Finset.card_le_univ _
    _ = inst.n := Fintype.card_fin inst.n

/-- Flat CSR edge list of `inst`. -/
@[expose] def edgeWords (inst : FLCAInstance) : List ℕ :=
  (List.finRange inst.n).flatMap fun u ↦ (inst.adj u).map Fin.val

/-- Length of `edgeWords` equals `csrOffset inst.adj inst.n`. -/
theorem edgeWords_length (inst : FLCAInstance) :
    inst.edgeWords.length = csrOffset inst.adj inst.n := by
  suffices ∀ (k : ℕ) (hk : k ≤ inst.n),
      (((List.finRange inst.n).take k).flatMap fun u ↦ (inst.adj u).map Fin.val).length =
        csrOffset inst.adj k by
    have htake : (List.finRange inst.n).take inst.n = List.finRange inst.n :=
      List.take_of_length_le (by simp)
    simpa [edgeWords, htake] using this inst.n le_rfl
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have htake : (List.finRange inst.n).take (k + 1) =
        (List.finRange inst.n).take k ++ [⟨k, hk⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, List.flatMap_append, List.length_append, ih (Nat.le_of_succ_le hk),
      csrOffset_succ inst.adj hk]
    simp

/-- Indexing into `edgeWords` at `csrOffset u + j` recovers `(adj u)[j].val`. -/
theorem edgeWords_getElem (inst : FLCAInstance) (u : Fin inst.n) {j : ℕ}
    (hj : j < (inst.adj u).length) :
    inst.edgeWords[csrOffset inst.adj u.val + j]'(by
      rw [edgeWords_length]
      have h1 : csrOffset inst.adj (u.val + 1) ≤ csrOffset inst.adj inst.n :=
        csrOffset_mono inst.adj u.isLt
      rw [csrOffset_succ inst.adj u.isLt] at h1
      simp only [Fin.eta] at h1
      omega) = ((inst.adj u)[j]'hj).val := by
  have hsplit : List.finRange inst.n =
      (List.finRange inst.n).take u.val ++ [u] ++ (List.finRange inst.n).drop (u.val + 1) := by
    have h2 : (List.finRange inst.n).drop u.val =
        u :: (List.finRange inst.n).drop (u.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp)]
      simp
    calc
      List.finRange inst.n
        = (List.finRange inst.n).take u.val ++ (List.finRange inst.n).drop u.val :=
          (List.take_append_drop u.val (List.finRange inst.n)).symm
      _ = (List.finRange inst.n).take u.val ++ (u :: (List.finRange inst.n).drop (u.val + 1)) := by
          rw [h2]
      _ = (List.finRange inst.n).take u.val ++ [u] ++ (List.finRange inst.n).drop (u.val + 1) := by
          simp [List.append_assoc]
  have hpref_len :
      (((List.finRange inst.n).take u.val).flatMap fun v ↦ (inst.adj v).map Fin.val).length =
        csrOffset inst.adj u.val := by
    have hgen : ∀ (k : ℕ) (hk : k ≤ inst.n),
        (((List.finRange inst.n).take k).flatMap fun v ↦ (inst.adj v).map Fin.val).length =
          csrOffset inst.adj k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.take_succ_eq_append_getElem (by simp; omega), List.flatMap_append,
          List.length_append, ih (Nat.le_of_succ_le hk), csrOffset_succ inst.adj hk]
        simp
    exact hgen u.val u.isLt.le
  have hflat : inst.edgeWords =
      (((List.finRange inst.n).take u.val).flatMap fun v ↦ (inst.adj v).map Fin.val) ++
      ((inst.adj u).map Fin.val ++
        (((List.finRange inst.n).drop (u.val + 1)).flatMap fun v ↦ (inst.adj v).map Fin.val)) := by
    rw [edgeWords]
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_append]
    simp [List.append_assoc]
  simp only [hflat]
  rw [List.getElem_append_right (by omega)]
  have hsub : csrOffset inst.adj u.val + j -
      (((List.finRange inst.n).take u.val).flatMap
        fun v ↦ (inst.adj v).map Fin.val).length = j := by
    omega
  simp only [hsub]
  rw [List.getElem_append_left (by simp [hj])]
  simp

/-- Word-RAM input encoding of `inst`:
`[n, s, f, m] ++ off[0..n] ++ edgeWords ++ markedList`. -/
@[expose] def encode (inst : FLCAInstance) : List ℕ :=
  [inst.n, inst.s.val, inst.f, inst.markedList.length] ++
    (List.range (inst.n + 1)).map (csrOffset inst.adj) ++
    inst.edgeWords ++
    inst.markedList.map Fin.val

/-- Exact length of `inst.encode`. -/
theorem encode_length (inst : FLCAInstance) :
    inst.encode.length = 4 + (inst.n + 1) + 2 * (inst.n - 1) + inst.markedList.length := by
  simp only [encode, List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_range, edgeWords_length, csrOffset_total]

/-- Word-size envelope `max f (20 * n + 20)` (`w = O(log n + log f)`). -/
@[expose] def wordBound (inst : FLCAInstance) : ℕ :=
  max inst.f (20 * inst.n + 20)

/-- Every word in `inst.encode` and the encoding length itself fit in `w` bits when
`Fits w inst.wordBound`. -/
theorem inputFits_encode (inst : FLCAInstance) {w : ℕ} (hw : Fits w inst.wordBound) :
    InputFits w inst.encode := by
  have hm := inst.markedList_length_le
  have hlen : inst.encode.length ≤ inst.wordBound := by
    rw [encode_length, wordBound]
    have := inst.hn
    omega
  refine ⟨hw.of_le hlen, fun x hx ↦ ?_⟩
  simp only [encode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hx
  rcases hx with (((rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | hxE) | ⟨v, _, rfl⟩
  · exact hw.of_le (le_trans (by omega) (le_max_right _ _))
  · exact hw.of_le (le_trans (by have := inst.s.isLt; omega) (le_max_right _ _))
  · exact hw.of_le (le_max_left _ _)
  · exact hw.of_le (le_trans (by omega) (le_max_right _ _))
  · have hle : csrOffset inst.adj i ≤ csrOffset inst.adj inst.n :=
      csrOffset_mono inst.adj (by omega)
    rw [csrOffset_total] at hle
    exact hw.of_le (le_trans (by omega) (le_max_right _ _))
  · simp only [edgeWords, List.mem_flatMap, List.mem_map] at hxE
    obtain ⟨_, _, v, _, rfl⟩ := hxE
    exact hw.of_le (le_trans (by have := v.isLt; omega) (le_max_right _ _))
  · exact hw.of_le (le_trans (by have := v.isLt; omega) (le_max_right _ _))

end FLCAInstance

end

namespace LinearRAMInternal

public section


/-- Arguments for the inner BFS edge-relaxation loop. -/
structure BfsEdgeArgs where
  /-- Current BFS vertex `u`. -/
  u : ℕ
  /-- Base address of CSR neighbor array. -/
  edgeBase : ℕ
  /-- Base address of BFS queue array. -/
  bQueue : ℕ
  /-- Base address of parent array. -/
  bParent : ℕ
  /-- Base address of visited-flag array. -/
  bVis : ℕ

/-- Word encoding for `BfsEdgeArgs`. -/
word_enc_structure encBfsEdgeArgs : BfsEdgeArgs where
  u : wordWords, edgeBase : wordWords, bQueue : wordWords, bParent : wordWords, bVis : wordWords

private local instance instWordEncodingBfsEdgeArgs : WordEncoding BfsEdgeArgs := ⟨5, encBfsEdgeArgs⟩

/-- Arguments for the outer BFS node loop. -/
structure BfsArgs where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Base address of CSR offset array. -/
  offBase : ℕ
  /-- Base address of CSR neighbor array. -/
  edgeBase : ℕ
  /-- Base address of BFS queue array. -/
  bQueue : ℕ
  /-- Base address of parent array. -/
  bParent : ℕ
  /-- Base address of visited-flag array. -/
  bVis : ℕ

/-- Word encoding for `BfsArgs`. -/
word_enc_structure encBfsArgs : BfsArgs where
  n : wordWords, offBase : wordWords, edgeBase : wordWords,
  bQueue : wordWords, bParent : wordWords, bVis : wordWords

private local instance instWordEncodingBfsArgs : WordEncoding BfsArgs := ⟨6, encBfsArgs⟩

/-- Arguments for marking the query set `M`. -/
structure MarkArgs where
  /-- Base address of input marked-vertex list. -/
  markedBase : ℕ
  /-- Base address of `inM` indicator array. -/
  bInM : ℕ

/-- Word encoding for `MarkArgs`. -/
word_enc_structure encMarkArgs : MarkArgs where
  markedBase : wordWords, bInM : wordWords

private local instance instWordEncodingMarkArgs : WordEncoding MarkArgs := ⟨2, encMarkArgs⟩

/-- Arguments for the reverse-BFS bottom-up DP pass. -/
structure BottomUpArgs where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Root vertex `s`. -/
  s : ℕ
  /-- Base address of BFS queue array. -/
  bQueue : ℕ
  /-- Base address of parent array. -/
  bParent : ℕ
  /-- Base address of `inM` indicator array. -/
  bInM : ℕ
  /-- Base address of active-child count array. -/
  bActive : ℕ
  /-- Base address of `hasM` indicator array. -/
  bHasM : ℕ

/-- Word encoding for `BottomUpArgs`. -/
word_enc_structure encBottomUpArgs : BottomUpArgs where
  n : wordWords, s : wordWords, bQueue : wordWords, bParent : wordWords,
  bInM : wordWords, bActive : wordWords, bHasM : wordWords

private local instance instWordEncodingBottomUpArgs : WordEncoding BottomUpArgs :=
  ⟨7, encBottomUpArgs⟩

/-- Arguments for the forward-BFS top-down budget propagation pass. -/
structure TopDownArgs where
  /-- Root vertex `s`. -/
  s : ℕ
  /-- Fault parameter `f`. -/
  f : ℕ
  /-- Base address of BFS queue array. -/
  bQueue : ℕ
  /-- Base address of parent array. -/
  bParent : ℕ
  /-- Base address of `inM` indicator array. -/
  bInM : ℕ
  /-- Base address of active-child count array. -/
  bActive : ℕ
  /-- Base address of `hasM` indicator array. -/
  bHasM : ℕ
  /-- Base address of passed-budget array. -/
  bPass : ℕ
  /-- Base address of output buffer. -/
  bOut : ℕ

/-- Word encoding for `TopDownArgs`. -/
word_enc_structure encTopDownArgs : TopDownArgs where
  s : wordWords, f : wordWords, bQueue : wordWords, bParent : wordWords,
  bInM : wordWords, bActive : wordWords, bHasM : wordWords, bPass : wordWords, bOut : wordWords

private local instance instWordEncodingTopDownArgs : WordEncoding TopDownArgs := ⟨9, encTopDownArgs⟩

/-- Top-level arguments for the linear-time FLCA driver `flcaLinearProg`. -/
structure MainArgs where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Root vertex `s`. -/
  s : ℕ
  /-- Fault parameter `f`. -/
  f : ℕ
  /-- Cardinality `|M|`. -/
  m : ℕ

/-- Word encoding for `MainArgs`. -/
word_enc_structure encMainArgs : MainArgs where
  n : wordWords, s : wordWords, f : wordWords, m : wordWords

private local instance instWordEncodingMainArgs : WordEncoding MainArgs := ⟨4, encMainArgs⟩

/-- Word encoding for pairs of natural numbers. -/
abbrev NatPairEnc : (ℕ × ℕ) ↪ (Fin 2 → ℕ) :=
  appendWords wordWords wordWords

private local instance instWordEncodingNatPair : WordEncoding (ℕ × ℕ) := ⟨2, NatPairEnc⟩

/-! #### Phase 1: BFS from `s` -/

/-- One edge-relaxation step of BFS from `a.u`. -/
@[expose] def bfsEdgeStep (x : BfsEdgeArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let a := x.1
  let idx := x.2.1
  let tail := x.2.2
  let v ← Memory.read (a.edgeBase + idx)
  let vis ← Memory.read (a.bVis + v)
  if vis = 0 then
    Memory.write (a.bVis + v) 1
    Memory.write (a.bParent + v) a.u
    Memory.write (a.bQueue + tail) v
    pure (idx + 1, tail + 1)
  else
    pure (idx + 1, tail)

/-- Word-width safety predicate for `bfsEdgeStep`. -/
abbrev BfsEdgeStepSafe (w : ℕ) (x : BfsEdgeArgs × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let a := x.1
  let idx := x.2.1
  let tail := x.2.2
  let v := s.mem (a.edgeBase + idx)
  Fits w 1 ∧ Fits w (a.edgeBase + idx) ∧ Fits w (a.bVis + v) ∧
    Fits w (a.bParent + v) ∧ Fits w (a.bQueue + tail) ∧
    Fits w (idx + 1) ∧ Fits w (tail + 1)

theorem bfsEdgeStepSafe_mk {w : ℕ} {a : BfsEdgeArgs} {idx tail : ℕ} {s : Memory.State}
    (h1 : Fits w 1) (he : Fits w (a.edgeBase + idx))
    (hv : Fits w (a.bVis + s.mem (a.edgeBase + idx)))
    (hp : Fits w (a.bParent + s.mem (a.edgeBase + idx)))
    (hq : Fits w (a.bQueue + tail)) (hi : Fits w (idx + 1)) (ht : Fits w (tail + 1)) :
    BfsEdgeStepSafe w (a, (idx, tail)) s :=
  ⟨h1, he, hv, hp, hq, hi, ht⟩

private lemma memoryCost_bind_eq {α β : Type} (p : Memory.Prog α) (f : α → Memory.Prog β)
    (s : Memory.State) :
    memoryCost (p >>= f) s =
      memoryCost p s +
        memoryCost (f ((Memory.spec 0).clientResult s p)) ((Memory.spec 0).clientState s p) :=
  memoryCost_bind p f s

private lemma clientState_bind_read {β : Type} (s : Memory.State) (addr : ℕ)
    (f : ℕ → Memory.Prog β) :
    (Memory.spec 0).clientState s (Memory.read addr >>= f) =
      (Memory.spec 0).clientState s (f (s.mem addr)) := by
  rw [clientState_bind (D := Memory.spec 0), clientState_read, clientResult_read]

private lemma clientState_bind_write {β : Type} (s : Memory.State) (addr val : ℕ)
    (f : Unit → Memory.Prog β) :
    (Memory.spec 0).clientState s (Memory.write addr val >>= f) =
      (Memory.spec 0).clientState ⟨Function.update s.mem addr val, s.frontier⟩ (f ()) := by
  rw [clientState_bind (D := Memory.spec 0), clientState_write]

private lemma clientResult_bind_read {β : Type} (s : Memory.State) (addr : ℕ)
    (f : ℕ → Memory.Prog β) :
    (Memory.spec 0).clientResult s (Memory.read addr >>= f) =
      (Memory.spec 0).clientResult s (f (s.mem addr)) := by
  rw [clientResult_bind (D := Memory.spec 0), clientState_read, clientResult_read]

private lemma clientResult_bind_write {β : Type} (s : Memory.State) (addr val : ℕ)
    (f : Unit → Memory.Prog β) :
    (Memory.spec 0).clientResult s (Memory.write addr val >>= f) =
      (Memory.spec 0).clientResult ⟨Function.update s.mem addr val, s.frontier⟩ (f ()) := by
  rw [clientResult_bind (D := Memory.spec 0), clientState_write]

private lemma validHistory_read_bind {β : Type} {w : ℕ} {s : Memory.State} {addr : ℕ}
    {f : ℕ → Memory.Prog β} (hfr : addr < s.frontier)
    (hf : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (f (s.mem addr)))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (Memory.read addr >>= f)) := by
  rw [clientHistory_bind, validHistory_append]
  refine ⟨⟨hfr, trivial⟩, ?_⟩
  rw [clientState_read, clientResult_read]; exact hf

private lemma validHistory_write_bind {β : Type} {w : ℕ} {s : Memory.State} {addr val : ℕ}
    {f : Unit → Memory.Prog β} (hfr : addr < s.frontier) (hval : Fits w val)
    (hf : (Memory.spec w).ValidHistory ⟨Function.update s.mem addr val, s.frontier⟩
      ((Memory.spec w).clientHistory ⟨Function.update s.mem addr val, s.frontier⟩ (f ()))) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (Memory.write addr val >>= f)) := by
  rw [clientHistory_bind, validHistory_append]
  refine ⟨⟨⟨hfr, hval⟩, trivial⟩, ?_⟩
  rw [clientState_write]; exact hf

private lemma memCost_read_bind {β : Type} (s : Memory.State) (addr : ℕ)
    (f : ℕ → Memory.Prog β) :
    memoryCost (Memory.read addr >>= f) s = 1 + memoryCost (f (s.mem addr)) s := by
  rw [memoryCost_bind_eq, memoryCost_read, clientResult_read, clientState_read]

private lemma memCost_write_bind {β : Type} (s : Memory.State) (addr val : ℕ)
    (f : Unit → Memory.Prog β) :
    memoryCost (Memory.write addr val >>= f) s =
      1 + memoryCost (f ()) ⟨Function.update s.mem addr val, s.frontier⟩ := by
  rw [memoryCost_bind_eq, memoryCost_write, clientState_write]

theorem bfsEdgeStep_visited_spec {w : ℕ} {a : BfsEdgeArgs} {idx tail v : ℕ} {s : Memory.State}
    (hv : s.mem (a.edgeBase + idx) = v) (hvis : s.mem (a.bVis + v) ≠ 0)
    (he_fr : a.edgeBase + idx < s.frontier) (hv_fr : a.bVis + v < s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (bfsEdgeStep (a, (idx, tail)))) ∧
    (Memory.spec 0).clientState s (bfsEdgeStep (a, (idx, tail))) = s ∧
    (Memory.spec 0).clientResult s (bfsEdgeStep (a, (idx, tail))) = (idx + 1, tail) ∧
    memoryCost (bfsEdgeStep (a, (idx, tail))) s ≤ 5 := by
  dsimp only [bfsEdgeStep]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_read_bind he_fr ?_; rw [hv]
    refine validHistory_read_bind hv_fr ?_; simp only [hvis, ↓reduceIte]
    exact validHistory_pure w s _
  · rw [clientState_bind_read, hv, clientState_bind_read]
    simp only [hvis, ↓reduceIte]; rw [clientState_pure]
  · rw [clientResult_bind_read, hv, clientResult_bind_read]
    simp only [hvis, ↓reduceIte]; rw [clientResult_pure]
  · rw [memCost_read_bind, hv, memCost_read_bind]
    simp only [hvis, ↓reduceIte]; rw [memoryCost_pure]; omega

theorem bfsEdgeStep_unvisited_spec {w : ℕ} {a : BfsEdgeArgs} {idx tail v : ℕ} {s : Memory.State}
    (hv : s.mem (a.edgeBase + idx) = v) (hvis : s.mem (a.bVis + v) = 0)
    (he_fr : a.edgeBase + idx < s.frontier) (hv_fr : a.bVis + v < s.frontier)
    (hp_fr : a.bParent + v < s.frontier) (hq_fr : a.bQueue + tail < s.frontier)
    (h1 : Fits w 1) (hu : Fits w a.u) (hfv : Fits w v) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (bfsEdgeStep (a, (idx, tail)))) ∧
    (Memory.spec 0).clientState s (bfsEdgeStep (a, (idx, tail))) =
      ⟨Function.update (Function.update (Function.update s.mem (a.bVis + v) 1)
        (a.bParent + v) a.u) (a.bQueue + tail) v, s.frontier⟩ ∧
    (Memory.spec 0).clientResult s (bfsEdgeStep (a, (idx, tail))) = (idx + 1, tail + 1) ∧
    memoryCost (bfsEdgeStep (a, (idx, tail))) s ≤ 5 := by
  dsimp only [bfsEdgeStep]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_read_bind he_fr ?_; rw [hv]
    refine validHistory_read_bind hv_fr ?_; rw [hvis]; simp only [↓reduceIte]
    refine validHistory_write_bind hv_fr h1 ?_
    refine validHistory_write_bind hp_fr hu ?_
    exact validHistory_write_bind hq_fr hfv (validHistory_pure w _ _)
  · rw [clientState_bind_read, hv, clientState_bind_read, hvis]
    simp only [↓reduceIte]
    rw [clientState_bind_write, clientState_bind_write, clientState_bind_write, clientState_pure]
  · rw [clientResult_bind_read, hv, clientResult_bind_read, hvis]
    simp only [↓reduceIte]
    rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_pure]
  · rw [memCost_read_bind, hv, memCost_read_bind, hvis]
    simp only [↓reduceIte]
    rw [memCost_write_bind, memCost_write_bind, memCost_write_bind, memoryCost_pure]

theorem bfsEdgeStep_realizes :
    Realizes .exact bfsEdgeStep (appendWords encBfsEdgeArgs NatPairEnc) NatPairEnc
      BfsEdgeStepSafe (fun _ _ ↦ 0) := by
  unfold bfsEdgeStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _, _, _, _⟩
    assumption

/-- One outer BFS vertex-expansion step. -/
@[expose] def bfsNodeStep (x : BfsArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let a := x.1
  let head := x.2.1
  let tail := x.2.2
  let u ← Memory.read (a.bQueue + head)
  let lo ← Memory.read (a.offBase + u)
  let hi ← Memory.read (a.offBase + u + 1)
  let res ← iterate bfsEdgeStep ⟨u, a.edgeBase, a.bQueue, a.bParent, a.bVis⟩ (hi - lo) (lo, tail)
  pure (head + 1, res.2)

/-- Work function (number of incident edges scanned) for `bfsNodeStep`. -/
abbrev BfsNodeStepWork (x : BfsArgs × (ℕ × ℕ)) (s : Memory.State) : ℕ :=
  let a := x.1
  let u := s.mem (a.bQueue + x.2.1)
  s.mem (a.offBase + u + 1) - s.mem (a.offBase + u)

/-- Word-width safety predicate for `bfsNodeStep`. -/
abbrev BfsNodeStepSafe (w : ℕ) (x : BfsArgs × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let a := x.1
  let head := x.2.1
  let tail := x.2.2
  let u := s.mem (a.bQueue + head)
  let lo := s.mem (a.offBase + u)
  let hi := s.mem (a.offBase + u + 1)
  lo ≤ hi ∧ Fits w 1 ∧ Fits w (a.bQueue + head) ∧ Fits w (a.offBase + u) ∧
    Fits w (a.offBase + u + 1) ∧ Fits w (head + 1) ∧
    iterationSafe bfsEdgeStep BfsEdgeStepSafe w
      ⟨u, a.edgeBase, a.bQueue, a.bParent, a.bVis⟩ (hi - lo) (lo, tail) s

theorem bfsNodeStepWork_eq (a : BfsArgs) (head tail : ℕ) (s : Memory.State) :
    BfsNodeStepWork (a, (head, tail)) s =
      s.mem (a.offBase + s.mem (a.bQueue + head) + 1) -
        s.mem (a.offBase + s.mem (a.bQueue + head)) := rfl

theorem bfsNodeStepSafe_mk {w : ℕ} {a : BfsArgs} {head tail u lo hi : ℕ} {s : Memory.State}
    (hu : s.mem (a.bQueue + head) = u) (hlo : s.mem (a.offBase + u) = lo)
    (hhi : s.mem (a.offBase + u + 1) = hi)
    (hle : lo ≤ hi) (h1 : Fits w 1) (hq : Fits w (a.bQueue + head))
    (ho1 : Fits w (a.offBase + u)) (ho2 : Fits w (a.offBase + u + 1)) (hh : Fits w (head + 1))
    (hedge : iterationSafe bfsEdgeStep BfsEdgeStepSafe w
      ⟨u, a.edgeBase, a.bQueue, a.bParent, a.bVis⟩ (hi - lo) (lo, tail) s) :
    BfsNodeStepSafe w (a, (head, tail)) s := by
  dsimp only [BfsNodeStepSafe]; rw [hu, hlo, hhi]; exact ⟨hle, h1, hq, ho1, ho2, hh, hedge⟩

theorem bfsNodeStep_exec {w : ℕ} {a : BfsArgs} {head tail u lo hi : ℕ} {s : Memory.State}
    (hu : s.mem (a.bQueue + head) = u) (hlo : s.mem (a.offBase + u) = lo)
    (hhi : s.mem (a.offBase + u + 1) = hi)
    (hq_fr : a.bQueue + head < s.frontier) (ho1_fr : a.offBase + u < s.frontier)
    (ho2_fr : a.offBase + u + 1 < s.frontier)
    (hedge_vh : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
      (iterate bfsEdgeStep ⟨u, a.edgeBase, a.bQueue, a.bParent, a.bVis⟩ (hi - lo) (lo, tail)))) :
    let inner :=
      iterate bfsEdgeStep ⟨u, a.edgeBase, a.bQueue, a.bParent, a.bVis⟩ (hi - lo) (lo, tail)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (bfsNodeStep (a, (head, tail)))) ∧
    (Memory.spec 0).clientState s (bfsNodeStep (a, (head, tail))) =
      (Memory.spec 0).clientState s inner ∧
    (Memory.spec 0).clientResult s (bfsNodeStep (a, (head, tail))) =
      (head + 1, ((Memory.spec 0).clientResult s inner).2) ∧
    memoryCost (bfsNodeStep (a, (head, tail))) s = 3 + memoryCost inner s := by
  dsimp only [bfsNodeStep]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_read_bind hq_fr ?_; rw [hu]
    refine validHistory_read_bind ho1_fr ?_; rw [hlo]
    refine validHistory_read_bind ho2_fr ?_; rw [hhi]
    rw [clientHistory_bind, validHistory_append]
    exact ⟨hedge_vh, trivial⟩
  · rw [clientState_bind_read, hu, clientState_bind_read, hlo, clientState_bind_read, hhi,
      clientState_bind (D := Memory.spec 0), clientState_pure]
  · rw [clientResult_bind_read, hu, clientResult_bind_read, hlo, clientResult_bind_read, hhi,
      clientResult_bind (D := Memory.spec 0), clientResult_pure]
  · rw [memCost_read_bind, hu, memCost_read_bind, hlo, memCost_read_bind, hhi,
      memoryCost_bind_eq, memoryCost_pure]; omega

theorem bfsNodeStep_realizes :
    Realizes .exact bfsNodeStep (appendWords encBfsArgs NatPairEnc) NatPairEnc
      BfsNodeStepSafe BfsNodeStepWork := by
  unfold bfsNodeStep
  realize [bfsEdgeStep_realizes]
  all_goals
    rcases h with ⟨_, _, _, _, _, _, hsafe⟩
    first | assumption | exact iterationSafe_imp hsafe (fun _ ↦ rfl) fun _ _ hs ↦ hs

/-! #### Phase 2: Mark `M` -/

/-- One marking step recording `M[j]` in the `bInM` indicator array. -/
@[expose] def markStep (x : MarkArgs × ℕ) : Memory.Prog ℕ := do
  let a := x.1
  let j := x.2
  let v ← Memory.read (a.markedBase + j)
  Memory.write (a.bInM + v) 1
  pure (j + 1)

/-- Word-width safety predicate for `markStep`. -/
abbrev MarkStepSafe (w : ℕ) (x : MarkArgs × ℕ) (s : Memory.State) : Prop :=
  let a := x.1
  let j := x.2
  Fits w 1 ∧ Fits w (a.markedBase + j) ∧ Fits w (a.bInM + s.mem (a.markedBase + j)) ∧
    Fits w (j + 1)

theorem markStepSafe_mk {w : ℕ} {a : MarkArgs} {j v : ℕ} {s : Memory.State}
    (hv : s.mem (a.markedBase + j) = v)
    (h1 : Fits w 1) (hm : Fits w (a.markedBase + j)) (hi : Fits w (a.bInM + v))
    (hj : Fits w (j + 1)) : MarkStepSafe w (a, j) s := by
  dsimp only [MarkStepSafe]; rw [hv]; exact ⟨h1, hm, hi, hj⟩

theorem markStep_exec {w : ℕ} {a : MarkArgs} {j v : ℕ} {s : Memory.State}
    (hv : s.mem (a.markedBase + j) = v)
    (hm_fr : a.markedBase + j < s.frontier) (hi_fr : a.bInM + v < s.frontier) (h1 : Fits w 1) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (markStep (a, j))) ∧
    (Memory.spec 0).clientState s (markStep (a, j)) =
      ⟨Function.update s.mem (a.bInM + v) 1, s.frontier⟩ ∧
    (Memory.spec 0).clientResult s (markStep (a, j)) = j + 1 ∧
    memoryCost (markStep (a, j)) s ≤ 2 := by
  dsimp only [markStep]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_read_bind hm_fr ?_; rw [hv]
    exact validHistory_write_bind hi_fr h1 (validHistory_pure w _ _)
  · rw [clientState_bind_read, hv, clientState_bind_write, clientState_pure]
  · rw [clientResult_bind_read, hv, clientResult_bind_write, clientResult_pure]
  · rw [memCost_read_bind, hv, memCost_write_bind, memoryCost_pure]

theorem markStep_realizes :
    Realizes .exact markStep (appendWords encMarkArgs wordWords) wordWords
      MarkStepSafe (fun _ _ ↦ 0) := by
  unfold markStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _⟩
    assumption

/-! #### Phase 3: Reverse Bottom-Up DP -/

/-- One reverse-BFS step computing `dpHasM` and `dpActiveCnt`. -/
@[expose] def bottomUpStep (x : BottomUpArgs × ℕ) : Memory.Prog ℕ := do
  let a := x.1
  let k := x.2
  let i := a.n - (k + 1)
  let v ← Memory.read (a.bQueue + i)
  let im ← Memory.read (a.bInM + v)
  let ac ← Memory.read (a.bActive + v)
  if im = 1 ∨ 0 < ac then
    Memory.write (a.bHasM + v) 1
    if v ≠ a.s then
      let p ← Memory.read (a.bParent + v)
      let cp ← Memory.read (a.bActive + p)
      Memory.write (a.bActive + p) (cp + 1)
      pure (k + 1)
    else
      pure (k + 1)
  else
    pure (k + 1)

/-- Word-width safety predicate for `bottomUpStep`. -/
abbrev BottomUpStepSafe (w : ℕ) (x : BottomUpArgs × ℕ) (s : Memory.State) : Prop :=
  let a := x.1
  let k := x.2
  let i := a.n - (k + 1)
  let v := s.mem (a.bQueue + i)
  let p := s.mem (a.bParent + v)
  k + 1 ≤ a.n ∧ Fits w 1 ∧ Fits w (a.bQueue + i) ∧ Fits w (a.bInM + v) ∧
    Fits w (a.bActive + v) ∧ Fits w (a.bHasM + v) ∧ Fits w (a.bParent + v) ∧
    Fits w (a.bActive + p) ∧ Fits w (s.mem (a.bActive + p) + 1) ∧ Fits w (k + 1) ∧
    a.bHasM + v ≠ a.bParent + v ∧ a.bHasM + v ≠ a.bActive + p

theorem bottomUpStep_realizes :
    Realizes .exact bottomUpStep (appendWords encBottomUpArgs wordWords) wordWords
      BottomUpStepSafe (fun _ _ ↦ 0) := by
  unfold bottomUpStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hne1, hne2⟩
    try simp only [Function.update_of_ne hne1.symm, Function.update_of_ne hne2.symm]
    assumption

/-! #### Phase 4: Forward Top-Down Budget Propagation and Output -/

/-- One forward-BFS step propagating budgets and emitting `FLCA(M, f)`. -/
@[expose] def topDownStep (x : TopDownArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let a := x.1
  let i := x.2.1
  let outLen := x.2.2
  let v ← Memory.read (a.bQueue + i)
  let hm ← Memory.read (a.bHasM + v)
  let b ←
    if v = a.s then
      pure a.f
    else if hm = 1 then
      let p ← Memory.read (a.bParent + v)
      Memory.read (a.bPass + p)
    else
      pure 0
  if 0 < b then
    let im ← Memory.read (a.bInM + v)
    let ac ← Memory.read (a.bActive + v)
    if im = 1 then
      Memory.write (a.bOut + 1 + outLen) v
      pure (i + 1, outLen + 1)
    else if ac = 1 then
      Memory.write (a.bPass + v) b
      pure (i + 1, outLen)
    else if b < ac then
      Memory.write (a.bOut + 1 + outLen) v
      pure (i + 1, outLen + 1)
    else
      Memory.write (a.bPass + v) (b - (ac - 1))
      pure (i + 1, outLen)
  else
    pure (i + 1, outLen)

/-- Word-width safety predicate for `topDownStep`. -/
abbrev TopDownStepSafe (w : ℕ) (x : TopDownArgs × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let a := x.1
  let i := x.2.1
  let outLen := x.2.2
  let v := s.mem (a.bQueue + i)
  let p := s.mem (a.bParent + v)
  let ac := s.mem (a.bActive + v)
  let b := if v = a.s then a.f else if s.mem (a.bHasM + v) = 1 then s.mem (a.bPass + p) else 0
  Fits w 1 ∧ Fits w (a.bQueue + i) ∧ Fits w (a.bHasM + v) ∧ Fits w (a.bParent + v) ∧
    Fits w (a.bPass + p) ∧ Fits w (a.bInM + v) ∧ Fits w (a.bActive + v) ∧
    Fits w (a.bPass + v) ∧ Fits w (a.bOut + 1 + outLen) ∧ Fits w (i + 1) ∧
    Fits w (outLen + 1) ∧
    (0 < b → s.mem (a.bInM + v) ≠ 1 → ac ≠ 1 → ¬ b < ac → 1 ≤ ac ∧ ac - 1 ≤ b)

theorem topDownStep_realizes :
    Realizes .exact topDownStep (appendWords encTopDownArgs NatPairEnc) NatPairEnc
      TopDownStepSafe (fun _ _ ↦ 0) := by
  unfold topDownStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, hsub⟩
    first
      | assumption
      | omega
      | simp_all only [↓reduceIte, ne_eq, not_false_eq_true, forall_const]

/-! #### Full Four-Phase `Memory.Prog` Driver -/

/-- Full four-phase linear-time FLCA Word-RAM driver program. -/
@[expose] def flcaLinearProg (a : MainArgs) : Memory.Prog ℕ := do
  let offBase := 5
  let edgeBase := a.n + 6
  let edgeCount ← Memory.read (offBase + a.n)
  let markedBase := edgeBase + edgeCount
  let base ← Memory.alloc (8 * a.n + 1)
  let bQueue := base
  let bParent := base + a.n
  let bVis := base + 2 * a.n
  let bInM := base + 3 * a.n
  let bActive := base + 4 * a.n
  let bHasM := base + 5 * a.n
  let bPass := base + 6 * a.n
  let bOut := base + 7 * a.n
  Memory.write (bVis + a.s) 1
  Memory.write (bParent + a.s) a.s
  Memory.write bQueue a.s
  let _ ← iterate bfsNodeStep ⟨a.n, offBase, edgeBase, bQueue, bParent, bVis⟩ a.n (0, 1)
  let _ ← iterate markStep ⟨markedBase, bInM⟩ a.m 0
  let _ ← iterate bottomUpStep ⟨a.n, a.s, bQueue, bParent, bInM, bActive, bHasM⟩ a.n 0
  let res ← iterate topDownStep
    ⟨a.s, a.f, bQueue, bParent, bInM, bActive, bHasM, bPass, bOut⟩ a.n (0, 0)
  Memory.write bOut res.2
  pure bOut

/-- Total work bound for `flcaLinearProg`. -/
abbrev FlcaLinearWork (a : MainArgs) (s₀ : Memory.State) : ℕ :=
  let base := s₀.frontier
  let bQueue := base
  let bParent := base + a.n
  let bVis := base + 2 * a.n
  let s_alloc : Memory.State := ⟨clear s₀.mem base (8 * a.n + 1), base + (8 * a.n + 1)⟩
  let s_init : Memory.State :=
    ⟨Function.update (Function.update (Function.update s_alloc.mem (bVis + a.s) 1)
      (bParent + a.s) a.s) bQueue a.s, s_alloc.frontier⟩
  iterationWork bfsNodeStep BfsNodeStepWork
    ⟨a.n, 5, a.n + 6, bQueue, bParent, bVis⟩ a.n (0, 1) s_init +
    a.m + a.n + a.n

/-- Word-width safety predicate for `flcaLinearProg`. -/
abbrev FlcaLinearSafe (w : ℕ) (a : MainArgs) (s₀ : Memory.State) : Prop :=
  let edgeCount := s₀.mem (5 + a.n)
  let markedBase := a.n + 6 + edgeCount
  let base := s₀.frontier
  let bQueue := base
  let bParent := base + a.n
  let bVis := base + 2 * a.n
  let bInM := base + 3 * a.n
  let bActive := base + 4 * a.n
  let bHasM := base + 5 * a.n
  let bPass := base + 6 * a.n
  let bOut := base + 7 * a.n
  let s_alloc : Memory.State := ⟨clear s₀.mem base (8 * a.n + 1), base + (8 * a.n + 1)⟩
  let s_init : Memory.State :=
    ⟨Function.update (Function.update (Function.update s_alloc.mem (bVis + a.s) 1)
      (bParent + a.s) a.s) bQueue a.s, s_alloc.frontier⟩
  let s_bfs := (Memory.spec 0).clientState s_init
    (iterate bfsNodeStep ⟨a.n, 5, a.n + 6, bQueue, bParent, bVis⟩ a.n (0, 1))
  let s_mark := (Memory.spec 0).clientState s_bfs
    (iterate markStep ⟨markedBase, bInM⟩ a.m 0)
  let s_bu := (Memory.spec 0).clientState s_mark
    (iterate bottomUpStep ⟨a.n, a.s, bQueue, bParent, bInM, bActive, bHasM⟩ a.n 0)
  Fits w 8 ∧ Fits w (5 + a.n) ∧ Fits w (a.n + 6 + edgeCount) ∧
    Fits w (8 * a.n + 1) ∧ Fits w (base + (8 * a.n + 1)) ∧
    Fits w (bVis + a.s) ∧ Fits w (bParent + a.s) ∧
    iterationSafe bfsNodeStep BfsNodeStepSafe w
      ⟨a.n, 5, a.n + 6, bQueue, bParent, bVis⟩ a.n (0, 1) s_init ∧
    iterationSafe markStep MarkStepSafe w ⟨markedBase, bInM⟩ a.m 0 s_bfs ∧
    iterationSafe bottomUpStep BottomUpStepSafe w
      ⟨a.n, a.s, bQueue, bParent, bInM, bActive, bHasM⟩ a.n 0 s_mark ∧
    iterationSafe topDownStep TopDownStepSafe w
      ⟨a.s, a.f, bQueue, bParent, bInM, bActive, bHasM, bPass, bOut⟩ a.n (0, 0) s_bu

private lemma iterationSafe_map {δ₁ δ₂ σ : Type} {body₁ : δ₁ × σ → Memory.Prog σ}
    {body₂ : δ₂ × σ → Memory.Prog σ} {safe₁ : ℕ → δ₁ × σ → Memory.State → Prop}
    {safe₂ : ℕ → δ₂ × σ → Memory.State → Prop} {w : ℕ} {d₁ : δ₁} {d₂ : δ₂} :
    ∀ {n : ℕ} {a : σ} {s : Memory.State},
      iterationSafe body₁ safe₁ w d₁ n a s →
      (∀ x, body₁ (d₁, x) = body₂ (d₂, x)) →
      (∀ x t, safe₁ w (d₁, x) t → safe₂ w (d₂, x) t) →
      iterationSafe body₂ safe₂ w d₂ n a s
  | 0, _, _, _, _, _ => trivial
  | n + 1, a, s, ⟨h1, h2⟩, hbody, hsafe =>
    ⟨hsafe a s h1, by rw [← hbody a]; exact iterationSafe_map h2 hbody hsafe⟩

private lemma iterationWork_eq_of_eq {δ σ : Type} {body : δ × σ → Memory.Prog σ}
    {w₁ w₂ : δ × σ → Memory.State → ℕ} {d : δ}
    (h : ∀ a s, w₁ (d, a) s = w₂ (d, a) s) (n : ℕ) (a : σ) (s : Memory.State) :
    iterationWork body w₁ d n a s = iterationWork body w₂ d n a s := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    simp only [iterationWork, h, ih]

private lemma iterationWork_le_add3 {δ σ : Type} {body : δ × σ → Memory.Prog σ}
    {w₁ w₂ : δ × σ → Memory.State → ℕ} {d : δ} {n k₁ k₂ k₃ : ℕ} {a : σ} {s : Memory.State}
    (h : ∀ x t, w₁ (d, x) t = w₂ (d, x) t) :
    iterationWork body w₁ d n a s ≤ iterationWork body w₂ d n a s + k₁ + k₂ + k₃ := by
  rw [iterationWork_eq_of_eq h]
  omega

theorem flcaLinearProg_realizes :
    Realizes .exact flcaLinearProg encMainArgs wordWords FlcaLinearSafe FlcaLinearWork := by
  unfold flcaLinearProg
  realize [bfsNodeStep_realizes, markStep_realizes, bottomUpStep_realizes, topDownStep_realizes]
  all_goals
    rcases h with ⟨h8, h5, hmb, h8n, hfr, hvs, hps, hbfs, hmark, hbu, htd⟩
    first
      | exact h8
      | exact h8.of_le (by omega)
      | exact h5
      | exact h8n
      | exact hfr.of_le (by omega)
      | exact hvs
      | exact hps
      | (refine iterationSafe_map hbfs (fun _ ↦ rfl) fun _ _ hs ↦ ?_;
          dsimp only;
          repeat' (first | exact hs | exact h8.of_le (by omega) | exact hmb.of_le (by omega) |
            exact hfr.of_le (by omega) | constructor))
      | (refine iterationSafe_map hmark (fun _ ↦ rfl) fun _ _ hs ↦ ?_;
          dsimp only;
          repeat' (first | exact hs | exact h8.of_le (by omega) | exact hmb.of_le (by omega) |
            exact hfr.of_le (by omega) | constructor))
      | (refine iterationSafe_map hbu (fun _ ↦ rfl) fun _ _ hs ↦ ?_;
          dsimp only;
          repeat' (first | exact hs | exact h8.of_le (by omega) |
            exact hfr.of_le (by omega) | constructor))
      | (refine iterationSafe_map htd (fun _ ↦ rfl) fun _ _ hs ↦ ?_;
          dsimp only;
          repeat' (first | exact hs | exact h8.of_le (by omega) |
            exact hfr.of_le (by omega) | constructor))
      | (dsimp only [FlcaLinearWork]; refine iterationWork_le_add3 ?_; intro _ _; rfl)

/-! ### Correctness and Linear Cost Proofs for the Four Phases -/

theorem init_mem_read (inst : FLCAInstance) :
    let s₀ := Memory.State.init inst.encode
    s₀.frontier = inst.encode.length + 1 ∧
    s₀.mem 1 = inst.n ∧ s₀.mem 2 = inst.s.val ∧ s₀.mem 3 = inst.f ∧
    s₀.mem 4 = inst.markedList.length ∧
    (∀ i ≤ inst.n, s₀.mem (5 + i) = FLCAInstance.csrOffset inst.adj i) ∧
    (∀ (u : Fin inst.n) (j : ℕ) (hj : j < (inst.adj u).length),
      s₀.mem (inst.n + 6 + (FLCAInstance.csrOffset inst.adj u.val + j)) =
        ((inst.adj u)[j]'hj).val) ∧
    (∀ (j : ℕ) (hj : j < inst.markedList.length),
      s₀.mem (inst.n + 6 + FLCAInstance.csrOffset inst.adj inst.n + j) =
        (inst.markedList[j]'hj).val) := by
  dsimp only
  have hm := inst.markedList_length_le
  have hedge := inst.edgeWords_length
  have htot := inst.csrOffset_total
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro i hi
    have h5 : 5 + i = (4 + i) + 1 := by omega
    rw [h5]
    dsimp only [Memory.State.init]
    rw [Data.init_mem_succ, List.getD_eq_getElem?_getD]
    have hlt : 4 + i < inst.encode.length := by rw [inst.encode_length]; omega
    rw [List.getElem?_eq_getElem hlt]
    simp only [Option.getD_some, FLCAInstance.encode]
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_append_right (by simp)]
    simp
  · intro u j hj
    have hidx_lt : FLCAInstance.csrOffset inst.adj u.val + j < inst.edgeWords.length := by
      rw [hedge]
      have h1 := FLCAInstance.csrOffset_mono inst.adj u.isLt
      rw [FLCAInstance.csrOffset_succ inst.adj u.isLt] at h1
      simp only [Fin.eta] at h1
      omega
    have hpos : inst.n + 6 + (FLCAInstance.csrOffset inst.adj u.val + j) =
        (4 + (inst.n + 1) + (FLCAInstance.csrOffset inst.adj u.val + j)) + 1 := by omega
    rw [hpos]
    dsimp only [Memory.State.init]
    rw [Data.init_mem_succ, List.getD_eq_getElem?_getD]
    have hlt : 4 + (inst.n + 1) + (FLCAInstance.csrOffset inst.adj u.val + j) <
        inst.encode.length := by
      rw [inst.encode_length, ← htot, ← hedge]; omega
    rw [List.getElem?_eq_getElem hlt]
    simp only [Option.getD_some, FLCAInstance.encode]
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_append_right (by simp; omega)]
    have hsub : 4 + (inst.n + 1) + (FLCAInstance.csrOffset inst.adj u.val + j) -
        ([inst.n, inst.s.val, inst.f, inst.markedList.length] ++
          (List.range (inst.n + 1)).map (FLCAInstance.csrOffset inst.adj)).length =
        FLCAInstance.csrOffset inst.adj u.val + j := by
      simp; omega
    simp only [hsub]
    exact inst.edgeWords_getElem u hj
  · intro j hj
    have hpos : inst.n + 6 + FLCAInstance.csrOffset inst.adj inst.n + j =
        (4 + (inst.n + 1) + FLCAInstance.csrOffset inst.adj inst.n + j) + 1 := by omega
    rw [hpos]
    dsimp only [Memory.State.init]
    rw [Data.init_mem_succ, List.getD_eq_getElem?_getD]
    have hlt : 4 + (inst.n + 1) + FLCAInstance.csrOffset inst.adj inst.n + j <
        inst.encode.length := by
      rw [inst.encode_length, htot]; omega
    rw [List.getElem?_eq_getElem hlt]
    simp only [Option.getD_some, FLCAInstance.encode]
    rw [List.getElem_append_right (by simp [List.length_append, hedge]; omega)]
    have hsub : 4 + (inst.n + 1) + FLCAInstance.csrOffset inst.adj inst.n + j -
        (([inst.n, inst.s.val, inst.f, inst.markedList.length] ++
          (List.range (inst.n + 1)).map (FLCAInstance.csrOffset inst.adj)) ++
          inst.edgeWords).length = j := by
      simp [List.length_append, hedge]; omega
    simp only [hsub, List.getElem_map]

/-- Topological order predicate for a BFS queue `q : Fin n → Fin n` on `(T, s)`. -/
structure IsTreeTopOrder (inst : FLCAInstance) (q : Fin inst.n → Fin inst.n) : Prop where
  bijective : Function.Bijective q
  root_first : q ⟨0, inst.hn⟩ = inst.s
  parent_before : ∀ i j : Fin inst.n, q j ≠ inst.s →
    q i = inst.hT.treeParent inst.s (q j) → i.val < j.val


end

end LinearRAMInternal

end Papers.arxiv_2411_11049
