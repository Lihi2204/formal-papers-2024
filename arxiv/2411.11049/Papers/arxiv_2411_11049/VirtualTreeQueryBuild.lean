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

public import Papers.arxiv_2411_11049.BenderFarachLCA
public import Papers.arxiv_2411_11049.VirtualTreeMath
public import Papers.arxiv_2411_11049.VirtualTreeQueryProg
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame

/-!
# Virtual-Tree Query Phases 1–3: Marking, Monotone-Stack Build, and Flush

Word-RAM correctness, safety, history validity, frame preservation, and `O(|M|)` cost bounds for
Phases 1–3 (`vtMarkStep`, `vtBuildStep`, `vtFlushStep`, `vtBuildAndFlushProg`) of the virtual-tree
FLCA query algorithm on a Bender–Farach-Colton preprocessed tree (`PreprocessedTree`).

## Main definitions

* `Papers.arxiv_2411_11049.QueryInstance`: a query `(M, f)` with `f ≥ 1` and a nonempty
  `firstIdx`-sorted marked vertex list `M`.

## Main results

* `Papers.arxiv_2411_11049.VtInternal.vtBuildAndFlushProg_spec`: proves that `vtBuildAndFlushProg`
  constructs the exact `vtBuild` post-order array `bVtPost` and parent map `bVtPar`, marks `M` in
  `bVtInM`, preserves `LcaTables`, `bVtActive`, `bVtPass`, and memory outside `[bScratch, bVtOut)`,
  in `≤ 95 * |M| + 5` memory+work steps.
-/

namespace Papers.arxiv_2411_11049

open SimpleGraph
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec
open BfcInternal

public section

/-- A query `(M, f)` on a preprocessed rooted tree `inst`, with fault parameter `f ≥ 1` and a
nonempty marked vertex list `M` strictly sorted by DFS discovery index `inst.firstIdx`
(`main.tex:390–419`). -/
structure QueryInstance (inst : TreeInstance) where
  /-- Fault tolerance parameter `f`. -/
  f : ℕ
  /-- `1 ≤ f`. -/
  hf : 1 ≤ f
  /-- Marked vertex list `M`, strictly sorted by `inst.firstIdx`. -/
  markedList : List (Fin inst.n)
  /-- `M` is nonempty. -/
  markedList_ne_nil : markedList ≠ []
  /-- `M` is strictly increasing in DFS preorder (`firstIdx`). -/
  markedList_sorted : markedList.Pairwise (fun u v ↦ inst.firstIdx u < inst.firstIdx v)

namespace QueryInstance

variable {inst : TreeInstance}

/-- The marked vertex finset of a `QueryInstance`. -/
@[expose] def markedSet (q : QueryInstance inst) : Finset (Fin inst.n) :=
  q.markedList.toFinset

/-- The marked set of a `QueryInstance` is nonempty. -/
theorem markedSet_nonempty (q : QueryInstance inst) : q.markedSet.Nonempty := by
  obtain ⟨v, vs, h⟩ := List.exists_cons_of_ne_nil q.markedList_ne_nil
  exact ⟨v, by simp [markedSet, h]⟩

/-- Strict `firstIdx` ordering implies `markedList` has no duplicates. -/
theorem markedList_nodup (q : QueryInstance inst) : q.markedList.Nodup :=
  q.markedList_sorted.imp fun h hEq ↦ by subst hEq; omega

/-- `markedList` has length at least `1`. -/
theorem markedList_length_pos (q : QueryInstance inst) : 1 ≤ q.markedList.length := by
  cases h : q.markedList with
  | nil => exact (q.markedList_ne_nil h).elim
  | cons _ _ => simp

/-- `markedList` has length at most `inst.n`. -/
theorem markedList_length_le (q : QueryInstance inst) : q.markedList.length ≤ inst.n := by
  have h1 : q.markedList.toFinset.card = q.markedList.length :=
    List.toFinset_card_of_nodup q.markedList_nodup
  have h2 : q.markedList.toFinset.card ≤ Fintype.card (Fin inst.n) :=
    Finset.card_le_univ _
  rw [Fintype.card_fin] at h2
  omega

/-- First element of `markedList`. -/
@[expose] def markedList_head (q : QueryInstance inst) : Fin inst.n :=
  q.markedList.head q.markedList_ne_nil

/-- `markedList` decomposes as `markedList_head :: markedList.tail`. -/
theorem markedList_eq_cons (q : QueryInstance inst) :
    q.markedList = q.markedList_head :: q.markedList.tail :=
  (List.cons_head_tail q.markedList_ne_nil).symm

/-- Length of `markedList.tail`. -/
theorem markedList_tail_length (q : QueryInstance inst) :
    q.markedList.tail.length = q.markedList.length - 1 := by
  simp [List.length_tail]

/-- Element `0` of `markedList` is `markedList_head`. -/
theorem markedList_getElem_zero (q : QueryInstance inst) :
    q.markedList[0]'q.markedList_length_pos = q.markedList_head := by
  rcases List.exists_cons_of_ne_nil q.markedList_ne_nil with ⟨v, vs, h⟩
  simp [markedList_head, h]

/-- Indexing into `markedList.tail` shifts by `1`. -/
theorem markedList_tail_getElem (q : QueryInstance inst) {i : ℕ}
    (hi : i + 1 < q.markedList.length) :
    q.markedList.tail[i]'(by rw [q.markedList_tail_length]; omega) =
      q.markedList[i + 1]'hi := by
  simp [List.getElem_tail]

end QueryInstance

end

namespace VtInternal

private lemma ite_pos' {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  simp only [h, ↓reduceIte]

private lemma ite_neg' {α : Type} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  simp only [h, ↓reduceIte]

private lemma iterate_zero {δ σ : Type} (body : δ × σ → Memory.Prog σ) (d : δ) (a : σ) :
    iterate body d 0 a = pure a := rfl

private lemma iterate_succ {δ σ : Type} (body : δ × σ → Memory.Prog σ) (d : δ) (n : ℕ) (a : σ) :
    iterate body d (n + 1) a = (body (d, a) >>= iterate body d n) := rfl

private lemma getElem_of_eq_cons_zero {α : Type*} {l : List α} {a : α} {t : List α}
    (heq : l = a :: t) {i : ℕ} (hi : i < l.length) (h0 : i = 0) : l[i]'hi = a := by
  subst heq h0; rfl

private lemma getElem_of_eq_cons_one {α : Type*} {l : List α} {a b : α} {t : List α}
    (heq : l = a :: b :: t) {i : ℕ} (hi : i < l.length) (h1 : i = 1) : l[i]'hi = b := by
  subst heq h1; rfl

private lemma getElem_of_eq_cons_succ {α : Type*} {l : List α} {a : α} {t : List α}
    (heq : l = a :: t) {i j : ℕ} (hi : i < l.length) (hj : j < t.length) (h : i = j + 1) :
    l[i]'hi = t[j]'hj := by
  subst heq h; rfl

private lemma clientState_bind_read {α : Type} (s : Memory.State) (addr : ℕ)
    (f : ℕ → Memory.Prog α) : (Memory.spec 0).clientState s (Memory.read addr >>= f) =
      (Memory.spec 0).clientState s (f (s.mem addr)) := by
  rw [clientState_bind (D := Memory.spec 0)]; rfl

private lemma clientResult_bind_read {α : Type} (s : Memory.State) (addr : ℕ)
    (f : ℕ → Memory.Prog α) : (Memory.spec 0).clientResult s (Memory.read addr >>= f) =
      (Memory.spec 0).clientResult s (f (s.mem addr)) := by
  rw [clientResult_bind (D := Memory.spec 0)]; rfl

private lemma clientState_bind_write {α : Type} (s : Memory.State) (addr v : ℕ)
    (f : Unit → Memory.Prog α) : (Memory.spec 0).clientState s (Memory.write addr v >>= f) =
      (Memory.spec 0).clientState ⟨Function.update s.mem addr v, s.frontier⟩ (f ()) := by
  rw [clientState_bind (D := Memory.spec 0)]; rfl

private lemma clientResult_bind_write {α : Type} (s : Memory.State) (addr v : ℕ)
    (f : Unit → Memory.Prog α) : (Memory.spec 0).clientResult s (Memory.write addr v >>= f) =
      (Memory.spec 0).clientResult ⟨Function.update s.mem addr v, s.frontier⟩ (f ()) := by
  rw [clientResult_bind (D := Memory.spec 0)]; rfl

private lemma validHistory_read_bind {α : Type} {w : ℕ} {s : Memory.State} {addr : ℕ}
    {f : ℕ → Memory.Prog α} (haddr : addr < s.frontier)
    (hf : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (f (s.mem addr)))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (Memory.read addr >>= f)) := by
  rw [clientHistory_bind, validHistory_append]; exact ⟨⟨haddr, trivial⟩, hf⟩

private lemma validHistory_write_bind {α : Type} {w : ℕ} {s : Memory.State} {addr v : ℕ}
    {f : Unit → Memory.Prog α} (haddr : addr < s.frontier) (hv : Fits w v)
    (hf : (Memory.spec w).ValidHistory ⟨Function.update s.mem addr v, s.frontier⟩
      ((Memory.spec w).clientHistory ⟨Function.update s.mem addr v, s.frontier⟩ (f ()))) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (Memory.write addr v >>= f)) := by
  rw [clientHistory_bind, validHistory_append]; exact ⟨⟨⟨haddr, hv⟩, trivial⟩, hf⟩

private lemma memoryCost_bind_eq {α β : Type} (p : Memory.Prog α) (f : α → Memory.Prog β)
    (s : Memory.State) :
    memoryCost (p >>= f) s =
      memoryCost p s +
        memoryCost (f ((Memory.spec 0).clientResult s p)) ((Memory.spec 0).clientState s p) :=
  memoryCost_bind p f s

private lemma memCost_read_bind {α : Type} (s : Memory.State) (addr : ℕ) (f : ℕ → Memory.Prog α) :
    memoryCost (Memory.read addr >>= f) s = 1 + memoryCost (f (s.mem addr)) s := by
  rw [memoryCost_bind_eq, memoryCost_read, clientResult_read]; rfl

private lemma memCost_write_bind {α : Type} (s : Memory.State) (addr v : ℕ)
    (f : Unit → Memory.Prog α) : memoryCost (Memory.write addr v >>= f) s =
      1 + memoryCost (f ()) ⟨Function.update s.mem addr v, s.frontier⟩ := by
  rw [memoryCost_bind_eq, memoryCost_write]; rfl

/-! ### Phase 1: Marking Query Vertices -/

private lemma vtMark_loop_spec {inst : TreeInstance} (q : QueryInstance inst)
    {w handle qBase : ℕ} {s₀ : Memory.State} (hpre : PreprocessedTree inst w handle s₀)
    (hq_fr : qBase + q.markedList.length ≤ s₀.frontier)
    (hq_disj : qBase + q.markedList.length ≤ s₀.mem (handle + 8) ∨ s₀.mem (handle + 15) ≤ qBase)
    (hq_mem : ∀ (i : ℕ) (hi : i < q.markedList.length),
      s₀.mem (qBase + i) = (q.markedList[i]'hi).val) :
    let bScratch := s₀.mem (handle + 8)
    ∀ (rem i : ℕ) (s : Memory.State),
      i + rem = q.markedList.length →
      s.frontier = s₀.frontier →
      (∀ x, x < bScratch ∨ bScratch + inst.n ≤ x → s.mem x = s₀.mem x) →
      (∀ v : Fin inst.n, s.mem (bScratch + v.val) =
        if ∃ (j : ℕ) (hj : j < q.markedList.length), j < i ∧ q.markedList[j]'hj = v
        then 1 else 0) →
      let p := iterate vtMarkStep ⟨qBase, bScratch⟩ rem i
      let s' := (Memory.spec 0).clientState s p
      iterationSafe vtMarkStep VtMarkStepSafe w ⟨qBase, bScratch⟩ rem i s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ 2 * rem ∧
      s'.frontier = s₀.frontier ∧
      (∀ x, x < bScratch ∨ bScratch + inst.n ≤ x → s'.mem x = s₀.mem x) ∧
      (∀ v : Fin inst.n, s'.mem (bScratch + v.val) = if v ∈ q.markedSet then 1 else 0) := by
  dsimp only
  let bScratch := s₀.mem (handle + 8)
  have hws_le := hpre.wsEnd_le_frontier; have hws_eq := hpre.wsEnd_eq
  have hfit_fr := hpre.fit_frontier; have hfit17 := hpre.fit_17
  have hm_le := q.markedList_length_le
  intro rem
  induction rem with
  | zero =>
    intro i s hi hfr hframe hmark
    have hi_eq : i = q.markedList.length := by omega
    refine ⟨trivial, validHistory_pure w s i, by rw [iterate_zero, memoryCost_pure],
      hfr, hframe, fun v ↦ ?_⟩
    rw [iterate_zero, clientState_pure, hmark v]
    have hiff : (∃ (j : ℕ) (hj : j < q.markedList.length), j < i ∧ q.markedList[j]'hj = v) ↔
        v ∈ q.markedSet := by
      rw [QueryInstance.markedSet, List.mem_toFinset, List.mem_iff_getElem]
      exact ⟨fun ⟨j, hj, _, hv⟩ ↦ ⟨j, hj, hv⟩, fun ⟨j, hj, hv⟩ ↦ ⟨j, hj, by omega, hv⟩⟩
    by_cases hv : v ∈ q.markedSet
    · rw [ite_pos' (hiff.mpr hv), ite_pos' hv]
    · rw [ite_neg' (mt hiff.mp hv), ite_neg' hv]
  | succ r ih =>
    intro i s hi hfr hframe hmark
    have hi_lt : i < q.markedList.length := by omega
    set v := q.markedList[i]'hi_lt
    have hq_not_in : qBase + i < bScratch ∨ bScratch + inst.n ≤ qBase + i := by
      rcases hq_disj with h1 | h2 <;> [left; right] <;> omega
    have hread : s.mem (qBase + i) = v.val := by rw [hframe _ hq_not_in, hq_mem i hi_lt]
    let s1 : Memory.State := ⟨Function.update s.mem (bScratch + v.val) 1, s.frontier⟩
    have hstep_safe : VtMarkStepSafe w (⟨qBase, bScratch⟩, i) s :=
      vtMarkStepSafe_mk (a := ⟨qBase, bScratch⟩) (i := i) hread (hfit17.of_le (by omega))
        (hfit_fr.of_le (by dsimp only; omega))
        (hfit_fr.of_le (by dsimp only; have := v.isLt; omega)) (hfit_fr.of_le (by omega))
    obtain ⟨hstep_vh, hstep_st, hstep_res, hstep_mc⟩ :=
      vtMarkStep_exec (w := w) (a := ⟨qBase, bScratch⟩) (i := i) hread (by dsimp only; omega)
        (by dsimp only; have := v.isLt; omega) (hfit17.of_le (by omega))
    dsimp only at hstep_st
    have hframe1 : ∀ x, x < bScratch ∨ bScratch + inst.n ≤ x → s1.mem x = s₀.mem x := by
      intro x hx
      dsimp only [s1]
      rw [Function.update_of_ne (by have := v.isLt; omega)]
      exact hframe x hx
    have hmark1 : ∀ u : Fin inst.n, s1.mem (bScratch + u.val) =
        if ∃ (j : ℕ) (hj : j < q.markedList.length), j < i + 1 ∧ q.markedList[j]'hj = u
        then 1 else 0 := by
      intro u
      dsimp only [s1]
      by_cases huv : u = v
      · subst huv
        rw [Function.update_self, ite_pos' ⟨i, hi_lt, by omega, rfl⟩]
      · have hne : bScratch + u.val ≠ bScratch + v.val := fun h ↦ huv (Fin.ext (by omega))
        rw [Function.update_of_ne hne, hmark u]
        have hiff : (∃ (j : ℕ) (hj : j < q.markedList.length), j < i ∧ q.markedList[j]'hj = u) ↔
            (∃ (j : ℕ) (hj : j < q.markedList.length), j < i + 1 ∧ q.markedList[j]'hj = u) := by
          constructor
          · rintro ⟨j, hj, hji, hju⟩; exact ⟨j, hj, by omega, hju⟩
          · rintro ⟨j, hj, hji, hju⟩
            by_cases hjeq : j = i
            · subst hjeq; exact (huv hju.symm).elim
            · exact ⟨j, hj, by omega, hju⟩
        by_cases hP : ∃ (j : ℕ) (hj : j < q.markedList.length), j < i ∧ q.markedList[j]'hj = u
        · rw [ite_pos' hP, ite_pos' (hiff.mp hP)]
        · rw [ite_neg' hP, ite_neg' (mt hiff.mpr hP)]
    obtain ⟨hsafe_r, hvh_r, hmc_r, hfr_r, hframe_r, hmark_r⟩ :=
      ih (i + 1) s1 (by omega) hfr hframe1 hmark1
    refine ⟨⟨hstep_safe, by rw [hstep_res, hstep_st]; exact hsafe_r⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [iterate_succ]
      refine validHistory_bind_step hstep_vh ?_
      rw [hstep_res, hstep_st]; exact hvh_r
    · rw [iterate_succ, memoryCost_bind_eq, hstep_mc, hstep_res, hstep_st]
      dsimp only [s1] at hmc_r; omega
    · rw [iterate_succ, clientState_bind (D := Memory.spec 0), hstep_res, hstep_st]; exact hfr_r
    · intro x hx
      rw [iterate_succ, clientState_bind (D := Memory.spec 0), hstep_res, hstep_st]
      exact hframe_r x hx
    · intro u
      rw [iterate_succ, clientState_bind (D := Memory.spec 0), hstep_res, hstep_st]
      exact hmark_r u

/-! ### Phase 2: Monotone-Stack Virtual-Tree Construction -/

private noncomputable def stBase {inst : TreeInstance} (q : QueryInstance inst) (idx : ℕ) :
    VtStackState inst :=
  (q.markedList.tail.take (idx - 1)).foldl (vtStackStep inst) ⟨[q.markedList_head], [], id, 0⟩

private lemma stBase_stk_length_pos {inst : TreeInstance} (q : QueryInstance inst) (idx : ℕ) :
    1 ≤ (stBase q idx).stk.length := by
  have hgen : ∀ (L : List (Fin inst.n)) (st : VtStackState inst),
      1 ≤ st.stk.length → 1 ≤ (L.foldl (vtStackStep inst) st).stk.length := by
    intro L
    induction L with
    | nil => intro st h; exact h
    | cons v vs ih =>
      intro st _
      exact ih (vtStackStep inst st v) (vtStackStep_stk_length_pos inst st v)
  exact hgen _ _ (by simp)

private lemma stBase_succ {inst : TreeInstance} (q : QueryInstance inst) {idx : ℕ}
    (h1 : 1 ≤ idx) (hlt : idx < q.markedList.length) :
    stBase q (idx + 1) = vtStackStep inst (stBase q idx) (q.markedList[idx]'hlt) := by
  dsimp only [stBase]
  have hidx_eq : idx + 1 - 1 = (idx - 1) + 1 := by omega
  have hlt_tl : idx - 1 < q.markedList.tail.length := by rw [q.markedList_tail_length]; omega
  rw [hidx_eq, List.take_add_one, List.getElem?_eq_getElem hlt_tl, Option.toList_some,
    List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  have hget : q.markedList.tail[idx - 1]'hlt_tl = q.markedList[idx]'hlt := by
    calc q.markedList.tail[idx - 1]'hlt_tl
        = q.markedList[(idx - 1) + 1]'(by omega) := q.markedList_tail_getElem (by omega)
      _ = q.markedList[idx]'hlt := by congr 1; omega
  rw [hget]

private lemma stBase_full {inst : TreeInstance} (q : QueryInstance inst) :
    stBase q q.markedList.length =
      q.markedList.tail.foldl (vtStackStep inst) ⟨[q.markedList_head], [], id, 0⟩ := by
  dsimp only [stBase]
  rw [List.take_of_length_le (by rw [q.markedList_tail_length])]

/-- Loop invariant for Phase 2 (`iterate vtBuildStep`). -/
private structure VtBuildInv {inst : TreeInstance} (q : QueryInstance inst) (handle : ℕ)
    (s₁ : Memory.State) (k : ℕ) (bs : VtBuildState) (st : VtStackState inst)
    (s : Memory.State) : Prop where
  fr_eq : s.frontier = s₁.frontier
  frame : ∀ x, x < s₁.mem (handle + 8) + 3 * inst.n ∨
      s₁.mem (handle + 8) + 8 * inst.n ≤ x → s.mem x = s₁.mem x
  idx_lo : 1 ≤ bs.idx
  idx_le : bs.idx ≤ q.markedList.length
  stk_pos : 1 ≤ st.stk.length
  top_eq : bs.top = st.stk.length
  pLen_eq : bs.pLen = st.post.length
  stk_pops : st.stk.length + st.pops = bs.idx
  size_le : st.post.length + st.stk.length ≤ 2 * bs.idx - 1
  popping_01 : bs.popping = 0 ∨ bs.popping = 1
  progress : (bs.idx = q.markedList.length ∧ bs.popping = 0) ∨
    (bs.idx < q.markedList.length ∧ 2 * (bs.idx - 1) + bs.popping + st.pops = k)
  base_of_zero : bs.popping = 0 → st = stBase q bs.idx
  pop_of_one : bs.popping = 1 →
    ∃ hidx : bs.idx < q.markedList.length,
    ∃ top₀ : Fin inst.n, (stBase q bs.idx).stk.head? = some top₀ ∧
      let wv := lca₂ inst.hT inst.s top₀ (q.markedList[bs.idx]'hidx)
      bs.wv = wv.val ∧ bs.dw = inst.T.vertexLength inst.s wv ∧
      vtStackPop inst wv st = vtStackPop inst wv (stBase q bs.idx)
  stk_mem : ∀ (j : ℕ) (hj : j < st.stk.length),
    s.mem (s₁.mem (handle + 8) + 4 * inst.n + j) =
      (st.stk[st.stk.length - 1 - j]'(by omega)).val
  post_mem : ∀ (j : ℕ) (hj : j < st.post.length),
    s.mem (s₁.mem (handle + 8) + 6 * inst.n + j) = (st.post[j]'hj).val
  par_mem : ∀ u ∈ st.post,
    s.mem (s₁.mem (handle + 8) + 3 * inst.n + u.val) = (st.par u).val

private lemma vtFinishStep_spec {inst : TreeInstance} (q : QueryInstance inst)
    {w handle qBase k : ℕ} {s₁ s : Memory.State} (hlca₁ : LcaTables inst w handle s₁)
    (hq_fr : qBase + q.markedList.length ≤ s₁.frontier)
    (hq_disj : qBase + q.markedList.length ≤ s₁.mem (handle + 8) ∨ s₁.mem (handle + 15) ≤ qBase)
    (hq_mem : ∀ (i : ℕ) (hi : i < q.markedList.length),
      s₁.mem (qBase + i) = (q.markedList[i]'hi).val)
    {bs : VtBuildState} {st : VtStackState inst}
    (hinv : VtBuildInv q handle s₁ k bs st s) (hpop1 : bs.popping = 1)
    (hidx_lt : bs.idx < q.markedList.length)
    (hstop : ∀ (u p : Fin inst.n) (tail : List (Fin inst.n)), st.stk = u :: p :: tail →
      ¬ bs.dw ≤ inst.T.vertexLength inst.s p) :
    let bScratch := s₁.mem (handle + 8)
    let ba : VtBuildArgs :=
      ⟨handle, qBase, q.markedList.length, s₁.mem (handle + 12), bScratch + 3 * inst.n,
        bScratch + 4 * inst.n, bScratch + 6 * inst.n⟩
    VtFinishStepSafe w (ba, bs) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (vtFinishStep (ba, bs))) ∧
    memoryCost (vtFinishStep (ba, bs)) s ≤ 6 ∧
    VtBuildInv q handle s₁ (k + 1)
      ((Memory.spec 0).clientResult s (vtFinishStep (ba, bs))) (stBase q (bs.idx + 1))
      ((Memory.spec 0).clientState s (vtFinishStep (ba, bs))) := by
  dsimp only
  let bScratch := s₁.mem (handle + 8)
  have hws_le := hlca₁.wsEnd_le_frontier; have hws_eq := hlca₁.wsEnd_eq
  have hfit_fr := hlca₁.fit_frontier; have hfit17 := hlca₁.fit_17
  have hm_le := q.markedList_length_le; have hidx_lo := hinv.idx_lo; have hstk_pos := hinv.stk_pos
  have htop_eq := hinv.top_eq; have hpLen_eq := hinv.pLen_eq; have hstk_pops := hinv.stk_pops
  have hsize_le := hinv.size_le; have hfr_eq := hinv.fr_eq
  obtain ⟨_, top₀, hhead₀, hwv_eq, hdw_eq, hpop_eq⟩ := hinv.pop_of_one hpop1
  set v := q.markedList[bs.idx]'hidx_lt
  set wv := lca₂ inst.hT inst.s top₀ v
  have hprog_k : 2 * (bs.idx - 1) + 1 + st.pops = k := by
    rcases hinv.progress with ⟨h1, _⟩ | ⟨_, h2⟩
    · omega
    · rw [hpop1] at h2; exact h2
  -- Extract top' :: tail from st.stk
  cases hstk_eq : st.stk with
  | nil => rw [hstk_eq] at hstk_pos; simp at hstk_pos
  | cons top' tail =>
    have hpop_self : vtStackPop inst wv st = st := by
      rcases st with ⟨stk, post, par, pops⟩
      dsimp only at hstk_eq hstop ⊢
      subst hstk_eq
      cases tail with
      | nil => exact vtStackPop_singleton inst wv top' post par pops
      | cons p tl =>
        exact vtStackPop_cons_cons_gt inst wv top' p tl post par pops
          (by rw [← hdw_eq]; exact hstop top' p tl rfl)
    have hst_eq_pop : st = vtStackPop inst wv (stBase q bs.idx) := hpop_self.symm.trans hpop_eq
    have hread_u : s.mem (bScratch + 4 * inst.n + (bs.top - 1)) = top'.val := by
      rw [hinv.stk_mem (bs.top - 1) (by omega)]
      exact congrArg Fin.val (getElem_of_eq_cons_zero hstk_eq _ (by omega))
    have hq_out : qBase + bs.idx < bScratch + 3 * inst.n ∨
        bScratch + 8 * inst.n ≤ qBase + bs.idx := by
      rcases hq_disj with h1 | h2 <;> [left; right] <;> omega
    have hread_v : s.mem (qBase + bs.idx) = v.val := by
      rw [hinv.frame _ hq_out, hq_mem bs.idx hidx_lt]
    have hstBase_eq : stBase q (bs.idx + 1) =
        if top' = wv then ⟨v :: top' :: tail, st.post, st.par, st.pops⟩
        else ⟨v :: wv :: tail, st.post ++ [top'], Function.update st.par top' wv, st.pops⟩ := by
      rw [stBase_succ q hidx_lo hidx_lt]
      cases hsb : (stBase q bs.idx).stk with
      | nil => rw [hsb] at hhead₀; simp at hhead₀
      | cons h0 tl0 =>
        rw [hsb, List.head?_cons, Option.some.injEq] at hhead₀
        subst hhead₀
        exact vtStackStep_of_pop inst (stBase q bs.idx) st h0 top' v tl0 tail hsb
          hst_eq_pop.symm hstk_eq
    have htop_lt := top'.isLt
    have hwv_lt := wv.isLt
    have hv_lt := v.isLt
    let baFin : VtBuildArgs := ⟨handle, qBase, q.markedList.length, s₁.mem (handle + 12),
      bScratch + 3 * inst.n, bScratch + 4 * inst.n, bScratch + 6 * inst.n⟩
    have hsafe : VtFinishStepSafe w (baFin, bs) s :=
      vtFinishStepSafe_mk (a := baFin) (st := bs) hread_u (by omega)
        (hfit17.of_le (by omega)) (hfit_fr.of_le (by dsimp only [baFin]; omega))
        (hfit_fr.of_le (by dsimp only [baFin]; omega))
        (hfit_fr.of_le (by dsimp only [baFin]; omega))
        (hfit_fr.of_le (by dsimp only [baFin]; omega)) (hfit_fr.of_le (by omega))
        (hfit_fr.of_le (by omega)) (hfit_fr.of_le (by omega))
    by_cases hne : top' ≠ wv
    · have hval_ne : top'.val ≠ bs.wv := by rw [hwv_eq]; exact fun h ↦ hne (Fin.ext h)
      have hstBase_ne : stBase q (bs.idx + 1) =
          ⟨v :: wv :: tail, st.post ++ [top'], Function.update st.par top' wv, st.pops⟩ := by
        rw [hstBase_eq, ite_neg' hne]
      let m1 := Function.update s.mem (bScratch + 3 * inst.n + top'.val) wv.val
      let m2 := Function.update m1 (bScratch + 6 * inst.n + bs.pLen) top'.val
      let m3 := Function.update m2 (bScratch + 4 * inst.n + (bs.top - 1)) wv.val
      let m4 := Function.update m3 (bScratch + 4 * inst.n + bs.top) v.val
      obtain ⟨hvh, hst_fn, hres_fn, hmc⟩ :=
        vtFinishStep_ne_exec (w := w) (a := baFin) (st := bs) hread_u hread_v hval_ne
          (by dsimp only [baFin]; omega) (by dsimp only [baFin]; omega)
          (by dsimp only [baFin]; omega) (by dsimp only [baFin]; omega)
          (by dsimp only [baFin]; omega)
          (hfit_fr.of_le (by omega)) (hfit_fr.of_le (by omega)) (hfit_fr.of_le (by omega))
      rw [hwv_eq] at hst_fn; dsimp only [baFin] at hst_fn
      refine ⟨hsafe, hvh, hmc, ?_⟩
      rw [hres_fn, hst_fn, hstBase_ne]
      have hlen_st : st.stk.length = tail.length + 1 := by rw [hstk_eq]; simp
      refine ⟨hfr_eq, fun x hx ↦ by
        dsimp only [m4, m3, m2, m1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hinv.frame x hx,
        by dsimp only; omega, by dsimp only; omega, by simp,
        by dsimp only; simp [List.length_cons]; omega,
        by dsimp only; simp [List.length_append]; omega,
        by dsimp only; simp [List.length_cons]; omega,
        by dsimp only; simp [List.length_append, List.length_cons]; omega,
        Or.inl rfl, by
          by_cases hm : bs.idx + 1 = q.markedList.length
          · exact Or.inl ⟨hm, rfl⟩
          · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩,
        fun _ ↦ hstBase_ne.symm, fun h ↦ by simp at h, ?_, ?_, ?_⟩
      · intro j hj; dsimp only [m4, m3, m2, m1]; simp only [List.length_cons] at hj ⊢
        by_cases hj1 : j = bs.top
        · subst hj1; rw [Function.update_self]
          simp only [show tail.length + 1 + 1 - 1 - bs.top = 0 by omega, List.getElem_cons_zero]
        · rw [Function.update_of_ne (by omega)]
          by_cases hj2 : j = bs.top - 1
          · subst hj2; rw [Function.update_self]
            simp only [show tail.length + 1 + 1 - 1 - (bs.top - 1) = 1 by omega,
              List.getElem_cons_succ, List.getElem_cons_zero]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), hinv.stk_mem j (by omega)]
            congr 1
            have htail : st.stk[st.stk.length - 1 - j]'(by omega) =
                tail[tail.length - 1 - j]'(by omega) :=
              getElem_of_eq_cons_succ hstk_eq _ (by omega) (by omega)
            rw [htail]
            have hidx1 : tail.length + 1 + 1 - 1 - j = (tail.length - 1 - j) + 2 := by omega
            simp only [hidx1, List.getElem_cons_succ]
      · intro j hj; dsimp only [m4, m3, m2, m1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        by_cases hjp : j = bs.pLen
        · subst hjp; rw [Function.update_self, List.getElem_append_right (by omega)]
          simp [hpLen_eq]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          have hjlt : j < st.post.length := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hj; omega
          rw [List.getElem_append_left hjlt]; exact hinv.post_mem j hjlt
      · intro u hu; dsimp only [m4, m3, m2, m1]
        rw [Function.update_of_ne (by have := u.isLt; omega),
          Function.update_of_ne (by have := u.isLt; omega),
          Function.update_of_ne (by have := u.isLt; omega)]
        by_cases hut : u = top'
        · subst hut; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (fun h ↦ hut (Fin.ext (by omega))), Function.update_of_ne hut]
          rcases List.mem_append.mp hu with hup | hut'
          · exact hinv.par_mem u hup
          · simp only [List.mem_singleton] at hut'; exact (hut hut').elim
    · push Not at hne
      have hval_eq : top'.val = bs.wv := by rw [hwv_eq, hne]
      have hstBase_eq' : stBase q (bs.idx + 1) =
          ⟨v :: top' :: tail, st.post, st.par, st.pops⟩ := by
        rw [hstBase_eq, ite_pos' hne]
      let m1 := Function.update s.mem (bScratch + 4 * inst.n + bs.top) v.val
      obtain ⟨hvh, hst_fn, hres_fn, hmc⟩ :=
        vtFinishStep_eq_exec (w := w) (a := baFin) (st := bs) hread_u hread_v hval_eq
          (by dsimp only [baFin]; omega) (by dsimp only [baFin]; omega)
          (by dsimp only [baFin]; omega) (hfit_fr.of_le (by omega))
      dsimp only [baFin] at hst_fn
      refine ⟨hsafe, hvh, hmc, ?_⟩
      rw [hres_fn, hst_fn, hstBase_eq']
      have hlen_st : st.stk.length = tail.length + 1 := by rw [hstk_eq]; simp
      refine ⟨hfr_eq, fun x hx ↦ by
          dsimp only [m1]; rw [Function.update_of_ne (by omega)]; exact hinv.frame x hx,
        by dsimp only; omega, by dsimp only; omega, by simp,
        by dsimp only; simp [List.length_cons]; omega, hpLen_eq,
        by dsimp only; simp [List.length_cons]; omega,
        by dsimp only; simp [List.length_cons]; omega, Or.inl rfl,
        by
          by_cases hm : bs.idx + 1 = q.markedList.length
          · exact Or.inl ⟨hm, rfl⟩
          · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩,
        fun _ ↦ hstBase_eq'.symm, fun h ↦ by simp at h, ?_,
        fun j hj ↦ by
          dsimp only [m1]; rw [Function.update_of_ne (by omega)]; exact hinv.post_mem j hj,
        fun u hu ↦ by
          dsimp only [m1]; rw [Function.update_of_ne (by have := u.isLt; omega)]
          exact hinv.par_mem u hu⟩
      · intro j hj; dsimp only [m1]; simp only [List.length_cons] at hj ⊢
        by_cases hj1 : j = bs.top
        · subst hj1; rw [Function.update_self]
          simp only [show tail.length + 1 + 1 - 1 - bs.top = 0 by omega, List.getElem_cons_zero]
        · rw [Function.update_of_ne (by omega), hinv.stk_mem j (by omega)]
          congr 1
          have hidx1 : tail.length + 1 + 1 - 1 - j = (st.stk.length - 1 - j) + 1 := by omega
          have hsub : (v :: top' :: tail)[tail.length + 1 + 1 - 1 - j]'(by
              simp only [List.length_cons]; omega) =
              (top' :: tail)[st.stk.length - 1 - j]'(by rw [← hstk_eq]; omega) := by
            simp only [hidx1, List.getElem_cons_succ]
          rw [hsub]; exact List.getElem_of_eq hstk_eq _

private def mkVtBuildArgs {inst : TreeInstance} (q : QueryInstance inst) (handle qBase : ℕ)
    (s₁ : Memory.State) : VtBuildArgs :=
  let bScratch := s₁.mem (handle + 8)
  ⟨handle, qBase, q.markedList.length, s₁.mem (handle + 12), bScratch + 3 * inst.n,
    bScratch + 4 * inst.n, bScratch + 6 * inst.n⟩

private abbrev VtBuildStepPost {inst : TreeInstance} (q : QueryInstance inst)
    (w handle qBase k : ℕ) (s₁ s : Memory.State) (bs : VtBuildState) : Prop :=
  let ba := mkVtBuildArgs q handle qBase s₁
  VtBuildStepSafe w (ba, bs) s ∧
  (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (vtBuildStep (ba, bs))) ∧
  memoryCost (vtBuildStep (ba, bs)) s ≤ 27 ∧
  ∃ st' : VtStackState inst,
    VtBuildInv q handle s₁ (k + 1)
      ((Memory.spec 0).clientResult s (vtBuildStep (ba, bs))) st'
      ((Memory.spec 0).clientState s (vtBuildStep (ba, bs)))

private lemma vtBuildStep_lca_tables {inst : TreeInstance} (q : QueryInstance inst)
    {w handle k : ℕ} {s₁ s : Memory.State} (hlca₁ : LcaTables inst w handle s₁)
    {bs : VtBuildState} {st : VtStackState inst} (hinv : VtBuildInv q handle s₁ k bs st s) :
    s₁.mem (handle + 15) ≤ s₁.frontier ∧
    s₁.mem (handle + 15) = s₁.mem (handle + 8) + 11 * inst.n + 2 ∧
    Fits w s₁.frontier ∧ Fits w 17 ∧ q.markedList.length ≤ inst.n ∧
    LcaTables inst w handle s := by
  have hws_le := hlca₁.wsEnd_le_frontier; have hws_eq := hlca₁.wsEnd_eq
  have hfit_fr := hlca₁.fit_frontier; have hfr_eq := hinv.fr_eq
  exact ⟨hws_le, hws_eq, hfit_fr, hlca₁.fit_17, q.markedList_length_le,
    hlca₁.preserved_of_mem_eq_below (by omega) (by rw [hfr_eq]; exact hfit_fr)
      (fun x hx ↦ hinv.frame x (Or.inl (by omega)))⟩

private lemma vtBuildStep_lca_spec {inst : TreeInstance} (q : QueryInstance inst)
    {w handle qBase k : ℕ} {s₁ s : Memory.State} (hlca₁ : LcaTables inst w handle s₁)
    (hq_fr : qBase + q.markedList.length ≤ s₁.frontier)
    (hq_disj : qBase + q.markedList.length ≤ s₁.mem (handle + 8) ∨ s₁.mem (handle + 15) ≤ qBase)
    (hq_mem : ∀ (i : ℕ) (hi : i < q.markedList.length),
      s₁.mem (qBase + i) = (q.markedList[i]'hi).val)
    {bs : VtBuildState} {st : VtStackState inst}
    (hinv : VtBuildInv q handle s₁ k bs st s) (hlt : bs.idx < q.markedList.length)
    (hp0 : bs.popping = 0) : VtBuildStepPost q w handle qBase k s₁ s bs := by
  dsimp only [VtBuildStepPost]
  let bScratch := s₁.mem (handle + 8)
  let ba := mkVtBuildArgs q handle qBase s₁
  obtain ⟨hws_le, hws_eq, hfit_fr, hfit17, hm_le, hlca_s⟩ := vtBuildStep_lca_tables q hlca₁ hinv
  have hidx_lo := hinv.idx_lo; have hidx_le := hinv.idx_le; have hstk_pos := hinv.stk_pos
  have htop_eq := hinv.top_eq; have hpLen_eq := hinv.pLen_eq; have hstk_pops := hinv.stk_pops
  have hsize_le := hinv.size_le; have hfr_eq := hinv.fr_eq
  have hprog_k : 2 * (bs.idx - 1) + bs.popping + st.pops = k := by
    rcases hinv.progress with ⟨h1, _⟩ | ⟨_, h2⟩
    · omega
    · exact h2
  have hst_eq : st = stBase q bs.idx := hinv.base_of_zero hp0
  cases hstk_eq : st.stk with
  | nil => rw [hstk_eq] at hstk_pos; simp at hstk_pos
  | cons topV tail =>
    set v := q.markedList[bs.idx]'hlt
    set wv := lca₂ inst.hT inst.s topV v
    have hq_out : qBase + bs.idx < bScratch + 3 * inst.n ∨
        bScratch + 8 * inst.n ≤ qBase + bs.idx := by
      rcases hq_disj with h1 | h2 <;> [left; right] <;> omega
    have hread_v : s.mem (qBase + bs.idx) = v.val := by
      rw [hinv.frame _ hq_out, hq_mem bs.idx hlt]
    have hread_top : s.mem (bScratch + 4 * inst.n + (bs.top - 1)) = topV.val := by
      rw [hinv.stk_mem (bs.top - 1) (by omega)]
      exact congrArg Fin.val (getElem_of_eq_cons_zero hstk_eq _ (by omega))
    obtain ⟨hlca_safe, hlca_vh, hlca_mc, hlca_st, hlca_res⟩ := lcaQueryProg_spec hlca_s topV v
    have hread_dw : s.mem (s₁.mem (handle + 12) + wv.val) = inst.T.vertexLength inst.s wv := by
      rw [hlca₁.hdr_depth]; exact hlca_s.depth_mem wv
    have hdep_bound : s₁.mem (handle + 12) + wv.val < s.frontier := by
      rw [hlca₁.hdr_depth]; have := hlca₁.bSparse_ge; have := hlca₁.bMicro_eq
      have := hlca₁.bScratch_eq; have := wv.isLt; omega
    have hsafe : VtBuildStepSafe w (ba, bs) s := by
      intro _; refine ⟨fun _ ↦ ?_, fun hne ↦ (hne hp0).elim⟩
      dsimp only [ba, mkVtBuildArgs]; rw [hread_v, hread_top, hlca_res]
      exact ⟨by omega, hfit17.of_le (by omega), hfit_fr.of_le (by omega),
        hfit_fr.of_le (by omega), hlca_safe, hlca_st, hfit_fr.of_le (by omega)⟩
    obtain ⟨hvh, hst_res, hval_res, hmc_eq⟩ :=
      vtBuildStep_lca_exec (w := w) (a := ba) (st := bs) hlt hp0 hread_v hread_top
        hlca_vh hlca_st hlca_res hread_dw
        (by dsimp only [ba, mkVtBuildArgs]; omega)
        (by dsimp only [ba, mkVtBuildArgs]; omega)
        (by dsimp only [ba, mkVtBuildArgs]; exact hdep_bound)
    have hmc : memoryCost (vtBuildStep (ba, bs)) s ≤ 27 := by
      rw [hmc_eq]; dsimp only [ba, mkVtBuildArgs]; omega
    refine ⟨hsafe, hvh, hmc, st, ?_⟩
    rw [hval_res, hst_res]
    exact ⟨hfr_eq, hinv.frame, hidx_lo, hidx_le, hstk_pos, htop_eq, hpLen_eq, hstk_pops, hsize_le,
      Or.inr rfl, Or.inr ⟨hlt, by dsimp only; omega⟩, fun h ↦ by simp at h,
      fun _ ↦ ⟨hlt, topV, by rw [← hst_eq, hstk_eq]; rfl, rfl, rfl, by rw [← hst_eq]⟩,
      hinv.stk_mem, hinv.post_mem, hinv.par_mem⟩

private lemma vtBuildStep_pop_spec {inst : TreeInstance} (q : QueryInstance inst)
    {w handle qBase k : ℕ} {s₁ s : Memory.State} (hlca₁ : LcaTables inst w handle s₁)
    {bs : VtBuildState} {st : VtStackState inst} {u p : Fin inst.n} {tail : List (Fin inst.n)}
    (hinv : VtBuildInv q handle s₁ k bs st s) (hlt : bs.idx < q.markedList.length)
    (hp0 : bs.popping ≠ 0) (htop2 : 2 ≤ bs.top) (hstk_eq : st.stk = u :: p :: tail)
    (hdw : bs.dw ≤ inst.T.vertexLength inst.s p) : VtBuildStepPost q w handle qBase k s₁ s bs := by
  dsimp only [VtBuildStepPost]
  let bScratch := s₁.mem (handle + 8)
  let ba := mkVtBuildArgs q handle qBase s₁
  obtain ⟨hws_le, hws_eq, hfit_fr, hfit17, hm_le, hlca_s⟩ := vtBuildStep_lca_tables q hlca₁ hinv
  have hidx_lo := hinv.idx_lo; have hidx_le := hinv.idx_le; have htop_eq := hinv.top_eq
  have hpLen_eq := hinv.pLen_eq; have hstk_pops := hinv.stk_pops; have hsize_le := hinv.size_le
  have hfr_eq := hinv.fr_eq
  have hprog_k : 2 * (bs.idx - 1) + bs.popping + st.pops = k :=
    hinv.progress.elim (fun h ↦ by omega) (fun h ↦ h.2)
  have hp1 : bs.popping = 1 := hinv.popping_01.resolve_left hp0
  obtain ⟨_, top₀, hhead₀, hwv_eq, hdw_eq, hpop_eq⟩ := hinv.pop_of_one hp1
  have hu_lt := u.isLt; have hp_lt := p.isLt
  have hread_p : s.mem (bScratch + 4 * inst.n + (bs.top - 2)) = p.val := by
    rw [hinv.stk_mem (bs.top - 2) (by omega)]
    exact congrArg Fin.val (getElem_of_eq_cons_one hstk_eq _ (by omega))
  have hread_u : s.mem (bScratch + 4 * inst.n + (bs.top - 1)) = u.val := by
    rw [hinv.stk_mem (bs.top - 1) (by omega)]
    exact congrArg Fin.val (getElem_of_eq_cons_zero hstk_eq _ (by omega))
  have hread_dp : s.mem (s₁.mem (handle + 12) + p.val) = inst.T.vertexLength inst.s p := by
    rw [hlca₁.hdr_depth]; exact hlca_s.depth_mem p
  have hdep_p : s₁.mem (handle + 12) + p.val < s.frontier := by
    rw [hlca₁.hdr_depth]; have := hlca₁.bSparse_ge; have := hlca₁.bMicro_eq
    have := hlca₁.bScratch_eq; omega
  let m1 := Function.update s.mem (bScratch + 3 * inst.n + u.val) p.val
  let m2 := Function.update m1 (bScratch + 6 * inst.n + bs.pLen) u.val
  have hsafe : VtBuildStepSafe w (ba, bs) s := by
    intro _; refine ⟨fun h ↦ (hp0 h).elim, fun _ ↦ ?_⟩
    refine ⟨hfit17.of_le (by omega), fun _ ↦ ?_, fun h ↦ (h htop2).elim⟩
    dsimp only [ba, mkVtBuildArgs]; rw [hread_p, hread_dp, hread_u]
    exact ⟨hfit_fr.of_le (by omega), hfit_fr.of_le (by omega),
      fun _ ↦ ⟨hfit_fr.of_le (by omega), hfit_fr.of_le (by omega), hfit_fr.of_le (by omega)⟩,
      fun h ↦ (h hdw).elim⟩
  obtain ⟨hvh, hst_res, hval_res, hmc_le⟩ :=
    vtBuildStep_pop_exec (w := w) (a := ba) (st := bs) hlt hp0 htop2 hread_p hread_dp hdw hread_u
      (by dsimp only [ba, mkVtBuildArgs]; omega) (by dsimp only [ba, mkVtBuildArgs]; exact hdep_p)
      (by dsimp only [ba, mkVtBuildArgs]; omega) (by dsimp only [ba, mkVtBuildArgs]; omega)
      (by dsimp only [ba, mkVtBuildArgs]; omega)
      (hfit_fr.of_le (by omega)) (hfit_fr.of_le (by omega))
  have hst_res' : (Memory.spec 0).clientState s (vtBuildStep (ba, bs)) = ⟨m2, s.frontier⟩ := hst_res
  have hmc : memoryCost (vtBuildStep (ba, bs)) s ≤ 27 := hmc_le.trans (by omega)
  let st' : VtStackState inst :=
    ⟨p :: tail, st.post ++ [u], Function.update st.par u p, st.pops + 1⟩
  have hpop_step : vtStackPop inst (lca₂ inst.hT inst.s top₀ (q.markedList[bs.idx]'hlt)) st =
      vtStackPop inst (lca₂ inst.hT inst.s top₀ (q.markedList[bs.idx]'hlt)) st' := by
    rcases st with ⟨stk, post, par, pops⟩; dsimp only [st'] at hstk_eq ⊢
    subst hstk_eq
    exact vtStackPop_cons_cons_le inst _ u p tail post par pops (by rw [← hdw_eq]; exact hdw)
  have hlen_st : st.stk.length = tail.length + 2 := by rw [hstk_eq]; simp
  refine ⟨hsafe, hvh, hmc, st', ?_⟩
  rw [hval_res, hst_res']
  refine ⟨hfr_eq, fun x hx ↦ by
    dsimp only [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hinv.frame x hx, hidx_lo, hidx_le, by simp [st'],
    by dsimp only [st']; simp [List.length_cons]; omega,
    by dsimp only [st']; simp [List.length_append]; omega,
    by dsimp only [st']; simp [List.length_cons]; omega,
    by dsimp only [st']; simp [List.length_append, List.length_cons]; omega,
    Or.inr rfl, Or.inr ⟨hlt, by dsimp only [st']; omega⟩, fun h ↦ by simp at h,
    fun _ ↦ ⟨hlt, top₀, hhead₀, hwv_eq, hdw_eq, hpop_step.symm.trans hpop_eq⟩, ?_, ?_, ?_⟩
  · intro j hj; dsimp only [m2, m1, st'] at hj ⊢; simp only [List.length_cons] at hj
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      hinv.stk_mem j (by omega)]
    exact congrArg Fin.val (getElem_of_eq_cons_succ hstk_eq _
      (by simp only [List.length_cons]; omega)
      (by rw [hlen_st]; simp only [List.length_cons]; omega))
  · intro j hj; dsimp only [m2, m1, st'] at hj ⊢
    by_cases hjp : j = bs.pLen
    · subst hjp; rw [Function.update_self, List.getElem_append_right (by omega)]; simp [hpLen_eq]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have hjlt : j < st.post.length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hj; omega
      rw [List.getElem_append_left hjlt]; exact hinv.post_mem j hjlt
  · intro x hx; dsimp only [m2, m1, st'] at hx ⊢
    rw [Function.update_of_ne (by have := x.isLt; omega)]
    by_cases hxu : x = u
    · subst hxu; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h ↦ hxu (Fin.ext (by omega))), Function.update_of_ne hxu]
      rcases List.mem_append.mp hx with hxp | hxu'
      · exact hinv.par_mem x hxp
      · simp only [List.mem_singleton] at hxu'; exact (hxu hxu').elim

private lemma vtBuildStep_spec {inst : TreeInstance} (q : QueryInstance inst)
    {w handle qBase k : ℕ} {s₁ s : Memory.State} (hlca₁ : LcaTables inst w handle s₁)
    (hq_fr : qBase + q.markedList.length ≤ s₁.frontier)
    (hq_disj : qBase + q.markedList.length ≤ s₁.mem (handle + 8) ∨ s₁.mem (handle + 15) ≤ qBase)
    (hq_mem : ∀ (i : ℕ) (hi : i < q.markedList.length),
      s₁.mem (qBase + i) = (q.markedList[i]'hi).val)
    {bs : VtBuildState} {st : VtStackState inst}
    (hinv : VtBuildInv q handle s₁ k bs st s) : VtBuildStepPost q w handle qBase k s₁ s bs := by
  dsimp only [VtBuildStepPost]
  let bScratch := s₁.mem (handle + 8)
  let ba := mkVtBuildArgs q handle qBase s₁
  obtain ⟨hws_le, hws_eq, hfit_fr, hfit17, hm_le, hlca_s⟩ := vtBuildStep_lca_tables q hlca₁ hinv
  have hidx_lo := hinv.idx_lo; have hidx_le := hinv.idx_le; have hstk_pos := hinv.stk_pos
  have htop_eq := hinv.top_eq; have hpLen_eq := hinv.pLen_eq; have hstk_pops := hinv.stk_pops
  have hsize_le := hinv.size_le; have hfr_eq := hinv.fr_eq
  by_cases hlt : bs.idx < q.markedList.length
  · have hprog_k : 2 * (bs.idx - 1) + bs.popping + st.pops = k := by
      rcases hinv.progress with ⟨h1, _⟩ | ⟨_, h2⟩
      · omega
      · exact h2
    by_cases hp0 : bs.popping = 0
    · exact vtBuildStep_lca_spec q hlca₁ hq_fr hq_disj hq_mem hinv hlt hp0
    · have hp1 : bs.popping = 1 := hinv.popping_01.resolve_left hp0
      obtain ⟨_, top₀, hhead₀, hwv_eq, hdw_eq, hpop_eq⟩ := hinv.pop_of_one hp1
      by_cases htop2 : 2 ≤ bs.top
      · cases hstk_eq : st.stk with
        | nil => rw [hstk_eq] at htop_eq; simp at htop_eq; omega
        | cons u rest_stk =>
          cases rest_stk with
          | nil => rw [hstk_eq] at htop_eq; simp at htop_eq; omega
          | cons p tail =>
            have hread_p : s.mem (bScratch + 4 * inst.n + (bs.top - 2)) = p.val := by
              rw [hinv.stk_mem (bs.top - 2) (by omega)]
              exact congrArg Fin.val (getElem_of_eq_cons_one hstk_eq _ (by omega))
            have hread_dp : s.mem (s₁.mem (handle + 12) + p.val) =
                inst.T.vertexLength inst.s p := by
              rw [hlca₁.hdr_depth]; exact hlca_s.depth_mem p
            have hdep_p : s₁.mem (handle + 12) + p.val < s.frontier := by
              rw [hlca₁.hdr_depth]; have := hlca₁.bSparse_ge; have := hlca₁.bMicro_eq
              have := hlca₁.bScratch_eq; have := p.isLt; omega
            by_cases hdw : bs.dw ≤ inst.T.vertexLength inst.s p
            · exact vtBuildStep_pop_spec q hlca₁ hinv hlt hp0 htop2 hstk_eq hdw
            · have hstop : ∀ (u' p' : Fin inst.n) (tl' : List (Fin inst.n)),
                  st.stk = u' :: p' :: tl' → ¬ bs.dw ≤ inst.T.vertexLength inst.s p' := by
                intro u' p' tl' heq; rw [hstk_eq] at heq
                rcases List.cons.inj heq with ⟨_, heq2⟩
                rcases List.cons.inj heq2 with ⟨rfl, _⟩; exact hdw
              obtain ⟨hfin_safe, hfin_vh, hfin_mc, hfin_inv⟩ :=
                vtFinishStep_spec q hlca₁ hq_fr hq_disj hq_mem hinv hp1 hlt hstop
              have hsafe : VtBuildStepSafe w (ba, bs) s := by
                intro _; refine ⟨fun h ↦ (hp0 h).elim, fun _ ↦ ?_⟩
                refine ⟨hfit17.of_le (by omega), fun _ ↦ ?_, fun h ↦ (h htop2).elim⟩
                dsimp only [ba, mkVtBuildArgs]; rw [hread_p, hread_dp]
                exact ⟨hfit_fr.of_le (by omega), hfit_fr.of_le (by omega),
                  fun h ↦ (hdw h).elim, fun _ ↦ hfin_safe⟩
              obtain ⟨hvh, hst_res, hval_res, hmc_eq⟩ :=
                vtBuildStep_finish_ge2_exec (w := w) (a := ba) (st := bs) hlt hp0 htop2
                  hread_p hread_dp hdw (by dsimp only [ba, mkVtBuildArgs]; omega)
                  (by dsimp only [ba, mkVtBuildArgs]; exact hdep_p) hfin_vh
              have hmc : memoryCost (vtBuildStep (ba, bs)) s ≤ 27 := by
                rw [hmc_eq]; dsimp only [ba, mkVtBuildArgs, bScratch] at hfin_mc ⊢; omega
              exact ⟨hsafe, hvh, hmc, stBase q (bs.idx + 1),
                by rw [hval_res, hst_res]; exact hfin_inv⟩
      · have hstop : ∀ (u' p' : Fin inst.n) (tl' : List (Fin inst.n)),
            st.stk = u' :: p' :: tl' → ¬ bs.dw ≤ inst.T.vertexLength inst.s p' := by
          intro u' p' tl' heq
          have : st.stk.length = tl'.length + 2 := by rw [heq]; simp
          omega
        obtain ⟨hfin_safe, hfin_vh, hfin_mc, hfin_inv⟩ :=
          vtFinishStep_spec q hlca₁ hq_fr hq_disj hq_mem hinv hp1 hlt hstop
        have hsafe : VtBuildStepSafe w (ba, bs) s := by
          intro _; refine ⟨fun h ↦ (hp0 h).elim, fun _ ↦ ?_⟩
          exact ⟨hfit17.of_le (by omega), fun h ↦ (htop2 h).elim, fun _ ↦ hfin_safe⟩
        obtain ⟨hvh, hst_res, hval_res, hmc_eq⟩ :=
          vtBuildStep_finish_lt2_exec (w := w) (a := ba) (st := bs) hlt hp0 htop2 hfin_vh
        have hmc : memoryCost (vtBuildStep (ba, bs)) s ≤ 27 := by
          rw [hmc_eq]; dsimp only [ba, mkVtBuildArgs, bScratch] at hfin_mc ⊢; omega
        exact ⟨hsafe, hvh, hmc, stBase q (bs.idx + 1), by rw [hval_res, hst_res]; exact hfin_inv⟩
  · have hidx_eq : bs.idx = q.markedList.length := by omega
    have hpop0 : bs.popping = 0 := by
      rcases hinv.progress with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · omega
    have hsafe : VtBuildStepSafe w (ba, bs) s := fun h ↦ (hlt h).elim
    obtain ⟨hvh, hst_res, hval_res, hmc_eq⟩ :=
      vtBuildStep_idle_exec (w := w) (a := ba) (st := bs) (s := s) hlt
    have hmc : memoryCost (vtBuildStep (ba, bs)) s ≤ 27 := by rw [hmc_eq]; omega
    refine ⟨hsafe, hvh, hmc, st, ?_⟩
    rw [hval_res, hst_res]
    exact { hinv with progress := Or.inl ⟨hidx_eq, hpop0⟩ }

private lemma vtBuild_loop_spec {inst : TreeInstance} (q : QueryInstance inst)
    {w handle qBase : ℕ} {s₁ : Memory.State} (hlca₁ : LcaTables inst w handle s₁)
    (hq_fr : qBase + q.markedList.length ≤ s₁.frontier)
    (hq_disj : qBase + q.markedList.length ≤ s₁.mem (handle + 8) ∨ s₁.mem (handle + 15) ≤ qBase)
    (hq_mem : ∀ (i : ℕ) (hi : i < q.markedList.length),
      s₁.mem (qBase + i) = (q.markedList[i]'hi).val) :
    let bScratch := s₁.mem (handle + 8)
    let ba : VtBuildArgs :=
      ⟨handle, qBase, q.markedList.length, s₁.mem (handle + 12), bScratch + 3 * inst.n,
        bScratch + 4 * inst.n, bScratch + 6 * inst.n⟩
    ∀ (rem k : ℕ) (bs : VtBuildState) (st : VtStackState inst) (s : Memory.State),
      VtBuildInv q handle s₁ k bs st s →
      let p := iterate vtBuildStep ba rem bs
      iterationSafe vtBuildStep VtBuildStepSafe w ba rem bs s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ 27 * rem ∧
      ∃ st' : VtStackState inst,
        VtBuildInv q handle s₁ (k + rem)
          ((Memory.spec 0).clientResult s p) st'
          ((Memory.spec 0).clientState s p) := by
  dsimp only
  intro rem
  induction rem with
  | zero =>
    intro k bs st s hinv
    refine ⟨trivial, validHistory_pure w s bs, by rw [iterate_zero, memoryCost_pure], st, ?_⟩
    rw [iterate_zero, clientResult_pure, clientState_pure, Nat.add_zero]
    exact hinv
  | succ r ih =>
    intro k bs st s hinv
    obtain ⟨hsafe1, hvh1, hmc1, st1, hinv1⟩ :=
      vtBuildStep_spec q hlca₁ hq_fr hq_disj hq_mem hinv
    set ba : VtBuildArgs :=
      ⟨handle, qBase, q.markedList.length, s₁.mem (handle + 12),
        s₁.mem (handle + 8) + 3 * inst.n, s₁.mem (handle + 8) + 4 * inst.n,
        s₁.mem (handle + 8) + 6 * inst.n⟩
    obtain ⟨hsafe_r, hvh_r, hmc_r, st', hinv'⟩ :=
      ih (k + 1) ((Memory.spec 0).clientResult s (vtBuildStep (ba, bs))) st1
        ((Memory.spec 0).clientState s (vtBuildStep (ba, bs))) hinv1
    refine ⟨⟨hsafe1, hsafe_r⟩, ?_, ?_, st', ?_⟩
    · rw [iterate_succ]; exact validHistory_bind_step hvh1 hvh_r
    · rw [iterate_succ, memoryCost_bind_eq]
      dsimp only [ba, mkVtBuildArgs] at hmc1 hmc_r ⊢; omega
    · rw [iterate_succ, clientResult_bind (D := Memory.spec 0),
        clientState_bind (D := Memory.spec 0), show k + (r + 1) = k + 1 + r by omega]
      exact hinv'

/-! ### Phase 3: Flushing the Remaining Right Spine -/

private lemma vtFlush_loop_spec {inst : TreeInstance} (q : QueryInstance inst)
    {w handle : ℕ} {s₁ : Memory.State} (hlca₁ : LcaTables inst w handle s₁) :
    let bScratch := s₁.mem (handle + 8)
    let fa : VtFlushArgs := ⟨bScratch + 3 * inst.n, bScratch + 4 * inst.n, bScratch + 6 * inst.n⟩
    ∀ (rem : ℕ) (st : VtStackState inst) (s : Memory.State),
      st.stk.length = rem + 1 →
      st.post.length + st.stk.length ≤ 2 * q.markedList.length - 1 →
      s.frontier = s₁.frontier →
      (∀ x, x < bScratch + 3 * inst.n ∨ bScratch + 8 * inst.n ≤ x → s.mem x = s₁.mem x) →
      (∀ (j : ℕ) (hj : j < st.stk.length),
        s.mem (bScratch + 4 * inst.n + j) = (st.stk[st.stk.length - 1 - j]'(by omega)).val) →
      (∀ (j : ℕ) (hj : j < st.post.length),
        s.mem (bScratch + 6 * inst.n + j) = (st.post[j]'hj).val) →
      (∀ u ∈ st.post, s.mem (bScratch + 3 * inst.n + u.val) = (st.par u).val) →
      let p := iterate vtFlushStep fa rem (st.stk.length, st.post.length)
      let res := vtStackFlush inst st
      let s' := (Memory.spec 0).clientState s p
      iterationSafe vtFlushStep VtFlushStepSafe w fa rem (st.stk.length, st.post.length) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ 4 * rem ∧
      s'.frontier = s₁.frontier ∧
      (∀ x, x < bScratch + 3 * inst.n ∨ bScratch + 8 * inst.n ≤ x → s'.mem x = s₁.mem x) ∧
      ∃ (r : Fin inst.n) (hlen_res : res.post.length = st.post.length + rem + 1),
        (Memory.spec 0).clientResult s p = (1, st.post.length + rem) ∧
        s'.mem (bScratch + 4 * inst.n) = r.val ∧
        res.post[st.post.length + rem]'(by omega) = r ∧
        (∀ (j : ℕ) (hj : j < st.post.length + rem),
          s'.mem (bScratch + 6 * inst.n + j) = (res.post[j]'(by omega)).val ∧
          s'.mem (bScratch + 3 * inst.n + (res.post[j]'(by omega)).val) =
            (res.par (res.post[j]'(by omega))).val) := by
  dsimp only
  let bScratch := s₁.mem (handle + 8)
  have hws_le := hlca₁.wsEnd_le_frontier; have hws_eq := hlca₁.wsEnd_eq
  have hfit_fr := hlca₁.fit_frontier; have hfit17 := hlca₁.fit_17
  have hm_le := q.markedList_length_le
  intro rem
  induction rem with
  | zero =>
    intro st s hlen hsz hfr hframe hstk hpost hpar
    cases hstk_eq : st.stk with
    | nil => rw [hstk_eq] at hlen; simp at hlen
    | cons r tl =>
      cases tl with
      | cons _ _ => rw [hstk_eq] at hlen; simp at hlen
      | nil =>
        have hfl_eq : vtStackFlush inst st = ⟨[], st.post ++ [r], st.par, st.pops⟩ := by
          rcases st with ⟨stk, post, par, pops⟩
          dsimp only at hstk_eq ⊢; subst hstk_eq; exact vtStackFlush_singleton inst r post par pops
        have hread_r : s.mem (bScratch + 4 * inst.n) = r.val := by
          have h := hstk 0 (by omega)
          rw [Nat.add_zero] at h
          rw [h]
          exact congrArg Fin.val (getElem_of_eq_cons_zero hstk_eq _ (by omega))
        refine ⟨trivial, validHistory_pure w s _, by rw [iterate_zero, memoryCost_pure],
          hfr, hframe, r, by rw [hfl_eq]; simp, ?_, ?_, ?_, ?_⟩
        · rw [iterate_zero, clientResult_pure]; simp
        · rw [iterate_zero, clientState_pure]; exact hread_r
        · simp only [hfl_eq, Nat.add_zero, List.getElem_append_right le_rfl, Nat.sub_self,
            List.getElem_singleton]
        · intro j hj
          rw [iterate_zero, clientState_pure]
          have hjlt : j < st.post.length := by omega
          have hget : (vtStackFlush inst st).post[j]'(by rw [hfl_eq]; simp; omega) =
              st.post[j]'hjlt := by
            simp only [hfl_eq]; exact List.getElem_append_left hjlt
          refine ⟨by rw [hget]; exact hpost j hjlt, ?_⟩
          rw [hget]
          have hpar_eq : (vtStackFlush inst st).par = st.par := by rw [hfl_eq]
          rw [hpar_eq]
          exact hpar _ (List.getElem_mem hjlt)
  | succ r ih =>
    intro st s hlen hsz hfr hframe hstk hpost hpar
    cases hstk_eq : st.stk with
    | nil => rw [hstk_eq] at hlen; simp at hlen
    | cons u rest_stk =>
      cases rest_stk with
      | nil => rw [hstk_eq] at hlen; simp at hlen
      | cons p tail =>
        have hu_lt := u.isLt
        have hp_lt := p.isLt
        have hread_u : s.mem (bScratch + 4 * inst.n + (st.stk.length - 1)) = u.val := by
          rw [hstk (st.stk.length - 1) (by omega)]
          exact congrArg Fin.val (getElem_of_eq_cons_zero hstk_eq _ (by omega))
        have hread_p : s.mem (bScratch + 4 * inst.n + (st.stk.length - 2)) = p.val := by
          rw [hstk (st.stk.length - 2) (by omega)]
          exact congrArg Fin.val (getElem_of_eq_cons_one hstk_eq _ (by omega))
        let fa : VtFlushArgs := ⟨bScratch + 3 * inst.n, bScratch + 4 * inst.n,
          bScratch + 6 * inst.n⟩
        let m1 := Function.update s.mem (bScratch + 3 * inst.n + u.val) p.val
        let m2 := Function.update m1 (bScratch + 6 * inst.n + st.post.length) u.val
        let s' : Memory.State := ⟨m2, s.frontier⟩
        have hstep_safe : VtFlushStepSafe w (fa, (st.stk.length, st.post.length)) s :=
          vtFlushStepSafe_mk (a := fa) (top := st.stk.length) (pLen := st.post.length) hread_u
            (by omega) (hfit17.of_le (by omega)) (hfit_fr.of_le (by dsimp only [fa]; omega))
            (hfit_fr.of_le (by dsimp only [fa]; omega)) (hfit_fr.of_le (by dsimp only [fa]; omega))
            (hfit_fr.of_le (by omega))
        obtain ⟨hstep_vh, hstep_st, hstep_res, hstep_mc⟩ :=
          vtFlushStep_exec (w := w) (a := fa) (top := st.stk.length) (pLen := st.post.length)
            hread_u hread_p (by dsimp only [fa]; omega) (by dsimp only [fa]; omega)
            (by dsimp only [fa]; omega) (by dsimp only [fa]; omega)
            (hfit_fr.of_le (by omega)) (hfit_fr.of_le (by omega))
        dsimp only [fa, bScratch] at hstep_safe hstep_vh hstep_mc hstep_st hstep_res
        have hlen_st : st.stk.length = tail.length + 2 := by rw [hstk_eq]; simp
        let st' : VtStackState inst :=
          ⟨p :: tail, st.post ++ [u], Function.update st.par u p, st.pops⟩
        have hfl_step : vtStackFlush inst st = vtStackFlush inst st' := by
          rcases st with ⟨stk, post, par, pops⟩
          dsimp only [st'] at hstk_eq ⊢; subst hstk_eq
          exact vtStackFlush_cons_cons inst u p tail post par pops
        have hlen' : st'.stk.length = r + 1 := by
          dsimp only [st']; rw [hstk_eq] at hlen; simp only [List.length_cons] at hlen ⊢; omega
        have hpair_eq : (st.stk.length - 1, st.post.length + 1) =
            (st'.stk.length, st'.post.length) := by
          dsimp only [st']; simp only [List.length_append, List.length_cons, List.length_nil]
          rw [hstk_eq]; simp
        rw [hstk_eq] at hstep_safe hstep_vh hstep_mc hstep_st hstep_res hpair_eq
        obtain ⟨hsafe_r, hvh_r, hmc_r, hfr_r, hframe_r, root, hplen_r, hres_r, hroot_mem,
            hroot_get, hpost_r⟩ := ih st' s' hlen'
          (by dsimp only [st']; simp only [List.length_append, List.length_cons, List.length_nil]
              rw [hstk_eq] at hsz; simp only [List.length_cons] at hsz; omega)
          hfr
          (fun x hx ↦ by
            dsimp only [s', m2, m1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hframe x hx)
          (fun j hj ↦ by
            dsimp only [s', m2, m1, st'] at hj ⊢
            simp only [List.length_cons] at hj
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              hstk j (by rw [hstk_eq]; simp only [List.length_cons]; omega)]
            exact congrArg Fin.val (getElem_of_eq_cons_succ hstk_eq _
              (by simp only [List.length_cons]; omega)
              (by rw [hstk_eq]; simp only [List.length_cons]; omega)))
          (fun j hj ↦ by
            dsimp only [s', m2, m1, st'] at hj ⊢
            by_cases hjp : j = st.post.length
            · subst hjp; rw [Function.update_self, List.getElem_append_right le_rfl]; simp
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              have hjlt : j < st.post.length := by
                simp only [List.length_append, List.length_cons, List.length_nil] at hj; omega
              rw [List.getElem_append_left hjlt]; exact hpost j hjlt)
          (fun x hx ↦ by
            dsimp only [s', m2, m1, st'] at hx ⊢
            rw [Function.update_of_ne (by have := x.isLt; omega)]
            by_cases hxu : x = u
            · subst hxu; rw [Function.update_self, Function.update_self]
            · rw [Function.update_of_ne (fun h ↦ hxu (Fin.ext (by omega))),
                Function.update_of_ne hxu]
              rcases List.mem_append.mp hx with hxp | hxu'
              · exact hpar x hxp
              · simp only [List.mem_singleton] at hxu'; exact (hxu hxu').elim)
        refine ⟨⟨hstep_safe, by rw [hstep_res, hstep_st, hpair_eq]; exact hsafe_r⟩, ?_, ?_, ?_,
          ?_, root, ?_, ?_, ?_, ?_, ?_⟩
        · rw [iterate_succ]; refine validHistory_bind_step hstep_vh ?_
          rw [hstep_res, hstep_st, hpair_eq]; exact hvh_r
        · rw [iterate_succ, memoryCost_bind_eq, hstep_mc, hstep_res, hstep_st, hpair_eq]
          dsimp only [s', m2, m1, fa, bScratch] at hmc_r ⊢; omega
        · rw [iterate_succ, clientState_bind (D := Memory.spec 0), hstep_res, hstep_st, hpair_eq]
          exact hfr_r
        · intro x hx
          rw [iterate_succ, clientState_bind (D := Memory.spec 0), hstep_res, hstep_st, hpair_eq]
          exact hframe_r x hx
        · rw [hfl_step, hplen_r]
          dsimp only [st']; simp only [List.length_append, List.length_cons, List.length_nil]; omega
        · rw [iterate_succ, clientResult_bind (D := Memory.spec 0), hstep_res, hstep_st, hpair_eq,
            hres_r]
          dsimp only [st']; simp only [List.length_append, List.length_cons, List.length_nil]
          congr 1; omega
        · rw [iterate_succ, clientState_bind (D := Memory.spec 0), hstep_res, hstep_st, hpair_eq]
          exact hroot_mem
        · simp only [hfl_step]
          have heq_idx : st.post.length + (r + 1) = st'.post.length + r := by
            dsimp only [st']; simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          simpa only [heq_idx] using hroot_get
        · intro j hj
          rw [iterate_succ, clientState_bind (D := Memory.spec 0), hstep_res, hstep_st, hpair_eq]
          simp only [hfl_step]
          exact hpost_r j (by
            dsimp only [st']; simp only [List.length_append, List.length_cons, List.length_nil]
            omega)

/-! ### Combined Phases 1–3 Specification -/

public section

/-- Combined specification of Phases 1–3 (`vtBuildAndFlushProg`): marks `M` in `bVtInM`, constructs
the exact `vtBuild` post-order array `bVtPost` and parent pointers `bVtPar`, leaves `bVtActive` and
`bVtPass` zeroed, preserves all memory outside `[bScratch, bVtOut)`, and runs in `≤ 95 * |M| + 5`
memory+work steps. -/
theorem vtBuildAndFlushProg_spec {inst : TreeInstance} (q : QueryInstance inst)
    {w handle qBase : ℕ} {s₀ : Memory.State} (hpre : PreprocessedTree inst w handle s₀)
    (hq_fr : qBase + q.markedList.length ≤ s₀.frontier)
    (hq_disj : qBase + q.markedList.length ≤ s₀.mem (handle + 8) ∨ s₀.mem (handle + 15) ≤ qBase)
    (hq_mem : ∀ (i : ℕ) (hi : i < q.markedList.length),
      s₀.mem (qBase + i) = (q.markedList[i]'hi).val) :
    let bScratch := s₀.mem (handle + 8)
    let a : VtBuildDriverArgs :=
      ⟨handle, qBase, q.markedList.length, s₀.mem (handle + 12), bScratch,
        bScratch + 3 * inst.n, bScratch + 4 * inst.n, bScratch + 6 * inst.n⟩
    let p := vtBuildAndFlushProg a
    let res := vtBuild inst q.markedList_head q.markedList.tail
    let s' := (Memory.spec 0).clientState s₀ p
    VtBuildAndFlushSafe w a s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
    memoryCost p s₀ + VtBuildAndFlushWork a s₀ ≤ 95 * q.markedList.length + 5 ∧
    (Memory.spec 0).clientResult s₀ p = res.post.length ∧
    s'.frontier = s₀.frontier ∧
    (∀ x, x < bScratch ∨ bScratch + 8 * inst.n ≤ x → s'.mem x = s₀.mem x) ∧
    (∀ v : Fin inst.n, s'.mem (bScratch + v.val) = if v ∈ q.markedSet then 1 else 0) ∧
    (∀ v : Fin inst.n, s'.mem (bScratch + inst.n + v.val) = 0) ∧
    (∀ v : Fin inst.n, s'.mem (bScratch + 2 * inst.n + v.val) = 0) ∧
    (∀ (j : ℕ) (hj : j < res.post.length),
      s'.mem (bScratch + 6 * inst.n + j) = (res.post[j]'hj).val) ∧
    (∀ (j : ℕ) (hj : j + 1 < res.post.length),
      s'.mem (bScratch + 3 * inst.n + (res.post[j]'(by omega)).val) =
        (res.par (res.post[j]'(by omega))).val) := by
  dsimp only
  let bScratch := s₀.mem (handle + 8)
  let m := q.markedList.length
  let a : VtBuildDriverArgs :=
    ⟨handle, qBase, m, s₀.mem (handle + 12), bScratch,
      bScratch + 3 * inst.n, bScratch + 4 * inst.n, bScratch + 6 * inst.n⟩
  have hws_le := hpre.wsEnd_le_frontier
  have hws_eq := hpre.wsEnd_eq
  have hfit_fr := hpre.fit_frontier
  have hfit17 := hpre.fit_17
  have hm_pos := q.markedList_length_pos
  have hm_le := q.markedList_length_le
  -- Phase 1: mark
  obtain ⟨hmk_safe, hmk_vh, hmk_mc, hmk_fr, hmk_frame, hmk_vals⟩ :=
    vtMark_loop_spec q hpre hq_fr hq_disj hq_mem m 0 s₀ (Nat.zero_add m) rfl
      (fun _ _ ↦ rfl) (fun v ↦ by
        rw [ite_neg' (by rintro ⟨j, _, hj, _⟩; omega)]
        exact hpre.scratch_zero v.val (by have := v.isLt; omega))
  obtain ⟨s1, hs1⟩ : ∃ s, s = (Memory.spec 0).clientState s₀
      (iterate vtMarkStep ⟨qBase, bScratch⟩ m 0) := ⟨_, rfl⟩
  rw [← hs1] at hmk_fr hmk_frame hmk_vals
  have hlca1 : LcaTables inst w handle s1 :=
    hpre.toLcaTables.preserved_of_mem_eq_below (by omega) (by rw [hmk_fr]; exact hfit_fr)
      (fun x hx ↦ hmk_frame x (Or.inl hx))
  have hs1_sc : s1.mem (handle + 8) = bScratch := by
    rw [hmk_frame (handle + 8) (Or.inl (by
      have := hpre.bSparse_ge; have := hpre.bMicro_eq; have := hpre.bScratch_eq; omega))]
  have hs1_dep : s1.mem (handle + 12) = s₀.mem (handle + 12) := by
    rw [hmk_frame (handle + 12) (Or.inl (by
      have := hpre.bSparse_ge; have := hpre.bMicro_eq; have := hpre.bScratch_eq; omega))]
  have hs1_ws : s1.mem (handle + 15) = s₀.mem (handle + 15) := by
    rw [hmk_frame (handle + 15) (Or.inl (by
      have := hpre.bSparse_ge; have := hpre.bMicro_eq; have := hpre.bScratch_eq; omega))]
  have hq_mem1 : ∀ (i : ℕ) (hi : i < m), s1.mem (qBase + i) = (q.markedList[i]'hi).val := by
    intro i hi
    rw [hmk_frame _ (by rcases hq_disj with h1 | h2 <;> [left; right] <;> omega)]
    exact hq_mem i hi
  -- Push v₀ onto bVtStk[0]
  have hread_v0 : s1.mem qBase = q.markedList_head.val := by
    simpa [q.markedList_getElem_zero] using hq_mem1 0 hm_pos
  let s2 : Memory.State := ⟨Function.update s1.mem (bScratch + 4 * inst.n) q.markedList_head.val,
    s1.frontier⟩
  have hinv_init : VtBuildInv q handle s1 0 ⟨1, 1, 0, 0, 0, 0⟩
      ⟨[q.markedList_head], [], id, 0⟩ s2 := by
    refine
      { fr_eq := rfl
        frame := fun x hx ↦ by
          dsimp only [s2]; rw [hs1_sc] at hx
          rw [Function.update_of_ne (by omega)]
        idx_lo := le_rfl
        idx_le := hm_pos
        stk_pos := by simp
        top_eq := rfl
        pLen_eq := rfl
        stk_pops := rfl
        size_le := by simp
        popping_01 := Or.inl rfl
        progress := by
          by_cases hm1 : 1 = m
          · exact Or.inl ⟨hm1, rfl⟩
          · exact Or.inr ⟨by dsimp only; omega, by simp⟩
        base_of_zero := fun _ ↦ by simp [stBase]
        pop_of_one := fun h ↦ by simp at h
        stk_mem := fun j hj ↦ by
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0; dsimp only [s2]; rw [hs1_sc]; simp [Function.update_self]
        post_mem := fun j hj ↦ by simp at hj
        par_mem := fun u hu ↦ by simp at hu }
  -- Phase 2: build loop
  let ba : VtBuildArgs := ⟨handle, qBase, m, s₀.mem (handle + 12), bScratch + 3 * inst.n,
    bScratch + 4 * inst.n, bScratch + 6 * inst.n⟩
  have hba_eq : ba = ⟨handle, qBase, q.markedList.length, s1.mem (handle + 12),
      s1.mem (handle + 8) + 3 * inst.n, s1.mem (handle + 8) + 4 * inst.n,
      s1.mem (handle + 8) + 6 * inst.n⟩ := by
    dsimp only [ba]; rw [hs1_sc, hs1_dep]
  obtain ⟨hbd_safe, hbd_vh, hbd_mc, stF, hinvF⟩ :=
    vtBuild_loop_spec q hlca1 (by rw [hmk_fr]; exact hq_fr)
      (by rw [hs1_sc, hs1_ws]; exact hq_disj) hq_mem1
      (3 * (m - 1)) 0 ⟨1, 1, 0, 0, 0, 0⟩ ⟨[q.markedList_head], [], id, 0⟩ s2 hinv_init
  rw [← hba_eq] at hbd_safe hbd_vh hbd_mc hinvF
  obtain ⟨bsF, hbsF⟩ : ∃ b, b = (Memory.spec 0).clientResult s2
      (iterate vtBuildStep ba (3 * (m - 1)) ⟨1, 1, 0, 0, 0, 0⟩) := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ s, s = (Memory.spec 0).clientState s2
      (iterate vtBuildStep ba (3 * (m - 1)) ⟨1, 1, 0, 0, 0, 0⟩) := ⟨_, rfl⟩
  rw [← hbsF, ← hs3] at hinvF
  -- Deduce bsF.idx = m and bsF.popping = 0 from the progress invariant!
  have hdone : bsF.idx = m ∧ bsF.popping = 0 := by
    rcases hinvF.progress with h | ⟨hlt, hprog⟩
    · exact h
    · exfalso
      have := hinvF.stk_pos
      have := hinvF.stk_pops
      have := hinvF.popping_01
      omega
  have hstF_eq :
      stF = q.markedList.tail.foldl (vtStackStep inst) ⟨[q.markedList_head], [], id, 0⟩ := by
    have := hinvF.base_of_zero hdone.2; rw [hdone.1, stBase_full] at this; exact this
  have hbsF_top_pos : 1 ≤ bsF.top := by have := hinvF.top_eq; have := hinvF.stk_pos; omega
  have hbsF_top_le : bsF.top ≤ m := by have := hinvF.top_eq; have := hinvF.stk_pops; omega
  -- Phase 3: flush loop
  let fa : VtFlushArgs := ⟨bScratch + 3 * inst.n, bScratch + 4 * inst.n, bScratch + 6 * inst.n⟩
  have hfa_eq : fa = ⟨s1.mem (handle + 8) + 3 * inst.n, s1.mem (handle + 8) + 4 * inst.n,
      s1.mem (handle + 8) + 6 * inst.n⟩ := by dsimp only [fa]; rw [hs1_sc]
  obtain ⟨hfl_safe, hfl_vh, hfl_mc, hfl_fr, hfl_frame, root, hfl_plen, hfl_res, hroot_mem,
      hroot_get, hpost_r⟩ :=
    vtFlush_loop_spec q hlca1 (stF.stk.length - 1) stF s3 (by have := hinvF.stk_pos; omega)
      (by have := hinvF.size_le; omega)
      hinvF.fr_eq hinvF.frame hinvF.stk_mem hinvF.post_mem hinvF.par_mem
  obtain ⟨fl, hfl⟩ : ∃ p, p = (Memory.spec 0).clientResult s3
      (iterate vtFlushStep fa (bsF.top - 1) (bsF.top, bsF.pLen)) := ⟨_, rfl⟩
  obtain ⟨s4, hs4⟩ : ∃ s, s = (Memory.spec 0).clientState s3
      (iterate vtFlushStep fa (bsF.top - 1) (bsF.top, bsF.pLen)) := ⟨_, rfl⟩
  have hfl_st_eq : (Memory.spec 0).clientState s3
      (iterate vtFlushStep fa (stF.stk.length - 1) (stF.stk.length, stF.post.length)) = s4 := by
    rw [← hinvF.top_eq, ← hinvF.pLen_eq, ← hs4]
  rw [← hfa_eq] at hfl_safe hfl_vh hfl_mc hfl_fr hfl_frame hfl_res hroot_mem hpost_r
  rw [← hinvF.top_eq, ← hinvF.pLen_eq] at hfl_safe hfl_vh hfl_mc
  rw [hfl_st_eq] at hfl_fr hfl_frame hroot_mem hpost_r
  rw [← hinvF.top_eq, ← hinvF.pLen_eq, ← hfl] at hfl_res
  rw [hs1_sc] at hfl_frame hroot_mem hpost_r
  have hfl2_eq : fl.2 = stF.post.length + (stF.stk.length - 1) := by
    rw [← hinvF.top_eq, ← hinvF.pLen_eq]; exact congrArg Prod.snd hfl_res
  have hres_eq : vtBuild inst q.markedList_head q.markedList.tail = vtStackFlush inst stF := by
    rw [vtBuild_eq_flush, hstF_eq]
  have htot_eq : (vtBuild inst q.markedList_head q.markedList.tail).post.length = fl.2 + 1 := by
    rw [hres_eq, hfl_plen, hfl2_eq]
  have htot_le : fl.2 + 1 ≤ 2 * m - 1 := by have := hinvF.size_le; have := hinvF.top_eq; omega
  let s5 : Memory.State := ⟨Function.update s4.mem (bScratch + 6 * inst.n + fl.2) root.val,
    s4.frontier⟩
  have hprog_safe : VtBuildAndFlushSafe w a s₀ :=
    vtBuildAndFlushSafe_mk (w := w) (a := a) hs1 hread_v0 hbsF hs3 hfl
      hm_pos hbsF_top_pos (hfit17.of_le (by omega)) (hfit_fr.of_le (by dsimp only [a]; omega))
      (hfit_fr.of_le (by dsimp only [a]; omega)) (hfit_fr.of_le (by omega))
      hmk_safe hbd_safe hfl_safe
  have hv0_lt := q.markedList_head.isLt
  obtain ⟨hprog_vh, hprog_st, hprog_res_raw, hmc_eq⟩ :=
    vtBuildAndFlushProg_exec (w := w) (a := a) hs1 hread_v0 hbsF hs3 hfl hs4 hroot_mem
      hmk_vh (by dsimp only [a]; omega) (by dsimp only [a]; omega) (hfit_fr.of_le (by omega))
      hbd_vh hfl_vh (by dsimp only [a]; omega) (by dsimp only [a]; omega)
      (hfit_fr.of_le (by have := root.isLt; omega))
  dsimp only [a] at hprog_st
  have hprog_res : (Memory.spec 0).clientResult s₀ (vtBuildAndFlushProg a) =
      (vtBuild inst q.markedList_head q.markedList.tail).post.length :=
    hprog_res_raw.trans htot_eq.symm
  have hprog_cost : memoryCost (vtBuildAndFlushProg a) s₀ +
      VtBuildAndFlushWork a s₀ ≤ 95 * m + 5 := by
    have hwk_eq : VtBuildAndFlushWork a s₀ = m + 3 * (m - 1) + (bsF.top - 1) :=
      vtBuildAndFlushWork_eq (a := a) hs1 hread_v0 hbsF
    rw [hmc_eq, hwk_eq]; dsimp only [a, ba, fa, s2, bScratch] at hmk_mc hbd_mc hfl_mc ⊢; omega
  refine ⟨hprog_safe, hprog_vh, hprog_cost, hprog_res, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hprog_st]; exact hfl_fr.trans hmk_fr
  · intro x hx; rw [hprog_st]; dsimp only [s5]
    rw [Function.update_of_ne (by omega),
      hfl_frame x (by rcases hx with h1 | h2 <;> [left; right] <;> omega),
      hmk_frame x (by rcases hx with h1 | h2 <;> [left; right] <;> omega)]
  · intro v; rw [hprog_st]; dsimp only [s5]; have := v.isLt
    rw [Function.update_of_ne (by omega), hfl_frame _ (Or.inl (by omega)), hmk_vals v]
  · intro v; rw [hprog_st]; dsimp only [s5]; have := v.isLt
    rw [Function.update_of_ne (by omega), hfl_frame _ (Or.inl (by omega)),
      hmk_frame _ (Or.inr (by omega))]
    simpa [Nat.add_assoc] using hpre.scratch_zero (inst.n + v.val) (by omega)
  · intro v; rw [hprog_st]; dsimp only [s5]; have := v.isLt
    rw [Function.update_of_ne (by omega), hfl_frame _ (Or.inl (by omega)),
      hmk_frame _ (Or.inr (by omega))]
    simpa [Nat.add_assoc] using hpre.scratch_zero (2 * inst.n + v.val) (by omega)
  · intro j hj; rw [hprog_st]; dsimp only [s5]
    by_cases hjeq : j = fl.2
    · subst hjeq; rw [Function.update_self]; simp only [hres_eq]
      have : (vtStackFlush inst stF).post[fl.2]'(by rw [← hres_eq]; exact hj) = root := by
        simpa only [hfl2_eq] using hroot_get
      rw [this]
    · rw [Function.update_of_ne (by omega)]; simp only [hres_eq]; exact (hpost_r j (by omega)).1
  · intro j hj; rw [hprog_st]; dsimp only [s5]
    have hjlt : j < stF.post.length + (stF.stk.length - 1) := by omega
    rw [Function.update_of_ne (by
      have := ((vtBuild inst q.markedList_head q.markedList.tail).post[j]'(by omega)).isLt
      omega)]
    simp only [hres_eq]
    exact (hpost_r j hjlt).2

end

end VtInternal

end Papers.arxiv_2411_11049
