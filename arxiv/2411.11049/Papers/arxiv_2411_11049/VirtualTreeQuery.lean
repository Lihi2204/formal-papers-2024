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
public import Papers.arxiv_2411_11049.VirtualTreeQueryBuild
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame

/-!
# Uniform `O(|M|)` Virtual-Tree FLCA Queries on the Word RAM

Full Word-RAM correctness, scratch restoration, and running-time proofs for Phases 4–6
(`vtBottomUpStep`, `vtTopDownStep`, `vtCleanStep`, `vtDpAndCleanProg`, `vtQueryProg`) and the
headline uniform `O(n)`-preprocessing, `O(|M|)`-query FLCA Word-RAM theorems (independent of `f`
and `n` per query) for DFS-preorder-sorted marked sets `M`, resolving Theorem 1(3) and repairing
Claim 7 (`cl:runtime`, `main.tex:374–419`) unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2411_11049.ExecutesQuerySeq`: sequential execution of a single uniform Word-RAM
  query program over an arbitrary list of `(M_j, f_j)` queries sharing one live evolving memory
  state (updating only argument registers between queries, with zero re-preprocessing or resets).

## Main results

* `Papers.arxiv_2411_11049.exists_virtual_tree_flca_wordRAM_query`: uniform deterministic
  width-blind standard-basis Word-RAM program answering any `firstIdx`-sorted query `(M, f)` on
  any `PreprocessedTree` in `O(|M|)` instructions while preserving `PreprocessedTree` and all
  memory outside `[bScratch, wsEnd)`.
* `Papers.arxiv_2411_11049.exists_virtual_tree_flca_wordRAM_multi_query`: one `O(n)`
  preprocessing program paired with one `O(|M|)` query program answering any finite sequence of
  queries sequentially on the same live preprocessed memory state.
-/

namespace Papers.arxiv_2411_11049

open SimpleGraph
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec
open BfcInternal
open VtInternal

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

private lemma lca_of_finset_eq {inst : TreeInstance} {A B : Finset (Fin inst.n)}
    (hA : A.Nonempty) (hB : B.Nonempty) (h : A = B) :
    lca inst.hT inst.s A hA = lca inst.hT inst.s B hB := by
  subst h; rfl

private lemma vtBuild_post_length_le_n {inst : TreeInstance} (q : QueryInstance inst) :
    (vtBuild inst q.markedList_head q.markedList.tail).post.length ≤ inst.n := by
  have hspec := vtBuild_spec inst q.markedList_head q.markedList.tail
    (by rw [← q.markedList_eq_cons]; exact q.markedList_sorted)
  have h1 := List.toFinset_card_of_nodup hspec.2.1
  have h2 : (vtBuild inst q.markedList_head q.markedList.tail).post.toFinset.card ≤
      Fintype.card (Fin inst.n) := Finset.card_le_univ _
  rw [Fintype.card_fin] at h2
  omega

private lemma dpBudget_le_f (inst : TreeInstance) (M : Finset (Fin inst.n)) (f : ℕ)
    (v : Fin inst.n) : dpBudget inst.hT inst.s M f v ≤ f := by
  induction hd : inst.T.vertexLength inst.s v using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    by_cases hvs : v = inst.s
    · rw [hvs, dpBudget_root]
    · rw [dpBudget_ne_root inst.hT inst.s M f hvs]
      split_ifs
      · refine le_trans (dpPass_le_budget inst.hT inst.s M f _) ?_
        have hlt := inst.hT.vertexLength_treeParent_add_one hvs
        exact ih _ (by omega) _ rfl
      · exact Nat.zero_le f

private lemma dpPass_le_f (inst : TreeInstance) (M : Finset (Fin inst.n)) (f : ℕ)
    (v : Fin inst.n) : dpPass inst.hT inst.s M f v ≤ f :=
  le_trans (dpPass_le_budget inst.hT inst.s M f v) (dpBudget_le_f inst M f v)

/-! ### Phase 4: Bottom-Up Active Virtual-Child Counting -/

private lemma vtPost_pre_bounds {inst : TreeInstance} (q : QueryInstance inst)
    {w handle : ℕ} {s₀ : Memory.State} (hpre : PreprocessedTree inst w handle s₀) :
    (vtBuild inst q.markedList_head q.markedList.tail).post.length ≤ inst.n ∧
    s₀.mem (handle + 15) ≤ s₀.frontier ∧
    s₀.mem (handle + 15) = s₀.mem (handle + 8) + 11 * inst.n + 2 ∧
    Fits w s₀.frontier ∧ Fits w 17 :=
  ⟨vtBuild_post_length_le_n q, hpre.wsEnd_le_frontier, hpre.wsEnd_eq, hpre.fit_frontier,
    hpre.fit_17⟩

private lemma vtBottomUp_loop_spec {inst : TreeInstance} (q : QueryInstance inst)
    {w handle : ℕ} {s₀ s_bd : Memory.State} (hpre : PreprocessedTree inst w handle s₀)
    (hbd_post : ∀ (j : ℕ) (hj : j < (vtBuild inst q.markedList_head q.markedList.tail).post.length),
      s_bd.mem (s₀.mem (handle + 8) + 6 * inst.n + j) =
        ((vtBuild inst q.markedList_head q.markedList.tail).post[j]'hj).val)
    (hbd_par : ∀ (j : ℕ)
      (hj : j + 1 < (vtBuild inst q.markedList_head q.markedList.tail).post.length),
      s_bd.mem (s₀.mem (handle + 8) + 3 * inst.n +
        ((vtBuild inst q.markedList_head q.markedList.tail).post[j]'(by omega)).val) =
        ((vtBuild inst q.markedList_head q.markedList.tail).par
          ((vtBuild inst q.markedList_head q.markedList.tail).post[j]'(by omega))).val) :
    let bScratch := s₀.mem (handle + 8)
    let res := vtBuild inst q.markedList_head q.markedList.tail
    let buArgs : VtBottomUpArgs :=
      ⟨bScratch + 3 * inst.n, bScratch + 6 * inst.n, bScratch + inst.n⟩
    ∀ (rem i : ℕ) (s : Memory.State),
      i + rem = res.post.length - 1 →
      s.frontier = s₀.frontier →
      (∀ x, x < bScratch + inst.n ∨ bScratch + 2 * inst.n ≤ x → s.mem x = s_bd.mem x) →
      (∀ v : Fin inst.n, s.mem (bScratch + inst.n + v.val) =
        ((Finset.range i).filter fun j ↦
          ∃ hj : j + 1 < res.post.length, res.par (res.post[j]'(by omega)) = v).card) →
      let p := iterate vtBottomUpStep buArgs rem i
      let s' := (Memory.spec 0).clientState s p
      iterationSafe vtBottomUpStep VtBottomUpStepSafe w buArgs rem i s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ 4 * rem ∧
      s'.frontier = s₀.frontier ∧
      (∀ x, x < bScratch + inst.n ∨ bScratch + 2 * inst.n ≤ x → s'.mem x = s_bd.mem x) ∧
      (∀ v : Fin inst.n, s'.mem (bScratch + inst.n + v.val) =
        ((Finset.range (res.post.length - 1)).filter fun j ↦
          ∃ hj : j + 1 < res.post.length, res.par (res.post[j]'(by omega)) = v).card) := by
  classical
  dsimp only
  let bScratch := s₀.mem (handle + 8)
  let res := vtBuild inst q.markedList_head q.markedList.tail
  obtain ⟨hlen_le_n, hws_le, hws_eq, hfit_fr, hfit17⟩ := vtPost_pre_bounds q hpre
  change res.post.length ≤ inst.n at hlen_le_n
  have hws_eq_b : s₀.mem (handle + 15) = bScratch + 11 * inst.n + 2 := hws_eq
  let buArgs : VtBottomUpArgs := ⟨bScratch + 3 * inst.n, bScratch + 6 * inst.n, bScratch + inst.n⟩
  intro rem
  induction rem with
  | zero =>
    intro i s hi hfr hframe hcnt
    have hi_eq : i = res.post.length - 1 := by omega
    refine ⟨trivial, validHistory_pure w s i, by rw [iterate_zero, memoryCost_pure],
      hfr, hframe, fun v ↦ ?_⟩
    rw [iterate_zero, clientState_pure, hcnt v, hi_eq]
  | succ r ih =>
    intro i s hi hfr hframe hcnt
    have hi_lt : i + 1 < res.post.length := by dsimp only [res]; omega
    set u := res.post[i]'(by omega)
    set parU := res.par u
    have hu_lt := u.isLt; have hp_lt := parU.isLt
    have hread_u : s.mem (bScratch + 6 * inst.n + i) = u.val := by
      rw [hframe _ (Or.inr (by omega))]; exact hbd_post i (by omega)
    have hread_p : s.mem (bScratch + 3 * inst.n + u.val) = parU.val := by
      rw [hframe _ (Or.inr (by omega))]; exact hbd_par i hi_lt
    have hc_le : s.mem (bScratch + inst.n + parU.val) ≤ i := by
      rw [hcnt parU]
      exact (Finset.card_filter_le _ _).trans (by simp)
    let c := s.mem (bScratch + inst.n + parU.val)
    let s1 : Memory.State := ⟨Function.update s.mem (bScratch + inst.n + parU.val) (c + 1),
      s.frontier⟩
    have hstep_safe : VtBottomUpStepSafe w (buArgs, i) s :=
      vtBottomUpStepSafe_mk (a := buArgs) (i := i) hread_u hread_p (hfit17.of_le (by omega))
        (hfit_fr.of_le (by dsimp only [buArgs]; omega))
        (hfit_fr.of_le (by dsimp only [buArgs]; omega))
        (hfit_fr.of_le (by dsimp only [buArgs]; omega))
        (hfit_fr.of_le (by dsimp only [buArgs]; omega)) (hfit_fr.of_le (by omega))
    obtain ⟨hstep_vh, hstep_st, hstep_res, hstep_mc⟩ :=
      vtBottomUpStep_exec (w := w) (a := buArgs) (i := i) hread_u hread_p
        (by dsimp only [buArgs]; omega) (by dsimp only [buArgs]; omega)
        (by dsimp only [buArgs]; omega) (hfit_fr.of_le (by dsimp only [buArgs]; omega))
    have hstep_st' : (Memory.spec 0).clientState s (vtBottomUpStep (buArgs, i)) = s1 := hstep_st
    have hframe1 : ∀ x, x < bScratch + inst.n ∨ bScratch + 2 * inst.n ≤ x →
        s1.mem x = s_bd.mem x := fun x hx ↦ by
      dsimp only [s1]; rw [Function.update_of_ne (by omega)]; exact hframe x hx
    have hcnt1 : ∀ v : Fin inst.n, s1.mem (bScratch + inst.n + v.val) =
        ((Finset.range (i + 1)).filter fun j ↦
          ∃ hj : j + 1 < res.post.length, res.par (res.post[j]'(by omega)) = v).card := by
      intro v; dsimp only [s1]
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hvp : v = parU
      · subst hvp
        have hpred : ∃ hj : i + 1 < res.post.length, res.par (res.post[i]'(by omega)) = parU :=
          ⟨hi_lt, rfl⟩
        rw [Function.update_self, ite_pos' hpred,
          Finset.card_insert_of_notMem (by simp)]
        dsimp only [c]; rw [hcnt parU]
      · have hne : bScratch + inst.n + v.val ≠ bScratch + inst.n + parU.val :=
          fun h ↦ hvp (Fin.ext (by omega))
        have hnot : ¬ ∃ hj : i + 1 < res.post.length, res.par (res.post[i]'(by omega)) = v := by
          rintro ⟨hj, h⟩; exact hvp h.symm
        rw [Function.update_of_ne hne, ite_neg' hnot, hcnt v]
    obtain ⟨hsafe_r, hvh_r, hmc_r, hfr_r, hframe_r, hcnt_r⟩ :=
      ih (i + 1) s1 (by omega) hfr hframe1 hcnt1
    refine ⟨⟨hstep_safe, by rw [hstep_res, hstep_st']; exact hsafe_r⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [iterate_succ]; refine validHistory_bind_step hstep_vh ?_
      rw [hstep_res, hstep_st']; exact hvh_r
    · rw [iterate_succ, memoryCost_bind_eq, hstep_mc, hstep_res, hstep_st']; omega
    · rw [iterate_succ, clientState_bind (D := Memory.spec 0), hstep_res, hstep_st']; exact hfr_r
    · intro x hx
      rw [iterate_succ, clientState_bind (D := Memory.spec 0), hstep_res, hstep_st']
      exact hframe_r x hx
    · intro v
      rw [iterate_succ, clientState_bind (D := Memory.spec 0), hstep_res, hstep_st']
      exact hcnt_r v

private lemma vtBuild_query_spec {inst : TreeInstance} (q : QueryInstance inst) :
    let res := vtBuild inst q.markedList_head q.markedList.tail
    res.post.Nodup ∧
    res.post.toFinset = virtualVerts inst q.markedSet ∧
    res.post.length ≤ 2 * q.markedList.length - 1 ∧
    ∃ (hne : res.post ≠ []),
      res.post.getLast hne = lca inst.hT inst.s q.markedSet q.markedSet_nonempty ∧
      (∀ (i : ℕ) (hi : i + 1 < res.post.length),
        let u := res.post[i]'(by omega)
        IsVtParent inst q.markedSet u (res.par u) ∧
        ∃ (j : ℕ) (hj : j < res.post.length), i < j ∧ res.post[j]'hj = res.par u) := by
  have hspec := vtBuild_spec inst q.markedList_head q.markedList.tail
    (by rw [← q.markedList_eq_cons]; exact q.markedList_sorted)
  have hM_eq : (q.markedList_head :: q.markedList.tail).toFinset = q.markedSet := by
    rw [← q.markedList_eq_cons]; rfl
  obtain ⟨hne, hlast, hpar_spec⟩ := hspec.2.2.2.2.2
  refine ⟨hspec.2.1, by rw [← hM_eq]; exact hspec.2.2.1,
    by have := hspec.2.2.2.1; rw [← q.markedList_eq_cons] at this; exact this, hne,
    hlast.trans (lca_of_finset_eq ⟨q.markedList_head, by simp⟩ q.markedSet_nonempty hM_eq),
    fun i hi ↦ ?_⟩
  obtain ⟨hp, hlat⟩ := hpar_spec i hi
  rw [hM_eq] at hp; exact ⟨hp, hlat⟩

private lemma vtBottomUp_counts {inst : TreeInstance} (q : QueryInstance inst) :
    let res := vtBuild inst q.markedList_head q.markedList.tail
    ∀ v : Fin inst.n,
      ((Finset.range (res.post.length - 1)).filter (by
        classical
        exact fun j ↦ ∃ hj : j + 1 < res.post.length, res.par (res.post[j]'(by omega)) = v)).card =
      if v ∈ virtualVerts inst q.markedSet then
        dpActiveCnt inst.hT inst.s q.markedSet v else 0 := by
  classical
  dsimp only
  let res := vtBuild inst q.markedList_head q.markedList.tail
  obtain ⟨hnd, hcov, _, hne, hlast_eq, hpar_spec⟩ := vtBuild_query_spec q
  intro v
  by_cases hv : v ∈ virtualVerts inst q.markedSet
  · rw [ite_pos' hv, ← card_vtChildren_eq_dpActiveCnt inst hv]
    refine Finset.card_bij (fun j hj ↦ res.post[j]'(by
      obtain ⟨hj', _⟩ := (Finset.mem_filter.mp hj).2; dsimp only [res]; omega)) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj', hpeq⟩ := (Finset.mem_filter.mp hj).2
      have hvp := (hpar_spec j hj').1
      rw [hpeq] at hvp
      exact (mem_vtChildren_iff inst).mpr hvp
    · intro j₁ hj₁ j₂ hj₂ heq
      obtain ⟨hj₁', _⟩ := (Finset.mem_filter.mp hj₁).2
      obtain ⟨hj₂', _⟩ := (Finset.mem_filter.mp hj₂).2
      exact (List.Nodup.getElem_inj_iff hnd).mp heq
    · intro u hu
      have hvp : IsVtParent inst q.markedSet u v := (mem_vtChildren_iff inst).mp hu
      have hu_mem : u ∈ res.post := List.mem_toFinset.mp (hcov.symm ▸ hvp.child_mem)
      obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp hu_mem
      have hj_lt : j + 1 < res.post.length := by
        by_contra hge
        have hjeq : j = res.post.length - 1 := by omega
        have hu_lca : u = lca inst.hT inst.s q.markedSet q.markedSet_nonempty := by
          rw [← hju, ← hlast_eq, List.getLast_eq_getElem]; congr 1
        have hanc := isAncestor_lca_of_mem_virtualVerts inst q.markedSet_nonempty hvp.parent_mem
        rw [← hu_lca] at hanc
        exact hvp.ne (inst.hT.isAncestor_antisymm hvp.isAncestor hanc)
      have hvp' : IsVtParent inst q.markedSet u (res.par u) := by
        have h := (hpar_spec j hj_lt).1; rw [hju] at h; exact h
      have hpar_eq : res.par (res.post[j]'hj) = v := by
        rw [hju]; exact isVtParent_unique inst hvp' hvp
      refine ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by dsimp only [res] at hj_lt ⊢; omega), ⟨hj_lt, hpar_eq⟩⟩, hju⟩
  · rw [ite_neg' hv]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hdec
    obtain ⟨hj', hpeq⟩ := hdec
    have hvp := (hpar_spec j hj').1
    rw [hpeq] at hvp
    exact hv hvp.parent_mem

/-! ### Phase 5: Top-Down Budget Propagation and Output Emission -/

private noncomputable def vtEmittedPrefix {inst : TreeInstance} (q : QueryInstance inst)
    (k : ℕ) : List (Fin inst.n) :=
  ((vtBuild inst q.markedList_head q.markedList.tail).post.reverse.take k).filter
    (fun v ↦ @decide (dpEmits inst.hT inst.s q.markedSet q.f v) (Classical.propDecidable _))

private lemma vtTopDown_loop_spec {inst : TreeInstance} (q : QueryInstance inst)
    {w handle : ℕ} {s₀ s_bu : Memory.State} (hpre : PreprocessedTree inst w handle s₀)
    (hf_fit : Fits w q.f) (hbu_fr : s_bu.frontier = s₀.frontier)
    (hbu_inM : ∀ v : Fin inst.n, s_bu.mem (s₀.mem (handle + 8) + v.val) =
      if v ∈ q.markedSet then 1 else 0)
    (hbu_act : ∀ v : Fin inst.n, s_bu.mem (s₀.mem (handle + 8) + inst.n + v.val) =
      if v ∈ virtualVerts inst q.markedSet then dpActiveCnt inst.hT inst.s q.markedSet v else 0)
    (hbu_post : ∀ (j : ℕ) (hj : j < (vtBuild inst q.markedList_head q.markedList.tail).post.length),
      s_bu.mem (s₀.mem (handle + 8) + 6 * inst.n + j) =
        ((vtBuild inst q.markedList_head q.markedList.tail).post[j]'hj).val)
    (hbu_par : ∀ (j : ℕ)
      (hj : j + 1 < (vtBuild inst q.markedList_head q.markedList.tail).post.length),
      s_bu.mem (s₀.mem (handle + 8) + 3 * inst.n +
        ((vtBuild inst q.markedList_head q.markedList.tail).post[j]'(by omega)).val) =
        ((vtBuild inst q.markedList_head q.markedList.tail).par
          ((vtBuild inst q.markedList_head q.markedList.tail).post[j]'(by omega))).val) :
    let bScratch := s₀.mem (handle + 8)
    let res := vtBuild inst q.markedList_head q.markedList.tail
    let tdArgs : VtTopDownArgs :=
      ⟨q.f, res.post.length, bScratch, bScratch + inst.n, bScratch + 2 * inst.n,
        bScratch + 3 * inst.n, bScratch + 6 * inst.n, bScratch + 8 * inst.n⟩
    ∀ (rem k : ℕ) (s : Memory.State),
      k + rem = res.post.length →
      s.frontier = s₀.frontier →
      (∀ x, (x < bScratch + 2 * inst.n ∨ bScratch + 3 * inst.n ≤ x) →
        (x < bScratch + 8 * inst.n + 1 ∨ s₀.mem (handle + 15) ≤ x) → s.mem x = s_bu.mem x) →
      (∀ v : Fin inst.n, s.mem (bScratch + 2 * inst.n + v.val) =
        if ∃ (j : ℕ) (hj : j < res.post.length), j < k ∧ res.post.reverse[j]'(by simp; omega) = v
        then dpPass inst.hT inst.s q.markedSet q.f v else 0) →
      (∀ (j : ℕ) (hj : j < (vtEmittedPrefix q k).length),
        s.mem (bScratch + 8 * inst.n + 1 + j) = ((vtEmittedPrefix q k)[j]'hj).val) →
      let p := iterate vtTopDownStep tdArgs rem (k, (vtEmittedPrefix q k).length)
      let s' := (Memory.spec 0).clientState s p
      iterationSafe vtTopDownStep VtTopDownStepSafe w tdArgs rem
        (k, (vtEmittedPrefix q k).length) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ 6 * rem ∧
      (Memory.spec 0).clientResult s p =
        (res.post.length, (vtEmittedPrefix q res.post.length).length) ∧
      s'.frontier = s₀.frontier ∧
      (∀ x, (x < bScratch + 2 * inst.n ∨ bScratch + 3 * inst.n ≤ x) →
        (x < bScratch + 8 * inst.n + 1 ∨ s₀.mem (handle + 15) ≤ x) → s'.mem x = s_bu.mem x) ∧
      (∀ v : Fin inst.n, s'.mem (bScratch + 2 * inst.n + v.val) =
        if v ∈ virtualVerts inst q.markedSet then dpPass inst.hT inst.s q.markedSet q.f v else 0) ∧
      (∀ (j : ℕ) (hj : j < (vtEmittedPrefix q res.post.length).length),
        s'.mem (bScratch + 8 * inst.n + 1 + j) =
          ((vtEmittedPrefix q res.post.length)[j]'hj).val) := by
  classical
  dsimp only
  let bScratch := s₀.mem (handle + 8)
  let res := vtBuild inst q.markedList_head q.markedList.tail
  obtain ⟨hnd, hcov, _, hne, hlast_eq, hpar_spec⟩ := vtBuild_query_spec q
  have hnd_rev : res.post.reverse.Nodup := List.nodup_reverse.mpr hnd
  obtain ⟨hlen_le_n, hws_le, hws_eq, hfit_fr, hfit17⟩ := vtPost_pre_bounds q hpre
  change res.post.length ≤ inst.n at hlen_le_n
  have hws_eq_b : s₀.mem (handle + 15) = bScratch + 11 * inst.n + 2 := hws_eq
  let tdArgs : VtTopDownArgs :=
    ⟨q.f, res.post.length, bScratch, bScratch + inst.n, bScratch + 2 * inst.n,
      bScratch + 3 * inst.n, bScratch + 6 * inst.n, bScratch + 8 * inst.n⟩
  intro rem
  induction rem with
  | zero =>
    intro k s hk hfr hframe hpass hout
    have hk_eq : k = res.post.length := by omega
    refine ⟨trivial, validHistory_pure w s _, by rw [iterate_zero, memoryCost_pure],
      by rw [iterate_zero, clientResult_pure, hk_eq], hfr, hframe, fun v ↦ ?_,
      by rw [iterate_zero, clientState_pure, ← hk_eq]; exact hout⟩
    rw [iterate_zero, clientState_pure, hpass v]
    have hiff : (∃ (j : ℕ) (hj : j < res.post.length), j < k ∧
        res.post.reverse[j]'(by simp; omega) = v) ↔ v ∈ virtualVerts inst q.markedSet := by
      rw [← hcov, List.mem_toFinset, ← List.mem_reverse, List.mem_iff_getElem]
      constructor
      · rintro ⟨j, hj, _, hv⟩; exact ⟨j, by simpa using hj, hv⟩
      · rintro ⟨j, hj, hv⟩; simp only [List.length_reverse] at hj; exact ⟨j, hj, by omega, hv⟩
    by_cases hv : v ∈ virtualVerts inst q.markedSet
    · rw [ite_pos' (hiff.mpr hv), ite_pos' hv]
    · rw [ite_neg' (mt hiff.mp hv), ite_neg' hv]
  | succ r ih =>
    intro k s hk hfr hframe hpass hout
    have hk_lt : k < res.post.length := by dsimp only [res]; omega
    let idx := res.post.length - 1 - k
    have hidx_lt : idx < res.post.length := by dsimp only [idx]; omega
    set v := res.post[idx]'hidx_lt
    have hv_lt := v.isLt
    have hv_rev : res.post.reverse[k]'(by simp; omega) = v := by
      rw [List.getElem_reverse]
    have hvV : v ∈ virtualVerts inst q.markedSet :=
      hcov ▸ List.mem_toFinset.mpr (List.getElem_mem _)
    have hout_le : (vtEmittedPrefix q k).length ≤ k := by
      dsimp only [vtEmittedPrefix]
      exact (List.length_filter_le _ _).trans (by rw [List.length_take]; omega)
    have hread_v : s.mem (bScratch + 6 * inst.n + idx) = v.val := by
      rw [hframe _ (Or.inr (by omega)) (Or.inl (by omega))]; exact hbu_post idx hidx_lt
    have hread_inM : s.mem (bScratch + v.val) = if v ∈ q.markedSet then 1 else 0 := by
      rw [hframe _ (Or.inl (by omega)) (Or.inl (by omega))]; exact hbu_inM v
    have hread_act : s.mem (bScratch + inst.n + v.val) =
        dpActiveCnt inst.hT inst.s q.markedSet v := by
      rw [hframe _ (Or.inl (by omega)) (Or.inl (by omega)), hbu_act v, ite_pos' hvV]
    -- Establish incoming budget b = dpBudget inst.hT inst.s q.markedSet q.f v
    set b_mem := if k = 0 then q.f
      else s.mem (bScratch + 2 * inst.n + s.mem (bScratch + 3 * inst.n + v.val))
    have hb_eq : b_mem = dpBudget inst.hT inst.s q.markedSet q.f v := by
      dsimp only [b_mem]
      by_cases hk0 : k = 0
      · rw [ite_pos' hk0]
        have hv_lca : v = lca inst.hT inst.s q.markedSet q.markedSet_nonempty := by
          rw [show v = res.post[idx]'hidx_lt from rfl, ← hlast_eq, List.getLast_eq_getElem]
          congr 1; dsimp only [idx, res]; omega
        rw [hv_lca, dpBudget_lca_eq]
      · rw [ite_neg' hk0]
        have hidx1 : idx + 1 < res.post.length := by dsimp only [idx]; omega
        have hread_p : s.mem (bScratch + 3 * inst.n + v.val) = (res.par v).val := by
          rw [hframe _ (Or.inr (by omega)) (Or.inl (by omega))]; exact hbu_par idx hidx1
        rw [hread_p]
        obtain ⟨hvp, j, hj_lt, hidx_lt_j, hjeq⟩ := hpar_spec idx hidx1
        have hjp_lt : res.post.length - 1 - j < k := by dsimp only [idx, res] at hidx_lt_j ⊢; omega
        have hjp_rev : res.post.reverse[res.post.length - 1 - j]'(by simp; omega) = res.par v := by
          rw [List.getElem_reverse]
          have : res.post.length - 1 - (res.post.length - 1 - j) = j := by dsimp only [res]; omega
          simpa only [this] using hjeq
        rw [hpass (res.par v), ite_pos' ⟨res.post.length - 1 - j, by omega, hjp_lt, hjp_rev⟩,
          dpBudget_eq_dpPass_of_isVtParent inst q.f hvp]
    have hpar_fits : k ≠ 0 → Fits w (bScratch + 3 * inst.n + v.val) ∧
        Fits w (bScratch + 2 * inst.n + s.mem (bScratch + 3 * inst.n + v.val)) := by
      intro hk0
      have hidx1 : idx + 1 < res.post.length := by omega
      have hread_p : s.mem (bScratch + 3 * inst.n + v.val) = (res.par v).val := by
        rw [hframe _ (Or.inr (by omega)) (Or.inl (by omega))]; exact hbu_par idx hidx1
      rw [hread_p]; have := (res.par v).isLt
      exact ⟨hfit_fr.of_le (by omega), hfit_fr.of_le (by omega)⟩
    have hv_not_prev : ¬ ∃ (j : ℕ) (hj : j < res.post.length), j < k ∧
        res.post.reverse[j]'(by simp; omega) = v := by
      rintro ⟨j, hj, hjk, hjv⟩
      have heq : j = k := (List.Nodup.getElem_inj_iff hnd_rev).mp (hjv.trans hv_rev.symm)
      omega
    have hv_pass_zero : s.mem (bScratch + 2 * inst.n + v.val) = 0 := by
      rw [hpass v, ite_neg' hv_not_prev]
    have hnotM_ge2 : v ∉ q.markedSet → 2 ≤ dpActiveCnt inst.hT inst.s q.markedSet v := fun h ↦
      ((mem_virtualVerts_iff inst).mp hvV).2.resolve_left h
    have hsafe : VtTopDownStepSafe w (tdArgs, (k, (vtEmittedPrefix q k).length)) s :=
      vtTopDownStepSafe_mk (a := tdArgs) (k := k) (outLen := (vtEmittedPrefix q k).length)
        hread_v hread_inM hread_act hk_lt (hfit17.of_le (by omega))
        (hfit_fr.of_le (by dsimp only [tdArgs]; omega)) hpar_fits
        (hfit_fr.of_le (by dsimp only [tdArgs]; omega))
        (hfit_fr.of_le (by dsimp only [tdArgs]; omega))
        (hfit_fr.of_le (by dsimp only [tdArgs]; omega))
        (hfit_fr.of_le (by dsimp only [tdArgs]; omega))
        (hfit_fr.of_le (by omega)) (hfit_fr.of_le (by omega))
        (fun _ him hnotlt ↦ by
          have hv_notM : v ∉ q.markedSet := by intro hM; rw [ite_pos' hM] at him; exact him rfl
          have h2 := hnotM_ge2 hv_notM; omega)
    -- Relate vtEmittedPrefix q (k + 1) to vtEmittedPrefix q k
    have htake_succ : res.post.reverse.take (k + 1) = res.post.reverse.take k ++ [v] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some, hv_rev]
    have hem_succ : vtEmittedPrefix q (k + 1) =
        if dpEmits inst.hT inst.s q.markedSet q.f v then vtEmittedPrefix q k ++ [v]
        else vtEmittedPrefix q k := by
      dsimp only [vtEmittedPrefix]
      rw [htake_succ, List.filter_append, List.filter_cons, List.filter_nil]
      by_cases hem : dpEmits inst.hT inst.s q.markedSet q.f v
      · rw [ite_pos' hem, @decide_eq_true _ (Classical.propDecidable _) hem]; rfl
      · rw [ite_neg' hem, @decide_eq_false _ (Classical.propDecidable _) hem]
        exact List.append_nil _
    have hpar_fr : k ≠ 0 → tdArgs.bVtPar + v.val < s.frontier ∧
        tdArgs.bVtPass + s.mem (tdArgs.bVtPar + v.val) < s.frontier := fun hk0 ↦ by
      have hidx1 : idx + 1 < res.post.length := by omega
      have hread_p : s.mem (bScratch + 3 * inst.n + v.val) = (res.par v).val := by
        rw [hframe _ (Or.inr (by omega)) (Or.inl (by omega))]; exact hbu_par idx hidx1
      dsimp only [tdArgs]; rw [hread_p]; have := (res.par v).isLt; exact ⟨by omega, by omega⟩
    have hstep_mc : memoryCost (vtTopDownStep (tdArgs, (k, (vtEmittedPrefix q k).length))) s ≤
        6 := vtTopDownStep_cost_le tdArgs (k, (vtEmittedPrefix q k).length) s
    -- Helper for updating the bVtPass invariant when v gets dpPass v
    have hpass_upd : ∀ (s1 : Memory.State),
        s1.mem (bScratch + 2 * inst.n + v.val) = dpPass inst.hT inst.s q.markedSet q.f v →
        (∀ u : Fin inst.n, u ≠ v → s1.mem (bScratch + 2 * inst.n + u.val) =
          s.mem (bScratch + 2 * inst.n + u.val)) →
        ∀ u : Fin inst.n, s1.mem (bScratch + 2 * inst.n + u.val) =
          if ∃ (j : ℕ) (hj : j < res.post.length), j < k + 1 ∧
              res.post.reverse[j]'(by simp; omega) = u
          then dpPass inst.hT inst.s q.markedSet q.f u else 0 := by
      intro s1 hvs1 hoth u
      by_cases huv : u = v
      · subst huv; rw [hvs1, ite_pos' ⟨k, hk_lt, by omega, hv_rev⟩]
      · rw [hoth u huv, hpass u]
        have hiff : (∃ (j : ℕ) (hj : j < res.post.length), j < k ∧
              res.post.reverse[j]'(by simp; omega) = u) ↔
            (∃ (j : ℕ) (hj : j < res.post.length), j < k + 1 ∧
              res.post.reverse[j]'(by simp; omega) = u) := by
          constructor
          · rintro ⟨j, hj, hjk, hju⟩; exact ⟨j, hj, by omega, hju⟩
          · rintro ⟨j, hj, hjk, hju⟩
            by_cases hjk' : j = k
            · subst hjk'; exact (huv (hju.symm.trans hv_rev)).elim
            · exact ⟨j, hj, by omega, hju⟩
        by_cases hP : ∃ (j : ℕ) (hj : j < res.post.length), j < k ∧
            res.post.reverse[j]'(by simp; omega) = u
        · rw [ite_pos' hP, ite_pos' (hiff.mp hP)]
        · rw [ite_neg' hP, ite_neg' (mt hiff.mpr hP)]
    -- Case split on the 4 outcomes of vtTopDownStep
    have hstep_comb : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
        (vtTopDownStep (tdArgs, (k, (vtEmittedPrefix q k).length)))) ∧
      (Memory.spec 0).clientResult s
        (vtTopDownStep (tdArgs, (k, (vtEmittedPrefix q k).length))) =
        (k + 1, (vtEmittedPrefix q (k + 1)).length) ∧
      let s1 := (Memory.spec 0).clientState s
        (vtTopDownStep (tdArgs, (k, (vtEmittedPrefix q k).length)))
      s1.frontier = s₀.frontier ∧
      (∀ x, (x < bScratch + 2 * inst.n ∨ bScratch + 3 * inst.n ≤ x) →
        (x < bScratch + 8 * inst.n + 1 ∨ s₀.mem (handle + 15) ≤ x) → s1.mem x = s_bu.mem x) ∧
      (∀ u : Fin inst.n, s1.mem (bScratch + 2 * inst.n + u.val) =
        if ∃ (j : ℕ) (hj : j < res.post.length), j < k + 1 ∧
            res.post.reverse[j]'(by simp; omega) = u
        then dpPass inst.hT inst.s q.markedSet q.f u else 0) ∧
      (∀ (j : ℕ) (hj : j < (vtEmittedPrefix q (k + 1)).length),
        s1.mem (bScratch + 8 * inst.n + 1 + j) = ((vtEmittedPrefix q (k + 1))[j]'hj).val) := by
      by_cases hbpos : 0 < b_mem
      · by_cases hvM : v ∈ q.markedSet
        · have hem : dpEmits inst.hT inst.s q.markedSet q.f v :=
            (dpEmits_iff ..).mpr ⟨hb_eq ▸ hbpos, Or.inl hvM⟩
          have hdp0 : dpPass inst.hT inst.s q.markedSet q.f v = 0 :=
            dpPass_eq_zero_of_mem inst.hT inst.s q.markedSet q.f hvM
          have hem_len : (vtEmittedPrefix q (k + 1)).length = (vtEmittedPrefix q k).length + 1 := by
            rw [hem_succ, ite_pos' hem]; simp
          have him1 : s.mem (tdArgs.bVtInM + v.val) = 1 := by
            dsimp only [tdArgs]; rw [hread_inM, ite_pos' hvM]
          obtain ⟨hvh, hstep_st, hstep_res⟩ :=
            vtTopDownStep_emit_inM_exec (w := w) (a := tdArgs) (k := k)
              (outLen := (vtEmittedPrefix q k).length) hread_v hbpos him1
              (by dsimp only [tdArgs]; omega) hpar_fr (by dsimp only [tdArgs]; omega)
              (by dsimp only [tdArgs]; omega) (by dsimp only [tdArgs]; omega)
              (hfit_fr.of_le (by omega))
          let s1 : Memory.State := ⟨Function.update s.mem
            (bScratch + 8 * inst.n + 1 + (vtEmittedPrefix q k).length) v.val, s.frontier⟩
          refine ⟨hvh, hstep_res.trans (by rw [hem_len]), by rw [hstep_st]; exact hfr, ?_, ?_, ?_⟩
          · intro x hx1 hx2; rw [hstep_st]; dsimp only [tdArgs]
            rw [Function.update_of_ne (by omega)]; exact hframe x hx1 hx2
          · rw [hstep_st]
            exact hpass_upd s1
              (by dsimp only [s1]; rw [Function.update_of_ne (by omega), hv_pass_zero, hdp0])
              (fun u _ ↦ by
                dsimp only [s1]; rw [Function.update_of_ne (by have := u.isLt; omega)])
          · intro j hj; rw [hstep_st]; dsimp only [tdArgs]
            by_cases hjeq : j = (vtEmittedPrefix q k).length
            · subst hjeq; rw [Function.update_self]
              simp only [hem_succ, ite_pos' hem, List.getElem_append_right le_rfl, Nat.sub_self,
                List.getElem_singleton]
            · rw [Function.update_of_ne (by omega)]
              have hjlt : j < (vtEmittedPrefix q k).length := by omega
              simp only [hem_succ, ite_pos' hem, List.getElem_append_left hjlt]; exact hout j hjlt
        · have hge2 : 2 ≤ dpActiveCnt inst.hT inst.s q.markedSet v := hnotM_ge2 hvM
          have him0 : s.mem (tdArgs.bVtInM + v.val) ≠ 1 := by
            dsimp only [tdArgs]; rw [hread_inM, ite_neg' hvM]; decide
          by_cases hlt_ac : b_mem < dpActiveCnt inst.hT inst.s q.markedSet v
          · have hem : dpEmits inst.hT inst.s q.markedSet q.f v :=
              (dpEmits_iff ..).mpr ⟨hb_eq ▸ hbpos, Or.inr ⟨by omega, hb_eq ▸ hlt_ac⟩⟩
            have hdp0 : dpPass inst.hT inst.s q.markedSet q.f v = 0 :=
              dpPass_eq_zero_of_budget_lt inst.hT inst.s q.markedSet q.f hvM (by omega)
                (hb_eq ▸ hlt_ac)
            have hem_len : (vtEmittedPrefix q (k + 1)).length =
                (vtEmittedPrefix q k).length + 1 := by rw [hem_succ, ite_pos' hem]; simp
            obtain ⟨hvh, hstep_st, hstep_res⟩ :=
              vtTopDownStep_emit_branch_exec (w := w) (a := tdArgs) (k := k)
                (outLen := (vtEmittedPrefix q k).length) hread_v hbpos him0 hread_act hlt_ac
                (by dsimp only [tdArgs]; omega) hpar_fr (by dsimp only [tdArgs]; omega)
                (by dsimp only [tdArgs]; omega) (by dsimp only [tdArgs]; omega)
                (hfit_fr.of_le (by omega))
            let s1 : Memory.State := ⟨Function.update s.mem
              (bScratch + 8 * inst.n + 1 + (vtEmittedPrefix q k).length) v.val, s.frontier⟩
            refine ⟨hvh, hstep_res.trans (by rw [hem_len]), by rw [hstep_st]; exact hfr,
              ?_, ?_, ?_⟩
            · intro x hx1 hx2; rw [hstep_st]; dsimp only [tdArgs]
              rw [Function.update_of_ne (by omega)]; exact hframe x hx1 hx2
            · rw [hstep_st]
              exact hpass_upd s1
                (by dsimp only [s1]; rw [Function.update_of_ne (by omega), hv_pass_zero, hdp0])
                (fun u _ ↦ by
                  dsimp only [s1]; rw [Function.update_of_ne (by have := u.isLt; omega)])
            · intro j hj; rw [hstep_st]; dsimp only [tdArgs]
              by_cases hjeq : j = (vtEmittedPrefix q k).length
              · subst hjeq; rw [Function.update_self]
                simp only [hem_succ, ite_pos' hem, List.getElem_append_right le_rfl, Nat.sub_self,
                  List.getElem_singleton]
              · rw [Function.update_of_ne (by omega)]
                have hjlt : j < (vtEmittedPrefix q k).length := by omega
                simp only [hem_succ, ite_pos' hem, List.getElem_append_left hjlt]; exact hout j hjlt
          · have hnot_em : ¬ dpEmits inst.hT inst.s q.markedSet q.f v := by
              rw [dpEmits_iff]; rintro ⟨_, hvM' | ⟨_, hlt⟩⟩
              · exact hvM hvM'
              · omega
            have hdp_sub : dpPass inst.hT inst.s q.markedSet q.f v =
                b_mem - (dpActiveCnt inst.hT inst.s q.markedSet v - 1) := by
              rw [dpPass_eq_sub inst.hT inst.s q.markedSet q.f (by omega) hvM (by omega) (by omega),
                ← hb_eq]
            have hdp_fit : Fits w (b_mem - (dpActiveCnt inst.hT inst.s q.markedSet v - 1)) :=
              hf_fit.of_le (hdp_sub ▸ dpPass_le_f inst q.markedSet q.f v)
            have hem_eq : vtEmittedPrefix q (k + 1) = vtEmittedPrefix q k := by
              rw [hem_succ, ite_neg' hnot_em]
            obtain ⟨hvh, hstep_st, hstep_res⟩ :=
              vtTopDownStep_pass_exec (w := w) (a := tdArgs) (k := k)
                (outLen := (vtEmittedPrefix q k).length) hread_v hbpos him0 hread_act hlt_ac
                (by dsimp only [tdArgs]; omega) hpar_fr (by dsimp only [tdArgs]; omega)
                (by dsimp only [tdArgs]; omega) (by dsimp only [tdArgs]; omega) hdp_fit
            let s1 : Memory.State := ⟨Function.update s.mem (bScratch + 2 * inst.n + v.val)
              (b_mem - (dpActiveCnt inst.hT inst.s q.markedSet v - 1)), s.frontier⟩
            refine ⟨hvh, hstep_res.trans (by rw [hem_eq]), by rw [hstep_st]; exact hfr,
              ?_, ?_, ?_⟩
            · intro x hx1 hx2; rw [hstep_st]; dsimp only [tdArgs]
              rw [Function.update_of_ne (by omega)]; exact hframe x hx1 hx2
            · rw [hstep_st]
              exact hpass_upd s1 (by dsimp only [s1]; rw [Function.update_self, hdp_sub])
                (fun u huv ↦ by
                  dsimp only [s1]; rw [Function.update_of_ne (fun h ↦ huv (Fin.ext (by omega)))])
            · intro j hj; rw [hstep_st]; dsimp only [tdArgs]
              rw [Function.update_of_ne (by omega)]; simp only [hem_eq] at hj ⊢; exact hout j hj
      · have hb0 : dpBudget inst.hT inst.s q.markedSet q.f v = 0 := by omega
        have hnot_em : ¬ dpEmits inst.hT inst.s q.markedSet q.f v := by
          rw [dpEmits_iff]; intro ⟨h, _⟩; omega
        have hdp0 : dpPass inst.hT inst.s q.markedSet q.f v = 0 :=
          dpPass_eq_zero_of_budget_zero inst.hT inst.s q.markedSet q.f hb0
        have hem_eq : vtEmittedPrefix q (k + 1) = vtEmittedPrefix q k := by
          rw [hem_succ, ite_neg' hnot_em]
        obtain ⟨hvh, hstep_st, hstep_res⟩ :=
          vtTopDownStep_zero_exec (w := w) (a := tdArgs) (k := k)
            (outLen := (vtEmittedPrefix q k).length) hread_v hbpos
            (by dsimp only [tdArgs]; omega) hpar_fr
        refine ⟨hvh, hstep_res.trans (by rw [hem_eq]), by rw [hstep_st]; exact hfr,
          by rw [hstep_st]; exact hframe, ?_, ?_⟩
        · rw [hstep_st]
          exact hpass_upd s (by rw [hv_pass_zero, hdp0]) (fun _ _ ↦ rfl)
        · intro j hj; rw [hstep_st]; simp only [hem_eq] at hj ⊢; exact hout j hj
    obtain ⟨hstep_vh, hstep_res, hfr1, hframe1, hpass1, hout1⟩ := hstep_comb
    obtain ⟨hsafe_r, hvh_r, hmc_r, hres_r, hfr_r, hframe_r, hpass_r, hout_r⟩ :=
      ih (k + 1) ((Memory.spec 0).clientState s
        (vtTopDownStep (tdArgs, (k, (vtEmittedPrefix q k).length))))
        (by omega) hfr1 hframe1 hpass1 hout1
    refine ⟨⟨hsafe, by rw [hstep_res]; exact hsafe_r⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [iterate_succ]; refine validHistory_bind_step hstep_vh ?_; rw [hstep_res]; exact hvh_r
    · rw [iterate_succ, memoryCost_bind_eq, hstep_res]
      dsimp only [tdArgs, bScratch, res] at hstep_mc hmc_r ⊢; omega
    · rw [iterate_succ, clientResult_bind (D := Memory.spec 0), hstep_res]; exact hres_r
    · rw [iterate_succ, clientState_bind (D := Memory.spec 0), hstep_res]; exact hfr_r
    · intro x hx1 hx2
      rw [iterate_succ, clientState_bind (D := Memory.spec 0), hstep_res]; exact hframe_r x hx1 hx2
    · intro u
      rw [iterate_succ, clientState_bind (D := Memory.spec 0), hstep_res]; exact hpass_r u
    · intro j hj
      rw [iterate_succ, clientState_bind (D := Memory.spec 0), hstep_res]; exact hout_r j hj

/-! ### Phase 6: Restoring Scratch Slots to Zero in `O(|M|)` Time -/

private lemma vtClean_loop_spec {inst : TreeInstance} (q : QueryInstance inst)
    {w handle : ℕ} {s₀ s_out : Memory.State} (hpre : PreprocessedTree inst w handle s₀)
    (hout_post : ∀ (j : ℕ)
      (hj : j < (vtBuild inst q.markedList_head q.markedList.tail).post.length),
      s_out.mem (s₀.mem (handle + 8) + 6 * inst.n + j) =
        ((vtBuild inst q.markedList_head q.markedList.tail).post[j]'hj).val) :
    let bScratch := s₀.mem (handle + 8)
    let res := vtBuild inst q.markedList_head q.markedList.tail
    let clArgs : VtCleanArgs :=
      ⟨bScratch, bScratch + inst.n, bScratch + 2 * inst.n, bScratch + 6 * inst.n⟩
    ∀ (rem i : ℕ) (s : Memory.State),
      i + rem = res.post.length →
      s.frontier = s₀.frontier →
      (∀ x, x < bScratch ∨ bScratch + 3 * inst.n ≤ x → s.mem x = s_out.mem x) →
      (∀ u : Fin inst.n,
        (u ∉ virtualVerts inst q.markedSet ∨
          ∃ (j : ℕ) (hj : j < res.post.length), j < i ∧ res.post[j]'hj = u) →
        s.mem (bScratch + u.val) = 0 ∧ s.mem (bScratch + inst.n + u.val) = 0 ∧
        s.mem (bScratch + 2 * inst.n + u.val) = 0) →
      let p := iterate vtCleanStep clArgs rem i
      let s' := (Memory.spec 0).clientState s p
      iterationSafe vtCleanStep VtCleanStepSafe w clArgs rem i s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ 4 * rem ∧
      s'.frontier = s₀.frontier ∧
      (∀ x, x < bScratch ∨ bScratch + 3 * inst.n ≤ x → s'.mem x = s_out.mem x) ∧
      (∀ t < 3 * inst.n, s'.mem (bScratch + t) = 0) := by
  dsimp only
  let bScratch := s₀.mem (handle + 8)
  set res := vtBuild inst q.markedList_head q.markedList.tail
  have hspec := vtBuild_spec inst q.markedList_head q.markedList.tail
    (by rw [← q.markedList_eq_cons]; exact q.markedList_sorted)
  have hM_eq : (q.markedList_head :: q.markedList.tail).toFinset = q.markedSet := by
    rw [← q.markedList_eq_cons]; rfl
  have hcov : res.post.toFinset = virtualVerts inst q.markedSet := by
    rw [← hM_eq]; exact hspec.2.2.1
  obtain ⟨hlen_le_n, hws_le, hws_eq, hfit_fr, hfit17⟩ := vtPost_pre_bounds q hpre
  change res.post.length ≤ inst.n at hlen_le_n
  have hws_eq_b : s₀.mem (handle + 15) = bScratch + 11 * inst.n + 2 := hws_eq
  let clArgs : VtCleanArgs :=
    ⟨bScratch, bScratch + inst.n, bScratch + 2 * inst.n, bScratch + 6 * inst.n⟩
  intro rem
  induction rem with
  | zero =>
    intro i s hi hfr hframe hzero
    have hi_eq : i = res.post.length := by omega
    refine ⟨trivial, validHistory_pure w s i, by rw [iterate_zero, memoryCost_pure],
      hfr, hframe, fun t ht ↦ ?_⟩
    rw [iterate_zero, clientState_pure]
    have hall : ∀ u : Fin inst.n, s.mem (bScratch + u.val) = 0 ∧
        s.mem (bScratch + inst.n + u.val) = 0 ∧ s.mem (bScratch + 2 * inst.n + u.val) = 0 := by
      intro u
      by_cases hu : u ∈ virtualVerts inst q.markedSet
      · obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hcov.symm ▸ hu))
        exact hzero u (Or.inr ⟨j, hj, by omega, hju⟩)
      · exact hzero u (Or.inl hu)
    by_cases h1 : t < inst.n
    · exact (hall ⟨t, h1⟩).1
    · by_cases h2 : t < 2 * inst.n
      · have := (hall ⟨t - inst.n, by omega⟩).2.1
        simpa [show bScratch + inst.n + (t - inst.n) = bScratch + t by omega] using this
      · have := (hall ⟨t - 2 * inst.n, by omega⟩).2.2
        simpa [show bScratch + 2 * inst.n + (t - 2 * inst.n) = bScratch + t by omega] using this
  | succ r ih =>
    intro i s hi hfr hframe hzero
    have hi_lt : i < res.post.length := by omega
    set v := res.post[i]'hi_lt
    have hv_lt := v.isLt
    have hread_v : s.mem (bScratch + 6 * inst.n + i) = v.val := by
      rw [hframe _ (Or.inr (by omega))]; exact hout_post i hi_lt
    let m1 := Function.update s.mem (bScratch + v.val) 0
    let m2 := Function.update m1 (bScratch + inst.n + v.val) 0
    let m3 := Function.update m2 (bScratch + 2 * inst.n + v.val) 0
    let s1 : Memory.State := ⟨m3, s.frontier⟩
    have hstep_safe : VtCleanStepSafe w (clArgs, i) s :=
      vtCleanStepSafe_mk (a := clArgs) (i := i) hread_v (hfit17.of_le (by omega))
        (hfit_fr.of_le (by dsimp only [clArgs]; omega))
        (hfit_fr.of_le (by dsimp only [clArgs]; omega))
        (hfit_fr.of_le (by dsimp only [clArgs]; omega))
        (hfit_fr.of_le (by dsimp only [clArgs]; omega)) (hfit_fr.of_le (by omega))
    obtain ⟨hstep_vh, hstep_st, hstep_res, hstep_mc⟩ :=
      vtCleanStep_exec (w := w) (a := clArgs) (i := i) hread_v
        (by dsimp only [clArgs]; omega) (by dsimp only [clArgs]; omega)
        (by dsimp only [clArgs]; omega) (by dsimp only [clArgs]; omega)
        (hfit17.of_le (by omega))
    have hstep_st' : (Memory.spec 0).clientState s (vtCleanStep (clArgs, i)) = s1 := hstep_st
    have hframe1 : ∀ x, x < bScratch ∨ bScratch + 3 * inst.n ≤ x → s1.mem x = s_out.mem x :=
      fun x hx ↦ by
        dsimp only [s1, m3, m2, m1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hframe x hx
    have hzero1 : ∀ u : Fin inst.n,
        (u ∉ virtualVerts inst q.markedSet ∨
          ∃ (j : ℕ) (hj : j < res.post.length), j < i + 1 ∧ res.post[j]'hj = u) →
        s1.mem (bScratch + u.val) = 0 ∧ s1.mem (bScratch + inst.n + u.val) = 0 ∧
        s1.mem (bScratch + 2 * inst.n + u.val) = 0 := by
      intro u hu; dsimp only [s1, m3, m2, m1]
      by_cases huv : u = v
      · subst huv
        refine ⟨?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]
        · rw [Function.update_of_ne (by omega), Function.update_self]
        · rw [Function.update_self]
      · have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
        have hu_prev : u ∉ virtualVerts inst q.markedSet ∨
            ∃ (j : ℕ) (hj : j < res.post.length), j < i ∧ res.post[j]'hj = u := by
          rcases hu with h | ⟨j, hj, hji, hju⟩
          · exact Or.inl h
          · by_cases hjeq : j = i
            · subst hjeq; exact (huv hju.symm).elim
            · exact Or.inr ⟨j, hj, by omega, hju⟩
        obtain ⟨h1, h2, h3⟩ := hzero u hu_prev
        have := u.isLt
        refine ⟨?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact h1
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact h2
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact h3
    obtain ⟨hsafe_r, hvh_r, hmc_r, hfr_r, hframe_r, hzero_r⟩ :=
      ih (i + 1) s1 (by omega) hfr hframe1 hzero1
    refine ⟨⟨hstep_safe, by rw [hstep_res, hstep_st']; exact hsafe_r⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [iterate_succ]; refine validHistory_bind_step hstep_vh ?_
      rw [hstep_res, hstep_st']; exact hvh_r
    · rw [iterate_succ, memoryCost_bind_eq, hstep_mc, hstep_res, hstep_st']; omega
    · rw [iterate_succ, clientState_bind (D := Memory.spec 0), hstep_res, hstep_st']; exact hfr_r
    · intro x hx
      rw [iterate_succ, clientState_bind (D := Memory.spec 0), hstep_res, hstep_st']
      exact hframe_r x hx
    · intro t ht
      rw [iterate_succ, clientState_bind (D := Memory.spec 0), hstep_res, hstep_st']
      exact hzero_r t ht

/-! ### Combined `vtQueryProg` Specification -/

theorem vtQueryProg_spec {inst : TreeInstance} (q : QueryInstance inst)
    {w handle qBase : ℕ} {s₀ : Memory.State} (hpre : PreprocessedTree inst w handle s₀)
    (hf_fit : Fits w q.f)
    (hq_fr : qBase + q.markedList.length ≤ s₀.frontier)
    (hq_disj : qBase + q.markedList.length ≤ s₀.mem (handle + 8) ∨ s₀.mem (handle + 15) ≤ qBase)
    (hq_mem : ∀ (i : ℕ) (hi : i < q.markedList.length),
      s₀.mem (qBase + i) = (q.markedList[i]'hi).val) :
    let a : VtQueryArgs := ⟨handle, q.f, qBase, q.markedList.length⟩
    let p := vtQueryProg a
    let s' := (Memory.spec 0).clientState s₀ p
    let outPtr := (Memory.spec 0).clientResult s₀ p
    VtQuerySafe w a s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
    memoryCost p s₀ + VtQueryWork a s₀ ≤ 137 * q.markedList.length ∧
    outPtr = s₀.mem (handle + 8) + 8 * inst.n ∧
    s'.frontier = s₀.frontier ∧
    PreprocessedTree inst w handle s' ∧
    (∀ x, x < s₀.mem (handle + 8) ∨ s₀.mem (handle + 15) ≤ x → s'.mem x = s₀.mem x) ∧
    ∃ L : List (Fin inst.n),
      L.Nodup ∧
      L.toFinset = algFLCA inst.hT inst.s q.markedSet q.markedSet_nonempty q.f ∧
      outputList s'.mem outPtr = L.map Fin.val := by
  dsimp only
  let bScratch := s₀.mem (handle + 8)
  let m := q.markedList.length
  set res := vtBuild inst q.markedList_head q.markedList.tail
  obtain ⟨hnd, hcov, htot_le_2m, hne, _, _⟩ := vtBuild_query_spec q
  have htot_pos : 1 ≤ res.post.length := List.length_pos_iff.mpr hne
  obtain ⟨htot_le_n, hws_le, hws_eq, hfit_fr, hfit17⟩ := vtPost_pre_bounds q hpre
  change res.post.length ≤ inst.n at htot_le_n
  have hws_eq_b : s₀.mem (handle + 15) = bScratch + 11 * inst.n + 2 := hws_eq
  have hm_pos := q.markedList_length_pos
  have hsp_ge := hpre.bSparse_ge
  have hmi_eq := hpre.bMicro_eq
  have hsc_eq := hpre.bScratch_eq
  -- Phases 1–3
  let bdArgs : VtBuildDriverArgs :=
    ⟨handle, qBase, m, s₀.mem (handle + 12), bScratch,
      bScratch + 3 * inst.n, bScratch + 4 * inst.n, bScratch + 6 * inst.n⟩
  obtain ⟨hbd_safe, hbd_vh, hbd_cost, hbd_res, hbd_fr, hbd_frame, hbd_inM, hbd_act0, hbd_pass0,
      hbd_post, hbd_par⟩ := vtBuildAndFlushProg_spec q hpre hq_fr hq_disj hq_mem
  obtain ⟨s_bd, hs_bd⟩ : ∃ s, s = (Memory.spec 0).clientState s₀
      (vtBuildAndFlushProg bdArgs) := ⟨_, rfl⟩
  rw [← hs_bd] at hbd_fr hbd_frame hbd_inM hbd_act0 hbd_pass0 hbd_post hbd_par
  -- Phase 4
  let buArgs : VtBottomUpArgs := ⟨bScratch + 3 * inst.n, bScratch + 6 * inst.n, bScratch + inst.n⟩
  obtain ⟨hbu_safe, hbu_vh, hbu_mc, hbu_fr, hbu_frame, hbu_cnt⟩ :=
    vtBottomUp_loop_spec q hpre hbd_post hbd_par (res.post.length - 1) 0 s_bd
      (Nat.zero_add _) hbd_fr (fun _ _ ↦ rfl) (fun v ↦ by simpa using hbd_act0 v)
  obtain ⟨s_bu, hs_bu⟩ : ∃ s, s = (Memory.spec 0).clientState s_bd
      (iterate vtBottomUpStep buArgs (res.post.length - 1) 0) := ⟨_, rfl⟩
  rw [← hs_bu] at hbu_fr hbu_frame hbu_cnt
  have hbu_act : ∀ v : Fin inst.n, s_bu.mem (bScratch + inst.n + v.val) =
      if v ∈ virtualVerts inst q.markedSet then
        dpActiveCnt inst.hT inst.s q.markedSet v else 0 := by
    intro v; rw [hbu_cnt v]; exact (by convert vtBottomUp_counts q v)
  -- Phase 5
  let tdArgs : VtTopDownArgs :=
    ⟨q.f, res.post.length, bScratch, bScratch + inst.n, bScratch + 2 * inst.n,
      bScratch + 3 * inst.n, bScratch + 6 * inst.n, bScratch + 8 * inst.n⟩
  obtain ⟨htd_safe, htd_vh, htd_mc, htd_res, htd_fr, htd_frame, htd_pass, htd_out⟩ :=
    vtTopDown_loop_spec q hpre hf_fit hbu_fr
      (fun v ↦ by rw [hbu_frame _ (Or.inl (by have := v.isLt; omega))]; exact hbd_inM v)
      hbu_act
      (fun j hj ↦ by rw [hbu_frame _ (Or.inr (by omega))]; exact hbd_post j hj)
      (fun j hj ↦ by rw [hbu_frame _ (Or.inr (by omega))]; exact hbd_par j hj)
      res.post.length 0 s_bu (Nat.zero_add _) hbu_fr (fun _ _ _ ↦ rfl)
      (fun v ↦ by
        rw [ite_neg' (by rintro ⟨j, _, hj, _⟩; omega), hbu_frame _ (Or.inr (by omega))]
        exact hbd_pass0 v)
      (fun j hj ↦ by simp [vtEmittedPrefix] at hj)
  have hem0 : (vtEmittedPrefix q 0).length = 0 := rfl
  rw [hem0] at htd_safe htd_vh htd_mc htd_res htd_fr htd_frame htd_pass htd_out
  obtain ⟨s_td, hs_td⟩ : ∃ s, s = (Memory.spec 0).clientState s_bu
      (iterate vtTopDownStep tdArgs res.post.length (0, 0)) := ⟨_, rfl⟩
  dsimp only [tdArgs, bScratch] at hs_td htd_fr htd_frame htd_pass htd_out
  rw [← hs_td] at htd_fr htd_frame htd_pass htd_out
  set outVerts := vtEmittedPrefix q res.post.length
  have hout_len_le : outVerts.length ≤ inst.n := by
    dsimp only [outVerts, vtEmittedPrefix]
    exact (List.length_filter_le _ _).trans (by rw [List.length_take]; simp; omega)
  let s_out : Memory.State := ⟨Function.update s_td.mem (bScratch + 8 * inst.n) outVerts.length,
    s_td.frontier⟩
  -- Phase 6
  let clArgs : VtCleanArgs :=
    ⟨bScratch, bScratch + inst.n, bScratch + 2 * inst.n, bScratch + 6 * inst.n⟩
  have hout_post : ∀ (j : ℕ) (hj : j < res.post.length),
      s_out.mem (bScratch + 6 * inst.n + j) = (res.post[j]'hj).val := fun j hj ↦ by
    dsimp only [s_out]
    rw [Function.update_of_ne (by omega), htd_frame _ (Or.inr (by omega)) (Or.inl (by omega)),
      hbu_frame _ (Or.inr (by omega)), hbd_post j hj]
  obtain ⟨hcl_safe, hcl_vh, hcl_mc, hcl_fr, hcl_frame, hcl_zero⟩ :=
    vtClean_loop_spec q hpre hout_post res.post.length 0 s_out (Nat.zero_add _) htd_fr
      (fun _ _ ↦ rfl) (fun u hu ↦ by
        have hu_notV : u ∉ virtualVerts inst q.markedSet :=
          hu.resolve_right (by rintro ⟨_, _, h, _⟩; omega)
        have hu_notM : u ∉ q.markedSet := fun h ↦ hu_notV (subset_virtualVerts inst _ h)
        have hu_lt := u.isLt
        dsimp only [s_out]
        refine ⟨?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega),
            htd_frame _ (Or.inl (by omega)) (Or.inl (by omega)),
            hbu_frame _ (Or.inl (by omega)), hbd_inM u, ite_neg' hu_notM]
        · rw [Function.update_of_ne (by omega),
            htd_frame _ (Or.inl (by omega)) (Or.inl (by omega)), hbu_act u, ite_neg' hu_notV]
        · rw [Function.update_of_ne (by omega), htd_pass u, ite_neg' hu_notV])
  obtain ⟨s_cl, hs_cl⟩ : ∃ s, s = (Memory.spec 0).clientState s_out
      (iterate vtCleanStep clArgs res.post.length 0) := ⟨_, rfl⟩
  rw [← hs_cl] at hcl_fr hcl_frame hcl_zero
  -- Assemble vtDpAndCleanProg and vtQueryProg
  have hdp_safe : VtDpAndCleanSafe w tdArgs s_bd :=
    vtDpAndCleanSafe_mk (w := w) (a := tdArgs) hs_bu htd_res hs_td htot_pos
      (hfit17.of_le (by omega)) hbu_safe htd_safe hcl_safe
  obtain ⟨hdp_vh, hdp_st, hdp_res, hdp_mc⟩ :=
    vtDpAndCleanProg_exec (w := w) (a := tdArgs) hs_bu htd_res hs_td hs_cl hbu_vh htd_vh
      (by dsimp only [tdArgs, bScratch]; omega) (hfit_fr.of_le (by omega)) hcl_vh
  have hdp_cost : memoryCost (vtDpAndCleanProg tdArgs) s_bd + VtDpAndCleanWork tdArgs s_bd ≤
      34 * m := by
    have hwk : VtDpAndCleanWork tdArgs s_bd =
        (res.post.length - 1) + res.post.length + res.post.length := rfl
    rw [hdp_mc, hwk]
    dsimp only [tdArgs, buArgs, clArgs, bScratch, res, s_out] at hbu_mc htd_mc hcl_mc ⊢; omega
  let a : VtQueryArgs := ⟨handle, q.f, qBase, m⟩
  have hq_safe : VtQuerySafe w a s₀ :=
    vtQuerySafe_mk (w := w) (a := a) hpre.hdr_n rfl rfl hbd_res hs_bd (hfit17.of_le (by omega))
      (hfit_fr.of_le (by dsimp only [a, bScratch] at hws_eq_b ⊢; omega))
      (hfit_fr.of_le (by dsimp only [a]; omega)) hbd_safe hdp_safe
  obtain ⟨hq_vh, hq_st_raw, hq_res_raw, hq_mc⟩ :=
    vtQueryProg_exec (w := w) (a := a) hpre.hdr_n rfl rfl (by dsimp only [a]; omega)
      (by dsimp only [a]; omega) (by dsimp only [a]; omega) hbd_res hs_bd hbd_vh hdp_vh
  have hq_st : (Memory.spec 0).clientState s₀ (vtQueryProg a) = s_cl := hq_st_raw.trans hdp_st
  have hq_res : (Memory.spec 0).clientResult s₀ (vtQueryProg a) = bScratch + 8 * inst.n :=
    hq_res_raw.trans hdp_res
  have hq_cost : memoryCost (vtQueryProg a) s₀ + VtQueryWork a s₀ ≤ 137 * m := by
    have hwk : VtQueryWork a s₀ =
        VtBuildAndFlushWork bdArgs s₀ + VtDpAndCleanWork tdArgs s_bd :=
      vtQueryWork_eq (a := a) hpre.hdr_n rfl rfl hbd_res hs_bd
    rw [hq_mc, hwk]; dsimp only [a, bdArgs, tdArgs, bScratch, m, res] at hbd_cost hdp_cost ⊢; omega
  have hframe_all : ∀ x, x < bScratch ∨ s₀.mem (handle + 15) ≤ x → s_cl.mem x = s₀.mem x := by
    intro x hx
    rw [hcl_frame x (by rcases hx with h1 | h2 <;> [left; right] <;> omega)]
    dsimp only [s_out]
    rw [Function.update_of_ne (by rcases hx with h1 | h2 <;> omega),
      htd_frame x (by rcases hx with h1 | h2 <;> [left; right] <;> omega)
        (by rcases hx with h1 | h2 <;> [left; right] <;> omega),
      hbu_frame x (by rcases hx with h1 | h2 <;> [left; right] <;> omega),
      hbd_frame x (by rcases hx with h1 | h2 <;> [left; right] <;> omega)]
  have hpre_cl : PreprocessedTree inst w handle s_cl :=
    hpre.preserved_of_scratch_write (by omega) (by rw [hcl_fr]; exact hfit_fr)
      (fun x hx ↦ hframe_all x (Or.inl hx)) hcl_zero
  have hout_list : outputList s_cl.mem (bScratch + 8 * inst.n) = outVerts.map Fin.val := by
    rw [outputList_eq_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [hcl_frame _ (Or.inr (by omega))]
      dsimp only [s_out]; rw [Function.update_self, List.length_map]
    · dsimp only [Block.read]
      rw [hcl_frame _ (Or.inr (by omega))]
      dsimp only [s_out]
      rw [Function.update_of_ne (by omega)]
      dsimp only [bScratch]
      change s_td.mem _ = (outVerts.map Fin.val)[i.val]'i.isLt
      rw [List.getElem_map]
      simpa only [Nat.add_assoc] using htd_out i.val (by simpa using i.isLt)
  have hnodup_out : outVerts.Nodup :=
    (List.nodup_reverse.mpr hnd).take.filter _
  have hfinset_out : outVerts.toFinset =
      algFLCA inst.hT inst.s q.markedSet q.markedSet_nonempty q.f := by
    have htake_all : (vtBuild inst q.markedList_head q.markedList.tail).post.reverse.take
        res.post.length = res.post.reverse :=
      List.take_of_length_le (by rw [List.length_reverse])
    ext v
    simp only [outVerts, vtEmittedPrefix, htake_all, List.mem_toFinset, List.mem_filter,
      List.mem_reverse, decide_eq_true_eq]
    rw [← dpEmits_iff_mem_algFLCA inst.hT inst.s q.markedSet_nonempty q.hf v]
    refine ⟨fun h ↦ h.2, fun hem ↦ ⟨?_, hem⟩⟩
    exact List.mem_toFinset.mp (hcov.symm ▸ mem_virtualVerts_of_dpEmits inst hem)
  refine ⟨hq_safe, hq_vh, hq_cost, hq_res, by rw [hq_st]; exact hcl_fr,
    by rw [hq_st]; exact hpre_cl,
    by rw [hq_st]; exact hframe_all, outVerts, hnodup_out, hfinset_out,
    by rw [hq_st, hq_res]; exact hout_list⟩

end VtInternal

/-! ### Headline Uniform `O(|M|)` Query and Multi-Query Word-RAM Theorems -/

public section

/-- **Theorem 1(3) (second statement) and Claim 7 Repair (`thm:FLCA`, `cl:runtime`,
`main.tex:196, 374–419`) — Single Query**:
there exists a uniform deterministic width-blind standard-basis Word-RAM program `progQ`
(`Program .standard rQ`, `¬ progQ.ReadsWidth`, `progQ.IsRandFree`) and an absolute constant
`KQ > 0` such that, for any preprocessed tree (`PreprocessedTree inst w handle`), any `f ≥ 1`
fitting in a word, and any nonempty `firstIdx`-sorted marked vertex list `M` placed at any
disjoint address `[qBase, qBase + |M|)`, `progQ` computes a duplicate-free list whose finset is
`FLCA(M, f)` in at most `KQ * |M|` instructions (uniform in `f`, `n`, and `w`), while preserving
`PreprocessedTree` and all memory outside the scratch region `[bScratch, wsEnd)`. -/
theorem exists_virtual_tree_flca_wordRAM_query :
    ∃ (rQ KQ : ℕ), 0 < KQ ∧ ∃ (progQ : Program .standard rQ) (frQ : Fin rQ) (srcQ : Fin 4 → Fin rQ),
      ¬ progQ.ReadsWidth ∧ progQ.IsRandFree ∧
      Function.Injective srcQ ∧ (∀ j : Fin 4, srcQ j ≠ frQ) ∧
      ∀ {w handle qBase : ℕ} (inst : TreeInstance) (q : QueryInstance inst) (xQ : Data rQ),
        xQ.Bounded w →
        PreprocessedTree inst w handle (memoryState frQ xQ) →
        Fits w q.f →
        qBase + q.markedList.length ≤ (memoryState frQ xQ).frontier →
        (qBase + q.markedList.length ≤ xQ.mem (handle + 8) ∨ xQ.mem (handle + 15) ≤ qBase) →
        (∀ (i : ℕ) (hi : i < q.markedList.length),
          xQ.mem (qBase + i) = (q.markedList[i]'hi).val) →
        xQ.regs (srcQ 0) = handle →
        xQ.regs (srcQ 1) = q.f →
        xQ.regs (srcQ 2) = qBase →
        xQ.regs (srcQ 3) = q.markedList.length →
        ∃ (pcQ : ℕ) (yQ : Data rQ) (stepsQ outPtr : ℕ) (L : List (Fin inst.n)),
          Runs w progQ ⟨0, xQ⟩ ⟨pcQ, yQ⟩ stepsQ ∧
          yQ.Bounded w ∧
          step w progQ ⟨pcQ, yQ⟩ = .halt outPtr ∧
          stepsQ + 1 ≤ KQ * q.markedList.length ∧
          L.Nodup ∧
          L.toFinset = algFLCA inst.hT inst.s q.markedSet q.markedSet_nonempty q.f ∧
          outputList yQ.mem outPtr = L.map Fin.val ∧
          (memoryState frQ yQ).frontier = (memoryState frQ xQ).frontier ∧
          PreprocessedTree inst w handle (memoryState frQ yQ) ∧
          (∀ x, x < xQ.mem (handle + 8) ∨ xQ.mem (handle + 15) ≤ x → yQ.mem x = xQ.mem x) := by
  obtain ⟨rQ, CQ, pcQ, progQ, hnwQ, hrfQ, frQ, srcQ, hsrc_inj, hsrc_fr, heQ⟩ :=
    exists_standard_basis_from_state vtQueryProg_realizes (0 : Fin 1)
  refine ⟨rQ, 138 * CQ + 2, by omega, progQ, frQ, srcQ, hnwQ, hrfQ, hsrc_inj, hsrc_fr, ?_⟩
  intro w handle qBase inst q xQ hxB hpre hf_fit hq_fr hq_disj hq_mem h0 h1 h2 h3
  set qa : VtQueryArgs := ⟨handle, q.f, qBase, q.markedList.length⟩
  have harg : ∀ j : Fin 4, xQ.regs (srcQ j) = encVtQueryArgs qa j := by
    rintro ⟨_ | _ | _ | _ | _, hj⟩
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · omega
  obtain ⟨hsafe, hvh, hcost, hres, hfr', hpre', hframe, L, hnodup, hfinset, hout⟩ :=
    vtQueryProg_spec q hpre hf_fit hq_fr hq_disj hq_mem
  obtain ⟨yQ, stepsQ, hruns, hyB, hhalt, hmem, hsteps⟩ := heQ w qa xQ hxB harg hsafe hvh
  dsimp only [wordWords] at hhalt
  have hm_pos := q.markedList_length_pos
  refine ⟨pcQ, yQ, stepsQ, (Memory.spec 0).clientResult (memoryState frQ xQ) (vtQueryProg qa), L,
    hruns, hyB, hhalt, ?_, hnodup, hfinset,
    (show yQ.mem = _ from congrArg Memory.State.mem hmem) ▸ hout,
    (congrArg Memory.State.frontier hmem).trans hfr', hmem ▸ hpre',
    fun x hx ↦ (show yQ.mem = _ from congrArg Memory.State.mem hmem) ▸ hframe x hx⟩
  have hcost' : memoryCost (vtQueryProg qa) (memoryState frQ xQ) +
      VtQueryWork qa (memoryState frQ xQ) + 1 ≤ 138 * q.markedList.length := by
    change memoryCost (vtQueryProg ⟨handle, q.f, qBase, q.markedList.length⟩) _ +
      VtQueryWork ⟨handle, q.f, qBase, q.markedList.length⟩ _ + 1 ≤ _
    omega
  have hmul := Nat.mul_le_mul_left CQ hcost'
  have hexp : CQ * (138 * q.markedList.length) + 1 ≤ (138 * CQ + 2) * q.markedList.length := by
    rw [← Nat.mul_assoc, Nat.mul_comm CQ 138, Nat.add_mul]
    omega
  omega

/-- Sequential execution of `progQ` over a list of queries `(q, qBase)` sharing one live evolving
Word-RAM memory state `s` (loading only the 4 argument registers `srcQ 0..3` between queries,
never re-preprocessing or resetting scratch memory). -/
def ExecutesQuerySeq {rQ : ℕ} (progQ : Program .standard rQ) (frQ : Fin rQ)
    (srcQ : Fin 4 → Fin rQ) (KQ w handle : ℕ) (inst : TreeInstance)
    (s : Memory.State) : List (QueryInstance inst × ℕ) → Prop
  | [] => True
  | (q, qBase) :: rest =>
    ∃ (xQ yQ : Data rQ) (pcQ stepsQ outPtr : ℕ) (L : List (Fin inst.n)),
      xQ.Bounded w ∧
      memoryState frQ xQ = s ∧
      xQ.regs (srcQ 0) = handle ∧ xQ.regs (srcQ 1) = q.f ∧
      xQ.regs (srcQ 2) = qBase ∧ xQ.regs (srcQ 3) = q.markedList.length ∧
      Runs w progQ ⟨0, xQ⟩ ⟨pcQ, yQ⟩ stepsQ ∧
      yQ.Bounded w ∧
      step w progQ ⟨pcQ, yQ⟩ = .halt outPtr ∧
      stepsQ + 1 ≤ KQ * q.markedList.length ∧
      L.Nodup ∧
      L.toFinset = algFLCA inst.hT inst.s q.markedSet q.markedSet_nonempty q.f ∧
      outputList yQ.mem outPtr = L.map Fin.val ∧
      ExecutesQuerySeq progQ frQ srcQ KQ w handle inst (memoryState frQ yQ) rest

/-- **End-to-End Multi-Query Word-RAM Theorem (`O(n)` Preprocessing + `O(|M|)` Per Query)**:
there exist ONE `O(n)` preprocessing program `progPre` and ONE `O(|M|)` query program `progQ`
(both deterministic, width-blind, standard-basis) such that:
1. `progPre` preprocesses any CSR-encoded rooted tree `inst` in `≤ KPre * (inst.n + 1)`
   instructions into a handle `handle` satisfying `PreprocessedTree`;
2. Starting from ANY well-formed memory extension `s_load` of the preprocessed memory holding any
   finite sequence of `firstIdx`-sorted queries `qs = [(q_1, qBase_1), ..., (q_k, qBase_k)]` at
   addresses disjoint from the scratch region `[bScratch, wsEnd)`, `progQ` answers EVERY query
   sequentially in-place on the live evolving memory state (zero re-preprocessing or resets),
   each query `j` taking `≤ KQ * |M_j|` instructions. -/
theorem exists_virtual_tree_flca_wordRAM_multi_query :
    ∃ (rPre rQ KPre KQ : ℕ), 0 < KPre ∧ 0 < KQ ∧
    ∃ (progPre : Program .standard rPre) (progQ : Program .standard rQ)
      (frPre : Fin rPre) (frQ : Fin rQ) (srcQ : Fin 4 → Fin rQ),
      ¬ progPre.ReadsWidth ∧ progPre.IsRandFree ∧
      ¬ progQ.ReadsWidth ∧ progQ.IsRandFree ∧
      ∀ {w : ℕ} (inst : TreeInstance), Fits w inst.wordBound →
        ∃ (pcPre : ℕ) (yPre : Data rPre) (stepsPre handle : ℕ),
          Runs w progPre (.init inst.encode) ⟨pcPre, yPre⟩ stepsPre ∧
          yPre.Bounded w ∧
          step w progPre ⟨pcPre, yPre⟩ = .halt handle ∧
          stepsPre + 1 ≤ KPre * (inst.n + 1) ∧
          (memoryState frPre yPre).frontier ≤ inst.wordBound ∧
          PreprocessedTree inst w handle (memoryState frPre yPre) ∧
          ∀ (s_load : Memory.State) (qs : List (QueryInstance inst × ℕ)),
            Memory.WellFormed w s_load →
            (memoryState frPre yPre).frontier ≤ s_load.frontier →
            (∀ x < yPre.mem (handle + 15), s_load.mem x = yPre.mem x) →
            (∀ p ∈ qs,
              Fits w p.1.f ∧
              p.2 + p.1.markedList.length ≤ s_load.frontier ∧
              (p.2 + p.1.markedList.length ≤ yPre.mem (handle + 8) ∨
                yPre.mem (handle + 15) ≤ p.2) ∧
              ∀ (i : ℕ) (hi : i < p.1.markedList.length),
                s_load.mem (p.2 + i) = (p.1.markedList[i]'hi).val) →
            ExecutesQuerySeq progQ frQ srcQ KQ w handle inst s_load qs := by
  obtain ⟨rPre, _, KPre, _, hKPre, _, progPre, _, frPre, _, _, hnwPre, hrfPre, _, _, hPre, _⟩ :=
    exists_bfc_lca_wordRAM
  obtain ⟨rQ, KQ, hKQ, progQ, frQ, srcQ, hnwQ, hrfQ, hsrc_inj, hsrc_fr, hQ⟩ :=
    exists_virtual_tree_flca_wordRAM_query
  refine ⟨rPre, rQ, KPre, KQ, hKPre, hKQ, progPre, progQ, frPre, frQ, srcQ,
    hnwPre, hrfPre, hnwQ, hrfQ, ?_⟩
  intro w inst hw
  obtain ⟨pcPre, yPre, stepsPre, handle, hrunsPre, hyBPre, hhaltPre, hstepsPre, hfrWb, hprePre⟩ :=
    hPre inst hw
  refine ⟨pcPre, yPre, stepsPre, handle, hrunsPre, hyBPre, hhaltPre, hstepsPre, hfrWb,
    hprePre, ?_⟩
  intro s_load qs hwf_load hfr_load heq_load hqs
  -- First transport PreprocessedTree from yPre to s_load
  have hpre_ws := hprePre.wsEnd_eq
  have hpre_sp := hprePre.bSparse_ge
  have hpre_mi := hprePre.bMicro_eq
  have hpre_sc := hprePre.bScratch_eq
  dsimp only [memoryState] at hpre_ws hpre_sp hpre_mi hpre_sc
  have hpre_load : PreprocessedTree inst w handle s_load :=
    hprePre.preserved_of_scratch_write hfr_load hwf_load.1
      (fun x hx ↦ heq_load x (by dsimp only [memoryState] at hx; omega))
      (fun i hi ↦ by
        rw [heq_load _ (by dsimp only [memoryState]; omega)]
        exact hprePre.scratch_zero i hi)
  have hsc_load : s_load.mem (handle + 8) = yPre.mem (handle + 8) :=
    heq_load _ (by omega)
  have hws_load : s_load.mem (handle + 15) = yPre.mem (handle + 15) :=
    heq_load _ (by omega)
  -- Induction on qs maintaining PreprocessedTree, WellFormed, and untouched query buffers
  have hind : ∀ (L : List (QueryInstance inst × ℕ)) (s : Memory.State),
      Memory.WellFormed w s →
      PreprocessedTree inst w handle s →
      (∀ p ∈ L,
        Fits w p.1.f ∧
        p.2 + p.1.markedList.length ≤ s.frontier ∧
        (p.2 + p.1.markedList.length ≤ s.mem (handle + 8) ∨ s.mem (handle + 15) ≤ p.2) ∧
        ∀ (i : ℕ) (hi : i < p.1.markedList.length),
          s.mem (p.2 + i) = (p.1.markedList[i]'hi).val) →
      ExecutesQuerySeq progQ frQ srcQ KQ w handle inst s L := by
    intro L
    induction L with
    | nil => intro _ _ _ _; trivial
    | cons hd tl ih =>
      intro s hwf hpre hall
      obtain ⟨q, qBase⟩ := hd
      obtain ⟨hf_fit, hq_fr, hq_disj, hq_mem⟩ := hall (q, qBase) (by simp)
      dsimp only at hf_fit hq_fr hq_disj hq_mem
      -- Construct bounded register state xQ carrying memory state s and query arguments in srcQ
      let regs : Fin rQ → ℕ := fun r ↦
        if r = frQ then s.frontier
        else if r = srcQ 0 then handle
        else if r = srcQ 1 then q.f
        else if r = srcQ 2 then qBase
        else if r = srcQ 3 then q.markedList.length
        else 0
      let xQ : Data rQ := ⟨regs, s.mem⟩
      have hhandle_fit : Fits w handle := hpre.fit_frontier.of_le (by
        have := hpre.wsEnd_le_frontier; have := hpre.bSparse_ge
        have := hpre.bMicro_eq; have := hpre.bScratch_eq; have := hpre.wsEnd_eq; omega)
      have hqB_fit : Fits w qBase := hwf.1.of_le (by omega)
      have hm_fit : Fits w q.markedList.length := hwf.1.of_le (by omega)
      have hxB : xQ.Bounded w := by
        refine ⟨fun r ↦ ?_, hwf.2⟩
        dsimp only [xQ, regs]
        split_ifs
        · exact hwf.1
        · exact hhandle_fit
        · exact hf_fit
        · exact hqB_fit
        · exact hm_fit
        · exact hpre.fit_17.of_le (by omega)
      have hms : memoryState frQ xQ = s := by
        dsimp only [memoryState, xQ, regs]; simp
      have h0 : xQ.regs (srcQ 0) = handle := by
        dsimp only [xQ, regs]; rw [ite_neg' (hsrc_fr 0), ite_pos' rfl]
      have h1 : xQ.regs (srcQ 1) = q.f := by
        dsimp only [xQ, regs]
        rw [ite_neg' (hsrc_fr 1), ite_neg' (fun h ↦ by have := hsrc_inj h; simp at this),
          ite_pos' rfl]
      have h2 : xQ.regs (srcQ 2) = qBase := by
        dsimp only [xQ, regs]
        rw [ite_neg' (hsrc_fr 2), ite_neg' (fun h ↦ by have := hsrc_inj h; simp at this),
          ite_neg' (fun h ↦ by have := hsrc_inj h; simp at this), ite_pos' rfl]
      have h3 : xQ.regs (srcQ 3) = q.markedList.length := by
        dsimp only [xQ, regs]
        rw [ite_neg' (hsrc_fr 3), ite_neg' (fun h ↦ by have := hsrc_inj h; simp at this),
          ite_neg' (fun h ↦ by have := hsrc_inj h; simp at this),
          ite_neg' (fun h ↦ by have := hsrc_inj h; simp at this), ite_pos' rfl]
      obtain ⟨pcQ, yQ, stepsQ, outPtr, L_out, hruns, hyB, hhalt, hsteps, hnodup, hfinset, hout,
          hfr_eq, hpre', hframe⟩ := hQ inst q xQ hxB (hms.symm ▸ hpre) hf_fit (hms.symm ▸ hq_fr)
        hq_disj hq_mem h0 h1 h2 h3
      rw [hms] at hfr_eq
      have hxQ_mem : xQ.mem = s.mem := rfl
      rw [hxQ_mem] at hframe
      exact ⟨xQ, yQ, pcQ, stepsQ, outPtr, L_out, hxB, hms, h0, h1, h2, h3, hruns, hyB, hhalt,
        hsteps, hnodup, hfinset, hout, ih (memoryState frQ yQ) (wellFormed_memoryState hyB) hpre'
          (fun p hp ↦ by
            obtain ⟨pf, pfr, pdisj, pmem⟩ := hall p (List.mem_cons_of_mem _ hp)
            have hsc' : yQ.mem (handle + 8) = s.mem (handle + 8) :=
              hframe _ (Or.inl (by
                have := hpre.bSparse_ge; have := hpre.bMicro_eq; have := hpre.bScratch_eq; omega))
            have hws' : yQ.mem (handle + 15) = s.mem (handle + 15) :=
              hframe _ (Or.inl (by
                have := hpre.bSparse_ge; have := hpre.bMicro_eq; have := hpre.bScratch_eq; omega))
            refine ⟨pf, by rw [hfr_eq]; exact pfr,
              by rw [show (memoryState frQ yQ).mem = yQ.mem from rfl, hsc', hws']; exact pdisj,
              fun i hi ↦ by
                change yQ.mem (p.2 + i) = _
                rw [hframe _ (by rcases pdisj with h1 | h2 <;> [left; right] <;> omega)]
                exact pmem i hi⟩)⟩
  exact hind qs s_load hwf_load hpre_load (fun p hp ↦ by
    obtain ⟨pf, pfr, pdisj, pmem⟩ := hqs p hp
    exact ⟨pf, pfr, by rw [hsc_load, hws_load]; exact pdisj, pmem⟩)

end

end Papers.arxiv_2411_11049
