module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Finding
   maximum matchings in RDV graphs efficiently", arXiv:2406.03632,
   https://arxiv.org/abs/2406.03632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03632.WordRAMLayout
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterative Word-RAM compressed Euler DFS

This module implements and certifies `dfsProg`, an iterative stack-based Word-RAM DFS simulating
`BoundedLeafInstance.eulerRec` in `2 * m - 1` steps (`O(|T|)` memory operations, `work = 0`).
It computes `depth[u]`, `tin[u]`, `tout[u]`, `qPos[u]`, and `invTin[tin[u]] = u`, returning `2 * K`
where `K = inst.markedCount inst.root ≤ min(m, n)`.

## Main definitions

- `Papers.arxiv_2406_03632.dfsInitRoot`, `Papers.arxiv_2406_03632.dfsStep`,
  `Papers.arxiv_2406_03632.dfsProg`: iterative compressed Euler DFS over CSR child lists.
- `Papers.arxiv_2406_03632.DfsOutside`: frame predicate outside DFS scratch arrays.

## Main results

- `Papers.arxiv_2406_03632.dfsProg_spec`: exact agreement with `toCompressedEulerTour`, `depth`,
  `invTin`, and framing outside `DfsOutside`.
- `Papers.arxiv_2406_03632.dfsProg_realizes`: exact-basis Word-RAM realization (`work = 0`).
- `Papers.arxiv_2406_03632.validHistory_dfsProg`: memory admissibility certificate.
- `Papers.arxiv_2406_03632.memoryCost_dfsProg_le`: `O(|T|)` memory-cost bound.
-/

public section

namespace Papers.arxiv_2406_03632

open SimpleGraph BoundedLeafInstance
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ## Subroutine 2: Iterative compressed Euler DFS (`dfsProg`) -/

/-- Initialize the root node `root` before starting `dfsStep` iterations; returns initial
`(sp, timer) = (1, if isTop[root] = 0 then 0 else 1)`. Input `((base, m), (root, n))`. -/
@[expose] def dfsInitRoot (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let base := d.1.1
  let m := d.1.2
  let root := d.2.1
  let n := d.2.2
  Memory.write (depthBase base m + root) 0
  let isT ← Memory.read (isTopBase base + root)
  let cStart ← Memory.read (inChildStartBase + root)
  Memory.write (dfsStackNodeBase base m + 0) root
  Memory.write (dfsStackCurBase base m + 0) cStart
  if isT = 0 then
    Memory.write (qPosBase base m + root) 0
    pure (1, 0)
  else
    Memory.write (tinBase base m + root) 0
    Memory.write (invTinBase base m n + 0) root
    Memory.write (qPosBase base m + root) 1
    pure (1, 1)

/-- One step of the iterative stack-based compressed Euler DFS.
Input `(((base, m), n), (sp, timer))`. -/
@[expose] def dfsStep (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let base := d.1.1.1
  let m := d.1.1.2
  let n := d.1.2
  let sp := d.2.1
  let timer := d.2.2
  let _ ← Memory.read 0
  if sp = 0 then
    pure (0, timer)
  else
    let topIdx := sp - 1
    let u ← Memory.read (dfsStackNodeBase base m + topIdx)
    let cur ← Memory.read (dfsStackCurBase base m + topIdx)
    let cEnd ← Memory.read (inChildStartBase + (u + 1))
    if cur < cEnd then
      Memory.write (dfsStackCurBase base m + topIdx) (cur + 1)
      let c ← Memory.read (inChildListBase m + cur)
      let du ← Memory.read (depthBase base m + u)
      Memory.write (depthBase base m + c) (du + 1)
      let isT ← Memory.read (isTopBase base + c)
      if isT = 0 then
        Memory.write (qPosBase base m + c) timer
        let cStart ← Memory.read (inChildStartBase + c)
        Memory.write (dfsStackNodeBase base m + sp) c
        Memory.write (dfsStackCurBase base m + sp) cStart
        pure (sp + 1, timer)
      else
        Memory.write (tinBase base m + c) timer
        Memory.write (invTinBase base m n + timer) c
        let timer' := timer + 1
        Memory.write (qPosBase base m + c) timer'
        let cStart ← Memory.read (inChildStartBase + c)
        Memory.write (dfsStackNodeBase base m + sp) c
        Memory.write (dfsStackCurBase base m + sp) cStart
        pure (sp + 1, timer')
    else
      let isT ← Memory.read (isTopBase base + u)
      if isT = 0 then
        pure (topIdx, timer)
      else
        Memory.write (toutBase base m + u) timer
        pure (topIdx, timer + 1)

/-- Full iterative compressed Euler DFS from `root`, returning `2 * K = (eulerRec root init).timer`.
Input `((base, m), (root, n))`. -/
@[expose] def dfsProg (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let base := d.1.1
  let m := d.1.2
  let n := d.2.2
  let init ← dfsInitRoot d
  let res ← iterate dfsStep ((base, m), n) (2 * m - 1) init
  pure res.2

theorem dfsInitRoot_realizes :
    Realizes .exact dfsInitRoot (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ ↦
        let ((base, m), (root, n)) := d
        1 ≤ m ∧ root < m ∧ 6 + 2 * m ≤ base ∧
        Fits w (invTinBase base m n + 2 * n))
      (fun _ _ ↦ 0) := by
  unfold dfsInitRoot
  realize
  all_goals
    rcases d with ⟨⟨base, m⟩, ⟨root, n⟩⟩
    obtain ⟨hm, hroot, hsep, hfit⟩ := h
    (try dsimp only at *)
    rw [invTinBase_eq] at *
    (try rw [inChildStartBase_eq] at *); (try rw [isTopBase_eq] at *); (try rw [depthBase_eq] at *)
    (try rw [tinBase_eq] at *); (try rw [qPosBase_eq] at *); (try rw [dfsStackNodeBase_eq] at *)
    (try rw [dfsStackCurBase_eq] at *)
    first
    | omega
    | (refine hfit.of_le ?_; omega)

/-- Arithmetic safety precondition for a single `dfsStep` call. -/
@[expose] def DfsStepSafe (w : ℕ) (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (((base, m), n), (sp, timer)) := d
  6 + 2 * m ≤ base ∧ Fits w (invTinBase base m n + 2 * n) ∧
  (sp ≠ 0 →
    sp ≤ m ∧
    let u := s.mem (dfsStackNodeBase base m + (sp - 1))
    let cur := s.mem (dfsStackCurBase base m + (sp - 1))
    let cEnd := s.mem (inChildStartBase + (u + 1))
    u < m ∧
    (cur < cEnd →
      sp < m ∧ cur < m - 1 ∧
      s.mem (inChildListBase m + cur) < m ∧
      s.mem (depthBase base m + u) < m ∧
      (s.mem (isTopBase base + s.mem (inChildListBase m + cur)) ≠ 0 → timer < 2 * n)) ∧
    (cEnd ≤ cur → s.mem (isTopBase base + u) ≠ 0 → timer < 2 * n))

theorem dfsStep_realizes :
    Realizes .exact dfsStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) DfsStepSafe (fun _ _ ↦ 0) := by
  unfold dfsStep
  realize
  all_goals
    rcases d with ⟨⟨⟨base, m⟩, n⟩, ⟨sp, timer⟩⟩
    obtain ⟨hsep, hfit, hcond⟩ := h
    dsimp only at *
    rw [inChildStartBase_eq, inChildListBase_eq, isTopBase_eq, depthBase_eq,
      dfsStackNodeBase_eq, dfsStackCurBase_eq, invTinBase_eq] at *
    (try rw [tinBase_eq] at *); (try rw [toutBase_eq] at *); (try rw [qPosBase_eq] at *)
    first
    | omega
    | (refine hfit.of_le ?_; omega)
    | (obtain ⟨hsp_le, hu_lt, hpush, hpop⟩ := hcond (by assumption)
       first
       | omega
       | (refine hfit.of_le ?_; omega)
       | (obtain ⟨hsp_lt, hcur_lt, hc_lt, hdu_lt, htm⟩ := hpush (by assumption)
          have hc_eq : Function.update s.mem (base + 6 * m + (sp - 1))
              (s.mem (base + 6 * m + (sp - 1)) + 1)
              (6 + m + s.mem (base + 6 * m + (sp - 1))) =
              s.mem (6 + m + s.mem (base + 6 * m + (sp - 1))) :=
            Function.update_of_ne (by omega) _ _
          simp only [hc_eq] at *
          repeat rw [Function.update_of_ne (by omega)] at *
          first
          | omega
          | (refine hfit.of_le ?_; omega)))

/-- Addresses outside all arrays written by `dfsProg`. -/
@[expose] def DfsOutside (base m n a : ℕ) : Prop :=
  (a < depthBase base m ∨ dfsStackCurBase base m + m ≤ a) ∧
  (a < invTinBase base m n ∨ invTinBase base m n + 2 * n ≤ a)

/-- Remaining `dfsStep` count to finish `u`'s children from index `k` onward and pop `u`. -/
private def dfsStepsFrom (inst : BoundedLeafInstance) (u : Fin inst.m) (k : ℕ) : ℕ :=
  1 + 2 * (((inst.childrenList u).drop k).map inst.subtreeSize).sum

private theorem subtreeSize_pos (inst : BoundedLeafInstance) (u : Fin inst.m) :
    1 ≤ inst.subtreeSize u := by
  rw [inst.subtreeSize_eq u]; omega

private theorem dfsStepsFrom_zero (inst : BoundedLeafInstance) (u : Fin inst.m) :
    dfsStepsFrom inst u 0 = 2 * inst.subtreeSize u - 1 := by
  unfold dfsStepsFrom; rw [List.drop_zero, inst.subtreeSize_eq u]; omega

/-- Postcondition of `dfsSubtree_sim` at node `u`, child index `k`, Euler state `st`, state `t`. -/
private def DfsSubtreeGoal (inst : BoundedLeafInstance) (u : Fin inst.m) (k : ℕ)
    (st : EulerState inst.m) (t : Memory.State) : Prop :=
  let base := scratchBase inst.m inst.n inst.L
  let sp := inst.T.dist inst.root u
  let steps := dfsStepsFrom inst u k
  let res := (Memory.spec 0).clientResult t
    (iterate dfsStep ((base, inst.m), inst.n) steps (sp + 1, st.timer))
  let t' := (Memory.spec 0).clientState t
    (iterate dfsStep ((base, inst.m), inst.n) steps (sp + 1, st.timer))
  let st2 := ((inst.childrenList u).drop k).foldl (fun acc c ↦ inst.eulerRec c acc) st
  let stEnd : EulerState inst.m :=
    if inst.isTopBool u then
      ⟨st2.timer + 1, st2.tin, Function.update st2.tout u st2.timer, st2.qPos⟩
    else st2
  res = (sp, stEnd.timer) ∧
  t'.frontier = t.frontier ∧
  (∀ a, DfsOutside base inst.m inst.n a → t'.mem a = t.mem a) ∧
  (∀ i < sp, t'.mem (dfsStackNodeBase base inst.m + i) = t.mem (dfsStackNodeBase base inst.m + i) ∧
    t'.mem (dfsStackCurBase base inst.m + i) = t.mem (dfsStackCurBase base inst.m + i)) ∧
  (∀ x : Fin inst.m, t'.mem (tinBase base inst.m + x.1) = stEnd.tin x ∧
    t'.mem (toutBase base inst.m + x.1) = stEnd.tout x ∧
    t'.mem (qPosBase base inst.m + x.1) = stEnd.qPos x) ∧
  (∀ x : Fin inst.m,
    (∃ c ∈ (inst.childrenList u).drop k, inst.rep.isTree.IsAncestor inst.root c x) →
    t'.mem (depthBase base inst.m + x.1) = inst.T.dist inst.root x) ∧
  (∀ x : Fin inst.m,
    (∀ c ∈ (inst.childrenList u).drop k, ¬inst.rep.isTree.IsAncestor inst.root c x) →
    t'.mem (depthBase base inst.m + x.1) = t.mem (depthBase base inst.m + x.1)) ∧
  (∀ idx < st.timer, t'.mem (invTinBase base inst.m inst.n + idx) =
    t.mem (invTinBase base inst.m inst.n + idx)) ∧
  (∀ x : Fin inst.m,
    (∃ c ∈ (inst.childrenList u).drop k, inst.rep.isTree.IsAncestor inst.root c x) →
    inst.isTopBool x = true → t'.mem (invTinBase base inst.m inst.n + stEnd.tin x) = x.1) ∧
  (∀ w, Fits w (invTinBase base inst.m inst.n + 2 * inst.n) →
    iterationSafe dfsStep DfsStepSafe w ((base, inst.m), inst.n) steps (sp + 1, st.timer) t) ∧
  (∀ w, Memory.WellFormed w t → rdvWorkspace inst.m inst.n inst.L ≤ t.frontier →
    (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
      (iterate dfsStep ((base, inst.m), inst.n) steps (sp + 1, st.timer))))

/-- Induction predicate for `dfsSubtree_sim`. -/
private def DfsSubtreeProp (inst : BoundedLeafInstance) (u : Fin inst.m) : Prop :=
  let base := scratchBase inst.m inst.n inst.L
  let sp := inst.T.dist inst.root u
  ∀ (k : ℕ) (_ : k ≤ (inst.childrenList u).length) (st : EulerState inst.m) (t : Memory.State),
    InputLoaded inst t →
    (∀ x : Fin inst.m, t.mem (isTopBase base + x.1) = if inst.isTopBool x then 1 else 0) →
    t.mem (dfsStackNodeBase base inst.m + sp) = u.1 →
    t.mem (dfsStackCurBase base inst.m + sp) =
      inst.childStart ⟨u.1, by have := inst.hm; omega⟩ + k →
    t.mem (depthBase base inst.m + u.1) = sp →
    (∀ x : Fin inst.m, t.mem (tinBase base inst.m + x.1) = st.tin x) →
    (∀ x : Fin inst.m, t.mem (toutBase base inst.m + x.1) = st.tout x) →
    (∀ x : Fin inst.m, t.mem (qPosBase base inst.m + x.1) = st.qPos x) →
    st.timer + 2 * (((inst.childrenList u).drop k).map inst.markedCount).sum +
      (if inst.isTopBool u then 1 else 0) ≤ 2 * inst.n →
    DfsSubtreeGoal inst u k st t

/-- Pop-only base case (`k = (inst.childrenList u).length`) for `dfsSubtree_sim`. -/
private theorem dfsSubtree_pop (inst : BoundedLeafInstance) (u : Fin inst.m)
    (k : ℕ) (hk : k = (inst.childrenList u).length) (st : EulerState inst.m) (t : Memory.State)
    (hL : InputLoaded inst t)
    (hisTop : ∀ x : Fin inst.m,
      t.mem (isTopBase (scratchBase inst.m inst.n inst.L) + x.1) =
        if inst.isTopBool x then 1 else 0)
    (hsn : t.mem (dfsStackNodeBase (scratchBase inst.m inst.n inst.L) inst.m +
      inst.T.dist inst.root u) = u.1)
    (hsc : t.mem (dfsStackCurBase (scratchBase inst.m inst.n inst.L) inst.m +
      inst.T.dist inst.root u) = inst.childStart ⟨u.1, by have := inst.hm; omega⟩ + k)
    (htm_bound : st.timer +
      2 * (((inst.childrenList u).drop k).map inst.markedCount).sum +
      (if inst.isTopBool u then 1 else 0) ≤ 2 * inst.n)
    (htin : ∀ x : Fin inst.m,
      t.mem (tinBase (scratchBase inst.m inst.n inst.L) inst.m + x.1) = st.tin x)
    (htout : ∀ x : Fin inst.m,
      t.mem (toutBase (scratchBase inst.m inst.n inst.L) inst.m + x.1) = st.tout x)
    (hqPos : ∀ x : Fin inst.m,
      t.mem (qPosBase (scratchBase inst.m inst.n inst.L) inst.m + x.1) = st.qPos x) :
    DfsSubtreeGoal inst u k st t := by
  classical
  unfold DfsSubtreeGoal
  have hm := inst.hm
  have hsp_lt : inst.T.dist inst.root u < inst.m := by
    simpa only [Fintype.card_fin] using inst.toOrderedRootedTree.dist_lt_card u
  set sp := inst.T.dist inst.root u
  have hlen_u := inst.childrenList_length u
  have hcs_le : inst.childStart ⟨u.1, by omega⟩ ≤ inst.childStart ⟨u.1 + 1, by omega⟩ :=
    inst.childStart_mono (Fin.mk_le_mk.mpr (by omega))
  have hdrop_nil : (inst.childrenList u).drop k = [] := List.drop_eq_nil_iff.mpr (by omega)
  have hsteps_eq : dfsStepsFrom inst u k = 1 := by unfold dfsStepsFrom; rw [hdrop_nil]; rfl
  have hcEnd_eq : t.mem (inChildStartBase + (u.1 + 1)) = inst.childStart ⟨u.1 + 1, by omega⟩ :=
    hL.2.2.2.2.1 ⟨u.1 + 1, by omega⟩
  have hnot_lt : ¬(inst.childStart ⟨u.1, by omega⟩ + k < inst.childStart ⟨u.1 + 1, by omega⟩) := by
    omega
  have hstep_safe : ∀ w,
      Fits w (invTinBase (scratchBase inst.m inst.n inst.L) inst.m inst.n + 2 * inst.n) →
      DfsStepSafe w (((scratchBase inst.m inst.n inst.L, inst.m), inst.n),
        (sp + 1, st.timer)) t := by
    intro w hfit
    refine ⟨by rw [scratchBase_eq]; omega, hfit, fun _ ↦ ?_⟩
    dsimp only
    rw [Nat.add_sub_cancel, hsn, hsc, hcEnd_eq]
    refine ⟨by omega, u.2, fun hlt ↦ (hnot_lt hlt).elim, fun _ hTne ↦ ?_⟩
    rw [hisTop u] at hTne
    by_cases hTu : inst.isTopBool u = true
    · rw [ite_eq_left hTu] at htm_bound; omega
    · rw [ite_eq_right hTu] at hTne; exact (hTne rfl).elim
  have hstep_valid : ∀ w, Memory.WellFormed w t → rdvWorkspace inst.m inst.n inst.L ≤ t.frontier →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
        (dfsStep (((scratchBase inst.m inst.n inst.L, inst.m), inst.n), (sp + 1, st.timer)))) := by
    intro w hwf hfr
    have hf := hwf.frontier_fits
    unfold dfsStep; dsimp only
    rw [rdvWorkspace_eq, dfsStackNodeBase_eq, dfsStackCurBase_eq, inChildStartBase_eq,
      isTopBase_eq, toutBase_eq, scratchBase_eq] at *
    refine validHistory_read_bind (by omega) ?_
    rw [ite_eq_right (Nat.succ_ne_zero sp), Nat.add_sub_cancel]
    refine validHistory_read_bind (by omega) ?_; rw [hsn]
    refine validHistory_read_bind (by omega) ?_; rw [hsc]
    refine validHistory_read_bind (by omega) ?_; rw [hcEnd_eq, ite_eq_right hnot_lt]
    refine validHistory_read_bind (by omega) ?_; rw [hisTop u]
    by_cases hTu : inst.isTopBool u = true
    · rw [ite_eq_left hTu, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      rw [ite_eq_left hTu] at htm_bound
      exact validHistory_write_bind (by omega) (hf.of_le (by omega)) (validHistory_pure _ _ _)
    · rw [ite_eq_right hTu, ite_eq_left rfl]; exact validHistory_pure _ _ _
  dsimp only
  rw [hsteps_eq, hdrop_nil]
  dsimp only [iterate]
  have hres_st : (Memory.spec 0).clientResult t
        (dfsStep (((scratchBase inst.m inst.n inst.L, inst.m), inst.n), (sp + 1, st.timer))) =
        (sp, if inst.isTopBool u then st.timer + 1 else st.timer) ∧
      (Memory.spec 0).clientState t
        (dfsStep (((scratchBase inst.m inst.n inst.L, inst.m), inst.n), (sp + 1, st.timer))) =
        if inst.isTopBool u then
          ⟨Function.update t.mem (toutBase (scratchBase inst.m inst.n inst.L) inst.m + u.1)
            st.timer, t.frontier⟩
        else t := by
    unfold dfsStep; dsimp only
    rw [clientResult_bind_read, clientState_bind_read, ite_eq_right (Nat.succ_ne_zero sp),
      Nat.add_sub_cancel, clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
      clientState_bind_read, clientState_bind_read, clientState_bind_read,
      hsn, hsc, hcEnd_eq, ite_eq_right hnot_lt,
      clientResult_bind_read, clientState_bind_read, hisTop u]
    by_cases hTu : inst.isTopBool u = true
    · rw [ite_eq_left hTu, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
        clientResult_bind_write, clientResult_pure, clientState_bind_write, clientState_pure]
      simp only [hTu, ↓reduceIte, and_self]
    · have hTuf : inst.isTopBool u = false := by cases h : inst.isTopBool u <;> simp_all
      rw [ite_eq_right hTu, ite_eq_left rfl, clientResult_pure, clientState_pure]
      simp only [hTuf, Bool.false_eq_true, ↓reduceIte, and_self]
  rw [clientResult_bind, clientState_bind, clientResult_pure, clientState_pure,
    List.foldl_nil, hres_st.1, hres_st.2]
  by_cases hTu : inst.isTopBool u = true
  · simp only [hTu, ↓reduceIte]
    refine ⟨trivial, trivial, fun a ha ↦ ?_, fun i hi ↦ ⟨?_, ?_⟩, fun x ↦ ⟨?_, ?_, ?_⟩,
      fun _ ⟨_, hc, _⟩ ↦ by simp at hc, fun x _ ↦ ?_, fun idx _ ↦ ?_,
      fun _ ⟨_, hc, _⟩ _ ↦ by simp at hc,
      fun w hfit ↦ ⟨hstep_safe w hfit, trivial⟩,
      fun w hwf hfr ↦ validHistory_bind_step (hstep_valid w hwf hfr) (validHistory_pure _ _ _)⟩
    · exact Function.update_of_ne
        (by unfold DfsOutside at ha
            rw [toutBase_eq, depthBase_eq, dfsStackCurBase_eq] at *; omega) _ t.mem
    · exact Function.update_of_ne (by rw [toutBase_eq, dfsStackNodeBase_eq]; omega) _ t.mem
    · exact Function.update_of_ne (by rw [toutBase_eq, dfsStackCurBase_eq]; omega) _ t.mem
    · rw [Function.update_of_ne (by rw [toutBase_eq, tinBase_eq]; omega)]; exact htin x
    · by_cases hxu : x = u
      · subst hxu; rw [Function.update_self, Function.update_self]
      · have hne : toutBase (scratchBase inst.m inst.n inst.L) inst.m + x.1 ≠
            toutBase (scratchBase inst.m inst.n inst.L) inst.m + u.1 :=
          fun h ↦ hxu (Fin.ext (by omega))
        rw [Function.update_of_ne hne, Function.update_of_ne hxu, htout x]
    · rw [Function.update_of_ne (by rw [toutBase_eq, qPosBase_eq]; omega)]; exact hqPos x
    · exact Function.update_of_ne (by rw [toutBase_eq, depthBase_eq]; omega) _ t.mem
    · exact Function.update_of_ne (by rw [toutBase_eq, invTinBase_eq]; omega) _ t.mem
  · have hTuf : inst.isTopBool u = false := by cases h : inst.isTopBool u <;> simp_all
    simp only [hTuf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, trivial, fun _ _ ↦ trivial, fun _ _ ↦ ⟨trivial, trivial⟩,
      fun x ↦ ⟨htin x, htout x, hqPos x⟩,
      fun _ ⟨_, hc, _⟩ ↦ by simp at hc, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
      fun _ ⟨_, hc, _⟩ _ ↦ by simp at hc,
      fun w hfit ↦ ⟨hstep_safe w hfit, trivial⟩,
      fun w hwf hfr ↦ validHistory_bind_step (hstep_valid w hwf hfr) (validHistory_pure _ _ _)⟩

/-- Push-child single-step specification for `dfsStep`. -/
private theorem dfsPushStep_facts (inst : BoundedLeafInstance) (u : Fin inst.m)
    {k : ℕ} (hk_lt : k < (inst.childrenList u).length) (st : EulerState inst.m) (t : Memory.State)
    (hL : InputLoaded inst t)
    (hisTop : ∀ x : Fin inst.m,
      t.mem (isTopBase (scratchBase inst.m inst.n inst.L) + x.1) =
        if inst.isTopBool x then 1 else 0)
    (hsn : t.mem (dfsStackNodeBase (scratchBase inst.m inst.n inst.L) inst.m +
      inst.T.dist inst.root u) = u.1)
    (hsc : t.mem (dfsStackCurBase (scratchBase inst.m inst.n inst.L) inst.m +
      inst.T.dist inst.root u) = inst.childStart ⟨u.1, by have := inst.hm; omega⟩ + k)
    (hdep : t.mem (depthBase (scratchBase inst.m inst.n inst.L) inst.m + u.1) =
      inst.T.dist inst.root u)
    (htin : ∀ x : Fin inst.m,
      t.mem (tinBase (scratchBase inst.m inst.n inst.L) inst.m + x.1) = st.tin x)
    (htout : ∀ x : Fin inst.m,
      t.mem (toutBase (scratchBase inst.m inst.n inst.L) inst.m + x.1) = st.tout x)
    (hqPos : ∀ x : Fin inst.m,
      t.mem (qPosBase (scratchBase inst.m inst.n inst.L) inst.m + x.1) = st.qPos x)
    (htm_c : st.timer + (if inst.isTopBool ((inst.childrenList u)[k]'hk_lt) then 1 else 0) ≤
      2 * inst.n) :
    let base := scratchBase inst.m inst.n inst.L
    let sp := inst.T.dist inst.root u
    let c := (inst.childrenList u)[k]'hk_lt
    let t1 := if inst.isTopBool c then st.timer + 1 else st.timer
    let tin1 := if inst.isTopBool c then Function.update st.tin c st.timer else st.tin
    let qPos1 := Function.update st.qPos c t1
    let step := dfsStep (((base, inst.m), inst.n), (sp + 1, st.timer))
    let r1 := (Memory.spec 0).clientResult t step
    let s1 := (Memory.spec 0).clientState t step
    (∀ w, Fits w (invTinBase base inst.m inst.n + 2 * inst.n) →
      DfsStepSafe w (((base, inst.m), inst.n), (sp + 1, st.timer)) t) ∧
    (∀ w, Memory.WellFormed w t → rdvWorkspace inst.m inst.n inst.L ≤ t.frontier →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t step)) ∧
    r1 = (sp + 2, t1) ∧
    s1.frontier = t.frontier ∧
    (∀ a, DfsOutside base inst.m inst.n a → s1.mem a = t.mem a) ∧
    (∀ i < sp, s1.mem (dfsStackNodeBase base inst.m + i) =
        t.mem (dfsStackNodeBase base inst.m + i) ∧
      s1.mem (dfsStackCurBase base inst.m + i) = t.mem (dfsStackCurBase base inst.m + i)) ∧
    s1.mem (dfsStackNodeBase base inst.m + sp) = u.1 ∧
    s1.mem (dfsStackCurBase base inst.m + sp) =
      inst.childStart ⟨u.1, by have := inst.hm; omega⟩ + (k + 1) ∧
    s1.mem (dfsStackNodeBase base inst.m + (sp + 1)) = c.1 ∧
    s1.mem (dfsStackCurBase base inst.m + (sp + 1)) =
      inst.childStart ⟨c.1, by have := inst.hm; omega⟩ ∧
    s1.mem (depthBase base inst.m + c.1) = sp + 1 ∧
    (∀ x : Fin inst.m, x ≠ c →
      s1.mem (depthBase base inst.m + x.1) = t.mem (depthBase base inst.m + x.1)) ∧
    (∀ x : Fin inst.m, s1.mem (tinBase base inst.m + x.1) = tin1 x) ∧
    (∀ x : Fin inst.m, s1.mem (toutBase base inst.m + x.1) = st.tout x) ∧
    (∀ x : Fin inst.m, s1.mem (qPosBase base inst.m + x.1) = qPos1 x) ∧
    (∀ idx < st.timer, s1.mem (invTinBase base inst.m inst.n + idx) =
      t.mem (invTinBase base inst.m inst.n + idx)) ∧
    (inst.isTopBool c = true → s1.mem (invTinBase base inst.m inst.n + st.timer) = c.1) := by
  classical
  dsimp only
  have hm := inst.hm
  have hsp_lt : inst.T.dist inst.root u < inst.m := by
    simpa only [Fintype.card_fin] using inst.toOrderedRootedTree.dist_lt_card u
  set sp := inst.T.dist inst.root u
  set c := (inst.childrenList u)[k]'hk_lt
  have hc_child : inst.rep.isTree.IsChild inst.root u c :=
    (inst.mem_childrenList_iff u c).mp (List.getElem_mem hk_lt)
  have hc_dist : inst.T.dist inst.root c = sp + 1 :=
    (inst.rep.isTree.isChild_iff_adj_and_dist_eq.mp hc_child).2
  have hspc_lt : sp + 1 < inst.m := by
    rw [← hc_dist]; simpa only [Fintype.card_fin] using inst.toOrderedRootedTree.dist_lt_card c
  have hlen_u := inst.childrenList_length u
  have hcur_lt_cEnd :
      inst.childStart ⟨u.1, by omega⟩ + k < inst.childStart ⟨u.1 + 1, by omega⟩ := by omega
  have hcur_lt_m1 : inst.childStart ⟨u.1, by omega⟩ + k < inst.m - 1 := by
    have hhi : inst.childStart ⟨u.1 + 1, by omega⟩ ≤ inst.m - 1 :=
      inst.childStart_last ▸ inst.childStart_mono (Fin.mk_le_mk.mpr (by omega))
    omega
  have hcl_eq : t.mem (inChildListBase inst.m + (inst.childStart ⟨u.1, by omega⟩ + k)) = c.1 := by
    rw [hL.2.2.2.2.2.1 ⟨inst.childStart ⟨u.1, by omega⟩ + k, hcur_lt_m1⟩]
    exact congrArg Fin.val (inst.childrenList_getElem u hk_lt).symm
  have hcEnd_eq : t.mem (inChildStartBase + (u.1 + 1)) = inst.childStart ⟨u.1 + 1, by omega⟩ :=
    hL.2.2.2.2.1 ⟨u.1 + 1, by omega⟩
  have hcStart_eq : t.mem (inChildStartBase + c.1) = inst.childStart ⟨c.1, by omega⟩ :=
    hL.2.2.2.2.1 ⟨c.1, by omega⟩
  have hcStart_le : inst.childStart ⟨c.1, by omega⟩ ≤ inst.m - 1 :=
    inst.childStart_last ▸ inst.childStart_mono (Fin.mk_le_mk.mpr (by omega))
  set t1 := if inst.isTopBool c then st.timer + 1 else st.timer
  set tin1 := if inst.isTopBool c then Function.update st.tin c st.timer else st.tin
  set qPos1 := Function.update st.qPos c t1
  set s1 := (Memory.spec 0).clientState t
    (dfsStep (((scratchBase inst.m inst.n inst.L, inst.m), inst.n), (sp + 1, st.timer)))
  set r1 := (Memory.spec 0).clientResult t
    (dfsStep (((scratchBase inst.m inst.n inst.L, inst.m), inst.n), (sp + 1, st.timer)))
  have hsafe : ∀ w,
      Fits w (invTinBase (scratchBase inst.m inst.n inst.L) inst.m inst.n + 2 * inst.n) →
      DfsStepSafe w (((scratchBase inst.m inst.n inst.L, inst.m), inst.n),
        (sp + 1, st.timer)) t := by
    intro w hfit
    have : scratchBase inst.m inst.n inst.L = 6 + 2 * inst.m + 2 * inst.n + inst.L := rfl
    refine ⟨by omega, hfit, fun _ ↦ ?_⟩
    dsimp only; rw [Nat.add_sub_cancel, hsn, hsc, hcEnd_eq]
    refine ⟨by omega, u.2, fun _ ↦ ?_, fun hle _ ↦ by omega⟩
    rw [hcl_eq, hdep, hisTop c]
    refine ⟨hspc_lt, hcur_lt_m1, c.2, hsp_lt, fun hne ↦ ?_⟩
    by_cases hTc : inst.isTopBool c = true
    · rw [ite_eq_left hTc] at htm_c; omega
    · rw [ite_eq_right hTc] at hne; exact (hne rfl).elim
  let b0 := scratchBase inst.m inst.n inst.L
  have hne1 : 6 + 2 * inst.m + 2 * inst.n + inst.L + c.1 ≠
      6 + 2 * inst.m + 2 * inst.n + inst.L + inst.m + c.1 := by omega
  have hne2 : 6 + 2 * inst.m + 2 * inst.n + inst.L + c.1 ≠
      6 + 2 * inst.m + 2 * inst.n + inst.L + 6 * inst.m + sp := by omega
  have hvalid : ∀ w, Memory.WellFormed w t → rdvWorkspace inst.m inst.n inst.L ≤ t.frontier →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
        (dfsStep (((b0, inst.m), inst.n), (sp + 1, st.timer)))) := by
    intro w hwf hfr
    clear s1 r1 hsafe
    have hf := hwf.frontier_fits
    unfold dfsStep; dsimp only
    dsimp only [b0] at *
    rw [rdvWorkspace_eq, dfsStackNodeBase_eq, dfsStackCurBase_eq, inChildStartBase_eq,
      inChildListBase_eq, isTopBase_eq, depthBase_eq, tinBase_eq, invTinBase_eq, qPosBase_eq,
      scratchBase_eq] at *
    refine validHistory_read_bind (by omega) ?_
    rw [ite_eq_right (Nat.succ_ne_zero sp), Nat.add_sub_cancel]
    refine validHistory_read_bind (by omega) ?_; rw [hsn]
    refine validHistory_read_bind (by omega) ?_; rw [hsc]
    refine validHistory_read_bind (by omega) ?_; rw [hcEnd_eq, ite_eq_left hcur_lt_cEnd]
    refine validHistory_write_bind (by omega) (hf.of_le (by omega)) ?_
    refine validHistory_read_bind (by dsimp only; omega) ?_
    dsimp only; rw [Function.update_of_ne (by omega), hcl_eq]
    refine validHistory_read_bind (by dsimp only; omega) ?_
    dsimp only; rw [Function.update_of_ne (by omega), hdep]
    refine validHistory_write_bind (by dsimp only; omega) (hf.of_le (by omega)) ?_
    refine validHistory_read_bind (by dsimp only; omega) ?_
    dsimp only
    simp only [Function.update_of_ne hne1, Function.update_of_ne hne2, hisTop c]
    by_cases hTc : inst.isTopBool c = true
    · rw [ite_eq_left hTc, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      rw [ite_eq_left hTc] at htm_c
      refine validHistory_write_bind (by dsimp only; omega) (hf.of_le (by omega)) ?_
      refine validHistory_write_bind (by dsimp only; omega) (hf.of_le (by omega)) ?_
      refine validHistory_write_bind (by dsimp only; omega) (hf.of_le (by omega)) ?_
      refine validHistory_read_bind (by dsimp only; omega) ?_
      dsimp only; (repeat rw [Function.update_of_ne (by omega)]); rw [hcStart_eq]
      refine validHistory_write_bind (by dsimp only; omega) (hf.of_le (by omega)) ?_
      exact validHistory_write_bind (by dsimp only; omega) (hf.of_le (by omega))
        (validHistory_pure _ _ _)
    · rw [ite_eq_right hTc, ite_eq_left rfl]
      refine validHistory_write_bind (by dsimp only; omega) (hf.of_le (by omega)) ?_
      refine validHistory_read_bind (by dsimp only; omega) ?_
      dsimp only; (repeat rw [Function.update_of_ne (by omega)]); rw [hcStart_eq]
      refine validHistory_write_bind (by dsimp only; omega) (hf.of_le (by omega)) ?_
      exact validHistory_write_bind (by dsimp only; omega) (hf.of_le (by omega))
        (validHistory_pure _ _ _)
  have hres_eq : r1 = (sp + 2, t1) := by
    dsimp only [r1]; unfold dfsStep; dsimp only
    rw [dfsStackNodeBase_eq, dfsStackCurBase_eq, inChildStartBase_eq, inChildListBase_eq,
      isTopBase_eq, depthBase_eq, scratchBase_eq] at *
    rw [clientResult_bind_read, ite_eq_right (Nat.succ_ne_zero sp), Nat.add_sub_cancel,
      clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
      hsn, hsc, hcEnd_eq, ite_eq_left hcur_lt_cEnd, clientResult_bind_write,
      clientResult_bind_read]; dsimp only
    rw [Function.update_of_ne (by omega), hcl_eq, clientResult_bind_read]; dsimp only
    rw [Function.update_of_ne (by omega), hdep, clientResult_bind_write,
      clientResult_bind_read]; dsimp only
    simp only [Function.update_of_ne hne1, Function.update_of_ne hne2, hisTop c]
    by_cases hTc : inst.isTopBool c = true
    · rw [ite_eq_left hTc, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
        clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
        clientResult_bind_read, clientResult_bind_write, clientResult_bind_write,
        clientResult_pure]; simp [t1, hTc]
    · rw [ite_eq_right hTc, ite_eq_left rfl, clientResult_bind_write, clientResult_bind_read,
        clientResult_bind_write, clientResult_bind_write, clientResult_pure]; simp [t1, hTc]
  have hst_eq : s1 =
      if inst.isTopBool c = true then
        ⟨Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update t.mem
            (dfsStackCurBase b0 inst.m + sp) (inst.childStart ⟨u.1, by omega⟩ + k + 1))
            (depthBase b0 inst.m + c.1) (sp + 1))
            (tinBase b0 inst.m + c.1) st.timer)
            (invTinBase b0 inst.m inst.n + st.timer) c.1)
            (qPosBase b0 inst.m + c.1) (st.timer + 1))
            (dfsStackNodeBase b0 inst.m + (sp + 1)) c.1)
            (dfsStackCurBase b0 inst.m + (sp + 1)) (inst.childStart ⟨c.1, by omega⟩), t.frontier⟩
      else
        ⟨Function.update (Function.update (Function.update (Function.update (Function.update t.mem
            (dfsStackCurBase b0 inst.m + sp) (inst.childStart ⟨u.1, by omega⟩ + k + 1))
            (depthBase b0 inst.m + c.1) (sp + 1))
            (qPosBase b0 inst.m + c.1) st.timer)
            (dfsStackNodeBase b0 inst.m + (sp + 1)) c.1)
            (dfsStackCurBase b0 inst.m + (sp + 1)) (inst.childStart ⟨c.1, by omega⟩),
          t.frontier⟩ := by
    dsimp only [s1, b0]; unfold dfsStep; dsimp only
    rw [dfsStackNodeBase_eq, dfsStackCurBase_eq, inChildStartBase_eq, inChildListBase_eq,
      isTopBase_eq, depthBase_eq, tinBase_eq, invTinBase_eq, qPosBase_eq, scratchBase_eq] at *
    rw [clientState_bind_read, ite_eq_right (Nat.succ_ne_zero sp), Nat.add_sub_cancel,
      clientState_bind_read, clientState_bind_read, clientState_bind_read,
      hsn, hsc, hcEnd_eq, ite_eq_left hcur_lt_cEnd, clientState_bind_write,
      clientState_bind_read]; dsimp only
    rw [Function.update_of_ne (by omega), hcl_eq, clientState_bind_read]; dsimp only
    rw [Function.update_of_ne (by omega), hdep, clientState_bind_write,
      clientState_bind_read]; dsimp only
    simp only [Function.update_of_ne hne1, Function.update_of_ne hne2, hisTop c]
    by_cases hTc : inst.isTopBool c = true
    · rw [ite_eq_left hTc, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
        clientState_bind_write, clientState_bind_write, clientState_bind_write,
        clientState_bind_read]; dsimp only
      repeat rw [Function.update_of_ne (by omega)]
      rw [hcStart_eq, clientState_bind_write, clientState_bind_write, clientState_pure,
        ite_eq_left hTc]
    · rw [ite_eq_right hTc, ite_eq_left rfl, clientState_bind_write,
        clientState_bind_read]; dsimp only
      repeat rw [Function.update_of_ne (by omega)]
      rw [hcStart_eq, clientState_bind_write, clientState_bind_write, clientState_pure,
        ite_eq_right hTc]
  refine ⟨hsafe, hvalid, hres_eq, ?_⟩
  by_cases hTc : inst.isTopBool c = true
  · rw [ite_eq_left hTc] at hst_eq htm_c; rw [hst_eq]
    dsimp only [b0, DfsOutside, tin1, qPos1, t1] at hsn htin htout hqPos ⊢
    rw [depthBase_eq, tinBase_eq, toutBase_eq, qPosBase_eq, dfsStackNodeBase_eq,
      dfsStackCurBase_eq, invTinBase_eq] at *
    simp only [hTc, ↓reduceIte]
    refine ⟨trivial, fun a ha ↦ ?_, fun i hi ↦ ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, fun x hxc ↦ ?_,
      fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun idx hidx ↦ ?_, fun _ ↦ ?_⟩
    · repeat rw [Function.update_of_ne (by omega)]
    · repeat rw [Function.update_of_ne (by omega)]
    · repeat rw [Function.update_of_ne (by omega)]
    · (repeat rw [Function.update_of_ne (by omega)]); exact hsn
    · (repeat rw [Function.update_of_ne (by omega)]); rw [Function.update_self]; omega
    · rw [Function.update_of_ne (by omega), Function.update_self]
    · exact Function.update_self _ _ _
    · (repeat rw [Function.update_of_ne (by omega)]); exact Function.update_self _ _ _
    · have hne : x.1 ≠ c.1 := fun h ↦ hxc (Fin.ext h); repeat rw [Function.update_of_ne (by omega)]
    · repeat rw [Function.update_of_ne (by omega)]
      by_cases hxc : x = c
      · subst hxc; rw [Function.update_self, Function.update_self]
      · have hne : x.1 ≠ c.1 := fun h ↦ hxc (Fin.ext h)
        (repeat rw [Function.update_of_ne (by omega)]); exact htin x
    · (repeat rw [Function.update_of_ne (by omega)]); exact htout x
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      by_cases hxc : x = c
      · subst hxc; rw [Function.update_self, Function.update_self]
      · have hne : x.1 ≠ c.1 := fun h ↦ hxc (Fin.ext h)
        (repeat rw [Function.update_of_ne (by omega)]); exact hqPos x
    · repeat rw [Function.update_of_ne (by omega)]
    · (repeat rw [Function.update_of_ne (by omega)]); exact Function.update_self _ _ _
  · have hTcf : inst.isTopBool c = false := by cases h : inst.isTopBool c <;> simp_all
    rw [ite_eq_right hTc] at hst_eq; rw [hst_eq]
    dsimp only [b0, DfsOutside, tin1, qPos1, t1] at hsn htin htout hqPos ⊢
    rw [depthBase_eq, tinBase_eq, toutBase_eq, qPosBase_eq, dfsStackNodeBase_eq,
      dfsStackCurBase_eq, invTinBase_eq] at *
    simp only [hTcf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun a ha ↦ ?_, fun i hi ↦ ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, fun x hxc ↦ ?_,
      fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun idx _ ↦ ?_, fun h ↦ (hTc h).elim⟩
    · repeat rw [Function.update_of_ne (by omega)]
    · repeat rw [Function.update_of_ne (by omega)]
    · repeat rw [Function.update_of_ne (by omega)]
    · (repeat rw [Function.update_of_ne (by omega)]); exact hsn
    · (repeat rw [Function.update_of_ne (by omega)]); rw [Function.update_self]; omega
    · rw [Function.update_of_ne (by omega), Function.update_self]
    · exact Function.update_self _ _ _
    · (repeat rw [Function.update_of_ne (by omega)]); exact Function.update_self _ _ _
    · have hne : x.1 ≠ c.1 := fun h ↦ hxc (Fin.ext h); repeat rw [Function.update_of_ne (by omega)]
    · (repeat rw [Function.update_of_ne (by omega)]); exact htin x
    · (repeat rw [Function.update_of_ne (by omega)]); exact htout x
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      by_cases hxc : x = c
      · subst hxc; rw [Function.update_self, Function.update_self]
      · have hne : x.1 ≠ c.1 := fun h ↦ hxc (Fin.ext h)
        (repeat rw [Function.update_of_ne (by omega)]); exact hqPos x
    · repeat rw [Function.update_of_ne (by omega)]

private theorem validHistory_iterate_three {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (w : ℕ) (d : δ) {tot : ℕ} (b c : ℕ) (hsteps : tot = (1 + b) + c)
    (x y z : σ) (t s1 s2 : Memory.State)
    (h1r : (Memory.spec 0).clientResult t (body (d, x)) = y)
    (h1s : (Memory.spec 0).clientState t (body (d, x)) = s1)
    (h2r : (Memory.spec 0).clientResult s1 (iterate body d b y) = z)
    (h2s : (Memory.spec 0).clientState s1 (iterate body d b y) = s2)
    (hv1 : (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (body (d, x))))
    (hv2 : (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 (iterate body d b y)))
    (hv3 : (Memory.spec w).ValidHistory s2
      ((Memory.spec w).clientHistory s2 (iterate body d c z))) :
    (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (iterate body d tot x)) := by
  subst hsteps
  have hv12 : (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (iterate body d (1 + b) x)) := by
    refine validHistory_iterate_add body w d 1 b x t
      (validHistory_bind_step hv1 (validHistory_pure _ _ _)) ?_
    change (Memory.spec w).ValidHistory ((Memory.spec 0).clientState t (body (d, x) >>= pure))
      ((Memory.spec w).clientHistory ((Memory.spec 0).clientState t (body (d, x) >>= pure))
        (iterate body d b ((Memory.spec 0).clientResult t (body (d, x) >>= pure))))
    rw [clientState_bind, clientResult_bind, clientState_pure, clientResult_pure, h1s, h1r]
    exact hv2
  refine validHistory_iterate_add body w d (1 + b) c x t hv12 ?_
  have hr12 : (Memory.spec 0).clientResult t (iterate body d (1 + b) x) = z := by
    rw [clientResult_iterate_add]
    change (Memory.spec 0).clientResult ((Memory.spec 0).clientState t (body (d, x) >>= pure))
      (iterate body d b ((Memory.spec 0).clientResult t (body (d, x) >>= pure))) = z
    rw [clientState_bind, clientResult_bind, clientState_pure, clientResult_pure, h1s, h1r]
    exact h2r
  have hs12 : (Memory.spec 0).clientState t (iterate body d (1 + b) x) = s2 := by
    rw [clientState_iterate_add]
    change (Memory.spec 0).clientState ((Memory.spec 0).clientState t (body (d, x) >>= pure))
      (iterate body d b ((Memory.spec 0).clientResult t (body (d, x) >>= pure))) = s2
    rw [clientState_bind, clientResult_bind, clientState_pure, clientResult_pure, h1s, h1r]
    exact h2s
  rw [hs12, hr12]; exact hv3

/-- Unified bottom-up subtree simulation theorem for `dfsStep`. -/
private theorem dfsSubtree_sim (inst : BoundedLeafInstance) (u : Fin inst.m) :
    DfsSubtreeProp inst u := by
  classical
  let O := inst.toOrderedRootedTree
  apply O.rec_bottomUp (P := DfsSubtreeProp inst)
  intro u ihu k hk
  obtain ⟨remC, hremC⟩ : ∃ remC, (inst.childrenList u).length - k = remC := ⟨_, rfl⟩
  induction remC generalizing k with
  | zero =>
    intro st t hL hisTop hsn hsc _ htin htout hqPos htm_bound
    exact dfsSubtree_pop inst u k (by omega) st t hL hisTop hsn hsc htm_bound htin htout hqPos
  | succ remC ihk =>
    intro st t hL hisTop hsn hsc hdep htin htout hqPos htm_bound
    have hm := inst.hm
    set base := scratchBase inst.m inst.n inst.L
    set anc := inst.rep.isTree.IsAncestor inst.root
    set sp := inst.T.dist inst.root u
    have hk_lt : k < (inst.childrenList u).length := by omega
    set c := (inst.childrenList u)[k]'hk_lt
    have hc_mem : c ∈ inst.childrenList u := List.getElem_mem hk_lt
    have hc_child := (inst.mem_childrenList_iff u c).mp hc_mem
    have hc_dist : inst.T.dist inst.root c = sp + 1 :=
      (inst.rep.isTree.isChild_iff_adj_and_dist_eq.mp hc_child).2
    have hdrop_cons : (inst.childrenList u).drop k = c :: (inst.childrenList u).drop (k + 1) :=
      List.drop_eq_getElem_cons hk_lt
    have hmc_c : (if inst.isTopBool c then 1 else 0) ≤ inst.markedCount c := by
      have := inst.markedCount_decomp c; omega
    rw [hdrop_cons, List.map_cons, List.sum_cons] at htm_bound
    have hsteps_split : dfsStepsFrom inst u k =
        (1 + dfsStepsFrom inst c 0) + dfsStepsFrom inst u (k + 1) := by
      have hsz_c := subtreeSize_pos inst c
      rw [dfsStepsFrom_zero]; unfold dfsStepsFrom
      rw [hdrop_cons, List.map_cons, List.sum_cons]; omega
    set t1 := if inst.isTopBool c then st.timer + 1 else st.timer
    set tin1 := if inst.isTopBool c then Function.update st.tin c st.timer else st.tin
    set qPos1 := Function.update st.qPos c t1
    set st1 : EulerState inst.m := ⟨t1, tin1, st.tout, qPos1⟩
    set s1 := (Memory.spec 0).clientState t
      (dfsStep (((base, inst.m), inst.n), (sp + 1, st.timer)))
    set r1 := (Memory.spec 0).clientResult t
      (dfsStep (((base, inst.m), inst.n), (sp + 1, st.timer)))
    obtain ⟨hstep1_safe, hstep1_valid, hr1_eq, hs1_fr, hs1_out, hs1_stk_lt, hs1_snu, hs1_scu,
      hs1_snc, hs1_scc, hs1_depc, hs1_depo, hs1_tin, hs1_tout, hs1_qPos, hs1_inv_lt, hs1_invc⟩ :=
      dfsPushStep_facts inst u hk_lt st t hL hisTop hsn hsc hdep htin htout hqPos
        (by change st.timer + (if inst.isTopBool c then 1 else 0) ≤ 2 * inst.n; omega)
    have hr1_eq : r1 = (sp + 2, t1) := hr1_eq
    -- Apply bottom-up IH on child `c` at `k = 0`
    have : scratchBase inst.m inst.n inst.L = 6 + 2 * inst.m + 2 * inst.n + inst.L := rfl
    have : inputLen inst.m inst.n inst.L = 5 + 2 * inst.m + 2 * inst.n + inst.L := rfl
    have : isTopBase (scratchBase inst.m inst.n inst.L) = scratchBase inst.m inst.n inst.L := rfl
    have : depthBase (scratchBase inst.m inst.n inst.L) inst.m =
        scratchBase inst.m inst.n inst.L + inst.m := rfl
    have : invTinBase (scratchBase inst.m inst.n inst.L) inst.m inst.n =
        scratchBase inst.m inst.n inst.L + 10 * inst.m + 2 * inst.n := rfl
    have hL1 : InputLoaded inst s1 := inputLoaded_of_mem_eq hL fun a ha ↦
      hs1_out a ⟨Or.inl (by omega), Or.inl (by omega)⟩
    have hisTop1 : ∀ x : Fin inst.m,
        s1.mem (isTopBase base + x.1) = if inst.isTopBool x then 1 else 0 := fun x ↦
      (hs1_out _ ⟨Or.inl (by dsimp only [base]; omega),
        Or.inl (by dsimp only [base]; omega)⟩).trans (hisTop x)
    have hmc_c_decomp := markedCount_decomp inst c
    have htm_c : st1.timer + 2 * (((inst.childrenList c).drop 0).map inst.markedCount).sum +
        (if inst.isTopBool c then 1 else 0) ≤ 2 * inst.n := by
      dsimp only [st1, t1]; rw [List.drop_zero]; split_ifs at * <;> omega
    set mid2 := ((inst.childrenList c).drop 0).foldl (fun acc x ↦ inst.eulerRec x acc) st1
    have hst_c_eq :
        (if inst.isTopBool c then
          EulerState.mk (mid2.timer + 1) mid2.tin (Function.update mid2.tout c mid2.timer) mid2.qPos
         else mid2) = inst.eulerRec c st := by
      dsimp only [mid2]
      rw [List.drop_zero, inst.eulerRec_eq]
    dsimp only [mid2] at hst_c_eq
    have hihc := ihu c hc_mem 0 (Nat.zero_le _) st1 s1 hL1 hisTop1
      (by rw [hc_dist]; exact hs1_snc) (by rw [hc_dist, Nat.add_zero]; exact hs1_scc)
      (by rw [hc_dist]; exact hs1_depc) hs1_tin hs1_tout hs1_qPos htm_c
    unfold DfsSubtreeGoal at hihc
    dsimp only at hihc
    rw [hst_c_eq] at hihc
    set mid := inst.eulerRec c st
    set stepsC := dfsStepsFrom inst c 0
    set s2 := (Memory.spec 0).clientState s1
      (iterate dfsStep ((base, inst.m), inst.n) stepsC (sp + 2, t1))
    set r2 := (Memory.spec 0).clientResult s1
      (iterate dfsStep ((base, inst.m), inst.n) stepsC (sp + 2, t1))
    simp only [hc_dist, List.drop_zero] at hihc
    rw [show (Memory.spec 0).clientState s1
        (iterate dfsStep ((scratchBase inst.m inst.n inst.L, inst.m), inst.n)
          (dfsStepsFrom inst c 0) (sp + 1 + 1, st1.timer)) = s2 from rfl,
      show (Memory.spec 0).clientResult s1
        (iterate dfsStep ((scratchBase inst.m inst.n inst.L, inst.m), inst.n)
          (dfsStepsFrom inst c 0) (sp + 1 + 1, st1.timer)) = r2 from rfl] at hihc
    obtain ⟨hr2_eq, hs2_fr, hs2_out, hs2_stk_lt, hs2_ttq, hs2_dep_in, hs2_dep_out, hs2_inv_lt,
      hs2_inv_in, hs2_safe, hs2_valid⟩ := hihc
    -- Apply inner IH for `k + 1`
    have hL2 : InputLoaded inst s2 := inputLoaded_of_mem_eq hL1 fun a ha ↦
      hs2_out a ⟨Or.inl (by omega), Or.inl (by omega)⟩
    have hisTop2 : ∀ x : Fin inst.m,
        s2.mem (isTopBase base + x.1) = if inst.isTopBool x then 1 else 0 := fun x ↦
      (hs2_out _ ⟨Or.inl (by dsimp only [base]; omega),
        Or.inl (by dsimp only [base]; omega)⟩).trans (hisTop1 x)
    have hnot_anc_cu : ¬anc c u := fun hcu ↦ by
      have hEq := inst.rep.isTree.isAncestor_antisymm hc_child.isAncestor hcu
      rw [← hEq] at hc_dist; omega
    have huc_ne : u ≠ c := fun h ↦ by rw [← h] at hc_dist; omega
    have hs2_depu : s2.mem (depthBase base inst.m + u.1) = sp := by
      rw [hs2_dep_out u fun d hd hdu ↦ hnot_anc_cu
        (inst.rep.isTree.isAncestor_trans ((inst.mem_childrenList_iff c d).mp hd).isAncestor hdu),
        hs1_depo u huc_ne, hdep]
    have hmid_spec := inst.eulerRec_spec c st
    have htm_k1 : mid.timer + 2 * (((inst.childrenList u).drop (k + 1)).map inst.markedCount).sum +
        (if inst.isTopBool u then 1 else 0) ≤ 2 * inst.n := by
      have h1 : mid.timer = st.timer + 2 * inst.markedCount c := hmid_spec.1
      omega
    have hihk := ihk (k + 1) (by omega) (by omega) mid s2 hL2 hisTop2
      ((hs2_stk_lt sp (by omega)).1.trans hs1_snu)
      ((hs2_stk_lt sp (by omega)).2.trans hs1_scu)
      hs2_depu (fun x ↦ (hs2_ttq x).1) (fun x ↦ (hs2_ttq x).2.1) (fun x ↦ (hs2_ttq x).2.2) htm_k1
    unfold DfsSubtreeGoal at hihk
    set stepsRest := dfsStepsFrom inst u (k + 1)
    set s3 := (Memory.spec 0).clientState s2
      (iterate dfsStep ((base, inst.m), inst.n) stepsRest (sp + 1, mid.timer))
    set r3 := (Memory.spec 0).clientResult s2
      (iterate dfsStep ((base, inst.m), inst.n) stepsRest (sp + 1, mid.timer))
    obtain ⟨hr3_eq, hs3_fr, hs3_out, hs3_stk_lt, hs3_ttq, hs3_dep_in, hs3_dep_out, hs3_inv_lt,
      hs3_inv_in, hs3_safe, hs3_valid⟩ := hihk
    have hr12 : (Memory.spec 0).clientResult t
        (iterate dfsStep ((base, inst.m), inst.n) (1 + stepsC) (sp + 1, st.timer)) =
        (sp + 1, mid.timer) := by
      rw [clientResult_iterate_add]
      change (Memory.spec 0).clientResult
        ((Memory.spec 0).clientState t (dfsStep _ >>= pure))
        (iterate dfsStep _ stepsC ((Memory.spec 0).clientResult t (dfsStep _ >>= pure))) = _
      rw [clientState_bind, clientResult_bind, clientState_pure, clientResult_pure]
      change (Memory.spec 0).clientResult s1 (iterate dfsStep _ stepsC r1) = _
      rw [hr1_eq]; exact hr2_eq
    have hs12 : (Memory.spec 0).clientState t
        (iterate dfsStep ((base, inst.m), inst.n) (1 + stepsC) (sp + 1, st.timer)) = s2 := by
      rw [clientState_iterate_add]
      change (Memory.spec 0).clientState
        ((Memory.spec 0).clientState t (dfsStep _ >>= pure))
        (iterate dfsStep _ stepsC ((Memory.spec 0).clientResult t (dfsStep _ >>= pure))) = _
      rw [clientState_bind, clientResult_bind, clientState_pure, clientResult_pure]
      change (Memory.spec 0).clientState s1 (iterate dfsStep _ stepsC r1) = _
      rw [hr1_eq]
    have hres_all : (Memory.spec 0).clientResult t
        (iterate dfsStep ((base, inst.m), inst.n) (dfsStepsFrom inst u k) (sp + 1, st.timer)) =
        r3 := by rw [hsteps_split, clientResult_iterate_add, hs12, hr12]
    have hst_all : (Memory.spec 0).clientState t
        (iterate dfsStep ((base, inst.m), inst.n) (dfsStepsFrom inst u k) (sp + 1, st.timer)) =
        s3 := by rw [hsteps_split, clientState_iterate_add, hs12, hr12]
    have hdisj_c_rest : ∀ d ∈ (inst.childrenList u).drop (k + 1), ∀ x, anc c x → ¬anc d x := by
      intro d hd x hcx hdx
      have hdrop_nod : ((inst.childrenList u).drop k).Nodup :=
        (inst.childrenList_nodup u).sublist (List.drop_sublist k _)
      rw [hdrop_cons] at hdrop_nod
      have hne : c ≠ d := fun h ↦ (List.nodup_cons.mp hdrop_nod).1 (h ▸ hd)
      have hd_child := (inst.mem_childrenList_iff u d).mp (List.mem_of_mem_drop hd)
      exact Set.disjoint_left.mp
        (inst.rep.isTree.disjoint_sector_of_isChild_ne hc_child hd_child hne) hcx hdx
    have hrest_tin : ∀ x : Fin inst.m, anc c x →
        (((inst.childrenList u).drop (k + 1)).foldl (fun acc d ↦ inst.eulerRec d acc) mid).tin x =
          mid.tin x := fun x hcx ↦
      (eulerRec_foldl_pres inst _ x (fun d hd ↦ hdisj_c_rest d hd x hcx) mid).1
    unfold DfsSubtreeGoal
    dsimp only
    rw [hres_all, hst_all, hdrop_cons, List.foldl_cons]
    refine ⟨hr3_eq, hs3_fr.trans (hs2_fr.trans hs1_fr),
      fun a ha ↦ (hs3_out a ha).trans ((hs2_out a ha).trans (hs1_out a ha)),
      fun i hi ↦ ⟨(hs3_stk_lt i hi).1.trans ((hs2_stk_lt i (by omega)).1.trans (hs1_stk_lt i hi).1),
        (hs3_stk_lt i hi).2.trans ((hs2_stk_lt i (by omega)).2.trans (hs1_stk_lt i hi).2)⟩,
      hs3_ttq, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro x ⟨d, hd, hdx⟩
      rcases List.mem_cons.mp hd with rfl | hdr
      · rw [hs3_dep_out x (fun d' hd' ↦ hdisj_c_rest d' hd' x hdx)]
        by_cases hxc : x = c
        · subst hxc
          rw [hs2_dep_out c (fun d' hd' hdc ↦ by
            have hd'_child := (inst.mem_childrenList_iff c d').mp hd'
            have hEq := inst.rep.isTree.isAncestor_antisymm hd'_child.isAncestor hdc
            have hd_eq := (inst.rep.isTree.isChild_iff_adj_and_dist_eq.mp hd'_child).2
            rw [← hEq] at hd_eq; omega), hs1_depc, hc_dist]
        · obtain ⟨d', ⟨hcd', hd'x⟩, _⟩ :=
            (inst.rep.isTree.mem_sector_ne_iff_existsUnique_child (o := inst.root) (u := c)
              (v := x)).mp ⟨hdx, hxc⟩
          exact hs2_dep_in x ⟨d', (inst.mem_childrenList_iff c d').mpr hcd', hd'x⟩
      · exact hs3_dep_in x ⟨d, hdr, hdx⟩
    · intro x hnone
      have hnc : ¬anc c x := hnone c List.mem_cons_self
      have hxc : x ≠ c := fun h ↦ hnc (h ▸ inst.rep.isTree.isAncestor_refl _ _)
      have hnrest : ∀ d ∈ (inst.childrenList u).drop (k + 1), ¬anc d x := fun d hd ↦
        hnone d (List.mem_cons_of_mem c hd)
      have hnc_children : ∀ d ∈ inst.childrenList c, ¬anc d x := fun d hd hdx ↦
        hnc (inst.rep.isTree.isAncestor_trans ((inst.mem_childrenList_iff c d).mp hd).isAncestor
          hdx)
      rw [hs3_dep_out x hnrest, hs2_dep_out x hnc_children, hs1_depo x hxc]
    · intro idx hidx
      have h1 : idx < mid.timer := by dsimp only [mid]; have := hmid_spec.1; omega
      have h2 : idx < st1.timer := by dsimp only [st1, t1]; split_ifs <;> omega
      rw [hs3_inv_lt idx h1, hs2_inv_lt idx h2, hs1_inv_lt idx hidx]
    · rintro x ⟨d, hd, hdx⟩ hxT
      rcases List.mem_cons.mp hd with rfl | hdr
      · set stRest := ((inst.childrenList u).drop (k + 1)).foldl (fun acc e ↦ inst.eulerRec e acc)
          mid
        have htin_eq : (if inst.isTopBool u then
            EulerState.mk (stRest.timer + 1) stRest.tin
              (Function.update stRest.tout u stRest.timer) stRest.qPos
            else stRest).tin x = mid.tin x := by
          split_ifs <;> exact hrest_tin x hdx
        rw [htin_eq]
        have hlt_mid : mid.tin x < mid.timer := by
          dsimp only [mid]; have := hmid_spec.2.2.1 x hdx hxT; omega
        rw [hs3_inv_lt (mid.tin x) hlt_mid]
        by_cases hxc : x = c
        · subst hxc
          have htin_c : mid.tin c = st.timer := by
            have hmid_def : mid.tin c =
                ((inst.childrenList c).foldl (fun acc e ↦ inst.eulerRec e acc) st1).tin c := by
              have h := congrArg (fun e ↦ e.tin c) hst_c_eq
              rw [List.drop_zero, ite_eq_left hxT] at h
              exact h.symm
            rw [hmid_def, (eulerRec_foldl_pres inst (inst.childrenList c) c
              (not_anc_of_mem_childrenList inst c) st1).1]
            simp [st1, tin1, hxT]
          rw [htin_c, hs2_inv_lt st.timer (by dsimp only [st1, t1]; rw [ite_eq_left hxT]; omega),
            hs1_invc hxT]
        · obtain ⟨d', ⟨hcd', hd'x⟩, _⟩ :=
            (inst.rep.isTree.mem_sector_ne_iff_existsUnique_child (o := inst.root) (u := c)
              (v := x)).mp ⟨hdx, hxc⟩
          exact hs2_inv_in x ⟨d', (inst.mem_childrenList_iff c d').mpr hcd', hd'x⟩ hxT
      · exact hs3_inv_in x ⟨d, hdr, hdx⟩ hxT
    · intro w hfit
      rw [hsteps_split]
      refine iterationSafe_add dfsStep DfsStepSafe w ((base, inst.m), inst.n) (1 + stepsC) stepsRest
        (sp + 1, st.timer) t ?_ ?_
      · refine iterationSafe_add dfsStep DfsStepSafe w ((base, inst.m), inst.n) 1 stepsC
          (sp + 1, st.timer) t ⟨hstep1_safe w hfit, trivial⟩ ?_
        change iterationSafe dfsStep DfsStepSafe w ((base, inst.m), inst.n) stepsC
          ((Memory.spec 0).clientResult t (dfsStep _ >>= pure))
          ((Memory.spec 0).clientState t (dfsStep _ >>= pure))
        rw [clientResult_bind, clientState_bind, clientResult_pure, clientState_pure]
        change iterationSafe dfsStep DfsStepSafe w ((base, inst.m), inst.n) stepsC r1 s1
        rw [hr1_eq]; exact hs2_safe w hfit
      · rw [hr12, hs12]; exact hs3_safe w hfit
    · intro w hwf hfr
      have hv1 := hstep1_valid w hwf hfr
      have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf hv1
      have hfr1 : rdvWorkspace inst.m inst.n inst.L ≤ s1.frontier := by rw [hs1_fr]; exact hfr
      have hv2 : (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1
          (iterate dfsStep ((base, inst.m), inst.n) stepsC (sp + 2, t1))) :=
        hs2_valid w hwf1 hfr1
      have hwf2 : Memory.WellFormed w s2 := wellFormed_clientState hwf1 hv2
      have hfr2 : rdvWorkspace inst.m inst.n inst.L ≤ s2.frontier :=
        hs2_fr.symm ▸ hs1_fr.symm ▸ hfr
      have hv3 : (Memory.spec w).ValidHistory s2 ((Memory.spec w).clientHistory s2
          (iterate dfsStep ((base, inst.m), inst.n) stepsRest (sp + 1, mid.timer))) :=
        hs3_valid w hwf2 hfr2
      exact validHistory_iterate_three dfsStep w ((base, inst.m), inst.n) stepsC stepsRest
        hsteps_split (sp + 1, st.timer) (sp + 2, t1) (sp + 1, mid.timer) t s1 s2 hr1_eq rfl
        hr2_eq rfl hv1 hv2 hv3

/-- Exact memory and result specification of `dfsInitRoot`. -/
private theorem dfsInitRoot_facts (inst : BoundedLeafInstance) {s : Memory.State}
    (hL : InputLoaded inst s)
    (hisTop : ∀ u : Fin inst.m,
      s.mem (isTopBase (scratchBase inst.m inst.n inst.L) + u.1) =
        if inst.isTopBool u then 1 else 0) :
    let base := scratchBase inst.m inst.n inst.L
    let d := ((base, inst.m), (inst.root.1, inst.n))
    let initS : EulerState inst.m :=
      ⟨0, fun u ↦ s.mem (tinBase base inst.m + u.1),
          fun u ↦ s.mem (toutBase base inst.m + u.1),
          fun u ↦ s.mem (qPosBase base inst.m + u.1)⟩
    let t1 := if inst.isTopBool inst.root then 1 else 0
    let st1 : EulerState inst.m :=
      ⟨t1, if inst.isTopBool inst.root then Function.update initS.tin inst.root 0 else initS.tin,
        initS.tout, Function.update initS.qPos inst.root t1⟩
    let r1 := (Memory.spec 0).clientResult s (dfsInitRoot d)
    let s1 := (Memory.spec 0).clientState s (dfsInitRoot d)
    r1 = (1, t1) ∧
    s1.frontier = s.frontier ∧
    (∀ a, DfsOutside base inst.m inst.n a → s1.mem a = s.mem a) ∧
    s1.mem (dfsStackNodeBase base inst.m + 0) = inst.root.1 ∧
    s1.mem (dfsStackCurBase base inst.m + 0) =
      inst.childStart ⟨inst.root.1, by have := inst.hm; omega⟩ ∧
    s1.mem (depthBase base inst.m + inst.root.1) = 0 ∧
    (∀ x : Fin inst.m, s1.mem (tinBase base inst.m + x.1) = st1.tin x) ∧
    (∀ x : Fin inst.m, s1.mem (toutBase base inst.m + x.1) = st1.tout x) ∧
    (∀ x : Fin inst.m, s1.mem (qPosBase base inst.m + x.1) = st1.qPos x) ∧
    (inst.isTopBool inst.root = true →
      s1.mem (invTinBase base inst.m inst.n + 0) = inst.root.1) := by
  classical
  dsimp only
  have hm := inst.hm
  set base := scratchBase inst.m inst.n inst.L
  set d := ((base, inst.m), (inst.root.1, inst.n))
  let initS : EulerState inst.m :=
    ⟨0, fun u ↦ s.mem (tinBase base inst.m + u.1),
        fun u ↦ s.mem (toutBase base inst.m + u.1),
        fun u ↦ s.mem (qPosBase base inst.m + u.1)⟩
  set t1 := if inst.isTopBool inst.root then 1 else 0
  set tin1 := if inst.isTopBool inst.root then Function.update initS.tin inst.root 0 else initS.tin
  set qPos1 := Function.update initS.qPos inst.root t1
  set st1 : EulerState inst.m := ⟨t1, tin1, initS.tout, qPos1⟩
  set s1 := (Memory.spec 0).clientState s (dfsInitRoot d)
  set r1 := (Memory.spec 0).clientResult s (dfsInitRoot d)
  have hcStart_root : s.mem (inChildStartBase + inst.root.1) =
      inst.childStart ⟨inst.root.1, by omega⟩ := hL.2.2.2.2.1 ⟨inst.root.1, by omega⟩
  have hmc_root : (if inst.isTopBool inst.root then 1 else 0) ≤ inst.markedCount inst.root := by
    have := inst.markedCount_decomp inst.root; omega
  have hmc_le_n : inst.markedCount inst.root ≤ inst.n := inst.markedCount_root_le_n
  have hne1 : isTopBase base + inst.root.1 ≠ depthBase base inst.m + inst.root.1 := by
    rw [isTopBase_eq, depthBase_eq]; omega
  have hne2 : inChildStartBase + inst.root.1 ≠ depthBase base inst.m + inst.root.1 := by
    dsimp only [base]; rw [inChildStartBase_eq, depthBase_eq, scratchBase_eq]; omega
  have hr1_eq : r1 = (1, t1) := by
    dsimp only [r1, d]; unfold dfsInitRoot; dsimp only
    rw [clientResult_bind_write, clientResult_bind_read]; dsimp only
    simp only [Function.update_of_ne hne1, hisTop inst.root]
    rw [clientResult_bind_read]; dsimp only
    rw [Function.update_of_ne hne2, hcStart_root,
      clientResult_bind_write, clientResult_bind_write]
    by_cases hTr : inst.isTopBool inst.root = true
    · rw [ite_eq_left hTr, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
        clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
        clientResult_pure]; simp [t1, hTr]
    · rw [ite_eq_right hTr, ite_eq_left rfl, clientResult_bind_write, clientResult_pure]
      simp [t1, hTr]
  have hs1_eq : s1 =
      if inst.isTopBool inst.root = true then
        ⟨Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update s.mem (depthBase base inst.m + inst.root.1) 0)
          (dfsStackNodeBase base inst.m + 0) inst.root.1)
          (dfsStackCurBase base inst.m + 0) (inst.childStart ⟨inst.root.1, by omega⟩))
          (tinBase base inst.m + inst.root.1) 0)
          (invTinBase base inst.m inst.n + 0) inst.root.1)
          (qPosBase base inst.m + inst.root.1) 1, s.frontier⟩
      else
        ⟨Function.update (Function.update (Function.update (Function.update s.mem
          (depthBase base inst.m + inst.root.1) 0)
          (dfsStackNodeBase base inst.m + 0) inst.root.1)
          (dfsStackCurBase base inst.m + 0) (inst.childStart ⟨inst.root.1, by omega⟩))
          (qPosBase base inst.m + inst.root.1) 0, s.frontier⟩ := by
    dsimp only [s1, d]; unfold dfsInitRoot; dsimp only
    rw [clientState_bind_write, clientState_bind_read]; dsimp only
    simp only [Function.update_of_ne hne1, hisTop inst.root]
    rw [clientState_bind_read]; dsimp only
    rw [Function.update_of_ne hne2, hcStart_root,
      clientState_bind_write, clientState_bind_write]
    by_cases hTr : inst.isTopBool inst.root = true
    · rw [ite_eq_left hTr, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
        clientState_bind_write, clientState_bind_write, clientState_bind_write,
        clientState_pure, ite_eq_left hTr]
    · rw [ite_eq_right hTr, ite_eq_left rfl, clientState_bind_write, clientState_pure,
        ite_eq_right hTr]
  refine ⟨hr1_eq, ?_⟩
  by_cases hTr : inst.isTopBool inst.root = true
  · have hn_pos : 1 ≤ inst.n := by rw [ite_eq_left hTr] at hmc_root; omega
    rw [ite_eq_left hTr] at hs1_eq; rw [hs1_eq]
    clear hr1_eq hs1_eq s1 r1
    dsimp only [DfsOutside, st1, tin1, qPos1, t1, initS]
    rw [depthBase_eq, tinBase_eq, toutBase_eq, qPosBase_eq, dfsStackNodeBase_eq,
      dfsStackCurBase_eq, invTinBase_eq] at *
    simp only [hTr, ↓reduceIte]
    refine ⟨trivial, fun a ha ↦ ?_, ?_, ?_, ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun _ ↦ ?_⟩
    · repeat rw [Function.update_of_ne (by omega)]
    · (repeat rw [Function.update_of_ne (by omega)]); exact Function.update_self _ _ _
    · (repeat rw [Function.update_of_ne (by omega)]); exact Function.update_self _ _ _
    · (repeat rw [Function.update_of_ne (by omega)]); exact Function.update_self _ _ _
    · repeat rw [Function.update_of_ne (by omega)]
      by_cases hxr : x = inst.root
      · subst hxr; rw [Function.update_self, Function.update_self]
      · have hne : x.1 ≠ inst.root.1 := fun h ↦ hxr (Fin.ext h)
        repeat rw [Function.update_of_ne (by omega)]
    · repeat rw [Function.update_of_ne (by omega)]
    · by_cases hxr : x = inst.root
      · subst hxr; rw [Function.update_self, Function.update_self]
      · have hne : x.1 ≠ inst.root.1 := fun h ↦ hxr (Fin.ext h)
        repeat rw [Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne (by omega), Function.update_self]
  · have hTrf : inst.isTopBool inst.root = false := by
      cases h : inst.isTopBool inst.root <;> simp_all
    rw [ite_eq_right hTr] at hs1_eq; rw [hs1_eq]
    clear hr1_eq hs1_eq s1 r1
    dsimp only [DfsOutside, st1, tin1, qPos1, t1, initS]
    rw [depthBase_eq, tinBase_eq, toutBase_eq, qPosBase_eq, dfsStackNodeBase_eq,
      dfsStackCurBase_eq, invTinBase_eq] at *
    simp only [hTrf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun a ha ↦ ?_, ?_, ?_, ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_,
      fun h ↦ False.elim h⟩
    · repeat rw [Function.update_of_ne (by omega)]
    · (repeat rw [Function.update_of_ne (by omega)]); exact Function.update_self _ _ _
    · rw [Function.update_of_ne (by omega), Function.update_self]
    · (repeat rw [Function.update_of_ne (by omega)]); exact Function.update_self _ _ _
    · repeat rw [Function.update_of_ne (by omega)]
    · repeat rw [Function.update_of_ne (by omega)]
    · by_cases hxr : x = inst.root
      · subst hxr; rw [Function.update_self, Function.update_self]
      · have hne : x.1 ≠ inst.root.1 := fun h ↦ hxr (Fin.ext h)
        repeat rw [Function.update_of_ne (by omega)]

/-- Shared root-level certificate for `dfsProg` (spec, `iterationSafe`, and `ValidHistory`). -/
private theorem dfsProg_run (inst : BoundedLeafInstance) {s : Memory.State}
    (hL : InputLoaded inst s)
    (hisTop : ∀ u : Fin inst.m,
      s.mem (isTopBase (scratchBase inst.m inst.n inst.L) + u.1) =
        if inst.isTopBool u then 1 else 0) :
    let base := scratchBase inst.m inst.n inst.L
    let d := ((base, inst.m), (inst.root.1, inst.n))
    let E := inst.toCompressedEulerTour
    let res := (Memory.spec 0).clientResult s (dfsProg d)
    let s' := (Memory.spec 0).clientState s (dfsProg d)
    res = 2 * E.K ∧
    s'.frontier = s.frontier ∧
    (∀ a, DfsOutside base inst.m inst.n a → s'.mem a = s.mem a) ∧
    (∀ u : Fin inst.m, s'.mem (depthBase base inst.m + u.1) = inst.T.dist inst.root u) ∧
    (∀ u : Fin inst.m, inst.isTopBool u = true → s'.mem (tinBase base inst.m + u.1) = E.tin u) ∧
    (∀ u : Fin inst.m, inst.isTopBool u = true → s'.mem (toutBase base inst.m + u.1) = E.tout u) ∧
    (∀ u : Fin inst.m, s'.mem (qPosBase base inst.m + u.1) = E.qPos u) ∧
    (∀ u : Fin inst.m, inst.isTopBool u = true →
      s'.mem (invTinBase base inst.m inst.n + E.tin u) = u.1) ∧
    (∀ w, Fits w (invTinBase base inst.m inst.n + 2 * inst.n) →
      iterationSafe dfsStep DfsStepSafe w ((base, inst.m), inst.n) (2 * inst.m - 1)
        ((Memory.spec 0).clientResult s (dfsInitRoot d))
        ((Memory.spec 0).clientState s (dfsInitRoot d))) ∧
    (∀ w, Memory.WellFormed w s → rdvWorkspace inst.m inst.n inst.L ≤ s.frontier →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dfsProg d))) := by
  classical
  set base := scratchBase inst.m inst.n inst.L
  set d := ((base, inst.m), (inst.root.1, inst.n))
  have hm := inst.hm
  let init0 : EulerState inst.m := ⟨0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
  let initS : EulerState inst.m :=
    ⟨0, fun u ↦ s.mem (tinBase base inst.m + u.1),
        fun u ↦ s.mem (toutBase base inst.m + u.1),
        fun u ↦ s.mem (qPosBase base inst.m + u.1)⟩
  set t1 := if inst.isTopBool inst.root then 1 else 0
  set tin1 := if inst.isTopBool inst.root then Function.update initS.tin inst.root 0 else initS.tin
  set qPos1 := Function.update initS.qPos inst.root t1
  set st1 : EulerState inst.m := ⟨t1, tin1, initS.tout, qPos1⟩
  set s1 := (Memory.spec 0).clientState s (dfsInitRoot d)
  set r1 := (Memory.spec 0).clientResult s (dfsInitRoot d)
  have hcStart_root : s.mem (inChildStartBase + inst.root.1) =
      inst.childStart ⟨inst.root.1, by omega⟩ := hL.2.2.2.2.1 ⟨inst.root.1, by omega⟩
  have hmc_root : (if inst.isTopBool inst.root then 1 else 0) ≤ inst.markedCount inst.root := by
    have := inst.markedCount_decomp inst.root; omega
  have hmc_le_n : inst.markedCount inst.root ≤ inst.n := inst.markedCount_root_le_n
  obtain ⟨hr1_eq, hs1_fr, hs1_out, hs1_sn, hs1_sc, hs1_dep, hs1_tin, hs1_tout, hs1_qPos,
    hs1_inv0⟩ := dfsInitRoot_facts inst hL hisTop
  have hv_init : ∀ w, Memory.WellFormed w s → rdvWorkspace inst.m inst.n inst.L ≤ s.frontier →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dfsInitRoot d)) := by
    intro w hwf hfr
    have hf := hwf.frontier_fits
    dsimp only [d]; unfold dfsInitRoot; dsimp only
    dsimp only [base] at *
    rw [rdvWorkspace_eq, inChildStartBase_eq, isTopBase_eq, depthBase_eq, tinBase_eq, qPosBase_eq,
      dfsStackNodeBase_eq, dfsStackCurBase_eq, invTinBase_eq, scratchBase_eq] at *
    refine validHistory_write_bind (by omega) (hf.of_le (Nat.zero_le _)) ?_
    refine validHistory_read_bind (by dsimp only; omega) ?_
    simp only [Function.update_of_ne (by omega :
      6 + 2 * inst.m + 2 * inst.n + inst.L + inst.root.1 ≠
        6 + 2 * inst.m + 2 * inst.n + inst.L + inst.m + inst.root.1), hisTop inst.root]
    refine validHistory_read_bind (by dsimp only; omega) ?_
    simp only [Function.update_of_ne (by omega :
      5 + inst.root.1 ≠ 6 + 2 * inst.m + 2 * inst.n + inst.L + inst.m + inst.root.1),
      hcStart_root]
    refine validHistory_write_bind (by dsimp only; omega) (hf.of_le (by omega)) ?_
    have hcStart_le : inst.childStart ⟨inst.root.1, by omega⟩ ≤ inst.m - 1 :=
      inst.childStart_last ▸ inst.childStart_mono (Fin.mk_le_mk.mpr (by omega))
    refine validHistory_write_bind (by dsimp only; omega) (hf.of_le (by omega)) ?_
    by_cases hTr : inst.isTopBool inst.root = true
    · rw [ite_eq_left hTr, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      rw [ite_eq_left hTr] at hmc_root
      refine validHistory_write_bind (by dsimp only; omega) (hf.of_le (Nat.zero_le _)) ?_
      refine validHistory_write_bind (by dsimp only; omega) (hf.of_le (by omega)) ?_
      exact validHistory_write_bind (by dsimp only; omega) (hf.of_le (by omega))
        (validHistory_pure _ _ _)
    · rw [ite_eq_right hTr, ite_eq_left rfl]
      exact validHistory_write_bind (by dsimp only; omega) (hf.of_le (Nat.zero_le _))
        (validHistory_pure _ _ _)
  have hL1 : InputLoaded inst s1 := inputLoaded_of_mem_eq hL fun a ha ↦
    hs1_out a ⟨Or.inl (by rw [depthBase_eq]; omega), Or.inl (by rw [invTinBase_eq]; omega)⟩
  have hisTop1 : ∀ x : Fin inst.m,
      s1.mem (isTopBase base + x.1) = if inst.isTopBool x then 1 else 0 := fun x ↦
    (hs1_out _ ⟨Or.inl (by dsimp only [base]; rw [isTopBase_eq, depthBase_eq]; omega),
      Or.inl (by dsimp only [base]; rw [isTopBase_eq, invTinBase_eq]; omega)⟩).trans (hisTop x)
  have hsteps_root : dfsStepsFrom inst inst.root 0 = 2 * inst.m - 1 := by
    rw [dfsStepsFrom_zero, inst.subtreeSize_root]
  have hmc_root_decomp := markedCount_decomp inst inst.root
  have htm_root : st1.timer + 2 * (((inst.childrenList inst.root).drop 0).map
      inst.markedCount).sum + (if inst.isTopBool inst.root then 1 else 0) ≤ 2 * inst.n := by
    dsimp only [st1, t1]; rw [List.drop_zero]; omega
  have hsim := dfsSubtree_sim inst inst.root 0 (Nat.zero_le _) st1 s1 hL1 hisTop1
    (by simp only [SimpleGraph.dist_self]; exact hs1_sn)
    (by simp only [SimpleGraph.dist_self, Nat.add_zero]; exact hs1_sc)
    (by simp only [SimpleGraph.dist_self]; exact hs1_dep)
    hs1_tin hs1_tout hs1_qPos htm_root
  unfold DfsSubtreeGoal at hsim
  set st2 := ((inst.childrenList inst.root).drop 0).foldl (fun acc x ↦ inst.eulerRec x acc) st1
  have hst_root_eq :
      (if inst.isTopBool inst.root then
        EulerState.mk (st2.timer + 1) st2.tin
          (Function.update st2.tout inst.root st2.timer) st2.qPos
       else st2) = inst.eulerRec inst.root initS := by
    dsimp only [st2]
    rw [List.drop_zero, inst.eulerRec_eq]
  have hst_root_eq' := hst_root_eq
  dsimp only [st2] at hst_root_eq'
  dsimp only at hsim
  rw [hst_root_eq', hsteps_root] at hsim
  simp only [SimpleGraph.dist_self, Nat.zero_add, List.drop_zero] at hsim
  obtain ⟨hres_s, hfr_s, hout_s, _, httq_s, hdep_in, hdep_out, hinv_lt, hinv_in,
    hsafe_s, hvalid_s⟩ := hsim
  have heuler_indep : ∀ (v : Fin inst.m) (a b : EulerState inst.m), a.timer = b.timer →
      let fa := inst.eulerRec v a
      let fb := inst.eulerRec v b
      fa.timer = fb.timer ∧
      (∀ w, inst.rep.isTree.IsAncestor inst.root v w → fa.qPos w = fb.qPos w) ∧
      (∀ w, inst.rep.isTree.IsAncestor inst.root v w → inst.isTopBool w = true →
        fa.tin w = fb.tin w ∧ fa.tout w = fb.tout w) := by
    apply inst.toOrderedRootedTree.rec_bottomUp (P := fun v ↦
      ∀ a b : EulerState inst.m, a.timer = b.timer →
      let fa := inst.eulerRec v a
      let fb := inst.eulerRec v b
      fa.timer = fb.timer ∧
      (∀ w, inst.rep.isTree.IsAncestor inst.root v w → fa.qPos w = fb.qPos w) ∧
      (∀ w, inst.rep.isTree.IsAncestor inst.root v w → inst.isTopBool w = true →
        fa.tin w = fb.tin w ∧ fa.tout w = fb.tout w))
    intro v ihv a b htm
    have hfold : ∀ (l : List (Fin inst.m)), l.Nodup → (∀ c ∈ l, c ∈ inst.childrenList v) →
        ∀ a1 b1 : EulerState inst.m, a1.timer = b1.timer →
        let fa := l.foldl (fun acc c ↦ inst.eulerRec c acc) a1
        let fb := l.foldl (fun acc c ↦ inst.eulerRec c acc) b1
        fa.timer = fb.timer ∧
        (∀ w, (∃ c ∈ l, inst.rep.isTree.IsAncestor inst.root c w) → fa.qPos w = fb.qPos w) ∧
        (∀ w, (∃ c ∈ l, inst.rep.isTree.IsAncestor inst.root c w) → inst.isTopBool w = true →
          fa.tin w = fb.tin w ∧ fa.tout w = fb.tout w) := by
      intro l
      induction l with
      | nil => intro _ _ a1 b1 h; exact ⟨h, by simp, by simp⟩
      | cons c cs ihcs =>
        intro hnod hsub a1 b1 h
        obtain ⟨hc_nmem, hcs_nod⟩ := List.nodup_cons.mp hnod
        have hc_mem := hsub c List.mem_cons_self
        have hcs_sub : ∀ x ∈ cs, x ∈ inst.childrenList v := fun x hx ↦
          hsub x (List.mem_cons_of_mem c hx)
        have h1 := ihv c hc_mem a1 b1 h
        have h2 := ihcs hcs_nod hcs_sub (inst.eulerRec c a1) (inst.eulerRec c b1) h1.1
        have hdisj : ∀ x ∈ cs, ∀ w, inst.rep.isTree.IsAncestor inst.root c w →
            ¬inst.rep.isTree.IsAncestor inst.root x w := fun x hx w hcw hxw ↦ by
          have hne : c ≠ x := fun hEq ↦ hc_nmem (hEq ▸ hx)
          exact Set.disjoint_left.mp (inst.rep.isTree.disjoint_sector_of_isChild_ne
            ((inst.mem_childrenList_iff v c).mp hc_mem)
            ((inst.mem_childrenList_iff v x).mp (hcs_sub x hx)) hne) hcw hxw
        simp only [List.foldl_cons]
        refine ⟨h2.1, ?_, ?_⟩
        · rintro w ⟨x, hx, hxw⟩
          rcases List.mem_cons.mp hx with rfl | hxcs
          · rw [(eulerRec_foldl_pres inst cs w (fun y hy ↦ hdisj y hy w hxw) _).2.2,
              (eulerRec_foldl_pres inst cs w (fun y hy ↦ hdisj y hy w hxw) _).2.2]
            exact h1.2.1 w hxw
          · exact h2.2.1 w ⟨x, hxcs, hxw⟩
        · rintro w ⟨x, hx, hxw⟩ hwT
          rcases List.mem_cons.mp hx with rfl | hxcs
          · have pa := eulerRec_foldl_pres inst cs w (fun y hy ↦ hdisj y hy w hxw)
              (inst.eulerRec x a1)
            have pb := eulerRec_foldl_pres inst cs w (fun y hy ↦ hdisj y hy w hxw)
              (inst.eulerRec x b1)
            rw [pa.1, pa.2.1, pb.1, pb.2.1]
            exact h1.2.2 w hxw hwT
          · exact h2.2.2 w ⟨x, hxcs, hxw⟩ hwT
    have hpres_v : ∀ (init : EulerState inst.m),
        let f := (inst.childrenList v).foldl (fun acc c ↦ inst.eulerRec c acc) init
        f.tin v = init.tin v ∧ f.tout v = init.tout v ∧ f.qPos v = init.qPos v :=
      eulerRec_foldl_pres inst (inst.childrenList v) v (not_anc_of_mem_childrenList inst v)
    dsimp only
    rw [inst.eulerRec_eq, inst.eulerRec_eq]
    dsimp only
    set t1a := if inst.isTopBool v then a.timer + 1 else a.timer
    set t1b := if inst.isTopBool v then b.timer + 1 else b.timer
    have ht1_eq : t1a = t1b := by dsimp only [t1a, t1b]; rw [htm]
    set sa1 : EulerState inst.m :=
      ⟨t1a, if inst.isTopBool v then Function.update a.tin v a.timer else a.tin,
        a.tout, Function.update a.qPos v t1a⟩
    set sb1 : EulerState inst.m :=
      ⟨t1b, if inst.isTopBool v then Function.update b.tin v b.timer else b.tin,
        b.tout, Function.update b.qPos v t1b⟩
    have hf := hfold (inst.childrenList v) (inst.childrenList_nodup v) (fun _ h ↦ h) sa1 sb1 ht1_eq
    have hdesc : ∀ w, inst.rep.isTree.IsAncestor inst.root v w → w ≠ v →
        ∃ c ∈ inst.childrenList v, inst.rep.isTree.IsAncestor inst.root c w := fun w hvw hne ↦ by
      obtain ⟨c, ⟨hvc, hcw⟩, _⟩ :=
        (inst.rep.isTree.mem_sector_ne_iff_existsUnique_child (o := inst.root) (u := v)
          (v := w)).mp ⟨hvw, hne⟩
      exact ⟨c, (inst.mem_childrenList_iff v c).mpr hvc, hcw⟩
    by_cases hTv : inst.isTopBool v = true
    · simp only [hTv, ↓reduceIte]
      refine ⟨congrArg (· + 1) hf.1, fun w hvw ↦ ?_, fun w hvw hwT ↦ ?_⟩
      · by_cases hwv : w = v
        · subst hwv; rw [(hpres_v sa1).2.2, (hpres_v sb1).2.2]; simp [sa1, sb1, ht1_eq]
        · exact hf.2.1 w (hdesc w hvw hwv)
      · by_cases hwv : w = v
        · subst hwv
          rw [(hpres_v sa1).1, (hpres_v sb1).1, Function.update_self, Function.update_self]
          exact ⟨by simp [sa1, sb1, hTv, htm], hf.1⟩
        · rw [Function.update_of_ne hwv, Function.update_of_ne hwv]
          exact hf.2.2 w (hdesc w hvw hwv) hwT
    · have hTvf : inst.isTopBool v = false := by cases h : inst.isTopBool v <;> simp_all
      simp only [hTvf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hf.1, fun w hvw ↦ ?_, fun w hvw hwT ↦ ?_⟩
      · by_cases hwv : w = v
        · subst hwv; rw [(hpres_v sa1).2.2, (hpres_v sb1).2.2]
          simp [sa1, sb1, ht1_eq]
        · exact hf.2.1 w (hdesc w hvw hwv)
      · have hwv : w ≠ v := fun h ↦ by subst h; simp [hTvf] at hwT
        exact hf.2.2 w (hdesc w hvw hwv) hwT
  obtain ⟨he_tm, he_q, he_tt⟩ := heuler_indep inst.root initS init0 rfl
  dsimp only [dfsProg]
  rw [clientResult_bind, clientResult_bind, clientResult_pure,
    clientState_bind, clientState_bind, clientState_pure]
  change (Prod.snd ((Memory.spec 0).clientResult s1
      (iterate dfsStep ((base, inst.m), inst.n) (2 * inst.m - 1) r1))) = _ ∧ _
  dsimp only [r1, base, st1, t1] at *
  rw [hr1_eq, hres_s]
  have hfin_tm : (inst.eulerRec inst.root initS).timer = 2 * inst.markedCount inst.root := by
    simpa [initS] using (inst.eulerRec_spec inst.root initS).1
  refine ⟨by rw [inst.toCompressedEulerTour_K]; exact hfin_tm,
    hfr_s.trans hs1_fr, fun a ha ↦ (hout_s a ha).trans (hs1_out a ha), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    by_cases hur : u = inst.root
    · subst hur
      rw [hdep_out inst.root (fun c hc hcr ↦ by
        have hrc := (inst.mem_childrenList_iff inst.root c).mp hc
        have hd := (inst.rep.isTree.isChild_iff_adj_and_dist_eq.mp hrc).2
        have hEq := inst.rep.isTree.isAncestor_antisymm hrc.isAncestor hcr
        rw [← hEq] at hd; simp at hd), hs1_dep, SimpleGraph.dist_self]
    · obtain ⟨c, ⟨hrc, hcu⟩, _⟩ :=
        (inst.rep.isTree.mem_sector_ne_iff_existsUnique_child (o := inst.root) (u := inst.root)
          (v := u)).mp ⟨inst.rep.isTree.isAncestor_root _ _, hur⟩
      exact hdep_in u ⟨c, (inst.mem_childrenList_iff inst.root c).mpr hrc, hcu⟩
  · intro u huT
    exact (httq_s u).1.trans (he_tt u (inst.rep.isTree.isAncestor_root _ _) huT).1
  · intro u huT
    exact (httq_s u).2.1.trans (he_tt u (inst.rep.isTree.isAncestor_root _ _) huT).2
  · intro u
    exact (httq_s u).2.2.trans (he_q u (inst.rep.isTree.isAncestor_root _ _))
  · intro u huT
    have htin_u : (inst.eulerRec inst.root initS).tin u = inst.toCompressedEulerTour.tin u :=
      (he_tt u (inst.rep.isTree.isAncestor_root _ _) huT).1
    rw [← htin_u]
    by_cases hur : u = inst.root
    · subst hur
      have htin_r : (inst.eulerRec inst.root initS).tin inst.root = 0 := by
        have h := congrArg EulerState.tin hst_root_eq
        rw [ite_eq_left huT] at h
        rw [← h]
        dsimp only [st2]
        rw [List.drop_zero, (eulerRec_foldl_pres inst (inst.childrenList inst.root) inst.root
          (not_anc_of_mem_childrenList inst inst.root) st1).1]
        simp [st1, tin1, huT]
      rw [htin_r, hinv_lt 0 (by rw [ite_eq_left huT]; omega), hs1_inv0 huT]
    · obtain ⟨c, ⟨hrc, hcu⟩, _⟩ :=
        (inst.rep.isTree.mem_sector_ne_iff_existsUnique_child (o := inst.root) (u := inst.root)
          (v := u)).mp ⟨inst.rep.isTree.isAncestor_root _ _, hur⟩
      exact hinv_in u ⟨c, (inst.mem_childrenList_iff inst.root c).mpr hrc, hcu⟩ huT
  · intro w hfit
    exact hsafe_s w hfit
  · intro w hwf hfr
    have hv1 := hv_init w hwf hfr
    have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf hv1
    have hfr1 : rdvWorkspace inst.m inst.n inst.L ≤ s1.frontier := by rw [hs1_fr]; exact hfr
    refine validHistory_bind_step hv1 (validHistory_bind_step ?_ (validHistory_pure _ _ _))
    have hr1_d : (Memory.spec 0).clientResult s (dfsInitRoot d) =
        (1, if inst.isTopBool inst.root = true then 1 else 0) := hr1_eq
    change (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1
      (iterate dfsStep ((scratchBase inst.m inst.n inst.L, inst.m), inst.n) (2 * inst.m - 1)
        ((Memory.spec 0).clientResult s (dfsInitRoot d))))
    rw [hr1_d]; exact hvalid_s w hwf1 hfr1

theorem dfsProg_spec (inst : BoundedLeafInstance) {s : Memory.State}
    (hL : InputLoaded inst s)
    (hisTop : ∀ u : Fin inst.m,
      s.mem (isTopBase (scratchBase inst.m inst.n inst.L) + u.1) =
        if inst.isTopBool u then 1 else 0) :
    let base := scratchBase inst.m inst.n inst.L
    let d := ((base, inst.m), (inst.root.1, inst.n))
    let E := inst.toCompressedEulerTour
    let res := (Memory.spec 0).clientResult s (dfsProg d)
    let s' := (Memory.spec 0).clientState s (dfsProg d)
    res = 2 * E.K ∧
    s'.frontier = s.frontier ∧
    (∀ a, DfsOutside base inst.m inst.n a → s'.mem a = s.mem a) ∧
    (∀ u : Fin inst.m, s'.mem (depthBase base inst.m + u.1) = inst.T.dist inst.root u) ∧
    (∀ u : Fin inst.m, inst.isTopBool u = true → s'.mem (tinBase base inst.m + u.1) = E.tin u) ∧
    (∀ u : Fin inst.m, inst.isTopBool u = true → s'.mem (toutBase base inst.m + u.1) = E.tout u) ∧
    (∀ u : Fin inst.m, s'.mem (qPosBase base inst.m + u.1) = E.qPos u) ∧
    (∀ u : Fin inst.m, inst.isTopBool u = true →
      s'.mem (invTinBase base inst.m inst.n + E.tin u) = u.1) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩ := dfsProg_run inst hL hisTop
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem dfsProg_realizes :
    Realizes .exact dfsProg (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        ∃ inst : BoundedLeafInstance,
          d = ((scratchBase inst.m inst.n inst.L, inst.m), (inst.root.1, inst.n)) ∧
          Fits w (invTinBase (scratchBase inst.m inst.n inst.L) inst.m inst.n + 2 * inst.n) ∧
          InputLoaded inst s ∧
          ∀ u : Fin inst.m,
            s.mem (isTopBase (scratchBase inst.m inst.n inst.L) + u.1) =
              if inst.isTopBool u then 1 else 0)
      (fun _ _ ↦ 0) := by
  unfold dfsProg
  realize [dfsInitRoot_realizes, dfsStep_realizes]
  · obtain ⟨inst, rfl, _, _, _⟩ := h; exact inst.hm
  · obtain ⟨inst, rfl, _, _, _⟩ := h; exact inst.root.2
  · obtain ⟨inst, rfl, _, _, _⟩ := h; dsimp only; rw [scratchBase_eq]; omega
  · obtain ⟨inst, rfl, hfit, _, _⟩ := h; exact hfit
  · obtain ⟨inst, rfl, _, _, _⟩ := h; dsimp only; have := inst.hm; omega
  · obtain ⟨inst, rfl, hfit, _, _⟩ := h
    exact hfit.of_le (by dsimp only; rw [invTinBase_eq]; omega)
  · obtain ⟨inst, rfl, hfit, _, _⟩ := h
    exact hfit.of_le (by rw [invTinBase_eq, scratchBase_eq]; omega)
  · obtain ⟨inst, rfl, hfit, hL, hisTop⟩ := h
    refine iterationSafe_repack dfsStep _
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦ ((p.1.1.1, p.1.1.2), p.1.2.2)) ?_
    exact (dfsProg_run inst hL hisTop).2.2.2.2.2.2.2.2.1 w hfit

theorem validHistory_dfsProg {w : ℕ} (inst : BoundedLeafInstance) {s : Memory.State}
    (hs : Memory.WellFormed w s ∧ rdvWorkspace inst.m inst.n inst.L ≤ s.frontier)
    (hL : InputLoaded inst s)
    (hisTop : ∀ u : Fin inst.m,
      s.mem (isTopBase (scratchBase inst.m inst.n inst.L) + u.1) =
        if inst.isTopBool u then 1 else 0) :
    let base := scratchBase inst.m inst.n inst.L
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (dfsProg ((base, inst.m), (inst.root.1, inst.n)))) :=
  (dfsProg_run inst hL hisTop).2.2.2.2.2.2.2.2.2 w hs.1 hs.2

theorem memoryCost_dfsProg_le (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (dfsProg d) s ≤ 30 * d.1.2 + 8 := by
  rcases d with ⟨⟨base, m⟩, ⟨root, n⟩⟩
  unfold dfsProg; dsimp only
  have hinit : memoryCost (dfsInitRoot ((base, m), (root, n))) s ≤ 8 := by
    unfold dfsInitRoot; dsimp only
    exact le_trans (memoryCost_write_bind_le fun _ _ ↦ memoryCost_read_bind_le fun _ _ ↦
      memoryCost_read_bind_le fun _ _ ↦ memoryCost_write_bind_le fun _ _ ↦
      memoryCost_write_bind_le fun _ _ ↦ memoryCost_ite_le (k := 3)
        (le_trans (memoryCost_write_bind_le fun _ t ↦ (memoryCost_pure _ t).le) (by omega))
        (le_trans (memoryCost_write_bind_le fun _ _ ↦ memoryCost_write_bind_le fun _ _ ↦
          memoryCost_write_bind_le fun _ t ↦ (memoryCost_pure _ t).le) (by omega))) (by omega)
  have hstep : ∀ x t, memoryCost (dfsStep (((base, m), n), x)) t ≤ 15 := fun x t ↦ by
    unfold dfsStep; dsimp only
    exact le_trans (memoryCost_read_bind_le fun _ t1 ↦ memoryCost_ite_le (k := 14)
      (le_trans (memoryCost_pure _ t1).le (by omega))
      (le_trans (memoryCost_read_bind_le fun _ _ ↦ memoryCost_read_bind_le fun _ _ ↦
        memoryCost_read_bind_le fun _ _ ↦ memoryCost_ite_le (k := 11)
          (le_trans (memoryCost_write_bind_le fun _ _ ↦ memoryCost_read_bind_le fun _ _ ↦
            memoryCost_read_bind_le fun _ _ ↦ memoryCost_write_bind_le fun _ _ ↦
            memoryCost_read_bind_le fun _ _ ↦ memoryCost_ite_le (k := 6)
              (le_trans (memoryCost_write_bind_le fun _ _ ↦ memoryCost_read_bind_le fun _ _ ↦
                memoryCost_write_bind_le fun _ _ ↦ memoryCost_write_bind_le fun _ u ↦
                (memoryCost_pure _ u).le) (by omega))
              (le_trans (memoryCost_write_bind_le fun _ _ ↦ memoryCost_write_bind_le fun _ _ ↦
                memoryCost_write_bind_le fun _ _ ↦ memoryCost_read_bind_le fun _ _ ↦
                memoryCost_write_bind_le fun _ _ ↦ memoryCost_write_bind_le fun _ u ↦
                (memoryCost_pure _ u).le) (by omega))) (by omega))
          (le_trans (memoryCost_read_bind_le fun _ u ↦ memoryCost_ite_le (k := 1)
            (le_trans (memoryCost_pure _ u).le (by omega))
            (le_trans (memoryCost_write_bind_le fun _ v ↦ (memoryCost_pure _ v).le) (by omega)))
            (by omega))) (by omega))) (by omega)
  exact le_trans (memoryCost_bind_le hinit fun x t ↦
    memoryCost_bind_le (memoryCost_iterate_le_of dfsStep 15 ((base, m), n) hstep (2 * m - 1) x t)
      fun _ u ↦ (memoryCost_pure _ u).le) (by omega)

end Papers.arxiv_2406_03632

end
