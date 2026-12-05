module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kåre von Geijer, Philippas Tsigas, "How to
   Relax Instantly: Elastic Relaxation of Concurrent Data Structures", arXiv:2403.13644,
   https://arxiv.org/abs/2403.13644. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13644.Static2DStack

/-!
# Static 2D Stack: Linearizability, Bounded Window Shifts, and Non-Vacuity Witnesses

This module connects `Papers.arxiv_2403_13644.Static2DStack` to the canonical linearizability
framework `Cslib.Distributed.ConcurrentObjects.IsLinearizable` (`CslibFrontier`), proves the
lock-freedom bounded-shift lemma (`main.tex:292`), and provides concrete non-degenerate reachable
witnesses separating both disjuncts of Lemma `\label{lemma:substack-onesided-bound}`
(`main.tex:340–342`).

## Main definitions

- `stackActionEvents`, `stackTraceHistory`: extraction of the linearized sequential client history
  from any process-annotated trace of `static2DStackLTS`.
- `Static2DStackAction.isSubStackOp`, `Static2DStackAction.isShift`: classifiers for sub-stack
  progress operations and window shifts.

## Main results

- `static2DStack_trace_legal_tight`, `static2DStack_trace_legal`: every execution trace from
  `init` yields a sequential history legal under `kOutOfOrderStackSpec` for both the tight bound
  (`main.tex:363`) and the stated Theorem `\label{thm:original_six}` bound (`main.tex:352`).
- `static2DStack_trace_linearizable_tight`, `static2DStack_trace_linearizable`: full
  `Cslib.Distributed.ConcurrentObjects.IsLinearizable` theorems for the static 2D stack.
- `static2DStack_shifts_without_op_le`: for `0 < width` and `0 < shift < depth`, at most `3`
  window shifts can occur without sub-stack `push`/`pop` progress (`main.tex:292`).
- `exists_reachable_strict_low_slack`, `exists_reachable_strict_high_slack`: concrete reachable
  witnesses strictly separating both disjuncts of Lemma `\label{lemma:substack-onesided-bound}`.
-/

public section

namespace Papers.arxiv_2403_13644

open Cslib Cslib.Distributed.ConcurrentObjects

universe u

/-! ### Linearizability to `kOutOfOrderStackSpec` (`CslibFrontier`) -/

/-- Translate a single process-annotated transition of `static2DStackLTS` into zero or two
concurrent history events on object `obj`. Internal concurrency steps (`observeFull`,
`observeEmpty`, `shiftUp`, `shiftDown`) emit no client events. -/
def stackActionEvents {P Obj : Type*} {α : Type u} {width : ℕ}
    (obj : Obj) (p : P) :
    Static2DStackAction α width →
      History P (fun _ : Obj ↦ StackOp α) (fun _ : Obj ↦ StackResp α)
  | .push _ v => [.inv p obj (.push v), .resp p obj .ok]
  | .pop _ v => [.inv p obj .pop, .resp p obj (.val v)]
  | .popEmpty => [.inv p obj .pop, .resp p obj .empty]
  | .observeFull _ => []
  | .observeEmpty _ => []
  | .shiftUp => []
  | .shiftDown => []

/-- Linearized sequential history extracted from a process-annotated execution trace of
`static2DStackLTS`. -/
def stackTraceHistory {P Obj : Type*} {α : Type u} {width : ℕ}
    (obj : Obj) (trace : List (P × Static2DStackAction α width)) :
    History P (fun _ : Obj ↦ StackOp α) (fun _ : Obj ↦ StackResp α) :=
  trace.flatMap fun pa ↦ stackActionEvents obj pa.1 pa.2

private theorem stackFilter_eq_nil {β : Type*} (p : β → Bool) :
    ∀ (l : List β), (∀ x ∈ l, p x = false) → l.filter p = []
  | [], _ => rfl
  | a :: rest, h => by
    have ha : p a = false := h a List.mem_cons_self
    have hrest := stackFilter_eq_nil p rest fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    simp [ha, hrest]

private theorem map_eraseIdx_s {α β : Type*} (f : α → β) :
    ∀ (L : List α) (i : ℕ), (L.eraseIdx i).map f = (L.map f).eraseIdx i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: tl, i + 1 => by simp [List.eraseIdx_cons_succ, map_eraseIdx_s f tl i]

private structure MatchesGlobalStack {α : Type u} {width : ℕ}
    (s : Static2DStackState α width) (L : List (TaggedStackItem α)) : Prop where
  sorted : L.Pairwise (fun a b ↦ b.pushTime < a.pushTime)
  mem_iff : ∀ e, e ∈ L ↔ ∃ j, e ∈ s.subStacks j

private theorem count_filter_eq_sum_subStacks {α : Type u} {width : ℕ}
    {s : Static2DStackState α width} {L : List (TaggedStackItem α)}
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ →
      ∀ e₁ ∈ s.subStacks j₁, ∀ e₂ ∈ s.subStacks j₂, e₁.pushTime ≠ e₂.pushTime)
    (hsubSort : ∀ j, (s.subStacks j).Pairwise (fun a b ↦ b.pushTime < a.pushTime))
    (hm : MatchesGlobalStack s L) (p : TaggedStackItem α → Bool) :
    (L.filter p).length =
      ((List.finRange width).map (fun j ↦ ((s.subStacks j).filter p).length)).sum := by
  have hnodup_L : L.Nodup :=
    hm.sorted.imp fun hne ↦ by intro heq; subst heq; exact Nat.lt_irrefl _ hne
  have hnodup_sub : ∀ j, (s.subStacks j).Nodup := fun j ↦
    (hsubSort j).imp fun hne ↦ by intro heq; subst heq; exact Nat.lt_irrefl _ hne
  let F := (List.finRange width).flatMap (fun j ↦ s.subStacks j)
  have hnodup_F : F.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ ↦ hnodup_sub j, ?_⟩
    exact (List.nodup_finRange width).imp_of_mem fun {j₁ j₂} _ _ hne e he₁ he₂ ↦
      hdisj j₁ j₂ hne e he₁ e he₂ rfl
  have hmem_F : ∀ e, e ∈ F ↔ e ∈ L := by
    intro e
    simp only [F, List.mem_flatMap, List.mem_finRange, true_and]
    exact (hm.mem_iff e).symm
  have hlen_filter : (L.filter p).length = (F.filter p).length := by
    have hnd1 : (L.filter p).Nodup := hnodup_L.filter p
    have hnd2 : (F.filter p).Nodup := hnodup_F.filter p
    have hsub1 : L.filter p ⊆ F.filter p := fun e he ↦ by
      rw [List.mem_filter] at he ⊢
      exact ⟨(hmem_F e).mpr he.1, he.2⟩
    have hsub2 : F.filter p ⊆ L.filter p := fun e he ↦ by
      rw [List.mem_filter] at he ⊢
      exact ⟨(hmem_F e).mp he.1, he.2⟩
    exact Nat.le_antisymm
      (List.Nodup.length_le_of_subset hnd1 hsub1)
      (List.Nodup.length_le_of_subset hnd2 hsub2)
  rw [hlen_filter]
  have hflat : ∀ (js : List (Fin width)),
      ((js.flatMap (fun j ↦ s.subStacks j)).filter p).length =
        (js.map (fun j ↦ ((s.subStacks j).filter p).length)).sum := by
    intro js
    induction js with
    | nil => rfl
    | cons j rest ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append,
        List.map_cons, List.sum_cons, ih]
  exact hflat (List.finRange width)

private theorem idx_eq_filter_length_of_sorted {α : Type u}
    (L : List (TaggedStackItem α)) (hsort : L.Pairwise (fun a b ↦ b.pushTime < a.pushTime))
    (i : ℕ) (hi : i < L.length) :
    i = (L.filter (fun y ↦ decide (L[i].pushTime < y.pushTime))).length := by
  induction L generalizing i with
  | nil => cases hi
  | cons a rest ih =>
    rw [List.pairwise_cons] at hsort
    cases i with
    | zero =>
      have hnil :
          (a :: rest).filter (fun y ↦ decide (a.pushTime < y.pushTime)) = [] := by
        apply stackFilter_eq_nil
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · simp
        · have hlt := hsort.1 y hy'
          simp only [decide_eq_false_iff_not]; omega
      simp [hnil]
    | succ i' =>
      have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
      have hgt : rest[i'].pushTime < a.pushTime := hsort.1 rest[i'] (List.getElem_mem hi')
      have hrec := ih hsort.2 i' hi'
      simp only [List.getElem_cons_succ, List.filter_cons, decide_eq_true hgt, ↓reduceIte,
        List.length_cons]
      omega

private theorem mem_eraseIdx_iff_of_nodup {β : Type*} {L : List β} (hnd : L.Nodup)
    {i : ℕ} (hi : i < L.length) (x : β) :
    x ∈ L.eraseIdx i ↔ x ∈ L ∧ x ≠ L[i] := by
  induction L generalizing i with
  | nil => cases hi
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      simp only [List.eraseIdx_zero, List.tail_cons, List.mem_cons, List.getElem_cons_zero]
      constructor
      · intro hx
        exact ⟨Or.inr hx, fun h ↦ hnd.1 (h ▸ hx)⟩
      · rintro ⟨rfl | hx, hne⟩
        · exact absurd rfl hne
        · exact hx
    | succ i' =>
      have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.eraseIdx_cons_succ, List.mem_cons, List.getElem_cons_succ, ih hnd.2 hi']
      constructor
      · rintro (rfl | ⟨hx, hne⟩)
        · exact ⟨Or.inl rfl, fun h ↦ hnd.1 (h ▸ List.getElem_mem hi')⟩
        · exact ⟨Or.inr hx, hne⟩
      · rintro ⟨rfl | hx, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hne⟩

private theorem evalRel_stackTrace_aux {P Obj : Type*} {α : Type u} {width depth shift : ℕ}
    (hdepth : 0 < depth) (hshift : 0 < shift) (obj : Obj) :
    ∀ (trace : List (P × Static2DStackAction α width))
      {s s' : Static2DStackState α width} {L : List (TaggedStackItem α)},
      Static2DStackInv depth shift s →
      MatchesGlobalStack s L →
      (static2DStackLTS α width depth shift).MTr s (trace.map Prod.snd) s' →
      evalRel obj (KOutOfOrderStackStep (static2DStackTightBound width depth shift))
        (L.map TaggedStackItem.val) (stackTraceHistory obj trace) := by
  intro trace
  induction trace with
  | nil =>
    intro s s' L _ _ _
    simp [stackTraceHistory]
  | cons pa rest ih =>
    intro s s' L hinv hmatch hmtr
    rcases pa with ⟨p, act⟩
    simp only [List.map_cons] at hmtr
    cases hmtr with
    | stepL htr hmtr' =>
      have hinv' := static2DStackInv_step htr hinv
      rw [static2DStackLTS_tr_iff] at htr
      have hhist : stackTraceHistory obj ((p, act) :: rest) =
          stackActionEvents obj p act ++ stackTraceHistory obj rest := rfl
      rw [hhist]
      cases htr with
      | push j v hvalid =>
        let e : TaggedStackItem α := ⟨v, s.clock⟩
        let L' : List (TaggedStackItem α) := e :: L
        have hmatch' : MatchesGlobalStack
            { s with
              subStacks := Function.update s.subStacks j (e :: s.subStacks j)
              clock := s.clock + 1 } L' := by
          refine ⟨?_, ?_⟩
          · rw [List.pairwise_cons]
            refine ⟨fun y hy ↦ ?_, hmatch.sorted⟩
            obtain ⟨k, hk⟩ := (hmatch.mem_iff y).mp hy
            exact hinv.clock_lt k y hk
          · intro y
            simp only [L', List.mem_cons, hmatch.mem_iff]
            constructor
            · rintro (rfl | ⟨k, hk⟩)
              · exact ⟨j, by simp⟩
              · by_cases hkj : k = j
                · subst hkj; exact ⟨k, by simp [hk]⟩
                · exact ⟨k, by simp [Function.update_of_ne hkj, hk]⟩
            · rintro ⟨k, hk⟩
              by_cases hkj : k = j
              · subst hkj
                simp only [Function.update_self, List.mem_cons] at hk
                rcases hk with rfl | hk'
                · exact Or.inl rfl
                · exact Or.inr ⟨k, hk'⟩
              · simp only [Function.update_of_ne hkj] at hk
                exact Or.inr ⟨k, hk⟩
        have hrec := ih hinv' hmatch' hmtr'
        exact evalRel_cons_cons (.push (L.map TaggedStackItem.val) v) hrec
      | pop j e restJ htop hvalid =>
        have he_mem : e ∈ L := (hmatch.mem_iff e).mpr ⟨j, htop ▸ List.mem_cons_self⟩
        obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem he_mem
        have hi_eq :
            i = (L.filter (fun y ↦ decide (e.pushTime < y.pushTime))).length := by
          rw [← hLi]
          exact idx_eq_filter_length_of_sorted L hmatch.sorted i hi
        have hi_rank : i = s.rankError e.pushTime := by
          rw [hi_eq, Static2DStackState.rankError_eq]
          exact count_filter_eq_sum_subStacks hinv.disjoint_times hinv.sorted hmatch
            (fun y ↦ decide (e.pushTime < y.pushTime))
        have hi_bound : i ≤ static2DStackTightBound width depth shift := by
          rw [hi_rank]
          exact rankError_le_tight_of_inv hdepth hshift hinv htop hvalid
        have hndL : L.Nodup :=
          hmatch.sorted.imp fun hne ↦ by intro h; subst h; exact Nat.lt_irrefl _ hne
        have hmatch' : MatchesGlobalStack
            { s with subStacks := Function.update s.subStacks j restJ } (L.eraseIdx i) := by
          refine ⟨hmatch.sorted.sublist (List.eraseIdx_sublist L i), ?_⟩
          intro y
          rw [mem_eraseIdx_iff_of_nodup hndL hi, hLi, hmatch.mem_iff]
          constructor
          · rintro ⟨⟨k, hk⟩, hne⟩
            by_cases hkj : k = j
            · subst hkj
              rw [htop, List.mem_cons] at hk
              rcases hk with rfl | hk'
              · exact absurd rfl hne
              · exact ⟨k, by simp [hk']⟩
            · exact ⟨k, by simp [Function.update_of_ne hkj, hk]⟩
          · rintro ⟨k, hk⟩
            by_cases hkj : k = j
            · subst hkj
              simp only [Function.update_self] at hk
              have hsort_j := hinv.sorted k
              rw [htop, List.pairwise_cons] at hsort_j
              have hlt := hsort_j.1 y hk
              exact ⟨⟨k, htop ▸ List.mem_cons_of_mem e hk⟩,
                fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt⟩
            · simp only [Function.update_of_ne hkj] at hk
              have hne_time := hinv.disjoint_times k j hkj y hk e (htop ▸ List.mem_cons_self)
              exact ⟨⟨k, hk⟩, fun h ↦ hne_time (congrArg TaggedStackItem.pushTime h)⟩
        have hrec := ih hinv' hmatch' hmtr'
        have hmap_erase :
            (L.eraseIdx i).map TaggedStackItem.val = (L.map TaggedStackItem.val).eraseIdx i :=
          map_eraseIdx_s TaggedStackItem.val L i
        have hi_map : i < (L.map TaggedStackItem.val).length := by simpa using hi
        have hval : (L.map TaggedStackItem.val)[i] = e.val := by
          simp [hLi]
        rw [hmap_erase] at hrec
        have hstep :
            KOutOfOrderStackStep (static2DStackTightBound width depth shift)
              (L.map TaggedStackItem.val) .pop (.val e.val)
              ((L.map TaggedStackItem.val).eraseIdx i) := by
          rw [← hval]
          exact .popVal (L.map TaggedStackItem.val) i hi_map hi_bound
        exact evalRel_cons_cons hstep hrec
      | popEmpty hempty =>
        have hLnil : L = [] := by
          cases L with
          | nil => rfl
          | cons a _ =>
            obtain ⟨k, hk⟩ := (hmatch.mem_iff a).mp List.mem_cons_self
            rw [hempty k] at hk
            cases hk
        subst hLnil
        have hrec := ih hinv' hmatch hmtr'
        exact evalRel_cons_cons .popEmpty hrec
      | observeFull _ _ =>
        simpa [stackActionEvents] using ih hinv' ⟨hmatch.sorted, hmatch.mem_iff⟩ hmtr'
      | observeEmpty _ _ =>
        simpa [stackActionEvents] using ih hinv' ⟨hmatch.sorted, hmatch.mem_iff⟩ hmtr'
      | shiftUp _ =>
        simpa [stackActionEvents] using ih hinv' ⟨hmatch.sorted, hmatch.mem_iff⟩ hmtr'
      | shiftDown _ _ =>
        simpa [stackActionEvents] using ih hinv' ⟨hmatch.sorted, hmatch.mem_iff⟩ hmtr'

private theorem stackTraceHistory_isSequential_and_even {P Obj : Type*} {α : Type u} {width : ℕ}
    (obj : Obj) (trace : List (P × Static2DStackAction α width)) :
    History.IsSequential (stackTraceHistory obj trace) ∧
      (stackTraceHistory obj trace).length % 2 = 0 ∧
      ∀ e ∈ stackTraceHistory obj trace, e.obj = obj := by
  induction trace with
  | nil =>
    exact ⟨trivial, rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons pa rest ih =>
    rcases pa with ⟨p, act⟩
    obtain ⟨hseq, heven, hobj⟩ := ih
    have hcons : stackTraceHistory obj ((p, act) :: rest) =
        stackActionEvents obj p act ++ stackTraceHistory obj rest := rfl
    rw [hcons]
    cases act with
    | push _ v | pop _ v | popEmpty =>
      dsimp only [stackActionEvents]
      refine ⟨⟨rfl, rfl, hseq⟩,
        (by simp only [List.cons_append, List.nil_append, List.length_cons]; omega), ?_⟩
      intro e he
      simp only [List.cons_append, List.nil_append, List.mem_cons] at he
      rcases he with rfl | rfl | he'
      · rfl
      · rfl
      · exact hobj e he'
    | observeFull _ | observeEmpty _ | shiftUp | shiftDown =>
      dsimp only [stackActionEvents]
      rw [List.nil_append]
      exact ⟨hseq, heven, hobj⟩

/-- **Trace legality (tight bound, `main.tex:363`)**: every execution trace of `static2DStackLTS`
from `init` generates a sequential history allowed by `kOutOfOrderStackSpec` with
`k = static2DStackTightBound width depth shift`. -/
theorem static2DStack_trace_legal_tight {P Obj : Type*} {α : Type u} {width depth shift : ℕ}
    (hdepth : 0 < depth) (hshift : 0 < shift) (obj : Obj)
    (trace : List (P × Static2DStackAction α width)) {s' : Static2DStackState α width}
    (hmtr : (static2DStackLTS α width depth shift).MTr
      (Static2DStackState.init width depth) (trace.map Prod.snd) s') :
    stackTraceHistory obj trace ∈
      (kOutOfOrderStackSpec P obj (static2DStackTightBound width depth shift)).allowed := by
  rw [mem_kOutOfOrderStackSpec_allowed]
  have hm0 : MatchesGlobalStack (Static2DStackState.init (α := α) width depth) [] :=
    ⟨List.Pairwise.nil, fun e ↦
      ⟨fun h ↦ False.elim (List.not_mem_nil h),
       fun ⟨j, hj⟩ ↦ by
         rw [Static2DStackState.init_subStacks] at hj
         exact False.elim (List.not_mem_nil hj)⟩⟩
  exact evalRel_stackTrace_aux hdepth hshift obj trace
    (static2DStackInv_init width depth shift) hm0 hmtr

/-- **Trace legality (Theorem `\label{thm:original_six}`, `main.tex:348–354`)**: every execution
trace of `static2DStackLTS` from `init` generates a sequential history allowed by
`kOutOfOrderStackSpec` with `k = static2DStackStatedBound width depth shift`. -/
theorem static2DStack_trace_legal {P Obj : Type*} {α : Type u} {width depth shift : ℕ}
    (hdepth : 0 < depth) (hshift : 0 < shift) (obj : Obj)
    (trace : List (P × Static2DStackAction α width)) {s' : Static2DStackState α width}
    (hmtr : (static2DStackLTS α width depth shift).MTr
      (Static2DStackState.init width depth) (trace.map Prod.snd) s') :
    stackTraceHistory obj trace ∈
      (kOutOfOrderStackSpec P obj (static2DStackStatedBound width depth shift)).allowed :=
  kOutOfOrderStackSpec_mono obj (static2DStackTightBound_le_stated width depth shift)
    (static2DStack_trace_legal_tight hdepth hshift obj trace hmtr)

private theorem history_isLegal_singleObj {P Obj : Type*} {Op Resp : Obj → Type*}
    [DecidableEq Obj] (spec : ∀ x, SeqSpec P Op Resp x) {obj : Obj}
    {H : History P Op Resp} (hobj : ∀ e ∈ H, e.obj = obj) (hmem : H ∈ (spec obj).allowed) :
    History.IsLegal spec H := by
  intro y
  by_cases hy : y = obj
  · subst hy
    have heq : History.objSubhistory H y = H := by
      unfold History.objSubhistory
      rw [List.filter_eq_self]
      intro e he
      exact decide_eq_true (hobj e he)
    rw [heq]
    exact hmem
  · have hnil : History.objSubhistory H y = [] := by
      unfold History.objSubhistory
      apply stackFilter_eq_nil
      intro e he
      simp only [decide_eq_false_iff_not]
      rw [hobj e he]
      exact Ne.symm hy
    rw [hnil]
    exact (spec y).nil_mem

/-- **Linearizability of the Static 2D Stack (tight bound, `main.tex:363`)** under
`Cslib.Distributed.ConcurrentObjects.IsLinearizable`. -/
theorem static2DStack_trace_linearizable_tight {P Obj : Type*} {α : Type u}
    [DecidableEq P] [DecidableEq Obj] {width depth shift : ℕ}
    (hdepth : 0 < depth) (hshift : 0 < shift) (obj : Obj)
    (trace : List (P × Static2DStackAction α width)) {s' : Static2DStackState α width}
    (hmtr : (static2DStackLTS α width depth shift).MTr
      (Static2DStackState.init width depth) (trace.map Prod.snd) s') :
    IsLinearizable (fun x ↦ kOutOfOrderStackSpec P x (static2DStackTightBound width depth shift))
      (stackTraceHistory obj trace) := by
  obtain ⟨hseq, heven, hobj⟩ := stackTraceHistory_isSequential_and_even obj trace
  have hleg := history_isLegal_singleObj
    (fun x ↦ kOutOfOrderStackSpec P x (static2DStackTightBound width depth shift))
    hobj (static2DStack_trace_legal_tight hdepth hshift obj trace hmtr)
  exact isLinearizable_of_complete_sequential_legal hseq heven hleg

/-- **Linearizability of the Static 2D Stack (Theorem `\label{thm:original_six}`,
`main.tex:348–354`)** under `Cslib.Distributed.ConcurrentObjects.IsLinearizable`. -/
theorem static2DStack_trace_linearizable {P Obj : Type*} {α : Type u}
    [DecidableEq P] [DecidableEq Obj] {width depth shift : ℕ}
    (hdepth : 0 < depth) (hshift : 0 < shift) (obj : Obj)
    (trace : List (P × Static2DStackAction α width)) {s' : Static2DStackState α width}
    (hmtr : (static2DStackLTS α width depth shift).MTr
      (Static2DStackState.init width depth) (trace.map Prod.snd) s') :
    IsLinearizable (fun x ↦ kOutOfOrderStackSpec P x (static2DStackStatedBound width depth shift))
      (stackTraceHistory obj trace) := by
  obtain ⟨hseq, heven, hobj⟩ := stackTraceHistory_isSequential_and_even obj trace
  have hleg := history_isLegal_singleObj
    (fun x ↦ kOutOfOrderStackSpec P x (static2DStackStatedBound width depth shift))
    hobj (static2DStack_trace_legal hdepth hshift obj trace hmtr)
  exact isLinearizable_of_complete_sequential_legal hseq heven hleg

/-! ### Bounded Window Shifts Without Sub-Structure Progress (`main.tex:292`) -/

/-- Whether an action modifies a sub-stack (`push` or `pop`). -/
def Static2DStackAction.isSubStackOp {α : Type u} {width : ℕ} :
    Static2DStackAction α width → Bool
  | .push _ _ => true
  | .pop _ _ => true
  | _ => false

/-- Whether an action shifts the window (`shiftUp` or `shiftDown`). -/
def Static2DStackAction.isShift {α : Type u} {width : ℕ} :
    Static2DStackAction α width → Bool
  | .shiftUp => true
  | .shiftDown => true
  | _ => false

private theorem shifts_le_of_noop_inv {α : Type u} {width depth shift : ℕ}
    {P : Static2DStackState α width → Prop} {B : ℕ}
    (hobsF : ∀ s j, P s → s.wMax ≤ ((s.subStacks j).length : ℤ) →
      P { s with seenFull := fun i ↦ s.seenFull i ∨ i = j })
    (hobsE : ∀ s j, P s → ((s.subStacks j).length : ℤ) ≤ s.wMax - (depth : ℤ) →
      P { s with seenEmpty := fun i ↦ s.seenEmpty i ∨ i = j })
    (hup : ∀ s rest s', P s → (∀ j, s.seenFull j) →
      (static2DStackLTS α width depth shift).MTr
        { s with
          wMax := s.wMax + (shift : ℤ)
          seenFull := fun _ ↦ False
          seenEmpty := fun _ ↦ False } rest s' →
      (∀ b ∈ rest, b.isSubStackOp = false) →
      (rest.filter Static2DStackAction.isShift).length + 1 ≤ B)
    (hdown : ∀ s rest s', P s → (∀ j, s.seenEmpty j) → (shift : ℤ) ≤ s.wMin depth →
      (static2DStackLTS α width depth shift).MTr
        { s with
          wMax := s.wMax - (shift : ℤ)
          seenFull := fun _ ↦ False
          seenEmpty := fun _ ↦ False } rest s' →
      (∀ b ∈ rest, b.isSubStackOp = false) →
      (rest.filter Static2DStackAction.isShift).length + 1 ≤ B) :
    ∀ (μs : List (Static2DStackAction α width)) {s s' : Static2DStackState α width},
      P s → (static2DStackLTS α width depth shift).MTr s μs s' →
      (∀ a ∈ μs, a.isSubStackOp = false) →
      (μs.filter Static2DStackAction.isShift).length ≤ B := by
  intro μs
  induction μs with
  | nil => intro _ _ _ _ _; exact Nat.zero_le _
  | cons a rest ih =>
    intro s s' hP hmtr hnoop
    have ha_noop := hnoop a List.mem_cons_self
    have hrest_noop : ∀ b ∈ rest, b.isSubStackOp = false :=
      fun b hb ↦ hnoop b (List.mem_cons_of_mem a hb)
    cases hmtr with
    | stepL htr hmtr' =>
      rw [static2DStackLTS_tr_iff] at htr
      cases htr with
      | push _ _ _ => simp [Static2DStackAction.isSubStackOp] at ha_noop
      | pop _ _ _ _ _ => simp [Static2DStackAction.isSubStackOp] at ha_noop
      | popEmpty _ =>
        simpa [Static2DStackAction.isShift] using ih hP hmtr' hrest_noop
      | observeFull j hfull =>
        rw [Static2DStackState.height_eq] at hfull
        simpa [Static2DStackAction.isShift] using ih (hobsF s j hP hfull) hmtr' hrest_noop
      | observeEmpty j hempty =>
        rw [Static2DStackState.wMin_eq, Static2DStackState.height_eq] at hempty
        simpa [Static2DStackAction.isShift] using ih (hobsE s j hP hempty) hmtr' hrest_noop
      | shiftUp hall =>
        have h := hup s rest s' hP hall hmtr' hrest_noop
        simp only [List.filter_cons, Static2DStackAction.isShift, ↓reduceIte, List.length_cons]
        exact h
      | shiftDown hall hge =>
        have h := hdown s rest s' hP hall hge hmtr' hrest_noop
        simp only [List.filter_cons, Static2DStackAction.isShift, ↓reduceIte, List.length_cons]
        exact h

private theorem no_shift_of_strict_interior {α : Type u} {width depth shift : ℕ}
    (j₀ : Fin width)
    (μs : List (Static2DStackAction α width)) {s s' : Static2DStackState α width}
    (hmtr : (static2DStackLTS α width depth shift).MTr s μs s')
    (hnoop : ∀ a ∈ μs, a.isSubStackOp = false)
    (hlo : s.wMax - (depth : ℤ) < ((s.subStacks j₀).length : ℤ))
    (hhi : ((s.subStacks j₀).length : ℤ) < s.wMax)
    (hnf : ¬ s.seenFull j₀) (hne : ¬ s.seenEmpty j₀) :
    (μs.filter Static2DStackAction.isShift).length = 0 := by
  have hle := shifts_le_of_noop_inv
    (P := fun u : Static2DStackState α width ↦
      u.wMax - (depth : ℤ) < ((u.subStacks j₀).length : ℤ) ∧
      ((u.subStacks j₀).length : ℤ) < u.wMax ∧ ¬ u.seenFull j₀ ∧ ¬ u.seenEmpty j₀)
    (B := 0)
    (fun u j ⟨hu_lo, hu_hi, hu_nf, hu_ne⟩ hfull ↦
      ⟨hu_lo, hu_hi, fun h ↦ h.elim hu_nf (fun heq ↦ by subst heq; omega), hu_ne⟩)
    (fun u j ⟨hu_lo, hu_hi, hu_nf, hu_ne⟩ hempty ↦
      ⟨hu_lo, hu_hi, hu_nf, fun h ↦ h.elim hu_ne (fun heq ↦ by subst heq; omega)⟩)
    (fun u _ _ ⟨_, _, hu_nf, _⟩ hall _ _ ↦ absurd (hall j₀) hu_nf)
    (fun u _ _ ⟨_, _, _, hu_ne⟩ hall _ _ _ ↦ absurd (hall j₀) hu_ne)
    μs ⟨hlo, hhi, hnf, hne⟩ hmtr hnoop
  omega

private theorem shifts_le_one_of_upper_half {α : Type u} {width depth shift : ℕ}
    (hshift : 0 < shift) (hsd : shift < depth) (j₀ : Fin width)
    (μs : List (Static2DStackAction α width)) {s s' : Static2DStackState α width}
    (hmtr : (static2DStackLTS α width depth shift).MTr s μs s')
    (hnoop : ∀ a ∈ μs, a.isSubStackOp = false)
    (hlo : s.wMax - (depth : ℤ) < ((s.subStacks j₀).length : ℤ))
    (hhi : ((s.subStacks j₀).length : ℤ) ≤ s.wMax)
    (hsf : s.seenFull j₀ → s.wMax ≤ ((s.subStacks j₀).length : ℤ))
    (hne : ¬ s.seenEmpty j₀) :
    (μs.filter Static2DStackAction.isShift).length ≤ 1 :=
  shifts_le_of_noop_inv
    (P := fun u : Static2DStackState α width ↦
      u.wMax - (depth : ℤ) < ((u.subStacks j₀).length : ℤ) ∧
      ((u.subStacks j₀).length : ℤ) ≤ u.wMax ∧
      (u.seenFull j₀ → u.wMax ≤ ((u.subStacks j₀).length : ℤ)) ∧ ¬ u.seenEmpty j₀)
    (B := 1)
    (fun u j ⟨hu_lo, hu_hi, hu_sf, hu_ne⟩ hfull ↦
      ⟨hu_lo, hu_hi, fun h ↦ h.elim hu_sf (fun heq ↦ by subst heq; exact hfull), hu_ne⟩)
    (fun u j ⟨hu_lo, hu_hi, hu_sf, hu_ne⟩ hempty ↦
      ⟨hu_lo, hu_hi, hu_sf, fun h ↦ h.elim hu_ne (fun heq ↦ by subst heq; omega)⟩)
    (fun u rest _ ⟨_, hu_hi, hu_sf, _⟩ hall hmtr' hrest_noop ↦ by
      have heq : ((u.subStacks j₀).length : ℤ) = u.wMax := le_antisymm hu_hi (hu_sf (hall j₀))
      have h0 := no_shift_of_strict_interior j₀ rest hmtr' hrest_noop
        (by dsimp only; omega) (by dsimp only; omega) (fun h ↦ h) (fun h ↦ h)
      omega)
    (fun u _ _ ⟨_, _, _, hu_ne⟩ hall _ _ _ ↦ absurd (hall j₀) hu_ne)
    μs ⟨hlo, hhi, hsf, hne⟩ hmtr hnoop

private theorem shifts_le_one_of_lower_half {α : Type u} {width depth shift : ℕ}
    (hshift : 0 < shift) (hsd : shift < depth) (j₀ : Fin width)
    (μs : List (Static2DStackAction α width)) {s s' : Static2DStackState α width}
    (hmtr : (static2DStackLTS α width depth shift).MTr s μs s')
    (hnoop : ∀ a ∈ μs, a.isSubStackOp = false)
    (hlo : s.wMax - (depth : ℤ) ≤ ((s.subStacks j₀).length : ℤ))
    (hhi : ((s.subStacks j₀).length : ℤ) < s.wMax)
    (hnf : ¬ s.seenFull j₀)
    (hse : s.seenEmpty j₀ → ((s.subStacks j₀).length : ℤ) ≤ s.wMax - (depth : ℤ)) :
    (μs.filter Static2DStackAction.isShift).length ≤ 1 :=
  shifts_le_of_noop_inv
    (P := fun u : Static2DStackState α width ↦
      u.wMax - (depth : ℤ) ≤ ((u.subStacks j₀).length : ℤ) ∧
      ((u.subStacks j₀).length : ℤ) < u.wMax ∧
      ¬ u.seenFull j₀ ∧
      (u.seenEmpty j₀ → ((u.subStacks j₀).length : ℤ) ≤ u.wMax - (depth : ℤ)))
    (B := 1)
    (fun u j ⟨hu_lo, hu_hi, hu_nf, hu_se⟩ hfull ↦
      ⟨hu_lo, hu_hi, fun h ↦ h.elim hu_nf (fun heq ↦ by subst heq; omega), hu_se⟩)
    (fun u j ⟨hu_lo, hu_hi, hu_nf, hu_se⟩ hempty ↦
      ⟨hu_lo, hu_hi, hu_nf, fun h ↦ h.elim hu_se (fun heq ↦ by subst heq; exact hempty)⟩)
    (fun u _ _ ⟨_, _, hu_nf, _⟩ hall _ _ ↦ absurd (hall j₀) hu_nf)
    (fun u rest _ ⟨hu_lo, _, _, hu_se⟩ hall _ hmtr' hrest_noop ↦ by
      have heq : ((u.subStacks j₀).length : ℤ) = u.wMax - (depth : ℤ) :=
        le_antisymm (hu_se (hall j₀)) hu_lo
      have h0 := no_shift_of_strict_interior j₀ rest hmtr' hrest_noop
        (by dsimp only; omega) (by dsimp only; omega) (fun h ↦ h) (fun h ↦ h)
      omega)
    μs ⟨hlo, hhi, hnf, hse⟩ hmtr hnoop

private theorem shifts_le_two_of_clean_onesided {α : Type u} {width depth shift : ℕ}
    (hshift : 0 < shift) (hsd : shift < depth) (j₀ : Fin width)
    (μs : List (Static2DStackAction α width)) {s s' : Static2DStackState α width}
    (hmtr : (static2DStackLTS α width depth shift).MTr s μs s')
    (hnoop : ∀ a ∈ μs, a.isSubStackOp = false)
    (hlo : s.wMax - (depth : ℤ) - (shift : ℤ) ≤ ((s.subStacks j₀).length : ℤ))
    (hhi : ((s.subStacks j₀).length : ℤ) ≤ s.wMax + (shift : ℤ))
    (hsf : s.seenFull j₀ → s.wMax ≤ ((s.subStacks j₀).length : ℤ))
    (hse : s.seenEmpty j₀ → ((s.subStacks j₀).length : ℤ) ≤ s.wMax - (depth : ℤ)) :
    (μs.filter Static2DStackAction.isShift).length ≤ 2 :=
  shifts_le_of_noop_inv
    (P := fun u : Static2DStackState α width ↦
      u.wMax - (depth : ℤ) - (shift : ℤ) ≤ ((u.subStacks j₀).length : ℤ) ∧
      ((u.subStacks j₀).length : ℤ) ≤ u.wMax + (shift : ℤ) ∧
      (u.seenFull j₀ → u.wMax ≤ ((u.subStacks j₀).length : ℤ)) ∧
      (u.seenEmpty j₀ → ((u.subStacks j₀).length : ℤ) ≤ u.wMax - (depth : ℤ)))
    (B := 2)
    (fun u j ⟨hu_lo, hu_hi, hu_sf, hu_se⟩ hfull ↦
      ⟨hu_lo, hu_hi, fun h ↦ h.elim hu_sf (fun heq ↦ by subst heq; exact hfull), hu_se⟩)
    (fun u j ⟨hu_lo, hu_hi, hu_sf, hu_se⟩ hempty ↦
      ⟨hu_lo, hu_hi, hu_sf, fun h ↦ h.elim hu_se (fun heq ↦ by subst heq; exact hempty)⟩)
    (fun u rest _ ⟨_, hu_hi, hu_sf, _⟩ hall hmtr' hrest_noop ↦ by
      have hge : u.wMax ≤ ((u.subStacks j₀).length : ℤ) := hu_sf (hall j₀)
      have h1 := shifts_le_one_of_upper_half hshift hsd j₀ rest hmtr' hrest_noop
        (by dsimp only; omega) (by dsimp only; omega) (fun h ↦ False.elim h) (fun h ↦ h)
      omega)
    (fun u rest _ ⟨hu_lo, _, _, hu_se⟩ hall _ hmtr' hrest_noop ↦ by
      have hle : ((u.subStacks j₀).length : ℤ) ≤ u.wMax - (depth : ℤ) := hu_se (hall j₀)
      have h1 := shifts_le_one_of_lower_half hshift hsd j₀ rest hmtr' hrest_noop
        (by dsimp only; omega) (by dsimp only; omega) (fun h ↦ h) (fun h ↦ False.elim h)
      omega)
    μs ⟨hlo, hhi, hsf, hse⟩ hmtr hnoop

private theorem oneSidedBound_height_bounds {α : Type u} {width depth shift : ℕ}
    {u : Static2DStackState α width} (h1s : OneSidedBound depth shift u) (j₀ : Fin width) :
    u.wMax - (depth : ℤ) - (shift : ℤ) ≤ ((u.subStacks j₀).length : ℤ) ∧
    ((u.subStacks j₀).length : ℤ) ≤ u.wMax + (shift : ℤ) := by
  rcases oneSidedBound_iff.mp h1s with hL | hH
  · have ⟨h1, h2⟩ := hL j₀
    rw [Static2DStackState.wMin_eq, Static2DStackState.height_eq] at h1
    rw [Static2DStackState.height_eq] at h2
    omega
  · have ⟨h1, h2⟩ := hH j₀
    rw [Static2DStackState.wMin_eq, Static2DStackState.height_eq] at h1
    rw [Static2DStackState.height_eq] at h2
    omega

/-- **Lock-freedom progress lemma (`main.tex:292`)**: when `0 < width` and `0 < shift < depth`,
starting from any reachable state `s` of the static 2D stack, any execution segment with no
`push` or `pop` sub-stack operations contains at most `3` window shifts. Consequently, there cannot
be infinitely many window shifts without progress on a sub-stack. -/
theorem static2DStack_shifts_without_op_le {α : Type u} {width depth shift : ℕ}
    (hwidth : 0 < width) (hshift : 0 < shift) (hsd : shift < depth)
    {s s' : Static2DStackState α width}
    (hs : Static2DStackReachable width depth shift s)
    (μs : List (Static2DStackAction α width))
    (hmtr : (static2DStackLTS α width depth shift).MTr s μs s')
    (hnoop : ∀ a ∈ μs, a.isSubStackOp = false) :
    (μs.filter Static2DStackAction.isShift).length ≤ 3 := by
  let j₀ : Fin width := ⟨0, hwidth⟩
  exact shifts_le_of_noop_inv (P := Static2DStackInv depth shift) (B := 3)
    (fun u j hu hfull ↦
      static2DStackInv_step
        ((static2DStackLTS_tr_iff).mpr
          (Static2DStackTr.observeFull u j (by rw [Static2DStackState.height_eq]; exact hfull))) hu)
    (fun u j hu hempty ↦
      static2DStackInv_step
        ((static2DStackLTS_tr_iff).mpr
          (Static2DStackTr.observeEmpty u j
            (by rw [Static2DStackState.wMin_eq, Static2DStackState.height_eq]; exact hempty))) hu)
    (fun u rest _ hu hall hmtr' hrest_noop ↦ by
      have hu' := static2DStackInv_step
        ((static2DStackLTS_tr_iff).mpr (Static2DStackTr.shiftUp u hall)) hu
      have ⟨hlo, hhi⟩ := oneSidedBound_height_bounds hu'.oneSided j₀
      have h2 := shifts_le_two_of_clean_onesided hshift hsd j₀ rest hmtr' hrest_noop hlo hhi
        (fun h ↦ False.elim h) (fun h ↦ False.elim h)
      omega)
    (fun u rest _ hu hall hge hmtr' hrest_noop ↦ by
      have hu' := static2DStackInv_step
        ((static2DStackLTS_tr_iff).mpr (Static2DStackTr.shiftDown u hall hge)) hu
      have ⟨hlo, hhi⟩ := oneSidedBound_height_bounds hu'.oneSided j₀
      have h2 := shifts_le_two_of_clean_onesided hshift hsd j₀ rest hmtr' hrest_noop hlo hhi
        (fun h ↦ False.elim h) (fun h ↦ False.elim h)
      omega)
    μs (static2DStackInv_of_reachable hs) hmtr hnoop

/-! ### Non-Degenerate Joint Witnesses Separating Both Disjuncts of Lemma 1 -/

/-- Non-degenerate witness (`width = 2`, `depth = 2`, `shift = 1`): there is a reachable state of
`static2DStackLTS` strictly attaining the first disjunct `Win^{min} - shift ≤ N_j ≤ Win^{max}`
with `N_0 = 0 < 1 = Win^{min}`, falsifying the second disjunct. -/
theorem exists_reachable_strict_low_slack :
    ∃ s : Static2DStackState ℕ 2,
      Static2DStackReachable 2 2 1 s ∧
      s.wMax = 3 ∧ s.wMin 2 = 1 ∧ s.height 0 = 0 ∧ s.height 1 = 2 ∧
      ¬ (∀ j, s.wMin 2 ≤ (s.height j : ℤ) ∧ (s.height j : ℤ) ≤ s.wMax + 1) := by
  let lts := static2DStackLTS ℕ 2 2 1
  let s0 := Static2DStackState.init (α := ℕ) 2 2
  have h1 : lts.Tr s0 (.push 0 10) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.push s0 0 10 (by
      rw [Static2DStackState.init_height, Static2DStackState.init_wMax]; omega))
  let s1 : Static2DStackState ℕ 2 :=
    { s0 with
      subStacks := Function.update s0.subStacks 0 (⟨10, s0.clock⟩ :: s0.subStacks 0)
      clock := s0.clock + 1 }
  have h2 : lts.Tr s1 (.push 0 20) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.push s1 0 20 (by
      rw [Static2DStackState.height_eq]; simp [s1, s0]))
  let s2 : Static2DStackState ℕ 2 :=
    { s1 with
      subStacks := Function.update s1.subStacks 0 (⟨20, s1.clock⟩ :: s1.subStacks 0)
      clock := s1.clock + 1 }
  have h3 : lts.Tr s2 (.observeFull 0) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.observeFull s2 0 (by
      rw [Static2DStackState.height_eq]; simp [s2, s1, s0]))
  let s3 : Static2DStackState ℕ 2 := { s2 with seenFull := fun i ↦ s2.seenFull i ∨ i = 0 }
  have h4 : lts.Tr s3 (.pop 0 20) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.pop s3 0 ⟨20, s1.clock⟩ [⟨10, s0.clock⟩]
      (by simp [s3, s2, s1, s0])
      (by rw [Static2DStackState.wMin_eq, Static2DStackState.height_eq]; simp [s3, s2, s1, s0]))
  let s4 : Static2DStackState ℕ 2 :=
    { s3 with subStacks := Function.update s3.subStacks 0 [⟨10, s0.clock⟩] }
  have h5 : lts.Tr s4 (.pop 0 10) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.pop s4 0 ⟨10, s0.clock⟩ []
      (by simp [s4])
      (by rw [Static2DStackState.wMin_eq, Static2DStackState.height_eq]; simp [s4, s3, s2, s1, s0]))
  let s5 : Static2DStackState ℕ 2 := { s4 with subStacks := Function.update s4.subStacks 0 [] }
  have h6 : lts.Tr s5 (.push 1 30) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.push s5 1 30 (by
      rw [Static2DStackState.height_eq]; simp [s5, s4, s3, s2, s1, s0]))
  let s6 : Static2DStackState ℕ 2 :=
    { s5 with
      subStacks := Function.update s5.subStacks 1 (⟨30, s5.clock⟩ :: s5.subStacks 1)
      clock := s5.clock + 1 }
  have h7 : lts.Tr s6 (.push 1 40) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.push s6 1 40 (by
      rw [Static2DStackState.height_eq]; simp [s6, s5, s4, s3, s2, s1, s0]))
  let s7 : Static2DStackState ℕ 2 :=
    { s6 with
      subStacks := Function.update s6.subStacks 1 (⟨40, s6.clock⟩ :: s6.subStacks 1)
      clock := s6.clock + 1 }
  have h8 : lts.Tr s7 (.observeFull 1) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.observeFull s7 1 (by
      rw [Static2DStackState.height_eq]; simp [s7, s6, s5, s4, s3, s2, s1, s0]))
  let s8 : Static2DStackState ℕ 2 := { s7 with seenFull := fun i ↦ s7.seenFull i ∨ i = 1 }
  have hall8 : ∀ j : Fin 2, s8.seenFull j := fun j ↦ by
    match j with
    | ⟨0, _⟩ => simp [s8, s7, s6, s5, s4, s3]
    | ⟨1, _⟩ => simp [s8]
  have h9 : lts.Tr s8 .shiftUp _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.shiftUp s8 hall8)
  let s9 : Static2DStackState ℕ 2 :=
    { s8 with wMax := s8.wMax + 1, seenFull := fun _ ↦ False, seenEmpty := fun _ ↦ False }
  have hreach : Static2DStackReachable 2 2 1 s9 :=
    static2DStackReachable_of_mtr
      (LTS.MTr.stepL h1 (LTS.MTr.stepL h2 (LTS.MTr.stepL h3 (LTS.MTr.stepL h4
        (LTS.MTr.stepL h5 (LTS.MTr.stepL h6 (LTS.MTr.stepL h7 (LTS.MTr.stepL h8
          (LTS.MTr.single lts h9)))))))))
  have hwMax : s9.wMax = 3 := by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  have hwMin : s9.wMin 2 = 1 := by rw [Static2DStackState.wMin_eq, hwMax]; omega
  have hh0 : s9.height 0 = 0 := by
    rw [Static2DStackState.height_eq]; simp [s9, s8, s7, s6, s5]
  have hh1 : s9.height 1 = 2 := by
    rw [Static2DStackState.height_eq]; simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  refine ⟨s9, hreach, hwMax, hwMin, hh0, hh1, ?_⟩
  intro hH
  have h0 := (hH 0).1
  rw [hwMin, hh0] at h0
  omega

/-- Non-degenerate witness (`width = 2`, `depth = 2`, `shift = 1`): there is a reachable state of
`static2DStackLTS` strictly attaining the second disjunct `Win^{min} ≤ N_j ≤ Win^{max} + shift`
with `N_1 = 3 > 2 = Win^{max}`, falsifying the first disjunct. -/
theorem exists_reachable_strict_high_slack :
    ∃ s : Static2DStackState ℕ 2,
      Static2DStackReachable 2 2 1 s ∧
      s.wMax = 2 ∧ s.wMin 2 = 0 ∧ s.height 0 = 1 ∧ s.height 1 = 3 ∧
      ¬ (∀ j, s.wMin 2 - 1 ≤ (s.height j : ℤ) ∧ (s.height j : ℤ) ≤ s.wMax) := by
  let lts := static2DStackLTS ℕ 2 2 1
  let s0 := Static2DStackState.init (α := ℕ) 2 2
  have h1 : lts.Tr s0 (.push 0 1) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.push s0 0 1 (by
      rw [Static2DStackState.init_height, Static2DStackState.init_wMax]; omega))
  let s1 : Static2DStackState ℕ 2 :=
    { s0 with
      subStacks := Function.update s0.subStacks 0 (⟨1, s0.clock⟩ :: s0.subStacks 0)
      clock := s0.clock + 1 }
  have h2 : lts.Tr s1 (.push 0 2) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.push s1 0 2 (by
      rw [Static2DStackState.height_eq]; simp [s1, s0]))
  let s2 : Static2DStackState ℕ 2 :=
    { s1 with
      subStacks := Function.update s1.subStacks 0 (⟨2, s1.clock⟩ :: s1.subStacks 0)
      clock := s1.clock + 1 }
  have h3 : lts.Tr s2 (.observeFull 0) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.observeFull s2 0 (by
      rw [Static2DStackState.height_eq]; simp [s2, s1, s0]))
  let s3 : Static2DStackState ℕ 2 := { s2 with seenFull := fun i ↦ s2.seenFull i ∨ i = 0 }
  have h4 : lts.Tr s3 (.push 1 3) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.push s3 1 3 (by
      rw [Static2DStackState.height_eq]; simp [s3, s2, s1, s0]))
  let s4 : Static2DStackState ℕ 2 :=
    { s3 with
      subStacks := Function.update s3.subStacks 1 (⟨3, s3.clock⟩ :: s3.subStacks 1)
      clock := s3.clock + 1 }
  have h5 : lts.Tr s4 (.push 1 4) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.push s4 1 4 (by
      rw [Static2DStackState.height_eq]; simp [s4, s3, s2, s1, s0]))
  let s5 : Static2DStackState ℕ 2 :=
    { s4 with
      subStacks := Function.update s4.subStacks 1 (⟨4, s4.clock⟩ :: s4.subStacks 1)
      clock := s4.clock + 1 }
  have h6 : lts.Tr s5 (.observeFull 1) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.observeFull s5 1 (by
      rw [Static2DStackState.height_eq]; simp [s5, s4, s3, s2, s1, s0]))
  let s6 : Static2DStackState ℕ 2 := { s5 with seenFull := fun i ↦ s5.seenFull i ∨ i = 1 }
  have hall6 : ∀ j : Fin 2, s6.seenFull j := fun j ↦ by
    match j with
    | ⟨0, _⟩ => simp [s6, s5, s4, s3]
    | ⟨1, _⟩ => simp [s6]
  have h7 : lts.Tr s6 .shiftUp _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.shiftUp s6 hall6)
  let s7 : Static2DStackState ℕ 2 :=
    { s6 with wMax := s6.wMax + 1, seenFull := fun _ ↦ False, seenEmpty := fun _ ↦ False }
  have h8 : lts.Tr s7 (.pop 1 4) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.pop s7 1 ⟨4, s4.clock⟩ [⟨3, s3.clock⟩]
      (by simp [s7, s6, s5, s4, s3, s2, s1, s0])
      (by rw [Static2DStackState.wMin_eq, Static2DStackState.height_eq];
          simp [s7, s6, s5, s4, s3, s2, s1, s0]))
  let s8 : Static2DStackState ℕ 2 :=
    { s7 with subStacks := Function.update s7.subStacks 1 [⟨3, s3.clock⟩] }
  have h9 : lts.Tr s8 (.observeEmpty 1) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.observeEmpty s8 1 (by
      rw [Static2DStackState.wMin_eq, Static2DStackState.height_eq];
      simp [s8, s7, s6, s5, s4, s3, s2, s1, s0]))
  let s9 : Static2DStackState ℕ 2 := { s8 with seenEmpty := fun i ↦ s8.seenEmpty i ∨ i = 1 }
  have h10 : lts.Tr s9 (.push 1 5) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.push s9 1 5 (by
      rw [Static2DStackState.height_eq]; simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]))
  let s10 : Static2DStackState ℕ 2 :=
    { s9 with
      subStacks := Function.update s9.subStacks 1 (⟨5, s9.clock⟩ :: s9.subStacks 1)
      clock := s9.clock + 1 }
  have h11 : lts.Tr s10 (.push 1 6) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.push s10 1 6 (by
      rw [Static2DStackState.height_eq]; simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]))
  let s11 : Static2DStackState ℕ 2 :=
    { s10 with
      subStacks := Function.update s10.subStacks 1 (⟨6, s10.clock⟩ :: s10.subStacks 1)
      clock := s10.clock + 1 }
  have h12 : lts.Tr s11 (.pop 0 2) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.pop s11 0 ⟨2, s1.clock⟩ [⟨1, s0.clock⟩]
      (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0])
      (by rw [Static2DStackState.wMin_eq, Static2DStackState.height_eq];
          simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]))
  let s12 : Static2DStackState ℕ 2 :=
    { s11 with subStacks := Function.update s11.subStacks 0 [⟨1, s0.clock⟩] }
  have h13 : lts.Tr s12 (.observeEmpty 0) _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.observeEmpty s12 0 (by
      rw [Static2DStackState.wMin_eq, Static2DStackState.height_eq];
      simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]))
  let s13 : Static2DStackState ℕ 2 := { s12 with seenEmpty := fun i ↦ s12.seenEmpty i ∨ i = 0 }
  have hall13 : ∀ j : Fin 2, s13.seenEmpty j := fun j ↦ by
    match j with
    | ⟨0, _⟩ => simp [s13]
    | ⟨1, _⟩ => simp [s13, s12, s11, s10, s9]
  have h14 : lts.Tr s13 .shiftDown _ :=
    (static2DStackLTS_tr_iff).mpr (Static2DStackTr.shiftDown s13 hall13 (by
      rw [Static2DStackState.wMin_eq]; simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2,
        s1, s0]))
  let s14 : Static2DStackState ℕ 2 :=
    { s13 with wMax := s13.wMax - 1, seenFull := fun _ ↦ False, seenEmpty := fun _ ↦ False }
  have hreach : Static2DStackReachable 2 2 1 s14 :=
    static2DStackReachable_of_mtr
      (LTS.MTr.stepL h1 (LTS.MTr.stepL h2 (LTS.MTr.stepL h3 (LTS.MTr.stepL h4
        (LTS.MTr.stepL h5 (LTS.MTr.stepL h6 (LTS.MTr.stepL h7 (LTS.MTr.stepL h8
          (LTS.MTr.stepL h9 (LTS.MTr.stepL h10 (LTS.MTr.stepL h11 (LTS.MTr.stepL h12
            (LTS.MTr.stepL h13 (LTS.MTr.single lts h14))))))))))))))
  have hwMax : s14.wMax = 2 := by
    simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  have hwMin : s14.wMin 2 = 0 := by rw [Static2DStackState.wMin_eq, hwMax]; omega
  have hh0 : s14.height 0 = 1 := by
    rw [Static2DStackState.height_eq]; simp [s14, s13, s12]
  have hh1 : s14.height 1 = 3 := by
    rw [Static2DStackState.height_eq]; simp [s14, s13, s12, s11, s10, s9, s8]
  refine ⟨s14, hreach, hwMax, hwMin, hh0, hh1, ?_⟩
  intro hL
  have h1' := (hL 1).2
  rw [hwMax, hh1] at h1'
  omega

end Papers.arxiv_2403_13644

end
