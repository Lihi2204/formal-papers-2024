module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Esparza, Peter Rossmanith, Stefan
   Schwoon, "A Uniform Framework for Problems on Context-Free Grammars", arXiv:2410.19386,
   https://arxiv.org/abs/2410.19386. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19386.Defs
public import Papers.arxiv_2410_19386.Saturation
public import Papers.arxiv_2410_19386.WorklistAbstract
public import Papers.arxiv_2410_19386.WorklistState

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Concrete Worklist Initialization Phase (`arXiv:2410.19386`, Section 4)

Formalization of lines 1–3 (`l_deltaadd`, `l_singadd`, `l_epsadd`) of Figure 2
(`main.tex:399-402`, `473-485`) from Javier Esparza, Peter Rossmanith, and Stefan Schwoon,
"A Uniform Framework for Problems on Context-Free Grammars" (`arXiv:2410.19386`).

## Main definitions

* `Papers.arxiv_2410_19386.initPairsForTerm`: terminal-matched state pairs in `δ`.
* `Papers.arxiv_2410_19386.initWorkState`: initialization phase of Figure 2.

## Main results

* `Papers.arxiv_2410_19386.initWorkState_inv`: establishes `FullWorkInv`,
  `AbstractWorklistInv`, and exact operation bounds for lines 1–3.
-/

public section

namespace Papers.arxiv_2410_19386

section WorklistInit

variable {T Q : Type*}

/-- Empty initial state before line 1 of Figure 2. -/
def WorkState.empty (T N Q : Type*) : WorkState T N Q where
  delta' := ∅
  seen := ∅
  eta := []
  back := fun _ _ => []
  front := fun _ _ => []
  reasons := fun _ => none
  ranks := fun _ => 0
  opsInitDelta := 0
  opsInitTerm := 0
  opsInitEps := 0
  opsRemove := 0
  opsUnit := 0
  opsFrontHeader := 0
  opsFrontBody := 0
  opsBackHeader := 0
  opsBackBody := 0
  executedFront := ∅
  executedBack := ∅

/-- Transitions in `initList` labelled by terminal `a`. -/
def initPairsForTerm [DecidableEq T] {N : Type*} (initList : List (Trans T N Q)) (a : T) :
    List (Q × Q) :=
  initList.filterMap fun t =>
    match t with
    | (q, .terminal a', q') => if a' = a then some (q, q') else none
    | _ => none

/-- Lines 1–3 of Figure 2 (`l_deltaadd`, `l_singadd`, `l_epsadd`, `main.tex:399-402`). -/
def initWorkState [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N]
    (idx : RuleIndex T N) (initList : List (Trans T N Q)) (statesList : List Q) :
    WorkState T N Q :=
  let st1 := initList.foldl
    (fun st t =>
      let st' := pushTrans st t (.base t.2.1)
      { st' with opsInitDelta := st'.opsInitDelta + 1 })
    (WorkState.empty T N Q)
  let st2 := idx.termRules.foldl
    (fun st ⟨r, a⟩ =>
      (initPairsForTerm initList a).foldl
        (fun st ⟨q, q'⟩ =>
          let st' := pushTrans st (q, .nonterminal r.input, q') (.termRule r a)
          { st' with opsInitTerm := st'.opsInitTerm + 1 })
        st)
    st1
  idx.epsRules.foldl
    (fun st r =>
      statesList.foldl
        (fun st q =>
          let st' := pushTrans st (q, .nonterminal r.input, q) (.epsRule r)
          { st' with opsInitEps := st'.opsInitEps + 1 })
        st)
    st2

private theorem initPairsForTerm_length_le [DecidableEq T] [Fintype Q]
    {N : Type*} {initList : List (Trans T N Q)} (hnd : initList.Nodup) (a : T) :
    (initPairsForTerm initList a).length ≤ Fintype.card Q ^ 2 := by
  classical
  have hnd' : (initPairsForTerm initList a).Nodup := by
    induction initList with
    | nil => simp [initPairsForTerm]
    | cons t ts ih =>
      rw [List.nodup_cons] at hnd
      simp only [initPairsForTerm, List.filterMap_cons]
      rcases t with ⟨q, sym, q'⟩
      cases sym with
      | nonterminal _ => exact ih hnd.2
      | terminal a' =>
        dsimp only
        split_ifs with ha
        · subst ha
          refine List.nodup_cons.mpr ⟨?_, ih hnd.2⟩
          intro hmem
          simp only [List.mem_filterMap] at hmem
          obtain ⟨⟨s, sy, t'⟩, hts, hsome⟩ := hmem
          cases sy with
          | nonterminal _ => cases hsome
          | terminal a'' =>
            dsimp only at hsome
            split_ifs at hsome with ha''
            · subst ha''
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
              exact hnd.1 hts
        · exact ih hnd.2
  calc (initPairsForTerm initList a).length
      = (initPairsForTerm initList a).toFinset.card := (List.toFinset_card_of_nodup hnd').symm
    _ ≤ (Finset.univ : Finset (Q × Q)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card Q ^ 2 := by simp [sq]

/-- Compact record of counters preserved during initialization folds. -/
private structure InitPreserved {N : Type*} (st st' : WorkState T N Q) : Prop where
  opsRemove : st'.opsRemove = st.opsRemove
  opsUnit : st'.opsUnit = st.opsUnit
  opsFrontHeader : st'.opsFrontHeader = st.opsFrontHeader
  opsFrontBody : st'.opsFrontBody = st.opsFrontBody
  opsBackHeader : st'.opsBackHeader = st.opsBackHeader
  opsBackBody : st'.opsBackBody = st.opsBackBody
  executedFront : st'.executedFront = st.executedFront
  executedBack : st'.executedBack = st.executedBack

private theorem InitPreserved.trans {N : Type*} {s₁ s₂ s₃ : WorkState T N Q}
    (h₁ : InitPreserved s₁ s₂) (h₂ : InitPreserved s₂ s₃) : InitPreserved s₁ s₃ :=
  ⟨h₂.opsRemove.trans h₁.opsRemove, h₂.opsUnit.trans h₁.opsUnit,
   h₂.opsFrontHeader.trans h₁.opsFrontHeader, h₂.opsFrontBody.trans h₁.opsFrontBody,
   h₂.opsBackHeader.trans h₁.opsBackHeader, h₂.opsBackBody.trans h₁.opsBackBody,
   h₂.executedFront.trans h₁.executedFront, h₂.executedBack.trans h₁.executedBack⟩

private theorem InitPreserved.refl {N : Type*} (s : WorkState T N Q) : InitPreserved s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Initialization invariant for lines 1–3 of Figure 2 (`main.tex:399-402`). -/
theorem initWorkState_inv [DecidableEq T] [DecidableEq Q] [Fintype Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {A : NFA (Symbol T g.NT) Q}
    {rulesList : List (ContextFreeRule T g.NT)} {initList : List (Trans T g.NT Q)}
    {statesList : List Q}
    (hrules : ∀ r, r ∈ rulesList ↔ r ∈ g.rules) (hndR : rulesList.Nodup)
    (hinit : ∀ q a q', (q, a, q') ∈ initList ↔ q' ∈ A.step q a) (hndI : initList.Nodup)
    (hstates : ∀ q : Q, q ∈ statesList) (hndS : statesList.Nodup) :
    let st := initWorkState (buildRuleIndex rulesList) initList statesList
    FullWorkInv g A initList.toFinset st ∧
    AbstractWorklistInv g A initList.toFinset st.delta' st.eta.toFinset ∧
    st.opsInitDelta = initList.length ∧
    st.opsInitTerm ≤ g.rules.card * Fintype.card Q ^ 2 ∧
    st.opsInitEps ≤ g.rules.card * Fintype.card Q := by
  set idx := buildRuleIndex rulesList
  set initTrans := initList.toFinset
  have hinitF : ∀ q a q', (q, a, q') ∈ initTrans ↔ q' ∈ A.step q a := by
    intro q a q'; simp [initTrans, hinit]
  have hcore0 : CoreInv g A initTrans (WorkState.empty T g.NT Q) :=
    { delta_sub_seen := Finset.Subset.rfl
      seen_sub_univ := Finset.empty_subset _
      eta_nodup := List.nodup_nil
      mem_eta_iff := fun _ => by simp [WorkState.empty]
      back_nodup := fun _ _ => List.nodup_nil
      mem_back_iff := fun _ _ _ => by simp [WorkState.empty]
      front_nodup := fun _ _ => List.nodup_nil
      mem_front_iff := fun _ _ _ => by simp [WorkState.empty]
      ranks_lt := fun _ h => by simp [WorkState.empty] at h
      reasons_valid := fun _ h => by simp [WorkState.empty] at h
      sound := fun _ h => by simp [WorkState.empty] at h }
  let f1 : WorkState T g.NT Q → Trans T g.NT Q → WorkState T g.NT Q := fun st t =>
    let st' := pushTrans st t (.base t.2.1); { st' with opsInitDelta := st'.opsInitDelta + 1 }
  let st1 := initList.foldl f1 (WorkState.empty T g.NT Q)
  have h1 := foldl_push_core g f1 id (fun t => .base t.2.1)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) initList (WorkState.empty T g.NT Q) hcore0
    (fun t ht => by
      have hm : t ∈ initTrans := List.mem_toFinset.mpr ht
      exact ⟨mem_workUniverse_of_init g hm, PrestarStep.base ((hinitF t.1 t.2.1 t.2.2).mp hm),
        fun _ => (validReason_base_iff ..).mpr ⟨rfl, hm⟩⟩)
  have h1_d : st1.opsInitDelta = initList.length := by
    simpa [st1, WorkState.empty] using
      foldl_nat_inc WorkState.opsInitDelta f1
        (fun s t => by dsimp [f1]; rw [pushTrans_opsInitDelta])
        initList (WorkState.empty T g.NT Q)
  have h1_t : st1.opsInitTerm = 0 :=
    foldl_const WorkState.opsInitTerm f1 (fun s t => pushTrans_opsInitTerm s t _) initList _
  have h1_e : st1.opsInitEps = 0 :=
    foldl_const WorkState.opsInitEps f1 (fun s t => pushTrans_opsInitEps s t _) initList _
  have h1_p : InitPreserved (WorkState.empty T g.NT Q) st1 :=
    ⟨foldl_const WorkState.opsRemove f1 (fun s t => pushTrans_opsRemove s t _) initList _,
     foldl_const WorkState.opsUnit f1 (fun s t => pushTrans_opsUnit s t _) initList _,
     foldl_const WorkState.opsFrontHeader f1 (fun s t => pushTrans_opsFrontHeader s t _)
       initList _,
     foldl_const WorkState.opsFrontBody f1 (fun s t => pushTrans_opsFrontBody s t _) initList _,
     foldl_const WorkState.opsBackHeader f1 (fun s t => pushTrans_opsBackHeader s t _) initList _,
     foldl_const WorkState.opsBackBody f1 (fun s t => pushTrans_opsBackBody s t _) initList _,
     foldl_const WorkState.executedFront f1 (fun s t => pushTrans_executedFront s t _) initList _,
     foldl_const WorkState.executedBack f1 (fun s t => pushTrans_executedBack s t _) initList _⟩
  let f2in (r : ContextFreeRule T g.NT) (a : T) :
      WorkState T g.NT Q → Q × Q → WorkState T g.NT Q := fun st p =>
    let st' := pushTrans st (p.1, .nonterminal r.input, p.2) (.termRule r a)
    { st' with opsInitTerm := st'.opsInitTerm + 1 }
  let f2 : WorkState T g.NT Q → ContextFreeRule T g.NT × T → WorkState T g.NT Q :=
    fun st x => (initPairsForTerm initList x.2).foldl (f2in x.1 x.2) st
  have h2_fold : ∀ (trs : List (ContextFreeRule T g.NT × T)) (st : WorkState T g.NT Q),
      CoreInv g A initTrans st →
      (∀ x ∈ trs, x.1 ∈ g.rules ∧ x.1.output = [.terminal x.2]) →
      let st' := trs.foldl f2 st
      CoreInv g A initTrans st' ∧ st'.delta' = st.delta' ∧ st.seen ⊆ st'.seen ∧
      (∀ x ∈ trs, ∀ q q', (q, .terminal x.2, q') ∈ initTrans →
        (q, .nonterminal x.1.input, q') ∈ st'.seen) ∧
      st'.opsInitDelta = st.opsInitDelta ∧
      st'.opsInitTerm ≤ st.opsInitTerm + trs.length * Fintype.card Q ^ 2 ∧
      st'.opsInitEps = st.opsInitEps ∧ InitPreserved st st' := by
    intro trs
    induction trs with
    | nil =>
      intro st hinv _
      exact ⟨hinv, rfl, Finset.Subset.rfl, fun _ h => by simp at h, rfl, by simp, rfl,
        InitPreserved.refl st⟩
    | cons x xs ih =>
      intro st hinv htrs
      obtain ⟨hr, hout⟩ := htrs x List.mem_cons_self
      have hpair_mem : ∀ p ∈ initPairsForTerm initList x.2,
          (p.1, .terminal x.2, p.2) ∈ initTrans := by
        intro p hp
        simp only [initPairsForTerm, List.mem_filterMap] at hp
        obtain ⟨⟨q, sym, q'⟩, hm, hsome⟩ := hp
        cases sym with
        | nonterminal _ => cases hsome
        | terminal a' =>
          dsimp only at hsome
          split_ifs at hsome with ha
          · subst ha; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
            exact List.mem_toFinset.mpr hm
      have hin := foldl_push_core g (f2in x.1 x.2) (fun p => (p.1, .nonterminal x.1.input, p.2))
        (fun _ => .termRule x.1 x.2) (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (initPairsForTerm initList x.2) st hinv
        (fun p hp => by
          have hm := hpair_mem p hp
          have hst := PrestarStep.base ((hinitF p.1 (.terminal x.2) p.2).mp hm)
          exact ⟨mem_workUniverse_of_rule g initTrans hr p.1 p.2,
            PrestarStep.saturate hr (hout ▸ PrestarPath.cons hst (PrestarPath.nil p.2)),
            fun _ => (validReason_termRule_iff ..).mpr ⟨hr, rfl, hout, hm⟩⟩)
      have hin_t : (f2 st x).opsInitTerm =
          st.opsInitTerm + (initPairsForTerm initList x.2).length :=
        foldl_nat_inc WorkState.opsInitTerm (f2in x.1 x.2)
          (fun s p => by dsimp [f2in]; rw [pushTrans_opsInitTerm]) _ st
      have hin_p : InitPreserved st (f2 st x) :=
        ⟨foldl_const WorkState.opsRemove (f2in x.1 x.2) (fun s _ => pushTrans_opsRemove s _ _) _ st,
         foldl_const WorkState.opsUnit (f2in x.1 x.2) (fun s _ => pushTrans_opsUnit s _ _) _ st,
         foldl_const WorkState.opsFrontHeader (f2in x.1 x.2)
           (fun s _ => pushTrans_opsFrontHeader s _ _) _ st,
         foldl_const WorkState.opsFrontBody (f2in x.1 x.2)
           (fun s _ => pushTrans_opsFrontBody s _ _) _ st,
         foldl_const WorkState.opsBackHeader (f2in x.1 x.2)
           (fun s _ => pushTrans_opsBackHeader s _ _) _ st,
         foldl_const WorkState.opsBackBody (f2in x.1 x.2)
           (fun s _ => pushTrans_opsBackBody s _ _) _ st,
         foldl_const WorkState.executedFront (f2in x.1 x.2)
           (fun s _ => pushTrans_executedFront s _ _) _ st,
         foldl_const WorkState.executedBack (f2in x.1 x.2)
           (fun s _ => pushTrans_executedBack s _ _) _ st⟩
      have hrec := ih (f2 st x) hin.core (fun y hy => htrs y (List.mem_cons_of_mem _ hy))
      have hlen := initPairsForTerm_length_le hndI x.2
      refine ⟨hrec.1, hrec.2.1.trans hin.delta_eq, hin.seen_sub.trans hrec.2.2.1,
        fun y hy q q' hm => ?_,
        hrec.2.2.2.2.1.trans (foldl_const WorkState.opsInitDelta (f2in x.1 x.2)
          (fun s _ => pushTrans_opsInitDelta s _ _) _ st),
        ?_,
        hrec.2.2.2.2.2.2.1.trans (foldl_const WorkState.opsInitEps (f2in x.1 x.2)
          (fun s _ => pushTrans_opsInitEps s _ _) _ st),
        hin_p.trans hrec.2.2.2.2.2.2.2⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · apply hrec.2.2.1
          apply hin.mem_seen (q, q')
          simp only [initPairsForTerm, List.mem_filterMap]
          exact ⟨(q, .terminal y.2, q'), List.mem_toFinset.mp hm, by simp⟩
        · exact hrec.2.2.2.1 y hy q q' hm
      · simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have := hrec.2.2.2.2.2.1
        omega
  let f3in (r : ContextFreeRule T g.NT) : WorkState T g.NT Q → Q → WorkState T g.NT Q :=
    fun st q =>
      let st' := pushTrans st (q, .nonterminal r.input, q) (.epsRule r)
      { st' with opsInitEps := st'.opsInitEps + 1 }
  let f3 : WorkState T g.NT Q → ContextFreeRule T g.NT → WorkState T g.NT Q :=
    fun st r => statesList.foldl (f3in r) st
  have h3_fold : ∀ (ers : List (ContextFreeRule T g.NT)) (st : WorkState T g.NT Q),
      CoreInv g A initTrans st →
      (∀ r ∈ ers, r ∈ g.rules ∧ r.output = []) →
      let st' := ers.foldl f3 st
      CoreInv g A initTrans st' ∧ st'.delta' = st.delta' ∧ st.seen ⊆ st'.seen ∧
      (∀ r ∈ ers, ∀ q, (q, .nonterminal r.input, q) ∈ st'.seen) ∧
      st'.opsInitDelta = st.opsInitDelta ∧ st'.opsInitTerm = st.opsInitTerm ∧
      st'.opsInitEps = st.opsInitEps + ers.length * statesList.length ∧
      InitPreserved st st' := by
    intro ers
    induction ers with
    | nil =>
      intro st hinv _
      exact ⟨hinv, rfl, Finset.Subset.rfl, fun _ h => by simp at h, rfl, rfl, by simp,
        InitPreserved.refl st⟩
    | cons r rs ih =>
      intro st hinv hers
      obtain ⟨hr, hout⟩ := hers r List.mem_cons_self
      have hin := foldl_push_core g (f3in r) (fun q => (q, .nonterminal r.input, q))
        (fun _ => .epsRule r) (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        statesList st hinv
        (fun q _ => ⟨mem_workUniverse_of_rule g initTrans hr q q,
          PrestarStep.saturate hr (hout ▸ PrestarPath.nil q),
          fun _ => (validReason_epsRule_iff ..).mpr ⟨hr, rfl, hout, rfl⟩⟩)
      have hin_e : (f3 st r).opsInitEps = st.opsInitEps + statesList.length :=
        foldl_nat_inc WorkState.opsInitEps (f3in r)
          (fun s q => by dsimp [f3in]; rw [pushTrans_opsInitEps]) statesList st
      have hin_p : InitPreserved st (f3 st r) :=
        ⟨foldl_const WorkState.opsRemove (f3in r) (fun s _ => pushTrans_opsRemove s _ _)
           statesList st,
         foldl_const WorkState.opsUnit (f3in r) (fun s _ => pushTrans_opsUnit s _ _) statesList st,
         foldl_const WorkState.opsFrontHeader (f3in r)
           (fun s _ => pushTrans_opsFrontHeader s _ _) statesList st,
         foldl_const WorkState.opsFrontBody (f3in r)
           (fun s _ => pushTrans_opsFrontBody s _ _) statesList st,
         foldl_const WorkState.opsBackHeader (f3in r)
           (fun s _ => pushTrans_opsBackHeader s _ _) statesList st,
         foldl_const WorkState.opsBackBody (f3in r)
           (fun s _ => pushTrans_opsBackBody s _ _) statesList st,
         foldl_const WorkState.executedFront (f3in r)
           (fun s _ => pushTrans_executedFront s _ _) statesList st,
         foldl_const WorkState.executedBack (f3in r)
           (fun s _ => pushTrans_executedBack s _ _) statesList st⟩
      have hrec := ih (f3 st r) hin.core (fun r' hr' => hers r' (List.mem_cons_of_mem _ hr'))
      refine ⟨hrec.1, hrec.2.1.trans hin.delta_eq, hin.seen_sub.trans hrec.2.2.1,
        fun r' hr' q => ?_,
        hrec.2.2.2.2.1.trans (foldl_const WorkState.opsInitDelta (f3in r)
          (fun s _ => pushTrans_opsInitDelta s _ _) statesList st),
        hrec.2.2.2.2.2.1.trans (foldl_const WorkState.opsInitTerm (f3in r)
          (fun s _ => pushTrans_opsInitTerm s _ _) statesList st),
        ?_,
        hin_p.trans hrec.2.2.2.2.2.2.2⟩
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · exact hrec.2.2.1 (hin.mem_seen q (hstates q))
        · exact hrec.2.2.2.1 r' hr' q
      · simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have := hrec.2.2.2.2.2.2.1
        omega
  have htrs_valid : ∀ x ∈ idx.termRules, x.1 ∈ g.rules ∧ x.1.output = [.terminal x.2] := by
    intro x hx
    obtain ⟨hm, ho⟩ := mem_buildRuleIndex_term.mp hx
    exact ⟨(hrules x.1).mp hm, ho⟩
  have hers_valid : ∀ r ∈ idx.epsRules, r ∈ g.rules ∧ r.output = [] := by
    intro r hr
    obtain ⟨hm, ho⟩ := mem_buildRuleIndex_eps.mp hr
    exact ⟨(hrules r).mp hm, ho⟩
  have h2 := h2_fold idx.termRules st1 h1.core htrs_valid
  have h3 := h3_fold idx.epsRules (idx.termRules.foldl f2 st1) h2.1 hers_valid
  have hp_all : InitPreserved (WorkState.empty T g.NT Q)
      (initWorkState idx initList statesList) :=
    (h1_p.trans h2.2.2.2.2.2.2.2).trans h3.2.2.2.2.2.2.2
  have hdelta_empty : (initWorkState idx initList statesList).delta' = ∅ :=
    h3.2.1.trans (h2.2.1.trans h1.delta_eq)
  have hlenR : rulesList.length = g.rules.card := by
    rw [← List.toFinset_card_of_nodup hndR]; congr 1; ext r; simp [hrules]
  have hlenS : statesList.length = Fintype.card Q := by
    rw [← List.toFinset_card_of_nodup hndS]
    have : statesList.toFinset = Finset.univ := by ext q; simp [hstates]
    rw [this]; rfl
  have hfull : FullWorkInv g A initTrans (initWorkState idx initList statesList) :=
    { toCoreInv := h3.1
      opsRemove_eq := by rw [hdelta_empty, hp_all.opsRemove]; rfl
      opsUnit_eq := by
        rw [hdelta_empty, hp_all.opsUnit, unitPairsCount_empty]; rfl
      opsFrontHeader_eq := by
        rw [hdelta_empty, hp_all.opsFrontHeader, frontHeaderCount_empty]; rfl
      opsBackHeader_eq := by
        rw [hdelta_empty, hp_all.opsBackHeader, backHeaderCount_empty]; rfl
      opsFrontBody_eq := by rw [hp_all.opsFrontBody, hp_all.executedFront]; rfl
      opsBackBody_eq := by rw [hp_all.opsBackBody, hp_all.executedBack]; rfl
      executedFront_sub := by rw [hp_all.executedFront]; exact Finset.empty_subset _
      executedBack_sub := by rw [hp_all.executedBack]; exact Finset.empty_subset _
      executedFront_mem := fun _ h => by
        rw [hp_all.executedFront] at h; simp [WorkState.empty] at h
      executedBack_mem := fun _ h => by
        rw [hp_all.executedBack] at h; simp [WorkState.empty] at h }
  have hU : (initWorkState idx initList statesList).delta' ∪
      (initWorkState idx initList statesList).eta.toFinset =
      (initWorkState idx initList statesList).seen := CoreInv.delta_union_eta_eq g h3.1
  have habs : AbstractWorklistInv g A initTrans
      (initWorkState idx initList statesList).delta'
      (initWorkState idx initList statesList).eta.toFinset :=
    { init_sub := fun t ht => by
        rw [hU]; exact h3.2.2.1 (h2.2.2.1 (h1.mem_seen t (List.mem_toFinset.mp ht)))
      term_closed := fun r hr a q q' ho hm => by
        rw [hU]
        exact h3.2.2.1 (h2.2.2.2.1 (r, a)
          (mem_buildRuleIndex_term.mpr ⟨(hrules r).mpr hr, ho⟩) q q' hm)
      eps_closed := fun r hr ho q => by
        rw [hU]
        exact h3.2.2.2.1 r (mem_buildRuleIndex_eps.mpr ⟨(hrules r).mpr hr, ho⟩) q
      unit_closed := fun _ _ _ _ _ _ hm => by rw [hdelta_empty] at hm; simp at hm
      bin_closed := fun _ _ _ _ _ _ _ _ _ hm => by rw [hdelta_empty] at hm; simp at hm
      sound := fun t ht => by rw [hU] at ht; exact h3.1.sound t ht }
  have hinit_eq : initWorkState idx initList statesList =
      idx.epsRules.foldl f3 (idx.termRules.foldl f2 st1) := rfl
  refine ⟨hfull, habs, ?_, ?_, ?_⟩
  · rw [hinit_eq]
    exact h3.2.2.2.2.1.trans (h2.2.2.2.2.1.trans h1_d)
  · rw [hinit_eq, h3.2.2.2.2.2.1]
    have htr_le : idx.termRules.length ≤ g.rules.card := hlenR ▸ length_termRules_le rulesList
    have h2t := h2.2.2.2.2.2.1; rw [h1_t, Nat.zero_add] at h2t
    exact h2t.trans (Nat.mul_le_mul_right _ htr_le)
  · rw [hinit_eq, h3.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h1_e, Nat.zero_add, hlenS]
    exact Nat.mul_le_mul_right _ (hlenR ▸ length_epsRules_le rulesList)

end WorklistInit

end Papers.arxiv_2410_19386
