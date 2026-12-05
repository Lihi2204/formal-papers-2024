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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2410_19386.Defs
public import Papers.arxiv_2410_19386.ExtendedCNF
public import Papers.arxiv_2410_19386.Saturation
public import Papers.arxiv_2410_19386.WorklistAbstract
public import Papers.arxiv_2410_19386.WorklistState
public import Papers.arxiv_2410_19386.WorklistInit

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Concrete Worklist Loop, Complexity & Parsing (`arXiv:2410.19386`, Section 4)

Formalization of the main loop, exact space/time complexity analysis (`main.tex:464-512`),
and transition-annotation parsing mechanism (`main.tex:548-558`) from Javier Esparza, Peter
Rossmanith, and Stefan Schwoon, "A Uniform Framework for Problems on Context-Free Grammars"
(`arXiv:2410.19386`), building on the data structures and initialization phase in
`Papers.arxiv_2410_19386.WorklistState`.

## Main definitions

* `Papers.arxiv_2410_19386.processTrans`: single popped-transition iteration (lines 5–15).
* `Papers.arxiv_2410_19386.runLoop`: fuelled while-loop driver.
* `Papers.arxiv_2410_19386.runPrestarWorklist`: complete concrete worklist algorithm.

## Main results

* `Papers.arxiv_2410_19386.runPrestarWorklist_spec`: termination, exact transition
  correctness `δ' = δ_{pre*}`, language correctness `L = pre*(L(A))`, and reason invariants.
* `Papers.arxiv_2410_19386.runPrestarWorklist_space_bounds`: `O(p s²)` space bounds.
* `Papers.arxiv_2410_19386.runPrestarWorklist_totalOps_le_via_binQuads`: time bound
  parameterized by `(validBinQuads g A).card`.
* `Papers.arxiv_2410_19386.runPrestarWorklist_time_cubic`: `O(p s³)` worst-case time bound.
* `Papers.arxiv_2410_19386.reconstructDerivation_of_mem`: acyclic derivation extraction.
-/

public section

namespace Papers.arxiv_2410_19386

section ConcreteWorklist

variable {T Q : Type*}

/-- Process a single popped transition `t` (lines 6–15 of Figure 2, `main.tex:405-415`),
updating `δ'`, `Back`, `Front`, `η`, `seen`, `reasons`, `ranks`, and exact counters. -/
def processTrans [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N]
    (idx : RuleIndex T N) (st : WorkState T N Q) (t : Trans T N Q)
    (rest : List (Trans T N Q)) : WorkState T N Q :=
  let st0 : WorkState T N Q :=
    { st with
      eta := rest
      opsRemove := st.opsRemove + 1 }
  if t ∈ st0.delta' then st0
  else
    let rankVal := st0.delta'.card
    let delta₁ := insert t st0.delta'
    let st1 : WorkState T N Q :=
      match t with
      | (q, .nonterminal B, q') =>
          { st0 with
            delta' := delta₁
            ranks := fun u => if u = t then rankVal else st0.ranks u
            back := fun s C => if s = q ∧ C = B then q' :: st0.back s C else st0.back s C
            front := fun C s => if C = B ∧ s = q' then q :: st0.front C s else st0.front C s }
      | _ =>
          { st0 with
            delta' := delta₁
            ranks := fun u => if u = t then rankVal else st0.ranks u }
    match t with
    | (_, .terminal _, _) => st1
    | (q, .nonterminal B, q') =>
        let st2 := (idx.chainRules B).foldl
          (fun s r =>
            let s' := pushTrans s (q, .nonterminal r.input, q') (.unitRule r B)
            { s' with opsUnit := s'.opsUnit + 1 })
          st1
        let st3 := (idx.frontRules B).foldl
          (fun s ⟨r, C⟩ =>
            let s0 := { s with opsFrontHeader := s.opsFrontHeader + 1 }
            (s0.back q' C).foldl
              (fun s' q'' =>
                let s'' := pushTrans s' (q, .nonterminal r.input, q'') (.binRule r B C q')
                { s'' with
                  opsFrontBody := s''.opsFrontBody + 1
                  executedFront := insert (r, q, q', q'') s''.executedFront })
              s0)
          st2
        (idx.backRules B).foldl
          (fun s ⟨r, C⟩ =>
            let s0 := { s with opsBackHeader := s.opsBackHeader + 1 }
            (s0.front C q).foldl
              (fun s' q'' =>
                let s'' := pushTrans s' (q'', .nonterminal r.input, q') (.binRule r C B q)
                { s'' with
                  opsBackBody := s''.opsBackBody + 1
                  executedBack := insert (r, q'', q, q') s''.executedBack })
              s0)
          st3

/-- Fuelled execution of the while loop (`main.tex:403-415`); fuel `U.card + 1` always
reaches `eta = []`. -/
def runLoop [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N] (idx : RuleIndex T N) :
    ℕ → WorkState T N Q → WorkState T N Q
  | 0, st => st
  | fuel + 1, st =>
      match st.eta with
      | [] => st
      | t :: rest => runLoop idx fuel (processTrans idx st t rest)

/-- Run the complete concrete worklist algorithm of Section 4 (`main.tex:388-512`). -/
def runPrestarWorklist [DecidableEq T] [DecidableEq Q] [Fintype Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (rulesList : List (ContextFreeRule T g.NT))
    (initList : List (Trans T g.NT Q)) (statesList : List Q) : WorkState T g.NT Q :=
  let idx := buildRuleIndex rulesList
  let st0 := initWorkState idx initList statesList
  let U := workUniverse g initList.toFinset
  runLoop idx (U.card + 1) st0

/-- Compact record of counters preserved during the front-rules loop (`l_for1`). -/
private structure FrontPreserved {N : Type*} (s s' : WorkState T N Q) : Prop where
  opsRemove : s'.opsRemove = s.opsRemove
  opsUnit : s'.opsUnit = s.opsUnit
  opsBackHeader : s'.opsBackHeader = s.opsBackHeader
  opsBackBody : s'.opsBackBody = s.opsBackBody
  executedBack : s'.executedBack = s.executedBack
  opsInitDelta : s'.opsInitDelta = s.opsInitDelta
  opsInitTerm : s'.opsInitTerm = s.opsInitTerm
  opsInitEps : s'.opsInitEps = s.opsInitEps

private theorem FrontPreserved.refl {N : Type*} (s : WorkState T N Q) : FrontPreserved s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem FrontPreserved.trans {N : Type*} {s₁ s₂ s₃ : WorkState T N Q}
    (h₁ : FrontPreserved s₁ s₂) (h₂ : FrontPreserved s₂ s₃) : FrontPreserved s₁ s₃ :=
  ⟨h₂.opsRemove.trans h₁.opsRemove, h₂.opsUnit.trans h₁.opsUnit,
   h₂.opsBackHeader.trans h₁.opsBackHeader, h₂.opsBackBody.trans h₁.opsBackBody,
   h₂.executedBack.trans h₁.executedBack, h₂.opsInitDelta.trans h₁.opsInitDelta,
   h₂.opsInitTerm.trans h₁.opsInitTerm, h₂.opsInitEps.trans h₁.opsInitEps⟩

/-- Compact record of counters preserved during the back-rules loop (`l_for2`). -/
private structure BackPreserved {N : Type*} (s s' : WorkState T N Q) : Prop where
  opsRemove : s'.opsRemove = s.opsRemove
  opsUnit : s'.opsUnit = s.opsUnit
  opsFrontHeader : s'.opsFrontHeader = s.opsFrontHeader
  opsFrontBody : s'.opsFrontBody = s.opsFrontBody
  executedFront : s'.executedFront = s.executedFront
  opsInitDelta : s'.opsInitDelta = s.opsInitDelta
  opsInitTerm : s'.opsInitTerm = s.opsInitTerm
  opsInitEps : s'.opsInitEps = s.opsInitEps

private theorem BackPreserved.refl {N : Type*} (s : WorkState T N Q) : BackPreserved s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem BackPreserved.trans {N : Type*} {s₁ s₂ s₃ : WorkState T N Q}
    (h₁ : BackPreserved s₁ s₂) (h₂ : BackPreserved s₂ s₃) : BackPreserved s₁ s₃ :=
  ⟨h₂.opsRemove.trans h₁.opsRemove, h₂.opsUnit.trans h₁.opsUnit,
   h₂.opsFrontHeader.trans h₁.opsFrontHeader, h₂.opsFrontBody.trans h₁.opsFrontBody,
   h₂.executedFront.trans h₁.executedFront, h₂.opsInitDelta.trans h₁.opsInitDelta,
   h₂.opsInitTerm.trans h₁.opsInitTerm, h₂.opsInitEps.trans h₁.opsInitEps⟩

/-- Result record for the outer `frontRules` fold in `processTrans`. -/
private structure FrontOuterRes [DecidableEq T] [DecidableEq Q] [Fintype Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (A : NFA (Symbol T g.NT) Q) (initTrans delta₁ : Finset (Trans T g.NT Q))
    (q q' : Q) (frs : List (ContextFreeRule T g.NT × g.NT))
    (s s' : WorkState T g.NT Q) : Prop where
  core : CoreInv g A initTrans s'
  delta_eq : s'.delta' = delta₁
  seen_sub : s.seen ⊆ s'.seen
  mem_seen : ∀ p ∈ frs, ∀ q'', (q', .nonterminal p.2, q'') ∈ delta₁ →
    (q, .nonterminal p.1.input, q'') ∈ s'.seen
  opsFrontHeader : s'.opsFrontHeader = s.opsFrontHeader + frs.length
  opsFrontBody : s'.opsFrontBody = s'.executedFront.card
  executedFront_sub : s'.executedFront ⊆ validBinQuads g A
  executedFront_mem : ∀ x ∈ s'.executedFront,
    ∃ B' C', x.1.output = [.nonterminal B', .nonterminal C'] ∧
      (x.2.1, .nonterminal B', x.2.2.1) ∈ delta₁
  pres : FrontPreserved s s'

/-- Result record for the outer `backRules` fold in `processTrans`. -/
private structure BackOuterRes [DecidableEq T] [DecidableEq Q] [Fintype Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (A : NFA (Symbol T g.NT) Q) (initTrans delta₁ : Finset (Trans T g.NT Q))
    (q q' : Q) (brs : List (ContextFreeRule T g.NT × g.NT))
    (s s' : WorkState T g.NT Q) : Prop where
  core : CoreInv g A initTrans s'
  delta_eq : s'.delta' = delta₁
  seen_sub : s.seen ⊆ s'.seen
  mem_seen : ∀ p ∈ brs, ∀ q'', (q'', .nonterminal p.2, q) ∈ delta₁ →
    (q'', .nonterminal p.1.input, q') ∈ s'.seen
  opsBackHeader : s'.opsBackHeader = s.opsBackHeader + brs.length
  opsBackBody : s'.opsBackBody = s'.executedBack.card
  executedBack_sub : s'.executedBack ⊆ validBinQuads g A
  executedBack_mem : ∀ x ∈ s'.executedBack,
    ∃ B' C', x.1.output = [.nonterminal B', .nonterminal C'] ∧
      (x.2.2.1, .nonterminal C', x.2.2.2) ∈ delta₁
  pres : BackPreserved s s'

private theorem processTrans_inv [DecidableEq T] [DecidableEq Q] [Fintype Q]
    {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {A : NFA (Symbol T g.NT) Q}
    {rulesList : List (ContextFreeRule T g.NT)} {initTrans : Finset (Trans T g.NT Q)}
    (hrules : ∀ r, r ∈ rulesList ↔ r ∈ g.rules) (hndR : rulesList.Nodup)
    {st : WorkState T g.NT Q} {t : Trans T g.NT Q} {rest : List (Trans T g.NT Q)}
    (heta : st.eta = t :: rest)
    (hinv : FullWorkInv g A initTrans st)
    (habs : AbstractWorklistInv g A initTrans st.delta' st.eta.toFinset) :
    let st' := processTrans (buildRuleIndex rulesList) st t rest
    FullWorkInv g A initTrans st' ∧
    AbstractWorklistInv g A initTrans st'.delta' st'.eta.toFinset ∧
    st'.delta'.card = st.delta'.card + 1 ∧
    st'.opsInitDelta = st.opsInitDelta ∧
    st'.opsInitTerm = st.opsInitTerm ∧
    st'.opsInitEps = st.opsInitEps := by
  set idx := buildRuleIndex rulesList
  have ht_in_eta : t ∈ st.eta := by rw [heta]; exact List.mem_cons_self
  have ht_seen : t ∈ st.seen := ((hinv.mem_eta_iff t).mp ht_in_eta).1
  have ht_nd : t ∉ st.delta' := ((hinv.mem_eta_iff t).mp ht_in_eta).2
  have hrest_nd : rest.Nodup := (List.nodup_cons.mp (heta ▸ hinv.eta_nodup)).2
  have ht_nrest : t ∉ rest := (List.nodup_cons.mp (heta ▸ hinv.eta_nodup)).1
  have ht_sound : PrestarStep g A t.1 t.2.1 t.2.2 := hinv.sound t ht_seen
  let delta₁ := insert t st.delta'
  have hdelta₁_card : delta₁.card = st.delta'.card + 1 := Finset.card_insert_of_notMem ht_nd
  have hseen_old := CoreInv.delta_union_eta_eq g hinv.toCoreInv
  have hrest_iff : ∀ u, u ∈ rest ↔ u ∈ st.seen ∧ u ∉ delta₁ := by
    intro u
    have h := hinv.mem_eta_iff u; rw [heta, List.mem_cons] at h
    constructor
    · intro hu
      have hne : u ≠ t := fun heq => ht_nrest (heq ▸ hu)
      have ⟨hs, hnd⟩ := h.mp (Or.inr hu)
      exact ⟨hs, fun hm => (Finset.mem_insert.mp hm).elim hne hnd⟩
    · rintro ⟨hs, hnd⟩
      have hne : u ≠ t := fun heq => hnd (heq ▸ Finset.mem_insert_self _ _)
      exact (h.mpr ⟨hs, fun hd => hnd (Finset.mem_insert_of_mem hd)⟩).resolve_left hne
  let ranks₁ : Trans T g.NT Q → ℕ := fun u => if u = t then st.delta'.card else st.ranks u
  have hranks₁_lt : ∀ u ∈ delta₁, ranks₁ u < delta₁.card := by
    intro u hu; rw [hdelta₁_card]
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simp [ranks₁]
    · have hne : u ≠ t := fun h => ht_nd (h ▸ hu)
      simp only [ranks₁, hne, ↓reduceIte]; have := hinv.ranks_lt u hu; omega
  have hreasons₁ : ∀ u ∈ st.seen, ∃ rsn, st.reasons u = some rsn ∧
      ValidReason g initTrans delta₁ ranks₁ u rsn := fun u hu => by
    obtain ⟨rsn, hrsn, hv⟩ := hinv.reasons_valid u hu
    exact ⟨rsn, hrsn, validReason_mono_delta g ht_nd hinv.ranks_lt hv⟩
  dsimp only [processTrans]; simp only [ht_nd, ↓reduceIte]
  rcases t with ⟨q, sym, q'⟩
  cases sym with
  | terminal a =>
    have hcore' : CoreInv g A initTrans
        { st with eta := rest, opsRemove := st.opsRemove + 1, delta' := delta₁, ranks := ranks₁ } :=
      { delta_sub_seen := Finset.insert_subset ht_seen hinv.delta_sub_seen
        seen_sub_univ := hinv.seen_sub_univ
        eta_nodup := hrest_nd
        mem_eta_iff := hrest_iff
        back_nodup := hinv.back_nodup
        mem_back_iff := fun s B s' => by rw [hinv.mem_back_iff]; simp [delta₁]
        front_nodup := hinv.front_nodup
        mem_front_iff := fun B s' s => by rw [hinv.mem_front_iff]; simp [delta₁]
        ranks_lt := hranks₁_lt
        reasons_valid := hreasons₁
        sound := hinv.sound }
    have hfull' : FullWorkInv g A initTrans _ :=
      { toCoreInv := hcore'
        opsRemove_eq := by dsimp only; rw [hdelta₁_card, hinv.opsRemove_eq]
        opsUnit_eq := by
          dsimp only; rw [hinv.opsUnit_eq]
          exact (unitPairsCount_insert_terminal g ht_nd).symm
        opsFrontHeader_eq := by
          dsimp only; rw [hinv.opsFrontHeader_eq]
          exact (frontHeaderCount_insert_terminal g ht_nd).symm
        opsBackHeader_eq := by
          dsimp only; rw [hinv.opsBackHeader_eq]
          exact (backHeaderCount_insert_terminal g ht_nd).symm
        opsFrontBody_eq := hinv.opsFrontBody_eq
        opsBackBody_eq := hinv.opsBackBody_eq
        executedFront_sub := hinv.executedFront_sub
        executedBack_sub := hinv.executedBack_sub
        executedFront_mem := fun x hx => by
          obtain ⟨B, C, ho, hm⟩ := hinv.executedFront_mem x hx
          exact ⟨B, C, ho, Finset.mem_insert_of_mem hm⟩
        executedBack_mem := fun x hx => by
          obtain ⟨B, C, ho, hm⟩ := hinv.executedBack_mem x hx
          exact ⟨B, C, ho, Finset.mem_insert_of_mem hm⟩ }
    have hU' := CoreInv.delta_union_eta_eq g hcore'
    have habs' : AbstractWorklistInv g A initTrans delta₁ rest.toFinset :=
      { init_sub := fun u hu => by rw [hU']; exact hseen_old ▸ habs.init_sub hu
        term_closed := fun r hr a' s s' ho hm => by
          rw [hU']; exact hseen_old ▸ habs.term_closed r hr a' s s' ho hm
        eps_closed := fun r hr ho s => by
          rw [hU']; exact hseen_old ▸ habs.eps_closed r hr ho s
        unit_closed := fun r hr B s s' ho hm => by
          rw [hU']
          rcases Finset.mem_insert.mp hm with heq | hm
          · cases heq
          · exact hseen_old ▸ habs.unit_closed r hr B s s' ho hm
        bin_closed := fun r hr B C s mid s' ho h1 h2 => by
          rw [hU']
          rcases Finset.mem_insert.mp h1 with h1eq | h1
          · cases h1eq
          · rcases Finset.mem_insert.mp h2 with h2eq | h2
            · cases h2eq
            · exact hseen_old ▸ habs.bin_closed r hr B C s mid s' ho h1 h2
        sound := fun u hu => by rw [hU'] at hu; exact hinv.sound u hu }
    exact ⟨hfull', habs', hdelta₁_card, rfl, rfl, rfl⟩
  | nonterminal B =>
    let back₁ : Q → g.NT → List Q :=
      fun s C => if s = q ∧ C = B then q' :: st.back s C else st.back s C
    let front₁ : g.NT → Q → List Q :=
      fun C s => if C = B ∧ s = q' then q :: st.front C s else st.front C s
    let st1 : WorkState T g.NT Q :=
      { st with
        eta := rest
        opsRemove := st.opsRemove + 1
        delta' := delta₁
        ranks := ranks₁
        back := back₁
        front := front₁ }
    have hback₁_iff : ∀ s C s', s' ∈ back₁ s C ↔ (s, .nonterminal C, s') ∈ delta₁ := by
      intro s C s'; dsimp only [back₁, delta₁]; split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        simp [hinv.mem_back_iff]
      · rw [hinv.mem_back_iff, Finset.mem_insert]
        exact ⟨Or.inr, fun h1 => h1.elim (fun heq => False.elim <| by
          obtain ⟨hs, hrest⟩ := Prod.mk.inj heq
          obtain ⟨hC, _⟩ := Prod.mk.inj hrest
          exact h ⟨hs, Symbol.nonterminal.inj hC⟩) id⟩
    have hfront₁_iff : ∀ C s' s, s ∈ front₁ C s' ↔ (s, .nonterminal C, s') ∈ delta₁ := by
      intro C s' s; dsimp only [front₁, delta₁]; split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        simp [hinv.mem_front_iff]
      · rw [hinv.mem_front_iff, Finset.mem_insert]
        exact ⟨Or.inr, fun h1 => h1.elim (fun heq => False.elim <| by
          obtain ⟨_, hrest⟩ := Prod.mk.inj heq
          obtain ⟨hC, hs'⟩ := Prod.mk.inj hrest
          exact h ⟨Symbol.nonterminal.inj hC, hs'⟩) id⟩
    have hcore1 : CoreInv g A initTrans st1 :=
      { delta_sub_seen := Finset.insert_subset ht_seen hinv.delta_sub_seen
        seen_sub_univ := hinv.seen_sub_univ
        eta_nodup := hrest_nd
        mem_eta_iff := hrest_iff
        back_nodup := fun s C => by
          dsimp only [st1, back₁]; split_ifs with h
          · obtain ⟨rfl, rfl⟩ := h
            exact List.nodup_cons.mpr
              ⟨by rw [hinv.mem_back_iff]; exact ht_nd, hinv.back_nodup s C⟩
          · exact hinv.back_nodup s C
        mem_back_iff := hback₁_iff
        front_nodup := fun C s' => by
          dsimp only [st1, front₁]; split_ifs with h
          · obtain ⟨rfl, rfl⟩ := h
            exact List.nodup_cons.mpr
              ⟨by rw [hinv.mem_front_iff]; exact ht_nd, hinv.front_nodup C s'⟩
          · exact hinv.front_nodup C s'
        mem_front_iff := hfront₁_iff
        ranks_lt := hranks₁_lt
        reasons_valid := hreasons₁
        sound := hinv.sound }
    have ht_in_d1 : (q, .nonterminal B, q') ∈ delta₁ := Finset.mem_insert_self _ _
    have hdelta₁_sound : ∀ u ∈ delta₁, PrestarStep g A u.1 u.2.1 u.2.2 := fun u hu =>
      hinv.sound u (Finset.insert_subset ht_seen hinv.delta_sub_seen hu)
    let fC : WorkState T g.NT Q → ContextFreeRule T g.NT → WorkState T g.NT Q := fun s r =>
      let s' := pushTrans s (q, .nonterminal r.input, q') (.unitRule r B)
      { s' with opsUnit := s'.opsUnit + 1 }
    let st2 := (idx.chainRules B).foldl fC st1
    have hC := foldl_push_core g fC (fun r => (q, .nonterminal r.input, q'))
      (fun r => .unitRule r B) (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (idx.chainRules B) st1 hcore1
      (fun r hr => by
        obtain ⟨hm, ho⟩ := mem_buildRuleIndex_chain.mp hr
        have hrg := (hrules r).mp hm
        exact ⟨mem_workUniverse_of_rule g initTrans hrg q q',
          PrestarStep.saturate hrg (ho ▸ PrestarPath.cons ht_sound (PrestarPath.nil q')),
          fun hnd => (validReason_unitRule_iff ..).mpr
            ⟨hrg, rfl, ho, ht_in_d1, fun h => absurd h hnd⟩⟩)
    let fFin (r : ContextFreeRule T g.NT) (C : g.NT) :
        WorkState T g.NT Q → Q → WorkState T g.NT Q := fun s q'' =>
      let s'' := pushTrans s (q, .nonterminal r.input, q'') (.binRule r B C q')
      { s'' with
        opsFrontBody := s''.opsFrontBody + 1
        executedFront := insert (r, q, q', q'') s''.executedFront }
    let fF : WorkState T g.NT Q → ContextFreeRule T g.NT × g.NT → WorkState T g.NT Q :=
      fun s p =>
        let s0 := { s with opsFrontHeader := s.opsFrontHeader + 1 }
        (s0.back q' p.2).foldl (fFin p.1 p.2) s0
    have hF_in_ef : ∀ (r : ContextFreeRule T g.NT) (C : g.NT) (qs : List Q)
        (s : WorkState T g.NT Q),
        r ∈ g.rules → r.output = [.nonterminal B, .nonterminal C] →
        qs.Nodup → (∀ q'' ∈ qs, (q', .nonterminal C, q'') ∈ delta₁) →
        (∀ q'' ∈ qs, (r, q, q', q'') ∉ s.executedFront) →
        s.opsFrontBody = s.executedFront.card → s.executedFront ⊆ validBinQuads g A →
        (∀ x ∈ s.executedFront, ∃ B' C', x.1.output = [.nonterminal B', .nonterminal C'] ∧
          (x.2.1, .nonterminal B', x.2.2.1) ∈ delta₁) →
        let s' := qs.foldl (fFin r C) s
        s'.opsFrontBody = s'.executedFront.card ∧ s'.executedFront ⊆ validBinQuads g A ∧
        (∀ x ∈ s'.executedFront, ∃ B' C', x.1.output = [.nonterminal B', .nonterminal C'] ∧
          (x.2.1, .nonterminal B', x.2.2.1) ∈ delta₁) ∧
        (∀ r' q1 mid q2, (r', q1, mid, q2) ∈ s'.executedFront →
          (r', q1, mid, q2) ∈ s.executedFront ∨ r' = r) := by
      intro r C qs
      induction qs with
      | nil => intro s _ _ _ _ _ h1 h2 h3; exact ⟨h1, h2, h3, fun _ _ _ _ h => Or.inl h⟩
      | cons q'' qs ih =>
        intro s hr ho hqnd hqm hqne hfb hfs hfm
        rw [List.nodup_cons] at hqnd
        have hq''_d1 := hqm q'' List.mem_cons_self
        have hquad : (r, q, q', q'') ∈ validBinQuads g A :=
          (mem_validBinQuads_iff g A _).mpr ⟨hr, B, C, ho, ht_sound, hdelta₁_sound _ hq''_d1⟩
        have hef1 : (fFin r C s q'').executedFront = insert (r, q, q', q'') s.executedFront := by
          dsimp only [fFin]; rw [pushTrans_executedFront]
        have hfb1 : (fFin r C s q'').opsFrontBody = (fFin r C s q'').executedFront.card := by
          have h1 : (fFin r C s q'').opsFrontBody = s.opsFrontBody + 1 := by
            dsimp only [fFin]; rw [pushTrans_opsFrontBody]
          rw [h1, hef1, Finset.card_insert_of_notMem (hqne q'' List.mem_cons_self), hfb]
        have hrec := ih (fFin r C s q'') hr ho hqnd.2
          (fun u hu => hqm u (List.mem_cons_of_mem _ hu))
          (fun u hu hm => by
            rw [hef1, Finset.mem_insert] at hm
            rcases hm with heq | hm
            · exact hqnd.1 ((by simpa using heq : u = q'') ▸ hu)
            · exact hqne u (List.mem_cons_of_mem _ hu) hm)
          hfb1 (by rw [hef1]; exact Finset.insert_subset hquad hfs)
          (fun x hx => by
            rw [hef1, Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact ⟨B, C, ho, ht_in_d1⟩
            · exact hfm x hx)
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun r' q1 mid q2 hx => ?_⟩
        rcases hrec.2.2.2 r' q1 mid q2 hx with hx1 | rfl
        · rw [hef1, Finset.mem_insert] at hx1
          exact hx1.elim (fun heq => Or.inr (Prod.mk.inj heq).1) Or.inl
        · exact Or.inr rfl
    have hF_outer : ∀ (frs : List (ContextFreeRule T g.NT × g.NT)) (s : WorkState T g.NT Q),
        (frs.map Prod.fst).Nodup →
        (∀ p ∈ frs, p.1 ∈ g.rules ∧ p.1.output = [.nonterminal B, .nonterminal p.2]) →
        (∀ p ∈ frs, ∀ q'', (p.1, q, q', q'') ∉ s.executedFront) →
        CoreInv g A initTrans s → s.delta' = delta₁ →
        s.opsFrontBody = s.executedFront.card → s.executedFront ⊆ validBinQuads g A →
        (∀ x ∈ s.executedFront, ∃ B' C', x.1.output = [.nonterminal B', .nonterminal C'] ∧
          (x.2.1, .nonterminal B', x.2.2.1) ∈ delta₁) →
        FrontOuterRes g A initTrans delta₁ q q' frs s (frs.foldl fF s) := by
      intro frs
      induction frs with
      | nil =>
        intro s _ _ _ hc hd hfb hfs hfm
        exact ⟨hc, hd, Finset.Subset.rfl, fun _ h => by simp at h, rfl, hfb, hfs, hfm,
          FrontPreserved.refl s⟩
      | cons p frs ih =>
        intro s hndf hfp hne hc hd hfb hfs hfm
        rw [List.map_cons, List.nodup_cons] at hndf
        obtain ⟨hr, ho⟩ := hfp p List.mem_cons_self
        let s0 := { s with opsFrontHeader := s.opsFrontHeader + 1 }
        have hc0 : CoreInv g A initTrans s0 :=
          { delta_sub_seen := hc.delta_sub_seen, seen_sub_univ := hc.seen_sub_univ,
            eta_nodup := hc.eta_nodup, mem_eta_iff := hc.mem_eta_iff,
            back_nodup := hc.back_nodup, mem_back_iff := hc.mem_back_iff,
            front_nodup := hc.front_nodup, mem_front_iff := hc.mem_front_iff,
            ranks_lt := hc.ranks_lt, reasons_valid := hc.reasons_valid, sound := hc.sound }
        have hq_mem : ∀ q'' ∈ s0.back q' p.2, (q', .nonterminal p.2, q'') ∈ delta₁ :=
          fun q'' hq'' => hd ▸ (hc.mem_back_iff q' p.2 q'').mp hq''
        have hinC := foldl_push_core g (fFin p.1 p.2)
          (fun q'' => (q, .nonterminal p.1.input, q''))
          (fun _ => .binRule p.1 B p.2 q') (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          (s0.back q' p.2) s0 hc0 (fun q'' hq'' => by
            have hm := hq_mem q'' hq''
            exact ⟨mem_workUniverse_of_rule g initTrans hr q q'',
              PrestarStep.saturate hr
                (ho ▸ PrestarPath.cons ht_sound
                  (PrestarPath.cons (hdelta₁_sound _ hm) (PrestarPath.nil q''))),
              fun hnd => (validReason_binRule_iff ..).mpr
                ⟨hr, rfl, ho, hd.symm ▸ ht_in_d1, hd.symm ▸ hm, fun h => absurd h hnd⟩⟩)
        have hinE := hF_in_ef p.1 p.2 (s0.back q' p.2) s0 hr ho (hc.back_nodup q' p.2) hq_mem
          (fun q'' _ => hne p List.mem_cons_self q'') hfb hfs hfm
        have hinP : FrontPreserved s (fF s p) :=
          ⟨foldl_const WorkState.opsRemove (fFin p.1 p.2) (fun w _ => pushTrans_opsRemove w _ _) _
             s0,
           foldl_const WorkState.opsUnit (fFin p.1 p.2) (fun w _ => pushTrans_opsUnit w _ _) _ s0,
           foldl_const WorkState.opsBackHeader (fFin p.1 p.2)
             (fun w _ => pushTrans_opsBackHeader w _ _) _ s0,
           foldl_const WorkState.opsBackBody (fFin p.1 p.2)
             (fun w _ => pushTrans_opsBackBody w _ _) _ s0,
           foldl_const WorkState.executedBack (fFin p.1 p.2)
             (fun w _ => pushTrans_executedBack w _ _) _ s0,
           foldl_const WorkState.opsInitDelta (fFin p.1 p.2)
             (fun w _ => pushTrans_opsInitDelta w _ _) _ s0,
           foldl_const WorkState.opsInitTerm (fFin p.1 p.2)
             (fun w _ => pushTrans_opsInitTerm w _ _) _ s0,
           foldl_const WorkState.opsInitEps (fFin p.1 p.2)
             (fun w _ => pushTrans_opsInitEps w _ _) _ s0⟩
        have hrec := ih (fF s p) hndf.2 (fun p' hp' => hfp p' (List.mem_cons_of_mem _ hp'))
          (fun p' hp' q'' hm => by
            rcases hinE.2.2.2 p'.1 q q' q'' hm with h0 | heq
            · exact hne p' (List.mem_cons_of_mem _ hp') q'' h0
            · exact hndf.1 (List.mem_map.mpr ⟨p', hp', heq⟩))
          hinC.core (hinC.delta_eq.trans hd) hinE.1 hinE.2.1 hinE.2.2.1
        have hfh0 : (fF s p).opsFrontHeader = s.opsFrontHeader + 1 :=
          foldl_const WorkState.opsFrontHeader (fFin p.1 p.2)
            (fun w _ => pushTrans_opsFrontHeader w _ _) _ s0
        refine ⟨hrec.core, hrec.delta_eq, hinC.seen_sub.trans hrec.seen_sub,
          fun p' hp' q'' hm => ?_,
          by simp only [List.foldl_cons, List.length_cons]; rw [hrec.opsFrontHeader, hfh0]; omega,
          hrec.opsFrontBody, hrec.executedFront_sub, hrec.executedFront_mem,
          hinP.trans hrec.pres⟩
        · rcases List.mem_cons.mp hp' with rfl | hp'
          · exact hrec.seen_sub
              (hinC.mem_seen q'' ((hc.mem_back_iff q' p'.2 q'').mpr (hd.symm ▸ hm)))
          · exact hrec.mem_seen p' hp' q'' hm
    let fBin (r : ContextFreeRule T g.NT) (C : g.NT) :
        WorkState T g.NT Q → Q → WorkState T g.NT Q := fun s q'' =>
      let s'' := pushTrans s (q'', .nonterminal r.input, q') (.binRule r C B q)
      { s'' with
        opsBackBody := s''.opsBackBody + 1
        executedBack := insert (r, q'', q, q') s''.executedBack }
    let fB : WorkState T g.NT Q → ContextFreeRule T g.NT × g.NT → WorkState T g.NT Q :=
      fun s p =>
        let s0 := { s with opsBackHeader := s.opsBackHeader + 1 }
        (s0.front p.2 q).foldl (fBin p.1 p.2) s0
    have hB_in_eb : ∀ (r : ContextFreeRule T g.NT) (C : g.NT) (qs : List Q)
        (s : WorkState T g.NT Q),
        r ∈ g.rules → r.output = [.nonterminal C, .nonterminal B] →
        qs.Nodup → (∀ q'' ∈ qs, (q'', .nonterminal C, q) ∈ delta₁) →
        (∀ q'' ∈ qs, (r, q'', q, q') ∉ s.executedBack) →
        s.opsBackBody = s.executedBack.card → s.executedBack ⊆ validBinQuads g A →
        (∀ x ∈ s.executedBack, ∃ B' C', x.1.output = [.nonterminal B', .nonterminal C'] ∧
          (x.2.2.1, .nonterminal C', x.2.2.2) ∈ delta₁) →
        let s' := qs.foldl (fBin r C) s
        s'.opsBackBody = s'.executedBack.card ∧ s'.executedBack ⊆ validBinQuads g A ∧
        (∀ x ∈ s'.executedBack, ∃ B' C', x.1.output = [.nonterminal B', .nonterminal C'] ∧
          (x.2.2.1, .nonterminal C', x.2.2.2) ∈ delta₁) ∧
        (∀ r' q1 mid q2, (r', q1, mid, q2) ∈ s'.executedBack →
          (r', q1, mid, q2) ∈ s.executedBack ∨ r' = r) := by
      intro r C qs
      induction qs with
      | nil => intro s _ _ _ _ _ h1 h2 h3; exact ⟨h1, h2, h3, fun _ _ _ _ h => Or.inl h⟩
      | cons q'' qs ih =>
        intro s hr ho hqnd hqm hqne hbb hbs hbm
        rw [List.nodup_cons] at hqnd
        have hq''_d1 := hqm q'' List.mem_cons_self
        have hquad : (r, q'', q, q') ∈ validBinQuads g A :=
          (mem_validBinQuads_iff g A _).mpr ⟨hr, C, B, ho, hdelta₁_sound _ hq''_d1, ht_sound⟩
        have heb1 : (fBin r C s q'').executedBack = insert (r, q'', q, q') s.executedBack := by
          dsimp only [fBin]; rw [pushTrans_executedBack]
        have hbb1 : (fBin r C s q'').opsBackBody = (fBin r C s q'').executedBack.card := by
          have h1 : (fBin r C s q'').opsBackBody = s.opsBackBody + 1 := by
            dsimp only [fBin]; rw [pushTrans_opsBackBody]
          rw [h1, heb1, Finset.card_insert_of_notMem (hqne q'' List.mem_cons_self), hbb]
        have hrec := ih (fBin r C s q'') hr ho hqnd.2
          (fun u hu => hqm u (List.mem_cons_of_mem _ hu))
          (fun u hu hm => by
            rw [heb1, Finset.mem_insert] at hm
            rcases hm with heq | hm
            · exact hqnd.1 ((by simpa using heq : u = q'') ▸ hu)
            · exact hqne u (List.mem_cons_of_mem _ hu) hm)
          hbb1 (by rw [heb1]; exact Finset.insert_subset hquad hbs)
          (fun x hx => by
            rw [heb1, Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact ⟨C, B, ho, ht_in_d1⟩
            · exact hbm x hx)
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun r' q1 mid q2 hx => ?_⟩
        rcases hrec.2.2.2 r' q1 mid q2 hx with hx1 | rfl
        · rw [heb1, Finset.mem_insert] at hx1
          exact hx1.elim (fun heq => Or.inr (Prod.mk.inj heq).1) Or.inl
        · exact Or.inr rfl
    have hB_outer : ∀ (brs : List (ContextFreeRule T g.NT × g.NT)) (s : WorkState T g.NT Q),
        (brs.map Prod.fst).Nodup →
        (∀ p ∈ brs, p.1 ∈ g.rules ∧ p.1.output = [.nonterminal p.2, .nonterminal B]) →
        (∀ p ∈ brs, ∀ q'', (p.1, q'', q, q') ∉ s.executedBack) →
        CoreInv g A initTrans s → s.delta' = delta₁ →
        s.opsBackBody = s.executedBack.card → s.executedBack ⊆ validBinQuads g A →
        (∀ x ∈ s.executedBack, ∃ B' C', x.1.output = [.nonterminal B', .nonterminal C'] ∧
          (x.2.2.1, .nonterminal C', x.2.2.2) ∈ delta₁) →
        BackOuterRes g A initTrans delta₁ q q' brs s (brs.foldl fB s) := by
      intro brs
      induction brs with
      | nil =>
        intro s _ _ _ hc hd hbb hbs hbm
        exact ⟨hc, hd, Finset.Subset.rfl, fun _ h => by simp at h, rfl, hbb, hbs, hbm,
          BackPreserved.refl s⟩
      | cons p brs ih =>
        intro s hndb hbp hne hc hd hbb hbs hbm
        rw [List.map_cons, List.nodup_cons] at hndb
        obtain ⟨hr, ho⟩ := hbp p List.mem_cons_self
        let s0 := { s with opsBackHeader := s.opsBackHeader + 1 }
        have hc0 : CoreInv g A initTrans s0 :=
          { delta_sub_seen := hc.delta_sub_seen, seen_sub_univ := hc.seen_sub_univ,
            eta_nodup := hc.eta_nodup, mem_eta_iff := hc.mem_eta_iff,
            back_nodup := hc.back_nodup, mem_back_iff := hc.mem_back_iff,
            front_nodup := hc.front_nodup, mem_front_iff := hc.mem_front_iff,
            ranks_lt := hc.ranks_lt, reasons_valid := hc.reasons_valid, sound := hc.sound }
        have hq_mem : ∀ q'' ∈ s0.front p.2 q, (q'', .nonterminal p.2, q) ∈ delta₁ :=
          fun q'' hq'' => hd ▸ (hc.mem_front_iff p.2 q q'').mp hq''
        have hinC := foldl_push_core g (fBin p.1 p.2)
          (fun q'' => (q'', .nonterminal p.1.input, q'))
          (fun _ => .binRule p.1 p.2 B q) (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          (s0.front p.2 q) s0 hc0 (fun q'' hq'' => by
            have hm := hq_mem q'' hq''
            exact ⟨mem_workUniverse_of_rule g initTrans hr q'' q',
              PrestarStep.saturate hr
                (ho ▸ PrestarPath.cons (hdelta₁_sound _ hm)
                  (PrestarPath.cons ht_sound (PrestarPath.nil q'))),
              fun hnd => (validReason_binRule_iff ..).mpr
                ⟨hr, rfl, ho, hd.symm ▸ hm, hd.symm ▸ ht_in_d1, fun h => absurd h hnd⟩⟩)
        have hinE := hB_in_eb p.1 p.2 (s0.front p.2 q) s0 hr ho (hc.front_nodup p.2 q) hq_mem
          (fun q'' _ => hne p List.mem_cons_self q'') hbb hbs hbm
        have hinP : BackPreserved s (fB s p) :=
          ⟨foldl_const WorkState.opsRemove (fBin p.1 p.2) (fun w _ => pushTrans_opsRemove w _ _) _
             s0,
           foldl_const WorkState.opsUnit (fBin p.1 p.2) (fun w _ => pushTrans_opsUnit w _ _) _ s0,
           foldl_const WorkState.opsFrontHeader (fBin p.1 p.2)
             (fun w _ => pushTrans_opsFrontHeader w _ _) _ s0,
           foldl_const WorkState.opsFrontBody (fBin p.1 p.2)
             (fun w _ => pushTrans_opsFrontBody w _ _) _ s0,
           foldl_const WorkState.executedFront (fBin p.1 p.2)
             (fun w _ => pushTrans_executedFront w _ _) _ s0,
           foldl_const WorkState.opsInitDelta (fBin p.1 p.2)
             (fun w _ => pushTrans_opsInitDelta w _ _) _ s0,
           foldl_const WorkState.opsInitTerm (fBin p.1 p.2)
             (fun w _ => pushTrans_opsInitTerm w _ _) _ s0,
           foldl_const WorkState.opsInitEps (fBin p.1 p.2)
             (fun w _ => pushTrans_opsInitEps w _ _) _ s0⟩
        have hrec := ih (fB s p) hndb.2 (fun p' hp' => hbp p' (List.mem_cons_of_mem _ hp'))
          (fun p' hp' q'' hm => by
            rcases hinE.2.2.2 p'.1 q'' q q' hm with h0 | heq
            · exact hne p' (List.mem_cons_of_mem _ hp') q'' h0
            · exact hndb.1 (List.mem_map.mpr ⟨p', hp', heq⟩))
          hinC.core (hinC.delta_eq.trans hd) hinE.1 hinE.2.1 hinE.2.2.1
        have hbh0 : (fB s p).opsBackHeader = s.opsBackHeader + 1 :=
          foldl_const WorkState.opsBackHeader (fBin p.1 p.2)
            (fun w _ => pushTrans_opsBackHeader w _ _) _ s0
        refine ⟨hrec.core, hrec.delta_eq, hinC.seen_sub.trans hrec.seen_sub,
          fun p' hp' q'' hm => ?_,
          by simp only [List.foldl_cons, List.length_cons]; rw [hrec.opsBackHeader, hbh0]; omega,
          hrec.opsBackBody, hrec.executedBack_sub, hrec.executedBack_mem,
          hinP.trans hrec.pres⟩
        · rcases List.mem_cons.mp hp' with rfl | hp'
          · exact hrec.seen_sub
              (hinC.mem_seen q'' ((hc.mem_front_iff p'.2 q q'').mpr (hd.symm ▸ hm)))
          · exact hrec.mem_seen p' hp' q'' hm
    have hst2_rem : st2.opsRemove = st.opsRemove + 1 :=
      foldl_const WorkState.opsRemove fC (fun w _ => pushTrans_opsRemove w _ _) _ st1
    have hst2_unit : st2.opsUnit = st.opsUnit + (idx.chainRules B).length :=
      foldl_nat_inc WorkState.opsUnit fC (fun w _ => by dsimp [fC]; rw [pushTrans_opsUnit]) _ st1
    have hst2_fh : st2.opsFrontHeader = st.opsFrontHeader :=
      foldl_const WorkState.opsFrontHeader fC (fun w _ => pushTrans_opsFrontHeader w _ _) _ st1
    have hst2_fb : st2.opsFrontBody = st.opsFrontBody :=
      foldl_const WorkState.opsFrontBody fC (fun w _ => pushTrans_opsFrontBody w _ _) _ st1
    have hst2_bh : st2.opsBackHeader = st.opsBackHeader :=
      foldl_const WorkState.opsBackHeader fC (fun w _ => pushTrans_opsBackHeader w _ _) _ st1
    have hst2_bb : st2.opsBackBody = st.opsBackBody :=
      foldl_const WorkState.opsBackBody fC (fun w _ => pushTrans_opsBackBody w _ _) _ st1
    have hst2_ef : st2.executedFront = st.executedFront :=
      foldl_const WorkState.executedFront fC (fun w _ => pushTrans_executedFront w _ _) _ st1
    have hst2_eb : st2.executedBack = st.executedBack :=
      foldl_const WorkState.executedBack fC (fun w _ => pushTrans_executedBack w _ _) _ st1
    have hst2_id : st2.opsInitDelta = st.opsInitDelta :=
      foldl_const WorkState.opsInitDelta fC (fun w _ => pushTrans_opsInitDelta w _ _) _ st1
    have hst2_it : st2.opsInitTerm = st.opsInitTerm :=
      foldl_const WorkState.opsInitTerm fC (fun w _ => pushTrans_opsInitTerm w _ _) _ st1
    have hst2_ie : st2.opsInitEps = st.opsInitEps :=
      foldl_const WorkState.opsInitEps fC (fun w _ => pushTrans_opsInitEps w _ _) _ st1
    have hfront_map_nd : ((idx.frontRules B).map Prod.fst).Nodup := by
      rw [List.nodup_map_iff_inj_on (nodup_buildRuleIndex_front hndR B)]
      intro p₁ hp₁ p₂ hp₂ hfst
      have h1 := (mem_buildRuleIndex_front.mp hp₁).2; rw [hfst] at h1
      have hC' := Symbol.nonterminal.inj
        (List.cons.inj (List.cons.inj (h1.symm.trans (mem_buildRuleIndex_front.mp hp₂).2)).2).1
      exact Prod.ext hfst hC'
    have hback_map_nd : ((idx.backRules B).map Prod.fst).Nodup := by
      rw [List.nodup_map_iff_inj_on (nodup_buildRuleIndex_back hndR B)]
      intro p₁ hp₁ p₂ hp₂ hfst
      have h1 := (mem_buildRuleIndex_back.mp hp₁).2; rw [hfst] at h1
      have hC' := Symbol.nonterminal.inj
        (List.cons.inj (h1.symm.trans (mem_buildRuleIndex_back.mp hp₂).2)).1
      exact Prod.ext hfst hC'
    have hF := hF_outer (idx.frontRules B) st2 hfront_map_nd
      (fun p hp => by
        obtain ⟨hm, ho⟩ := mem_buildRuleIndex_front.mp hp; exact ⟨(hrules p.1).mp hm, ho⟩)
      (fun p hp q'' hm => by
        rw [hst2_ef] at hm
        obtain ⟨B', C', ho', hmem⟩ := hinv.executedFront_mem _ hm
        have hB' := Symbol.nonterminal.inj
          (List.cons.inj (ho'.symm.trans (mem_buildRuleIndex_front.mp hp).2)).1
        exact ht_nd (hB' ▸ hmem))
      hC.core hC.delta_eq (by rw [hst2_fb, hst2_ef]; exact hinv.opsFrontBody_eq)
      (hst2_ef ▸ hinv.executedFront_sub)
      (fun x hx => by
        rw [hst2_ef] at hx
        obtain ⟨B', C', ho', hm'⟩ := hinv.executedFront_mem x hx
        exact ⟨B', C', ho', Finset.mem_insert_of_mem hm'⟩)
    let st3 := (idx.frontRules B).foldl fF st2
    have hB := hB_outer (idx.backRules B) st3 hback_map_nd
      (fun p hp => by
        obtain ⟨hm, ho⟩ := mem_buildRuleIndex_back.mp hp; exact ⟨(hrules p.1).mp hm, ho⟩)
      (fun p hp q'' hm => by
        rw [hF.pres.executedBack, hst2_eb] at hm
        obtain ⟨B', C', ho', hmem⟩ := hinv.executedBack_mem _ hm
        have hC' := Symbol.nonterminal.inj
          (List.cons.inj
            (List.cons.inj (ho'.symm.trans (mem_buildRuleIndex_back.mp hp).2)).2).1
        exact ht_nd (hC' ▸ hmem))
      hF.core hF.delta_eq
      (by rw [hF.pres.opsBackBody, hst2_bb, hF.pres.executedBack, hst2_eb]
          exact hinv.opsBackBody_eq)
      (by rw [hF.pres.executedBack, hst2_eb]; exact hinv.executedBack_sub)
      (fun x hx => by
        rw [hF.pres.executedBack, hst2_eb] at hx
        obtain ⟨B', C', ho', hm'⟩ := hinv.executedBack_mem x hx
        exact ⟨B', C', ho', Finset.mem_insert_of_mem hm'⟩)
    have hseen_grow : st.seen ⊆ ((idx.backRules B).foldl fB st3).seen :=
      (hC.seen_sub.trans hF.seen_sub).trans hB.seen_sub
    have hfull' : FullWorkInv g A initTrans ((idx.backRules B).foldl fB st3) :=
      { toCoreInv := hB.core
        opsRemove_eq := by
          rw [hB.delta_eq, hB.pres.opsRemove, hF.pres.opsRemove, hst2_rem, hdelta₁_card,
            hinv.opsRemove_eq]
        opsUnit_eq := by
          rw [hB.delta_eq, hB.pres.opsUnit, hF.pres.opsUnit, hst2_unit, hinv.opsUnit_eq,
            unitPairsCount_insert_nonterminal g ht_nd, length_chainRules_eq g hrules hndR B]
        opsFrontHeader_eq := by
          rw [hB.delta_eq, hB.pres.opsFrontHeader, hF.opsFrontHeader, hst2_fh,
            hinv.opsFrontHeader_eq, frontHeaderCount_insert_nonterminal g ht_nd,
            length_frontRules_eq g hrules hndR B]
        opsBackHeader_eq := by
          rw [hB.delta_eq, hB.opsBackHeader, hF.pres.opsBackHeader, hst2_bh,
            hinv.opsBackHeader_eq, backHeaderCount_insert_nonterminal g ht_nd,
            length_backRules_eq g hrules hndR B]
        opsFrontBody_eq := by
          rw [hB.pres.opsFrontBody, hB.pres.executedFront]; exact hF.opsFrontBody
        opsBackBody_eq := hB.opsBackBody
        executedFront_sub := by rw [hB.pres.executedFront]; exact hF.executedFront_sub
        executedBack_sub := hB.executedBack_sub
        executedFront_mem := fun x hx => by
          rw [hB.pres.executedFront] at hx; rw [hB.delta_eq]; exact hF.executedFront_mem x hx
        executedBack_mem := fun x hx => by rw [hB.delta_eq]; exact hB.executedBack_mem x hx }
    have hU' := CoreInv.delta_union_eta_eq g hB.core
    have habs' : AbstractWorklistInv g A initTrans
        ((idx.backRules B).foldl fB st3).delta'
        ((idx.backRules B).foldl fB st3).eta.toFinset :=
      { init_sub := fun u hu => by rw [hU']; exact hseen_grow (hseen_old ▸ habs.init_sub hu)
        term_closed := fun r hr a s s' ho hm => by
          rw [hU']; exact hseen_grow (hseen_old ▸ habs.term_closed r hr a s s' ho hm)
        eps_closed := fun r hr ho s => by
          rw [hU']; exact hseen_grow (hseen_old ▸ habs.eps_closed r hr ho s)
        unit_closed := fun r hr B' s s' ho hm => by
          rw [hU']
          rw [hB.delta_eq] at hm
          rcases Finset.mem_insert.mp hm with heq | hp
          · obtain ⟨rfl, hrest⟩ := Prod.mk.inj heq
            obtain ⟨hBeq, rfl⟩ := Prod.mk.inj hrest
            cases Symbol.nonterminal.inj hBeq
            exact hB.seen_sub (hF.seen_sub (hC.mem_seen r
              (mem_buildRuleIndex_chain.mpr ⟨(hrules r).mpr hr, ho⟩)))
          · exact hseen_grow (hseen_old ▸ habs.unit_closed r hr B' s s' ho hp)
        bin_closed := fun r hr B' C' s mid s' ho h1 h2 => by
          rw [hU']
          rw [hB.delta_eq] at h1 h2
          rcases Finset.mem_insert.mp h1 with h1eq | h1p
          · obtain ⟨rfl, hrest⟩ := Prod.mk.inj h1eq
            obtain ⟨hBeq, rfl⟩ := Prod.mk.inj hrest
            cases Symbol.nonterminal.inj hBeq
            exact hB.seen_sub (hF.mem_seen (r, C')
              (mem_buildRuleIndex_front.mpr ⟨(hrules r).mpr hr, ho⟩) s' h2)
          · rcases Finset.mem_insert.mp h2 with h2eq | h2p
            · obtain ⟨rfl, hrest⟩ := Prod.mk.inj h2eq
              obtain ⟨hCeq, rfl⟩ := Prod.mk.inj hrest
              cases Symbol.nonterminal.inj hCeq
              exact hB.mem_seen (r, B')
                (mem_buildRuleIndex_back.mpr ⟨(hrules r).mpr hr, ho⟩) s h1
            · exact hseen_grow (hseen_old ▸ habs.bin_closed r hr B' C' s mid s' ho h1p h2p)
        sound := fun u hu => by rw [hU'] at hu; exact hB.core.sound u hu }
    exact ⟨hfull', habs', by rw [hB.delta_eq, hdelta₁_card],
      hB.pres.opsInitDelta.trans (hF.pres.opsInitDelta.trans hst2_id),
      hB.pres.opsInitTerm.trans (hF.pres.opsInitTerm.trans hst2_it),
      hB.pres.opsInitEps.trans (hF.pres.opsInitEps.trans hst2_ie)⟩

private theorem runLoop_inv [DecidableEq T] [DecidableEq Q] [Fintype Q]
    {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {A : NFA (Symbol T g.NT) Q}
    {rulesList : List (ContextFreeRule T g.NT)} {initTrans : Finset (Trans T g.NT Q)}
    (hrules : ∀ r, r ∈ rulesList ↔ r ∈ g.rules) (hndR : rulesList.Nodup) :
    ∀ (fuel : ℕ) (st : WorkState T g.NT Q),
      FullWorkInv g A initTrans st →
      AbstractWorklistInv g A initTrans st.delta' st.eta.toFinset →
      (workUniverse g initTrans).card - st.delta'.card < fuel →
      let st' := runLoop (buildRuleIndex rulesList) fuel st
      FullWorkInv g A initTrans st' ∧
      AbstractWorklistInv g A initTrans st'.delta' ∅ ∧
      st'.eta = [] ∧
      st'.opsInitDelta = st.opsInitDelta ∧
      st'.opsInitTerm = st.opsInitTerm ∧
      st'.opsInitEps = st.opsInitEps := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hlt; omega
  | succ fuel ih =>
    intro st hinv habs hlt
    cases heta : st.eta with
    | nil =>
      have habs0 : AbstractWorklistInv g A initTrans st.delta' ∅ := by simpa [heta] using habs
      dsimp only [runLoop]; rw [heta]
      exact ⟨hinv, habs0, heta, rfl, rfl, rfl⟩
    | cons t rest =>
      have hstep := processTrans_inv hrules hndR heta hinv habs
      have hcard_le : (processTrans (buildRuleIndex rulesList) st t rest).delta'.card ≤
          (workUniverse g initTrans).card :=
        Finset.card_le_card (hstep.1.delta_sub_seen.trans hstep.1.seen_sub_univ)
      have hrec := ih _ hstep.1 hstep.2.1 (by rw [hstep.2.2.1]; omega)
      dsimp only [runLoop]; rw [heta]
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1,
        hrec.2.2.2.1.trans hstep.2.2.2.1,
        hrec.2.2.2.2.1.trans hstep.2.2.2.2.1,
        hrec.2.2.2.2.2.trans hstep.2.2.2.2.2⟩

/-- Full invariant, termination, and correctness theorem for `runPrestarWorklist`
(`main.tex:388-512`). -/
theorem runPrestarWorklist_spec [DecidableEq T] [DecidableEq Q] [Fintype Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {A : NFA (Symbol T g.NT) Q}
    {rulesList : List (ContextFreeRule T g.NT)} {initList : List (Trans T g.NT Q)}
    {statesList : List Q}
    (hecnf : IsExtendedCNF g)
    (hrules : ∀ r, r ∈ rulesList ↔ r ∈ g.rules) (hndR : rulesList.Nodup)
    (hinit : ∀ q a q', (q, a, q') ∈ initList ↔ q' ∈ A.step q a) (hndI : initList.Nodup)
    (hstates : ∀ q : Q, q ∈ statesList) (hndS : statesList.Nodup) :
    let st := runPrestarWorklist g rulesList initList statesList
    st.eta = [] ∧
    st.delta' = st.seen ∧
    (∀ q a q', (q, a, q') ∈ st.delta' ↔ PrestarStep g A q a q') ∧
    (mkNFAWithStep A (fun q a => { q' | (q, a, q') ∈ st.delta' })).accepts =
      prestar g A.accepts ∧
    ConcreteInv g A initList.toFinset st ∧
    st.opsInitDelta = initList.length ∧
    st.opsInitTerm ≤ g.rules.card * Fintype.card Q ^ 2 ∧
    st.opsInitEps ≤ g.rules.card * Fintype.card Q := by
  have hi := initWorkState_inv g hrules hndR hinit hndI hstates hndS
  have hloop := runLoop_inv hrules hndR ((workUniverse g initList.toFinset).card + 1) _
    hi.1 hi.2.1 (by omega)
  have hinitF : ∀ q a q', (q, a, q') ∈ initList.toFinset ↔ q' ∈ A.step q a := by
    intro q a q'; simp [hinit]
  have hiff : ∀ q a q',
      (q, a, q') ∈ (runPrestarWorklist g rulesList initList statesList).delta' ↔
      PrestarStep g A q a q' :=
    abstractWorklistInv_terminal_iff g hecnf hinitF hloop.2.1
  have hd_eq_seen : (runPrestarWorklist g rulesList initList statesList).delta' =
      (runPrestarWorklist g rulesList initList statesList).seen := by
    ext t
    exact ⟨fun h => hloop.1.delta_sub_seen h, fun hs => by
      by_contra hnd
      have hm := (hloop.1.mem_eta_iff t).mpr ⟨hs, hnd⟩
      rw [hloop.2.2.1] at hm; simp at hm⟩
  set res := runPrestarWorklist g rulesList initList statesList
  have hacc : (mkNFAWithStep A (fun q a => { q' | (q, a, q') ∈ res.delta' })).accepts =
      prestar g A.accepts := by
    rw [← prestarNFA_accepts_eq]
    have hEq : mkNFAWithStep A (fun q a => { q' | (q, a, q') ∈ res.delta' }) =
        prestarNFA g A := by
      have hstep : (mkNFAWithStep A (fun q a => { q' | (q, a, q') ∈ res.delta' })).step =
          (prestarNFA g A).step := by
        funext q a; ext q'
        rw [mkNFAWithStep_step, prestarNFA_step]
        exact hiff q a q'
      have hst : (mkNFAWithStep A (fun q a => { q' | (q, a, q') ∈ res.delta' })).start =
          (prestarNFA g A).start := by
        rw [mkNFAWithStep_start, prestarNFA_start]
      have hac : (mkNFAWithStep A (fun q a => { q' | (q, a, q') ∈ res.delta' })).accept =
          (prestarNFA g A).accept := by
        rw [mkNFAWithStep_accept, prestarNFA_accept]
      cases hA1 : mkNFAWithStep A (fun q a => { q' | (q, a, q') ∈ res.delta' })
      cases hA2 : prestarNFA g A
      rw [hA1, hA2] at hstep hst hac
      cases hstep; cases hst; cases hac; rfl
    rw [hEq]
  have hci : ConcreteInv g A initList.toFinset
      (runPrestarWorklist g rulesList initList statesList) :=
    { delta_sub_seen := hloop.1.delta_sub_seen
      seen_sub_univ := hloop.1.seen_sub_univ
      eta_nodup := hloop.1.eta_nodup
      mem_eta_iff := hloop.1.mem_eta_iff
      back_nodup := hloop.1.back_nodup
      mem_back_iff := hloop.1.mem_back_iff
      front_nodup := hloop.1.front_nodup
      mem_front_iff := hloop.1.mem_front_iff
      ranks_lt := hloop.1.ranks_lt
      reasons_valid := hloop.1.reasons_valid
      sound := hloop.1.sound
      opsRemove_eq := hloop.1.opsRemove_eq
      opsUnit_le := hloop.1.opsUnit_eq ▸ unitPairsCount_le g _
      opsFrontHeader_le := hloop.1.opsFrontHeader_eq ▸ frontHeaderCount_le g _
      opsBackHeader_le := hloop.1.opsBackHeader_eq ▸ backHeaderCount_le g _
      opsFrontBody_eq := hloop.1.opsFrontBody_eq
      opsBackBody_eq := hloop.1.opsBackBody_eq
      executedFront_sub := hloop.1.executedFront_sub
      executedBack_sub := hloop.1.executedBack_sub }
  refine ⟨hloop.2.2.1, hd_eq_seen, hiff, hacc, hci, ?_, ?_, ?_⟩
  · exact hloop.2.2.2.1.trans hi.2.2.1
  · exact hloop.2.2.2.2.1.symm ▸ hi.2.2.2.1
  · exact hloop.2.2.2.2.2.symm ▸ hi.2.2.2.2

/-- Exact `O(p s²)` space bounds for `runPrestarWorklist` (`main.tex:473-481`, `505-512`)
when every symbol of `Σ = V ∪ T` occurs in some production (`|Σ| ≤ 3 |P|`). -/
theorem runPrestarWorklist_space_bounds [DecidableEq T] [DecidableEq Q]
    [Fintype Q] [Finite T]
    (g : ContextFreeGrammar T) [Fintype g.NT] [DecidableEq g.NT]
    {A : NFA (Symbol T g.NT) Q}
    {rulesList : List (ContextFreeRule T g.NT)} {initList : List (Trans T g.NT Q)}
    {statesList : List Q}
    (hecnf : IsExtendedCNF g) (hocc : AllSymbolsOccur g)
    (hrules : ∀ r, r ∈ rulesList ↔ r ∈ g.rules) (hndR : rulesList.Nodup)
    (hinit : ∀ q a q', (q, a, q') ∈ initList ↔ q' ∈ A.step q a) (hndI : initList.Nodup)
    (hstates : ∀ q : Q, q ∈ statesList) (hndS : statesList.Nodup) :
    let st := runPrestarWorklist g rulesList initList statesList
    let p := g.rules.card
    let s := Fintype.card Q
    st.delta'.card ≤ 3 * p * s ^ 2 ∧
    st.seen.card ≤ 3 * p * s ^ 2 ∧
    (∑ q : Q, ∑ C : g.NT, (st.back q C).length) ≤ 3 * p * s ^ 2 ∧
    (∑ C : g.NT, ∑ q : Q, (st.front C q).length) ≤ 3 * p * s ^ 2 := by
  let _ : Fintype T := Fintype.ofFinite T
  have hspec := runPrestarWorklist_spec g hecnf hrules hndR hinit hndI hstates hndS
  set st := runPrestarWorklist g rulesList initList statesList
  have hci := hspec.2.2.2.2.1
  have hsym := card_symbol_le_three_mul_rules g hecnf hocc
  have htot : Fintype.card (Trans T g.NT Q) ≤ 3 * g.rules.card * Fintype.card Q ^ 2 := by
    calc Fintype.card (Trans T g.NT Q)
        = Fintype.card Q * (Fintype.card (Symbol T g.NT) * Fintype.card Q) := by
          simp only [Fintype.card_prod]
      _ = Fintype.card (Symbol T g.NT) * Fintype.card Q ^ 2 := by ring
      _ ≤ 3 * g.rules.card * Fintype.card Q ^ 2 := Nat.mul_le_mul_right _ hsym
  have hseen_le : st.seen.card ≤ 3 * g.rules.card * Fintype.card Q ^ 2 :=
    (Finset.card_le_univ st.seen).trans htot
  have hdelta_le : st.delta'.card ≤ 3 * g.rules.card * Fintype.card Q ^ 2 :=
    (Finset.card_le_card hci.delta_sub_seen).trans hseen_le
  have hback_le : (∑ q : Q, ∑ C : g.NT, (st.back q C).length) ≤ st.delta'.card := by
    let S : Finset (Trans T g.NT Q) := (Finset.univ : Finset (Q × g.NT)).biUnion fun p =>
      (st.back p.1 p.2).toFinset.image fun q' => (p.1, Symbol.nonterminal p.2, q')
    have hcard : (∑ q : Q, ∑ C : g.NT, (st.back q C).length) = S.card := by
      rw [← Fintype.sum_prod_type']; dsimp only [S]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
        exact (List.toFinset_card_of_nodup (hci.back_nodup p.1 p.2)).symm
      · intro p₁ _ p₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro t ht₁ ht₂
        simp only [Finset.mem_image, List.mem_toFinset] at ht₁ ht₂
        obtain ⟨q₁, _, rfl⟩ := ht₁; obtain ⟨q₂, _, heq⟩ := ht₂
        obtain ⟨h1, hrest⟩ := Prod.mk.inj heq
        obtain ⟨h2, _⟩ := Prod.mk.inj hrest
        exact hne (Prod.ext h1.symm (Symbol.nonterminal.inj h2).symm)
    rw [hcard]
    refine Finset.card_le_card fun t ht => ?_
    simp only [S, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset] at ht
    obtain ⟨p, _, q', hq', rfl⟩ := ht
    exact (hci.mem_back_iff p.1 p.2 q').mp hq'
  have hfront_le : (∑ C : g.NT, ∑ q' : Q, (st.front C q').length) ≤ st.delta'.card := by
    let S : Finset (Trans T g.NT Q) := (Finset.univ : Finset (g.NT × Q)).biUnion fun p =>
      (st.front p.1 p.2).toFinset.image fun q => (q, Symbol.nonterminal p.1, p.2)
    have hcard : (∑ C : g.NT, ∑ q' : Q, (st.front C q').length) = S.card := by
      rw [← Fintype.sum_prod_type']; dsimp only [S]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
        exact (List.toFinset_card_of_nodup (hci.front_nodup p.1 p.2)).symm
      · intro p₁ _ p₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro t ht₁ ht₂
        simp only [Finset.mem_image, List.mem_toFinset] at ht₁ ht₂
        obtain ⟨q₁, _, rfl⟩ := ht₁; obtain ⟨q₂, _, heq⟩ := ht₂
        obtain ⟨_, hrest⟩ := Prod.mk.inj heq
        obtain ⟨h2, h3⟩ := Prod.mk.inj hrest
        exact hne (Prod.ext (Symbol.nonterminal.inj h2).symm h3.symm)
    rw [hcard]
    refine Finset.card_le_card fun t ht => ?_
    simp only [S, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset] at ht
    obtain ⟨p, _, q, hq, rfl⟩ := ht
    exact (hci.mem_front_iff p.1 p.2 q).mp hq
  exact ⟨hdelta_le, hseen_le, hback_le.trans hdelta_le, hfront_le.trans hdelta_le⟩

/-- Parameterized time bound in terms of `(validBinQuads g A).card`, yielding both the
general `O(p s³)` bound (`main.tex:482-503`) and the unambiguous `O(p s²)` bound
(`main.tex:529-546`). -/
theorem runPrestarWorklist_totalOps_le_via_binQuads [DecidableEq T] [DecidableEq Q]
    [Fintype Q] [Finite T]
    (g : ContextFreeGrammar T) [Finite g.NT] [DecidableEq g.NT]
    {A : NFA (Symbol T g.NT) Q}
    {rulesList : List (ContextFreeRule T g.NT)} {initList : List (Trans T g.NT Q)}
    {statesList : List Q}
    (hecnf : IsExtendedCNF g) (hocc : AllSymbolsOccur g)
    (hrules : ∀ r, r ∈ rulesList ↔ r ∈ g.rules) (hndR : rulesList.Nodup)
    (hinit : ∀ q a q', (q, a, q') ∈ initList ↔ q' ∈ A.step q a) (hndI : initList.Nodup)
    (hstates : ∀ q : Q, q ∈ statesList) (hndS : statesList.Nodup) :
    let st := runPrestarWorklist g rulesList initList statesList
    let p := g.rules.card
    let s := Fintype.card Q
    st.totalOps ≤ 10 * p * s ^ 2 + p * s + 2 * (validBinQuads g A).card := by
  let _ : Fintype T := Fintype.ofFinite T
  let _ : Fintype g.NT := Fintype.ofFinite g.NT
  have hspec := runPrestarWorklist_spec g hecnf hrules hndR hinit hndI hstates hndS
  have hspace := runPrestarWorklist_space_bounds g hecnf hocc hrules hndR hinit hndI hstates hndS
  set st := runPrestarWorklist g rulesList initList statesList
  have hci := hspec.2.2.2.2.1
  have hinit_le : initList.length ≤ 3 * g.rules.card * Fintype.card Q ^ 2 := by
    have hsym := card_symbol_le_three_mul_rules g hecnf hocc
    calc initList.length
        = initList.toFinset.card := (List.toFinset_card_of_nodup hndI).symm
      _ ≤ Fintype.card (Trans T g.NT Q) := Finset.card_le_univ _
      _ = Fintype.card (Symbol T g.NT) * Fintype.card Q ^ 2 := by
          simp only [Fintype.card_prod]; ring
      _ ≤ 3 * g.rules.card * Fintype.card Q ^ 2 := Nat.mul_le_mul_right _ hsym
  have hunit_le : st.opsUnit ≤ g.rules.card * Fintype.card Q ^ 2 :=
    hci.opsUnit_le.trans (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
  have hfh_le : st.opsFrontHeader ≤ g.rules.card * Fintype.card Q ^ 2 :=
    hci.opsFrontHeader_le.trans (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
  have hbh_le : st.opsBackHeader ≤ g.rules.card * Fintype.card Q ^ 2 :=
    hci.opsBackHeader_le.trans (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
  have hfb_le : st.opsFrontBody ≤ (validBinQuads g A).card := by
    rw [hci.opsFrontBody_eq]; exact Finset.card_le_card hci.executedFront_sub
  have hbb_le : st.opsBackBody ≤ (validBinQuads g A).card := by
    rw [hci.opsBackBody_eq]; exact Finset.card_le_card hci.executedBack_sub
  have hrem_le : st.opsRemove ≤ 3 * g.rules.card * Fintype.card Q ^ 2 := by
    rw [hci.opsRemove_eq]; exact hspace.1
  have h1 := hspec.2.2.2.2.2.1
  have h2 := hspec.2.2.2.2.2.2.1
  have h3 := hspec.2.2.2.2.2.2.2
  have h3m : 3 * g.rules.card * Fintype.card Q ^ 2 = 3 * (g.rules.card * Fintype.card Q ^ 2) := by
    ring
  have h10m : 10 * g.rules.card * Fintype.card Q ^ 2 =
      10 * (g.rules.card * Fintype.card Q ^ 2) := by ring
  dsimp only
  rw [WorkState.totalOps_eq]
  omega

/-- Worst-case `O(p s³)` time complexity bound for Section 4 (`main.tex:482-503`):
`st.totalOps ≤ 2 * p * s³ + 10 * p * s² + p * s`. -/
theorem runPrestarWorklist_time_cubic [DecidableEq T] [DecidableEq Q]
    [Fintype Q] [Finite T]
    (g : ContextFreeGrammar T) [Finite g.NT] [DecidableEq g.NT]
    {A : NFA (Symbol T g.NT) Q}
    {rulesList : List (ContextFreeRule T g.NT)} {initList : List (Trans T g.NT Q)}
    {statesList : List Q}
    (hecnf : IsExtendedCNF g) (hocc : AllSymbolsOccur g)
    (hrules : ∀ r, r ∈ rulesList ↔ r ∈ g.rules) (hndR : rulesList.Nodup)
    (hinit : ∀ q a q', (q, a, q') ∈ initList ↔ q' ∈ A.step q a) (hndI : initList.Nodup)
    (hstates : ∀ q : Q, q ∈ statesList) (hndS : statesList.Nodup) :
    let st := runPrestarWorklist g rulesList initList statesList
    let p := g.rules.card
    let s := Fintype.card Q
    st.totalOps ≤ 2 * p * s ^ 3 + 10 * p * s ^ 2 + p * s := by
  have h1 := runPrestarWorklist_totalOps_le_via_binQuads g hecnf hocc hrules hndR hinit hndI
    hstates hndS
  have h2 := validBinQuads_card_le g A
  have hmul : 2 * (g.rules.card * Fintype.card Q ^ 3) = 2 * g.rules.card * Fintype.card Q ^ 3 := by
    ring
  dsimp only at h1 ⊢
  omega

/-- Acyclic derivation reconstruction from recorded transition reasons (Section 5 parsing
modification, `main.tex:548-558`): for any transition `(q, sym, q') ∈ st.delta'`, following
the recorded reasons terminates (by strict decrease of `st.ranks`) and constructs a word
`β` with `g.Derives [sym] β` and `nfaReaches A q β q'`. -/
theorem reconstructDerivation_of_mem [DecidableEq T] [DecidableEq Q] [Fintype Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {A : NFA (Symbol T g.NT) Q} {initTrans : Finset (Trans T g.NT Q)}
    {st : WorkState T g.NT Q}
    (hinit : ∀ q a q', (q, a, q') ∈ initTrans ↔ q' ∈ A.step q a)
    (hci : ConcreteInv g A initTrans st) :
    ∀ t ∈ st.delta', ∃ β, g.Derives [t.2.1] β ∧ nfaReaches A t.1 β t.2.2 := by
  suffices ∀ n, ∀ t ∈ st.delta', st.ranks t < n →
      ∃ β, g.Derives [t.2.1] β ∧ nfaReaches A t.1 β t.2.2 by
    intro t ht; exact this st.delta'.card t ht (hci.ranks_lt t ht)
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro t ht hrk
    obtain ⟨rsn, _, hvalid⟩ := hci.reasons_valid t (hci.delta_sub_seen ht)
    cases rsn with
    | base sym =>
      obtain ⟨rfl, hmem⟩ := (validReason_base_iff ..).mp hvalid
      exact ⟨[t.2.1], ContextFreeGrammar.Derives.refl _,
        nfaReaches_singleton_iff.mpr ((hinit t.1 t.2.1 t.2.2).mp hmem)⟩
    | termRule r a =>
      obtain ⟨hr, hsym, hout, hmem⟩ := (validReason_termRule_iff ..).mp hvalid
      rw [hsym]
      refine ⟨[.terminal a], ?_,
        nfaReaches_singleton_iff.mpr ((hinit t.1 (.terminal a) t.2.2).mp hmem)⟩
      rw [← hout]
      exact ContextFreeGrammar.Produces.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
    | epsRule r =>
      obtain ⟨hr, hsym, hout, heq⟩ := (validReason_epsRule_iff ..).mp hvalid
      rw [hsym, heq]
      refine ⟨[], ?_, nfaReaches_refl A t.2.2⟩
      have hstep : g.Produces [.nonterminal r.input] r.output :=
        ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
      exact ContextFreeGrammar.Produces.single (hout ▸ hstep)
    | unitRule r B =>
      obtain ⟨hr, hsym, hout, hchild, hlt⟩ := (validReason_unitRule_iff ..).mp hvalid
      obtain ⟨β, hder, hreach⟩ := ih (t.1, .nonterminal B, t.2.2) hchild
        (by have := hlt ht; omega)
      rw [hsym]
      refine ⟨β, ?_, hreach⟩
      have hstep : g.Produces [.nonterminal r.input] [.nonterminal B] := by
        rw [← hout]; exact ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
      exact hstep.trans_derives hder
    | binRule r B C mid =>
      obtain ⟨hr, hsym, hout, hc1, hc2, hlt⟩ := (validReason_binRule_iff ..).mp hvalid
      obtain ⟨β₁, hd₁, hr₁⟩ := ih (t.1, .nonterminal B, mid) hc1 (by have := (hlt ht).1; omega)
      obtain ⟨β₂, hd₂, hr₂⟩ := ih (mid, .nonterminal C, t.2.2) hc2 (by have := (hlt ht).2; omega)
      rw [hsym]
      refine ⟨β₁ ++ β₂, ?_, nfaReaches_append_iff.mpr ⟨mid, hr₁, hr₂⟩⟩
      have hstep : g.Produces [.nonterminal r.input] ([.nonterminal B] ++ [.nonterminal C]) := by
        change g.Produces [.nonterminal r.input] [.nonterminal B, .nonterminal C]
        rw [← hout]; exact ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
      exact hstep.trans_derives (hd₁.append hd₂)

end ConcreteWorklist

end Papers.arxiv_2410_19386
