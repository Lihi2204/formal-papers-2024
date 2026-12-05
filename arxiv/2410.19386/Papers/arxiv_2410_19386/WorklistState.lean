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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Concrete Worklist State, Rule Indices & Core Invariants (`arXiv:2410.19386`, Section 4)

Data structures, precomputed rule buckets (`B_chain`, `B_front`, `B_back`), worklist state
representation, transition-reason invariants, and `pushTrans` fold lemmas (`main.tex:473-512`,
`548-558`) for Javier Esparza, Peter Rossmanith, and Stefan Schwoon, "A Uniform Framework for
Problems on Context-Free Grammars" (`arXiv:2410.19386`).

## Main definitions

* `Papers.arxiv_2410_19386.TransReason`: constant-size derivation reason per transition.
* `Papers.arxiv_2410_19386.RuleIndex`, `Papers.arxiv_2410_19386.buildRuleIndex`:
  indexed rule tables (`B_chain`, `B_front`, `B_back`).
* `Papers.arxiv_2410_19386.WorkState`, `Papers.arxiv_2410_19386.pushTrans`: concrete
  worklist state and duplicate-guarded stack push.
* `Papers.arxiv_2410_19386.validBinQuads`: valid binary rule-state quadruples in `A_{pre*}`.
* `Papers.arxiv_2410_19386.ValidReason`, `Papers.arxiv_2410_19386.ConcreteInv`,
  `Papers.arxiv_2410_19386.CoreInv`, `Papers.arxiv_2410_19386.FullWorkInv`: invariants
  supporting correctness, exact complexity bounds, and acyclic parsing.

## Main results

* `Papers.arxiv_2410_19386.ruleIndex_size_bounds`: total size of `B_chain`, `B_front`,
  `B_back` is at most `2 |P|`.
* `Papers.arxiv_2410_19386.validBinQuads_card_le`: general `|P| · |Q|³` upper bound.
* `Papers.arxiv_2410_19386.foldl_push_core`: generic core-invariant preservation for push
  loops.
-/

public section

namespace Papers.arxiv_2410_19386

section WorklistState

variable {T Q : Type*}

/-- Constant-size derivation reason stored with each transition added to `δ'` for the
parsing modification of Section 5 (`main.tex:548-558`). -/
inductive TransReason (T N Q : Type*)
  | base (sym : Symbol T N)
  | termRule (r : ContextFreeRule T N) (a : T)
  | epsRule (r : ContextFreeRule T N)
  | unitRule (r : ContextFreeRule T N) (B : N)
  | binRule (r : ContextFreeRule T N) (B C : N) (mid : Q)
deriving DecidableEq

/-- Boolean test for whether a rule has the unit nonterminal form `A → B`. -/
def isUnitRule {N : Type*} (r : ContextFreeRule T N) : Bool :=
  match r.output with
  | [.nonterminal _] => true
  | _ => false

/-- Boolean test for whether a rule has the binary nonterminal form `A → B C`. -/
def isBinRule {N : Type*} (r : ContextFreeRule T N) : Bool :=
  match r.output with
  | [.nonterminal _, .nonterminal _] => true
  | _ => false

/-- Boolean test for whether a rule has the form `A → B` for a fixed `B`. -/
def isChainRule {N : Type*} [DecidableEq N] (B : N) (r : ContextFreeRule T N) : Bool :=
  match r.output with
  | [.nonterminal B'] => B' == B
  | _ => false

/-- Boolean test for whether a rule has the form `A → B C` for a fixed `B`. -/
def isFrontRule {N : Type*} [DecidableEq N] (B : N) (r : ContextFreeRule T N) : Bool :=
  match r.output with
  | [.nonterminal B', .nonterminal _] => B' == B
  | _ => false

/-- Boolean test for whether a rule has the form `A → C B` for a fixed `B`. -/
def isBackRule {N : Type*} [DecidableEq N] (B : N) (r : ContextFreeRule T N) : Bool :=
  match r.output with
  | [.nonterminal _, .nonterminal B'] => B' == B
  | _ => false

/-- Precomputed rule indices of Section 4 (`main.tex:486-494`):
terminal rules, `ε`-rules, `B_chain`, `B_front`, and `C_back`. -/
structure RuleIndex (T N : Type*) where
  /-- Rules of the form `A → a` paired with their terminal `a`. -/
  termRules : List (ContextFreeRule T N × T)
  /-- Rules of the form `A → ε`. -/
  epsRules : List (ContextFreeRule T N)
  /-- `B_chain`: rules of the form `A → B`. -/
  chainRules : N → List (ContextFreeRule T N)
  /-- `B_front`: rules of the form `A → B C`, paired with `C`. -/
  frontRules : N → List (ContextFreeRule T N × N)
  /-- `B_back`: rules of the form `A → C B`, paired with `C`. -/
  backRules : N → List (ContextFreeRule T N × N)

/-- Build the indexed rule buckets from a duplicate-free list of rules (`main.tex:486-494`). -/
def buildRuleIndex {N : Type*} [DecidableEq N] (rulesList : List (ContextFreeRule T N)) :
    RuleIndex T N where
  termRules := rulesList.filterMap fun r =>
    match r.output with
    | [.terminal a] => some (r, a)
    | _ => none
  epsRules := rulesList.filter fun r =>
    match r.output with
    | [] => true
    | _ => false
  chainRules B := rulesList.filter (isChainRule B)
  frontRules B := rulesList.filterMap fun r =>
    match r.output with
    | [.nonterminal B', .nonterminal C] => if B' = B then some (r, C) else none
    | _ => none
  backRules B := rulesList.filterMap fun r =>
    match r.output with
    | [.nonterminal C, .nonterminal B'] => if B' = B then some (r, C) else none
    | _ => none

/-- Space bound on the precomputed rule indices (`main.tex:486-491`):
total size of `B_chain`, `B_front`, and `B_back` across all variables is at most `2 |P|`. -/
theorem ruleIndex_size_bounds {N : Type*} [Fintype N] [DecidableEq N]
    (rulesList : List (ContextFreeRule T N)) :
    (∑ B : N, ((buildRuleIndex rulesList).chainRules B).length) +
    (∑ B : N, ((buildRuleIndex rulesList).frontRules B).length) +
    (∑ B : N, ((buildRuleIndex rulesList).backRules B).length) ≤ 2 * rulesList.length := by
  induction rulesList with
  | nil => simp [buildRuleIndex]
  | cons r rs ih =>
    rcases r with ⟨A, out⟩
    simp only [List.length_cons]
    cases out with
    | nil =>
      simp only [buildRuleIndex, isChainRule, List.filter_cons, List.filterMap_cons,
        Bool.false_eq_true, ↓reduceIte] at ih ⊢
      omega
    | cons s₁ xs =>
      cases xs with
      | nil =>
        cases s₁ with
        | terminal _ =>
          simp only [buildRuleIndex, isChainRule, List.filter_cons, List.filterMap_cons,
            Bool.false_eq_true, ↓reduceIte] at ih ⊢
          omega
        | nonterminal B' =>
          have hc : ∀ B : N,
              ((buildRuleIndex (⟨A, [.nonterminal B']⟩ :: rs)).chainRules B).length =
                (if B = B' then 1 else 0) + ((buildRuleIndex rs).chainRules B).length := by
            intro B
            by_cases h : B = B'
            · subst h; simp [buildRuleIndex, isChainRule, Nat.add_comm]
            · simp [buildRuleIndex, isChainRule, h, Ne.symm h]
          have hf : ∀ B : N,
              ((buildRuleIndex (⟨A, [.nonterminal B']⟩ :: rs)).frontRules B).length =
                ((buildRuleIndex rs).frontRules B).length := fun _ => by simp [buildRuleIndex]
          have hb : ∀ B : N,
              ((buildRuleIndex (⟨A, [.nonterminal B']⟩ :: rs)).backRules B).length =
                ((buildRuleIndex rs).backRules B).length := fun _ => by simp [buildRuleIndex]
          simp_rw [hc, hf, hb, Finset.sum_add_distrib]
          have hsum : (∑ B : N, if B = B' then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single B'] <;> simp
          omega
      | cons s₂ xs' =>
        cases xs' with
        | nil =>
          cases s₁ with
          | terminal _ =>
            simp only [buildRuleIndex, isChainRule, List.filter_cons, List.filterMap_cons,
              Bool.false_eq_true, ↓reduceIte] at ih ⊢
            omega
          | nonterminal B' =>
            cases s₂ with
            | terminal _ =>
              simp only [buildRuleIndex, isChainRule, List.filter_cons, List.filterMap_cons,
                Bool.false_eq_true, ↓reduceIte] at ih ⊢
              omega
            | nonterminal C =>
              have hc : ∀ B : N,
                  ((buildRuleIndex (⟨A, [.nonterminal B', .nonterminal C]⟩ :: rs)).chainRules
                    B).length = ((buildRuleIndex rs).chainRules B).length := fun _ => by
                simp [buildRuleIndex, isChainRule]
              have hf : ∀ B : N,
                  ((buildRuleIndex (⟨A, [.nonterminal B', .nonterminal C]⟩ :: rs)).frontRules
                    B).length =
                    (if B = B' then 1 else 0) + ((buildRuleIndex rs).frontRules B).length := by
                intro B
                by_cases h : B = B'
                · subst h; simp [buildRuleIndex, Nat.add_comm]
                · simp [buildRuleIndex, h, Ne.symm h]
              have hb : ∀ B : N,
                  ((buildRuleIndex (⟨A, [.nonterminal B', .nonterminal C]⟩ :: rs)).backRules
                    B).length =
                    (if B = C then 1 else 0) + ((buildRuleIndex rs).backRules B).length := by
                intro B
                by_cases h : B = C
                · subst h; simp [buildRuleIndex, Nat.add_comm]
                · simp [buildRuleIndex, h, Ne.symm h]
              simp_rw [hc, hf, hb, Finset.sum_add_distrib]
              have hs1 : (∑ B : N, if B = B' then 1 else 0) = 1 := by
                rw [Finset.sum_eq_single B'] <;> simp
              have hs2 : (∑ B : N, if B = C then 1 else 0) = 1 := by
                rw [Finset.sum_eq_single C] <;> simp
              omega
        | cons _ _ =>
          simp only [buildRuleIndex, isChainRule, List.filter_cons, List.filterMap_cons,
            Bool.false_eq_true, ↓reduceIte] at ih ⊢
          omega

/-- Concrete worklist state implementing the bit-arrays `δ'` and `seen`, stack `η`,
adjacency lists `Back(q', C)` and `Front(C, q)`, parsing reasons + insertion ranks, and
exact execution counters (`main.tex:473-512`, `548-558`). -/
structure WorkState (T N Q : Type*) where
  /-- Saturated transitions processed so far (`δ'`). -/
  delta' : Finset (Trans T N Q)
  /-- All transitions ever enqueued (`δ' ∪ η`, bit-array preventing duplicate pushes). -/
  seen : Finset (Trans T N Q)
  /-- Duplicate-free worklist stack (`η`). -/
  eta : List (Trans T N Q)
  /-- `Back(q, B)`: states `q'` such that `(q, B, q') ∈ δ'`. -/
  back : Q → N → List Q
  /-- `Front(B, q')`: states `q` such that `(q, B, q') ∈ δ'`. -/
  front : N → Q → List Q
  /-- Recorded first derivation reason for each transition in `seen`. -/
  reasons : Trans T N Q → Option (TransReason T N Q)
  /-- Insertion rank into `δ'`, witnessing strict acyclicity of `reasons`. -/
  ranks : Trans T N Q → ℕ
  /-- Operations in line 1 (`l_deltaadd`). -/
  opsInitDelta : ℕ
  /-- Operations in line 2 (`l_singadd`). -/
  opsInitTerm : ℕ
  /-- Operations in line 3 (`l_epsadd`). -/
  opsInitEps : ℕ
  /-- Operations in line 5 (`l_remove`). -/
  opsRemove : ℕ
  /-- Operations in line 9 (`l_sing`). -/
  opsUnit : ℕ
  /-- Outer loop iterations of line 10 (`l_for1`). -/
  opsFrontHeader : ℕ
  /-- Inner loop iterations of line 11 (`l_add1`). -/
  opsFrontBody : ℕ
  /-- Outer loop iterations of line 13 (`l_for2`). -/
  opsBackHeader : ℕ
  /-- Inner loop iterations of line 14 (`l_add2`). -/
  opsBackBody : ℕ
  /-- Distinct binary quadruples `(r, q, q', q'')` processed in line 11. -/
  executedFront : Finset (ContextFreeRule T N × Q × Q × Q)
  /-- Distinct binary quadruples `(r, q'', q, q')` processed in line 14. -/
  executedBack : Finset (ContextFreeRule T N × Q × Q × Q)

/-- Total number of loop-body and initialization operations executed in `st`. -/
def WorkState.totalOps {N : Type*} (st : WorkState T N Q) : ℕ :=
  st.opsInitDelta + st.opsInitTerm + st.opsInitEps +
    st.opsRemove + st.opsUnit + st.opsFrontHeader + st.opsFrontBody +
    st.opsBackHeader + st.opsBackBody

/-- Unfolding equation for `WorkState.totalOps`. -/
theorem WorkState.totalOps_eq {N : Type*} (st : WorkState T N Q) :
    st.totalOps = st.opsInitDelta + st.opsInitTerm + st.opsInitEps +
      st.opsRemove + st.opsUnit + st.opsFrontHeader + st.opsFrontBody +
      st.opsBackHeader + st.opsBackBody := by
  rfl

/-- Push a transition `t` onto the stack `η` if it has not yet been seen (`main.tex:477-480`),
recording its first derivation reason (`main.tex:550-555`). -/
def pushTrans [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N]
    (st : WorkState T N Q) (t : Trans T N Q) (rsn : TransReason T N Q) : WorkState T N Q :=
  if t ∈ st.seen then st
  else
    { st with
      seen := insert t st.seen
      eta := t :: st.eta
      reasons := fun u => if u = t then some rsn else st.reasons u }

/-- Set of valid binary rule-state quadruples `(A → BC, q, mid, q')` whose two transitions
`(q, B, mid)` and `(mid, C, q')` both occur in `prestarNFA g A`. -/
noncomputable def validBinQuads [Fintype Q] (g : ContextFreeGrammar T)
    (A : NFA (Symbol T g.NT) Q) : Finset (ContextFreeRule T g.NT × Q × Q × Q) := by
  classical
  exact (g.rules ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ : Finset Q)))).filter
    fun x => ∃ B C, x.1.output = [.nonterminal B, .nonterminal C] ∧
      PrestarStep g A x.2.1 (.nonterminal B) x.2.2.1 ∧
      PrestarStep g A x.2.2.1 (.nonterminal C) x.2.2.2

/-- Membership characterization for `validBinQuads`. -/
theorem mem_validBinQuads_iff [Fintype Q] (g : ContextFreeGrammar T)
    (A : NFA (Symbol T g.NT) Q) (x : ContextFreeRule T g.NT × Q × Q × Q) :
    x ∈ validBinQuads g A ↔
      x.1 ∈ g.rules ∧ ∃ B C, x.1.output = [.nonterminal B, .nonterminal C] ∧
        PrestarStep g A x.2.1 (.nonterminal B) x.2.2.1 ∧
        PrestarStep g A x.2.2.1 (.nonterminal C) x.2.2.2 := by
  classical
  simp only [validBinQuads, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]

/-- General cubic upper bound on `validBinQuads.card`: at most `|P| · |Q|³`
(`main.tex:497-500`). -/
theorem validBinQuads_card_le [Fintype Q] (g : ContextFreeGrammar T)
    (A : NFA (Symbol T g.NT) Q) :
    (validBinQuads g A).card ≤ g.rules.card * Fintype.card Q ^ 3 := by
  classical
  have hsub : validBinQuads g A ⊆
      g.rules ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ : Finset Q))) :=
    Finset.filter_subset _ _
  calc (validBinQuads g A).card
      ≤ (g.rules ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ : Finset Q)))).card :=
        Finset.card_le_card hsub
    _ = g.rules.card * (Fintype.card Q * (Fintype.card Q * Fintype.card Q)) := by
        simp [Finset.card_product]
    _ = g.rules.card * Fintype.card Q ^ 3 := by
        ring

/-- Soundness and acyclicity invariant for a recorded transition reason (`main.tex:548-558`). -/
def ValidReason (g : ContextFreeGrammar T)
    (initTrans delta' : Finset (Trans T g.NT Q)) (ranks : Trans T g.NT Q → ℕ)
    (t : Trans T g.NT Q) (rsn : TransReason T g.NT Q) : Prop :=
  match rsn with
  | .base sym => t.2.1 = sym ∧ t ∈ initTrans
  | .termRule r a =>
      r ∈ g.rules ∧ t.2.1 = .nonterminal r.input ∧ r.output = [.terminal a] ∧
      (t.1, .terminal a, t.2.2) ∈ initTrans
  | .epsRule r =>
      r ∈ g.rules ∧ t.2.1 = .nonterminal r.input ∧ r.output = [] ∧ t.1 = t.2.2
  | .unitRule r B =>
      r ∈ g.rules ∧ t.2.1 = .nonterminal r.input ∧ r.output = [.nonterminal B] ∧
      (t.1, .nonterminal B, t.2.2) ∈ delta' ∧
      (t ∈ delta' → ranks (t.1, .nonterminal B, t.2.2) < ranks t)
  | .binRule r B C mid =>
      r ∈ g.rules ∧ t.2.1 = .nonterminal r.input ∧
      r.output = [.nonterminal B, .nonterminal C] ∧
      (t.1, .nonterminal B, mid) ∈ delta' ∧
      (mid, .nonterminal C, t.2.2) ∈ delta' ∧
      (t ∈ delta' →
        ranks (t.1, .nonterminal B, mid) < ranks t ∧
        ranks (mid, .nonterminal C, t.2.2) < ranks t)

/-- Characterization of `ValidReason` for a `.base` reason. -/
theorem validReason_base_iff (g : ContextFreeGrammar T)
    (initTrans delta' : Finset (Trans T g.NT Q)) (ranks : Trans T g.NT Q → ℕ)
    (t : Trans T g.NT Q) (sym : Symbol T g.NT) :
    ValidReason g initTrans delta' ranks t (.base sym) ↔
      t.2.1 = sym ∧ t ∈ initTrans := by rfl

/-- Characterization of `ValidReason` for a `.termRule` reason. -/
theorem validReason_termRule_iff (g : ContextFreeGrammar T)
    (initTrans delta' : Finset (Trans T g.NT Q)) (ranks : Trans T g.NT Q → ℕ)
    (t : Trans T g.NT Q) (r : ContextFreeRule T g.NT) (a : T) :
    ValidReason g initTrans delta' ranks t (.termRule r a) ↔
      r ∈ g.rules ∧ t.2.1 = .nonterminal r.input ∧ r.output = [.terminal a] ∧
      (t.1, .terminal a, t.2.2) ∈ initTrans := by rfl

/-- Characterization of `ValidReason` for an `.epsRule` reason. -/
theorem validReason_epsRule_iff (g : ContextFreeGrammar T)
    (initTrans delta' : Finset (Trans T g.NT Q)) (ranks : Trans T g.NT Q → ℕ)
    (t : Trans T g.NT Q) (r : ContextFreeRule T g.NT) :
    ValidReason g initTrans delta' ranks t (.epsRule r) ↔
      r ∈ g.rules ∧ t.2.1 = .nonterminal r.input ∧ r.output = [] ∧ t.1 = t.2.2 := by rfl

/-- Characterization of `ValidReason` for a `.unitRule` reason. -/
theorem validReason_unitRule_iff (g : ContextFreeGrammar T)
    (initTrans delta' : Finset (Trans T g.NT Q)) (ranks : Trans T g.NT Q → ℕ)
    (t : Trans T g.NT Q) (r : ContextFreeRule T g.NT) (B : g.NT) :
    ValidReason g initTrans delta' ranks t (.unitRule r B) ↔
      r ∈ g.rules ∧ t.2.1 = .nonterminal r.input ∧ r.output = [.nonterminal B] ∧
      (t.1, .nonterminal B, t.2.2) ∈ delta' ∧
      (t ∈ delta' → ranks (t.1, .nonterminal B, t.2.2) < ranks t) := by rfl

/-- Characterization of `ValidReason` for a `.binRule` reason. -/
theorem validReason_binRule_iff (g : ContextFreeGrammar T)
    (initTrans delta' : Finset (Trans T g.NT Q)) (ranks : Trans T g.NT Q → ℕ)
    (t : Trans T g.NT Q) (r : ContextFreeRule T g.NT) (B C : g.NT) (mid : Q) :
    ValidReason g initTrans delta' ranks t (.binRule r B C mid) ↔
      r ∈ g.rules ∧ t.2.1 = .nonterminal r.input ∧
      r.output = [.nonterminal B, .nonterminal C] ∧
      (t.1, .nonterminal B, mid) ∈ delta' ∧
      (mid, .nonterminal C, t.2.2) ∈ delta' ∧
      (t ∈ delta' →
        ranks (t.1, .nonterminal B, mid) < ranks t ∧
        ranks (mid, .nonterminal C, t.2.2) < ranks t) := by rfl

/-- Full structural, soundness, complexity, and reason invariant for `WorkState`. -/
structure ConcreteInv [DecidableEq T] [DecidableEq Q] [Fintype Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (A : NFA (Symbol T g.NT) Q) (initTrans : Finset (Trans T g.NT Q))
    (st : WorkState T g.NT Q) : Prop where
  /-- Every processed transition was previously marked seen. -/
  delta_sub_seen : st.delta' ⊆ st.seen
  /-- Every seen transition belongs to the finite `workUniverse`. -/
  seen_sub_univ : st.seen ⊆ workUniverse g initTrans
  /-- The worklist stack `η` has no duplicates. -/
  eta_nodup : st.eta.Nodup
  /-- `η` consists precisely of seen transitions not yet in `δ'`. -/
  mem_eta_iff : ∀ t, t ∈ st.eta ↔ t ∈ st.seen ∧ t ∉ st.delta'
  /-- Each `Back(q, B)` list is duplicate-free. -/
  back_nodup : ∀ q B, (st.back q B).Nodup
  /-- `Back(q, B)` matches `δ'`. -/
  mem_back_iff : ∀ q B q', q' ∈ st.back q B ↔ (q, .nonterminal B, q') ∈ st.delta'
  /-- Each `Front(B, q')` list is duplicate-free. -/
  front_nodup : ∀ B q', (st.front B q').Nodup
  /-- `Front(B, q')` matches `δ'`. -/
  mem_front_iff : ∀ B q' q, q ∈ st.front B q' ↔ (q, .nonterminal B, q') ∈ st.delta'
  /-- Ranks of processed transitions lie strictly below `st.delta'.card`. -/
  ranks_lt : ∀ t ∈ st.delta', st.ranks t < st.delta'.card
  /-- Every seen transition carries a valid, rank-decreasing reason. -/
  reasons_valid : ∀ t ∈ st.seen, ∃ rsn, st.reasons t = some rsn ∧
    ValidReason g initTrans st.delta' st.ranks t rsn
  /-- Every seen transition is sound in `PrestarStep`. -/
  sound : ∀ t ∈ st.seen, PrestarStep g A t.1 t.2.1 t.2.2
  /-- Line 5 runs once per transition inserted into `δ'`. -/
  opsRemove_eq : st.opsRemove = st.delta'.card
  /-- Line 9 runs at most `|unit rules| · |Q|²` times. -/
  opsUnit_le : st.opsUnit ≤
    (g.rules.filter fun r => isUnitRule r = true).card * Fintype.card Q ^ 2
  /-- Line 10 outer loop runs at most `|binary rules| · |Q|²` times. -/
  opsFrontHeader_le : st.opsFrontHeader ≤
    (g.rules.filter fun r => isBinRule r = true).card * Fintype.card Q ^ 2
  /-- Line 13 outer loop runs at most `|binary rules| · |Q|²` times. -/
  opsBackHeader_le : st.opsBackHeader ≤
    (g.rules.filter fun r => isBinRule r = true).card * Fintype.card Q ^ 2
  /-- Line 11 inner loop runs once per quadruple in `executedFront`. -/
  opsFrontBody_eq : st.opsFrontBody = st.executedFront.card
  /-- Line 14 inner loop runs once per quadruple in `executedBack`. -/
  opsBackBody_eq : st.opsBackBody = st.executedBack.card
  /-- Every quadruple executed in line 11 belongs to `validBinQuads`. -/
  executedFront_sub : st.executedFront ⊆ validBinQuads g A
  /-- Every quadruple executed in line 14 belongs to `validBinQuads`. -/
  executedBack_sub : st.executedBack ⊆ validBinQuads g A

/-- Exact per-processed-transition count for line 9 (`l_sing`). -/
def unitPairsCount (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (delta' : Finset (Trans T g.NT Q)) : ℕ :=
  ∑ t ∈ delta',
    match t.2.1 with
    | .nonterminal B => (g.rules.filter fun r => isChainRule B r = true).card
    | .terminal _ => 0

/-- Exact per-processed-transition count for line 10 (`l_for1`). -/
def frontHeaderCount (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (delta' : Finset (Trans T g.NT Q)) : ℕ :=
  ∑ t ∈ delta',
    match t.2.1 with
    | .nonterminal B => (g.rules.filter fun r => isFrontRule B r = true).card
    | .terminal _ => 0

/-- Exact per-processed-transition count for line 13 (`l_for2`). -/
def backHeaderCount (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (delta' : Finset (Trans T g.NT Q)) : ℕ :=
  ∑ t ∈ delta',
    match t.2.1 with
    | .nonterminal B => (g.rules.filter fun r => isBackRule B r = true).card
    | .terminal _ => 0

/-- `unitPairsCount` on the empty transition set is `0`. -/
theorem unitPairsCount_empty (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    unitPairsCount (Q := Q) g ∅ = 0 := by simp [unitPairsCount]

/-- `frontHeaderCount` on the empty transition set is `0`. -/
theorem frontHeaderCount_empty (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    frontHeaderCount (Q := Q) g ∅ = 0 := by simp [frontHeaderCount]

/-- `backHeaderCount` on the empty transition set is `0`. -/
theorem backHeaderCount_empty (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    backHeaderCount (Q := Q) g ∅ = 0 := by simp [backHeaderCount]

/-- Insertion of a terminal transition leaves `unitPairsCount` unchanged. -/
theorem unitPairsCount_insert_terminal [DecidableEq T] [DecidableEq Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {delta' : Finset (Trans T g.NT Q)} {q q' : Q} {a : T}
    (hnd : (q, .terminal a, q') ∉ delta') :
    unitPairsCount g (insert (q, .terminal a, q') delta') = unitPairsCount g delta' := by
  unfold unitPairsCount
  rw [Finset.sum_insert hnd]
  simp

/-- Insertion of a nonterminal transition increments `unitPairsCount` by matching unit rules. -/
theorem unitPairsCount_insert_nonterminal [DecidableEq T] [DecidableEq Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {delta' : Finset (Trans T g.NT Q)} {q q' : Q} {B : g.NT}
    (hnd : (q, .nonterminal B, q') ∉ delta') :
    unitPairsCount g (insert (q, .nonterminal B, q') delta') =
      unitPairsCount g delta' + (g.rules.filter fun r => isChainRule B r = true).card := by
  unfold unitPairsCount
  rw [Finset.sum_insert hnd, Nat.add_comm]

/-- Insertion of a terminal transition leaves `frontHeaderCount` unchanged. -/
theorem frontHeaderCount_insert_terminal [DecidableEq T] [DecidableEq Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {delta' : Finset (Trans T g.NT Q)} {q q' : Q} {a : T}
    (hnd : (q, .terminal a, q') ∉ delta') :
    frontHeaderCount g (insert (q, .terminal a, q') delta') = frontHeaderCount g delta' := by
  unfold frontHeaderCount
  rw [Finset.sum_insert hnd]
  simp

/-- Insertion of a nonterminal transition increments `frontHeaderCount`. -/
theorem frontHeaderCount_insert_nonterminal [DecidableEq T] [DecidableEq Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {delta' : Finset (Trans T g.NT Q)} {q q' : Q} {B : g.NT}
    (hnd : (q, .nonterminal B, q') ∉ delta') :
    frontHeaderCount g (insert (q, .nonterminal B, q') delta') =
      frontHeaderCount g delta' + (g.rules.filter fun r => isFrontRule B r = true).card := by
  unfold frontHeaderCount
  rw [Finset.sum_insert hnd, Nat.add_comm]

/-- Insertion of a terminal transition leaves `backHeaderCount` unchanged. -/
theorem backHeaderCount_insert_terminal [DecidableEq T] [DecidableEq Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {delta' : Finset (Trans T g.NT Q)} {q q' : Q} {a : T}
    (hnd : (q, .terminal a, q') ∉ delta') :
    backHeaderCount g (insert (q, .terminal a, q') delta') = backHeaderCount g delta' := by
  unfold backHeaderCount
  rw [Finset.sum_insert hnd]
  simp

/-- Insertion of a nonterminal transition increments `backHeaderCount`. -/
theorem backHeaderCount_insert_nonterminal [DecidableEq T] [DecidableEq Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {delta' : Finset (Trans T g.NT Q)} {q q' : Q} {B : g.NT}
    (hnd : (q, .nonterminal B, q') ∉ delta') :
    backHeaderCount g (insert (q, .nonterminal B, q') delta') =
      backHeaderCount g delta' + (g.rules.filter fun r => isBackRule B r = true).card := by
  unfold backHeaderCount
  rw [Finset.sum_insert hnd, Nat.add_comm]

private theorem isChainRule_iff {N : Type*} [DecidableEq N] {B : N}
    {r : ContextFreeRule T N} :
    isChainRule B r = true ↔ r.output = [.nonterminal B] := by
  unfold isChainRule
  cases r.output with
  | nil => simp
  | cons s₁ xs =>
    cases xs with
    | nil =>
      cases s₁ with
      | terminal _ => simp
      | nonterminal B' => simp
    | cons _ _ => simp

private theorem bin_bool_elim {N : Type*} (out : List (Symbol T N)) (p : N → N → Bool) :
    (match out with
      | [.nonterminal B, .nonterminal C] => p B C
      | _ => false) = true ↔
      ∃ B C, out = [.nonterminal B, .nonterminal C] ∧ p B C = true := by
  cases out with
  | nil => simp
  | cons s₁ xs =>
    cases xs with
    | nil => simp
    | cons s₂ xs' =>
      cases xs' with
      | nil => cases s₁ <;> cases s₂ <;> simp
      | cons _ _ => simp

private theorem isFrontRule_iff {N : Type*} [DecidableEq N] {B : N}
    {r : ContextFreeRule T N} :
    isFrontRule B r = true ↔ ∃ C, r.output = [.nonterminal B, .nonterminal C] := by
  unfold isFrontRule
  rw [bin_bool_elim r.output (fun B' _ => B' == B)]
  simp

private theorem isBackRule_iff {N : Type*} [DecidableEq N] {B : N}
    {r : ContextFreeRule T N} :
    isBackRule B r = true ↔ ∃ C, r.output = [.nonterminal C, .nonterminal B] := by
  unfold isBackRule
  rw [bin_bool_elim r.output (fun _ B' => B' == B)]
  simp

private theorem isUnitRule_iff {N : Type*} {r : ContextFreeRule T N} :
    isUnitRule r = true ↔ ∃ B, r.output = [.nonterminal B] := by
  unfold isUnitRule
  cases r.output with
  | nil => simp
  | cons s₁ xs =>
    cases xs with
    | nil =>
      cases s₁ with
      | terminal _ => simp
      | nonterminal B => simp
    | cons _ _ => simp

private theorem isBinRule_iff {N : Type*} {r : ContextFreeRule T N} :
    isBinRule r = true ↔ ∃ B C, r.output = [.nonterminal B, .nonterminal C] := by
  unfold isBinRule
  rw [bin_bool_elim r.output (fun _ _ => true)]
  simp

/-- Shared cardinality bound for per-transition rule-bucket sums (`unitPairsCount`,
`frontHeaderCount`, `backHeaderCount`): if each rule matches at most one nonterminal key `B`
and every matched rule satisfies `q`, the sum over `delta'` is at most `|q-rules| · |Q|²`. -/
private theorem ruleCount_sum_le [Fintype Q] (g : ContextFreeGrammar T)
    (delta' : Finset (Trans T g.NT Q))
    (p : g.NT → ContextFreeRule T g.NT → Bool) (q : ContextFreeRule T g.NT → Bool)
    (huniq : ∀ r B₁ B₂, p B₁ r = true → p B₂ r = true → B₁ = B₂)
    (himp : ∀ r B, p B r = true → q r = true) :
    (∑ t ∈ delta', match t.2.1 with
      | .nonterminal B => (g.rules.filter fun r => p B r = true).card
      | .terminal _ => 0) ≤
      (g.rules.filter fun r => q r = true).card * Fintype.card Q ^ 2 := by
  classical
  let qR := g.rules.filter fun r => q r = true
  let S := delta'.biUnion fun t =>
    match t.2.1 with
    | .nonterminal B =>
        (g.rules.filter fun r => p B r = true).image fun r => (r, t.1, t.2.2)
    | .terminal _ => ∅
  have hcard_eq :
      (∑ t ∈ delta', match t.2.1 with
        | .nonterminal B => (g.rules.filter fun r => p B r = true).card
        | .terminal _ => 0) = S.card := by
    unfold S
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun t _ => ?_
      cases h : t.2.1 with
      | terminal _ => simp
      | nonterminal B =>
        rw [Finset.card_image_of_injective]
        intro r₁ r₂ heq; exact (Prod.mk.inj heq).1
    · rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      cases b1 <;> cases b2
      · simp at hx₁
      · simp at hx₁
      · simp at hx₂
      · simp only [Finset.mem_image, Finset.mem_filter] at hx₁ hx₂
        obtain ⟨r₁, ⟨_, hr₁⟩, hx₁⟩ := hx₁
        obtain ⟨r₂, ⟨_, hr₂⟩, hx₂⟩ := hx₂
        obtain ⟨rfl, hq⟩ := Prod.mk.inj (hx₁.trans hx₂.symm)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
        exact hne (by rw [huniq r₁ _ _ hr₁ hr₂])
  have hsub : S ⊆ qR ×ˢ (Finset.univ ×ˢ (Finset.univ : Finset Q)) := by
    intro x hx
    simp only [S, Finset.mem_biUnion] at hx
    obtain ⟨t, _, hx⟩ := hx
    cases h : t.2.1 with
    | terminal _ => rw [h] at hx; simp at hx
    | nonterminal B =>
      rw [h] at hx
      simp only [Finset.mem_image, Finset.mem_filter] at hx
      obtain ⟨r, ⟨hr, hp⟩, rfl⟩ := hx
      simp only [qR, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true]
      exact ⟨hr, himp r B hp⟩
  calc _ = S.card := hcard_eq
    _ ≤ (qR ×ˢ (Finset.univ ×ˢ (Finset.univ : Finset Q))).card := Finset.card_le_card hsub
    _ = qR.card * Fintype.card Q ^ 2 := by simp [Finset.card_product, sq]

/-- Upper bound on `unitPairsCount`: at most `|unit rules| · |Q|²`. -/
theorem unitPairsCount_le [Fintype Q] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (delta' : Finset (Trans T g.NT Q)) :
    unitPairsCount g delta' ≤
      (g.rules.filter fun r => isUnitRule r = true).card * Fintype.card Q ^ 2 :=
  ruleCount_sum_le g delta' isChainRule isUnitRule
    (fun r B₁ B₂ h₁ h₂ => by
      rw [isChainRule_iff] at h₁ h₂
      exact Symbol.nonterminal.inj (List.cons.inj (h₁.symm.trans h₂)).1)
    (fun r B h => isUnitRule_iff.mpr ⟨B, isChainRule_iff.mp h⟩)

/-- Upper bound on `frontHeaderCount`: at most `|binary rules| · |Q|²`. -/
theorem frontHeaderCount_le [Fintype Q] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (delta' : Finset (Trans T g.NT Q)) :
    frontHeaderCount g delta' ≤
      (g.rules.filter fun r => isBinRule r = true).card * Fintype.card Q ^ 2 :=
  ruleCount_sum_le g delta' isFrontRule isBinRule
    (fun r B₁ B₂ h₁ h₂ => by
      obtain ⟨_, ho₁⟩ := isFrontRule_iff.mp h₁
      obtain ⟨_, ho₂⟩ := isFrontRule_iff.mp h₂
      exact Symbol.nonterminal.inj (List.cons.inj (ho₁.symm.trans ho₂)).1)
    (fun r B h => by
      obtain ⟨C, ho⟩ := isFrontRule_iff.mp h
      exact isBinRule_iff.mpr ⟨B, C, ho⟩)

/-- Upper bound on `backHeaderCount`: at most `|binary rules| · |Q|²`. -/
theorem backHeaderCount_le [Fintype Q] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (delta' : Finset (Trans T g.NT Q)) :
    backHeaderCount g delta' ≤
      (g.rules.filter fun r => isBinRule r = true).card * Fintype.card Q ^ 2 :=
  ruleCount_sum_le g delta' isBackRule isBinRule
    (fun r B₁ B₂ h₁ h₂ => by
      obtain ⟨_, ho₁⟩ := isBackRule_iff.mp h₁
      obtain ⟨_, ho₂⟩ := isBackRule_iff.mp h₂
      exact Symbol.nonterminal.inj (List.cons.inj (List.cons.inj (ho₁.symm.trans ho₂)).2).1)
    (fun r B h => by
      obtain ⟨C, ho⟩ := isBackRule_iff.mp h
      exact isBinRule_iff.mpr ⟨C, B, ho⟩)

/-- Core `seen`/`eta`/`reasons`/`sound` invariant preserved by every `pushTrans` call. -/
structure CoreInv [DecidableEq T] [DecidableEq Q] [Fintype Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (A : NFA (Symbol T g.NT) Q) (initTrans : Finset (Trans T g.NT Q))
    (st : WorkState T g.NT Q) : Prop where
  /-- Every processed transition is marked seen. -/
  delta_sub_seen : st.delta' ⊆ st.seen
  /-- Every seen transition lies in `workUniverse`. -/
  seen_sub_univ : st.seen ⊆ workUniverse g initTrans
  /-- Stack `η` is duplicate-free. -/
  eta_nodup : st.eta.Nodup
  /-- Stack `η` holds exactly `seen \ δ'`. -/
  mem_eta_iff : ∀ t, t ∈ st.eta ↔ t ∈ st.seen ∧ t ∉ st.delta'
  /-- Each `Back(q, B)` list is duplicate-free. -/
  back_nodup : ∀ q B, (st.back q B).Nodup
  /-- `Back(q, B)` matches `δ'`. -/
  mem_back_iff : ∀ q B q', q' ∈ st.back q B ↔ (q, .nonterminal B, q') ∈ st.delta'
  /-- Each `Front(B, q')` list is duplicate-free. -/
  front_nodup : ∀ B q', (st.front B q').Nodup
  /-- `Front(B, q')` matches `δ'`. -/
  mem_front_iff : ∀ B q' q, q ∈ st.front B q' ↔ (q, .nonterminal B, q') ∈ st.delta'
  /-- Ranks in `δ'` lie strictly below `st.delta'.card`. -/
  ranks_lt : ∀ t ∈ st.delta', st.ranks t < st.delta'.card
  /-- Every seen transition has a valid, rank-decreasing reason. -/
  reasons_valid : ∀ t ∈ st.seen, ∃ rsn, st.reasons t = some rsn ∧
    ValidReason g initTrans st.delta' st.ranks t rsn
  /-- Every seen transition belongs to `PrestarStep`. -/
  sound : ∀ t ∈ st.seen, PrestarStep g A t.1 t.2.1 t.2.2

/-- Full internal invariant combining `CoreInv` with exact counter equalities. -/
structure FullWorkInv [DecidableEq T] [DecidableEq Q] [Fintype Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (A : NFA (Symbol T g.NT) Q) (initTrans : Finset (Trans T g.NT Q))
    (st : WorkState T g.NT Q) : Prop extends CoreInv g A initTrans st where
  /-- Exact `opsRemove` counter equality. -/
  opsRemove_eq : st.opsRemove = st.delta'.card
  /-- Exact `opsUnit` counter equality. -/
  opsUnit_eq : st.opsUnit = unitPairsCount g st.delta'
  /-- Exact `opsFrontHeader` counter equality. -/
  opsFrontHeader_eq : st.opsFrontHeader = frontHeaderCount g st.delta'
  /-- Exact `opsBackHeader` counter equality. -/
  opsBackHeader_eq : st.opsBackHeader = backHeaderCount g st.delta'
  /-- Exact `opsFrontBody` counter equality. -/
  opsFrontBody_eq : st.opsFrontBody = st.executedFront.card
  /-- Exact `opsBackBody` counter equality. -/
  opsBackBody_eq : st.opsBackBody = st.executedBack.card
  /-- Line-11 executed quadruples lie in `validBinQuads`. -/
  executedFront_sub : st.executedFront ⊆ validBinQuads g A
  /-- Line-14 executed quadruples lie in `validBinQuads`. -/
  executedBack_sub : st.executedBack ⊆ validBinQuads g A
  /-- Every line-11 quadruple has its first transition in `δ'`. -/
  executedFront_mem : ∀ x ∈ st.executedFront,
    ∃ B C, x.1.output = [.nonterminal B, .nonterminal C] ∧
      (x.2.1, .nonterminal B, x.2.2.1) ∈ st.delta'
  /-- Every line-14 quadruple has its second transition in `δ'`. -/
  executedBack_mem : ∀ x ∈ st.executedBack,
    ∃ B C, x.1.output = [.nonterminal B, .nonterminal C] ∧
      (x.2.2.1, .nonterminal C, x.2.2.2) ∈ st.delta'

/-- Under `CoreInv`, the union `δ' ∪ η` equals `seen`. -/
theorem CoreInv.delta_union_eta_eq [DecidableEq T] [DecidableEq Q] [Fintype Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {A : NFA (Symbol T g.NT) Q} {initTrans : Finset (Trans T g.NT Q)}
    {st : WorkState T g.NT Q} (h : CoreInv g A initTrans st) :
    st.delta' ∪ st.eta.toFinset = st.seen := by
  ext t
  simp only [Finset.mem_union, List.mem_toFinset, h.mem_eta_iff]
  exact ⟨fun hx => hx.elim (fun d => h.delta_sub_seen d) (fun p => p.1),
    fun hs => if hd : t ∈ st.delta' then Or.inl hd else Or.inr ⟨hs, hd⟩⟩

/-- `pushTrans` leaves `delta'` unchanged. -/
theorem pushTrans_delta' [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N]
    (st : WorkState T N Q) (t : Trans T N Q) (rsn : TransReason T N Q) :
    (pushTrans st t rsn).delta' = st.delta' := by unfold pushTrans; split_ifs <;> rfl

/-- `pushTrans` leaves `back` unchanged. -/
theorem pushTrans_back [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N]
    (st : WorkState T N Q) (t : Trans T N Q) (rsn : TransReason T N Q) :
    (pushTrans st t rsn).back = st.back := by unfold pushTrans; split_ifs <;> rfl

/-- `pushTrans` leaves `front` unchanged. -/
theorem pushTrans_front [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N]
    (st : WorkState T N Q) (t : Trans T N Q) (rsn : TransReason T N Q) :
    (pushTrans st t rsn).front = st.front := by unfold pushTrans; split_ifs <;> rfl

/-- `pushTrans` leaves `ranks` unchanged. -/
theorem pushTrans_ranks [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N]
    (st : WorkState T N Q) (t : Trans T N Q) (rsn : TransReason T N Q) :
    (pushTrans st t rsn).ranks = st.ranks := by unfold pushTrans; split_ifs <;> rfl

/-- `pushTrans` leaves `opsInitDelta` unchanged. -/
theorem pushTrans_opsInitDelta [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N]
    (st : WorkState T N Q) (t : Trans T N Q) (rsn : TransReason T N Q) :
    (pushTrans st t rsn).opsInitDelta = st.opsInitDelta := by unfold pushTrans; split_ifs <;> rfl

/-- `pushTrans` leaves `opsInitTerm` unchanged. -/
theorem pushTrans_opsInitTerm [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N]
    (st : WorkState T N Q) (t : Trans T N Q) (rsn : TransReason T N Q) :
    (pushTrans st t rsn).opsInitTerm = st.opsInitTerm := by unfold pushTrans; split_ifs <;> rfl

/-- `pushTrans` leaves `opsInitEps` unchanged. -/
theorem pushTrans_opsInitEps [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N]
    (st : WorkState T N Q) (t : Trans T N Q) (rsn : TransReason T N Q) :
    (pushTrans st t rsn).opsInitEps = st.opsInitEps := by unfold pushTrans; split_ifs <;> rfl

/-- `pushTrans` leaves `opsRemove` unchanged. -/
theorem pushTrans_opsRemove [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N]
    (st : WorkState T N Q) (t : Trans T N Q) (rsn : TransReason T N Q) :
    (pushTrans st t rsn).opsRemove = st.opsRemove := by unfold pushTrans; split_ifs <;> rfl

/-- `pushTrans` leaves `opsUnit` unchanged. -/
theorem pushTrans_opsUnit [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N]
    (st : WorkState T N Q) (t : Trans T N Q) (rsn : TransReason T N Q) :
    (pushTrans st t rsn).opsUnit = st.opsUnit := by unfold pushTrans; split_ifs <;> rfl

/-- `pushTrans` leaves `opsFrontHeader` unchanged. -/
theorem pushTrans_opsFrontHeader [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N]
    (st : WorkState T N Q) (t : Trans T N Q) (rsn : TransReason T N Q) :
    (pushTrans st t rsn).opsFrontHeader = st.opsFrontHeader := by
  unfold pushTrans; split_ifs <;> rfl

/-- `pushTrans` leaves `opsFrontBody` unchanged. -/
theorem pushTrans_opsFrontBody [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N]
    (st : WorkState T N Q) (t : Trans T N Q) (rsn : TransReason T N Q) :
    (pushTrans st t rsn).opsFrontBody = st.opsFrontBody := by unfold pushTrans; split_ifs <;> rfl

/-- `pushTrans` leaves `opsBackHeader` unchanged. -/
theorem pushTrans_opsBackHeader [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N]
    (st : WorkState T N Q) (t : Trans T N Q) (rsn : TransReason T N Q) :
    (pushTrans st t rsn).opsBackHeader = st.opsBackHeader := by
  unfold pushTrans; split_ifs <;> rfl

/-- `pushTrans` leaves `opsBackBody` unchanged. -/
theorem pushTrans_opsBackBody [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N]
    (st : WorkState T N Q) (t : Trans T N Q) (rsn : TransReason T N Q) :
    (pushTrans st t rsn).opsBackBody = st.opsBackBody := by unfold pushTrans; split_ifs <;> rfl

/-- `pushTrans` leaves `executedFront` unchanged. -/
theorem pushTrans_executedFront [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N]
    (st : WorkState T N Q) (t : Trans T N Q) (rsn : TransReason T N Q) :
    (pushTrans st t rsn).executedFront = st.executedFront := by
  unfold pushTrans; split_ifs <;> rfl

/-- `pushTrans` leaves `executedBack` unchanged. -/
theorem pushTrans_executedBack [DecidableEq T] [DecidableEq Q] {N : Type*} [DecidableEq N]
    (st : WorkState T N Q) (t : Trans T N Q) (rsn : TransReason T N Q) :
    (pushTrans st t rsn).executedBack = st.executedBack := by unfold pushTrans; split_ifs <;> rfl

/-- `pushTrans` preserves `CoreInv` and inserts `t` into `seen`. -/
theorem pushTrans_coreInv [DecidableEq T] [DecidableEq Q] [Fintype Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {A : NFA (Symbol T g.NT) Q} {initTrans : Finset (Trans T g.NT Q)}
    {st : WorkState T g.NT Q} (hinv : CoreInv g A initTrans st)
    {t : Trans T g.NT Q} {rsn : TransReason T g.NT Q}
    (htU : t ∈ workUniverse g initTrans)
    (htSound : PrestarStep g A t.1 t.2.1 t.2.2)
    (htRsn : t ∉ st.delta' → ValidReason g initTrans st.delta' st.ranks t rsn) :
    CoreInv g A initTrans (pushTrans st t rsn) ∧
      t ∈ (pushTrans st t rsn).seen ∧
      st.seen ⊆ (pushTrans st t rsn).seen := by
  unfold pushTrans
  split_ifs with hmem
  · exact ⟨hinv, hmem, Finset.Subset.rfl⟩
  · have htnd : t ∉ st.delta' := fun hd => hmem (hinv.delta_sub_seen hd)
    have htn_eta : t ∉ st.eta := fun he => hmem ((hinv.mem_eta_iff t).mp he).1
    refine ⟨?_, Finset.mem_insert_self _ _, Finset.subset_insert _ _⟩
    refine
      { delta_sub_seen := hinv.delta_sub_seen.trans (Finset.subset_insert _ _)
        seen_sub_univ := Finset.insert_subset htU hinv.seen_sub_univ
        eta_nodup := List.nodup_cons.mpr ⟨htn_eta, hinv.eta_nodup⟩
        mem_eta_iff := fun u => ?_
        back_nodup := hinv.back_nodup
        mem_back_iff := hinv.mem_back_iff
        front_nodup := hinv.front_nodup
        mem_front_iff := hinv.mem_front_iff
        ranks_lt := hinv.ranks_lt
        reasons_valid := fun u hu => ?_
        sound := fun u hu => ?_ }
    · simp only [List.mem_cons, Finset.mem_insert, hinv.mem_eta_iff]
      exact ⟨fun h => h.elim (fun h1 => ⟨Or.inl h1, h1 ▸ htnd⟩) (fun p => ⟨Or.inr p.1, p.2⟩),
        fun ⟨h1, h2⟩ => h1.elim Or.inl (fun hs => Or.inr ⟨hs, h2⟩)⟩
    · rcases Finset.mem_insert.mp hu with rfl | hu
      · exact ⟨rsn, by simp, htRsn htnd⟩
      · have hne : u ≠ t := fun h => hmem (h ▸ hu)
        obtain ⟨r0, hr0, hv0⟩ := hinv.reasons_valid u hu
        exact ⟨r0, by simp [hne, hr0], hv0⟩
    · rcases Finset.mem_insert.mp hu with rfl | hu
      · exact htSound
      · exact hinv.sound u hu

/-- Summary record for `foldl_push_core`. -/
structure FoldPushRes [DecidableEq T] [DecidableEq Q] [Fintype Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (A : NFA (Symbol T g.NT) Q) (initTrans : Finset (Trans T g.NT Q)) {ι : Type*}
    (tOf : ι → Trans T g.NT Q) (xs : List ι) (st st' : WorkState T g.NT Q) : Prop where
  /-- Core invariant holds after the fold. -/
  core : CoreInv g A initTrans st'
  /-- `delta'` is unchanged. -/
  delta_eq : st'.delta' = st.delta'
  /-- `back` is unchanged. -/
  back_eq : st'.back = st.back
  /-- `front` is unchanged. -/
  front_eq : st'.front = st.front
  /-- `ranks` is unchanged. -/
  ranks_eq : st'.ranks = st.ranks
  /-- `seen` grows monotonically. -/
  seen_sub : st.seen ⊆ st'.seen
  /-- Every pushed element enters `seen`. -/
  mem_seen : ∀ x ∈ xs, tOf x ∈ st'.seen

/-- Generic fold lemma for a loop that updates `st` via `pushTrans` and counter/audit
fields without modifying `delta'`, `back`, `front`, `ranks`, `seen`, `eta`, or `reasons`. -/
theorem foldl_push_core [DecidableEq T] [DecidableEq Q] [Fintype Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {A : NFA (Symbol T g.NT) Q} {initTrans : Finset (Trans T g.NT Q)} {ι : Type*}
    (f : WorkState T g.NT Q → ι → WorkState T g.NT Q)
    (tOf : ι → Trans T g.NT Q) (rOf : ι → TransReason T g.NT Q)
    (hf_same : ∀ st x,
      let st' := pushTrans st (tOf x) (rOf x)
      (f st x).delta' = st'.delta' ∧ (f st x).seen = st'.seen ∧
      (f st x).eta = st'.eta ∧ (f st x).back = st'.back ∧
      (f st x).front = st'.front ∧ (f st x).reasons = st'.reasons ∧
      (f st x).ranks = st'.ranks) :
    ∀ (xs : List ι) (st : WorkState T g.NT Q),
      CoreInv g A initTrans st →
      (∀ x ∈ xs, tOf x ∈ workUniverse g initTrans ∧
        PrestarStep g A (tOf x).1 (tOf x).2.1 (tOf x).2.2 ∧
        ((tOf x) ∉ st.delta' → ValidReason g initTrans st.delta' st.ranks (tOf x) (rOf x))) →
      FoldPushRes g A initTrans tOf xs st (xs.foldl f st) := by
  intro xs
  induction xs with
  | nil =>
    intro st hinv _
    exact ⟨hinv, rfl, rfl, rfl, rfl, Finset.Subset.rfl, fun _ h => by simp at h⟩
  | cons x xs ih =>
    intro st hinv hxs
    obtain ⟨hU, hS, hR⟩ := hxs x List.mem_cons_self
    have hpush := pushTrans_coreInv g hinv hU hS hR
    have hfs := hf_same st x
    have hinv1 : CoreInv g A initTrans (f st x) :=
      { delta_sub_seen := by rw [hfs.1, hfs.2.1]; exact hpush.1.delta_sub_seen
        seen_sub_univ := by rw [hfs.2.1]; exact hpush.1.seen_sub_univ
        eta_nodup := by rw [hfs.2.2.1]; exact hpush.1.eta_nodup
        mem_eta_iff := fun u => by
          rw [hfs.2.2.1, hfs.2.1, hfs.1]; exact hpush.1.mem_eta_iff u
        back_nodup := fun q B => by rw [hfs.2.2.2.1]; exact hpush.1.back_nodup q B
        mem_back_iff := fun q B q' => by
          rw [hfs.2.2.2.1, hfs.1]; exact hpush.1.mem_back_iff q B q'
        front_nodup := fun B q' => by rw [hfs.2.2.2.2.1]; exact hpush.1.front_nodup B q'
        mem_front_iff := fun B q' q => by
          rw [hfs.2.2.2.2.1, hfs.1]; exact hpush.1.mem_front_iff B q' q
        ranks_lt := fun u hu => by
          rw [hfs.1] at hu ⊢; rw [hfs.2.2.2.2.2.2]; exact hpush.1.ranks_lt u hu
        reasons_valid := fun u hu => by
          rw [hfs.2.1] at hu
          rw [hfs.2.2.2.2.2.1, hfs.1, hfs.2.2.2.2.2.2]
          exact hpush.1.reasons_valid u hu
        sound := fun u hu => by rw [hfs.2.1] at hu; exact hpush.1.sound u hu }
    have hd1 : (f st x).delta' = st.delta' := hfs.1.trans (pushTrans_delta' st _ _)
    have hb1 : (f st x).back = st.back := hfs.2.2.2.1.trans (pushTrans_back st _ _)
    have hf1 : (f st x).front = st.front := hfs.2.2.2.2.1.trans (pushTrans_front st _ _)
    have hr1 : (f st x).ranks = st.ranks := hfs.2.2.2.2.2.2.trans (pushTrans_ranks st _ _)
    have hrec := ih (f st x) hinv1 (fun y hy => by
      rw [hd1, hr1]; exact hxs y (List.mem_cons_of_mem _ hy))
    refine ⟨hrec.core, hrec.delta_eq.trans hd1, hrec.back_eq.trans hb1, hrec.front_eq.trans hf1,
      hrec.ranks_eq.trans hr1, (hpush.2.2.trans (by rw [hfs.2.1])).trans hrec.seen_sub,
      fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hrec.seen_sub (by rw [hfs.2.1]; exact hpush.2.1)
    · exact hrec.mem_seen y hy

/-- Generic fold lemma for a scalar counter incremented by `1` on each element. -/
theorem foldl_nat_inc {α β : Type*} (proj : α → ℕ) (f : α → β → α)
    (hstep : ∀ s x, proj (f s x) = proj s + 1) :
    ∀ (xs : List β) (s : α), proj (xs.foldl f s) = proj s + xs.length
  | [], s => by simp
  | x :: xs, s => by
    simp only [List.foldl_cons, List.length_cons]
    rw [foldl_nat_inc proj f hstep xs (f s x), hstep s x]
    omega

/-- Generic fold lemma for an untouched projection. -/
theorem foldl_const {α β γ : Type*} (proj : α → γ) (f : α → β → α)
    (hstep : ∀ s x, proj (f s x) = proj s) :
    ∀ (xs : List β) (s : α), proj (xs.foldl f s) = proj s
  | [], _ => rfl
  | x :: xs, s => by
    simp only [List.foldl_cons]
    rw [foldl_const proj f hstep xs (f s x), hstep s x]

/-- Inserting a fresh transition `t_new` into `δ'` with rank `δ'.card` preserves `ValidReason`. -/
theorem validReason_mono_delta [DecidableEq T] [DecidableEq Q]
    (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {initTrans delta' : Finset (Trans T g.NT Q)} {ranks : Trans T g.NT Q → ℕ}
    {t_new : Trans T g.NT Q} (htnd : t_new ∉ delta')
    (hranks_lt : ∀ x ∈ delta', ranks x < delta'.card)
    {u : Trans T g.NT Q} {rsn : TransReason T g.NT Q}
    (hv : ValidReason g initTrans delta' ranks u rsn) :
    ValidReason g initTrans (insert t_new delta')
      (fun x => if x = t_new then delta'.card else ranks x) u rsn := by
  cases rsn with
  | base sym => exact hv
  | termRule r a => exact hv
  | epsRule r => exact hv
  | unitRule r B =>
    obtain ⟨hr, hinp, hout, hchild, hlt⟩ := hv
    have hchild_ne : (u.1, .nonterminal B, u.2.2) ≠ t_new := fun h => htnd (h ▸ hchild)
    refine ⟨hr, hinp, hout, Finset.mem_insert_of_mem hchild, fun hu => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simp [hchild_ne, hranks_lt _ hchild]
    · have hu_ne : u ≠ t_new := fun h => htnd (h ▸ hu)
      simp [hchild_ne, hu_ne, hlt hu]
  | binRule r B C mid =>
    obtain ⟨hr, hinp, hout, hc1, hc2, hlt⟩ := hv
    have hc1_ne : (u.1, .nonterminal B, mid) ≠ t_new := fun h => htnd (h ▸ hc1)
    have hc2_ne : (mid, .nonterminal C, u.2.2) ≠ t_new := fun h => htnd (h ▸ hc2)
    refine ⟨hr, hinp, hout, Finset.mem_insert_of_mem hc1, Finset.mem_insert_of_mem hc2,
      fun hu => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simp [hc1_ne, hc2_ne, hranks_lt _ hc1, hranks_lt _ hc2]
    · have hu_ne : u ≠ t_new := fun h => htnd (h ▸ hu)
      simp [hc1_ne, hc2_ne, hu_ne, (hlt hu).1, (hlt hu).2]

/-- Membership characterization for `buildRuleIndex.termRules`. -/
theorem mem_buildRuleIndex_term {N : Type*} [DecidableEq N]
    {rulesList : List (ContextFreeRule T N)} {p : ContextFreeRule T N × T} :
    p ∈ (buildRuleIndex rulesList).termRules ↔
      p.1 ∈ rulesList ∧ p.1.output = [.terminal p.2] := by
  simp only [buildRuleIndex, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, h⟩
    cases ho : r.output with
    | nil => rw [ho] at h; simp at h
    | cons s₁ xs =>
      cases xs with
      | nil =>
        cases s₁ with
        | terminal a =>
          rw [ho] at h; dsimp only at h
          have hp : (r, a) = p := Option.some.inj h
          subst hp; exact ⟨hr, ho⟩
        | nonterminal _ => rw [ho] at h; simp at h
      | cons _ _ => rw [ho] at h; simp at h
  · rintro ⟨hr, hout⟩
    exact ⟨p.1, hr, by simp [hout]⟩

/-- Membership characterization for `buildRuleIndex.epsRules`. -/
theorem mem_buildRuleIndex_eps {N : Type*} [DecidableEq N]
    {rulesList : List (ContextFreeRule T N)} {r : ContextFreeRule T N} :
    r ∈ (buildRuleIndex rulesList).epsRules ↔ r ∈ rulesList ∧ r.output = [] := by
  simp only [buildRuleIndex, List.mem_filter]
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨hr, ?_⟩
    cases ho : r.output with
    | nil => rfl
    | cons _ _ => rw [ho] at h; simp at h
  · rintro ⟨hr, hout⟩
    exact ⟨hr, by simp [hout]⟩

/-- Length bound on `buildRuleIndex.termRules`. -/
theorem length_termRules_le {N : Type*} [DecidableEq N]
    (rulesList : List (ContextFreeRule T N)) :
    ((buildRuleIndex rulesList).termRules).length ≤ rulesList.length :=
  List.length_filterMap_le _ _

/-- Length bound on `buildRuleIndex.epsRules`. -/
theorem length_epsRules_le {N : Type*} [DecidableEq N]
    (rulesList : List (ContextFreeRule T N)) :
    ((buildRuleIndex rulesList).epsRules).length ≤ rulesList.length :=
  List.length_filter_le _ _

/-- Membership characterization for `buildRuleIndex.chainRules`. -/
theorem mem_buildRuleIndex_chain {N : Type*} [DecidableEq N]
    {rulesList : List (ContextFreeRule T N)} {B : N} {r : ContextFreeRule T N} :
    r ∈ (buildRuleIndex rulesList).chainRules B ↔
      r ∈ rulesList ∧ r.output = [.nonterminal B] := by
  simp only [buildRuleIndex, List.mem_filter, isChainRule_iff]

/-- Elimination helper for matching a binary nonterminal production right-hand side. -/
private theorem bin_output_elim {N α : Type*} (out : List (Symbol T N))
    (f : N → N → Option α) (y : α) :
    (match out with
      | [.nonterminal B, .nonterminal C] => f B C
      | _ => none) = some y ↔
      ∃ B C, out = [.nonterminal B, .nonterminal C] ∧ f B C = some y := by
  cases out with
  | nil => simp
  | cons s₁ xs =>
    cases xs with
    | nil => simp
    | cons s₂ xs' =>
      cases xs' with
      | nil =>
        cases s₁ <;> cases s₂ <;> simp
      | cons _ _ => simp

/-- `List.filterMap` preserves `Nodup` when the mapped pair records its input in the first slot. -/
private theorem nodup_filterMap_of_fst_eq {α β : Type*} {f : α → Option (α × β)}
    (hf : ∀ a p, f a = some p → p.1 = a) {l : List α} (hnd : l.Nodup) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.filterMap_cons]
    cases hfx : f x with
    | none => exact ih hnd.2
    | some p =>
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hnd.2⟩
      obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.mp hm
      have hx : p.1 = x := hf x p hfx
      have hy' : p.1 = y := hf y p hfy
      exact hnd.1 (hx ▸ hy'.symm ▸ hy)

/-- Membership characterization for `buildRuleIndex.frontRules`. -/
theorem mem_buildRuleIndex_front {N : Type*} [DecidableEq N]
    {rulesList : List (ContextFreeRule T N)} {B : N} {p : ContextFreeRule T N × N} :
    p ∈ (buildRuleIndex rulesList).frontRules B ↔
      p.1 ∈ rulesList ∧ p.1.output = [.nonterminal B, .nonterminal p.2] := by
  simp only [buildRuleIndex, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨B', C, ho, hsome⟩ := (bin_output_elim r.output
      (fun B' C => if B' = B then some (r, C) else none) p).mp h
    split_ifs at hsome with hB
    subst hB
    have hp : (r, C) = p := Option.some.inj hsome
    subst hp
    exact ⟨hr, ho⟩
  · rintro ⟨hr, hout⟩
    exact ⟨p.1, hr, by simp [hout]⟩

/-- Membership characterization for `buildRuleIndex.backRules`. -/
theorem mem_buildRuleIndex_back {N : Type*} [DecidableEq N]
    {rulesList : List (ContextFreeRule T N)} {B : N} {p : ContextFreeRule T N × N} :
    p ∈ (buildRuleIndex rulesList).backRules B ↔
      p.1 ∈ rulesList ∧ p.1.output = [.nonterminal p.2, .nonterminal B] := by
  simp only [buildRuleIndex, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨C, B', ho, hsome⟩ := (bin_output_elim r.output
      (fun C B' => if B' = B then some (r, C) else none) p).mp h
    split_ifs at hsome with hB
    subst hB
    have hp : (r, C) = p := Option.some.inj hsome
    subst hp
    exact ⟨hr, ho⟩
  · rintro ⟨hr, hout⟩
    exact ⟨p.1, hr, by simp [hout]⟩

/-- Duplicate-freeness of `buildRuleIndex.frontRules`. -/
theorem nodup_buildRuleIndex_front {N : Type*} [DecidableEq N]
    {rulesList : List (ContextFreeRule T N)} (hnd : rulesList.Nodup) (B : N) :
    ((buildRuleIndex rulesList).frontRules B).Nodup :=
  nodup_filterMap_of_fst_eq (fun r p h => by
    obtain ⟨B', C, _, hsome⟩ := (bin_output_elim r.output
      (fun B' C => if B' = B then some (r, C) else none) p).mp h
    split_ifs at hsome
    exact congrArg Prod.fst (Option.some.inj hsome).symm) hnd

/-- Duplicate-freeness of `buildRuleIndex.backRules`. -/
theorem nodup_buildRuleIndex_back {N : Type*} [DecidableEq N]
    {rulesList : List (ContextFreeRule T N)} (hnd : rulesList.Nodup) (B : N) :
    ((buildRuleIndex rulesList).backRules B).Nodup :=
  nodup_filterMap_of_fst_eq (fun r p h => by
    obtain ⟨C, B', _, hsome⟩ := (bin_output_elim r.output
      (fun C B' => if B' = B then some (r, C) else none) p).mp h
    split_ifs at hsome
    exact congrArg Prod.fst (Option.some.inj hsome).symm) hnd

/-- Exact length of `buildRuleIndex.chainRules B`. -/
theorem length_chainRules_eq (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {rulesList : List (ContextFreeRule T g.NT)}
    (hrules : ∀ r, r ∈ rulesList ↔ r ∈ g.rules) (hnd : rulesList.Nodup) (B : g.NT) :
    ((buildRuleIndex rulesList).chainRules B).length =
      (g.rules.filter fun r => isChainRule B r = true).card := by
  classical
  have hnd' : ((buildRuleIndex rulesList).chainRules B).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hnd']
  congr 1; ext r
  simp only [List.mem_toFinset, Finset.mem_filter, mem_buildRuleIndex_chain, isChainRule_iff,
    hrules]

/-- Exact length of `buildRuleIndex.frontRules B`. -/
theorem length_frontRules_eq (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {rulesList : List (ContextFreeRule T g.NT)}
    (hrules : ∀ r, r ∈ rulesList ↔ r ∈ g.rules) (hnd : rulesList.Nodup) (B : g.NT) :
    ((buildRuleIndex rulesList).frontRules B).length =
      (g.rules.filter fun r => isFrontRule B r = true).card := by
  classical
  rw [← List.toFinset_card_of_nodup (nodup_buildRuleIndex_front hnd B)]
  have himg : ((buildRuleIndex rulesList).frontRules B).toFinset.image Prod.fst =
      g.rules.filter fun r => isFrontRule B r = true := by
    ext r
    simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_filter, mem_buildRuleIndex_front,
      isFrontRule_iff, hrules]
    exact ⟨fun ⟨⟨_, C⟩, ⟨hr', ho⟩, h⟩ => h ▸ ⟨hr', C, ho⟩,
      fun ⟨hr, C, ho⟩ => ⟨(r, C), ⟨hr, ho⟩, rfl⟩⟩
  rw [← himg, Finset.card_image_of_injOn]
  intro p₁ hp₁ p₂ hp₂ hfst
  simp only [Finset.mem_coe, List.mem_toFinset, mem_buildRuleIndex_front] at hp₁ hp₂
  have h1 := hp₁.2; rw [hfst] at h1
  have hC := Symbol.nonterminal.inj (List.cons.inj (List.cons.inj (h1.symm.trans hp₂.2)).2).1
  exact Prod.ext hfst hC

/-- Exact length of `buildRuleIndex.backRules B`. -/
theorem length_backRules_eq (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {rulesList : List (ContextFreeRule T g.NT)}
    (hrules : ∀ r, r ∈ rulesList ↔ r ∈ g.rules) (hnd : rulesList.Nodup) (B : g.NT) :
    ((buildRuleIndex rulesList).backRules B).length =
      (g.rules.filter fun r => isBackRule B r = true).card := by
  classical
  rw [← List.toFinset_card_of_nodup (nodup_buildRuleIndex_back hnd B)]
  have himg : ((buildRuleIndex rulesList).backRules B).toFinset.image Prod.fst =
      g.rules.filter fun r => isBackRule B r = true := by
    ext r
    simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_filter, mem_buildRuleIndex_back,
      isBackRule_iff, hrules]
    exact ⟨fun ⟨⟨_, C⟩, ⟨hr', ho⟩, h⟩ => h ▸ ⟨hr', C, ho⟩,
      fun ⟨hr, C, ho⟩ => ⟨(r, C), ⟨hr, ho⟩, rfl⟩⟩
  rw [← himg, Finset.card_image_of_injOn]
  intro p₁ hp₁ p₂ hp₂ hfst
  simp only [Finset.mem_coe, List.mem_toFinset, mem_buildRuleIndex_back] at hp₁ hp₂
  have h1 := hp₁.2; rw [hfst] at h1
  have hC := Symbol.nonterminal.inj (List.cons.inj (h1.symm.trans hp₂.2)).1
  exact Prod.ext hfst hC

end WorklistState

end Papers.arxiv_2410_19386
