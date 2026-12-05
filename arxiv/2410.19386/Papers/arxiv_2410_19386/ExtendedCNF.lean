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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Linear-Size Conversion to Extended Chomsky Normal Form (`arXiv:2410.19386`, Section 4)

Formalizes the normal-form reduction and alphabet-size bound stated at the beginning of
Section 4 (`s:impl`, `main.tex:378-386`) of Javier Esparza, Peter Rossmanith, and Stefan
Schwoon, "A Uniform Framework for Problems on Context-Free Grammars" (`arXiv:2410.19386`):

1. Any context-free grammar `g` can be transformed into an extended Chomsky normal form
   grammar `toExtendedCNF g` (rules of the shapes `A → BC`, `A → a`, `A → B`, `A → ε`)
   preserving derivations over original symbols and the generated language `g.language`,
   with linear growth in the number and total size of productions (`main.tex:381-384`).
2. When every symbol of `Σ = V ∪ T` occurs in at least one production of an extended-CNF
   grammar, `|Σ| ≤ 3 |P|` (`main.tex:384-386`, `main.tex:474`).

## Main definitions

* `Papers.arxiv_2410_19386.ECNFSym`: nonterminal alphabet of `toExtendedCNF g`.
* `Papers.arxiv_2410_19386.toExtendedCNF`: linear-size extended-CNF conversion of any
  `ContextFreeGrammar T`.
* `Papers.arxiv_2410_19386.AllSymbolsOccur`: standing assumption that every element of
  `Symbol T g.NT` occurs in some rule of `g`.

## Main results

* `Papers.arxiv_2410_19386.isExtendedCNF_toExtendedCNF`: every rule of `toExtendedCNF g`
  is in extended CNF.
* `Papers.arxiv_2410_19386.toExtendedCNF_rules_card_le`: linear bound on the number of
  productions of `toExtendedCNF g`.
* `Papers.arxiv_2410_19386.toExtendedCNF_derives_iff`: derivation equivalence on lifted
  original sentential forms.
* `Papers.arxiv_2410_19386.toExtendedCNF_language_eq`: language preservation.
* `Papers.arxiv_2410_19386.card_symbol_le_three_mul_rules`: `|Σ| ≤ 3 |P|` under
  `AllSymbolsOccur` and `IsExtendedCNF`.
-/

public section

namespace Papers.arxiv_2410_19386

section LinearConversion

variable {T : Type*}

/-- Nonterminal type for the linear-size extended-CNF conversion of a grammar with
nonterminals `N`. Keeping `ruleIdx` and `pos` in `ℕ` keeps `ECNFSym N : Type` even when
the terminal type `T` lives in an arbitrary universe. -/
inductive ECNFSym (N : Type) : Type
  | orig (A : N)
  | suffix (ruleIdx : ℕ) (pos : ℕ)
  | term (ruleIdx : ℕ) (pos : ℕ)
deriving DecidableEq

/-- Lift an original grammar symbol into the extended-CNF symbol alphabet. -/
def liftECNFSymbol {N : Type} : Symbol T N → Symbol T (ECNFSym N)
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal (.orig A)

/-- Lift an original sentential form into the extended-CNF symbol alphabet. -/
def liftECNFList {N : Type} (w : List (Symbol T N)) : List (Symbol T (ECNFSym N)) :=
  w.map liftECNFSymbol

@[simp]
theorem liftECNFList_nil {N : Type} :
    liftECNFList (T := T) (N := N) [] = [] := by
  rfl

@[simp]
theorem liftECNFList_singleton_nonterminal {N : Type} (A : N) :
    liftECNFList (T := T) [.nonterminal A] = [.nonterminal (.orig A)] := by
  rfl

@[simp]
theorem liftECNFList_append {N : Type} (u v : List (Symbol T N)) :
    liftECNFList (u ++ v) = liftECNFList u ++ liftECNFList v :=
  List.map_append

@[simp]
theorem liftECNFList_map_terminal {N : Type} (w : List T) :
    liftECNFList (N := N) (w.map Symbol.terminal) = w.map Symbol.terminal := by
  simp [liftECNFList, liftECNFSymbol]

/-- Nonterminal standing for position `pos` inside rule `ruleIdx` during binarization. -/
private def posNT {N : Type} (ruleIdx pos : ℕ) : Symbol T N → ECNFSym N
  | .terminal _ => .term ruleIdx pos
  | .nonterminal B => .orig B

/-- Terminal wrapper rules emitted for a suffix `xs` starting at offset `pos` of rule
`ruleIdx`. -/
private def termWrapperRules {N : Type} (ruleIdx : ℕ) :
    ℕ → List (Symbol T N) → List (ContextFreeRule T (ECNFSym N))
  | _, [] => []
  | pos, .terminal a :: xs =>
      ⟨.term ruleIdx pos, [.terminal a]⟩ :: termWrapperRules ruleIdx (pos + 1) xs
  | pos, .nonterminal _ :: xs => termWrapperRules ruleIdx (pos + 1) xs

/-- Right-associative binary chain rules emitted for a suffix `xs` of length `≥ 2` starting
at offset `pos` of rule `ruleIdx`, with head nonterminal `lhs`. -/
private def binaryChainRules {N : Type} (ruleIdx : ℕ) :
    ECNFSym N → ℕ → List (Symbol T N) → List (ContextFreeRule T (ECNFSym N))
  | lhs, pos, [s₁, s₂] =>
      [⟨lhs, [.nonterminal (posNT ruleIdx pos s₁), .nonterminal (posNT ruleIdx (pos + 1) s₂)]⟩]
  | lhs, pos, s₁ :: s₂ :: s₃ :: xs =>
      ⟨lhs, [.nonterminal (posNT ruleIdx pos s₁), .nonterminal (.suffix ruleIdx (pos + 1))]⟩ ::
        binaryChainRules ruleIdx (.suffix ruleIdx (pos + 1)) (pos + 1) (s₂ :: s₃ :: xs)
  | _, _, _ => []

/-- Extended-CNF rules emitted for the `ruleIdx`-th rule `r`. -/
private def convertRule {N : Type} (ruleIdx : ℕ) (r : ContextFreeRule T N) :
    List (ContextFreeRule T (ECNFSym N)) :=
  match r.output with
  | [] => [⟨.orig r.input, []⟩]
  | [s] => [⟨.orig r.input, [liftECNFSymbol s]⟩]
  | s₁ :: s₂ :: xs =>
      termWrapperRules ruleIdx 0 (s₁ :: s₂ :: xs) ++
        binaryChainRules ruleIdx (.orig r.input) 0 (s₁ :: s₂ :: xs)

/-- Enumerate a grammar's rule `Finset` into a list. -/
private noncomputable def ruleList (g : ContextFreeGrammar T) : List (ContextFreeRule T g.NT) :=
  g.rules.toList

/-- All converted extended-CNF rules collected across `ruleList g`. -/
private noncomputable def convertedRulesList (g : ContextFreeGrammar T) :
    List (ContextFreeRule T (ECNFSym g.NT)) :=
  ((ruleList g).zipIdx).flatMap fun ⟨r, i⟩ => convertRule i r

/-- Production set of the linear-size extended-CNF grammar `toExtendedCNF g`. -/
noncomputable def toExtendedCNFRules (g : ContextFreeGrammar T) :
    Finset (ContextFreeRule T (ECNFSym g.NT)) := by
  classical
  exact (convertedRulesList g).toFinset

private theorem mem_toExtendedCNFRules_iff {g : ContextFreeGrammar T}
    {r' : ContextFreeRule T (ECNFSym g.NT)} :
    r' ∈ toExtendedCNFRules g ↔ r' ∈ convertedRulesList g := by
  classical
  simp [toExtendedCNFRules]

private theorem card_toExtendedCNFRules_le (g : ContextFreeGrammar T) :
    (toExtendedCNFRules g).card ≤ (convertedRulesList g).length := by
  classical
  exact List.toFinset_card_le (convertedRulesList g)

/-- Linear-size conversion of an arbitrary context-free grammar `g` to extended Chomsky
normal form (`main.tex:381-384`). -/
noncomputable abbrev toExtendedCNF (g : ContextFreeGrammar T) : ContextFreeGrammar T where
  NT := ECNFSym g.NT
  initial := .orig g.initial
  rules := toExtendedCNFRules g

private theorem termWrapperRules_isECNF {N : Type} (i pos : ℕ) (xs : List (Symbol T N)) :
    ∀ r ∈ termWrapperRules i pos xs, IsExtendedCNFRule r := by
  induction xs generalizing pos with
  | nil => simp [termWrapperRules]
  | cons s xs ih =>
    cases s with
    | terminal a =>
      intro r hr
      simp only [termWrapperRules, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact isExtendedCNFRule_iff.mpr (Or.inr (Or.inl ⟨a, rfl⟩))
      · exact ih (pos + 1) r hr
    | nonterminal B =>
      intro r hr
      exact ih (pos + 1) r hr

private theorem binaryChainRules_isECNF {N : Type} (i : ℕ) (lhs : ECNFSym N) (pos : ℕ)
    (xs : List (Symbol T N)) :
    ∀ r ∈ binaryChainRules i lhs pos xs, IsExtendedCNFRule r := by
  induction xs generalizing lhs pos with
  | nil => simp [binaryChainRules]
  | cons s₁ xs ih =>
    cases xs with
    | nil => simp [binaryChainRules]
    | cons s₂ xs' =>
      cases xs' with
      | nil =>
        intro r hr
        simp only [binaryChainRules, List.mem_singleton] at hr
        subst hr
        exact isExtendedCNFRule_iff.mpr
          (Or.inr (Or.inr (Or.inr ⟨posNT i pos s₁, posNT i (pos + 1) s₂, rfl⟩)))
      | cons s₃ xs'' =>
        intro r hr
        simp only [binaryChainRules, List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact isExtendedCNFRule_iff.mpr
            (Or.inr (Or.inr (Or.inr ⟨posNT i pos s₁, .suffix i (pos + 1), rfl⟩)))
        · exact ih (.suffix i (pos + 1)) (pos + 1) r hr

private theorem convertRule_isECNF {N : Type} (i : ℕ) (r : ContextFreeRule T N) :
    ∀ r' ∈ convertRule i r, IsExtendedCNFRule r' := by
  unfold convertRule
  cases h : r.output with
  | nil =>
    intro r' hr'
    simp only [List.mem_singleton] at hr'
    subst hr'
    exact isExtendedCNFRule_iff.mpr (Or.inl rfl)
  | cons s₁ xs =>
    cases xs with
    | nil =>
      intro r' hr'
      simp only [List.mem_singleton] at hr'
      subst hr'
      cases s₁ with
      | terminal a => exact isExtendedCNFRule_iff.mpr (Or.inr (Or.inl ⟨a, rfl⟩))
      | nonterminal B => exact isExtendedCNFRule_iff.mpr (Or.inr (Or.inr (Or.inl ⟨.orig B, rfl⟩)))
    | cons s₂ xs' =>
      intro r' hr'
      simp only [List.mem_append] at hr'
      rcases hr' with h1 | h2
      · exact termWrapperRules_isECNF i 0 _ r' h1
      · exact binaryChainRules_isECNF i (.orig r.input) 0 _ r' h2

/-- Every production of `toExtendedCNF g` is in extended Chomsky normal form. -/
theorem isExtendedCNF_toExtendedCNF (g : ContextFreeGrammar T) :
    IsExtendedCNF (toExtendedCNF g) := by
  rw [isExtendedCNF_iff]
  intro r' hr'
  have hr'' : r' ∈ convertedRulesList g := mem_toExtendedCNFRules_iff.mp hr'
  simp only [convertedRulesList, List.mem_flatMap] at hr''
  obtain ⟨⟨r, i⟩, _, hr'⟩ := hr''
  exact convertRule_isECNF i r r' hr'

private theorem termWrapperRules_length_le {N : Type} (i pos : ℕ) (xs : List (Symbol T N)) :
    (termWrapperRules i pos xs).length ≤ xs.length := by
  induction xs generalizing pos with
  | nil => simp [termWrapperRules]
  | cons s xs ih =>
    cases s with
    | terminal a =>
      simp only [termWrapperRules, List.length_cons]
      have := ih (pos + 1)
      omega
    | nonterminal B =>
      simp only [termWrapperRules, List.length_cons]
      have := ih (pos + 1)
      omega

private theorem binaryChainRules_length_le {N : Type} (i : ℕ) (lhs : ECNFSym N) (pos : ℕ)
    (xs : List (Symbol T N)) :
    (binaryChainRules i lhs pos xs).length ≤ xs.length := by
  induction xs generalizing lhs pos with
  | nil => simp [binaryChainRules]
  | cons s₁ xs ih =>
    cases xs with
    | nil => simp [binaryChainRules]
    | cons s₂ xs' =>
      cases xs' with
      | nil => simp [binaryChainRules]
      | cons s₃ xs'' =>
        simp only [binaryChainRules, List.length_cons]
        have := ih (.suffix i (pos + 1)) (pos + 1)
        simp only [List.length_cons] at this
        omega

private theorem convertRule_length_le {N : Type} (i : ℕ) (r : ContextFreeRule T N) :
    (convertRule i r).length ≤ 2 * r.output.length + 1 := by
  unfold convertRule
  cases h : r.output with
  | nil => simp
  | cons s₁ xs =>
    cases xs with
    | nil => simp
    | cons s₂ xs' =>
      simp only [List.length_append, List.length_cons]
      have h1 := termWrapperRules_length_le i 0 (s₁ :: s₂ :: xs')
      have h2 := binaryChainRules_length_le i (.orig r.input) 0 (s₁ :: s₂ :: xs')
      simp only [List.length_cons] at h1 h2
      omega

private theorem length_flatMap_zipIdx_le {α β : Type*} (l : List α)
    (f : α → ℕ → List β) (b : α → ℕ) (hb : ∀ a i, (f a i).length ≤ b a) :
    (l.zipIdx.flatMap fun x => f x.1 x.2).length ≤ (l.map b).sum := by
  suffices ∀ n, ((l.zipIdx n).flatMap fun x => f x.1 x.2).length ≤ (l.map b).sum from this 0
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro n
    simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.map_cons,
      List.sum_cons]
    have h1 := hb a n
    have h2 := ih (n + 1)
    omega

/-- Linear production-count bound for `toExtendedCNF` (`main.tex:381-384`):
`|(toExtendedCNF g).rules| ≤ ∑ r ∈ g.rules, (2 * |r.output| + 1)`. -/
theorem toExtendedCNF_rules_card_le (g : ContextFreeGrammar T) :
    (toExtendedCNF g).rules.card ≤ ∑ r ∈ g.rules, (2 * r.output.length + 1) := by
  have h1 : (toExtendedCNFRules g).card ≤ (convertedRulesList g).length :=
    card_toExtendedCNFRules_le g
  have h2 : (convertedRulesList g).length ≤
      ((ruleList g).map fun r => 2 * r.output.length + 1).sum :=
    length_flatMap_zipIdx_le (ruleList g) (fun r i => convertRule i r)
      (fun r => 2 * r.output.length + 1) (fun r i => convertRule_length_le i r)
  have h3 : ((ruleList g).map fun r => 2 * r.output.length + 1).sum =
      ∑ r ∈ g.rules, (2 * r.output.length + 1) := by
    change (g.rules.toList.map fun r => 2 * r.output.length + 1).sum = _
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  exact (h1.trans h2).trans (le_of_eq h3)

/-- Expansion map sending each extended-CNF symbol back to the original sentential form it
represents. Fresh nonterminals expand deterministically so their productions collapse to
zero-step identities. -/
private noncomputable def expandSymbol (g : ContextFreeGrammar T) :
    Symbol T (ECNFSym g.NT) → List (Symbol T g.NT)
  | .terminal a => [.terminal a]
  | .nonterminal (.orig A) => [.nonterminal A]
  | .nonterminal (.term i j) =>
      match (ruleList g)[i]? with
      | some r =>
          match r.output[j]? with
          | some s => [s]
          | none => []
      | none => []
  | .nonterminal (.suffix i j) =>
      match (ruleList g)[i]? with
      | some r => r.output.drop j
      | none => []

/-- Homomorphic extension of `expandSymbol` to sentential forms. -/
private noncomputable def expandList (g : ContextFreeGrammar T)
    (w : List (Symbol T (ECNFSym g.NT))) : List (Symbol T g.NT) :=
  w.flatMap (expandSymbol g)

private theorem expandList_append (g : ContextFreeGrammar T)
    (u v : List (Symbol T (ECNFSym g.NT))) :
    expandList g (u ++ v) = expandList g u ++ expandList g v :=
  List.flatMap_append

private theorem expandList_liftECNFList (g : ContextFreeGrammar T)
    (w : List (Symbol T g.NT)) :
    expandList g (liftECNFList w) = w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    cases s with
    | terminal a =>
      simp only [liftECNFList, List.map_cons, expandList, List.flatMap_cons, liftECNFSymbol,
        expandSymbol, List.singleton_append]
      exact congrArg (Symbol.terminal a :: ·) ih
    | nonterminal A =>
      simp only [liftECNFList, List.map_cons, expandList, List.flatMap_cons, liftECNFSymbol,
        expandSymbol, List.singleton_append]
      exact congrArg (Symbol.nonterminal A :: ·) ih

private theorem expandSymbol_posNT (g : ContextFreeGrammar T) {i pos : ℕ}
    {r : ContextFreeRule T g.NT} (hi : (ruleList g)[i]? = some r)
    {s : Symbol T g.NT} (hs : r.output[pos]? = some s) :
    expandSymbol g (.nonterminal (posNT i pos s)) = [s] := by
  cases s with
  | terminal a => simp [posNT, expandSymbol, hi, hs]
  | nonterminal B => simp [posNT, expandSymbol]

private theorem expand_termWrapperRules (g : ContextFreeGrammar T) {i pos : ℕ}
    {r : ContextFreeRule T g.NT} (hi : (ruleList g)[i]? = some r)
    {xs : List (Symbol T g.NT)} (hdrop : r.output.drop pos = xs) :
    ∀ r' ∈ termWrapperRules i pos xs,
      expandList g [.nonterminal r'.input] = expandList g r'.output := by
  induction xs generalizing pos with
  | nil => simp [termWrapperRules]
  | cons s xs ih =>
    have hget : r.output[pos]? = some s := by
      have h0 : (r.output.drop pos)[0]? = some s := by simp [hdrop]
      simpa using h0
    have hdrop' : r.output.drop (pos + 1) = xs := by
      have := congrArg List.tail hdrop
      simpa [List.tail_drop] using this
    cases s with
    | terminal a =>
      intro r' hr'
      simp only [termWrapperRules, List.mem_cons] at hr'
      rcases hr' with rfl | hr'
      · simp [expandList, expandSymbol, hi, hget]
      · exact ih hdrop' r' hr'
    | nonterminal B =>
      intro r' hr'
      exact ih hdrop' r' hr'

private theorem expand_binaryChainRules (g : ContextFreeGrammar T) {i pos : ℕ}
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) (hi : (ruleList g)[i]? = some r)
    (lhs : ECNFSym g.NT) (xs : List (Symbol T g.NT))
    (hdrop : r.output.drop pos = xs)
    (hlhs : (pos = 0 ∧ lhs = .orig r.input) ∨ (lhs = .suffix i pos)) :
    ∀ r' ∈ binaryChainRules i lhs pos xs,
      g.Derives (expandList g [.nonterminal r'.input]) (expandList g r'.output) := by
  induction xs generalizing lhs pos with
  | nil => simp [binaryChainRules]
  | cons s₁ xs ih =>
    have hget₁ : r.output[pos]? = some s₁ := by
      have h0 : (r.output.drop pos)[0]? = some s₁ := by simp [hdrop]
      simpa using h0
    have hdrop₁ : r.output.drop (pos + 1) = xs := by
      have := congrArg List.tail hdrop
      simpa [List.tail_drop] using this
    cases xs with
    | nil => simp [binaryChainRules]
    | cons s₂ xs' =>
      have hget₂ : r.output[pos + 1]? = some s₂ := by
        have h0 : (r.output.drop (pos + 1))[0]? = some s₂ := by simp [hdrop₁]
        simpa using h0
      cases xs' with
      | nil =>
        intro r' hr'
        simp only [binaryChainRules, List.mem_singleton] at hr'
        subst hr'
        have hrhs : expandList g [.nonterminal (posNT i pos s₁),
            .nonterminal (posNT i (pos + 1) s₂)] = [s₁, s₂] := by
          simp only [expandList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            expandSymbol_posNT g hi hget₁, expandSymbol_posNT g hi hget₂, List.singleton_append]
        rw [hrhs]
        rcases hlhs with ⟨rfl, rfl⟩ | rfl
        · simp only [List.drop_zero] at hdrop
          simp only [expandList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            expandSymbol]
          rw [← hdrop]
          exact ContextFreeGrammar.Produces.single
            ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
        · simp only [expandList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            expandSymbol, hi, hdrop]
          exact ContextFreeGrammar.Derives.refl _
      | cons s₃ xs'' =>
        intro r' hr'
        simp only [binaryChainRules, List.mem_cons] at hr'
        rcases hr' with rfl | hr'
        · have hrhs : expandList g [.nonterminal (posNT i pos s₁),
              .nonterminal (.suffix i (pos + 1))] = s₁ :: s₂ :: s₃ :: xs'' := by
            rw [expandList, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, expandSymbol_posNT g hi hget₁]
            simp only [expandSymbol, hi, hdrop₁, List.singleton_append]
          rw [hrhs]
          rcases hlhs with ⟨rfl, rfl⟩ | rfl
          · simp only [List.drop_zero] at hdrop
            simp only [expandList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              expandSymbol]
            rw [← hdrop]
            exact ContextFreeGrammar.Produces.single
              ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
          · simp only [expandList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              expandSymbol, hi, hdrop]
            exact ContextFreeGrammar.Derives.refl _
        · exact ih (.suffix i (pos + 1)) hdrop₁ (Or.inr rfl) r' hr'

private theorem expand_rule_derives (g : ContextFreeGrammar T)
    {r' : ContextFreeRule T (ECNFSym g.NT)} (hr' : r' ∈ (toExtendedCNF g).rules) :
    g.Derives (expandList g [.nonterminal r'.input]) (expandList g r'.output) := by
  have hr'' : r' ∈ convertedRulesList g := mem_toExtendedCNFRules_iff.mp hr'
  simp only [convertedRulesList, List.mem_flatMap] at hr''
  obtain ⟨⟨r, i⟩, hmem, hr'⟩ := hr''
  have hpair := List.mem_zipIdx hmem
  have hi_lt : i < (ruleList g).length := by omega
  have hget : (ruleList g)[i]? = some r := by
    rw [List.getElem?_eq_getElem hi_lt]
    congr 1
    have hidx := hpair.2.2
    simp only [Nat.sub_zero] at hidx
    exact hidx.symm
  have hrg : r ∈ g.rules := by
    have : r ∈ ruleList g := by
      have hidx := hpair.2.2
      simp only [Nat.sub_zero] at hidx
      rw [hidx]
      exact List.getElem_mem hi_lt
    simpa [ruleList] using this
  unfold convertRule at hr'
  cases h : r.output with
  | nil =>
    rw [h] at hr'
    simp only [List.mem_singleton] at hr'
    subst hr'
    simp only [expandList, List.flatMap_cons, List.flatMap_nil, List.append_nil, expandSymbol]
    have hstep := ContextFreeGrammar.Produces.single
      ⟨r, hrg, ContextFreeRule.Rewrites.input_output⟩
    simpa [h] using hstep
  | cons s₁ xs =>
    cases xs with
    | nil =>
      rw [h] at hr'
      simp only [List.mem_singleton] at hr'
      subst hr'
      have hexp : expandList g [liftECNFSymbol s₁] = [s₁] := by
        cases s₁ <;> simp [expandList, liftECNFSymbol, expandSymbol]
      rw [hexp]
      simp only [expandList, List.flatMap_cons, List.flatMap_nil, List.append_nil, expandSymbol]
      have hstep := ContextFreeGrammar.Produces.single
        ⟨r, hrg, ContextFreeRule.Rewrites.input_output⟩
      simpa [h] using hstep
    | cons s₂ xs' =>
      rw [h] at hr'
      simp only [List.mem_append] at hr'
      rcases hr' with h1 | h2
      · rw [expand_termWrapperRules g hget (by simp [h]) r' h1]
      · exact expand_binaryChainRules g hrg hget (.orig r.input) (s₁ :: s₂ :: xs')
          (by simp [h]) (Or.inl ⟨rfl, rfl⟩) r' h2

private theorem toExtendedCNF_derives_expand (g : ContextFreeGrammar T)
    {u v : List (Symbol T (ECNFSym g.NT))} (h : (toExtendedCNF g).Derives u v) :
    g.Derives (expandList g u) (expandList g v) := by
  induction h with
  | refl => exact ContextFreeGrammar.Derives.refl _
  | tail _ hp ih =>
    obtain ⟨r', hr', hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    rw [expandList_append, expandList_append] at ih ⊢
    exact ih.trans (((expand_rule_derives g hr').append_left _).append_right _)

private theorem mem_toExtendedCNF_of_convertRule (g : ContextFreeGrammar T) {i : ℕ}
    {r : ContextFreeRule T g.NT} (hi : (ruleList g)[i]? = some r)
    {r' : ContextFreeRule T (ECNFSym g.NT)} (hr' : r' ∈ convertRule i r) :
    r' ∈ (toExtendedCNF g).rules := by
  refine mem_toExtendedCNFRules_iff.mpr ?_
  simp only [convertedRulesList, List.mem_flatMap]
  refine ⟨(r, i), ?_, hr'⟩
  have hlt : i < (ruleList g).length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hi
    cases hi
  have hget : (ruleList g)[i] = r := by
    rw [List.getElem?_eq_getElem hlt] at hi
    exact Option.some.inj hi
  rw [List.mem_iff_getElem]
  refine ⟨i, by simp [hlt], ?_⟩
  simp [hget]

private theorem derives_posNT (g : ContextFreeGrammar T) {i pos : ℕ}
    {xs : List (Symbol T g.NT)}
    (hmem : ∀ r' ∈ termWrapperRules i pos xs, r' ∈ (toExtendedCNF g).rules) :
    ∀ {k : ℕ} (hk : k < xs.length),
      (toExtendedCNF g).Derives [.nonterminal (posNT i (pos + k) xs[k])]
        [liftECNFSymbol xs[k]] := by
  induction xs generalizing pos with
  | nil => intro k hk; simp at hk
  | cons s xs ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      cases s with
      | terminal a =>
        have hr' : (⟨.term i pos, [.terminal a]⟩ : ContextFreeRule T (ECNFSym g.NT)) ∈
            (toExtendedCNF g).rules :=
          hmem _ (by simp [termWrapperRules])
        exact ContextFreeGrammar.Produces.single ⟨_, hr', ContextFreeRule.Rewrites.input_output⟩
      | nonterminal B =>
        exact ContextFreeGrammar.Derives.refl _
    | succ k =>
      have hmem' : ∀ r' ∈ termWrapperRules i (pos + 1) xs, r' ∈ (toExtendedCNF g).rules := by
        intro r' hr'
        cases s with
        | terminal a => exact hmem r' (by simp [termWrapperRules, hr'])
        | nonterminal B => exact hmem r' hr'
      have hsub := ih hmem' (k := k) (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsub

private theorem derives_binaryChain (g : ContextFreeGrammar T) {i pos : ℕ}
    {lhs : ECNFSym g.NT} {xs : List (Symbol T g.NT)} (hlen : 2 ≤ xs.length)
    (hterm : ∀ r' ∈ termWrapperRules i pos xs, r' ∈ (toExtendedCNF g).rules)
    (hbin : ∀ r' ∈ binaryChainRules i lhs pos xs, r' ∈ (toExtendedCNF g).rules) :
    (toExtendedCNF g).Derives [.nonterminal lhs] (liftECNFList xs) := by
  induction xs generalizing lhs pos with
  | nil => simp at hlen
  | cons s₁ xs ih =>
    cases xs with
    | nil => simp at hlen
    | cons s₂ xs' =>
      have hterm₁ : (toExtendedCNF g).Derives [.nonterminal (posNT i pos s₁)]
          [liftECNFSymbol s₁] := by
        have h0 := derives_posNT g hterm (k := 0) (by simp)
        simpa [Nat.add_zero] using h0
      cases xs' with
      | nil =>
        have hterm₂ : (toExtendedCNF g).Derives [.nonterminal (posNT i (pos + 1) s₂)]
            [liftECNFSymbol s₂] := by
          have h1 := derives_posNT g hterm (k := 1) (by simp)
          simpa using h1
        have hrule : (⟨lhs, [.nonterminal (posNT i pos s₁),
            .nonterminal (posNT i (pos + 1) s₂)]⟩ : ContextFreeRule T (ECNFSym g.NT)) ∈
            (toExtendedCNF g).rules :=
          hbin _ (by simp [binaryChainRules])
        have hstep : (toExtendedCNF g).Derives [.nonterminal lhs]
            ([.nonterminal (posNT i pos s₁)] ++ [.nonterminal (posNT i (pos + 1) s₂)]) :=
          ContextFreeGrammar.Produces.single ⟨_, hrule, ContextFreeRule.Rewrites.input_output⟩
        exact hstep.trans (hterm₁.append hterm₂)
      | cons s₃ xs'' =>
        have hrule : (⟨lhs, [.nonterminal (posNT i pos s₁),
            .nonterminal (.suffix i (pos + 1))]⟩ : ContextFreeRule T (ECNFSym g.NT)) ∈
            (toExtendedCNF g).rules :=
          hbin _ (by simp [binaryChainRules])
        have hstep : (toExtendedCNF g).Derives [.nonterminal lhs]
            ([.nonterminal (posNT i pos s₁)] ++ [.nonterminal (.suffix i (pos + 1))]) :=
          ContextFreeGrammar.Produces.single ⟨_, hrule, ContextFreeRule.Rewrites.input_output⟩
        have hterm_tail : ∀ r' ∈ termWrapperRules i (pos + 1) (s₂ :: s₃ :: xs''),
            r' ∈ (toExtendedCNF g).rules := by
          intro r' hr'
          cases s₁ with
          | terminal a => exact hterm r' (by simp [termWrapperRules, hr'])
          | nonterminal B => exact hterm r' hr'
        have hbin_tail : ∀ r' ∈ binaryChainRules i (.suffix i (pos + 1)) (pos + 1)
            (s₂ :: s₃ :: xs''), r' ∈ (toExtendedCNF g).rules :=
          fun r' hr' => hbin r' (by simp [binaryChainRules, hr'])
        have htail := ih (by simp) hterm_tail hbin_tail
        exact hstep.trans (hterm₁.append htail)

private theorem toExtendedCNF_derives_of_rule (g : ContextFreeGrammar T)
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) :
    (toExtendedCNF g).Derives [.nonterminal (.orig r.input)] (liftECNFList r.output) := by
  have hmem : r ∈ ruleList g := by simpa [ruleList] using hr
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hmem
  have hget : (ruleList g)[i]? = some r := by
    rw [List.getElem?_eq_getElem hi_lt, hi_eq]
  cases h : r.output with
  | nil =>
    have hr' : (⟨.orig r.input, []⟩ : ContextFreeRule T (ECNFSym g.NT)) ∈
        (toExtendedCNF g).rules :=
      mem_toExtendedCNF_of_convertRule g hget (by simp [convertRule, h])
    exact ContextFreeGrammar.Produces.single ⟨_, hr', ContextFreeRule.Rewrites.input_output⟩
  | cons s₁ xs =>
    cases xs with
    | nil =>
      have hr' : (⟨.orig r.input, [liftECNFSymbol s₁]⟩ : ContextFreeRule T (ECNFSym g.NT)) ∈
          (toExtendedCNF g).rules :=
        mem_toExtendedCNF_of_convertRule g hget (by simp [convertRule, h])
      exact ContextFreeGrammar.Produces.single ⟨_, hr', ContextFreeRule.Rewrites.input_output⟩
    | cons s₂ xs' =>
      refine derives_binaryChain g (i := i) (pos := 0) (lhs := .orig r.input)
        (xs := s₁ :: s₂ :: xs') (by simp) ?_ ?_
      · intro r' hr'
        exact mem_toExtendedCNF_of_convertRule g hget (by simp [convertRule, h, hr'])
      · intro r' hr'
        exact mem_toExtendedCNF_of_convertRule g hget (by simp [convertRule, h, hr'])

/-- Derivation equivalence between `g` and `toExtendedCNF g` on original sentential forms. -/
theorem toExtendedCNF_derives_iff (g : ContextFreeGrammar T) {α β : List (Symbol T g.NT)} :
    (toExtendedCNF g).Derives (liftECNFList α) (liftECNFList β) ↔ g.Derives α β := by
  constructor
  · intro h
    have h' := toExtendedCNF_derives_expand g h
    rwa [expandList_liftECNFList, expandList_liftECNFList] at h'
  · intro h
    induction h with
    | refl => exact ContextFreeGrammar.Derives.refl _
    | tail _ hp ih =>
      obtain ⟨r, hr, hrw⟩ := hp
      obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
      rw [liftECNFList_append, liftECNFList_append, liftECNFList_singleton_nonterminal] at ih
      rw [liftECNFList_append, liftECNFList_append]
      exact ih.trans (((toExtendedCNF_derives_of_rule g hr).append_left _).append_right _)

/-- Language preservation of `toExtendedCNF` (`main.tex:381-384`):
`L(toExtendedCNF g) = L(g)`. -/
theorem toExtendedCNF_language_eq (g : ContextFreeGrammar T) :
    (toExtendedCNF g).language = g.language := by
  ext w
  simp only [ContextFreeGrammar.mem_language_iff]
  have h1 : ([Symbol.nonterminal (toExtendedCNF g).initial] : List (Symbol T (ECNFSym g.NT))) =
      liftECNFList [.nonterminal g.initial] := rfl
  have h2 : (w.map Symbol.terminal : List (Symbol T (ECNFSym g.NT))) =
      liftECNFList (w.map Symbol.terminal) := by
    rw [liftECNFList_map_terminal]
  rw [h1, h2]
  exact toExtendedCNF_derives_iff g

end LinearConversion

section AlphabetBound

variable {T : Type*}

/-- Standing assumption of Section 4 (`main.tex:384-386`): every element of `Σ = V ∪ T`
occurs in at least one production of `g` (either as the left-hand side or in the right-hand
side). -/
def AllSymbolsOccur (g : ContextFreeGrammar T) : Prop :=
  ∀ x : Symbol T g.NT, ∃ r ∈ g.rules, x = .nonterminal r.input ∨ x ∈ r.output

/-- Characterization of `AllSymbolsOccur`. -/
theorem allSymbolsOccur_iff {g : ContextFreeGrammar T} :
    AllSymbolsOccur g ↔
      ∀ x : Symbol T g.NT, ∃ r ∈ g.rules, x = .nonterminal r.input ∨ x ∈ r.output := by
  rfl

/-- Alphabet-size bound (`main.tex:384-386`, `474`): in an extended-CNF grammar where every
symbol of `Σ = V ∪ T` occurs in at least one production, `|Σ| ≤ 3 |P|`. -/
theorem card_symbol_le_three_mul_rules (g : ContextFreeGrammar T) [Fintype T] [Fintype g.NT]
    (hecnf : IsExtendedCNF g) (hocc : AllSymbolsOccur g) :
    Fintype.card (Symbol T g.NT) ≤ 3 * g.rules.card := by
  classical
  let symsOfRule : ContextFreeRule T g.NT → Finset (Symbol T g.NT) :=
    fun r => insert (.nonterminal r.input) r.output.toFinset
  have hcover : (Finset.univ : Finset (Symbol T g.NT)) ⊆ g.rules.biUnion symsOfRule := by
    intro x _
    obtain ⟨r, hr, hx⟩ := allSymbolsOccur_iff.mp hocc x
    rw [Finset.mem_biUnion]
    refine ⟨r, hr, ?_⟩
    simp only [symsOfRule, Finset.mem_insert, List.mem_toFinset]
    exact hx
  have hcard_rule : ∀ r ∈ g.rules, (symsOfRule r).card ≤ 3 := by
    intro r hr
    have hlen := (isExtendedCNF_iff.mp hecnf r hr).output_length_le_two
    have h1 : (symsOfRule r).card ≤ r.output.toFinset.card + 1 := Finset.card_insert_le _ _
    have h2 : r.output.toFinset.card ≤ r.output.length := List.toFinset_card_le _
    omega
  calc Fintype.card (Symbol T g.NT)
      = (Finset.univ : Finset (Symbol T g.NT)).card := rfl
    _ ≤ (g.rules.biUnion symsOfRule).card := Finset.card_le_card hcover
    _ ≤ ∑ r ∈ g.rules, (symsOfRule r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ g.rules, 3 := Finset.sum_le_sum hcard_rule
    _ = 3 * g.rules.card := by simp [Nat.mul_comm]

end AlphabetBound

end Papers.arxiv_2410_19386
