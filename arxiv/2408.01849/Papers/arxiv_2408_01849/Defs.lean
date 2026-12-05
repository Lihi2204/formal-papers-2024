module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Breandan Considine, "A Tree Sampler for
   Bounded Context-Free Languages", arXiv:2408.01849, https://arxiv.org/abs/2408.01849. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Languages.ChomskyNormalForm
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.List.Nodup

/-!
# Core Definitions for Bounded Context-Free Language Tree Sampling

This module formalizes the core definitions from Breandan Considine, *A Tree Sampler for Bounded
Context-Free Languages* (`arXiv:2408.01849`, `main.tex`), built directly on Mathlib's
`ContextFreeGrammar` and CSLib Frontier's `Cslib.ChomskyNormalFormGrammar`.

## Main definitions

* `Papers.arxiv_2408_01849.Completes`, `completionSet`, `bcfl`: porous strings `Fin n → Option T`
  over `Σ ∪ {_}`, the completion relation `⊑`, the completion set `H(σ)`, and the bounded
  context-free language `H(σ) ∩ L(G)` (`main.tex:573-575`).
* `Papers.arxiv_2408_01849.ForestSym`, `BTree`, `BTree.yield`, `IsParseTree`: concrete binary
  parse trees for grammars in Chomsky normal form (`main.tex:587,706-715`).
* `Papers.arxiv_2408_01849.ParseForest`, `ParseForest.treeCount`, `ParseForest.allTrees`,
  `ParseForest.IsDisjointForest`: the packed parse-forest algebraic datatype `𝕋₂` and its recursive
  tree count `|T|` (`main.tex:581,695-699`).
* `Papers.arxiv_2408_01849.RecForest`, `listFixpointEquiv`, `recForestEquiv`: explicit fixpoint
  equivalences for the type recurrences `L(p) = 1 + p L(p)` and `P = Σ + V L(V² P²)`
  (`main.tex:642`).
* `Papers.arxiv_2408_01849.ForestMap`, `forestAdd`, `forestMul`, `forestInit`: the root-indexed
  dictionary `𝕋₃` and parse-forest algebra `(⊕, ⊗, Λ)` (`main.tex:581-604`).
* `Papers.arxiv_2408_01849.dyckCFG`, `dyckCNF`: the Dyck grammar and its Chomsky normal form
  from the introduction (`main.tex:538-544`).

## Main results

* `Papers.arxiv_2408_01849.exists_isParseTree_iff_derives`: a nonempty word is derived from a
  nonterminal `A` in `G.toCFG` iff there exists a valid CNF parse tree rooted at `A` with that
  yield.
* `Papers.arxiv_2408_01849.ParseForest.allTrees_length`: the number of decoded trees of any
  `T : ParseForest α` equals `T.treeCount`.
* `Papers.arxiv_2408_01849.dyckCNF_language_eq_dyckCFG`: the CNF Dyck grammar `dyckCNF` generates
  the exact same language as `dyckCFG`.
-/

public section

namespace Papers.arxiv_2408_01849

open Cslib

/-! ### List set-union with duplicate elimination -/

/-- Deduplicated union of two lists, appending each new element of `ys` not already present so
`unionNodup xs xs = xs` holds identically and computes cleanly in the kernel. -/
@[expose] def unionNodup {α : Type*} [DecidableEq α] (xs : List α) : List α → List α
  | [] => xs
  | y :: rest => unionNodup (if y ∈ xs then xs else xs ++ [y]) rest

/-- Membership in `unionNodup xs ys` is equivalent to membership in `xs` or `ys`. -/
@[simp] theorem mem_unionNodup {α : Type*} [DecidableEq α] {xs ys : List α} {a : α} :
    a ∈ unionNodup xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  induction ys generalizing xs with
  | nil => simp [unionNodup]
  | cons y rest ih =>
    rw [unionNodup, ih]
    by_cases hy : y ∈ xs
    · simp only [hy, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hy
        · exact Or.inr h
    · simp only [hy, ↓reduceIte, List.mem_append, List.mem_cons]
      tauto

/-- `unionNodup` preserves `Nodup`. -/
theorem nodup_unionNodup {α : Type*} [DecidableEq α] {xs ys : List α} (hxs : xs.Nodup) :
    (unionNodup xs ys).Nodup := by
  induction ys generalizing xs with
  | nil => exact hxs
  | cons y rest ih =>
    rw [unionNodup]
    split_ifs with hy
    · exact ih hxs
    · refine ih (List.nodup_append.mpr ⟨hxs, List.nodup_singleton y, ?_⟩)
      intro a ha b hb hab
      subst hab
      simp only [List.mem_singleton] at hb
      subst hb
      exact hy ha

/-- `unionNodup` with the empty list on the right is the identity. -/
@[simp] theorem unionNodup_nil_right {α : Type*} [DecidableEq α] (xs : List α) :
    unionNodup xs [] = xs := rfl

/-- `unionNodup` absorbs any list all of whose elements already lie in `xs`. -/
theorem unionNodup_eq_left_of_subset {α : Type*} [DecidableEq α] {xs ys : List α}
    (h : ∀ y ∈ ys, y ∈ xs) : unionNodup xs ys = xs := by
  induction ys with
  | nil => rfl
  | cons y rest ih =>
    rw [unionNodup, ite_eq_left (h y List.mem_cons_self)]
    exact ih (fun z hz ↦ h z (List.mem_cons_of_mem _ hz))

/-- `unionNodup` is strictly idempotent on lists (even at the list level, not only up to
permutation). -/
@[simp] theorem unionNodup_self {α : Type*} [DecidableEq α] (xs : List α) :
    unionNodup xs xs = xs :=
  unionNodup_eq_left_of_subset (fun _ h ↦ h)

/-! ### Definition (Completion) and Bounded Context-Free Languages (`main.tex:573-575`) -/

/-- The completion relation `σ' ⊑ σ` between a complete string `σ' : Fin n → T` and a porous
string `σ : Fin n → Option T` (where `none` represents a hole `_` and `some a` represents a fixed
terminal `a`) (`main.tex:574`). -/
def Completes {T : Type*} {n : ℕ} (σ' : Fin n → T) (σ : Fin n → Option T) : Prop :=
  ∀ i : Fin n, ∀ a : T, σ i = some a → σ' i = a

/-- Characterization of `Completes` coordinatewise. -/
theorem completes_iff {T : Type*} {n : ℕ} {σ' : Fin n → T} {σ : Fin n → Option T} :
    Completes σ' σ ↔ ∀ i : Fin n, ∀ a : T, σ i = some a → σ' i = a :=
  Iff.rfl

/-- Every string completes the all-holes template `fun _ ↦ none`. -/
@[simp] theorem completes_allHoles {T : Type*} {n : ℕ} (σ' : Fin n → T) :
    Completes σ' (fun _ ↦ none) := by
  intro _ _ h
  cases h

/-- Completing a hole-free string `some ∘ τ` forces equality with `τ`. -/
theorem completes_some_iff {T : Type*} {n : ℕ} {σ' τ : Fin n → T} :
    Completes σ' (fun i ↦ some (τ i)) ↔ σ' = τ := by
  constructor
  · intro h
    funext i
    exact h i (τ i) rfl
  · rintro rfl i a ha
    exact Option.some.inj ha

/-- The completion set `H(σ) = { σ' ∈ Σⁿ | σ' ⊑ σ }` of a porous string `σ` (`main.tex:574`). -/
def completionSet {T : Type*} {n : ℕ} (σ : Fin n → Option T) : Set (Fin n → T) :=
  {σ' | Completes σ' σ}

/-- Membership in `completionSet σ`. -/
@[simp] theorem mem_completionSet {T : Type*} {n : ℕ} {σ' : Fin n → T} {σ : Fin n → Option T} :
    σ' ∈ completionSet σ ↔ Completes σ' σ :=
  Iff.rfl

/-- The completion set of the all-holes template is all of `Fin n → T`. -/
@[simp] theorem completionSet_allHoles {T : Type*} (n : ℕ) :
    completionSet (T := T) (fun _ : Fin n ↦ none) = Set.univ := by
  ext σ'
  simp

/-- A list `w : List T` completes a slice of a porous string `σ : Fin n → Option T` on `[i, j)`. -/
def CompletesSlice {T : Type*} {n : ℕ} (w : List T) (σ : Fin n → Option T) (i j : ℕ) : Prop :=
  w.length = j - i ∧
    ∀ (k : ℕ) (hk : k < w.length) (hik : i + k < n) (a : T),
      σ ⟨i + k, hik⟩ = some a → w[k]'hk = a

/-- Characterization of `CompletesSlice`. -/
theorem completesSlice_iff {T : Type*} {n : ℕ} {w : List T} {σ : Fin n → Option T} {i j : ℕ} :
    CompletesSlice w σ i j ↔
      w.length = j - i ∧
        ∀ (k : ℕ) (hk : k < w.length) (hik : i + k < n) (a : T),
          σ ⟨i + k, hik⟩ = some a → w[k]'hk = a :=
  Iff.rfl

/-- Any word completing slice `[i, j)` has length `j - i`. -/
theorem CompletesSlice.length_eq {T : Type*} {n : ℕ} {w : List T} {σ : Fin n → Option T}
    {i j : ℕ} (h : CompletesSlice w σ i j) : w.length = j - i :=
  h.1

/-- List-level completion of a full porous string `σ : Fin n → Option T` agrees with
`CompletesSlice w σ 0 n`. -/
theorem completesSlice_zero_iff {T : Type*} {n : ℕ} {w : List T} {σ : Fin n → Option T} :
    CompletesSlice w σ 0 n ↔ ∃ σ' ∈ completionSet σ, List.ofFn σ' = w := by
  constructor
  · rintro ⟨hlen, hcomp⟩
    have hlen' : w.length = n := by simpa using hlen
    refine ⟨fun i ↦ w[i.val]'(by omega), ?_, ?_⟩
    · intro i a ha
      exact hcomp i.val (by omega) (by simp) a (by simpa using ha)
    · apply List.ext_getElem
      · simp [hlen']
      · intro k hk₁ hk₂
        simp
  · rintro ⟨σ', hσ', rfl⟩
    refine ⟨by simp, ?_⟩
    intro k hk hik a ha
    simp only [List.getElem_ofFn]
    exact hσ' ⟨k, by simpa using hik⟩ a (by simpa using ha)

/-- Splitting a concatenated word `u ++ v` completing slice `[i, j)` at `k = i + u.length`. -/
theorem completesSlice_append_iff {T : Type*} {n : ℕ} {u v : List T} {σ : Fin n → Option T}
    {i j : ℕ} (hij : i ≤ j) :
    CompletesSlice (u ++ v) σ i j ↔
      ∃ k, i ≤ k ∧ k ≤ j ∧ CompletesSlice u σ i k ∧ CompletesSlice v σ k j := by
  constructor
  · rintro ⟨hlen, hcomp⟩
    refine ⟨i + u.length, Nat.le_add_right _ _, by rw [List.length_append] at hlen; omega, ?_, ?_⟩
    · refine ⟨by omega, ?_⟩
      intro m hm him a ha
      have h1 := hcomp m (by rw [List.length_append]; omega) him a ha
      rwa [List.getElem_append_left hm] at h1
    · refine ⟨by rw [List.length_append] at hlen; omega, ?_⟩
      intro m hm him a ha
      have h1 := hcomp (u.length + m) (by rw [List.length_append]; omega)
        (by omega) a (by convert ha using 2; ext; simp [Nat.add_assoc])
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
      exact h1
  · rintro ⟨k, hik, hkj, ⟨huLen, huComp⟩, ⟨hvLen, hvComp⟩⟩
    refine ⟨by rw [List.length_append]; omega, ?_⟩
    intro m hm him a ha
    by_cases hmu : m < u.length
    · rw [List.getElem_append_left hmu]
      exact huComp m hmu him a ha
    · rw [List.getElem_append_right (Nat.le_of_not_lt hmu)]
      have hm' : m - u.length < v.length := by rw [List.length_append] at hm; omega
      have hkm : k + (m - u.length) = i + m := by omega
      exact hvComp (m - u.length) hm' (by omega) a (by convert ha using 2; ext; exact hkm)

/-- A single-letter word `[a]` completes slice `[i, i + 1)` iff `σ i` is either `none` or
`some a`. -/
theorem completesSlice_singleton_iff {T : Type*} {n : ℕ} {a : T} {σ : Fin n → Option T}
    {i : ℕ} (hi : i < n) :
    CompletesSlice [a] σ i (i + 1) ↔ (∀ b, σ ⟨i, hi⟩ = some b → a = b) := by
  constructor
  · rintro ⟨-, hcomp⟩ b hb
    exact hcomp 0 (by simp) (by simpa using hi) b (by simpa using hb)
  · intro h
    refine ⟨by simp, ?_⟩
    intro k hk hik b hb
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    exact h b (by simpa using hb)

/-- The bounded context-free language `H(σ) ∩ L(G)` associated with a CNF grammar `G` and a
porous string `σ : Fin n → Option T` (`main.tex:574-575`). -/
def bcfl {T : Type*} (G : ChomskyNormalFormGrammar T) {n : ℕ}
    (σ : Fin n → Option T) : Language T :=
  {w | w ∈ G.toCFG.language ∧ ∃ σ' ∈ completionSet σ, List.ofFn σ' = w}

/-- Membership in `bcfl G σ`. -/
theorem mem_bcfl_iff {T : Type*} {G : ChomskyNormalFormGrammar T} {n : ℕ}
    {σ : Fin n → Option T} {w : List T} :
    w ∈ bcfl G σ ↔ w ∈ G.toCFG.language ∧ CompletesSlice w σ 0 n := by
  change (w ∈ G.toCFG.language ∧ ∃ σ' ∈ completionSet σ, List.ofFn σ' = w) ↔ _
  rw [completesSlice_zero_iff]

/-- For the all-holes template `fun _ : Fin n ↦ none`, `bcfl G σ` coincides with
`L(G) ∩ Σⁿ` (`main.tex:746`). -/
theorem bcfl_allHoles_eq {T : Type*} (G : ChomskyNormalFormGrammar T) (n : ℕ) :
    bcfl G (fun _ : Fin n ↦ none) = {w | w ∈ G.toCFG.language ∧ w.length = n} := by
  ext w
  rw [mem_bcfl_iff]
  constructor
  · rintro ⟨hw, hlen, -⟩
    exact ⟨hw, by simpa using hlen⟩
  · rintro ⟨hw, hlen⟩
    refine ⟨hw, by simpa using hlen, ?_⟩
    intro _ _ _ _ h
    cases h

/-! ### Concrete Binary Parse Trees `BTree` and CNF Parse Trees (`main.tex:587,706-715`) -/

/-- Symbols appearing at nodes of `𝕋₂` and `BTree`: nonterminals `V`, terminals `Σ`, and the
auxiliary empty marker `ε` used on pre-terminal productions `w → s` (`main.tex:581,587`). -/
inductive ForestSym (T N : Type*) where
  /-- A grammar nonterminal `v ∈ V`. -/
  | nonterminal (v : N)
  /-- A grammar terminal `a ∈ Σ`. -/
  | terminal (a : T)
  /-- The dummy right-leaf symbol `ε` pairing a terminal child `⟨𝕋₂(s), 𝕋₂(ε)⟩`. -/
  | eps
deriving Repr

/-- Computable kernel-exposed decidable equality on `ForestSym`. -/
@[expose] def ForestSym.decEq {T N : Type*} [DecidableEq T] [DecidableEq N] :
    (x y : ForestSym T N) → Decidable (x = y)
  | .nonterminal u, .nonterminal v =>
      if h : u = v then isTrue (by subst h; rfl) else isFalse (fun e ↦ h (by cases e; rfl))
  | .terminal a, .terminal b =>
      if h : a = b then isTrue (by subst h; rfl) else isFalse (fun e ↦ h (by cases e; rfl))
  | .eps, .eps => isTrue rfl
  | .nonterminal _, .terminal _ => isFalse (by simp)
  | .nonterminal _, .eps => isFalse (by simp)
  | .terminal _, .nonterminal _ => isFalse (by simp)
  | .terminal _, .eps => isFalse (by simp)
  | .eps, .nonterminal _ => isFalse (by simp)
  | .eps, .terminal _ => isFalse (by simp)

instance ForestSym.instDecidableEq {T N : Type*} [DecidableEq T] [DecidableEq N] :
    DecidableEq (ForestSym T N) :=
  ForestSym.decEq

/-- A full binary tree with node labels in `α`, corresponding to `BTree` in `main.tex:706-715`. -/
inductive BTree (α : Type*) where
  /-- A leaf node `BTree(root)`. -/
  | leaf (root : α)
  /-- A binary internal node `BTree(root, left, right)`. -/
  | branch (root : α) (left right : BTree α)
deriving Repr

/-- Computable kernel-exposed decidable equality on `BTree`. -/
@[expose] def BTree.decEq {α : Type*} [DecidableEq α] : (t₁ t₂ : BTree α) → Decidable (t₁ = t₂)
  | .leaf r₁, .leaf r₂ =>
      if h : r₁ = r₂ then isTrue (by subst h; rfl) else isFalse (fun e ↦ h (by cases e; rfl))
  | .branch r₁ l₁ t₁, .branch r₂ l₂ t₂ =>
      if hr : r₁ = r₂ then
        match BTree.decEq l₁ l₂, BTree.decEq t₁ t₂ with
        | isTrue hl, isTrue ht => isTrue (by subst hr hl ht; rfl)
        | isFalse hl, _ => isFalse (fun e ↦ hl (by cases e; rfl))
        | _, isFalse ht => isFalse (fun e ↦ ht (by cases e; rfl))
      else isFalse (fun e ↦ hr (by cases e; rfl))
  | .leaf _, .branch _ _ _ => isFalse (by simp)
  | .branch _ _ _, .leaf _ => isFalse (by simp)

instance BTree.instDecidableEq {α : Type*} [DecidableEq α] : DecidableEq (BTree α) :=
  BTree.decEq

namespace BTree

/-- The root label of a `BTree`. -/
@[expose] def root {α : Type*} : BTree α → α
  | leaf r => r
  | branch r _ _ => r

/-- The terminal yield (frontier) of a `BTree` over `ForestSym T N`. -/
@[expose] def yield {T N : Type*} : BTree (ForestSym T N) → List T
  | leaf (.terminal a) => [a]
  | leaf (.nonterminal _) => []
  | leaf .eps => []
  | branch _ l r => l.yield ++ r.yield

/-- The yield of a terminal leaf is the singleton word `[a]`. -/
@[simp] theorem yield_leaf_terminal {T N : Type*} (a : T) :
    (BTree.leaf (ForestSym.terminal (N := N) a)).yield = [a] := rfl

/-- The yield of the auxiliary `ε` leaf is empty. -/
@[simp] theorem yield_leaf_eps {T N : Type*} :
    (BTree.leaf (ForestSym.eps (T := T) (N := N))).yield = [] := rfl

/-- The yield of a branch is the concatenation of its children's yields. -/
@[simp] theorem yield_branch {T N : Type*} (r : ForestSym T N)
    (l t : BTree (ForestSym T N)) : (BTree.branch r l t).yield = l.yield ++ t.yield := rfl

end BTree

/-- Valid CNF parse trees for a grammar `G : ChomskyNormalFormGrammar T` rooted at nonterminal `A`.
Pre-terminal rules `A → a` produce `branch (nonterminal A) (leaf (terminal a)) (leaf eps)`, matching
`main.tex:587,706-715`, while binary rules `A → B C` produce `branch (nonterminal A) t₁ t₂`. -/
inductive IsParseTree {T : Type*} (G : ChomskyNormalFormGrammar T) :
    G.NT → BTree (ForestSym T G.NT) → Prop where
  /-- A pre-terminal production `A → a`. -/
  | leaf {A : G.NT} {a : T} (h : .leaf A a ∈ G.rules) :
      IsParseTree G A (.branch (.nonterminal A) (.leaf (.terminal a)) (.leaf .eps))
  /-- A binary nonterminal production `A → B C`. -/
  | node {A B C : G.NT} {t₁ t₂ : BTree (ForestSym T G.NT)}
      (h : .node A B C ∈ G.rules)
      (h₁ : IsParseTree G B t₁) (h₂ : IsParseTree G C t₂) :
      IsParseTree G A (.branch (.nonterminal A) t₁ t₂)

/-- Every valid CNF parse tree rooted at `A` has root label `ForestSym.nonterminal A`. -/
theorem IsParseTree.root_eq {T : Type*} {G : ChomskyNormalFormGrammar T} {A : G.NT}
    {t : BTree (ForestSym T G.NT)} (ht : IsParseTree G A t) :
    t.root = .nonterminal A := by
  cases ht <;> rfl

/-- Every valid CNF parse tree has a nonempty terminal yield. -/
theorem IsParseTree.yield_ne_nil {T : Type*} {G : ChomskyNormalFormGrammar T} {A : G.NT}
    {t : BTree (ForestSym T G.NT)} (ht : IsParseTree G A t) :
    t.yield ≠ [] := by
  induction ht with
  | leaf _ => simp
  | node _ _ _ ih₁ _ =>
    simp [ih₁]

/-- Every valid CNF parse tree is a `branch` (never a bare `leaf`). -/
theorem IsParseTree.is_branch {T : Type*} {G : ChomskyNormalFormGrammar T} {A : G.NT}
    {t : BTree (ForestSym T G.NT)} (ht : IsParseTree G A t) :
    ∃ l r, t = .branch (.nonterminal A) l r := by
  cases ht with
  | leaf _ => exact ⟨_, _, rfl⟩
  | node _ _ _ => exact ⟨_, _, rfl⟩

/-- A valid CNF parse tree rooted at `A` witnesses a derivation of its yield in `G.toCFG`. -/
theorem IsParseTree.derives_yield {T : Type*} {G : ChomskyNormalFormGrammar T} {A : G.NT}
    {t : BTree (ForestSym T G.NT)} (ht : IsParseTree G A t) :
    G.toCFG.Derives [.nonterminal A] (t.yield.map .terminal) := by
  induction ht with
  | @leaf A a hr =>
    rw [BTree.yield_branch, BTree.yield_leaf_terminal, BTree.yield_leaf_eps, List.append_nil]
    exact (G.derives_iff_of_ne_nil (by simp)).mpr (Or.inl ⟨a, rfl, hr⟩)
  | @node A B C t₁ t₂ hr h₁ h₂ ih₁ ih₂ =>
    rw [BTree.yield_branch]
    refine (G.derives_iff_of_ne_nil (by simp [h₁.yield_ne_nil])).mpr ?_
    exact Or.inr ⟨B, C, t₁.yield, t₂.yield, hr, h₁.yield_ne_nil, h₂.yield_ne_nil, rfl, ih₁, ih₂⟩

/-- Every nonempty word derived from `A` in `G.toCFG` admits a valid CNF parse tree rooted at `A`
with that yield. -/
theorem exists_isParseTree_of_derives {T : Type*} {G : ChomskyNormalFormGrammar T}
    {w : List T} (hw : w ≠ []) :
    ∀ {A : G.NT}, G.toCFG.Derives [.nonterminal A] (w.map .terminal) →
      ∃ t, IsParseTree G A t ∧ t.yield = w := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    intro A hd
    rcases (G.derives_iff_of_ne_nil hw).mp hd with
      ⟨a, rfl, hr⟩ | ⟨B, C, u, v, hr, hu, hv, rfl, hB, hC⟩
    · exact ⟨_, .leaf hr, by simp⟩
    · have huPos : 0 < u.length := List.length_pos_of_ne_nil hu
      have hvPos : 0 < v.length := List.length_pos_of_ne_nil hv
      have huLt : u.length < m := by rw [← hlen, List.length_append]; omega
      have hvLt : v.length < m := by rw [← hlen, List.length_append]; omega
      obtain ⟨t₁, ht₁, hy₁⟩ := ih u.length huLt hu rfl hB
      obtain ⟨t₂, ht₂, hy₂⟩ := ih v.length hvLt hv rfl hC
      exact ⟨.branch (.nonterminal A) t₁ t₂, .node hr ht₁ ht₂, by simp [hy₁, hy₂]⟩

/-- Equivalence between `G.toCFG.Derives` on nonempty words and existence of a valid CNF parse
tree. -/
theorem exists_isParseTree_iff_derives {T : Type*} {G : ChomskyNormalFormGrammar T}
    {A : G.NT} {w : List T} :
    (∃ t, IsParseTree G A t ∧ t.yield = w) ↔
      w ≠ [] ∧ G.toCFG.Derives [.nonterminal A] (w.map .terminal) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ht.yield_ne_nil, ht.derives_yield⟩
  · rintro ⟨hw, hd⟩
    exact exists_isParseTree_of_derives hw hd

/-! ### Packed Parse-Forest Algebraic Datatype `𝕋₂` (`main.tex:581,695-699`) -/

/-- The algebraic datatype `𝕋₂ = (V ∪ Σ) × (ℕ ⇀ 𝕋₂ × 𝕋₂)` compactly representing candidate parse
forests sharing a root label (`main.tex:581`). Children are stored as an ordered list of pairs of
sub-forests so both set-union aggregation and modular indexing `children[t]` are well-defined. -/
inductive ParseForest (α : Type*) where
  /-- A packed parse forest with root label `root` and child-pair alternatives `children`. -/
  | mk (root : α) (children : List (ParseForest α × ParseForest α))
deriving Repr

namespace ParseForest

/-- The root label `π₁(T) = root(T)` of a packed parse forest (`main.tex:581`). -/
@[expose] def root {α : Type*} : ParseForest α → α
  | mk r _ => r

/-- Root projection of `ParseForest.mk`. -/
@[simp] theorem root_mk {α : Type*} (r : α) (cs : List (ParseForest α × ParseForest α)) :
    (mk r cs).root = r := by
  rfl

/-- The list of conjoined child pairs `π₂(T) = children(T)` (`main.tex:581`). -/
@[expose] def children {α : Type*} : ParseForest α → List (ParseForest α × ParseForest α)
  | mk _ cs => cs

/-- Children projection of `ParseForest.mk`. -/
@[simp] theorem children_mk {α : Type*} (r : α) (cs : List (ParseForest α × ParseForest α)) :
    (mk r cs).children = cs := by
  rfl

/-- A leaf parse forest `𝕋₂(r)` with empty children list (`main.tex:587`). -/
@[expose] def leaf {α : Type*} (r : α) : ParseForest α :=
  mk r []

/-- Predicate testing whether a `ParseForest` is a leaf (has no child pairs). -/
@[expose] def isLeaf {α : Type*} (t : ParseForest α) : Bool :=
  t.children.isEmpty

mutual
  /-- Decidable equality on `ParseForest α` when `[DecidableEq α]`. -/
  @[expose] def decEq {α : Type*} [DecidableEq α] : (t₁ t₂ : ParseForest α) → Decidable (t₁ = t₂)
    | mk r₁ cs₁, mk r₂ cs₂ =>
        if hr : r₁ = r₂ then
          match decEqList cs₁ cs₂ with
          | isTrue hcs => isTrue (by subst hr hcs; rfl)
          | isFalse hcs => isFalse (fun h ↦ hcs (by cases h; rfl))
        else
          isFalse (fun h ↦ hr (by cases h; rfl))

  /-- Decidable equality on lists of child pairs. -/
  @[expose] def decEqList {α : Type*} [DecidableEq α] :
      (l₁ l₂ : List (ParseForest α × ParseForest α)) → Decidable (l₁ = l₂)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by simp)
    | _ :: _, [] => isFalse (by simp)
    | (a₁, b₁) :: tl₁, (a₂, b₂) :: tl₂ =>
        match decEq a₁ a₂, decEq b₁ b₂, decEqList tl₁ tl₂ with
        | isTrue ha, isTrue hb, isTrue htl => isTrue (by subst ha hb htl; rfl)
        | isFalse ha, _, _ => isFalse (fun h ↦ ha (by injection h with h1 _; injection h1))
        | _, isFalse hb, _ => isFalse (fun h ↦ hb (by injection h with h1 _; injection h1))
        | _, _, isFalse htl => isFalse (fun h ↦ htl (by injection h))
end

instance instDecidableEq {α : Type*} [DecidableEq α] : DecidableEq (ParseForest α) :=
  decEq

mutual
  /-- The total tree count `|T : 𝕋₂|` defined recursively as `1` for leaves and
  `∑_{⟨T₁, T₂⟩ ∈ children(T)} |T₁| · |T₂|` for internal nodes (`main.tex:695-699`). -/
  @[expose] def treeCount {α : Type*} : ParseForest α → ℕ
    | mk _ [] => 1
    | mk _ cs => treeCountList cs

  /-- Sum of `|l| · |r|` across a list of child pairs. -/
  @[expose] def treeCountList {α : Type*} : List (ParseForest α × ParseForest α) → ℕ
    | [] => 0
    | (l, r) :: rest => l.treeCount * r.treeCount + treeCountList rest
end

/-- The tree count of a leaf is `1`. -/
@[simp] theorem treeCount_leaf {α : Type*} (r : α) : (leaf r).treeCount = 1 := rfl

/-- The tree count of `mk r []` is `1`. -/
@[simp] theorem treeCount_mk_nil {α : Type*} (r : α) : (mk r []).treeCount = 1 := rfl

/-- `treeCountList` equals `(cs.map fun p ↦ p.1.treeCount * p.2.treeCount).sum`. -/
theorem treeCountList_eq_sum_map {α : Type*} (cs : List (ParseForest α × ParseForest α)) :
    treeCountList cs = (cs.map fun p ↦ p.1.treeCount * p.2.treeCount).sum := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨l, r⟩
    simp [treeCountList, ih]

/-- For any non-leaf `ParseForest`, `treeCount` equals the sum of products of child counts. -/
theorem treeCount_eq_sum_map {α : Type*} {r : α}
    {cs : List (ParseForest α × ParseForest α)} (hcs : cs ≠ []) :
    (mk r cs).treeCount = (cs.map fun p ↦ p.1.treeCount * p.2.treeCount).sum := by
  cases cs with
  | nil => exact absurd rfl hcs
  | cons p rest =>
    exact treeCountList_eq_sum_map (p :: rest)

/-- Every `ParseForest` has strictly positive `treeCount` (by induction, since every leaf has
count `1` and any non-leaf has at least one child pair). -/
theorem treeCount_pos {α : Type*} (t : ParseForest α) : 0 < t.treeCount := by
  match t with
  | mk _ [] => exact Nat.zero_lt_one
  | mk _ ((l, r) :: rest) =>
    have hl : 0 < l.treeCount := treeCount_pos l
    have hr : 0 < r.treeCount := treeCount_pos r
    have hmul : 0 < l.treeCount * r.treeCount := Nat.mul_pos hl hr
    change 0 < l.treeCount * r.treeCount + treeCountList rest
    omega

mutual
  /-- The ordered list of all concrete `BTree`s represented by a packed `ParseForest`. -/
  @[expose] def allTrees {α : Type*} : ParseForest α → List (BTree α)
    | mk r [] => [.leaf r]
    | mk r cs => allTreesList r cs

  /-- Concrete trees generated by a list of child pairs under root `r`. -/
  @[expose] def allTreesList {α : Type*} (r : α) :
      List (ParseForest α × ParseForest α) → List (BTree α)
    | [] => []
    | (l, t) :: rest =>
        (l.allTrees.flatMap fun b₁ ↦ t.allTrees.map fun b₂ ↦ .branch r b₁ b₂) ++
          allTreesList r rest
end

/-- The trees of a leaf `mk r []` consist solely of `BTree.leaf r`. -/
@[simp] theorem allTrees_leaf {α : Type*} (r : α) : (leaf r).allTrees = [.leaf r] := rfl

/-- The trees of `mk r []` consist solely of `BTree.leaf r`. -/
@[simp] theorem allTrees_mk_nil {α : Type*} (r : α) : (mk r []).allTrees = [.leaf r] := rfl

/-- `allTreesList` equals the `flatMap` over child pairs. -/
theorem allTreesList_eq_flatMap {α : Type*} (r : α)
    (cs : List (ParseForest α × ParseForest α)) :
    allTreesList r cs =
      cs.flatMap fun p ↦ p.1.allTrees.flatMap fun b₁ ↦ p.2.allTrees.map fun b₂ ↦
        .branch r b₁ b₂ := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨l, t⟩
    simp [allTreesList, ih]

/-- For a non-leaf forest, `allTrees` expands as the `flatMap` over its child pairs. -/
theorem allTrees_eq_flatMap {α : Type*} {r : α}
    {cs : List (ParseForest α × ParseForest α)} (hcs : cs ≠ []) :
    (mk r cs).allTrees =
      cs.flatMap fun p ↦ p.1.allTrees.flatMap fun b₁ ↦ p.2.allTrees.map fun b₂ ↦
        .branch r b₁ b₂ := by
  cases cs with
  | nil => exact absurd rfl hcs
  | cons p rest => exact allTreesList_eq_flatMap r (p :: rest)

/-- Membership characterization for `allTrees` of a non-leaf forest. -/
theorem mem_allTrees_mk_of_ne_nil {α : Type*} {r : α}
    {cs : List (ParseForest α × ParseForest α)} (hcs : cs ≠ []) {b : BTree α} :
    b ∈ (mk r cs).allTrees ↔
      ∃ p ∈ cs, ∃ b₁ ∈ p.1.allTrees, ∃ b₂ ∈ p.2.allTrees, b = .branch r b₁ b₂ := by
  rw [allTrees_eq_flatMap hcs]
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨p, hp, b₁, hb₁, b₂, hb₂, rfl⟩
    exact ⟨p, hp, b₁, hb₁, b₂, hb₂, rfl⟩
  · rintro ⟨p, hp, b₁, hb₁, b₂, hb₂, rfl⟩
    exact ⟨p, hp, b₁, hb₁, b₂, hb₂, rfl⟩

mutual
  /-- The length of `t.allTrees` equals `t.treeCount` (`main.tex:692-700`). -/
  theorem allTrees_length {α : Type*} : (t : ParseForest α) → t.allTrees.length = t.treeCount
    | mk _ [] => rfl
    | mk r (p :: rest) => allTreesList_length r (p :: rest)

  /-- Helper proving `(allTreesList r cs).length = treeCountList cs`. -/
  theorem allTreesList_length {α : Type*} (r : α) :
      (cs : List (ParseForest α × ParseForest α)) →
        (allTreesList r cs).length = treeCountList cs
    | [] => rfl
    | (l, t') :: rest => by
      simp only [allTreesList, treeCountList, List.length_append,
        allTreesList_length r rest]
      congr 1
      rw [List.length_flatMap]
      have hmap : (l.allTrees.map fun b₁ ↦
          (t'.allTrees.map fun b₂ ↦ BTree.branch r b₁ b₂).length) =
          List.replicate l.allTrees.length t'.allTrees.length := by
        apply List.ext_getElem
        · simp
        · intro i hi₁ hi₂
          simp
      rw [hmap, List.sum_replicate, smul_eq_mul, allTrees_length l, allTrees_length t']
end

/-- A `ParseForest` is *disjoint* (unambiguously packed) if its `allTrees` list contains no
duplicate concrete trees. -/
def IsDisjointForest {α : Type*} (t : ParseForest α) : Prop :=
  t.allTrees.Nodup

/-- Characterization of `IsDisjointForest`. -/
theorem isDisjointForest_iff {α : Type*} {t : ParseForest α} :
    t.IsDisjointForest ↔ t.allTrees.Nodup :=
  Iff.rfl

/-- A disjoint forest has duplicate-free `allTrees`. -/
theorem IsDisjointForest.nodup {α : Type*} {t : ParseForest α} (ht : t.IsDisjointForest) :
    t.allTrees.Nodup :=
  ht

/-- Every leaf forest is disjoint. -/
theorem isDisjointForest_leaf {α : Type*} (r : α) : (leaf r).IsDisjointForest := by
  simp [IsDisjointForest]

/-- A non-leaf forest `mk r cs` is disjoint whenever every child sub-forest is disjoint and
distinct indices in `cs` generate disjoint pairs of subtrees. -/
theorem isDisjointForest_mk {α : Type*} {r : α} {cs : List (ParseForest α × ParseForest α)}
    (hsub : ∀ p ∈ cs, p.1.IsDisjointForest ∧ p.2.IsDisjointForest)
    (hpair : ∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
      ∀ b₁ b₂, b₁ ∈ (cs[i]'hi).1.allTrees → b₂ ∈ (cs[i]'hi).2.allTrees →
        b₁ ∈ (cs[j]'hj).1.allTrees → b₂ ∈ (cs[j]'hj).2.allTrees → False) :
    (mk r cs).IsDisjointForest := by
  cases cs with
  | nil => exact isDisjointForest_leaf r
  | cons p rest =>
    rw [IsDisjointForest, allTrees_eq_flatMap (List.cons_ne_nil _ _)]
    have haux : ∀ (l : List (ParseForest α × ParseForest α)),
        (∀ q ∈ l, q.1.allTrees.Nodup ∧ q.2.allTrees.Nodup) →
        (∀ i j (hi : i < l.length) (hj : j < l.length), i ≠ j →
          ∀ b₁ b₂, b₁ ∈ (l[i]'hi).1.allTrees → b₂ ∈ (l[i]'hi).2.allTrees →
            b₁ ∈ (l[j]'hj).1.allTrees → b₂ ∈ (l[j]'hj).2.allTrees → False) →
        (l.flatMap fun q ↦ q.1.allTrees.flatMap fun b₁ ↦
          q.2.allTrees.map fun b₂ ↦ BTree.branch r b₁ b₂).Nodup := by
      intro l hlSub hlPair
      induction l with
      | nil => simp
      | cons q qs ih =>
        rw [List.flatMap_cons, List.nodup_append]
        have hq := hlSub q List.mem_cons_self
        refine ⟨?_, ih (fun q' hq' ↦ hlSub q' (List.mem_cons_of_mem _ hq')) ?_, ?_⟩
        · rw [List.nodup_flatMap]
          refine ⟨?_, ?_⟩
          · intro b₁ _
            exact hq.2.map (fun _ _ h ↦ by cases h; rfl)
          · refine hq.1.imp_of_mem ?_
            intro b₁ b₁' _ _ hne x hx₁ hx₂
            simp only [List.mem_map] at hx₁ hx₂
            rcases hx₁ with ⟨b₂, _, rfl⟩
            rcases hx₂ with ⟨b₂', _, hEq⟩
            cases hEq
            exact hne rfl
        · intro i j hi hj hij b₁ b₂ hb₁ hb₂ hb₁' hb₂'
          exact hlPair (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
            (by omega) b₁ b₂ hb₁ hb₂ hb₁' hb₂'
        · intro x hx₁ y hy₁ hxy
          subst hxy
          simp only [List.mem_flatMap, List.mem_map] at hx₁ hy₁
          rcases hx₁ with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
          rcases hy₁ with ⟨q', hq', b₁', hb₁', b₂', hb₂', hEq⟩
          cases hEq
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq'
          exact hlPair 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj)
            (Nat.zero_ne_add_one j) b₁ b₂ hb₁ hb₂ hb₁' hb₂'
    exact haux (p :: rest) hsub hpair

/-- For a disjoint forest `t`, the finite set `t.allTrees.toFinset` has cardinality
`t.treeCount`. -/
theorem IsDisjointForest.card_toFinset {α : Type*} [DecidableEq α] {t : ParseForest α}
    (ht : t.IsDisjointForest) : t.allTrees.toFinset.card = t.treeCount := by
  rw [List.toFinset_card_of_nodup ht, allTrees_length]

end ParseForest

/-! ### Type-Fixpoint Recurrences (`main.tex:642`) -/

/-- Equivalence witnessing the list recurrence `L(p) = 1 + p L(p)` (`main.tex:642`). -/
def listFixpointEquiv (p : Type*) : List p ≃ Unit ⊕ (p × List p) where
  toFun
    | [] => Sum.inl ()
    | x :: xs => Sum.inr (x, xs)
  invFun
    | Sum.inl () => []
    | Sum.inr (x, xs) => x :: xs
  left_inv
    | [] => rfl
    | _ :: _ => rfl
  right_inv
    | Sum.inl () => rfl
    | Sum.inr (_, _) => rfl

/-- Explicit fixpoint datatype corresponding to `P = Σ + V L(V² P²)` (`main.tex:642`): either a
terminal in `T`, or a nonterminal in `N` together with a list of nonterminal pairs and their two
child sub-forests. -/
inductive RecForest (T N : Type*) where
  /-- A terminal leaf `t ∈ Σ`. -/
  | terminal (a : T)
  /-- A nonterminal `v ∈ V` with a list of pairs `((x, z), (l, r)) ∈ V² × P²`. -/
  | nonterminal (v : N) (branches : List ((N × N) × (RecForest T N × RecForest T N)))

/-- Equivalence witnessing the parse-forest type recurrence
`P ≃ Σ ⊕ (V × List ((V × V) × (P × P)))` (`main.tex:642`). -/
def recForestEquiv (T N : Type*) :
    RecForest T N ≃ T ⊕ (N × List ((N × N) × (RecForest T N × RecForest T N))) where
  toFun
    | .terminal a => Sum.inl a
    | .nonterminal v bs => Sum.inr (v, bs)
  invFun
    | Sum.inl a => .terminal a
    | Sum.inr (v, bs) => .nonterminal v bs
  left_inv
    | .terminal _ => rfl
    | .nonterminal _ _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr (_, _) => rfl

/-! ### Root-Indexed Parse-Forest Dictionary `𝕋₃` and Algebra `(⊕, ⊗, Λ)` (`main.tex:581-604`) -/

/-- The dictionary type `𝕋₃ = V ⇀ 𝕋₂` mapping nonterminals to their packed parse forests
(`main.tex:581`). -/
abbrev ForestMap (T N : Type*) := N → Option (ParseForest (ForestSym T N))

/-- The empty `𝕋₃` dictionary (`0` of the parse-forest algebra). -/
@[expose] def emptyForestMap {T N : Type*} : ForestMap T N :=
  fun _ ↦ none

/-- Every lookup in `emptyForestMap` returns `none`. -/
@[simp] theorem emptyForestMap_lookup {T N : Type*} (k : N) :
    (emptyForestMap : ForestMap T N) k = none := by
  rfl

/-- A singleton `𝕋₃` dictionary assigning root `w` the child-pair list `cs`. -/
@[expose] def forestSingleton {T N : Type*} [DecidableEq N] (w : N)
    (cs : List (ParseForest (ForestSym T N) × ParseForest (ForestSym T N))) : ForestMap T N :=
  fun k ↦ if k = w then some (.mk (.nonterminal w) cs) else none

/-- Lookup in `forestSingleton` at its own key returns `some`. -/
@[simp] theorem forestSingleton_self {T N : Type*} [DecidableEq N] (w : N)
    (cs : List (ParseForest (ForestSym T N) × ParseForest (ForestSym T N))) :
    forestSingleton w cs w = some (.mk (.nonterminal w) cs) := by
  simp [forestSingleton]

/-- Lookup in `forestSingleton` at a distinct key returns `none`. -/
@[simp] theorem forestSingleton_of_ne {T N : Type*} [DecidableEq N] {w k : N} (h : k ≠ w)
    (cs : List (ParseForest (ForestSym T N) × ParseForest (ForestSym T N))) :
    forestSingleton w cs k = none := by
  simp [forestSingleton, h]

/-- Presence characterization for `forestSingleton`. -/
theorem forestSingleton_isSome_iff {T N : Type*} [DecidableEq N] (w k : N)
    (cs : List (ParseForest (ForestSym T N) × ParseForest (ForestSym T N))) :
    (forestSingleton w cs k).isSome ↔ k = w := by
  by_cases h : k = w
  · subst h; simp
  · simp [h]

/-- Exact `some` characterization for `forestSingleton`. -/
theorem forestSingleton_eq_some_iff {T N : Type*} [DecidableEq N] {w k : N}
    {cs : List (ParseForest (ForestSym T N) × ParseForest (ForestSym T N))}
    {t : ParseForest (ForestSym T N)} :
    forestSingleton w cs k = some t ↔ k = w ∧ t = .mk (.nonterminal w) cs := by
  by_cases h : k = w
  · subst h; simp [eq_comm]
  · simp [h]

/-- Addition `X ⊕ Z` on `𝕋₃` dictionaries, merging child lists by deduplicated union for each key
present in `X` or `Z` (`main.tex:596`). -/
@[expose] def forestAdd {T N : Type*} [DecidableEq T] [DecidableEq N]
    (X Z : ForestMap T N) : ForestMap T N :=
  fun k ↦ match X k, Z k with
    | none, z => z
    | some t₁, none => some t₁
    | some t₁, some t₂ => some (.mk (.nonterminal k) (unionNodup t₁.children t₂.children))

/-- Lookup presence characterization for `forestAdd`. -/
theorem forestAdd_isSome_iff {T N : Type*} [DecidableEq T] [DecidableEq N]
    (X Z : ForestMap T N) (k : N) :
    (forestAdd X Z k).isSome ↔ (X k).isSome ∨ (Z k).isSome := by
  simp only [forestAdd]
  cases X k <;> cases Z k <;> simp

/-- Child-pair membership characterization for `forestAdd`. -/
theorem mem_children_forestAdd_iff {T N : Type*} [DecidableEq T] [DecidableEq N]
    {X Z : ForestMap T N} {k : N} {t : ParseForest (ForestSym T N)}
    (ht : forestAdd X Z k = some t)
    {p : ParseForest (ForestSym T N) × ParseForest (ForestSym T N)} :
    p ∈ t.children ↔
      (∃ tx, X k = some tx ∧ p ∈ tx.children) ∨
      (∃ tz, Z k = some tz ∧ p ∈ tz.children) := by
  simp only [forestAdd] at ht
  cases hX : X k with
  | none =>
    rw [hX] at ht
    simp [ht]
  | some tx =>
    cases hZ : Z k with
    | none =>
      rw [hX, hZ] at ht
      cases ht
      simp
    | some tz =>
      rw [hX, hZ] at ht
      cases ht
      simp [mem_unionNodup]

/-- `emptyForestMap` is a left identity for `forestAdd`. -/
@[simp] theorem forestAdd_empty_left {T N : Type*} [DecidableEq T] [DecidableEq N]
    (Z : ForestMap T N) : forestAdd emptyForestMap Z = Z := by
  funext k
  simp [forestAdd]

/-- `emptyForestMap` is a right identity for `forestAdd`. -/
@[simp] theorem forestAdd_empty_right {T N : Type*} [DecidableEq T] [DecidableEq N]
    (X : ForestMap T N) : forestAdd X emptyForestMap = X := by
  funext k
  cases h : X k <;> simp [forestAdd, h]

/-- Predicate expressing that every entry `X k = some t` in a `ForestMap` is well-rooted
(`t.root = .nonterminal k`), non-leaf (`t.children ≠ []`), and has `t.children.Nodup`. -/
def ForestMapWellFormed {T N : Type*} (X : ForestMap T N) : Prop :=
  ∀ k t, X k = some t → t.root = .nonterminal k ∧ t.children ≠ [] ∧ t.children.Nodup

/-- Characterization of `ForestMapWellFormed`. -/
theorem forestMapWellFormed_iff {T N : Type*} {X : ForestMap T N} :
    ForestMapWellFormed X ↔
      ∀ k t, X k = some t → t.root = .nonterminal k ∧ t.children ≠ [] ∧ t.children.Nodup :=
  Iff.rfl

/-- Extract the root, non-emptiness, and `Nodup` invariants from a well-formed `ForestMap`. -/
theorem ForestMapWellFormed.spec {T N : Type*} {X : ForestMap T N} (hX : ForestMapWellFormed X)
    {k : N} {t : ParseForest (ForestSym T N)} (ht : X k = some t) :
    t.root = .nonterminal k ∧ t.children ≠ [] ∧ t.children.Nodup :=
  hX k t ht

/-- `emptyForestMap` is well-formed. -/
theorem forestMapWellFormed_empty {T N : Type*} :
    ForestMapWellFormed (emptyForestMap (T := T) (N := N)) := by
  intro _ _ h
  cases h

/-- A singleton `ForestMap` with nonempty duplicate-free children is well-formed. -/
theorem forestSingleton_wellFormed {T N : Type*} [DecidableEq N] (w : N)
    {cs : List (ParseForest (ForestSym T N) × ParseForest (ForestSym T N))}
    (hne : cs ≠ []) (hnd : cs.Nodup) :
    ForestMapWellFormed (forestSingleton w cs) := by
  rw [forestMapWellFormed_iff]
  intro k t ht
  rcases forestSingleton_eq_some_iff.mp ht with ⟨rfl, rfl⟩
  exact ⟨rfl, hne, hnd⟩

/-- `forestAdd` preserves `ForestMapWellFormed`. -/
theorem ForestMapWellFormed.add {T N : Type*} [DecidableEq T] [DecidableEq N]
    {X Z : ForestMap T N} (hX : ForestMapWellFormed X) (hZ : ForestMapWellFormed Z) :
    ForestMapWellFormed (forestAdd X Z) := by
  intro k t ht
  simp only [forestAdd] at ht
  cases hXk : X k with
  | none =>
    rw [hXk] at ht
    exact hZ k t ht
  | some t₁ =>
    cases hZk : Z k with
    | none =>
      rw [hXk, hZk] at ht
      cases ht
      exact hX k t hXk
    | some t₂ =>
      rw [hXk, hZk] at ht
      cases ht
      obtain ⟨_, hne₁, hnd₁⟩ := hX k t₁ hXk
      refine ⟨rfl, ?_, nodup_unionNodup hnd₁⟩
      intro hnil
      change unionNodup t₁.children t₂.children = [] at hnil
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil t₁.children hne₁
      have hmem : p ∈ unionNodup t₁.children t₂.children := mem_unionNodup.mpr (Or.inl hp)
      rw [hnil] at hmem
      cases hmem

/-- `forestAdd` is strictly idempotent on well-formed `ForestMap`s. -/
theorem ForestMapWellFormed.add_self {T N : Type*} [DecidableEq T] [DecidableEq N]
    {X : ForestMap T N} (hX : ForestMapWellFormed X) :
    forestAdd X X = X := by
  funext k
  cases hXk : X k with
  | none => simp [forestAdd, hXk]
  | some t =>
    obtain ⟨hroot, -, -⟩ := hX k t hXk
    cases t with
    | mk r cs =>
      simp only [ParseForest.root] at hroot
      subst hroot
      simp [forestAdd, hXk, ParseForest.children]

/-- Multiplication `X ⊗ Z` on `𝕋₃` dictionaries for a CNF grammar `G`, combining every binary
production `(w → x z) ∈ P` with `x ∈ dom(X)` and `z ∈ dom(Z)` (`main.tex:602`). -/
@[expose] def forestMul {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT]
    (X Z : ForestMap T G.NT) : ForestMap T G.NT :=
  G.rules.foldl (fun acc r ↦
    match r with
    | .leaf _ _ => acc
    | .node w x z =>
        match X x, Z z with
        | some tx, some tz => forestAdd acc (forestSingleton w [(tx, tz)])
        | _, _ => acc) emptyForestMap

/-- Superdiagonal initializer `Λ(a)` for a concrete terminal `a ∈ Σ` (`main.tex:587`). -/
@[expose] def forestInitTerminal {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT]
    (a : T) : ForestMap T G.NT :=
  G.rules.foldl (fun acc r ↦
    match r with
    | .leaf w a' =>
        if a' = a then
          forestAdd acc (forestSingleton w [(.leaf (.terminal a), .leaf .eps)])
        else acc
    | .node _ _ _ => acc) emptyForestMap

/-- Superdiagonal initializer `Λ(_)` for a hole `_` (`main.tex:586`), aggregating all pre-terminal
productions `(w → a) ∈ P` across all terminals `a ∈ Σ`. -/
@[expose] def forestInitHole {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] : ForestMap T G.NT :=
  G.rules.foldl (fun acc r ↦
    match r with
    | .leaf w a =>
        forestAdd acc (forestSingleton w [(.leaf (.terminal a), .leaf .eps)])
    | .node _ _ _ => acc) emptyForestMap

/-- Superdiagonal initializer `Λ : (Σ ∪ {_}) → 𝕋₃` (`main.tex:585-588`). -/
@[expose] def forestInit {T : Type*} [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] : Option T → ForestMap T G.NT
  | some a => forestInitTerminal G a
  | none => forestInitHole G

/-! ### Dyck Grammar and Chomsky Normal Form Example (`main.tex:538-544`) -/

/-- Terminal alphabet `{ (, ) }` for the Dyck language example (`main.tex:538-544`). -/
inductive DyckTerminal where
  /-- Left parenthesis `(`. -/
  | lparen
  /-- Right parenthesis `)`. -/
  | rparen
deriving Repr

/-- Computable kernel-exposed decidable equality on `DyckTerminal`. -/
@[expose] def DyckTerminal.decEq : (a b : DyckTerminal) → Decidable (a = b)
  | .lparen, .lparen => isTrue rfl
  | .rparen, .rparen => isTrue rfl
  | .lparen, .rparen => isFalse (by simp)
  | .rparen, .lparen => isFalse (by simp)

instance DyckTerminal.instDecidableEq : DecidableEq DyckTerminal :=
  DyckTerminal.decEq

/-- Nonterminal type `{ S }` for the original Dyck CFG (`main.tex:538`). -/
inductive DyckCFGNT where
  /-- Start symbol `S`. -/
  | S
deriving DecidableEq, Repr

/-- Nonterminal type `{ S, L, R, Q }` for the CNF Dyck grammar (`main.tex:542`). -/
inductive DyckCNFNT where
  /-- Start symbol `S`. -/
  | S
  /-- Pre-terminal `L → (`. -/
  | L
  /-- Pre-terminal `R → )`. -/
  | R
  /-- Helper nonterminal `Q → L S`. -/
  | Q
deriving Repr

/-- Computable kernel-exposed decidable equality on `DyckCNFNT`. -/
@[expose] def DyckCNFNT.decEq : (a b : DyckCNFNT) → Decidable (a = b)
  | .S, .S => isTrue rfl
  | .L, .L => isTrue rfl
  | .R, .R => isTrue rfl
  | .Q, .Q => isTrue rfl
  | .S, .L => isFalse (by simp)
  | .S, .R => isFalse (by simp)
  | .S, .Q => isFalse (by simp)
  | .L, .S => isFalse (by simp)
  | .L, .R => isFalse (by simp)
  | .L, .Q => isFalse (by simp)
  | .R, .S => isFalse (by simp)
  | .R, .L => isFalse (by simp)
  | .R, .Q => isFalse (by simp)
  | .Q, .S => isFalse (by simp)
  | .Q, .L => isFalse (by simp)
  | .Q, .R => isFalse (by simp)

instance DyckCNFNT.instDecidableEq : DecidableEq DyckCNFNT :=
  DyckCNFNT.decEq

/-- Original Dyck context-free grammar `P = { S → S S | ( S ) | () }` (`main.tex:538`). -/
abbrev dyckCFG : ContextFreeGrammar DyckTerminal where
  NT := DyckCFGNT
  initial := .S
  rules :=
    { ⟨.S, [.nonterminal .S, .nonterminal .S]⟩,
      ⟨.S, [.terminal .lparen, .nonterminal .S, .terminal .rparen]⟩,
      ⟨.S, [.terminal .lparen, .terminal .rparen]⟩ }

/-- Membership of the base production `S → ()` in `dyckCFG.rules`. -/
theorem dyckCFG_mem_rules_pair :
    ⟨.S, [.terminal .lparen, .terminal .rparen]⟩ ∈ dyckCFG.rules := by
  simp [dyckCFG]

/-- Membership of the wrapping production `S → ( S )` in `dyckCFG.rules`. -/
theorem dyckCFG_mem_rules_wrap :
    ⟨.S, [.terminal .lparen, .nonterminal .S, .terminal .rparen]⟩ ∈ dyckCFG.rules := by
  simp [dyckCFG]

/-- Dyck grammar in Chomsky normal form
`P' = { S → Q R | S S | L R, L → (, R → ), Q → L S }` (`main.tex:542`). -/
abbrev dyckCNF : ChomskyNormalFormGrammar DyckTerminal where
  NT := DyckCNFNT
  initial := .S
  rules :=
    [ .node .S .Q .R,
      .node .S .S .S,
      .node .S .L .R,
      .leaf .L .lparen,
      .leaf .R .rparen,
      .node .Q .L .S ]
  nilRule := false
  initial_notMem_output := by intro h; cases h

private theorem dyckCFG_derives_ne_nil {w : List DyckTerminal}
    (h : dyckCFG.Derives [.nonterminal DyckCFGNT.S] (w.map .terminal)) :
    w ≠ [] := by
  intro hw
  subst hw
  rw [List.map_nil, ContextFreeGrammar.derives_nonterminal_iff] at h
  rcases h with h | ⟨r, hr, -, hd⟩
  · cases h
  · have haux : ∀ u : List (Symbol DyckTerminal DyckCFGNT), u ≠ [] →
        ¬ dyckCFG.Derives u [] := by
      intro u hu hder
      induction hder using Relation.ReflTransGen.head_induction_on with
      | refl => exact hu rfl
      | head hp _ ih =>
        obtain ⟨r', hr', hrw⟩ := hp
        obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
        apply ih
        simp only [dyckCFG, Finset.mem_insert, Finset.mem_singleton] at hr'
        rcases hr' with rfl | rfl | rfl <;> simp
    simp only [dyckCFG, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> exact haux _ (by simp) hd

private theorem dyckCFG_mem_language_iff_rec {w : List DyckTerminal} :
    w ∈ dyckCFG.language ↔
      w = [.lparen, .rparen] ∨
      (∃ u, u ∈ dyckCFG.language ∧ w = [.lparen] ++ u ++ [.rparen]) ∨
      (∃ u v, u ∈ dyckCFG.language ∧ v ∈ dyckCFG.language ∧ w = u ++ v) := by
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro h
    rw [ContextFreeGrammar.derives_nonterminal_iff] at h
    rcases h with h | ⟨r, hr, -, hd⟩
    · obtain ⟨a, -, ha⟩ := List.map_eq_singleton_iff.mp h
      cases ha
    · simp only [dyckCFG, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · -- S → S S
        obtain ⟨x, y, hx, hy, hxy⟩ :=
          (show dyckCFG.Derives ([.nonterminal DyckCFGNT.S] ++ [.nonterminal DyckCFGNT.S]) _
            from hd).append_split
        obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
        exact Or.inr (Or.inr ⟨u, v, hx, hy, rfl⟩)
      · -- S → ( S )
        have hd' : dyckCFG.Derives
            ([.terminal DyckTerminal.lparen] ++
              ([.nonterminal DyckCFGNT.S] ++ [.terminal DyckTerminal.rparen]))
            (w.map .terminal) := hd
        obtain ⟨x, yz, hx, hyz, h1⟩ := hd'.append_split
        obtain ⟨y, z, hy, hz, h2⟩ := hyz.append_split
        have hx' : x = [.terminal DyckTerminal.lparen] :=
          (ContextFreeGrammar.derives_map_terminal_iff (w := [DyckTerminal.lparen])).mp hx
        have hz' : z = [.terminal DyckTerminal.rparen] :=
          (ContextFreeGrammar.derives_map_terminal_iff (w := [DyckTerminal.rparen])).mp hz
        subst hx' hz' h2
        obtain ⟨u₁, u₂₃, hwu, hu₁, hu₂₃⟩ := List.map_eq_append_iff.mp h1
        obtain ⟨u₂, u₃, hwu2, hu₂, hu₃⟩ := List.map_eq_append_iff.mp hu₂₃
        have hu₁' : u₁ = [.lparen] :=
          List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hu₁
        have hu₃' : u₃ = [.rparen] :=
          List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hu₃
        subst hu₁' hu₃' hwu2 hwu
        exact Or.inr (Or.inl ⟨u₂, by rwa [ContextFreeGrammar.mem_language_iff, hu₂], by simp⟩)
      · -- S → ()
        have hw' :=
          (ContextFreeGrammar.derives_map_terminal_iff
            (w := [DyckTerminal.lparen, DyckTerminal.rparen])).mp hd
        have hwEq : w = [.lparen, .rparen] :=
          List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) hw'
        exact Or.inl hwEq
  · rintro (rfl | ⟨u, hu, rfl⟩ | ⟨u, v, hu, hv, rfl⟩)
    · exact ContextFreeGrammar.Produces.single
        ((ContextFreeGrammar.produces_nonterminal_iff (g := dyckCFG)).mpr
          ⟨⟨DyckCFGNT.S, [.terminal .lparen, .terminal .rparen]⟩,
            by simp [dyckCFG], rfl, rfl⟩)
    · refine (ContextFreeGrammar.Produces.single
        ((ContextFreeGrammar.produces_nonterminal_iff (g := dyckCFG)).mpr
          ⟨⟨DyckCFGNT.S, [.terminal .lparen, .nonterminal DyckCFGNT.S, .terminal .rparen]⟩,
            by simp [dyckCFG], rfl, rfl⟩)).trans ?_
      have h1 : dyckCFG.Derives
          ([.terminal .lparen] ++ ([.nonterminal DyckCFGNT.S] ++ [.terminal .rparen]))
          ([.terminal .lparen] ++ (u.map .terminal ++ [.terminal .rparen])) :=
        ContextFreeGrammar.Derives.append (.refl _)
          (ContextFreeGrammar.Derives.append hu (.refl _))
      simpa [List.map_append, List.append_assoc] using h1
    · refine (ContextFreeGrammar.Produces.single
        ((ContextFreeGrammar.produces_nonterminal_iff (g := dyckCFG)).mpr
          ⟨⟨DyckCFGNT.S, [.nonterminal DyckCFGNT.S, .nonterminal DyckCFGNT.S]⟩,
            by simp [dyckCFG], rfl, rfl⟩)).trans ?_
      have h1 : dyckCFG.Derives
          ([.nonterminal DyckCFGNT.S] ++ [.nonterminal DyckCFGNT.S])
          (u.map .terminal ++ v.map .terminal) :=
        ContextFreeGrammar.Derives.append hu hv
      simpa [List.map_append] using h1

private theorem dyckCNF_derives_L_iff {w : List DyckTerminal} :
    dyckCNF.toCFG.Derives [.nonterminal DyckCNFNT.L] (w.map .terminal) ↔
      w = [.lparen] := by
  by_cases hw : w = []
  · subst hw
    rw [List.map_nil, dyckCNF.derives_nil_iff]
    simp
  · rw [dyckCNF.derives_iff_of_ne_nil hw]
    simp

private theorem dyckCNF_derives_R_iff {w : List DyckTerminal} :
    dyckCNF.toCFG.Derives [.nonterminal DyckCNFNT.R] (w.map .terminal) ↔
      w = [.rparen] := by
  by_cases hw : w = []
  · subst hw
    rw [List.map_nil, dyckCNF.derives_nil_iff]
    simp
  · rw [dyckCNF.derives_iff_of_ne_nil hw]
    simp

private theorem dyckCNF_derives_Q_iff {w : List DyckTerminal} :
    dyckCNF.toCFG.Derives [.nonterminal DyckCNFNT.Q] (w.map .terminal) ↔
      ∃ u, u ∈ dyckCNF.toCFG.language ∧ w = [.lparen] ++ u := by
  by_cases hw : w = []
  · subst hw
    rw [List.map_nil, dyckCNF.derives_nil_iff]
    simp
  · rw [dyckCNF.derives_iff_of_ne_nil hw]
    constructor
    · rintro (⟨a, -, hr⟩ | ⟨B, C, u, v, hr, -, -, rfl, hB, hC⟩)
      · simp at hr
      · have hBC : B = .L ∧ C = .S := by simpa using hr
        rcases hBC with ⟨rfl, rfl⟩
        have hu : u = [.lparen] := dyckCNF_derives_L_iff.mp hB
        subst hu
        exact ⟨v, hC, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have huNe : u ≠ [] := by
        intro hnil
        subst hnil
        have := dyckCNF.mem_language_nil_iff.mp hu
        simp at this
      exact Or.inr ⟨.L, .S, [.lparen], u,
        by simp only [List.mem_cons, true_or, or_true], by simp, huNe, rfl,
        dyckCNF_derives_L_iff.mpr rfl, hu⟩

/-- The Chomsky normal form Dyck grammar `dyckCNF` generates the exact same language as the
original Dyck grammar `dyckCFG` (`main.tex:538-544`). -/
theorem dyckCNF_language_eq_dyckCFG : dyckCNF.toCFG.language = dyckCFG.language := by
  ext w
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    constructor
    · intro hw
      have hwNe : w ≠ [] := by
        intro hnil; subst hnil
        have := dyckCNF.mem_language_nil_iff.mp hw
        simp at this
      rw [ContextFreeGrammar.mem_language_iff, dyckCNF.toCFG_initial,
        dyckCNF.derives_iff_of_ne_nil hwNe] at hw
      rcases hw with ⟨a, -, hr⟩ | ⟨B, C, u, v, hr, hu, hv, rfl, hB, hC⟩
      · simp at hr
      · have hBC : (B = .Q ∧ C = .R) ∨ (B = .S ∧ C = .S) ∨ (B = .L ∧ C = .R) := by
          simpa using hr
        have huPos : 0 < u.length := List.length_pos_of_ne_nil hu
        have hvPos : 0 < v.length := List.length_pos_of_ne_nil hv
        rcases hBC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨u', hu', rfl⟩ := dyckCNF_derives_Q_iff.mp hB
          have hv' : v = [.rparen] := dyckCNF_derives_R_iff.mp hC
          subst hv'
          have hu'Lt : u'.length < m := by rw [← hlen]; simp; omega
          exact dyckCFG_mem_language_iff_rec.mpr
            (Or.inr (Or.inl ⟨u', (ih u'.length hu'Lt u' rfl).mp hu', rfl⟩))
        · have huLt : u.length < m := by rw [← hlen, List.length_append]; omega
          have hvLt : v.length < m := by rw [← hlen, List.length_append]; omega
          exact dyckCFG_mem_language_iff_rec.mpr
            (Or.inr (Or.inr ⟨u, v, (ih u.length huLt u rfl).mp hB,
              (ih v.length hvLt v rfl).mp hC, rfl⟩))
        · have hu' : u = [.lparen] := dyckCNF_derives_L_iff.mp hB
          have hv' : v = [.rparen] := dyckCNF_derives_R_iff.mp hC
          subst hu' hv'
          exact dyckCFG_mem_language_iff_rec.mpr (Or.inl rfl)
    · intro hw
      rcases dyckCFG_mem_language_iff_rec.mp hw with rfl | ⟨u, hu, rfl⟩ | ⟨u, v, hu, hv, rfl⟩
      · rw [ContextFreeGrammar.mem_language_iff, dyckCNF.toCFG_initial,
          dyckCNF.derives_iff_of_ne_nil (by simp)]
        refine Or.inr ⟨.L, .R, [.lparen], [.rparen],
          by simp only [List.mem_cons, true_or, or_true], by simp, by simp, rfl,
          dyckCNF_derives_L_iff.mpr rfl, dyckCNF_derives_R_iff.mpr rfl⟩
      · have huLt : u.length < m := by rw [← hlen]; simp; omega
        have huCNF : u ∈ dyckCNF.toCFG.language := (ih u.length huLt u rfl).mpr hu
        rw [ContextFreeGrammar.mem_language_iff, dyckCNF.toCFG_initial,
          dyckCNF.derives_iff_of_ne_nil (by simp)]
        refine Or.inr ⟨.Q, .R, [.lparen] ++ u, [.rparen],
          by simp only [List.mem_cons, true_or], by simp, by simp,
          rfl, dyckCNF_derives_Q_iff.mpr ⟨u, huCNF, rfl⟩, dyckCNF_derives_R_iff.mpr rfl⟩
      · have huNe : u ≠ [] := dyckCFG_derives_ne_nil hu
        have hvNe : v ≠ [] := dyckCFG_derives_ne_nil hv
        have huPos : 0 < u.length := List.length_pos_of_ne_nil huNe
        have hvPos : 0 < v.length := List.length_pos_of_ne_nil hvNe
        have huLt : u.length < m := by rw [← hlen, List.length_append]; omega
        have hvLt : v.length < m := by rw [← hlen, List.length_append]; omega
        rw [ContextFreeGrammar.mem_language_iff, dyckCNF.toCFG_initial,
          dyckCNF.derives_iff_of_ne_nil (by simp [huNe])]
        exact Or.inr ⟨.S, .S, u, v,
          by simp only [List.mem_cons, true_or, or_true], huNe, hvNe, rfl,
          (ih u.length huLt u rfl).mpr hu, (ih v.length hvLt v rfl).mpr hv⟩

end Papers.arxiv_2408_01849
