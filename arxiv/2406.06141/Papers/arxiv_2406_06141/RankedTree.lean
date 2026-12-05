module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Maneth, Martin Vu, "Attributed
   Tree Transducers for Partial Functions", arXiv:2406.06141, https://arxiv.org/abs/2406.06141.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic

/-!
# Ranked Alphabets, Ranked Trees, Leaf-Extended Trees, and Binary Relations

This module provides the foundational definitions from Section 2 of
Sebastian Maneth and Martin Vu, *Attributed Tree Transducers for Partial Functions*
(`arXiv:2406.06141`):

## Main definitions

* `RankedAlphabet`: finite ranked alphabet $\Sigma$ with symbol arities `rank : Sym → ℕ`.
* `RankedTree Γ`: trees $T_\Gamma$ over a ranked alphabet $\Gamma$.
* `LeafTree Γ Λ`: trees $T_\Gamma[\Lambda]$ over $\Gamma$ with nullary leaf labels from $\Lambda$.
* `RankedTree.nodeSet`, `RankedTree.size`, `RankedTree.labelAt`, `RankedTree.subtreeAt`,
  `RankedTree.replaceAt`: node addresses $V(t)$ (1-based strings over $\mathbb{N}$), size $|V(t)|$,
  node labels $t[v]$, subtrees $t/v$, and subtree replacement $t[v \leftarrow t']$.
* `LeafTree.nodeSet`, `LeafTree.leafAt`, `LeafTree.replaceAt`, `LeafTree.leaves`,
  `LeafTree.bind`, `LeafTree.mapLeaf`: leaf-tree positions, leaf lookup, replacement, and
  simultaneous leaf substitution.
* `IsFunctionalRel`, `relDom`, `relRange`, `IsUniformizer`, `relComp`: partial functionality,
  domain, range, uniformizers, and relational composition for relations $R \subseteq A \times B$.

## Main results

* Structural `DecidableEq` instances for `RankedTree` and `LeafTree`.
* Characterization lemmas for `nodeSet`, `labelAt`, `subtreeAt`, `replaceAt`, and `LeafTree`
  substitution and disjoint-position commutation.
* Algebraic properties of `relComp`, `IsFunctionalRel`, and `IsUniformizer`.
-/

public section

namespace Papers.arxiv_2406_06141

universe u v w

/-- A finite ranked alphabet: a finite set of symbols together with a rank (arity)
assigned to each symbol. -/
structure RankedAlphabet : Type (u + 1) where
  /-- The underlying type of symbols. -/
  Sym : Type u
  /-- The rank (arity) of each symbol. -/
  rank : Sym → ℕ
  /-- Finiteness of the alphabet. -/
  [fintypeSym : Fintype Sym]
  /-- Decidable equality on symbols. -/
  [decidableEqSym : DecidableEq Sym]

instance RankedAlphabet.instFintypeSym (Γ : RankedAlphabet.{u}) : Fintype Γ.Sym :=
  Γ.fintypeSym

instance RankedAlphabet.instDecidableEqSym (Γ : RankedAlphabet.{u}) : DecidableEq Γ.Sym :=
  Γ.decidableEqSym

/-- Trees $T_\Gamma$ over a ranked alphabet $\Gamma$. -/
inductive RankedTree (Γ : RankedAlphabet.{u}) : Type u where
  /-- A node labeled by `σ` with `Γ.rank σ` children. -/
  | node (σ : Γ.Sym) (children : Fin (Γ.rank σ) → RankedTree Γ) : RankedTree Γ

/-- Structural equality decision procedure for `RankedTree`. -/
def RankedTree.decEq {Γ : RankedAlphabet.{u}} :
    (t₁ t₂ : RankedTree Γ) → Decidable (t₁ = t₂)
  | .node σ₁ ch₁, .node σ₂ ch₂ =>
    if hσ : σ₁ = σ₂ then by
      subst hσ
      have : ∀ i, Decidable (ch₁ i = ch₂ i) := fun i ↦ RankedTree.decEq (ch₁ i) (ch₂ i)
      by_cases hch : ∀ i, ch₁ i = ch₂ i
      · exact isTrue (congrArg (RankedTree.node σ₁) (funext hch))
      · exact isFalse (fun h ↦ hch (fun i ↦ congrFun (eq_of_heq (RankedTree.node.inj h).2) i))
    else
      isFalse (fun h ↦ hσ (RankedTree.node.inj h).1)

instance RankedTree.instDecidableEq {Γ : RankedAlphabet.{u}} :
    DecidableEq (RankedTree Γ) :=
  RankedTree.decEq

/-- The finite set of nodes $V(t)$ of a ranked tree, represented as 1-indexed strings over `ℕ`. -/
def RankedTree.nodeSet {Γ : RankedAlphabet.{u}} : RankedTree Γ → Finset (List ℕ)
  | .node σ ch =>
    insert [] <| Finset.univ.biUnion fun i : Fin (Γ.rank σ) ↦
      (ch i).nodeSet.image (fun u ↦ (i.val + 1) :: u)

/-- The size of a ranked tree, defined as $|V(t)|$. -/
def RankedTree.size {Γ : RankedAlphabet.{u}} (t : RankedTree Γ) : ℕ :=
  t.nodeSet.card

/-- The label $t[v]$ of node $v$ in $t$, or `none` if $v \notin V(t)$. -/
def RankedTree.labelAt {Γ : RankedAlphabet.{u}} : RankedTree Γ → List ℕ → Option Γ.Sym
  | .node σ _, [] => some σ
  | .node σ ch, i :: u =>
    if h : 1 ≤ i ∧ i ≤ Γ.rank σ then
      (ch ⟨i - 1, by omega⟩).labelAt u
    else
      none

/-- The subtree $t / v$ rooted at $v$ in $t$, or `none` if $v \notin V(t)$. -/
def RankedTree.subtreeAt {Γ : RankedAlphabet.{u}} :
    RankedTree Γ → List ℕ → Option (RankedTree Γ)
  | t, [] => some t
  | .node σ ch, i :: u =>
    if h : 1 ≤ i ∧ i ≤ Γ.rank σ then
      (ch ⟨i - 1, by omega⟩).subtreeAt u
    else
      none

/-- Replacement $t[v \leftarrow t']$ of the subtree at node $v$ by $t'$
(no-op if $v \notin V(t)$). -/
def RankedTree.replaceAt {Γ : RankedAlphabet.{u}} :
    RankedTree Γ → List ℕ → RankedTree Γ → RankedTree Γ
  | _, [], t' => t'
  | .node σ ch, i :: u, t' =>
    .node σ fun j ↦
      if j.val + 1 = i then (ch j).replaceAt u t' else ch j

/-- The root label of a ranked tree. -/
def RankedTree.rootLabel {Γ : RankedAlphabet.{u}} : RankedTree Γ → Γ.Sym
  | .node σ _ => σ

/-- The root children function of a ranked tree. -/
def RankedTree.rootChildren {Γ : RankedAlphabet.{u}} :
    (t : RankedTree Γ) → Fin (Γ.rank t.rootLabel) → RankedTree Γ
  | .node _ ch => ch

@[simp]
theorem RankedTree.mem_nodeSet_nil {Γ : RankedAlphabet.{u}} (t : RankedTree Γ) :
    [] ∈ t.nodeSet := by
  cases t
  simp [RankedTree.nodeSet]

@[simp]
theorem RankedTree.mem_nodeSet_cons {Γ : RankedAlphabet.{u}}
    (σ : Γ.Sym) (ch : Fin (Γ.rank σ) → RankedTree Γ) (i : ℕ) (u : List ℕ) :
    i :: u ∈ (RankedTree.node σ ch).nodeSet ↔
      ∃ j : Fin (Γ.rank σ), j.val + 1 = i ∧ u ∈ (ch j).nodeSet := by
  simp only [RankedTree.nodeSet, Finset.mem_insert, List.cons_ne_nil, false_or,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq]
  constructor
  · rintro ⟨j, w, hw, rfl, rfl⟩
    exact ⟨j, rfl, hw⟩
  · rintro ⟨j, rfl, hu⟩
    exact ⟨j, u, hu, rfl, rfl⟩

theorem RankedTree.size_node {Γ : RankedAlphabet.{u}}
    (σ : Γ.Sym) (ch : Fin (Γ.rank σ) → RankedTree Γ) :
    (RankedTree.node σ ch).size = 1 + ∑ i : Fin (Γ.rank σ), (ch i).size := by
  simp only [RankedTree.size]
  rw [RankedTree.nodeSet]
  have hnotmem :
      [] ∉ Finset.univ.biUnion (fun i : Fin (Γ.rank σ) ↦
        (ch i).nodeSet.image (fun u ↦ (i.val + 1) :: u)) := by
    simp
  rw [Finset.card_insert_of_notMem hnotmem, Nat.add_comm]
  congr 1
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [Finset.mem_image] at hxi hxj
    rcases hxi with ⟨u₁, _, rfl⟩
    rcases hxj with ⟨u₂, _, h⟩
    have hval : i.val = j.val := by
      have := (List.cons.inj h).1
      omega
    exact hij (Fin.ext hval)

theorem RankedTree.labelAt_isSome_iff {Γ : RankedAlphabet.{u}}
    (t : RankedTree Γ) (v : List ℕ) :
    (t.labelAt v).isSome ↔ v ∈ t.nodeSet := by
  induction t generalizing v with
  | node σ ch ih =>
    cases v with
    | nil => simp [RankedTree.labelAt]
    | cons i u =>
      simp only [RankedTree.labelAt, RankedTree.mem_nodeSet_cons]
      split_ifs with h
      · rw [ih]
        constructor
        · intro hu
          exact ⟨⟨i - 1, by omega⟩, by dsimp; omega, hu⟩
        · rintro ⟨j, rfl, hu⟩
          have hj : (⟨j.val + 1 - 1, by omega⟩ : Fin (Γ.rank σ)) = j := by
            ext; simp
          simpa [hj] using hu
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
        intro j _
        exfalso
        apply h
        exact ⟨by omega, by omega⟩

theorem RankedTree.labelAt_eq_some_iff_subtreeAt {Γ : RankedAlphabet.{u}}
    (t : RankedTree Γ) (v : List ℕ) (σ : Γ.Sym) :
    t.labelAt v = some σ ↔ ∃ ch, t.subtreeAt v = some (.node σ ch) := by
  induction t generalizing v with
  | node τ ch ih =>
    cases v with
    | nil =>
      simp only [RankedTree.labelAt, RankedTree.subtreeAt, Option.some.injEq,
        RankedTree.node.injEq]
      constructor
      · rintro rfl; exact ⟨ch, rfl, HEq.rfl⟩
      · rintro ⟨_, h, _⟩; exact h
    | cons i u =>
      simp only [RankedTree.labelAt, RankedTree.subtreeAt]
      split_ifs with h
      · exact ih ⟨i - 1, by omega⟩ u
      · simp

theorem RankedTree.labelAt_append_child {Γ : RankedAlphabet.{u}}
    (t : RankedTree Γ) (v : List ℕ) (σ : Γ.Sym) (j : Fin (Γ.rank σ))
    (h : t.labelAt v = some σ) :
    v ++ [j.val + 1] ∈ t.nodeSet := by
  induction t generalizing v with
  | node τ ch ih =>
    cases v with
    | nil =>
      simp only [RankedTree.labelAt, Option.some.injEq] at h
      subst h
      simp [RankedTree.mem_nodeSet_cons]
    | cons i u =>
      simp only [RankedTree.labelAt] at h
      split_ifs at h with hi
      rw [List.cons_append, RankedTree.mem_nodeSet_cons]
      exact ⟨⟨i - 1, by omega⟩, by dsimp; omega, ih ⟨i - 1, by omega⟩ u h⟩

@[simp]
theorem RankedTree.labelAt_nil {Γ : RankedAlphabet.{u}}
    (σ : Γ.Sym) (ch : Fin (Γ.rank σ) → RankedTree Γ) :
    (RankedTree.node σ ch).labelAt [] = some σ := by rfl

@[simp]
theorem RankedTree.labelAt_cons {Γ : RankedAlphabet.{u}}
    (σ : Γ.Sym) (ch : Fin (Γ.rank σ) → RankedTree Γ) (i : ℕ) (u : List ℕ) :
    (RankedTree.node σ ch).labelAt (i :: u) =
      if h : 1 ≤ i ∧ i ≤ Γ.rank σ then (ch ⟨i - 1, by omega⟩).labelAt u else none := by rfl

@[simp]
theorem RankedTree.subtreeAt_nil {Γ : RankedAlphabet.{u}} (t : RankedTree Γ) :
    t.subtreeAt [] = some t := by cases t; rfl

@[simp]
theorem RankedTree.subtreeAt_cons {Γ : RankedAlphabet.{u}}
    (σ : Γ.Sym) (ch : Fin (Γ.rank σ) → RankedTree Γ) (i : ℕ) (u : List ℕ) :
    (RankedTree.node σ ch).subtreeAt (i :: u) =
      if h : 1 ≤ i ∧ i ≤ Γ.rank σ then (ch ⟨i - 1, by omega⟩).subtreeAt u else none := by rfl

theorem RankedTree.subtreeAt_append_child {Γ : RankedAlphabet.{u}}
    {s : RankedTree Γ} {v : List ℕ} {σ : Γ.Sym} {ch : Fin (Γ.rank σ) → RankedTree Γ}
    (hsub : s.subtreeAt v = some (.node σ ch)) (i : Fin (Γ.rank σ)) :
    s.subtreeAt (v ++ [i.val + 1]) = some (ch i) := by
  induction s generalizing v with
  | node τ sch sih =>
    cases v with
    | nil =>
      simp only [RankedTree.subtreeAt, Option.some.injEq] at hsub
      rcases RankedTree.node.inj hsub with ⟨rfl, hchEq⟩
      have hchFun := eq_of_heq hchEq
      simp only [List.nil_append, RankedTree.subtreeAt]
      have hb : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ Γ.rank τ := ⟨by omega, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true hb)]
      have hi : (⟨i.val + 1 - 1, by omega⟩ : Fin (Γ.rank τ)) = i := by ext; simp
      rw [hi, hchFun]
    | cons k u =>
      simp only [RankedTree.subtreeAt] at hsub
      split_ifs at hsub with hk
      simp only [List.cons_append, RankedTree.subtreeAt, dite_eq_left_of_eq_true (eq_true hk)]
      exact sih ⟨k - 1, by omega⟩ hsub

/-- Trees $T_\Gamma[\Lambda]$ over a ranked alphabet $\Gamma$ with nullary leaf symbols in $\Lambda$
(automatically disjoint from $\Gamma$). -/
inductive LeafTree (Γ : RankedAlphabet.{u}) (Λ : Type v) : Type (max u v) where
  /-- An internal or nullary $\Gamma$-node. -/
  | node (σ : Γ.Sym) (children : Fin (Γ.rank σ) → LeafTree Γ Λ) : LeafTree Γ Λ
  /-- A leaf labeled by an element of $\Lambda$. -/
  | leaf (x : Λ) : LeafTree Γ Λ

/-- Structural equality decision procedure for `LeafTree`. -/
def LeafTree.decEq {Γ : RankedAlphabet.{u}} {Λ : Type v} [DecidableEq Λ] :
    (t₁ t₂ : LeafTree Γ Λ) → Decidable (t₁ = t₂)
  | .node σ₁ ch₁, .node σ₂ ch₂ =>
    if hσ : σ₁ = σ₂ then by
      subst hσ
      have : ∀ i, Decidable (ch₁ i = ch₂ i) := fun i ↦ LeafTree.decEq (ch₁ i) (ch₂ i)
      by_cases hch : ∀ i, ch₁ i = ch₂ i
      · exact isTrue (congrArg (LeafTree.node σ₁) (funext hch))
      · exact isFalse (fun h ↦ hch (fun i ↦ congrFun (eq_of_heq (LeafTree.node.inj h).2) i))
    else
      isFalse (fun h ↦ hσ (LeafTree.node.inj h).1)
  | .leaf x₁, .leaf x₂ =>
    if hx : x₁ = x₂ then isTrue (congrArg LeafTree.leaf hx)
    else isFalse (fun h ↦ hx (LeafTree.leaf.inj h))
  | .node _ _, .leaf _ => isFalse (by intro h; cases h)
  | .leaf _, .node _ _ => isFalse (by intro h; cases h)

instance LeafTree.instDecidableEq {Γ : RankedAlphabet.{u}} {Λ : Type v} [DecidableEq Λ] :
    DecidableEq (LeafTree Γ Λ) :=
  LeafTree.decEq

/-- Embed a ground tree $t \in T_\Gamma$ into $T_\Gamma[\Lambda]$. -/
def RankedTree.toLeafTree {Γ : RankedAlphabet.{u}} {Λ : Type v} :
    RankedTree Γ → LeafTree Γ Λ
  | .node σ ch => .node σ fun i ↦ (ch i).toLeafTree

theorem RankedTree.toLeafTree_injective {Γ : RankedAlphabet.{u}} {Λ : Type v} :
    Function.Injective (RankedTree.toLeafTree (Γ := Γ) (Λ := Λ)) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | node σ₁ ch₁ ih =>
    cases t₂ with
    | node σ₂ ch₂ =>
      simp only [RankedTree.toLeafTree, LeafTree.node.injEq] at h
      rcases h with ⟨rfl, hch⟩
      congr 1
      funext i
      exact ih i (congrFun (eq_of_heq hch) i)

/-- Map the leaf labels of a `LeafTree`. -/
def LeafTree.mapLeaf {Γ : RankedAlphabet.{u}} {Λ₁ : Type v} {Λ₂ : Type w}
    (f : Λ₁ → Λ₂) : LeafTree Γ Λ₁ → LeafTree Γ Λ₂
  | .node σ ch => .node σ fun i ↦ (ch i).mapLeaf f
  | .leaf x => .leaf (f x)

/-- Simultaneous leaf substitution on a `LeafTree`. -/
def LeafTree.bind {Γ : RankedAlphabet.{u}} {Λ₁ : Type v} {Λ₂ : Type w}
    (f : Λ₁ → LeafTree Γ Λ₂) : LeafTree Γ Λ₁ → LeafTree Γ Λ₂
  | .node σ ch => .node σ fun i ↦ (ch i).bind f
  | .leaf x => f x

/-- The set of leaf labels occurring in a `LeafTree`. -/
def LeafTree.leafSet {Γ : RankedAlphabet.{u}} {Λ : Type v} : LeafTree Γ Λ → Set Λ
  | .node _ ch => ⋃ i, (ch i).leafSet
  | .leaf x => {x}

/-- The finite set of leaf labels occurring in a `LeafTree`. -/
def LeafTree.leaves {Γ : RankedAlphabet.{u}} {Λ : Type v} [DecidableEq Λ] :
    LeafTree Γ Λ → Finset Λ
  | .node _ ch => Finset.univ.biUnion fun i ↦ (ch i).leaves
  | .leaf x => {x}

/-- The finite set of node addresses $V(t)$ of a `LeafTree`. -/
def LeafTree.nodeSet {Γ : RankedAlphabet.{u}} {Λ : Type v} :
    LeafTree Γ Λ → Finset (List ℕ)
  | .node σ ch =>
    insert [] <| Finset.univ.biUnion fun i : Fin (Γ.rank σ) ↦
      (ch i).nodeSet.image (fun u ↦ (i.val + 1) :: u)
  | .leaf _ => {[]}

/-- The leaf label at position `u`, or `none` if `u` is not a `Λ`-leaf of `t`. -/
def LeafTree.leafAt {Γ : RankedAlphabet.{u}} {Λ : Type v} :
    LeafTree Γ Λ → List ℕ → Option Λ
  | .leaf x, [] => some x
  | .leaf _, _ :: _ => none
  | .node _ _, [] => none
  | .node σ ch, i :: u =>
    if h : 1 ≤ i ∧ i ≤ Γ.rank σ then
      (ch ⟨i - 1, by omega⟩).leafAt u
    else
      none

/-- The subtree rooted at position `u` in a `LeafTree`, or `none` if `u ∉ V(t)`. -/
def LeafTree.subtreeAt {Γ : RankedAlphabet.{u}} {Λ : Type v} :
    LeafTree Γ Λ → List ℕ → Option (LeafTree Γ Λ)
  | t, [] => some t
  | .leaf _, _ :: _ => none
  | .node σ ch, i :: u =>
    if h : 1 ≤ i ∧ i ≤ Γ.rank σ then
      (ch ⟨i - 1, by omega⟩).subtreeAt u
    else
      none

/-- Replace the subtree at position `u` in `t` with `t'` (no-op if `u ∉ V(t)`). -/
def LeafTree.replaceAt {Γ : RankedAlphabet.{u}} {Λ : Type v} :
    LeafTree Γ Λ → List ℕ → LeafTree Γ Λ → LeafTree Γ Λ
  | _, [], t' => t'
  | .leaf x, _ :: _, _ => .leaf x
  | .node σ ch, i :: u, t' =>
    .node σ fun j ↦
      if j.val + 1 = i then (ch j).replaceAt u t' else ch j

@[simp]
theorem RankedTree.toLeafTree_node {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (σ : Γ.Sym) (ch : Fin (Γ.rank σ) → RankedTree Γ) :
    (RankedTree.node σ ch).toLeafTree (Λ := Λ) = .node σ fun i ↦ (ch i).toLeafTree := by rfl

@[simp]
theorem LeafTree.mapLeaf_node {Γ : RankedAlphabet.{u}} {Λ₁ : Type v} {Λ₂ : Type w}
    (f : Λ₁ → Λ₂) (σ : Γ.Sym) (ch : Fin (Γ.rank σ) → LeafTree Γ Λ₁) :
    (LeafTree.node σ ch).mapLeaf f = .node σ fun i ↦ (ch i).mapLeaf f := by rfl

@[simp]
theorem LeafTree.mapLeaf_leaf {Γ : RankedAlphabet.{u}} {Λ₁ : Type v} {Λ₂ : Type w}
    (f : Λ₁ → Λ₂) (x : Λ₁) :
    (LeafTree.leaf (Γ := Γ) x).mapLeaf f = .leaf (f x) := by rfl

@[simp]
theorem LeafTree.bind_node {Γ : RankedAlphabet.{u}} {Λ₁ : Type v} {Λ₂ : Type w}
    (f : Λ₁ → LeafTree Γ Λ₂) (σ : Γ.Sym) (ch : Fin (Γ.rank σ) → LeafTree Γ Λ₁) :
    (LeafTree.node σ ch).bind f = .node σ fun i ↦ (ch i).bind f := by rfl

@[simp]
theorem LeafTree.bind_leaf {Γ : RankedAlphabet.{u}} {Λ₁ : Type v} {Λ₂ : Type w}
    (f : Λ₁ → LeafTree Γ Λ₂) (x : Λ₁) :
    (LeafTree.leaf (Γ := Γ) x).bind f = f x := by rfl

@[simp]
theorem LeafTree.leafSet_node {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (σ : Γ.Sym) (ch : Fin (Γ.rank σ) → LeafTree Γ Λ) :
    (LeafTree.node σ ch).leafSet = ⋃ i, (ch i).leafSet := by rfl

@[simp]
theorem LeafTree.leafSet_leaf {Γ : RankedAlphabet.{u}} {Λ : Type v} (x : Λ) :
    (LeafTree.leaf (Γ := Γ) x).leafSet = {x} := by rfl

@[simp]
theorem LeafTree.leafAt_leaf_nil {Γ : RankedAlphabet.{u}} {Λ : Type v} (x : Λ) :
    (LeafTree.leaf (Γ := Γ) x).leafAt [] = some x := by rfl

@[simp]
theorem LeafTree.leafAt_leaf_cons {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (x : Λ) (i : ℕ) (u : List ℕ) :
    (LeafTree.leaf (Γ := Γ) x).leafAt (i :: u) = none := by rfl

@[simp]
theorem LeafTree.leafAt_node_nil {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (σ : Γ.Sym) (ch : Fin (Γ.rank σ) → LeafTree Γ Λ) :
    (LeafTree.node σ ch).leafAt [] = none := by rfl

@[simp]
theorem LeafTree.leafAt_node_cons {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (σ : Γ.Sym) (ch : Fin (Γ.rank σ) → LeafTree Γ Λ) (i : ℕ) (u : List ℕ) :
    (LeafTree.node σ ch).leafAt (i :: u) =
      if h : 1 ≤ i ∧ i ≤ Γ.rank σ then (ch ⟨i - 1, by omega⟩).leafAt u else none := by rfl

@[simp]
theorem LeafTree.subtreeAt_nil {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (t : LeafTree Γ Λ) : t.subtreeAt [] = some t := by
  cases t <;> rfl

@[simp]
theorem LeafTree.subtreeAt_leaf_cons {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (x : Λ) (i : ℕ) (u : List ℕ) :
    (LeafTree.leaf (Γ := Γ) x).subtreeAt (i :: u) = none := by rfl

@[simp]
theorem LeafTree.subtreeAt_node_cons {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (σ : Γ.Sym) (ch : Fin (Γ.rank σ) → LeafTree Γ Λ) (i : ℕ) (u : List ℕ) :
    (LeafTree.node σ ch).subtreeAt (i :: u) =
      if h : 1 ≤ i ∧ i ≤ Γ.rank σ then (ch ⟨i - 1, by omega⟩).subtreeAt u else none := by rfl

@[simp]
theorem LeafTree.replaceAt_nil {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (t t' : LeafTree Γ Λ) : t.replaceAt [] t' = t' := by
  cases t <;> rfl

@[simp]
theorem LeafTree.replaceAt_leaf_cons {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (x : Λ) (i : ℕ) (u : List ℕ) (t' : LeafTree Γ Λ) :
    (LeafTree.leaf (Γ := Γ) x).replaceAt (i :: u) t' = .leaf x := by rfl

@[simp]
theorem LeafTree.replaceAt_node_cons {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (σ : Γ.Sym) (ch : Fin (Γ.rank σ) → LeafTree Γ Λ) (i : ℕ) (u : List ℕ) (t' : LeafTree Γ Λ) :
    (LeafTree.node σ ch).replaceAt (i :: u) t' =
      .node σ fun j ↦ if j.val + 1 = i then (ch j).replaceAt u t' else ch j := by rfl

@[simp]
theorem LeafTree.mem_leaves_iff {Γ : RankedAlphabet.{u}} {Λ : Type v} [DecidableEq Λ]
    (t : LeafTree Γ Λ) (x : Λ) : x ∈ t.leaves ↔ x ∈ t.leafSet := by
  induction t with
  | node σ ch ih => simp [LeafTree.leaves, ih]
  | leaf y => simp [LeafTree.leaves]

@[simp]
theorem LeafTree.leafSet_toLeafTree {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (t : RankedTree Γ) : (t.toLeafTree (Λ := Λ)).leafSet = ∅ := by
  induction t with
  | node σ ch ih =>
    ext x
    simp [ih]

@[simp]
theorem LeafTree.leafAt_toLeafTree {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (t : RankedTree Γ) (u : List ℕ) :
    (t.toLeafTree (Λ := Λ)).leafAt u = none := by
  induction t generalizing u with
  | node σ ch ih =>
    cases u with
    | nil => rfl
    | cons i u =>
      simp only [RankedTree.toLeafTree, LeafTree.leafAt]
      split_ifs <;> [exact ih _ _; rfl]

theorem LeafTree.mapLeaf_toLeafTree {Γ : RankedAlphabet.{u}} {Λ₁ : Type v} {Λ₂ : Type w}
    (f : Λ₁ → Λ₂) (t : RankedTree Γ) :
    (t.toLeafTree (Λ := Λ₁)).mapLeaf f = t.toLeafTree := by
  induction t with
  | node σ ch ih =>
    simp only [RankedTree.toLeafTree, LeafTree.mapLeaf]
    congr 1
    funext i
    exact ih i

theorem LeafTree.bind_toLeafTree {Γ : RankedAlphabet.{u}} {Λ₁ : Type v} {Λ₂ : Type w}
    (f : Λ₁ → LeafTree Γ Λ₂) (t : RankedTree Γ) :
    (t.toLeafTree (Λ := Λ₁)).bind f = t.toLeafTree := by
  induction t with
  | node σ ch ih =>
    simp only [RankedTree.toLeafTree, LeafTree.bind]
    congr 1
    funext i
    exact ih i

theorem LeafTree.mapLeaf_injective {Γ : RankedAlphabet.{u}} {Λ₁ : Type v} {Λ₂ : Type w}
    {f : Λ₁ → Λ₂} (hf : Function.Injective f) :
    Function.Injective (LeafTree.mapLeaf (Γ := Γ) f) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | node σ₁ ch₁ ih =>
    cases t₂ with
    | node σ₂ ch₂ =>
      simp only [LeafTree.mapLeaf, LeafTree.node.injEq] at h
      rcases h with ⟨rfl, hch⟩
      congr 1
      funext i
      exact ih i (congrFun (eq_of_heq hch) i)
    | leaf _ => cases h
  | leaf x₁ =>
    cases t₂ with
    | node _ _ => cases h
    | leaf x₂ =>
      simp only [LeafTree.mapLeaf, LeafTree.leaf.injEq] at h
      exact congrArg LeafTree.leaf (hf h)

theorem LeafTree.mapLeaf_comp {Γ : RankedAlphabet.{u}} {Λ₁ : Type v} {Λ₂ : Type w}
    {Λ₃ : Type*} (g : Λ₂ → Λ₃) (f : Λ₁ → Λ₂) (t : LeafTree Γ Λ₁) :
    (t.mapLeaf f).mapLeaf g = t.mapLeaf (g ∘ f) := by
  induction t with
  | node σ ch ih =>
    simp only [LeafTree.mapLeaf]
    congr 1
    funext i
    exact ih i
  | leaf x => rfl

theorem LeafTree.mapLeaf_id {Γ : RankedAlphabet.{u}} {Λ : Type v} (t : LeafTree Γ Λ) :
    t.mapLeaf id = t := by
  induction t with
  | node σ ch ih =>
    simp only [LeafTree.mapLeaf]
    congr 1
    funext i
    exact ih i
  | leaf x => rfl

theorem LeafTree.leafAt_mapLeaf {Γ : RankedAlphabet.{u}} {Λ₁ : Type v} {Λ₂ : Type w}
    (f : Λ₁ → Λ₂) (t : LeafTree Γ Λ₁) (u : List ℕ) :
    (t.mapLeaf f).leafAt u = (t.leafAt u).map f := by
  induction t generalizing u with
  | node σ ch ih =>
    cases u with
    | nil => rfl
    | cons i u =>
      simp only [LeafTree.mapLeaf, LeafTree.leafAt]
      split_ifs <;> [exact ih _ _; rfl]
  | leaf x =>
    cases u <;> rfl

theorem LeafTree.replaceAt_mapLeaf {Γ : RankedAlphabet.{u}} {Λ₁ : Type v} {Λ₂ : Type w}
    (f : Λ₁ → Λ₂) (t : LeafTree Γ Λ₁) (u : List ℕ) (t' : LeafTree Γ Λ₁) :
    (t.replaceAt u t').mapLeaf f = (t.mapLeaf f).replaceAt u (t'.mapLeaf f) := by
  induction t generalizing u with
  | node σ ch ih =>
    cases u with
    | nil => rfl
    | cons i u =>
      simp only [LeafTree.replaceAt, LeafTree.mapLeaf]
      congr 1
      funext j
      split_ifs <;> [exact ih j u; rfl]
  | leaf x =>
    cases u <;> rfl

theorem LeafTree.leafAt_eq_some_iff_subtreeAt {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (t : LeafTree Γ Λ) (u : List ℕ) (x : Λ) :
    t.leafAt u = some x ↔ t.subtreeAt u = some (.leaf x) := by
  induction t generalizing u with
  | node σ ch ih =>
    cases u with
    | nil => simp [LeafTree.leafAt, LeafTree.subtreeAt]
    | cons i u =>
      simp only [LeafTree.leafAt, LeafTree.subtreeAt]
      split_ifs with h
      · exact ih ⟨i - 1, by omega⟩ u
      · simp
  | leaf y =>
    cases u <;> simp [LeafTree.leafAt, LeafTree.subtreeAt]

theorem LeafTree.mem_leafSet_iff_exists_leafAt {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (t : LeafTree Γ Λ) (x : Λ) :
    x ∈ t.leafSet ↔ ∃ u, t.leafAt u = some x := by
  induction t with
  | node σ ch ih =>
    simp only [LeafTree.leafSet, Set.mem_iUnion, ih]
    constructor
    · rintro ⟨i, u, hu⟩
      refine ⟨(i.val + 1) :: u, ?_⟩
      simp only [LeafTree.leafAt]
      split_ifs with h
      · have hi : (⟨i.val + 1 - 1, by omega⟩ : Fin (Γ.rank σ)) = i := by ext; simp
        simpa [hi] using hu
      · exfalso; exact h ⟨by omega, by omega⟩
    · rintro ⟨u, hu⟩
      cases u with
      | nil => simp [LeafTree.leafAt] at hu
      | cons i u =>
        simp only [LeafTree.leafAt] at hu
        split_ifs at hu with h
        exact ⟨⟨i - 1, by omega⟩, u, hu⟩
  | leaf y =>
    simp only [LeafTree.leafSet, Set.mem_singleton_iff]
    constructor
    · rintro rfl; exact ⟨[], rfl⟩
    · rintro ⟨u, hu⟩
      cases u with
      | nil => simpa [LeafTree.leafAt] using hu.symm
      | cons _ _ => simp [LeafTree.leafAt] at hu

theorem LeafTree.exists_toLeafTree_of_leafSet_eq_empty {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (t : LeafTree Γ Λ) (h : t.leafSet = ∅) :
    ∃ g : RankedTree Γ, g.toLeafTree = t := by
  induction t with
  | node σ ch ih =>
    have hi : ∀ i, (ch i).leafSet = ∅ := by
      intro i
      ext x
      have hx : x ∉ (LeafTree.node σ ch).leafSet := by rw [h]; simp
      simp only [LeafTree.leafSet, Set.mem_iUnion, not_exists] at hx
      simp [hx i]
    have hch : ∀ i, ∃ g : RankedTree Γ, g.toLeafTree = ch i := fun i ↦ ih i (hi i)
    choose gs hgs using hch
    exact ⟨.node σ gs, by simp [RankedTree.toLeafTree, hgs]⟩
  | leaf x =>
    simp [LeafTree.leafSet] at h

theorem LeafTree.leafAt_replaceAt_prefix {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (t : LeafTree Γ Λ) (u w : List ℕ) (t' : LeafTree Γ Λ) (hu : u ∈ t.nodeSet) :
    (t.replaceAt u t').leafAt (u ++ w) = t'.leafAt w := by
  induction t generalizing u with
  | node σ ch ih =>
    cases u with
    | nil => rfl
    | cons i u =>
      simp only [LeafTree.nodeSet, Finset.mem_insert, List.cons_ne_nil, false_or,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq] at hu
      rcases hu with ⟨j, u', hu', rfl, rfl⟩
      simp only [LeafTree.replaceAt, List.cons_append, LeafTree.leafAt]
      have hbounds : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ Γ.rank σ := ⟨by omega, by omega⟩
      simp only [hbounds, and_self, ↓reduceDIte]
      have hj : (⟨j.val + 1 - 1, by omega⟩ : Fin (Γ.rank σ)) = j := by ext; simp
      have hval : j.val + 1 - 1 + 1 = j.val + 1 := by omega
      simp only [hval, ↓reduceIte, hj]
      exact ih j u' hu'
  | leaf x =>
    simp only [LeafTree.nodeSet, Finset.mem_singleton] at hu
    subst hu
    rfl

theorem LeafTree.subtreeAt_replaceAt_self {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (t : LeafTree Γ Λ) (u : List ℕ) (t' : LeafTree Γ Λ) (hu : u ∈ t.nodeSet) :
    (t.replaceAt u t').subtreeAt u = some t' := by
  induction t generalizing u with
  | node σ ch ih =>
    cases u with
    | nil => simp [LeafTree.replaceAt]
    | cons i u =>
      simp only [LeafTree.nodeSet, Finset.mem_insert, List.cons_ne_nil, false_or,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq] at hu
      rcases hu with ⟨j, u', hu', rfl, rfl⟩
      simp only [LeafTree.replaceAt, LeafTree.subtreeAt]
      have hbounds : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ Γ.rank σ := ⟨by omega, by omega⟩
      simp only [hbounds, and_self, ↓reduceDIte]
      have hj : (⟨j.val + 1 - 1, by omega⟩ : Fin (Γ.rank σ)) = j := by ext; simp
      have hval : j.val + 1 - 1 + 1 = j.val + 1 := by omega
      simp only [hval, ↓reduceIte, hj]
      exact ih j u' hu'
  | leaf x =>
    simp only [LeafTree.nodeSet, Finset.mem_singleton] at hu
    subst hu
    simp [LeafTree.replaceAt]

theorem LeafTree.mem_nodeSet_of_leafAt_eq_some {Γ : RankedAlphabet.{u}} {Λ : Type v}
    {t : LeafTree Γ Λ} {u : List ℕ} {x : Λ} (h : t.leafAt u = some x) :
    u ∈ t.nodeSet := by
  induction t generalizing u with
  | node σ ch ih =>
    cases u with
    | nil => simp [LeafTree.leafAt] at h
    | cons i u =>
      simp only [LeafTree.leafAt] at h
      split_ifs at h with hi
      simp only [LeafTree.nodeSet, Finset.mem_insert, List.cons_ne_nil, false_or,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq]
      exact ⟨⟨i - 1, by omega⟩, u, ih _ h, by dsimp; omega, rfl⟩
  | leaf y =>
    cases u with
    | nil => simp [LeafTree.nodeSet]
    | cons _ _ => simp [LeafTree.leafAt] at h

theorem LeafTree.leafAt_replaceAt_of_not_prefix {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (t : LeafTree Γ Λ) (u w : List ℕ) (t' : LeafTree Γ Λ)
    (hnp : ¬ u <+: w) (hnp' : ¬ w <+: u) :
    (t.replaceAt u t').leafAt w = t.leafAt w := by
  induction t generalizing u w with
  | node σ ch ih =>
    cases u with
    | nil => exact absurd List.nil_prefix hnp
    | cons i u =>
      cases w with
      | nil => exact absurd List.nil_prefix hnp'
      | cons k w =>
        simp only [LeafTree.replaceAt, LeafTree.leafAt]
        split_ifs with hbounds hik
        · have hkeq : k = i := by omega
          subst hkeq
          have hnp1 : ¬ u <+: w := fun hp ↦ hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
          have hnp2 : ¬ w <+: u := fun hp ↦ hnp' (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
          exact ih ⟨k - 1, by omega⟩ u w hnp1 hnp2
        · rfl
        · rfl
  | leaf x =>
    cases u with
    | nil => exact absurd List.nil_prefix hnp
    | cons _ _ => rfl

theorem LeafTree.leafAt_eq_none_of_strict_prefix_leaf {Γ : RankedAlphabet.{u}} {Λ : Type v}
    {t : LeafTree Γ Λ} {u w : List ℕ} {x : Λ}
    (h : t.leafAt u = some x) (hw : w ≠ []) :
    t.leafAt (u ++ w) = none := by
  induction t generalizing u with
  | node σ ch ih =>
    cases u with
    | nil => simp [LeafTree.leafAt] at h
    | cons i u =>
      simp only [LeafTree.leafAt] at h
      split_ifs at h with hi
      simp only [List.cons_append, LeafTree.leafAt, hi, and_self, ↓reduceDIte]
      exact ih ⟨i - 1, by omega⟩ h
  | leaf y =>
    cases u with
    | nil =>
      cases w with
      | nil => exact absurd rfl hw
      | cons _ _ => rfl
    | cons _ _ => simp [LeafTree.leafAt] at h

theorem LeafTree.subtreeAt_replaceAt_of_not_prefix {Γ : RankedAlphabet.{u}} {Λ : Type v}
    (t : LeafTree Γ Λ) (u₁ u₂ : List ℕ) (t₂' : LeafTree Γ Λ)
    (hnot1 : ¬ u₁ <+: u₂) (hnot2 : ¬ u₂ <+: u₁) :
    (t.replaceAt u₂ t₂').subtreeAt u₁ = t.subtreeAt u₁ := by
  induction t generalizing u₁ u₂ with
  | node σ ch ih =>
    cases u₁ with
    | nil => exact absurd List.nil_prefix hnot1
    | cons i u₁ =>
      cases u₂ with
      | nil => exact absurd List.nil_prefix hnot2
      | cons k u₂ =>
        simp only [LeafTree.replaceAt, LeafTree.subtreeAt]
        split_ifs with hbounds hik
        · have hkeq : i = k := by omega
          subst hkeq
          have h1 : ¬ u₁ <+: u₂ := fun hp ↦ hnot1 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
          have h2 : ¬ u₂ <+: u₁ := fun hp ↦ hnot2 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
          exact ih ⟨i - 1, by omega⟩ u₁ u₂ h1 h2
        · rfl
        · rfl
  | leaf x =>
    cases u₂ with
    | nil => exact absurd List.nil_prefix hnot2
    | cons _ _ => rfl

theorem LeafTree.replaceAt_eq_of_leafAt_eq_some_inj {Γ : RankedAlphabet.{u}} {Λ : Type v}
    {t t₁' t₂' : LeafTree Γ Λ} {u₁ u₂ : List ℕ} {x₁ x₂ : Λ}
    (h₁ : t.leafAt u₁ = some x₁) (h₂ : t.leafAt u₂ = some x₂)
    (hne₁ : t₁' ≠ .leaf x₁)
    (heq : t.replaceAt u₁ t₁' = t.replaceAt u₂ t₂') :
    u₁ = u₂ ∧ t₁' = t₂' := by
  have hu₁ : u₁ ∈ t.nodeSet := LeafTree.mem_nodeSet_of_leafAt_eq_some h₁
  by_cases hpre : u₁ = u₂
  · subst hpre
    have hsub := congrArg (fun s ↦ s.subtreeAt u₁) heq
    rw [LeafTree.subtreeAt_replaceAt_self t u₁ t₁' hu₁,
        LeafTree.subtreeAt_replaceAt_self t u₁ t₂' hu₁] at hsub
    exact ⟨rfl, Option.some.inj hsub⟩
  · exfalso
    have hnot1 : ¬ u₁ <+: u₂ := by
      rintro ⟨w, rfl⟩
      have hw : w ≠ [] := fun h ↦ hpre (by simp [h])
      have hnone := LeafTree.leafAt_eq_none_of_strict_prefix_leaf h₁ hw
      rw [hnone] at h₂
      cases h₂
    have hnot2 : ¬ u₂ <+: u₁ := by
      rintro ⟨w, rfl⟩
      have hw : w ≠ [] := fun h ↦ hpre (by simp [h])
      have hnone := LeafTree.leafAt_eq_none_of_strict_prefix_leaf h₂ hw
      rw [hnone] at h₁
      cases h₁
    have hsub := congrArg (fun s ↦ s.subtreeAt u₁) heq
    rw [LeafTree.subtreeAt_replaceAt_self t u₁ t₁' hu₁,
        LeafTree.subtreeAt_replaceAt_of_not_prefix t u₁ u₂ t₂' hnot1 hnot2,
        (LeafTree.leafAt_eq_some_iff_subtreeAt t u₁ x₁).mp h₁] at hsub
    exact hne₁ (Option.some.inj hsub)

theorem LeafTree.leafAt_of_prefix_replaceAt {Γ : RankedAlphabet.{u}} {Λ : Type v}
    {t t' : LeafTree Γ Λ} {u v : List ℕ} {x : Λ}
    (h : t.leafAt u = some x) (hv : v <+: u) (hneq : v ≠ u) :
    (t.replaceAt u t').leafAt v = none := by
  induction t generalizing u v with
  | node σ ch ih =>
    cases u with
    | nil => simp [LeafTree.leafAt] at h
    | cons i u =>
      cases v with
      | nil => rfl
      | cons k v =>
        simp only [List.cons_prefix_cons] at hv
        rcases hv with ⟨rfl, hvu⟩
        simp only [LeafTree.leafAt] at h
        split_ifs at h with hi
        simp only [LeafTree.replaceAt, LeafTree.leafAt, hi, and_self, ↓reduceDIte]
        have hik : k - 1 + 1 = k := by omega
        simp only [hik, ↓reduceIte]
        exact ih ⟨k - 1, by omega⟩ h hvu (fun heq ↦ hneq (by rw [heq]))
  | leaf y =>
    cases u with
    | nil =>
      rcases hv with ⟨w, hw⟩
      have hv0 : v = [] := (List.append_eq_nil_iff.mp hw).1
      exact absurd hv0 hneq
    | cons _ _ => simp [LeafTree.leafAt] at h

/-! ### Binary Relations, Functionality, Uniformizers, and Composition -/

/-- A binary relation $R \subseteq A \times B$ is a (partial) function if $(a, b), (a, b') \in R$
implies $b = b'$. -/
def IsFunctionalRel {α : Type u} {β : Type v} (R : Set (α × β)) : Prop :=
  ∀ a b₁ b₂, (a, b₁) ∈ R → (a, b₂) ∈ R → b₁ = b₂

/-- The domain $\mathrm{dom}(R) = \{a \in A \mid \exists b \in B,\, (a, b) \in R\}$. -/
def relDom {α : Type u} {β : Type v} (R : Set (α × β)) : Set α :=
  { a | ∃ b, (a, b) ∈ R }

/-- The range $\mathrm{range}(R) = \{b \in B \mid \exists a \in A,\, (a, b) \in R\}$. -/
def relRange {α : Type u} {β : Type v} (R : Set (α × β)) : Set β :=
  { b | ∃ a, (a, b) ∈ R }

/-- A relation $F \subseteq A \times B$ is a uniformizer of $R$ if $F$ is a partial function,
$F \subseteq R$, and $\mathrm{dom}(F) = \mathrm{dom}(R)$. -/
def IsUniformizer {α : Type u} {β : Type v} (F R : Set (α × β)) : Prop :=
  IsFunctionalRel F ∧ F ⊆ R ∧ relDom F = relDom R

/-- Relational composition
$R \circ R' = \{(a, c) \mid \exists b,\, (a, b) \in R \land (b, c) \in R'\}$. -/
def relComp {α : Type u} {β : Type v} {γ : Type w}
    (R : Set (α × β)) (R' : Set (β × γ)) : Set (α × γ) :=
  { p | ∃ b, (p.1, b) ∈ R ∧ (b, p.2) ∈ R' }

theorem mem_relDom {α : Type u} {β : Type v} {R : Set (α × β)} {a : α} :
    a ∈ relDom R ↔ ∃ b, (a, b) ∈ R := Iff.rfl

theorem mem_relRange {α : Type u} {β : Type v} {R : Set (α × β)} {b : β} :
    b ∈ relRange R ↔ ∃ a, (a, b) ∈ R := Iff.rfl

theorem mem_relComp {α : Type u} {β : Type v} {γ : Type w}
    {R : Set (α × β)} {R' : Set (β × γ)} {a : α} {c : γ} :
    (a, c) ∈ relComp R R' ↔ ∃ b, (a, b) ∈ R ∧ (b, c) ∈ R' := Iff.rfl

theorem isFunctionalRel_iff {α : Type u} {β : Type v} {R : Set (α × β)} :
    IsFunctionalRel R ↔ ∀ a b₁ b₂, (a, b₁) ∈ R → (a, b₂) ∈ R → b₁ = b₂ := Iff.rfl

theorem isUniformizer_iff {α : Type u} {β : Type v} {F R : Set (α × β)} :
    IsUniformizer F R ↔ IsFunctionalRel F ∧ F ⊆ R ∧ relDom F = relDom R := Iff.rfl

theorem isFunctionalRel_eq {α : Type u} :
    IsFunctionalRel { p : α × α | p.1 = p.2 } :=
  fun _ _ _ h₁ h₂ ↦ h₁.symm.trans h₂

theorem relDom_mono {α : Type u} {β : Type v} {R₁ R₂ : Set (α × β)} (h : R₁ ⊆ R₂) :
    relDom R₁ ⊆ relDom R₂ :=
  fun _ ⟨b, hb⟩ ↦ ⟨b, h hb⟩

theorem relRange_mono {α : Type u} {β : Type v} {R₁ R₂ : Set (α × β)} (h : R₁ ⊆ R₂) :
    relRange R₁ ⊆ relRange R₂ :=
  fun _ ⟨a, ha⟩ ↦ ⟨a, h ha⟩

theorem relComp_mono {α : Type u} {β : Type v} {γ : Type w}
    {R₁ R₂ : Set (α × β)} {S₁ S₂ : Set (β × γ)}
    (hR : R₁ ⊆ R₂) (hS : S₁ ⊆ S₂) :
    relComp R₁ S₁ ⊆ relComp R₂ S₂ :=
  fun _ ⟨b, hb₁, hb₂⟩ ↦ ⟨b, hR hb₁, hS hb₂⟩

theorem relComp_assoc {α : Type u} {β : Type v} {γ : Type w} {δ : Type*}
    (R₁ : Set (α × β)) (R₂ : Set (β × γ)) (R₃ : Set (γ × δ)) :
    relComp (relComp R₁ R₂) R₃ = relComp R₁ (relComp R₂ R₃) := by
  ext ⟨a, d⟩
  simp only [mem_relComp]
  constructor
  · rintro ⟨c, ⟨b, hab, hbc⟩, hcd⟩
    exact ⟨b, hab, c, hbc, hcd⟩
  · rintro ⟨b, hab, c, hbc, hcd⟩
    exact ⟨c, ⟨b, hab, hbc⟩, hcd⟩

theorem isFunctionalRel_relComp {α : Type u} {β : Type v} {γ : Type w}
    {R : Set (α × β)} {R' : Set (β × γ)}
    (hR : IsFunctionalRel R) (hR' : IsFunctionalRel R') :
    IsFunctionalRel (relComp R R') := by
  intro a c₁ c₂ ⟨b₁, hab₁, hb₁c₁⟩ ⟨b₂, hab₂, hb₂c₂⟩
  have hb : b₁ = b₂ := hR a b₁ b₂ hab₁ hab₂
  subst hb
  exact hR' b₁ c₁ c₂ hb₁c₁ hb₂c₂

theorem isUniformizer_eq_of_isFunctionalRel {α : Type u} {β : Type v}
    {F R : Set (α × β)} (hU : IsUniformizer F R) (hR : IsFunctionalRel R) :
    F = R := by
  rcases hU with ⟨_, hsub, hdom⟩
  refine Set.Subset.antisymm hsub ?_
  rintro ⟨a, b⟩ hab
  have ha : a ∈ relDom F := by rw [hdom]; exact ⟨b, hab⟩
  rcases ha with ⟨b', hab'⟩
  have hbb' : b = b' := hR a b b' hab (hsub hab')
  rwa [hbb']

theorem isUniformizer_relComp_of_isFunctionalRel {α : Type u} {β : Type v} {γ : Type w}
    {U : Set (α × β)} {F R : Set (β × γ)}
    (hU : IsFunctionalRel U) (hF : IsUniformizer F R) :
    IsUniformizer (relComp U F) (relComp U R) := by
  rcases hF with ⟨hFfunc, hFsub, hFdom⟩
  refine ⟨isFunctionalRel_relComp hU hFfunc, relComp_mono Set.Subset.rfl hFsub, ?_⟩
  ext a
  simp only [mem_relDom, mem_relComp]
  constructor
  · rintro ⟨c, b, hab, hbc⟩
    exact ⟨c, b, hab, hFsub hbc⟩
  · rintro ⟨c, b, hab, hbc⟩
    have hb : b ∈ relDom F := by rw [hFdom]; exact ⟨c, hbc⟩
    rcases hb with ⟨c', hbc'⟩
    exact ⟨c', b, hab, hbc'⟩

end Papers.arxiv_2406_06141
