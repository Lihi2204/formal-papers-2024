/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Entin, "Maximal Ideals in Commutative
   Rings and the Axiom of Choice", arXiv:2404.18351v3, https://arxiv.org/abs/2404.18351v3.
   Original paper copyright (c) 2025 Alexei Entin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Preorder.Chain
public import Mathlib.RingTheory.Ideal.Maximal

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Weak Zorn's Lemma, Zorn's Lemma, Choice, and Maximal Ideals

This module formalizes Section 1 (the Maximal Ideal Theorem and Axiom of Choice principles and
explicit witness-selector operators) and Section 2 (Definitions 2–5, chain compatibility,
Zorn's Lemma, Weak Zorn's Lemma, `ZL ⇒ WZL`, Proposition 6, and the
Section 1 / Section 2 proof that `WZL` and `ZL` imply the Maximal Ideal Theorem) of Alexei Entin,
*"Maximal Ideals in Commutative Rings and the Axiom of Choice"* (`arXiv:2404.18351v3`).

To prevent Lean's ambient `Classical.choice` from trivializing equivalences between set-theoretic
choice principles, all reductions in this module are proved without `Classical.choice` (their
kernel axiom cones lie in `{propext, Quot.sound}`), both at the explicit witness-selector level
and over classical first-order logic (`ExcludedMiddle`) in ZF.
-/

public section

namespace Papers.arxiv_2404_18351

universe u v

/-! ### Section 2 Poset Definitions (Definitions 2–5) -/

/-- **Definition 2** (`main.tex:92`): A subset `Y` of a partially ordered set `X` is a *chain*
if any two elements `x, y ∈ Y` are comparable (`x ≤ y ∨ y ≤ x`). -/
@[expose] def IsPosetChain {X : Type u} [LE X] (Y : Set X) : Prop :=
  ∀ ⦃x : X⦄, x ∈ Y → ∀ ⦃y : X⦄, y ∈ Y → x ≤ y ∨ y ≤ x

@[simp]
theorem isPosetChain_def {X : Type u} [LE X] (Y : Set X) :
    IsPosetChain Y ↔ ∀ ⦃x : X⦄, x ∈ Y → ∀ ⦃y : X⦄, y ∈ Y → x ≤ y ∨ y ≤ x :=
  Iff.rfl

/-- Every `IsPosetChain` is a `Mathlib` `IsChain (· ≤ ·)` (choice-free). -/
theorem IsPosetChain.isChain {X : Type u} [LE X] {Y : Set X} (hY : IsPosetChain Y) :
    IsChain (· ≤ ·) Y :=
  fun _ hx _ hy _ => hY hx hy

/-- Under classical comparability of equality (`ExcludedMiddle`), `IsPosetChain Y` agrees with
`Mathlib`'s `IsChain (· ≤ ·) Y` on any reflexive order. -/
theorem isPosetChain_iff_isChain_of_em {X : Type u} [Preorder X]
    (hem : ∀ P : Prop, P ∨ ¬ P) (Y : Set X) :
    IsPosetChain Y ↔ IsChain (· ≤ ·) Y := by
  refine ⟨IsPosetChain.isChain, fun h x hx y hy => ?_⟩
  rcases hem (x = y) with rfl | hne
  · exact Or.inl (le_refl x)
  · exact h hx hy hne

/-- The empty subset of any poset is a chain (`Definition 2`). -/
theorem isPosetChain_empty (X : Type u) [LE X] : IsPosetChain (∅ : Set X) :=
  fun _ hx => False.elim hx

/-- Any singleton `{x}` in a reflexive order is a chain (`Definition 2` non-vacuity producer). -/
theorem isPosetChain_singleton {X : Type u} [Preorder X] (x : X) :
    IsPosetChain ({x} : Set X) := by
  intro a ha b hb
  rcases Set.mem_singleton_iff.mp ha with rfl
  rcases Set.mem_singleton_iff.mp hb with rfl
  exact Or.inl (le_refl _)

/-- Bundled chain `c ⊆ X` in a poset `X`, ordered by subset inclusion (`c.carrier ⊆ d.carrier`)
without invoking `BooleanAlgebra (Set X)`'s classical complementation (`0` `Classical.choice`). -/
structure PosetChain (X : Type u) [LE X] where
  /-- Underlying subset `c ⊆ X`. -/
  carrier : Set X
  /-- Proof that `carrier` is a chain (`Definition 2`). -/
  isChain : IsPosetChain carrier

namespace PosetChain

@[ext]
theorem ext {X : Type u} [LE X] {c d : PosetChain X} (h : c.carrier = d.carrier) : c = d := by
  cases c
  cases d
  cases h
  rfl

instance instPartialOrderPosetChain {X : Type u} [LE X] : PartialOrder (PosetChain X) where
  le c d := c.carrier ⊆ d.carrier
  le_refl c := Set.Subset.refl c.carrier
  le_trans _ _ _ hcd hde := Set.Subset.trans hcd hde
  le_antisymm _ _ hcd hdc := ext (Set.Subset.antisymm hcd hdc)

/-- Empty chain `∅` in `PosetChain X`. -/
@[expose] def empty (X : Type u) [LE X] : PosetChain X where
  carrier := ∅
  isChain := isPosetChain_empty X

@[simp]
theorem carrier_empty (X : Type u) [LE X] : (empty X).carrier = ∅ := rfl

end PosetChain

/-- **Definition 3** (`main.tex:93`): An element `x : X` is an *upper bound* on `Y ⊆ X` if
`y ≤ x` for all `y ∈ Y`. -/
@[expose] def IsPosetUpperBound {X : Type u} [LE X] (Y : Set X) (x : X) : Prop :=
  ∀ ⦃y : X⦄, y ∈ Y → y ≤ x

@[simp]
theorem isPosetUpperBound_iff_mem_upperBounds {X : Type u} [LE X] (Y : Set X) (x : X) :
    IsPosetUpperBound Y x ↔ x ∈ upperBounds Y :=
  Iff.rfl

/-- Having an upper bound in `X` (`Definition 3`) coincides with `BddAbove Y`. -/
theorem exists_isPosetUpperBound_iff_bddAbove {X : Type u} [LE X] (Y : Set X) :
    (∃ x : X, IsPosetUpperBound Y x) ↔ BddAbove Y :=
  Iff.rfl

/-- Reflexive self-bound `{x} ≤ x` (`Definition 3` producer). -/
theorem isPosetUpperBound_singleton {X : Type u} [Preorder X] (x : X) :
    IsPosetUpperBound ({x} : Set X) x := by
  intro y hy
  rcases Set.mem_singleton_iff.mp hy with rfl
  exact le_refl y

/-- **Definition 4** (`main.tex:94`): A subset `Y ⊆ X` of a poset `X`
is *(upward) compatible* if every finite subset `F : Finset X` of `Y` has an upper bound in `X`.
Uses `F.val` membership directly to avoid `SetLike` / `Finset.coeEmb`'s classical dependency. -/
@[expose] def IsUpwardCompatible {X : Type u} [LE X] (Y : Set X) : Prop :=
  ∀ F : Finset X, { z : X | z ∈ F.val } ⊆ Y → ∃ x : X, IsPosetUpperBound { z : X | z ∈ F.val } x

@[simp]
theorem isUpwardCompatible_def {X : Type u} [LE X] (Y : Set X) :
    IsUpwardCompatible Y ↔
      ∀ F : Finset X,
        { z : X | z ∈ F.val } ⊆ Y → ∃ x : X, IsPosetUpperBound { z : X | z ∈ F.val } x :=
  Iff.rfl

/-- Bridge to `(↑F : Set X)` coercion and `BddAbove` for `Mathlib` interoperability. -/
theorem isUpwardCompatible_iff_finset_coe_bddAbove {X : Type u} [LE X] (Y : Set X) :
    IsUpwardCompatible Y ↔ ∀ F : Finset X, (↑F : Set X) ⊆ Y → BddAbove (↑F : Set X) :=
  Iff.rfl

/-- `∅` is upward compatible in `X` if and only if `X` is `Nonempty` (`0` `Classical.choice`). -/
@[constructive_zf]
theorem isUpwardCompatible_empty_iff_nonempty (X : Type u) [LE X] :
    IsUpwardCompatible (∅ : Set X) ↔ Nonempty X := by
  constructor
  · intro h
    have hemp : { z : X | z ∈ (∅ : Finset X).val } ⊆ (∅ : Set X) := fun _ hz =>
      False.elim (Multiset.notMem_zero _ hz)
    rcases h ∅ hemp with ⟨x, _⟩
    exact ⟨x⟩
  · rintro ⟨x₀⟩ F hF
    refine ⟨x₀, fun y hy => ?_⟩
    exact False.elim (hF hy)

/-- Any upward-compatible subset of `X` witnesses `Nonempty X` via `F = ∅`
(`0` `Classical.choice`). -/
@[constructive_zf]
theorem IsUpwardCompatible.nonempty {X : Type u} [LE X] {Y : Set X}
    (hY : IsUpwardCompatible Y) : Nonempty X := by
  have hemp : { z : X | z ∈ (∅ : Finset X).val } ⊆ Y := fun _ hz =>
    False.elim (Multiset.notMem_zero _ hz)
  rcases hY ∅ hemp with ⟨x, _⟩
  exact ⟨x⟩

private theorem list_chain_has_max {X : Type u} [Preorder X] {Y : Set X}
    (hY : IsPosetChain Y) :
    ∀ L : List X, L ≠ [] → (∀ z ∈ L, z ∈ Y) → ∃ m ∈ L, ∀ z ∈ L, z ≤ m
  | [], hne, _ => False.elim (hne rfl)
  | [a], _, _ => ⟨a, List.mem_singleton.mpr rfl, fun z hz => by
      rcases List.mem_singleton.mp hz with rfl
      exact le_refl z⟩
  | a :: b :: rest, _, hmem => by
      have hsub : ∀ z ∈ b :: rest, z ∈ Y := fun z hz =>
        hmem z (List.mem_cons_of_mem a hz)
      rcases list_chain_has_max hY (b :: rest) (List.cons_ne_nil b rest) hsub with
        ⟨m, hm_mem, hm_ub⟩
      have haY : a ∈ Y := hmem a List.mem_cons_self
      have hmY : m ∈ Y := hsub m hm_mem
      rcases hY haY hmY with ham | hma
      · refine ⟨m, List.mem_cons_of_mem a hm_mem, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ham
        · exact hm_ub z hz'
      · refine ⟨a, List.mem_cons_self, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact le_refl z
        · exact le_trans (hm_ub z hz') hma

/-- **Line 95 Observation** (`main.tex:95`, sharp repaired form with `[Nonempty X]`):
In any non-empty poset `X`, every chain `Y ⊆ X` is upward compatible.
Proved completely constructively (`0` `Classical.choice`). -/
@[constructive_zf]
theorem IsPosetChain.isUpwardCompatible {X : Type u} [Preorder X] [Nonempty X] {Y : Set X}
    (hY : IsPosetChain Y) : IsUpwardCompatible Y := by
  intro F hFY
  have hmem : ∀ z ∈ F.val, z ∈ Y := fun z hz => hFY hz
  have hub : ∃ x : X, ∀ y ∈ F.val, y ≤ x := by
    refine Quot.inductionOn F.val (fun L (hLY : ∀ z ∈ L, z ∈ Y) => ?_) hmem
    cases L with
    | nil =>
        rcases ‹Nonempty X› with ⟨x₀⟩
        exact ⟨x₀, fun _ hy => False.elim (List.not_mem_nil hy)⟩
    | cons a rest =>
        rcases list_chain_has_max hY (a :: rest) (List.cons_ne_nil a rest) hLY with
          ⟨u, _, hu⟩
        exact ⟨u, hu⟩
  rcases hub with ⟨u, hu⟩
  exact ⟨u, fun y hy => hu y hy⟩

/-- **Definition 5** (`main.tex:98`): An element `x : X` of a poset `X` is *maximal* if there is
no `y : X` with `x < y`. -/
@[expose] def IsMaximalElem {X : Type u} [LT X] (x : X) : Prop :=
  ¬ ∃ y : X, x < y

@[simp]
theorem isMaximalElem_def {X : Type u} [LT X] (x : X) :
    IsMaximalElem x ↔ ¬ ∃ y : X, x < y :=
  Iff.rfl

/-- `Mathlib`'s `IsMax x` implies `IsMaximalElem x` (choice-free). -/
theorem IsMax.isMaximalElem {X : Type u} [Preorder X] {x : X} (hx : IsMax x) :
    IsMaximalElem x := by
  rintro ⟨y, hxy⟩
  exact not_le_of_gt hxy (hx (le_of_lt hxy))

/-- Over classical logic (`ExcludedMiddle`), `IsMaximalElem x` is equivalent to `IsMax x` on any
poset. -/
theorem isMaximalElem_iff_isMax_of_em {X : Type u} [PartialOrder X]
    (hem : ∀ P : Prop, P ∨ ¬ P) (x : X) :
    IsMaximalElem x ↔ IsMax x := by
  refine ⟨fun hx y hxy => ?_, IsMax.isMaximalElem⟩
  rcases hem (y ≤ x) with hyx | hnyx
  · exact hyx
  · exact False.elim (hx ⟨y, lt_of_le_not_ge hxy hnyx⟩)

/-! ### Section 1 & Section 2 Set-Theoretic Principles and Constructive Selectors -/

/-- **Zorn's Lemma (`ZL`)** (`main.tex:100`), an independent set-theoretic axiom over ZF:
Every poset in which every chain has an upper bound contains a maximal element. -/
@[expose] def ZornPrinciple : Prop :=
  ∀ (X : Type u) [PartialOrder X],
    (∀ Y : Set X, IsPosetChain Y → ∃ x : X, IsPosetUpperBound Y x) →
      ∃ m : X, IsMaximalElem m

/-- **Weak Zorn's Lemma (`WZL`)** (`main.tex:102`, sharp repaired set-theoretic axiom over ZF for
non-empty posets `X`): Every non-empty poset in which every upward-compatible subset has an upper
bound contains a maximal element. -/
@[expose] def WeakZornPrinciple : Prop :=
  ∀ (X : Type u) [PartialOrder X] [Nonempty X],
    (∀ Y : Set X, IsUpwardCompatible Y → ∃ x : X, IsPosetUpperBound Y x) →
      ∃ m : X, IsMaximalElem m

/-- **Maximal Ideal Theorem (`MIT`)** (`main.tex:60`), an independent set-theoretic axiom over ZF:
Every nontrivial commutative ring `R` has a maximal ideal. -/
@[expose] def MaximalIdealPrinciple : Prop :=
  ∀ (R : Type u) [CommRing R] [Nontrivial R], ∃ M : Ideal R, M.IsMaximal

/-- A **partial choice graph** for a family `(A i)_{i : I}` (`main.tex:110`): a functional graph
`G ⊆ Σ i, A i` representing a partial function `f` with `dom(f) ⊆ I` and `f(i) ∈ A i`. -/
structure PartialChoiceGraph {I : Type u} (A : I → Type v) where
  /-- Underlying set of pairs `⟨i, a⟩` in the partial choice graph. -/
  graph : Set (Sigma A)
  /-- Single-valuedness: each `i : I` is paired with at most one `a : A i`. -/
  singleValued : ∀ ⦃i : I⦄ ⦃a b : A i⦄, ⟨i, a⟩ ∈ graph → ⟨i, b⟩ ∈ graph → a = b

namespace PartialChoiceGraph

/-- Domain `dom(f) ⊆ I` of a partial choice graph (`main.tex:110`). -/
@[expose] def dom {I : Type u} {A : I → Type v} (f : PartialChoiceGraph A) : Set I :=
  { i : I | ∃ a : A i, ⟨i, a⟩ ∈ f.graph }

@[ext]
theorem ext {I : Type u} {A : I → Type v} {f g : PartialChoiceGraph A}
    (h : f.graph = g.graph) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance instPartialOrderPartialChoiceGraph {I : Type u} {A : I → Type v} :
    PartialOrder (PartialChoiceGraph A) where
  le f g := f.graph ⊆ g.graph
  le_refl f := Set.Subset.refl f.graph
  le_trans _ _ _ hfg hgh := Set.Subset.trans hfg hgh
  le_antisymm _ _ hfg hgf := ext (Set.Subset.antisymm hfg hgf)

/-- Inclusion order on `PartialChoiceGraph A` matches domain inclusion plus agreement on `dom(f)`
(`main.tex:110`: `f ≤ g ↔ dom(f) ⊆ dom(g) ∧ g|_{dom(f)} = f`). -/
theorem le_iff_dom_subset_and_agree {I : Type u} {A : I → Type v}
    (f g : PartialChoiceGraph A) :
    f ≤ g ↔
      f.dom ⊆ g.dom ∧
        ∀ ⦃i : I⦄ ⦃a b : A i⦄, ⟨i, a⟩ ∈ f.graph → ⟨i, b⟩ ∈ g.graph → a = b := by
  constructor
  · intro hfg
    refine ⟨fun i ⟨a, ha⟩ => ⟨a, hfg ha⟩, fun i a b haf hbg => ?_⟩
    exact g.singleValued (hfg haf) hbg
  · rintro ⟨hdom, hagree⟩ ⟨i, a⟩ haf
    rcases hdom ⟨a, haf⟩ with ⟨b, hbg⟩
    obtain rfl := hagree haf hbg
    exact hbg

/-- The empty partial choice graph (`∅`). -/
@[expose] def empty {I : Type u} (A : I → Type v) : PartialChoiceGraph A where
  graph := ∅
  singleValued := fun _ _ _ ha => False.elim ha

@[simp]
theorem graph_empty {I : Type u} (A : I → Type v) : (empty A).graph = ∅ := rfl

/-- A partial choice graph `f` is a **total (full) choice graph** if `dom(f) = Set.univ`
(`∀ i : I, ∃ a : A i, ⟨i, a⟩ ∈ f.graph`). -/
@[expose] def IsTotal {I : Type u} {A : I → Type v} (f : PartialChoiceGraph A) : Prop :=
  ∀ i : I, i ∈ f.dom

/-- Total choice graph constructed directly from an explicit choice function `c : ∀ i, A i`. -/
@[expose] def ofChoiceFn {I : Type u} {A : I → Type v} (c : ∀ i : I, A i) :
    PartialChoiceGraph A where
  graph := { p : Sigma A | p.2 = c p.1 }
  singleValued := by
    intro i a b ha hb
    exact ha.trans hb.symm

@[simp]
theorem graph_ofChoiceFn {I : Type u} {A : I → Type v} (c : ∀ i : I, A i) :
    (ofChoiceFn c).graph = { p : Sigma A | p.2 = c p.1 } := rfl

theorem isTotal_ofChoiceFn {I : Type u} {A : I → Type v} (c : ∀ i : I, A i) :
    (ofChoiceFn c).IsTotal :=
  fun i => ⟨c i, rfl⟩

end PartialChoiceGraph

/-- **Set-theoretic Axiom of Choice (`AC` via functional graphs in ZF)** (`main.tex:64, 110–112`),
an independent set-theoretic axiom over ZF: Every family `(A i)_{i : I}` of non-empty sets/types
admits a total choice graph. -/
@[expose] def ChoiceGraphPrinciple : Prop :=
  ∀ {I : Type u} (A : I → Type u),
    (∀ i : I, Nonempty (A i)) → ∃ f : PartialChoiceGraph A, f.IsTotal

/-- **Axiom of Choice (`AC` for set-indexed families `A : I → Set U`)** (`main.tex:64` verbatim),
an independent set-theoretic axiom over ZF: For every family `(A_i)_{i ∈ I}` of non-empty sets
`A i ⊆ U`, there exists a function `f : I → ⋃ i, A i` such that `(f i : U) ∈ A i` for every `i`. -/
@[expose] def SetFamilyChoicePrinciple : Prop :=
  ∀ {I U : Type u} (A : I → Set U),
    (∀ i : I, (A i).Nonempty) →
      ∃ f : I → ↥(⋃ i : I, A i), ∀ i : I, (f i : U) ∈ A i

/-- **Dependent Axiom of Choice (`AC` for type families `A : I → Type u`)**, an independent
set-theoretic axiom over ZF: Every family of non-empty types admits a choice function. -/
@[expose] def DependentChoicePrinciple : Prop :=
  ∀ {I : Type u} (A : I → Type u), (∀ i : I, Nonempty (A i)) → Nonempty (∀ i : I, A i)

/-- Equivalence between `DependentChoicePrinciple` and `SetFamilyChoicePrinciple` (`0`
`Classical.choice`). -/
@[constructive_zf]
theorem dependentChoice_iff_setFamilyChoice :
    DependentChoicePrinciple.{u} ↔ SetFamilyChoicePrinciple.{u} := by
  constructor
  · intro hDC I U A hne
    rcases hDC (fun i : I => { u : U // u ∈ A i }) (fun i => by
      rcases hne i with ⟨u, hu⟩
      exact ⟨⟨u, hu⟩⟩) with ⟨g⟩
    exact ⟨fun i => ⟨(g i).1, Set.mem_iUnion.mpr ⟨i, (g i).2⟩⟩, fun i => (g i).2⟩
  · intro hSC I A hne
    let B : I → Set (Sigma A) := fun i => { p : Sigma A | ∃ a : A i, p = ⟨i, a⟩ }
    have hBne : ∀ i : I, (B i).Nonempty := by
      intro i
      rcases hne i with ⟨a⟩
      exact ⟨⟨i, a⟩, a, rfl⟩
    rcases hSC B hBne with ⟨f, hf⟩
    refine ⟨fun i => ?_⟩
    have hi : (f i).1.1 = i := by
      rcases hf i with ⟨a, ha⟩
      exact congrArg Sigma.fst ha
    exact hi ▸ (f i).1.2

/-- Every `DependentChoicePrinciple` yields `ChoiceGraphPrinciple` (`0` `Classical.choice`). -/
@[constructive_zf]
theorem dependentChoice_implies_choiceGraph :
    DependentChoicePrinciple.{u} → ChoiceGraphPrinciple.{u} := by
  intro hDC I A hne
  rcases hDC A hne with ⟨c⟩
  exact ⟨PartialChoiceGraph.ofChoiceFn c, PartialChoiceGraph.isTotal_ofChoiceFn c⟩

/-- Constructive `Type`-level **Choice Selector** operator (`Type (u + 1)`). -/
@[expose] def ChoiceSelector : Type (u + 1) :=
  ∀ {I : Type u} (A : I → Type u), (∀ i : I, Nonempty (A i)) → ∀ i : I, A i

/-- Constructive `Type`-level **Zorn Selector** operator (`Type (u + 1)`). -/
@[expose] def ZornSelector : Type (u + 1) :=
  ∀ (X : Type u) [PartialOrder X],
    (∀ Y : Set X, IsPosetChain Y → ∃ x : X, IsPosetUpperBound Y x) →
      { m : X // IsMax m }

/-- Constructive `Type`-level **Weak Zorn Selector** operator (`Type (u + 1)`). -/
@[expose] def WeakZornSelector : Type (u + 1) :=
  ∀ (X : Type u) [PartialOrder X] [Nonempty X],
    (∀ Y : Set X, IsUpwardCompatible Y → ∃ x : X, IsPosetUpperBound Y x) →
      { m : X // IsMax m }

/-- Constructive `Type`-level **Maximal Ideal Selector** operator (`Type (u + 1)`). -/
@[expose] def MaximalIdealSelector : Type (u + 1) :=
  ∀ (R : Type u) [CommRing R] [Nontrivial R], { M : Ideal R // M.IsMaximal }

/-! ### Choice-Free Helper: Finite Subsets Without `DecidableEq` via `ExcludedMiddle` -/

/-- Over classical first-order logic (`ExcludedMiddle`, `0` `Classical.choice`), every list
`L : List α` admits a `Finset α` with the exact same elements, without `[DecidableEq α]`. -/
@[constructive_zf]
theorem exists_finset_of_list_of_em {α : Type u} (hem : ∀ P : Prop, P ∨ ¬ P) :
    ∀ L : List α, ∃ F : Finset α, ∀ x : α, x ∈ F.val ↔ x ∈ L
  | [] => ⟨∅, fun x => ⟨fun hx => False.elim (Multiset.notMem_zero x hx),
      fun hx => False.elim (List.not_mem_nil hx)⟩⟩
  | a :: rest => by
      rcases exists_finset_of_list_of_em hem rest with ⟨F, hF⟩
      rcases hem (a ∈ F.val) with ha | hna
      · refine ⟨F, fun x => ?_⟩
        rw [List.mem_cons, ← hF x]
        exact ⟨fun hx => Or.inr hx, fun h => h.elim (fun hxa => hxa ▸ ha) id⟩
      · refine ⟨⟨a ::ₘ F.val, Multiset.nodup_cons.mpr ⟨hna, F.nodup⟩⟩, fun x => ?_⟩
        simp only [Multiset.mem_cons, List.mem_cons]
        exact or_congr_right (hF x)

/-- Over classical logic (`ExcludedMiddle`, `0` `Classical.choice`), any two elements `x, y ∈ Y`
of an upward-compatible subset `Y ⊆ X` admit a common upper bound in `X`. -/
@[constructive_zf]
theorem IsUpwardCompatible.exists_upperBound_pair_of_em {X : Type u} [LE X]
    (hem : ∀ P : Prop, P ∨ ¬ P) {Y : Set X} (hY : IsUpwardCompatible Y)
    {x y : X} (hx : x ∈ Y) (hy : y ∈ Y) :
    ∃ u : X, x ≤ u ∧ y ≤ u := by
  rcases exists_finset_of_list_of_em hem [x, y] with ⟨F, hF⟩
  have hFY : { z : X | z ∈ F.val } ⊆ Y := by
    intro z hz
    rcases List.mem_cons.mp ((hF z).mp hz) with rfl | hz'
    · exact hx
    · rcases List.mem_singleton.mp hz' with rfl
      exact hy
  rcases hY F hFY with ⟨u, hu⟩
  exact ⟨u,
    hu ((hF x).mpr List.mem_cons_self),
    hu ((hF y).mpr (List.mem_cons_of_mem x (List.mem_singleton.mpr rfl)))⟩

/-! ### Line 104 (`ZL ⇒ WZL`) & Proposition 6 (`main.tex:106`) -/

/-- **Line 104 (`ZL ⇒ WZL`)** (`main.tex:104`): Zorn's Lemma implies Weak Zorn's Lemma.
Proved completely constructively (`0` `Classical.choice`, not even `ExcludedMiddle`). -/
@[constructive_zf]
theorem zorn_implies_weakZorn : ZornPrinciple.{u} → WeakZornPrinciple.{u} := by
  intro hZL X _ _ hcompat
  exact hZL X (fun Y hchain => hcompat Y hchain.isUpwardCompatible)

/-- Computable witness-to-witness reduction `ZornSelector → WeakZornSelector` (`0`
`Classical.choice`). -/
@[constructive_zf]
def zornSelectorToWeakZornSelector (zornSel : ZornSelector.{u}) : WeakZornSelector.{u} :=
  fun X _ _ hcompat => zornSel X (fun Y hchain => hcompat Y hchain.isUpwardCompatible)

/-- **Proposition 6(i) (`WZL ⇒ AC`)** (`main.tex:106–112`, ZF choice-free):
In ZF (classical logic `hem` without `Classical.choice`), Weak Zorn's Lemma implies the Axiom of
Choice (`ChoiceGraphPrinciple`), proved via the poset of partial choice graphs ordered by
inclusion (`⋃_{f ∈ Y} f` for compatible `Y`, extending a non-total `f` by `f ∪ {(i, a)}`). -/
@[constructive_zf]
theorem prop_wzl_implies_choiceGraph_zf (hem : ∀ P : Prop, P ∨ ¬ P) :
    WeakZornPrinciple.{u} → ChoiceGraphPrinciple.{u} := by
  intro hWZL I A hne
  have : Nonempty (PartialChoiceGraph A) := ⟨PartialChoiceGraph.empty A⟩
  have hcompat_ub :
      ∀ Y : Set (PartialChoiceGraph A),
        IsUpwardCompatible Y → ∃ u : PartialChoiceGraph A, IsPosetUpperBound Y u := by
    intro Y hY
    refine ⟨{
      graph := { p : Sigma A | ∃ f ∈ Y, p ∈ f.graph }
      singleValued := ?_
    }, fun f hf p hp => ⟨f, hf, hp⟩⟩
    intro i a b ⟨f, hfY, haf⟩ ⟨g, hgY, hbg⟩
    rcases hY.exists_upperBound_pair_of_em hem hfY hgY with ⟨h, hfh, hgh⟩
    exact h.singleValued (hfh haf) (hgh hbg)
  rcases hWZL (PartialChoiceGraph A) hcompat_ub with ⟨f, hfmax⟩
  refine ⟨f, fun i => ?_⟩
  rcases hem (i ∈ f.dom) with hi | hni
  · exact hi
  · rcases hne i with ⟨a⟩
    let g : PartialChoiceGraph A := {
      graph := insert ⟨i, a⟩ f.graph
      singleValued := by
        intro j x y hxj hyj
        rcases Set.mem_insert_iff.mp hxj with hxj_eq | hxj_f
        · cases hxj_eq
          rcases Set.mem_insert_iff.mp hyj with hyj_eq | hyj_f
          · exact (eq_of_heq (Sigma.mk.inj_iff.mp hyj_eq).2).symm
          · exact False.elim (hni ⟨y, hyj_f⟩)
        · rcases Set.mem_insert_iff.mp hyj with hyj_eq | hyj_f
          · cases hyj_eq
            exact False.elim (hni ⟨x, hxj_f⟩)
          · exact f.singleValued hxj_f hyj_f
    }
    have hfg_le : f ≤ g := fun p hp => Set.mem_insert_of_mem ⟨i, a⟩ hp
    have hgf_not_le : ¬ g ≤ f := by
      intro hgf
      exact hni ⟨a, hgf (Set.mem_insert ⟨i, a⟩ f.graph)⟩
    exact False.elim (hfmax ⟨g, lt_of_le_not_ge hfg_le hgf_not_le⟩)

/-- **Proposition 6(ii) (`WZL ⇒ ZL`)** (`main.tex:106, 114`, ZF choice-free):
In ZF (classical logic `hem` without `Classical.choice`), Weak Zorn's Lemma implies Zorn's Lemma,
proved by applying `WZL` to the poset `PosetChain X` of chains in `X` ordered by inclusion. -/
@[constructive_zf]
theorem prop_wzl_implies_zorn_zf (hem : ∀ P : Prop, P ∨ ¬ P) :
    WeakZornPrinciple.{u} → ZornPrinciple.{u} := by
  intro hWZL X _ hchains
  have : Nonempty (PosetChain X) := ⟨PosetChain.empty X⟩
  have hC_compat :
      ∀ D : Set (PosetChain X),
        IsUpwardCompatible D → ∃ e : PosetChain X, IsPosetUpperBound D e := by
    intro D hD
    refine ⟨⟨{ x : X | ∃ c ∈ D, x ∈ c.carrier }, ?_⟩,
      fun c hcD x hxc => ⟨c, hcD, hxc⟩⟩
    intro x ⟨c, hcD, hxc⟩ y ⟨d, hdD, hyd⟩
    rcases hD.exists_upperBound_pair_of_em hem hcD hdD with ⟨u, hcu, hdu⟩
    exact u.isChain (hcu hxc) (hdu hyd)
  rcases hWZL (PosetChain X) hC_compat with ⟨cMax, hcMax⟩
  rcases hchains cMax.carrier cMax.isChain with ⟨x, hx_ub⟩
  refine ⟨x, ?_⟩
  rintro ⟨y, hxy⟩
  have hchain_ext : IsPosetChain (insert y (insert x cMax.carrier)) := by
    intro a ha b hb
    rcases Set.mem_insert_iff.mp ha with rfl | ha'
    · rcases Set.mem_insert_iff.mp hb with rfl | hb'
      · exact Or.inl (le_refl _)
      · rcases Set.mem_insert_iff.mp hb' with rfl | hb_c
        · exact Or.inr (le_of_lt hxy)
        · exact Or.inr (le_trans (hx_ub hb_c) (le_of_lt hxy))
    · rcases Set.mem_insert_iff.mp ha' with rfl | ha_c
      · rcases Set.mem_insert_iff.mp hb with rfl | hb'
        · exact Or.inl (le_of_lt hxy)
        · rcases Set.mem_insert_iff.mp hb' with rfl | hb_c
          · exact Or.inl (le_refl _)
          · exact Or.inr (hx_ub hb_c)
      · rcases Set.mem_insert_iff.mp hb with rfl | hb'
        · exact Or.inl (le_trans (hx_ub ha_c) (le_of_lt hxy))
        · rcases Set.mem_insert_iff.mp hb' with rfl | hb_c
          · exact Or.inl (hx_ub ha_c)
          · exact cMax.isChain ha_c hb_c
  let cExt : PosetChain X := ⟨insert y (insert x cMax.carrier), hchain_ext⟩
  have hle : cMax ≤ cExt := fun z hz =>
    Set.mem_insert_of_mem y (Set.mem_insert_of_mem x hz)
  have hnle : ¬ cExt ≤ cMax := by
    intro hsub
    have hy_in : y ∈ cMax.carrier := hsub (Set.mem_insert y (insert x cMax.carrier))
    exact not_le_of_gt hxy (hx_ub hy_in)
  exact hcMax ⟨cExt, lt_of_le_not_ge hle hnle⟩

/-- **Combined Proposition 6** (`main.tex:106`, ZF choice-free):
`(i)` `WZL ⇒ AC` (`ChoiceGraphPrinciple`) and `(ii)` `WZL ⇒ ZL` (`ZornPrinciple`). -/
@[constructive_zf]
theorem prop_wzl_zf (hem : ∀ P : Prop, P ∨ ¬ P) :
    (WeakZornPrinciple.{u} → ChoiceGraphPrinciple.{u}) ∧
      (WeakZornPrinciple.{u} → ZornPrinciple.{u}) :=
  ⟨prop_wzl_implies_choiceGraph_zf hem, prop_wzl_implies_zorn_zf hem⟩

/-- **ZF Equivalence `WZL ↔ ZL`** (`main.tex:104–106`, `0` `Classical.choice`):
Over classical first-order logic (`hem`), `WeakZornPrinciple` and `ZornPrinciple` are equivalent. -/
@[constructive_zf]
theorem weakZorn_iff_zorn_zf (hem : ∀ P : Prop, P ∨ ¬ P) :
    WeakZornPrinciple.{u} ↔ ZornPrinciple.{u} :=
  ⟨prop_wzl_implies_zorn_zf hem, zorn_implies_weakZorn⟩

/-! ### Diaconescu (`AC ⇒ EM`), Bourbaki–Witt (`AC ⇒ ZL`), and `WZL ⇒ MIT` (`0` Choice) -/

/-- **Diaconescu's Theorem**: `DependentChoicePrinciple` implies Excluded Middle
(`∀ P : Prop, P ∨ ¬ P`), proved using `propext` + `Quot.sound` alone (`0` `Classical.choice`). -/
@[constructive_zf]
theorem diaconescu_em_of_dependentChoice
    (hAC : DependentChoicePrinciple.{u}) : ∀ P : Prop, P ∨ ¬ P := by
  intro P
  let U : Set (ULift.{u} Bool) := { b | b.down = true ∨ P }
  let V : Set (ULift.{u} Bool) := { b | b.down = false ∨ P }
  let Idx : Type u := { S : Set (ULift.{u} Bool) // S = U ∨ S = V }
  have hne : ∀ s : Idx, Nonempty { b : ULift.{u} Bool // b ∈ s.1 } := by
    rintro ⟨S, rfl | rfl⟩
    · exact ⟨⟨ULift.up true, Or.inl rfl⟩⟩
    · exact ⟨⟨ULift.up false, Or.inl rfl⟩⟩
  rcases hAC (fun s : Idx => { b : ULift.{u} Bool // b ∈ s.1 }) hne with ⟨f⟩
  let uIdx : Idx := ⟨U, Or.inl rfl⟩
  let vIdx : Idx := ⟨V, Or.inr rfl⟩
  let bu := (f uIdx).1.down
  let bv := (f vIdx).1.down
  have hbu : bu = true ∨ P := (f uIdx).2
  have hbv : bv = false ∨ P := (f vIdx).2
  cases h_u : bu
  · cases h_v : bv
    · rcases hbu with h_eq | hP
      · rw [h_u] at h_eq
        cases h_eq
      · exact Or.inl hP
    · right
      intro hP
      have hUV : U = V := by
        ext b
        exact ⟨fun _ => Or.inr hP, fun _ => Or.inr hP⟩
      have hIdx : uIdx = vIdx := Subtype.ext hUV
      have hval : bu = bv := congrArg (fun s => (f s).1.down) hIdx
      rw [h_u, h_v] at hval
      cases hval
  · cases h_v : bv
    · right
      intro hP
      have hUV : U = V := by
        ext b
        exact ⟨fun _ => Or.inr hP, fun _ => Or.inr hP⟩
      have hIdx : uIdx = vIdx := Subtype.ext hUV
      have hval : bu = bv := congrArg (fun s => (f s).1.down) hIdx
      rw [h_u, h_v] at hval
      cases hval
    · rcases hbv with h_eq | hP
      · rw [h_v] at h_eq
        cases h_eq
      · exact Or.inl hP

/-- Extracting a `Type`-level `Decidable P` oracle from an explicit `ChoiceSelector` (`0`
`Classical.choice`, via Diaconescu's theorem). -/
@[constructive_zf]
def choiceSelectorToDecidable (ch : ChoiceSelector.{u}) (P : Prop) : Decidable P :=
  let hem : P ∨ ¬ P :=
    diaconescu_em_of_dependentChoice (fun A hA => ⟨ch A hA⟩) P
  let B : Type u := { b : ULift.{u} Bool // (b.down = true ∧ P) ∨ (b.down = false ∧ ¬ P) }
  have hB : Nonempty B :=
    match hem with
    | Or.inl hP => ⟨⟨ULift.up true, Or.inl ⟨rfl, hP⟩⟩⟩
    | Or.inr hnP => ⟨⟨ULift.up false, Or.inr ⟨rfl, hnP⟩⟩⟩
  let picked : B := ch (fun _ : PUnit.{u + 1} => B) (fun _ => hB) PUnit.unit
  match hb : picked.1.down with
  | true =>
      isTrue <| by
        rcases picked.2 with ⟨_, hP⟩ | ⟨hf, _⟩
        · exact hP
        · rw [hb] at hf
          cases hf
  | false =>
      isFalse <| by
        rcases picked.2 with ⟨ht, _⟩ | ⟨_, hnP⟩
        · rw [hb] at ht
          cases ht
        · exact hnP

/-- Core Bourbaki–Witt fixed-point argument on `PosetChain X` (`0` `Classical.choice`),
factored so both `choiceSelectorToZornSelector` and `dependentChoice_implies_zorn` share it. -/
@[constructive_zf]
def bourbakiWittChainMaximal {X : Type u} [PartialOrder X]
    (hem : ∀ P : Prop, P ∨ ¬ P)
    (decStrict : ∀ c : PosetChain X,
      Decidable (Nonempty { y : X // ∀ z ∈ c.carrier, z < y }))
    (pickStrict : ∀ c : PosetChain X,
      Nonempty { y : X // ∀ z ∈ c.carrier, z < y } → { y : X // ∀ z ∈ c.carrier, z < y })
    (pickUb : ∀ c : PosetChain X, { u : X // IsPosetUpperBound c.carrier u }) :
    { m : X // IsMax m } := by
  let step (c : PosetChain X) : PosetChain X :=
    match decStrict c with
    | isTrue hne =>
        let y := pickStrict c hne
        ⟨insert y.1 c.carrier, by
          intro a ha b hb
          rcases Set.mem_insert_iff.mp ha with rfl | ha_c
          · rcases Set.mem_insert_iff.mp hb with rfl | hb_c
            · exact Or.inl (le_refl _)
            · exact Or.inr (le_of_lt (y.2 b hb_c))
          · rcases Set.mem_insert_iff.mp hb with rfl | hb_c
            · exact Or.inl (le_of_lt (y.2 a ha_c))
            · exact c.isChain ha_c hb_c⟩
    | isFalse _ => c
  have hstep_le : ∀ c : PosetChain X, c ≤ step c := by
    intro c
    dsimp only [step]
    cases decStrict c with
    | isTrue _ => exact fun z hz => Set.mem_insert_of_mem _ hz
    | isFalse _ => exact Set.Subset.refl c.carrier
  let unionChain (D : Set (PosetChain X)) (hD : IsPosetChain D) : PosetChain X :=
    ⟨{ x : X | ∃ c ∈ D, x ∈ c.carrier }, by
      intro x ⟨c, hcD, hxc⟩ y ⟨d, hdD, hyd⟩
      rcases hD hcD hdD with hcd | hdc
      · exact d.isChain (hcd hxc) hyd
      · exact c.isChain hxc (hdc hyd)⟩
  let IsTower (T : Set (PosetChain X)) : Prop :=
    (∀ c ∈ T, step c ∈ T) ∧
      ∀ D : Set (PosetChain X), D ⊆ T → ∀ hD : IsPosetChain D, unionChain D hD ∈ T
  let M : Set (PosetChain X) := { c : PosetChain X | ∀ T : Set (PosetChain X), IsTower T → c ∈ T }
  have hM_tower : IsTower M :=
    ⟨fun c hcM T hT => hT.1 c (hcM T hT),
     fun D hDM hD T hT => hT.2 D (fun c hcD => hDM hcD T hT) hD⟩
  let IsExtreme (a : PosetChain X) : Prop := a ∈ M ∧ ∀ c ∈ M, c < a → step c ≤ a
  have h_split : ∀ {a : PosetChain X}, IsExtreme a → ∀ c ∈ M, c ≤ a ∨ step a ≤ c := by
    intro a ha c hcM
    refine (hcM { z : PosetChain X | z ∈ M ∧ (z ≤ a ∨ step a ≤ z) } ⟨?_, ?_⟩).2
    · rintro z ⟨hzM, hza | haz⟩
      · refine ⟨hM_tower.1 z hzM, ?_⟩
        rcases hem (z = a) with rfl | hne
        · exact Or.inr (le_refl (step z))
        · exact Or.inl (ha.2 z hzM (lt_of_le_of_ne hza hne))
      · exact ⟨hM_tower.1 z hzM, Or.inr (le_trans haz (hstep_le z))⟩
    · intro D hD hchain
      refine ⟨hM_tower.2 D (fun z hz => (hD hz).1) hchain, ?_⟩
      rcases hem (∃ z ∈ D, step a ≤ z) with ⟨z, hzD, haz⟩ | hno
      · exact Or.inr (le_trans haz (fun x hx => ⟨z, hzD, hx⟩))
      · refine Or.inl ?_
        rintro x ⟨z, hzD, hxz⟩
        rcases (hD hzD).2 with hza | haz
        · exact hza hxz
        · exact False.elim (hno ⟨z, hzD, haz⟩)
  have hM_extreme : ∀ a ∈ M, IsExtreme a := by
    intro a haM
    refine haM { a : PosetChain X | IsExtreme a } ⟨?_, ?_⟩
    · intro b hb
      refine ⟨hM_tower.1 b hb.1, fun c hcM hcb => ?_⟩
      rcases h_split hb c hcM with hcb_le | hstep_le_c
      · rcases hem (c = b) with rfl | hne
        · exact le_refl (step c)
        · exact le_trans (hb.2 c hcM (lt_of_le_of_ne hcb_le hne)) (hstep_le b)
      · exact False.elim (not_le_of_gt hcb hstep_le_c)
    · intro D hDE hchain
      refine ⟨hM_tower.2 D (fun z hz => (hDE hz).1) hchain, fun c hcM hcu => ?_⟩
      rcases hem (∃ d ∈ D, c < d) with ⟨d, hdD, hcd⟩ | hno
      · exact le_trans ((hDE hdD).2 c hcM hcd) (fun x hx => ⟨d, hdD, hx⟩)
      · have hall : ∀ d ∈ D, d ≤ c := by
          intro d hdD
          rcases h_split (hDE hdD) c hcM with hcd | hstep_d_le_c
          · rcases hem (c = d) with rfl | hne
            · exact le_refl c
            · exact False.elim (hno ⟨d, hdD, lt_of_le_of_ne hcd hne⟩)
          · exact le_trans (hstep_le d) hstep_d_le_c
        have hu_le_c : unionChain D hchain ≤ c := fun x ⟨d, hdD, hxd⟩ => hall d hdD hxd
        exact False.elim (not_le_of_gt hcu hu_le_c)
  have hM_chain : IsPosetChain M := by
    intro a haM b hbM
    rcases h_split (hM_extreme a haM) b hbM with hba | hab
    · exact Or.inr hba
    · exact Or.inl (le_trans (hstep_le a) hab)
  let cTop : PosetChain X := unionChain M hM_chain
  have hcTop_M : cTop ∈ M := hM_tower.2 M (Set.Subset.refl M) hM_chain
  have hstep_cTop_M : step cTop ∈ M := hM_tower.1 cTop hcTop_M
  have hstep_le_cTop : step cTop ≤ cTop := fun x hx => ⟨step cTop, hstep_cTop_M, hx⟩
  have hstep_eq : step cTop = cTop := le_antisymm hstep_le_cTop (hstep_le cTop)
  have hno_strict : ¬ Nonempty { y : X // ∀ z ∈ cTop.carrier, z < y } := by
    intro hne
    cases hdec : decStrict cTop with
    | isFalse hfalse => exact hfalse hne
    | isTrue htrue =>
        let y := pickStrict cTop htrue
        have hy_mem : y.1 ∈ (step cTop).carrier := by
          dsimp only [step]
          rw [hdec]
          exact Set.mem_insert y.1 cTop.carrier
        rw [hstep_eq] at hy_mem
        exact lt_irrefl y.1 (y.2 y.1 hy_mem)
  let uPick := pickUb cTop
  refine ⟨uPick.1, fun v huv => ?_⟩
  rcases hem (v ≤ uPick.1) with hvu | hnvu
  · exact hvu
  · have hlt : uPick.1 < v := lt_of_le_not_ge huv hnvu
    exact False.elim (hno_strict ⟨⟨v, fun z hz => lt_of_le_of_lt (uPick.2 hz) hlt⟩⟩)

/-- **Bourbaki–Witt Reduction `ChoiceSelector → ZornSelector`** (`0` `Classical.choice`):
Constructs an explicit Zorn maximal-element selector from an explicit `ChoiceSelector` via the
Bourbaki–Witt tower of chains ordered by inclusion. -/
@[constructive_zf]
def choiceSelectorToZornSelector (ch : ChoiceSelector.{u}) : ZornSelector.{u} := by
  intro X _ hchains
  have hem : ∀ P : Prop, P ∨ ¬ P :=
    diaconescu_em_of_dependentChoice (fun A hA => ⟨ch A hA⟩)
  exact bourbakiWittChainMaximal hem
    (fun c => choiceSelectorToDecidable ch (Nonempty { y : X // ∀ z ∈ c.carrier, z < y }))
    (fun c hne =>
      ch (fun _ : PUnit.{u + 1} => { y : X // ∀ z ∈ c.carrier, z < y }) (fun _ => hne) PUnit.unit)
    (fun c =>
      ch (fun d : PosetChain X => { u : X // IsPosetUpperBound d.carrier u })
        (fun d => by
          rcases hchains d.carrier d.isChain with ⟨u, hu⟩
          exact ⟨⟨u, hu⟩⟩) c)

/-- **Bourbaki–Witt (`AC ⇒ ZL`)** (`main.tex:62–66`, `0` `Classical.choice`):
`DependentChoicePrinciple` implies `ZornPrinciple`. -/
@[constructive_zf]
theorem dependentChoice_implies_zorn :
    DependentChoicePrinciple.{u} → ZornPrinciple.{u} := by
  intro hDC X _ hchains
  have hem : ∀ P : Prop, P ∨ ¬ P := diaconescu_em_of_dependentChoice hDC
  let StrictUb (c : PosetChain X) : Type u := { y : X // ∀ z ∈ c.carrier, z < y }
  let BoolTag (c : PosetChain X) : Type u :=
    { b : ULift.{u} Bool //
      (b.down = true ∧ Nonempty (StrictUb c)) ∨ (b.down = false ∧ ¬ Nonempty (StrictUb c)) }
  have hTagNe : ∀ c : PosetChain X, Nonempty (BoolTag c) := by
    intro c
    rcases hem (Nonempty (StrictUb c)) with hne | hnne
    · exact ⟨⟨ULift.up true, Or.inl ⟨rfl, hne⟩⟩⟩
    · exact ⟨⟨ULift.up false, Or.inr ⟨rfl, hnne⟩⟩⟩
  rcases hDC BoolTag hTagNe with ⟨tagFn⟩
  let InhChain : Type u := { c : PosetChain X // Nonempty (StrictUb c) }
  rcases hDC (fun s : InhChain => StrictUb s.1) (fun s => s.2) with ⟨strictFn⟩
  rcases hDC (fun c : PosetChain X => { u : X // IsPosetUpperBound c.carrier u }) (fun c => by
    rcases hchains c.carrier c.isChain with ⟨u, hu⟩
    exact ⟨⟨u, hu⟩⟩) with ⟨ubFn⟩
  let decStrict : ∀ c : PosetChain X, Decidable (Nonempty (StrictUb c)) := fun c =>
    match hb : (tagFn c).1.down with
    | true =>
        isTrue <| by
          rcases (tagFn c).2 with ⟨_, hne⟩ | ⟨hf, _⟩
          · exact hne
          · rw [hb] at hf
            cases hf
    | false =>
        isFalse <| by
          rcases (tagFn c).2 with ⟨ht, _⟩ | ⟨_, hnne⟩
          · rw [hb] at ht
            cases ht
          · exact hnne
  let res := bourbakiWittChainMaximal hem decStrict (fun c hne => strictFn ⟨c, hne⟩) ubFn
  exact ⟨res.1, IsMax.isMaximalElem res.2⟩

/-- Helper (`0` `Classical.choice`): For an upward-compatible family `Y` of proper ideals of a
commutative ring `R`, `Ideal.span (⋃ I ∈ Y, I.1)` remains a proper ideal. -/
@[constructive_zf]
theorem properIdeal_span_biUnion_proper {R : Type u} [CommRing R]
    (hem : ∀ P : Prop, P ∨ ¬ P)
    {Y : Set { I : Ideal R // (1 : R) ∉ I }} (hY : IsUpwardCompatible Y) :
    (1 : R) ∉ Ideal.span (⋃ I ∈ Y, (I.1 : Set R)) := by
  intro h1
  have hlist : ∀ x ∈ Ideal.span (⋃ I ∈ Y, (I.1 : Set R)),
      ∃ L : List { I : Ideal R // (1 : R) ∉ I },
        (∀ K ∈ L, K ∈ Y) ∧ x ∈ Ideal.span (⋃ K ∈ L, (K.1 : Set R)) := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro z hz
      rcases Set.mem_iUnion₂.mp hz with ⟨I, hIY, hzI⟩
      refine ⟨[I], ?_, Ideal.subset_span ?_⟩
      · intro K hK
        rcases List.mem_singleton.mp hK with rfl
        exact hIY
      · exact Set.mem_iUnion₂.mpr ⟨I, List.mem_singleton.mpr rfl, hzI⟩
    · exact ⟨[], fun _ hK => False.elim (List.not_mem_nil hK), Submodule.zero_mem _⟩
    · rintro a b _ _ ⟨L₁, hL₁Y, ha⟩ ⟨L₂, hL₂Y, hb⟩
      refine ⟨L₁ ++ L₂, ?_, ?_⟩
      · intro K hK
        rcases List.mem_append.mp hK with h1' | h2'
        · exact hL₁Y K h1'
        · exact hL₂Y K h2'
      · have hsub₁ : Ideal.span (⋃ K ∈ L₁, (K.1 : Set R)) ≤
            Ideal.span (⋃ K ∈ L₁ ++ L₂, (K.1 : Set R)) :=
          Ideal.span_mono fun z hz => by
            rcases Set.mem_iUnion₂.mp hz with ⟨K, hKL, hzK⟩
            exact Set.mem_iUnion₂.mpr ⟨K, List.mem_append_left L₂ hKL, hzK⟩
        have hsub₂ : Ideal.span (⋃ K ∈ L₂, (K.1 : Set R)) ≤
            Ideal.span (⋃ K ∈ L₁ ++ L₂, (K.1 : Set R)) :=
          Ideal.span_mono fun z hz => by
            rcases Set.mem_iUnion₂.mp hz with ⟨K, hKL, hzK⟩
            exact Set.mem_iUnion₂.mpr ⟨K, List.mem_append_right L₁ hKL, hzK⟩
        exact Submodule.add_mem _ (hsub₁ ha) (hsub₂ hb)
    · rintro r a _ ⟨L, hLY, ha⟩
      exact ⟨L, hLY, Submodule.smul_mem _ r ha⟩
  rcases hlist 1 h1 with ⟨L, hLY, h1L⟩
  rcases exists_finset_of_list_of_em hem L with ⟨F, hF⟩
  rcases hY F (fun K hKF => hLY K ((hF K).mp hKF)) with ⟨B, hB⟩
  have hspan_le : Ideal.span (⋃ K ∈ L, (K.1 : Set R)) ≤ B.1 := by
    rw [Ideal.span_le]
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨K, hKL, hzK⟩
    exact hB ((hF K).mpr hKL) hzK
  exact B.2 (hspan_le h1L)

/-- **Section 1 & Section 2 (`WZL ⇒ MIT`, `main.tex:62, 118`, ZF choice-free)**:
In ZF (classical logic `hem` without `Classical.choice`), Weak Zorn's Lemma directly implies the
Maximal Ideal Theorem (`MaximalIdealPrinciple`), proved via the poset of proper ideals of `R`
ordered by inclusion (matching the remark on `main.tex:118`). -/
@[constructive_zf]
theorem weakZorn_implies_maximalIdeal_zf (hem : ∀ P : Prop, P ∨ ¬ P) :
    WeakZornPrinciple.{u} → MaximalIdealPrinciple.{u} := by
  intro hWZL R _ _
  let ProperIdeal := { I : Ideal R // (1 : R) ∉ I }
  have hbot : (1 : R) ∉ (⊥ : Ideal R) := fun h1 => one_ne_zero (Ideal.mem_bot.mp h1)
  have : Nonempty ProperIdeal := ⟨⟨⊥, hbot⟩⟩
  have hcompat_ub :
      ∀ Y : Set ProperIdeal,
        IsUpwardCompatible Y → ∃ J : ProperIdeal, IsPosetUpperBound Y J := by
    intro Y hY
    exact ⟨⟨Ideal.span (⋃ I ∈ Y, (I.1 : Set R)), properIdeal_span_biUnion_proper hem hY⟩,
      fun I hIY z hzI => Ideal.subset_span (Set.mem_iUnion₂.mpr ⟨I, hIY, hzI⟩)⟩
  rcases hWZL ProperIdeal hcompat_ub with ⟨M, hMmax⟩
  refine ⟨M.1, ⟨⟨fun htop => M.2 (htop ▸ Submodule.mem_top), fun J hMJ => ?_⟩⟩⟩
  rw [Ideal.eq_top_iff_one]
  rcases hem ((1 : R) ∈ J) with h1J | hn1J
  · exact h1J
  · exact False.elim (hMmax ⟨⟨J, hn1J⟩, hMJ⟩)

/-- **Constructive Selector Reduction `WeakZornSelector → MaximalIdealSelector`** (`0`
`Classical.choice`): Given an explicit `WeakZornSelector` and classical excluded middle `hem`,
selects a maximal ideal in every nontrivial commutative ring `R`. -/
@[constructive_zf]
def weakZornSelectorToMaximalIdealSelector (hem : ∀ P : Prop, P ∨ ¬ P)
    (wzlSel : WeakZornSelector.{u}) : MaximalIdealSelector.{u} := by
  intro R _ _
  let ProperIdeal := { I : Ideal R // (1 : R) ∉ I }
  have hbot : (1 : R) ∉ (⊥ : Ideal R) := fun h1 => one_ne_zero (Ideal.mem_bot.mp h1)
  have : Nonempty ProperIdeal := ⟨⟨⊥, hbot⟩⟩
  have hcompat_ub :
      ∀ Y : Set ProperIdeal,
        IsUpwardCompatible Y → ∃ J : ProperIdeal, IsPosetUpperBound Y J := by
    intro Y hY
    exact ⟨⟨Ideal.span (⋃ I ∈ Y, (I.1 : Set R)), properIdeal_span_biUnion_proper hem hY⟩,
      fun I hIY z hzI => Ideal.subset_span (Set.mem_iUnion₂.mpr ⟨I, hIY, hzI⟩)⟩
  let ⟨M, hMmax⟩ := wzlSel ProperIdeal hcompat_ub
  refine ⟨M.1, ⟨⟨fun htop => M.2 (htop ▸ Submodule.mem_top), fun J hMJ => ?_⟩⟩⟩
  rw [Ideal.eq_top_iff_one]
  rcases hem ((1 : R) ∈ J) with h1J | hn1J
  · exact h1J
  · have hJM : J ≤ M.1 := hMmax (show M ≤ ⟨J, hn1J⟩ from le_of_lt hMJ)
    exact False.elim (not_le_of_gt hMJ hJM)

/-- **Full Forward Selector Pipeline `ChoiceSelector → MaximalIdealSelector` (`AC ⇒ MIT`)**
(`main.tex:62–66`, `0` `Classical.choice` in the kernel!):
Composes Diaconescu's theorem, Bourbaki–Witt (`ChoiceSelector → ZornSelector`),
`ZornSelector → WeakZornSelector`, and `WeakZornSelector → MaximalIdealSelector` without touching
Lean's `Classical.choice`. -/
@[constructive_zf]
def choiceSelectorToMaximalIdealSelector (ch : ChoiceSelector.{u}) : MaximalIdealSelector.{u} :=
  let hem : ∀ P : Prop, P ∨ ¬ P :=
    diaconescu_em_of_dependentChoice (fun A hA => ⟨ch A hA⟩)
  let zornSel := choiceSelectorToZornSelector ch
  let wzlSel := zornSelectorToWeakZornSelector zornSel
  weakZornSelectorToMaximalIdealSelector hem wzlSel

/-- **Forward Implication `AC ⇒ MIT`** (`main.tex:66`, `0` `Classical.choice` in the kernel!):
`DependentChoicePrinciple` implies `MaximalIdealPrinciple` via `dependentChoice_implies_zorn`,
`zorn_implies_weakZorn`, and `weakZorn_implies_maximalIdeal_zf`. -/
@[constructive_zf]
theorem dependentChoice_implies_maximalIdeal :
    DependentChoicePrinciple.{u} → MaximalIdealPrinciple.{u} := by
  intro hDC
  have hem : ∀ P : Prop, P ∨ ¬ P := diaconescu_em_of_dependentChoice hDC
  exact weakZorn_implies_maximalIdeal_zf hem
    (zorn_implies_weakZorn (dependentChoice_implies_zorn hDC))

/-! ### Concrete Section 2 Non-Vacuity Witness (`Fin 3` Poset) -/

/-- Concrete non-vacuity witness for Section 2 poset definitions on `Fin 3`:
`Y = {0, 1}` is a non-trivial chain and upward-compatible subset with upper bound `2`, and `2` is
a maximal element of `Fin 3`. -/
theorem weakZorn_defs_joint_nonvacuity :
    ∃ Y : Set (Fin 3),
      Y.Nonempty ∧
      IsPosetChain Y ∧
      IsUpwardCompatible Y ∧
      IsPosetUpperBound Y (2 : Fin 3) ∧
      IsMaximalElem (2 : Fin 3) := by
  have hchain : IsPosetChain ({(0 : Fin 3), (1 : Fin 3)} : Set (Fin 3)) := by
    intro a ha b hb
    rcases Set.mem_insert_iff.mp ha with rfl | ha1
    · exact Or.inl (Fin.zero_le b)
    · rcases Set.mem_singleton_iff.mp ha1 with rfl
      rcases Set.mem_insert_iff.mp hb with rfl | hb1
      · exact Or.inr (Fin.zero_le 1)
      · rcases Set.mem_singleton_iff.mp hb1 with rfl
        exact Or.inl (le_refl _)
  refine ⟨{(0 : Fin 3), (1 : Fin 3)}, ⟨0, Set.mem_insert 0 {1}⟩,
    hchain, hchain.isUpwardCompatible, fun y _ => Fin.le_last y, ?_⟩
  rintro ⟨y, hy⟩
  exact not_le_of_gt hy (Fin.le_last y)

end Papers.arxiv_2404_18351
