module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Wolfgang Thomas, "On the
   Boolean Closure of Deterministic Top-Down Tree Automata", arXiv:2401.06596,
   https://arxiv.org/abs/2401.06596, DOI: https://doi.org/10.1142/S0129054123480015. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

/-!
# Ranked Trees, Bottom-Up and Top-Down Tree Automata, and Virágh's Theorem

This module formalizes Section 2 (Preliminaries) of Christof Löding and Wolfgang Thomas,
*On the Boolean Closure of Deterministic Top-Down Tree Automata* (`arXiv:2401.06596`).

## Main definitions

- `RankedTree`: finite ranked trees over a ranked alphabet `(α, rank)`.
- `RankedTree.domain`, `RankedTree.frontier`, `RankedTree.outerFrontier`,
  `RankedTree.domainPlus`: tree domains and (outer) frontiers in `ℕ*`.
- `PathSym`, `IsLabeledPath`, `RankedTree.paths`, `pathsOfLang`, `treesOfPaths`: labeled paths
  of trees and the Galois connection between tree languages and path languages.
- `DBUTA`, `IsRegularTreeLang`: deterministic bottom-up tree automata and regular tree languages.
- `DTDA`, `IsDTDARecognizable`: deterministic top-down tree automata and DTDA-recognizable tree
  languages.

## Main results

- `isDTDARecognizable_iff_exists_regular_paths` (`\label{thm:DTDApaths}`, Virágh 1980):
  a tree language `T` over a finite ranked alphabet is DTDA-recognizable iff `T = trees(P)`
  for a regular set `P` of labeled paths.
- `IsDTDARecognizable.eq_treesOfPaths_pathsOfLang`: the path-closure characterization `(*)` from
  Section 1.
-/

public section

namespace Papers.arxiv_2401_06596

/-! ### Ranked trees and tree domains -/

/-- A finite ranked tree over a ranked alphabet `(α, rank)`, where each symbol `a : α` has arity
`rank a`. Symbols with `rank a = 0` are constants (leaves). -/
inductive RankedTree {α : Type*} (rank : α → ℕ) : Type _
  | node (label : α) (children : Fin (rank label) → RankedTree rank) : RankedTree rank

/-- Construct a leaf tree from a rank-0 symbol `c`. -/
def RankedTree.leaf {α : Type*} {rank : α → ℕ} (c : α) (hc : rank c = 0) : RankedTree rank :=
  .node c (fun i => Fin.elim0 (hc ▸ i))

/-- Construct a binary tree node from a rank-2 symbol `a` and left/right subtrees `l` and `r`. -/
def RankedTree.bin {α : Type*} {rank : α → ℕ} (a : α) (ha : rank a = 2)
    (l r : RankedTree rank) : RankedTree rank :=
  .node a (fun i => if (ha ▸ i : Fin 2) = 0 then l else r)

/-- The root symbol of a ranked tree. -/
def RankedTree.rootLabel {α : Type*} {rank : α → ℕ} : RankedTree rank → α
  | .node a _ => a

/-- Equation lemma for `RankedTree.rootLabel`. -/
@[simp]
theorem RankedTree.rootLabel_node {α : Type*} {rank : α → ℕ} (a : α)
    (ch : Fin (rank a) → RankedTree rank) :
    (RankedTree.node a ch).rootLabel = a := by
  rfl

/-- Equation lemma for `RankedTree.leaf`. -/
theorem RankedTree.leaf_eq_node {α : Type*} {rank : α → ℕ} (c : α) (hc : rank c = 0) :
    RankedTree.leaf c hc = .node c (fun i => Fin.elim0 (hc ▸ i)) := by
  rfl

/-- Equation lemma for `RankedTree.bin`. -/
theorem RankedTree.bin_eq_node {α : Type*} {rank : α → ℕ} (a : α) (ha : rank a = 2)
    (l r : RankedTree rank) :
    RankedTree.bin a ha l r = .node a (fun i => if (ha ▸ i : Fin 2) = 0 then l else r) := by
  rfl

/-- The domain `dom(t) ⊆ ℕ*` of a ranked tree, using 1-based child indices `1, ..., rank a`. -/
def RankedTree.domain {α : Type*} {rank : α → ℕ} : RankedTree rank → Set (List ℕ)
  | .node a ch =>
      {[]} ∪ ⋃ i : Fin (rank a), (fun u => (i.val + 1) :: u) '' (ch i).domain

/-- The frontier `fr(t)` of a ranked tree: the set of leaf positions in `dom(t)`. -/
def RankedTree.frontier {α : Type*} {rank : α → ℕ} : RankedTree rank → Set (List ℕ)
  | .node a ch =>
      if rank a = 0 then {[]}
      else ⋃ i : Fin (rank a), (fun u => (i.val + 1) :: u) '' (ch i).frontier

/-- The outer frontier `fr⁺(t) = {u ++ [1] | u ∈ fr(t)}`. -/
def RankedTree.outerFrontier {α : Type*} {rank : α → ℕ} (t : RankedTree rank) : Set (List ℕ) :=
  (fun u => u ++ [1]) '' t.frontier

/-- The extended domain `dom⁺(t) = dom(t) ∪ fr⁺(t)`. -/
def RankedTree.domainPlus {α : Type*} {rank : α → ℕ} (t : RankedTree rank) : Set (List ℕ) :=
  t.domain ∪ t.outerFrontier

/-- The partial labeling map `t : dom(t) → α`, returning `none` outside `dom(t)`. -/
def RankedTree.labelAt {α : Type*} {rank : α → ℕ} : RankedTree rank → List ℕ → Option α
  | .node a _, [] => some a
  | .node a ch, d :: u =>
      if h : 1 ≤ d ∧ d - 1 < rank a then (ch ⟨d - 1, h.2⟩).labelAt u else none

/-- Equation lemma for `RankedTree.labelAt` at the root `[]`. -/
@[simp]
theorem RankedTree.labelAt_nil {α : Type*} {rank : α → ℕ} (a : α)
    (ch : Fin (rank a) → RankedTree rank) :
    (RankedTree.node a ch).labelAt [] = some a := by
  rfl

/-- Equation lemma for `RankedTree.labelAt` at a non-root position `d :: u`. -/
@[simp]
theorem RankedTree.labelAt_cons {α : Type*} {rank : α → ℕ} (a : α)
    (ch : Fin (rank a) → RankedTree rank) (d : ℕ) (u : List ℕ) :
    (RankedTree.node a ch).labelAt (d :: u) =
      if h : 1 ≤ d ∧ d - 1 < rank a then (ch ⟨d - 1, h.2⟩).labelAt u else none := by
  rfl

/-- The maximal rank of symbols in a finite ranked alphabet `α`. -/
def maxRank {α : Type*} [Fintype α] (rank : α → ℕ) : ℕ :=
  Finset.univ.sup rank

/-- Every symbol's rank is bounded by `maxRank rank`. -/
theorem le_maxRank {α : Type*} [Fintype α] (rank : α → ℕ) (a : α) : rank a ≤ maxRank rank :=
  Finset.le_sup (f := rank) (Finset.mem_univ a)

/-- The root `[]` always belongs to `t.domain`. -/
theorem RankedTree.nil_mem_domain {α : Type*} {rank : α → ℕ} (t : RankedTree rank) :
    [] ∈ t.domain := by
  cases t
  exact Or.inl rfl

/-- The frontier of any ranked tree is a subset of its domain. -/
theorem RankedTree.frontier_subset_domain {α : Type*} {rank : α → ℕ} (t : RankedTree rank) :
    t.frontier ⊆ t.domain := by
  induction t with
  | node a ch ih =>
    intro u hu
    simp only [frontier, domain] at hu ⊢
    split_ifs at hu with h0
    · exact Or.inl hu
    · rcases Set.mem_iUnion.mp hu with ⟨i, v, hv, rfl⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, v, ih i hv, rfl⟩)

/-- A position belongs to `t.domain` iff `t.labelAt` is defined there. -/
theorem RankedTree.isSome_labelAt_iff_mem_domain {α : Type*} {rank : α → ℕ}
    (t : RankedTree rank) (u : List ℕ) :
    (t.labelAt u).isSome ↔ u ∈ t.domain := by
  induction t generalizing u with
  | node a ch ih =>
    cases u with
    | nil => simp [labelAt, domain]
    | cons d v =>
      simp only [labelAt, domain, Set.mem_union, Set.mem_singleton_iff, List.cons_ne_nil,
        false_or, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro h
        split_ifs at h with hd
        · refine ⟨⟨d - 1, hd.2⟩, v, (ih ⟨d - 1, hd.2⟩ v).mp h, ?_⟩
          have hd' : d - 1 + 1 = d := Nat.sub_add_cancel hd.1
          simp [hd']
        · simp at h
      · rintro ⟨i, w, hw, heq⟩
        injection heq with hd' hw'
        subst hw'
        have hsub : d - 1 = i.val := by omega
        have hd : 1 ≤ d ∧ d - 1 < rank a := ⟨by omega, hsub ▸ i.isLt⟩
        split_ifs
        have hi : (⟨d - 1, hd.2⟩ : Fin (rank a)) = i := Fin.ext hsub
        rw [hi]
        exact (ih i w).mpr hw

/-! ### Labeled paths and tree-path correspondence -/

/-- The path alphabet `Γ = α ∪ D` with directions `D = Fin r` representing `{1, ..., r}`. -/
abbrev PathSym (α : Type*) (r : ℕ) := α ⊕ Fin r

/-- Predicate characterizing valid labeled paths `a₁ d₁ a₂ d₂ ... aₙ dₙ aₙ₊₁` over `(α, rank)`. -/
inductive IsLabeledPath {α : Type*} (rank : α → ℕ) {r : ℕ} (hr : ∀ a, rank a ≤ r) :
    List (PathSym α r) → Prop
  | leaf (a : α) (ha : rank a = 0) :
      IsLabeledPath rank hr [Sum.inl a]
  | step (a : α) (d : Fin r) (hd : d.val < rank a) {π : List (PathSym α r)}
      (hπ : IsLabeledPath rank hr π) :
      IsLabeledPath rank hr (Sum.inl a :: Sum.inr d :: π)

/-- The set `paths(t) ⊆ Γ*` of all labeled root-to-frontier paths of a ranked tree `t`. -/
def RankedTree.paths {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r) :
    RankedTree rank → Set (List (PathSym α r))
  | .node a ch =>
      if rank a = 0 then {[Sum.inl a]}
      else ⋃ i : Fin (rank a),
        (fun π => Sum.inl a :: Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩ :: π) ''
          (ch i).paths hr

/-- Equation lemma for `RankedTree.paths` at a leaf symbol (`rank a = 0`). -/
@[simp]
theorem RankedTree.paths_node_zero {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r)
    (a : α) (ha : rank a = 0) (ch : Fin (rank a) → RankedTree rank) :
    (RankedTree.node a ch).paths hr = {[Sum.inl a]} := by
  simp [paths, ha]

/-- Equation lemma for `RankedTree.paths` at an inner symbol (`rank a ≠ 0`). -/
theorem RankedTree.paths_node_ne_zero {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r)
    (a : α) (ha : rank a ≠ 0) (ch : Fin (rank a) → RankedTree rank) :
    (RankedTree.node a ch).paths hr =
      ⋃ i : Fin (rank a),
        (fun π => Sum.inl a :: Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩ :: π) ''
          (ch i).paths hr := by
  simp [paths, ha]

/-- Every ranked tree has at least one labeled path. -/
theorem RankedTree.paths_nonempty {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r)
    (t : RankedTree rank) : (t.paths hr).Nonempty := by
  induction t with
  | node a ch ih =>
    by_cases ha : rank a = 0
    · rw [paths_node_zero hr a ha]
      exact Set.singleton_nonempty _
    · rw [paths_node_ne_zero hr a ha]
      have hpos : 0 < rank a := Nat.pos_of_ne_zero ha
      let i0 : Fin (rank a) := ⟨0, hpos⟩
      rcases ih i0 with ⟨π, hπ⟩
      exact ⟨_, Set.mem_iUnion.mpr ⟨i0, π, hπ, rfl⟩⟩

/-- Every word in `t.paths hr` is a valid labeled path. -/
theorem RankedTree.isLabeledPath_of_mem_paths {α : Type*} {rank : α → ℕ} {r : ℕ}
    (hr : ∀ a, rank a ≤ r) {t : RankedTree rank} {π : List (PathSym α r)}
    (hπ : π ∈ t.paths hr) : IsLabeledPath rank hr π := by
  induction t generalizing π with
  | node a ch ih =>
    by_cases ha : rank a = 0
    · rw [paths_node_zero hr a ha] at hπ
      rw [Set.mem_singleton_iff.mp hπ]
      exact .leaf a ha
    · rw [paths_node_ne_zero hr a ha] at hπ
      rcases Set.mem_iUnion.mp hπ with ⟨i, π', hπ', rfl⟩
      exact .step a ⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩ i.isLt (ih i hπ')

/-- Every labeled path of `t` starts with `Sum.inl t.rootLabel`. -/
theorem RankedTree.head_eq_of_mem_paths {α : Type*} {rank : α → ℕ} {r : ℕ}
    (hr : ∀ a, rank a ≤ r) {t : RankedTree rank} {π : List (PathSym α r)}
    (hπ : π ∈ t.paths hr) : ∃ rest, π = Sum.inl t.rootLabel :: rest := by
  cases t with
  | node a ch =>
    by_cases ha : rank a = 0
    · rw [paths_node_zero hr a ha] at hπ
      exact ⟨[], Set.mem_singleton_iff.mp hπ⟩
    · rw [paths_node_ne_zero hr a ha] at hπ
      rcases Set.mem_iUnion.mp hπ with ⟨i, π', _, rfl⟩
      exact ⟨_, rfl⟩

/-- A ranked tree is uniquely determined by its set of labeled paths. -/
theorem RankedTree.paths_injective {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r) :
    Function.Injective (RankedTree.paths (rank := rank) hr) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | node a₁ ch₁ ih =>
    cases t₂ with
    | node a₂ ch₂ =>
      rcases (RankedTree.node a₁ ch₁).paths_nonempty hr with ⟨π, hπ₁⟩
      have hπ₂ : π ∈ (RankedTree.node a₂ ch₂).paths hr := h ▸ hπ₁
      rcases head_eq_of_mem_paths hr hπ₁ with ⟨r₁, hr₁⟩
      rcases head_eq_of_mem_paths hr hπ₂ with ⟨r₂, hr₂⟩
      have ha : a₁ = a₂ := by
        have hhead : Sum.inl a₁ :: r₁ = Sum.inl a₂ :: r₂ := hr₁.symm.trans hr₂
        injection hhead with hsym _
        exact Sum.inl.inj hsym
      subst ha
      congr 1
      funext i
      apply ih i
      have hne : rank a₁ ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
      ext π'
      constructor
      · intro hp
        have hmem : Sum.inl a₁ :: Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt (hr a₁)⟩ :: π' ∈
            (RankedTree.node a₁ ch₁).paths hr := by
          rw [paths_node_ne_zero hr a₁ hne]
          exact Set.mem_iUnion.mpr ⟨i, π', hp, rfl⟩
        rw [h, paths_node_ne_zero hr a₁ hne] at hmem
        rcases Set.mem_iUnion.mp hmem with ⟨j, π'', hπ'', heq⟩
        injection heq with _ htail
        injection htail with hdir hrest
        have hij : j = i := Fin.ext (congrArg (Fin.val (n := r)) (Sum.inr.inj hdir))
        subst hij
        subst hrest
        exact hπ''
      · intro hp
        have hmem : Sum.inl a₁ :: Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt (hr a₁)⟩ :: π' ∈
            (RankedTree.node a₁ ch₂).paths hr := by
          rw [paths_node_ne_zero hr a₁ hne]
          exact Set.mem_iUnion.mpr ⟨i, π', hp, rfl⟩
        rw [← h, paths_node_ne_zero hr a₁ hne] at hmem
        rcases Set.mem_iUnion.mp hmem with ⟨j, π'', hπ'', heq⟩
        injection heq with _ htail
        injection htail with hdir hrest
        have hij : j = i := Fin.ext (congrArg (Fin.val (n := r)) (Sum.inr.inj hdir))
        subst hij
        subst hrest
        exact hπ''

/-- The path language `paths(T) = ⋃_{t ∈ T} paths(t)` of a tree language `T`. -/
def pathsOfLang {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r)
    (T : Set (RankedTree rank)) : Set (List (PathSym α r)) :=
  ⋃ t ∈ T, t.paths hr

/-- The tree language `trees(P) = {t | paths(t) ⊆ P}` built from a path language `P`. -/
def treesOfPaths {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r)
    (P : Set (List (PathSym α r))) : Set (RankedTree rank) :=
  {t | t.paths hr ⊆ P}

/-- Membership characterization for `treesOfPaths`. -/
@[simp]
theorem mem_treesOfPaths {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r)
    {P : Set (List (PathSym α r))} {t : RankedTree rank} :
    t ∈ treesOfPaths hr P ↔ t.paths hr ⊆ P := by
  rfl

/-- Membership characterization for `treesOfPaths` applied to a `Language`. -/
theorem mem_treesOfPaths_language {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r)
    {P : Language (PathSym α r)} {t : RankedTree rank} :
    t ∈ treesOfPaths hr (P : Set (List (PathSym α r))) ↔ t.paths hr ⊆ (P : Set _) := by
  rfl

/-- `T` is always contained in `trees(paths(T))`. -/
theorem subset_treesOfPaths_pathsOfLang {α : Type*} {rank : α → ℕ} {r : ℕ}
    (hr : ∀ a, rank a ≤ r) (T : Set (RankedTree rank)) :
    T ⊆ treesOfPaths hr (pathsOfLang hr T) := by
  intro t ht π hπ
  exact Set.mem_biUnion ht hπ

/-- `paths(trees(P))` is always contained in `P`. -/
theorem pathsOfLang_treesOfPaths_subset {α : Type*} {rank : α → ℕ} {r : ℕ}
    (hr : ∀ a, rank a ≤ r) (P : Set (List (PathSym α r))) :
    pathsOfLang hr (treesOfPaths hr P) ⊆ P := by
  intro π hπ
  rcases Set.mem_iUnion₂.mp hπ with ⟨t, ht, hπt⟩
  exact ht hπt

/-- `treesOfPaths` is monotone in the path language `P`. -/
@[gcongr]
theorem treesOfPaths_mono {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r)
    {P₁ P₂ : Set (List (PathSym α r))} (h : P₁ ⊆ P₂) :
    treesOfPaths hr P₁ ⊆ treesOfPaths hr P₂ :=
  fun _ ht => ht.trans h

/-! ### Deterministic bottom-up tree automata (`DBUTA`) -/

/-- A deterministic bottom-up tree automaton `A = (Q, δ, F)` over `(α, rank)`. -/
@[ext]
structure DBUTA {α : Type*} (rank : α → ℕ) (Q : Type*) where
  /-- Transition function `δ_i : Q^i × α_i → Q` indexed by symbol `a : α`. -/
  delta : (a : α) → (Fin (rank a) → Q) → Q
  /-- Set of accepting states `F ⊆ Q`. -/
  accept : Set Q

/-- Bottom-up evaluation `δ_A(t) : Q` of a `DBUTA` on a ranked tree `t`. -/
def DBUTA.eval {α : Type*} {rank : α → ℕ} {Q : Type*} (A : DBUTA rank Q) :
    RankedTree rank → Q
  | .node a ch => A.delta a (fun i => A.eval (ch i))

/-- Equation lemma for `DBUTA.eval` on a tree node. -/
@[simp]
theorem DBUTA.eval_node {α : Type*} {rank : α → ℕ} {Q : Type*} (A : DBUTA rank Q)
    (a : α) (ch : Fin (rank a) → RankedTree rank) :
    A.eval (.node a ch) = A.delta a (fun i => A.eval (ch i)) := by
  rfl

/-- Acceptance predicate of a `DBUTA`. -/
def DBUTA.Accepts {α : Type*} {rank : α → ℕ} {Q : Type*} (A : DBUTA rank Q)
    (t : RankedTree rank) : Prop :=
  A.eval t ∈ A.accept

/-- The tree language `T(A)` recognized by a `DBUTA`. -/
def DBUTA.language {α : Type*} {rank : α → ℕ} {Q : Type*} (A : DBUTA rank Q) :
    Set (RankedTree rank) :=
  {t | A.Accepts t}

/-- Membership in `A.language`. -/
@[simp]
theorem DBUTA.mem_language {α : Type*} {rank : α → ℕ} {Q : Type*} (A : DBUTA rank Q)
    (t : RankedTree rank) : t ∈ A.language ↔ A.eval t ∈ A.accept := by
  rfl

/-- Reindex the state space of a `DBUTA` along an equivalence `e : Q ≃ Q'`. -/
def DBUTA.reindex {α : Type*} {rank : α → ℕ} {Q Q' : Type*} (e : Q ≃ Q')
    (A : DBUTA rank Q) : DBUTA rank Q' where
  delta a f := e (A.delta a (fun i => e.symm (f i)))
  accept := e '' A.accept

/-- `DBUTA.reindex` commutes with `eval`. -/
theorem DBUTA.eval_reindex {α : Type*} {rank : α → ℕ} {Q Q' : Type*} (e : Q ≃ Q')
    (A : DBUTA rank Q) (t : RankedTree rank) :
    (A.reindex e).eval t = e (A.eval t) := by
  induction t with
  | node a ch ih =>
    rw [eval_node, eval_node]
    simp_rw [ih]
    simp [reindex]

/-- `DBUTA.reindex` preserves the recognized tree language. -/
theorem DBUTA.language_reindex {α : Type*} {rank : α → ℕ} {Q Q' : Type*} (e : Q ≃ Q')
    (A : DBUTA rank Q) : (A.reindex e).language = A.language := by
  ext t
  rw [mem_language, mem_language, eval_reindex]
  simp [reindex]

/-- A tree language `T` over `(α, rank)` is regular if it is recognized by a finite `DBUTA`. -/
def IsRegularTreeLang {α : Type*} (rank : α → ℕ) (T : Set (RankedTree rank)) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : DBUTA rank Q), A.language = T

/-- Characterization of `IsRegularTreeLang`. -/
theorem isRegularTreeLang_iff {α : Type*} {rank : α → ℕ} {T : Set (RankedTree rank)} :
    IsRegularTreeLang rank T ↔ ∃ (Q : Type) (_ : Fintype Q) (A : DBUTA rank Q), A.language = T := by
  rfl

/-- Universe-polymorphic constructor for `IsRegularTreeLang`. -/
theorem isRegularTreeLang_of_finite {α : Type*} {rank : α → ℕ} {Q : Type*} [Finite Q]
    (A : DBUTA rank Q) : IsRegularTreeLang rank A.language := by
  let _ := Fintype.ofFinite Q
  refine ⟨Fin (Fintype.card Q), inferInstance, A.reindex (Fintype.equivFin Q), ?_⟩
  exact A.language_reindex (Fintype.equivFin Q)

/-- A tree language is regular iff it is recognized by a `DBUTA` on `Fin m` for some `m`. -/
theorem isRegularTreeLang_iff_exists_fin {α : Type*} {rank : α → ℕ}
    {T : Set (RankedTree rank)} :
    IsRegularTreeLang rank T ↔ ∃ (m : ℕ) (A : DBUTA rank (Fin m)), A.language = T := by
  constructor
  · rintro ⟨Q, _, A, rfl⟩
    exact ⟨Fintype.card Q, A.reindex (Fintype.equivFin Q), A.language_reindex _⟩
  · rintro ⟨m, A, rfl⟩
    exact ⟨Fin m, inferInstance, A, rfl⟩

/-- Regular tree languages are closed under complement. -/
theorem IsRegularTreeLang.compl {α : Type*} {rank : α → ℕ} {T : Set (RankedTree rank)}
    (hT : IsRegularTreeLang rank T) : IsRegularTreeLang rank Tᶜ := by
  rcases hT with ⟨Q, _, A, rfl⟩
  let A' : DBUTA rank Q := ⟨A.delta, A.acceptᶜ⟩
  have heval : ∀ t, A'.eval t = A.eval t := by
    intro t
    induction t with
    | node a ch ih => simp [A', ih]
  refine ⟨Q, inferInstance, A', ?_⟩
  ext t
  simp [DBUTA.mem_language, A', heval]

/-! ### Deterministic top-down tree automata (`DTDA`) -/

/-- A deterministic top-down tree automaton `A = (Q, q₀, δ, F)` over `(α, rank)`.
For a leaf symbol `a` (`rank a = 0`), `deltaLeaf q a` is the state reached at the outer frontier.
For an inner symbol `a` (`rank a > 0`), `deltaNode q a` specifies the `rank a` child states. -/
@[ext]
structure DTDA {α : Type*} (rank : α → ℕ) (Q : Type*) where
  /-- Initial state `q₀ ∈ Q`. -/
  start : Q
  /-- Leaf transition function `δ₀ : Q × α₀ → Q`. -/
  deltaLeaf : Q → α → Q
  /-- Inner-node transition function `δᵢ : Q × αᵢ → Qⁱ`. -/
  deltaNode : Q → (a : α) → Fin (rank a) → Q
  /-- Accepting state set `F ⊆ Q`. -/
  accept : Set Q

/-- The set `δ_A(q, t) ⊆ Q` of states reached at the outer frontier of `t` starting from `q`. -/
def DTDA.runStateSet {α : Type*} {rank : α → ℕ} {Q : Type*} (A : DTDA rank Q) :
    Q → RankedTree rank → Set Q
  | q, .node a ch =>
      if rank a = 0 then {A.deltaLeaf q a}
      else ⋃ i : Fin (rank a), A.runStateSet (A.deltaNode q a i) (ch i)

/-- Equation lemma for `DTDA.runStateSet` at a leaf symbol (`rank a = 0`). -/
@[simp]
theorem DTDA.runStateSet_node_zero {α : Type*} {rank : α → ℕ} {Q : Type*} (A : DTDA rank Q)
    (q : Q) (a : α) (ha : rank a = 0) (ch : Fin (rank a) → RankedTree rank) :
    A.runStateSet q (.node a ch) = {A.deltaLeaf q a} := by
  simp [runStateSet, ha]

/-- Equation lemma for `DTDA.runStateSet` at an inner symbol (`rank a ≠ 0`). -/
theorem DTDA.runStateSet_node_ne_zero {α : Type*} {rank : α → ℕ} {Q : Type*} (A : DTDA rank Q)
    (q : Q) (a : α) (ha : rank a ≠ 0) (ch : Fin (rank a) → RankedTree rank) :
    A.runStateSet q (.node a ch) =
      ⋃ i : Fin (rank a), A.runStateSet (A.deltaNode q a i) (ch i) := by
  simp [runStateSet, ha]

/-- For every state `q` and tree `t`, `A.runStateSet q t` is nonempty. -/
theorem DTDA.runStateSet_nonempty {α : Type*} {rank : α → ℕ} {Q : Type*} (A : DTDA rank Q)
    (q : Q) (t : RankedTree rank) : (A.runStateSet q t).Nonempty := by
  induction t generalizing q with
  | node a ch ih =>
    by_cases ha : rank a = 0
    · rw [runStateSet_node_zero A q a ha]
      exact Set.singleton_nonempty _
    · rw [runStateSet_node_ne_zero A q a ha]
      let i0 : Fin (rank a) := ⟨0, Nat.pos_of_ne_zero ha⟩
      rcases ih i0 (A.deltaNode q a i0) with ⟨r, hr⟩
      exact ⟨r, Set.mem_iUnion.mpr ⟨i0, hr⟩⟩

/-- Acceptance predicate of a `DTDA`: `δ_A(q₀, t) ⊆ F`. -/
def DTDA.Accepts {α : Type*} {rank : α → ℕ} {Q : Type*} (A : DTDA rank Q)
    (t : RankedTree rank) : Prop :=
  A.runStateSet A.start t ⊆ A.accept

/-- The tree language `T(A)` recognized by a `DTDA`. -/
def DTDA.language {α : Type*} {rank : α → ℕ} {Q : Type*} (A : DTDA rank Q) :
    Set (RankedTree rank) :=
  {t | A.Accepts t}

/-- Membership in `A.language`. -/
@[simp]
theorem DTDA.mem_language {α : Type*} {rank : α → ℕ} {Q : Type*} (A : DTDA rank Q)
    (t : RankedTree rank) : t ∈ A.language ↔ A.runStateSet A.start t ⊆ A.accept := by
  rfl

/-- Reindex the state space of a `DTDA` along an equivalence `e : Q ≃ Q'`. -/
def DTDA.reindex {α : Type*} {rank : α → ℕ} {Q Q' : Type*} (e : Q ≃ Q')
    (A : DTDA rank Q) : DTDA rank Q' where
  start := e A.start
  deltaLeaf q a := e (A.deltaLeaf (e.symm q) a)
  deltaNode q a i := e (A.deltaNode (e.symm q) a i)
  accept := e '' A.accept

/-- `DTDA.reindex` commutes with `runStateSet`. -/
theorem DTDA.runStateSet_reindex {α : Type*} {rank : α → ℕ} {Q Q' : Type*} (e : Q ≃ Q')
    (A : DTDA rank Q) (q : Q) (t : RankedTree rank) :
    (A.reindex e).runStateSet (e q) t = e '' A.runStateSet q t := by
  induction t generalizing q with
  | node a ch ih =>
    by_cases ha : rank a = 0
    · simp [runStateSet, reindex, ha]
    · rw [runStateSet_node_ne_zero _ _ a ha, runStateSet_node_ne_zero _ _ a ha]
      have hstep : ∀ i : Fin (rank a),
          (A.reindex e).runStateSet ((A.reindex e).deltaNode (e q) a i) (ch i) =
            e '' A.runStateSet (A.deltaNode q a i) (ch i) := by
        intro i
        have hd : (A.reindex e).deltaNode (e q) a i = e (A.deltaNode q a i) := by
          simp [reindex]
        rw [hd]
        exact ih i (A.deltaNode q a i)
      simp_rw [hstep, Set.image_iUnion]

/-- `DTDA.reindex` preserves the recognized tree language. -/
theorem DTDA.language_reindex {α : Type*} {rank : α → ℕ} {Q Q' : Type*} (e : Q ≃ Q')
    (A : DTDA rank Q) : (A.reindex e).language = A.language := by
  ext t
  rw [mem_language, mem_language]
  have hstart : (A.reindex e).start = e A.start := rfl
  have hacc : (A.reindex e).accept = e '' A.accept := rfl
  rw [hstart, hacc, A.runStateSet_reindex e A.start t]
  exact Set.image_subset_image_iff e.injective

/-- The class `T(DTDA)` of tree languages recognized by finite deterministic top-down automata. -/
def IsDTDARecognizable {α : Type*} (rank : α → ℕ) (T : Set (RankedTree rank)) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : DTDA rank Q), A.language = T

/-- Characterization of `IsDTDARecognizable`. -/
theorem isDTDARecognizable_iff {α : Type*} {rank : α → ℕ} {T : Set (RankedTree rank)} :
    IsDTDARecognizable rank T ↔ ∃ (Q : Type) (_ : Fintype Q) (A : DTDA rank Q), A.language = T := by
  rfl

/-- The class `T(DTDA)` viewed as a set of tree languages over `(α, rank)`. -/
def dtdaTreeLangs {α : Type*} (rank : α → ℕ) : Set (Set (RankedTree rank)) :=
  {T | IsDTDARecognizable rank T}

/-- Membership in `dtdaTreeLangs`. -/
@[simp]
theorem mem_dtdaTreeLangs {α : Type*} {rank : α → ℕ} {T : Set (RankedTree rank)} :
    T ∈ dtdaTreeLangs rank ↔ IsDTDARecognizable rank T := by
  rfl

/-- Universe-polymorphic constructor for `IsDTDARecognizable`. -/
theorem isDTDARecognizable_of_finite {α : Type*} {rank : α → ℕ} {Q : Type*} [Finite Q]
    (A : DTDA rank Q) : IsDTDARecognizable rank A.language := by
  let _ := Fintype.ofFinite Q
  exact ⟨Fin (Fintype.card Q), inferInstance, A.reindex (Fintype.equivFin Q), A.language_reindex _⟩

/-- Every DTDA-recognizable tree language is regular (recognized by a bottom-up automaton). -/
theorem IsDTDARecognizable.isRegularTreeLang {α : Type*} {rank : α → ℕ}
    {T : Set (RankedTree rank)} (hT : IsDTDARecognizable rank T) :
    IsRegularTreeLang rank T := by
  classical
  rcases hT with ⟨Q, _, A, rfl⟩
  let B : DBUTA rank (Q → Bool) := {
    delta := fun a f q =>
      if rank a = 0 then decide (A.deltaLeaf q a ∈ A.accept)
      else decide (∀ i : Fin (rank a), f i (A.deltaNode q a i) = true)
    accept := {g | g A.start = true}
  }
  have heval : ∀ t q, B.eval t q = true ↔ A.runStateSet q t ⊆ A.accept := by
    intro t
    induction t with
    | node a ch ih =>
      intro q
      by_cases ha : rank a = 0
      · simp [B, ha]
      · simp only [DBUTA.eval_node, B, ha, ↓reduceIte, decide_eq_true_eq, ih,
          A.runStateSet_node_ne_zero q a ha, Set.iUnion_subset_iff]
  have hlang : B.language = A.language := by
    ext t
    rw [DBUTA.mem_language, DTDA.mem_language]
    exact heval t A.start
  rw [← hlang]
  exact isRegularTreeLang_of_finite B

/-- The empty tree language is DTDA-recognizable. -/
theorem isDTDARecognizable_empty {α : Type*} (rank : α → ℕ) :
    IsDTDARecognizable rank (∅ : Set (RankedTree rank)) := by
  let A : DTDA rank Unit := ⟨(), fun _ _ => (), fun _ _ _ => (), ∅⟩
  have hlang : A.language = ∅ := by
    ext t
    rw [DTDA.mem_language]
    simp only [A, Set.subset_empty_iff, Set.mem_empty_iff_false, iff_false]
    exact (A.runStateSet_nonempty () t).ne_empty
  exact hlang ▸ isDTDARecognizable_of_finite A

/-- The universal tree language is DTDA-recognizable. -/
theorem isDTDARecognizable_univ {α : Type*} (rank : α → ℕ) :
    IsDTDARecognizable rank (Set.univ : Set (RankedTree rank)) := by
  let A : DTDA rank Unit := ⟨(), fun _ _ => (), fun _ _ _ => (), Set.univ⟩
  have hlang : A.language = Set.univ := by
    ext t
    rw [DTDA.mem_language]
    simp [A]
  exact hlang ▸ isDTDARecognizable_of_finite A

/-! ### Virágh's Theorem -/

section Viragh

/-- State space of the path DFA constructed from a `DTDA` over `(α, rank)`. -/
private inductive ViraghState (Q α : Type*) : Type _
  | expectSym (q : Q) : ViraghState Q α
  | expectDir (q : Q) (a : α) : ViraghState Q α
  | accepted : ViraghState Q α
  | dead : ViraghState Q α
  deriving DecidableEq

private def viraghStateEquiv (Q α : Type*) :
    ViraghState Q α ≃ Option (Option (Q ⊕ Q × α)) where
  toFun
    | .expectSym q => some (some (Sum.inl q))
    | .expectDir q a => some (some (Sum.inr (q, a)))
    | .accepted => some none
    | .dead => none
  invFun
    | some (some (Sum.inl q)) => .expectSym q
    | some (some (Sum.inr (q, a))) => .expectDir q a
    | some none => .accepted
    | none => .dead
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with _ | (_ | (_ | _)) <;> rfl

/-- Path DFA constructed from a `DTDA`: accepts exactly the labeled paths whose outer-frontier
state reached by `A` belongs to `A.accept`. -/
private noncomputable def dtdaToPathDFA {α : Type*} {rank : α → ℕ} {Q : Type*}
    {r : ℕ} (A : DTDA rank Q) : DFA (PathSym α r) (ViraghState Q α) where
  start := .expectSym A.start
  accept := {.accepted}
  step s sym := by
    classical
    exact match s, sym with
    | .expectSym q, Sum.inl a =>
        if rank a = 0 then
          if A.deltaLeaf q a ∈ A.accept then .accepted else .dead
        else .expectDir q a
    | .expectDir q a, Sum.inr d =>
        if h : d.val < rank a then .expectSym (A.deltaNode q a ⟨d.val, h⟩) else .dead
    | _, _ => .dead

private theorem dtdaToPathDFA_evalFrom_dead {α : Type*} {rank : α → ℕ} {Q : Type*} {r : ℕ}
    (A : DTDA rank Q) (w : List (PathSym α r)) :
    (dtdaToPathDFA (r := r) A).evalFrom .dead w = .dead := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [DFA.evalFrom_cons]
    have hstep : (dtdaToPathDFA (r := r) A).step .dead x = .dead := by
      cases x <;> rfl
    rw [hstep, ih]

private theorem dtdaToPathDFA_evalFrom_accepted {α : Type*} {rank : α → ℕ} {Q : Type*} {r : ℕ}
    (A : DTDA rank Q) (x : PathSym α r) (xs : List (PathSym α r)) :
    (dtdaToPathDFA (r := r) A).evalFrom .accepted (x :: xs) = .dead := by
  simp only [DFA.evalFrom_cons]
  have hstep : (dtdaToPathDFA (r := r) A).step .accepted x = .dead := by
    cases x <;> rfl
  rw [hstep, dtdaToPathDFA_evalFrom_dead]

private theorem dtdaToPathDFA_isLabeledPath_of_acceptsFrom {α : Type*} {rank : α → ℕ}
    {Q : Type*} {r : ℕ} (hr : ∀ a, rank a ≤ r) (A : DTDA rank Q) :
    ∀ (w : List (PathSym α r)) (q : Q),
      (dtdaToPathDFA (r := r) A).evalFrom (.expectSym q) w = .accepted →
      IsLabeledPath rank hr w := by
  classical
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    intro q hacc
    cases w with
    | nil => simp [DFA.evalFrom_nil] at hacc
    | cons x xs =>
      cases x with
      | inr d =>
        have hstep : (dtdaToPathDFA (r := r) A).step (.expectSym q) (Sum.inr d) = .dead := rfl
        rw [DFA.evalFrom_cons, hstep, dtdaToPathDFA_evalFrom_dead] at hacc
        cases hacc
      | inl a =>
        by_cases ha : rank a = 0
        · have hstep : (dtdaToPathDFA (r := r) A).step (.expectSym q) (Sum.inl a) =
              if A.deltaLeaf q a ∈ A.accept then ViraghState.accepted else ViraghState.dead := by
            simp [dtdaToPathDFA, ha]
          rw [DFA.evalFrom_cons, hstep] at hacc
          split_ifs at hacc with hmem
          · cases xs with
            | nil => exact .leaf a ha
            | cons y ys =>
              rw [dtdaToPathDFA_evalFrom_accepted] at hacc
              cases hacc
          · rw [dtdaToPathDFA_evalFrom_dead] at hacc
            cases hacc
        · have hstep : (dtdaToPathDFA (r := r) A).step (.expectSym q) (Sum.inl a) =
              .expectDir q a := by
            simp [dtdaToPathDFA, ha]
          rw [DFA.evalFrom_cons, hstep] at hacc
          cases xs with
          | nil => simp [DFA.evalFrom_nil] at hacc
          | cons y ys =>
            cases y with
            | inl b =>
              have hstep2 : (dtdaToPathDFA (r := r) A).step (.expectDir q a) (Sum.inl b) =
                  .dead := rfl
              rw [DFA.evalFrom_cons, hstep2, dtdaToPathDFA_evalFrom_dead] at hacc
              cases hacc
            | inr d =>
              by_cases hd : d.val < rank a
              · have hstep2 : (dtdaToPathDFA (r := r) A).step (.expectDir q a) (Sum.inr d) =
                    .expectSym (A.deltaNode q a ⟨d.val, hd⟩) := by
                  simp [dtdaToPathDFA, hd]
                rw [DFA.evalFrom_cons, hstep2] at hacc
                have hlen : ys.length < m := by
                  subst hn
                  simp
                  omega
                exact .step a d hd (ih ys.length hlen ys rfl _ hacc)
              · have hstep2 : (dtdaToPathDFA (r := r) A).step (.expectDir q a) (Sum.inr d) =
                    .dead := by
                  simp [dtdaToPathDFA, hd]
                rw [DFA.evalFrom_cons, hstep2, dtdaToPathDFA_evalFrom_dead] at hacc
                cases hacc

private theorem dtdaToPathDFA_acceptsFrom_paths_iff {α : Type*} {rank : α → ℕ}
    {Q : Type*} {r : ℕ} (hr : ∀ a, rank a ≤ r) (A : DTDA rank Q)
    (t : RankedTree rank) (q : Q) :
    (∀ π ∈ t.paths hr, π ∈ (dtdaToPathDFA (r := r) A).acceptsFrom (.expectSym q)) ↔
      A.runStateSet q t ⊆ A.accept := by
  classical
  induction t generalizing q with
  | node a ch ih =>
    by_cases ha : rank a = 0
    · rw [RankedTree.paths_node_zero hr a ha, DTDA.runStateSet_node_zero A q a ha]
      simp only [Set.mem_singleton_iff, forall_eq, Set.singleton_subset_iff, DFA.mem_acceptsFrom,
        DFA.evalFrom_singleton]
      have hstep : (dtdaToPathDFA (r := r) A).step (.expectSym q) (Sum.inl a) =
          if A.deltaLeaf q a ∈ A.accept then ViraghState.accepted else ViraghState.dead := by
        simp [dtdaToPathDFA, ha]
      rw [hstep]
      split_ifs with hmem <;> simp [dtdaToPathDFA, hmem]
    · rw [RankedTree.paths_node_ne_zero hr a ha, DTDA.runStateSet_node_ne_zero A q a ha]
      simp only [Set.mem_iUnion, Set.mem_image, forall_exists_index, and_imp,
        Set.iUnion_subset_iff]
      constructor
      · intro h i
        rw [← ih i (A.deltaNode q a i)]
        intro π hπ
        have h' := h _ i π hπ rfl
        rw [DFA.mem_acceptsFrom, DFA.evalFrom_cons] at h'
        have hstep1 : (dtdaToPathDFA (r := r) A).step (.expectSym q) (Sum.inl a) =
            .expectDir q a := by
          simp [dtdaToPathDFA, ha]
        have hstep2 : (dtdaToPathDFA (r := r) A).step (.expectDir q a)
            (Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩) =
            .expectSym (A.deltaNode q a i) := by
          simp [dtdaToPathDFA, i.isLt]
        rw [hstep1, DFA.evalFrom_cons, hstep2] at h'
        rw [DFA.mem_acceptsFrom]
        exact h'
      · intro h π i π' hπ' hEq
        subst hEq
        have h' := (ih i (A.deltaNode q a i)).mpr (h i) π' hπ'
        rw [DFA.mem_acceptsFrom] at h' ⊢
        have hstep1 : (dtdaToPathDFA (r := r) A).step (.expectSym q) (Sum.inl a) =
            .expectDir q a := by
          simp [dtdaToPathDFA, ha]
        have hstep2 : (dtdaToPathDFA (r := r) A).step (.expectDir q a)
            (Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩) =
            .expectSym (A.deltaNode q a i) := by
          simp [dtdaToPathDFA, i.isLt]
        rw [DFA.evalFrom_cons, hstep1, DFA.evalFrom_cons, hstep2]
        exact h'

/-- `DTDA` constructed from a path `DFA` `M` over `PathSym α r`, recognizing `trees(M.accepts)`. -/
def dfaToDTDA {α : Type*} (rank : α → ℕ) {r : ℕ} (hr : ∀ a, rank a ≤ r) {σ : Type*}
    (M : DFA (PathSym α r) σ) : DTDA rank σ where
  start := M.start
  deltaLeaf q a := M.step q (Sum.inl a)
  deltaNode q a i := M.evalFrom q [Sum.inl a, Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt (hr a)⟩]
  accept := M.accept

/-- Outer-frontier states of `dfaToDTDA M` are precisely the `DFA` states reached on `t.paths`. -/
theorem dfaToDTDA_runStateSet {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r)
    {σ : Type*} (M : DFA (PathSym α r) σ) (q : σ) (t : RankedTree rank) :
    (dfaToDTDA rank hr M).runStateSet q t = M.evalFrom q '' t.paths hr := by
  induction t generalizing q with
  | node a ch ih =>
    by_cases ha : rank a = 0
    · rw [DTDA.runStateSet_node_zero _ q a ha, RankedTree.paths_node_zero hr a ha]
      simp [dfaToDTDA]
    · rw [DTDA.runStateSet_node_ne_zero _ q a ha, RankedTree.paths_node_ne_zero hr a ha,
        Set.image_iUnion]
      refine Set.iUnion_congr fun i => ?_
      rw [ih i, dfaToDTDA, ← Set.image_comp]
      ext s
      simp [Function.comp_def, DFA.evalFrom_cons]

/-- The tree language recognized by `dfaToDTDA M` equals `trees(M.accepts)`. -/
theorem dfaToDTDA_language {α : Type*} {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r)
    {σ : Type*} (M : DFA (PathSym α r) σ) :
    (dfaToDTDA rank hr M).language = treesOfPaths hr M.accepts := by
  ext t
  rw [DTDA.mem_language, dfaToDTDA_runStateSet, Set.image_subset_iff]
  rfl

end Viragh

/-- **Theorem 1 (`\label{thm:DTDApaths}`, Virágh 1980)**:
A tree language `T` over a finite ranked alphabet `(α, rank)` is DTDA-recognizable iff
`T = trees(P)` for a regular set `P ⊆ Γ*` of labeled paths. -/
theorem isDTDARecognizable_iff_exists_regular_paths {α : Type*} [Finite α]
    {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r) (T : Set (RankedTree rank)) :
    IsDTDARecognizable rank T ↔
      ∃ P : Language (PathSym α r), P.IsRegular ∧
        (∀ w ∈ P, IsLabeledPath rank hr w) ∧ T = treesOfPaths hr P := by
  let _ := Fintype.ofFinite α
  constructor
  · rintro ⟨Q, _, A, rfl⟩
    let M := dtdaToPathDFA (r := r) A
    let hfin : Fintype (ViraghState Q α) := Fintype.ofEquiv _ (viraghStateEquiv Q α).symm
    refine ⟨M.accepts, ?_, ?_, ?_⟩
    · exact Language.isRegular_iff.mpr ⟨ViraghState Q α, hfin, M, rfl⟩
    · intro w hw
      have hw' : M.evalFrom (.expectSym A.start) w = .accepted := by
        simpa [M, DFA.mem_accepts, DFA.eval, dtdaToPathDFA] using hw
      exact dtdaToPathDFA_isLabeledPath_of_acceptsFrom hr A w A.start hw'
    · ext t
      rw [DTDA.mem_language]
      exact (dtdaToPathDFA_acceptsFrom_paths_iff hr A t A.start).symm
  · rintro ⟨P, hP, _, rfl⟩
    rcases Language.isRegular_iff.{_, 0}.mp hP with ⟨σ, _, M, rfl⟩
    rw [← dfaToDTDA_language hr M]
    exact isDTDARecognizable_of_finite (dfaToDTDA rank hr M)

/-- Equivalent form of Virágh's Theorem allowing arbitrary regular subsets `P ⊆ Γ*` (not
restricted a priori to valid labeled paths). -/
theorem isDTDARecognizable_iff_exists_regular_lang {α : Type*} [Finite α]
    {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r) (T : Set (RankedTree rank)) :
    IsDTDARecognizable rank T ↔
      ∃ P : Language (PathSym α r), P.IsRegular ∧ T = treesOfPaths hr P := by
  constructor
  · intro h
    rcases (isDTDARecognizable_iff_exists_regular_paths hr T).mp h with ⟨P, hP, _, hT⟩
    exact ⟨P, hP, hT⟩
  · rintro ⟨P, hP, rfl⟩
    rcases Language.isRegular_iff.{_, 0}.mp hP with ⟨σ, _, M, rfl⟩
    rw [← dfaToDTDA_language hr M]
    exact isDTDARecognizable_of_finite (dfaToDTDA rank hr M)

/-- Path-closure property `(*)` from Section 1: every DTDA-recognizable tree language `T`
satisfies `t ∈ T ↔ paths(t) ⊆ paths(T)`. -/
theorem IsDTDARecognizable.eq_treesOfPaths_pathsOfLang {α : Type*} [Finite α]
    {rank : α → ℕ} {r : ℕ} (hr : ∀ a, rank a ≤ r) {T : Set (RankedTree rank)}
    (hT : IsDTDARecognizable rank T) :
    T = treesOfPaths hr (pathsOfLang hr T) := by
  rcases (isDTDARecognizable_iff_exists_regular_lang hr T).mp hT with ⟨P, _, rfl⟩
  apply Set.Subset.antisymm
  · exact subset_treesOfPaths_pathsOfLang hr _
  · exact treesOfPaths_mono hr (pathsOfLang_treesOfPaths_subset hr P)

end Papers.arxiv_2401_06596
