module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Olarte, Elaine Pimentel,
   "Multi-modalities and non-commutativity/associativity in functorial linear logic: a case
   study", arXiv:2404.11445, https://arxiv.org/abs/2404.11445. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Syntax.Context
public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Set.Basic

/-! # Core Definitions for Multi-Modal Non-Commutative/Non-Associative Functorial Linear Logic

This module formalizes the foundational syntax, signatures, tree-shaped contexts, skeletons,
linear nested sequents (`LNS`), end-active rule restrictions, and formula interpretations from
Carlos Olarte and Elaine Pimentel, *"Multi-modalities and non-commutativity/associativity in
functorial linear logic: a case study"* (`arXiv:2404.11445`).

## Main definitions

- `SubexpAxiom` and `SubexpSignature`: subexponential signatures `Σ = (I, ≤, f)` over
  `{C, W, A1, A2, E}` (Definition 1, `def:sdmls`, `main.tex:514-520`).
- `FunctorialAxiom`, `FunctorialSignature`, and `FunctorialSignature.IsAssociative`: functorial
  and associative signatures over `{C, W, A1, A2, E, K, 4, T, D}` (`main.tex:650-651`).
- `upset`, `FunctorialSignature.upsetAx`, and `FunctorialSignature.upsetFour`: principal upsets
  `↑(i)` and axiom-filtered upsets `↑⁴(i)` (`main.tex:531, 676, 704`).
- `Formula`: propositional intuitionistic linear logic formulas with left/right residuals `⊸`,
  `∘-`, multiplicative disjunction `⅋`, bottom `⊥`, and indexed modalities `!ⁱ`, `?ⁱ`
  (`main.tex:513, 646, 663`).
- `NonEmptyTree`, `TreeCtx`, `TreeHole` (with `Cslib.HasContext`), `Skeleton`, and `SyncStep`:
  tree-shaped contexts, skeletons `Γ°`, hole pruning, and synchronized hole substitution
  (`main.tex:524, 687-700`).
- `LNS`, `LabeledLNS`, `LNSRuleSchema`, `LNSRuleApp`, `LNSRuleApp.IsEndActive`, and
  `EndActiveDerivable`: linear nested sequents (Definition 2, `main.tex:581-600`) and end-active
  rule applications and calculi (Definition 3, `def:end-active`, `main.tex:614-620`).
- `AssocSeq`, `AssocLNS`, `NonAssocSeq`, `NonAssocLNS`, `AssocLNS.interp`, `llInterp`, and
  `NonAssocLNS.interp`: associative and non-associative linear nested sequents and their formula
  interpretations `ι` (`main.tex:644-663, 687-700`).
-/

public section

namespace Papers.arxiv_2404_11445

universe u v w

/-! ## Substructural and Functorial Signatures -/

/-- The five substructural axioms `𝒜 = {C, W, A1, A2, E}` of `acLL`
(Definition 1, `def:sdmls`, `main.tex:515`). -/
inductive SubexpAxiom : Type where
  /-- Contraction: `!ⁱ F ⊸ !ⁱ F ⊗ !ⁱ F`. -/
  | C
  /-- Weakening: `!ⁱ F ⊸ 1`. -/
  | W
  /-- Left-to-right associativity: `!ⁱ F ⊗ (G ⊗ H) ⊸ (!ⁱ F ⊗ G) ⊗ H`. -/
  | A1
  /-- Right-to-left associativity: `(G ⊗ H) ⊗ !ⁱ F ⊸ G ⊗ (H ⊗ !ⁱ F)`. -/
  | A2
  /-- Exchange: `(!ⁱ F) ⊗ G ≡ G ⊗ (!ⁱ F)`. -/
  | E
  deriving DecidableEq, Repr

/-- A subexponential signature `Σ = (I, ≤, f)` over `{C, W, A1, A2, E}` where `(I, ≤)` is a
preorder and `f : I → 2^𝒜` is upwardly closed (`i ≤ j → f(i) ⊆ f(j)`)
(Definition 1, `def:sdmls`, `main.tex:514-520`). -/
@[ext]
structure SubexpSignature (I : Type u) [Preorder I] where
  /-- The set of substructural axioms assigned to each subexponential label. -/
  axioms : I → Set SubexpAxiom
  /-- Upward closure along the preorder: `i ≤ j → f(i) ⊆ f(j)`. -/
  upward_closed : ∀ {i j : I}, i ≤ j → axioms i ⊆ axioms j

/-- The nine axioms `𝒜 = {C, W, A1, A2, E, K, 4, T, D}` of a functorial signature
(`main.tex:651`). -/
inductive FunctorialAxiom : Type where
  /-- Contraction `C`. -/
  | C
  /-- Weakening `W`. -/
  | W
  /-- Associativity `A1`. -/
  | A1
  /-- Associativity `A2`. -/
  | A2
  /-- Exchange `E`. -/
  | E
  /-- Distribution `K`: `!ⁱ(F ⊸ G) ⊸ !ⁱ F ⊸ !ⁱ G`. -/
  | K
  /-- Positive introspection / persistence `4`: `!ⁱ F ⊸ !ⁱ !ⁱ F`. -/
  | Four
  /-- Reflexivity / dereliction `T`: `!ⁱ F ⊸ F`. -/
  | T
  /-- Seriality `D`. -/
  | D
  deriving DecidableEq, Repr

/-- Canonical embedding of substructural axioms into functorial axioms. -/
@[expose]
def SubexpAxiom.toFunctorial : SubexpAxiom → FunctorialAxiom
  | .C => .C
  | .W => .W
  | .A1 => .A1
  | .A2 => .A2
  | .E => .E

/-- Injectivity of `SubexpAxiom.toFunctorial`. -/
theorem SubexpAxiom.toFunctorial_injective : Function.Injective SubexpAxiom.toFunctorial := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- A functorial signature `Σ = (I, ≤, f)` over `{C, W, A1, A2, E, K, 4, T, D}` satisfying
upward closure and `K ∈ f(i)` for every `i ∈ I` (`main.tex:650-651`). -/
@[ext]
structure FunctorialSignature (I : Type u) [Preorder I] where
  /-- The set of substructural and modal axioms assigned to each label. -/
  axioms : I → Set FunctorialAxiom
  /-- Upward closure along the preorder: `i ≤ j → f(i) ⊆ f(j)`. -/
  upward_closed : ∀ {i j : I}, i ≤ j → axioms i ⊆ axioms j
  /-- Every modality in a functorial signature assumes axiom `K`. -/
  has_K : ∀ i : I, FunctorialAxiom.K ∈ axioms i

/-- A functorial signature is *associative* if `A1, A2 ∈ f(i)` for every `i ∈ I`
(`main.tex:651`). -/
def FunctorialSignature.IsAssociative {I : Type u} [Preorder I]
    (sig : FunctorialSignature I) : Prop :=
  ∀ i : I, FunctorialAxiom.A1 ∈ sig.axioms i ∧ FunctorialAxiom.A2 ∈ sig.axioms i

/-- Restriction of a functorial signature to its substructural axioms `{C, W, A1, A2, E}`. -/
def FunctorialSignature.toSubexpSignature {I : Type u} [Preorder I]
    (sig : FunctorialSignature I) : SubexpSignature I where
  axioms i := {a : SubexpAxiom | a.toFunctorial ∈ sig.axioms i}
  upward_closed hij _ ha := sig.upward_closed hij ha

/-- Membership characterization for `FunctorialSignature.toSubexpSignature`. -/
@[simp]
theorem FunctorialSignature.mem_toSubexpSignature_axioms {I : Type u} [Preorder I]
    (sig : FunctorialSignature I) (i : I) (a : SubexpAxiom) :
    a ∈ sig.toSubexpSignature.axioms i ↔ a.toFunctorial ∈ sig.axioms i := by
  rfl

/-- The principal upset `↑(i) = {j ∈ I | i ≤ j}` of a label `i` (`main.tex:531`). -/
def upset {I : Type u} [Preorder I] (i : I) : Set I :=
  Set.Ici i

/-- Membership in `upset i` is `i ≤ j`. -/
@[simp]
theorem mem_upset_iff {I : Type u} [Preorder I] {i j : I} :
    j ∈ upset i ↔ i ≤ j := by
  rfl

/-- Every index lies in its own upset. -/
theorem self_mem_upset {I : Type u} [Preorder I] (i : I) : i ∈ upset i := by
  exact le_refl i

/-- The upset operator is antitone in the preorder. -/
theorem upset_anti {I : Type u} [Preorder I] {i j : I} (h : i ≤ j) :
    upset j ⊆ upset i := by
  intro _ hjk
  exact le_trans h hjk

/-- The axiom-filtered upset `↑ᵃ(i) = {j ∈ I | i ≤ j ∧ a ∈ f(j)}`. -/
def FunctorialSignature.upsetAx {I : Type u} [Preorder I]
    (sig : FunctorialSignature I) (a : FunctorialAxiom) (i : I) : Set I :=
  {j : I | i ≤ j ∧ a ∈ sig.axioms j}

/-- The persistence upset `↑⁴(i) = {j ∈ I | i ≤ j ∧ 4 ∈ f(j)}` (`main.tex:676, 704`). -/
def FunctorialSignature.upsetFour {I : Type u} [Preorder I]
    (sig : FunctorialSignature I) (i : I) : Set I :=
  sig.upsetAx .Four i

/-- Membership characterization for `FunctorialSignature.upsetAx`. -/
theorem FunctorialSignature.mem_upsetAx_iff {I : Type u} [Preorder I]
    {sig : FunctorialSignature I} {a : FunctorialAxiom} {i j : I} :
    j ∈ sig.upsetAx a i ↔ i ≤ j ∧ a ∈ sig.axioms j := by
  rfl

/-- Membership characterization for `FunctorialSignature.upsetFour`. -/
theorem FunctorialSignature.mem_upsetFour_iff {I : Type u} [Preorder I]
    {sig : FunctorialSignature I} {i j : I} :
    j ∈ sig.upsetFour i ↔ i ≤ j ∧ FunctorialAxiom.Four ∈ sig.axioms j := by
  rfl

/-- Every axiom-filtered upset is contained in the principal upset `↑(i)`. -/
theorem FunctorialSignature.upsetAx_subset_upset {I : Type u} [Preorder I]
    (sig : FunctorialSignature I) (a : FunctorialAxiom) (i : I) :
    sig.upsetAx a i ⊆ upset i := by
  intro _ h
  exact h.1

/-- If `4 ∈ f(i)`, upward closure makes `↑⁴(i)` coincide with the entire principal upset `↑(i)`. -/
theorem FunctorialSignature.upsetFour_eq_upset_of_mem {I : Type u} [Preorder I]
    {sig : FunctorialSignature I} {i : I} (h4 : FunctorialAxiom.Four ∈ sig.axioms i) :
    sig.upsetFour i = upset i := by
  ext j
  constructor
  · intro hj
    exact hj.1
  · intro hij
    exact ⟨hij, sig.upward_closed hij h4⟩

/-! ## Formulas -/

/-- Formulas of non-commutative, non-associative multi-modal linear logic, including the
multiplicative disjunction `⅋` and constant `⊥` used in the linear nested sequent formula
interpretation `ι` (`main.tex:513, 646, 663`). -/
inductive Formula (I : Type u) (Atom : Type v) : Type (max u v) where
  /-- Atomic proposition. -/
  | atom (a : Atom)
  /-- Multiplicative truth `1`. -/
  | one
  /-- Additive falsity `0`. -/
  | zero
  /-- Multiplicative falsity `⊥`. -/
  | bot
  /-- Multiplicative conjunction `⊗`. -/
  | tensor (A B : Formula I Atom)
  /-- Multiplicative disjunction `⅋`. -/
  | parr (A B : Formula I Atom)
  /-- Additive conjunction `&`. -/
  | with (A B : Formula I Atom)
  /-- Additive disjunction `⊕`. -/
  | oplus (A B : Formula I Atom)
  /-- Right linear implication (right residual) `⊸`. -/
  | limp (A B : Formula I Atom)
  /-- Left linear implication (left residual) `∘-`. -/
  | bla (A B : Formula I Atom)
  /-- Subexponential / modal box `!ⁱ`. -/
  | bang (i : I) (A : Formula I Atom)
  /-- Subexponential / modal diamond `?ⁱ`. -/
  | quest (i : I) (A : Formula I Atom)
  deriving DecidableEq

/-- Predicate asserting that a formula is an atomic proposition. -/
def Formula.IsAtomic {I : Type u} {Atom : Type v} : Formula I Atom → Prop
  | .atom _ => True
  | _ => False

/-- Every `Formula.atom a` satisfies `Formula.IsAtomic`. -/
@[simp]
theorem Formula.isAtomic_atom {I : Type u} {Atom : Type v} (a : Atom) :
    (Formula.atom a : Formula I Atom).IsAtomic := by
  trivial

/-- No formula is equal to a modalized copy of itself. -/
theorem Formula.bang_ne_self {I : Type u} {Atom : Type v} (i : I) (A : Formula I Atom) :
    Formula.bang i A ≠ A := by
  intro h
  have hsz : sizeOf (Formula.bang i A) = sizeOf A := congrArg sizeOf h
  simp only [Formula.bang.sizeOf_spec] at hsz
  omega

/-- Tensor fold `⊗ Γ` of a list of formulas (`main.tex:645, 660`). -/
def Formula.bigTensorList {I : Type u} {Atom : Type v} :
    List (Formula I Atom) → Formula I Atom
  | [] => .one
  | [A] => A
  | A :: B :: rest => .tensor A (bigTensorList (B :: rest))

/-- Tensor fold of the empty list is `1`. -/
@[simp]
theorem Formula.bigTensorList_nil {I : Type u} {Atom : Type v} :
    Formula.bigTensorList ([] : List (Formula I Atom)) = .one := by
  rfl

/-- Tensor fold of a singleton list `[A]` is `A`. -/
@[simp]
theorem Formula.bigTensorList_singleton {I : Type u} {Atom : Type v} (A : Formula I Atom) :
    Formula.bigTensorList [A] = A := by
  rfl

/-- Tensor fold of a list of length at least two splits at its head. -/
@[simp]
theorem Formula.bigTensorList_cons_cons {I : Type u} {Atom : Type v}
    (A B : Formula I Atom) (rest : List (Formula I Atom)) :
    Formula.bigTensorList (A :: B :: rest) = .tensor A (Formula.bigTensorList (B :: rest)) := by
  rfl

/-- Interpretation of an optional intuitionistic right-hand side (`some F ↦ F`, `none ↦ ⊥`). -/
def Formula.ofOptionRhs {I : Type u} {Atom : Type v} :
    Option (Formula I Atom) → Formula I Atom
  | some F => F
  | none => .bot

/-- `ofOptionRhs (some F) = F`. -/
@[simp]
theorem Formula.ofOptionRhs_some {I : Type u} {Atom : Type v} (F : Formula I Atom) :
    Formula.ofOptionRhs (some F) = F := by
  rfl

/-- `ofOptionRhs none = ⊥`. -/
@[simp]
theorem Formula.ofOptionRhs_none {I : Type u} {Atom : Type v} :
    Formula.ofOptionRhs (none : Option (Formula I Atom)) = .bot := by
  rfl

/-! ## Tree-Shaped Contexts and Single-Hole Contexts -/

/-- Non-empty binary trees representing non-associative, non-commutative sequent contexts
(`main.tex:524`). -/
inductive NonEmptyTree (α : Type u) : Type u where
  /-- A leaf carrying a single element. -/
  | leaf (x : α)
  /-- A binary internal comma node joining left and right subtrees. -/
  | node (l r : NonEmptyTree α)
  deriving DecidableEq

/-- Tree-shaped sequent contexts: either the empty context `none` (`∅`) or a non-empty binary tree
`some t`, ensuring that the empty context acts as a strict unit for the comma constructor
(`main.tex:524, 533, 689`). -/
abbrev TreeCtx (α : Type u) : Type u :=
  Option (NonEmptyTree α)

/-- Smart comma constructor on `TreeCtx` with `none` as left and right unit. -/
def TreeCtx.mkNode {α : Type u} : TreeCtx α → TreeCtx α → TreeCtx α
  | none, t => t
  | t, none => t
  | some l, some r => some (.node l r)

/-- Left unit law for `TreeCtx.mkNode`. -/
@[simp]
theorem TreeCtx.mkNode_none_left {α : Type u} (t : TreeCtx α) :
    TreeCtx.mkNode none t = t := by
  rfl

/-- Right unit law for `TreeCtx.mkNode`. -/
@[simp]
theorem TreeCtx.mkNode_none_right {α : Type u} (t : TreeCtx α) :
    TreeCtx.mkNode t none = t := by
  cases t <;> rfl

/-- Binary node equation for `TreeCtx.mkNode`. -/
@[simp]
theorem TreeCtx.mkNode_some_some {α : Type u} (l r : NonEmptyTree α) :
    TreeCtx.mkNode (some l) (some r) = some (.node l r) := by
  rfl

/-- Functorial map on `NonEmptyTree`. -/
def NonEmptyTree.map {α : Type u} {β : Type v} (f : α → β) :
    NonEmptyTree α → NonEmptyTree β
  | .leaf x => .leaf (f x)
  | .node l r => .node (l.map f) (r.map f)

/-- `NonEmptyTree.map` on a leaf. -/
@[simp]
theorem NonEmptyTree.map_leaf {α : Type u} {β : Type v} (f : α → β) (x : α) :
    (NonEmptyTree.leaf x).map f = .leaf (f x) := by
  rfl

/-- `NonEmptyTree.map` on a binary node. -/
@[simp]
theorem NonEmptyTree.map_node {α : Type u} {β : Type v} (f : α → β) (l r : NonEmptyTree α) :
    (NonEmptyTree.node l r).map f = .node (l.map f) (r.map f) := by
  rfl

/-- Functorial map on `TreeCtx`. -/
def TreeCtx.map {α : Type u} {β : Type v} (f : α → β) : TreeCtx α → TreeCtx β
  | none => none
  | some t => some (t.map f)

/-- `TreeCtx.map` on `none`. -/
@[simp]
theorem TreeCtx.map_none {α : Type u} {β : Type v} (f : α → β) :
    TreeCtx.map f none = none := by
  rfl

/-- `TreeCtx.map` on `some t`. -/
@[simp]
theorem TreeCtx.map_some {α : Type u} {β : Type v} (f : α → β) (t : NonEmptyTree α) :
    TreeCtx.map f (some t) = some (t.map f) := by
  rfl

/-- `TreeCtx.map` commutes with `TreeCtx.mkNode`. -/
theorem TreeCtx.map_mkNode {α : Type u} {β : Type v} (f : α → β) (Γ Δ : TreeCtx α) :
    TreeCtx.map f (TreeCtx.mkNode Γ Δ) = TreeCtx.mkNode (TreeCtx.map f Γ) (TreeCtx.map f Δ) := by
  cases Γ <;> cases Δ <;> rfl

/-- In-order list of leaves of a `NonEmptyTree`. -/
def NonEmptyTree.leaves {α : Type u} : NonEmptyTree α → List α
  | .leaf x => [x]
  | .node l r => l.leaves ++ r.leaves

/-- Leaves of a single-leaf tree. -/
@[simp]
theorem NonEmptyTree.leaves_leaf {α : Type u} (x : α) :
    (NonEmptyTree.leaf x).leaves = [x] := by
  rfl

/-- Leaves of a binary node. -/
@[simp]
theorem NonEmptyTree.leaves_node {α : Type u} (l r : NonEmptyTree α) :
    (NonEmptyTree.node l r).leaves = l.leaves ++ r.leaves := by
  rfl

/-- Leaves of a `NonEmptyTree` are always non-empty. -/
theorem NonEmptyTree.leaves_ne_nil {α : Type u} (t : NonEmptyTree α) :
    t.leaves ≠ [] := by
  induction t with
  | leaf x => simp
  | node l r ihl _ =>
    simp only [leaves_node, ne_eq, List.append_eq_nil_iff]
    intro h
    exact ihl h.1

/-- In-order list of leaves of a `TreeCtx`. -/
def TreeCtx.leaves {α : Type u} : TreeCtx α → List α
  | none => []
  | some t => t.leaves

/-- Leaves of `none`. -/
@[simp]
theorem TreeCtx.leaves_none {α : Type u} :
    TreeCtx.leaves (none : TreeCtx α) = [] := by
  rfl

/-- Leaves of `some t`. -/
@[simp]
theorem TreeCtx.leaves_some {α : Type u} (t : NonEmptyTree α) :
    TreeCtx.leaves (some t) = t.leaves := by
  rfl

/-- Leaves of `mkNode` concatenate left-to-right. -/
@[simp]
theorem TreeCtx.leaves_mkNode {α : Type u} (Γ Δ : TreeCtx α) :
    (TreeCtx.mkNode Γ Δ).leaves = Γ.leaves ++ Δ.leaves := by
  cases Γ <;> cases Δ <;> simp

/-- Universal predicate over all leaves of a `NonEmptyTree`. -/
def NonEmptyTree.AllLeaves {α : Type u} (P : α → Prop) : NonEmptyTree α → Prop
  | .leaf x => P x
  | .node l r => l.AllLeaves P ∧ r.AllLeaves P

/-- `NonEmptyTree.AllLeaves` on a leaf. -/
@[simp]
theorem NonEmptyTree.allLeaves_leaf {α : Type u} (P : α → Prop) (x : α) :
    (NonEmptyTree.leaf x).AllLeaves P ↔ P x := by
  rfl

/-- `NonEmptyTree.AllLeaves` on a binary node. -/
theorem NonEmptyTree.allLeaves_node_iff {α : Type u} (P : α → Prop) (l r : NonEmptyTree α) :
    (NonEmptyTree.node l r).AllLeaves P ↔ l.AllLeaves P ∧ r.AllLeaves P := by
  rfl

/-- `NonEmptyTree.AllLeaves` is equivalent to every member of `leaves` satisfying `P`. -/
theorem NonEmptyTree.allLeaves_iff_forall_mem_leaves {α : Type u} (P : α → Prop)
    (t : NonEmptyTree α) :
    t.AllLeaves P ↔ ∀ x ∈ t.leaves, P x := by
  induction t with
  | leaf x => simp
  | node l r ihl ihr =>
    simp only [allLeaves_node_iff, leaves_node, List.mem_append, ihl, ihr]
    constructor
    · rintro ⟨hl, hr⟩ x (hx | hx)
      · exact hl x hx
      · exact hr x hx
    · intro h
      exact ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩

/-- Universal predicate over all leaves of a `TreeCtx`. -/
def TreeCtx.AllLeaves {α : Type u} (P : α → Prop) : TreeCtx α → Prop
  | none => True
  | some t => t.AllLeaves P

/-- `TreeCtx.AllLeaves` on `none`. -/
@[simp]
theorem TreeCtx.allLeaves_none {α : Type u} (P : α → Prop) :
    TreeCtx.AllLeaves P none := by
  trivial

/-- `TreeCtx.AllLeaves` on `some t`. -/
@[simp]
theorem TreeCtx.allLeaves_some {α : Type u} (P : α → Prop) (t : NonEmptyTree α) :
    TreeCtx.AllLeaves P (some t) ↔ t.AllLeaves P := by
  rfl

/-- `TreeCtx.AllLeaves` on `mkNode`. -/
theorem TreeCtx.allLeaves_mkNode_iff {α : Type u} (P : α → Prop) (Γ Δ : TreeCtx α) :
    TreeCtx.AllLeaves P (TreeCtx.mkNode Γ Δ) ↔
      TreeCtx.AllLeaves P Γ ∧ TreeCtx.AllLeaves P Δ := by
  cases Γ <;> cases Δ <;> simp [NonEmptyTree.allLeaves_node_iff]

/-- `TreeCtx.AllLeaves` is equivalent to every member of `TreeCtx.leaves` satisfying `P`. -/
theorem TreeCtx.allLeaves_iff_forall_mem_leaves {α : Type u} (P : α → Prop) (Γ : TreeCtx α) :
    TreeCtx.AllLeaves P Γ ↔ ∀ x ∈ Γ.leaves, P x := by
  cases Γ with
  | none => simp
  | some t => exact t.allLeaves_iff_forall_mem_leaves P

/-- Parenthesis-preserving tensor fold of a non-empty tree of formulas. -/
def NonEmptyTree.bigTensor {I : Type u} {Atom : Type v} :
    NonEmptyTree (Formula I Atom) → Formula I Atom
  | .leaf A => A
  | .node l r => .tensor l.bigTensor r.bigTensor

/-- `NonEmptyTree.bigTensor` on a leaf. -/
@[simp]
theorem NonEmptyTree.bigTensor_leaf {I : Type u} {Atom : Type v} (A : Formula I Atom) :
    (NonEmptyTree.leaf A).bigTensor = A := by
  rfl

/-- `NonEmptyTree.bigTensor` on a node. -/
@[simp]
theorem NonEmptyTree.bigTensor_node {I : Type u} {Atom : Type v}
    (l r : NonEmptyTree (Formula I Atom)) :
    (NonEmptyTree.node l r).bigTensor = .tensor l.bigTensor r.bigTensor := by
  rfl

/-- Parenthesis-preserving tensor fold of a `TreeCtx` of formulas. -/
def TreeCtx.bigTensor {I : Type u} {Atom : Type v} :
    TreeCtx (Formula I Atom) → Formula I Atom
  | none => .one
  | some t => t.bigTensor

/-- `TreeCtx.bigTensor` on `none`. -/
@[simp]
theorem TreeCtx.bigTensor_none {I : Type u} {Atom : Type v} :
    TreeCtx.bigTensor (none : TreeCtx (Formula I Atom)) = .one := by
  rfl

/-- `TreeCtx.bigTensor` on `some t`. -/
@[simp]
theorem TreeCtx.bigTensor_some {I : Type u} {Atom : Type v}
    (t : NonEmptyTree (Formula I Atom)) :
    TreeCtx.bigTensor (some t) = t.bigTensor := by
  rfl

/-- Single-hole contexts `Γ{·}` for deep-inference rules on tree-shaped contexts
(`main.tex:526-530`). -/
inductive TreeHole (α : Type u) : Type u where
  /-- The root hole `{·}`. -/
  | top
  /-- Descending into the left child of a binary node `(c{·}, r)`. -/
  | left (c : TreeHole α) (r : NonEmptyTree α)
  /-- Descending into the right child of a binary node `(l, c{·})`. -/
  | right (l : NonEmptyTree α) (c : TreeHole α)
  deriving DecidableEq

/-- Substitutes a `TreeCtx` into the hole of a `TreeHole`, automatically collapsing empty
children via `TreeCtx.mkNode`. -/
def TreeHole.fill {α : Type u} : TreeHole α → TreeCtx α → TreeCtx α
  | .top, t => t
  | .left c r, t => TreeCtx.mkNode (c.fill t) (some r)
  | .right l c, t => TreeCtx.mkNode (some l) (c.fill t)

/-- `TreeHole.fill` at the root hole. -/
@[simp]
theorem TreeHole.fill_top {α : Type u} (t : TreeCtx α) :
    (TreeHole.top : TreeHole α).fill t = t := by
  rfl

/-- `TreeHole.fill` in the left branch. -/
@[simp]
theorem TreeHole.fill_left {α : Type u} (c : TreeHole α) (r : NonEmptyTree α) (t : TreeCtx α) :
    (TreeHole.left c r).fill t = TreeCtx.mkNode (c.fill t) (some r) := by
  rfl

/-- `TreeHole.fill` in the right branch. -/
@[simp]
theorem TreeHole.fill_right {α : Type u} (l : NonEmptyTree α) (c : TreeHole α) (t : TreeCtx α) :
    (TreeHole.right l c).fill t = TreeCtx.mkNode (some l) (c.fill t) := by
  rfl

/-- `TreeCtx` carries a canonical single-hole context instance in `Cslib.HasContext`. -/
instance instHasContextTreeCtx {α : Type u} : Cslib.HasContext (TreeCtx α) where
  Context := TreeHole α
  fill := TreeHole.fill

/-- Composition of two single-hole tree contexts. -/
def TreeHole.comp {α : Type u} : TreeHole α → TreeHole α → TreeHole α
  | .top, inner => inner
  | .left c r, inner => .left (c.comp inner) r
  | .right l c, inner => .right l (c.comp inner)

/-- Filling a composed hole is iterated filling. -/
theorem TreeHole.fill_comp {α : Type u} (outer inner : TreeHole α) (t : TreeCtx α) :
    (outer.comp inner).fill t = outer.fill (inner.fill t) := by
  induction outer with
  | top => rfl
  | left c r ih => simp [comp, ih]
  | right l c ih => simp [comp, ih]

/-- Replacing the hole in `c` yields leaves of the form `l ++ t.leaves ++ r` with `l, r`
independent of `t`. -/
theorem TreeHole.leaves_fill_decomp {α : Type u} (c : TreeHole α) :
    ∃ l r : List α, ∀ t : TreeCtx α, (c.fill t).leaves = l ++ t.leaves ++ r := by
  induction c with
  | top =>
    refine ⟨[], [], fun t ↦ ?_⟩
    simp
  | left c rhs ih =>
    rcases ih with ⟨l, r, h⟩
    refine ⟨l, r ++ rhs.leaves, fun t ↦ ?_⟩
    simp [h t, List.append_assoc]
  | right lhs c ih =>
    rcases ih with ⟨l, r, h⟩
    refine ⟨lhs.leaves ++ l, r, fun t ↦ ?_⟩
    simp [h t, List.append_assoc]

/-- Filling `c` preserves `AllLeaves P` when both the context's sibling leaves and the plugged
tree satisfy `P`. -/
theorem TreeHole.allLeaves_fill_of {α : Type u} {P : α → Prop} {c : TreeHole α}
    {t t' : TreeCtx α} (h : TreeCtx.AllLeaves P (c.fill t)) (ht' : TreeCtx.AllLeaves P t') :
    TreeCtx.AllLeaves P (c.fill t') := by
  induction c with
  | top => exact ht'
  | left c r ih =>
    rw [fill_left, TreeCtx.allLeaves_mkNode_iff] at h ⊢
    exact ⟨ih h.1, h.2⟩
  | right l c ih =>
    rw [fill_right, TreeCtx.allLeaves_mkNode_iff] at h ⊢
    exact ⟨h.1, ih h.2⟩

/-- If every leaf of `c.fill t` satisfies `P`, then every leaf of `t` satisfies `P`. -/
theorem TreeHole.allLeaves_of_fill {α : Type u} {P : α → Prop} {c : TreeHole α} {t : TreeCtx α}
    (h : TreeCtx.AllLeaves P (c.fill t)) : TreeCtx.AllLeaves P t := by
  induction c with
  | top => exact h
  | left c r ih =>
    rw [fill_left, TreeCtx.allLeaves_mkNode_iff] at h
    exact ih h.1
  | right l c ih =>
    rw [fill_right, TreeCtx.allLeaves_mkNode_iff] at h
    exact ih h.2

/-! ## Skeletons and Synchronized Tree Positions -/

/-- A skeleton tree `Γ°` whose leaves are either empty holes `none` (`{}`) or filled formulas
`some F` (`main.tex:689`). -/
abbrev Skeleton (I : Type u) (Atom : Type v) : Type (max u v) :=
  TreeCtx (Option (Formula I Atom))

/-- Embeds a fully populated `TreeCtx` into a `Skeleton` with every leaf filled (`some F`). -/
def TreeCtx.toSkeleton {I : Type u} {Atom : Type v}
    (Γ : TreeCtx (Formula I Atom)) : Skeleton I Atom :=
  Γ.map some

/-- Replaces every leaf of `Γ` with an empty hole `none`, forming the underlying skeleton `Γ°`
(`main.tex:689`). -/
def TreeCtx.skeleton {I : Type u} {Atom : Type v}
    (Γ : TreeCtx (Formula I Atom)) : Skeleton I Atom :=
  Γ.map (fun _ ↦ none)

/-- `toSkeleton` on `none`. -/
@[simp]
theorem TreeCtx.toSkeleton_none {I : Type u} {Atom : Type v} :
    TreeCtx.toSkeleton (none : TreeCtx (Formula I Atom)) = none := by
  rfl

/-- `toSkeleton` on `some t`. -/
@[simp]
theorem TreeCtx.toSkeleton_some {I : Type u} {Atom : Type v}
    (t : NonEmptyTree (Formula I Atom)) :
    TreeCtx.toSkeleton (some t) = some (t.map some) := by
  rfl

/-- `skeleton` on `none`. -/
@[simp]
theorem TreeCtx.skeleton_none {I : Type u} {Atom : Type v} :
    TreeCtx.skeleton (none : TreeCtx (Formula I Atom)) = none := by
  rfl

/-- `skeleton` on `some t`. -/
@[simp]
theorem TreeCtx.skeleton_some {I : Type u} {Atom : Type v}
    (t : NonEmptyTree (Formula I Atom)) :
    TreeCtx.skeleton (some t) = some (t.map (fun _ ↦ none)) := by
  rfl

/-- Removes all empty holes `none` from a non-empty skeleton tree, collapsing binary nodes whose
children become empty (`main.tex:689`). -/
def NonEmptyTree.prune {α : Type u} : NonEmptyTree (Option α) → TreeCtx α
  | .leaf none => none
  | .leaf (some x) => some (.leaf x)
  | .node l r => TreeCtx.mkNode l.prune r.prune

/-- `NonEmptyTree.prune` on an empty hole leaf. -/
@[simp]
theorem NonEmptyTree.prune_leaf_none {α : Type u} :
    (NonEmptyTree.leaf (none : Option α)).prune = none := by
  rfl

/-- `NonEmptyTree.prune` on a filled leaf. -/
@[simp]
theorem NonEmptyTree.prune_leaf_some {α : Type u} (x : α) :
    (NonEmptyTree.leaf (some x)).prune = some (.leaf x) := by
  rfl

/-- `NonEmptyTree.prune` on a binary node. -/
@[simp]
theorem NonEmptyTree.prune_node {α : Type u} (l r : NonEmptyTree (Option α)) :
    (NonEmptyTree.node l r).prune = TreeCtx.mkNode l.prune r.prune := by
  rfl

/-- Removes all empty holes `none` from a skeleton `S` (`main.tex:689`). -/
def Skeleton.prune {I : Type u} {Atom : Type v} :
    Skeleton I Atom → TreeCtx (Formula I Atom)
  | none => none
  | some t => t.prune

/-- `Skeleton.prune` on `none`. -/
@[simp]
theorem Skeleton.prune_none {I : Type u} {Atom : Type v} :
    Skeleton.prune (none : Skeleton I Atom) = none := by
  rfl

/-- `Skeleton.prune` on `some t`. -/
@[simp]
theorem Skeleton.prune_some {I : Type u} {Atom : Type v}
    (t : NonEmptyTree (Option (Formula I Atom))) :
    Skeleton.prune (some t) = t.prune := by
  rfl

/-- Pruning a fully populated skeleton `Γ.toSkeleton` recovers `Γ`. -/
@[simp]
theorem Skeleton.prune_toSkeleton {I : Type u} {Atom : Type v}
    (Γ : TreeCtx (Formula I Atom)) :
    Skeleton.prune Γ.toSkeleton = Γ := by
  cases Γ with
  | none => rfl
  | some t =>
    change (t.map some).prune = some t
    induction t with
    | leaf x => rfl
    | node l r ihl ihr => simp [ihl, ihr]

/-- Pruning a pure hole skeleton `Γ.skeleton` removes every hole, yielding the empty context. -/
@[simp]
theorem Skeleton.prune_skeleton {I : Type u} {Atom : Type v}
    (Γ : TreeCtx (Formula I Atom)) :
    Skeleton.prune Γ.skeleton = none := by
  cases Γ with
  | none => rfl
  | some t =>
    change (t.map (fun _ ↦ none)).prune = none
    induction t with
    | leaf x => rfl
    | node l r ihl ihr => simp [ihl, ihr]

/-- A skeleton is empty (`ℰ`) when every leaf is an unfilled hole `none`. -/
def Skeleton.AllEmpty {I : Type u} {Atom : Type v} (S : Skeleton I Atom) : Prop :=
  TreeCtx.AllLeaves (· = none) S

/-- The empty skeleton `none` is all empty. -/
@[simp]
theorem Skeleton.allEmpty_none {I : Type u} {Atom : Type v} :
    Skeleton.AllEmpty (none : Skeleton I Atom) := by
  trivial

/-- `Skeleton.AllEmpty` on a non-empty skeleton tree. -/
@[simp]
theorem Skeleton.allEmpty_some {I : Type u} {Atom : Type v}
    (t : NonEmptyTree (Option (Formula I Atom))) :
    Skeleton.AllEmpty (some t) ↔ t.AllLeaves (· = none) := by
  rfl

/-- Every newly formed skeleton `Γ°` is all empty. -/
theorem Skeleton.allEmpty_skeleton {I : Type u} {Atom : Type v}
    (Γ : TreeCtx (Formula I Atom)) :
    Skeleton.AllEmpty Γ.skeleton := by
  cases Γ with
  | none => trivial
  | some t =>
    change (t.map (fun _ ↦ none)).AllLeaves (· = none)
    induction t with
    | leaf _ => rfl
    | node l r ihl ihr => exact ⟨ihl, ihr⟩

/-- If a skeleton is all empty, pruning it yields `none`. -/
theorem Skeleton.prune_eq_none_of_allEmpty {I : Type u} {Atom : Type v}
    {S : Skeleton I Atom} (h : S.AllEmpty) :
    S.prune = none := by
  cases S with
  | none => rfl
  | some t =>
    change t.prune = none
    induction t with
    | leaf o =>
      have ho : o = none := h
      subst ho
      rfl
    | node l r ihl ihr =>
      simp [ihl h.1, ihr h.2]

/-- `NonEmptyTree.SameShape t₁ t₂` holds when `t₁` and `t₂` have the exact same binary tree
structure, ignoring leaf labels. -/
inductive NonEmptyTree.SameShape {α : Type u} {β : Type v} :
    NonEmptyTree α → NonEmptyTree β → Prop where
  /-- Any two leaves have the same shape. -/
  | leaf (x : α) (y : β) : SameShape (.leaf x) (.leaf y)
  /-- Two binary nodes have the same shape when their left and right children do. -/
  | node {l₁ r₁ : NonEmptyTree α} {l₂ r₂ : NonEmptyTree β}
      (hl : SameShape l₁ l₂) (hr : SameShape r₁ r₂) :
      SameShape (.node l₁ r₁) (.node l₂ r₂)

/-- `TreeCtx.SameShape` lifts `NonEmptyTree.SameShape` to `TreeCtx`. -/
inductive TreeCtx.SameShape {α : Type u} {β : Type v} : TreeCtx α → TreeCtx β → Prop where
  /-- Two empty tree contexts have the same shape. -/
  | none : SameShape none none
  /-- Two non-empty tree contexts have the same shape when their underlying trees do. -/
  | some {t₁ : NonEmptyTree α} {t₂ : NonEmptyTree β} (h : NonEmptyTree.SameShape t₁ t₂) :
      SameShape (some t₁) (some t₂)

/-- Mapping leaves preserves binary tree shape. -/
theorem NonEmptyTree.sameShape_map {α : Type u} {β : Type v} {γ : Type w}
    (f : α → β) (g : α → γ) (t : NonEmptyTree α) :
    NonEmptyTree.SameShape (t.map f) (t.map g) := by
  induction t with
  | leaf x => exact .leaf (f x) (g x)
  | node l r ihl ihr => exact .node ihl ihr

/-- `Γ.toSkeleton` and `Γ.skeleton` always have the exact same tree shape. -/
theorem TreeCtx.sameShape_toSkeleton_skeleton {I : Type u} {Atom : Type v}
    (Γ : TreeCtx (Formula I Atom)) :
    TreeCtx.SameShape Γ.toSkeleton Γ.skeleton := by
  cases Γ with
  | none => exact .none
  | some t => exact .some (t.sameShape_map some (fun _ ↦ none))

/-- Synchronized single-leaf update across a pair of same-shape non-empty skeleton trees
`(t₁, t₂) ↦ (t₁', t₂')` at the same tree position (`main.tex:693-700`). -/
inductive SyncTreeStep {α : Type u}
    (P : Option α → Option α → Option α → Option α → Prop) :
    NonEmptyTree (Option α) → NonEmptyTree (Option α) →
    NonEmptyTree (Option α) → NonEmptyTree (Option α) → Prop where
  /-- Update at the highlighted leaf position. -/
  | leaf {a₁ a₂ b₁ b₂ : Option α} (h : P a₁ a₂ b₁ b₂) :
      SyncTreeStep P (.leaf a₁) (.leaf a₂) (.leaf b₁) (.leaf b₂)
  /-- Descend into the left subtree of both trees simultaneously. -/
  | left {l₁ l₂ l₁' l₂' r₁ r₂ : NonEmptyTree (Option α)}
      (h : SyncTreeStep P l₁ l₂ l₁' l₂') :
      SyncTreeStep P (.node l₁ r₁) (.node l₂ r₂) (.node l₁' r₁) (.node l₂' r₂)
  /-- Descend into the right subtree of both trees simultaneously. -/
  | right {l₁ l₂ r₁ r₂ r₁' r₂' : NonEmptyTree (Option α)}
      (h : SyncTreeStep P r₁ r₂ r₁' r₂') :
      SyncTreeStep P (.node l₁ r₁) (.node l₂ r₂) (.node l₁ r₁') (.node l₂ r₂')

/-- Synchronized single-leaf update lifted to `TreeCtx (Option α)`. -/
inductive SyncStep {α : Type u}
    (P : Option α → Option α → Option α → Option α → Prop) :
    TreeCtx (Option α) → TreeCtx (Option α) →
    TreeCtx (Option α) → TreeCtx (Option α) → Prop where
  /-- Apply `SyncTreeStep` to two non-empty skeleton trees. -/
  | some {t₁ t₂ t₁' t₂' : NonEmptyTree (Option α)}
      (h : SyncTreeStep P t₁ t₂ t₁' t₂') :
      SyncStep P (some t₁) (some t₂) (some t₁') (some t₂')

/-- Synchronized steps preserve `NonEmptyTree.SameShape`. -/
theorem SyncTreeStep.sameShape {α : Type u}
    {P : Option α → Option α → Option α → Option α → Prop}
    {t₁ t₂ t₁' t₂' : NonEmptyTree (Option α)}
    (hs : NonEmptyTree.SameShape t₁ t₂) (hstep : SyncTreeStep P t₁ t₂ t₁' t₂') :
    NonEmptyTree.SameShape t₁' t₂' := by
  induction hstep with
  | leaf _ => exact .leaf _ _
  | left _ ih =>
    cases hs with
    | node hl hr => exact .node (ih hl) hr
  | right _ ih =>
    cases hs with
    | node hl hr => exact .node hl (ih hr)

/-- Synchronized steps preserve `TreeCtx.SameShape`. -/
theorem SyncStep.sameShape {α : Type u}
    {P : Option α → Option α → Option α → Option α → Prop}
    {S₁ S₂ S₁' S₂' : TreeCtx (Option α)}
    (hs : TreeCtx.SameShape S₁ S₂) (hstep : SyncStep P S₁ S₂ S₁' S₂') :
    TreeCtx.SameShape S₁' S₂' := by
  cases hstep with
  | some ht =>
    cases hs with
    | some hts => exact .some (ht.sameShape hts)

/-! ## Linear Nested Sequents and End-Active Calculi (Definitions 2 and 3) -/

/-- Plain linear nested sequents (`LNS`) over a sequent type `Seq`
(Definition 2, `main.tex:581-600`):
(i) every sequent is an `LNS`;
(ii) prepending a sequent via `//` to an `LNS` yields an `LNS`. -/
inductive LNS (Seq : Type u) : Type u where
  /-- A single-component linear nested sequent `Γ ⇒ Δ`. -/
  | single (s : Seq)
  /-- A nested sequent `Γ ⇒ Δ // 𝒢`. -/
  | nest (s : Seq) (rest : LNS Seq)
  deriving DecidableEq

/-- Ordered list of components of an `LNS`. -/
def LNS.components {Seq : Type u} : LNS Seq → List Seq
  | .single s => [s]
  | .nest s rest => s :: rest.components

/-- Components of a single-component `LNS`. -/
@[simp]
theorem LNS.components_single {Seq : Type u} (s : Seq) :
    (LNS.single s).components = [s] := by
  rfl

/-- Components of a nested `LNS`. -/
@[simp]
theorem LNS.components_nest {Seq : Type u} (s : Seq) (rest : LNS Seq) :
    (LNS.nest s rest).components = s :: rest.components := by
  rfl

/-- Every `LNS` has a non-empty list of components. -/
theorem LNS.components_ne_nil {Seq : Type u} (G : LNS Seq) :
    G.components ≠ [] := by
  cases G <;> simp

/-- Number of components in an `LNS`. -/
def LNS.length {Seq : Type u} : LNS Seq → ℕ
  | .single _ => 1
  | .nest _ rest => rest.length + 1

/-- Length equals the length of `components`. -/
theorem LNS.length_eq_components_length {Seq : Type u} (G : LNS Seq) :
    G.length = G.components.length := by
  induction G with
  | single _ => rfl
  | nest _ rest ih => simp [length, ih]

/-- The rightmost component of an `LNS`. -/
def LNS.rightmost {Seq : Type u} : LNS Seq → Seq
  | .single s => s
  | .nest _ rest => rest.rightmost

/-- Concatenation `𝒢 // ℋ` of two linear nested sequents. -/
def LNS.append {Seq : Type u} : LNS Seq → LNS Seq → LNS Seq
  | .single s, H => .nest s H
  | .nest s rest, H => .nest s (rest.append H)

/-- Equivalence between `LNS Seq` and non-empty finite lists of sequents (`main.tex:601`). -/
def LNS.ofNonemptyList {Seq : Type u} : (l : List Seq) → l ≠ [] → LNS Seq
  | [], h => absurd rfl h
  | [s], _ => .single s
  | s :: t :: rest, _ => .nest s (ofNonemptyList (t :: rest) (List.cons_ne_nil _ _))

/-- `components` is left inverse to `ofNonemptyList`. -/
theorem LNS.components_ofNonemptyList {Seq : Type u} (l : List Seq) (hl : l ≠ []) :
    (LNS.ofNonemptyList l hl).components = l := by
  match l with
  | [] => exact absurd rfl hl
  | [s] => rfl
  | s :: t :: rest =>
    simp [ofNonemptyList, components_ofNonemptyList (t :: rest) (List.cons_ne_nil _ _)]

/-- `ofNonemptyList` is left inverse to `components`. -/
theorem LNS.ofNonemptyList_components {Seq : Type u} (G : LNS Seq) :
    LNS.ofNonemptyList G.components G.components_ne_nil = G := by
  induction G with
  | single s => rfl
  | nest s rest ih =>
    cases h : rest.components with
    | nil => exact absurd h rest.components_ne_nil
    | cons t ts =>
      simp only [components_nest, h, ofNonemptyList]
      congr 1
      have : LNS.ofNonemptyList (t :: ts) (List.cons_ne_nil t ts) =
          LNS.ofNonemptyList rest.components rest.components_ne_nil := by
        simp [h]
      rw [this, ih]

/-- Bijection between `LNS Seq` and non-empty finite lists of sequents (`main.tex:601`). -/
def LNS.equivNonemptyList (Seq : Type u) : LNS Seq ≃ {l : List Seq // l ≠ []} where
  toFun G := ⟨G.components, G.components_ne_nil⟩
  invFun l := LNS.ofNonemptyList l.1 l.2
  left_inv G := G.ofNonemptyList_components
  right_inv l := Subtype.ext (LNS.components_ofNonemptyList l.1 l.2)

/-- Labeled linear nested sequents, where each nesting operator carries a label `lab : Lab`
(such as finished `//ⁱ` or unfinished `\\ⁱ` in `main.tex:655-656`). -/
inductive LabeledLNS (Seq : Type u) (Lab : Type v) : Type (max u v) where
  /-- Single component. -/
  | single (s : Seq)
  /-- Component followed by a labeled nesting separator and the rest of the `LNS`. -/
  | nest (s : Seq) (lab : Lab) (rest : LabeledLNS Seq Lab)
  deriving DecidableEq

/-- Ordered list of components of a `LabeledLNS`. -/
def LabeledLNS.components {Seq : Type u} {Lab : Type v} : LabeledLNS Seq Lab → List Seq
  | .single s => [s]
  | .nest s _ rest => s :: rest.components

/-- Components of a single-component `LabeledLNS`. -/
@[simp]
theorem LabeledLNS.components_single {Seq : Type u} {Lab : Type v} (s : Seq) :
    (LabeledLNS.single s : LabeledLNS Seq Lab).components = [s] := by
  rfl

/-- Components of a nested `LabeledLNS`. -/
@[simp]
theorem LabeledLNS.components_nest {Seq : Type u} {Lab : Type v}
    (s : Seq) (lab : Lab) (rest : LabeledLNS Seq Lab) :
    (LabeledLNS.nest s lab rest).components = s :: rest.components := by
  rfl

/-- Number of components in a `LabeledLNS`. -/
def LabeledLNS.length {Seq : Type u} {Lab : Type v} : LabeledLNS Seq Lab → ℕ
  | .single _ => 1
  | .nest _ _ rest => rest.length + 1

/-- Length of a single-component `LabeledLNS` is `1`. -/
@[simp]
theorem LabeledLNS.length_single {Seq : Type u} {Lab : Type v} (s : Seq) :
    (LabeledLNS.single s : LabeledLNS Seq Lab).length = 1 := by
  rfl

/-- Length of a nested `LabeledLNS`. -/
@[simp]
theorem LabeledLNS.length_nest {Seq : Type u} {Lab : Type v}
    (s : Seq) (lab : Lab) (rest : LabeledLNS Seq Lab) :
    (LabeledLNS.nest s lab rest).length = rest.length + 1 := by
  rfl

/-- Every `LabeledLNS` has positive length. -/
theorem LabeledLNS.length_pos {Seq : Type u} {Lab : Type v} (G : LabeledLNS Seq Lab) :
    0 < G.length := by
  cases G <;> simp

/-- Length equals the length of `components`. -/
theorem LabeledLNS.length_eq_components_length {Seq : Type u} {Lab : Type v}
    (G : LabeledLNS Seq Lab) :
    G.length = G.components.length := by
  induction G with
  | single _ => rfl
  | nest _ _ rest ih => simp [ih]

/-- The rightmost component of a `LabeledLNS`. -/
def LabeledLNS.rightmost {Seq : Type u} {Lab : Type v} : LabeledLNS Seq Lab → Seq
  | .single s => s
  | .nest _ _ rest => rest.rightmost

/-- Concatenation `𝒢 //ˡᵃᵇ ℋ` of two labeled linear nested sequents. -/
def LabeledLNS.append {Seq : Type u} {Lab : Type v} :
    LabeledLNS Seq Lab → Lab → LabeledLNS Seq Lab → LabeledLNS Seq Lab
  | .single s, lab, H => .nest s lab H
  | .nest s lab₀ rest, lab, H => .nest s lab₀ (rest.append lab H)

/-- Length of `LabeledLNS.append`. -/
@[simp]
theorem LabeledLNS.length_append {Seq : Type u} {Lab : Type v}
    (G : LabeledLNS Seq Lab) (lab : Lab) (H : LabeledLNS Seq Lab) :
    (G.append lab H).length = G.length + H.length := by
  induction G with
  | single s => simp [append, Nat.add_comm]
  | nest s lab₀ rest ih =>
    simp only [append, length_nest, ih]
    omega

/-- Components of `LabeledLNS.append`. -/
@[simp]
theorem LabeledLNS.components_append {Seq : Type u} {Lab : Type v}
    (G : LabeledLNS Seq Lab) (lab : Lab) (H : LabeledLNS Seq Lab) :
    (G.append lab H).components = G.components ++ H.components := by
  induction G with
  | single s => rfl
  | nest s lab₀ rest ih => simp [append, ih]

/-- Forgetting nesting labels maps `LabeledLNS Seq Lab` to `LNS Seq`. -/
def LabeledLNS.forgetLabels {Seq : Type u} {Lab : Type v} : LabeledLNS Seq Lab → LNS Seq
  | .single s => .single s
  | .nest s _ rest => .nest s rest.forgetLabels

/-- Prepends an optional passive left prefix `(pref, lab)` to an active suffix `tail`. -/
def LabeledLNS.withPrefix {Seq : Type u} {Lab : Type v}
    (P : Option (LabeledLNS Seq Lab × Lab)) (tail : LabeledLNS Seq Lab) :
    LabeledLNS Seq Lab :=
  match P with
  | none => tail
  | some (pref, lab) => pref.append lab tail

/-- `withPrefix none tail = tail`. -/
@[simp]
theorem LabeledLNS.withPrefix_none {Seq : Type u} {Lab : Type v} (tail : LabeledLNS Seq Lab) :
    LabeledLNS.withPrefix none tail = tail := by
  rfl

/-- `withPrefix (some (pref, lab)) tail = pref.append lab tail`. -/
@[simp]
theorem LabeledLNS.withPrefix_some {Seq : Type u} {Lab : Type v}
    (pref : LabeledLNS Seq Lab) (lab : Lab) (tail : LabeledLNS Seq Lab) :
    LabeledLNS.withPrefix (some (pref, lab)) tail = pref.append lab tail := by
  rfl

/-- A local linear nested sequent rule schema specifies the active premises and active conclusion
window of an inference rule. -/
@[ext]
structure LNSRuleSchema (Seq : Type u) (Lab : Type v) where
  /-- Active windows of the premises of the rule. -/
  premises : List (LabeledLNS Seq Lab)
  /-- Active window of the conclusion of the rule. -/
  conclusion : LabeledLNS Seq Lab

/-- A concrete application of an `LNSRuleSchema` inside an optional passive left prefix and
optional passive right suffix. -/
@[ext]
structure LNSRuleApp (Seq : Type u) (Lab : Type v) where
  /-- The underlying active-window rule schema. -/
  schema : LNSRuleSchema Seq Lab
  /-- Passive components strictly to the left of the active window. -/
  leftPrefix : Option (LabeledLNS Seq Lab × Lab)
  /-- Passive components strictly to the right of the active window. -/
  rightSuffix : Option (Lab × LabeledLNS Seq Lab)

/-- Wraps an active window inside the passive prefix and suffix of a rule application. -/
def LNSRuleApp.wrap {Seq : Type u} {Lab : Type v}
    (app : LNSRuleApp Seq Lab) (active : LabeledLNS Seq Lab) : LabeledLNS Seq Lab :=
  let withRight :=
    match app.rightSuffix with
    | none => active
    | some (lab, suf) => active.append lab suf
  LabeledLNS.withPrefix app.leftPrefix withRight

/-- The conclusion sequent of a rule application. -/
def LNSRuleApp.appliedConclusion {Seq : Type u} {Lab : Type v}
    (app : LNSRuleApp Seq Lab) : LabeledLNS Seq Lab :=
  app.wrap app.schema.conclusion

/-- The premise sequents of a rule application. -/
def LNSRuleApp.appliedPremises {Seq : Type u} {Lab : Type v}
    (app : LNSRuleApp Seq Lab) : List (LabeledLNS Seq Lab) :=
  app.schema.premises.map app.wrap

/-- The length of the passive left prefix of a rule application. -/
def LNSRuleApp.leftPrefixLength {Seq : Type u} {Lab : Type v}
    (app : LNSRuleApp Seq Lab) : ℕ :=
  match app.leftPrefix with
  | none => 0
  | some (pref, _) => pref.length

/-- The length of the passive right suffix of a rule application. -/
def LNSRuleApp.rightSuffixLength {Seq : Type u} {Lab : Type v}
    (app : LNSRuleApp Seq Lab) : ℕ :=
  match app.rightSuffix with
  | none => 0
  | some (_, suf) => suf.length

/-- The 0-based component index `idx` lies in the active window of `app.wrap active`. -/
def LNSRuleApp.IsActiveIndex {Seq : Type u} {Lab : Type v}
    (app : LNSRuleApp Seq Lab) (active : LabeledLNS Seq Lab) (idx : ℕ) : Prop :=
  app.leftPrefixLength ≤ idx ∧ idx < app.leftPrefixLength + active.length

/-- Length formula for `LNSRuleApp.wrap`. -/
theorem LNSRuleApp.length_wrap {Seq : Type u} {Lab : Type v}
    (app : LNSRuleApp Seq Lab) (active : LabeledLNS Seq Lab) :
    (app.wrap active).length =
      app.leftPrefixLength + active.length + app.rightSuffixLength := by
  rcases app with ⟨schema, lp, rs⟩
  cases lp with
  | none =>
    cases rs with
    | none => simp [wrap, leftPrefixLength, rightSuffixLength]
    | some r =>
      rcases r with ⟨lab, suf⟩
      simp [wrap, leftPrefixLength, rightSuffixLength]
  | some l =>
    rcases l with ⟨pref, lab⟩
    cases rs with
    | none => simp [wrap, leftPrefixLength, rightSuffixLength]
    | some r =>
      rcases r with ⟨lab', suf⟩
      simp [wrap, leftPrefixLength, rightSuffixLength, Nat.add_assoc]

/-- An application of a linear nested sequent rule is *end-active* if the rightmost components
of the premises are active and the only active components (in premise and conclusion) are the
two rightmost ones (Definition 3, `def:end-active`, `main.tex:614-620`). -/
def LNSRuleApp.IsEndActive {Seq : Type u} {Lab : Type v}
    (app : LNSRuleApp Seq Lab) : Prop :=
  app.rightSuffix = none ∧
  app.schema.conclusion.length ≤ 2 ∧
  ∀ p ∈ app.schema.premises, p.length ≤ 2

/-- Characterization of `LNSRuleApp.IsEndActive`. -/
theorem LNSRuleApp.isEndActive_iff {Seq : Type u} {Lab : Type v}
    (app : LNSRuleApp Seq Lab) :
    app.IsEndActive ↔
      app.rightSuffix = none ∧
      app.schema.conclusion.length ≤ 2 ∧
      ∀ p ∈ app.schema.premises, p.length ≤ 2 := by
  rfl

/-- Applying a rule schema with empty prefix and suffix yields its conclusion unchanged. -/
@[simp]
theorem LNSRuleApp.appliedConclusion_none_none {Seq : Type u} {Lab : Type v}
    (s : LNSRuleSchema Seq Lab) :
    (LNSRuleApp.mk s none none).appliedConclusion = s.conclusion := by
  rfl

/-- Applying a rule schema with empty prefix and suffix yields its premises unchanged. -/
@[simp]
theorem LNSRuleApp.appliedPremises_none_none {Seq : Type u} {Lab : Type v}
    (s : LNSRuleSchema Seq Lab) :
    (LNSRuleApp.mk s none none).appliedPremises = s.premises := by
  unfold appliedPremises wrap
  simp

/-- In an end-active rule application, every premise has at most two active components and its
rightmost component is active. -/
theorem LNSRuleApp.IsEndActive.rightmost_premise_active {Seq : Type u} {Lab : Type v}
    {app : LNSRuleApp Seq Lab} (h : app.IsEndActive) {p : LabeledLNS Seq Lab}
    (hp : p ∈ app.schema.premises) :
    app.IsActiveIndex p ((app.wrap p).length - 1) ∧ p.length ≤ 2 := by
  have hlen : (app.wrap p).length = app.leftPrefixLength + p.length := by
    rw [app.length_wrap p]
    simp [rightSuffixLength, h.1]
  have hppos : 0 < p.length := p.length_pos
  exact ⟨⟨by omega, by omega⟩, h.2.2 p hp⟩

/-- In an end-active rule application, every active index in the conclusion lies among the two
rightmost components (`idx + 2 ≥ len`). -/
theorem LNSRuleApp.IsEndActive.active_conclusion_within_last_two {Seq : Type u} {Lab : Type v}
    {app : LNSRuleApp Seq Lab} (h : app.IsEndActive) {idx : ℕ}
    (hidx : app.IsActiveIndex app.schema.conclusion idx) :
    (app.appliedConclusion).length ≤ idx + 2 := by
  have hlen : (app.appliedConclusion).length =
      app.leftPrefixLength + app.schema.conclusion.length := by
    unfold appliedConclusion
    rw [app.length_wrap]
    simp [rightSuffixLength, h.1]
  have hc : app.schema.conclusion.length ≤ 2 := h.2.1
  have hlo : app.leftPrefixLength ≤ idx := hidx.1
  omega

/-- In an end-active rule application, every active index in any premise lies among the two
rightmost components (`idx + 2 ≥ len`). -/
theorem LNSRuleApp.IsEndActive.active_premise_within_last_two {Seq : Type u} {Lab : Type v}
    {app : LNSRuleApp Seq Lab} (h : app.IsEndActive) {p : LabeledLNS Seq Lab}
    (hp : p ∈ app.schema.premises) {idx : ℕ} (hidx : app.IsActiveIndex p idx) :
    (app.wrap p).length ≤ idx + 2 := by
  have hlen : (app.wrap p).length = app.leftPrefixLength + p.length := by
    rw [app.length_wrap p]
    simp [rightSuffixLength, h.1]
  have hplen : p.length ≤ 2 := h.2.2 p hp
  have hlo : app.leftPrefixLength ≤ idx := hidx.1
  omega

/-- Derivability in a general `LNS` calculus specified by a set of rule schemas `R`, allowing
arbitrary deep applications inside any prefix and suffix. -/
inductive LNSCalculusDerivable {Seq : Type u} {Lab : Type v}
    (R : Set (LNSRuleSchema Seq Lab)) : LabeledLNS Seq Lab → Prop where
  /-- Apply any rule schema in `R` at any position in an `LNS`. -/
  | step (app : LNSRuleApp Seq Lab) (hR : app.schema ∈ R)
      (hprems : ∀ q ∈ app.appliedPremises, LNSCalculusDerivable R q) :
      LNSCalculusDerivable R app.appliedConclusion

/-- The *end-active variant* of an `LNS` calculus `R`, restricting all rule applications to be
end-active (Definition 3, `def:end-active`, `main.tex:618-620`). -/
inductive EndActiveDerivable {Seq : Type u} {Lab : Type v}
    (R : Set (LNSRuleSchema Seq Lab)) : LabeledLNS Seq Lab → Prop where
  /-- Apply a rule schema in `R` via an end-active application. -/
  | step (app : LNSRuleApp Seq Lab) (hR : app.schema ∈ R) (hea : app.IsEndActive)
      (hprems : ∀ q ∈ app.appliedPremises, EndActiveDerivable R q) :
      EndActiveDerivable R app.appliedConclusion

/-- Every derivation in the end-active variant of an `LNS` calculus `R` is a derivation in the
unrestricted calculus `R`. -/
theorem EndActiveDerivable.toGeneral {Seq : Type u} {Lab : Type v}
    {R : Set (LNSRuleSchema Seq Lab)} {G : LabeledLNS Seq Lab}
    (h : EndActiveDerivable R G) :
    LNSCalculusDerivable R G := by
  induction h with
  | step app hR _ _ ih =>
    exact .step app hR (fun q hq ↦ ih q hq)

/-- Deriving a conclusion from a zero-premise end-active rule schema. -/
theorem EndActiveDerivable.of_schema0 {Seq : Type u} {Lab : Type v}
    {R : Set (LNSRuleSchema Seq Lab)} {c : LabeledLNS Seq Lab}
    (hs : ⟨[], c⟩ ∈ R) (hea : (LNSRuleApp.mk ⟨[], c⟩ none none).IsEndActive) :
    EndActiveDerivable R c := by
  simpa only [LNSRuleApp.appliedConclusion_none_none] using
    EndActiveDerivable.step (LNSRuleApp.mk ⟨[], c⟩ none none) hs hea
      (by intro q hq; simp at hq)

/-- Deriving a conclusion from a one-premise end-active rule schema. -/
theorem EndActiveDerivable.of_schema1 {Seq : Type u} {Lab : Type v}
    {R : Set (LNSRuleSchema Seq Lab)} {p c : LabeledLNS Seq Lab}
    (hs : ⟨[p], c⟩ ∈ R) (hea : (LNSRuleApp.mk ⟨[p], c⟩ none none).IsEndActive)
    (hp : EndActiveDerivable R p) :
    EndActiveDerivable R c := by
  simpa only [LNSRuleApp.appliedConclusion_none_none] using
    EndActiveDerivable.step (LNSRuleApp.mk ⟨[p], c⟩ none none) hs hea (by
      intro q hq
      rw [LNSRuleApp.appliedPremises_none_none] at hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact hp)

/-- Deriving a conclusion from a two-premise end-active rule schema. -/
theorem EndActiveDerivable.of_schema2 {Seq : Type u} {Lab : Type v}
    {R : Set (LNSRuleSchema Seq Lab)} {p₁ p₂ c : LabeledLNS Seq Lab}
    (hs : ⟨[p₁, p₂], c⟩ ∈ R) (hea : (LNSRuleApp.mk ⟨[p₁, p₂], c⟩ none none).IsEndActive)
    (hp₁ : EndActiveDerivable R p₁) (hp₂ : EndActiveDerivable R p₂) :
    EndActiveDerivable R c := by
  simpa only [LNSRuleApp.appliedConclusion_none_none] using
    EndActiveDerivable.step (LNSRuleApp.mk ⟨[p₁, p₂], c⟩ none none) hs hea (by
      intro q hq
      rw [LNSRuleApp.appliedPremises_none_none] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hp₁
      · exact hp₂)

/-! ## Multi-Modal Nesting Labels, Sequents, and Formula Interpretations `ι` -/

/-- Whether a nesting operator is finished (`//ⁱ`) or unfinished (`\\ⁱ`) (`main.tex:655-656`). -/
inductive NestKind : Type where
  /-- Finished nesting `//ⁱ`. -/
  | finished
  /-- Unfinished nesting `\\ⁱ` indicating a partially processed modal rule. -/
  | unfinished
  deriving DecidableEq, Repr

/-- Nesting label pairing finished/unfinished status with a subexponential index `i ∈ I`. -/
abbrev NestLabel (I : Type u) : Type u :=
  NestKind × I

/-- An associative intuitionistic sequent `Γ ⇒ F` (or `Γ ⇒ ·` when `rhs = none`) whose antecedent
is a list of formulas (`main.tex:653-684`). -/
@[ext]
structure AssocSeq (I : Type u) (Atom : Type v) where
  /-- Antecedent list of formulas (respecting order). -/
  lhs : List (Formula I Atom)
  /-- Optional succedent formula (`none` for an empty right-hand side). -/
  rhs : Option (Formula I Atom)
  deriving DecidableEq

/-- Associative multi-modal linear nested sequents (`main.tex:653-684`). -/
abbrev AssocLNS (I : Type u) (Atom : Type v) : Type (max u v) :=
  LabeledLNS (AssocSeq I Atom) (NestLabel I)

/-- A non-associative intuitionistic sequent whose antecedent is a skeleton tree `Γ` or `Γ°`
(`main.tex:686-700`). -/
@[ext]
structure NonAssocSeq (I : Type u) (Atom : Type v) where
  /-- Antecedent skeleton tree. -/
  lhs : Skeleton I Atom
  /-- Optional succedent formula. -/
  rhs : Option (Formula I Atom)
  deriving DecidableEq

/-- Non-associative multi-modal linear nested sequents (`main.tex:686-700`). -/
abbrev NonAssocLNS (I : Type u) (Atom : Type v) : Type (max u v) :=
  LabeledLNS (NonAssocSeq I Atom) (NestLabel I)

/-- Formula interpretation `ι(Γ ⇒ F) := ⊗ Γ ⊸ F` of an associative sequent
(`main.tex:645, 660`). -/
def AssocSeq.interp {I : Type u} {Atom : Type v} (s : AssocSeq I Atom) : Formula I Atom :=
  .limp (Formula.bigTensorList s.lhs) (Formula.ofOptionRhs s.rhs)

/-- Formula interpretation `ι` of an associative multi-modal `LNS`:
`ι(Γ ⇒ F) := ⊗ Γ ⊸ F` and `ι(Γ ⇒ F //ⁱ ℋ) := ι(Γ ⇒ F \\ⁱ ℋ) := (⊗ Γ ⊸ F) ⅋ !ⁱ ι(ℋ)`
(`main.tex:660-663`). -/
def AssocLNS.interp {I : Type u} {Atom : Type v} : AssocLNS I Atom → Formula I Atom
  | .single s => s.interp
  | .nest s (_, i) rest => Formula.parr s.interp (.bang i (AssocLNS.interp rest))

/-- `AssocLNS.interp` on a single sequent. -/
@[simp]
theorem AssocLNS.interp_single {I : Type u} {Atom : Type v} (s : AssocSeq I Atom) :
    AssocLNS.interp (.single s) = s.interp := by
  rfl

/-- `AssocLNS.interp` on a nested sequent. -/
@[simp]
theorem AssocLNS.interp_nest {I : Type u} {Atom : Type v}
    (s : AssocSeq I Atom) (k : NestKind) (i : I) (rest : AssocLNS I Atom) :
    AssocLNS.interp (.nest s (k, i) rest) =
      Formula.parr s.interp (.bang i (AssocLNS.interp rest)) := by
  rfl

/-- Finished (`//ⁱ`) and unfinished (`\\ⁱ`) nesting operators have identical formula
interpretations `ι` (`main.tex:661-662`). -/
theorem AssocLNS.interp_finished_eq_unfinished {I : Type u} {Atom : Type v}
    (s : AssocSeq I Atom) (i : I) (rest : AssocLNS I Atom) :
    AssocLNS.interp (.nest s (.finished, i) rest) =
      AssocLNS.interp (.nest s (.unfinished, i) rest) := by
  rfl

/-- Single-modality `LNS_LL` formula interpretation `ι(Γ ⇒ F) := ⊗ Γ ⊸ F`,
`ι(Γ ⇒ F // ℋ) := (⊗ Γ ⊸ F) ⅋ ! ι(ℋ)` (`main.tex:644-647`, with `I = PUnit`). -/
def llInterp {Atom : Type v} : LNS (AssocSeq PUnit Atom) → Formula PUnit Atom
  | .single s => s.interp
  | .nest s rest => Formula.parr s.interp (.bang PUnit.unit (llInterp rest))

/-- `llInterp` on a single sequent. -/
@[simp]
theorem llInterp_single {Atom : Type v} (s : AssocSeq PUnit Atom) :
    llInterp (.single s) = s.interp := by
  rfl

/-- `llInterp` on a nested sequent. -/
@[simp]
theorem llInterp_nest {Atom : Type v} (s : AssocSeq PUnit Atom)
    (rest : LNS (AssocSeq PUnit Atom)) :
    llInterp (.nest s rest) = Formula.parr s.interp (.bang PUnit.unit (llInterp rest)) := by
  rfl

/-- Formula interpretation of a non-associative sequent via its pruned tree context. -/
def NonAssocSeq.interp {I : Type u} {Atom : Type v} (s : NonAssocSeq I Atom) : Formula I Atom :=
  .limp (TreeCtx.bigTensor s.lhs.prune) (Formula.ofOptionRhs s.rhs)

/-- Formula interpretation `ι` of a non-associative multi-modal `LNS`. -/
def NonAssocLNS.interp {I : Type u} {Atom : Type v} : NonAssocLNS I Atom → Formula I Atom
  | .single s => s.interp
  | .nest s (_, i) rest => Formula.parr s.interp (.bang i (NonAssocLNS.interp rest))

/-- `NonAssocLNS.interp` on a single sequent. -/
@[simp]
theorem NonAssocLNS.interp_single {I : Type u} {Atom : Type v} (s : NonAssocSeq I Atom) :
    NonAssocLNS.interp (.single s) = s.interp := by
  rfl

/-- `NonAssocLNS.interp` on a nested sequent. -/
@[simp]
theorem NonAssocLNS.interp_nest {I : Type u} {Atom : Type v}
    (s : NonAssocSeq I Atom) (k : NestKind) (i : I) (rest : NonAssocLNS I Atom) :
    NonAssocLNS.interp (.nest s (k, i) rest) =
      Formula.parr s.interp (.bang i (NonAssocLNS.interp rest)) := by
  rfl

/-- Finished and unfinished nestings have identical formula interpretations in the non-associative
setting as well. -/
theorem NonAssocLNS.interp_finished_eq_unfinished {I : Type u} {Atom : Type v}
    (s : NonAssocSeq I Atom) (i : I) (rest : NonAssocLNS I Atom) :
    NonAssocLNS.interp (.nest s (.finished, i) rest) =
      NonAssocLNS.interp (.nest s (.unfinished, i) rest) := by
  rfl

end Papers.arxiv_2404_11445
