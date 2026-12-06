module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Zhang, David M. Cerna, Cezary
   Kaliszyk, "Learning Rules Explaining Interactive Theorem Proving Tactic Prediction",
   arXiv:2411.01188, https://arxiv.org/abs/2411.01188. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith

/-!
# AST Representation, Feature, and Anonymous Predicates

This module formalizes the proof-state AST representation and background-knowledge predicates
from Section 3 (`main.tex:154-203`) of Zhang–Cerna–Kaliszyk, *Learning Rules Explaining
Interactive Theorem Proving Tactic Prediction* (`arXiv:2411.01188`).

## Main definitions

- `TermAST`: finite ordered rose trees representing Coq term ASTs, with `subtreeAt`, `nodeAt`,
  `size`, and `positions`.
- `IdCategory`, `BasicIdent`, `RetainedCtor`, `CoqNode`, `AnonymLabel`, `CoqNode.anonymize`:
  Coq AST node alphabet and the anonymization map retaining 9 basic identifiers and 4 datatype
  constructors (`main.tex:192-203`).
- `GoalIdx`, `HypIdx`, `ProofState`: proof-state sequents $E \vdash g$ indexed by a natural
  number ID (`main.tex:139, 162-165`).
- `PosAbove`, `PosLeft`: strict vertical and horizontal position orders on tree paths `List ℕ`.
- `GoalNodeOrig`, `HypNodeOrig`, `GoalNodeAnon`, `HypNodeAnon`: original and anonymous
  representation predicates (`main.tex:159-166, 192-203`).
- `GoalLeft`, `GoalAbove`, `HypLeft`, `HypAbove`, `GoalDif`, `EqGoalTerm`, `EqGoalHypTerm`,
  `IsGoalRoot`, `IsHypRoot`, `EqHypTerm`: positional and equational feature predicates
  (`main.tex:168-191`).

## Main results

- `posAbove_irrefl`, `posAbove_trans`, `posLeft_irrefl`, `posLeft_trans`, `pos_five_way`:
  `PosAbove` and `PosLeft` are disjoint strict partial orders partitioning pairs of tree paths
  together with equality.
- `TermAST.eq_of_forall_nodeAt` and `eqGoalTerm_iff_forall_nodeAt`: subterm equality is uniquely
  determined by the original-node representation predicates (`main.tex:169, 198`).
- `goalAbove_chainAST_pair_count`: an $n$-edge chain AST has $n + 1$ representation facts
  (`goal_node`) but $n(n + 1)/2$ vertical feature pairs (`goal_above`), quantifying the
  propositionalization blowup discussed in Section 1 (`main.tex:90, 117, 123`).
-/

public section

universe u

namespace Papers.arxiv_2411_01188

/-! ### Ordered Rose Trees (`TermAST`) -/

/-- Finite ordered rose trees modeling abstract syntax trees (ASTs) of proof-state terms
(`main.tex:90, 156-166`). -/
inductive TermAST (α : Type u) : Type u where
  /-- An AST node carrying a label and an ordered list of child subtrees. -/
  | node (label : α) (children : List (TermAST α)) : TermAST α
  deriving Repr

/-- Root label of a `TermAST`. -/
@[expose]
def TermAST.label {α : Type u} : TermAST α → α
  | .node a _ => a

/-- Ordered list of immediate child subtrees of a `TermAST`. -/
@[expose]
def TermAST.children {α : Type u} : TermAST α → List (TermAST α)
  | .node _ cs => cs

/-- Computable decidable equality for `TermAST α` when `α` has decidable equality. -/
def TermAST.decEq {α : Type u} [DecidableEq α] :
    (t₁ t₂ : TermAST α) → Decidable (t₁ = t₂)
  | .node a₁ cs₁, .node a₂ cs₂ =>
    match _root_.decEq a₁ a₂ with
    | isTrue ha =>
      match decList cs₁ cs₂ with
      | isTrue hcs => isTrue (by rw [ha, hcs])
      | isFalse hcs => isFalse (by intro h; cases h; exact hcs rfl)
    | isFalse ha => isFalse (by intro h; cases h; exact ha rfl)
where
  decList : (xs ys : List (TermAST α)) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
      match TermAST.decEq x y with
      | isTrue hxy =>
        match decList xs ys with
        | isTrue hxs => isTrue (by rw [hxy, hxs])
        | isFalse hxs => isFalse (by intro h; cases h; exact hxs rfl)
      | isFalse hxy => isFalse (by intro h; cases h; exact hxy rfl)

/-- `DecidableEq` instance for `TermAST`. -/
instance instDecidableEqTermAST {α : Type u} [DecidableEq α] : DecidableEq (TermAST α) :=
  TermAST.decEq

/-- Total number of nodes in a `TermAST`. -/
@[expose]
def TermAST.size {α : Type u} : TermAST α → ℕ
  | .node _ cs => 1 + listSize cs
where
  /-- Sum of node counts over a list of child ASTs. -/
  listSize : List (TermAST α) → ℕ
    | [] => 0
    | c :: cs => c.size + listSize cs

/-- Sum of node counts of a list of ASTs equals the sum of their individual sizes. -/
theorem TermAST.listSize_eq_sum_map {α : Type u} (cs : List (TermAST α)) :
    TermAST.size.listSize cs = (cs.map TermAST.size).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [TermAST.size.listSize, List.map_cons, List.sum_cons, ih]

/-- Every AST has at least one node. -/
theorem TermAST.size_pos {α : Type u} (t : TermAST α) : 0 < t.size := by
  cases t with
  | node _ cs =>
    simp only [TermAST.size]
    omega

/-- Any member of a list of ASTs has size at most the list's total size. -/
theorem TermAST.size_le_listSize_of_mem {α : Type u} {c : TermAST α} {cs : List (TermAST α)}
    (hc : c ∈ cs) : c.size ≤ TermAST.size.listSize cs := by
  induction cs with
  | nil => cases hc
  | cons x xs ih =>
    simp only [TermAST.size.listSize]
    rcases List.mem_cons.mp hc with rfl | hmem
    · omega
    · have := ih hmem
      omega

/-- Any immediate child subtree has strictly smaller size than its parent. -/
theorem TermAST.size_lt_of_mem_children {α : Type u} {a : α} {cs : List (TermAST α)}
    {c : TermAST α} (hc : c ∈ cs) : c.size < (TermAST.node a cs).size := by
  have hle := TermAST.size_le_listSize_of_mem hc
  simp only [TermAST.size]
  omega

/-- Lookup the subtree rooted at position `p : List ℕ` inside `t` (`main.tex:163`). -/
@[expose]
def TermAST.subtreeAt {α : Type u} : TermAST α → List ℕ → Option (TermAST α)
  | t, [] => some t
  | .node _ cs, i :: rest =>
    match cs[i]? with
    | some c => c.subtreeAt rest
    | none => none

/-- Lookup the node label at position `p : List ℕ` inside `t`. -/
@[expose]
def TermAST.nodeAt {α : Type u} (t : TermAST α) (p : List ℕ) : Option α :=
  (t.subtreeAt p).map TermAST.label

/-- Root position `[]` yields the tree itself. -/
@[simp]
theorem TermAST.subtreeAt_nil {α : Type u} (t : TermAST α) : t.subtreeAt [] = some t := rfl

/-- Step lemma for `TermAST.subtreeAt` on a nonempty path. -/
theorem TermAST.subtreeAt_cons {α : Type u} (a : α) (cs : List (TermAST α)) (i : ℕ)
    (rest : List ℕ) :
    (TermAST.node a cs).subtreeAt (i :: rest) = (cs[i]?).bind (fun c ↦ c.subtreeAt rest) := by
  cases h : cs[i]? <;> simp only [TermAST.subtreeAt, h, Option.bind_none, Option.bind_some]

/-- Root label lookup at `[]`. -/
@[simp]
theorem TermAST.nodeAt_nil {α : Type u} (a : α) (cs : List (TermAST α)) :
    (TermAST.node a cs).nodeAt [] = some a := rfl

/-- Step lemma for `TermAST.nodeAt` on a nonempty path. -/
theorem TermAST.nodeAt_cons {α : Type u} (a : α) (cs : List (TermAST α)) (i : ℕ) (rest : List ℕ) :
    (TermAST.node a cs).nodeAt (i :: rest) = (cs[i]?).bind (fun c ↦ c.nodeAt rest) := by
  simp only [TermAST.nodeAt, TermAST.subtreeAt_cons]
  cases cs[i]? <;> rfl

/-- Path composition for `TermAST.subtreeAt`. -/
theorem TermAST.subtreeAt_append {α : Type u} (t : TermAST α) (p q : List ℕ) :
    t.subtreeAt (p ++ q) = (t.subtreeAt p).bind (fun s ↦ s.subtreeAt q) := by
  induction p generalizing t with
  | nil => rfl
  | cons i rest ih =>
    cases t with
    | node a cs =>
      simp only [List.cons_append, TermAST.subtreeAt_cons]
      cases h : cs[i]? with
      | none => rfl
      | some c =>
        simp only [Option.bind_some]
        exact ih c

/-- Path composition for `TermAST.nodeAt`. -/
theorem TermAST.nodeAt_append {α : Type u} (t : TermAST α) (p q : List ℕ) :
    t.nodeAt (p ++ q) = (t.subtreeAt p).bind (fun s ↦ s.nodeAt q) := by
  simp only [TermAST.nodeAt, TermAST.subtreeAt_append]
  cases t.subtreeAt p <;> rfl

/-- Any subtree at a nonempty path has strictly smaller size than the root tree. -/
theorem TermAST.size_lt_of_subtreeAt_ne_nil {α : Type u} {t s : TermAST α} {p : List ℕ}
    (hp : p ≠ []) (hs : t.subtreeAt p = some s) : s.size < t.size := by
  induction p generalizing t with
  | nil => exact absurd rfl hp
  | cons i rest ih =>
    cases t with
    | node a cs =>
      rw [TermAST.subtreeAt_cons] at hs
      cases h : cs[i]? with
      | none => simp only [h, Option.bind_none, reduceCtorEq] at hs
      | some c =>
        simp only [h, Option.bind_some] at hs
        have hmem : c ∈ cs := List.mem_of_getElem? h
        have hc : c.size < (TermAST.node a cs).size := TermAST.size_lt_of_mem_children hmem
        cases rest with
        | nil =>
          simp only [TermAST.subtreeAt_nil, Option.some.injEq] at hs
          subst hs
          exact hc
        | cons j rest' =>
          have hsub := ih (List.cons_ne_nil j rest') hs
          omega

/-- Helper proving `TermAST` extensionality by induction on node count. -/
private theorem TermAST.eq_of_forall_nodeAt_aux {α : Type u} :
    ∀ n (t₁ t₂ : TermAST α), t₁.size ≤ n →
      (∀ r : List ℕ, t₁.nodeAt r = t₂.nodeAt r) → t₁ = t₂
  | 0, t₁, _, hle, _ => absurd (TermAST.size_pos t₁) (by omega)
  | n + 1, .node a₁ cs₁, .node a₂ cs₂, hle, hall => by
    have hroot := hall []
    simp only [TermAST.nodeAt_nil, Option.some.injEq] at hroot
    subst hroot
    congr 1
    apply List.ext_getElem?
    intro i
    cases h₁ : cs₁[i]? with
    | none =>
      cases h₂ : cs₂[i]? with
      | none => rfl
      | some c₂ =>
        have hcontra := hall [i]
        simp only [TermAST.nodeAt, TermAST.subtreeAt_cons, h₁, h₂, Option.bind_none,
          Option.bind_some, TermAST.subtreeAt_nil, Option.map_none, Option.map_some,
          reduceCtorEq] at hcontra
    | some c₁ =>
      cases h₂ : cs₂[i]? with
      | none =>
        have hcontra := hall [i]
        simp only [TermAST.nodeAt, TermAST.subtreeAt_cons, h₁, h₂, Option.bind_none,
          Option.bind_some, TermAST.subtreeAt_nil, Option.map_none, Option.map_some,
          reduceCtorEq] at hcontra
      | some c₂ =>
        congr 1
        have hmem : c₁ ∈ cs₁ := List.mem_of_getElem? h₁
        have hlt : c₁.size < (TermAST.node a₁ cs₁).size := TermAST.size_lt_of_mem_children hmem
        apply TermAST.eq_of_forall_nodeAt_aux n c₁ c₂ (by omega)
        intro r
        have hr := hall (i :: r)
        simpa only [TermAST.nodeAt, TermAST.subtreeAt_cons, h₁, h₂, Option.bind_some] using hr

/-- **Representation determines AST equality**: two ASTs with identical `nodeAt` labels at every
position are equal (`main.tex:169, 198`). -/
theorem TermAST.eq_of_forall_nodeAt {α : Type u} {t₁ t₂ : TermAST α}
    (h : ∀ r : List ℕ, t₁.nodeAt r = t₂.nodeAt r) : t₁ = t₂ :=
  TermAST.eq_of_forall_nodeAt_aux t₁.size t₁ t₂ (le_refl _) h

/-- List of all valid positions in a `TermAST` in pre-order. -/
@[expose]
def TermAST.positions {α : Type u} : TermAST α → List (List ℕ)
  | .node _ cs => [] :: go 0 cs
where
  /-- Helper collecting shifted child positions starting at child index `i`. -/
  go : ℕ → List (TermAST α) → List (List ℕ)
    | _, [] => []
    | i, c :: cs => (c.positions.map (i :: ·)) ++ go (i + 1) cs

private theorem TermAST.mem_positions_go_iff {α : Type u} (k : ℕ) (cs : List (TermAST α))
    (p : List ℕ) :
    p ∈ TermAST.positions.go k cs ↔
      ∃ j c rest, cs[j]? = some c ∧ p = (k + j) :: rest ∧ rest ∈ c.positions := by
  induction cs generalizing k with
  | nil =>
    simp only [TermAST.positions.go, List.not_mem_nil, List.getElem?_nil, reduceCtorEq, false_and,
      exists_false]
  | cons c cs ih =>
    simp only [TermAST.positions.go, List.mem_append, List.mem_map, ih (k + 1)]
    constructor
    · rintro (⟨rest, hrest, rfl⟩ | ⟨j, c', rest, hget, rfl, hrest⟩)
      · exact ⟨0, c, rest, rfl, by simp only [Nat.add_zero], hrest⟩
      · exact ⟨j + 1, c', rest, by simpa only [List.getElem?_cons_succ] using hget,
          by congr 1; omega, hrest⟩
    · rintro ⟨j, c', rest, hget, rfl, hrest⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        left
        exact ⟨rest, hrest, by simp only [Nat.add_zero]⟩
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hget
        right
        exact ⟨j', c', rest, hget, by congr 1; omega, hrest⟩

private theorem TermAST.mem_positions_iff_aux {α : Type u} :
    ∀ n (t : TermAST α), t.size ≤ n →
      ∀ p : List ℕ, p ∈ t.positions ↔ (t.subtreeAt p).isSome
  | 0, t, hle, _ => absurd (TermAST.size_pos t) (by omega)
  | n + 1, .node a cs, hle, p => by
    cases p with
    | nil =>
      simp only [TermAST.positions, List.mem_cons, true_or, TermAST.subtreeAt_nil,
        Option.isSome_some]
    | cons i rest =>
      simp only [TermAST.positions, List.mem_cons, reduceCtorEq, false_or,
        TermAST.mem_positions_go_iff, Nat.zero_add, TermAST.subtreeAt_cons]
      constructor
      · rintro ⟨j, c, rest', hget, heq, hmem⟩
        cases heq
        simp only [hget, Option.bind_some]
        have hlt : c.size < (TermAST.node a cs).size :=
          TermAST.size_lt_of_mem_children (List.mem_of_getElem? hget)
        exact (TermAST.mem_positions_iff_aux n c (by omega) rest).mp hmem
      · intro hsome
        cases hget : cs[i]? with
        | none =>
          simp only [hget, Option.bind_none, Option.isSome_none, Bool.false_eq_true] at hsome
        | some c =>
          simp only [hget, Option.bind_some] at hsome
          have hlt : c.size < (TermAST.node a cs).size :=
            TermAST.size_lt_of_mem_children (List.mem_of_getElem? hget)
          exact ⟨i, c, rest, hget, rfl,
            (TermAST.mem_positions_iff_aux n c (by omega) rest).mpr hsome⟩

/-- A path `p` belongs to `t.positions` if and only if `t.subtreeAt p` is defined. -/
theorem TermAST.mem_positions_iff {α : Type u} (t : TermAST α) (p : List ℕ) :
    p ∈ t.positions ↔ (t.subtreeAt p).isSome :=
  TermAST.mem_positions_iff_aux t.size t (le_refl _) p

private theorem TermAST.length_positions_go {α : Type u} :
    ∀ n (k : ℕ) (cs : List (TermAST α)), TermAST.size.listSize cs ≤ n →
      (TermAST.positions.go k cs).length = TermAST.size.listSize cs
  | _, _, [], _ => rfl
  | n, k, c :: cs, hle => by
    simp only [TermAST.positions.go, List.length_append, List.length_map, TermAST.size.listSize]
      at hle ⊢
    cases c with
    | node a sub =>
      simp only [TermAST.positions, List.length_cons, TermAST.size] at hle ⊢
      cases n with
      | zero => omega
      | succ m =>
        have h1 := TermAST.length_positions_go m 0 sub (by omega)
        have h2 := TermAST.length_positions_go m (k + 1) cs (by omega)
        omega

/-- The number of positions in an AST equals its node count (`size`). -/
theorem TermAST.length_positions {α : Type u} (t : TermAST α) : t.positions.length = t.size := by
  cases t with
  | node a cs =>
    simp only [TermAST.positions, List.length_cons, TermAST.size]
    have h := TermAST.length_positions_go (TermAST.size.listSize cs) 0 cs (le_refl _)
    omega

/-! ### Tree Position Relations (`PosAbove`, `PosLeft`) -/

/-- Strict ancestor relation on AST paths: `p` lies strictly above `q` on the path from the root
(`main.tex:95, 171`). -/
def PosAbove (p q : List ℕ) : Prop :=
  p <+: q ∧ p ≠ q

/-- Strict left-of relation on AST paths: `p` branches strictly to the left of `q` at their lowest
common ancestor (`main.tex:171`). -/
def PosLeft (p q : List ℕ) : Prop :=
  ∃ u i j p' q', p = u ++ i :: p' ∧ q = u ++ j :: q' ∧ i < j

/-- Characterization of `PosAbove` via a nonempty suffix. -/
theorem posAbove_iff_exists_ne_nil (p q : List ℕ) :
    PosAbove p q ↔ ∃ r : List ℕ, r ≠ [] ∧ q = p ++ r := by
  constructor
  · rintro ⟨⟨r, rfl⟩, hne⟩
    refine ⟨r, ?_, rfl⟩
    intro hr
    subst hr
    exact hne (by simp only [List.append_nil])
  · rintro ⟨r, hr, rfl⟩
    refine ⟨⟨r, rfl⟩, ?_⟩
    intro heq
    have hlen : p.length = (p ++ r).length := congrArg List.length heq
    simp only [List.length_append] at hlen
    exact hr (List.eq_nil_of_length_eq_zero (by omega))

/-- `PosAbove` is irreflexive. -/
theorem posAbove_irrefl (p : List ℕ) : ¬ PosAbove p p :=
  fun h ↦ h.2 rfl

/-- `PosAbove` is asymmetric. -/
theorem posAbove_asymm {p q : List ℕ} (h : PosAbove p q) : ¬ PosAbove q p := by
  rintro hqp
  rcases (posAbove_iff_exists_ne_nil p q).mp h with ⟨r₁, hr₁, rfl⟩
  rcases (posAbove_iff_exists_ne_nil (p ++ r₁) p).mp hqp with ⟨r₂, hr₂, heq⟩
  have hlen : p.length = (p ++ r₁ ++ r₂).length := congrArg List.length heq
  simp only [List.length_append] at hlen
  have : r₁.length = 0 := by omega
  exact hr₁ (List.eq_nil_of_length_eq_zero this)

/-- `PosAbove` is transitive. -/
theorem posAbove_trans {p q r : List ℕ} (hpq : PosAbove p q) (hqr : PosAbove q r) :
    PosAbove p r := by
  rcases (posAbove_iff_exists_ne_nil p q).mp hpq with ⟨s₁, hs₁, rfl⟩
  rcases (posAbove_iff_exists_ne_nil (p ++ s₁) r).mp hqr with ⟨s₂, _, rfl⟩
  rw [posAbove_iff_exists_ne_nil]
  refine ⟨s₁ ++ s₂, ?_, by rw [List.append_assoc]⟩
  intro h
  exact hs₁ (List.append_eq_nil_iff.mp h).1

/-- `PosAbove` strictly increases path length. -/
theorem posAbove_length_lt {p q : List ℕ} (h : PosAbove p q) : p.length < q.length := by
  rcases (posAbove_iff_exists_ne_nil p q).mp h with ⟨r, hr, rfl⟩
  have hpos : 0 < r.length := List.length_pos_of_ne_nil hr
  simp only [List.length_append]
  omega

/-- Helper: two decompositions of the same list with different prefix lengths determine an index
comparison. -/
private theorem list_append_cons_eq_aux {α : Type u} {u₁ u₂ p₁ p₂ : List α} {a₁ a₂ : α}
    (heq : u₁ ++ a₁ :: p₁ = u₂ ++ a₂ :: p₂) :
    (u₁ = u₂ ∧ a₁ = a₂ ∧ p₁ = p₂) ∨
    (∃ w, u₂ = u₁ ++ a₁ :: w) ∨
    (∃ w, u₁ = u₂ ++ a₂ :: w) := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      exact Or.inl ⟨rfl, heq.1, heq.2⟩
    | cons x xs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact Or.inr (Or.inl ⟨xs, by rw [heq.1]; rfl⟩)
  | cons x xs ih =>
    cases u₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact Or.inr (Or.inr ⟨xs, by rw [heq.1]; rfl⟩)
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      rcases ih htail with ⟨rfl, rfl, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨w, rfl⟩)
      · exact Or.inr (Or.inr ⟨w, rfl⟩)

/-- `PosLeft` is irreflexive. -/
theorem posLeft_irrefl (p : List ℕ) : ¬ PosLeft p p := by
  rintro ⟨u, i, j, p', q', hp, hq, hij⟩
  have h : u ++ i :: p' = u ++ j :: q' := hp.symm.trans hq
  have h' := List.append_cancel_left h
  cases h'
  omega

/-- `PosLeft` is asymmetric. -/
theorem posLeft_asymm {p q : List ℕ} (h : PosLeft p q) : ¬ PosLeft q p := by
  rintro ⟨u₂, i₂, j₂, q₂, p₂, hq₂, hp₂, hij₂⟩
  rcases h with ⟨u₁, i₁, j₁, p₁, q₁, hp₁, hq₁, hij₁⟩
  have hpeq : u₁ ++ i₁ :: p₁ = u₂ ++ j₂ :: p₂ := hp₁.symm.trans hp₂
  have hqeq : u₁ ++ j₁ :: q₁ = u₂ ++ i₂ :: q₂ := hq₁.symm.trans hq₂
  rcases list_append_cons_eq_aux hpeq with ⟨rfl, rfl, _⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · have h' := List.append_cancel_left hqeq
    cases h'
    omega
  · rw [List.append_assoc] at hqeq
    have h' := List.append_cancel_left hqeq
    cases h'
    omega
  · rw [List.append_assoc] at hqeq
    have h' := List.append_cancel_left hqeq
    cases h'
    omega

/-- `PosLeft` is transitive. -/
theorem posLeft_trans {p q r : List ℕ} (hpq : PosLeft p q) (hqr : PosLeft q r) : PosLeft p r := by
  rcases hpq with ⟨u₁, i₁, j₁, p₁, q₁, hp₁, hq₁, hij₁⟩
  rcases hqr with ⟨u₂, i₂, j₂, q₂, r₂, hq₂, hr₂, hij₂⟩
  have hqeq : u₁ ++ j₁ :: q₁ = u₂ ++ i₂ :: q₂ := hq₁.symm.trans hq₂
  rcases list_append_cons_eq_aux hqeq with ⟨rfl, rfl, _⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact ⟨u₁, i₁, j₂, p₁, r₂, hp₁, hr₂, Nat.lt_trans hij₁ hij₂⟩
  · refine ⟨u₁, i₁, j₁, p₁, w ++ j₂ :: r₂, hp₁, ?_, hij₁⟩
    rw [hr₂, List.append_assoc]
    rfl
  · refine ⟨u₂, i₂, j₂, w ++ i₁ :: p₁, r₂, ?_, hr₂, hij₂⟩
    rw [hp₁, List.append_assoc]
    rfl

/-- `PosAbove` and `PosLeft` are disjoint (in both orientations). -/
theorem posAbove_not_posLeft {p q : List ℕ} (h : PosAbove p q) : ¬ PosLeft p q := by
  rintro ⟨u, i, j, p', q', hp, hq, hij⟩
  rcases (posAbove_iff_exists_ne_nil p q).mp h with ⟨r, _, hqr⟩
  have heq : u ++ i :: (p' ++ r) = u ++ j :: q' := by
    calc
      u ++ i :: (p' ++ r) = (u ++ i :: p') ++ r := by
        simp only [List.append_assoc, List.cons_append]
      _ = p ++ r := by rw [hp]
      _ = q := hqr.symm
      _ = u ++ j :: q' := hq
  have h' := List.append_cancel_left heq
  cases h'
  omega

/-- `PosAbove q p` and `PosLeft p q` are disjoint. -/
theorem posAbove_symm_not_posLeft {p q : List ℕ} (h : PosAbove q p) : ¬ PosLeft p q := by
  rintro ⟨u, i, j, p', q', hp, hq, hij⟩
  rcases (posAbove_iff_exists_ne_nil q p).mp h with ⟨r, _, hpr⟩
  have heq : u ++ j :: (q' ++ r) = u ++ i :: p' := by
    calc
      u ++ j :: (q' ++ r) = (u ++ j :: q') ++ r := by
        simp only [List.append_assoc, List.cons_append]
      _ = q ++ r := by rw [hq]
      _ = p := hpr.symm
      _ = u ++ i :: p' := hp
  have h' := List.append_cancel_left heq
  cases h'
  omega

/-- **Five-way tree-position classification**: any two AST positions `p, q : List ℕ` are either
equal, vertically comparable (`PosAbove`), or horizontally comparable (`PosLeft`). -/
theorem pos_five_way (p q : List ℕ) :
    p = q ∨ PosAbove p q ∨ PosAbove q p ∨ PosLeft p q ∨ PosLeft q p := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact Or.inl rfl
    | cons j q' =>
      exact Or.inr (Or.inl ⟨List.nil_prefix, (List.cons_ne_nil j q').symm⟩)
  | cons i p' ih =>
    cases q with
    | nil =>
      exact Or.inr (Or.inr (Or.inl ⟨List.nil_prefix, (List.cons_ne_nil i p').symm⟩))
    | cons j q' =>
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨[], i, j, p', q', rfl, rfl, hij⟩)))
      · rcases ih q' with rfl | h1 | h2 | h3 | h4
        · exact Or.inl rfl
        · rcases (posAbove_iff_exists_ne_nil p' q').mp h1 with ⟨r, hr, rfl⟩
          exact Or.inr (Or.inl ((posAbove_iff_exists_ne_nil (i :: p') (i :: (p' ++ r))).mpr
            ⟨r, hr, rfl⟩))
        · rcases (posAbove_iff_exists_ne_nil q' p').mp h2 with ⟨r, hr, rfl⟩
          exact Or.inr (Or.inr (Or.inl ((posAbove_iff_exists_ne_nil (i :: q') (i :: (q' ++ r))).mpr
            ⟨r, hr, rfl⟩)))
        · rcases h3 with ⟨u, a, b, s₁, s₂, hp', hq', hab⟩
          exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨i :: u, a, b, s₁, s₂, by rw [hp']; rfl, by rw [hq']; rfl, hab⟩)))
        · rcases h4 with ⟨u, a, b, s₁, s₂, hq', hp', hab⟩
          exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨i :: u, a, b, s₁, s₂, by rw [hq']; rfl, by rw [hp']; rfl, hab⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨[], j, i, q', p', rfl, rfl, hji⟩)))

/-- If `PosAbove p q` and `q` is a valid position in `t`, then `p` is also valid in `t` and the
subtree at `q` has strictly smaller size than the subtree at `p`. -/
theorem TermAST.subtreeAt_isSome_of_posAbove {α : Type u} {t : TermAST α} {p q : List ℕ}
    (hpq : PosAbove p q) (hq : (t.subtreeAt q).isSome) :
    ∃ s₁ s₂, t.subtreeAt p = some s₁ ∧ t.subtreeAt q = some s₂ ∧ s₂.size < s₁.size := by
  rcases (posAbove_iff_exists_ne_nil p q).mp hpq with ⟨r, hr, rfl⟩
  rw [TermAST.subtreeAt_append] at hq ⊢
  cases hp : t.subtreeAt p with
  | none => simp only [hp, Option.bind_none, Option.isSome_none, Bool.false_eq_true] at hq
  | some s₁ =>
    simp only [hp, Option.bind_some] at hq ⊢
    obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp hq
    exact ⟨s₁, s₂, rfl, hs₂, TermAST.size_lt_of_subtreeAt_ne_nil hr hs₂⟩

/-! ### Coq AST Alphabet, Anonymization & Proof States (`main.tex:159-203`) -/

/-- The four identifier categories used for predicate anonymization (`main.tex:196`):
inductive types, constants, constructors, and variables. -/
inductive IdCategory : Type where
  /-- Coq inductive type identifier. -/
  | inductiveType
  /-- Coq defined constant identifier. -/
  | constant
  /-- Coq inductive constructor identifier. -/
  | constructor
  /-- Local/bound variable identifier. -/
  | variable
  deriving DecidableEq, Repr

/-- The nine basic Coq identifiers retained verbatim under anonymization (`main.tex:200`):
`logic_false`, `logic_true`, `and`, `or`, `iff`, `not`, `eq`, `bool_true`, and `bool_false`. -/
inductive BasicIdent : Type where
  /-- Propositional falsehood (`False`). -/
  | logicFalse
  /-- Propositional truth (`True`). -/
  | logicTrue
  /-- Logical conjunction (`and`). -/
  | and
  /-- Logical disjunction (`or`). -/
  | or
  /-- Logical biconditional (`iff`). -/
  | iff
  /-- Logical negation (`not`). -/
  | not
  /-- Leibniz equality (`eq`). -/
  | eq
  /-- Boolean `true`. -/
  | boolTrue
  /-- Boolean `false`. -/
  | boolFalse
  deriving DecidableEq, Repr

/-- The four Coq AST datatype constructors retained under anonymization (`main.tex:202`):
`rel`, `prod`, `lambda`, and `evar`. -/
inductive RetainedCtor : Type where
  /-- De Bruijn index (`Rel`). -/
  | rel
  /-- Dependent product / implication (`Prod`). -/
  | prod
  /-- Function abstraction (`Lambda`). -/
  | lambda
  /-- Existential variable (`Evar`). -/
  | evar
  deriving DecidableEq, Repr

/-- Original node labels occurring in Coq proof-state ASTs (`main.tex:161, 196-202`). -/
inductive CoqNode : Type where
  /-- One of the 9 retained basic identifiers. -/
  | basicIdent (b : BasicIdent)
  /-- Any other identifier tagged with its category and original name. -/
  | ident (cat : IdCategory) (name : String)
  /-- One of the 4 retained Coq term constructors. -/
  | retainedCtor (c : RetainedCtor)
  /-- Any other Coq term constructor (e.g., `App`, `Case`, `Fix`). -/
  | otherCtor (name : String)
  deriving DecidableEq, Repr

/-- Abstracted node labels produced by predicate anonymization (`main.tex:192-203`). -/
inductive AnonymLabel : Type where
  /-- Retained basic identifier. -/
  | basicIdent (b : BasicIdent)
  /-- Abstracted identifier category (`inductive`, `const`, `construct`, `var`). -/
  | category (cat : IdCategory)
  /-- Retained Coq datatype constructor (`rel`, `prod`, `lambda`, `evar`). -/
  | retainedCtor (c : RetainedCtor)
  /-- Abstracted non-retained Coq datatype constructor. -/
  | otherCtor
  deriving DecidableEq, Repr

/-- Predicate anonymization map substituting non-basic identifiers with their categories while
retaining the 9 basic identifiers and 4 core Coq constructors (`main.tex:192-203`). -/
@[expose]
def CoqNode.anonymize : CoqNode → AnonymLabel
  | .basicIdent b => .basicIdent b
  | .ident cat _ => .category cat
  | .retainedCtor c => .retainedCtor c
  | .otherCtor _ => .otherCtor

/-- Anonymization is injective on the 9 basic identifiers. -/
theorem CoqNode.anonymize_basicIdent_inj {b₁ b₂ : BasicIdent}
    (h : (CoqNode.basicIdent b₁).anonymize = (CoqNode.basicIdent b₂).anonymize) : b₁ = b₂ := by
  cases h
  rfl

/-- Anonymization is injective on the 4 retained Coq constructors. -/
theorem CoqNode.anonymize_retainedCtor_inj {c₁ c₂ : RetainedCtor}
    (h : (CoqNode.retainedCtor c₁).anonymize = (CoqNode.retainedCtor c₂).anonymize) : c₁ = c₂ := by
  cases h
  rfl

/-- Anonymizing any non-basic identifier yields its category. -/
@[simp]
theorem CoqNode.anonymize_ident (cat : IdCategory) (n : String) :
    (CoqNode.ident cat n).anonymize = .category cat := rfl

/-- Two identifiers of the same category receive identical anonymous labels regardless of name. -/
theorem CoqNode.anonymize_ident_eq (cat : IdCategory) (n₁ n₂ : String) :
    (CoqNode.ident cat n₁).anonymize = (CoqNode.ident cat n₂).anonymize := rfl

/-- The four experimental predicate categories `AF`, `AR`, `OF`, and `OR` (`main.tex:368`). -/
inductive PredicateCategory : Type where
  /-- Anonymous feature predicates (includes representation + feature predicates, anonymized). -/
  | AF
  /-- Anonymous representation predicates only. -/
  | AR
  /-- Original feature predicates (includes representation + feature predicates, original). -/
  | OF
  /-- Original representation predicates only. -/
  | OR
  deriving DecidableEq, Repr

/-- Whether a predicate category uses anonymized node labels (`AF` and `AR`, `main.tex:368`). -/
@[expose]
def PredicateCategory.usesAnonymous : PredicateCategory → Bool
  | .AF | .AR => true
  | .OF | .OR => false

/-- Whether a predicate category includes feature predicates in addition to representation
predicates (`AF` and `OF`, `main.tex:368`). -/
@[expose]
def PredicateCategory.usesFeatures : PredicateCategory → Bool
  | .AF | .OF => true
  | .AR | .OR => false

/-- Position of a node in the goal AST (`goal_idx`, `main.tex:163`). -/
abbrev GoalIdx : Type := List ℕ

/-- Position of a node in a hypothesis AST (`hyp_idx`, `main.tex:164-165`), prefixed by the
hypothesis name so positions from distinct hypotheses have distinct indices. -/
@[ext]
structure HypIdx : Type where
  /-- Name of the hypothesis containing the node. -/
  hypName : String
  /-- Tree path inside that hypothesis's AST. -/
  path : List ℕ
  deriving DecidableEq, Repr

/-- A proof state $E \vdash g$ equipped with its unique natural-number identifier, named
hypotheses, and goal AST (`main.tex:139, 162-165`). -/
@[ext]
structure ProofState : Type where
  /-- Unique natural-number identifier assigned to the proof state (`main.tex:163`). -/
  id : ℕ
  /-- Named hypotheses $E$ in the proof state. -/
  hyps : List (String × TermAST CoqNode)
  /-- Goal AST $g$ to be proved. -/
  goal : TermAST CoqNode
  deriving DecidableEq, Repr

/-- Lookup the AST of hypothesis `h` in proof state `ps`. -/
@[expose]
def ProofState.lookupHyp (ps : ProofState) (h : String) : Option (TermAST CoqNode) :=
  ps.hyps.lookup h

/-- Lookup the subtree at `idx` inside the corresponding hypothesis of `ps`. -/
@[expose]
def ProofState.hypSubtreeAt (ps : ProofState) (idx : HypIdx) : Option (TermAST CoqNode) :=
  (ps.lookupHyp idx.hypName).bind (fun t ↦ t.subtreeAt idx.path)

/-- Characterization of `ProofState.hypSubtreeAt` directly via `ps.hyps.lookup`. -/
theorem ProofState.hypSubtreeAt_eq_lookup (ps : ProofState) (idx : HypIdx) :
    ps.hypSubtreeAt idx = (ps.hyps.lookup idx.hypName).bind (fun t ↦ t.subtreeAt idx.path) := rfl

/-- Lookup the original node label at `idx` inside the corresponding hypothesis of `ps`. -/
@[expose]
def ProofState.hypNodeAt (ps : ProofState) (idx : HypIdx) : Option CoqNode :=
  (ps.hypSubtreeAt idx).map TermAST.label

/-! ### Representation Predicates (`main.tex:159-166, 192-203`) -/

/-- Original goal representation predicate `goal_node(name, nat, goal_idx)` (`main.tex:162`). -/
def GoalNodeOrig (ps : ProofState) (name : CoqNode) (idx : GoalIdx) : Prop :=
  ps.goal.nodeAt idx = some name

/-- Original hypothesis representation predicate `hyp_node(name, nat, hyp_name, hyp_idx)`
(`main.tex:164`). -/
def HypNodeOrig (ps : ProofState) (name : CoqNode) (h : String) (idx : HypIdx) : Prop :=
  idx.hypName = h ∧ ps.hypNodeAt idx = some name

/-- Anonymous goal representation predicate `goal_node(anonym_name, nat, goal_idx, origin_name)`
(`main.tex:199`). -/
def GoalNodeAnon (ps : ProofState) (an : AnonymLabel) (idx : GoalIdx) (orig : CoqNode) : Prop :=
  ps.goal.nodeAt idx = some orig ∧ orig.anonymize = an

/-- Anonymous hypothesis representation predicate
`hyp_node(anonym_name, nat, hyp_name, hyp_idx, origin_name)` (`main.tex:199`). -/
def HypNodeAnon (ps : ProofState) (an : AnonymLabel) (h : String) (idx : HypIdx)
    (orig : CoqNode) : Prop :=
  idx.hypName = h ∧ ps.hypNodeAt idx = some orig ∧ orig.anonymize = an

/-- Characterization connecting anonymous and original goal representation predicates. -/
theorem goalNodeAnon_iff (ps : ProofState) (an : AnonymLabel) (idx : GoalIdx) (orig : CoqNode) :
    GoalNodeAnon ps an idx orig ↔ GoalNodeOrig ps orig idx ∧ orig.anonymize = an :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Constructor for `GoalNodeAnon` from `nodeAt` and anonymization equality. -/
theorem goalNodeAnon_of_eq {ps : ProofState} {an : AnonymLabel} {idx : GoalIdx} {orig : CoqNode}
    (hnode : ps.goal.nodeAt idx = some orig) (han : orig.anonymize = an) :
    GoalNodeAnon ps an idx orig :=
  ⟨hnode, han⟩

/-- Extract `ps.goal.nodeAt idx = some orig` from `GoalNodeAnon`. -/
theorem GoalNodeAnon.nodeAt {ps : ProofState} {an : AnonymLabel} {idx : GoalIdx} {orig : CoqNode}
    (h : GoalNodeAnon ps an idx orig) : ps.goal.nodeAt idx = some orig :=
  h.1

/-- Extract `orig.anonymize = an` from `GoalNodeAnon`. -/
theorem GoalNodeAnon.anonymize_eq {ps : ProofState} {an : AnonymLabel} {idx : GoalIdx}
    {orig : CoqNode} (h : GoalNodeAnon ps an idx orig) : orig.anonymize = an :=
  h.2

/-- Constructor for `HypNodeAnon`. -/
theorem hypNodeAnon_of_eq {ps : ProofState} {an : AnonymLabel} {h : String} {idx : HypIdx}
    {orig : CoqNode} (hname : idx.hypName = h) (hnode : ps.hypNodeAt idx = some orig)
    (han : orig.anonymize = an) : HypNodeAnon ps an h idx orig :=
  ⟨hname, hnode, han⟩

/-- Characterization connecting anonymous and original hypothesis representation predicates. -/
theorem hypNodeAnon_iff (ps : ProofState) (an : AnonymLabel) (h : String) (idx : HypIdx)
    (orig : CoqNode) :
    HypNodeAnon ps an h idx orig ↔ HypNodeOrig ps orig h idx ∧ orig.anonymize = an :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨⟨h₁, h₂⟩, h₃⟩, fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Nodes from distinct hypotheses always carry distinct `HypIdx` prefixes (`main.tex:165`). -/
theorem hypIdx_ne_of_hypNodeOrig_ne {ps : ProofState} {n₁ n₂ : CoqNode} {h₁ h₂ : String}
    {idx₁ idx₂ : HypIdx} (hh₁ : HypNodeOrig ps n₁ h₁ idx₁) (hh₂ : HypNodeOrig ps n₂ h₂ idx₂)
    (hne : h₁ ≠ h₂) : idx₁ ≠ idx₂ := by
  intro heq
  apply hne
  calc
    h₁ = idx₁.hypName := hh₁.1.symm
    _ = idx₂.hypName := congrArg HypIdx.hypName heq
    _ = h₂ := hh₂.1

/-! ### Positional & Equational Feature Predicates (`main.tex:168-191`) -/

/-- `goal_left(Goal_idx1, Goal_idx2)`: horizontal relative order in the goal (`main.tex:171`). -/
def GoalLeft (idx₁ idx₂ : GoalIdx) : Prop :=
  PosLeft idx₁ idx₂

/-- `goal_above(Nat, Goal_idx1, Goal_idx2)`: vertical ancestor relation between valid goal
positions (`main.tex:171`). -/
def GoalAbove (ps : ProofState) (idx₁ idx₂ : GoalIdx) : Prop :=
  (ps.goal.subtreeAt idx₁).isSome ∧ (ps.goal.subtreeAt idx₂).isSome ∧ PosAbove idx₁ idx₂

/-- `hyp_left(Hyp_idx1, Hyp_idx2)`: horizontal relative order within the same hypothesis
(`main.tex:173`). -/
def HypLeft (idx₁ idx₂ : HypIdx) : Prop :=
  idx₁.hypName = idx₂.hypName ∧ PosLeft idx₁.path idx₂.path

/-- `hyp_above(Nat, Hyp_idx1, Hyp_idx2)`: vertical ancestor relation within a hypothesis
(`main.tex:173`). -/
def HypAbove (ps : ProofState) (idx₁ idx₂ : HypIdx) : Prop :=
  idx₁.hypName = idx₂.hypName ∧
    (ps.hypSubtreeAt idx₁).isSome ∧ (ps.hypSubtreeAt idx₂).isSome ∧
    PosAbove idx₁.path idx₂.path

/-- `dif(Goal_idx1, Goal_idx2)`: distinctness of two goal positions (`main.tex:175`). -/
def GoalDif (idx₁ idx₂ : GoalIdx) : Prop :=
  idx₁ ≠ idx₂

/-- `eq_goal_term(Nat, Goal_idx1, Goal_idx2)`: equality of two subterms in the goal
(`main.tex:179`). -/
def EqGoalTerm (ps : ProofState) (idx₁ idx₂ : GoalIdx) : Prop :=
  ∃ t, ps.goal.subtreeAt idx₁ = some t ∧ ps.goal.subtreeAt idx₂ = some t

/-- `eq_goal_hyp_term(Nat, Goal_idx, Hyp_idx)`: equality between a goal subterm and a hypothesis
subterm (`main.tex:182`). -/
def EqGoalHypTerm (ps : ProofState) (gIdx : GoalIdx) (hIdx : HypIdx) : Prop :=
  ∃ t, ps.goal.subtreeAt gIdx = some t ∧ ps.hypSubtreeAt hIdx = some t

/-- `is_goal_root(Nat, Goal_idx)`: tests whether `idx` is the root of the goal (`main.tex:187`). -/
def IsGoalRoot (_ps : ProofState) (idx : GoalIdx) : Prop :=
  idx = []

/-- `is_hyp_root(Nat, Hyp_idx)`: tests whether `idx` is the root of a present hypothesis
(`main.tex:186`). -/
def IsHypRoot (ps : ProofState) (idx : HypIdx) : Prop :=
  idx.path = [] ∧ (ps.lookupHyp idx.hypName).isSome

/-- `eq_hyp_term(Nat, Hyp_idx1, Hyp_idx2)`: equality of two subterms occurring in *different*
hypotheses (`main.tex:188`). -/
def EqHypTerm (ps : ProofState) (idx₁ idx₂ : HypIdx) : Prop :=
  idx₁.hypName ≠ idx₂.hypName ∧
    ∃ t, ps.hypSubtreeAt idx₁ = some t ∧ ps.hypSubtreeAt idx₂ = some t

/-- `GoalAbove` constructor from valid subtrees and `PosAbove`. -/
theorem goalAbove_of_posAbove {ps : ProofState} {i₁ i₂ : GoalIdx}
    (h₁ : (ps.goal.subtreeAt i₁).isSome) (h₂ : (ps.goal.subtreeAt i₂).isSome)
    (hab : PosAbove i₁ i₂) : GoalAbove ps i₁ i₂ :=
  ⟨h₁, h₂, hab⟩

/-- `GoalDif` holds iff the two goal indices are distinct. -/
theorem goalDif_iff (i₁ i₂ : GoalIdx) : GoalDif i₁ i₂ ↔ i₁ ≠ i₂ := Iff.rfl

/-- `EqGoalTerm` constructor from a common subtree. -/
theorem eqGoalTerm_of_subtreeAt {ps : ProofState} {i₁ i₂ : GoalIdx} {t : TermAST CoqNode}
    (h₁ : ps.goal.subtreeAt i₁ = some t) (h₂ : ps.goal.subtreeAt i₂ = some t) :
    EqGoalTerm ps i₁ i₂ :=
  ⟨t, h₁, h₂⟩

/-- `EqGoalHypTerm` constructor from a common subtree. -/
theorem eqGoalHypTerm_of_subtreeAt {ps : ProofState} {g : GoalIdx} {h : HypIdx}
    {t : TermAST CoqNode} (hg : ps.goal.subtreeAt g = some t)
    (hh : ps.hypSubtreeAt h = some t) : EqGoalHypTerm ps g h :=
  ⟨t, hg, hh⟩

/-- Extract a common subtree witness from `EqGoalHypTerm`. -/
theorem EqGoalHypTerm.exists_subtree {ps : ProofState} {g : GoalIdx} {h : HypIdx}
    (heq : EqGoalHypTerm ps g h) :
    ∃ t, ps.goal.subtreeAt g = some t ∧ ps.hypSubtreeAt h = some t :=
  heq

/-- `GoalAbove` is irreflexive. -/
theorem goalAbove_irrefl (ps : ProofState) (idx : GoalIdx) : ¬ GoalAbove ps idx idx :=
  fun h ↦ posAbove_irrefl idx h.2.2

/-- `GoalAbove` is transitive. -/
theorem goalAbove_trans {ps : ProofState} {i₁ i₂ i₃ : GoalIdx}
    (h₁₂ : GoalAbove ps i₁ i₂) (h₂₃ : GoalAbove ps i₂ i₃) : GoalAbove ps i₁ i₃ :=
  ⟨h₁₂.1, h₂₃.2.1, posAbove_trans h₁₂.2.2 h₂₃.2.2⟩

/-- `HypAbove` is transitive. -/
theorem hypAbove_trans {ps : ProofState} {i₁ i₂ i₃ : HypIdx}
    (h₁₂ : HypAbove ps i₁ i₂) (h₂₃ : HypAbove ps i₂ i₃) : HypAbove ps i₁ i₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1, h₂₃.2.2.1, posAbove_trans h₁₂.2.2.2 h₂₃.2.2.2⟩

/-- `EqGoalTerm` is reflexive on valid goal positions. -/
theorem eqGoalTerm_refl {ps : ProofState} {idx : GoalIdx} (h : (ps.goal.subtreeAt idx).isSome) :
    EqGoalTerm ps idx idx := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
  exact ⟨t, ht, ht⟩

/-- `EqGoalTerm` is symmetric. -/
theorem eqGoalTerm_symm {ps : ProofState} {i₁ i₂ : GoalIdx} (h : EqGoalTerm ps i₁ i₂) :
    EqGoalTerm ps i₂ i₁ := by
  rcases h with ⟨t, h₁, h₂⟩
  exact ⟨t, h₂, h₁⟩

/-- `EqGoalTerm` is transitive. -/
theorem eqGoalTerm_trans {ps : ProofState} {i₁ i₂ i₃ : GoalIdx}
    (h₁₂ : EqGoalTerm ps i₁ i₂) (h₂₃ : EqGoalTerm ps i₂ i₃) : EqGoalTerm ps i₁ i₃ := by
  rcases h₁₂ with ⟨t₁, ha, hb⟩
  rcases h₂₃ with ⟨t₂, hb', hc⟩
  rw [hb] at hb'
  cases hb'
  exact ⟨t₁, ha, hc⟩

/-- `EqHypTerm` is irreflexive (requires two *different* hypotheses, `main.tex:188`). -/
theorem eqHypTerm_irrefl (ps : ProofState) (idx : HypIdx) : ¬ EqHypTerm ps idx idx :=
  fun ⟨h, _⟩ ↦ h rfl

/-- `EqHypTerm` is symmetric. -/
theorem eqHypTerm_symm {ps : ProofState} {i₁ i₂ : HypIdx} (h : EqHypTerm ps i₁ i₂) :
    EqHypTerm ps i₂ i₁ := by
  rcases h with ⟨hne, t, h₁, h₂⟩
  exact ⟨hne.symm, t, h₂, h₁⟩

/-- Cross-transitivity between `EqGoalTerm` and `EqGoalHypTerm`. -/
theorem eqGoalHypTerm_of_eqGoalTerm {ps : ProofState} {g₁ g₂ : GoalIdx} {h : HypIdx}
    (hg : EqGoalTerm ps g₁ g₂) (hgh : EqGoalHypTerm ps g₂ h) : EqGoalHypTerm ps g₁ h := by
  rcases hg with ⟨t₁, h₁, h₂⟩
  rcases hgh with ⟨t₂, h₂', hh⟩
  rw [h₂] at h₂'
  cases h₂'
  exact ⟨t₁, h₁, hh⟩

/-- Cross-transitivity between `EqGoalHypTerm` and `EqHypTerm`. -/
theorem eqGoalHypTerm_of_eqHypTerm {ps : ProofState} {g : GoalIdx} {h₁ h₂ : HypIdx}
    (hgh : EqGoalHypTerm ps g h₁) (hh : EqHypTerm ps h₁ h₂) : EqGoalHypTerm ps g h₂ := by
  rcases hgh with ⟨t₁, hg, ha⟩
  rcases hh with ⟨_, t₂, ha', hb⟩
  rw [ha] at ha'
  cases ha'
  exact ⟨t₁, hg, hb⟩

/-- **Equational feature predicates are determined by representation predicates**:
two goal subterms are equal (`EqGoalTerm`) if and only if both positions exist and their
relative original-node labels agree at every offset `r` (`main.tex:169, 198`). -/
theorem eqGoalTerm_iff_forall_nodeAt (ps : ProofState) (i₁ i₂ : GoalIdx) :
    EqGoalTerm ps i₁ i₂ ↔
      (ps.goal.subtreeAt i₁).isSome ∧ (ps.goal.subtreeAt i₂).isSome ∧
      ∀ r : List ℕ, ps.goal.nodeAt (i₁ ++ r) = ps.goal.nodeAt (i₂ ++ r) := by
  constructor
  · rintro ⟨t, h₁, h₂⟩
    refine ⟨by simp only [h₁, Option.isSome_some], by simp only [h₂, Option.isSome_some], ?_⟩
    intro r
    simp only [TermAST.nodeAt_append, h₁, h₂, Option.bind_some]
  · rintro ⟨hs₁, hs₂, hall⟩
    obtain ⟨t₁, h₁⟩ := Option.isSome_iff_exists.mp hs₁
    obtain ⟨t₂, h₂⟩ := Option.isSome_iff_exists.mp hs₂
    have heq : t₁ = t₂ := by
      apply TermAST.eq_of_forall_nodeAt
      intro r
      have hr := hall r
      simpa only [TermAST.nodeAt_append, h₁, h₂, Option.bind_some] using hr
    subst heq
    exact ⟨t₁, h₁, h₂⟩

/-! ### Quadratic Propositionalization Blowup on Chain ASTs (`main.tex:90, 117, 123`) -/

/-- A unary chain AST of depth `n` (`n + 1` nodes labeled by `a`). -/
@[expose]
def chainAST {α : Type u} (a : α) : ℕ → TermAST α
  | 0 => .node a []
  | n + 1 => .node a [chainAST a n]

/-- A chain AST of depth `n` has exactly `n + 1` nodes (representation facts). -/
@[simp]
theorem size_chainAST {α : Type u} (a : α) (n : ℕ) : (chainAST a n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [chainAST, TermAST.size, TermAST.size.listSize, ih]
    omega

/-- Lookup in `chainAST a n` succeeds iff the path consists of at most `n` zeros. -/
theorem subtreeAt_chainAST_isSome_iff {α : Type u} (a : α) (n : ℕ) (p : List ℕ) :
    ((chainAST a n).subtreeAt p).isSome ↔ ∃ k ≤ n, p = List.replicate k 0 := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil =>
      simp only [chainAST, TermAST.subtreeAt_nil, Option.isSome_some, true_iff]
      exact ⟨0, le_refl 0, rfl⟩
    | cons i rest =>
      simp only [chainAST, TermAST.subtreeAt_cons, List.getElem?_nil, Option.bind_none,
        Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨k, hk, heq⟩
      have : k = 0 := by omega
      subst this
      cases heq
  | succ m ih =>
    cases p with
    | nil =>
      simp only [chainAST, TermAST.subtreeAt_nil, Option.isSome_some, true_iff]
      exact ⟨0, Nat.zero_le _, rfl⟩
    | cons i rest =>
      cases i with
      | zero =>
        simp only [chainAST, TermAST.subtreeAt_cons, List.getElem?_cons_zero, Option.bind_some]
        rw [ih rest]
        constructor
        · rintro ⟨k, hk, rfl⟩
          exact ⟨k + 1, by omega, rfl⟩
        · rintro ⟨k, hk, heq⟩
          cases k with
          | zero => cases heq
          | succ k' =>
            simp only [List.replicate_succ, List.cons.injEq, true_and] at heq
            exact ⟨k', by omega, heq⟩
      | succ i' =>
        simp only [chainAST, TermAST.subtreeAt_cons, List.getElem?_cons_succ, List.getElem?_nil,
          Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
        rintro ⟨k, _, heq⟩
        cases k with
        | zero => cases heq
        | succ k' =>
          simp only [List.replicate_succ, List.cons.injEq] at heq
          omega

/-- On `chainAST`, `PosAbove` between `List.replicate k₁ 0` and `List.replicate k₂ 0` holds iff
`k₁ < k₂`. -/
theorem posAbove_replicate_iff (k₁ k₂ : ℕ) :
    PosAbove (List.replicate k₁ 0) (List.replicate k₂ 0) ↔ k₁ < k₂ := by
  constructor
  · intro h
    have hlt := posAbove_length_lt h
    simpa only [List.length_replicate] using hlt
  · intro hlt
    rw [posAbove_iff_exists_ne_nil]
    refine ⟨List.replicate (k₂ - k₁) 0, ?_, ?_⟩
    · intro hnil
      have hlen : (List.replicate (k₂ - k₁) 0).length = 0 := by rw [hnil]; rfl
      simp only [List.length_replicate] at hlen
      omega
    · rw [← List.replicate_add]
      congr 1
      omega

/-- Number of ordered pairs `(i, j)` in `List.range (n + 1)` with `i < j`. -/
@[expose]
def orderedPairCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => orderedPairCount n + n + 1

/-- Closed form: `orderedPairCount n = n * (n + 1) / 2`. -/
theorem orderedPairCount_eq (n : ℕ) : orderedPairCount n = n * (n + 1) / 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [orderedPairCount, ih]
    have hmul : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    have hmul2 : 2 * ((k + 1) * (k + 1 + 1) / 2) = (k + 1) * (k + 1 + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1)).two_dvd
    have halg : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 1 + 1) := by
      calc
        k * (k + 1) + 2 * (k + 1) = (k + 2) * (k + 1) := (Nat.add_mul k 2 (k + 1)).symm
        _ = (k + 1) * (k + 1 + 1) := by rw [Nat.mul_comm]
    omega

/-- **Quadratic propositionalization blowup (`main.tex:90, 117, 123`)**: in the chain proof state
with `n + 1` nodes (hence `n + 1` `goal_node` facts), the explicit list of valid `(p, q)` pairs
satisfying `GoalAbove` has length `n * (n + 1) / 2`. -/
theorem goalAbove_chainAST_pair_count (a : CoqNode) (n : ℕ) :
    let ps : ProofState := ⟨0, [], chainAST a n⟩
    let posList := (List.range (n + 1)).map (fun k ↦ List.replicate k 0)
    (posList.flatMap (fun p ↦ posList.filter (fun q ↦ decide (p.length < q.length)))).length =
      n * (n + 1) / 2 ∧
    ∀ p ∈ posList, ∀ q ∈ posList, (p.length < q.length ↔ GoalAbove ps p q) := by
  intro ps posList
  constructor
  · have hcount : ∀ m : ℕ,
        ((List.range (m + 1)).flatMap
          (fun i ↦ (List.range (m + 1)).filter (fun j ↦ decide (i < j)))).length =
        orderedPairCount m := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.length_append]
        have hlast : ((List.range (k + 1) ++ [k + 1]).filter
            (fun j ↦ decide (k + 1 < j))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro j hj
          simp only [List.mem_append, List.mem_range, List.mem_singleton, decide_eq_true_eq] at hj ⊢
          omega
        have hstep : ((List.range (k + 1)).flatMap (fun i ↦
            (List.range (k + 1) ++ [k + 1]).filter (fun j ↦ decide (i < j)))).length =
            ((List.range (k + 1)).flatMap (fun i ↦
              (List.range (k + 1)).filter (fun j ↦ decide (i < j)))).length + (k + 1) := by
          have hmap : ∀ l : List ℕ, (∀ i ∈ l, i < k + 1) →
              (l.flatMap (fun i ↦
                (List.range (k + 1) ++ [k + 1]).filter (fun j ↦ decide (i < j)))).length =
              (l.flatMap (fun i ↦
                (List.range (k + 1)).filter (fun j ↦ decide (i < j)))).length + l.length := by
            intro l hl
            induction l with
            | nil => rfl
            | cons x xs ihxs =>
              have hx : x < k + 1 := hl x (List.mem_cons_self ..)
              have hxs : ∀ i ∈ xs, i < k + 1 :=
                fun i hi ↦ hl i (List.mem_cons_of_mem x hi)
              have hrec := ihxs hxs
              simp only [List.flatMap_cons, List.filter_append, List.filter_cons,
                decide_eq_true hx, ↓reduceIte, List.filter_nil, List.length_append,
                List.length_cons, List.length_nil] at hrec ⊢
              omega
          have h := hmap (List.range (k + 1)) (fun i hi ↦ List.mem_range.mp hi)
          simpa only [List.length_range] using h
        rw [hlast, hstep, ih, orderedPairCount]
        omega
    have hmapLen :
        (posList.flatMap (fun p ↦ posList.filter (fun q ↦ decide (p.length < q.length)))).length =
        ((List.range (n + 1)).flatMap
          (fun i ↦ (List.range (n + 1)).filter (fun j ↦ decide (i < j)))).length := by
      simp only [posList, List.flatMap_map, List.filter_map, List.length_flatMap]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_def, List.length_map, List.length_replicate]
    rw [hmapLen, hcount n, orderedPairCount_eq]
  · intro p hp q hq
    simp only [posList, List.mem_map, List.mem_range] at hp hq
    rcases hp with ⟨k₁, hk₁, rfl⟩
    rcases hq with ⟨k₂, hk₂, rfl⟩
    simp only [List.length_replicate, GoalAbove, ps]
    have hvalid₁ : ((chainAST a n).subtreeAt (List.replicate k₁ 0)).isSome :=
      (subtreeAt_chainAST_isSome_iff a n _).mpr ⟨k₁, by omega, rfl⟩
    have hvalid₂ : ((chainAST a n).subtreeAt (List.replicate k₂ 0)).isSome :=
      (subtreeAt_chainAST_isSome_iff a n _).mpr ⟨k₂, by omega, rfl⟩
    rw [posAbove_replicate_iff]
    exact ⟨fun h ↦ ⟨hvalid₁, hvalid₂, h⟩, fun h ↦ h.2.2⟩

end Papers.arxiv_2411_01188
