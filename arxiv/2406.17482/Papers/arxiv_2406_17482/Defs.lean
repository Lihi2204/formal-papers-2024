module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Rasmus Ibsen-Jensen, David
   Purser, Patrick Totzke, Pierre Vandenhove, "The Power of Counting Steps in Quantitative
   Games", arXiv:2406.17482, https://arxiv.org/abs/2406.17482. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Topology
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Quantitative Games on Infinite Graphs: Core Definitions

Core definitions for two-player zero-sum turn-based deterministic games of infinite duration
played on edge-coloured arenas, memory structures (memoryless, finite-memory, step-counter,
step-counter plus finite memory, and step-counter plus 1-bit), product arenas, prefix-independent
and step-monotonic objectives, and quantitative mean-payoff / total-payoff objectives.

## Main definitions

- `Papers.arxiv_2406_17482.Arena`: edge-coloured two-player game arena without dead ends.
- `Papers.arxiv_2406_17482.History`, `Papers.arxiv_2406_17482.Play`: finite histories and
  infinite plays over `Cslib.ωSequence`.
- `Papers.arxiv_2406_17482.Strategy`, `Papers.arxiv_2406_17482.MemoryStructure`,
  `Papers.arxiv_2406_17482.MemoryStrategy`, `Papers.arxiv_2406_17482.MemorylessStrategy`,
  `Papers.arxiv_2406_17482.StepCounterStrategy`,
  `Papers.arxiv_2406_17482.StepCounterMemStrategy`,
  `Papers.arxiv_2406_17482.StepCounterBitStrategy`.
- `Papers.arxiv_2406_17482.IsPrefixIndependent`, `Papers.arxiv_2406_17482.PrefixPreorder`,
  `Papers.arxiv_2406_17482.IsStepMonotonic`,
  `Papers.arxiv_2406_17482.IsLengthIndepMonotonic`.
- Quantitative objectives `objMPsupGe`, `objMPsupGt`, `objMPinfGe`, `objMPinfGt`,
  `objTPsupGe`, `objTPsupGt`, `objTPinfGe`, `objTPinfGt`, `objTPsupInf`, `objTPinfInf`,
  `objTPsupGtNegInf`, `objTPinfGtNegInf`, and extended winning region `WinningRegionTP`.

## References

- Sougata Bose, Rasmus Ibsen-Jensen, David Purser, Patrick Totzke, Pierre Vandenhove,
  *The Power of Counting Steps in Quantitative Games*, arXiv:2406.17482 (2024).
-/

public section

namespace Papers.arxiv_2406_17482

open Cslib Cslib.ωSequence Filter

/-! ### Players and Arenas -/

/-- The two players in a zero-sum turn-based game on a graph. -/
inductive Player : Type
  | p1
  | p2
  deriving DecidableEq, Repr

/-- An edge-coloured two-player turn-based arena `A = (V, V₁, V₂, E)` without dead ends. -/
structure Arena (V : Type*) (E : Type*) (C : Type*) where
  /-- Ownership of each vertex (`p1` for Player 1, `p2` for Player 2). -/
  owner : V → Player
  /-- Source vertex of an edge (`from(e)`). -/
  fromVertex : E → V
  /-- Target vertex of an edge (`to(e)`). -/
  toVertex : E → V
  /-- Colour (or weight) of an edge (`col(e)`). -/
  col : E → C
  /-- Every vertex has at least one outgoing edge (no dead ends). -/
  nonblocking : ∀ v : V, ∃ e : E, fromVertex e = v

namespace Arena

variable {V E C : Type*}

/-- The set of outgoing edges from a vertex `v`. -/
def outEdges (A : Arena V E C) (v : V) : Set E :=
  { e : E | A.fromVertex e = v }

@[simp]
theorem mem_outEdges (A : Arena V E C) {v : V} {e : E} :
    e ∈ A.outEdges v ↔ A.fromVertex e = v := by rfl

/-- An arena is finitely branching if every vertex has finitely many outgoing edges. -/
def IsFinitelyBranching (A : Arena V E C) : Prop :=
  ∀ v : V, (A.outEdges v).Finite

theorem isFinitelyBranching_iff (A : Arena V E C) :
    A.IsFinitelyBranching ↔ ∀ v : V, (A.outEdges v).Finite := by rfl

/-- The last vertex reached after traversing a list of edges from `v₀`. -/
def lastVertex (A : Arena V E C) (v₀ : V) (es : List E) : V :=
  match es.getLast? with
  | none => v₀
  | some e => A.toVertex e

@[simp]
theorem lastVertex_nil (A : Arena V E C) (v₀ : V) : A.lastVertex v₀ [] = v₀ := by rfl

@[simp]
theorem lastVertex_singleton (A : Arena V E C) (v₀ : V) (e : E) :
    A.lastVertex v₀ [e] = A.toVertex e := by rfl

@[simp]
theorem lastVertex_append_singleton (A : Arena V E C) (v₀ : V) (es : List E) (e : E) :
    A.lastVertex v₀ (es ++ [e]) = A.toVertex e := by
  change (match (es ++ [e]).getLast? with | none => v₀ | some e => A.toVertex e) = A.toVertex e
  simp

theorem lastVertex_cons (A : Arena V E C) (v₀ : V) (e : E) (es : List E) :
    A.lastVertex v₀ (e :: es) = A.lastVertex (A.toVertex e) es := by
  cases es with
  | nil => rfl
  | cons e' es' =>
    have hne : (e' :: es') ≠ [] := List.cons_ne_nil _ _
    change (match (e :: e' :: es').getLast? with | none => v₀ | some e => A.toVertex e) =
      match (e' :: es').getLast? with | none => A.toVertex e | some e => A.toVertex e
    simp [List.getLast?_eq_getLast_of_ne_nil hne]

theorem lastVertex_append (A : Arena V E C) (v₀ : V) (es₁ es₂ : List E) :
    A.lastVertex v₀ (es₁ ++ es₂) = A.lastVertex (A.lastVertex v₀ es₁) es₂ := by
  induction es₁ generalizing v₀ with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append, lastVertex_cons]
    exact ih (A.toVertex e)

/-- Validity of a finite edge list starting at vertex `v₀`. -/
def IsValidHistory (A : Arena V E C) (v₀ : V) : List E → Prop
  | [] => True
  | e :: es => A.fromVertex e = v₀ ∧ A.IsValidHistory (A.toVertex e) es

@[simp]
theorem isValidHistory_nil (A : Arena V E C) (v₀ : V) : A.IsValidHistory v₀ [] := by
  exact (trivial : A.IsValidHistory v₀ [])

theorem isValidHistory_cons_iff (A : Arena V E C) (v₀ : V) (e : E) (es : List E) :
    A.IsValidHistory v₀ (e :: es) ↔
      A.fromVertex e = v₀ ∧ A.IsValidHistory (A.toVertex e) es := by rfl

theorem isValidHistory_append_iff (A : Arena V E C) (v₀ : V) (es₁ es₂ : List E) :
    A.IsValidHistory v₀ (es₁ ++ es₂) ↔
      A.IsValidHistory v₀ es₁ ∧ A.IsValidHistory (A.lastVertex v₀ es₁) es₂ := by
  induction es₁ generalizing v₀ with
  | nil => simp [IsValidHistory]
  | cons e es ih =>
    simp only [List.cons_append, A.isValidHistory_cons_iff, A.lastVertex_cons, ih, and_assoc]

theorem isValidHistory_append_singleton_iff (A : Arena V E C) (v₀ : V) (es : List E) (e : E) :
    A.IsValidHistory v₀ (es ++ [e]) ↔
      A.IsValidHistory v₀ es ∧ A.fromVertex e = A.lastVertex v₀ es := by
  rw [A.isValidHistory_append_iff]
  simp [IsValidHistory]

theorem isValidHistory_take (A : Arena V E C) {v₀ : V} {es : List E}
    (h : A.IsValidHistory v₀ es) (k : ℕ) : A.IsValidHistory v₀ (es.take k) := by
  have hsplit : es.take k ++ es.drop k = es := List.take_append_drop k es
  rw [← hsplit, A.isValidHistory_append_iff] at h
  exact h.1

theorem isValidHistory_drop (A : Arena V E C) {v₀ : V} {es : List E}
    (h : A.IsValidHistory v₀ es) (k : ℕ) :
    A.IsValidHistory (A.lastVertex v₀ (es.take k)) (es.drop k) := by
  have hsplit : es.take k ++ es.drop k = es := List.take_append_drop k es
  rw [← hsplit, A.isValidHistory_append_iff] at h
  exact h.2

/-- An arena is acyclic if no non-empty valid history starts and ends at the same vertex. -/
def IsAcyclic (A : Arena V E C) : Prop :=
  ∀ (v : V) (es : List E), A.IsValidHistory v es → es ≠ [] → A.lastVertex v es ≠ v

theorem isAcyclic_iff (A : Arena V E C) :
    A.IsAcyclic ↔
      ∀ (v : V) (es : List E), A.IsValidHistory v es → es ≠ [] → A.lastVertex v es ≠ v := by rfl

end Arena

/-! ### Finite Histories and Infinite Plays -/

/-- A finite history in arena `A` starting at initial vertex `v₀`. -/
@[ext]
structure History {V E C : Type*} (A : Arena V E C) (v₀ : V) where
  /-- Sequence of edges traversed along the history. -/
  edges : List E
  /-- Validity of the edge transitions starting from `v₀`. -/
  valid : A.IsValidHistory v₀ edges

namespace History

variable {V E C : Type*} {A : Arena V E C} {v₀ : V}

/-- The empty history at `v₀`. -/
def nil (A : Arena V E C) (v₀ : V) : History A v₀ :=
  ⟨[], A.isValidHistory_nil v₀⟩

/-- The length (number of steps) of a history. -/
def length (h : History A v₀) : ℕ :=
  h.edges.length

/-- The last vertex `to(h)` of a history. -/
def target (h : History A v₀) : V :=
  A.lastVertex v₀ h.edges

/-- The finite word of colours along a history. -/
def cols (h : History A v₀) : List C :=
  h.edges.map A.col

theorem length_eq (h : History A v₀) : h.length = h.edges.length := by rfl

theorem target_eq (h : History A v₀) : h.target = A.lastVertex v₀ h.edges := by rfl

theorem cols_eq (h : History A v₀) : h.cols = h.edges.map A.col := by rfl

@[simp]
theorem edges_nil : (History.nil A v₀).edges = [] := by rfl

@[simp]
theorem length_nil : (History.nil A v₀).length = 0 := by rfl

@[simp]
theorem target_nil : (History.nil A v₀).target = v₀ := by rfl

@[simp]
theorem cols_nil : (History.nil A v₀).cols = [] := by rfl

@[simp]
theorem length_cols (h : History A v₀) : h.cols.length = h.length := by
  change (h.edges.map A.col).length = h.edges.length
  simp

/-- Append one valid outgoing edge to the end of a history. -/
def snoc (h : History A v₀) (e : E) (he : A.fromVertex e = h.target) : History A v₀ :=
  ⟨h.edges ++ [e], (A.isValidHistory_append_singleton_iff v₀ h.edges e).2 ⟨h.valid, he⟩⟩

@[simp]
theorem edges_snoc (h : History A v₀) (e : E) (he : A.fromVertex e = h.target) :
    (h.snoc e he).edges = h.edges ++ [e] := by rfl

@[simp]
theorem length_snoc (h : History A v₀) (e : E) (he : A.fromVertex e = h.target) :
    (h.snoc e he).length = h.length + 1 := by
  change (h.edges ++ [e]).length = h.edges.length + 1
  simp

@[simp]
theorem target_snoc (h : History A v₀) (e : E) (he : A.fromVertex e = h.target) :
    (h.snoc e he).target = A.toVertex e := by
  change A.lastVertex v₀ (h.edges ++ [e]) = A.toVertex e
  simp

@[simp]
theorem cols_snoc (h : History A v₀) (e : E) (he : A.fromVertex e = h.target) :
    (h.snoc e he).cols = h.cols ++ [A.col e] := by
  change (h.edges ++ [e]).map A.col = h.edges.map A.col ++ [A.col e]
  simp

/-- Prefix of a history of length at most `k`. -/
def take (h : History A v₀) (k : ℕ) : History A v₀ :=
  ⟨h.edges.take k, A.isValidHistory_take h.valid k⟩

@[simp]
theorem edges_take (h : History A v₀) (k : ℕ) : (h.take k).edges = h.edges.take k := by rfl

@[simp]
theorem length_take (h : History A v₀) (k : ℕ) : (h.take k).length = min k h.length := by
  change (h.edges.take k).length = min k h.edges.length
  simp

theorem take_length (h : History A v₀) : h.take h.length = h :=
  History.ext (by change h.edges.take h.edges.length = h.edges; simp)

theorem take_zero (h : History A v₀) : h.take 0 = History.nil A v₀ :=
  History.ext (by change h.edges.take 0 = []; simp)

theorem take_take (h : History A v₀) (j k : ℕ) : (h.take k).take j = h.take (min j k) :=
  History.ext (by change (h.edges.take k).take j = h.edges.take (min j k); simp [List.take_take])

theorem take_snoc_of_le (h : History A v₀) (e : E) (he : A.fromVertex e = h.target)
    {k : ℕ} (hk : k ≤ h.length) : (h.snoc e he).take k = h.take k :=
  History.ext (by
    change (h.edges ++ [e]).take k = h.edges.take k
    exact List.take_append_of_le_length hk)

/-- Concatenation of two consecutive histories. -/
def append (h₁ : History A v₀) (h₂ : History A h₁.target) : History A v₀ :=
  ⟨h₁.edges ++ h₂.edges, (A.isValidHistory_append_iff v₀ h₁.edges h₂.edges).2 ⟨h₁.valid, h₂.valid⟩⟩

@[simp]
theorem edges_append (h₁ : History A v₀) (h₂ : History A h₁.target) :
    (h₁.append h₂).edges = h₁.edges ++ h₂.edges := by rfl

@[simp]
theorem length_append (h₁ : History A v₀) (h₂ : History A h₁.target) :
    (h₁.append h₂).length = h₁.length + h₂.length := by
  simp [append, length]

@[simp]
theorem target_append (h₁ : History A v₀) (h₂ : History A h₁.target) :
    (h₁.append h₂).target = h₂.target := by
  simp [append, target, Arena.lastVertex_append]

@[simp]
theorem cols_append (h₁ : History A v₀) (h₂ : History A h₁.target) :
    (h₁.append h₂).cols = h₁.cols ++ h₂.cols := by
  simp [append, cols]

/-- Suffix of a history starting after the first `k` edges. -/
def drop (h : History A v₀) (k : ℕ) : History A (h.take k).target :=
  ⟨h.edges.drop k, A.isValidHistory_drop h.valid k⟩

@[simp]
theorem edges_drop (h : History A v₀) (k : ℕ) : (h.drop k).edges = h.edges.drop k := by rfl

@[simp]
theorem target_drop (h : History A v₀) (k : ℕ) : (h.drop k).target = h.target := by
  have h1 : (h.take k).append (h.drop k) = h :=
    History.ext (by simp [append, take, drop])
  simpa [target_append] using congrArg History.target h1

/-- Induction principle on histories by appending single edges on the right (`snoc`). -/
theorem recSnoc {P : History A v₀ → Prop} (hnil : P (History.nil A v₀))
    (hsnoc : ∀ (h : History A v₀) (e : E) (he : A.fromVertex e = h.target),
      P h → P (h.snoc e he)) : ∀ h : History A v₀, P h := by
  intro ⟨es, hval⟩
  induction es using List.reverseRecOn with
  | nil => exact hnil
  | append_singleton es e ih =>
    have hpair := (A.isValidHistory_append_singleton_iff v₀ es e).1 hval
    exact hsnoc ⟨es, hpair.1⟩ e hpair.2 (ih hpair.1)

/-- In a finitely branching arena, there are finitely many length-`s` histories from `v₀`. -/
theorem finite_of_length (hfb : A.IsFinitelyBranching) (v₀ : V) (s : ℕ) :
    { h : History A v₀ | h.length = s }.Finite := by
  induction s with
  | zero =>
    have hsub : { h : History A v₀ | h.length = 0 } ⊆ {History.nil A v₀} := by
      intro h hh
      simp only [Set.mem_singleton_iff]
      exact History.ext (List.eq_nil_of_length_eq_zero hh)
    exact (Set.finite_singleton _).subset hsub
  | succ s ih =>
    let S : Set (History A v₀) := { h | h.length = s }
    have hcov : { h : History A v₀ | h.length = s + 1 } ⊆
        ⋃ h ∈ S, ⋃ e ∈ A.outEdges h.target,
          { h' : History A v₀ | h'.edges = h.edges ++ [e] } := by
      intro h hh
      change h.edges.length = s + 1 at hh
      have hne : h.edges ≠ [] := by
        intro hnil
        simp [hnil] at hh
      let init := h.edges.dropLast
      let last := h.edges.getLast hne
      have heq : h.edges = init ++ [last] := (List.dropLast_append_getLast hne).symm
      have hval := (A.isValidHistory_append_singleton_iff v₀ init last).1 (heq ▸ h.valid)
      have hlen : init.length = s := by
        have := congrArg List.length heq
        simp only [List.length_append, List.length_singleton] at this
        omega
      refine Set.mem_iUnion₂.2 ⟨⟨init, hval.1⟩, hlen, ?_⟩
      refine Set.mem_iUnion₂.2 ⟨last, hval.2, ?_⟩
      exact heq
    refine (ih.biUnion fun h _ => (hfb h.target).biUnion fun e _ => ?_).subset hcov
    exact Set.Subsingleton.finite fun h₁ h₁e h₂ h₂e => History.ext (h₁e.trans h₂e.symm)

/-- In a finitely branching arena, there are finitely many histories of length at most `k`. -/
theorem finite_of_length_le (hfb : A.IsFinitelyBranching) (v₀ : V) (k : ℕ) :
    { h : History A v₀ | h.length ≤ k }.Finite := by
  have hcov : { h : History A v₀ | h.length ≤ k } ⊆
      ⋃ s ∈ Finset.range (k + 1), { h : History A v₀ | h.length = s } := by
    intro h hh
    exact Set.mem_iUnion₂.2 ⟨h.length, Finset.mem_range.2 (Nat.lt_succ_of_le hh), rfl⟩
  exact ((Finset.finite_toSet _).biUnion fun s _ => finite_of_length hfb v₀ s).subset hcov

end History

/-- An infinite play in arena `A` starting at initial vertex `v₀`. -/
@[ext]
structure Play {V E C : Type*} (A : Arena V E C) (v₀ : V) where
  /-- Infinite sequence of edges traversed along the play. -/
  edges : ωSequence E
  /-- The first edge starts at `v₀`. -/
  valid_zero : A.fromVertex (edges 0) = v₀
  /-- Consecutive edges connect head-to-tail. -/
  valid_step : ∀ n : ℕ, A.fromVertex (edges (n + 1)) = A.toVertex (edges n)

namespace Play

variable {V E C : Type*} {A : Arena V E C} {v₀ : V}

/-- The vertex visited at step `n` of a play (`ρ.vertex 0 = v₀`). -/
def vertex (ρ : Play A v₀) : ℕ → V
  | 0 => v₀
  | n + 1 => A.toVertex (ρ.edges n)

@[simp]
theorem vertex_zero (ρ : Play A v₀) : ρ.vertex 0 = v₀ := by rfl

@[simp]
theorem vertex_succ (ρ : Play A v₀) (n : ℕ) : ρ.vertex (n + 1) = A.toVertex (ρ.edges n) := by rfl

theorem fromVertex_edges (ρ : Play A v₀) (n : ℕ) : A.fromVertex (ρ.edges n) = ρ.vertex n := by
  cases n with
  | zero => exact ρ.valid_zero
  | succ n => exact ρ.valid_step n

/-- The infinite word of colours along a play. -/
def col (ρ : Play A v₀) : ωSequence C :=
  ρ.edges.map A.col

@[simp]
theorem col_apply (ρ : Play A v₀) (n : ℕ) : ρ.col n = A.col (ρ.edges n) := by rfl

/-- The finite history consisting of the first `n` edges of a play. -/
def take (ρ : Play A v₀) (n : ℕ) : History A v₀ :=
  ⟨ρ.edges.take n, by
    induction n with
    | zero =>
      rw [ωSequence.take_zero]
      exact A.isValidHistory_nil v₀
    | succ n ih =>
      rw [ωSequence.take_succ', Arena.isValidHistory_append_singleton_iff]
      refine ⟨ih, ?_⟩
      rw [ρ.fromVertex_edges]
      cases n with
      | zero =>
        rw [ωSequence.take_zero]
        rfl
      | succ m =>
        rw [ωSequence.take_succ', Arena.lastVertex_append_singleton]
        rfl⟩

@[simp]
theorem edges_take (ρ : Play A v₀) (n : ℕ) : (ρ.take n).edges = ρ.edges.take n := by rfl

@[simp]
theorem length_take (ρ : Play A v₀) (n : ℕ) : (ρ.take n).length = n := by
  simp [History.length, take]

@[simp]
theorem target_take (ρ : Play A v₀) (n : ℕ) : (ρ.take n).target = ρ.vertex n := by
  cases n with
  | zero =>
    change A.lastVertex v₀ (ρ.edges.take 0) = v₀
    rw [ωSequence.take_zero]
    rfl
  | succ n =>
    change A.lastVertex v₀ (ρ.edges.take (n + 1)) = A.toVertex (ρ.edges n)
    rw [ωSequence.take_succ', Arena.lastVertex_append_singleton]

theorem take_succ (ρ : Play A v₀) (n : ℕ) :
    ρ.take (n + 1) = (ρ.take n).snoc (ρ.edges n) (by simp [ρ.fromVertex_edges]) :=
  History.ext (by rw [edges_take, History.edges_snoc, edges_take, ωSequence.take_succ'])

@[simp]
theorem cols_take (ρ : Play A v₀) (n : ℕ) : (ρ.take n).cols = ρ.col.take n := by
  simp [History.cols, take, col, ωSequence.map_take]

/-- The suffix of a play starting from step `n`. -/
def drop (ρ : Play A v₀) (n : ℕ) : Play A (ρ.vertex n) where
  edges := ρ.edges.drop n
  valid_zero := by
    simp only [ωSequence.get_drop, Nat.add_zero]
    exact ρ.fromVertex_edges n
  valid_step k := by
    simp only [ωSequence.get_drop, ← Nat.add_assoc]
    exact ρ.valid_step (n + k)

@[simp]
theorem edges_drop (ρ : Play A v₀) (n : ℕ) : (ρ.drop n).edges = ρ.edges.drop n := by rfl

@[simp]
theorem col_drop (ρ : Play A v₀) (n : ℕ) : (ρ.drop n).col = ρ.col.drop n := by
  ext k
  simp [col, drop]

@[simp]
theorem vertex_drop (ρ : Play A v₀) (n k : ℕ) : (ρ.drop n).vertex k = ρ.vertex (n + k) := by
  cases k with
  | zero => simp [drop]
  | succ k => simp [drop, ← Nat.add_assoc]

/-- Prepend a finite history `h` to a play starting at `h.target`. -/
def prependHistory (h : History A v₀) (ρ : Play A h.target) : Play A v₀ where
  edges := h.edges ++ω ρ.edges
  valid_zero := by
    cases he : h.edges with
    | nil =>
      have ht : h.target = v₀ := by simp [History.target, he]
      simpa [ωSequence.nil_append_ωSequence, ht] using ρ.valid_zero
    | cons e es =>
      have hv := h.valid
      rw [he, Arena.isValidHistory_cons_iff] at hv
      simpa [ωSequence.get_cons_append_zero] using hv.1
  valid_step n := by
    by_cases hlt : n + 1 < h.edges.length
    · have hlt' : n < h.edges.length := Nat.lt_of_succ_lt hlt
      rw [ωSequence.get_append_left (n := n + 1) (x := h.edges) (a := ρ.edges) hlt,
        ωSequence.get_append_left (n := n) (x := h.edges) (a := ρ.edges) hlt']
      have hdrop := A.isValidHistory_drop h.valid n
      have hsub : h.edges.drop n = h.edges[n] :: h.edges[n + 1] :: h.edges.drop (n + 2) := by
        rw [List.drop_eq_getElem_cons hlt', List.drop_eq_getElem_cons hlt]
      rw [hsub, Arena.isValidHistory_cons_iff, Arena.isValidHistory_cons_iff] at hdrop
      exact hdrop.2.1
    · by_cases heq : n + 1 = h.edges.length
      · have hlt' : n < h.edges.length := by omega
        rw [ωSequence.get_append_right' (xl := h.edges) (xs := ρ.edges) (by omega),
          ωSequence.get_append_left (n := n) (x := h.edges) (a := ρ.edges) hlt']
        have hzero : n + 1 - h.edges.length = 0 := by omega
        rw [hzero, ρ.valid_zero]
        have hne : h.edges ≠ [] := by
          intro hnil
          simp [hnil] at heq
        have hlast : h.edges[n] = h.edges.getLast hne := by
          rw [List.getLast_eq_getElem]
          congr 1
          omega
        rw [History.target, Arena.lastVertex, List.getLast?_eq_getLast_of_ne_nil hne, ← hlast]
      · have hge : h.edges.length ≤ n := by omega
        rw [ωSequence.get_append_right' (xl := h.edges) (xs := ρ.edges) (by omega),
          ωSequence.get_append_right' (xl := h.edges) (xs := ρ.edges) hge]
        have hsub : n + 1 - h.edges.length = (n - h.edges.length) + 1 := by omega
        rw [hsub]
        exact ρ.valid_step (n - h.edges.length)

@[simp]
theorem edges_prependHistory (h : History A v₀) (ρ : Play A h.target) :
    (prependHistory h ρ).edges = h.edges ++ω ρ.edges := by rfl

@[simp]
theorem col_prependHistory (h : History A v₀) (ρ : Play A h.target) :
    (prependHistory h ρ).col = h.cols ++ω ρ.col := by
  ext n
  simp [col, prependHistory, h.cols_eq, ωSequence.map_append_ωSequence]

theorem take_prependHistory_length (h : History A v₀) (ρ : Play A h.target) :
    (prependHistory h ρ).take h.length = h :=
  History.ext (by
    simp only [edges_take, prependHistory, History.length]
    rw [ωSequence.take_append_of_le_length (h := le_rfl), List.take_length])

theorem drop_prependHistory_length (h : History A v₀) (ρ : Play A h.target) :
    ((prependHistory h ρ).drop h.length).edges = ρ.edges := by
  simp [drop, prependHistory, h.length_eq, ωSequence.drop_append_ωSequence]

/-- In an acyclic arena, every infinite play visits each vertex at most once. -/
theorem vertex_injective_of_acyclic (hacyc : A.IsAcyclic) (ρ : Play A v₀) :
    Function.Injective ρ.vertex := by
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (by omega)
  let h := ((ρ.take j).drop i)
  have htk_eq : (ρ.take j).take i = ρ.take i :=
    History.ext (by
      simp only [History.edges_take, edges_take, ωSequence.take_take]
      rw [Nat.min_eq_right hlt.le])
  have hval : A.IsValidHistory (ρ.vertex i) h.edges := by
    have hv := A.isValidHistory_drop (ρ.take j).valid i
    have htv : A.lastVertex v₀ ((ρ.take j).edges.take i) = ρ.vertex i := by
      change ((ρ.take j).take i).target = ρ.vertex i
      rw [htk_eq, Play.target_take]
    rwa [htv] at hv
  have hne_list : h.edges ≠ [] := by
    intro he
    have hlen : h.edges.length = j - i := by
      simp [h, History.drop, Play.take]
    simp [he] at hlen
    omega
  have hlast : A.lastVertex (ρ.vertex i) h.edges = ρ.vertex i := by
    have ht : h.target = (ρ.take j).target := History.target_drop (ρ.take j) i
    have htv : ((ρ.take j).take i).target = ρ.vertex i := by
      rw [htk_eq, Play.target_take]
    rw [← htv]
    change h.target = _
    rw [ht, Play.target_take, htv, hij]
  exact hacyc (ρ.vertex i) h.edges hval hne_list hlast

end Play

/-! ### Strategies and Memory Structures -/

/-- A general (history-dependent) strategy for Player 1 from initial vertex `v₀`. -/
structure Strategy {V E C : Type*} (A : Arena V E C) (v₀ : V) where
  /-- Edge chosen by Player 1 after a finite history ending in a Player 1 vertex. -/
  choose : (h : History A v₀) → A.owner h.target = .p1 → E
  /-- The chosen edge starts at the current vertex `h.target`. -/
  choose_valid : ∀ (h : History A v₀) (hp : A.owner h.target = .p1),
    A.fromVertex (choose h hp) = h.target

namespace Strategy

variable {V E C : Type*} {A : Arena V E C} {v₀ : V}

/-- Consistency of a finite history `h` with a Player 1 strategy `σ`. -/
def HistoryConsistent (σ : Strategy A v₀) (h : History A v₀) : Prop :=
  ∀ (n : ℕ) (hn : n < h.edges.length) (hp : A.owner (h.take n).target = .p1),
    h.edges[n] = σ.choose (h.take n) hp

/-- Consistency of an infinite play `ρ` with a Player 1 strategy `σ`. -/
def PlayConsistent (σ : Strategy A v₀) (ρ : Play A v₀) : Prop :=
  ∀ (n : ℕ) (hp : A.owner (ρ.vertex n) = .p1),
    ρ.edges n = σ.choose (ρ.take n) (by simpa [Play.target_take] using hp)

theorem historyConsistent_iff (σ : Strategy A v₀) (h : History A v₀) :
    σ.HistoryConsistent h ↔
      ∀ (n : ℕ) (hn : n < h.edges.length) (hp : A.owner (h.take n).target = .p1),
        h.edges[n] = σ.choose (h.take n) hp := by rfl

theorem playConsistent_iff (σ : Strategy A v₀) (ρ : Play A v₀) :
    σ.PlayConsistent ρ ↔
      ∀ (n : ℕ) (hp : A.owner (ρ.vertex n) = .p1),
        ρ.edges n = σ.choose (ρ.take n) (by simpa [Play.target_take] using hp) := by rfl

theorem historyConsistent_nil (σ : Strategy A v₀) : σ.HistoryConsistent (History.nil A v₀) := by
  intro n hn
  simp at hn

theorem choose_congr (σ : Strategy A v₀) {h₁ h₂ : History A v₀} (heq : h₁ = h₂)
    (hp₁ : A.owner h₁.target = .p1) (hp₂ : A.owner h₂.target = .p1) :
    σ.choose h₁ hp₁ = σ.choose h₂ hp₂ := by
  subst heq
  rfl

theorem historyConsistent_snoc_iff (σ : Strategy A v₀) (h : History A v₀) (e : E)
    (he : A.fromVertex e = h.target) :
    σ.HistoryConsistent (h.snoc e he) ↔
      σ.HistoryConsistent h ∧ ∀ hp : A.owner h.target = .p1, e = σ.choose h hp := by
  constructor
  · intro hcons
    refine ⟨?_, ?_⟩
    · intro n hn hp
      have hn' : n < (h.snoc e he).edges.length := by simp [History.snoc]; omega
      have htk : (h.snoc e he).take n = h.take n :=
        History.take_snoc_of_le h e he (Nat.le_of_lt hn)
      have hp' : A.owner ((h.snoc e he).take n).target = .p1 := by rwa [htk]
      have hstep := hcons n hn' hp'
      have hget : (h.snoc e he).edges[n]'hn' = h.edges[n]'hn := by
        simp [History.snoc, List.getElem_append_left hn]
      rw [hget] at hstep
      exact hstep.trans (σ.choose_congr htk hp' hp)
    · intro hp
      have hn' : h.length < (h.snoc e he).edges.length := by
        simp [History.snoc, History.length]
      have htk : (h.snoc e he).take h.length = h := by
        rw [History.take_snoc_of_le h e he le_rfl, History.take_length]
      have hp' : A.owner ((h.snoc e he).take h.length).target = .p1 := by rwa [htk]
      have hstep := hcons h.length hn' hp'
      have hget : (h.snoc e he).edges[h.length]'hn' = e := by
        simp [History.snoc, History.length]
      rw [hget] at hstep
      exact hstep.trans (σ.choose_congr htk hp' hp)
  · rintro ⟨hcons, hstep⟩ n hn hp
    have hlen_snoc : (h.snoc e he).edges.length = h.edges.length + 1 := by
      simp [History.snoc]
    by_cases hlt : n < h.edges.length
    · have htk : (h.snoc e he).take n = h.take n :=
        History.take_snoc_of_le h e he (Nat.le_of_lt hlt)
      have hp' : A.owner (h.take n).target = .p1 := by rwa [← htk]
      have hget : (h.snoc e he).edges[n]'hn = h.edges[n]'hlt := by
        simp [History.snoc, List.getElem_append_left hlt]
      rw [hget]
      exact (hcons n hlt hp').trans (σ.choose_congr htk.symm hp' hp)
    · have hne : n = h.length := by change n = h.edges.length; omega
      subst hne
      have htk : (h.snoc e he).take h.length = h := by
        rw [History.take_snoc_of_le h e he le_rfl, History.take_length]
      have hp' : A.owner h.target = .p1 := by rwa [← htk]
      have hget : (h.snoc e he).edges[h.length]'hn = e := by
        simp [History.snoc, History.length]
      rw [hget]
      exact (hstep hp').trans (σ.choose_congr htk.symm hp' hp)

theorem historyConsistent_take (σ : Strategy A v₀) {h : History A v₀}
    (hc : σ.HistoryConsistent h) (k : ℕ) : σ.HistoryConsistent (h.take k) := by
  intro n hn hp
  have hlen : n < min k h.edges.length := by simpa [History.take] using hn
  have hnk : n < k := lt_of_lt_of_le hlen (min_le_left _ _)
  have hnh : n < h.edges.length := lt_of_lt_of_le hlen (min_le_right _ _)
  have htk : (h.take k).take n = h.take n := by
    rw [History.take_take, Nat.min_eq_left (Nat.le_of_lt hnk)]
  have hp' : A.owner (h.take n).target = .p1 := by rwa [← htk]
  have hget : (h.take k).edges[n]'hn = h.edges[n]'hnh := by
    simp [History.take]
  rw [hget]
  exact (hc n hnh hp').trans (σ.choose_congr htk.symm hp' hp)

theorem playConsistent_iff_forall_take (σ : Strategy A v₀) (ρ : Play A v₀) :
    σ.PlayConsistent ρ ↔ ∀ n : ℕ, σ.HistoryConsistent (ρ.take n) := by
  constructor
  · intro hρ n
    induction n with
    | zero =>
      have : ρ.take 0 = History.nil A v₀ :=
        History.ext (by simp [Play.take, ωSequence.take_zero])
      rw [this]
      exact σ.historyConsistent_nil
    | succ n ih =>
      rw [ρ.take_succ, σ.historyConsistent_snoc_iff]
      refine ⟨ih, fun hp => ?_⟩
      have hp' : A.owner (ρ.vertex n) = .p1 := by simpa [Play.target_take] using hp
      exact hρ n hp'
  · intro hall n hp
    have hsucc := hall (n + 1)
    rw [ρ.take_succ, σ.historyConsistent_snoc_iff] at hsucc
    exact hsucc.2 (by simpa [Play.target_take] using hp)

private noncomputable def extendHist (σ : Strategy A v₀) (h : History A v₀)
    (hc : σ.HistoryConsistent h) :
    (k : ℕ) → { h' : History A v₀ // σ.HistoryConsistent h' ∧ h'.length = h.length + k }
  | 0 => ⟨h, hc, by simp⟩
  | k + 1 =>
    let cur := extendHist σ h hc k
    let e : E :=
      if hp : A.owner cur.1.target = .p1 then σ.choose cur.1 hp
      else Classical.choose (A.nonblocking cur.1.target)
    have he : A.fromVertex e = cur.1.target := by
      dsimp only [e]
      split_ifs with hp
      · exact σ.choose_valid cur.1 hp
      · exact Classical.choose_spec (A.nonblocking cur.1.target)
    have hcons : σ.HistoryConsistent (cur.1.snoc e he) := by
      rw [σ.historyConsistent_snoc_iff]
      refine ⟨cur.2.1, fun hp => ?_⟩
      simp only [e, hp, ↓reduceDIte]
    ⟨cur.1.snoc e he, hcons, by simp [cur.2.2]; omega⟩

/-- Extend any consistent finite history `h` to a consistent infinite play (using `nonblocking`). -/
theorem exists_play_extending (σ : Strategy A v₀) {h : History A v₀}
    (hc : σ.HistoryConsistent h) :
    ∃ ρ : Play A v₀, σ.PlayConsistent ρ ∧ ρ.take h.length = h := by
  let nextHist := extendHist σ h hc
  have hprefix : ∀ k : ℕ, (nextHist (k + 1)).1.take (h.length + k) = (nextHist k).1 := by
    intro k
    dsimp only [nextHist, extendHist]
    rw [History.take_snoc_of_le _ _ _ (by rw [(extendHist σ h hc k).2.2])]
    have hlen : (extendHist σ h hc k).1.edges.length ≤ h.length + k := by
      have := (extendHist σ h hc k).2.2
      change (extendHist σ h hc k).1.edges.length = h.length + k at this
      omega
    exact History.ext (by rw [History.edges_take]; exact List.take_of_length_le hlen)
  have hagree : ∀ (k₁ k₂ : ℕ), k₁ ≤ k₂ →
      (nextHist k₂).1.take (h.length + k₁) = (nextHist k₁).1 := by
    intro k₁ k₂ hle
    induction hle with
    | refl =>
      have hlen : (nextHist k₁).1.edges.length ≤ h.length + k₁ := by
        have := (nextHist k₁).2.2
        change (nextHist k₁).1.edges.length = h.length + k₁ at this
        omega
      exact History.ext (by rw [History.edges_take]; exact List.take_of_length_le hlen)
    | @step k₂ hle ih =>
      have htk : ((nextHist (k₂ + 1)).1.take (h.length + k₂)).take (h.length + k₁) =
          (nextHist (k₂ + 1)).1.take (h.length + k₁) := by
        rw [History.take_take, Nat.min_eq_left (Nat.add_le_add_left hle h.length)]
      rw [← htk, hprefix k₂, ih]
  let edgeAt : ℕ → E := fun n =>
    (nextHist (n + 1)).1.edges[n]'(by
      have := (nextHist (n + 1)).2.2
      change (nextHist (n + 1)).1.edges.length = h.length + (n + 1) at this
      omega)
  have htake_eq : ∀ n : ℕ, (ωSequence.mk edgeAt).take n = (nextHist n).1.edges.take n := by
    intro n
    apply List.ext_getElem
    · simp only [ωSequence.length_take, List.length_take]
      have := (nextHist n).2.2
      change (nextHist n).1.edges.length = h.length + n at this
      omega
    · intro i hi₁ hi₂
      simp only [ωSequence.length_take] at hi₁
      rw [ωSequence.take_get (a := ωSequence.mk edgeAt) (n := n) (m := i)
        (by simp [hi₁]), List.getElem_take]
      have hlen_n : (nextHist n).1.edges.length = h.length + n := (nextHist n).2.2
      have hlen_i : (nextHist (i + 1)).1.edges.length = h.length + (i + 1) :=
        (nextHist (i + 1)).2.2
      have hle : i + 1 ≤ n := by omega
      have hag : List.take (h.length + (i + 1)) (nextHist n).1.edges = (nextHist (i + 1)).1.edges :=
        congrArg History.edges (hagree (i + 1) n hle)
      have hi_n : i < (nextHist n).1.edges.length := by omega
      have hi_tk : i < (List.take (h.length + (i + 1)) (nextHist n).1.edges).length := by
        rw [hag]; omega
      change (nextHist (i + 1)).1.edges[i]'(by omega) = (nextHist n).1.edges[i]'hi_n
      have h1 : (nextHist (i + 1)).1.edges[i]'(by omega) =
          (List.take (h.length + (i + 1)) (nextHist n).1.edges)[i]'hi_tk := by
        simp only [hag]
      rw [h1, List.getElem_take]
  have hval_take : ∀ n : ℕ, A.IsValidHistory v₀ ((ωSequence.mk edgeAt).take n) := by
    intro n
    rw [htake_eq n]
    exact A.isValidHistory_take (nextHist n).1.valid n
  let ρ : Play A v₀ :=
    { edges := ωSequence.mk edgeAt
      valid_zero := by
        have hv := hval_take 1
        rw [ωSequence.take_one, Arena.isValidHistory_cons_iff] at hv
        exact hv.1
      valid_step := fun n => by
        have hv := hval_take (n + 2)
        have hdrop := A.isValidHistory_drop hv n
        have hsub : ((ωSequence.mk edgeAt).take (n + 2)).drop n = [edgeAt n, edgeAt (n + 1)] := by
          apply List.ext_getElem
          · simp
          · intro i hi₁ hi₂
            simp only [List.length_cons, List.length_nil] at hi₂
            rw [List.getElem_drop,
              ωSequence.take_get (a := ωSequence.mk edgeAt) (n := n + 2) (m := n + i)
                (by simp; omega)]
            match i with
            | 0 => rfl
            | 1 => rfl
        rw [hsub, Arena.isValidHistory_cons_iff, Arena.isValidHistory_cons_iff] at hdrop
        exact hdrop.2.1 }
  refine ⟨ρ, ?_, ?_⟩
  · rw [σ.playConsistent_iff_forall_take]
    intro n
    have heq : ρ.take n = (nextHist n).1.take n := History.ext (htake_eq n)
    rw [heq]
    exact σ.historyConsistent_take (nextHist n).2.1 n
  · refine History.ext ?_
    have heq : (ρ.take h.length).edges = (nextHist h.length).1.edges.take h.length :=
      htake_eq h.length
    have h0 := congrArg History.edges (hagree 0 h.length (Nat.zero_le _))
    simpa [nextHist, extendHist] using heq.trans h0

/-- A strategy `σ` from `v₀` is winning for objective `O` if every consistent play has colour
sequence in `O`. -/
def IsWinning (σ : Strategy A v₀) (O : Set (ωSequence C)) : Prop :=
  ∀ ρ : Play A v₀, σ.PlayConsistent ρ → ρ.col ∈ O

theorem isWinning_iff (σ : Strategy A v₀) (O : Set (ωSequence C)) :
    σ.IsWinning O ↔ ∀ ρ : Play A v₀, σ.PlayConsistent ρ → ρ.col ∈ O := by rfl

/-- Suffix (residual) strategy after a consistent history `h`. -/
def shift (σ : Strategy A v₀) (h : History A v₀) : Strategy A h.target where
  choose h' hp := σ.choose (h.append h') (by simpa [History.target_append] using hp)
  choose_valid h' hp := by
    simpa [History.target_append] using
      σ.choose_valid (h.append h') (by simpa [History.target_append] using hp)

@[simp]
theorem shift_choose (σ : Strategy A v₀) (h : History A v₀) (h' : History A h.target)
    (hp : A.owner h'.target = .p1) :
    (σ.shift h).choose h' hp =
      σ.choose (h.append h') (by simpa [History.target_append] using hp) := by rfl

theorem playConsistent_prependHistory_of_shift (σ : Strategy A v₀) {h : History A v₀}
    (hc : σ.HistoryConsistent h) {ρ : Play A h.target}
    (hρ : (σ.shift h).PlayConsistent ρ) :
    σ.PlayConsistent (Play.prependHistory h ρ) := by
  intro n hp
  by_cases hlt : n < h.length
  · have htk : (Play.prependHistory h ρ).take n = h.take n :=
      History.ext (by
        simp only [Play.edges_take, Play.prependHistory, History.edges_take]
        exact ωSequence.take_append_of_le_length n h.edges ρ.edges (Nat.le_of_lt hlt))
    have hp' : A.owner (h.take n).target = .p1 := by
      have hv : (Play.prependHistory h ρ).vertex n = (h.take n).target := by
        rw [← Play.target_take, htk]
      rwa [← hv]
    have hstep := hc n hlt hp'
    change (h.edges ++ω ρ.edges) n = σ.choose ((Play.prependHistory h ρ).take n) _
    rw [ωSequence.get_append_left (n := n) (x := h.edges) (a := ρ.edges) hlt]
    exact hstep.trans (σ.choose_congr htk.symm hp' _)
  · have hge : h.length ≤ n := Nat.le_of_not_lt hlt
    let k := n - h.length
    have hnk : h.length + k = n := Nat.add_sub_cancel' hge
    have htk : (Play.prependHistory h ρ).take n = h.append (ρ.take k) :=
      History.ext (by
        simp only [Play.edges_take, History.edges_append, Play.prependHistory]
        rw [← hnk]
        exact (ωSequence.append_take (x := h.edges) (a := ρ.edges) (n := k)).symm)
    have hp' : A.owner (ρ.vertex k) = .p1 := by
      have hv : (Play.prependHistory h ρ).vertex n = ρ.vertex k := by
        rw [← Play.target_take, htk, History.target_append, Play.target_take]
      rwa [← hv]
    have hstep := hρ k hp'
    change (h.edges ++ω ρ.edges) n = σ.choose ((Play.prependHistory h ρ).take n) _
    rw [ωSequence.get_append_right' (xl := h.edges) (xs := ρ.edges) hge]
    exact hstep.trans (σ.choose_congr htk.symm _ _)

end Strategy

/-- The winning region `W_{A, 1}` of Player 1 in arena `A` for objective `O`. -/
def Arena.WinningRegion {V E C : Type*} (A : Arena V E C) (O : Set (ωSequence C)) : Set V :=
  { v : V | ∃ σ : Strategy A v, σ.IsWinning O }

theorem Arena.mem_winningRegion_iff {V E C : Type*} (A : Arena V E C) (O : Set (ωSequence C))
    (v : V) : v ∈ A.WinningRegion O ↔ ∃ σ : Strategy A v, σ.IsWinning O := by rfl

/-- A memory structure `M = (M, m₀, δ)` over arena `A`. -/
structure MemoryStructure {V E C : Type*} (A : Arena V E C) (M : Type*) where
  /-- Initial memory state `m₀`. -/
  init : M
  /-- Transition function `δ : M × E → M`. -/
  update : M → E → M

namespace MemoryStructure

variable {V E C M : Type*} {A : Arena V E C}

/-- Extended transition function `δ*` on finite edge lists. -/
def updateList (mem : MemoryStructure A M) (m : M) (es : List E) : M :=
  es.foldl mem.update m

/-- Memory state reached after a finite history `h`. -/
def eval (mem : MemoryStructure A M) {v₀ : V} (h : History A v₀) : M :=
  mem.updateList mem.init h.edges

@[simp]
theorem updateList_nil (mem : MemoryStructure A M) (m : M) :
    mem.updateList m [] = m := by rfl

@[simp]
theorem updateList_cons (mem : MemoryStructure A M) (m : M) (e : E) (es : List E) :
    mem.updateList m (e :: es) = mem.updateList (mem.update m e) es := by rfl

@[simp]
theorem updateList_append (mem : MemoryStructure A M) (m : M) (es₁ es₂ : List E) :
    mem.updateList m (es₁ ++ es₂) = mem.updateList (mem.updateList m es₁) es₂ := by
  simp [updateList, List.foldl_append]

@[simp]
theorem eval_nil (mem : MemoryStructure A M) (v₀ : V) :
    mem.eval (History.nil A v₀) = mem.init := by rfl

@[simp]
theorem eval_snoc (mem : MemoryStructure A M) {v₀ : V} (h : History A v₀) (e : E)
    (he : A.fromVertex e = h.target) :
    mem.eval (h.snoc e he) = mem.update (mem.eval h) e := by
  change mem.updateList mem.init (h.edges ++ [e]) = mem.update (mem.updateList mem.init h.edges) e
  simp [updateList, List.foldl_append]

end MemoryStructure

/-- A strategy based on a memory structure `M`. -/
structure MemoryStrategy {V E C : Type*} (A : Arena V E C) (M : Type*) where
  /-- Underlying memory structure. -/
  mem : MemoryStructure A M
  /-- Next-move function `V₁ × M → E`. -/
  choose : (v : V) → A.owner v = .p1 → M → E
  /-- Validity of chosen outgoing edges. -/
  choose_valid : ∀ (v : V) (hp : A.owner v = .p1) (m : M), A.fromVertex (choose v hp m) = v

namespace MemoryStrategy

variable {V E C M : Type*} {A : Arena V E C}

/-- Convert a memory-based strategy to a general history-based strategy from `v₀`. -/
def toStrategy (σ : MemoryStrategy A M) (v₀ : V) : Strategy A v₀ where
  choose h hp := σ.choose h.target hp (σ.mem.eval h)
  choose_valid h hp := σ.choose_valid h.target hp (σ.mem.eval h)

@[simp]
theorem toStrategy_choose (σ : MemoryStrategy A M) (v₀ : V) (h : History A v₀)
    (hp : A.owner h.target = .p1) :
    (σ.toStrategy v₀).choose h hp = σ.choose h.target hp (σ.mem.eval h) := by rfl

/-- A memory strategy is uniformly winning for `O` if it wins from every vertex in the winning
region `W_{A, 1}`. -/
def IsUniformlyWinning (σ : MemoryStrategy A M) (O : Set (ωSequence C)) : Prop :=
  ∀ v ∈ A.WinningRegion O, (σ.toStrategy v).IsWinning O

theorem isUniformlyWinning_iff (σ : MemoryStrategy A M) (O : Set (ωSequence C)) :
    σ.IsUniformlyWinning O ↔ ∀ v ∈ A.WinningRegion O, (σ.toStrategy v).IsWinning O := by rfl

end MemoryStrategy

/-- A memoryless (positional) strategy `σ : V₁ → E`. -/
structure MemorylessStrategy {V E C : Type*} (A : Arena V E C) where
  /-- Edge chosen at each Player 1 vertex. -/
  choose : (v : V) → A.owner v = .p1 → E
  /-- Validity of chosen outgoing edges. -/
  choose_valid : ∀ (v : V) (hp : A.owner v = .p1), A.fromVertex (choose v hp) = v

namespace MemorylessStrategy

variable {V E C : Type*} {A : Arena V E C}

/-- View a memoryless strategy as a 1-state (`Unit`) memory strategy. -/
def toMemoryStrategy (σ : MemorylessStrategy A) : MemoryStrategy A Unit where
  mem := ⟨(), fun _ _ => ()⟩
  choose v hp _ := σ.choose v hp
  choose_valid v hp _ := σ.choose_valid v hp

/-- View a memoryless strategy as a general strategy from `v₀`. -/
def toStrategy (σ : MemorylessStrategy A) (v₀ : V) : Strategy A v₀ :=
  σ.toMemoryStrategy.toStrategy v₀

@[simp]
theorem toStrategy_choose (σ : MemorylessStrategy A) (v₀ : V) (h : History A v₀)
    (hp : A.owner h.target = .p1) :
    (σ.toStrategy v₀).choose h hp = σ.choose h.target hp := by rfl

/-- Uniform winning condition for a memoryless strategy. -/
def IsUniformlyWinning (σ : MemorylessStrategy A) (O : Set (ωSequence C)) : Prop :=
  ∀ v ∈ A.WinningRegion O, (σ.toStrategy v).IsWinning O

theorem isUniformlyWinning_iff (σ : MemorylessStrategy A) (O : Set (ωSequence C)) :
    σ.IsUniformlyWinning O ↔ ∀ v ∈ A.WinningRegion O, (σ.toStrategy v).IsWinning O := by rfl

end MemorylessStrategy

/-- The step-counter memory structure `S = (ℕ, 0, (s, e) ↦ s + 1)`. -/
def stepCounterMemory {V E C : Type*} (A : Arena V E C) : MemoryStructure A ℕ where
  init := 0
  update s _ := s + 1

@[simp]
theorem stepCounterMemory_eval {V E C : Type*} {A : Arena V E C} {v₀ : V} (h : History A v₀) :
    (stepCounterMemory A).eval h = h.length := by
  induction h using History.recSnoc with
  | hnil => rfl
  | hsnoc h e he ih =>
    rw [MemoryStructure.eval_snoc, History.length_snoc, ← ih]
    rfl

/-- A step-counter (Markov) strategy `σ : V₁ × ℕ → E`. -/
structure StepCounterStrategy {V E C : Type*} (A : Arena V E C) where
  /-- Edge chosen at a Player 1 vertex at step `s`. -/
  choose : (v : V) → A.owner v = .p1 → ℕ → E
  /-- Validity of chosen outgoing edges. -/
  choose_valid : ∀ (v : V) (hp : A.owner v = .p1) (s : ℕ), A.fromVertex (choose v hp s) = v

namespace StepCounterStrategy

variable {V E C : Type*} {A : Arena V E C}

/-- View a step-counter strategy as a `MemoryStrategy A ℕ` on `stepCounterMemory A`. -/
def toMemoryStrategy (σ : StepCounterStrategy A) : MemoryStrategy A ℕ where
  mem := stepCounterMemory A
  choose := σ.choose
  choose_valid := σ.choose_valid

/-- Convert a step-counter strategy into a general strategy from `v₀`. -/
def toStrategy (σ : StepCounterStrategy A) (v₀ : V) : Strategy A v₀ :=
  σ.toMemoryStrategy.toStrategy v₀

@[simp]
theorem toStrategy_choose (σ : StepCounterStrategy A) (v₀ : V) (h : History A v₀)
    (hp : A.owner h.target = .p1) :
    (σ.toStrategy v₀).choose h hp = σ.choose h.target hp h.length := by
  rw [toStrategy, toMemoryStrategy, MemoryStrategy.toStrategy]
  exact congrArg (σ.choose h.target hp) (stepCounterMemory_eval h)

/-- Uniform winning condition for a step-counter strategy. -/
def IsUniformlyWinning (σ : StepCounterStrategy A) (O : Set (ωSequence C)) : Prop :=
  ∀ v ∈ A.WinningRegion O, (σ.toStrategy v).IsWinning O

theorem isUniformlyWinning_iff (σ : StepCounterStrategy A) (O : Set (ωSequence C)) :
    σ.IsUniformlyWinning O ↔ ∀ v ∈ A.WinningRegion O, (σ.toStrategy v).IsWinning O := by rfl

end StepCounterStrategy

/-- A strategy based on a step counter together with auxiliary memory state space `F`
(step-counter + finite memory when `[Finite F]`, step-counter + 1-bit when `F = Bool`). -/
structure StepCounterMemStrategy {V E C : Type*} (A : Arena V E C) (F : Type*) where
  /-- Initial auxiliary memory state. -/
  init : F
  /-- Auxiliary memory update given current step `s`, state `f`, and traversed edge `e`. -/
  memUpdate : ℕ → F → E → F
  /-- Edge chosen at a Player 1 vertex given current step `s` and auxiliary memory state `f`. -/
  choose : (v : V) → A.owner v = .p1 → ℕ → F → E
  /-- Validity of chosen outgoing edges. -/
  choose_valid : ∀ (v : V) (hp : A.owner v = .p1) (s : ℕ) (f : F),
    A.fromVertex (choose v hp s f) = v

namespace StepCounterMemStrategy

variable {V E C F : Type*} {A : Arena V E C}

/-- Underlying `ℕ × F` memory structure where the first component counts steps. -/
def toMemoryStructure (σ : StepCounterMemStrategy A F) : MemoryStructure A (ℕ × F) where
  init := (0, σ.init)
  update sf e := (sf.1 + 1, σ.memUpdate sf.1 sf.2 e)

/-- Auxiliary memory state reached after history `h`. -/
def evalMem (σ : StepCounterMemStrategy A F) {v₀ : V} (h : History A v₀) : F :=
  (σ.toMemoryStructure.eval h).2

theorem eval_fst (σ : StepCounterMemStrategy A F) {v₀ : V} (h : History A v₀) :
    (σ.toMemoryStructure.eval h).1 = h.length := by
  induction h using History.recSnoc with
  | hnil => rfl
  | hsnoc h e he ih =>
    rw [MemoryStructure.eval_snoc, History.length_snoc, ← ih]
    rfl

@[simp]
theorem evalMem_nil (σ : StepCounterMemStrategy A F) (v₀ : V) :
    σ.evalMem (History.nil A v₀) = σ.init := by rfl

@[simp]
theorem evalMem_snoc (σ : StepCounterMemStrategy A F) {v₀ : V} (h : History A v₀) (e : E)
    (he : A.fromVertex e = h.target) :
    σ.evalMem (h.snoc e he) = σ.memUpdate h.length (σ.evalMem h) e := by
  rw [evalMem, MemoryStructure.eval_snoc]
  change σ.memUpdate (σ.toMemoryStructure.eval h).1 (σ.toMemoryStructure.eval h).2 e = _
  rw [σ.eval_fst h]
  rfl

/-- View a step-counter + `F` strategy as a `MemoryStrategy A (ℕ × F)`. -/
def toMemoryStrategy (σ : StepCounterMemStrategy A F) : MemoryStrategy A (ℕ × F) where
  mem := σ.toMemoryStructure
  choose v hp sf := σ.choose v hp sf.1 sf.2
  choose_valid v hp sf := σ.choose_valid v hp sf.1 sf.2

/-- Convert a step-counter + `F` strategy into a general strategy from `v₀`. -/
def toStrategy (σ : StepCounterMemStrategy A F) (v₀ : V) : Strategy A v₀ :=
  σ.toMemoryStrategy.toStrategy v₀

@[simp]
theorem toStrategy_choose (σ : StepCounterMemStrategy A F) (v₀ : V) (h : History A v₀)
    (hp : A.owner h.target = .p1) :
    (σ.toStrategy v₀).choose h hp = σ.choose h.target hp h.length (σ.evalMem h) := by
  change σ.choose h.target hp (σ.toMemoryStructure.eval h).1 (σ.toMemoryStructure.eval h).2 = _
  rw [σ.eval_fst h]
  rfl

/-- Uniform winning condition for a step-counter + `F` strategy. -/
def IsUniformlyWinning (σ : StepCounterMemStrategy A F) (O : Set (ωSequence C)) : Prop :=
  ∀ v ∈ A.WinningRegion O, (σ.toStrategy v).IsWinning O

theorem isUniformlyWinning_iff (σ : StepCounterMemStrategy A F) (O : Set (ωSequence C)) :
    σ.IsUniformlyWinning O ↔ ∀ v ∈ A.WinningRegion O, (σ.toStrategy v).IsWinning O := by rfl

end StepCounterMemStrategy

/-- A step-counter + 1-bit strategy (`F = Bool`, where `false = 0` and `true = 1`). -/
abbrev StepCounterBitStrategy {V E C : Type*} (A : Arena V E C) :=
  StepCounterMemStrategy A Bool

/-- Product arena `A ⊗ M` of an arena `A` and a memory structure `M`. -/
def Arena.prod {V E C M : Type*} (A : Arena V E C) (mem : MemoryStructure A M) :
    Arena (V × M) (E × M) C where
  owner vm := A.owner vm.1
  fromVertex em := (A.fromVertex em.1, em.2)
  toVertex em := (A.toVertex em.1, mem.update em.2 em.1)
  col em := A.col em.1
  nonblocking vm :=
    let ⟨e, he⟩ := A.nonblocking vm.1
    ⟨(e, vm.2), Prod.ext he rfl⟩

@[simp]
theorem Arena.prod_owner {V E C M : Type*} (A : Arena V E C) (mem : MemoryStructure A M)
    (vm : V × M) : (A.prod mem).owner vm = A.owner vm.1 := by rfl

@[simp]
theorem Arena.prod_fromVertex {V E C M : Type*} (A : Arena V E C) (mem : MemoryStructure A M)
    (em : E × M) : (A.prod mem).fromVertex em = (A.fromVertex em.1, em.2) := by rfl

@[simp]
theorem Arena.prod_toVertex {V E C M : Type*} (A : Arena V E C) (mem : MemoryStructure A M)
    (em : E × M) : (A.prod mem).toVertex em = (A.toVertex em.1, mem.update em.2 em.1) := by rfl

@[simp]
theorem Arena.prod_col {V E C M : Type*} (A : Arena V E C) (mem : MemoryStructure A M)
    (em : E × M) : (A.prod mem).col em = A.col em.1 := by rfl

/-- The product arena `A ⊗ S` of `A` with the step-counter memory structure. -/
def Arena.prodStepCounter {V E C : Type*} (A : Arena V E C) : Arena (V × ℕ) (E × ℕ) C :=
  A.prod (stepCounterMemory A)

@[simp]
theorem Arena.prodStepCounter_owner {V E C : Type*} (A : Arena V E C) (vs : V × ℕ) :
    A.prodStepCounter.owner vs = A.owner vs.1 := by rfl

@[simp]
theorem Arena.prodStepCounter_fromVertex {V E C : Type*} (A : Arena V E C) (es : E × ℕ) :
    A.prodStepCounter.fromVertex es = (A.fromVertex es.1, es.2) := by rfl

@[simp]
theorem Arena.prodStepCounter_toVertex {V E C : Type*} (A : Arena V E C) (es : E × ℕ) :
    A.prodStepCounter.toVertex es = (A.toVertex es.1, es.2 + 1) := by rfl

@[simp]
theorem Arena.prodStepCounter_col {V E C : Type*} (A : Arena V E C) (es : E × ℕ) :
    A.prodStepCounter.col es = A.col es.1 := by rfl

theorem Arena.isFinitelyBranching_prod {V E C M : Type*} {A : Arena V E C}
    (hfb : A.IsFinitelyBranching) (mem : MemoryStructure A M) :
    (A.prod mem).IsFinitelyBranching := by
  intro ⟨v, m⟩
  have hsub : (A.prod mem).outEdges (v, m) ⊆ (fun e => (e, m)) '' A.outEdges v := by
    rintro ⟨e, m'⟩ hem
    simp only [outEdges, prod, Set.mem_ofPred_eq, Prod.mk.injEq] at hem
    exact ⟨e, hem.1, Prod.ext rfl hem.2.symm⟩
  exact ((hfb v).image _).subset hsub

/-! ### Objectives: Prefix-Independence, Openness, and Prefix Preorder -/

/-- An objective `O ⊆ C^ω` is prefix-independent if prepending any finite word preserves
membership. -/
def IsPrefixIndependent {C : Type*} (O : Set (ωSequence C)) : Prop :=
  ∀ (w : List C) (u : ωSequence C), w ++ω u ∈ O ↔ u ∈ O

theorem isPrefixIndependent_iff {C : Type*} (O : Set (ωSequence C)) :
    IsPrefixIndependent O ↔ ∀ (w : List C) (u : ωSequence C), w ++ω u ∈ O ↔ u ∈ O := by rfl

/-- The prefix preorder `w₁ ⪯_O w₂`: every infinite continuation winning after `w₁` also wins
after `w₂`. -/
def PrefixPreorder {C : Type*} (O : Set (ωSequence C)) (w₁ w₂ : List C) : Prop :=
  ∀ u : ωSequence C, w₁ ++ω u ∈ O → w₂ ++ω u ∈ O

theorem prefixPreorder_iff {C : Type*} (O : Set (ωSequence C)) (w₁ w₂ : List C) :
    PrefixPreorder O w₁ w₂ ↔ ∀ u : ωSequence C, w₁ ++ω u ∈ O → w₂ ++ω u ∈ O := by rfl

theorem prefixPreorder_refl {C : Type*} (O : Set (ωSequence C)) (w : List C) :
    PrefixPreorder O w w :=
  fun _ hu => hu

theorem prefixPreorder_trans {C : Type*} {O : Set (ωSequence C)} {w₁ w₂ w₃ : List C}
    (h₁₂ : PrefixPreorder O w₁ w₂) (h₂₃ : PrefixPreorder O w₂ w₃) :
    PrefixPreorder O w₁ w₃ :=
  fun u hu => h₂₃ u (h₁₂ u hu)

theorem prefixPreorder_append_right {C : Type*} {O : Set (ωSequence C)} {w₁ w₂ : List C}
    (h : PrefixPreorder O w₁ w₂) (v : List C) :
    PrefixPreorder O (w₁ ++ v) (w₂ ++ v) := by
  intro u hu
  rw [ωSequence.append_append_ωSequence] at hu ⊢
  exact h (v ++ω u) hu

/-- A finite word `w` already satisfies objective `O` if every infinite continuation of `w` is
in `O` (`w C^ω ⊆ O`). -/
def AlreadySatisfies {C : Type*} (O : Set (ωSequence C)) (w : List C) : Prop :=
  ∀ u : ωSequence C, w ++ω u ∈ O

theorem alreadySatisfies_iff {C : Type*} (O : Set (ωSequence C)) (w : List C) :
    AlreadySatisfies O w ↔ ∀ u : ωSequence C, w ++ω u ∈ O := by rfl

theorem alreadySatisfies_append {C : Type*} {O : Set (ωSequence C)} {w : List C}
    (hw : AlreadySatisfies O w) (v : List C) : AlreadySatisfies O (w ++ v) := by
  intro u
  rw [ωSequence.append_append_ωSequence]
  exact hw (v ++ω u)

theorem alreadySatisfies_of_prefixPreorder {C : Type*} {O : Set (ωSequence C)} {w₁ w₂ : List C}
    (h₁ : AlreadySatisfies O w₁) (hle : PrefixPreorder O w₁ w₂) : AlreadySatisfies O w₂ :=
  fun u => hle u (h₁ u)

/-- An objective `O` is step-monotonic if `⪯_O` is total on finite words of the same length. -/
def IsStepMonotonic {C : Type*} (O : Set (ωSequence C)) : Prop :=
  ∀ w₁ w₂ : List C, w₁.length = w₂.length → PrefixPreorder O w₁ w₂ ∨ PrefixPreorder O w₂ w₁

theorem isStepMonotonic_iff {C : Type*} (O : Set (ωSequence C)) :
    IsStepMonotonic O ↔
      ∀ w₁ w₂ : List C, w₁.length = w₂.length →
        PrefixPreorder O w₁ w₂ ∨ PrefixPreorder O w₂ w₁ := by rfl

/-- An objective `O` is length-independently monotonic if `⪯_O` is total on all finite words. -/
def IsLengthIndepMonotonic {C : Type*} (O : Set (ωSequence C)) : Prop :=
  ∀ w₁ w₂ : List C, PrefixPreorder O w₁ w₂ ∨ PrefixPreorder O w₂ w₁

theorem isLengthIndepMonotonic_iff {C : Type*} (O : Set (ωSequence C)) :
    IsLengthIndepMonotonic O ↔
      ∀ w₁ w₂ : List C, PrefixPreorder O w₁ w₂ ∨ PrefixPreorder O w₂ w₁ := by rfl

theorem IsLengthIndepMonotonic.isStepMonotonic {C : Type*} {O : Set (ωSequence C)}
    (h : IsLengthIndepMonotonic O) : IsStepMonotonic O :=
  fun w₁ w₂ _ => h w₁ w₂

/-! ### Quantitative Payoffs and Objectives -/

/-- Total payoff of a finite word of rational weights (`TP(w)`). -/
def tpWord (w : List ℚ) : ℚ :=
  w.sum

theorem tpWord_eq_sum (w : List ℚ) : tpWord w = w.sum := by rfl

@[simp]
theorem tpWord_nil : tpWord [] = 0 := by rfl

@[simp]
theorem tpWord_cons (c : ℚ) (w : List ℚ) : tpWord (c :: w) = c + tpWord w := by rfl

@[simp]
theorem tpWord_append (w₁ w₂ : List ℚ) : tpWord (w₁ ++ w₂) = tpWord w₁ + tpWord w₂ :=
  List.sum_append

/-- Mean payoff of a non-empty finite word of rational weights (`MP(w)`). -/
def mpWord (w : List ℚ) : ℚ :=
  w.sum / (w.length : ℚ)

theorem mpWord_eq_div (w : List ℚ) : mpWord w = tpWord w / (w.length : ℚ) := by rfl

/-- Total payoff of the length-`j` prefix of an infinite word `w`. -/
def tpPrefix (w : ωSequence ℚ) (j : ℕ) : ℚ :=
  tpWord (w.take j)

theorem tpPrefix_eq_tpWord_take (w : ωSequence ℚ) (j : ℕ) :
    tpPrefix w j = tpWord (w.take j) := by rfl

/-- Mean payoff of the length-`j` prefix of an infinite word `w` (used for `j ≥ 1`). -/
def mpPrefix (w : ωSequence ℚ) (j : ℕ) : ℚ :=
  mpWord (w.take j)

theorem mpPrefix_eq_mpWord_take (w : ωSequence ℚ) (j : ℕ) :
    mpPrefix w j = mpWord (w.take j) := by rfl

/-- `limsup` total payoff of an infinite rational word in `EReal`. -/
noncomputable def limsupTP (w : ωSequence ℚ) : EReal :=
  limsup (fun j : ℕ => ((tpPrefix w (j + 1) : ℝ) : EReal)) atTop

theorem limsupTP_eq (w : ωSequence ℚ) :
    limsupTP w = limsup (fun j : ℕ => ((tpPrefix w (j + 1) : ℝ) : EReal)) atTop := by rfl

/-- `liminf` total payoff of an infinite rational word in `EReal`. -/
noncomputable def liminfTP (w : ωSequence ℚ) : EReal :=
  liminf (fun j : ℕ => ((tpPrefix w (j + 1) : ℝ) : EReal)) atTop

theorem liminfTP_eq (w : ωSequence ℚ) :
    liminfTP w = liminf (fun j : ℕ => ((tpPrefix w (j + 1) : ℝ) : EReal)) atTop := by rfl

/-- `limsup` mean payoff of an infinite rational word in `EReal`. -/
noncomputable def limsupMP (w : ωSequence ℚ) : EReal :=
  limsup (fun j : ℕ => ((mpPrefix w (j + 1) : ℝ) : EReal)) atTop

theorem limsupMP_eq (w : ωSequence ℚ) :
    limsupMP w = limsup (fun j : ℕ => ((mpPrefix w (j + 1) : ℝ) : EReal)) atTop := by rfl

/-- `liminf` mean payoff of an infinite rational word in `EReal`. -/
noncomputable def liminfMP (w : ωSequence ℚ) : EReal :=
  liminf (fun j : ℕ => ((mpPrefix w (j + 1) : ℝ) : EReal)) atTop

theorem liminfMP_eq (w : ωSequence ℚ) :
    liminfMP w = liminf (fun j : ℕ => ((mpPrefix w (j + 1) : ℝ) : EReal)) atTop := by rfl

/-- Objective `MPsupge`: `limsup MP ≥ 0`. -/
def objMPsupGe : Set (ωSequence ℚ) := { w | 0 ≤ limsupMP w }

theorem mem_objMPsupGe (w : ωSequence ℚ) : w ∈ objMPsupGe ↔ 0 ≤ limsupMP w := by rfl

/-- Objective `MPsupg`: `limsup MP > 0`. -/
def objMPsupGt : Set (ωSequence ℚ) := { w | 0 < limsupMP w }

theorem mem_objMPsupGt (w : ωSequence ℚ) : w ∈ objMPsupGt ↔ 0 < limsupMP w := by rfl

/-- Objective `MPinfge`: `liminf MP ≥ 0`. -/
def objMPinfGe : Set (ωSequence ℚ) := { w | 0 ≤ liminfMP w }

theorem mem_objMPinfGe (w : ωSequence ℚ) : w ∈ objMPinfGe ↔ 0 ≤ liminfMP w := by rfl

/-- Objective `MPinfg`: `liminf MP > 0`. -/
def objMPinfGt : Set (ωSequence ℚ) := { w | 0 < liminfMP w }

theorem mem_objMPinfGt (w : ωSequence ℚ) : w ∈ objMPinfGt ↔ 0 < liminfMP w := by rfl

/-- Objective `TPsupge`: `limsup TP ≥ 0`. -/
def objTPsupGe : Set (ωSequence ℚ) := { w | 0 ≤ limsupTP w }

theorem mem_objTPsupGe (w : ωSequence ℚ) : w ∈ objTPsupGe ↔ 0 ≤ limsupTP w := by rfl

/-- Objective `TPsupge` shifted by an initial rational weight `r`: `r + limsup TP ≥ 0`. -/
def objTPsupGeShift (r : ℚ) : Set (ωSequence ℚ) :=
  { w | 0 ≤ ((r : ℝ) : EReal) + limsupTP w }

theorem mem_objTPsupGeShift (r : ℚ) (w : ωSequence ℚ) :
    w ∈ objTPsupGeShift r ↔ 0 ≤ ((r : ℝ) : EReal) + limsupTP w := by rfl

/-- Objective `TPsupg`: `limsup TP > 0`. -/
def objTPsupGt : Set (ωSequence ℚ) := { w | 0 < limsupTP w }

theorem mem_objTPsupGt (w : ωSequence ℚ) : w ∈ objTPsupGt ↔ 0 < limsupTP w := by rfl

/-- Objective `TPinfge`: `liminf TP ≥ 0`. -/
def objTPinfGe : Set (ωSequence ℚ) := { w | 0 ≤ liminfTP w }

theorem mem_objTPinfGe (w : ωSequence ℚ) : w ∈ objTPinfGe ↔ 0 ≤ liminfTP w := by rfl

/-- Objective `TPinfg`: `liminf TP > 0`. -/
def objTPinfGt : Set (ωSequence ℚ) := { w | 0 < liminfTP w }

theorem mem_objTPinfGt (w : ωSequence ℚ) : w ∈ objTPinfGt ↔ 0 < liminfTP w := by rfl

/-- Objective `TPsupinf`: `limsup TP = +∞`. -/
def objTPsupInf : Set (ωSequence ℚ) := { w | limsupTP w = ⊤ }

theorem mem_objTPsupInf (w : ωSequence ℚ) : w ∈ objTPsupInf ↔ limsupTP w = ⊤ := by rfl

/-- Objective `TPinfinf`: `liminf TP = +∞`. -/
def objTPinfInf : Set (ωSequence ℚ) := { w | liminfTP w = ⊤ }

theorem mem_objTPinfInf (w : ωSequence ℚ) : w ∈ objTPinfInf ↔ liminfTP w = ⊤ := by rfl

/-- Objective `TPsupminusinf`: `limsup TP > -∞`. -/
def objTPsupGtNegInf : Set (ωSequence ℚ) := { w | (⊥ : EReal) < limsupTP w }

theorem mem_objTPsupGtNegInf (w : ωSequence ℚ) :
    w ∈ objTPsupGtNegInf ↔ (⊥ : EReal) < limsupTP w := by rfl

/-- Objective `TPinfminusinf`: `liminf TP > -∞`. -/
def objTPinfGtNegInf : Set (ωSequence ℚ) := { w | (⊥ : EReal) < liminfTP w }

theorem mem_objTPinfGtNegInf (w : ωSequence ℚ) :
    w ∈ objTPinfGtNegInf ↔ (⊥ : EReal) < liminfTP w := by rfl

/-- Extended winning region `W' ⊆ V × ℚ` for `TPsupge`: pairs `(v, r)` from which Player 1 wins
`TPsupge` starting with initial accumulated total payoff `r`. -/
def Arena.WinningRegionTP {V E : Type*} (A : Arena V E ℚ) : Set (V × ℚ) :=
  { vr | ∃ σ : Strategy A vr.1, σ.IsWinning (objTPsupGeShift vr.2) }

theorem Arena.mem_winningRegionTP_iff {V E : Type*} (A : Arena V E ℚ) (vr : V × ℚ) :
    vr ∈ A.WinningRegionTP ↔ ∃ σ : Strategy A vr.1, σ.IsWinning (objTPsupGeShift vr.2) := by rfl

/-- A strategy `σ` from `v₀` never leaves `W'` with initial weight `r` if every consistent history
`h` satisfies `(to(h), r + TP(h)) ∈ W'`. -/
def Strategy.NeverLeavesTP {V E : Type*} {A : Arena V E ℚ} {v₀ : V}
    (σ : Strategy A v₀) (r : ℚ) : Prop :=
  ∀ h : History A v₀, σ.HistoryConsistent h → (h.target, r + tpWord h.cols) ∈ A.WinningRegionTP

theorem Strategy.neverLeavesTP_iff {V E : Type*} {A : Arena V E ℚ} {v₀ : V}
    (σ : Strategy A v₀) (r : ℚ) :
    σ.NeverLeavesTP r ↔
      ∀ h : History A v₀, σ.HistoryConsistent h →
        (h.target, r + tpWord h.cols) ∈ A.WinningRegionTP := by rfl

/-- All-colours-infinitely-often objective (Example 5.3 / `example:nonQuantObj`). -/
def objAllColoursInfOften (C : Type*) : Set (ωSequence C) :=
  { w | ∀ c : C, ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ w j = c }

theorem mem_objAllColoursInfOften_iff {C : Type*} (w : ωSequence C) :
    w ∈ objAllColoursInfOften C ↔ ∀ c : C, ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ w j = c := by rfl

/-- Open sub-objective `O_m` for `TPsupge` (`main.tex` eq. (1)):
`O_m = ⋃_{j ≥ m} { w | TP(w_{\le j}) ≥ -1/m }` for `m ≥ 1`. -/
def objTPsupGeOpen (m : ℕ) : Set (ωSequence ℚ) :=
  { w | ∃ j : ℕ, m ≤ j ∧ (-(1 : ℚ) / (m : ℚ)) ≤ tpPrefix w j }

theorem mem_objTPsupGeOpen_iff (m : ℕ) (w : ωSequence ℚ) :
    w ∈ objTPsupGeOpen m ↔ ∃ j : ℕ, m ≤ j ∧ (-(1 : ℚ) / (m : ℚ)) ≤ tpPrefix w j := by rfl

/-- Open sub-objective `O_{m, i}` for `MPsupge` (`main.tex` Appendix D):
`O_{m, i} = ⋃_{j ≥ i} { w | MP(w_{\le j}) ≥ -1/m }` for `m, i ≥ 1`. -/
def objMPsupGeOpen (m i : ℕ) : Set (ωSequence ℚ) :=
  { w | ∃ j : ℕ, i ≤ j ∧ (-(1 : ℚ) / (m : ℚ)) ≤ mpPrefix w j }

theorem mem_objMPsupGeOpen_iff (m i : ℕ) (w : ωSequence ℚ) :
    w ∈ objMPsupGeOpen m i ↔ ∃ j : ℕ, i ≤ j ∧ (-(1 : ℚ) / (m : ℚ)) ≤ mpPrefix w j := by rfl

/-- Open sub-objective `O_{m, i}` for `TPsupinf` (`main.tex` Appendix D):
`O_{m, i} = ⋃_{j ≥ i} { w | TP(w_{\le j}) ≥ m }` for `m, i ≥ 1`. -/
def objTPsupInfOpen (m i : ℕ) : Set (ωSequence ℚ) :=
  { w | ∃ j : ℕ, i ≤ j ∧ (m : ℚ) ≤ tpPrefix w j }

theorem mem_objTPsupInfOpen_iff (m i : ℕ) (w : ωSequence ℚ) :
    w ∈ objTPsupInfOpen m i ↔ ∃ j : ℕ, i ≤ j ∧ (m : ℚ) ≤ tpPrefix w j := by rfl

end Papers.arxiv_2406_17482
