module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Giannetti, "Games on Graphs: A
   Time-Efficient Algorithm for Solving Finite Reachability and Safety Games", arXiv:2406.05245,
   https://arxiv.org/abs/2406.05245. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Computability.Languages.SafetyLiveness
public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import Mathlib.Combinatorics.Digraph.Basic
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.List.Chain

/-!
# Deterministic Turn-Based Games on Graphs: Core Definitions

This module formalizes the foundational definitions from Section 1.1 and Section 1.2 of
Christian Giannetti, *"Games on Graphs: A Time-Efficient Algorithm for Solving Finite
Reachability and Safety Games"* (`arXiv:2406.05245`, `main.tex:116-215`):

- Deterministic turn-based game graphs `G = (V, E, V₀, V₁)` built on Mathlib's `Digraph V`.
- Successors `E⁺(v)`, predecessors `E⁻(v)`, the transpose graph `Gᵀ`, and player-role swapping.
- Infinite plays as `Cslib.ωSequence V`, finite initial plays, history-dependent strategies
  `σ : V* V_p → V`, positional (memoryless) strategies, and the unique outcome `σ ^ τ`.
- Winning conditions as `Cslib.ωLanguage V`, reachability and safety winning conditions,
  infinitary occurrence sets via `Cslib.ωSequence.infOcc`, and finite-horizon safety
  (`Cslib.ωLanguage.IsSafety`, `main.tex:139`).
- Winning strategies, uniform memoryless winning strategies, winning regions `(W₀, W₁)`,
  and determinacy.
-/

public section

namespace Papers.arxiv_2406_05245

open Cslib Cslib.ωSequence Cslib.ωLanguage

/-- The two players in a deterministic turn-based two-player game (`main.tex:118`). -/
inductive Player : Type
  /-- Player 0. -/
  | player0
  /-- Player 1. -/
  | player1
  deriving DecidableEq, Repr

namespace Player

/-- The opposing player. -/
@[expose]
public def other : Player → Player
  | .player0 => .player1
  | .player1 => .player0

/-- Switching players twice returns the original player. -/
@[simp]
theorem other_other (p : Player) : p.other.other = p := by
  cases p <;> rfl

/-- Player 0's opponent is Player 1. -/
@[simp]
theorem other_player0 : Player.player0.other = .player1 := rfl

/-- Player 1's opponent is Player 0. -/
@[simp]
theorem other_player1 : Player.player1.other = .player0 := rfl

/-- A player is distinct from its opponent. -/
@[simp]
theorem other_ne (p : Player) : p.other ≠ p := by
  cases p <;> decide

/-- `p ≠ p.other`. -/
@[simp]
theorem ne_other (p : Player) : p ≠ p.other := by
  cases p <;> decide

/-- Any player not equal to `p` is `p.other`. -/
theorem eq_other_of_ne {p q : Player} (h : q ≠ p) : q = p.other := by
  cases p <;> cases q <;> first | rfl | exact absurd rfl h

/-- Every player is either `p` or `p.other`. -/
theorem eq_or_eq_other (p q : Player) : q = p ∨ q = p.other := by
  cases p <;> cases q <;> simp

end Player

/-- A deterministic turn-based game graph `G = (V, E, V₀, V₁)` (`main.tex:118`), represented by
a directed graph `Digraph V` together with an ownership map `owner : V → Player` partitioning
`V` into `V₀` and `V₁`. -/
@[ext]
public structure GameGraph (V : Type*) where
  /-- The underlying directed graph `(V, E)`. -/
  graph : Digraph V
  /-- The turn partition assigning each vertex to Player 0 or Player 1. -/
  owner : V → Player

namespace GameGraph

variable {V : Type*}

/-- The set `V_p` of vertices controlled by player `p` (`main.tex:118`). -/
@[expose]
public def verticesOf (G : GameGraph V) (p : Player) : Set V :=
  { v | G.owner v = p }

/-- Membership in `G.verticesOf p`. -/
@[simp]
theorem mem_verticesOf {G : GameGraph V} {p : Player} {v : V} :
    v ∈ G.verticesOf p ↔ G.owner v = p := Iff.rfl

/-- The turn partition `(V₀, V₁)` is disjoint (`main.tex:118`). -/
theorem disjoint_verticesOf (G : GameGraph V) (p : Player) :
    Disjoint (G.verticesOf p) (G.verticesOf p.other) := by
  rw [Set.disjoint_left]
  intro v h1 h2
  exact Player.other_ne p (h2.symm.trans h1)

/-- The turn partition `(V₀, V₁)` covers all vertices `V` (`main.tex:118`). -/
theorem verticesOf_union_other (G : GameGraph V) (p : Player) :
    G.verticesOf p ∪ G.verticesOf p.other = Set.univ := by
  ext v
  simp only [Set.mem_union, mem_verticesOf, Set.mem_univ, iff_true]
  exact Player.eq_or_eq_other p (G.owner v)

/-- The complement of `V_p` is `V_{p.other}`. -/
theorem compl_verticesOf (G : GameGraph V) (p : Player) :
    (G.verticesOf p)ᶜ = G.verticesOf p.other := by
  ext v
  simp only [Set.mem_compl_iff, mem_verticesOf]
  constructor
  · exact Player.eq_other_of_ne
  · intro h heq
    exact Player.other_ne p (h.symm.trans heq)

/-- The set `E⁺(v) = {s | (v, s) ∈ E}` of successors of `v` (`main.tex:118`). -/
@[expose]
public def succ (G : GameGraph V) (v : V) : Set V :=
  { s | G.graph.Adj v s }

/-- Membership in `G.succ v`. -/
@[simp]
theorem mem_succ {G : GameGraph V} {v s : V} : s ∈ G.succ v ↔ G.graph.Adj v s := Iff.rfl

/-- The set `E⁻(v) = {p | (p, v) ∈ E}` of predecessors of `v` (`main.tex:118`). -/
@[expose]
public def pred (G : GameGraph V) (v : V) : Set V :=
  { p | G.graph.Adj p v }

/-- Membership in `G.pred v`. -/
@[simp]
theorem mem_pred {G : GameGraph V} {v p : V} : p ∈ G.pred v ↔ G.graph.Adj p v := Iff.rfl

/-- The transpose game graph `Gᵀ = (V, Eᵀ, V₀, V₁)` obtained by reversing all edges
(`main.tex:225`, `main.tex:282`). -/
@[expose]
public def transpose (G : GameGraph V) : GameGraph V where
  graph := ⟨fun u v ↦ G.graph.Adj v u⟩
  owner := G.owner

/-- Adjacency in the transpose graph reverses edge direction. -/
@[simp]
theorem transpose_adj (G : GameGraph V) (u v : V) :
    G.transpose.graph.Adj u v ↔ G.graph.Adj v u := Iff.rfl

/-- Transposing preserves vertex ownership. -/
@[simp]
theorem transpose_owner (G : GameGraph V) (v : V) :
    G.transpose.owner v = G.owner v := rfl

/-- Successors in `Gᵀ` equal predecessors in `G`. -/
@[simp]
theorem transpose_succ (G : GameGraph V) (v : V) :
    G.transpose.succ v = G.pred v := rfl

/-- Predecessors in `Gᵀ` equal successors in `G`. -/
@[simp]
theorem transpose_pred (G : GameGraph V) (v : V) :
    G.transpose.pred v = G.succ v := rfl

/-- Transposing twice recovers the original game graph. -/
@[simp]
theorem transpose_transpose (G : GameGraph V) : G.transpose.transpose = G := by
  ext <;> rfl

/-- Swapping the roles of Player 0 and Player 1 in `G` (`main.tex:209`). -/
@[expose]
public def swapPlayers (G : GameGraph V) : GameGraph V where
  graph := G.graph
  owner := fun v ↦ (G.owner v).other

/-- Swapping player roles preserves the underlying directed graph. -/
@[simp]
theorem swapPlayers_graph (G : GameGraph V) : G.swapPlayers.graph = G.graph := rfl

/-- Swapping player roles flips every vertex's owner. -/
@[simp]
theorem swapPlayers_owner (G : GameGraph V) (v : V) :
    G.swapPlayers.owner v = (G.owner v).other := rfl

/-- Swapping player roles preserves successors. -/
@[simp]
theorem swapPlayers_succ (G : GameGraph V) (v : V) : G.swapPlayers.succ v = G.succ v := rfl

/-- Swapping player roles preserves predecessors. -/
@[simp]
theorem swapPlayers_pred (G : GameGraph V) (v : V) : G.swapPlayers.pred v = G.pred v := rfl

/-- Swapping player roles twice recovers `G`. -/
@[simp]
theorem swapPlayers_swapPlayers (G : GameGraph V) : G.swapPlayers.swapPlayers = G := by
  ext u v
  · rfl
  · simp [swapPlayers]

/-- `G.NoDeadEnds` states that every vertex has at least one outgoing edge (`E⁺(v) ≠ ∅`),
the standard standing condition ensuring infinite plays and total strategies exist
(`main.tex:121-123`). -/
@[expose]
public def NoDeadEnds (G : GameGraph V) : Prop :=
  ∀ v : V, (G.succ v).Nonempty

/-- Swapping players preserves `NoDeadEnds`. -/
theorem noDeadEnds_swapPlayers {G : GameGraph V} :
    G.swapPlayers.NoDeadEnds ↔ G.NoDeadEnds := Iff.rfl

/-- An infinite play on `G` is an ω-sequence `π ∈ V^ω` tracing edges of `G` (`main.tex:121`). -/
@[expose]
public def IsPlay (G : GameGraph V) (π : ωSequence V) : Prop :=
  ∀ n : ℕ, G.graph.Adj (π n) (π (n + 1))

/-- An infinite play starting at `v₀` (`main.tex:121`). -/
@[expose]
public def IsPlayFrom (G : GameGraph V) (v₀ : V) (π : ωSequence V) : Prop :=
  π 0 = v₀ ∧ G.IsPlay π

/-- Swapping players preserves infinite plays. -/
@[simp]
theorem isPlay_swapPlayers (G : GameGraph V) (π : ωSequence V) :
    G.swapPlayers.IsPlay π ↔ G.IsPlay π := Iff.rfl

/-- Swapping players preserves infinite plays from `v₀`. -/
@[simp]
theorem isPlayFrom_swapPlayers (G : GameGraph V) (v₀ : V) (π : ωSequence V) :
    G.swapPlayers.IsPlayFrom v₀ π ↔ G.IsPlayFrom v₀ π := Iff.rfl

/-- An initial play (finite prefix of a play) is a nonempty finite path in `G` (`main.tex:121`). -/
@[expose]
public def IsInitialPlay (G : GameGraph V) (h : List V) : Prop :=
  h ≠ [] ∧ h.IsChain G.graph.Adj

/-- Any single vertex forms a valid initial play. -/
theorem isInitialPlay_singleton (G : GameGraph V) (v : V) : G.IsInitialPlay [v] :=
  ⟨List.cons_ne_nil _ _, List.isChain_singleton v⟩

/-- Extending an initial play along an outgoing edge yields an initial play. -/
theorem isInitialPlay_append_singleton {G : GameGraph V} {h : List V} {u v : V}
    (hh : G.IsInitialPlay (h ++ [u])) (huv : G.graph.Adj u v) :
    G.IsInitialPlay ((h ++ [u]) ++ [v]) := by
  refine ⟨by simp, ?_⟩
  rw [List.isChain_append]
  refine ⟨hh.2, List.isChain_singleton v, ?_⟩
  intro x hx y hy
  simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u []), List.getLast?_singleton,
    Option.mem_def, Option.some.injEq] at hx
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  subst hx; subst hy
  exact huv

/-- Every nonempty prefix `π.take (n + 1)` of a play `π` is an initial play. -/
theorem isInitialPlay_take_succ {G : GameGraph V} {π : ωSequence V}
    (hπ : G.IsPlay π) (n : ℕ) : G.IsInitialPlay (π.take n ++ [π n]) := by
  induction n with
  | zero =>
    simpa [ωSequence.take_zero] using G.isInitialPlay_singleton (π 0)
  | succ k ih =>
    rw [ωSequence.take_succ']
    exact G.isInitialPlay_append_singleton ih (hπ k)

/-- A history-dependent strategy `σ : V* V_p → V` for player `p` (`main.tex:123`), mapping every
initial play `hist ++ [v]` ending at `v ∈ V_p` to a successor `s ∈ E⁺(v)`. -/
@[ext]
public structure Strategy (G : GameGraph V) (p : Player) where
  /-- Move chosen by player `p` after history `hist` ending at position `v ∈ V_p`. -/
  move : List V → (v : V) → G.owner v = p → V
  /-- Every move chosen after a valid initial play `hist ++ [v]` is an edge from `v`. -/
  move_adj : ∀ (hist : List V) (v : V) (hv : G.owner v = p),
    G.IsInitialPlay (hist ++ [v]) → G.graph.Adj v (move hist v hv)

/-- A play `π` follows strategy `σ` for player `p` if `π (n + 1) = σ(π 0, ..., π n)` whenever
`π n ∈ V_p` (`main.tex:123`). -/
@[expose]
public def Strategy.Follows {G : GameGraph V} {p : Player}
    (σ : G.Strategy p) (π : ωSequence V) : Prop :=
  ∀ (n : ℕ) (hv : G.owner (π n) = p), π (n + 1) = σ.move (π.take n) (π n) hv

/-- Transfer a strategy for player `p` on `G` to a strategy for `p.other` on `G.swapPlayers`. -/
@[expose]
public def Strategy.toSwap {G : GameGraph V} {p : Player}
    (σ : G.Strategy p) : G.swapPlayers.Strategy p.other where
  move hist v hv := σ.move hist v (by
    have h : (G.owner v).other = p.other := hv
    simpa [Player.other_other] using congrArg Player.other h)
  move_adj hist v hv hinit := σ.move_adj hist v _ hinit

/-- Following `σ.toSwap` on `G.swapPlayers` is equivalent to following `σ` on `G`. -/
theorem Strategy.follows_toSwap_iff {G : GameGraph V} {p : Player}
    (σ : G.Strategy p) (π : ωSequence V) :
    σ.toSwap.Follows π ↔ σ.Follows π := by
  constructor
  · intro h n hv
    exact h n (by simp [hv])
  · intro h n hv
    have hv' : G.owner (π n) = p := by
      have h' : (G.owner (π n)).other = p.other := hv
      simpa [Player.other_other] using congrArg Player.other h'
    exact h n hv'

/-- Construct the finite prefix of length `n + 1` of the unique outcome `σ ^ τ` starting at `v₀`,
together with its proof of being an initial play. -/
private def outcomePrefixAux {G : GameGraph V}
    (σ : G.Strategy .player0) (τ : G.Strategy .player1) (v₀ : V) :
    ℕ → { l : List V // l ≠ [] ∧ l.IsChain G.graph.Adj }
  | 0 => ⟨[v₀], G.isInitialPlay_singleton v₀⟩
  | n + 1 =>
    let prev := outcomePrefixAux σ τ v₀ n
    let v := prev.val.getLast prev.property.1
    let hist := prev.val.dropLast
    have hsplit : hist ++ [v] = prev.val := List.dropLast_append_getLast prev.property.1
    have hinit : G.IsInitialPlay (hist ++ [v]) := by rw [hsplit]; exact prev.property
    if hown : G.owner v = .player0 then
      let nxt := σ.move hist v hown
      have hadj : G.graph.Adj v nxt := σ.move_adj hist v hown hinit
      ⟨prev.val ++ [nxt], by
        rw [← hsplit]
        exact G.isInitialPlay_append_singleton hinit hadj⟩
    else
      have hown1 : G.owner v = .player1 := Player.eq_other_of_ne hown
      let nxt := τ.move hist v hown1
      have hadj : G.graph.Adj v nxt := τ.move_adj hist v hown1 hinit
      ⟨prev.val ++ [nxt], by
        rw [← hsplit]
        exact G.isInitialPlay_append_singleton hinit hadj⟩

private theorem outcomePrefixAux_succ_val {G : GameGraph V}
    (σ : G.Strategy .player0) (τ : G.Strategy .player1) (v₀ : V) (n : ℕ) :
    ∃ nxt, (outcomePrefixAux σ τ v₀ (n + 1)).val = (outcomePrefixAux σ τ v₀ n).val ++ [nxt] := by
  simp only [outcomePrefixAux]
  split <;> exact ⟨_, rfl⟩

/-- The unique outcome play `σ ^ τ` determined by strategies `σ` (Player 0) and `τ` (Player 1)
from starting position `v₀` (`main.tex:123`). -/
public def outcome {G : GameGraph V}
    (σ : G.Strategy .player0) (τ : G.Strategy .player1) (v₀ : V) : ωSequence V :=
  ⟨fun n ↦ (outcomePrefixAux σ τ v₀ n).val.getLast (outcomePrefixAux σ τ v₀ n).property.1⟩

private theorem outcomePrefixAux_take_eq {G : GameGraph V}
    (σ : G.Strategy .player0) (τ : G.Strategy .player1) (v₀ : V) (n : ℕ) :
    (outcome σ τ v₀).take n = (outcomePrefixAux σ τ v₀ n).val.dropLast := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [ωSequence.take_succ', ih]
    obtain ⟨nxt, hval⟩ := outcomePrefixAux_succ_val σ τ v₀ k
    rw [hval, List.dropLast_concat]
    exact List.dropLast_append_getLast (outcomePrefixAux σ τ v₀ k).property.1

/-- The outcome `σ ^ τ` starts at `v₀` (`main.tex:123`). -/
@[simp]
theorem outcome_zero {G : GameGraph V}
    (σ : G.Strategy .player0) (τ : G.Strategy .player1) (v₀ : V) :
    outcome σ τ v₀ 0 = v₀ := by
  rfl

/-- The outcome `σ ^ τ` is a valid play starting from `v₀` (`main.tex:123`). -/
theorem outcome_isPlayFrom {G : GameGraph V}
    (σ : G.Strategy .player0) (τ : G.Strategy .player1) (v₀ : V) :
    G.IsPlayFrom v₀ (outcome σ τ v₀) := by
  refine ⟨by rfl, fun n ↦ ?_⟩
  change G.graph.Adj
    ((outcomePrefixAux σ τ v₀ n).val.getLast (outcomePrefixAux σ τ v₀ n).property.1)
    ((outcomePrefixAux σ τ v₀ (n + 1)).val.getLast (outcomePrefixAux σ τ v₀ (n + 1)).property.1)
  have hchain := (outcomePrefixAux σ τ v₀ (n + 1)).property.2
  obtain ⟨nxt, hval⟩ := outcomePrefixAux_succ_val σ τ v₀ n
  have hlast : (outcomePrefixAux σ τ v₀ (n + 1)).val.getLast
      (outcomePrefixAux σ τ v₀ (n + 1)).property.1 = nxt := by
    simp [hval]
  rw [hlast]
  rw [hval, List.isChain_append] at hchain
  exact hchain.2.2 _ (List.getLast?_eq_some_getLast _) _ (List.head?_cons)

/-- The outcome `σ ^ τ` follows Player 0's strategy `σ` (`main.tex:123`). -/
theorem outcome_follows_player0 {G : GameGraph V}
    (σ : G.Strategy .player0) (τ : G.Strategy .player1) (v₀ : V) :
    σ.Follows (outcome σ τ v₀) := by
  intro n hv
  rw [outcomePrefixAux_take_eq]
  have hv' : G.owner ((outcomePrefixAux σ τ v₀ n).val.getLast
      (outcomePrefixAux σ τ v₀ n).property.1) = .player0 := hv
  have hval : (outcomePrefixAux σ τ v₀ (n + 1)).val =
      (outcomePrefixAux σ τ v₀ n).val ++
        [σ.move (outcomePrefixAux σ τ v₀ n).val.dropLast (outcome σ τ v₀ n) hv] := by
    simp only [outcomePrefixAux, hv', ↓reduceDIte]
    rfl
  change (outcomePrefixAux σ τ v₀ (n + 1)).val.getLast _ = _
  simp only [hval, List.getLast_append_singleton]

/-- The outcome `σ ^ τ` follows Player 1's strategy `τ` (`main.tex:123`). -/
theorem outcome_follows_player1 {G : GameGraph V}
    (σ : G.Strategy .player0) (τ : G.Strategy .player1) (v₀ : V) :
    τ.Follows (outcome σ τ v₀) := by
  intro n hv
  rw [outcomePrefixAux_take_eq]
  have hne : G.owner ((outcomePrefixAux σ τ v₀ n).val.getLast
      (outcomePrefixAux σ τ v₀ n).property.1) ≠ .player0 := by
    change G.owner (outcome σ τ v₀ n) ≠ .player0
    rw [hv]
    decide
  have hval : (outcomePrefixAux σ τ v₀ (n + 1)).val =
      (outcomePrefixAux σ τ v₀ n).val ++
        [τ.move (outcomePrefixAux σ τ v₀ n).val.dropLast (outcome σ τ v₀ n) hv] := by
    simp only [outcomePrefixAux, hne, ↓reduceDIte]
    rfl
  change (outcomePrefixAux σ τ v₀ (n + 1)).val.getLast _ = _
  simp only [hval, List.getLast_append_singleton]

/-- Uniqueness of the outcome `σ ^ τ`: any play from `v₀` following both `σ` and `τ` equals
`outcome σ τ v₀` (`main.tex:123`). -/
theorem outcome_unique {G : GameGraph V}
    {σ : G.Strategy .player0} {τ : G.Strategy .player1} {v₀ : V} {π : ωSequence V}
    (hπ : G.IsPlayFrom v₀ π) (hσ : σ.Follows π) (hτ : τ.Follows π) :
    π = outcome σ τ v₀ := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact hπ.1
    | succ m =>
      have htake : π.take m = (outcome σ τ v₀).take m := by
        apply List.ext_getElem
        · simp [ωSequence.length_take]
        · intro i hi1 hi2
          have hi : i < m := by simpa [ωSequence.length_take] using hi1
          simp only [ωSequence.take_get]
          exact ih i (Nat.lt_succ_of_lt hi)
      have hm : π m = outcome σ τ v₀ m := ih m (Nat.lt_succ_self m)
      cases hown : G.owner (π m) with
      | player0 =>
        have h1 := hσ m hown
        have h2 := outcome_follows_player0 σ τ v₀ m (hm ▸ hown)
        rw [h1, h2]
        congr 1
      | player1 =>
        have h1 := hτ m hown
        have h2 := outcome_follows_player1 σ τ v₀ m (hm ▸ hown)
        rw [h1, h2]
        congr 1

/-- A strategy `σ` for player `p` is memoryless (positional) if its move after any initial play
depends only on the current vertex (`main.tex:196`). -/
@[expose]
public def Strategy.IsMemoryless {G : GameGraph V} {p : Player} (σ : G.Strategy p) : Prop :=
  ∃ f : (v : V) → G.owner v = p → V,
    ∀ (hist : List V) (v : V) (hv : G.owner v = p),
      G.IsInitialPlay (hist ++ [v]) → σ.move hist v hv = f v hv

/-- A positional (memoryless) strategy `f : V_p → V` selecting a successor `f(v) ∈ E⁺(v)` for
every position `v ∈ V_p` (`main.tex:196-198`). -/
@[ext]
public structure MemorylessStrategy (G : GameGraph V) (p : Player) where
  /-- Move chosen at position `v ∈ V_p`. -/
  move : (v : V) → G.owner v = p → V
  /-- The chosen move is a valid edge in `G`. -/
  move_adj : ∀ (v : V) (hv : G.owner v = p), G.graph.Adj v (move v hv)

/-- The history-dependent strategy induced by a memoryless strategy `f` (`main.tex:198`). -/
@[expose]
public def MemorylessStrategy.toStrategy {G : GameGraph V} {p : Player}
    (f : G.MemorylessStrategy p) : G.Strategy p where
  move _ v hv := f.move v hv
  move_adj _ v hv _ := f.move_adj v hv

/-- The strategy induced by a `MemorylessStrategy` is memoryless. -/
theorem MemorylessStrategy.isMemoryless_toStrategy {G : GameGraph V} {p : Player}
    (f : G.MemorylessStrategy p) : f.toStrategy.IsMemoryless :=
  ⟨f.move, fun _ _ _ _ ↦ rfl⟩

/-- Transfer a memoryless strategy for player `p` on `G` to `p.other` on `G.swapPlayers`. -/
@[expose]
public def MemorylessStrategy.toSwap {G : GameGraph V} {p : Player}
    (f : G.MemorylessStrategy p) : G.swapPlayers.MemorylessStrategy p.other where
  move v hv := f.move v (by
    have h : (G.owner v).other = p.other := hv
    simpa [Player.other_other] using congrArg Player.other h)
  move_adj v hv := f.move_adj v _

/-- Swapping commutes with converting a memoryless strategy to a general strategy. -/
theorem MemorylessStrategy.toSwap_toStrategy {G : GameGraph V} {p : Player}
    (f : G.MemorylessStrategy p) : f.toSwap.toStrategy = f.toStrategy.toSwap := rfl

end GameGraph

/-- A deterministic turn-based game `(G, W)` consisting of a game graph and a winning condition
`W ⊆ V^ω` represented as a `Cslib.ωLanguage V` (`main.tex:125`). -/
@[ext]
public structure Game (V : Type*) where
  /-- The underlying game graph. -/
  arena : GameGraph V
  /-- The winning condition for Player 0 (an ω-language over `V`). -/
  winCond : ωLanguage V

/-- The reachability winning condition `Reach(F) = {π ∈ V^ω | ∃ n, π n ∈ F}` (`main.tex:129`). -/
@[expose]
public def reachabilityCondition {V : Type*} (F : Set V) : ωLanguage V :=
  ωLanguage.ofSet { π | ∃ n : ℕ, π n ∈ F }

/-- Membership in `reachabilityCondition F`. -/
@[simp]
theorem mem_reachabilityCondition {V : Type*} {F : Set V} {π : ωSequence V} :
    π ∈ reachabilityCondition F ↔ ∃ n : ℕ, π n ∈ F := Iff.rfl

/-- The safety winning condition `Safe(F) = {π ∈ V^ω | ∀ n, π n ∈ F}` (`main.tex:133`). -/
@[expose]
public def safetyCondition {V : Type*} (F : Set V) : ωLanguage V :=
  ωLanguage.ofSet { π | ∀ n : ℕ, π n ∈ F }

/-- Membership in `safetyCondition F`. -/
@[simp]
theorem mem_safetyCondition {V : Type*} {F : Set V} {π : ωSequence V} :
    π ∈ safetyCondition F ↔ ∀ n : ℕ, π n ∈ F := Iff.rfl

/-- The infinitary occurrence set `Inf(π) = {v | v = π n for infinitely many n}` (`main.tex:137`),
reusing `Cslib.ωSequence.infOcc` directly. -/
public abbrev infOcc {V : Type*} (π : ωSequence V) : Set V :=
  ωSequence.infOcc π

/-- Safety with respect to `F` is the complement of reachability with respect to `Fᶜ`. -/
theorem safetyCondition_eq_compl_reachability {V : Type*} (F : Set V) :
    safetyCondition F = (reachabilityCondition Fᶜ)ᶜ := by
  apply SetLike.ext
  intro π
  simp only [ωLanguage.mem_compl, mem_safetyCondition, mem_reachabilityCondition,
    Set.mem_compl_iff, not_exists, not_not]

/-- Reachability with respect to `F` is the complement of safety with respect to `Fᶜ`. -/
theorem reachabilityCondition_eq_compl_safety {V : Type*} (F : Set V) :
    reachabilityCondition F = (safetyCondition Fᶜ)ᶜ := by
  apply SetLike.ext
  intro π
  simp only [ωLanguage.mem_compl, mem_reachabilityCondition, mem_safetyCondition,
    Set.mem_compl_iff, not_forall, not_not]

/-- The safety winning condition `Safe(F)` is a topological safety property in the sense of
`Cslib.ωLanguage.IsSafety`: any violating play has a finite prefix all of whose extensions violate
safety (`main.tex:139`). -/
theorem isSafety_safetyCondition {V : Type*} (F : Set V) :
    (safetyCondition F).IsSafety := by
  rw [ωLanguage.isSafety_iff]
  intro π hπ
  simp only [mem_safetyCondition, not_forall] at hπ
  obtain ⟨k, hk⟩ := hπ
  refine ⟨k + 1, fun ys hys ↦ hk ?_⟩
  have hmem := hys k
  have heq : (π.take (k + 1) ++ω ys) k = π k := by
    have hlt : k < (π.take (k + 1)).length := by simp [ωSequence.length_take]
    rw [ωSequence.get_append_left k (π.take (k + 1)) ys hlt, ωSequence.take_get _ _ _ hlt]
  rwa [← heq]

/-- The complement of a reachability winning condition `Reach(F)` is a `Cslib.ωLanguage.IsSafety`
property: any play meeting reachability does so after finitely many moves (`main.tex:139`). -/
theorem isSafety_compl_reachabilityCondition {V : Type*} (F : Set V) :
    (reachabilityCondition F)ᶜ.IsSafety := by
  have heq : (reachabilityCondition F)ᶜ = safetyCondition Fᶜ := by
    rw [safetyCondition_eq_compl_reachability, compl_compl]
  rw [heq]
  exact isSafety_safetyCondition Fᶜ

/-- The reachability game `(G, Reach(F))` (`main.tex:145`). -/
@[expose]
public def reachabilityGame {V : Type*} (G : GameGraph V) (F : Set V) : Game V where
  arena := G
  winCond := reachabilityCondition F

/-- The arena of `reachabilityGame G F` is `G`. -/
@[simp]
theorem reachabilityGame_arena {V : Type*} (G : GameGraph V) (F : Set V) :
    (reachabilityGame G F).arena = G := rfl

/-- The winning condition of `reachabilityGame G F` is `reachabilityCondition F`. -/
@[simp]
theorem reachabilityGame_winCond {V : Type*} (G : GameGraph V) (F : Set V) :
    (reachabilityGame G F).winCond = reachabilityCondition F := rfl

/-- The safety game `(G, Safe(F))` (`main.tex:206`). -/
@[expose]
public def safetyGame {V : Type*} (G : GameGraph V) (F : Set V) : Game V where
  arena := G
  winCond := safetyCondition F

/-- The arena of `safetyGame G F` is `G`. -/
@[simp]
theorem safetyGame_arena {V : Type*} (G : GameGraph V) (F : Set V) :
    (safetyGame G F).arena = G := rfl

/-- The winning condition of `safetyGame G F` is `safetyCondition F`. -/
@[simp]
theorem safetyGame_winCond {V : Type*} (G : GameGraph V) (F : Set V) :
    (safetyGame G F).winCond = safetyCondition F := rfl

namespace Game

variable {V : Type*}

/-- Play `π` is winning for player `p` under winning condition `W` (`main.tex:125`):
Player 0 wins iff `π ∈ W`, and Player 1 wins iff `π ∉ W`. -/
@[expose]
public def PlayerWins (W : ωLanguage V) (p : Player) (π : ωSequence V) : Prop :=
  match p with
  | .player0 => π ∈ W
  | .player1 => π ∉ W

/-- Player 0 wins `π` iff `π ∈ W`. -/
@[simp]
theorem playerWins_player0 (W : ωLanguage V) (π : ωSequence V) :
    PlayerWins W .player0 π ↔ π ∈ W := Iff.rfl

/-- Player 1 wins `π` iff `π ∉ W`. -/
@[simp]
theorem playerWins_player1 (W : ωLanguage V) (π : ωSequence V) :
    PlayerWins W .player1 π ↔ π ∉ W := Iff.rfl

/-- A strategy `σ` for player `p` is winning from `v₀` in `Γ` if every play from `v₀` following
`σ` is winning for `p` (`main.tex:125`). -/
@[expose]
public def IsWinningStrategyFrom (Γ : Game V) {p : Player}
    (σ : Γ.arena.Strategy p) (v₀ : V) : Prop :=
  ∀ π : ωSequence V, Γ.arena.IsPlayFrom v₀ π → σ.Follows π → PlayerWins Γ.winCond p π

/-- Characterization of `Game.IsWinningStrategyFrom`. -/
theorem isWinningStrategyFrom_iff {Γ : Game V} {p : Player}
    {σ : Γ.arena.Strategy p} {v₀ : V} :
    Γ.IsWinningStrategyFrom σ v₀ ↔
      ∀ π : ωSequence V, Γ.arena.IsPlayFrom v₀ π → σ.Follows π → PlayerWins Γ.winCond p π :=
  Iff.rfl

/-- A memoryless strategy `f` is uniformly winning over `U ⊆ V` if its induced strategy is
winning from every starting position `v₀ ∈ U` (`main.tex:198`). -/
@[expose]
public def IsUniformlyWinning (Γ : Game V) {p : Player}
    (f : Γ.arena.MemorylessStrategy p) (U : Set V) : Prop :=
  ∀ v₀ ∈ U, Γ.IsWinningStrategyFrom f.toStrategy v₀

/-- The winning region `W_p` of player `p` in `Γ` (`main.tex:143`): the set of positions from
which player `p` has a winning strategy. -/
@[expose]
public def winningRegion (Γ : Game V) (p : Player) : Set V :=
  { v₀ | ∃ σ : Γ.arena.Strategy p, Γ.IsWinningStrategyFrom σ v₀ }

/-- Membership in `Γ.winningRegion p`. -/
theorem mem_winningRegion_iff {Γ : Game V} {p : Player} {v₀ : V} :
    v₀ ∈ Γ.winningRegion p ↔ ∃ σ : Γ.arena.Strategy p, Γ.IsWinningStrategyFrom σ v₀ := Iff.rfl

/-- The winning regions of Player 0 and Player 1 are always disjoint (`main.tex:143`). -/
theorem disjoint_winningRegions (Γ : Game V) :
    Disjoint (Γ.winningRegion .player0) (Γ.winningRegion .player1) := by
  rw [Set.disjoint_left]
  rintro v₀ ⟨σ, hσ⟩ ⟨τ, hτ⟩
  have hplay := GameGraph.outcome_isPlayFrom σ τ v₀
  have h0 := hσ _ hplay (GameGraph.outcome_follows_player0 σ τ v₀)
  have h1 := hτ _ hplay (GameGraph.outcome_follows_player1 σ τ v₀)
  exact h1 h0

/-- A game `Γ` is determined if the winning regions `W₀` and `W₁` cover all vertices `V`
(`main.tex:142-143`). -/
@[expose]
public def IsDetermined (Γ : Game V) : Prop :=
  Γ.winningRegion .player0 ∪ Γ.winningRegion .player1 = Set.univ

/-- Characterization of `Game.IsDetermined` via covering winning regions. -/
theorem isDetermined_iff_union_eq_univ {Γ : Game V} :
    Γ.IsDetermined ↔ Γ.winningRegion .player0 ∪ Γ.winningRegion .player1 = Set.univ := Iff.rfl

/-- In a determined game, every position lies in `W₀` or `W₁`. -/
theorem isDetermined_iff {Γ : Game V} :
    Γ.IsDetermined ↔ ∀ v₀ : V, v₀ ∈ Γ.winningRegion .player0 ∨ v₀ ∈ Γ.winningRegion .player1 := by
  simp [IsDetermined, Set.eq_univ_iff_forall]

end Game

end Papers.arxiv_2406_05245
