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

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2406_05245.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.FinRange

/-!
# Adjacency-List Graph Representation and Linear-Time Transpose Construction

This module formalizes the graph data-structure representation and transpose construction from
Section 1.3 (`main.tex:218-225`) and Section 4.1 (`main.tex:376`) of Christian Giannetti,
*"Games on Graphs: A Time-Efficient Algorithm for Solving Finite Reachability and Safety Games"*
(`arXiv:2406.05245`):

- `AdjListGameGraph n`: explicit adjacency-list representation of a finite game graph on `Fin n`
  with edge count `edgeCount = ∑ v, (outAdj v).length`.
- `GameSolution A`: output bundle containing winning regions `(win0, win1)` and positional
  strategies `(strat0, strat1)`.
- `buildTranspose`: constructs reverse adjacency lists `E⁻` and out-degree counters `|E⁺(v)|`
  inside `Cslib.Algorithms.Lean.TimeM ℕ` in exact time `n + |E|`.
-/

public section

namespace Papers.arxiv_2406_05245

open Cslib Cslib.Algorithms.Lean

/-- An explicit adjacency-list representation of a finite game graph on `Fin n`
(`main.tex:218-225`). -/
@[ext]
public structure AdjListGameGraph (n : ℕ) where
  /-- Outgoing adjacency list `E⁺(v)` for each vertex `v : Fin n`. -/
  outAdj : Fin n → List (Fin n)
  /-- Ownership assignment partitioning vertices into Player 0 and Player 1. -/
  owner : Fin n → Player
  /-- Outgoing adjacency lists have no duplicate targets. -/
  outAdj_nodup : ∀ v : Fin n, (outAdj v).Nodup

namespace AdjListGameGraph

variable {n : ℕ}

/-- The total number of directed edges `|E| = ∑ v, |E⁺(v)|`. -/
@[expose]
public def edgeCount (A : AdjListGameGraph n) : ℕ :=
  ∑ v : Fin n, (A.outAdj v).length

/-- The mathematical `GameGraph (Fin n)` represented by `A`. -/
@[expose]
public def toGameGraph (A : AdjListGameGraph n) : GameGraph (Fin n) where
  graph := ⟨fun u v ↦ v ∈ A.outAdj u⟩
  owner := A.owner

/-- Adjacency in `A.toGameGraph` is membership in `A.outAdj`. -/
@[simp]
theorem toGameGraph_adj (A : AdjListGameGraph n) (u v : Fin n) :
    A.toGameGraph.graph.Adj u v ↔ v ∈ A.outAdj u := Iff.rfl

/-- Ownership in `A.toGameGraph` equals `A.owner`. -/
@[simp]
theorem toGameGraph_owner (A : AdjListGameGraph n) (v : Fin n) :
    A.toGameGraph.owner v = A.owner v := rfl

/-- `A.NoDeadEnds` states that every vertex has a nonempty outgoing adjacency list. -/
@[expose]
public def NoDeadEnds (A : AdjListGameGraph n) : Prop :=
  ∀ v : Fin n, A.outAdj v ≠ []

/-- `A.NoDeadEnds` is equivalent to `A.toGameGraph.NoDeadEnds`. -/
theorem noDeadEnds_iff_toGameGraph (A : AdjListGameGraph n) :
    A.NoDeadEnds ↔ A.toGameGraph.NoDeadEnds := by
  constructor
  · intro h v
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil (A.outAdj v) (h v)
    exact ⟨w, hw⟩
  · intro h v hnil
    obtain ⟨w, hw⟩ := h v
    change w ∈ A.outAdj v at hw
    rw [hnil] at hw
    exact List.not_mem_nil hw

/-- Swapping player roles in an adjacency-list game graph (`main.tex:209`). -/
@[expose]
public def swapPlayers (A : AdjListGameGraph n) : AdjListGameGraph n where
  outAdj := A.outAdj
  owner := fun v ↦ (A.owner v).other
  outAdj_nodup := A.outAdj_nodup

/-- Swapping players flips ownership of every vertex. -/
@[simp]
theorem swapPlayers_owner (A : AdjListGameGraph n) (v : Fin n) :
    A.swapPlayers.owner v = (A.owner v).other := rfl

/-- Swapping players preserves edge count. -/
@[simp]
theorem swapPlayers_edgeCount (A : AdjListGameGraph n) :
    A.swapPlayers.edgeCount = A.edgeCount := rfl

/-- Swapping players commutes with `toGameGraph`. -/
@[simp]
theorem swapPlayers_toGameGraph (A : AdjListGameGraph n) :
    A.swapPlayers.toGameGraph = A.toGameGraph.swapPlayers := rfl

/-- Swapping players preserves `NoDeadEnds`. -/
theorem noDeadEnds_swapPlayers (A : AdjListGameGraph n) :
    A.swapPlayers.NoDeadEnds ↔ A.NoDeadEnds := Iff.rfl

end AdjListGameGraph

/-- The output of a game solver on `A`: winning regions `(win0, win1)` together with positional
strategies `(strat0, strat1)` for both players. -/
@[ext]
public structure GameSolution {n : ℕ} (A : AdjListGameGraph n) where
  /-- Computed winning region for Player 0. -/
  win0 : Finset (Fin n)
  /-- Computed winning region for Player 1. -/
  win1 : Finset (Fin n)
  /-- Computed memoryless strategy for Player 0. -/
  strat0 : A.toGameGraph.MemorylessStrategy .player0
  /-- Computed memoryless strategy for Player 1. -/
  strat1 : A.toGameGraph.MemorylessStrategy .player1

section BuildTranspose

variable {n : ℕ}

/-- Insert `u` into the predecessor list `inAdj w` for each outgoing neighbor `w ∈ ws`. -/
private def addPredEdges (u : Fin n) :
    List (Fin n) → (Fin n → List (Fin n)) → TimeM ℕ (Fin n → List (Fin n))
  | [], inAdj => pure inAdj
  | w :: ws, inAdj => do
    TimeM.tick 1
    addPredEdges u ws (Function.update inAdj w (u :: inAdj w))

private theorem addPredEdges_time (u : Fin n) (ws : List (Fin n))
    (inAdj : Fin n → List (Fin n)) :
    (addPredEdges u ws inAdj).time = ws.length := by
  induction ws generalizing inAdj with
  | nil => simp [addPredEdges]
  | cons w ws ih =>
    simp only [addPredEdges, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    rw [ih]
    omega

private theorem addPredEdges_mem (u : Fin n) (ws : List (Fin n))
    (inAdj : Fin n → List (Fin n)) (x v : Fin n) :
    v ∈ (addPredEdges u ws inAdj).ret x ↔ (v = u ∧ x ∈ ws) ∨ v ∈ inAdj x := by
  induction ws generalizing inAdj with
  | nil => simp [addPredEdges]
  | cons w ws ih =>
    simp only [addPredEdges, TimeM.ret_bind]
    rw [ih]
    by_cases hxw : x = w
    · subst hxw
      simp only [Function.update_self, List.mem_cons]
      tauto
    · simp only [Function.update_of_ne hxw, List.mem_cons, hxw, false_or]

private theorem addPredEdges_nodup (u : Fin n) (ws : List (Fin n))
    (inAdj : Fin n → List (Fin n)) (hws : ws.Nodup)
    (hfresh : ∀ x ∈ ws, u ∉ inAdj x) (hnodup : ∀ x, (inAdj x).Nodup) :
    ∀ x, ((addPredEdges u ws inAdj).ret x).Nodup := by
  induction ws generalizing inAdj with
  | nil =>
    simpa [addPredEdges] using hnodup
  | cons w ws ih =>
    simp only [addPredEdges, TimeM.ret_bind]
    rw [List.nodup_cons] at hws
    apply ih _ hws.2
    · intro x hx
      have hxw : x ≠ w := fun h ↦ hws.1 (h ▸ hx)
      rw [Function.update_of_ne hxw]
      exact hfresh x (List.mem_cons_of_mem w hx)
    · intro x
      by_cases hxw : x = w
      · subst hxw
        rw [Function.update_self, List.nodup_cons]
        exact ⟨hfresh x List.mem_cons_self, hnodup x⟩
      · rw [Function.update_of_ne hxw]
        exact hnodup x

private theorem sum_length_update_cons (inAdj : Fin n → List (Fin n)) (w u : Fin n) :
    (∑ x : Fin n, (Function.update inAdj w (u :: inAdj w) x).length) =
      (∑ x : Fin n, (inAdj x).length) + 1 := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun x ↦ (Function.update inAdj w (u :: inAdj w) x).length) (Finset.mem_univ w)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun x ↦ (inAdj x).length) (Finset.mem_univ w)
  have hrest :
      (∑ x ∈ Finset.univ.erase w, (Function.update inAdj w (u :: inAdj w) x).length) =
        ∑ x ∈ Finset.univ.erase w, (inAdj x).length := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [← h1, ← h2, hrest, Function.update_self, List.length_cons]
  omega

private theorem addPredEdges_sum_length (u : Fin n) (ws : List (Fin n))
    (inAdj : Fin n → List (Fin n)) :
    (∑ x : Fin n, ((addPredEdges u ws inAdj).ret x).length) =
      (∑ x : Fin n, (inAdj x).length) + ws.length := by
  induction ws generalizing inAdj with
  | nil => simp [addPredEdges]
  | cons w ws ih =>
    simp only [addPredEdges, TimeM.ret_bind, List.length_cons]
    rw [ih, sum_length_update_cons]
    omega

/-- Loop building reverse adjacency lists and out-degree counts over a list of vertices. -/
private def buildTransposeLoop (A : AdjListGameGraph n) :
    List (Fin n) → (Fin n → List (Fin n)) → (Fin n → ℕ) →
      TimeM ℕ ((Fin n → List (Fin n)) × (Fin n → ℕ))
  | [], inAdj, deg => pure (inAdj, deg)
  | u :: us, inAdj, deg => do
    TimeM.tick 1
    let inAdj' ← addPredEdges u (A.outAdj u) inAdj
    let deg' := Function.update deg u (A.outAdj u).length
    buildTransposeLoop A us inAdj' deg'

private theorem buildTransposeLoop_time (A : AdjListGameGraph n) (vs : List (Fin n))
    (inAdj : Fin n → List (Fin n)) (deg : Fin n → ℕ) :
    (buildTransposeLoop A vs inAdj deg).time =
      vs.length + (vs.map (fun u ↦ (A.outAdj u).length)).sum := by
  induction vs generalizing inAdj deg with
  | nil => simp [buildTransposeLoop]
  | cons u us ih =>
    simp only [buildTransposeLoop, TimeM.time_bind, TimeM.time_tick,
      addPredEdges_time, List.length_cons, List.map_cons, List.sum_cons]
    rw [ih]
    omega

private theorem buildTransposeLoop_mem (A : AdjListGameGraph n) (vs : List (Fin n))
    (inAdj : Fin n → List (Fin n)) (deg : Fin n → ℕ) (x v : Fin n) :
    v ∈ (buildTransposeLoop A vs inAdj deg).ret.1 x ↔
      (v ∈ vs ∧ x ∈ A.outAdj v) ∨ v ∈ inAdj x := by
  induction vs generalizing inAdj deg with
  | nil => simp [buildTransposeLoop]
  | cons u us ih =>
    simp only [buildTransposeLoop, TimeM.ret_bind]
    rw [ih, addPredEdges_mem]
    simp only [List.mem_cons]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩ | h3)
      · exact Or.inl ⟨Or.inr h1, h2⟩
      · exact Or.inl ⟨Or.inl rfl, h2⟩
      · exact Or.inr h3
    · rintro (⟨rfl | h1, h2⟩ | h3)
      · exact Or.inr (Or.inl ⟨rfl, h2⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr h3)

private theorem buildTransposeLoop_nodup (A : AdjListGameGraph n) (vs : List (Fin n))
    (inAdj : Fin n → List (Fin n)) (deg : Fin n → ℕ) (hvs : vs.Nodup)
    (hfresh : ∀ u ∈ vs, ∀ x, u ∉ inAdj x) (hnodup : ∀ x, (inAdj x).Nodup) :
    ∀ x, ((buildTransposeLoop A vs inAdj deg).ret.1 x).Nodup := by
  induction vs generalizing inAdj deg with
  | nil => simpa [buildTransposeLoop] using hnodup
  | cons u us ih =>
    simp only [buildTransposeLoop, TimeM.ret_bind]
    rw [List.nodup_cons] at hvs
    apply ih _ _ hvs.2
    · intro v hv x hmem
      rw [addPredEdges_mem] at hmem
      rcases hmem with ⟨rfl, _⟩ | hprev
      · exact hvs.1 hv
      · exact hfresh v (List.mem_cons_of_mem u hv) x hprev
    · exact addPredEdges_nodup u (A.outAdj u) inAdj (A.outAdj_nodup u)
        (fun x _ ↦ hfresh u List.mem_cons_self x) hnodup

private theorem buildTransposeLoop_sum_length (A : AdjListGameGraph n) (vs : List (Fin n))
    (inAdj : Fin n → List (Fin n)) (deg : Fin n → ℕ) :
    (∑ x : Fin n, ((buildTransposeLoop A vs inAdj deg).ret.1 x).length) =
      (∑ x : Fin n, (inAdj x).length) + (vs.map (fun u ↦ (A.outAdj u).length)).sum := by
  induction vs generalizing inAdj deg with
  | nil => simp [buildTransposeLoop]
  | cons u us ih =>
    simp only [buildTransposeLoop, TimeM.ret_bind, List.map_cons, List.sum_cons]
    rw [ih, addPredEdges_sum_length]
    omega

private theorem buildTransposeLoop_deg (A : AdjListGameGraph n) (vs : List (Fin n))
    (inAdj : Fin n → List (Fin n)) (deg : Fin n → ℕ) (v : Fin n) :
    (buildTransposeLoop A vs inAdj deg).ret.2 v =
      if v ∈ vs then (A.outAdj v).length else deg v := by
  induction vs generalizing inAdj deg with
  | nil => simp [buildTransposeLoop]
  | cons u us ih =>
    simp only [buildTransposeLoop, TimeM.ret_bind]
    rw [ih]
    by_cases hvu : v ∈ us
    · simp [hvu]
    · by_cases heq : v = u
      · subst heq; simp [hvu]
      · simp [hvu, heq]

/-- Construct the transpose adjacency list `E⁻` and out-degree array `|E⁺(v)|` for `A` in exact
time `n + |E|` (`main.tex:225`, `main.tex:376`). -/
public def buildTranspose (A : AdjListGameGraph n) :
    TimeM ℕ ((Fin n → List (Fin n)) × (Fin n → ℕ)) :=
  buildTransposeLoop A (List.finRange n) (fun _ ↦ []) (fun _ ↦ 0)

/-- Summing a `Fin n → ℕ` function over `List.finRange n` equals the `Finset.univ` sum. -/
theorem sum_map_finRange (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ v : Fin n, f v := by
  have h : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := rfl
  rw [Finset.sum, h, Multiset.map_coe, Multiset.sum_coe]

/-- `buildTranspose A` runs in exact time `n + A.edgeCount`. -/
theorem buildTranspose_time (A : AdjListGameGraph n) :
    (buildTranspose A).time = n + A.edgeCount := by
  simp only [buildTranspose, buildTransposeLoop_time, List.length_finRange,
    AdjListGameGraph.edgeCount, sum_map_finRange]

/-- `buildTranspose A` produces exact predecessor lists `v ∈ E⁻(w) ↔ w ∈ E⁺(v)`. -/
theorem buildTranspose_mem (A : AdjListGameGraph n) (w v : Fin n) :
    v ∈ (buildTranspose A).ret.1 w ↔ w ∈ A.outAdj v := by
  simp [buildTranspose, buildTransposeLoop_mem, List.mem_finRange]

/-- Each predecessor list produced by `buildTranspose A` is duplicate-free. -/
theorem buildTranspose_nodup (A : AdjListGameGraph n) (w : Fin n) :
    ((buildTranspose A).ret.1 w).Nodup := by
  apply buildTransposeLoop_nodup A (List.finRange n) _ _ (List.nodup_finRange n)
  · intro _ _ _ h; exact List.not_mem_nil h
  · intro _; exact List.nodup_nil

/-- The sum of predecessor-list lengths equals the total edge count `|E|`. -/
theorem buildTranspose_sum_length (A : AdjListGameGraph n) :
    (∑ w : Fin n, ((buildTranspose A).ret.1 w).length) = A.edgeCount := by
  simp only [buildTranspose, buildTransposeLoop_sum_length, List.length_nil, Finset.sum_const_zero,
    zero_add, AdjListGameGraph.edgeCount, sum_map_finRange]

/-- `buildTranspose A` computes exact out-degrees `|E⁺(v)|`. -/
theorem buildTranspose_deg (A : AdjListGameGraph n) (v : Fin n) :
    (buildTranspose A).ret.2 v = (A.outAdj v).length := by
  simp [buildTranspose, buildTransposeLoop_deg, List.mem_finRange]

end BuildTranspose

end Papers.arxiv_2406_05245
