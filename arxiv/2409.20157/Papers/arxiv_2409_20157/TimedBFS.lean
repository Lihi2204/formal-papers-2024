module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Dutta, Arnab Bhattacharya, "RSVP:
   Beyond Weisfeiler Lehman Graph Isomorphism Test", arXiv:2409.20157,
   https://arxiv.org/abs/2409.20157. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2409_20157.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Timed BFS and Multi-Source Modified BFS (`arXiv:2409.20157`, Steps 1–2)

This module implements Steps 1 and 2 of RSVP in the `Cslib.Algorithms.Lean.TimeM ℕ` cost model
over an explicit adjacency-list representation `AdjListGraph G` of `G : SimpleGraph (Fin n)` with
`m = G.edgeFinset.card` edges (`main.tex`, lines 169–205 and
373–381):

- **Step 1 (`allPairsBfsM`)**: Runs level-by-level BFS from each vertex `s : Fin n`, computing the
  exact all-pairs distance matrix `G.dist` in `≤ n * (2 * m + 3 * n)` ticks.
- **Step 2 (`multiSourceReachM`)**: For each vertex `v₁ : Fin n` and neighbor `s ∈ A.adj v₁`, runs
  level-by-level modified BFS on `G - v₁` (discovering and visiting each reachable vertex once
  while traversing every incident edge `(p, w)` in `G - v₁`), producing the exact hop-parent entries
  in `≤ (A.adj v₁).length * (4 * m + 3 * n)` ticks.

## Main definitions

- `Papers.arxiv_2409_20157.AdjListGraph`
- `Papers.arxiv_2409_20157.mapTimeM`, `Papers.arxiv_2409_20157.reverseAuxM`,
  `Papers.arxiv_2409_20157.appendTimeM`
- `Papers.arxiv_2409_20157.bfsM`
- `Papers.arxiv_2409_20157.allPairsBfsM`
- `Papers.arxiv_2409_20157.multiSourceReachM`

## Main results

- `Papers.arxiv_2409_20157.allPairsBfsM_ret`, `Papers.arxiv_2409_20157.allPairsBfsM_time_le`
- `Papers.arxiv_2409_20157.multiSourceReachM_mem_iff`,
  `Papers.arxiv_2409_20157.multiSourceReachM_length_le`,
  `Papers.arxiv_2409_20157.multiSourceReachM_time_le`
-/

public section

namespace Papers.arxiv_2409_20157

open Cslib.Algorithms.Lean Finset

/-! ### Adjacency-list representation of finite simple graphs -/

/-- An explicit adjacency-list representation of a finite simple graph `G` on `Fin n`, storing a
duplicate-free neighbor list `adj u` for every vertex `u : Fin n`. -/
@[ext]
structure AdjListGraph {n : ℕ} (G : SimpleGraph (Fin n)) where
  /-- Duplicate-free list of neighbors of each vertex. -/
  adj : Fin n → List (Fin n)
  /-- Each adjacency list has no duplicate vertices. -/
  nodup : ∀ u, (adj u).Nodup
  /-- Membership in `adj u` coincides with adjacency in `G`. -/
  mem_adj_iff : ∀ u w, w ∈ adj u ↔ G.Adj u w

/-- Every decidable simple graph on `Fin n` admits a canonical `AdjListGraph` representation. -/
def AdjListGraph.ofSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    AdjListGraph G where
  adj u := (List.finRange n).filter fun w ↦ decide (G.Adj u w)
  nodup u := (List.nodup_finRange n).filter _
  mem_adj_iff u w := by
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

theorem AdjListGraph.length_adj_eq_degree {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjListGraph G) (u : Fin n) : (A.adj u).length = G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have htoFinset : (A.adj u).toFinset = G.neighborFinset u := by
    ext w
    simp only [List.mem_toFinset, A.mem_adj_iff, SimpleGraph.mem_neighborFinset]
  rw [← htoFinset, List.toFinset_card_of_nodup (A.nodup u)]

theorem AdjListGraph.sum_adj_length_eq {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjListGraph G) :
    ∑ u : Fin n, (A.adj u).length = 2 * G.edgeFinset.card := by
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges G
  simpa only [← A.length_adj_eq_degree] using h

theorem AdjListGraph.sum_list_adj_length_eq {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjListGraph G) :
    ((List.finRange n).map fun u ↦ (A.adj u).length).sum = 2 * G.edgeFinset.card := by
  rw [← Fin.sum_univ_def]
  exact A.sum_adj_length_eq

/-! ### Timed list utilities -/

/-- Timed monadic `List.map`, accumulating exact step costs across elements. -/
def mapTimeM {α β : Type} (f : α → TimeM ℕ β) : List α → TimeM ℕ (List β)
  | [] => pure []
  | x :: xs => do
    let y ← f x
    let ys ← mapTimeM f xs
    pure (y :: ys)

theorem ret_mapTimeM {α β : Type} (f : α → TimeM ℕ β) (xs : List α) :
    (mapTimeM f xs).ret = xs.map fun x ↦ (f x).ret := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [mapTimeM, TimeM.ret_bind, TimeM.ret_pure, List.map_cons, ih]

theorem time_mapTimeM {α β : Type} (f : α → TimeM ℕ β) (xs : List α) :
    (mapTimeM f xs).time = (xs.map fun x ↦ (f x).time).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [mapTimeM, TimeM.time_bind, TimeM.time_pure, add_zero, List.map_cons, List.sum_cons,
      ih]

/-- Timed list reverse, charging `1` tick per element. -/
def reverseAuxM {α : Type} : List α → List α → TimeM ℕ (List α)
  | [], acc => pure acc
  | x :: xs, acc => do
    TimeM.tick 1
    reverseAuxM xs (x :: acc)

theorem ret_reverseAuxM {α : Type} (xs acc : List α) :
    (reverseAuxM xs acc).ret = xs.reverseAux acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [reverseAuxM, TimeM.ret_bind, List.reverseAux, ih]

theorem time_reverseAuxM {α : Type} (xs acc : List α) :
    (reverseAuxM xs acc).time = xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [reverseAuxM, TimeM.time_bind, TimeM.time_tick, List.length_cons, ih]
    omega

/-- Timed list append (`xs ++ ys`), charging `1` tick per element of `xs`. -/
def appendTimeM {α : Type} : List α → List α → TimeM ℕ (List α)
  | [], ys => pure ys
  | x :: xs, ys => do
    TimeM.tick 1
    let rest ← appendTimeM xs ys
    pure (x :: rest)

theorem ret_appendTimeM {α : Type} (xs ys : List α) :
    (appendTimeM xs ys).ret = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [appendTimeM, TimeM.ret_bind, TimeM.ret_pure, List.cons_append, ih]

theorem time_appendTimeM {α : Type} (xs ys : List α) :
    (appendTimeM xs ys).time = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [appendTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      List.length_cons, ih]
    omega

/-! ### Steps 1 & 2: Unified timed level-by-level BFS / Modified BFS -/

/-- Induced subgraph on `Fin n` keeping only edges between vertices satisfying `allowed`. -/
def restrictGraph {n : ℕ} (G : SimpleGraph (Fin n)) (allowed : Fin n → Bool) :
    SimpleGraph (Fin n) where
  Adj u w := allowed u = true ∧ allowed w = true ∧ G.Adj u w
  symm := ⟨fun _ _ ⟨hu, hw, h⟩ ↦ ⟨hw, hu, h.symm⟩⟩
  loopless := ⟨fun u ⟨_, _, h⟩ ↦ G.loopless.irrefl u h⟩

private theorem restrictGraph_true {n : ℕ} (G : SimpleGraph (Fin n)) :
    restrictGraph G (fun _ ↦ true) = G := by
  ext u w
  simp only [restrictGraph, true_and]

private noncomputable def walkRestrictToDelete {n : ℕ} {G : SimpleGraph (Fin n)} {v₁ : Fin n} :
    ∀ {a b : Fin n} (w : (restrictGraph G (fun x ↦ decide (x ≠ v₁))).Walk a b)
      (ha : a ≠ v₁) (hb : b ≠ v₁),
    {w' : (deleteVertex G v₁).Walk ⟨a, ha⟩ ⟨b, hb⟩ // w'.length = w.length}
  | _, _, .nil, _, _ => ⟨.nil, rfl⟩
  | _, _, .cons hxy rest, ha, hb =>
    have hy : _ ≠ v₁ := of_decide_eq_true hxy.2.1
    let ⟨w', hw'⟩ := walkRestrictToDelete rest hy hb
    ⟨SimpleGraph.Walk.cons ((deleteVertex_adj_iff G v₁ ⟨_, ha⟩ ⟨_, hy⟩).mpr hxy.2.2) w', by
      simp only [SimpleGraph.Walk.length_cons, hw']⟩

private noncomputable def walkDeleteToRestrict {n : ℕ} {G : SimpleGraph (Fin n)} {v₁ : Fin n} :
    ∀ {a b : {u : Fin n // u ≠ v₁}} (w : (deleteVertex G v₁).Walk a b),
    {w' : (restrictGraph G (fun x ↦ decide (x ≠ v₁))).Walk a.1 b.1 // w'.length = w.length}
  | _, _, .nil => ⟨.nil, rfl⟩
  | a, _, @SimpleGraph.Walk.cons _ _ _ y _ hxy rest =>
    let ⟨w', hw'⟩ := walkDeleteToRestrict rest
    ⟨SimpleGraph.Walk.cons ⟨decide_eq_true a.2, decide_eq_true y.2,
      (deleteVertex_adj_iff G v₁ a y).mp hxy⟩ w', congrArg Nat.succ hw'⟩

private theorem restrictGraph_delete_reachable_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (v₁ : Fin n) {a b : Fin n} (ha : a ≠ v₁) (hb : b ≠ v₁) :
    (restrictGraph G (fun x ↦ decide (x ≠ v₁))).Reachable a b ↔
      (deleteVertex G v₁).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
  ⟨fun ⟨w⟩ ↦ ⟨(walkRestrictToDelete w ha hb).1⟩, fun ⟨w⟩ ↦ ⟨(walkDeleteToRestrict w).1⟩⟩

private theorem restrictGraph_delete_dist_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (v₁ : Fin n) {a b : Fin n} (ha : a ≠ v₁) (hb : b ≠ v₁) :
    (restrictGraph G (fun x ↦ decide (x ≠ v₁))).dist a b =
      (deleteVertex G v₁).dist ⟨a, ha⟩ ⟨b, hb⟩ := by
  by_cases hr : (deleteVertex G v₁).Reachable ⟨a, ha⟩ ⟨b, hb⟩
  · have hr' : (restrictGraph G (fun x ↦ decide (x ≠ v₁))).Reachable a b :=
      (restrictGraph_delete_reachable_iff G v₁ ha hb).mpr hr
    obtain ⟨w₁, hw₁⟩ := hr'.exists_walk_length_eq_dist
    obtain ⟨w₂, hw₂⟩ := hr.exists_walk_length_eq_dist
    have h1 : (deleteVertex G v₁).dist ⟨a, ha⟩ ⟨b, hb⟩ ≤ (walkRestrictToDelete w₁ ha hb).1.length :=
      (deleteVertex G v₁).dist_le _
    have h2 : (restrictGraph G (fun x ↦ decide (x ≠ v₁))).dist a b ≤
        (walkDeleteToRestrict w₂).1.length :=
      (restrictGraph G (fun x ↦ decide (x ≠ v₁))).dist_le _
    have hl1 := (walkRestrictToDelete w₁ ha hb).2
    have hl2 := (walkDeleteToRestrict w₂).2
    omega
  · have hr' : ¬(restrictGraph G (fun x ↦ decide (x ≠ v₁))).Reachable a b :=
      fun h ↦ hr ((restrictGraph_delete_reachable_iff G v₁ ha hb).mp h)
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hr',
      SimpleGraph.dist_eq_zero_of_not_reachable hr]

/-- Scan all neighbors `ws` of a frontier vertex `u` at BFS level `k`, charging `1` tick per
neighbor edge, recording `(w, k + 2, u)` in `ents` for every allowed `w`, and discovering any
previously undiscovered allowed `w` at level `k + 1`. -/
def bfsVisitNeighborsM {n : ℕ} (allowed : Fin n → Bool) (k : ℕ) (u : Fin n) :
    List (Fin n) → (Fin n → Option ℕ) → List (Fin n) → List (Fin n × ℕ × Fin n) →
    TimeM ℕ ((Fin n → Option ℕ) × List (Fin n) × List (Fin n × ℕ × Fin n))
  | [], dist, nxt, ents => pure (dist, nxt, ents)
  | w :: ws, dist, nxt, ents => do
    TimeM.tick 1
    if allowed w then
      let ents' := (w, k + 2, u) :: ents
      match dist w with
      | none =>
        let dist' := fun x ↦ if x = w then some (k + 1) else dist x
        bfsVisitNeighborsM allowed k u ws dist' (w :: nxt) ents'
      | some _ =>
        bfsVisitNeighborsM allowed k u ws dist nxt ents'
    else
      bfsVisitNeighborsM allowed k u ws dist nxt ents

/-- Visit every vertex in the current BFS frontier at level `k`, charging `1` tick per popped
vertex plus `1` tick per incident edge. -/
def bfsVisitFrontierM {n : ℕ} (adj : Fin n → List (Fin n)) (allowed : Fin n → Bool) (k : ℕ) :
    List (Fin n) → (Fin n → Option ℕ) → List (Fin n) → List (Fin n × ℕ × Fin n) →
    TimeM ℕ ((Fin n → Option ℕ) × List (Fin n) × List (Fin n × ℕ × Fin n))
  | [], dist, nxt, ents => pure (dist, nxt, ents)
  | u :: us, dist, nxt, ents => do
    TimeM.tick 1
    let (dist', nxt', ents') ← bfsVisitNeighborsM allowed k u (adj u) dist nxt ents
    bfsVisitFrontierM adj allowed k us dist' nxt' ents'

/-- Level-by-level BFS / modified BFS loop running for at most `fuel` levels, stopping early when
the frontier is empty. -/
def bfsLoopM {n : ℕ} (adj : Fin n → List (Fin n)) (allowed : Fin n → Bool) :
    ℕ → ℕ → List (Fin n) → (Fin n → Option ℕ) → List (Fin n × ℕ × Fin n) →
    TimeM ℕ ((Fin n → Option ℕ) × List (Fin n × ℕ × Fin n))
  | 0, _, _, dist, ents => pure (dist, ents)
  | fuel + 1, k, frontier, dist, ents => do
    TimeM.tick 1
    match frontier with
    | [] => pure (dist, ents)
    | _ :: _ =>
      let (dist', nxt, ents') ← bfsVisitFrontierM adj allowed k frontier dist [] ents
      bfsLoopM adj allowed fuel (k + 1) nxt dist' ents'

/-- Run timed level-by-level BFS (or modified BFS) on `restrictGraph G allowed` starting from `s`,
charging `n` ticks to initialize the distance table plus the BFS loop cost. -/
def bfsM {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjListGraph G) (allowed : Fin n → Bool)
    (s : Fin n) : TimeM ℕ ((Fin n → Option ℕ) × List (Fin n × ℕ × Fin n)) := do
  TimeM.tick n
  let dist₀ : Fin n → Option ℕ := fun x ↦ if x = s then some 0 else none
  bfsLoopM A.adj allowed n 0 [s] dist₀ []

private theorem time_bfsVisitNeighborsM {n : ℕ} (allowed : Fin n → Bool) (k : ℕ) (u : Fin n)
    (ws : List (Fin n)) (dist : Fin n → Option ℕ) (nxt : List (Fin n))
    (ents : List (Fin n × ℕ × Fin n)) :
    (bfsVisitNeighborsM allowed k u ws dist nxt ents).time = ws.length := by
  induction ws generalizing dist nxt ents with
  | nil => rfl
  | cons w ws ih =>
    simp only [bfsVisitNeighborsM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · cases dist w with
      | none => simp only [ih]; omega
      | some _ => simp only [ih]; omega
    · simp only [ih]; omega

private theorem time_bfsVisitFrontierM {n : ℕ} (adj : Fin n → List (Fin n))
    (allowed : Fin n → Bool) (k : ℕ) (frontier : List (Fin n))
    (dist : Fin n → Option ℕ) (nxt : List (Fin n)) (ents : List (Fin n × ℕ × Fin n)) :
    (bfsVisitFrontierM adj allowed k frontier dist nxt ents).time =
      (frontier.map fun u ↦ (adj u).length + 1).sum := by
  induction frontier generalizing dist nxt ents with
  | nil => rfl
  | cons u us ih =>
    simp only [bfsVisitFrontierM, TimeM.time_bind, TimeM.time_tick, time_bfsVisitNeighborsM,
      List.map_cons, List.sum_cons, ih]
    omega

/-- Invariant for `bfsVisitNeighborsM` while scanning neighbors `ws` of vertex `u` at level `k`. -/
private theorem bfsVisitNeighborsM_spec {n : ℕ} (allowed : Fin n → Bool) (k : ℕ) (u : Fin n)
    (ws : List (Fin n)) (dist : Fin n → Option ℕ) (nxt : List (Fin n))
    (ents : List (Fin n × ℕ × Fin n))
    (hnd : nxt.Nodup)
    (hnxt_some : ∀ x, x ∈ nxt → dist x = some (k + 1)) :
    let res := (bfsVisitNeighborsM allowed k u ws dist nxt ents).ret
    res.2.1.Nodup ∧
    (∀ x, x ∈ res.2.1 ↔ x ∈ nxt ∨ (x ∈ ws ∧ allowed x = true ∧ dist x = none)) ∧
    (∀ x d, res.1 x = some d ↔
      dist x = some d ∨ (d = k + 1 ∧ x ∈ ws ∧ allowed x = true ∧ dist x = none)) ∧
    (∀ e, e ∈ res.2.2 ↔
      e ∈ ents ∨ ∃ w ∈ ws, allowed w = true ∧ e = (w, k + 2, u)) ∧
    res.2.2.length ≤ ents.length + ws.length := by
  induction ws generalizing dist nxt ents with
  | nil =>
    refine ⟨hnd,
      fun x ↦ by simp only [bfsVisitNeighborsM, TimeM.ret_pure, List.not_mem_nil, false_and,
        or_false],
      fun x d ↦ by simp only [bfsVisitNeighborsM, TimeM.ret_pure, List.not_mem_nil, false_and,
        and_false, or_false],
      fun e ↦ by simp only [bfsVisitNeighborsM, TimeM.ret_pure, List.not_mem_nil, false_and,
        exists_false, or_false],
      by simp only [bfsVisitNeighborsM, TimeM.ret_pure, List.length_nil, add_zero, le_refl]⟩
  | cons w ws ih =>
    dsimp only [bfsVisitNeighborsM, TimeM.ret_bind]
    by_cases hw : allowed w = true
    · simp only [hw, ↓reduceIte]
      cases hdw : dist w with
      | none =>
        have hw_not_nxt : w ∉ nxt := fun hmem ↦ by
          have := hnxt_some w hmem
          rw [hdw] at this
          cases this
        let dist' : Fin n → Option ℕ := fun x ↦ if x = w then some (k + 1) else dist x
        have hnd' : (w :: nxt).Nodup := List.nodup_cons.mpr ⟨hw_not_nxt, hnd⟩
        have hnxt' : ∀ x, x ∈ w :: nxt → dist' x = some (k + 1) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · simp only [dist', ↓reduceIte]
          · simp only [dist']
            split_ifs with hxw
            · rfl
            · exact hnxt_some x hx'
        obtain ⟨ih_nd, ih_nxt, ih_dist, ih_ents, ih_len⟩ :=
          ih dist' (w :: nxt) ((w, k + 2, u) :: ents) hnd' hnxt'
        refine ⟨ih_nd, ?_, ?_, ?_, ?_⟩
        · intro x
          rw [ih_nxt x]
          simp only [List.mem_cons, dist']
          by_cases hxw : x = w
          · subst hxw
            simp only [↓reduceIte, hdw, hw, true_and, true_or, or_true, reduceCtorEq, and_false]
          · simp only [hxw, ↓reduceIte, false_or]
        · intro x d
          rw [ih_dist x d]
          simp only [List.mem_cons, dist']
          by_cases hxw : x = w
          · subst hxw
            simp only [↓reduceIte, Option.some.injEq, hdw, hw, reduceCtorEq, and_false,
              or_false, false_or, true_or, and_true, eq_comm]
          · simp only [hxw, ↓reduceIte, false_or]
        · intro e
          rw [ih_ents e]
          simp only [List.mem_cons]
          constructor
          · rintro ((rfl | he) | ⟨w', hw', haw', rfl⟩)
            · exact Or.inr ⟨w, Or.inl rfl, hw, rfl⟩
            · exact Or.inl he
            · exact Or.inr ⟨w', Or.inr hw', haw', rfl⟩
          · rintro (he | ⟨w', rfl | hw', haw', rfl⟩)
            · exact Or.inl (Or.inr he)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨w', hw', haw', rfl⟩
        · change (bfsVisitNeighborsM allowed k u ws dist' (w :: nxt)
              ((w, k + 2, u) :: ents)).ret.2.2.length ≤ ents.length + (w :: ws).length
          simp only [List.length_cons] at ih_len ⊢
          omega
      | some d₀ =>
        obtain ⟨ih_nd, ih_nxt, ih_dist, ih_ents, ih_len⟩ :=
          ih dist nxt ((w, k + 2, u) :: ents) hnd hnxt_some
        refine ⟨ih_nd, ?_, ?_, ?_, ?_⟩
        · intro x
          rw [ih_nxt x]
          simp only [List.mem_cons]
          constructor
          · rintro (hx | ⟨hws, hax, hdx⟩)
            · exact Or.inl hx
            · exact Or.inr ⟨Or.inr hws, hax, hdx⟩
          · rintro (hx | ⟨rfl | hws, hax, hdx⟩)
            · exact Or.inl hx
            · rw [hdw] at hdx; cases hdx
            · exact Or.inr ⟨hws, hax, hdx⟩
        · intro x d
          rw [ih_dist x d]
          simp only [List.mem_cons]
          constructor
          · rintro (hd | ⟨rfl, hws, hax, hdx⟩)
            · exact Or.inl hd
            · exact Or.inr ⟨rfl, Or.inr hws, hax, hdx⟩
          · rintro (hd | ⟨rfl, rfl | hws, hax, hdx⟩)
            · exact Or.inl hd
            · rw [hdw] at hdx; cases hdx
            · exact Or.inr ⟨rfl, hws, hax, hdx⟩
        · intro e
          rw [ih_ents e]
          simp only [List.mem_cons]
          constructor
          · rintro ((rfl | he) | ⟨w', hw', haw', rfl⟩)
            · exact Or.inr ⟨w, Or.inl rfl, hw, rfl⟩
            · exact Or.inl he
            · exact Or.inr ⟨w', Or.inr hw', haw', rfl⟩
          · rintro (he | ⟨w', rfl | hw', haw', rfl⟩)
            · exact Or.inl (Or.inr he)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨w', hw', haw', rfl⟩
        · simp only [List.length_cons] at ih_len ⊢
          omega
    · have hwf : allowed w = false := Bool.eq_false_iff.mpr hw
      simp only [hwf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ih_nd, ih_nxt, ih_dist, ih_ents, ih_len⟩ := ih dist nxt ents hnd hnxt_some
      refine ⟨ih_nd, ?_, ?_, ?_, ?_⟩
      · intro x
        rw [ih_nxt x]
        simp only [List.mem_cons]
        constructor
        · rintro (hx | ⟨hws, hax, hdx⟩)
          · exact Or.inl hx
          · exact Or.inr ⟨Or.inr hws, hax, hdx⟩
        · rintro (hx | ⟨rfl | hws, hax, hdx⟩)
          · exact Or.inl hx
          · exact absurd hax hw
          · exact Or.inr ⟨hws, hax, hdx⟩
      · intro x d
        rw [ih_dist x d]
        simp only [List.mem_cons]
        constructor
        · rintro (hd | ⟨rfl, hws, hax, hdx⟩)
          · exact Or.inl hd
          · exact Or.inr ⟨rfl, Or.inr hws, hax, hdx⟩
        · rintro (hd | ⟨rfl, rfl | hws, hax, hdx⟩)
          · exact Or.inl hd
          · exact absurd hax hw
          · exact Or.inr ⟨rfl, hws, hax, hdx⟩
      · intro e
        rw [ih_ents e]
        simp only [List.mem_cons]
        constructor
        · rintro (he | ⟨w', hw', haw', rfl⟩)
          · exact Or.inl he
          · exact Or.inr ⟨w', Or.inr hw', haw', rfl⟩
        · rintro (he | ⟨w', rfl | hw', haw', rfl⟩)
          · exact Or.inl he
          · exact absurd haw' hw
          · exact Or.inr ⟨w', hw', haw', rfl⟩
      · simp only [List.length_cons]
        omega

private theorem bfsVisitFrontierM_spec {n : ℕ} (adj : Fin n → List (Fin n))
    (allowed : Fin n → Bool) (k : ℕ) (frontier : List (Fin n))
    (dist : Fin n → Option ℕ) (nxt : List (Fin n)) (ents : List (Fin n × ℕ × Fin n))
    (hnd : nxt.Nodup)
    (hnxt_some : ∀ x, x ∈ nxt → dist x = some (k + 1)) :
    let res := (bfsVisitFrontierM adj allowed k frontier dist nxt ents).ret
    res.2.1.Nodup ∧
    (∀ x, x ∈ res.2.1 ↔
      x ∈ nxt ∨ (∃ u ∈ frontier, x ∈ adj u ∧ allowed x = true ∧ dist x = none)) ∧
    (∀ x d, res.1 x = some d ↔
      dist x = some d ∨
        (d = k + 1 ∧ ∃ u ∈ frontier, x ∈ adj u ∧ allowed x = true ∧ dist x = none)) ∧
    (∀ e, e ∈ res.2.2 ↔
      e ∈ ents ∨ ∃ u ∈ frontier, ∃ w ∈ adj u, allowed w = true ∧ e = (w, k + 2, u)) ∧
    res.2.2.length ≤ ents.length + (frontier.map fun u ↦ (adj u).length).sum := by
  induction frontier generalizing dist nxt ents with
  | nil =>
    refine ⟨hnd,
      fun x ↦ by simp only [bfsVisitFrontierM, TimeM.ret_pure, List.not_mem_nil, false_and,
        exists_false, or_false],
      fun x d ↦ by simp only [bfsVisitFrontierM, TimeM.ret_pure, List.not_mem_nil, false_and,
        exists_false, and_false, or_false],
      fun e ↦ by simp only [bfsVisitFrontierM, TimeM.ret_pure, List.not_mem_nil, false_and,
        exists_false, or_false],
      by simp only [bfsVisitFrontierM, TimeM.ret_pure, List.map_nil, List.sum_nil, add_zero,
        le_refl]⟩
  | cons u us ih =>
    dsimp only [bfsVisitFrontierM, TimeM.ret_bind]
    set mid := (bfsVisitNeighborsM allowed k u (adj u) dist nxt ents).ret
    obtain ⟨hmid_nd, hmid_nxt, hmid_dist, hmid_ents, hmid_len⟩ :=
      bfsVisitNeighborsM_spec allowed k u (adj u) dist nxt ents hnd hnxt_some
    have hmid_some : ∀ x, x ∈ mid.2.1 → mid.1 x = some (k + 1) := by
      intro x hx
      rw [hmid_dist x (k + 1)]
      rcases (hmid_nxt x).mp hx with hx' | ⟨hmem, hax, hdx⟩
      · exact Or.inl (hnxt_some x hx')
      · exact Or.inr ⟨rfl, hmem, hax, hdx⟩
    obtain ⟨ih_nd, ih_nxt, ih_dist, ih_ents, ih_len⟩ :=
      ih mid.1 mid.2.1 mid.2.2 hmid_nd hmid_some
    have hmid_none : ∀ x, mid.1 x = none ↔ dist x = none ∧ ¬(x ∈ adj u ∧ allowed x = true) := by
      intro x
      constructor
      · intro hnone
        have hnot : ∀ d, mid.1 x ≠ some d := fun d hd ↦ by rw [hnone] at hd; cases hd
        refine ⟨?_, ?_⟩
        · cases hdx : dist x with
          | none => rfl
          | some d => exact absurd ((hmid_dist x d).mpr (Or.inl hdx)) (hnot d)
        · rintro ⟨hmem, hax⟩
          cases hdx : dist x with
          | none => exact absurd ((hmid_dist x (k + 1)).mpr (Or.inr ⟨rfl, hmem, hax, hdx⟩)) (hnot _)
          | some d => exact absurd ((hmid_dist x d).mpr (Or.inl hdx)) (hnot d)
      · rintro ⟨hdx, hnot⟩
        cases hmx : mid.1 x with
        | none => rfl
        | some d =>
          rcases (hmid_dist x d).mp hmx with h1 | ⟨_, hmem, hax, _⟩
          · rw [hdx] at h1; cases h1
          · exact absurd ⟨hmem, hax⟩ hnot
    refine ⟨ih_nd, ?_, ?_, ?_, ?_⟩
    · intro x
      rw [ih_nxt x, hmid_nxt x]
      simp only [List.mem_cons]
      constructor
      · rintro ((hx | ⟨hmem, hax, hdx⟩) | ⟨u', hu', hmem, hax, hmx⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨u, Or.inl rfl, hmem, hax, hdx⟩
        · exact Or.inr ⟨u', Or.inr hu', hmem, hax, ((hmid_none x).mp hmx).1⟩
      · rintro (hx | ⟨u', rfl | hu', hmem, hax, hdx⟩)
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr ⟨hmem, hax, hdx⟩)
        · by_cases hxu : x ∈ adj u ∧ allowed x = true
          · exact Or.inl (Or.inr ⟨hxu.1, hxu.2, hdx⟩)
          · exact Or.inr ⟨u', hu', hmem, hax, (hmid_none x).mpr ⟨hdx, hxu⟩⟩
    · intro x d
      rw [ih_dist x d, hmid_dist x d]
      simp only [List.mem_cons]
      constructor
      · rintro ((hd | ⟨rfl, hmem, hax, hdx⟩) | ⟨rfl, u', hu', hmem, hax, hmx⟩)
        · exact Or.inl hd
        · exact Or.inr ⟨rfl, u, Or.inl rfl, hmem, hax, hdx⟩
        · exact Or.inr ⟨rfl, u', Or.inr hu', hmem, hax, ((hmid_none x).mp hmx).1⟩
      · rintro (hd | ⟨rfl, u', rfl | hu', hmem, hax, hdx⟩)
        · exact Or.inl (Or.inl hd)
        · exact Or.inl (Or.inr ⟨rfl, hmem, hax, hdx⟩)
        · by_cases hxu : x ∈ adj u ∧ allowed x = true
          · exact Or.inl (Or.inr ⟨rfl, hxu.1, hxu.2, hdx⟩)
          · exact Or.inr ⟨rfl, u', hu', hmem, hax, (hmid_none x).mpr ⟨hdx, hxu⟩⟩
    · intro e
      rw [ih_ents e, hmid_ents e]
      simp only [List.mem_cons]
      constructor
      · rintro ((he | ⟨w, hw, haw, rfl⟩) | ⟨u', hu', w, hw, haw, rfl⟩)
        · exact Or.inl he
        · exact Or.inr ⟨u, Or.inl rfl, w, hw, haw, rfl⟩
        · exact Or.inr ⟨u', Or.inr hu', w, hw, haw, rfl⟩
      · rintro (he | ⟨u', rfl | hu', w, hw, haw, rfl⟩)
        · exact Or.inl (Or.inl he)
        · exact Or.inl (Or.inr ⟨w, hw, haw, rfl⟩)
        · exact Or.inr ⟨u', hu', w, hw, haw, rfl⟩
    · change (bfsVisitFrontierM adj allowed k us mid.1 mid.2.1 mid.2.2).ret.2.2.length ≤
        ents.length + ((u :: us).map fun u ↦ (adj u).length).sum
      simp only [List.map_cons, List.sum_cons]
      have hmid_len' : mid.2.2.length ≤ ents.length + (adj u).length := hmid_len
      omega

/-- Exact neighbor characterization of BFS level `k + 1` in any graph `H`. -/
private theorem dist_eq_succ_iff {V : Type*} {H : SimpleGraph V} {s x : V} {k : ℕ} :
    (H.Reachable s x ∧ H.dist s x = k + 1) ↔
      (¬(H.Reachable s x ∧ H.dist s x ≤ k) ∧
        ∃ u, H.Reachable s u ∧ H.dist s u = k ∧ H.Adj u x) := by
  constructor
  · rintro ⟨hr, hd⟩
    refine ⟨fun ⟨_, hle⟩ ↦ by omega, ?_⟩
    obtain ⟨p, hp_len⟩ := hr.exists_walk_length_eq_dist
    have hpos : 0 < p.length := by omega
    cases hr_rev : p.reverse with
    | nil =>
      have h0 := congrArg SimpleGraph.Walk.length hr_rev
      rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at h0
      omega
    | @cons _ u _ hxu rest =>
      have hlen : rest.length = k := by
        have h0 := congrArg SimpleGraph.Walk.length hr_rev
        rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at h0
        omega
      have hru : H.Reachable s u := ⟨rest.reverse⟩
      have hdu_le : H.dist s u ≤ k := by
        calc
          H.dist s u ≤ rest.reverse.length := H.dist_le _
          _ = rest.length := rest.length_reverse
          _ = k := hlen
      have htri : H.dist s x ≤ H.dist s u + 1 := by
        calc
          H.dist s x ≤ H.dist s u + H.dist u x := hru.dist_triangle_left x
          _ = H.dist s u + 1 := by rw [H.dist_eq_one_iff_adj.mpr hxu.symm]
      exact ⟨u, hru, by omega, hxu.symm⟩
  · rintro ⟨hnot, u, hru, hdu, hux⟩
    have hrx : H.Reachable s x := hru.trans (SimpleGraph.Adj.reachable hux)
    have hle : H.dist s x ≤ k + 1 := by
      calc
        H.dist s x ≤ H.dist s u + H.dist u x := hru.dist_triangle_left x
        _ = k + 1 := by rw [hdu, H.dist_eq_one_iff_adj.mpr hux]
    have hgt : ¬(H.dist s x ≤ k) := fun h ↦ hnot ⟨hrx, h⟩
    exact ⟨hrx, by omega⟩

private theorem reachable_allowed {n : ℕ} {G : SimpleGraph (Fin n)} {allowed : Fin n → Bool}
    {s x : Fin n} (hs : allowed s = true) (hr : (restrictGraph G allowed).Reachable s x) :
    allowed x = true := by
  obtain ⟨w⟩ := hr
  cases w with
  | nil => exact hs
  | cons hadj rest =>
    cases hrev : rest.reverse with
    | nil => exact hadj.2.1
    | cons hadj' _ => exact hadj'.1

private theorem bfsLoopM_spec {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjListGraph G)
    (allowed : Fin n → Bool) (s : Fin n) (hs : allowed s = true)
    (H : SimpleGraph (Fin n)) (hH : H = restrictGraph G allowed)
    [DecidablePred (H.Reachable s)]
    (fuel k : ℕ) (frontier : List (Fin n)) (dist : Fin n → Option ℕ)
    (ents : List (Fin n × ℕ × Fin n))
    (hnd : frontier.Nodup)
    (hfront : ∀ x, x ∈ frontier ↔ H.Reachable s x ∧ H.dist s x = k)
    (hdist : ∀ x d, dist x = some d ↔ d ≤ k ∧ H.Reachable s x ∧ H.dist s x = d)
    (hents : ∀ e, e ∈ ents ↔
      ∃ u w, allowed u = true ∧ allowed w = true ∧ G.Adj u w ∧
        H.Reachable s u ∧ H.dist s u < k ∧ e = (w, H.dist s u + 2, u))
    (hlen : ents.length ≤
      ∑ u ∈ Finset.univ.filter (fun u ↦ H.Reachable s u ∧ H.dist s u < k),
        (A.adj u).length) :
    let res := (bfsLoopM A.adj allowed fuel k frontier dist ents).ret
    (∀ x d, res.1 x = some d ↔ d ≤ k + fuel ∧ H.Reachable s x ∧ H.dist s x = d) ∧
    (∀ e, e ∈ res.2 ↔
      ∃ u w, allowed u = true ∧ allowed w = true ∧ G.Adj u w ∧
        H.Reachable s u ∧ H.dist s u < k + fuel ∧ e = (w, H.dist s u + 2, u)) ∧
    res.2.length ≤
      ∑ u ∈ Finset.univ.filter (fun u ↦ H.Reachable s u ∧ H.dist s u < k + fuel),
        (A.adj u).length ∧
    (bfsLoopM A.adj allowed fuel k frontier dist ents).time ≤
      fuel + ∑ u ∈ Finset.univ.filter (fun u ↦
        H.Reachable s u ∧ k ≤ H.dist s u ∧ H.dist s u < k + fuel),
        ((A.adj u).length + 1) := by
  induction fuel generalizing k frontier dist ents with
  | zero =>
    refine ⟨fun x d ↦ by simpa only [bfsLoopM, TimeM.ret_pure, add_zero] using hdist x d,
      fun e ↦ by simpa only [bfsLoopM, TimeM.ret_pure, add_zero] using hents e,
      by simpa only [bfsLoopM, TimeM.ret_pure, add_zero] using hlen,
      by simp only [bfsLoopM, TimeM.time_pure, zero_le]⟩
  | succ fuel ih =>
    cases hfr : frontier with
    | nil =>
      have hno_ge : ∀ x, H.Reachable s x → H.dist s x < k := by
        intro x hrx
        by_contra hge
        have hle : k ≤ H.dist s x := by omega
        have hstep : ∀ d, k ≤ d → (∃ y, H.Reachable s y ∧ H.dist s y = d) →
            ∃ v, H.Reachable s v ∧ H.dist s v = k := by
          intro d hd
          induction d, hd using Nat.le_induction with
          | base => exact id
          | succ m _ ihm =>
            rintro ⟨y, hry, hdy⟩
            obtain ⟨_, u, hru, hdu, _⟩ := dist_eq_succ_iff.mp ⟨hry, hdy⟩
            exact ihm ⟨u, hru, hdu⟩
        obtain ⟨v, hrv, hdv⟩ := hstep (H.dist s x) hle ⟨x, hrx, rfl⟩
        have hv_mem : v ∈ frontier := (hfront v).mpr ⟨hrv, hdv⟩
        rw [hfr] at hv_mem
        exact List.not_mem_nil hv_mem
      have hfilt_eq :
          Finset.univ.filter (fun u ↦ H.Reachable s u ∧ H.dist s u < k + (fuel + 1)) =
            Finset.univ.filter (fun u ↦ H.Reachable s u ∧ H.dist s u < k) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hr, _⟩ ↦ ⟨hr, hno_ge u hr⟩, fun ⟨hr, hl⟩ ↦ ⟨hr, by omega⟩⟩
      simp only [bfsLoopM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x d
        rw [hdist x d]
        exact ⟨fun ⟨hle, hr, hd⟩ ↦ ⟨by omega, hr, hd⟩,
          fun ⟨_, hr, hd⟩ ↦ ⟨by have := hno_ge x hr; omega, hr, hd⟩⟩
      · intro e
        rw [hents e]
        constructor
        · rintro ⟨u, w, hau, haw, hadj, hru, hlt, rfl⟩
          exact ⟨u, w, hau, haw, hadj, hru, by omega, rfl⟩
        · rintro ⟨u, w, hau, haw, hadj, hru, _, rfl⟩
          exact ⟨u, w, hau, haw, hadj, hru, hno_ge u hru, rfl⟩
      · rw [hfilt_eq]
        exact hlen
      · omega
    | cons u₀ us₀ =>
      dsimp only [bfsLoopM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      set step := bfsVisitFrontierM A.adj allowed k (u₀ :: us₀) dist [] ents
      obtain ⟨hs_nd, hs_nxt, hs_dist, hs_ents, hs_len⟩ :=
        bfsVisitFrontierM_spec A.adj allowed k (u₀ :: us₀) dist [] ents List.nodup_nil
          (fun _ hx ↦ False.elim (List.not_mem_nil hx))
      have hdist_none : ∀ x, dist x = none ↔ ¬(H.Reachable s x ∧ H.dist s x ≤ k) := by
        intro x
        constructor
        · rintro hnone ⟨hr, hle⟩
          have := (hdist x (H.dist s x)).mpr ⟨hle, hr, rfl⟩
          rw [hnone] at this
          cases this
        · intro hnot
          cases hdx : dist x with
          | none => rfl
          | some d =>
            obtain ⟨hle, hr, hd⟩ := (hdist x d).mp hdx
            exact absurd ⟨hr, by omega⟩ hnot
      have hfront' : ∀ x, x ∈ step.ret.2.1 ↔ H.Reachable s x ∧ H.dist s x = k + 1 := by
        intro x
        rw [hs_nxt x, dist_eq_succ_iff]
        simp only [List.not_mem_nil, false_or, hdist_none x]
        constructor
        · rintro ⟨u, hu, hxu, hax, hnot⟩
          rw [← hfr] at hu
          obtain ⟨hru, hdu⟩ := (hfront u).mp hu
          have hau : allowed u = true := reachable_allowed hs (hH ▸ hru)
          have hadj_H : H.Adj u x := hH ▸ ⟨hau, hax, (A.mem_adj_iff u x).mp hxu⟩
          exact ⟨hnot, u, hru, hdu, hadj_H⟩
        · rintro ⟨hnot, u, hru, hdu, hadj_H⟩
          have ⟨_, hax, hadj⟩ : (restrictGraph G allowed).Adj u x := hH ▸ hadj_H
          have hu : u ∈ u₀ :: us₀ := hfr ▸ (hfront u).mpr ⟨hru, hdu⟩
          exact ⟨u, hu, (A.mem_adj_iff u x).mpr hadj, hax, hnot⟩
      have hdist' : ∀ x d, step.ret.1 x = some d ↔
          d ≤ k + 1 ∧ H.Reachable s x ∧ H.dist s x = d := by
        intro x d
        rw [hs_dist x d, hdist x d]
        constructor
        · rintro (⟨hle, hr, hd⟩ | ⟨rfl, u, hu, hxu, hax, hdx⟩)
          · exact ⟨by omega, hr, hd⟩
          · have hmem : x ∈ step.ret.2.1 := (hs_nxt x).mpr (Or.inr ⟨u, hu, hxu, hax, hdx⟩)
            obtain ⟨hr, hd⟩ := (hfront' x).mp hmem
            exact ⟨le_rfl, hr, hd⟩
        · rintro ⟨hle, hr, hd⟩
          by_cases hlt : d ≤ k
          · exact Or.inl ⟨hlt, hr, hd⟩
          · have hdk : d = k + 1 := by omega
            subst hdk
            have hmem : x ∈ step.ret.2.1 := (hfront' x).mpr ⟨hr, hd⟩
            rcases (hs_nxt x).mp hmem with hnil | ⟨u, hu, hxu, hax, hdx⟩
            · exact False.elim (List.not_mem_nil hnil)
            · exact Or.inr ⟨rfl, u, hu, hxu, hax, hdx⟩
      have hents' : ∀ e, e ∈ step.ret.2.2 ↔
          ∃ u w, allowed u = true ∧ allowed w = true ∧ G.Adj u w ∧
            H.Reachable s u ∧ H.dist s u < k + 1 ∧ e = (w, H.dist s u + 2, u) := by
        intro e
        rw [hs_ents e, hents e]
        constructor
        · rintro (⟨u, w, hau, haw, hadj, hru, hlt, rfl⟩ | ⟨u, hu, w, hwu, haw, rfl⟩)
          · exact ⟨u, w, hau, haw, hadj, hru, by omega, rfl⟩
          · rw [← hfr] at hu
            obtain ⟨hru, hdu⟩ := (hfront u).mp hu
            exact ⟨u, w, reachable_allowed hs (hH ▸ hru), haw, (A.mem_adj_iff u w).mp hwu, hru,
              by omega, by rw [hdu]⟩
        · rintro ⟨u, w, hau, haw, hadj, hru, hlt, rfl⟩
          by_cases hlt' : H.dist s u < k
          · exact Or.inl ⟨u, w, hau, haw, hadj, hru, hlt', rfl⟩
          · have hdu : H.dist s u = k := by omega
            have hu : u ∈ u₀ :: us₀ := hfr ▸ (hfront u).mpr ⟨hru, hdu⟩
            exact Or.inr ⟨u, hu, w, (A.mem_adj_iff u w).mpr hadj, haw, by rw [hdu]⟩
      have hfront_finset : (u₀ :: us₀).toFinset =
          Finset.univ.filter (fun u ↦ H.Reachable s u ∧ H.dist s u = k) := by
        ext u
        simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hfr, hfront u]
      have hfront_sum : ∀ f : Fin n → ℕ,
          ((u₀ :: us₀).map f).sum =
            ∑ u ∈ Finset.univ.filter (fun u ↦ H.Reachable s u ∧ H.dist s u = k), f u := by
        intro f
        rw [← hfront_finset]
        have hnd' : (u₀ :: us₀).Nodup := hfr ▸ hnd
        rw [List.sum_toFinset _ hnd']
      have hlen' : step.ret.2.2.length ≤
          ∑ u ∈ Finset.univ.filter (fun u ↦ H.Reachable s u ∧ H.dist s u < k + 1),
            (A.adj u).length := by
        have hdisj : Disjoint
            (Finset.univ.filter (fun u ↦ H.Reachable s u ∧ H.dist s u < k))
            (Finset.univ.filter (fun u ↦ H.Reachable s u ∧ H.dist s u = k)) := by
          rw [Finset.disjoint_filter]
          intro u _ ⟨_, h1⟩ ⟨_, h2⟩
          omega
        have hunion :
            Finset.univ.filter (fun u ↦ H.Reachable s u ∧ H.dist s u < k + 1) =
              Finset.univ.filter (fun u ↦ H.Reachable s u ∧ H.dist s u < k) ∪
                Finset.univ.filter (fun u ↦ H.Reachable s u ∧ H.dist s u = k) := by
          ext u
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hr, hlt⟩; by_cases h' : H.dist s u < k
            · exact Or.inl ⟨hr, h'⟩
            · exact Or.inr ⟨hr, by omega⟩
          · rintro (⟨hr, hlt⟩ | ⟨hr, heq⟩)
            · exact ⟨hr, by omega⟩
            · exact ⟨hr, by omega⟩
        rw [hunion, Finset.sum_union hdisj, ← hfront_sum (fun u ↦ (A.adj u).length)]
        have hs_len' : step.ret.2.2.length ≤
            ents.length + ((u₀ :: us₀).map fun u ↦ (A.adj u).length).sum := hs_len
        omega
      obtain ⟨ih_dist, ih_ents, ih_len, ih_time⟩ :=
        ih (k + 1) step.ret.2.1 step.ret.1 step.ret.2.2 hs_nd hfront' hdist' hents' hlen'
      have hadd : k + 1 + fuel = k + (fuel + 1) := by omega
      rw [hadd] at ih_dist ih_ents ih_len ih_time
      refine ⟨ih_dist, ih_ents, ih_len, ?_⟩
      have hstep_time : step.time =
          ∑ u ∈ Finset.univ.filter (fun u ↦ H.Reachable s u ∧ H.dist s u = k),
            ((A.adj u).length + 1) := by
        rw [time_bfsVisitFrontierM, hfront_sum]
      have hdisj_t : Disjoint
          (Finset.univ.filter (fun u ↦ H.Reachable s u ∧ H.dist s u = k))
          (Finset.univ.filter (fun u ↦
            H.Reachable s u ∧ k + 1 ≤ H.dist s u ∧ H.dist s u < k + (fuel + 1))) := by
        rw [Finset.disjoint_filter]
        intro u _ ⟨_, h1⟩ ⟨_, h2, _⟩
        omega
      have hunion_t :
          Finset.univ.filter (fun u ↦
            H.Reachable s u ∧ k ≤ H.dist s u ∧ H.dist s u < k + (fuel + 1)) =
            Finset.univ.filter (fun u ↦ H.Reachable s u ∧ H.dist s u = k) ∪
              Finset.univ.filter (fun u ↦
                H.Reachable s u ∧ k + 1 ≤ H.dist s u ∧ H.dist s u < k + (fuel + 1)) := by
        ext u
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hr, hge, hlt⟩; by_cases h' : H.dist s u = k
          · exact Or.inl ⟨hr, h'⟩
          · exact Or.inr ⟨hr, by omega, hlt⟩
        · rintro (⟨hr, heq⟩ | ⟨hr, hge, hlt⟩)
          · exact ⟨hr, by omega, by omega⟩
          · exact ⟨hr, by omega, hlt⟩
      rw [hunion_t, Finset.sum_union hdisj_t]
      change 1 + (step.time +
        (bfsLoopM A.adj allowed fuel (k + 1) step.ret.2.1 step.ret.1 step.ret.2.2).time) ≤ _
      omega

/-- Unified specification and `O(m + n)` time bound for `bfsM` on `restrictGraph G allowed`. -/
theorem bfsM_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjListGraph G) (allowed : Fin n → Bool) (s : Fin n) (hs : allowed s = true) :
    let H := restrictGraph G allowed
    let res := (bfsM A allowed s).ret
    (∀ x d, res.1 x = some d ↔ H.Reachable s x ∧ H.dist s x = d) ∧
    (∀ e, e ∈ res.2 ↔
      ∃ u w, allowed u = true ∧ allowed w = true ∧ G.Adj u w ∧
        H.Reachable s u ∧ e = (w, H.dist s u + 2, u)) ∧
    res.2.length ≤ 2 * G.edgeFinset.card ∧
    (bfsM A allowed s).time ≤ 2 * G.edgeFinset.card + 3 * n := by
  classical
  set H := restrictGraph G allowed
  let dist₀ : Fin n → Option ℕ := fun x ↦ if x = s then some 0 else none
  have hfront0 : ∀ x, x ∈ ([s] : List (Fin n)) ↔ H.Reachable s x ∧ H.dist s x = 0 := by
    intro x
    simp only [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨SimpleGraph.Reachable.refl x, H.dist_self⟩
    · rintro ⟨hr, hd⟩
      exact (hr.dist_eq_zero_iff.mp hd).symm
  have hdist0 : ∀ x d, dist₀ x = some d ↔ d ≤ 0 ∧ H.Reachable s x ∧ H.dist s x = d := by
    intro x d
    simp only [dist₀, Nat.le_zero]
    split_ifs with hxs
    · subst hxs
      simp only [Option.some.injEq, H.dist_self]
      exact ⟨fun h ↦ ⟨h.symm, SimpleGraph.Reachable.refl x, h⟩, fun ⟨h, _, _⟩ ↦ h.symm⟩
    · simp only [false_iff]
      rintro ⟨rfl, hr, hd⟩
      exact hxs (hr.dist_eq_zero_iff.mp hd).symm
  have hents0 : ∀ e, e ∈ ([] : List (Fin n × ℕ × Fin n)) ↔
      ∃ u w, allowed u = true ∧ allowed w = true ∧ G.Adj u w ∧
        H.Reachable s u ∧ H.dist s u < 0 ∧ e = (w, H.dist s u + 2, u) := by
    intro e
    simp only [List.not_mem_nil, Nat.not_lt_zero, false_and, and_false, exists_false]
  obtain ⟨hd, he, hlen, htime⟩ :=
    bfsLoopM_spec A allowed s hs H rfl n 0 [s] dist₀ [] (List.nodup_singleton s) hfront0 hdist0
      hents0 (by simp only [List.length_nil, Nat.zero_le])
  simp only [zero_add] at hd he hlen htime
  have hlt_n : ∀ u, H.Reachable s u → H.dist s u < n := by
    intro u hru
    have := dist_lt_card_of_reachable hru
    simpa only [Fintype.card_fin] using this
  dsimp only [bfsM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x d
    rw [hd x d]
    exact ⟨fun ⟨_, hr, h⟩ ↦ ⟨hr, h⟩, fun ⟨hr, h⟩ ↦ ⟨by have := hlt_n x hr; omega, hr, h⟩⟩
  · intro e
    rw [he e]
    constructor
    · rintro ⟨u, w, hau, haw, hadj, hru, _, rfl⟩
      exact ⟨u, w, hau, haw, hadj, hru, rfl⟩
    · rintro ⟨u, w, hau, haw, hadj, hru, rfl⟩
      exact ⟨u, w, hau, haw, hadj, hru, hlt_n u hru, rfl⟩
  · calc
      (bfsLoopM A.adj allowed n 0 [s] dist₀ []).ret.2.length
          ≤ ∑ u ∈ Finset.univ.filter (fun u ↦ H.Reachable s u ∧ H.dist s u < n),
              (A.adj u).length := hlen
      _ ≤ ∑ u : Fin n, (A.adj u).length :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = 2 * G.edgeFinset.card := A.sum_adj_length_eq
  · have hsum_le :
        ∑ u ∈ Finset.univ.filter (fun u ↦ H.Reachable s u ∧ 0 ≤ H.dist s u ∧ H.dist s u < n),
          ((A.adj u).length + 1) ≤ 2 * G.edgeFinset.card + n := by
      calc
        ∑ u ∈ Finset.univ.filter (fun u ↦ H.Reachable s u ∧ 0 ≤ H.dist s u ∧ H.dist s u < n),
            ((A.adj u).length + 1)
            ≤ ∑ u : Fin n, ((A.adj u).length + 1) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = (∑ u : Fin n, (A.adj u).length) + ∑ _u : Fin n, 1 := Finset.sum_add_distrib
        _ = 2 * G.edgeFinset.card + n := by
              rw [A.sum_adj_length_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_one]
    change n + (bfsLoopM A.adj allowed n 0 [s] dist₀ []).time ≤ _
    have htime' : (bfsLoopM A.adj allowed n 0 [s] dist₀ []).time ≤
        n + ∑ u ∈ Finset.univ.filter (fun u ↦ H.Reachable s u ∧ 0 ≤ H.dist s u ∧ H.dist s u < n),
          ((A.adj u).length + 1) := htime
    omega

/-! ### Step 1: All-pairs shortest-path distance computation (`allPairsBfsM`) -/

/-- **Step 1 (`main.tex:169-172, 373-374`)**: Computes all-pairs shortest-path distances by running
BFS from every vertex `s : Fin n`. -/
def allPairsBfsM {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjListGraph G) :
    TimeM ℕ (Fin n → Fin n → ℕ) := do
  let rows ← mapTimeM (fun s ↦ do
    let (distOpt, _) ← bfsM A (fun _ ↦ true) s
    pure (fun x ↦ (distOpt x).getD 0)) (List.finRange n)
  pure fun s x ↦ (rows.getD s.val (fun _ ↦ 0)) x

theorem allPairsBfsM_ret {n : ℕ} {G : SimpleGraph (Fin n)}
    (A : AdjListGraph G) (s x : Fin n) :
    (allPairsBfsM A).ret s x = G.dist s x := by
  classical
  simp only [allPairsBfsM, TimeM.ret_bind, TimeM.ret_pure, ret_mapTimeM]
  have hlt : s.val < ((List.finRange n).map fun s ↦
      fun x ↦ ((bfsM A (fun _ ↦ true) s).ret.1 x).getD 0).length := by
    simp only [List.length_map, List.length_finRange, s.isLt]
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [List.getElem_map, List.getElem_finRange]
  change ((bfsM A (fun _ ↦ true) s).ret.1 x).getD 0 = G.dist s x
  obtain ⟨hd, _, _, _⟩ := bfsM_spec A (fun _ ↦ true) s rfl
  rw [restrictGraph_true] at hd
  cases hopt : (bfsM A (fun _ ↦ true) s).ret.1 x with
  | none =>
    simp only [Option.getD_none]
    have hnot : ¬G.Reachable s x := by
      intro hr
      have := (hd x (G.dist s x)).mpr ⟨hr, rfl⟩
      rw [hopt] at this
      cases this
    exact (SimpleGraph.dist_eq_zero_of_not_reachable hnot).symm
  | some d =>
    simp only [Option.getD_some]
    exact ((hd x d).mp hopt).2.symm

theorem allPairsBfsM_time_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjListGraph G) :
    (allPairsBfsM A).time ≤ n * (2 * G.edgeFinset.card + 3 * n) := by
  simp only [allPairsBfsM, TimeM.time_bind, TimeM.time_pure, add_zero, time_mapTimeM]
  have hterm : ∀ s : Fin n, (bfsM A (fun _ ↦ true) s).time ≤ 2 * G.edgeFinset.card + 3 * n :=
    fun s ↦ (bfsM_spec A (fun _ ↦ true) s rfl).2.2.2
  calc
    ((List.finRange n).map fun s ↦ (bfsM A (fun _ ↦ true) s).time).sum
        ≤ ((List.finRange n).map fun _ ↦ 2 * G.edgeFinset.card + 3 * n).sum := by
          rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
          exact Finset.sum_le_sum fun s _ ↦ hterm s
    _ = n * (2 * G.edgeFinset.card + 3 * n) := by
          rw [← Fin.sum_univ_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]

/-! ### Step 2: Multi-source modified BFS (`multiSourceReachM`) -/

/-- Accumulate modified-BFS hop-parent entries across a list of neighbor start vertices `ss` on
`G - v₁`. -/
def multiSourceLoopM {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjListGraph G) (v₁ : Fin n) :
    List (Fin n) → List (Fin n × ℕ × Fin n) → TimeM ℕ (List (Fin n × ℕ × Fin n))
  | [], acc => pure acc
  | s :: ss, acc => do
    let (_, ents) ← bfsM A (fun x ↦ decide (x ≠ v₁)) s
    let acc' ← appendTimeM ents acc
    multiSourceLoopM A v₁ ss acc'

/-- **Step 2 (`main.tex:174-205, 376-381`)**: Multi-source modified BFS for vertex `v₁`, running
modified BFS on `G - v₁` from every neighbor `s ∈ A.adj v₁`. -/
def multiSourceReachM {n : ℕ} {G : SimpleGraph (Fin n)} (A : AdjListGraph G) (v₁ : Fin n) :
    TimeM ℕ (List (Fin n × ℕ × Fin n)) :=
  multiSourceLoopM A v₁ (A.adj v₁) []

private theorem multiSourceLoopM_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjListGraph G) (v₁ : Fin n) (ss : List (Fin n)) (acc : List (Fin n × ℕ × Fin n))
    (hss : ∀ s ∈ ss, G.Adj v₁ s) :
    let res := (multiSourceLoopM A v₁ ss acc).ret
    (∀ e, e ∈ res ↔
      e ∈ acc ∨
      ∃ s ∈ ss, ∃ (hs : s ≠ v₁) (p w : Fin n) (hp : p ≠ v₁),
        w ≠ v₁ ∧ G.Adj p w ∧
        (deleteVertex G v₁).Reachable ⟨s, hs⟩ ⟨p, hp⟩ ∧
        e = (w, (deleteVertex G v₁).dist ⟨s, hs⟩ ⟨p, hp⟩ + 2, p)) ∧
    res.length ≤ acc.length + ss.length * (2 * G.edgeFinset.card) ∧
    (multiSourceLoopM A v₁ ss acc).time ≤
      ss.length * (4 * G.edgeFinset.card + 3 * n) := by
  induction ss generalizing acc with
  | nil =>
    refine ⟨fun e ↦ by simp only [multiSourceLoopM, TimeM.ret_pure, List.not_mem_nil, false_and,
      exists_false, or_false],
      by simp only [multiSourceLoopM, TimeM.ret_pure, List.length_nil, zero_mul, add_zero, le_refl],
      by simp only [multiSourceLoopM, TimeM.time_pure, List.length_nil, zero_mul, le_refl]⟩
  | cons s ss ih =>
    have hs_adj : G.Adj v₁ s := hss s List.mem_cons_self
    have hs_ne : s ≠ v₁ := (G.ne_of_adj hs_adj).symm
    have hs_allow : decide (s ≠ v₁) = true := decide_eq_true hs_ne
    obtain ⟨_, hbfs_ents, hbfs_len, hbfs_time⟩ := bfsM_spec A (fun x ↦ decide (x ≠ v₁)) s hs_allow
    set ents := (bfsM A (fun x ↦ decide (x ≠ v₁)) s).ret.2
    obtain ⟨ih_mem, ih_len, ih_time⟩ :=
      ih (ents ++ acc) (fun s' hs' ↦ hss s' (List.mem_cons_of_mem s hs'))
    dsimp only [multiSourceLoopM, TimeM.ret_bind, TimeM.time_bind]
    rw [ret_appendTimeM, time_appendTimeM]
    refine ⟨?_, ?_, ?_⟩
    · intro e
      rw [ih_mem e, List.mem_append, hbfs_ents e]
      constructor
      · rintro ((⟨p, w, hap, haw, hadj, hreach, rfl⟩ | hacc) |
          ⟨s', hs', hs'ne, p, w, hp, hw, hadj, hreach, rfl⟩)
        · have hp : p ≠ v₁ := of_decide_eq_true hap
          have hw : w ≠ v₁ := of_decide_eq_true haw
          have hr' := (restrictGraph_delete_reachable_iff G v₁ hs_ne hp).mp hreach
          have hd' := restrictGraph_delete_dist_eq G v₁ hs_ne hp
          exact Or.inr ⟨s, List.mem_cons_self, hs_ne, p, w, hp, hw, hadj, hr', by rw [hd']⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨s', List.mem_cons_of_mem s hs', hs'ne, p, w, hp, hw, hadj, hreach, rfl⟩
      · rintro (hacc | ⟨s', hs_mem, hs'ne, p, w, hp, hw, hadj, hreach, rfl⟩)
        · exact Or.inl (Or.inr hacc)
        · rcases List.mem_cons.mp hs_mem with rfl | hs'
          · have hr' := (restrictGraph_delete_reachable_iff G v₁ hs'ne hp).mpr hreach
            have hd' := restrictGraph_delete_dist_eq G v₁ hs'ne hp
            exact Or.inl (Or.inl ⟨p, w, decide_eq_true hp, decide_eq_true hw, hadj, hr',
              by rw [hd']⟩)
          · exact Or.inr ⟨s', hs', hs'ne, p, w, hp, hw, hadj, hreach, rfl⟩
    · change (multiSourceLoopM A v₁ ss (ents ++ acc)).ret.length ≤
        acc.length + (s :: ss).length * (2 * G.edgeFinset.card)
      simp only [List.length_append, List.length_cons] at ih_len ⊢
      have : (ss.length + 1) * (2 * G.edgeFinset.card) =
          ss.length * (2 * G.edgeFinset.card) + 2 * G.edgeFinset.card := by ring
      omega
    · simp only [List.length_cons]
      have : (ss.length + 1) * (4 * G.edgeFinset.card + 3 * n) =
          ss.length * (4 * G.edgeFinset.card + 3 * n) + (4 * G.edgeFinset.card + 3 * n) := by ring
      change (bfsM A (fun x ↦ decide (x ≠ v₁)) s).time +
        (ents.length + (multiSourceLoopM A v₁ ss (ents ++ acc)).time) ≤ _
      omega

theorem multiSourceReachM_mem_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    (A : AdjListGraph G) (v₁ w p : Fin n) (h : ℕ) :
    (w, h, p) ∈ (multiSourceReachM A v₁).ret ↔ p ∈ rsvpParentSet G v₁ w h := by
  classical
  obtain ⟨hmem, _, _⟩ :=
    multiSourceLoopM_spec A v₁ (A.adj v₁) [] (fun s hs ↦ (A.mem_adj_iff v₁ s).mp hs)
  rw [multiSourceReachM, hmem, mem_rsvpParentSet_iff]
  simp only [List.not_mem_nil, false_or]
  constructor
  · rintro ⟨s, hs, hsne, p', w', hp', hw', hadj, hreach, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact ⟨hw', hp', hadj, s, hsne, (A.mem_adj_iff v₁ s).mp hs, hreach, rfl⟩
  · rintro ⟨hw, hp, hadj, s, hsne, hsadj, hreach, hdist⟩
    exact ⟨s, (A.mem_adj_iff v₁ s).mpr hsadj, hsne, p, w, hp, hw, hadj, hreach, by rw [hdist]⟩

theorem multiSourceReachM_length_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjListGraph G) (v₁ : Fin n) :
    (multiSourceReachM A v₁).ret.length ≤ (A.adj v₁).length * (2 * G.edgeFinset.card) := by
  obtain ⟨_, hlen, _⟩ :=
    multiSourceLoopM_spec A v₁ (A.adj v₁) [] (fun s hs ↦ (A.mem_adj_iff v₁ s).mp hs)
  simpa only [multiSourceReachM, List.length_nil, zero_add] using hlen

theorem multiSourceReachM_time_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A : AdjListGraph G) (v₁ : Fin n) :
    (multiSourceReachM A v₁).time ≤
      (A.adj v₁).length * (4 * G.edgeFinset.card + 3 * n) :=
  (multiSourceLoopM_spec A v₁ (A.adj v₁) [] (fun s hs ↦ (A.mem_adj_iff v₁ s).mp hs)).2.2

end Papers.arxiv_2409_20157
