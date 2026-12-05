module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahar Diskin and Michael Krivelevich, "Components, large and small, are as they should be II:
supercritical percolation on regular graphs of constant degree", arXiv:2408.04599,
https://arxiv.org/abs/2408.04599 (IMRN, 2025, https://doi.org/10.1093/imrn/rnaf167). Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_04599/README.md. -/

public import Papers.arxiv_2408_04599.AdaptiveQuery

/-!
# Modified FIFO BFS Exploration Engine and Single-Stage Cluster-Size Bound

This module formalizes the modified breadth-first search (BFS) exploration algorithm of
Diskin–Krivelevich (`arXiv:2408.04599`) and its single-stage adaptive-query
probability upper bound:

1. **Modified FIFO BFS state machine**: `Papers.arxiv_2408_04599.BfsState`,
   `bfsInit`, `unqueriedNeighbors`, `popQueue`, `popExhausted`, `nextBfsEdge`, `bfsStep`,
   `bfsTrace`, `bfsRetainedTrace`, `genBfsStopTime`, `simulateUntilUnasked`, and their structural
   invariants (`BfsInv`).
2. **Single-stage BFS exploration and cluster-size bound**:
   `Papers.arxiv_2408_04599.bfsStopTime`, `bfsFinalState`, `bfsFinalS`,
   `bfsPolicy`, `bfs_final_S_eq_union_bondCluster`, `bfs_cut_edges_queried_false`,
   `bfs_true_queries_eq`, `bfs_total_queries_ge`,
   `measureReal_union_bondCluster_card_eq_le_prefix`, and
   `measureReal_union_bondCluster_card_eq_eq_zero`.

## Main declarations

- `Papers.arxiv_2408_04599.BfsState`,
  `Papers.arxiv_2408_04599.bfsInit`,
  `Papers.arxiv_2408_04599.unqueriedNeighbors`,
  `Papers.arxiv_2408_04599.popQueue`,
  `Papers.arxiv_2408_04599.popExhausted`,
  `Papers.arxiv_2408_04599.nextBfsEdge`,
  `Papers.arxiv_2408_04599.bfsStep`,
  `Papers.arxiv_2408_04599.bfsTrace`,
  `Papers.arxiv_2408_04599.bfsRetainedTrace`,
  `Papers.arxiv_2408_04599.genBfsStopTime`,
  `Papers.arxiv_2408_04599.simulateUntilUnasked`,
  `Papers.arxiv_2408_04599.BfsInv`.
- `Papers.arxiv_2408_04599.bfsStopTime`,
  `Papers.arxiv_2408_04599.bfsFinalState`,
  `Papers.arxiv_2408_04599.bfsFinalS`,
  `Papers.arxiv_2408_04599.bfsPolicy`,
  `Papers.arxiv_2408_04599.bfs_final_S_eq_union_bondCluster`,
  `Papers.arxiv_2408_04599.bfs_cut_edges_queried_false`,
  `Papers.arxiv_2408_04599.bfs_true_queries_eq`,
  `Papers.arxiv_2408_04599.bfs_total_queries_ge`,
  `Papers.arxiv_2408_04599.measureReal_union_bondCluster_card_eq_le_prefix`,
  `Papers.arxiv_2408_04599.measureReal_union_bondCluster_card_eq_eq_zero`,
  `Papers.arxiv_2408_04599.measureReal_union_bondCluster_card_eq_le_prefix_ite`.

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04599

open MeasureTheory ProbabilityTheory SimpleGraph

/-! ### Modified FIFO BFS Exploration Engine -/

section BfsEngine

/-- State `(S, Q, T, queried)` of the modified FIFO BFS exploration on a simple graph `H`. -/
@[ext] structure BfsState {V : Type*} (H : SimpleGraph V) where
  /-- Fully explored vertices. -/
  S : Finset V
  /-- Active FIFO queue of vertices currently being explored. -/
  Q : List V
  /-- Vertices not yet discovered. -/
  T : Finset V
  /-- Edges queried so far. -/
  queried : Finset H.edgeSet

section EngineDefs

section

variable {V : Type*} [Fintype V] [LinearOrder V] (H : SimpleGraph V)

/-- Raw initial BFS state `(∅, U.sort (· ≤ ·), Finset.univ \ U, ∅)` of the modified BFS
exploration. -/
def bfsInit (U : Finset V) : BfsState H where
  S := ∅; Q := U.sort (· ≤ ·); T := Finset.univ \ U; queried := ∅

@[simp, grind =] theorem bfsInit_S (U : Finset V) : (bfsInit H U).S = ∅ := rfl
@[simp, grind =] theorem bfsInit_Q (U : Finset V) : (bfsInit H U).Q = U.sort (· ≤ ·) := rfl
@[simp, grind =] theorem bfsInit_T (U : Finset V) : (bfsInit H U).T = Finset.univ \ U := rfl
@[simp, grind =] theorem bfsInit_queried (U : Finset V) : (bfsInit H U).queried = ∅ := rfl

end

section

variable {V : Type*} [LinearOrder V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Unqueried neighbors of `v` lying in `st.T`. -/
def unqueriedNeighbors (st : BfsState H) (v : V) : Finset V :=
  st.T.filter fun w ↦ if h : H.Adj v w then
    (⟨s(v, w), H.mem_edgeSet.mpr h⟩ : H.edgeSet) ∉ st.queried else False

/-- Definitional expansion of `unqueriedNeighbors`. -/
theorem unqueriedNeighbors_def (st : BfsState H) (v : V) :
    unqueriedNeighbors H st v =
      st.T.filter fun w ↦ if h : H.Adj v w then
        (⟨s(v, w), H.mem_edgeSet.mpr h⟩ : H.edgeSet) ∉ st.queried else False := rfl

/-- Pops any prefix of heads of `Q` having no unqueried neighbor in `T`, moving them into `S`. -/
def popQueue (S : Finset V) (Q : List V) (T : Finset V) (queried : Finset H.edgeSet) :
    BfsState H :=
  match Q with
  | [] => ⟨S, [], T, queried⟩
  | v :: rest =>
    if (T.filter fun w ↦ if h : H.Adj v w then
        (⟨s(v, w), H.mem_edgeSet.mpr h⟩ : H.edgeSet) ∉ queried else False).Nonempty then
      ⟨S, v :: rest, T, queried⟩
    else popQueue (insert v S) rest T queried

/-- Pops exhausted heads of `st.Q` into `st.S`. -/
def popExhausted (st : BfsState H) : BfsState H := popQueue H st.S st.Q st.T st.queried

/-- Definitional expansion of `popExhausted`. -/
theorem popExhausted_def (st : BfsState H) :
    popExhausted H st = popQueue H st.S st.Q st.T st.queried := rfl

/-- Selects the smallest unqueried neighbor `w ∈ st.T` of the head of `st.Q` and its edge. -/
def nextBfsEdge (st : BfsState H) : Option (V × H.edgeSet) :=
  match st.Q with
  | [] => none
  | v :: _ =>
    if hne : (unqueriedNeighbors H st v).Nonempty then
      let w := (unqueriedNeighbors H st v).min' hne
      if h : H.Adj v w then some (w, ⟨s(v, w), H.mem_edgeSet.mpr h⟩) else none
    else none

/-- Definitional expansion of `nextBfsEdge` when `st.Q = []`. -/
@[simp, grind =] theorem nextBfsEdge_nil {st : BfsState H} (hQ : st.Q = []) :
    nextBfsEdge H st = none := by
  simp [nextBfsEdge, hQ]

/-- Single query-and-pop BFS step governed by acceptance predicate `accept`. -/
def bfsStep (accept : BfsState H → H.edgeSet → Bool) (st : BfsState H) : BfsState H :=
  match nextBfsEdge H st with
  | none => st
  | some (w, e) =>
    if accept st e then popExhausted H ⟨st.S, st.Q ++ [w], st.T.erase w, insert e st.queried⟩
    else popExhausted H ⟨st.S, st.Q, st.T, insert e st.queried⟩

/-- Definitional expansion of `bfsStep`. -/
theorem bfsStep_def (accept : BfsState H → H.edgeSet → Bool) (st : BfsState H) :
    bfsStep H accept st =
      match nextBfsEdge H st with
      | none => st
      | some (w, e) =>
        if accept st e then popExhausted H ⟨st.S, st.Q ++ [w], st.T.erase w, insert e st.queried⟩
        else popExhausted H ⟨st.S, st.Q, st.T, insert e st.queried⟩ := rfl

end

section

variable {V : Type*} [Fintype V] [LinearOrder V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Full BFS trace starting from `popExhausted H (bfsInit H U)` under `accept`. -/
def bfsTrace (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) : ℕ → BfsState H
  | 0 => popExhausted H (bfsInit H U)
  | t + 1 => bfsStep H accept (bfsTrace U accept t)

theorem bfsTrace_zero (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) :
    bfsTrace H U accept 0 = popExhausted H (bfsInit H U) := rfl

theorem bfsTrace_succ (U : Finset V) (accept : BfsState H → H.edgeSet → Bool)
    (t : ℕ) :
    bfsTrace H U accept (t + 1) = bfsStep H accept (bfsTrace H U accept t) := rfl

/-- Set of edges accepted during the first `t` steps of `bfsTrace H U accept`. -/
def bfsRetainedTrace (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) :
    ℕ → Finset H.edgeSet
  | 0 => ∅
  | t + 1 =>
    let st := bfsTrace H U accept t
    match nextBfsEdge H st with
    | none => bfsRetainedTrace U accept t
    | some (_, e) =>
      if accept st e then insert e (bfsRetainedTrace U accept t) else bfsRetainedTrace U accept t

@[simp, grind =] theorem bfsRetainedTrace_zero (U : Finset V)
    (accept : BfsState H → H.edgeSet → Bool) :
    bfsRetainedTrace H U accept 0 = ∅ := rfl

@[simp, grind =] theorem bfsRetainedTrace_succ (U : Finset V)
    (accept : BfsState H → H.edgeSet → Bool) (t : ℕ) :
    bfsRetainedTrace H U accept (t + 1) =
      match nextBfsEdge H (bfsTrace H U accept t) with
      | none => bfsRetainedTrace H U accept t
      | some (_, e) =>
        if accept (bfsTrace H U accept t) e then insert e (bfsRetainedTrace H U accept t)
        else bfsRetainedTrace H U accept t := rfl

end

end EngineDefs

section EngineInvariants

theorem mem_unqueriedNeighbors_iff {V : Type*} [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (st : BfsState H) (v w : V) :
    w ∈ unqueriedNeighbors H st v ↔
      w ∈ st.T ∧ ∃ h : H.Adj v w, (⟨s(v, w), H.mem_edgeSet.mpr h⟩ : H.edgeSet) ∉ st.queried := by
  simp only [unqueriedNeighbors, Finset.mem_filter]
  refine ⟨fun ⟨hwT, h⟩ ↦ ?_, fun ⟨hwT, h, he⟩ ↦ ⟨hwT, by simp [h, he]⟩⟩
  by_cases hadj : H.Adj v w
  · simp only [hadj, ↓reduceDIte] at h; exact ⟨hwT, hadj, h⟩
  · simp [hadj] at h

theorem nextBfsEdge_eq_some_of_nonempty {V : Type*} [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {st : BfsState H} {v : V} {rest : List V}
    (hQ : st.Q = v :: rest) (hne : (unqueriedNeighbors H st v).Nonempty) :
    ∃ (w : V) (h : H.Adj v w),
      nextBfsEdge H st = some (w, ⟨s(v, w), H.mem_edgeSet.mpr h⟩) ∧
        w = (unqueriedNeighbors H st v).min' hne ∧ w ∈ st.T ∧
        (⟨s(v, w), H.mem_edgeSet.mpr h⟩ : H.edgeSet) ∉ st.queried := by
  obtain ⟨hwT, hadj, hnot⟩ := (mem_unqueriedNeighbors_iff st v _).mp (Finset.min'_mem _ hne)
  refine ⟨_, hadj, ?_, rfl, hwT, hnot⟩; simp [nextBfsEdge, hQ, hne, hadj]

theorem popQueue_queried {V : Type*} [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (S : Finset V) (Q : List V) (T : Finset V)
    (queried : Finset H.edgeSet) : (popQueue H S Q T queried).queried = queried := by
  induction Q generalizing S with
  | nil => rfl
  | cons v rest ih => rw [popQueue]; split_ifs; exacts [rfl, ih _]

theorem popQueue_S_union_Q {V : Type*} [LinearOrder V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (S : Finset V) (Q : List V) (T : Finset V)
    (queried : Finset H.edgeSet) :
    (popQueue H S Q T queried).S ∪ (popQueue H S Q T queried).Q.toFinset = S ∪ Q.toFinset := by
  induction Q generalizing S with
  | nil => rfl
  | cons v rest ih =>
    rw [popQueue]; split_ifs
    · rfl
    · rw [ih (insert v S)]; ext x
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]; tauto

theorem card_cutEdges_eq_filter_edgeSet {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) :
    (H.edgeFinset.filter fun e ↦ (∃ x ∈ e, x ∈ S) ∧ (∃ y ∈ e, y ∉ S)).card =
      (Finset.univ.filter fun e : H.edgeSet ↦
        (∃ x ∈ (e : Sym2 V), x ∈ S) ∧ (∃ y ∈ (e : Sym2 V), y ∉ S)).card := by
  refine Finset.card_bij (fun e he ↦ ⟨e, H.mem_edgeFinset.mp (Finset.mem_filter.mp he).1⟩)
    (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun e he ↦ ⟨e.1, Finset.mem_filter.mpr
      ⟨H.mem_edgeFinset.mpr e.2, (Finset.mem_filter.mp he).2⟩, Subtype.ext rfl⟩)

/-- Structural invariant maintained at every step of the modified FIFO BFS exploration. -/
structure BfsInv {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (U : Finset V)
    (st : BfsState H) (R : Finset H.edgeSet) : Prop where
  /-- The FIFO queue `st.Q` has no duplicate vertices. -/
  nodup : st.Q.Nodup
  /-- `st.S` and `st.Q` are disjoint. -/
  disjoint_SQ : Disjoint st.S st.Q.toFinset
  /-- `st.S` and `st.T` are disjoint. -/
  disjoint_ST : Disjoint st.S st.T
  /-- `st.Q` and `st.T` are disjoint. -/
  disjoint_QT : Disjoint st.Q.toFinset st.T
  /-- `st.S`, `st.Q`, and `st.T` partition all of `V`. -/
  union_eq_univ : st.S ∪ st.Q.toFinset ∪ st.T = Finset.univ
  /-- The seed set `U` is contained in `st.S ∪ st.Q`. -/
  U_sub : U ⊆ st.S ∪ st.Q.toFinset
  /-- Every edge between `st.S` and `st.T` has already been queried. -/
  queried_ST : ∀ x ∈ st.S, ∀ y ∈ st.T, ∀ h : H.Adj x y,
    (⟨s(x, y), H.mem_edgeSet.mpr h⟩ : H.edgeSet) ∈ st.queried
  /-- Every retained edge has been queried. -/
  retained_sub : R ⊆ st.queried
  /-- No retained edge has an endpoint in `st.T`. -/
  retained_no_T : ∀ e ∈ R, ∀ x ∈ (e : Sym2 V), x ∉ st.T
  /-- Each retained edge added one new vertex beyond `U`. -/
  card_retained : R.card = st.S.card + st.Q.length - U.card
  /-- Every vertex in `st.S ∪ st.Q` is reachable from `U` along retained edges. -/
  reach_retained : ∀ x ∈ st.S ∪ st.Q.toFinset,
    ∃ u ∈ U, (H.bondOpenGraph (fun e ↦ decide (e ∈ R))).Reachable u x

section

variable {V : Type*} [Fintype V] [LinearOrder V]

theorem bfsInit_inv (H : SimpleGraph V) (U : Finset V) : BfsInv H U (bfsInit H U) ∅ :=
  { nodup := Finset.sort_nodup _ _, disjoint_SQ := Finset.disjoint_empty_left _,
    disjoint_ST := Finset.disjoint_empty_left _,
    disjoint_QT := Finset.disjoint_left.mpr fun _ hx hxs ↦ by
      simp only [bfsInit, List.mem_toFinset, Finset.mem_sort, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hx hxs; exact hxs hx
    union_eq_univ := by ext x; simp [bfsInit]
    U_sub := fun _ hx ↦
      Finset.mem_union_right _ (List.mem_toFinset.mpr ((Finset.mem_sort _).mpr hx))
    queried_ST := fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)
    retained_sub := Finset.empty_subset _
    retained_no_T := fun _ he ↦ False.elim (Finset.notMem_empty _ he)
    card_retained := by simp [bfsInit, Finset.length_sort]
    reach_retained := fun x hx ↦ by
      simp only [bfsInit, Finset.empty_union, List.mem_toFinset, Finset.mem_sort] at hx
      exact ⟨x, hx, Reachable.refl x⟩ }

theorem popQueue_preserves {H : SimpleGraph V} [DecidableRel H.Adj]
    (U : Finset V) (S : Finset V) (Q : List V)
    (T : Finset V) (queried : Finset H.edgeSet) (R : Finset H.edgeSet)
    (hinv : BfsInv H U ⟨S, Q, T, queried⟩ R) :
    let st' := popQueue H S Q T queried
    BfsInv H U st' R ∧ st'.queried = queried ∧ st'.T = T ∧
      st'.S ∪ st'.Q.toFinset = S ∪ Q.toFinset ∧
      st'.S.card + st'.Q.length = S.card + Q.length ∧
      (∀ v rest, st'.Q = v :: rest → (unqueriedNeighbors H st' v).Nonempty) := by
  induction Q generalizing S with
  | nil => exact ⟨hinv, rfl, rfl, rfl, rfl, fun _ _ h ↦ by cases h⟩
  | cons v rest ih =>
    rw [popQueue]; split_ifs with hne
    · exact ⟨hinv, rfl, rfl, rfl, rfl, fun _ _ h ↦ by cases h; exact hne⟩
    · have hvS : v ∉ S := fun hv ↦
        Finset.disjoint_left.mp hinv.disjoint_SQ hv (List.mem_toFinset.mpr List.mem_cons_self)
      have hvT : v ∉ T := fun hv ↦
        Finset.disjoint_right.mp hinv.disjoint_QT hv (List.mem_toFinset.mpr List.mem_cons_self)
      have hnd := List.nodup_cons.mp hinv.nodup
      have hSQ' : Disjoint (insert v S) rest.toFinset := Finset.disjoint_insert_left.mpr
        ⟨fun hv ↦ hnd.1 (List.mem_toFinset.mp hv), hinv.disjoint_SQ.mono_right fun x hx ↦
          List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hx))⟩
      have hunion : insert v S ∪ rest.toFinset = S ∪ (v :: rest).toFinset := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
        tauto
      have hcard : (insert v S).card + rest.length = S.card + (v :: rest).length := by
        rw [Finset.card_insert_of_notMem hvS, List.length_cons]; omega
      have hqST' : ∀ x ∈ insert v S, ∀ y ∈ T, ∀ h : H.Adj x y,
          (⟨s(x, y), H.mem_edgeSet.mpr h⟩ : H.edgeSet) ∈ queried := fun x hx y hy h ↦
        (Finset.mem_insert.mp hx).elim (fun hxv ↦ by
          subst hxv; by_contra hnot; exact hne ⟨y, Finset.mem_filter.mpr ⟨hy, by simp [h, hnot]⟩⟩)
          (fun hxS ↦ hinv.queried_ST x hxS y hy h)
      have hinv' : BfsInv H U ⟨insert v S, rest, T, queried⟩ R :=
        { nodup := hnd.2, disjoint_SQ := hSQ',
          disjoint_ST := Finset.disjoint_insert_left.mpr ⟨hvT, hinv.disjoint_ST⟩,
          disjoint_QT := hinv.disjoint_QT.mono_left fun x hx ↦
            List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hx)),
          union_eq_univ := by rw [hunion]; exact hinv.union_eq_univ,
          U_sub := hunion ▸ hinv.U_sub, queried_ST := hqST', retained_sub := hinv.retained_sub,
          retained_no_T := hinv.retained_no_T,
          card_retained := by rw [hcard]; exact hinv.card_retained,
          reach_retained := fun x hx ↦ hinv.reach_retained x (hunion ▸ hx) }
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (insert v S) hinv'
      exact ⟨h1, h2, h3, h4.trans hunion, h5.trans hcard, h6⟩

theorem bfsStep_preserves {H : SimpleGraph V} [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool)
    {st : BfsState H} {R : Finset H.edgeSet} (hinv : BfsInv H U st R)
    (hred : ∀ v rest, st.Q = v :: rest → (unqueriedNeighbors H st v).Nonempty) :
    let st' := bfsStep H accept st
    let R' := match nextBfsEdge H st with
      | none => R | some (_, e) => if accept st e then insert e R else R
    BfsInv H U st' R' ∧
      (∀ v rest, st'.Q = v :: rest → (unqueriedNeighbors H st' v).Nonempty) ∧
      (st.Q = [] → st' = st ∧ R' = R) ∧ (st.Q ≠ [] → st'.queried.card = st.queried.card + 1) ∧
      (st.S.card + st.Q.length ≤ st'.S.card + st'.Q.length ∧
        st'.S.card + st'.Q.length ≤ st.S.card + st.Q.length + 1) := by
  cases hQ : st.Q with
  | nil =>
    have hnone : nextBfsEdge H st = none := by simp [nextBfsEdge, hQ]
    have hstep : bfsStep H accept st = st := by simp [bfsStep, hnone]
    dsimp only; rw [hstep, hnone]
    exact ⟨hinv, (fun _ _ h ↦ by rw [hQ] at h; cases h), fun _ ↦ ⟨rfl, rfl⟩,
      fun hne ↦ False.elim (hne rfl), ⟨by rw [hQ], by rw [hQ]; exact Nat.le_succ _⟩⟩
  | cons v rest =>
    obtain ⟨w, hadj, hnext, _, hwT, he_not_q⟩ :=
      nextBfsEdge_eq_some_of_nonempty hQ (hred v rest hQ)
    set e : H.edgeSet := ⟨s(v, w), H.mem_edgeSet.mpr hadj⟩
    have hv_mem_Q : v ∈ st.Q.toFinset := List.mem_toFinset.mpr (hQ ▸ List.mem_cons_self)
    have hv_not_T : v ∉ st.T := Finset.disjoint_left.mp hinv.disjoint_QT hv_mem_Q
    have hw_not_S : w ∉ st.S := Finset.disjoint_right.mp hinv.disjoint_ST hwT
    have hw_not_Q : w ∉ st.Q := fun hwQ ↦
      Finset.disjoint_left.mp hinv.disjoint_QT (List.mem_toFinset.mpr hwQ) hwT
    have he_not_R : e ∉ R := fun heR ↦ he_not_q (hinv.retained_sub heR)
    by_cases hacc : accept st e = true
    · have hstep : bfsStep H accept st =
          popQueue H st.S (st.Q ++ [w]) (st.T.erase w) (insert e st.queried) := by
        simp [bfsStep, hnext, hacc, popExhausted]
      have hunion_Q : (st.Q ++ [w]).toFinset = insert w st.Q.toFinset := by
        ext x; simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
        exact or_comm
      have hUle : U.card ≤ st.S.card + st.Q.length := by
        have h1 := Finset.card_le_card hinv.U_sub
        rwa [Finset.card_union_of_disjoint hinv.disjoint_SQ,
          List.toFinset_card_of_nodup hinv.nodup] at h1
      have hpre_inv : BfsInv H U ⟨st.S, st.Q ++ [w], st.T.erase w, insert e st.queried⟩
          (insert e R) :=
        { nodup := List.nodup_append.mpr ⟨hinv.nodup, List.nodup_singleton w,
            fun x hx y hy hxy ↦ by rw [List.mem_singleton.mp hy] at hxy; exact hw_not_Q (hxy ▸ hx)⟩
          disjoint_SQ := by
            rw [hunion_Q, Finset.disjoint_insert_right]; exact ⟨hw_not_S, hinv.disjoint_SQ⟩
          disjoint_ST := hinv.disjoint_ST.mono_right (Finset.erase_subset _ _)
          disjoint_QT := by
            rw [hunion_Q]; exact Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase w st.T,
              hinv.disjoint_QT.mono_right (Finset.erase_subset _ _)⟩
          union_eq_univ := by
            ext x; simp only [Finset.mem_union, hunion_Q, Finset.mem_insert, Finset.mem_erase,
              Finset.mem_univ, iff_true]
            have hx := hinv.union_eq_univ ▸ Finset.mem_univ x
            rcases Finset.mem_union.mp hx with h1 | h2
            · rcases Finset.mem_union.mp h1 with hS | hQt <;> tauto
            · tauto
          U_sub := by
            refine hinv.U_sub.trans ?_; dsimp only; rw [hunion_Q]
            exact Finset.union_subset Finset.subset_union_left
              ((Finset.subset_insert w st.Q.toFinset).trans Finset.subset_union_right)
          queried_ST := fun x hx y hy h ↦
            Finset.mem_insert_of_mem (hinv.queried_ST x hx y (Finset.mem_of_mem_erase hy) h)
          retained_sub := Finset.insert_subset_insert e hinv.retained_sub
          retained_no_T := fun e' he' x hx ↦ by
            rcases Finset.mem_insert.mp he' with rfl | he'R
            · simp only [e, Sym2.mem_iff] at hx; rcases hx with hxv | hxw
              · rw [hxv]; exact fun hm ↦ hv_not_T (Finset.mem_of_mem_erase hm)
              · rw [hxw]; exact Finset.notMem_erase w st.T
            · exact fun hm ↦ hinv.retained_no_T e' he'R x hx (Finset.mem_of_mem_erase hm)
          card_retained := by
            dsimp only; rw [Finset.card_insert_of_notMem he_not_R, hinv.card_retained,
              List.length_append, List.length_singleton]; omega
          reach_retained := fun x hx ↦ by
            have hmono : H.bondOpenGraph (fun e' ↦ decide (e' ∈ R)) ≤
                H.bondOpenGraph (fun e' ↦ decide (e' ∈ insert e R)) :=
              H.bondOpenGraph_mono fun e' ↦ by
                simp only [decide_eq_true_eq, Bool.le_iff_imp]; exact Finset.mem_insert_of_mem
            dsimp only at hx; rw [hunion_Q] at hx
            rcases Finset.mem_union.mp hx with hxS | hxQ
            · obtain ⟨u, hu, hr⟩ := hinv.reach_retained x (Finset.mem_union_left _ hxS)
              exact ⟨u, hu, Reachable.mono hmono hr⟩
            · rcases Finset.mem_insert.mp hxQ with hxw | hxQ'
              · rw [hxw]
                obtain ⟨u, hu, hr⟩ := hinv.reach_retained v (Finset.mem_union_right _ hv_mem_Q)
                exact ⟨u, hu, (Reachable.mono hmono hr).trans
                  (show (H.bondOpenGraph (fun e' ↦ decide (e' ∈ insert e R))).Adj v w from
                    ⟨hadj, by simp [e]⟩).reachable⟩
              · obtain ⟨u, hu, hr⟩ := hinv.reach_retained x (Finset.mem_union_right _ hxQ')
                exact ⟨u, hu, Reachable.mono hmono hr⟩ }
      obtain ⟨hinv', hq', _, _, hcard_SQ', hred'⟩ := popQueue_preserves U _ _ _ _ _ hpre_inv
      rw [← hstep] at hinv' hq' hcard_SQ' hred'
      simp only [hnext, hacc, ↓reduceIte]
      have hlen : (bfsStep H accept st).S.card + (bfsStep H accept st).Q.length =
          st.S.card + (v :: rest).length + 1 := by
        rw [hcard_SQ', List.length_append, List.length_singleton, hQ]; omega
      exact ⟨hinv', hred', fun hnil ↦ False.elim (List.cons_ne_nil v rest hnil),
        fun _ ↦ by rw [hq', Finset.card_insert_of_notMem he_not_q],
        by rw [hlen]; exact Nat.le_succ _, by omega⟩
    · have hacc_f : accept st e = false := Bool.eq_false_iff.mpr hacc
      have hstep : bfsStep H accept st = popQueue H st.S st.Q st.T (insert e st.queried) := by
        simp [bfsStep, hnext, hacc_f, popExhausted]
      have hpre_inv : BfsInv H U ⟨st.S, st.Q, st.T, insert e st.queried⟩ R :=
        { nodup := hinv.nodup, disjoint_SQ := hinv.disjoint_SQ, disjoint_ST := hinv.disjoint_ST,
          disjoint_QT := hinv.disjoint_QT, union_eq_univ := hinv.union_eq_univ, U_sub := hinv.U_sub,
          queried_ST := fun x hx y hy h ↦ Finset.mem_insert_of_mem (hinv.queried_ST x hx y hy h),
          retained_sub := hinv.retained_sub.trans (Finset.subset_insert _ _),
          retained_no_T := hinv.retained_no_T, card_retained := hinv.card_retained,
          reach_retained := hinv.reach_retained }
      obtain ⟨hinv', hq', _, _, hcard_SQ', hred'⟩ := popQueue_preserves U _ _ _ _ _ hpre_inv
      rw [← hstep] at hinv' hq' hcard_SQ' hred'
      simp only [hnext, hacc_f, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hinv', hred', fun hnil ↦ False.elim (List.cons_ne_nil v rest hnil),
        fun _ ↦ by rw [hq', Finset.card_insert_of_notMem he_not_q],
        by rw [hcard_SQ', hQ], by rw [hcard_SQ', hQ]; exact Nat.le_succ _⟩

theorem bfsTrace_inv (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) (t : ℕ) :
    BfsInv H U (bfsTrace H U accept t) (bfsRetainedTrace H U accept t) ∧
      (∀ v rest, (bfsTrace H U accept t).Q = v :: rest →
        (unqueriedNeighbors H (bfsTrace H U accept t) v).Nonempty) := by
  induction t with
  | zero =>
    obtain ⟨h1, _, _, _, _, h6⟩ := popQueue_preserves U _ _ _ _ _ (bfsInit_inv H U); exact ⟨h1, h6⟩
  | succ t ih => obtain ⟨h1, h2, _, _, _⟩ := bfsStep_preserves U accept ih.1 ih.2; exact ⟨h1, h2⟩

@[simp] theorem bfsTrace_zero_queried (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) :
    (bfsTrace H U accept 0).queried = ∅ := by
  simp [bfsTrace, popExhausted, popQueue_queried, bfsInit]

theorem bfsTrace_zero_card_SQ (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) :
    (bfsTrace H U accept 0).S.card + (bfsTrace H U accept 0).Q.length = U.card := by
  obtain ⟨_, _, _, _, hcard, _⟩ := popQueue_preserves U _ _ _ _ _ (bfsInit_inv H U)
  simpa [bfsTrace, popExhausted, bfsInit, Finset.length_sort] using hcard

theorem bfsTrace_const_after_stop (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool)
    {t : ℕ} (ht : (bfsTrace H U accept t).Q = []) :
    ∀ k, t ≤ k → bfsTrace H U accept k = bfsTrace H U accept t ∧
      bfsRetainedTrace H U accept k = bfsRetainedTrace H U accept t := by
  intro k htk; induction k with
  | zero => obtain rfl : t = 0 := Nat.eq_zero_of_le_zero htk; exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases eq_or_lt_of_le htk with rfl | hlt
    · exact ⟨rfl, rfl⟩
    · obtain ⟨hst, hR⟩ := ih (Nat.lt_succ_iff.mp hlt)
      have hnone_t : nextBfsEdge H (bfsTrace H U accept t) = none := by simp [nextBfsEdge, ht]
      refine ⟨?_, ?_⟩
      · change bfsStep H accept (bfsTrace H U accept k) = bfsTrace H U accept t
        rw [hst, bfsStep, hnone_t]
      · change (match nextBfsEdge H (bfsTrace H U accept k) with
          | none => bfsRetainedTrace H U accept k
          | some (_, e) => if accept _ e then insert e _ else _) = bfsRetainedTrace H U accept t
        rw [hst, hnone_t, hR]

theorem bfsTrace_queried_card_eq (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool)
    (t : ℕ) (ht : ∀ s < t, (bfsTrace H U accept s).Q ≠ []) :
    (bfsTrace H U accept t).queried.card = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨hinv, hred⟩ := bfsTrace_inv H U accept t
    rw [bfsTrace, (bfsStep_preserves U accept hinv hred).2.2.2.1 (ht t (Nat.lt_succ_self t)),
      ih fun s hs ↦ ht s (Nat.lt_succ_of_lt hs)]

theorem bfsTrace_queried_succ (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) (t : ℕ) {w : V} {e : H.edgeSet}
    (hnext : nextBfsEdge H (bfsTrace H U accept t) = some (w, e)) :
    (bfsTrace H U accept (t + 1)).queried = insert e (bfsTrace H U accept t).queried := by
  change (bfsStep H accept (bfsTrace H U accept t)).queried = _
  by_cases hacc : accept (bfsTrace H U accept t) e = true
  · simp [bfsStep, hnext, hacc, popExhausted, popQueue_queried]
  · have hf : accept (bfsTrace H U accept t) e = false := Bool.eq_false_iff.mpr hacc
    simp [bfsStep, hnext, hf, popExhausted, popQueue_queried]

/-- The modified BFS exploration queue becomes empty by step `Fintype.card H.edgeSet`. -/
theorem bfsTrace_terminates (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) :
    ∃ t ≤ Fintype.card H.edgeSet, (bfsTrace H U accept t).Q = [] := by
  refine ⟨Fintype.card H.edgeSet, le_rfl, ?_⟩
  by_contra hne
  have hall : ∀ s < Fintype.card H.edgeSet, (bfsTrace H U accept s).Q ≠ [] := fun s hs hnil ↦
    hne ((bfsTrace_const_after_stop H U accept hnil (Fintype.card H.edgeSet) hs.le).1 ▸ hnil)
  have huniv : (bfsTrace H U accept (Fintype.card H.edgeSet)).queried = Finset.univ :=
    Finset.eq_univ_of_card _ (bfsTrace_queried_card_eq H U accept (Fintype.card H.edgeSet) hall)
  cases hQ : (bfsTrace H U accept (Fintype.card H.edgeSet)).Q with
  | nil => exact hne hQ
  | cons v rest =>
    obtain ⟨w, hw⟩ := (bfsTrace_inv H U accept (Fintype.card H.edgeSet)).2 v rest hQ
    obtain ⟨_, _, hnot⟩ := (mem_unqueriedNeighbors_iff _ v w).mp hw
    exact hnot (huniv ▸ Finset.mem_univ _)

/-- Stopping time (number of edge queries until `Q = []`) of the general BFS trace. -/
noncomputable def genBfsStopTime (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) : ℕ := by
  classical exact Nat.find (bfsTrace_terminates H U accept)

theorem genBfsStopTime_spec (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) :
    (bfsTrace H U accept (genBfsStopTime H U accept)).Q = [] := by
  classical exact (Nat.find_spec (bfsTrace_terminates H U accept)).2

theorem genBfsStopTime_min (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool)
    {t : ℕ} (ht : t < genBfsStopTime H U accept) : (bfsTrace H U accept t).Q ≠ [] := by
  classical
  intro hnil
  exact Nat.find_min (bfsTrace_terminates H U accept) ht
    ⟨le_trans ht.le (Nat.find_spec (bfsTrace_terminates H U accept)).1, hnil⟩

theorem genBfsStopTime_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) :
    genBfsStopTime H U accept ≤ Fintype.card H.edgeSet := by
  classical exact (Nat.find_spec (bfsTrace_terminates H U accept)).1

theorem bfsTrace_queried_card_le_stop (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool)
    {t : ℕ} (ht : t ≤ genBfsStopTime H U accept) : (bfsTrace H U accept t).queried.card = t :=
  bfsTrace_queried_card_eq H U accept t fun _ hs ↦
    genBfsStopTime_min H U accept (lt_of_lt_of_le hs ht)

theorem bfsTrace_queried_mono (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) :
    Monotone (fun t ↦ (bfsTrace H U accept t).queried) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  obtain ⟨_, hred⟩ := bfsTrace_inv H U accept t
  cases hQ : (bfsTrace H U accept t).Q with
  | nil => rw [(bfsTrace_const_after_stop H U accept hQ (t + 1) (Nat.le_succ t)).1]
  | cons v rest =>
    obtain ⟨w, hadj, hnext, _, _, _⟩ := nextBfsEdge_eq_some_of_nonempty hQ (hred v rest hQ)
    rw [bfsTrace_queried_succ H U accept t hnext]; exact Finset.subset_insert _ _

theorem bfsTrace_SQ_card_mono {H : SimpleGraph V} [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) :
    Monotone (fun t ↦ (bfsTrace H U accept t).S.card + (bfsTrace H U accept t).Q.length) :=
  monotone_nat_of_le_succ fun t ↦ by
    obtain ⟨hinv, hred⟩ := bfsTrace_inv H U accept t
    exact (bfsStep_preserves U accept hinv hred).2.2.2.2.1

theorem bfsTrace_SQ_card_step_le {H : SimpleGraph V} [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) (t : ℕ) :
    (bfsTrace H U accept (t + 1)).S.card + (bfsTrace H U accept (t + 1)).Q.length ≤
      (bfsTrace H U accept t).S.card + (bfsTrace H U accept t).Q.length + 1 := by
  obtain ⟨hinv, hred⟩ := bfsTrace_inv H U accept t
  exact (bfsStep_preserves U accept hinv hred).2.2.2.2.2

theorem bfsStep_SQ_union_subset {H : SimpleGraph V} [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) (t : ℕ) :
    (bfsTrace H U accept (t + 1)).S ∪ (bfsTrace H U accept (t + 1)).Q.toFinset =
      match nextBfsEdge H (bfsTrace H U accept t) with
      | none => (bfsTrace H U accept t).S ∪ (bfsTrace H U accept t).Q.toFinset
      | some (w, e) =>
        if accept (bfsTrace H U accept t) e then
          insert w ((bfsTrace H U accept t).S ∪ (bfsTrace H U accept t).Q.toFinset)
        else (bfsTrace H U accept t).S ∪ (bfsTrace H U accept t).Q.toFinset := by
  obtain ⟨_, hred⟩ := bfsTrace_inv H U accept t
  cases hQ : (bfsTrace H U accept t).Q with
  | nil =>
    have hnone : nextBfsEdge H (bfsTrace H U accept t) = none := by simp [nextBfsEdge, hQ]
    rw [hnone, (bfsTrace_const_after_stop H U accept hQ (t + 1) (Nat.le_succ t)).1, hQ]
  | cons u rest =>
    obtain ⟨w, hadj, hnext, _, _, _⟩ := nextBfsEdge_eq_some_of_nonempty hQ (hred u rest hQ)
    set e : H.edgeSet := ⟨s(u, w), H.mem_edgeSet.mpr hadj⟩
    change (bfsStep H accept (bfsTrace H U accept t)).S ∪
      (bfsStep H accept (bfsTrace H U accept t)).Q.toFinset = _
    rw [hnext]
    by_cases hacc : accept (bfsTrace H U accept t) e = true
    · simp only [bfsStep, hnext, hacc, ↓reduceIte, popExhausted, popQueue_S_union_Q]
      rw [hQ]; ext x; simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_insert,
        List.mem_append, List.mem_singleton]; tauto
    · have hf : accept (bfsTrace H U accept t) e = false := Bool.eq_false_iff.mpr hacc
      simp only [bfsStep, hnext, hf, Bool.false_eq_true, ↓reduceIte, popExhausted,
        popQueue_S_union_Q]; rw [hQ]

theorem bfsTrace_exists_query_step {H : SimpleGraph V} [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) {e : H.edgeSet} :
    ∀ t, e ∈ (bfsTrace H U accept t).queried →
      ∃ s < t, ∃ w, nextBfsEdge H (bfsTrace H U accept s) = some (w, e) := by
  intro t ht; induction t with
  | zero => rw [bfsTrace_zero_queried] at ht; exact False.elim (Finset.notMem_empty _ ht)
  | succ t ih =>
    by_cases hprev : e ∈ (bfsTrace H U accept t).queried
    · obtain ⟨s, hs, w, hw⟩ := ih hprev; exact ⟨s, Nat.lt_succ_of_lt hs, w, hw⟩
    · cases hnext : nextBfsEdge H (bfsTrace H U accept t) with
      | none =>
        have hstep_eq : bfsTrace H U accept (t + 1) = bfsTrace H U accept t := by
          change bfsStep H accept _ = _; simp [bfsStep, hnext]
        rw [hstep_eq] at ht; exact False.elim (hprev ht)
      | some p =>
        rcases p with ⟨w, e'⟩
        rw [bfsTrace_queried_succ H U accept t hnext, Finset.mem_insert] at ht
        rcases ht with rfl | ht'
        · exact ⟨t, Nat.lt_succ_self t, w, hnext⟩
        · exact False.elim (hprev ht')

theorem bfsRetainedTrace_mono {H : SimpleGraph V} [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) :
    Monotone (bfsRetainedTrace H U accept) := by
  refine monotone_nat_of_le_succ fun t e he ↦ ?_
  simp only [bfsRetainedTrace_succ]
  cases nextBfsEdge H (bfsTrace H U accept t) with
  | none => exact he
  | some p => rcases p with ⟨w, e'⟩; dsimp only; split_ifs <;> simp [he]

theorem mem_of_walk_closed {W : Type*} {G : SimpleGraph W} {S : Finset W}
    (hclosed : ∀ x ∈ S, ∀ y ∉ S, ¬ G.Adj x y) :
    ∀ {u x : W}, G.Walk u x → u ∈ S → x ∈ S
  | _, _, .nil, hu => hu
  | a, _, .cons hadj q, ha =>
    mem_of_walk_closed hclosed q (by_contra fun hb ↦ hclosed a ha _ hb hadj)

/-! #### Simulation-with-Budget Policy Constructor -/

/-- Runs the BFS state machine from `st` using only edge answers in `asked`, returning the
first unqueried edge outside `asked` (or `fallback` if BFS finishes within `asked`). -/
def simulateUntilUnasked (H : SimpleGraph V) [DecidableRel H.Adj]
    (asked : Finset H.edgeSet) (accept : BfsState H → H.edgeSet → Bool)
    (fallback : H.edgeSet) : ℕ → BfsState H → H.edgeSet
  | 0, _ => fallback
  | n + 1, st =>
    match nextBfsEdge H st with
    | none => fallback
    | some (w, e) =>
      if e ∈ asked then
        let st' :=
          if accept st e then
            popExhausted H ⟨st.S, st.Q ++ [w], st.T.erase w, insert e st.queried⟩
          else popExhausted H ⟨st.S, st.Q, st.T, insert e st.queried⟩
        simulateUntilUnasked H asked accept fallback n st'
      else e

omit [Fintype V] in
/-- `simulateUntilUnasked` always produces an edge outside `asked` whenever `fallback ∉ asked`. -/
theorem simulateUntilUnasked_not_mem {H : SimpleGraph V} [DecidableRel H.Adj]
    {asked : Finset H.edgeSet}
    (accept : BfsState H → H.edgeSet → Bool) {fallback : H.edgeSet} (hfb : fallback ∉ asked) :
    ∀ n (st : BfsState H), simulateUntilUnasked H asked accept fallback n st ∉ asked
  | 0, _ => hfb
  | n + 1, st => by
    simp only [simulateUntilUnasked]
    cases nextBfsEdge H st with
    | none => exact hfb
    | some p =>
      rcases p with ⟨w, e⟩; dsimp only
      split_ifs with he <;> first | exact simulateUntilUnasked_not_mem accept hfb n _ | exact he

omit [Fintype V] in
/-- `simulateUntilUnasked` depends only on `accept st e` for `e ∈ asked`. -/
theorem simulateUntilUnasked_congr {H : SimpleGraph V} [DecidableRel H.Adj]
    {asked : Finset H.edgeSet}
    {a₁ a₂ : BfsState H → H.edgeSet → Bool}
    (hcongr : ∀ st e, e ∈ asked → a₁ st e = a₂ st e) (fallback : H.edgeSet) :
    ∀ n st, simulateUntilUnasked H asked a₁ fallback n st =
      simulateUntilUnasked H asked a₂ fallback n st
  | 0, _ => rfl
  | n + 1, st => by
    simp only [simulateUntilUnasked]
    cases nextBfsEdge H st with
    | none => rfl
    | some p =>
      rcases p with ⟨w, e⟩; by_cases he : e ∈ asked
      · simp only [he, ↓reduceIte, hcongr st e he]
        exact simulateUntilUnasked_congr hcongr fallback n _
      · simp only [he, ↓reduceIte]

private lemma simulateUntilUnasked_eq_nextBfsEdge (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) (fallback : H.edgeSet) (k : ℕ) :
    ∀ n j, j ≤ k →
      ((bfsTrace H U accept k).queried \ (bfsTrace H U accept j).queried).card < n →
      simulateUntilUnasked H (bfsTrace H U accept k).queried accept fallback n
          (bfsTrace H U accept j) =
        match nextBfsEdge H (bfsTrace H U accept k) with
        | none => fallback | some (_, e) => e
  | 0, _, _, hlt => False.elim (Nat.not_lt_zero _ hlt)
  | n + 1, j, hjk, hlt => by
    simp only [simulateUntilUnasked]
    obtain ⟨_, hred⟩ := bfsTrace_inv H U accept j
    cases hQ : (bfsTrace H U accept j).Q with
    | nil =>
      have hconst := (bfsTrace_const_after_stop H U accept hQ k hjk).1
      have hnone : nextBfsEdge H (bfsTrace H U accept j) = none := by simp [nextBfsEdge, hQ]
      rw [hnone, hconst, hnone]
    | cons v rest =>
      obtain ⟨w, hadj, hnext, _, _, hnot_q⟩ := nextBfsEdge_eq_some_of_nonempty hQ (hred v rest hQ)
      set e : H.edgeSet := ⟨s(v, w), H.mem_edgeSet.mpr hadj⟩
      rw [hnext]
      rcases eq_or_lt_of_le hjk with rfl | hjlt
      · simp only [hnot_q, ↓reduceIte, hnext]
      · have hq_succ := bfsTrace_queried_succ H U accept j hnext
        have he_k : e ∈ (bfsTrace H U accept k).queried :=
          bfsTrace_queried_mono H U accept (Nat.succ_le_of_lt hjlt)
            (by change e ∈ (bfsTrace H U accept (j + 1)).queried
                rw [hq_succ]; exact Finset.mem_insert_self _ _)
        simp only [he_k, ↓reduceIte]
        have hstep_eq :
            (if accept (bfsTrace H U accept j) e = true then
              popExhausted H ⟨(bfsTrace H U accept j).S, v :: rest ++ [w],
                (bfsTrace H U accept j).T.erase w, insert e (bfsTrace H U accept j).queried⟩
            else
              popExhausted H ⟨(bfsTrace H U accept j).S, v :: rest,
                (bfsTrace H U accept j).T, insert e (bfsTrace H U accept j).queried⟩) =
              bfsTrace H U accept (j + 1) := by
          rw [← hQ]; change _ = bfsStep H accept (bfsTrace H U accept j); simp [bfsStep, hnext]
        rw [hstep_eq]
        have he_sdiff : e ∈ (bfsTrace H U accept k).queried \ (bfsTrace H U accept j).queried :=
          Finset.mem_sdiff.mpr ⟨he_k, hnot_q⟩
        have hpos : 0 < ((bfsTrace H U accept k).queried \ (bfsTrace H U accept j).queried).card :=
          Finset.card_pos.mpr ⟨e, he_sdiff⟩
        have hsdiff :
            (bfsTrace H U accept k).queried \ (bfsTrace H U accept (j + 1)).queried =
              ((bfsTrace H U accept k).queried \ (bfsTrace H U accept j).queried).erase e := by
          rw [hq_succ]; ext x; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
        have hcard_drop :
            ((bfsTrace H U accept k).queried \ (bfsTrace H U accept (j + 1)).queried).card < n := by
          rw [hsdiff, Finset.card_erase_of_mem he_sdiff]; omega
        exact simulateUntilUnasked_eq_nextBfsEdge H U accept fallback k n (j + 1) hjlt hcard_drop

theorem simulateUntilUnasked_bfsTrace_start (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) (accept : BfsState H → H.edgeSet → Bool) (fallback : H.edgeSet) {k : ℕ}
    {w : V} {e : H.edgeSet} (hnext : nextBfsEdge H (bfsTrace H U accept k) = some (w, e)) :
    simulateUntilUnasked H (bfsTrace H U accept k).queried accept fallback
      ((bfsTrace H U accept k).queried.card + 1) (popExhausted H (bfsInit H U)) = e := by
  have hq0 := bfsTrace_zero_queried H U accept
  have hcard0 : ((bfsTrace H U accept k).queried \ (bfsTrace H U accept 0).queried).card <
      (bfsTrace H U accept k).queried.card + 1 := by
    rw [hq0, Finset.sdiff_empty]; exact Nat.lt_succ_self _
  have heq := simulateUntilUnasked_eq_nextBfsEdge H U accept fallback k
    ((bfsTrace H U accept k).queried.card + 1) 0 (Nat.zero_le k) hcard0
  rw [hnext] at heq; exact heq

end

end EngineInvariants

end BfsEngine

/-! ### Single-Stage Modified FIFO BFS and Cluster-Size Bound -/

section SingleStageBfs

section Ordered

variable {V : Type*} [Fintype V] [LinearOrder V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Stopping time of the single-stage modified FIFO BFS started from `U` under `ω`. -/
noncomputable def bfsStopTime (U : Finset V) (ω : H.edgeSet → Bool) : ℕ :=
  genBfsStopTime H U (fun _ e ↦ ω e)

/-- State of the modified BFS at termination (`Q = []`). -/
noncomputable def bfsFinalState (U : Finset V) (ω : H.edgeSet → Bool) : BfsState H :=
  bfsTrace H U (fun _ e ↦ ω e) (bfsStopTime H U ω)

/-- Final explored vertex set `S` at termination of the modified BFS. -/
noncomputable def bfsFinalS (U : Finset V) (ω : H.edgeSet → Bool) : Finset V :=
  (bfsFinalState H U ω).S

/-- Adaptive query policy corresponding to the single-stage modified FIFO BFS from `U`. -/
noncomputable def bfsPolicy (U : Finset V) [Nonempty H.edgeSet] :
    AdaptiveQueryPolicy H.edgeSet where
  chooseEdge asked ω :=
    simulateUntilUnasked H asked (fun _ e ↦ ω e) (defaultUnaskedEdge asked)
      (asked.card + 1) (popExhausted H (bfsInit H U))
  chooseEdge_congr _ _ _ h := simulateUntilUnasked_congr (fun _ e he ↦ h e he) _ _ _
  chooseEdge_not_mem _ _ hne := simulateUntilUnasked_not_mem _ (defaultUnaskedEdge_not_mem hne) _ _

variable {H}

private lemma askedSeq_bfsPolicy_eq (U : Finset V) [Nonempty H.edgeSet] (ω : H.edgeSet → Bool) :
    ∀ k ≤ bfsStopTime H U ω,
      askedSeq (bfsPolicy H U) ω k = (bfsTrace H U (fun _ e ↦ ω e) k).queried
  | 0, _ => by simp
  | k + 1, hk => by
    have hk_lt : k < bfsStopTime H U ω := hk
    have hih := askedSeq_bfsPolicy_eq U ω k hk_lt.le
    have hQ_ne := genBfsStopTime_min H U (fun _ e ↦ ω e) hk_lt
    obtain ⟨_, hred⟩ := bfsTrace_inv H U (fun _ e ↦ ω e) k
    cases hQ : (bfsTrace H U (fun _ e ↦ ω e) k).Q with
    | nil => exact False.elim (hQ_ne hQ)
    | cons v rest =>
      obtain ⟨w, hadj, hnext, _, _, _⟩ := nextBfsEdge_eq_some_of_nonempty hQ (hred v rest hQ)
      set e : H.edgeSet := ⟨s(v, w), H.mem_edgeSet.mpr hadj⟩
      have hsim : (bfsPolicy H U).chooseEdge (askedSeq (bfsPolicy H U) ω k) ω = e := by
        change simulateUntilUnasked H (askedSeq (bfsPolicy H U) ω k) (fun _ e ↦ ω e) _ _ _ = e
        rw [hih]; exact simulateUntilUnasked_bfsTrace_start H U (fun _ e ↦ ω e) _ hnext
      rw [askedSeq_succ, hsim, hih, bfsTrace_queried_succ H U (fun _ e ↦ ω e) k hnext]

private lemma bfsRetainedTrace_eq_filter (U : Finset V) (ω : H.edgeSet → Bool) (t : ℕ) :
    bfsRetainedTrace H U (fun _ e ↦ ω e) t =
      (bfsTrace H U (fun _ e ↦ ω e) t).queried.filter fun e ↦ ω e = true := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨_, hred⟩ := bfsTrace_inv H U (fun _ e ↦ ω e) t
    cases hQ : (bfsTrace H U (fun _ e ↦ ω e) t).Q with
    | nil =>
      have hconst := bfsTrace_const_after_stop H U (fun _ e ↦ ω e) hQ (t + 1) (Nat.le_succ t)
      rw [hconst.1, hconst.2, ih]
    | cons v rest =>
      obtain ⟨w, hadj, hnext, _, _, _⟩ := nextBfsEdge_eq_some_of_nonempty hQ (hred v rest hQ)
      set e : H.edgeSet := ⟨s(v, w), H.mem_edgeSet.mpr hadj⟩
      rw [bfsRetainedTrace_succ, hnext, ih, bfsTrace_queried_succ H U (fun _ e ↦ ω e) t hnext]
      by_cases hω : ω e = true <;> simp [hω, Finset.filter_insert]

/-- At every step `t`, every `H`-edge between `S` and `T` has been queried and answered `false`. -/
theorem bfs_cut_edges_queried_false_at (U : Finset V) (ω : H.edgeSet → Bool) (t : ℕ)
    {x y : V} (hx : x ∈ (bfsTrace H U (fun _ e ↦ ω e) t).S)
    (hy : y ∈ (bfsTrace H U (fun _ e ↦ ω e) t).T) (h : H.Adj x y) :
    (⟨s(x, y), H.mem_edgeSet.mpr h⟩ : H.edgeSet) ∈ (bfsTrace H U (fun _ e ↦ ω e) t).queried ∧
      ω ⟨s(x, y), H.mem_edgeSet.mpr h⟩ = false := by
  have hinv := (bfsTrace_inv H U (fun _ e ↦ ω e) t).1
  have hmem := hinv.queried_ST x hx y hy h
  refine ⟨hmem, Bool.eq_false_iff.mpr fun htrue ↦ ?_⟩
  have hret : (⟨s(x, y), H.mem_edgeSet.mpr h⟩ : H.edgeSet) ∈
      bfsRetainedTrace H U (fun _ e ↦ ω e) t := by
    rw [bfsRetainedTrace_eq_filter]; exact Finset.mem_filter.mpr ⟨hmem, htrue⟩
  exact hinv.retained_no_T _ hret y (by simp) hy

/-- At termination of the modified BFS, every `H`-edge between `bfsFinalS` and its complement has
been queried and answered `false`. -/
theorem bfs_cut_edges_queried_false (U : Finset V) (ω : H.edgeSet → Bool)
    {x y : V} (hx : x ∈ bfsFinalS H U ω) (hy : y ∉ bfsFinalS H U ω) (h : H.Adj x y) :
    (⟨s(x, y), H.mem_edgeSet.mpr h⟩ : H.edgeSet) ∈ (bfsFinalState H U ω).queried ∧
      ω ⟨s(x, y), H.mem_edgeSet.mpr h⟩ = false := by
  have hinv := (bfsTrace_inv H U (fun _ e ↦ ω e) (bfsStopTime H U ω)).1
  have hQ : (bfsFinalState H U ω).Q = [] := genBfsStopTime_spec H U (fun _ e ↦ ω e)
  have hyT : y ∈ (bfsFinalState H U ω).T := by
    have huniv := hinv.union_eq_univ ▸ Finset.mem_univ y
    change y ∈ (bfsFinalState H U ω).S ∪ (bfsFinalState H U ω).Q.toFinset ∪
      (bfsFinalState H U ω).T at huniv
    rw [hQ] at huniv; simp only [List.toFinset_nil, Finset.union_empty, Finset.mem_union] at huniv
    exact huniv.resolve_left hy
  exact bfs_cut_edges_queried_false_at U ω (bfsStopTime H U ω) hx hyT h

/-- At termination, `bfsFinalS H U ω` equals the union of open bond clusters of vertices in `U`. -/
theorem bfs_final_S_eq_union_bondCluster (U : Finset V) (ω : H.edgeSet → Bool) :
    (bfsFinalS H U ω : Set V) = ⋃ u ∈ U, H.bondCluster ω u := by
  have hinv := (bfsTrace_inv H U (fun _ e ↦ ω e) (bfsStopTime H U ω)).1
  have hQ : (bfsFinalState H U ω).Q = [] := genBfsStopTime_spec H U (fun _ e ↦ ω e)
  ext x; simp only [Finset.mem_coe, Set.mem_iUnion, mem_bondCluster, exists_prop]
  constructor
  · intro hx
    obtain ⟨u, hu, hr⟩ := hinv.reach_retained x (Finset.mem_union_left _ hx)
    refine ⟨u, hu, Reachable.mono (H.bondOpenGraph_mono fun e ↦ ?_) hr⟩
    simp only [decide_eq_true_eq, Bool.le_iff_imp]
    rw [bfsRetainedTrace_eq_filter]; exact fun he ↦ (Finset.mem_filter.mp he).2
  · rintro ⟨u, hu, ⟨p⟩⟩
    have huS : u ∈ bfsFinalS H U ω := by
      have hu' := hinv.U_sub hu
      change u ∈ (bfsFinalState H U ω).S ∪ (bfsFinalState H U ω).Q.toFinset at hu'
      rw [hQ] at hu'; simpa [bfsFinalS] using hu'
    refine mem_of_walk_closed (fun a ha b hb hadj ↦ ?_) p huS
    rcases (bondOpenGraph_adj H ω a b).mp hadj with ⟨hH, hω⟩
    have hfalse := (bfs_cut_edges_queried_false U ω ha hb hH).2; simp [hω] at hfalse

/-- Every open edge in `H.bondOpenGraph ω` with one endpoint in `bfsFinalS H U ω` stays in
`bfsFinalS H U ω`. -/
theorem bfs_bondOpenGraph_closed_on_final_S (U : Finset V) (ω : H.edgeSet → Bool)
    {x y : V} (hx : x ∈ bfsFinalS H U ω) (hadj : (H.bondOpenGraph ω).Adj x y) :
    y ∈ bfsFinalS H U ω := by
  by_contra hy
  rcases (H.bondOpenGraph_adj ω x y).mp hadj with ⟨hH, hω⟩
  have hfalse := (bfs_cut_edges_queried_false U ω hx hy hH).2; simp [hω] at hfalse

/-- The number of `true` queries before BFS termination equals `bfsFinalS.card - U.card`. -/
theorem bfs_true_queries_eq (U : Finset V) (ω : H.edgeSet → Bool) :
    ((bfsFinalState H U ω).queried.filter fun e ↦ ω e = true).card =
      (bfsFinalS H U ω).card - U.card := by
  dsimp only [bfsFinalState, bfsFinalS, bfsStopTime]
  have hinv := (bfsTrace_inv H U (fun _ e ↦ ω e) (genBfsStopTime H U (fun _ e ↦ ω e))).1
  have hQ := genBfsStopTime_spec H U (fun _ e ↦ ω e)
  rw [← bfsRetainedTrace_eq_filter]
  have hc := hinv.card_retained
  rw [hQ] at hc; simpa using hc

/-- In terms of extracted bits of `bfsPolicy H U`, the number of `true` queries before
`bfsStopTime H U ω` equals `bfsFinalS.card - U.card`. -/
theorem bfs_true_queries_eq_extractBits (U : Finset V) [Nonempty H.edgeSet]
    (ω : H.edgeSet → Bool) :
    (Finset.univ.filter fun t : Fin (Fintype.card H.edgeSet) ↦
        t.1 < bfsStopTime H U ω ∧ extractBits (bfsPolicy H U) ω t = true).card =
      (bfsFinalS H U ω).card - U.card := by
  rw [← bfs_true_queries_eq U ω]
  refine Finset.card_bij (fun t _ ↦ querySeq (bfsPolicy H U) ω t) ?_
    (fun _ _ _ _ heq ↦ querySeq_injective (bfsPolicy H U) ω heq) ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    have hm : querySeq (bfsPolicy H U) ω t ∈ askedSeq (bfsPolicy H U) ω (t.1 + 1) :=
      Finset.mem_insert_self _ _
    rw [askedSeq_bfsPolicy_eq U ω (t.1 + 1) ht.1] at hm
    exact ⟨bfsTrace_queried_mono H U (fun _ e ↦ ω e) ht.1 hm, ht.2⟩
  · intro e he
    simp only [Finset.mem_filter] at he
    have he_asked : e ∈ askedSeq (bfsPolicy H U) ω (bfsStopTime H U ω) := by
      rw [askedSeq_bfsPolicy_eq U ω (bfsStopTime H U ω) le_rfl]; exact he.1
    have hex : ∀ m, e ∈ askedSeq (bfsPolicy H U) ω m →
        ∃ k < m, e = (bfsPolicy H U).chooseEdge (askedSeq (bfsPolicy H U) ω k) ω := by
      intro m hm; induction m with
      | zero => simp at hm
      | succ n ih =>
        rw [askedSeq_succ, Finset.mem_insert] at hm
        rcases hm with rfl | hprev
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
        · obtain ⟨k, hk, heq⟩ := ih hprev; exact ⟨k, Nat.lt_succ_of_lt hk, heq⟩
    obtain ⟨k, hk, rfl⟩ := hex _ he_asked
    have hk_lt : k < Fintype.card H.edgeSet :=
      lt_of_lt_of_le hk (genBfsStopTime_le H U (fun _ e ↦ ω e))
    exact ⟨⟨k, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, he.2⟩, rfl⟩

/-- The stopping time is at least the number of cut edges across `bfsFinalS` plus
`bfsFinalS.card - U.card`. -/
theorem bfs_total_queries_ge (U : Finset V) (ω : H.edgeSet → Bool) :
    (H.edgeFinset.filter fun e ↦
        (∃ x ∈ e, x ∈ bfsFinalS H U ω) ∧ (∃ y ∈ e, y ∉ bfsFinalS H U ω)).card +
      ((bfsFinalS H U ω).card - U.card) ≤ bfsStopTime H U ω := by
  rw [card_cutEdges_eq_filter_edgeSet H (bfsFinalS H U ω)]
  have hcard_stop : (bfsFinalState H U ω).queried.card = bfsStopTime H U ω :=
    bfsTrace_queried_card_le_stop H U (fun _ e ↦ ω e) (le_refl (bfsStopTime H U ω))
  have hpart := Finset.card_filter_add_card_filter_not (s := (bfsFinalState H U ω).queried)
    (p := fun e ↦ ω e = true)
  rw [← hcard_stop, ← hpart, ← bfs_true_queries_eq U ω]
  conv_lhs => rw [add_comm]
  refine Nat.add_le_add_left (Finset.card_le_card fun e he ↦ ?_) _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  rcases he with ⟨⟨x, hx_e, hx_S⟩, ⟨y, hy_e, hy_S⟩⟩
  have he_eq : (e : Sym2 V) = s(x, y) := by
    have hxy : x ≠ y := fun heq ↦ hy_S (heq ▸ hx_S)
    exact (Sym2.mem_and_mem_iff hxy).mp ⟨hx_e, hy_e⟩
  have hadj : H.Adj x y := by rw [← mem_edgeSet, ← he_eq]; exact e.2
  obtain ⟨hq, hf⟩ := bfs_cut_edges_queried_false U ω hx_S hy_S hadj
  have hsub : (⟨s(x, y), H.mem_edgeSet.mpr hadj⟩ : H.edgeSet) = e := Subtype.ext he_eq.symm
  rw [hsub] at hq hf
  exact ⟨hq, by simp [hf]⟩

private lemma measureReal_union_bondCluster_card_eq_eq_zero_ordered (p : unitInterval)
    (U : Finset V) {s M : ℕ}
    (hcut : ∀ S : Finset V, S.card = s →
      M ≤ (H.edgeFinset.filter fun e ↦ (∃ x ∈ e, x ∈ S) ∧ (∃ y ∈ e, y ∉ S)).card)
    (hlt : Fintype.card H.edgeSet < M + (s - U.card)) :
    (H.bondMeasure p).real {ω | (⋃ u ∈ U, H.bondCluster ω u).ncard = s} = 0 := by
  have hemp : {ω : H.edgeSet → Bool | (⋃ u ∈ U, H.bondCluster ω u).ncard = s} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro hncard
    have hS_eq := bfs_final_S_eq_union_bondCluster U ω
    have hS_card : (bfsFinalS H U ω).card = s := by
      simpa [← hS_eq, Set.ncard_coe_finset] using hncard
    have hm1 := hcut (bfsFinalS H U ω) hS_card
    have hm2 := bfs_total_queries_ge U ω
    have hm3 : bfsStopTime H U ω ≤ Fintype.card H.edgeSet := genBfsStopTime_le H U _
    rw [hS_card] at hm2; omega
  rw [hemp, measureReal_empty]

private lemma measureReal_union_bondCluster_card_eq_le_prefix_ordered (p : unitInterval)
    (U : Finset V) {s M : ℕ}
    (hcut : ∀ S : Finset V, S.card = s →
      M ≤ (H.edgeFinset.filter fun e ↦ (∃ x ∈ e, x ∈ S) ∧ (∃ y ∈ e, y ∉ S)).card)
    (hN : M + (s - U.card) ≤ Fintype.card H.edgeSet) :
    (H.bondMeasure p).real {ω | (⋃ u ∈ U, H.bondCluster ω u).ncard = s} ≤
      (bernoulliHomMeasure (Fin (M + (s - U.card))) p).real
        {X | (Finset.univ.filter fun i ↦ X i = true).card ≤ s - U.card} := by
  by_cases hE : Nonempty H.edgeSet
  · let policy := bfsPolicy H U; let N := M + (s - U.card)
    have hm_pre : (H.bondMeasure p).real {ω | (⋃ u ∈ U, H.bondCluster ω u).ncard = s} =
        (bernoulliHomMeasure (Fin (Fintype.card H.edgeSet)) p).real
          (runFromBits policy ⁻¹' {ω | (⋃ u ∈ U, H.bondCluster ω u).ncard = s}) := by
      have hmeas : MeasurableSet
          {ω : H.edgeSet → Bool | (⋃ u ∈ U, H.bondCluster ω u).ncard = s} := by
        rw [measurableSpace_pi_bool_eq_top]; trivial
      rw [H.bondMeasure_def, ← (measurePreserving_runFromBits policy p).map_eq,
        map_measureReal_apply (measurePreserving_runFromBits policy p).measurable hmeas]
    rw [hm_pre, ← measureReal_prefix_count_le p hN (s - U.card)]
    refine measureReal_mono fun X hX ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hX ⊢
    set ω := runFromBits policy X
    have hS_eq := bfs_final_S_eq_union_bondCluster U ω
    have hS_card : (bfsFinalS H U ω).card = s := by
      simpa [← hS_eq, Set.ncard_coe_finset] using hX
    have hstop_ge : N ≤ bfsStopTime H U ω := by
      have hm1 := hcut (bfsFinalS H U ω) hS_card; have hm2 := bfs_total_queries_ge U ω
      rw [hS_card] at hm2; omega
    have htrue_eq := bfs_true_queries_eq_extractBits U ω
    rw [extractBits_runFromBits policy X, hS_card] at htrue_eq
    have hcard_le : (Finset.univ.filter fun i : Fin N ↦
        X ⟨i.1, Nat.lt_of_lt_of_le i.2 hN⟩ = true).card ≤
        (Finset.univ.filter fun t : Fin (Fintype.card H.edgeSet) ↦
          t.1 < bfsStopTime H U ω ∧ X t = true).card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin N ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hN⟩)
        (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨lt_of_lt_of_le i.2 hstop_ge, hi⟩
    exact hcard_le.trans_eq htrue_eq
  · rw [not_nonempty_iff] at hE
    have hcard0 : Fintype.card H.edgeSet = 0 := Fintype.card_eq_zero
    have hN0 : M + (s - U.card) = 0 := by omega
    have hrhs : (bernoulliHomMeasure (Fin (M + (s - U.card))) p).real
        {X | (Finset.univ.filter fun i ↦ X i = true).card ≤ s - U.card} = 1 := by
      have huniv : {X : Fin (M + (s - U.card)) → Bool |
          (Finset.univ.filter fun i ↦ X i = true).card ≤ s - U.card} = Set.univ := by
        ext X; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hle1 : (Finset.univ.filter fun i : Fin (M + (s - U.card)) ↦ X i = true).card ≤ 0 := by
          have := Finset.card_filter_le (Finset.univ : Finset (Fin (M + (s - U.card))))
            (fun i ↦ X i = true)
          simp [hN0]
        exact hle1.trans (Nat.zero_le _)
      rw [huniv]; simp
    rw [hrhs]; exact measureReal_le_one

end Ordered

section Unordered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If every `s`-vertex set has at least `M` cut edges in `H`, and `Fintype.card H.edgeSet <
M + (s - U.card)`, then `(⋃ u ∈ U, H.bondCluster ω u).ncard = s` has probability `0`. -/
theorem measureReal_union_bondCluster_card_eq_eq_zero
    (H : SimpleGraph V) [DecidableRel H.Adj] (p : unitInterval) (U : Finset V) {s M : ℕ}
    (hcut : ∀ S : Finset V, S.card = s →
      M ≤ (H.edgeFinset.filter fun e ↦ (∃ x ∈ e, x ∈ S) ∧ (∃ y ∈ e, y ∉ S)).card)
    (hlt : Fintype.card H.edgeSet < M + (s - U.card)) :
    (H.bondMeasure p).real {ω | (⋃ u ∈ U, H.bondCluster ω u).ncard = s} = 0 := by
  let instLO : LinearOrder V :=
    LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  refine @measureReal_union_bondCluster_card_eq_eq_zero_ordered V _ instLO H _ p U s M
    (fun S hS ↦ ?_) (by convert hlt)
  convert hcut S hS

/-- **Modified BFS cluster-size upper bound** (modified BFS): if every `s`-vertex set has at
least `M` cut edges in `H` and `N := M + (s - U.card) ≤ Fintype.card H.edgeSet`, then the
probability that `⋃ u ∈ U, H.bondCluster ω u` has size `s` is at most the probability that
`Bin(N, p) ≤ s - U.card`. -/
theorem measureReal_union_bondCluster_card_eq_le_prefix
    (H : SimpleGraph V) [DecidableRel H.Adj] (p : unitInterval) (U : Finset V) {s M : ℕ}
    (hcut : ∀ S : Finset V, S.card = s →
      M ≤ (H.edgeFinset.filter fun e ↦ (∃ x ∈ e, x ∈ S) ∧ (∃ y ∈ e, y ∉ S)).card)
    (hN : M + (s - U.card) ≤ Fintype.card H.edgeSet) :
    (H.bondMeasure p).real {ω | (⋃ u ∈ U, H.bondCluster ω u).ncard = s} ≤
      (bernoulliHomMeasure (Fin (M + (s - U.card))) p).real
        {X | (Finset.univ.filter fun i ↦ X i = true).card ≤ s - U.card} := by
  let instLO : LinearOrder V :=
    LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  refine @measureReal_union_bondCluster_card_eq_le_prefix_ordered V _ instLO H _ p U s M
    (fun S hS ↦ ?_) (by convert hN)
  convert hcut S hS

/-- Combined `if`-form of `measureReal_union_bondCluster_card_eq_le_prefix` handling both
`N ≤ Fintype.card H.edgeSet` and `Fintype.card H.edgeSet < N`. -/
theorem measureReal_union_bondCluster_card_eq_le_prefix_ite
    (H : SimpleGraph V) [DecidableRel H.Adj] (p : unitInterval) (U : Finset V) {s M : ℕ}
    (hcut : ∀ S : Finset V, S.card = s →
      M ≤ (H.edgeFinset.filter fun e ↦ (∃ x ∈ e, x ∈ S) ∧ (∃ y ∈ e, y ∉ S)).card) :
    (H.bondMeasure p).real {ω | (⋃ u ∈ U, H.bondCluster ω u).ncard = s} ≤
      if M + (s - U.card) ≤ Fintype.card H.edgeSet then
        (bernoulliHomMeasure (Fin (M + (s - U.card))) p).real
          {X | (Finset.univ.filter fun i ↦ X i = true).card ≤ s - U.card}
      else 0 := by
  split_ifs with hN
  · exact measureReal_union_bondCluster_card_eq_le_prefix H p U hcut hN
  · rw [measureReal_union_bondCluster_card_eq_eq_zero H p U hcut (Nat.lt_of_not_ge hN)]

end Unordered

end SingleStageBfs

end Papers.arxiv_2408_04599
