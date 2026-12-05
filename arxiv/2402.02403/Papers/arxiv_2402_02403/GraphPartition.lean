module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Yuan, Shengyu Zhang, "Full
   Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit
   Connectivity Constraint", arXiv:2402.02403, https://arxiv.org/abs/2402.02403, DOI:
   https://doi.org/10.22331/q-2025-05-28-1757. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02403.Routing
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Cslib.Algorithms.Lean.TimeM

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Graph Partition Algorithm (Algorithm 1 and Lemma 4)

This module formalizes Algorithm 1 (`alg:set_construction`) and Lemma 4 (`lem:graph_partition`) of
arXiv:2402.02403:

* `greedyMaximalMatching`: greedy `O(n²)` maximal matching on `G : SimpleGraph (Fin n)`.
* `alg1InnerTimed`, `alg1LoopTimed`, `graphPartitionTimed`: computable `Cslib.Algorithms.Lean.TimeM`
  implementation of Algorithm 1 and Lemma 4's two-family construction `(W, W')`.
* `graphPartition_spec` (**Lemma 4**, `lem:graph_partition`): for any connected `n`-vertex graph
  `G` (`2 ≤ n`), the output families `W` and `W'` satisfy:
  1. pairwise disjointness within `W` and within `W'`,
  2. coverage `2 * (|⋃ W| + |⋃ W'|) ≥ n`,
  3. size bounds `2 ≤ |U| ≤ 4 * rt(G)` for every `U ∈ W ∪ W'`,
  4. induced extended diameter `(G.induce U).ediam ≤ 2` (hence connected and `diam ≤ 2`),
  5. `1 ≤ W.length ≤ n` and `1 ≤ W'.length ≤ n`,
  6. `O(n³)` running time (`(graphPartitionTimed G).time ≤ 4 * n ^ 3`).

## Cost Model (`Cslib.Algorithms.Lean.TimeM ℕ`)

Each vertex-pair scan or membership/update pass over `Fin n` charges `1` tick per examined vertex:
* `greedyMaximalMatchingTimed`: `n` ticks per candidate vertex `u ∈ Fin n` (total `n²`).
* `alg1InnerTimed`: `n` ticks per vertex `w ∈ S` (total `|S| * n ≤ n²`).
* `alg1LoopTimed`: at most `|T| ≤ n` outer iterations, each charging `alg1InnerTimed` plus `2 * n`
  ticks for updating `T_{p+1}`, `S_{p+1}`, and checking the stopping condition.
-/

public section

namespace Papers.arxiv_2402_02403

open SimpleGraph Finset Cslib.Algorithms.Lean

/-! ### Helper Bounds on Connected Graphs and Induced Subgraphs -/

/-- Finite union of a list of `Finset`s. -/
def unionList {V : Type*} [DecidableEq V] : List (Finset V) → Finset V
  | [] => ∅
  | U :: Us => U ∪ unionList Us

/-- `unionList` of an empty list is empty. -/
@[simp]
theorem unionList_nil {V : Type*} [DecidableEq V] : unionList ([] : List (Finset V)) = ∅ := by rfl

/-- `unionList` of `U :: Us` is `U ∪ unionList Us`. -/
@[simp]
theorem unionList_cons {V : Type*} [DecidableEq V] (U : Finset V) (Us : List (Finset V)) :
    unionList (U :: Us) = U ∪ unionList Us := by rfl

/-- Membership in `unionList L` is membership in some set of `L`. -/
theorem mem_unionList {V : Type*} [DecidableEq V] {L : List (Finset V)} {x : V} :
    x ∈ unionList L ↔ ∃ U ∈ L, x ∈ U := by
  induction L with
  | nil => simp [unionList]
  | cons U Us ih =>
    simp only [unionList, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right ih

/-- Any connected graph on `n ≥ 2` vertices has routing number `rt(G) ≥ 1`. -/
theorem one_le_routingNumber_of_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hn : 2 ≤ n) :
    1 ≤ routingNumber G := by
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
  let π : Equiv.Perm (Fin n) := Equiv.swap u v
  obtain ⟨p, hlen, hp⟩ := exists_protocol_eq_routingDist_of_connected hG π
  have hpos : 1 ≤ routingDist G π := by
    rw [← hlen]
    cases p with
    | nil =>
      simp only [RoutingProtocol.perm_nil] at hp
      have := DFunLike.congr_fun hp u
      simp [π, huv] at this
    | cons _ _ => simp
  exact hpos.trans (routingDist_le_routingNumber G π)

/-- A vertex set `U` with a hub `w ∈ U` adjacent to all other vertices of `U` induces a subgraph of
extended diameter at most `2`. -/
theorem induce_ediam_le_two_of_star {V : Type*} {G : SimpleGraph V} {U : Finset V}
    {w : V} (hw : w ∈ U) (hadj : ∀ u ∈ U, u ≠ w → G.Adj w u) :
    (G.induce (U : Set V)).ediam ≤ 2 := by
  refine SimpleGraph.ediam_le_of_edist_le fun a b ↦ ?_
  have hwa : (G.induce (U : Set V)).edist ⟨w, hw⟩ a ≤ 1 := by
    by_cases h : a.1 = w
    · have : a = ⟨w, hw⟩ := Subtype.ext h
      simp [this]
    · have ha : (G.induce (U : Set V)).Adj ⟨w, hw⟩ a := hadj a.1 a.2 h
      exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons ha .nil)).trans (by simp)
  have hwb : (G.induce (U : Set V)).edist ⟨w, hw⟩ b ≤ 1 := by
    by_cases h : b.1 = w
    · have : b = ⟨w, hw⟩ := Subtype.ext h
      simp [this]
    · have hb : (G.induce (U : Set V)).Adj ⟨w, hw⟩ b := hadj b.1 b.2 h
      exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons hb .nil)).trans (by simp)
  calc (G.induce (U : Set V)).edist a b
      ≤ (G.induce (U : Set V)).edist a ⟨w, hw⟩ +
          (G.induce (U : Set V)).edist ⟨w, hw⟩ b := SimpleGraph.edist_triangle
    _ = (G.induce (U : Set V)).edist ⟨w, hw⟩ a +
          (G.induce (U : Set V)).edist ⟨w, hw⟩ b := by rw [SimpleGraph.edist_comm]
    _ ≤ 1 + 1 := add_le_add hwa hwb
    _ = 2 := by norm_num

/-- A pair `{u, v}` forming an edge of `G` induces a subgraph of extended diameter at most `2`. -/
theorem induce_ediam_le_two_of_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (h : G.Adj u v) :
    (G.induce (({u, v} : Finset V) : Set V)).ediam ≤ 2 := by
  refine induce_ediam_le_two_of_star (w := u) (by simp) ?_
  intro x hx hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact absurd rfl hne
  · exact h

/-! ### Greedy Maximal Matching in `O(n²)` Time -/

/-- One greedy step trying to match `u` with an unmatched neighbor in `G`. Charges `n` ticks. -/
def greedyMatchStepTimed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) (st : Finset (Fin n) × List (Fin n × Fin n)) :
    TimeM ℕ (Finset (Fin n) × List (Fin n × Fin n)) :=
  if u ∈ st.1 then
    ⟨st, n⟩
  else
    match (List.finRange n).find? fun v ↦ decide (v ∉ st.1 ∧ G.Adj u v) with
    | some v => ⟨(insert u (insert v st.1), (u, v) :: st.2), n⟩
    | none => ⟨st, n⟩

/-- Run greedy matching over a list of candidate vertices. -/
def greedyMatchAuxTimed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin n) → Finset (Fin n) × List (Fin n × Fin n) →
      TimeM ℕ (Finset (Fin n) × List (Fin n × Fin n))
  | [], st => pure st
  | u :: us, st => do
    let st' ← greedyMatchStepTimed G u st
    greedyMatchAuxTimed G us st'

/-- Compute a maximal matching of `G` in `TimeM ℕ` (returning `(matchedVertices, edgeList)`). -/
def greedyMaximalMatchingTimed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    TimeM ℕ (Finset (Fin n) × List (Fin n × Fin n)) :=
  greedyMatchAuxTimed G (List.finRange n) (∅, [])

private theorem greedyMatchStepTimed_time {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) (st : Finset (Fin n) × List (Fin n × Fin n)) :
    (greedyMatchStepTimed G u st).time = n := by
  unfold greedyMatchStepTimed
  split_ifs
  · rfl
  · split <;> rfl

private theorem greedyMatchAuxTimed_time {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (us : List (Fin n)) (st : Finset (Fin n) × List (Fin n × Fin n)) :
    (greedyMatchAuxTimed G us st).time = us.length * n := by
  induction us generalizing st with
  | nil => simp [greedyMatchAuxTimed]
  | cons u us ih =>
    simp only [greedyMatchAuxTimed, TimeM.time_bind, greedyMatchStepTimed_time, ih,
      List.length_cons]
    ring

/-- `greedyMaximalMatchingTimed` takes exactly `n²` ticks. -/
theorem greedyMaximalMatchingTimed_time {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (greedyMaximalMatchingTimed G).time = n * n := by
  simp [greedyMaximalMatchingTimed, greedyMatchAuxTimed_time]

private structure GreedyInv {n : ℕ} (G : SimpleGraph (Fin n))
    (st : Finset (Fin n) × List (Fin n × Fin n)) : Prop where
  adj : ∀ e ∈ st.2, G.Adj e.1 e.2
  disj : st.2.Pairwise fun e₁ e₂ ↦ Disjoint ({e₁.1, e₁.2} : Finset (Fin n)) {e₂.1, e₂.2}
  verts : ∀ x, x ∈ st.1 ↔ ∃ e ∈ st.2, x = e.1 ∨ x = e.2

private theorem greedyMatchStep_inv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) {st : Finset (Fin n) × List (Fin n × Fin n)} (hinv : GreedyInv G st) :
    let st' := (greedyMatchStepTimed G u st).ret
    GreedyInv G st' ∧ st.1 ⊆ st'.1 ∧
      (∀ v, v ∉ st'.1 → u ∉ st'.1 → ¬ G.Adj u v) := by
  unfold greedyMatchStepTimed
  split_ifs with hu
  · exact ⟨hinv, Finset.Subset.refl _, fun _ _ hnu ↦ absurd hu hnu⟩
  · cases hfind : (List.finRange n).find? fun v ↦ decide (v ∉ st.1 ∧ G.Adj u v) with
    | none =>
      refine ⟨hinv, Finset.Subset.refl _, fun v hv _ hadj ↦ ?_⟩
      have hnone := List.find?_eq_none.mp hfind v (List.mem_finRange v)
      simp [hv, hadj] at hnone
    | some v =>
      have hsome := List.find?_some hfind
      simp only [decide_eq_true_eq] at hsome
      rcases hsome with ⟨hv, hadj⟩
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | htail
          · exact hadj
          · exact hinv.adj e htail
        · refine List.pairwise_cons.mpr ⟨fun e he ↦ ?_, hinv.disj⟩
          rw [Finset.disjoint_left]
          intro x hxu hxe
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxu hxe
          have hxm : x ∈ st.1 := (hinv.verts x).mpr ⟨e, he, hxe⟩
          rcases hxu with rfl | rfl
          · exact hu hxm
          · exact hv hxm
        · intro x
          simp only [Finset.mem_insert, List.mem_cons, exists_eq_or_imp]
          constructor
          · rintro (rfl | rfl | hx)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr ((hinv.verts x).mp hx)
          · rintro ((rfl | rfl) | ⟨e, he, hxe⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ((hinv.verts x).mpr ⟨e, he, hxe⟩))
      · intro x hx
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
      · intro _ _ hnu
        exact absurd (Finset.mem_insert_self u _) hnu

private theorem greedyMatchAux_inv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (us : List (Fin n)) (st : Finset (Fin n) × List (Fin n × Fin n)) (hinv : GreedyInv G st) :
    let st' := (greedyMatchAuxTimed G us st).ret
    GreedyInv G st' ∧ st.1 ⊆ st'.1 ∧
      (∀ u ∈ us, ∀ v, u ∉ st'.1 → v ∉ st'.1 → ¬ G.Adj u v) := by
  induction us generalizing st with
  | nil =>
    exact ⟨hinv, Finset.Subset.refl _, fun _ h ↦ nomatch h⟩
  | cons u us ih =>
    simp only [greedyMatchAuxTimed, TimeM.ret_bind]
    obtain ⟨hinv1, hsub1, hmax1⟩ := greedyMatchStep_inv G u hinv
    obtain ⟨hinv2, hsub2, hmax2⟩ := ih _ hinv1
    refine ⟨hinv2, hsub1.trans hsub2, fun x hx v hxnot hvnot ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | htail
    · exact hmax1 v (fun hv1 ↦ hvnot (hsub2 hv1)) (fun hu1 ↦ hxnot (hsub2 hu1))
    · exact hmax2 x htail v hxnot hvnot

/-- Properties of `greedyMaximalMatchingTimed G`: disjoint edges covering `matched`, with the
complement `univ \ matched` forming an independent set. -/
theorem greedyMaximalMatching_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    let res := (greedyMaximalMatchingTimed G).ret
    (∀ e ∈ res.2, G.Adj e.1 e.2) ∧
    (res.2.Pairwise fun e₁ e₂ ↦ Disjoint ({e₁.1, e₁.2} : Finset (Fin n)) {e₂.1, e₂.2}) ∧
    (∀ x, x ∈ res.1 ↔ ∃ e ∈ res.2, x = e.1 ∨ x = e.2) ∧
    (∀ u v, u ∉ res.1 → v ∉ res.1 → ¬ G.Adj u v) := by
  have h0 : GreedyInv G (∅, []) :=
    { adj := fun _ h ↦ nomatch h
      disj := List.Pairwise.nil
      verts := fun x ↦ by simp }
  obtain ⟨hinv, _, hmax⟩ := greedyMatchAux_inv G (List.finRange n) (∅, []) h0
  exact ⟨hinv.adj, hinv.disj, hinv.verts,
    fun u v hu hv ↦ hmax u (List.mem_finRange u) v hu hv⟩

/-! ### Algorithm 1 (`alg:set_construction`) in `TimeM ℕ` -/

/-- State carried across iterations of Algorithm 1:
- `remT`: remaining vertices `T_p ⊆ T`,
- `activeS`: active hub vertices `S_p ⊆ S`,
- `picked`: accumulated neighbor sets `N_w^{p-1}` for each `w : Fin n`,
- `budgetSum`: cumulative budget `∑_{r < p} ⌈|T_r| / k_r⌉`. -/
structure Alg1State (n : ℕ) where
  /-- Remaining uncovered vertices `T_p ⊆ T`. -/
  remT : Finset (Fin n)
  /-- Active hubs `S_p ⊆ S`. -/
  activeS : Finset (Fin n)
  /-- Accumulated assigned neighbors `N_w^{p-1}` for each vertex `w`. -/
  picked : Fin n → Finset (Fin n)
  /-- Sum of per-round ceilings `∑_{r < p} ⌈|T_r| / k_r⌉`. -/
  budgetSum : ℕ

/-- Pick up to `q` neighbors of `w` from `avail`, returning `(chosen, avail \ chosen)` in `n` ticks.
-/
def pickNeighborsTimed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n) (avail : Finset (Fin n)) (q : ℕ) :
    TimeM ℕ (Finset (Fin n) × Finset (Fin n)) :=
  let nbrs := ((List.finRange n).filter fun v ↦ decide (v ∈ avail ∧ G.Adj w v)).take q
  let A : Finset (Fin n) := nbrs.toFinset
  ⟨(A, avail \ A), n⟩

private theorem pickNeighborsTimed_time {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n) (avail : Finset (Fin n)) (q : ℕ) :
    (pickNeighborsTimed G w avail q).time = n := rfl

private theorem pickNeighborsTimed_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n) (avail : Finset (Fin n)) (q : ℕ) :
    let res := (pickNeighborsTimed G w avail q).ret
    res.1 ⊆ avail ∧
    res.2 = avail \ res.1 ∧
    (∀ v ∈ res.1, G.Adj w v) ∧
    res.1.card ≤ q ∧
    (∀ v ∈ avail, G.Adj w v → v ∉ res.1 → res.1.card = q) := by
  dsimp only [pickNeighborsTimed]
  set L := (List.finRange n).filter fun v ↦ decide (v ∈ avail ∧ G.Adj w v)
  have hLnd : L.Nodup := (List.nodup_finRange n).filter _
  have htake_nd : (L.take q).Nodup := hLnd.take
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · intro v hv
    have hmem : v ∈ L := List.mem_of_mem_take (List.mem_toFinset.mp hv)
    exact (of_decide_eq_true (List.mem_filter.mp hmem).2).1
  · intro v hv
    have hmem : v ∈ L := List.mem_of_mem_take (List.mem_toFinset.mp hv)
    exact (of_decide_eq_true (List.mem_filter.mp hmem).2).2
  · rw [List.toFinset_card_of_nodup htake_nd, List.length_take]
    exact Nat.min_le_left _ _
  · intro v hv hadj hvnot
    have hvL : v ∈ L := List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true ⟨hv, hadj⟩⟩
    rw [List.toFinset_card_of_nodup htake_nd, List.length_take]
    by_cases hle : q ≤ L.length
    · exact Nat.min_eq_left hle
    · exfalso
      have hgt : L.length ≤ q := by omega
      have htake_eq : L.take q = L := List.take_of_length_le hgt
      have hv_in : v ∈ L.take q := by rwa [htake_eq]
      exact hvnot (List.mem_toFinset.mpr hv_in)

/-- Inner loop of Algorithm 1 (lines 6–14): iterate over `ws : List (Fin n)`, greedily assigning up
to `q` remaining neighbors from `avail` to each `w ∈ ws`. Returns
`(remainingAvail, updatedPicked, newlySaturatedS)`. -/
def alg1InnerTimed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q : ℕ) :
    List (Fin n) → Finset (Fin n) → (Fin n → Finset (Fin n)) → Finset (Fin n) →
      TimeM ℕ (Finset (Fin n) × (Fin n → Finset (Fin n)) × Finset (Fin n))
  | [], avail, picked, nextS => pure (avail, picked, nextS)
  | w :: ws, avail, picked, nextS => do
    let res ← pickNeighborsTimed G w avail q
    let A := res.1
    let avail' := res.2
    let picked' := fun x ↦ if x = w then picked x ∪ A else picked x
    let nextS' := if A.card = q then insert w nextS else nextS
    alg1InnerTimed G q ws avail' picked' nextS'

private theorem alg1InnerTimed_time {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q : ℕ) (ws : List (Fin n)) (avail : Finset (Fin n)) (picked : Fin n → Finset (Fin n))
    (nextS : Finset (Fin n)) :
    (alg1InnerTimed G q ws avail picked nextS).time = ws.length * n := by
  induction ws generalizing avail picked nextS with
  | nil => simp [alg1InnerTimed]
  | cons w ws ih =>
    simp only [alg1InnerTimed, TimeM.time_bind, pickNeighborsTimed_time, ih, List.length_cons]
    ring

/-- Outer loop of Algorithm 1 (lines 5–21) with explicit fuel `fuel` (set to `|T|`). Each iteration
charges the inner loop plus `2 * n` ticks for stopping-condition and set updates. -/
def alg1LoopTimed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : Finset (Fin n)) (Slist : List (Fin n)) :
    ℕ → Alg1State n → TimeM ℕ (Fin n → Finset (Fin n))
  | 0, st => pure st.picked
  | fuel + 1, st => do
    let k := st.activeS.card
    let q := if k = 0 then 0 else (st.remT.card + k - 1) / k
    let inner ← alg1InnerTimed G q Slist st.remT st.picked ∅
    let remT' := inner.1
    let picked' := inner.2.1
    let nextS := inner.2.2
    -- Charge `2 * n` ticks for stopping-condition check and state update
    let _ ← (⟨(), 2 * n⟩ : TimeM ℕ Unit)
    if 2 * (T.card - remT'.card) ≥ T.card then
      pure picked'
    else
      alg1LoopTimed G T Slist fuel
        { remT := remT'
          activeS := nextS
          picked := picked'
          budgetSum := st.budgetSum + q }

private theorem alg1LoopTimed_time_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : Finset (Fin n)) (Slist : List (Fin n)) (fuel : ℕ) (st : Alg1State n) :
    (alg1LoopTimed G T Slist fuel st).time ≤ fuel * (Slist.length * n + 2 * n) := by
  induction fuel generalizing st with
  | zero => simp [alg1LoopTimed]
  | succ fuel ih =>
    dsimp only [alg1LoopTimed]
    set q :=
      if st.activeS.card = 0 then 0 else (st.remT.card + st.activeS.card - 1) / st.activeS.card
    simp only [TimeM.time_bind, alg1InnerTimed_time]
    split_ifs
    · simp only [TimeM.time_pure, add_zero]
      have h1 : 1 * (Slist.length * n + 2 * n) ≤ (fuel + 1) * (Slist.length * n + 2 * n) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))
      linarith
    · calc Slist.length * n + (2 * n + (alg1LoopTimed G T Slist fuel _).time)
          ≤ Slist.length * n + (2 * n + fuel * (Slist.length * n + 2 * n)) :=
            Nat.add_le_add_left (Nat.add_le_add_left (ih _) _) _
        _ = (fuel + 1) * (Slist.length * n + 2 * n) := by ring

/-- Extract the nonempty hub-centered clusters `{N_w ∪ {w} | N_w ≠ ∅, w ∈ S}` from the final
assignment of Algorithm 1. -/
def extractAlg1Family {n : ℕ} (Slist : List (Fin n)) (picked : Fin n → Finset (Fin n)) :
    List (Finset (Fin n)) :=
  (Slist.filter fun w ↦ decide (picked w).Nonempty).map fun w ↦ insert w (picked w)

/-- Complete timed **Graph Partition Algorithm** of Lemma 4 (`lem:graph_partition`): computes the
matching family `W` via `greedyMaximalMatchingTimed` and the star family `W'` via Algorithm 1
(`alg1LoopTimed`), falling back to `W' = W` when the matching is already perfect (`T = ∅`). -/
def graphPartitionTimed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    TimeM ℕ (List (Finset (Fin n)) × List (Finset (Fin n))) := do
  let mres ← greedyMaximalMatchingTimed G
  let Mverts := mres.1
  let W : List (Finset (Fin n)) := mres.2.map fun e ↦ {e.1, e.2}
  let T : Finset (Fin n) := Finset.univ \ Mverts
  let S : Finset (Fin n) := Mverts.filter fun w ↦ ∃ v ∈ T, G.Adj w v
  let Slist : List (Fin n) := (List.finRange n).filter fun w ↦ decide (w ∈ S)
  if T.card = 0 then
    pure (W, W)
  else
    let initSt : Alg1State n :=
      { remT := T
        activeS := S
        picked := fun _ ↦ ∅
        budgetSum := 0 }
    let picked ← alg1LoopTimed G T Slist T.card initSt
    pure (W, extractAlg1Family Slist picked)

/-- The Graph Partition Algorithm runs in `O(n³)` time (explicitly `≤ 4 * n³` ticks for all `n`).
-/
theorem graphPartitionTimed_time_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (graphPartitionTimed G).time ≤ 4 * n ^ 3 := by
  dsimp only [graphPartitionTimed]
  simp only [TimeM.time_bind, greedyMaximalMatchingTimed_time]
  set Mverts := (greedyMaximalMatchingTimed G).ret.1
  set T : Finset (Fin n) := Finset.univ \ Mverts
  set S : Finset (Fin n) := Mverts.filter fun w ↦ ∃ v ∈ T, G.Adj w v
  set Slist : List (Fin n) := (List.finRange n).filter fun w ↦ decide (w ∈ S)
  split_ifs
  · simp only [TimeM.time_pure, add_zero]
    rcases n with _ | k
    · simp
    · nlinarith
  · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
    have hSlen : Slist.length ≤ n := by
      calc Slist.length ≤ (List.finRange n).length := List.length_filter_le _ _
        _ = n := List.length_finRange
    have hTlen : T.card ≤ n := by
      calc T.card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    have hloop := alg1LoopTimed_time_le G T Slist T.card
      { remT := T, activeS := S, picked := fun _ ↦ ∅, budgetSum := 0 }
    have hmul : T.card * (Slist.length * n + 2 * n) ≤ n * (n * n + 2 * n) :=
      Nat.mul_le_mul hTlen (Nat.add_le_add_right (Nat.mul_le_mul_right n hSlen) _)
    rcases n with _ | k
    · simp at hTlen; omega
    · nlinarith

/-! ### Correctness Invariants for Algorithm 1 and Lemma 4 -/

private structure Alg1Inv {n : ℕ} (G : SimpleGraph (Fin n)) (T S : Finset (Fin n))
    (st : Alg1State n) : Prop where
  remT_sub : st.remT ⊆ T
  activeS_sub : st.activeS ⊆ S
  picked_sub : ∀ w, st.picked w ⊆ T
  picked_empty_notMem : ∀ w, w ∉ S → st.picked w = ∅
  picked_adj : ∀ w, ∀ v ∈ st.picked w, G.Adj w v
  picked_disj : ∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (st.picked w₁) (st.picked w₂)
  picked_disj_remT : ∀ w, Disjoint (st.picked w) st.remT
  cover_eq : ∀ v ∈ T, v ∈ st.remT ∨ ∃ w ∈ S, v ∈ st.picked w
  nbr_in_activeS : ∀ v ∈ st.remT, ∀ w, G.Adj v w → w ∈ st.activeS
  card_le_budget : ∀ w, (st.picked w).card ≤ st.budgetSum
  activeS_card_eq : ∀ w ∈ st.activeS, (st.picked w).card = st.budgetSum

private theorem alg1Inner_inv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T S : Finset (Fin n)) (q : ℕ) (hqpos : 0 < q) (ws : List (Fin n))
    (hws_nd : ws.Nodup) (hws_sub : ∀ w ∈ ws, w ∈ S)
    (avail : Finset (Fin n)) (picked : Fin n → Finset (Fin n)) (nextS : Finset (Fin n))
    (havail_sub : avail ⊆ T)
    (hpicked_sub : ∀ w, picked w ⊆ T)
    (hpicked_empty : ∀ w, w ∉ S → picked w = ∅)
    (hpicked_adj : ∀ w, ∀ v ∈ picked w, G.Adj w v)
    (hpicked_disj : ∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (picked w₁) (picked w₂))
    (hpicked_disj_avail : ∀ w, Disjoint (picked w) avail)
    (hnextS_sub : nextS ⊆ S)
    (hnextS_disj_ws : ∀ w ∈ ws, w ∉ nextS)
    (hb : ℕ)
    (hcard_out : ∀ w, w ∈ ws → (picked w).card ≤ hb)
    (hcard_done : ∀ w, w ∉ ws → (picked w).card ≤ hb + q)
    (hnextS_card : ∀ w ∈ nextS, (picked w).card = hb + q)
    (hsat_prev : ∀ w ∈ ws, (picked w).card = hb ∨ ∀ v ∈ avail, ¬ G.Adj w v) :
    let res := (alg1InnerTimed G q ws avail picked nextS).ret
    res.1 ⊆ avail ∧
    (∀ w, res.2.1 w ⊆ T) ∧
    (∀ w, w ∉ S → res.2.1 w = ∅) ∧
    (∀ w, ∀ v ∈ res.2.1 w, G.Adj w v) ∧
    (∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (res.2.1 w₁) (res.2.1 w₂)) ∧
    (∀ w, Disjoint (res.2.1 w) res.1) ∧
    (∀ v ∈ avail, v ∈ res.1 ∨ ∃ w ∈ ws, v ∈ res.2.1 w) ∧
    (∀ w, picked w ⊆ res.2.1 w) ∧
    nextS ⊆ res.2.2 ∧
    res.2.2 ⊆ S ∧
    (∀ w, (res.2.1 w).card ≤ hb + q) ∧
    (∀ w ∈ res.2.2, (res.2.1 w).card = hb + q) ∧
    (∀ v ∈ res.1, ∀ w ∈ ws, G.Adj v w → w ∈ res.2.2) ∧
    (∀ w ∈ ws, ∀ v ∈ avail, G.Adj w v → res.1.card < avail.card) := by
  induction ws generalizing avail picked nextS with
  | nil =>
    refine ⟨Finset.Subset.refl _, hpicked_sub, hpicked_empty, hpicked_adj, hpicked_disj,
      hpicked_disj_avail, fun v hv ↦ Or.inl hv, fun _ ↦ Finset.Subset.refl _,
      Finset.Subset.refl _, hnextS_sub, fun w ↦ hcard_done w (by simp), hnextS_card,
      (fun _ _ _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩
  | cons w ws ih =>
    rcases List.nodup_cons.mp hws_nd with ⟨hw_not, hws_nd'⟩
    have hwS : w ∈ S := hws_sub w List.mem_cons_self
    have hws_sub' : ∀ x ∈ ws, x ∈ S := fun x hx ↦ hws_sub x (List.mem_cons_of_mem _ hx)
    simp only [alg1InnerTimed, TimeM.ret_bind]
    have hpick := pickNeighborsTimed_spec G w avail q
    dsimp only at hpick
    set A := (pickNeighborsTimed G w avail q).ret.1
    set avail' := (pickNeighborsTimed G w avail q).ret.2
    obtain ⟨hA_sub, havail'_eq, hA_adj, hA_le, hA_full⟩ := hpick
    set picked' : Fin n → Finset (Fin n) := fun x ↦ if x = w then picked x ∪ A else picked x
    set nextS' : Finset (Fin n) := if A.card = q then insert w nextS else nextS
    have havail'_sub_avail : avail' ⊆ avail := by rw [havail'_eq]; exact Finset.sdiff_subset
    have havail'_sub : avail' ⊆ T := havail'_sub_avail.trans havail_sub
    have hA_disj_picked : ∀ x, Disjoint (picked x) A :=
      fun x ↦ (hpicked_disj_avail x).mono_right hA_sub
    have hpicked'_sub : ∀ x, picked' x ⊆ T := by
      intro x
      simp only [picked']
      split_ifs
      · exact Finset.union_subset (hpicked_sub x) (hA_sub.trans havail_sub)
      · exact hpicked_sub x
    have hpicked'_empty : ∀ x, x ∉ S → picked' x = ∅ := by
      intro x hx
      simp only [picked']
      split_ifs with hxw
      · exact absurd (hxw ▸ hwS) hx
      · exact hpicked_empty x hx
    have hpicked'_adj : ∀ x, ∀ v ∈ picked' x, G.Adj x v := by
      intro x v hv
      simp only [picked'] at hv
      split_ifs at hv with hxw
      · subst hxw
        rcases Finset.mem_union.mp hv with h1 | h2
        · exact hpicked_adj x v h1
        · exact hA_adj v h2
      · exact hpicked_adj x v hv
    have hpicked'_disj : ∀ x₁ x₂, x₁ ≠ x₂ → Disjoint (picked' x₁) (picked' x₂) := by
      intro x₁ x₂ hne
      simp only [picked']
      split_ifs with h1 h2
      · exact absurd (h1.trans h2.symm) hne
      · exact Finset.disjoint_union_left.mpr ⟨hpicked_disj x₁ x₂ hne, (hA_disj_picked x₂).symm⟩
      · exact Finset.disjoint_union_right.mpr ⟨hpicked_disj x₁ x₂ hne, hA_disj_picked x₁⟩
      · exact hpicked_disj x₁ x₂ hne
    have hpicked'_disj_avail' : ∀ x, Disjoint (picked' x) avail' := by
      intro x
      simp only [picked']
      split_ifs
      · rw [havail'_eq]
        exact Finset.disjoint_union_left.mpr
          ⟨(hpicked_disj_avail x).mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
      · exact (hpicked_disj_avail x).mono_right havail'_sub_avail
    have hnextS_sub_nextS' : nextS ⊆ nextS' := by
      simp only [nextS']
      split_ifs
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.refl _
    have hnextS'_sub : nextS' ⊆ S := by
      simp only [nextS']
      split_ifs
      · exact Finset.insert_subset hwS hnextS_sub
      · exact hnextS_sub
    have hnextS'_disj_ws : ∀ x ∈ ws, x ∉ nextS' := by
      intro x hx
      simp only [nextS']
      split_ifs
      · simp only [Finset.mem_insert, not_or]
        exact ⟨fun h ↦ hw_not (h ▸ hx), hnextS_disj_ws x (List.mem_cons_of_mem _ hx)⟩
      · exact hnextS_disj_ws x (List.mem_cons_of_mem _ hx)
    have hcard_out' : ∀ x, x ∈ ws → (picked' x).card ≤ hb := by
      intro x hx
      have hne : x ≠ w := fun h ↦ hw_not (h ▸ hx)
      simp only [picked', ite_eq_right hne]
      exact hcard_out x (List.mem_cons_of_mem _ hx)
    have hcard_w : (picked' w).card = (picked w).card + A.card := by
      simp only [picked', ite_true]
      exact Finset.card_union_of_disjoint (hA_disj_picked w)
    have hcard_done' : ∀ x, x ∉ ws → (picked' x).card ≤ hb + q := by
      intro x hx
      by_cases hxw : x = w
      · subst hxw
        rw [hcard_w]
        exact Nat.add_le_add (hcard_out x List.mem_cons_self) hA_le
      · simp only [picked', ite_eq_right hxw]
        exact hcard_done x (by simp [hxw, hx])
    have hnextS'_card : ∀ x ∈ nextS', (picked' x).card = hb + q := by
      intro x hx
      simp only [nextS'] at hx
      split_ifs at hx with hAq
      · rcases Finset.mem_insert.mp hx with rfl | hxtail
        · rw [hcard_w, hAq]
          rcases hsat_prev x List.mem_cons_self with hpeq | hno
          · omega
          · exfalso
            have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
            rcases hAne with ⟨v, hv⟩
            exact hno v (hA_sub hv) (hA_adj v hv)
        · have hxw : x ≠ w := fun h ↦ hnextS_disj_ws w List.mem_cons_self (h ▸ hxtail)
          simp only [picked', ite_eq_right hxw]
          exact hnextS_card x hxtail
      · have hxw : x ≠ w := fun h ↦ hnextS_disj_ws w List.mem_cons_self (h ▸ hx)
        simp only [picked', ite_eq_right hxw]
        exact hnextS_card x hx
    have hsat_prev' : ∀ x ∈ ws, (picked' x).card = hb ∨ ∀ v ∈ avail', ¬ G.Adj x v := by
      intro x hx
      have hxw : x ≠ w := fun h ↦ hw_not (h ▸ hx)
      simp only [picked', ite_eq_right hxw]
      rcases hsat_prev x (List.mem_cons_of_mem _ hx) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr fun v hv ↦ h2 v (havail'_sub_avail hv)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9a, h9b, h10, h11, h12, h13⟩ :=
      ih hws_nd' hws_sub' avail' picked' nextS' havail'_sub hpicked'_sub hpicked'_empty
        hpicked'_adj hpicked'_disj hpicked'_disj_avail' hnextS'_sub hnextS'_disj_ws
        hcard_out' hcard_done' hnextS'_card hsat_prev'
    refine ⟨h1.trans havail'_sub_avail, h2, h3, h4, h5, h6, ?_, ?_,
      hnextS_sub_nextS'.trans h9a, h9b, h10, h11, ?_, ?_⟩
    · intro v hv
      by_cases hvA : v ∈ A
      · right
        refine ⟨w, List.mem_cons_self, h8 w ?_⟩
        simp [picked', hvA]
      · have hv' : v ∈ avail' := by rw [havail'_eq]; exact Finset.mem_sdiff.mpr ⟨hv, hvA⟩
        rcases h7 v hv' with hr | ⟨x, hx, hvx⟩
        · exact Or.inl hr
        · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hvx⟩
    · intro x
      have hsubx : picked x ⊆ picked' x := by
        simp only [picked']
        split_ifs
        · exact Finset.subset_union_left
        · exact Finset.Subset.refl _
      exact hsubx.trans (h8 x)
    · intro v hv x hx hadj
      rcases List.mem_cons.mp hx with rfl | hxtail
      · have hv_avail' : v ∈ avail' := h1 hv
        have hv_avail : v ∈ avail := havail'_sub_avail hv_avail'
        have hv_notA : v ∉ A := by
          rw [havail'_eq] at hv_avail'
          exact (Finset.mem_sdiff.mp hv_avail').2
        have hAq : A.card = q := hA_full v hv_avail hadj.symm hv_notA
        have hwn : x ∈ nextS' := by simp [nextS', hAq]
        exact h9a hwn
      · exact h12 v hv x hxtail hadj
    · intro x hx v hv hadj
      rcases List.mem_cons.mp hx with rfl | hxtail
      · have hAne : A.Nonempty := by
          by_contra hAe
          rw [Finset.not_nonempty_iff_eq_empty] at hAe
          have hq0 : q = 0 := by
            have := hA_full v hv hadj (by simp [hAe])
            simp [hAe] at this
            exact this.symm
          omega
        have hlt : avail'.card < avail.card := by
          rw [havail'_eq, Finset.card_sdiff_of_subset hA_sub]
          have hpos : 0 < A.card := Finset.card_pos.mpr hAne
          have hle : A.card ≤ avail.card := Finset.card_le_card hA_sub
          omega
        exact lt_of_le_of_lt (Finset.card_le_card h1) hlt
      · by_cases hvA : v ∈ A
        · have hlt : avail'.card < avail.card := by
            rw [havail'_eq, Finset.card_sdiff_of_subset hA_sub]
            have hpos : 0 < A.card := Finset.card_pos.mpr ⟨v, hvA⟩
            have hle : A.card ≤ avail.card := Finset.card_le_card hA_sub
            omega
          exact lt_of_le_of_lt (Finset.card_le_card h1) hlt
        · have hv' : v ∈ avail' := by rw [havail'_eq]; exact Finset.mem_sdiff.mpr ⟨hv, hvA⟩
          exact lt_of_lt_of_le (h13 x hxtail v hv' hadj) (Finset.card_le_card havail'_sub_avail)

private theorem exists_adj_of_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hn : 2 ≤ n) (v : Fin n) :
    ∃ w : Fin n, G.Adj v w := by
  have hex : ∃ u : Fin n, u ≠ v := by
    by_cases h0 : v = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro heq
      rw [h0] at heq
      simp [Fin.ext_iff] at heq
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  obtain ⟨u, huv⟩ := hex
  obtain ⟨p⟩ := hG v u
  cases p with
  | nil => exact absurd rfl huv
  | cons hadj _ => exact ⟨_, hadj⟩

private theorem biUnion_eq_sdiff_of_partition {n : ℕ} {T S R : Finset (Fin n)}
    {picked : Fin n → Finset (Fin n)}
    (hsub : ∀ w, picked w ⊆ T)
    (hdisjR : ∀ w, Disjoint (picked w) R)
    (hcov : ∀ v ∈ T, v ∈ R ∨ ∃ w ∈ S, v ∈ picked w) :
    S.biUnion picked = T \ R := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨w, _, hvw⟩
    exact ⟨hsub w hvw, Finset.disjoint_left.mp (hdisjR w) hvw⟩
  · rintro ⟨hvT, hvR⟩
    rcases hcov v hvT with h | h
    · exact absurd h hvR
    · exact h

private theorem alg1Loop_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ n) (T S : Finset (Fin n))
    (Slist : List (Fin n)) (hSlist_nd : Slist.Nodup) (hSlist_mem : ∀ w, w ∈ Slist ↔ w ∈ S)
    (fuel : ℕ) (st : Alg1State n) (hinv : Alg1Inv G T S st)
    (hfuel : st.remT.card ≤ fuel)
    (hnot_stop : 2 * (T.card - st.remT.card) < T.card) :
    let picked := (alg1LoopTimed G T Slist fuel st).ret
    (∀ w, picked w ⊆ T) ∧
    (∀ w, w ∉ S → picked w = ∅) ∧
    (∀ w, ∀ v ∈ picked w, G.Adj w v) ∧
    (∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (picked w₁) (picked w₂)) ∧
    T.card ≤ 2 * (S.biUnion picked).card ∧
    (∀ w, (picked w).card + 1 ≤ 4 * routingNumber G) := by
  induction fuel generalizing st with
  | zero =>
    have hrem0 : st.remT.card = 0 := Nat.eq_zero_of_le_zero hfuel
    rw [hrem0, Nat.sub_zero] at hnot_stop
    omega
  | succ fuel ih =>
    have hrem_le_T : st.remT.card ≤ T.card := Finset.card_le_card hinv.remT_sub
    have hrem_pos : 0 < st.remT.card := by omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hrem_pos
    obtain ⟨w₀, hadj₀⟩ := exists_adj_of_connected hG hn v₀
    have hw₀_act : w₀ ∈ st.activeS := hinv.nbr_in_activeS v₀ hv₀ w₀ hadj₀
    have hw₀_S : w₀ ∈ S := hinv.activeS_sub hw₀_act
    set k := st.activeS.card
    have hk_pos : 0 < k := Finset.card_pos.mpr ⟨w₀, hw₀_act⟩
    set q := (st.remT.card + k - 1) / k
    have hq_pos : 0 < q := by
      have hge : k ≤ st.remT.card + k - 1 := by omega
      exact Nat.div_pos hge hk_pos
    have hrem_le_kq : st.remT.card ≤ k * q := by
      have hdm : k * q + (st.remT.card + k - 1) % k = st.remT.card + k - 1 :=
        Nat.div_add_mod (st.remT.card + k - 1) k
      have hmod := Nat.mod_lt (st.remT.card + k - 1) hk_pos
      omega
    have hkq_bound : q ≤ 2 * routingNumber G := by
      have hbot : 2 * st.remT.card ≤ 3 * routingNumber G * k :=
        bottleneck_bound (G := G) (V₁ := st.remT) (V₂ := st.activeS)
          hG (by simpa using hn) hinv.nbr_in_activeS
      have hrt_le : st.remT.card ≤ 2 * routingNumber G * k := by
        nlinarith
      have hlt : st.remT.card + k - 1 < (2 * routingNumber G + 1) * k := by
        calc st.remT.card + k - 1
            < 2 * routingNumber G * k + k := by omega
          _ = (2 * routingNumber G + 1) * k := by ring
      have hq_lt : q < 2 * routingNumber G + 1 := (Nat.div_lt_iff_lt_mul hk_pos).mpr hlt
      omega
    have hbudget_lt_q : st.budgetSum + 1 ≤ q := by
      have hC_sub : st.activeS.biUnion st.picked ⊆ T \ st.remT := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨w, _, hxw⟩
        exact Finset.mem_sdiff.mpr
          ⟨hinv.picked_sub w hxw, Finset.disjoint_left.mp (hinv.picked_disj_remT w) hxw⟩
      have hC_card : (st.activeS.biUnion st.picked).card = k * st.budgetSum := by
        rw [Finset.card_biUnion (fun w₁ _ w₂ _ hne ↦ hinv.picked_disj w₁ w₂ hne)]
        calc ∑ w ∈ st.activeS, (st.picked w).card
            = ∑ _w ∈ st.activeS, st.budgetSum :=
              Finset.sum_congr rfl fun w hw ↦ hinv.activeS_card_eq w hw
          _ = k * st.budgetSum := by simp [k]
      have hC_le : k * st.budgetSum ≤ T.card - st.remT.card := by
        rw [← hC_card]
        calc (st.activeS.biUnion st.picked).card
            ≤ (T \ st.remT).card := Finset.card_le_card hC_sub
          _ = T.card - st.remT.card := Finset.card_sdiff_of_subset hinv.remT_sub
      have hstrict : k * st.budgetSum < k * q := by omega
      have hlt : st.budgetSum < q := Nat.lt_of_mul_lt_mul_left hstrict
      omega
    have hsat_prev :
        ∀ w ∈ Slist, (st.picked w).card = st.budgetSum ∨ ∀ v ∈ st.remT, ¬ G.Adj w v := by
      intro w _
      by_cases hw : w ∈ st.activeS
      · exact Or.inl (hinv.activeS_card_eq w hw)
      · exact Or.inr fun v hv hadj ↦ hw (hinv.nbr_in_activeS v hv w hadj.symm)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h9b, h10, h11, h12, h13⟩ :=
      alg1Inner_inv G T S q hq_pos Slist hSlist_nd (fun w hw ↦ (hSlist_mem w).mp hw)
        st.remT st.picked ∅ hinv.remT_sub hinv.picked_sub hinv.picked_empty_notMem
        hinv.picked_adj hinv.picked_disj hinv.picked_disj_remT (Finset.empty_subset _)
        (fun _ _ ↦ by simp) st.budgetSum (fun w _ ↦ hinv.card_le_budget w)
        (fun w _ ↦ (hinv.card_le_budget w).trans (Nat.le_add_right _ _))
        (fun _ h ↦ nomatch h) hsat_prev
    simp only [alg1LoopTimed, TimeM.ret_bind]
    have hk_ne : st.activeS.card ≠ 0 := Nat.ne_of_gt hk_pos
    simp only [ite_eq_right hk_ne]
    set inner := (alg1InnerTimed G q Slist st.remT st.picked ∅).ret
    have hrem'_sub : inner.1 ⊆ T := h1.trans hinv.remT_sub
    have hcov' : ∀ v ∈ T, v ∈ inner.1 ∨ ∃ w ∈ S, v ∈ inner.2.1 w := by
      intro v hvT
      rcases hinv.cover_eq v hvT with hv_rem | ⟨w, hwS, hvw⟩
      · rcases h7 v hv_rem with hv' | ⟨w, hwL, hvw⟩
        · exact Or.inl hv'
        · exact Or.inr ⟨w, (hSlist_mem w).mp hwL, hvw⟩
      · exact Or.inr ⟨w, hwS, h8 w hvw⟩
    split_ifs with hstop
    · simp only [TimeM.ret_pure]
      refine ⟨h2, h3, h4, h5, ?_, ?_⟩
      · have hbi : S.biUnion inner.2.1 = T \ inner.1 :=
          biUnion_eq_sdiff_of_partition h2 h6 hcov'
        rw [hbi, Finset.card_sdiff_of_subset hrem'_sub]
        exact hstop
      · intro w
        have hle := h10 w
        omega
    · have hst'_inv : Alg1Inv G T S
          { remT := inner.1
            activeS := inner.2.2
            picked := inner.2.1
            budgetSum := st.budgetSum + q } :=
        { remT_sub := hrem'_sub
          activeS_sub := h9b
          picked_sub := h2
          picked_empty_notMem := h3
          picked_adj := h4
          picked_disj := h5
          picked_disj_remT := h6
          cover_eq := hcov'
          nbr_in_activeS := fun v hv w hadj ↦ by
            have hwact : w ∈ st.activeS := hinv.nbr_in_activeS v (h1 hv) w hadj
            have hwL : w ∈ Slist := (hSlist_mem w).mpr (hinv.activeS_sub hwact)
            exact h12 v hv w hwL hadj
          card_le_budget := h10
          activeS_card_eq := h11 }
      have hdec : inner.1.card < st.remT.card :=
        h13 w₀ ((hSlist_mem w₀).mpr hw₀_S) v₀ hv₀ hadj₀.symm
      exact ih _ hst'_inv (by dsimp only; omega) (by dsimp only; omega)

/-! ### Lemma 4 (`lem:graph_partition`) -/

/-- **Lemma 4** (`lem:graph_partition` of arXiv:2402.02403): on any connected `n`-vertex graph `G`
(`2 ≤ n`), `graphPartitionTimed G` outputs two families `W, W'` of vertex subsets in `O(n³)` time
satisfying:
1. pairwise disjointness within `W` and within `W'`,
2. coverage `2 * (|⋃ W| + |⋃ W'|) ≥ n` (i.e. `|⋃ W| + |⋃ W'| ≥ n / 2`),
3. size bounds `2 ≤ |U| ≤ 4 * rt(G)` for all `U ∈ W` and `U ∈ W'`,
4. induced extended diameter `(G.induce U).ediam ≤ 2` (hence connected and `diam ≤ 2`),
5. `1 ≤ W.length ≤ n` and `1 ≤ W'.length ≤ n`,
6. running time `(graphPartitionTimed G).time ≤ 4 * n³`. -/
theorem graphPartition_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ n) :
    let res := (graphPartitionTimed G).ret
    let W := res.1
    let W' := res.2
    (1 ≤ W.length ∧ W.length ≤ n) ∧
    (1 ≤ W'.length ∧ W'.length ≤ n) ∧
    W.Pairwise Disjoint ∧
    W'.Pairwise Disjoint ∧
    n ≤ 2 * ((unionList W).card + (unionList W').card) ∧
    (∀ U ∈ W, 2 ≤ U.card ∧ U.card ≤ 4 * routingNumber G ∧ (G.induce (U : Set (Fin n))).ediam ≤ 2) ∧
    (∀ U ∈ W', 2 ≤ U.card ∧ U.card ≤ 4 * routingNumber G ∧ (G.induce (U : Set (Fin n))).ediam ≤ 2) ∧
    (graphPartitionTimed G).time ≤ 4 * n ^ 3 := by
  have hrt1 : 1 ≤ routingNumber G := one_le_routingNumber_of_connected hG hn
  have hm_spec := greedyMaximalMatching_spec G
  dsimp only at hm_spec
  set mres := (greedyMaximalMatchingTimed G).ret
  obtain ⟨hm_adj, hm_disj, hm_verts, hm_indep⟩ := hm_spec
  set W : List (Finset (Fin n)) := mres.2.map fun e ↦ {e.1, e.2}
  have hW_disj : W.Pairwise Disjoint := List.pairwise_map.mpr hm_disj
  have hW_fold : unionList W = mres.1 := by
    ext x
    rw [mem_unionList, hm_verts]
    simp [W]
  have hW_mem : ∀ U ∈ W,
      2 ≤ U.card ∧ U.card ≤ 4 * routingNumber G ∧ (G.induce (U : Set (Fin n))).ediam ≤ 2 := by
    intro U hU
    rcases List.mem_map.mp hU with ⟨e, he, rfl⟩
    have hadj : G.Adj e.1 e.2 := hm_adj e he
    have hcard : ({e.1, e.2} : Finset (Fin n)).card = 2 := Finset.card_pair hadj.ne
    exact ⟨by omega, by omega, induce_ediam_le_two_of_adj hadj⟩
  have hW_len_pos : 1 ≤ W.length := by
    by_contra h0
    have hnil : mres.2 = [] := by
      have : W.length = 0 := by omega
      simpa [W] using this
    have hempty : mres.1 = ∅ := by
      ext x
      simp only [hm_verts, hnil, List.not_mem_nil, false_and, exists_false, Finset.notMem_empty]
    obtain ⟨w, hadj⟩ := exists_adj_of_connected hG hn ⟨0, by omega⟩
    exact hm_indep ⟨0, by omega⟩ w (by simp [hempty]) (by simp [hempty]) hadj
  have hW_len_le : W.length ≤ n := by
    have hcard_fold :
        ∀ (l : List (Finset (Fin n))), l.Pairwise Disjoint →
          (∀ U ∈ l, 1 ≤ U.card) → l.length ≤ (unionList l).card := by
      intro l hpw h1
      induction l with
      | nil => simp [unionList]
      | cons U Us ih =>
        rcases List.pairwise_cons.mp hpw with ⟨hUdisj, hUs⟩
        have hdisj_fold : Disjoint U (unionList Us) := by
          rw [Finset.disjoint_left]
          intro x hxU hxF
          obtain ⟨M, hM, hxM⟩ := mem_unionList.mp hxF
          exact Finset.disjoint_left.mp (hUdisj M hM) hxU hxM
        simp only [unionList, List.length_cons]
        rw [Finset.card_union_of_disjoint hdisj_fold]
        have hU1 := h1 U List.mem_cons_self
        have hUs_le := ih hUs (fun M hM ↦ h1 M (List.mem_cons_of_mem _ hM))
        omega
    calc W.length ≤ (unionList W).card :=
          hcard_fold W hW_disj (fun U hU ↦ by have := (hW_mem U hU).1; omega)
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have htime := graphPartitionTimed_time_le G
  dsimp only [graphPartitionTimed, TimeM.ret_bind]
  set T : Finset (Fin n) := Finset.univ \ mres.1
  set S : Finset (Fin n) := mres.1.filter fun w ↦ ∃ v ∈ T, G.Adj w v
  set Slist : List (Fin n) := (List.finRange n).filter fun w ↦ decide (w ∈ S)
  split_ifs with hT0
  · simp only [TimeM.ret_pure]
    have hMfull : mres.1.card = n := by
      have hcard_sdiff : T.card = n - mres.1.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
        simp
      have hle : mres.1.card ≤ n := by
        calc mres.1.card ≤ (Finset.univ : Finset (Fin n)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
      omega
    refine ⟨⟨hW_len_pos, hW_len_le⟩, ⟨hW_len_pos, hW_len_le⟩, hW_disj, hW_disj, ?_,
      hW_mem, hW_mem, htime⟩
    rw [hW_fold, hMfull]
    omega
  · simp only [TimeM.ret_bind, TimeM.ret_pure]
    have hTpos : 0 < T.card := Nat.pos_of_ne_zero hT0
    have hS_sub_M : S ⊆ mres.1 := Finset.filter_subset _ _
    have hdisjTS : Disjoint T S :=
      (Finset.sdiff_disjoint (s := mres.1) (t := Finset.univ)).mono_right hS_sub_M
    have hSlist_nd : Slist.Nodup := (List.nodup_finRange n).filter _
    have hSlist_mem : ∀ w, w ∈ Slist ↔ w ∈ S := by
      intro w
      simp [Slist]
    have hinit_inv : Alg1Inv G T S
        { remT := T
          activeS := S
          picked := fun _ ↦ ∅
          budgetSum := 0 } :=
      { remT_sub := Finset.Subset.refl _
        activeS_sub := Finset.Subset.refl _
        picked_sub := fun _ ↦ Finset.empty_subset _
        picked_empty_notMem := fun _ _ ↦ rfl
        picked_adj := fun _ _ h ↦ nomatch h
        picked_disj := fun _ _ _ ↦ Finset.disjoint_empty_left _
        picked_disj_remT := fun _ ↦ Finset.disjoint_empty_left _
        cover_eq := fun _ hv ↦ Or.inl hv
        nbr_in_activeS := fun v hv w hadj ↦ by
          have hvnot : v ∉ mres.1 := (Finset.mem_sdiff.mp hv).2
          have hwM : w ∈ mres.1 := by
            by_contra hwnot
            exact hm_indep v w hvnot hwnot hadj
          exact Finset.mem_filter.mpr ⟨hwM, ⟨v, hv, hadj.symm⟩⟩
        card_le_budget := fun _ ↦ by simp
        activeS_card_eq := fun _ _ ↦ by simp }
    obtain ⟨hp_sub, hp_empty, hp_adj, hp_disj, hp_cov, hp_card⟩ :=
      alg1Loop_spec G hG hn T S Slist hSlist_nd hSlist_mem T.card
        { remT := T, activeS := S, picked := fun _ ↦ ∅, budgetSum := 0 }
        hinit_inv (le_refl _) (by simp [hTpos])
    set picked := (alg1LoopTimed G T Slist T.card
      { remT := T, activeS := S, picked := fun _ ↦ ∅, budgetSum := 0 }).ret
    set W' := extractAlg1Family Slist picked
    have hW'_disj : W'.Pairwise Disjoint := by
      unfold W' extractAlg1Family
      rw [List.pairwise_map]
      refine (hSlist_nd.filter _).imp_of_mem ?_
      intro w₁ w₂ hw₁ hw₂ hne
      have hw₁S : w₁ ∈ S := (hSlist_mem w₁).mp (List.mem_filter.mp hw₁).1
      have hw₂S : w₂ ∈ S := (hSlist_mem w₂).mp (List.mem_filter.mp hw₂).1
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_insert.mp hx₁ with rfl | hx₁p
      · rcases Finset.mem_insert.mp hx₂ with h | hx₂p
        · exact hne h
        · exact Finset.disjoint_left.mp hdisjTS (hp_sub w₂ hx₂p) hw₁S
      · rcases Finset.mem_insert.mp hx₂ with rfl | hx₂p
        · exact Finset.disjoint_left.mp hdisjTS (hp_sub w₁ hx₁p) hw₂S
        · exact Finset.disjoint_left.mp (hp_disj w₁ w₂ hne) hx₁p hx₂p
    have hW'_mem : ∀ U ∈ W',
        2 ≤ U.card ∧ U.card ≤ 4 * routingNumber G ∧ (G.induce (U : Set (Fin n))).ediam ≤ 2 := by
      intro U hU
      rcases List.mem_map.mp hU with ⟨w, hw, rfl⟩
      have hwS : w ∈ S := (hSlist_mem w).mp (List.mem_filter.mp hw).1
      have hne : (picked w).Nonempty := of_decide_eq_true (List.mem_filter.mp hw).2
      have hwnot : w ∉ picked w :=
        fun h ↦ Finset.disjoint_left.mp hdisjTS (hp_sub w h) hwS
      have hcard_ins : (insert w (picked w)).card = (picked w).card + 1 :=
        Finset.card_insert_of_notMem hwnot
      have hpos : 1 ≤ (picked w).card := Finset.card_pos.mpr hne
      refine ⟨by omega, by rw [hcard_ins]; exact hp_card w, ?_⟩
      refine induce_ediam_le_two_of_star (w := w) (Finset.mem_insert_self _ _) ?_
      intro u hu hune
      rcases Finset.mem_insert.mp hu with rfl | hup
      · exact absurd rfl hune
      · exact hp_adj w u hup
    have hbi_sub_W' : S.biUnion picked ⊆ unionList W' := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨w, hwS, hvw⟩
      have hwF : w ∈ Slist.filter fun w ↦ decide (picked w).Nonempty :=
        List.mem_filter.mpr ⟨(hSlist_mem w).mpr hwS, decide_eq_true ⟨v, hvw⟩⟩
      have hUmem : insert w (picked w) ∈ W' := List.mem_map.mpr ⟨w, hwF, rfl⟩
      exact mem_unionList.mpr ⟨insert w (picked w), hUmem, Finset.mem_insert_of_mem hvw⟩
    have hW'_len_pos : 1 ≤ W'.length := by
      have hbi_pos : 0 < (S.biUnion picked).card := by omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hbi_pos
      rcases Finset.mem_biUnion.mp hv with ⟨w, hwS, hvw⟩
      have hUmem : insert w (picked w) ∈ W' :=
        List.mem_map.mpr
          ⟨w, List.mem_filter.mpr ⟨(hSlist_mem w).mpr hwS, decide_eq_true ⟨v, hvw⟩⟩, rfl⟩
      exact List.length_pos_of_mem hUmem
    have hW'_len_le : W'.length ≤ n := by
      unfold W' extractAlg1Family
      calc ((Slist.filter _).map _).length
          = (Slist.filter _).length := List.length_map _
        _ ≤ Slist.length := List.length_filter_le _ _
        _ ≤ (List.finRange n).length := List.length_filter_le _ _
        _ = n := List.length_finRange
    refine ⟨⟨hW_len_pos, hW_len_le⟩, ⟨hW'_len_pos, hW'_len_le⟩, hW_disj, hW'_disj, ?_,
      hW_mem, hW'_mem, htime⟩
    have hM_add_T : mres.1.card + T.card = n := by
      have hsub : mres.1 ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub]
      have hle : mres.1.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at hle ⊢
      omega
    have hW'_cov : T.card ≤ 2 * (unionList W').card :=
      hp_cov.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hbi_sub_W'))
    rw [hW_fold]
    omega

end Papers.arxiv_2402_02403

