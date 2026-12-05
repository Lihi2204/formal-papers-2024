module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Dey, Ashlesha Hota, Sudeshna Kolay,
   Sipra Singh, "Knapsack with Vertex Cover, Set Cover, and Hitting Set", arXiv:2406.01057,
   https://arxiv.org/abs/2406.01057, DOI: https://doi.org/10.1016/j.tcs.2026.116321. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Problems.Knapsack
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2406_01057.NPCompleteness
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.GetD

/-!
# NP-Completeness on Trees and Complexity of `MinVCKnapsack`

Continuation of Section 3 of Dey, Hota, Kolay, and Singh, *Knapsack with
Vertex Cover, Set Cover, and Hitting Set* (`arXiv:2406.01057`), establishing:

* polynomial-time tree recognition (`isTreeBool`) and `MinimalVCKnapsackTree ∈ NP`;
* NP-completeness of `MinimalVCKnapsackTree` on trees (Theorem `\label{minimalvck-trees-npc}`),
  by reduction from `Knapsack` onto a complete binary tree;
* strong NP-hardness and strong coNP-hardness of `MinVCKnapsack`, implying `MinVCKnapsack ∈ NP`
  only if `NP = coNP` (Observation `\label{obs:minvckp-not-poly}`).

## Main definitions

* `bfsStep`, `directedEdgeCount`, `reachMask`, `isTreeBool`: polynomial-time tree recognition.
* `nextPow2`, `knapsackToMinimalVCKnapsackTree`: reduction from `Knapsack` to trees.
* `vertexCoverToMinVCKnapsack`, `vertexCoverComplToMinVCKnapsack`: reductions into `MinVCKnapsack`.

## Main results

* `MinimalVCKnapsackTree_mem_NP`, `MinimalVCKnapsackTree_npComplete`:
  Theorem `\label{minimalvck-trees-npc}`.
* `MinVCKnapsack_npHard_unary`, `MinVCKnapsack_coNPHard_unary`,
  `MinVCKnapsack_mem_NP_imp_NP_eq_coNP`: Observation `\label{obs:minvckp-not-poly}`.
-/

public section

namespace Papers.arxiv_2406_01057

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 1: Polynomial-Time Tree Recognition and `MinimalVCKnapsackTree ∈ NP` -/

/-- One BFS reachability relaxation step on a bit mask over `V = G.distinctVertices`. -/
@[expose] def bfsStep (p : Cslib.Complexity.Graph × List ℕ) (mask : List Bool) : List Bool :=
  (List.range p.2.length).map fun j ↦
    mask.getD j false || (List.range p.2.length).any fun i ↦
      mask.getD i false && p.1.adjBool (p.2.getD i 0) (p.2.getD j 0)

/-- Number of ordered adjacent pairs among distinct declared vertices of `G`. -/
@[expose] def directedEdgeCount (G : Cslib.Complexity.Graph) : ℕ :=
  (G.distinctVertices.flatMap fun u ↦ G.distinctVertices.filter fun v ↦ G.adjBool u v).length

/-- Reachability bit mask from `G.distinctVertices[0]` after `|V|` relaxation rounds. -/
@[expose] def reachMask (G : Cslib.Complexity.Graph) : List Bool :=
  (bfsStep (G, G.distinctVertices))^[G.distinctVertices.length]
    ((List.range G.distinctVertices.length).map fun i ↦ decide (i = 0))

/-- Executable polynomial-time test for whether `G.induced` is a tree. -/
@[expose] def isTreeBool (G : Cslib.Complexity.Graph) : Bool :=
  decide (0 < G.distinctVertices.length) &&
    decide (directedEdgeCount G = 2 * (G.distinctVertices.length - 1)) &&
    (reachMask G).all id

private lemma length_bfsStep (p : Cslib.Complexity.Graph × List ℕ) (mask : List Bool) :
    (bfsStep p mask).length = p.2.length := by
  simp [bfsStep]

private lemma length_bfsStep_iterate (p : Cslib.Complexity.Graph × List ℕ) (mask : List Bool)
    (t : ℕ) (hmask : mask.length = p.2.length) :
    ((bfsStep p)^[t] mask).length = p.2.length := by
  induction t with
  | zero => exact hmask
  | succ t _ => rw [Function.iterate_succ_apply', length_bfsStep]

private lemma bfsStep_getD_eq_true_iff (G : Cslib.Complexity.Graph) (t : ℕ)
    {j : ℕ} (hj : j < G.distinctVertices.length) :
    let V := G.distinctVertices
    let init := (List.range V.length).map fun i ↦ decide (i = 0)
    ((bfsStep (G, V))^[t] init).getD j false = true ↔
      ∃ (w : G.induced.Walk (G.vertexEquiv ⟨0, by omega⟩) (G.vertexEquiv ⟨j, hj⟩)),
        w.length ≤ t := by
  intro V init
  induction t generalizing j with
  | zero =>
    dsimp only [init, V]
    simp only [Function.iterate_zero_apply, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some,
      decide_eq_true_eq, Nat.le_zero]
    constructor
    · rintro rfl; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · rintro ⟨w, hw⟩
      have heq := SimpleGraph.Walk.eq_of_length_eq_zero hw
      have hfin : (⟨0, by omega⟩ : Fin G.distinctVertices.length) = ⟨j, hj⟩ :=
        G.vertexEquiv.injective heq
      exact (congrArg Fin.val hfin).symm
  | succ t ih =>
    dsimp only [V] at *
    rw [Function.iterate_succ_apply']
    simp only [bfsStep, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, Cslib.Complexity.Graph.adjBool_eq_true_iff]
    constructor
    · rintro (hprev | ⟨i, hi, hprev, hadj⟩)
      · obtain ⟨w, hw⟩ := (ih hj).mp (by simpa [List.getD_eq_getElem?_getD] using hprev)
        exact ⟨w, hw.trans (Nat.le_succ t)⟩
      · obtain ⟨w, hw⟩ := (ih hi).mp (by simpa [List.getD_eq_getElem?_getD] using hprev)
        have hadj' : G.induced.Adj (G.vertexEquiv ⟨i, hi⟩) (G.vertexEquiv ⟨j, hj⟩) := by
          change G.toSimpleGraph.Adj (G.vertexEquiv ⟨i, hi⟩).1 (G.vertexEquiv ⟨j, hj⟩).1
          rw [G.vertexEquiv_apply, G.vertexEquiv_apply]; exact hadj
        exact ⟨w.concat hadj', by simp [SimpleGraph.Walk.length_concat]; omega⟩
    · rintro ⟨w, hw⟩
      by_cases hwt : w.length ≤ t
      · exact Or.inl (by simpa [List.getD_eq_getElem?_getD] using (ih hj).mpr ⟨w, hwt⟩)
      · have hrev : ∃ (u : {v // v ∈ G.vertices})
            (hadj : G.induced.Adj (G.vertexEquiv ⟨j, hj⟩) u)
            (w' : G.induced.Walk u (G.vertexEquiv ⟨0, by omega⟩)), w'.length + 1 = w.length := by
          have hstep : ∀ {a b : {v // v ∈ G.vertices}} (p : G.induced.Walk a b),
              0 < p.length → ∃ u, ∃ (_ : G.induced.Adj a u) (q : G.induced.Walk u b),
                q.length + 1 = p.length := fun p hp ↦ by
            cases p with
            | nil => simp at hp
            | cons hadj q => exact ⟨_, hadj, q, rfl⟩
          obtain ⟨u, hadj, q, hq⟩ :=
            hstep w.reverse (by rw [SimpleGraph.Walk.length_reverse]; omega)
          exact ⟨u, hadj, q, by rw [hq, SimpleGraph.Walk.length_reverse]⟩
        obtain ⟨u, hadj, w', hw'_eq⟩ := hrev
        have hw'_len : w'.reverse.length ≤ t := by
          rw [SimpleGraph.Walk.length_reverse]; omega
        let iFin : Fin G.distinctVertices.length := G.vertexEquiv.symm u
        have hui : G.vertexEquiv iFin = u := G.vertexEquiv.apply_symm_apply u
        have hprev : ((bfsStep (G, G.distinctVertices))^[t] init).getD iFin.1 false = true :=
          (ih iFin.2).mpr ⟨w'.reverse.copy rfl hui.symm, by simpa using hw'_len⟩
        have hadj' : G.toSimpleGraph.Adj (G.distinctVertices.getD iFin.1 0)
            (G.distinctVertices.getD j 0) := by
          rw [← G.vertexEquiv_apply iFin, ← G.vertexEquiv_apply ⟨j, hj⟩, hui]
          exact hadj.symm
        exact Or.inr ⟨iFin.1, iFin.2, by simpa [List.getD_eq_getElem?_getD] using hprev, hadj'⟩

private lemma directedEdgeCount_eq_twice_card_edgeSet (G : Cslib.Complexity.Graph) :
    directedEdgeCount G = 2 * Nat.card G.induced.edgeSet := by
  classical
  have h1 : directedEdgeCount G =
      ∑ u ∈ G.distinctVertices.toFinset,
        (G.distinctVertices.toFinset.filter fun v ↦ G.toSimpleGraph.Adj u v).card := by
    rw [directedEdgeCount, List.length_flatMap, ← List.sum_toFinset _ G.nodup_distinctVertices]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← List.toFinset_card_of_nodup (G.nodup_distinctVertices.filter _), List.toFinset_filter]
    exact congrArg Finset.card (Finset.filter_congr fun v _ ↦ by simp)
  have h2 : ∑ u ∈ G.distinctVertices.toFinset,
        (G.distinctVertices.toFinset.filter fun v ↦ G.toSimpleGraph.Adj u v).card =
      ∑ u : {v // v ∈ G.vertices}, G.induced.degree u := by
    rw [← Finset.sum_coe_sort G.distinctVertices.toFinset]
    let e : {v // v ∈ G.distinctVertices.toFinset} ≃ {v // v ∈ G.vertices} :=
      Equiv.subtypeEquivRight fun _ ↦ by rw [List.mem_toFinset, G.mem_distinctVertices]
    refine Fintype.sum_equiv e _ _ fun u ↦ ?_
    rw [← G.induced.card_neighborFinset_eq_degree, G.induced.neighborFinset_eq_filter]
    refine Finset.card_bij (fun v _ ↦ ⟨v, by
        have := (Finset.mem_filter.mp ‹_›).1
        rw [List.mem_toFinset, G.mem_distinctVertices] at this; exact this⟩)
      (fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv.2)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun v hv ↦ ⟨v.1, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (G.mem_distinctVertices.mpr v.2), (Finset.mem_filter.mp hv).2⟩,
        Subtype.ext rfl⟩)
  rw [h1, h2, SimpleGraph.sum_degrees_eq_twice_card_edges, Nat.card_eq_fintype_card,
    SimpleGraph.edgeFinset_card]

/-- `isTreeBool G = true` if and only if `G.induced` is a tree. -/
theorem isTreeBool_eq_true_iff (G : Cslib.Complexity.Graph) :
    isTreeBool G = true ↔ G.induced.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card, isTreeBool]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, id_eq]
  have hcard : Nat.card {v // v ∈ G.vertices} = G.distinctVertices.length := by
    rw [G.natCard_vertexSubtype, G.length_distinctVertices]
  have hedge := directedEdgeCount_eq_twice_card_edgeSet G
  constructor
  · rintro ⟨⟨hpos, hcnt⟩, hall⟩
    have hcard_eq : Nat.card G.induced.edgeSet + 1 = Nat.card {v // v ∈ G.vertices} := by omega
    refine ⟨?_, hcard_eq⟩
    have hne : Nonempty {v // v ∈ G.vertices} := ⟨G.vertexEquiv ⟨0, hpos⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    have hreach (x : {v // v ∈ G.vertices}) :
        G.induced.Reachable (G.vertexEquiv ⟨0, hpos⟩) x := by
      let j := G.vertexEquiv.symm x
      have hj_len : j.1 < (reachMask G).length := by
        rw [reachMask, length_bfsStep_iterate _ _ _ (by simp)]; exact j.2
      have hmem : (reachMask G)[j.1]'hj_len ∈ reachMask G := List.getElem_mem hj_len
      have htrue : (reachMask G).getD j.1 false = true := by
        rw [List.getD_eq_getElem _ _ hj_len]; exact hall _ hmem
      obtain ⟨w, _⟩ := (bfsStep_getD_eq_true_iff G G.distinctVertices.length j.2).mp htrue
      exact (G.vertexEquiv.apply_symm_apply x) ▸ w.reachable
    exact (hreach u).symm.trans (hreach v)
  · rintro ⟨hconn, hcard_eq⟩
    have hpos : 0 < G.distinctVertices.length := by
      rw [← hcard, Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr hconn.nonempty
    refine ⟨⟨hpos, by omega⟩, fun b hb ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    have hj' : j < G.distinctVertices.length := by
      rwa [reachMask, length_bfsStep_iterate _ _ _ (by simp)] at hj
    rw [← List.getD_eq_getElem _ _ hj]
    refine (bfsStep_getD_eq_true_iff G G.distinctVertices.length hj').mpr ?_
    obtain ⟨p, hp⟩ := (hconn (G.vertexEquiv ⟨0, hpos⟩) (G.vertexEquiv ⟨j, hj'⟩)).exists_isPath
    refine ⟨p, ?_⟩
    have := hp.length_lt
    rw [G.card_vertexSubtype, ← G.length_distinctVertices] at this
    omega

/-- Recognizing whether a graph is a tree is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isTreeBool :
    ComputableInPolyTime isTreeBool encGraph encBool := by
  have hV : ComputableInPolyTime Cslib.Complexity.Graph.distinctVertices encGraph
      (encList encNat) := by fun_prop
  have hlen : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hdir : ComputableInPolyTime directedEdgeCount encGraph encUnary := by
    unfold directedEdgeCount; fun_prop
  have hinit : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        (List.range G.distinctVertices.length).map fun i ↦ decide (i = 0))
      encGraph encBits := by
    have hmap : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph ↦
          (List.range G.distinctVertices.length).map fun i ↦ decide (i = 0))
        encGraph (encList encBool) := by fun_prop
    exact (bits_encList_polyTime encBool).2.comp hmap
  have hstep : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × List Bool ↦ bfsStep q.1 q.2)
      (encPair (encPair encGraph (encList encNat)) encBits) encBits := by
    have hmap : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List ℕ) × List Bool ↦ bfsStep q.1 q.2)
        (encPair (encPair encGraph (encList encNat)) encBits) (encList encBool) := by
      unfold bfsStep; fun_prop
    exact (bits_encList_polyTime encBool).2.comp hmap
  have hreach : ComputableInPolyTime reachMask encGraph encBits := by
    unfold reachMask
    exact iterateWith (id'.prod hV) hlen hinit hstep
      (bound := fun G ↦ (encGraph G).length) .self (fun G i _ ↦ by
        rw [encBits_apply, length_bfsStep_iterate _ _ _ (by simp)]
        exact G.length_distinctVertices_le)
  have hall : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ (reachMask G).all id)
      encGraph encBool :=
    allWithEncoding (encA := encBool) (encL := encBits) (par := fun _ ↦ false)
      (snd encBool encBool) (const false) hreach
  have hpos : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦ decide (0 < G.distinctVertices.length))
      encGraph encBool := by fun_prop
  have hcnt : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        decide (directedEdgeCount G = 2 * (G.distinctVertices.length - 1)))
      encGraph encBool :=
    decide_eq' hdir (unary_mul' (const 2) (unary_sub' hlen (const 1)))
  unfold isTreeBool
  exact bool_and' (bool_and' hpos hcnt) hall

/-- `MinimalVCKnapsackTree` belongs to `NP` under binary encoding. -/
theorem MinimalVCKnapsackTree_mem_NP : MinimalVCKnapsackTree ∈ NP encVCKnapsack :=
  mem_NP_of_guard (computableInPolyTime_isTreeBool.comp (encVCKnapsack_graph_polyTime id'))
    MinimalVCKnapsack_mem_NP fun I ↦ by
      simp [mem_MinimalVCKnapsackTree_iff, isTreeBool_eq_true_iff]

/-! ### Section 2: NP-Completeness of `MinimalVCKnapsackTree` (Trees) -/

/-- Smallest power of `2` that is at least `max 1 m`, computed in unary by `m` doublings. -/
@[expose] def nextPow2 (m : ℕ) : ℕ :=
  (List.range m).foldl (fun p _ ↦ if p < m then p + p else p) 1

private lemma nextPow2_props (m : ℕ) :
    1 ≤ nextPow2 m ∧ m ≤ nextPow2 m ∧ nextPow2 m ≤ 2 * m + 1 := by
  have hstep : ∀ k,
      let p := (List.range k).foldl (fun p _ ↦ if p < m then p + p else p) 1
      1 ≤ p ∧ min m (2 ^ k) ≤ p ∧ p ≤ 2 * m + 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
      obtain ⟨h1, h2, h3⟩ := ih
      set p := (List.range k).foldl (fun p _ ↦ if p < m then p + p else p) 1
      split_ifs with hpm
      · refine ⟨by omega, ?_, by omega⟩
        rw [Nat.pow_succ]; omega
      · exact ⟨h1, by omega, h3⟩
  obtain ⟨h1, h2, h3⟩ := hstep m
  have hpow : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
  unfold nextPow2
  exact ⟨h1, by omega, h3⟩

/-- Reduction from `Knapsack` to `MinimalVCKnapsackTree`:
build a complete binary tree on `4 * P - 1` vertices (`P = nextPow2 x.items.length`), placing the
knapsack items at indices `P - 1 .. P - 1 + m - 1` of the penultimate level and assigning weight
and value `0` to all remaining vertices. -/
@[expose] def knapsackToMinimalVCKnapsackTree (x : KnapsackInstance) : VCKnapsackInst :=
  let m := x.items.length
  let P := nextPow2 m
  let vertices := List.range (4 * P - 1)
  let edges := (List.range (2 * P - 1)).flatMap fun u ↦ [(2 * u + 1, u), (2 * u + 2, u)]
  let weights := List.replicate (P - 1) 0 ++ x.items.map Knapsack.Item.weight ++
    List.replicate (3 * P - m) 0
  let values := List.replicate (P - 1) 0 ++ x.items.map Knapsack.Item.value ++
    List.replicate (3 * P - m) 0
  ⟨⟨vertices, edges⟩, weights, values, x.capacity, x.goal⟩

private lemma knapsackToMinimalVCKnapsackTree_isTree (x : KnapsackInstance) :
    (knapsackToMinimalVCKnapsackTree x).graph.induced.IsTree := by
  let P := nextPow2 x.items.length
  have hP : 1 ≤ P := (nextPow2_props x.items.length).1
  let par : Fin ((4 * P - 2) + 1) → Fin ((4 * P - 2) + 1) := fun i ↦ ⟨(i.1 - 1) / 2, by omega⟩
  have hlt : ∀ i : Fin ((4 * P - 2) + 1), i ≠ 0 → par i < i := fun i hi ↦ by
    have hi0 : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
    exact Fin.mk_lt_mk.mpr (by omega)
  have htree := SimpleGraph.parentTree_isTree hlt
  let e : {v // v ∈ (knapsackToMinimalVCKnapsackTree x).graph.vertices} ≃
      Fin ((4 * P - 2) + 1) :=
    { toFun := fun v ↦ ⟨v.1, by
        have := List.mem_range.mp v.2; dsimp [knapsackToMinimalVCKnapsackTree, P] at this; omega⟩
      invFun := fun i ↦ ⟨i.1, List.mem_range.mpr (by
        dsimp [knapsackToMinimalVCKnapsackTree, P]; omega)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Fin.ext rfl }
  have hiso : (knapsackToMinimalVCKnapsackTree x).graph.induced ≃g SimpleGraph.parentTree par :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change (SimpleGraph.parentTree par).Adj (e a) (e b) ↔
          (knapsackToMinimalVCKnapsackTree x).graph.toSimpleGraph.Adj a.1 b.1
        rw [SimpleGraph.parentTree_adj hlt, Cslib.Complexity.Graph.toSimpleGraph_adj]
        have ha : a.1 < 4 * P - 1 := List.mem_range.mp a.2
        have hb : b.1 < 4 * P - 1 := List.mem_range.mp b.2
        have hmem_edge (u v : ℕ) : (u, v) ∈ (knapsackToMinimalVCKnapsackTree x).graph.edges ↔
            v < 2 * P - 1 ∧ (u = 2 * v + 1 ∨ u = 2 * v + 2) := by
          simp only [knapsackToMinimalVCKnapsackTree, List.mem_flatMap, List.mem_range,
            List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, P]
          exact ⟨fun ⟨k, hk, h⟩ ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨hk, by omega⟩,
            fun ⟨hv, hu⟩ ↦ ⟨v, hv, by rcases hu with rfl | rfl <;> simp⟩⟩
        rw [hmem_edge, hmem_edge]
        simp only [e, par, Equiv.coe_fn_mk, ne_eq, Fin.ext_iff, Fin.val_zero]
        omega }
  exact (hiso.isTree_iff).mpr htree

private lemma knapsackToMinimalVCKnapsackTree_adj_iff (x : KnapsackInstance) {u v : ℕ} :
    (knapsackToMinimalVCKnapsackTree x).graph.toSimpleGraph.Adj u v ↔
      let P := nextPow2 x.items.length
      (v < 2 * P - 1 ∧ (u = 2 * v + 1 ∨ u = 2 * v + 2)) ∨
        (u < 2 * P - 1 ∧ (v = 2 * u + 1 ∨ v = 2 * u + 2)) := by
  let P := nextPow2 x.items.length
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
  have hmem (a b : ℕ) : (a, b) ∈ (knapsackToMinimalVCKnapsackTree x).graph.edges ↔
      b < 2 * P - 1 ∧ (a = 2 * b + 1 ∨ a = 2 * b + 2) := by
    simp only [knapsackToMinimalVCKnapsackTree, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, P]
    exact ⟨fun ⟨k, hk, h⟩ ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨hk, by omega⟩,
      fun ⟨hb, ha⟩ ↦ ⟨b, hb, by rcases ha with rfl | rfl <;> simp⟩⟩
  rw [hmem, hmem]
  constructor
  · exact And.right
  · intro h; refine ⟨?_, h⟩; rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega

private lemma sum_maskSelect_map (f : Knapsack.Item → ℕ) :
    ∀ (l : List Knapsack.Item) (b : List Bool), b.length = l.length →
      ((maskSelect l b).map f).sum =
        ∑ j ∈ (Finset.range l.length).filter (fun j ↦ b.getD j false = true),
          f (l.getD j ⟨0, 0⟩) := by
  intro l
  induction l with
  | nil => intro b hb; cases b <;> simp at hb ⊢
  | cons a l ih =>
    intro b hb
    cases b with
    | nil => simp at hb
    | cons bit bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hb
      have hshift :
          ∑ j ∈ (Finset.range (l.length + 1)).filter (fun j ↦ (bit :: bs).getD j false = true),
            f ((a :: l).getD j ⟨0, 0⟩) =
          (if bit then f a else 0) +
            ∑ j ∈ (Finset.range l.length).filter (fun j ↦ bs.getD j false = true),
              f (l.getD j ⟨0, 0⟩) := by
        rw [Finset.range_eq_Ico, Finset.sum_filter,
          show Finset.Ico 0 (l.length + 1) = insert 0 (Finset.Ico 1 (l.length + 1)) from by
            ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
        simp only [List.getD_cons_zero]
        congr 1
        rw [Finset.sum_filter]
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
        · intro u hu v hv huv; simp only [Finset.mem_Ico] at hu hv; omega
        · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
          exact ⟨j + 1, by omega, by omega⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj.1; simp
      rw [List.length_cons, hshift, ← ih bs hb]
      cases bit <;> simp [maskSelect_cons]

/-- Correctness of `knapsackToMinimalVCKnapsackTree`. -/
theorem knapsackToMinimalVCKnapsackTree_mem_iff (x : KnapsackInstance) :
    knapsackToMinimalVCKnapsackTree x ∈ MinimalVCKnapsackTree ↔ x ∈ Knapsack := by
  let I := knapsackToMinimalVCKnapsackTree x
  let m := x.items.length
  let P := nextPow2 m
  have hP1 : 1 ≤ P := (nextPow2_props m).1
  have hmP : m ≤ P := (nextPow2_props m).2.1
  have hverts : ∀ u, u ∈ I.graph.vertices ↔ u < 4 * P - 1 := fun u ↦ by
    simp [I, knapsackToMinimalVCKnapsackTree, P, m]
  have hweight (v : ℕ) (hv : v < 4 * P - 1) :
      I.weightNat v = if h : P - 1 ≤ v ∧ v < P - 1 + m then
        (x.items[v - (P - 1)]'(by omega)).weight else 0 := by
    have hidx : I.graph.vertices.idxOf v = v := by
      change (List.range (4 * P - 1)).idxOf v = v
      have := (List.nodup_range (n := 4 * P - 1)).idxOf_getElem (i := v) (by simp [hv])
      simpa using this
    simp only [VCKnapsackInst.weightNat_eq_getD, hidx]
    change (List.replicate (P - 1) 0 ++ x.items.map Knapsack.Item.weight ++
      List.replicate (3 * P - m) 0).getD v 0 = _
    split_ifs with h
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega)]
      simp [List.getElem_map]
    · by_cases hlt : v < P - 1
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate]
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega),
          List.getElem_replicate]
  have hvalue (v : ℕ) (hv : v < 4 * P - 1) :
      I.valueNat v = if h : P - 1 ≤ v ∧ v < P - 1 + m then
        (x.items[v - (P - 1)]'(by omega)).value else 0 := by
    have hidx : I.graph.vertices.idxOf v = v := by
      change (List.range (4 * P - 1)).idxOf v = v
      have := (List.nodup_range (n := 4 * P - 1)).idxOf_getElem (i := v) (by simp [hv])
      simpa using this
    simp only [VCKnapsackInst.valueNat_eq_getD, hidx]
    change (List.replicate (P - 1) 0 ++ x.items.map Knapsack.Item.value ++
      List.replicate (3 * P - m) 0).getD v 0 = _
    split_ifs with h
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega)]
      simp [List.getElem_map]
    · by_cases hlt : v < P - 1
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate]
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega),
          List.getElem_replicate]
  rw [mem_MinimalVCKnapsackTree_iff,
    and_iff_right (knapsackToMinimalVCKnapsackTree_isTree x),
    mem_MinimalVCKnapsack_iff, mem_Knapsack_iff_sublist]
  constructor
  · rintro ⟨S, hSV, _, _, hSw, hSv⟩
    let mask : List Bool := (List.range m).map fun j ↦ decide (P - 1 + j ∈ S)
    let sub := maskSelect x.items mask
    have hsub : sub.Sublist x.items := maskSelect_sublist x.items mask
    have hmask_len : mask.length = m := by simp [mask]
    have hsum_eq (f : Knapsack.Item → ℕ) (g : ℕ → ℕ)
        (hg : ∀ v < 4 * P - 1,
          g v = if h : P - 1 ≤ v ∧ v < P - 1 + m then f (x.items[v - (P - 1)]'(by omega)) else 0) :
        (sub.map f).sum = ∑ v ∈ S, g v := by
      have hS1 : ∑ v ∈ S, g v =
          ∑ v ∈ S.filter (fun v ↦ P - 1 ≤ v ∧ v < P - 1 + m), g v := by
        rw [← Finset.sum_filter_add_sum_filter_not S (fun v ↦ P - 1 ≤ v ∧ v < P - 1 + m)]
        have hz : ∑ v ∈ S.filter (fun v ↦ ¬(P - 1 ≤ v ∧ v < P - 1 + m)), g v = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by
            simp only [hg v ((hverts v).mp (hSV v (Finset.mem_filter.mp hv).1)),
              (Finset.mem_filter.mp hv).2, ↓reduceDIte]
        omega
      rw [hS1, sum_maskSelect_map f x.items mask hmask_len]
      symm
      refine Finset.sum_bij (fun v _ ↦ v - (P - 1)) ?_ ?_ ?_ ?_
      · intro v hv
        have hv' := Finset.mem_filter.mp hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        simp [mask, show v - (P - 1) < m by omega, Nat.add_sub_cancel' hv'.2.1, hv'.1]
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega
      · intro j hj
        have hj' := Finset.mem_filter.mp hj
        have hjlt := Finset.mem_range.mp hj'.1
        have hmemS : P - 1 + j ∈ S := by
          have h2 := hj'.2
          dsimp only [mask] at h2
          have hmlt : j < (List.map (fun j ↦ decide (P - 1 + j ∈ S)) (List.range m)).length := by
            simpa [m] using hjlt
          rw [List.getD_eq_getElem _ _ hmlt, List.getElem_map, List.getElem_range] at h2
          exact of_decide_eq_true h2
        exact ⟨P - 1 + j, Finset.mem_filter.mpr ⟨hmemS, by omega, by omega⟩, by omega⟩
      · intro v hv
        have hv' := Finset.mem_filter.mp hv
        rw [hg v ((hverts v).mp (hSV v hv'.1)), dite_eq_left_of_eq_true (eq_true hv'.2),
          List.getD_eq_getElem x.items _ (by omega)]
    exact ⟨sub, hsub, (hsum_eq Knapsack.Item.weight I.weightNat hweight) ▸ hSw,
      (hsum_eq Knapsack.Item.value I.valueNat hvalue) ▸ hSv⟩
  · classical
    rintro ⟨s, hs, hsw, hsv⟩
    obtain ⟨b, hb_len, rfl⟩ : ∃ b : List Bool, b.length = m ∧ maskSelect x.items b = s := by
      clear hsw hsv
      change ∃ b : List Bool, b.length = x.items.length ∧ maskSelect x.items b = s
      generalize x.items = l at hs ⊢
      induction hs with
      | slnil => exact ⟨[], rfl, rfl⟩
      | cons a _ ih =>
        obtain ⟨b, hb, hmb⟩ := ih
        exact ⟨false :: b, by simp [hb], by simp [maskSelect_cons, hmb]⟩
      | cons_cons a _ ih =>
        obtain ⟨b, hb, hmb⟩ := ih
        exact ⟨true :: b, by simp [hb], by simp [maskSelect_cons, hmb]⟩
    let S₀ : Finset ℕ := (Finset.range m).filter (fun j ↦ b.getD j false = true) |>.image
      (fun j ↦ P - 1 + j)
    let V' : Finset ℕ := Finset.Ico (P - 1) (2 * P - 1)
    let F : Finset ℕ := (V' \ S₀).image (fun u ↦ (u - 1) / 2) |>.filter (fun u ↦ u < P - 1)
    let Urem : Finset ℕ := Finset.range (P - 1) \ F
    let Gtop : SimpleGraph {u // u ∈ Urem} := I.graph.toSimpleGraph.induce {u | u ∈ Urem}
    obtain ⟨Msub, _, hMmin⟩ := exists_isMinimalVertexCover_subset (G := Gtop)
      (C := Set.univ) SimpleGraph.isVertexCover_univ
    let M : Finset ℕ := (Finset.univ.filter fun u : {u // u ∈ Urem} ↦ u ∈ Msub).image Subtype.val
    let L : Finset ℕ := (V' \ S₀).biUnion fun u ↦ {2 * u + 1, 2 * u + 2}
    let W : Finset ℕ := M ∪ F ∪ S₀ ∪ L
    have hM_sub : M ⊆ Urem := fun u hu ↦ by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu; exact y.2
    have hF_sub : F ⊆ Finset.range (P - 1) := fun u hu ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
    have hS₀_sub : S₀ ⊆ V' := fun u hu ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hL_sub : L ⊆ Finset.Ico (2 * P - 1) (4 * P - 1) := fun u hu ↦ by
      obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.mp hu
      have hv' := Finset.mem_Ico.mp (Finset.mem_sdiff.mp hv).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at huv
      exact Finset.mem_Ico.mpr (by rcases huv with rfl | rfl <;> omega)
    have hWV : ∀ v ∈ W, v ∈ I.graph.vertices := fun v hv ↦ by
      rw [hverts]
      simp only [W, Finset.mem_union] at hv
      rcases hv with ((hv | hv) | hv) | hv
      · have := Finset.mem_range.mp (Finset.mem_sdiff.mp (hM_sub hv)).1; omega
      · have := Finset.mem_range.mp (hF_sub hv); omega
      · have := Finset.mem_Ico.mp (hS₀_sub hv); omega
      · have := Finset.mem_Ico.mp (hL_sub hv); omega
    have hW_cov : ∀ u ∈ I.graph.vertices, ∀ v ∈ I.graph.vertices,
        I.graph.toSimpleGraph.Adj u v → u ∈ W ∨ v ∈ W := by
      have hdir (a b : ℕ) (hb : b < 2 * P - 1) (ha : a = 2 * b + 1 ∨ a = 2 * b + 2) :
          a ∈ W ∨ b ∈ W := by
        by_cases hbU : b < P - 1
        · by_cases hbF : b ∈ F
          · exact Or.inr (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_right _ hbF)))
          · by_cases haU : a < P - 1
            · by_cases haF : a ∈ F
              · exact Or.inl (Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_union_right _ haF)))
              · have haR : a ∈ Urem := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr haU, haF⟩
                have hbR : b ∈ Urem := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hbU, hbF⟩
                have hadj : Gtop.Adj ⟨a, haR⟩ ⟨b, hbR⟩ :=
                  (knapsackToMinimalVCKnapsackTree_adj_iff x).mpr (Or.inl ⟨hb, ha⟩)
                rcases hMmin.isVertexCover hadj with haM | hbM
                · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_left _ (Finset.mem_image.mpr
                      ⟨⟨a, haR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haM⟩, rfl⟩))))
                · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_left _ (Finset.mem_image.mpr
                      ⟨⟨b, hbR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbM⟩, rfl⟩))))
            · have haV' : a ∈ V' := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              by_cases haS : a ∈ S₀
              · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ haS))
              · exfalso; apply hbF
                refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
                  ⟨a, Finset.mem_sdiff.mpr ⟨haV', haS⟩, by omega⟩, hbU⟩
        · have hbV' : b ∈ V' := Finset.mem_Ico.mpr ⟨by omega, hb⟩
          by_cases hbS : b ∈ S₀
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ hbS))
          · exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨b, Finset.mem_sdiff.mpr ⟨hbV', hbS⟩, by rcases ha with rfl | rfl <;> simp⟩))
      intro u _ v _ huv
      rw [knapsackToMinimalVCKnapsackTree_adj_iff] at huv
      rcases huv with ⟨hv, hu⟩ | ⟨hu, hv⟩
      · exact hdir u v hv hu
      · exact (hdir v u hu hv).symm
    have hW_priv : ∀ u ∈ W, ∃ v ∈ I.graph.vertices, I.graph.toSimpleGraph.Adj u v ∧ v ∉ W := by
      intro u hu
      simp only [W, Finset.mem_union] at hu
      rcases hu with ((huM | huF) | huS) | huL
      · obtain ⟨⟨u, huR⟩, huM', rfl⟩ := Finset.mem_image.mp huM
        obtain ⟨⟨v, hvR⟩, huv, hvM⟩ :=
          (isMinimalVertexCover_iff_exists_adj_notMem.mp hMmin).2 ⟨u, huR⟩
            (Finset.mem_filter.mp huM').2
        have hvlt : v < 4 * P - 1 := by
          have := Finset.mem_range.mp (Finset.mem_sdiff.mp hvR).1; omega
        refine ⟨v, (hverts v).mpr hvlt, huv, ?_⟩
        intro hvW; simp only [W, Finset.mem_union] at hvW
        have hvU : v < P - 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hvR).1
        have hvF : v ∉ F := (Finset.mem_sdiff.mp hvR).2
        rcases hvW with ((hvM' | hvF') | hvS') | hvL'
        · obtain ⟨⟨w, hwR⟩, hwM', rfl⟩ := Finset.mem_image.mp hvM'
          exact hvM (Finset.mem_filter.mp hwM').2
        · exact hvF hvF'
        · have := (Finset.mem_Ico.mp (hS₀_sub hvS')).1; omega
        · have := (Finset.mem_Ico.mp (hL_sub hvL')).1; omega
      · obtain ⟨huImg, huLt⟩ := Finset.mem_filter.mp huF
        obtain ⟨v, hvDiff, hvEq⟩ := Finset.mem_image.mp huImg
        have hvV' := Finset.mem_Ico.mp (Finset.mem_sdiff.mp hvDiff).1
        have hvNotS := (Finset.mem_sdiff.mp hvDiff).2
        have hult : u < 2 * nextPow2 x.items.length - 1 := by
          dsimp only [P, m] at huLt; omega
        refine ⟨v, (hverts v).mpr (by omega),
          (knapsackToMinimalVCKnapsackTree_adj_iff x).mpr (Or.inr ⟨hult, by omega⟩), ?_⟩
        intro hvW; simp only [W, Finset.mem_union] at hvW
        rcases hvW with ((hvM' | hvF') | hvS') | hvL'
        · have := Finset.mem_range.mp (Finset.mem_sdiff.mp (hM_sub hvM')).1; omega
        · have := Finset.mem_range.mp (hF_sub hvF'); omega
        · exact hvNotS hvS'
        · have := (Finset.mem_Ico.mp (hL_sub hvL')).1; omega
      · have huV' := Finset.mem_Ico.mp (hS₀_sub huS)
        refine ⟨2 * u + 1, (hverts _).mpr (by omega),
          (knapsackToMinimalVCKnapsackTree_adj_iff x).mpr (Or.inr ⟨huV'.2, Or.inl rfl⟩), ?_⟩
        intro hvW; simp only [W, Finset.mem_union] at hvW
        rcases hvW with ((hvM' | hvF') | hvS') | hvL'
        · have := Finset.mem_range.mp (Finset.mem_sdiff.mp (hM_sub hvM')).1; omega
        · have := Finset.mem_range.mp (hF_sub hvF'); omega
        · have := (Finset.mem_Ico.mp (hS₀_sub hvS')).2; omega
        · obtain ⟨v, hvDiff, hvEq⟩ := Finset.mem_biUnion.mp hvL'
          have hvNotS := (Finset.mem_sdiff.mp hvDiff).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvEq
          have : v = u := by rcases hvEq with h | h <;> omega
          exact hvNotS (this ▸ huS)
      · obtain ⟨v, hvDiff, hvEq⟩ := Finset.mem_biUnion.mp huL
        have hvV' := Finset.mem_Ico.mp (Finset.mem_sdiff.mp hvDiff).1
        have hvNotS := (Finset.mem_sdiff.mp hvDiff).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvEq
        refine ⟨v, (hverts v).mpr (by omega),
          (knapsackToMinimalVCKnapsackTree_adj_iff x).mpr (Or.inl ⟨hvV'.2, hvEq⟩), ?_⟩
        intro hvW; simp only [W, Finset.mem_union] at hvW
        rcases hvW with ((hvM' | hvF') | hvS') | hvL'
        · have := Finset.mem_range.mp (Finset.mem_sdiff.mp (hM_sub hvM')).1; omega
        · have := Finset.mem_range.mp (hF_sub hvF'); omega
        · exact hvNotS hvS'
        · have := (Finset.mem_Ico.mp (hL_sub hvL')).1; omega
    have hW_inter : W.filter (fun v ↦ P - 1 ≤ v ∧ v < P - 1 + m) = S₀ := by
      ext v
      simp only [Finset.mem_filter, W, Finset.mem_union]
      constructor
      · rintro ⟨((hvM | hvF) | hvS) | hvL, h1, h2⟩
        · have := Finset.mem_range.mp (Finset.mem_sdiff.mp (hM_sub hvM)).1; omega
        · have := Finset.mem_range.mp (hF_sub hvF); omega
        · exact hvS
        · have := (Finset.mem_Ico.mp (hL_sub hvL)).1; omega
      · intro hvS
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hvS
        have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        exact ⟨Or.inl (Or.inr (Finset.mem_image.mpr ⟨j, hj, rfl⟩)), by omega, by omega⟩
    have hW_sum (f : Knapsack.Item → ℕ) (g : ℕ → ℕ)
        (hg : ∀ v < 4 * P - 1,
          g v = if h : P - 1 ≤ v ∧ v < P - 1 + m then f (x.items[v - (P - 1)]'(by omega)) else 0) :
        ∑ v ∈ W, g v = ((maskSelect x.items b).map f).sum := by
      have hW1 : ∑ v ∈ W, g v = ∑ v ∈ S₀, g v := by
        rw [← Finset.sum_filter_add_sum_filter_not W (fun v ↦ P - 1 ≤ v ∧ v < P - 1 + m),
          hW_inter]
        have hz : ∑ v ∈ W.filter (fun v ↦ ¬(P - 1 ≤ v ∧ v < P - 1 + m)), g v = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by
            simp only [hg v ((hverts v).mp (hWV v (Finset.mem_filter.mp hv).1)),
              (Finset.mem_filter.mp hv).2, ↓reduceDIte]
        omega
      rw [hW1, sum_maskSelect_map f x.items b hb_len,
        Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      rw [hg (P - 1 + j) (by omega), dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega⟩),
        List.getD_eq_getElem x.items _ hjlt]
      simp
    exact ⟨W, hWV, hW_cov, hW_priv,
      (hW_sum Knapsack.Item.weight I.weightNat hweight) ▸ hsw,
      (hW_sum Knapsack.Item.value I.valueNat hvalue) ▸ hsv⟩

/-- `knapsackToMinimalVCKnapsackTree` is polynomial-time under binary encoding. -/
@[fun_prop]
theorem computableInPolyTime_knapsackToMinimalVCKnapsackTree :
    ComputableInPolyTime knapsackToMinimalVCKnapsackTree encKnapsack encVCKnapsack := by
  have hm : ComputableInPolyTime (fun x : KnapsackInstance ↦ x.items.length)
      encKnapsack encUnary :=
    (length_list Knapsack.encItem).comp (encKnapsack_items_polyTime id')
  have hP : ComputableInPolyTime (fun x : KnapsackInstance ↦ nextPow2 x.items.length)
      encKnapsack encUnary := by
    unfold nextPow2
    refine foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encUnary)
      (encB := encUnary)
      (step := fun (n p _ : ℕ) ↦ if p < n then p + p else p)
      hm (range.comp hm) (const 1)
      (by
        have hlt : ComputableInPolyTime
            (fun q : (ℕ × ℕ) × ℕ ↦ decide (q.1.2 < q.1.1))
            (encPair (encPair encUnary encUnary) encUnary) encBool :=
          unary_lt' ((snd encUnary encUnary).comp (fst _ _))
            ((fst encUnary encUnary).comp (fst _ _))
        simpa [Function.comp_def] using hlt.ite'
          (unary_add' ((snd encUnary encUnary).comp (fst _ _))
            ((snd encUnary encUnary).comp (fst _ _)))
          ((snd encUnary encUnary).comp (fst _ _)))
      (B := fun x ↦ 2 * x.items.length + 1)
      (unary_add' (unary_mul' (const 2) hm) (const 1)).polyBounded
      (fun x i _ ↦ by
        have hstep : ∀ k,
            ((List.range k).foldl
              (fun p _ ↦ if p < x.items.length then p + p else p) 1) ≤
              2 * x.items.length + 1 := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            split_ifs <;> omega
        rw [List.take_range, encUnary_apply, List.length_replicate]
        exact hstep _)
  have hverts : ComputableInPolyTime
      (fun x : KnapsackInstance ↦ List.range (4 * nextPow2 x.items.length - 1))
      encKnapsack (encList encNat) := by
    simpa [Function.comp_def] using
      (map unary_to_binary).comp (range.comp (unary_sub' (unary_mul' (const 4) hP) (const 1)))
  have hedges : ComputableInPolyTime
      (fun x : KnapsackInstance ↦
        (List.range (2 * nextPow2 x.items.length - 1)).flatMap fun u ↦
          [(2 * u + 1, u), (2 * u + 2, u)])
      encKnapsack (encList (encPair encNat encNat)) := by
    have hstep : ComputableInPolyTime
        (fun u : ℕ ↦ [(2 * u + 1, u), (2 * u + 2, u)])
        encUnary (encList (encPair encNat encNat)) := by
      have hp1 : ComputableInPolyTime (fun u : ℕ ↦ (2 * u + 1, u)) encUnary
          (encPair encNat encNat) :=
        (unary_to_binary.comp (unary_add' (unary_mul' (const 2) id') (const 1))).prod
          unary_to_binary
      have hp2 : ComputableInPolyTime (fun u : ℕ ↦ (2 * u + 2, u)) encUnary
          (encPair encNat encNat) :=
        (unary_to_binary.comp (unary_add' (unary_mul' (const 2) id') (const 2))).prod
          unary_to_binary
      exact cons' hp1 (cons' hp2 (const []))
    exact flatMapWithInput (range.comp (unary_sub' (unary_mul' (const 2) hP) (const 1)))
      (hstep.comp (snd encKnapsack encUnary))
  have hG : ComputableInPolyTime
      (fun x : KnapsackInstance ↦ (knapsackToMinimalVCKnapsackTree x).graph)
      encKnapsack encGraph := encGraph_mk_polyTime hverts hedges
  have hw : ComputableInPolyTime
      (fun x : KnapsackInstance ↦ (knapsackToMinimalVCKnapsackTree x).weights)
      encKnapsack (encList encNat) := by
    have hz1 : ComputableInPolyTime
        (fun x : KnapsackInstance ↦ List.replicate (nextPow2 x.items.length - 1) 0)
        encKnapsack (encList encNat) :=
      replicate (unary_sub' hP (const 1)) (const 0)
    have hmw : ComputableInPolyTime
        (fun x : KnapsackInstance ↦ x.items.map Knapsack.Item.weight)
        encKnapsack (encList encNat) :=
      (map (Knapsack.encItem_weight_polyTime id')).comp (encKnapsack_items_polyTime id')
    have hz2 : ComputableInPolyTime
        (fun x : KnapsackInstance ↦ List.replicate (3 * nextPow2 x.items.length - x.items.length) 0)
        encKnapsack (encList encNat) :=
      replicate (unary_sub' (unary_mul' (const 3) hP) hm) (const 0)
    exact listAppend' (listAppend' hz1 hmw) hz2
  have hv : ComputableInPolyTime
      (fun x : KnapsackInstance ↦ (knapsackToMinimalVCKnapsackTree x).values)
      encKnapsack (encList encNat) := by
    have hz1 : ComputableInPolyTime
        (fun x : KnapsackInstance ↦ List.replicate (nextPow2 x.items.length - 1) 0)
        encKnapsack (encList encNat) :=
      replicate (unary_sub' hP (const 1)) (const 0)
    have hmv : ComputableInPolyTime
        (fun x : KnapsackInstance ↦ x.items.map Knapsack.Item.value)
        encKnapsack (encList encNat) :=
      (map (Knapsack.encItem_value_polyTime id')).comp (encKnapsack_items_polyTime id')
    have hz2 : ComputableInPolyTime
        (fun x : KnapsackInstance ↦ List.replicate (3 * nextPow2 x.items.length - x.items.length) 0)
        encKnapsack (encList encNat) :=
      replicate (unary_sub' (unary_mul' (const 3) hP) hm) (const 0)
    exact listAppend' (listAppend' hz1 hmv) hz2
  exact encVCKnapsack_mk_polyTime hG hw hv (encKnapsack_capacity_polyTime id')
    (encKnapsack_goal_polyTime id')

/-- **Theorem**: `MinimalVCKnapsackTree` is NP-complete. -/
theorem MinimalVCKnapsackTree_npComplete : NPComplete encVCKnapsack MinimalVCKnapsackTree :=
  ⟨MinimalVCKnapsackTree_mem_NP,
    Knapsack_npHard.trans
      ⟨knapsackToMinimalVCKnapsackTree, computableInPolyTime_knapsackToMinimalVCKnapsackTree,
        fun x ↦ (knapsackToMinimalVCKnapsackTree_mem_iff x).symm⟩⟩

/-! ### Section 3: Observation `\label{obs:minvckp-not-poly}` on `MinVCKnapsack` -/

/-- Trivial no-instance of `VCKnapsack` (and `MinVCKnapsack`) with empty graph and target `1`. -/
@[expose] def trivialNoVCK : VCKnapsackInst := ⟨⟨[], []⟩, [], [], 0, 1⟩

private lemma trivialNoVCK_not_mem : trivialNoVCK ∉ VCKnapsack := by
  rw [mem_VCKnapsack_iff]
  rintro ⟨S, hSV, _, _, hSv⟩
  have hS0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    simpa [trivialNoVCK] using hSV v hv
  subst hS0; simp [trivialNoVCK] at hSv

/-- Reduction from `VertexCover` to `MinVCKnapsack`: assign weight `1` and value `0`, with
`size = k` and `target = 0` (capping `k > n` to `trivialNoVCK`). -/
@[expose] def vertexCoverToMinVCKnapsack (x : VertexCoverInstance) : VCKnapsackInst :=
  let n := x.graph.distinctVertices.length
  let m := min n x.k
  if decide (m = x.k) then
    ⟨x.graph, List.replicate x.graph.vertices.length 1,
      List.replicate x.graph.vertices.length 0, m, 0⟩
  else trivialNoVCK

/-- Correctness of `vertexCoverToMinVCKnapsack`. -/
theorem vertexCoverToMinVCKnapsack_mem_iff (x : VertexCoverInstance) :
    vertexCoverToMinVCKnapsack x ∈ MinVCKnapsack ↔ x ∈ VertexCover := by
  unfold vertexCoverToMinVCKnapsack; dsimp only
  split_ifs with hmk
  · have hmeq : min x.graph.distinctVertices.length x.k = x.k := of_decide_eq_true hmk
    have hkn : x.k ≤ x.graph.vertices.toFinset.card := by
      rw [← x.graph.length_distinctVertices]; omega
    constructor
    · rintro ⟨U, hUmin, hUw, _⟩
      have hcard : U.card ≤ x.k := by
        have hsum : ∑ u ∈ U, (⟨x.graph, List.replicate x.graph.vertices.length 1,
            List.replicate x.graph.vertices.length 0, x.k, 0⟩ : VCKnapsackInst).weightOf u =
            U.card := by
          trans ∑ _u ∈ U, 1
          · refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp [VCKnapsackInst.weightOf_eq_weightNat, VCKnapsackInst.weightNat_eq_getD,
              List.idxOf_lt_length_iff.mpr u.2]
          · simp
        rw [hmeq, hsum] at hUw; exact hUw
      rw [mem_VertexCover_iff_exists_card_le]
      have hcov : x.graph.induced.IsVertexCover (U : Set _) := hUmin.isVertexCover
      refine ⟨hkn, U.map (.subtype _),
        fun v hv ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hv; exact u.2,
        fun u hu v hv huv ↦
          (hcov (show x.graph.induced.Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)).imp
            (Finset.mem_map_of_mem _) (Finset.mem_map_of_mem _),
        by simpa using hcard⟩
    · intro hx
      obtain ⟨U, hUmin⟩ := exists_isMinVertexCover_finset x.graph.induced
      obtain ⟨S, hSV, hScov, hScard⟩ := mem_VertexCover_iff.mp hx
      have hSsub : (S.subtype (· ∈ x.graph.vertices)).map (.subtype _) = S :=
        (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr hSV)
      have hScov' : x.graph.induced.IsVertexCover
          ((S.subtype (· ∈ x.graph.vertices) : Finset _) : Set _) := fun u v huv ↦ by
        simpa [Finset.mem_subtype] using hScov u.1 u.2 v.1 v.2 huv
      have hUle : U.card ≤ x.k := by
        have h1 := (isMinVertexCover_iff_forall_card_le.mp hUmin).2 _ hScov'
        have hScard_sub : (S.subtype (· ∈ x.graph.vertices)).card = S.card := by
          rw [← Finset.card_map (.subtype _), hSsub]
        omega
      refine ⟨U, hUmin, ?_, Nat.zero_le _⟩
      have hsum : ∑ u ∈ U, (⟨x.graph, List.replicate x.graph.vertices.length 1,
          List.replicate x.graph.vertices.length 0, x.k, 0⟩ : VCKnapsackInst).weightOf u =
          U.card := by
        trans ∑ _u ∈ U, 1
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [VCKnapsackInst.weightOf_eq_weightNat, VCKnapsackInst.weightNat_eq_getD,
            List.idxOf_lt_length_iff.mpr u.2]
        · simp
      rw [hmeq]; exact hsum.le.trans hUle
  · have hlt : x.graph.vertices.toFinset.card < x.k := by
      have hne : min x.graph.distinctVertices.length x.k ≠ x.k := fun h ↦ hmk (decide_eq_true h)
      rw [← x.graph.length_distinctVertices]; omega
    refine ⟨fun h ↦ (trivialNoVCK_not_mem (minimalVCKnapsack_subset_vcknapsack
      (minVCKnapsack_subset_minimalVCKnapsack h))).elim, fun h ↦ ?_⟩
    have := (mem_VertexCover_iff_exists_card_le.mp h).1; omega

/-- **Strong NP-hardness of `MinVCKnapsack`**. -/
theorem MinVCKnapsack_npHard_unary : NPHard encVCKnapsackUnary MinVCKnapsack := by
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := by fun_prop
  have hm : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ min x.graph.distinctVertices.length x.k)
      encVertexCoverInstance encUnary :=
    binary_min_unary' hn (encVertexCoverInstance_k_polyTime id')
  have hcond : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ decide (min x.graph.distinctVertices.length x.k = x.k))
      encVertexCoverInstance encBool :=
    decide_eq' (unary_to_binary.comp hm) (encVertexCoverInstance_k_polyTime id')
  have hred : ComputableInPolyTime vertexCoverToMinVCKnapsack
      encVertexCoverInstance encVCKnapsackUnary := by
    unfold vertexCoverToMinVCKnapsack
    exact hcond.ite'
      (encVCKnapsackUnary_mk_polyTime (by fun_prop) (replicate (by fun_prop) (const 1))
        (replicate (by fun_prop) (const 0)) hm (const 0))
      (const trivialNoVCK)
  exact VertexCover_npHard.trans
    ⟨vertexCoverToMinVCKnapsack, hred, fun x ↦ (vertexCoverToMinVCKnapsack_mem_iff x).symm⟩

/-- Binary NP-hardness of `MinVCKnapsack`. -/
theorem MinVCKnapsack_npHard : NPHard encVCKnapsack MinVCKnapsack :=
  MinVCKnapsack_npHard_unary.trans (polyTimeReducible_id_unary_binary MinVCKnapsack)

/-- Trivial yes-instance of `MinVCKnapsack` (single isolated vertex, empty minimum cover). -/
@[expose] def trivialYesMinVCKnapsack : VCKnapsackInst := ⟨⟨[0], []⟩, [0], [0], 0, 0⟩

private lemma trivialYesMinVCKnapsack_mem : trivialYesMinVCKnapsack ∈ MinVCKnapsack := by
  refine ⟨∅, ?_, by rw [Finset.sum_empty]; exact Nat.zero_le _,
    by rw [Finset.sum_empty]; exact Nat.zero_le _⟩
  rw [isMinVertexCover_iff_forall_card_le]
  exact ⟨fun u v huv ↦ by
      have : u = v := Subtype.ext (by
        have hu := u.2; have hv := v.2; simp [trivialYesMinVCKnapsack] at hu hv; omega)
      exact (huv.ne this).elim,
    fun _ _ ↦ Nat.zero_le _⟩

/-- Reduction from `VertexCoverᶜ` to `MinVCKnapsack`: when `k < n`, assign weight `0` and value
`1`, with `size = 0` and `target = k + 1` (so a minimum cover achieves value `≥ k + 1` iff
`τ(G) ≥ k + 1` iff `(G, k) ∉ VertexCover`); map `k > n` to a trivial yes-instance and `k = n` to
a trivial no-instance. -/
@[expose] def vertexCoverComplToMinVCKnapsack (x : VertexCoverInstance) : VCKnapsackInst :=
  let n := x.graph.distinctVertices.length
  let m := min n x.k
  if decide (m = x.k) then
    if decide (m < n) then
      ⟨x.graph, List.replicate x.graph.vertices.length 0,
        List.replicate x.graph.vertices.length 1, 0, m + 1⟩
    else trivialNoVCK
  else trivialYesMinVCKnapsack

/-- Correctness of `vertexCoverComplToMinVCKnapsack`. -/
theorem vertexCoverComplToMinVCKnapsack_mem_iff (x : VertexCoverInstance) :
    vertexCoverComplToMinVCKnapsack x ∈ MinVCKnapsack ↔ x ∈ VertexCoverᶜ := by
  unfold vertexCoverComplToMinVCKnapsack; dsimp only
  split_ifs with hmk hlt
  · have hmeq : min x.graph.distinctVertices.length x.k = x.k := of_decide_eq_true hmk
    have hklt : x.k < x.graph.distinctVertices.length := hmeq ▸ of_decide_eq_true hlt
    have hkn : x.k ≤ x.graph.vertices.toFinset.card := by
      rw [← x.graph.length_distinctVertices]; omega
    rw [Set.mem_compl_iff]
    constructor
    · rintro ⟨U, hUmin, _, hUv⟩ hVC
      obtain ⟨S, hSV, hScov, hScard⟩ := mem_VertexCover_iff.mp hVC
      have hSsub : (S.subtype (· ∈ x.graph.vertices)).map (.subtype _) = S :=
        (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr hSV)
      have hScov' : x.graph.induced.IsVertexCover
          ((S.subtype (· ∈ x.graph.vertices) : Finset _) : Set _) := fun u v huv ↦ by
        simpa [Finset.mem_subtype] using hScov u.1 u.2 v.1 v.2 huv
      have hUle : U.card ≤ x.k := by
        have h1 := (isMinVertexCover_iff_forall_card_le.mp hUmin).2 _ hScov'
        have hScard_sub : (S.subtype (· ∈ x.graph.vertices)).card = S.card := by
          rw [← Finset.card_map (.subtype _), hSsub]
        omega
      have hsum : ∑ u ∈ U, (⟨x.graph, List.replicate x.graph.vertices.length 0,
          List.replicate x.graph.vertices.length 1, 0, x.k + 1⟩ : VCKnapsackInst).valueOf u =
          U.card := by
        trans ∑ _u ∈ U, 1
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [VCKnapsackInst.valueOf_eq_valueNat, VCKnapsackInst.valueNat_eq_getD,
            List.idxOf_lt_length_iff.mpr u.2]
        · simp
      rw [hmeq, hsum] at hUv; dsimp only at hUv; omega
    · intro hnotVC
      obtain ⟨U, hUmin⟩ := exists_isMinVertexCover_finset x.graph.induced
      have hUgt : x.k + 1 ≤ U.card := by
        by_contra hle; apply hnotVC
        rw [mem_VertexCover_iff_exists_card_le]
        have hcov : x.graph.induced.IsVertexCover (U : Set _) := hUmin.isVertexCover
        refine ⟨hkn, U.map (.subtype _),
          fun v hv ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hv; exact u.2,
          fun u hu v hv huv ↦
            (hcov (show x.graph.induced.Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)).imp
              (Finset.mem_map_of_mem _) (Finset.mem_map_of_mem _),
          by simpa using (show U.card ≤ x.k by omega)⟩
      refine ⟨U, hUmin, ?_, ?_⟩
      · have hsum : ∑ u ∈ U, (⟨x.graph, List.replicate x.graph.vertices.length 0,
            List.replicate x.graph.vertices.length 1, 0, x.k + 1⟩ : VCKnapsackInst).weightOf u =
            0 :=
          Finset.sum_eq_zero fun u _ ↦ by
            simp [VCKnapsackInst.weightOf_eq_weightNat, VCKnapsackInst.weightNat_eq_getD,
              List.idxOf_lt_length_iff.mpr u.2]
        rw [hmeq]; exact hsum.le
      · have hsum : ∑ u ∈ U, (⟨x.graph, List.replicate x.graph.vertices.length 0,
            List.replicate x.graph.vertices.length 1, 0, x.k + 1⟩ : VCKnapsackInst).valueOf u =
            U.card := by
          trans ∑ _u ∈ U, 1
          · refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp [VCKnapsackInst.valueOf_eq_valueNat, VCKnapsackInst.valueNat_eq_getD,
              List.idxOf_lt_length_iff.mpr u.2]
          · simp
        rw [hmeq]; dsimp only; omega
  · have hmeq : min x.graph.distinctVertices.length x.k = x.k := of_decide_eq_true hmk
    have hkeq : x.k = x.graph.vertices.toFinset.card := by
      have hge : x.graph.distinctVertices.length ≤ min x.graph.distinctVertices.length x.k :=
        Nat.le_of_not_lt (fun h ↦ hlt (decide_eq_true h))
      rw [← x.graph.length_distinctVertices]; omega
    have hxmem : x ∈ VertexCover := by
      rw [mem_VertexCover_iff_exists_card_le]
      exact ⟨hkeq.le, x.graph.vertices.toFinset, fun _ hv ↦ List.mem_toFinset.mp hv,
        fun u hu _ _ _ ↦ Or.inl (List.mem_toFinset.mpr hu), hkeq.ge⟩
    exact ⟨fun h ↦ (trivialNoVCK_not_mem (minimalVCKnapsack_subset_vcknapsack
      (minVCKnapsack_subset_minimalVCKnapsack h))).elim, fun h ↦ (h hxmem).elim⟩
  · have hgt : x.graph.vertices.toFinset.card < x.k := by
      have hne : min x.graph.distinctVertices.length x.k ≠ x.k := fun h ↦ hmk (decide_eq_true h)
      rw [← x.graph.length_distinctVertices]; omega
    exact ⟨fun _ hVC ↦ by have := (mem_VertexCover_iff_exists_card_le.mp hVC).1; omega,
      fun _ ↦ trivialYesMinVCKnapsack_mem⟩

/-- **Strong coNP-hardness of `MinVCKnapsack`**. -/
theorem MinVCKnapsack_coNPHard_unary : coNPHard encVCKnapsackUnary MinVCKnapsack := by
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := by fun_prop
  have hm : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ min x.graph.distinctVertices.length x.k)
      encVertexCoverInstance encUnary :=
    binary_min_unary' hn (encVertexCoverInstance_k_polyTime id')
  have hcond1 : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ decide (min x.graph.distinctVertices.length x.k = x.k))
      encVertexCoverInstance encBool :=
    decide_eq' (unary_to_binary.comp hm) (encVertexCoverInstance_k_polyTime id')
  have hcond2 : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        decide (min x.graph.distinctVertices.length x.k < x.graph.distinctVertices.length))
      encVertexCoverInstance encBool :=
    unary_lt' hm hn
  have hred : ComputableInPolyTime vertexCoverComplToMinVCKnapsack
      encVertexCoverInstance encVCKnapsackUnary := by
    unfold vertexCoverComplToMinVCKnapsack
    exact hcond1.ite'
      (hcond2.ite'
        (encVCKnapsackUnary_mk_polyTime (by fun_prop) (replicate (by fun_prop) (const 0))
          (replicate (by fun_prop) (const 1)) (const 0) (unary_add' hm (const 1)))
        (const trivialNoVCK))
      (const trivialYesMinVCKnapsack)
  exact VertexCover_npComplete.compl.2.trans
    ⟨vertexCoverComplToMinVCKnapsack, hred,
      fun x ↦ (vertexCoverComplToMinVCKnapsack_mem_iff x).symm⟩

/-- Binary coNP-hardness of `MinVCKnapsack`. -/
theorem MinVCKnapsack_coNPHard : coNPHard encVCKnapsack MinVCKnapsack :=
  MinVCKnapsack_coNPHard_unary.trans (polyTimeReducible_id_unary_binary MinVCKnapsack)

/-- **Observation**: `MinVCKnapsack` belongs to `NP` (under either
binary or unary encoding) only if `NP = coNP` for every encoding. -/
theorem MinVCKnapsack_mem_NP_imp_NP_eq_coNP :
    MinVCKnapsack ∈ NP encVCKnapsack →
      ∀ {γ : Type} (enc : γ ↪ List Bool), NP enc = coNP enc := by
  intro hNP
  exact NP_eq_coNP_iff_coNP_subset_NP.mpr fun encC A hA ↦
    (MinVCKnapsack_coNPHard encC A hA).mem_NP hNP

/-- Unary counterpart of `MinVCKnapsack_mem_NP_imp_NP_eq_coNP`. -/
theorem MinVCKnapsack_mem_NP_unary_imp_NP_eq_coNP :
    MinVCKnapsack ∈ NP encVCKnapsackUnary →
      ∀ {γ : Type} (enc : γ ↪ List Bool), NP enc = coNP enc := by
  intro hNP
  exact NP_eq_coNP_iff_coNP_subset_NP.mpr fun encC A hA ↦
    (MinVCKnapsack_coNPHard_unary encC A hA).mem_NP hNP

end Papers.arxiv_2406_01057
