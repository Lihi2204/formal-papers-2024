module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Fonseca Faraj, Ernestine Großmann,
   Felix Joos, Thomas Möller, Christian Schulz, "Engineering Weighted Connectivity Augmentation
   Algorithms", arXiv:2402.07753, https://arxiv.org/abs/2402.07753. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Menger
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import CslibFrontier.Foundations.Combinatorics.WeightedCut.MinCutBetween
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Connectivity Augmentation: Cuts, Cactus Graphs, and Core Definitions

Core mathematical definitions and structural theorems for `arXiv:2402.07753` ("Engineering Weighted
Connectivity Augmentation Algorithms", Section 2 and Appendix A), built on Mathlib's `SimpleGraph`,
TauCeti's `SimpleGraph.edgeConnectivity`, and CslibFrontier's `Cslib.WeightedCut` and
`Cslib.Algorithms.Lean.MaxFlow.Menger`.

## Main definitions

- `simpleGraphWeight`: symmetric `0`/`1` multigraph weight matrix of a `SimpleGraph`.
- `minCuts`, `rootedMinCuts`, `cutIndicator`: minimum cuts, root-canonicalized minimum cuts, and
  the `{0, 1}` cut-crossing indicator from Section 2.
- `linkSimpleGraph`, `addLinkWeights`, `setCost`, `CoversAllMinCuts`, `IsValidWCAP`,
  `IsValidSimpleWCAP`: the Weighted Connectivity Augmentation Problem (WCAP) on weighted multigraphs
  and simple graphs.
- `IsCactus`, `IsTreeEdge`, `IsCycleEdge`, `cactusWeightDoubled`, `cactusWeight`: cactus graphs and
  their weighted minimum-cut edge weighting (tree edges weight `k`, cycle edges weight `k / 2`,
  represented integrally in doubled scale as `2 * k` and `k`).
- `IsCactusRepresentation`, `cactusLinks`, `cactusLinkGraph`, `IsLinkLift`: cactus representation
  of all minimum cuts of a graph and its projected link graph keeping cheapest parallel links.

## Main results

- `isEdgeConnected_iff_le_minCut`, `edgeConnectivity_eq_minCut`: equivalence between edge
  connectivity and minimum cut weight on finite simple graphs with at least two vertices.
- `isValidWCAP_iff_coversAllMinCuts`, `isValidSimpleWCAP_iff_coversAllMinCuts`: valid WCAP
  augmentations are precisely link sets covering every minimum cut.
- `IsCactus.two_mul_card_edgeFinset_le`: every finite cactus satisfies
  `2 * |E_c| ≤ 3 * (|V_c| - 1)`.
- `two_mul_k_dvd_cutWeight_cactus`, `minCutBetween_cactusWeightDoubled`,
  `minCut_cactusWeightDoubled`: cut-weight divisibility and exact pairwise/global minimum cut
  weight `2 * k` in a weighted cactus.
-/

public section

namespace Papers.arxiv_2402_07753

open Cslib.WeightedCut

/-! ### Simple Graph Weight Matrices and Edge Connectivity -/

section SimpleGraphCuts

variable {V : Type*}

/-- Symmetric `0`/`1` weight matrix associated with a simple graph `G`. -/
def simpleGraphWeight (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  if G.Adj u v then 1 else 0

@[simp]
theorem simpleGraphWeight_apply_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : G.Adj u v) : simpleGraphWeight G u v = 1 := by
  simp [simpleGraphWeight, h]

@[simp]
theorem simpleGraphWeight_apply_of_not_adj {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : ¬ G.Adj u v) : simpleGraphWeight G u v = 0 := by
  simp [simpleGraphWeight, h]

/-- `simpleGraphWeight G` is a loopless symmetric multigraph weight matrix. -/
theorem isMultigraph_simpleGraphWeight (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsMultigraph (simpleGraphWeight G) := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · simp only [simpleGraphWeight, G.adj_comm]
  · simp [simpleGraphWeight]

/-- Link-set graph on `V` formed by a finite set of undirected pairs `S` (ignoring self-loops). -/
def linkSimpleGraph (S : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (S : Set (Sym2 V))

theorem linkSimpleGraph_adj (S : Finset (Sym2 V)) (u v : V) :
    (linkSimpleGraph S).Adj u v ↔ s(u, v) ∈ S ∧ u ≠ v := by
  simp [linkSimpleGraph, SimpleGraph.fromEdgeSet_adj]

theorem linkSimpleGraph_edgeSet_subset (S : Finset (Sym2 V)) :
    (linkSimpleGraph S).edgeSet ⊆ (S : Set (Sym2 V)) := by
  intro e he
  induction e using Sym2.ind with
  | _ u v => exact ((linkSimpleGraph_adj S u v).mp he).1

theorem linkSimpleGraph_edgeSet_eq (S : Finset (Sym2 V)) (hnd : ∀ l ∈ S, ¬ l.IsDiag) :
    (linkSimpleGraph S).edgeSet = (S : Set (Sym2 V)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, linkSimpleGraph_adj]
    exact ⟨fun h => h.1, fun h => ⟨h, fun huv => hnd s(u, v) h (by simp [huv])⟩⟩

/-- Cut-crossing indicator `cut(c, e) ∈ {0, 1}` from Section 2 (`main.tex:201`). -/
def cutIndicator [DecidableEq V] (c : Finset V) (e : Sym2 V) : ℕ :=
  if SimpleGraph.crossesCut c e then 1 else 0

theorem cutIndicator_eq_one_iff [DecidableEq V] (c : Finset V) (e : Sym2 V) :
    cutIndicator c e = 1 ↔ SimpleGraph.crossesCut c e = true := by
  simp [cutIndicator]

theorem cutIndicator_eq_zero_iff [DecidableEq V] (c : Finset V) (e : Sym2 V) :
    cutIndicator c e = 0 ↔ SimpleGraph.crossesCut c e = false := by
  simp [cutIndicator]

theorem cutIndicator_le_one [DecidableEq V] (c : Finset V) (e : Sym2 V) :
    cutIndicator c e ≤ 1 := by
  unfold cutIndicator
  split_ifs <;> omega

theorem crossesCut_mk_iff [DecidableEq V] (c : Finset V) (u v : V) :
    SimpleGraph.crossesCut c s(u, v) = true ↔ (u ∈ c ∧ v ∉ c) ∨ (u ∉ c ∧ v ∈ c) := by
  simp [SimpleGraph.crossesCut]
  tauto

/-- A link `l` covers a cut `c` iff its endpoints lie on opposite sides of `c`. -/
def LinkCoversCut [DecidableEq V] (c : Finset V) (l : Sym2 V) : Prop :=
  SimpleGraph.crossesCut c l = true

instance instDecidableLinkCoversCut [DecidableEq V] (c : Finset V) (l : Sym2 V) :
    Decidable (LinkCoversCut c l) :=
  inferInstanceAs (Decidable (SimpleGraph.crossesCut c l = true))

theorem linkCoversCut_iff_crossesCut [DecidableEq V] (c : Finset V) (l : Sym2 V) :
    LinkCoversCut c l ↔ SimpleGraph.crossesCut c l = true :=
  Iff.rfl

theorem cutIndicator_eq_one_of_covers [DecidableEq V] {c : Finset V} {e : Sym2 V}
    (h : LinkCoversCut c e) : cutIndicator c e = 1 :=
  (cutIndicator_eq_one_iff c e).mpr h

theorem cutIndicator_eq_zero_of_not_covers [DecidableEq V] {c : Finset V} {e : Sym2 V}
    (h : ¬ LinkCoversCut c e) : cutIndicator c e = 0 :=
  (cutIndicator_eq_zero_iff c e).mpr (Bool.eq_false_iff.mpr h)

theorem linkCoversCut_mk_iff [DecidableEq V] (c : Finset V) (u v : V) :
    LinkCoversCut c s(u, v) ↔ (u ∈ c ∧ v ∉ c) ∨ (u ∉ c ∧ v ∈ c) :=
  crossesCut_mk_iff c u v

theorem linkCoversCut_compl_iff [Fintype V] [DecidableEq V] (c : Finset V) (l : Sym2 V) :
    LinkCoversCut (Finset.univ \ c) l ↔ LinkCoversCut c l := by
  induction l using Sym2.ind with
  | _ u v =>
    simp only [linkCoversCut_mk_iff, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    tauto

/-- Link-set cost extended additively (`main.tex:204`). -/
def setCost (cost : Sym2 V → ℝ) (S : Finset (Sym2 V)) : ℝ :=
  ∑ l ∈ S, cost l

theorem setCost_eq_sum (cost : Sym2 V → ℝ) (S : Finset (Sym2 V)) :
    setCost cost S = ∑ l ∈ S, cost l := by
  rfl

/-- Weight matrix assigning weight `wLink` to every non-diagonal link in `S`. -/
def linkWeight [DecidableEq V] (S : Finset (Sym2 V)) (wLink : ℕ) (u v : V) : ℕ :=
  if u ≠ v ∧ s(u, v) ∈ S then wLink else 0

theorem linkWeight_apply_of_mem [DecidableEq V] {S : Finset (Sym2 V)} {wLink : ℕ} {u v : V}
    (hne : u ≠ v) (hmem : s(u, v) ∈ S) : linkWeight S wLink u v = wLink := by
  simp [linkWeight, hne, hmem]

theorem linkWeight_apply_of_not_mem [DecidableEq V] {S : Finset (Sym2 V)} {wLink : ℕ} {u v : V}
    (h : ¬ (u ≠ v ∧ s(u, v) ∈ S)) : linkWeight S wLink u v = 0 := by
  simp [linkWeight, h]

theorem isMultigraph_linkWeight [DecidableEq V] (S : Finset (Sym2 V)) (wLink : ℕ) :
    IsMultigraph (linkWeight S wLink) := by
  refine ⟨fun u v => ?_, fun u => by simp [linkWeight]⟩
  simp only [linkWeight, ne_comm, Sym2.eq_swap]

/-- Adding links `S` (each of weight `wLink`) to a multigraph weight matrix `W`. -/
def addLinkWeights [DecidableEq V] (W : V → V → ℕ) (S : Finset (Sym2 V)) (wLink : ℕ)
    (u v : V) : ℕ :=
  W u v + linkWeight S wLink u v

theorem addLinkWeights_apply [DecidableEq V] (W : V → V → ℕ) (S : Finset (Sym2 V)) (wLink : ℕ)
    (u v : V) : addLinkWeights W S wLink u v = W u v + linkWeight S wLink u v := by
  rfl

theorem isMultigraph_addLinkWeights [DecidableEq V] {W : V → V → ℕ} (hW : IsMultigraph W)
    (S : Finset (Sym2 V)) (wLink : ℕ) :
    IsMultigraph (addLinkWeights W S wLink) := by
  have hL := isMultigraph_linkWeight S wLink
  exact ⟨fun u v => by simp [addLinkWeights, hW.1 u v, hL.1 u v],
    fun u => by simp [addLinkWeights, hW.2 u, hL.2 u]⟩

/-- Any walk from inside `A` to outside `A` uses an edge crossing `A`. -/
theorem walk_exists_outgoingEdge {G : SimpleGraph V} {A : Finset V} {u v : V} (p : G.Walk u v)
    (hu : u ∈ A) (hv : v ∉ A) :
    ∃ e ∈ p.edges, SimpleGraph.IsOutgoingEdge G A e := by
  classical
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ A
    · obtain ⟨e, he, hout⟩ := ih hb hv
      exact ⟨e, List.mem_cons_of_mem _ he, hout⟩
    · exact ⟨s(a, b), List.mem_cons_self,
        (SimpleGraph.isOutgoingEdge_mk).mpr ⟨hab, Or.inl ⟨hu, hb⟩⟩⟩

/-- For links `S` disjoint from `E(G)`, the weight matrix of `G ⊔ linkSimpleGraph S` agrees with
`addLinkWeights (simpleGraphWeight G) S 1`. -/
theorem simpleGraphWeight_sup_linkSimpleGraph [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset (Sym2 V)) [DecidableRel (G ⊔ linkSimpleGraph S).Adj]
    (hdisj : ∀ l ∈ S, l ∉ G.edgeSet) (u v : V) :
    simpleGraphWeight (G ⊔ linkSimpleGraph S) u v =
      addLinkWeights (simpleGraphWeight G) S 1 u v := by
  unfold simpleGraphWeight addLinkWeights linkWeight
  by_cases hadj : G.Adj u v
  · have hnotS : s(u, v) ∉ S := fun h => hdisj s(u, v) h hadj
    simp [SimpleGraph.sup_adj, hadj, hnotS]
  · by_cases hS : u ≠ v ∧ s(u, v) ∈ S
    · have hadjL : (linkSimpleGraph S).Adj u v := (linkSimpleGraph_adj S u v).mpr ⟨hS.2, hS.1⟩
      simp [SimpleGraph.sup_adj, hadj, hadjL, hS]
    · have hnotL : ¬ (linkSimpleGraph S).Adj u v := by
        rw [linkSimpleGraph_adj]
        exact fun h => hS ⟨h.2, h.1⟩
      simp [SimpleGraph.sup_adj, hadj, hnotL, hS]

end SimpleGraphCuts

section FiniteSimpleGraphCuts

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cut weight of `simpleGraphWeight G` equals the number of outgoing edges of `G` across `A`. -/
theorem cutWeight_simpleGraphWeight_eq_card_outgoingEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (A : Finset V) :
    cutWeight (simpleGraphWeight G) A = (G.outgoingEdges A).card := by
  classical
  have hcard : cutWeight (simpleGraphWeight G) A =
      ((A ×ˢ (Finset.univ \ A)).filter fun p : V × V => G.Adj p.1 p.2).card := by
    rw [cutWeight, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [simpleGraphWeight]
  rw [hcard]
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hp
    rw [SimpleGraph.mem_outgoingEdges, SimpleGraph.isOutgoingEdge_mk]
    exact ⟨hp.2, Or.inl hp.1⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp₁.1.1) hp₂.1.2
  · intro e he
    rw [SimpleGraph.mem_outgoingEdges] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.isOutgoingEdge_mk] at he
      rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨(u, v), by simp [hu, hv, he.1], rfl⟩
      · exact ⟨(v, u), by simp [hu, hv, he.1.symm], Sym2.eq_swap⟩

/-- Cut weight of `linkWeight S wLink` equals `wLink` times the number of crossing links in `S`. -/
theorem cutWeight_linkWeight (S : Finset (Sym2 V)) (wLink : ℕ) (A : Finset V) :
    cutWeight (linkWeight S wLink) A =
      wLink * (S.filter fun l => SimpleGraph.crossesCut A l).card := by
  have hsum : cutWeight (linkWeight S wLink) A =
      wLink *
        ((A ×ˢ (Finset.univ \ A)).filter fun p : V × V =>
          p.1 ≠ p.2 ∧ s(p.1, p.2) ∈ S).card := by
    rw [cutWeight, Finset.card_filter, Finset.mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    unfold linkWeight
    split_ifs <;> simp
  rw [hsum]
  congr 1
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hp
    rw [Finset.mem_filter, crossesCut_mk_iff]
    exact ⟨hp.2.2, Or.inl hp.1⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp₁.1.1) hp₂.1.2
  · intro e he
    rw [Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [crossesCut_mk_iff] at he
      rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hne : u ≠ v := fun h => hv (h ▸ hu)
        exact ⟨(u, v), by simp [hu, hv, hne, he.1], rfl⟩
      · have hne : v ≠ u := fun h => hu (h ▸ hv)
        exact ⟨(v, u), by simp [hu, hv, hne, Sym2.eq_swap ▸ he.1], Sym2.eq_swap⟩

/-- Additivity of cut weight when adding a link set `S`. -/
theorem cutWeight_addLinkWeights (W : V → V → ℕ) (S : Finset (Sym2 V)) (wLink : ℕ) (A : Finset V) :
    cutWeight (addLinkWeights W S wLink) A =
      cutWeight W A + wLink * (S.filter fun l => SimpleGraph.crossesCut A l).card := by
  rw [← cutWeight_linkWeight S wLink A]
  simp only [cutWeight, addLinkWeights, Finset.sum_add_distrib]

/-- On a finite simple graph with at least two vertices, `k`-edge-connectivity is equivalent to
having global minimum cut weight at least `k`. -/
theorem isEdgeConnected_iff_le_minCut (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    G.IsEdgeConnected k ↔ k ≤ minCut (simpleGraphWeight G) := by
  classical
  rw [SimpleGraph.isEdgeConnected_iff, le_minCut_iff hV]
  constructor
  · intro hconn A hA
    by_contra hlt
    push Not at hlt
    let s : Set (Sym2 V) := (G.outgoingEdges A : Set (Sym2 V))
    have hcard : s.encard < k := by
      rw [Set.encard_coe_eq_coe_finsetCard, ← cutWeight_simpleGraphWeight_eq_card_outgoingEdges G A]
      exact_mod_cast hlt
    have hpre := hconn hcard
    rcases hA with ⟨⟨u, hu⟩, hnu⟩
    have ⟨v, hv⟩ : ∃ v : V, v ∉ A := by
      by_contra hall
      push Not at hall
      exact hnu (Finset.eq_univ_of_forall hall)
    obtain ⟨p⟩ := hpre u v
    obtain ⟨e, he, hout⟩ := walk_exists_outgoingEdge p hu hv
    have he_mem : e ∈ (G.deleteEdges s).edgeSet := p.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_deleteEdges] at he_mem
    have houtG : SimpleGraph.IsOutgoingEdge G A e := hout.mono (SimpleGraph.deleteEdges_le _)
    exact he_mem.2 (Finset.mem_coe.mpr ((SimpleGraph.mem_outgoingEdges G A e).mpr houtG))
  · intro hcut s hs
    have hfin : s.Finite := Set.toFinite s
    have hncard : s.ncard < k := by
      rw [← hfin.cast_ncard_eq] at hs
      exact_mod_cast hs
    intro u v
    by_contra hnr
    let A : Finset V := Finset.univ.filter fun w => (G.deleteEdges s).Reachable u w
    have huA : u ∈ A := by simp [A]
    have hvA : v ∉ A := by simp [A, hnr]
    have hA : IsNonTrivialCut A :=
      ⟨⟨u, huA⟩, fun h => hvA (h ▸ Finset.mem_univ v)⟩
    have hsub : (G.outgoingEdges A : Set (Sym2 V)) ⊆ s := by
      intro e he
      rw [Finset.mem_coe, SimpleGraph.mem_outgoingEdges] at he
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.isOutgoingEdge_mk] at he
        by_contra hns
        have hadj : (G.deleteEdges s).Adj x y := by
          rw [SimpleGraph.deleteEdges_adj]
          exact ⟨he.1, hns⟩
        rcases he.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          exact hy (hx.trans hadj.reachable)
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          exact hx (hy.trans hadj.symm.reachable)
    have hle : cutWeight (simpleGraphWeight G) A ≤ s.ncard := by
      rw [cutWeight_simpleGraphWeight_eq_card_outgoingEdges G A, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub hfin
    have hge := hcut A hA
    omega

/-- TauCeti's `SimpleGraph.edgeConnectivity` equals `Cslib.WeightedCut.minCut` on finite simple
graphs with at least two vertices. -/
theorem edgeConnectivity_eq_minCut (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.edgeConnectivity = (minCut (simpleGraphWeight G) : ℕ∞) := by
  have hle : G.edgeConnectivity ≤ (minCut (simpleGraphWeight G) : ℕ∞) := by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have htop : G.edgeConnectivity ≠ ⊤ := by
      intro h
      exact (not_subsingleton_iff_nontrivial.mpr hnt)
        ((SimpleGraph.edgeConnectivity_eq_top_iff).mp h)
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← hm]
    have hconn : G.IsEdgeConnected m :=
      (SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity).mpr hm.le
    exact Nat.cast_le.mpr ((isEdgeConnected_iff_le_minCut hV G m).mp hconn)
  have hge : (minCut (simpleGraphWeight G) : ℕ∞) ≤ G.edgeConnectivity :=
    (SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity).mp
      ((isEdgeConnected_iff_le_minCut hV G _).mpr le_rfl)
  exact le_antisymm hle hge

/-- Edge-connectivity Menger characterization matching Section 2 (`main.tex:197`). -/
theorem minCut_ge_iff_edgeDisjoint_paths (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    k ≤ minCut (simpleGraphWeight G) ↔
      ∀ u v : V, ∃ W : Fin k → G.Walk u v,
        (∀ i, (W i).IsPath) ∧ Pairwise fun i j => ∀ e ∈ (W i).edges, e ∉ (W j).edges := by
  rw [← isEdgeConnected_iff_le_minCut hV G k]
  exact Cslib.Algorithms.Lean.MaxFlow.isEdgeConnected_iff_forall_exists_edgeDisjoint G k

end FiniteSimpleGraphCuts

/-! ### Minimum Cuts and Weighted Connectivity Augmentation Problem (WCAP) -/

section WCAP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of all non-trivial minimum cuts of a weighted multigraph `W`. -/
noncomputable def minCuts (W : V → V → ℕ) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun A => IsNonTrivialCut A ∧ cutWeight W A = minCut W

theorem mem_minCuts_iff (W : V → V → ℕ) (A : Finset V) :
    A ∈ minCuts W ↔ IsNonTrivialCut A ∧ cutWeight W A = minCut W := by
  classical
  simp [minCuts]

/-- Canonical root-excluding representation of all minimum cuts (`main.tex:200`). -/
noncomputable def rootedMinCuts (W : V → V → ℕ) (r : V) : Finset (Finset V) :=
  (minCuts W).filter fun A => r ∉ A

theorem mem_rootedMinCuts_iff (W : V → V → ℕ) (r : V) (A : Finset V) :
    A ∈ rootedMinCuts W r ↔ A ∈ minCuts W ∧ r ∉ A := by
  simp [rootedMinCuts]

theorem compl_mem_minCuts {W : V → V → ℕ} (hW : IsMultigraph W) {A : Finset V}
    (hA : A ∈ minCuts W) : Finset.univ \ A ∈ minCuts W := by
  rw [mem_minCuts_iff] at hA ⊢
  exact ⟨isNonTrivialCut_compl hA.1, by rw [cutWeight_compl hW, hA.2]⟩

/-- Link set `S` covers every minimum cut of `W`. -/
def CoversAllMinCuts (W : V → V → ℕ) (S : Finset (Sym2 V)) : Prop :=
  ∀ c ∈ minCuts W, ∃ l ∈ S, LinkCoversCut c l

theorem coversAllMinCuts_iff (W : V → V → ℕ) (S : Finset (Sym2 V)) :
    CoversAllMinCuts W S ↔ ∀ c ∈ minCuts W, ∃ l ∈ S, LinkCoversCut c l :=
  Iff.rfl

theorem coversAllMinCuts_iff_rooted {W : V → V → ℕ} (hW : IsMultigraph W) (r : V)
    (S : Finset (Sym2 V)) :
    CoversAllMinCuts W S ↔ ∀ c ∈ rootedMinCuts W r, ∃ l ∈ S, LinkCoversCut c l := by
  constructor
  · intro h c hc
    exact h c ((mem_rootedMinCuts_iff W r c).mp hc).1
  · intro h c hc
    by_cases hr : r ∈ c
    · have hc' : Finset.univ \ c ∈ rootedMinCuts W r :=
        (mem_rootedMinCuts_iff W r _).mpr ⟨compl_mem_minCuts hW hc, by simp [hr]⟩
      obtain ⟨l, hl, hcov⟩ := h _ hc'
      exact ⟨l, hl, (linkCoversCut_compl_iff c l).mp hcov⟩
    · exact h c ((mem_rootedMinCuts_iff W r c).mpr ⟨hc, hr⟩)

/-- Valid WCAP augmentation `S ⊆ L` on weighted multigraph `W` with link weight `wLink`. -/
structure IsValidWCAP (W : V → V → ℕ) (L S : Finset (Sym2 V)) (wLink : ℕ) : Prop where
  /-- Selected links lie in the available link set `L`. -/
  subset : S ⊆ L
  /-- Selected links are non-diagonal (no self-loops). -/
  no_diag : ∀ l ∈ S, ¬ l.IsDiag
  /-- Adding `S` strictly increases the global minimum cut weight of `W`. -/
  minCut_lt : minCut W < minCut (addLinkWeights W S wLink)

/-- Valid WCAP augmentation `S ⊆ L` on an unweighted simple graph `G` (`main.tex:203`). -/
structure IsValidSimpleWCAP (G : SimpleGraph V) [DecidableRel G.Adj]
    (L S : Finset (Sym2 V)) : Prop where
  /-- Selected links lie in `L`. -/
  subset : S ⊆ L
  /-- Selected links are non-diagonal. -/
  no_diag : ∀ l ∈ S, ¬ l.IsDiag
  /-- The link set `L` is disjoint from the existing edge set of `G`. -/
  disjoint_edges : ∀ l ∈ L, l ∉ G.edgeSet
  /-- Adding `S` increases the edge connectivity of `G` by at least `1`. -/
  edgeConnected_succ :
    (G ⊔ linkSimpleGraph S).IsEdgeConnected ((minCut (simpleGraphWeight G) + 1 : ℕ) : ℕ∞)

/-- A loop-free subset `S ⊆ L` strictly increases the minimum cut weight of `W` if and only if
`S` covers every minimum cut of `W`. -/
theorem isValidWCAP_iff_coversAllMinCuts (hV : 2 ≤ Fintype.card V) (W : V → V → ℕ)
    {L S : Finset (Sym2 V)} (hSL : S ⊆ L) (hnd : ∀ l ∈ S, ¬ l.IsDiag)
    {wLink : ℕ} (hw : 0 < wLink) :
    IsValidWCAP W L S wLink ↔ CoversAllMinCuts W S := by
  constructor
  · intro hval c hc
    rw [mem_minCuts_iff] at hc
    have hlt : cutWeight W c < cutWeight (addLinkWeights W S wLink) c := by
      calc
        cutWeight W c = minCut W := hc.2
        _ < minCut (addLinkWeights W S wLink) := hval.minCut_lt
        _ ≤ cutWeight (addLinkWeights W S wLink) c := minCut_le_cutWeight _ hc.1
    rw [cutWeight_addLinkWeights] at hlt
    have hpos : 0 < (S.filter fun l => SimpleGraph.crossesCut c l).card := by
      by_contra h0
      have heq : (S.filter fun l => SimpleGraph.crossesCut c l).card = 0 := by omega
      rw [heq, mul_zero, add_zero] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hl
    exact ⟨l, hl.1, hl.2⟩
  · intro hcov
    refine ⟨hSL, hnd, ?_⟩
    rw [Nat.lt_iff_add_one_le, le_minCut_iff hV]
    intro A hA
    rw [cutWeight_addLinkWeights]
    have hge : minCut W ≤ cutWeight W A := minCut_le_cutWeight W hA
    rcases eq_or_lt_of_le hge with heq | hlt
    · have hmem : A ∈ minCuts W := (mem_minCuts_iff W A).mpr ⟨hA, heq.symm⟩
      obtain ⟨l, hl, hcross⟩ := hcov A hmem
      have hcard : 1 ≤ (S.filter fun e => SimpleGraph.crossesCut A e).card :=
        Finset.one_le_card.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, hcross⟩⟩
      have hmul : 1 ≤ wLink * (S.filter fun e => SimpleGraph.crossesCut A e).card :=
        Nat.mul_pos hw hcard
      omega
    · omega

/-- On a finite simple graph `G` with `|V| ≥ 2` and link set `L` disjoint from `E(G)`, a loop-free
subset `S ⊆ L` is a valid simple WCAP solution iff it covers all minimum cuts of `G`. -/
theorem isValidSimpleWCAP_iff_coversAllMinCuts (hV : 2 ≤ Fintype.card V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {L S : Finset (Sym2 V)} (hSL : S ⊆ L) (hnd : ∀ l ∈ S, ¬ l.IsDiag)
    (hdisj : ∀ l ∈ L, l ∉ G.edgeSet) :
    IsValidSimpleWCAP G L S ↔ CoversAllMinCuts (simpleGraphWeight G) S := by
  classical
  have hwt : simpleGraphWeight (G ⊔ linkSimpleGraph S) =
      addLinkWeights (simpleGraphWeight G) S 1 := by
    funext u v
    exact simpleGraphWeight_sup_linkSimpleGraph G S (fun l hl => hdisj l (hSL hl)) u v
  rw [← isValidWCAP_iff_coversAllMinCuts hV (simpleGraphWeight G) hSL hnd (wLink := 1) one_pos]
  constructor
  · intro h
    refine ⟨h.subset, h.no_diag, ?_⟩
    have hge := (isEdgeConnected_iff_le_minCut hV (G ⊔ linkSimpleGraph S) _).mp h.edgeConnected_succ
    rw [hwt] at hge
    omega
  · intro h
    refine ⟨h.subset, h.no_diag, hdisj, ?_⟩
    rw [isEdgeConnected_iff_le_minCut hV (G ⊔ linkSimpleGraph S), hwt]
    exact Nat.lt_iff_add_one_le.mp h.minCut_lt

end WCAP

/-! ### Cactus Graphs: Edge Count, Cycle Parity, and Weighted Minimum Cuts -/

section CactusGraphs

variable {V : Type*}

/-- A cactus graph is a connected simple graph in which any two distinct cycles share at most one
vertex (`main.tex:208`). -/
structure IsCactus (C : SimpleGraph V) : Prop where
  /-- `C` is connected. -/
  connected : C.Connected
  /-- Any two cycles with distinct edge sets share at most one vertex. -/
  cycles_inter_subsingleton :
    ∀ ⦃u v : V⦄ (p : C.Walk u u) (q : C.Walk v v),
      p.IsCycle → q.IsCycle → p.edgeSet ≠ q.edgeSet →
        ∀ x y, x ∈ p.support → x ∈ q.support → y ∈ p.support → y ∈ q.support → x = y

/-- A tree edge of `C` is a bridge of `C` (an edge belonging to no cycle, `main.tex:208`). -/
def IsTreeEdge (C : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ C.edgeSet ∧ C.IsBridge e

/-- A cycle edge of `C` is an edge belonging to a cycle (not a bridge, `main.tex:208`). -/
def IsCycleEdge (C : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ C.edgeSet ∧ ¬ C.IsBridge e

theorem isTreeEdge_iff_no_cycle (C : SimpleGraph V) (e : Sym2 V) :
    IsTreeEdge C e ↔ e ∈ C.edgeSet ∧ ∀ ⦃u : V⦄ (p : C.Walk u u), p.IsCycle → e ∉ p.edges := by
  unfold IsTreeEdge
  exact and_congr_right fun he => SimpleGraph.isBridge_iff_forall_cycle_notMem he

theorem isCycleEdge_iff_exists_cycle (C : SimpleGraph V) (e : Sym2 V) :
    IsCycleEdge C e ↔ ∃ (u : V) (p : C.Walk u u), p.IsCycle ∧ e ∈ p.edges := by
  unfold IsCycleEdge
  constructor
  · rintro ⟨he, hnb⟩
    rw [SimpleGraph.isBridge_iff_forall_cycle_notMem he] at hnb
    push Not at hnb
    exact hnb
  · rintro ⟨u, p, hp, he⟩
    have heC : e ∈ C.edgeSet := p.edges_subset_edgeSet he
    refine ⟨heC, fun hb => ?_⟩
    exact (SimpleGraph.isBridge_iff_forall_cycle_notMem heC).mp hb p hp he

/-- In a cactus graph, any two cycles sharing an edge have the exact same edge set. -/
theorem IsCactus.cycle_edgeSet_eq_of_mem_edges {C : SimpleGraph V} (hC : IsCactus C)
    {u v : V} {p : C.Walk u u} {q : C.Walk v v} (hp : p.IsCycle) (hq : q.IsCycle)
    {e : Sym2 V} (hep : e ∈ p.edges) (heq : e ∈ q.edges) :
    p.edgeSet = q.edgeSet := by
  by_contra hne
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := C.ne_of_adj (p.edges_subset_edgeSet hep)
    have hap : a ∈ p.support := p.fst_mem_support_of_mem_edges hep
    have hbp : b ∈ p.support := p.snd_mem_support_of_mem_edges hep
    have haq : a ∈ q.support := q.fst_mem_support_of_mem_edges heq
    have hbq : b ∈ q.support := q.snd_mem_support_of_mem_edges heq
    exact hab (hC.cycles_inter_subsingleton p q hp hq hne a b hap haq hbp hbq)

/-- Every cycle edge in a cactus lies on a unique cycle edge set, and any two distinct cycle edge
sets are disjoint. -/
theorem IsCactus.disjoint_cycle_edgeSet {C : SimpleGraph V} (hC : IsCactus C)
    {u v : V} {p : C.Walk u u} {q : C.Walk v v} (hp : p.IsCycle) (hq : q.IsCycle)
    (hne : p.edgeSet ≠ q.edgeSet) :
    Disjoint p.edgeSet q.edgeSet := by
  rw [Set.disjoint_left]
  intro e hep heq
  exact hne (hC.cycle_edgeSet_eq_of_mem_edges hp hq hep heq)

/-- In a simple graph, a path `p : Walk u v` together with an adjacent edge `C.Adj v u` not in
`p.edges` forms a cycle. -/
private theorem isCycle_cons_of_isPath {C : SimpleGraph V} {u v : V} {p : C.Walk u v}
    (hp : p.IsPath) (hvu : C.Adj v u) (hnot : s(v, u) ∉ p.edges) :
    (SimpleGraph.Walk.cons hvu p).IsCycle :=
  SimpleGraph.Path.cons_isCycle ⟨p, hp⟩ hvu hnot

/-- Every finite cactus graph satisfies `2 * |E_c| ≤ 3 * (|V_c| - 1)`. -/
theorem IsCactus.two_mul_card_edgeFinset_le [Fintype V] {C : SimpleGraph V} [DecidableRel C.Adj]
    (hC : IsCactus C) :
    2 * C.edgeFinset.card ≤ 3 * (Fintype.card V - 1) := by
  classical
  obtain ⟨T, -, hTmax⟩ :=
    SimpleGraph.exists_maximal_isAcyclic_of_le_isAcyclic (G := C) bot_le SimpleGraph.isAcyclic_bot
  have hTC : T ≤ C := hTmax.prop.1
  have hTtree : T.IsTree := (hC.connected.maximal_le_isAcyclic_iff_isTree hTC).mp hTmax
  have hTcard : T.edgeFinset.card + 1 = Fintype.card V := hTtree.card_edgeFinset
  have hsub : T.edgeFinset ⊆ C.edgeFinset := SimpleGraph.edgeFinset_mono hTC
  let extra : Finset (Sym2 V) := C.edgeFinset \ T.edgeFinset
  -- For each non-tree edge `e`, construct the unique fundamental cycle's tree-edge subset.
  have hfund : ∀ e ∈ extra, ∃ (S : Finset (Sym2 V)),
      S ⊆ T.edgeFinset ∧ 2 ≤ S.card ∧
      ∃ (w : V) (z : C.Walk w w), z.IsCycle ∧ z.edgeSet = insert e (S : Set (Sym2 V)) := by
    intro e he
    rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hadjC : C.Adj u v := he.1
      have hnT : ¬ T.Adj u v := he.2
      obtain ⟨p, hp⟩ := hTtree.connected.exists_isPath u v
      let pC : C.Walk u v := p.mapLe hTC
      have hpC : pC.IsPath := hp.mapLe hTC
      have hnot_in : s(v, u) ∉ pC.edges := by
        intro hmem
        rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hmem
        have hTvu : T.Adj v u := p.edges_subset_edgeSet hmem
        exact hnT hTvu.symm
      have hz : (SimpleGraph.Walk.cons hadjC.symm pC).IsCycle :=
        isCycle_cons_of_isPath hpC hadjC.symm hnot_in
      refine ⟨p.edges.toFinset, ?_, ?_, v, SimpleGraph.Walk.cons hadjC.symm pC, hz, ?_⟩
      · intro f hf
        rw [List.mem_toFinset] at hf
        exact SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet hf)
      · rw [List.toFinset_card_of_nodup hp.edges_nodup, SimpleGraph.Walk.length_edges]
        have hlen_ne0 : p.length ≠ 0 := by
          intro h0
          have huv : u = v := SimpleGraph.Walk.eq_of_length_eq_zero h0
          exact C.ne_of_adj hadjC huv
        have hlen_ne1 : p.length ≠ 1 := by
          intro h1
          exact hnT (SimpleGraph.Walk.adj_of_length_eq_one h1)
        omega
      · ext f
        simp only [SimpleGraph.Walk.mem_edgeSet, SimpleGraph.Walk.edges_cons, List.mem_cons,
          Set.mem_insert_iff, Finset.mem_coe, List.mem_toFinset,
          SimpleGraph.Walk.edges_mapLe_eq_edges, Sym2.eq_swap, pC]
  choose fundS hfundSub hfundCard hfundW hfundZ hfundCyc hfundEq using hfund
  let F : Sym2 V → Finset (Sym2 V) := fun e => if h : e ∈ extra then fundS e h else ∅
  have hF_sub : extra.biUnion F ⊆ T.edgeFinset := by
    intro f hf
    rw [Finset.mem_biUnion] at hf
    obtain ⟨e, he, hfF⟩ := hf
    simp only [F, he, ↓reduceDIte] at hfF
    exact hfundSub e he hfF
  have hF_disj : (extra : Set (Sym2 V)).PairwiseDisjoint F := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro f hf₁ hf₂
    have he₁' : e₁ ∈ extra := Finset.mem_coe.mp he₁
    have he₂' : e₂ ∈ extra := Finset.mem_coe.mp he₂
    simp only [F, he₁', ↓reduceDIte] at hf₁
    simp only [F, he₂', ↓reduceDIte] at hf₂
    have hf_z1 : f ∈ (hfundZ e₁ he₁').edges := by
      have : f ∈ (hfundZ e₁ he₁').edgeSet := by
        rw [hfundEq e₁ he₁']
        exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hf₁)
      exact this
    have hf_z2 : f ∈ (hfundZ e₂ he₂').edges := by
      have : f ∈ (hfundZ e₂ he₂').edgeSet := by
        rw [hfundEq e₂ he₂']
        exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hf₂)
      exact this
    have heq_set : (hfundZ e₁ he₁').edgeSet = (hfundZ e₂ he₂').edgeSet :=
      hC.cycle_edgeSet_eq_of_mem_edges (hfundCyc e₁ he₁') (hfundCyc e₂ he₂') hf_z1 hf_z2
    have he1_in : e₁ ∈ (hfundZ e₂ he₂').edgeSet := by
      rw [← heq_set, hfundEq e₁ he₁']
      exact Set.mem_insert _ _
    rw [hfundEq e₂ he₂'] at he1_in
    rcases Set.mem_insert_iff.mp he1_in with rfl | hmemT
    · exact hne rfl
    · have hT1 : e₁ ∈ T.edgeFinset := hfundSub e₂ he₂' (Finset.mem_coe.mp hmemT)
      exact (Finset.mem_sdiff.mp he₁').2 hT1
  have htwo_extra : 2 * extra.card ≤ T.edgeFinset.card := by
    calc
      2 * extra.card = ∑ _e ∈ extra, 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ extra, (F e).card := by
        refine Finset.sum_le_sum fun e he => ?_
        simp only [F, he, ↓reduceDIte]
        exact hfundCard e he
      _ = (extra.biUnion F).card := (Finset.card_biUnion hF_disj).symm
      _ ≤ T.edgeFinset.card := Finset.card_le_card hF_sub
  have hcard_split : C.edgeFinset.card = T.edgeFinset.card + extra.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hsub]
  omega

/-- Parity of the number of edges of any walk crossing a cut `A`: even iff the endpoints lie on the
same side of `A`. -/
theorem even_countP_crossesCut_walk [DecidableEq V] {G : SimpleGraph V} (A : Finset V) {u v : V}
    (p : G.Walk u v) :
    Even (p.edges.countP fun e => SimpleGraph.crossesCut A e) ↔ (u ∈ A ↔ v ∈ A) := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [SimpleGraph.Walk.edges_cons, List.countP_cons]
    by_cases hcross : SimpleGraph.crossesCut A s(a, b) = true
    · simp only [hcross, ↓reduceIte, Nat.even_add_one, ih]
      have hxor := (crossesCut_mk_iff A a b).mp hcross
      tauto
    · simp [hcross, ih]
      have hnot := mt (crossesCut_mk_iff A a b).mpr hcross
      tauto

/-- Every simple cycle crosses any cut `A` an even number of times. -/
theorem even_card_cycle_crossing [DecidableEq V] {G : SimpleGraph V} (A : Finset V) {u : V}
    {p : G.Walk u u} (hp : p.IsCycle) :
    Even (p.edges.toFinset.filter fun e => SimpleGraph.crossesCut A e).card := by
  have heq : (p.edges.toFinset.filter fun e => SimpleGraph.crossesCut A e).card =
      p.edges.countP (fun e => SimpleGraph.crossesCut A e) := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hp.edges_nodup.filter _)]
    congr 1
    ext e
    simp
  rw [heq, even_countP_crossesCut_walk]

/-- In a finite cactus graph, every cut `A` crosses an even number of cycle edges. -/
theorem IsCactus.even_card_cycleEdges_crossing [Fintype V] [DecidableEq V] {C : SimpleGraph V}
    (hC : IsCactus C) [DecidableRel C.Adj] [DecidablePred C.IsBridge] (A : Finset V) :
    Even ((C.outgoingEdges A).filter fun e => ¬ C.IsBridge e).card := by
  classical
  let cycEdges : Finset (Sym2 V) := C.edgeFinset.filter fun e => ¬ C.IsBridge e
  -- For every cycle edge `e`, pick the edge finset of a cycle containing `e`.
  have hex : ∀ e ∈ cycEdges, ∃ E : Finset (Sym2 V),
      (∃ (u : V) (p : C.Walk u u), p.IsCycle ∧ p.edges.toFinset = E) ∧ e ∈ E := by
    intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨u, p, hp, hmem⟩ := (isCycleEdge_iff_exists_cycle C e).mp he
    exact ⟨p.edges.toFinset, ⟨u, p, hp, rfl⟩, List.mem_toFinset.mpr hmem⟩
  choose cycOf hcycSpec hmemCyc using hex
  let cycSets : Finset (Finset (Sym2 V)) :=
    cycEdges.attach.image fun e => cycOf e.1 e.2
  have hpart_disj : (cycSets : Set (Finset (Sym2 V))).PairwiseDisjoint
      (fun E => E.filter fun e => SimpleGraph.crossesCut A e) := by
    intro E₁ hE₁ E₂ hE₂ hne
    rw [Finset.mem_coe] at hE₁ hE₂
    obtain ⟨⟨e₁, he₁⟩, -, rfl⟩ := Finset.mem_image.mp hE₁
    obtain ⟨⟨e₂, he₂⟩, -, rfl⟩ := Finset.mem_image.mp hE₂
    obtain ⟨u₁, p₁, hp₁, hEq₁⟩ := hcycSpec e₁ he₁
    obtain ⟨u₂, p₂, hp₂, hEq₂⟩ := hcycSpec e₂ he₂
    rw [Function.onFun, Finset.disjoint_left]
    intro f hf₁ hf₂
    have hf₁' : f ∈ p₁.edges := List.mem_toFinset.mp (hEq₁ ▸ (Finset.mem_filter.mp hf₁).1)
    have hf₂' : f ∈ p₂.edges := List.mem_toFinset.mp (hEq₂ ▸ (Finset.mem_filter.mp hf₂).1)
    have hseteq := hC.cycle_edgeSet_eq_of_mem_edges hp₁ hp₂ hf₁' hf₂'
    apply hne
    rw [← hEq₁, ← hEq₂]
    ext g
    simp only [List.mem_toFinset]
    exact Set.ext_iff.mp hseteq g
  have hpart_eq : ((C.outgoingEdges A).filter fun e => ¬ C.IsBridge e) =
      cycSets.biUnion (fun E => E.filter fun e => SimpleGraph.crossesCut A e) := by
    ext e
    simp only [Finset.mem_filter, SimpleGraph.mem_outgoingEdges, Finset.mem_biUnion, cycSets,
      Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨hout, hnb⟩
      have heC : e ∈ cycEdges :=
        Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hout.mem_edgeSet, hnb⟩
      have hcross : SimpleGraph.crossesCut A e = true := by
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.isOutgoingEdge_mk] at hout
          exact (crossesCut_mk_iff A u v).mpr hout.2
      exact ⟨cycOf e heC, ⟨e, heC, rfl⟩, hmemCyc e heC, hcross⟩
    · rintro ⟨E, ⟨f, hf, rfl⟩, heE, hcross⟩
      obtain ⟨u, p, hp, hEq⟩ := hcycSpec f hf
      have hep : e ∈ p.edges := List.mem_toFinset.mp (hEq ▸ heE)
      have heC : e ∈ C.edgeSet := p.edges_subset_edgeSet hep
      have hnb : ¬ C.IsBridge e := ((isCycleEdge_iff_exists_cycle C e).mpr ⟨u, p, hp, hep⟩).2
      have hout : SimpleGraph.IsOutgoingEdge C A e := by
        induction e using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.isOutgoingEdge_mk]
          exact ⟨heC, (crossesCut_mk_iff A x y).mp hcross⟩
      exact ⟨hout, hnb⟩
  rw [hpart_eq, Finset.card_biUnion hpart_disj]
  have hall_even : ∀ E ∈ cycSets, Even (E.filter fun e => SimpleGraph.crossesCut A e).card := by
    intro E hE
    obtain ⟨⟨f, hf⟩, -, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨u, p, hp, hEq⟩ := hcycSpec f hf
    rw [← hEq]
    exact even_card_cycle_crossing A hp
  exact Finset.even_sum _ hall_even

/-- Doubled integer weight matrix of a weighted cactus representing minimum cuts of size `k`:
tree edges carry weight `2 * k` and cycle edges carry weight `k` (corresponding to weights `k` and
`k / 2` in Section 2 and Figure 1, `main.tex:215, 262-265, 411`). -/
noncomputable def cactusWeightDoubled (C : SimpleGraph V) (k : ℕ) (u v : V) : ℕ := by
  classical
  exact if C.Adj u v then (if C.IsBridge s(u, v) then 2 * k else k) else 0

/-- Half-scaled weight matrix of a weighted cactus (exact for even `k`, `main.tex:411`). -/
noncomputable def cactusWeight (C : SimpleGraph V) (k : ℕ) (u v : V) : ℕ := by
  classical
  exact if C.Adj u v then (if C.IsBridge s(u, v) then k else k / 2) else 0

theorem cactusWeightDoubled_eq_two_mul_of_even (C : SimpleGraph V) {k : ℕ} (hk : Even k)
    (u v : V) :
    cactusWeightDoubled C k u v = 2 * cactusWeight C k u v := by
  classical
  obtain ⟨r, rfl⟩ := hk
  unfold cactusWeightDoubled cactusWeight
  split_ifs <;> omega

theorem isMultigraph_cactusWeightDoubled (C : SimpleGraph V) (k : ℕ) :
    IsMultigraph (cactusWeightDoubled C k) := by
  classical
  refine ⟨fun u v => ?_, fun u => by simp [cactusWeightDoubled]⟩
  unfold cactusWeightDoubled
  simp only [C.adj_comm, Sym2.eq_swap]

theorem cactusWeightDoubled_eq_zero_of_not_adj {C : SimpleGraph V} {k : ℕ} {u v : V}
    (h : ¬ C.Adj u v) : cactusWeightDoubled C k u v = 0 := by
  classical
  simp [cactusWeightDoubled, h]

theorem cactusWeightDoubled_of_bridge {C : SimpleGraph V} {k : ℕ} {u v : V} (hadj : C.Adj u v)
    (hb : C.IsBridge s(u, v)) : cactusWeightDoubled C k u v = 2 * k := by
  classical
  simp [cactusWeightDoubled, hadj, hb]

theorem cactusWeightDoubled_of_not_bridge {C : SimpleGraph V} {k : ℕ} {u v : V} (hadj : C.Adj u v)
    (hnb : ¬ C.IsBridge s(u, v)) : cactusWeightDoubled C k u v = k := by
  classical
  simp [cactusWeightDoubled, hadj, hnb]

/-- Express the cut weight of `cactusWeightDoubled C k` in terms of crossing tree and cycle
edges. -/
theorem cutWeight_cactusWeightDoubled [Fintype V] [DecidableEq V] (C : SimpleGraph V)
    [DecidableRel C.Adj] [DecidablePred C.IsBridge] (k : ℕ) (A : Finset V) :
    cutWeight (cactusWeightDoubled C k) A =
      2 * k * ((C.outgoingEdges A).filter fun e => C.IsBridge e).card +
        k * ((C.outgoingEdges A).filter fun e => ¬ C.IsBridge e).card := by
  classical
  let f : Sym2 V → ℕ := fun e => if C.IsBridge e then 2 * k else k
  have hsum_out : ∑ e ∈ C.outgoingEdges A, f e =
      2 * k * ((C.outgoingEdges A).filter fun e => C.IsBridge e).card +
        k * ((C.outgoingEdges A).filter fun e => ¬ C.IsBridge e).card := by
    rw [← Finset.sum_filter_add_sum_filter_not (C.outgoingEdges A) (fun e => C.IsBridge e)]
    congr 1
    · have h1 : ∑ e ∈ (C.outgoingEdges A).filter fun e => C.IsBridge e, f e =
          ∑ _e ∈ (C.outgoingEdges A).filter fun e => C.IsBridge e, (2 * k) :=
        Finset.sum_congr rfl fun e he => by simp [f, (Finset.mem_filter.mp he).2]
      rw [h1, Finset.sum_const, smul_eq_mul, mul_comm]
    · have h2 : ∑ e ∈ (C.outgoingEdges A).filter fun e => ¬ C.IsBridge e, f e =
          ∑ _e ∈ (C.outgoingEdges A).filter fun e => ¬ C.IsBridge e, k :=
        Finset.sum_congr rfl fun e he => by simp [f, (Finset.mem_filter.mp he).2]
      rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hsum_out, cutWeight, ← Finset.sum_product']
  have hfilt : ∑ p ∈ A ×ˢ (Finset.univ \ A), cactusWeightDoubled C k p.1 p.2 =
      ∑ p ∈ (A ×ˢ (Finset.univ \ A)).filter fun p : V × V => C.Adj p.1 p.2, f s(p.1, p.2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hadj : C.Adj p.1 p.2
    · simp [cactusWeightDoubled, hadj, f]
    · simp [cactusWeightDoubled, hadj]
  rw [hfilt]
  refine Finset.sum_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hp
    rw [SimpleGraph.mem_outgoingEdges, SimpleGraph.isOutgoingEdge_mk]
    exact ⟨hp.2, Or.inl hp.1⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp₁.1.1) hp₂.1.2
  · intro e he
    rw [SimpleGraph.mem_outgoingEdges] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.isOutgoingEdge_mk] at he
      rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨(u, v), by simp [hu, hv, he.1], rfl⟩
      · exact ⟨(v, u), by simp [hu, hv, he.1.symm], Sym2.eq_swap⟩

/-- Every cut of a weighted cactus has weight divisible by `2 * k` (an integer multiple of `k` in
the original half-scale). -/
theorem two_mul_k_dvd_cutWeight_cactus [Fintype V] [DecidableEq V] {C : SimpleGraph V}
    (hC : IsCactus C) (k : ℕ) (A : Finset V) :
    2 * k ∣ cutWeight (cactusWeightDoubled C k) A := by
  classical
  rw [cutWeight_cactusWeightDoubled C k A]
  obtain ⟨r, hr⟩ := IsCactus.even_card_cycleEdges_crossing hC A
  rw [hr]
  refine ⟨((C.outgoingEdges A).filter fun e => C.IsBridge e).card + r, ?_⟩
  ring

/-- Every non-trivial cut of a weighted cactus has weight at least `2 * k`. -/
theorem two_mul_k_le_cutWeight_cactus [Fintype V] [DecidableEq V] {C : SimpleGraph V}
    (hC : IsCactus C) (k : ℕ) {A : Finset V} (hA : IsNonTrivialCut A) :
    2 * k ≤ cutWeight (cactusWeightDoubled C k) A := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨m, hm⟩ := two_mul_k_dvd_cutWeight_cactus hC k A
  have hpos : 0 < cutWeight (cactusWeightDoubled C k) A := by
    obtain ⟨e, hout⟩ := SimpleGraph.exists_isOutgoingEdge hC.connected hA.1 hA.2
    rw [cutWeight_cactusWeightDoubled C k A]
    have hmem : e ∈ C.outgoingEdges A := (SimpleGraph.mem_outgoingEdges C A e).mpr hout
    by_cases hb : C.IsBridge e
    · have h1 : 1 ≤ ((C.outgoingEdges A).filter fun f => C.IsBridge f).card :=
        Finset.one_le_card.mpr ⟨e, Finset.mem_filter.mpr ⟨hmem, hb⟩⟩
      nlinarith
    · have h1 : 1 ≤ ((C.outgoingEdges A).filter fun f => ¬ C.IsBridge f).card :=
        Finset.one_le_card.mpr ⟨e, Finset.mem_filter.mpr ⟨hmem, hb⟩⟩
      nlinarith
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this, mul_zero] at hm
    omega
  rw [hm]
  nlinarith

/-- On a simple cycle `p : C.Walk u u`, every edge of `p` incident to `u` is either its first edge
or its last edge (i.e., the first edge of `p.reverse`). -/
private theorem mem_pair_of_isCycle_mem_edges {C : SimpleGraph V} {u : V} {p : C.Walk u u}
    (hp : p.IsCycle) {x : V} (hx : s(u, x) ∈ p.edges) :
    x = p.snd ∨ x = p.penultimate := by
  classical
  cases p with
  | nil => exact absurd rfl hp.ne_nil
  | @cons _ b _ hab q =>
    have hq_path : q.IsPath := by simpa using hp.isPath_tail
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hx
    rcases hx with heq | hmem
    · left
      rcases Sym2.eq_iff.mp heq with ⟨_, hxb⟩ | ⟨hub, _⟩
      · simpa using hxb
      · exact absurd hub (C.ne_of_adj hab)
    · right
      have hpen : (SimpleGraph.Walk.cons hab q).penultimate = q.penultimate := by
        cases q with
        | nil => exact absurd hab (C.loopless.irrefl u)
        | cons _ _ => rfl
      rw [hpen]
      clear hp hab hpen
      induction q with
      | nil => simp at hmem
      | @cons a d c had r ih =>
        cases r with
        | nil =>
          simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton]
            at hmem
          rcases Sym2.eq_iff.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd h1 (C.ne_of_adj had).symm
          · simpa [SimpleGraph.Walk.penultimate] using h2
        | @cons _ e _ hde r' =>
          have hnodup := hq_path.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
          have ha_ne_c : a ≠ c := by
            intro h
            apply hnodup.1
            rw [h]
            exact List.mem_cons_of_mem d r'.end_mem_support
          have hd_ne_c : d ≠ c := by
            intro h
            apply hnodup.2.1
            rw [h]
            exact r'.end_mem_support
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
          rcases hmem with heq | hmem'
          · rcases Sym2.eq_iff.mp heq with ⟨hca, _⟩ | ⟨hcd, _⟩
            · exact absurd hca.symm ha_ne_c
            · exact absurd hcd.symm hd_ne_c
          · exact ih hq_path.of_cons hmem'

/-- Exact pairwise minimum cut weight in a weighted cactus: for every pair of distinct vertices
`u ≠ v`, `minCutBetween (cactusWeightDoubled C k) u v = 2 * k`. -/
theorem minCutBetween_cactusWeightDoubled [Fintype V] [DecidableEq V] {C : SimpleGraph V}
    (hC : IsCactus C) (k : ℕ) {u v : V} (huv : u ≠ v) :
    minCutBetween (cactusWeightDoubled C k) u v = 2 * k := by
  classical
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hC.connected.exists_isPath u v
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ huw q =>
      have hu_not_q : u ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
      by_cases hb : C.IsBridge s(u, w)
      · -- Case 1: first edge `s(u, w)` is a tree edge (bridge).
        let C' : SimpleGraph V := C.deleteEdges {s(u, w)}
        have hq_sub : ∀ e ∈ q.edges, e ∉ ({s(u, w)} : Set (Sym2 V)) := by
          intro e he hmem
          rw [Set.mem_singleton_iff] at hmem
          subst hmem
          exact hu_not_q (q.fst_mem_support_of_mem_edges he)
        have hreach_wv : C'.Reachable w v := ⟨q.toDeleteEdges {s(u, w)} hq_sub⟩
        have hnr_uw : ¬ C'.Reachable u w := (SimpleGraph.isBridge_iff).mp hb
        have hnr_uv : ¬ C'.Reachable u v := fun h => hnr_uw (h.trans hreach_wv.symm)
        let A : Finset V := Finset.univ.filter fun x => C'.Reachable u x
        have huA : u ∈ A := by simp [A]
        have hvA : v ∉ A := by simp [A, hnr_uv]
        have hout_sub : C.outgoingEdges A ⊆ {s(u, w)} := by
          intro e he
          rw [SimpleGraph.mem_outgoingEdges] at he
          rw [Finset.mem_singleton]
          induction e using Sym2.ind with
          | _ x y =>
            rw [SimpleGraph.isOutgoingEdge_mk] at he
            by_contra hne
            have hadj' : C'.Adj x y := by
              rw [SimpleGraph.deleteEdges_adj]
              exact ⟨he.1, by simpa using hne⟩
            rcases he.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
              exact hy (hx.trans hadj'.reachable)
            · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
              exact hx (hy.trans hadj'.symm.reachable)
        have hcut : cutWeight (cactusWeightDoubled C k) A ≤ 2 * k := by
          rw [cutWeight_cactusWeightDoubled C k A]
          have h1 : ((C.outgoingEdges A).filter fun e => C.IsBridge e).card ≤ 1 :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans
              ((Finset.card_le_card hout_sub).trans (by simp))
          have h2 : ((C.outgoingEdges A).filter fun e => ¬ C.IsBridge e).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro e he hnb
            exact hnb (Finset.mem_singleton.mp (hout_sub he) ▸ hb)
          rw [h2, mul_zero, add_zero]
          nlinarith
        exact (minCutBetween_le_cutWeight _ huA hvA).trans hcut
      · -- Case 2: first edge `s(u, w)` is a cycle edge; cut its two incident edges at `u` on the
        -- unique cycle through `s(u, w)`.
        obtain ⟨z₀, cyc₀, hcyc₀, hmem₀⟩ :=
          (isCycleEdge_iff_exists_cycle C s(u, w)).mp ⟨huw, hb⟩
        have hu_cyc₀ : u ∈ cyc₀.support := cyc₀.fst_mem_support_of_mem_edges hmem₀
        let cyc : C.Walk u u := cyc₀.rotate u hu_cyc₀
        have hcyc : cyc.IsCycle := (SimpleGraph.Walk.isCycle_rotate hu_cyc₀).mpr hcyc₀
        have hmem_cyc : s(u, w) ∈ cyc.edges :=
          (SimpleGraph.Walk.rotate_edges cyc₀ u hu_cyc₀).mem_iff.mpr hmem₀
        let e₁ : Sym2 V := s(u, cyc.snd)
        let e₂ : Sym2 V := s(u, cyc.penultimate)
        have he₁_mem : e₁ ∈ cyc.edges := by
          change s(u, cyc.snd) ∈ cyc.edges
          cases hce : cyc with
          | nil => exact absurd hce hcyc.ne_nil
          | cons _ _ => simp
        have he₂_mem : e₂ ∈ cyc.edges := by
          change s(u, cyc.penultimate) ∈ cyc.edges
          have hrev : cyc.reverse.IsCycle := hcyc.reverse
          have hpen : cyc.penultimate = cyc.reverse.snd :=
            (SimpleGraph.Walk.snd_reverse cyc).symm
          rw [hpen]
          have hmem_rev : s(u, cyc.reverse.snd) ∈ cyc.reverse.edges := by
            cases hr : cyc.reverse with
            | nil => exact absurd hr hrev.ne_nil
            | cons _ _ => simp
          simpa [SimpleGraph.Walk.edges_reverse] using hmem_rev
        have he₁_nb : ¬ C.IsBridge e₁ :=
          ((isCycleEdge_iff_exists_cycle C e₁).mpr ⟨u, cyc, hcyc, he₁_mem⟩).2
        have he₂_nb : ¬ C.IsBridge e₂ :=
          ((isCycleEdge_iff_exists_cycle C e₂).mpr ⟨u, cyc, hcyc, he₂_mem⟩).2
        have huw_in : s(u, w) = e₁ ∨ s(u, w) = e₂ := by
          rcases mem_pair_of_isCycle_mem_edges hcyc hmem_cyc with h | h
          · exact Or.inl (by simp [e₁, h])
          · exact Or.inr (by simp [e₂, h])
        let C'' : SimpleGraph V := C.deleteEdges {e₁, e₂}
        have hq_sub : ∀ e ∈ q.edges, e ∉ ({e₁, e₂} : Set (Sym2 V)) := by
          intro e he hmem
          rcases hmem with rfl | rfl
          · exact hu_not_q (q.fst_mem_support_of_mem_edges he)
          · exact hu_not_q (q.fst_mem_support_of_mem_edges he)
        have hreach_wv : C''.Reachable w v := ⟨q.toDeleteEdges {e₁, e₂} hq_sub⟩
        have hnr_uw : ¬ C''.Reachable u w := by
          intro hreach
          obtain ⟨r, hr⟩ := hreach.exists_isPath
          let rC : C.Walk u w := r.mapLe (SimpleGraph.deleteEdges_le _)
          have hrC : rC.IsPath := hr.mapLe (SimpleGraph.deleteEdges_le _)
          have hr_not_e : ∀ e ∈ rC.edges, e ≠ e₁ ∧ e ≠ e₂ := by
            intro e he
            rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at he
            have hmem := r.edges_subset_edgeSet he
            rw [SimpleGraph.edgeSet_deleteEdges] at hmem
            exact ⟨fun h => hmem.2 (Or.inl h), fun h => hmem.2 (Or.inr h)⟩
          have hr_not_uw : s(w, u) ∉ rC.edges := by
            intro hmem
            have hpair := hr_not_e s(w, u) hmem
            rw [Sym2.eq_swap] at hpair
            rcases huw_in with h | h
            · exact hpair.1 h
            · exact hpair.2 h
          have hcyc' : (SimpleGraph.Walk.cons huw.symm rC).IsCycle :=
            isCycle_cons_of_isPath hrC huw.symm hr_not_uw
          have hmem_uw' : s(u, w) ∈ (SimpleGraph.Walk.cons huw.symm rC).edges := by
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_swap]
            exact Or.inl rfl
          have heq_sets : (SimpleGraph.Walk.cons huw.symm rC).edgeSet = cyc.edgeSet :=
            hC.cycle_edgeSet_eq_of_mem_edges hcyc' hcyc hmem_uw' hmem_cyc
          cases hrC_eq : rC with
          | nil => exact C.ne_of_adj huw rfl
          | @cons _ y _ huy r' =>
            have hmem_uy : s(u, y) ∈ cyc.edges := by
              have hmem' : s(u, y) ∈ (SimpleGraph.Walk.cons huw.symm rC).edgeSet := by
                rw [hrC_eq]
                simp [SimpleGraph.Walk.mem_edgeSet]
              rw [heq_sets] at hmem'
              exact hmem'
            have hne12 : s(u, y) ≠ e₁ ∧ s(u, y) ≠ e₂ :=
              hr_not_e s(u, y) (by rw [hrC_eq]; exact List.mem_cons_self)
            rcases mem_pair_of_isCycle_mem_edges hcyc hmem_uy with h | h
            · exact hne12.1 (by simp [e₁, h])
            · exact hne12.2 (by simp [e₂, h])
        have hnr_uv : ¬ C''.Reachable u v := fun h => hnr_uw (h.trans hreach_wv.symm)
        let A : Finset V := Finset.univ.filter fun x => C''.Reachable u x
        have huA : u ∈ A := by simp [A]
        have hvA : v ∉ A := by simp [A, hnr_uv]
        have hout_sub : C.outgoingEdges A ⊆ ({e₁, e₂} : Finset (Sym2 V)) := by
          intro e he
          rw [SimpleGraph.mem_outgoingEdges] at he
          induction e using Sym2.ind with
          | _ x y =>
            rw [SimpleGraph.isOutgoingEdge_mk] at he
            by_contra hne
            have hnot_set : s(x, y) ∉ ({e₁, e₂} : Set (Sym2 V)) := by
              simpa using hne
            have hadj'' : C''.Adj x y := by
              rw [SimpleGraph.deleteEdges_adj]
              exact ⟨he.1, hnot_set⟩
            rcases he.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
              exact hy (hx.trans hadj''.reachable)
            · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
              exact hx (hy.trans hadj''.symm.reachable)
        have hcut : cutWeight (cactusWeightDoubled C k) A ≤ 2 * k := by
          rw [cutWeight_cactusWeightDoubled C k A]
          have h1 : ((C.outgoingEdges A).filter fun e => C.IsBridge e).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro e he hb'
            rcases Finset.mem_insert.mp (hout_sub he) with rfl | he2
            · exact he₁_nb hb'
            · exact he₂_nb (Finset.mem_singleton.mp he2 ▸ hb')
          have h2 : ((C.outgoingEdges A).filter fun e => ¬ C.IsBridge e).card ≤ 2 :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans
              ((Finset.card_le_card hout_sub).trans Finset.card_le_two)
          rw [h1, mul_zero, zero_add]
          nlinarith
        exact (minCutBetween_le_cutWeight _ huA hvA).trans hcut
  · rw [le_minCutBetween_iff _ huv]
    intro X huX hvX
    have hX : IsNonTrivialCut X := ⟨⟨u, huX⟩, fun h => hvX (h ▸ Finset.mem_univ v)⟩
    exact two_mul_k_le_cutWeight_cactus hC k hX

/-- The global minimum cut weight of `cactusWeightDoubled C k` is `2 * k`. -/
theorem minCut_cactusWeightDoubled [Fintype V] [DecidableEq V] {C : SimpleGraph V}
    (hC : IsCactus C) (hV : 2 ≤ Fintype.card V) (k : ℕ) :
    minCut (cactusWeightDoubled C k) = 2 * k := by
  apply le_antisymm
  · obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    obtain ⟨X, hu, hv, hX⟩ := exists_cutWeight_eq_minCutBetween (cactusWeightDoubled C k) huv
    have hnt : IsNonTrivialCut X := ⟨⟨u, hu⟩, fun h => hv (h ▸ Finset.mem_univ v)⟩
    calc
      minCut (cactusWeightDoubled C k) ≤ cutWeight (cactusWeightDoubled C k) X :=
        minCut_le_cutWeight _ hnt
      _ = minCutBetween (cactusWeightDoubled C k) u v := hX
      _ = 2 * k := minCutBetween_cactusWeightDoubled hC k huv
  · rw [le_minCut_iff hV]
    intro A hA
    exact two_mul_k_le_cutWeight_cactus hC k hA

/-- Adding links of weight `2` to `cactusWeightDoubled C k` yields an even cut weight for every
cut `A`; in particular, strictly exceeding `2 * k` implies being at least `2 * k + 2` (i.e.
`k + 1` in the original half-scale). -/
theorem two_dvd_cutWeight_cactus_addLinks [Fintype V] [DecidableEq V] {C : SimpleGraph V}
    (hC : IsCactus C) (k : ℕ) (S : Finset (Sym2 V)) (A : Finset V) :
    2 ∣ cutWeight (addLinkWeights (cactusWeightDoubled C k) S 2) A := by
  rw [cutWeight_addLinkWeights]
  obtain ⟨m, hm⟩ := two_mul_k_dvd_cutWeight_cactus hC k A
  refine ⟨k * m + (S.filter fun l => SimpleGraph.crossesCut A l).card, ?_⟩
  rw [hm]
  ring

end CactusGraphs

/-! ### Cactus Representation of Minimum Cuts and Cactus Link Graph -/

section CactusRepresentation

variable {V Vc : Type*} [Fintype V] [Fintype Vc] [DecidableEq V] [DecidableEq Vc]

/-- Cactus graph representation of all minimum cuts of a weighted multigraph `W` (`main.tex:209`).
Each minimum cut of `C` pulls back along `π` to a minimum cut of `W`, and every minimum cut of `W`
arises as the pullback of some minimum cut of `C`. -/
structure IsCactusRepresentation (W : V → V → ℕ) (C : SimpleGraph Vc) (k : ℕ)
    (π : V → Vc) : Prop where
  /-- `C` is a cactus graph. -/
  isCactus : IsCactus C
  /-- Minimum cut value `k` is positive (graph is connected). -/
  minCut_pos : 0 < k
  /-- `W` has global minimum cut weight `k`. -/
  minCut_eq : minCut W = k
  /-- Every minimum cut of `C` pulls back along `π` to a minimum cut of `W`. -/
  pullback_mem :
    ∀ c ∈ minCuts (cactusWeightDoubled C k), pullbackCut π c ∈ minCuts W
  /-- Every minimum cut of `W` is the pullback of some minimum cut of `C`. -/
  exists_pullback :
    ∀ c ∈ minCuts W, ∃ c' ∈ minCuts (cactusWeightDoubled C k), pullbackCut π c' = c

omit [Fintype Vc] in
/-- A link `l` in `G` covers `pullbackCut π c` iff its projected link `Sym2.map π l` covers `c`. -/
theorem linkCoversCut_pullbackCut_iff (π : V → Vc) (c : Finset Vc) (l : Sym2 V) :
    LinkCoversCut (pullbackCut π c) l ↔ LinkCoversCut c (Sym2.map π l) := by
  induction l using Sym2.ind with
  | _ u v =>
    change LinkCoversCut (pullbackCut π c) s(u, v) ↔ LinkCoversCut c s(π u, π v)
    simp only [linkCoversCut_mk_iff, mem_pullbackCut]

omit [Fintype V] [Fintype Vc] [DecidableEq V] in
/-- Projected cactus link set `L_c`: images of links in `L` under `π`, discarding self-loops
(`main.tex:212, 751-754`). -/
def cactusLinks (π : V → Vc) (L : Finset (Sym2 V)) : Finset (Sym2 Vc) :=
  (L.image (Sym2.map π)).filter fun e => ¬ e.IsDiag

omit [Fintype V] [Fintype Vc] [DecidableEq V] in
theorem mem_cactusLinks_iff (π : V → Vc) (L : Finset (Sym2 V)) (e : Sym2 Vc) :
    e ∈ cactusLinks π L ↔ (∃ l ∈ L, Sym2.map π l = e) ∧ ¬ e.IsDiag := by
  simp [cactusLinks]

omit [Fintype V] [Fintype Vc] [DecidableEq V] in
/-- Cactus link graph `C_L = (V_c, L_c)` (`main.tex:212`). -/
def cactusLinkGraph (π : V → Vc) (L : Finset (Sym2 V)) : SimpleGraph Vc :=
  linkSimpleGraph (cactusLinks π L)

omit [Fintype V] [Fintype Vc] [DecidableEq V] in
/-- A map `lift : Sym2 Vc → Sym2 V` selects a cheapest original preimage link in `L` for each
projected cactus link in `cactusLinks π L` (`main.tex:212, 751-754`). -/
structure IsLinkLift (π : V → Vc) (L : Finset (Sym2 V)) (cost : Sym2 V → ℝ)
    (lift : Sym2 Vc → Sym2 V) : Prop where
  /-- Lifted links belong to `L`. -/
  mem : ∀ e ∈ cactusLinks π L, lift e ∈ L
  /-- Lifting is a right inverse to `Sym2.map π` on `cactusLinks π L`. -/
  map_eq : ∀ e ∈ cactusLinks π L, Sym2.map π (lift e) = e
  /-- The lifted link achieves minimum cost among all preimages in `L`. -/
  cost_le : ∀ e ∈ cactusLinks π L, ∀ l ∈ L, Sym2.map π l = e → cost (lift e) ≤ cost l

omit [Fintype V] [Fintype Vc] [DecidableEq V] in
/-- Every finite link set `L` admits a cheapest-preimage lift `lift : Sym2 Vc → Sym2 V`. -/
theorem exists_isLinkLift (π : V → Vc) (L : Finset (Sym2 V)) (cost : Sym2 V → ℝ)
    (d : Sym2 V) :
    ∃ lift : Sym2 Vc → Sym2 V, IsLinkLift π L cost lift := by
  classical
  have hfiber : ∀ e ∈ cactusLinks π L,
      ∃ l ∈ L.filter (fun x => Sym2.map π x = e),
        ∀ l' ∈ L.filter (fun x => Sym2.map π x = e), cost l ≤ cost l' := by
    intro e he
    obtain ⟨⟨l₀, hl₀, hmap₀⟩, _⟩ := (mem_cactusLinks_iff π L e).mp he
    have hne : (L.filter fun x => Sym2.map π x = e).Nonempty :=
      ⟨l₀, Finset.mem_filter.mpr ⟨hl₀, hmap₀⟩⟩
    exact Finset.exists_min_image _ cost hne
  choose f hf_mem hf_min using hfiber
  refine ⟨fun e => if h : e ∈ cactusLinks π L then f e h else d, ?_⟩
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he l hl hmap => ?_⟩
  · simp only [he, ↓reduceDIte]
    exact (Finset.mem_filter.mp (hf_mem e he)).1
  · simp only [he, ↓reduceDIte]
    exact (Finset.mem_filter.mp (hf_mem e he)).2
  · simp only [he, ↓reduceDIte]
    exact hf_min e he l (Finset.mem_filter.mpr ⟨hl, hmap⟩)

omit [Fintype V] [Fintype Vc] [DecidableEq V] [DecidableEq Vc] in
/-- Projected cactus link cost induced by a cheapest-preimage lift. -/
def cactusCost (cost : Sym2 V → ℝ) (lift : Sym2 Vc → Sym2 V) (e : Sym2 Vc) : ℝ :=
  cost (lift e)

omit [Fintype V] [Fintype Vc] [DecidableEq V] [DecidableEq Vc] in
theorem cactusCost_eq (cost : Sym2 V → ℝ) (lift : Sym2 Vc → Sym2 V) (e : Sym2 Vc) :
    cactusCost cost lift e = cost (lift e) := by
  rfl

end CactusRepresentation

end Papers.arxiv_2402_07753
