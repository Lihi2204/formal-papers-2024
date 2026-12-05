module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Allocation of
   Indivisible Items with a Common Preference Graph: Minimizing Total Dissatisfaction",
   arXiv:2402.00921, https://arxiv.org/abs/2402.00921. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Reduction
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2402_00921.Preliminaries
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.GetD

/-!
# One-Way Directed Bipartite Graphs, Coloring Characterization, and NP-Completeness

Formalizes Section 3 (second half) of `arXiv:2402.00921`:

## Main definitions

* `Papers.arxiv_2402_00921.IsOneWayBipartite`, `xGraph`: one-way directed bipartite
  preference graphs and their undirected `X`-graphs.
* `Papers.arxiv_2402_00921.graphToDigraph`, `graphReach`, `isDAGBool`: polynomial-time
  executable reachability and acyclicity on `Cslib.Complexity.Graph`.
* `Papers.arxiv_2402_00921.MinSumLang`, `MinSumFixedK`, `MinSumBipartiteInDegTwo`: formal
  decision languages for `CG Min-Sum Dissatisfaction` (general, fixed-`k`, and restricted to
  one-way directed bipartite graphs with maximum in-degree at most `2`).
* `Papers.arxiv_2402_00921.subdivideToMinSum`: polynomial-time reduction from `KColoring k`
  to `MinSumBipartiteInDegTwo k` (and `MinSumFixedK k`).

## Main results

* `Papers.arxiv_2402_00921.exists_good_iff_xGraph_colorable` (Lemma
  `lemma:bipartite-good-allocation-coloring`): for a one-way directed bipartite graph `G` and
  `k > Δ⁻(G)`, `G` admits a good allocation iff `G_X` is `k`-colorable.
* `Papers.arxiv_2402_00921.figNotGood_exists_good_four`, `figNotGood_not_exists_good_three`
  (Figure `fig:notgood`): subdivided `K₄` admits a good allocation for `k = 4` but not `k = 3`.
* `Papers.arxiv_2402_00921.minSumBipartiteInDegTwo_npComplete`, `minSumFixedK_npComplete`
  (Theorem `th:3agents`): for every fixed `k ≥ 3`, `CG Min-Sum Dissatisfaction` is `NP`-complete
  even on one-way directed bipartite graphs with maximum in-degree at most `2`.

## References

* N. Chiarelli, C. Dallard, A. Darmann, S. Lendl, M. Milanič, P. Muršič, U. Pferschy,
  *Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total
  Dissatisfaction*, arXiv:2402.00921.
-/

public section

namespace Papers.arxiv_2402_00921

open Relation Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### One-way directed bipartite graphs and Lemma `lemma:bipartite-good-allocation-coloring` -/

/-- A directed graph `G` is a *one-way directed bipartite graph* with bipartition `(X, Y)` if
`X` and `Y` partition the vertex set and every arc goes from `X` to `Y`. -/
def IsOneWayBipartite {V : Type*} (G : Digraph V) (X Y : Set V) : Prop :=
  X ∪ Y = Set.univ ∧ Disjoint X Y ∧ ∀ u v : V, G.Adj u v → u ∈ X ∧ v ∈ Y

theorem isOneWayBipartite_iff {V : Type*} {G : Digraph V} {X Y : Set V} :
    IsOneWayBipartite G X Y ↔
      X ∪ Y = Set.univ ∧ Disjoint X Y ∧ ∀ u v : V, G.Adj u v → u ∈ X ∧ v ∈ Y := by rfl

/-- A digraph admits a one-way bipartite partition iff it contains no directed path of length `2`
(including self-loops). -/
theorem exists_isOneWayBipartite_iff_no_path_two {V : Type*} (G : Digraph V) :
    (∃ X Y : Set V, IsOneWayBipartite G X Y) ↔ ∀ u v w : V, G.Adj u v → ¬ G.Adj v w := by
  constructor
  · rintro ⟨X, Y, -, hdisj, harc⟩ u v w huv hvw
    exact Set.disjoint_left.mp hdisj (harc v w hvw).1 (harc u v huv).2
  · intro hno
    let Y : Set V := {v | ∃ u, G.Adj u v}
    let X : Set V := Yᶜ
    refine ⟨X, Y, Set.compl_union_self Y, disjoint_compl_left, fun u v huv => ⟨?_, ⟨u, huv⟩⟩⟩
    rintro ⟨a, hau⟩
    exact hno a u v hau huv

/-- Every one-way directed bipartite graph is acyclic (a DAG). -/
theorem IsOneWayBipartite.isDAG {V : Type*} {G : Digraph V} {X Y : Set V}
    (hB : IsOneWayBipartite G X Y) : IsDAG G := by
  rw [isDAG_iff]
  intro v hv
  cases hv with
  | single h =>
    have h1 := (isOneWayBipartite_iff.mp hB).2.2 v v h
    exact Set.disjoint_left.mp (isOneWayBipartite_iff.mp hB).2.1 h1.1 h1.2
  | @tail b _ h1 h2 =>
    have hb_in_Y : b ∈ Y := by
      cases h1 with
      | single h => exact ((isOneWayBipartite_iff.mp hB).2.2 _ _ h).2
      | tail _ h => exact ((isOneWayBipartite_iff.mp hB).2.2 _ _ h).2
    have hb_in_X : b ∈ X := ((isOneWayBipartite_iff.mp hB).2.2 _ _ h2).1
    exact Set.disjoint_left.mp (isOneWayBipartite_iff.mp hB).2.1 hb_in_X hb_in_Y

/-- In a one-way directed bipartite graph, `pred[x] = {x}` for every `x ∈ X`. -/
theorem IsOneWayBipartite.predClosed_of_mem_left {V : Type*} [Fintype V] {G : Digraph V}
    {X Y : Set V} (hB : IsOneWayBipartite G X Y) {x : V} (hx : x ∈ X) :
    predClosed G x = {x} := by
  refine predClosed_eq_singleton_of_isSource G ?_
  rw [isSource_iff]
  intro u hux
  exact Set.disjoint_left.mp (isOneWayBipartite_iff.mp hB).2.1 hx
    ((isOneWayBipartite_iff.mp hB).2.2 u x hux).2

/-- In a one-way directed bipartite graph, `pred[y] = insert y (inNeighbors G y)` for every
`y ∈ Y`. -/
theorem IsOneWayBipartite.predClosed_of_mem_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {X Y : Set V} (hB : IsOneWayBipartite G X Y) {y : V} :
    predClosed G y = insert y (inNeighbors G y) := by
  ext u
  simp only [mem_predClosed, Finset.mem_insert, mem_inNeighbors]
  constructor
  · intro huy
    rcases reflTransGen_iff_eq_or_transGen.mp huy with rfl | ht
    · exact Or.inl rfl
    · cases ht with
      | single h => exact Or.inr h
      | @tail b _ h1 h2 =>
        have hbY : b ∈ Y := by
          cases h1 with
          | single h => exact ((isOneWayBipartite_iff.mp hB).2.2 _ _ h).2
          | tail _ h => exact ((isOneWayBipartite_iff.mp hB).2.2 _ _ h).2
        have hbX : b ∈ X := ((isOneWayBipartite_iff.mp hB).2.2 _ _ h2).1
        exact (Set.disjoint_left.mp (isOneWayBipartite_iff.mp hB).2.1 hbX hbY).elim
  · rintro (rfl | h)
    · exact ReflTransGen.refl
    · exact ReflTransGen.single h

/-- The `X`-graph `G_X` of a one-way directed bipartite graph `G = (X ∪ Y, A)`: undirected graph
on `X` where distinct `x, x' ∈ X` are adjacent iff they share a common out-neighbor `y ∈ Y`. -/
def xGraph {V : Type*} (G : Digraph V) (X Y : Set V) : SimpleGraph X where
  Adj a b := a ≠ b ∧ ∃ y ∈ Y, G.Adj a.1 y ∧ G.Adj b.1 y
  symm := ⟨fun _ _ ⟨hne, y, hy, h1, h2⟩ => ⟨hne.symm, y, hy, h2, h1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem xGraph_adj {V : Type*} {G : Digraph V} {X Y : Set V} {a b : X} :
    (xGraph G X Y).Adj a b ↔ a ≠ b ∧ ∃ y ∈ Y, G.Adj a.1 y ∧ G.Adj b.1 y := by rfl

/-- **Lemma `lemma:bipartite-good-allocation-coloring`**: for any one-way directed bipartite
preference graph `G = (X ∪ Y, A)` and any `k > Δ⁻(G)`, `G` admits a good allocation for `Fin k`
agents if and only if its `X`-graph `G_X` is `k`-colorable. -/
theorem exists_good_iff_xGraph_colorable {V : Type*} [Fintype V] {G : Digraph V} {X Y : Set V}
    (hB : IsOneWayBipartite G X Y) {k : ℕ} (hk : maxInDegree G < k) :
    (∃ π : Allocation V (Fin k), IsGood G π) ↔ (xGraph G X Y).Colorable k := by
  classical
  have hcov := (isOneWayBipartite_iff.mp hB).1
  have hdisj := (isOneWayBipartite_iff.mp hB).2.1
  have harc := (isOneWayBipartite_iff.mp hB).2.2
  constructor
  · rintro ⟨π, hgood⟩
    have hX_nonnone : ∀ x : X, ∃ i : Fin k, π.toLabeling x.1 = some i := by
      intro x
      rcases (isGood_iff.mp hgood) x.1 with hall | ⟨hnn, -⟩
      · have hkpos : 0 < k := Nat.zero_lt_of_lt hk
        obtain ⟨u, hu, hlu⟩ := agentDominates_iff_predClosed.mp (hall ⟨0, hkpos⟩)
        rw [hB.predClosed_of_mem_left x.2, Finset.mem_singleton] at hu
        exact ⟨⟨0, hkpos⟩, hu ▸ hlu⟩
      · exact Option.ne_none_iff_exists'.mp (hnn x.1 (self_mem_predClosed G x.1))
    choose c hc using hX_nonnone
    refine ⟨SimpleGraph.Coloring.mk c fun {a b} hab => ?_⟩
    obtain ⟨hne, y, hyY, hay, hby⟩ := xGraph_adj.mp hab
    have hcard_le : (predClosed G y).card ≤ k := by
      rw [hB.predClosed_of_mem_right]
      have hy_not_in : y ∉ inNeighbors G y := fun hm =>
        hB.isDAG.irrefl y ((mem_inNeighbors G).mp hm)
      rw [Finset.card_insert_of_notMem hy_not_in]
      have hdeg := card_inNeighbors_le_maxInDegree G y
      omega
    have hinj : Set.InjOn π.toLabeling (predClosed G y : Set V) := by
      rcases (isGood_iff.mp hgood) y with hall | ⟨-, hinj⟩
      · have hdom_eq : (dominatingAgents G π y).card = Fintype.card (Fin k) := by
          rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
          exact fun i => (mem_dominatingAgents).mpr (hall i)
        have hdom_le := card_dominatingAgents_le_card_predClosed G π y
        rw [Fintype.card_fin] at hdom_eq
        have heq_card : (dominatingAgents G π y).card = (predClosed G y).card := by omega
        exact ((card_dominatingAgents_eq_card_predClosed_iff G π y).mp heq_card).2
      · exact hinj
    intro hceq
    have ha_mem : a.1 ∈ (predClosed G y : Set V) :=
      (mem_predClosed G).mpr (ReflTransGen.single hay)
    have hb_mem : b.1 ∈ (predClosed G y : Set V) :=
      (mem_predClosed G).mpr (ReflTransGen.single hby)
    have hlab_eq : π.toLabeling a.1 = π.toLabeling b.1 := by rw [hc a, hc b, hceq]
    exact hne (Subtype.ext (hinj ha_mem hb_mem hlab_eq))
  · rintro ⟨C⟩
    have hex_free : ∀ y : V, y ∈ Y → ∃ i : Fin k, ∀ u : V, G.Adj u y →
        ∀ hu : u ∈ X, C ⟨u, hu⟩ ≠ i := by
      intro y _
      let used : Finset (Fin k) :=
        (inNeighbors G y).biUnion fun u => if hu : u ∈ X then {C ⟨u, hu⟩} else ∅
      have hcard_used : used.card < Fintype.card (Fin k) := by
        calc
          used.card ≤ ∑ u ∈ inNeighbors G y,
                (if hu : u ∈ X then ({C ⟨u, hu⟩} : Finset (Fin k)) else ∅).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ inNeighbors G y, 1 := by
              refine Finset.sum_le_sum fun u _ => ?_
              split_ifs <;> simp
          _ = (inNeighbors G y).card := by simp
          _ ≤ maxInDegree G := card_inNeighbors_le_maxInDegree G y
          _ < Fintype.card (Fin k) := by simpa using hk
      have hne : (Finset.univ \ used).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        have := Finset.card_le_card hsub
        rw [Finset.card_univ] at this
        omega
      obtain ⟨i, hi⟩ := hne
      rw [Finset.mem_sdiff] at hi
      refine ⟨i, fun u huy huX hEq => hi.2 ?_⟩
      rw [Finset.mem_biUnion]
      exact ⟨u, (mem_inNeighbors G).mpr huy, by simp [huX, hEq]⟩
    let label : V → Option (Fin k) := fun v =>
      if hv : v ∈ X then some (C ⟨v, hv⟩)
      else if hy : v ∈ Y then some (hex_free v hy).choose
      else none
    refine ⟨Allocation.ofLabeling label, isGood_iff.mpr fun v => ?_⟩
    have hv_mem : v ∈ X ∪ Y := hcov ▸ Set.mem_univ v
    rcases hv_mem with hvX | hvY
    · refine Or.inr ⟨?_, ?_⟩
      · intro u hu
        rw [hB.predClosed_of_mem_left hvX, Finset.mem_singleton] at hu
        subst hu
        simp [label, hvX]
      · intro u₁ hu₁ u₂ hu₂ _
        rw [Finset.mem_coe, hB.predClosed_of_mem_left hvX, Finset.mem_singleton] at hu₁ hu₂
        exact hu₁.trans hu₂.symm
    · have hv_notX : v ∉ X := fun h => Set.disjoint_left.mp hdisj h hvY
      refine Or.inr ⟨?_, ?_⟩
      · intro u hu
        rw [hB.predClosed_of_mem_right, Finset.mem_insert, mem_inNeighbors] at hu
        rw [Allocation.toLabeling_ofLabeling]
        rcases hu with rfl | huv
        · simp [label, hv_notX, hvY]
        · have huX : u ∈ X := (harc u v huv).1
          simp [label, huX]
      · intro u₁ hu₁ u₂ hu₂ hEq
        rw [Allocation.toLabeling_ofLabeling] at hEq
        rw [Finset.mem_coe, hB.predClosed_of_mem_right, Finset.mem_insert,
          mem_inNeighbors] at hu₁ hu₂
        rcases hu₁ with rfl | hu₁v <;> rcases hu₂ with rfl | hu₂v
        · rfl
        · have hu₂X : u₂ ∈ X := (harc u₂ u₁ hu₂v).1
          simp only [label, hv_notX, ↓reduceDIte, hvY, hu₂X, Option.some.injEq] at hEq
          exact ((hex_free u₁ hvY).choose_spec u₂ hu₂v hu₂X hEq.symm).elim
        · have hu₁X : u₁ ∈ X := (harc u₁ u₂ hu₁v).1
          simp only [label, hv_notX, ↓reduceDIte, hvY, hu₁X, Option.some.injEq] at hEq
          exact ((hex_free u₂ hvY).choose_spec u₁ hu₁v hu₁X hEq).elim
        · by_contra hne
          have hu₁X : u₁ ∈ X := (harc u₁ v hu₁v).1
          have hu₂X : u₂ ∈ X := (harc u₂ v hu₂v).1
          simp only [label, hu₁X, hu₂X, ↓reduceDIte, Option.some.injEq] at hEq
          have hadj : (xGraph G X Y).Adj ⟨u₁, hu₁X⟩ ⟨u₂, hu₂X⟩ :=
            ⟨fun h => hne (congrArg Subtype.val h), v, hvY, hu₁v, hu₂v⟩
          exact C.valid hadj hEq

/-! ### Concrete ground witness: Figure `fig:notgood` (subdivided `K₄`) -/

/-- Vertex type for Figure `fig:notgood`: `X = Fin 4` and `Y = {p : Fin 4 × Fin 4 // p.1 < p.2}`. -/
abbrev FigNotGoodV : Type := Fin 4 ⊕ {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- The one-way directed bipartite preference graph of Figure `fig:notgood`: `K₄` with every edge
subdivided and oriented toward the subdivision vertex. -/
def figNotGoodGraph : Digraph FigNotGoodV where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inr ⟨(a, b), _⟩ => x = a ∨ x = b
    | _, _ => False

theorem figNotGoodGraph_isOneWayBipartite :
    IsOneWayBipartite figNotGoodGraph (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨?_, ?_, ?_⟩
  · ext v; rcases v with x | y <;> simp
  · rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨y, hy⟩; cases hy
  · intro u v huv
    cases u with
    | inl x =>
      cases v with
      | inl _ => cases huv
      | inr y => exact ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    | inr _ => cases huv

theorem figNotGoodGraph_maxInDegree : maxInDegree figNotGoodGraph = 2 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [maxInDegree_le_iff]
    intro v
    cases v with
    | inl x =>
      have : inNeighbors figNotGoodGraph (Sum.inl x) = ∅ := by
        ext u; cases u <;> simp [figNotGoodGraph]
      simp [this]
    | inr y =>
      rcases y with ⟨⟨a, b⟩, hab⟩
      have hsub : inNeighbors figNotGoodGraph (Sum.inr ⟨(a, b), hab⟩) ⊆
          {Sum.inl a, Sum.inl b} := by
        intro u hu
        rw [mem_inNeighbors] at hu
        cases u with
        | inl x => simp only [figNotGoodGraph] at hu; rcases hu with rfl | rfl <;> simp
        | inr _ => cases hu
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · let y₀ : FigNotGoodV := Sum.inr ⟨(0, 1), by decide⟩
    have hsub : ({Sum.inl 0, Sum.inl 1} : Finset FigNotGoodV) ⊆
        inNeighbors figNotGoodGraph y₀ := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact (mem_inNeighbors figNotGoodGraph).mpr (Or.inl rfl)
      · rw [Finset.mem_singleton.mp hu']
        exact (mem_inNeighbors figNotGoodGraph).mpr (Or.inr rfl)
    calc
      2 = ({Sum.inl 0, Sum.inl 1} : Finset FigNotGoodV).card :=
        (Finset.card_pair (by decide)).symm
      _ ≤ (inNeighbors figNotGoodGraph y₀).card := Finset.card_le_card hsub
      _ ≤ maxInDegree figNotGoodGraph := card_inNeighbors_le_maxInDegree figNotGoodGraph y₀

/-- **Figure `fig:notgood` (positive witness)**: for `k = 4`, the subdivided `K₄` admits a good
allocation. -/
theorem figNotGood_exists_good_four :
    ∃ π : Allocation FigNotGoodV (Fin 4), IsGood figNotGoodGraph π := by
  rw [exists_good_iff_xGraph_colorable figNotGoodGraph_isOneWayBipartite
    (by rw [figNotGoodGraph_maxInDegree]; omega)]
  refine ⟨SimpleGraph.Coloring.mk (fun a => a.2.choose) fun {a b} hab => ?_⟩
  intro hEq
  have h1 : Sum.inl a.2.choose = a.1 := a.2.choose_spec
  have h2 : Sum.inl b.2.choose = b.1 := b.2.choose_spec
  exact hab.1 (Subtype.ext (h1.symm.trans (congrArg Sum.inl hEq |>.trans h2)))

/-- **Figure `fig:notgood` (negative witness)**: for `k = 3`, the subdivided `K₄` admits NO good
allocation because its `X`-graph is `K₄`. -/
theorem figNotGood_not_exists_good_three :
    ¬ ∃ π : Allocation FigNotGoodV (Fin 3), IsGood figNotGoodGraph π := by
  rw [exists_good_iff_xGraph_colorable figNotGoodGraph_isOneWayBipartite
    (by rw [figNotGoodGraph_maxInDegree]; omega)]
  rintro ⟨C⟩
  let f : Fin 4 → Fin 3 := fun i => C ⟨Sum.inl i, ⟨i, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hadj : (xGraph figNotGoodGraph (Set.range Sum.inl) (Set.range Sum.inr)).Adj
        ⟨Sum.inl i, ⟨i, rfl⟩⟩ ⟨Sum.inl j, ⟨j, rfl⟩⟩ := by
      refine ⟨fun h => hne (Sum.inl.inj (congrArg Subtype.val h)), ?_⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨Sum.inr ⟨(i, j), hlt⟩, ⟨_, rfl⟩, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨Sum.inr ⟨(j, i), hgt⟩, ⟨_, rfl⟩, Or.inr rfl, Or.inl rfl⟩
    exact C.valid hadj hij
  have hcard := Fintype.card_le_of_injective f hinj
  simp at hcard

/-! ### Polynomial-time executable reachability and DAG decision on `Cslib.Complexity.Graph` -/

/-- The directed graph on declared vertices `{v // v ∈ G.vertices}` induced by `G.edges`. -/
@[expose] def graphToDigraph (G : Graph) : Digraph {v // v ∈ G.vertices} where
  Adj u v := (u.1, v.1) ∈ G.edges

theorem graphToDigraph_adj (G : Graph) (u v : {w // w ∈ G.vertices}) :
    (graphToDigraph G).Adj u v ↔ (u.1, v.1) ∈ G.edges := Iff.rfl

/-- Executable arc test `(u, v) ∈ G.edges` on `Cslib.Complexity.Graph`. -/
@[expose] def hasArcBool (G : Graph) (u v : ℕ) : Bool :=
  G.edges.any fun e => decide (e.1 = u ∧ e.2 = v)

theorem hasArcBool_eq_true_iff (G : Graph) (u v : ℕ) :
    hasArcBool G u v = true ↔ (u, v) ∈ G.edges := by
  simp only [hasArcBool, List.any_eq_true, decide_eq_true_eq, Prod.exists]
  exact ⟨fun ⟨a, b, hab, ha, hb⟩ => ha ▸ hb ▸ hab, fun h => ⟨u, v, h, rfl, rfl⟩⟩

@[fun_prop]
theorem computableInPolyTime_hasArcBool :
    ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => hasArcBool p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
  unfold hasArcBool
  have hE : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.1.edges)
      (encPair (encPair encGraph encNat) encNat) (encList (encPair encNat encNat)) := by fun_prop
  exact anyWithInput hE (bool_and'
    (decide_eq' ((fst encNat encNat).comp (snd _ _))
      ((snd encGraph encNat).comp ((fst _ _).comp (fst _ _))))
    (decide_eq' ((snd encNat encNat).comp (snd _ _))
      ((snd _ _).comp (fst _ _))))

/-- Helper: `countP` over `G.distinctVertices` equals the cardinality of the matching subtype of
declared vertices `{v // v ∈ G.vertices}`. -/
private theorem countP_distinctVertices_eq_card (G : Graph) (p : ℕ → Bool) :
    G.distinctVertices.countP p =
      (Finset.univ.filter fun v : {u // u ∈ G.vertices} => p v.1 = true).card := by
  classical
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((Graph.nodup_distinctVertices G).filter p)]
  refine Finset.card_bij (fun (v : ℕ) (hv : v ∈ (G.distinctVertices.filter p).toFinset) =>
      ⟨v, Graph.mem_distinctVertices.mp (List.mem_filter.mp (List.mem_toFinset.mp hv)).1⟩)
    ?_ ?_ ?_
  · intro v hv
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (List.mem_filter.mp (List.mem_toFinset.mp hv)).2⟩
  · intro _ _ _ _ hEq; exact congrArg Subtype.val hEq
  · intro v hv
    have hpv : p v.1 = true := (Finset.mem_filter.mp hv).2
    refine ⟨v.1, List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr v.2, hpv⟩), rfl⟩

/-- One breadth-first reachability expansion step on `G.distinctVertices`. -/
@[expose] def stepReach (G : Graph) (s : List ℕ) : List ℕ :=
  G.distinctVertices.filter fun w =>
    s.any fun u => decide (u = w) || hasArcBool G u w

/-- `n`-step reachability from `u₀` in `G`. -/
@[expose] def reachFrom (G : Graph) (u₀ : ℕ) (n : ℕ) : List ℕ :=
  (stepReach G)^[n] (G.distinctVertices.filter fun w => decide (w = u₀))

/-- Vertices of `G` reachable from `u₀` by a directed path in `graphToDigraph G`. -/
@[expose] def graphReach (G : Graph) (u₀ : ℕ) : List ℕ :=
  reachFrom G u₀ G.distinctVertices.length

/-- Reachability test: is `v` reachable from `u` in `graphToDigraph G`? -/
@[expose] def reachBool (G : Graph) (u v : ℕ) : Bool :=
  (graphReach G u).any fun w => decide (w = v)

private theorem reachFrom_sublist (G : Graph) (u₀ : ℕ) (n : ℕ) :
    (reachFrom G u₀ n).Sublist G.distinctVertices := by
  cases n with
  | zero => exact List.filter_sublist
  | succ n =>
    simp only [reachFrom, Function.iterate_succ_apply', stepReach]
    exact List.filter_sublist

private theorem reachFrom_subset_succ (G : Graph) (u₀ : ℕ) (n : ℕ) :
    reachFrom G u₀ n ⊆ reachFrom G u₀ (n + 1) := by
  intro w hw
  rw [reachFrom, Function.iterate_succ_apply', stepReach, List.mem_filter]
  refine ⟨(reachFrom_sublist G u₀ n).subset hw, List.any_eq_true.mpr ⟨w, hw, by simp⟩⟩

private theorem stepReach_congr (G : Graph) {s t : List ℕ} (h : ∀ w, w ∈ s ↔ w ∈ t) :
    stepReach G s = stepReach G t := by
  simp only [stepReach]
  refine List.filter_congr fun _ _ => Bool.eq_iff_iff.mpr ?_
  simp only [List.any_eq_true, h]

private theorem reachFrom_fixed (G : Graph) (u₀ : ℕ) :
    stepReach G (graphReach G u₀) = graphReach G u₀ := by
  let s (n : ℕ) := (reachFrom G u₀ n).toFinset
  have hincl (n : ℕ) : s n ⊆ s (n + 1) := fun w hw =>
    List.mem_toFinset.mpr (reachFrom_subset_succ G u₀ n (List.mem_toFinset.mp hw))
  have hmono : Monotone fun n => (s n).card :=
    monotone_nat_of_le_succ fun n => Finset.card_le_card (hincl n)
  have hbound (n : ℕ) : (s n).card ≤ G.distinctVertices.length := by
    have hsub : s n ⊆ G.distinctVertices.toFinset := fun w hw =>
      List.mem_toFinset.mpr ((reachFrom_sublist G u₀ n).subset (List.mem_toFinset.mp hw))
    calc
      (s n).card ≤ G.distinctVertices.toFinset.card := Finset.card_le_card hsub
      _ ≤ G.distinctVertices.length := List.toFinset_card_le _
  have heq (n : ℕ) (h : (s n).card = (s (n + 1)).card) : s n = s (n + 1) :=
    Finset.eq_of_subset_of_card_le (hincl n) h.ge
  have hnext (n : ℕ) (h : (s n).card = (s (n + 1)).card) :
      reachFrom G u₀ (n + 1) = reachFrom G u₀ (n + 2) := by
    have hm (w : ℕ) : w ∈ reachFrom G u₀ n ↔ w ∈ reachFrom G u₀ (n + 1) := by
      simpa only [s, List.mem_toFinset] using Finset.ext_iff.mp (heq n h) w
    simpa only [reachFrom, Function.iterate_succ_apply'] using stepReach_congr G hm
  have hstab (n : ℕ) (h : (s n).card = (s (n + 1)).card) :
      (s (n + 1)).card = (s (n + 2)).card := by
    simp only [s, hnext n h]
  by_cases hu₀ : u₀ ∈ G.distinctVertices
  · have hs0 : 1 ≤ (s 0).card := by
      refine Finset.card_pos.mpr ⟨u₀, List.mem_toFinset.mpr ?_⟩
      simp [reachFrom, hu₀]
    have hstabilises : ∀ (k : ℕ), (∀ m < k, (s m).card < (s (m + 1)).card) →
        (s 0).card + k ≤ (s k).card := by
      intro k
      induction k with
      | zero => intro _; omega
      | succ k ih =>
        intro hlt
        have h1 := ih fun m hm => hlt m (Nat.lt_succ_of_lt hm)
        have h2 := hlt k (Nat.lt_succ_self k)
        omega
    have hex_eq : ∃ m < G.distinctVertices.length, (s m).card = (s (m + 1)).card := by
      by_contra hno
      push Not at hno
      have hlt : ∀ m < G.distinctVertices.length, (s m).card < (s (m + 1)).card := fun m hm =>
        lt_of_le_of_ne (hmono (Nat.le_succ m)) (hno m hm)
      have hge := hstabilises G.distinctVertices.length hlt
      have hbd := hbound G.distinctVertices.length
      omega
    obtain ⟨m, hm, hmeq⟩ := hex_eq
    have hall_eq : ∀ d : ℕ, (s (m + d)).card = (s (m + d + 1)).card := by
      intro d
      induction d with
      | zero => exact hmeq
      | succ d ih => exact hstab (m + d) ih
    have hprev := hall_eq (G.distinctVertices.length - 1 - m)
    have hadd : m + (G.distinctVertices.length - 1 - m) = G.distinctVertices.length - 1 := by omega
    rw [hadd] at hprev
    have hfin := hnext (G.distinctVertices.length - 1) hprev
    have h1 : G.distinctVertices.length - 1 + 1 = G.distinctVertices.length := by omega
    have h2 : G.distinctVertices.length - 1 + 2 = G.distinctVertices.length + 1 := by omega
    rw [h1, h2] at hfin
    simpa only [graphReach, reachFrom, Function.iterate_succ_apply'] using hfin.symm
  · have hnil : ∀ n, reachFrom G u₀ n = [] := by
      intro n
      induction n with
      | zero =>
        simp only [reachFrom, Function.iterate_zero_apply, List.filter_eq_nil_iff,
          decide_eq_true_eq]
        intro w hw hEq
        exact hu₀ (hEq ▸ hw)
      | succ n ih =>
        rw [reachFrom, Function.iterate_succ_apply']
        change stepReach G (reachFrom G u₀ n) = []
        rw [ih]
        simp [stepReach]
    rw [graphReach, hnil]
    simp [stepReach]

private theorem reachFrom_sound (G : Graph) {u₀ : {v // v ∈ G.vertices}} :
    ∀ (n : ℕ) {w : ℕ}, w ∈ reachFrom G u₀.1 n →
      ∃ hw : w ∈ G.vertices, ReflTransGen (graphToDigraph G).Adj u₀ ⟨w, hw⟩
  | 0, w, hw => by
    simp only [reachFrom, Function.iterate_zero_apply, List.mem_filter, decide_eq_true_eq] at hw
    rcases hw with ⟨_, rfl⟩
    exact ⟨u₀.2, ReflTransGen.refl⟩
  | n + 1, w, hw => by
    simp only [reachFrom, Function.iterate_succ_apply', stepReach, List.mem_filter,
      List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, hasArcBool_eq_true_iff] at hw
    rcases hw with ⟨hwV, u, hu, rfl | huv⟩
    · exact reachFrom_sound G n hu
    · obtain ⟨huV, hreach⟩ := reachFrom_sound G n hu
      exact ⟨Graph.mem_distinctVertices.mp hwV, ReflTransGen.tail hreach huv⟩

/-- Exact characterization of `graphReach G u₀`: lists all vertices reachable from `u₀` in
`graphToDigraph G`. -/
theorem mem_graphReach_iff (G : Graph) (u₀ v : {w // w ∈ G.vertices}) :
    v.1 ∈ graphReach G u₀.1 ↔ ReflTransGen (graphToDigraph G).Adj u₀ v := by
  constructor
  · intro hv
    obtain ⟨_, hreach⟩ := reachFrom_sound G G.distinctVertices.length hv
    exact hreach
  · intro hreach
    induction hreach with
    | refl =>
      have h0 : u₀.1 ∈ reachFrom G u₀.1 0 := by
        simp [reachFrom, Graph.mem_distinctVertices.mpr u₀.2]
      have hmono : ∀ n, reachFrom G u₀.1 0 ⊆ reachFrom G u₀.1 n := by
        intro n
        induction n with
        | zero => exact fun _ h => h
        | succ n ih => exact fun x hx => reachFrom_subset_succ G u₀.1 n (ih hx)
      exact hmono G.distinctVertices.length h0
    | @tail b c _ hbc ih =>
      rw [← reachFrom_fixed G u₀.1, stepReach, List.mem_filter]
      refine ⟨Graph.mem_distinctVertices.mpr c.2, List.any_eq_true.mpr ?_⟩
      have hbc' : (b.1, c.1) ∈ G.edges := hbc
      exact ⟨b.1, ih, by simp [hasArcBool_eq_true_iff, hbc']⟩

theorem reachBool_eq_true_iff (G : Graph) (u v : {w // w ∈ G.vertices}) :
    reachBool G u.1 v.1 = true ↔ ReflTransGen (graphToDigraph G).Adj u v := by
  simp only [reachBool, List.any_eq_true, decide_eq_true_eq]
  rw [← mem_graphReach_iff G u v]
  exact ⟨fun ⟨w, hw, heq⟩ => heq ▸ hw, fun hv => ⟨v.1, hv, rfl⟩⟩

@[fun_prop]
theorem computableInPolyTime_stepReach :
    ComputableInPolyTime (fun p : Graph × List ℕ => stepReach p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  unfold stepReach
  have hV : ComputableInPolyTime (fun p : Graph × List ℕ => p.1.distinctVertices)
      (encPair encGraph (encList encNat)) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (fst _ _)
  have hS : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
    (snd _ _).comp (fst _ _)
  exact filterWithInput hV (anyWithInput hS (bool_or'
    (decide_eq' (snd _ _) ((snd _ _).comp (fst _ _)))
    (computableInPolyTime_hasArcBool.comp
      ((((fst _ _).comp ((fst _ _).comp (fst _ _))).prod (snd _ _)).prod
        ((snd _ _).comp (fst _ _))))))

@[fun_prop]
theorem computableInPolyTime_graphReach :
    ComputableInPolyTime (fun p : Graph × ℕ => graphReach p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  unfold graphReach reachFrom
  have hV : ComputableInPolyTime (fun p : Graph × ℕ => p.1.distinctVertices)
      (encPair encGraph encNat) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (fst _ _)
  have hlen : ComputableInPolyTime (fun p : Graph × ℕ => p.1.distinctVertices.length)
      (encPair encGraph encNat) encUnary :=
    (length_list encNat).comp hV
  have hinit : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.distinctVertices.filter fun w => decide (w = p.2))
      (encPair encGraph encNat) (encList encNat) :=
    filterWithInput hV (decide_eq' (snd _ _) ((snd _ _).comp (fst _ _)))
  exact ComputableInPolyTime.iterateWith
    (fst encGraph encNat) hlen hinit computableInPolyTime_stepReach
    hV.polyBounded_length
    (fun p i _ => length_encList_sublist encNat (reachFrom_sublist p.1 p.2 i))

@[fun_prop]
theorem computableInPolyTime_reachBool :
    ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => reachBool p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
  unfold reachBool
  exact anyWithInput (computableInPolyTime_graphReach.comp (fst _ _))
    (decide_eq' (snd _ _) ((snd _ _).comp (fst _ _)))

/-- Executable DAG test on `Cslib.Complexity.Graph`: checks there is no directed cycle on
declared vertices. -/
@[expose] def isDAGBool (G : Graph) : Bool :=
  G.distinctVertices.all fun u =>
    G.distinctVertices.all fun v => !(hasArcBool G u v && reachBool G v u)

theorem isDAGBool_eq_true_iff (G : Graph) : isDAGBool G = true ↔ IsDAG (graphToDigraph G) := by
  simp only [isDAGBool, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Bool.and_eq_true, Graph.mem_distinctVertices, isDAG_iff]
  constructor
  · intro h u hu
    cases hu with
    | single huv =>
      exact h u.1 u.2 u.1 u.2
        ⟨(hasArcBool_eq_true_iff G u.1 u.1).mpr huv,
          (reachBool_eq_true_iff G u u).mpr ReflTransGen.refl⟩
    | @tail b _ h1 h2 =>
      exact h b.1 b.2 u.1 u.2
        ⟨(hasArcBool_eq_true_iff G b.1 u.1).mpr h2,
          (reachBool_eq_true_iff G u b).mpr h1.to_reflTransGen⟩
  · intro hdag u hu v hv ⟨ha, hreach⟩
    have huv : (graphToDigraph G).Adj ⟨u, hu⟩ ⟨v, hv⟩ := (hasArcBool_eq_true_iff G u v).mp ha
    have hr := (reachBool_eq_true_iff G ⟨v, hv⟩ ⟨u, hu⟩).mp hreach
    exact hdag ⟨u, hu⟩ (TransGen.head' huv hr)

@[fun_prop]
theorem computableInPolyTime_isDAGBool :
    ComputableInPolyTime isDAGBool encGraph encBool := by
  unfold isDAGBool
  have hV := Graph.computableInPolyTime_distinctVertices
  have hproj1 : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => ((p.1.1, p.1.2), p.2))
      (encPair (encPair encGraph encNat) encNat) (encPair (encPair encGraph encNat) encNat) :=
    id'
  have hproj2 : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => ((p.1.1, p.2), p.1.2))
      (encPair (encPair encGraph encNat) encNat) (encPair (encPair encGraph encNat) encNat) := by
    fun_prop
  exact allWithInput hV (allWithInput (hV.comp (fst _ _)) (bool_not.comp
    (bool_and' (computableInPolyTime_hasArcBool.comp hproj1)
      (computableInPolyTime_reachBool.comp hproj2))))

/-- Executable test that `graphToDigraph G` is a one-way directed bipartite graph (no directed
path of length `2`) with maximum in-degree at most `2`. -/
@[expose] def isOneWayBipartiteInDegTwoBool (G : Graph) : Bool :=
  (G.distinctVertices.all fun u =>
    G.distinctVertices.all fun v =>
      G.distinctVertices.all fun w => !(hasArcBool G u v && hasArcBool G v w)) &&
  (G.distinctVertices.all fun v =>
    decide ((G.distinctVertices.countP fun u => hasArcBool G u v) ≤ 2))

theorem countP_inNeighbors_eq_card (G : Graph) (v : {w // w ∈ G.vertices}) :
    (G.distinctVertices.countP fun u => hasArcBool G u v.1) =
      (inNeighbors (graphToDigraph G) v).card := by
  classical
  rw [countP_distinctVertices_eq_card]
  congr 1
  ext u
  simp [mem_inNeighbors, hasArcBool_eq_true_iff, graphToDigraph]

theorem isOneWayBipartiteInDegTwoBool_eq_true_iff (G : Graph) :
    isOneWayBipartiteInDegTwoBool G = true ↔
      (∃ X Y : Set {w // w ∈ G.vertices}, IsOneWayBipartite (graphToDigraph G) X Y) ∧
        maxInDegree (graphToDigraph G) ≤ 2 := by
  rw [exists_isOneWayBipartite_iff_no_path_two]
  simp only [isOneWayBipartiteInDegTwoBool, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq, Graph.mem_distinctVertices]
  constructor
  · rintro ⟨hno, hdeg⟩
    refine ⟨fun u v w huv hvw => ?_, ?_⟩
    · exact hno u.1 u.2 v.1 v.2 w.1 w.2
        ⟨(hasArcBool_eq_true_iff G u.1 v.1).mpr huv,
          (hasArcBool_eq_true_iff G v.1 w.1).mpr hvw⟩
    · rw [maxInDegree_le_iff]
      intro v
      rw [← countP_inNeighbors_eq_card G v]
      exact hdeg v.1 v.2
  · rintro ⟨hno, hdeg⟩
    refine ⟨fun u hu v hv w hw ⟨ha1, ha2⟩ => ?_, fun v hv => ?_⟩
    · exact hno ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ ((hasArcBool_eq_true_iff G u v).mp ha1)
        ((hasArcBool_eq_true_iff G v w).mp ha2)
    · rw [countP_inNeighbors_eq_card G ⟨v, hv⟩]
      exact (card_inNeighbors_le_maxInDegree (graphToDigraph G) ⟨v, hv⟩).trans hdeg

@[fun_prop]
theorem computableInPolyTime_isOneWayBipartiteInDegTwoBool :
    ComputableInPolyTime isOneWayBipartiteInDegTwoBool encGraph encBool := by
  unfold isOneWayBipartiteInDegTwoBool
  have hV := Graph.computableInPolyTime_distinctVertices
  have hno : ComputableInPolyTime
      (fun G : Graph => G.distinctVertices.all fun u =>
        G.distinctVertices.all fun v =>
          G.distinctVertices.all fun w => !(hasArcBool G u v && hasArcBool G v w))
      encGraph encBool := by
    have hp1 : ComputableInPolyTime
        (fun p : ((Graph × ℕ) × ℕ) × ℕ => ((p.1.1.1, p.1.1.2), p.1.2))
        (encPair (encPair (encPair encGraph encNat) encNat) encNat)
        (encPair (encPair encGraph encNat) encNat) := by fun_prop
    have hp2 : ComputableInPolyTime
        (fun p : ((Graph × ℕ) × ℕ) × ℕ => ((p.1.1.1, p.1.2), p.2))
        (encPair (encPair (encPair encGraph encNat) encNat) encNat)
        (encPair (encPair encGraph encNat) encNat) := by fun_prop
    exact allWithInput hV (allWithInput (hV.comp (fst _ _))
      (allWithInput (hV.comp ((fst _ _).comp (fst _ _))) (bool_not.comp
        (bool_and' (computableInPolyTime_hasArcBool.comp hp1)
          (computableInPolyTime_hasArcBool.comp hp2)))))
  have hdeg : ComputableInPolyTime
      (fun G : Graph => G.distinctVertices.all fun v =>
        decide ((G.distinctVertices.countP fun u => hasArcBool G u v) ≤ 2))
      encGraph encBool := by
    have hcnt : ComputableInPolyTime
        (fun p : Graph × ℕ => p.1.distinctVertices.countP fun u => hasArcBool p.1 u p.2)
        (encPair encGraph encNat) encUnary := by
      have hp : ComputableInPolyTime
          (fun p : (Graph × ℕ) × ℕ => ((p.1.1, p.2), p.1.2))
          (encPair (encPair encGraph encNat) encNat)
          (encPair (encPair encGraph encNat) encNat) := by fun_prop
      exact countPWithInput (hV.comp (fst _ _)) (computableInPolyTime_hasArcBool.comp hp)
    exact allWithInput hV (unary_le' hcnt (const 2))
  exact bool_and' hno hdeg

/-! ### Decision problems for `CG Min-Sum Dissatisfaction` and Theorem `th:3agents` -/

/-- The general decision problem **`CG Min-Sum Dissatisfaction`**: given `(G, k, d)`, is `G` a
DAG admitting an allocation for `k` agents with total dissatisfaction at most `d`? -/
def MinSumLang : Set ((Graph × ℕ) × ℕ) :=
  {x | IsDAG (graphToDigraph x.1.1) ∧
    ∃ π : Allocation {v // v ∈ x.1.1.vertices} (Fin x.1.2),
      totalDissatisfaction (graphToDigraph x.1.1) π ≤ x.2}

theorem mem_minSumLang {x : (Graph × ℕ) × ℕ} : x ∈ MinSumLang ↔ IsDAG (graphToDigraph x.1.1) ∧
    ∃ π : Allocation {v // v ∈ x.1.1.vertices} (Fin x.1.2),
      totalDissatisfaction (graphToDigraph x.1.1) π ≤ x.2 := by rfl

/-- Fixed-`k` **`CG Min-Sum Dissatisfaction`**: given `(G, d)`, is `G` a DAG admitting an
allocation for `k` agents with total dissatisfaction at most `d`? -/
def MinSumFixedK (k : ℕ) : Set (Graph × ℕ) :=
  {x | IsDAG (graphToDigraph x.1) ∧
    ∃ π : Allocation {v // v ∈ x.1.vertices} (Fin k),
      totalDissatisfaction (graphToDigraph x.1) π ≤ x.2}

theorem mem_minSumFixedK {k : ℕ} {x : Graph × ℕ} : x ∈ MinSumFixedK k ↔
    IsDAG (graphToDigraph x.1) ∧ ∃ π : Allocation {v // v ∈ x.1.vertices} (Fin k),
      totalDissatisfaction (graphToDigraph x.1) π ≤ x.2 := by rfl

/-- Restricted fixed-`k` **`CG Min-Sum Dissatisfaction`** on one-way directed bipartite graphs with
maximum in-degree at most `2` (Theorem `th:3agents`). -/
def MinSumBipartiteInDegTwo (k : ℕ) : Set (Graph × ℕ) :=
  {x | (∃ X Y : Set {v // v ∈ x.1.vertices}, IsOneWayBipartite (graphToDigraph x.1) X Y) ∧
    maxInDegree (graphToDigraph x.1) ≤ 2 ∧
    ∃ π : Allocation {v // v ∈ x.1.vertices} (Fin k),
      totalDissatisfaction (graphToDigraph x.1) π ≤ x.2}

/-- Certificate label reader for fixed `k` agents: reads a value in `{0, …, k}` from unary blocks
of width `k + 1` (values `< k` denote agent indices; `k` or larger denotes `NULL`). -/
def allocLabelOf (k : ℕ) (V : List ℕ) (w : List Bool) (v : ℕ) : ℕ :=
  (List.range (k + 1)).countP fun c => w.getD ((k + 1) * V.idxOf v + c) false

/-- Total dissatisfaction computed directly from the certificate `w` on `G` for `k` agents. -/
def certTotalDiss (k : ℕ) (G : Graph) (w : List Bool) : ℕ :=
  ((List.range k).map fun i =>
    G.distinctVertices.countP fun v =>
      !(G.distinctVertices.any fun u =>
        decide (allocLabelOf k G.distinctVertices w u = i) && reachBool G u v)).sum

/-- Polynomial-time verifier for `MinSumFixedK k`. -/
def minSumFixedKVerifier (k : ℕ) (x : (Graph × ℕ) × List Bool) : Bool :=
  isDAGBool x.1.1 && !(decide (x.1.2 < certTotalDiss k x.1.1 x.2))

/-- Polynomial-time verifier for `MinSumBipartiteInDegTwo k`. -/
def minSumBipartiteVerifier (k : ℕ) (x : (Graph × ℕ) × List Bool) : Bool :=
  isOneWayBipartiteInDegTwoBool x.1.1 && !(decide (x.1.2 < certTotalDiss k x.1.1 x.2))

private def certLabeling (k : ℕ) (G : Graph) (w : List Bool) :
    {u // u ∈ G.vertices} → Option (Fin k) := fun v =>
  if h : allocLabelOf k G.distinctVertices w v.1 < k then
    some ⟨allocLabelOf k G.distinctVertices w v.1, h⟩
  else none

private theorem certTotalDiss_eq (k : ℕ) (G : Graph) (w : List Bool) :
    certTotalDiss k G w =
      totalDissatisfaction (graphToDigraph G) (Allocation.ofLabeling (certLabeling k G w)) := by
  classical
  rw [totalDissatisfaction_eq_sum, certTotalDiss]
  have hsum_range : ∀ g : ℕ → ℕ, ((List.range k).map g).sum = ∑ i : Fin k, g i.val := by
    intro g
    rw [Fin.sum_univ_eq_sum_range g k, ← List.sum_toFinset _ List.nodup_range]
    simp [List.toFinset_range]
  rw [hsum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dissatisfaction_eq_card_filter, countP_distinctVertices_eq_card]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
    List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, Graph.mem_distinctVertices,
    agentDominates_iff, Allocation.mem_ofLabeling_assign, not_exists]
  constructor
  · intro hall u ⟨hfu, hreach⟩
    have hlab : allocLabelOf k G.distinctVertices w u.1 = i.val := by
      simp only [certLabeling] at hfu
      split_ifs at hfu
      exact congrArg Fin.val (Option.some.inj hfu)
    exact hall u.1 u.2 ⟨hlab, (reachBool_eq_true_iff G u v).mpr hreach⟩
  · intro hall u hu ⟨hlab, hreach⟩
    have hfu : certLabeling k G w ⟨u, hu⟩ = some i := by
      simp only [certLabeling]
      have hlt : allocLabelOf k G.distinctVertices w u < k := hlab ▸ i.isLt
      simp only [hlt, ↓reduceDIte]
      exact congrArg some (Fin.ext hlab)
    exact hall ⟨u, hu⟩ ⟨hfu, (reachBool_eq_true_iff G ⟨u, hu⟩ v).mp hreach⟩

private theorem isVerifier_minSumFixedK (k : ℕ) :
    IsVerifier (encPair encGraph encNat)
      (Polynomial.C (k + 1) * Polynomial.X) (minSumFixedKVerifier k) (MinSumFixedK k) := by
  intro ⟨G, d⟩
  simp only [MinSumFixedK, Set.mem_ofPred_eq, minSumFixedKVerifier, Bool.and_eq_true,
    isDAGBool_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  constructor
  · rintro ⟨hdag, π, hle⟩
    let enc_len := (encPair encGraph encNat (G, d)).length
    have hlen_V : G.distinctVertices.length ≤ enc_len := by
      have h1 := G.length_distinctVertices_le
      have h2 : (encGraph G).length ≤ enc_len := by
        dsimp only [enc_len]; enc_len
      omega
    let valFn : ℕ → ℕ := fun idx =>
      if hidx : idx < G.distinctVertices.length then
        match π.toLabeling (G.vertexEquiv ⟨idx, hidx⟩) with
        | some i => i.val
        | none => k
      else k
    let w := unaryBlocks (k + 1) ((k + 1) * enc_len) valFn
    refine ⟨w, length_unaryBlocks _ _ _, hdag, ?_⟩
    have hlab_eq : ∀ v : {u // u ∈ G.vertices}, certLabeling k G w v = π.toLabeling v := by
      intro v
      have hv_mem : v.1 ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr v.2
      have hlt : G.distinctVertices.idxOf v.1 < G.distinctVertices.length :=
        List.idxOf_lt_length_iff.mpr hv_mem
      have hval_le : valFn (G.distinctVertices.idxOf v.1) ≤ k + 1 := by
        dsimp only [valFn]
        simp only [hlt, ↓reduceDIte]
        cases π.toLabeling (G.vertexEquiv ⟨G.distinctVertices.idxOf v.1, hlt⟩) with
        | none => exact Nat.le_succ k
        | some i => exact Nat.le_succ_of_le (Nat.le_of_lt i.isLt)
      have hcnt : allocLabelOf k G.distinctVertices w v.1 =
          valFn (G.distinctVertices.idxOf v.1) := by
        rw [allocLabelOf]
        exact countP_unaryBlocks hval_le (Nat.mul_le_mul_left (k + 1) (by omega))
      have heq_v : G.vertexEquiv ⟨G.distinctVertices.idxOf v.1, hlt⟩ = v := by
        apply Subtype.ext
        rw [Graph.vertexEquiv_apply, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
      have hval_eval : valFn (G.distinctVertices.idxOf v.1) =
          match π.toLabeling v with | some i => i.val | none => k := by
        dsimp only [valFn]
        simp only [hlt, ↓reduceDIte, heq_v]
      have hcnt' : allocLabelOf k G.distinctVertices w v.1 =
          match π.toLabeling v with | some i => i.val | none => k :=
        hcnt.trans hval_eval
      cases hπv : π.toLabeling v with
      | none =>
        rw [hπv] at hcnt'
        simp [certLabeling, hcnt']
      | some i =>
        rw [hπv] at hcnt'
        simp [certLabeling, hcnt', i.isLt]
    rw [certTotalDiss_eq]
    have halloc_eq : Allocation.ofLabeling (certLabeling k G w) = π := by
      rw [← Allocation.ofLabeling_toLabeling π]
      congr 1; funext v; exact hlab_eq v
    rw [halloc_eq]
    exact hle
  · rintro ⟨w, -, hdag, hle⟩
    rw [certTotalDiss_eq] at hle
    exact ⟨hdag, _, hle⟩

private theorem isVerifier_minSumBipartite (k : ℕ) :
    IsVerifier (encPair encGraph encNat)
      (Polynomial.C (k + 1) * Polynomial.X) (minSumBipartiteVerifier k)
      (MinSumBipartiteInDegTwo k) := by
  intro ⟨G, d⟩
  have hbase := isVerifier_minSumFixedK k (G, d)
  simp only [MinSumBipartiteInDegTwo, MinSumFixedK, Set.mem_ofPred_eq, minSumBipartiteVerifier,
    minSumFixedKVerifier, Bool.and_eq_true, isOneWayBipartiteInDegTwoBool_eq_true_iff,
    isDAGBool_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hbase ⊢
  constructor
  · rintro ⟨⟨X, Y, hB⟩, hdeg, π, hle⟩
    obtain ⟨w, hwlen, -, hwle⟩ := hbase.mp ⟨hB.isDAG, π, hle⟩
    exact ⟨w, hwlen, ⟨⟨X, Y, hB⟩, hdeg⟩, hwle⟩
  · rintro ⟨w, hwlen, ⟨⟨X, Y, hB⟩, hdeg⟩, hwle⟩
    obtain ⟨-, π, hle⟩ := hbase.mpr ⟨w, hwlen, hB.isDAG, hwle⟩
    exact ⟨⟨X, Y, hB⟩, hdeg, π, hle⟩

private theorem computableInPolyTime_allocLabelOf (k : ℕ) :
    ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × ℕ => allocLabelOf k p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encBits) encNat) encUnary := by
  have hrange : ComputableInPolyTime
      (fun _ : (List ℕ × List Bool) × ℕ => List.range (k + 1))
      (encPair (encPair (encList encNat) encBits) encNat) (encList encUnary) := const _
  exact countPWithInput hrange (by fun_prop)

private theorem computableInPolyTime_certTotalDiss (k : ℕ) :
    ComputableInPolyTime (fun p : Graph × List Bool => certTotalDiss k p.1 p.2)
      (encPair encGraph encBits) encNat := by
  unfold certTotalDiss
  have hV : ComputableInPolyTime (fun p : Graph × List Bool => p.1.distinctVertices)
      (encPair encGraph encBits) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (fst _ _)
  have hlab : ComputableInPolyTime
      (fun p : (Graph × List Bool) × ℕ => allocLabelOf k p.1.1.distinctVertices p.1.2 p.2)
      (encPair (encPair encGraph encBits) encNat) encUnary :=
    (computableInPolyTime_allocLabelOf k).comp
      (g := fun p : (Graph × List Bool) × ℕ => ((p.1.1.distinctVertices, p.1.2), p.2))
      (by fun_prop)
  have hterm : ComputableInPolyTime
      (fun p : (Graph × List Bool) × ℕ =>
        p.1.1.distinctVertices.countP fun v =>
          !(p.1.1.distinctVertices.any fun u =>
            decide (allocLabelOf k p.1.1.distinctVertices p.1.2 u = p.2) && reachBool p.1.1 u v))
      (encPair (encPair encGraph encBits) encUnary) encUnary := by
    have hV1 : ComputableInPolyTime
        (fun p : (Graph × List Bool) × ℕ => p.1.1.distinctVertices)
        (encPair (encPair encGraph encBits) encUnary) (encList encNat) :=
      hV.comp (fst _ _)
    have hV2 : ComputableInPolyTime
        (fun p : ((Graph × List Bool) × ℕ) × ℕ => p.1.1.1.distinctVertices)
        (encPair (encPair (encPair encGraph encBits) encUnary) encNat) (encList encNat) :=
      hV1.comp (fst _ _)
    have hlab_u : ComputableInPolyTime
        (fun p : (((Graph × List Bool) × ℕ) × ℕ) × ℕ =>
          allocLabelOf k p.1.1.1.1.distinctVertices p.1.1.1.2 p.2)
        (encPair (encPair (encPair (encPair encGraph encBits) encUnary) encNat) encNat)
        encUnary :=
      hlab.comp ((((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod (snd _ _))
    have hi : ComputableInPolyTime
        (fun p : (((Graph × List Bool) × ℕ) × ℕ) × ℕ => p.1.1.2)
        (encPair (encPair (encPair (encPair encGraph encBits) encUnary) encNat) encNat)
        encUnary :=
      (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hreach : ComputableInPolyTime
        (fun p : (((Graph × List Bool) × ℕ) × ℕ) × ℕ => reachBool p.1.1.1.1 p.2 p.1.2)
        (encPair (encPair (encPair (encPair encGraph encBits) encUnary) encNat) encNat)
        encBool :=
      computableInPolyTime_reachBool.comp
        ((((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod (snd _ _)).prod
          ((snd _ _).comp (fst _ _)))
    exact countPWithInput hV1 (bool_not.comp
      (anyWithInput hV2 (bool_and' (decide_eq' hlab_u hi) hreach)))
  have hmap : ComputableInPolyTime
      (fun p : Graph × List Bool => (List.range k).map fun i =>
        p.1.distinctVertices.countP fun v =>
          !(p.1.distinctVertices.any fun u =>
            decide (allocLabelOf k p.1.distinctVertices p.2 u = i) && reachBool p.1 u v))
      (encPair encGraph encBits) (encList encNat) :=
    mapWithInput (const (List.range k)) (unary_to_binary.comp hterm)
  exact binary_sum.comp hmap

private theorem computableInPolyTime_verifier_comb {α : Type} {enc : α ↪ List Bool}
    {p : α → Bool} {d c : α → ℕ}
    (hp : ComputableInPolyTime p enc encBool)
    (hd : ComputableInPolyTime d enc encNat)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun x => p x && !(decide (d x < c x))) enc encBool :=
  bool_and' hp (bool_not.comp' (binary_lt' hd hc))

private theorem computableInPolyTime_ver_g :
    ComputableInPolyTime (fun x : (Graph × ℕ) × List Bool => x.1.1)
      (encPair (encPair encGraph encNat) encBits) encGraph :=
  (fst (encPair encGraph encNat) encBits).fst'

private theorem computableInPolyTime_ver_d :
    ComputableInPolyTime (fun x : (Graph × ℕ) × List Bool => x.1.2)
      (encPair (encPair encGraph encNat) encBits) encNat :=
  (fst (encPair encGraph encNat) encBits).snd'

private theorem computableInPolyTime_comp_prod {α β₁ β₂ γ : Type}
    {encA : α ↪ List Bool} {encB₁ : β₁ ↪ List Bool} {encB₂ : β₂ ↪ List Bool}
    {encC : γ ↪ List Bool} {f : β₁ → β₂ → γ} {g₁ : α → β₁} {g₂ : α → β₂}
    (hf : ComputableInPolyTime (fun p : β₁ × β₂ => f p.1 p.2) (encPair encB₁ encB₂) encC)
    (hg₁ : ComputableInPolyTime g₁ encA encB₁)
    (hg₂ : ComputableInPolyTime g₂ encA encB₂) :
    ComputableInPolyTime (fun x => f (g₁ x) (g₂ x)) encA encC :=
  hf.comp' (hg₁.prod hg₂)

private theorem computableInPolyTime_ver_c (k : ℕ) :
    ComputableInPolyTime (fun x : (Graph × ℕ) × List Bool => certTotalDiss k x.1.1 x.2)
      (encPair (encPair encGraph encNat) encBits) encNat :=
  computableInPolyTime_comp_prod (computableInPolyTime_certTotalDiss k)
    computableInPolyTime_ver_g (snd (encPair encGraph encNat) encBits)

private theorem computableInPolyTime_ver_dag :
    ComputableInPolyTime (fun x : (Graph × ℕ) × List Bool => isDAGBool x.1.1)
      (encPair (encPair encGraph encNat) encBits) encBool :=
  computableInPolyTime_isDAGBool.comp' computableInPolyTime_ver_g

private theorem computableInPolyTime_ver_bip :
    ComputableInPolyTime
      (fun x : (Graph × ℕ) × List Bool => isOneWayBipartiteInDegTwoBool x.1.1)
      (encPair (encPair encGraph encNat) encBits) encBool :=
  computableInPolyTime_isOneWayBipartiteInDegTwoBool.comp' computableInPolyTime_ver_g

private theorem computableInPolyTime_minSumFixedKVerifier (k : ℕ) :
    ComputableInPolyTime (minSumFixedKVerifier k)
      (encPair (encPair encGraph encNat) encBits) encBool :=
  computableInPolyTime_verifier_comb computableInPolyTime_ver_dag
    computableInPolyTime_ver_d (computableInPolyTime_ver_c k)

private theorem computableInPolyTime_minSumBipartiteVerifier (k : ℕ) :
    ComputableInPolyTime (minSumBipartiteVerifier k)
      (encPair (encPair encGraph encNat) encBits) encBool :=
  computableInPolyTime_verifier_comb computableInPolyTime_ver_bip
    computableInPolyTime_ver_d (computableInPolyTime_ver_c k)

/-- Fixed-`k` `CG Min-Sum Dissatisfaction` belongs to `NP`. -/
theorem minSumFixedK_mem_NP (k : ℕ) : MinSumFixedK k ∈ NP (encPair encGraph encNat) :=
  ⟨_, minSumFixedKVerifier k, computableInPolyTime_minSumFixedKVerifier k,
    isVerifier_minSumFixedK k⟩

/-- Restricted fixed-`k` `CG Min-Sum Dissatisfaction` (one-way directed bipartite graphs with
maximum in-degree at most `2`) belongs to `NP`. -/
theorem minSumBipartiteInDegTwo_mem_NP (k : ℕ) :
    MinSumBipartiteInDegTwo k ∈ NP (encPair encGraph encNat) :=
  ⟨_, minSumBipartiteVerifier k, computableInPolyTime_minSumBipartiteVerifier k,
    isVerifier_minSumBipartite k⟩

/-! ### Reduction from `KColoring k` to `MinSumBipartiteInDegTwo k` (Theorem `th:3agents`) -/

/-- Canonical list of unordered edges `(u, v)` (`u < v`) of `H.induced`. -/
@[expose] def simpleEdgePairs (H : Graph) : List (ℕ × ℕ) :=
  H.distinctVertices.flatMap fun u =>
    (H.distinctVertices.filter fun v => decide (u < v) && H.adjBool u v).map fun v => (u, v)

/-- Subdivide every edge `{u, v}` of `H` with a new vertex `w_e` (`Nat.pair 1 (Nat.pair u v)`),
retaining original vertices as `Nat.pair 0 v`, and orient arcs `(v_u, w_e)` and `(v_v, w_e)`. -/
@[expose] def subdivideGraph (H : Graph) : Graph where
  vertices :=
    H.distinctVertices.map (Nat.pair 0) ++
    (simpleEdgePairs H).map fun e => Nat.pair 1 (Nat.pair e.1 e.2)
  edges :=
    (simpleEdgePairs H).flatMap fun e =>
      [(Nat.pair 0 e.1, Nat.pair 1 (Nat.pair e.1 e.2)),
       (Nat.pair 0 e.2, Nat.pair 1 (Nat.pair e.1 e.2))]

/-- Reduction map from `KColoring k` to `CG Min-Sum Dissatisfaction` (Theorem `th:3agents`):
maps `H` to `(subdivideGraph H, |X| * (k - 1) + |Y| * (k - 3))`. -/
@[expose] def subdivideToMinSum (k : ℕ) (H : Graph) : Graph × ℕ :=
  (subdivideGraph H,
    H.distinctVertices.length * (k - 1) + (simpleEdgePairs H).length * (k - 3))

theorem mem_simpleEdgePairs_iff (H : Graph) (e : ℕ × ℕ) :
    e ∈ simpleEdgePairs H ↔
      e.1 ∈ H.vertices ∧ e.2 ∈ H.vertices ∧ e.1 < e.2 ∧ H.toSimpleGraph.Adj e.1 e.2 := by
  simp only [simpleEdgePairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Graph.mem_distinctVertices, Graph.adjBool_eq_true_iff]
  exact ⟨fun ⟨_, hu, _, ⟨hv, hlt, hadj⟩, h⟩ => h ▸ ⟨hu, hv, hlt, hadj⟩,
    fun ⟨hu, hv, hlt, hadj⟩ => ⟨e.1, hu, e.2, ⟨hv, hlt, hadj⟩, rfl⟩⟩

theorem nodup_simpleEdgePairs (H : Graph) : (simpleEdgePairs H).Nodup := by
  rw [simpleEdgePairs, List.nodup_flatMap]
  refine ⟨fun u _ => ((Graph.nodup_distinctVertices H).filter _).map
    fun a b hab => (Prod.mk.inj hab).2, ?_⟩
  refine (Graph.nodup_distinctVertices H).imp_of_mem ?_
  intro u₁ u₂ _ _ hne
  dsimp only [Function.onFun]
  rw [List.disjoint_iff_ne]
  intro e₁ he₁ e₂ he₂ hEq
  simp only [List.mem_map] at he₁ he₂
  obtain ⟨v₁, -, rfl⟩ := he₁
  obtain ⟨v₂, -, rfl⟩ := he₂
  exact hne (Prod.mk.inj hEq).1

private theorem nat_pair_zero_ne_one (a b : ℕ) : Nat.pair 0 a ≠ Nat.pair 1 b := by
  intro h
  have hpair := Nat.pair_eq_pair.mp h
  omega

private theorem mem_subdivideGraph_vertices_iff (H : Graph) (v : ℕ) :
    v ∈ (subdivideGraph H).vertices ↔
      (∃ u ∈ H.vertices, v = Nat.pair 0 u) ∨
      (∃ e ∈ simpleEdgePairs H, v = Nat.pair 1 (Nat.pair e.1 e.2)) := by
  simp only [subdivideGraph, List.mem_append, List.mem_map, Graph.mem_distinctVertices]
  exact ⟨fun h => h.imp (fun ⟨u, hu, hv⟩ => ⟨u, hu, hv.symm⟩) (fun ⟨e, he, hv⟩ => ⟨e, he, hv.symm⟩),
    fun h => h.imp (fun ⟨u, hu, hv⟩ => ⟨u, hu, hv.symm⟩) (fun ⟨e, he, hv⟩ => ⟨e, he, hv.symm⟩)⟩

private theorem mem_subdivideGraph_edges_iff (H : Graph) (a b : ℕ) :
    (a, b) ∈ (subdivideGraph H).edges ↔
      ∃ e ∈ simpleEdgePairs H,
        (a = Nat.pair 0 e.1 ∨ a = Nat.pair 0 e.2) ∧ b = Nat.pair 1 (Nat.pair e.1 e.2) := by
  simp only [subdivideGraph, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq]
  constructor
  · rintro ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨e, he, Or.inl rfl, rfl⟩
    · exact ⟨e, he, Or.inr rfl, rfl⟩
  · rintro ⟨e, he, rfl | rfl, rfl⟩
    · exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩

private theorem subdivideGraph_isOneWayBipartite (H : Graph) :
    IsOneWayBipartite (graphToDigraph (subdivideGraph H))
      {v | ∃ u ∈ H.vertices, v.1 = Nat.pair 0 u}
      {v | ∃ e ∈ simpleEdgePairs H, v.1 = Nat.pair 1 (Nat.pair e.1 e.2)} := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨v, hv⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (mem_subdivideGraph_vertices_iff H v).mp hv
  · rw [Set.disjoint_left]
    rintro ⟨v, _⟩ ⟨u, -, hu⟩ ⟨e, -, he⟩
    exact nat_pair_zero_ne_one u (Nat.pair e.1 e.2) (hu.symm.trans he)
  · intro a b hab
    obtain ⟨e, he, ha, hb⟩ := (mem_subdivideGraph_edges_iff H a.1 b.1).mp hab
    rcases ha with ha | ha
    · exact ⟨⟨e.1, ((mem_simpleEdgePairs_iff H e).mp he).1, ha⟩, ⟨e, he, hb⟩⟩
    · exact ⟨⟨e.2, ((mem_simpleEdgePairs_iff H e).mp he).2.1, ha⟩, ⟨e, he, hb⟩⟩

private theorem subdivideGraph_inNeighbors_right (H : Graph)
    (v : {w // w ∈ (subdivideGraph H).vertices})
    {e : ℕ × ℕ} (he : e ∈ simpleEdgePairs H) (hv : v.1 = Nat.pair 1 (Nat.pair e.1 e.2)) :
    (inNeighbors (graphToDigraph (subdivideGraph H)) v).card = 2 := by
  classical
  obtain ⟨he1, he2, hlt, _⟩ := (mem_simpleEdgePairs_iff H e).mp he
  have h1V : Nat.pair 0 e.1 ∈ (subdivideGraph H).vertices :=
    (mem_subdivideGraph_vertices_iff H _).mpr (Or.inl ⟨e.1, he1, rfl⟩)
  have h2V : Nat.pair 0 e.2 ∈ (subdivideGraph H).vertices :=
    (mem_subdivideGraph_vertices_iff H _).mpr (Or.inl ⟨e.2, he2, rfl⟩)
  let u₁ : {w // w ∈ (subdivideGraph H).vertices} := ⟨Nat.pair 0 e.1, h1V⟩
  let u₂ : {w // w ∈ (subdivideGraph H).vertices} := ⟨Nat.pair 0 e.2, h2V⟩
  have hne : u₁ ≠ u₂ := by
    intro h
    have hval := congrArg Subtype.val h
    have := (Nat.pair_eq_pair.mp hval).2
    omega
  have heq_set : inNeighbors (graphToDigraph (subdivideGraph H)) v = {u₁, u₂} := by
    ext u
    rw [mem_inNeighbors, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
    change (u.1, v.1) ∈ (subdivideGraph H).edges ↔ u.1 = Nat.pair 0 e.1 ∨ u.1 = Nat.pair 0 e.2
    rw [mem_subdivideGraph_edges_iff, hv]
    constructor
    · rintro ⟨e', -, hu, he'⟩
      have hp := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp he').2
      rcases hu with hu | hu
      · exact Or.inl (hu.trans (by rw [hp.1]))
      · exact Or.inr (hu.trans (by rw [hp.2]))
    · intro hu
      exact ⟨e, he, hu, rfl⟩
  rw [heq_set, Finset.card_pair hne]

private theorem subdivideGraph_maxInDegree_le_two (H : Graph) :
    maxInDegree (graphToDigraph (subdivideGraph H)) ≤ 2 := by
  classical
  have hB := subdivideGraph_isOneWayBipartite H
  rw [maxInDegree_le_iff]
  intro v
  have hv : v ∈ {w : {x // x ∈ (subdivideGraph H).vertices} |
      ∃ u ∈ H.vertices, w.1 = Nat.pair 0 u} ∪
      {w : {x // x ∈ (subdivideGraph H).vertices} |
      ∃ e ∈ simpleEdgePairs H, w.1 = Nat.pair 1 (Nat.pair e.1 e.2)} :=
    (isOneWayBipartite_iff.mp hB).1 ▸ Set.mem_univ v
  rcases hv with hvX | ⟨e, he, hvY⟩
  · have hsrc : IsSource (graphToDigraph (subdivideGraph H)) v := by
      rw [isSource_iff]
      intro u huv
      exact Set.disjoint_left.mp (isOneWayBipartite_iff.mp hB).2.1 hvX
        ((isOneWayBipartite_iff.mp hB).2.2 u v huv).2
    rw [(inNeighbors_eq_empty_iff _).mpr hsrc]
    simp
  · rw [subdivideGraph_inNeighbors_right H v he hvY]

private theorem subdivideGraph_lowerBound (k : ℕ) (H : Graph) :
    lowerBound (graphToDigraph (subdivideGraph H)) (Fin k) =
      H.distinctVertices.length * (k - 1) + (simpleEdgePairs H).length * (k - 3) := by
  classical
  have hB := subdivideGraph_isOneWayBipartite H
  let X : Set {w // w ∈ (subdivideGraph H).vertices} :=
    {v | ∃ u ∈ H.vertices, v.1 = Nat.pair 0 u}
  let Y : Set {w // w ∈ (subdivideGraph H).vertices} :=
    {v | ∃ e ∈ simpleEdgePairs H, v.1 = Nat.pair 1 (Nat.pair e.1 e.2)}
  let FX : Finset {w // w ∈ (subdivideGraph H).vertices} := Finset.univ.filter (· ∈ X)
  let FY : Finset {w // w ∈ (subdivideGraph H).vertices} := Finset.univ.filter (· ∈ Y)
  have hdisj : Disjoint FX FY := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    exact Set.disjoint_left.mp (isOneWayBipartite_iff.mp hB).2.1
      (Finset.mem_filter.mp hvX).2 (Finset.mem_filter.mp hvY).2
  have hunion : FX ∪ FY = Finset.univ := by
    ext v
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, iff_true]
    have hv : v ∈ X ∪ Y := (isOneWayBipartite_iff.mp hB).1 ▸ Set.mem_univ v
    exact hv
  rw [lowerBound_eq_sum, ← hunion, Finset.sum_union hdisj]
  have hsumX : ∑ v ∈ FX,
      (Fintype.card (Fin k) - (predClosed (graphToDigraph (subdivideGraph H)) v).card) =
      FX.card * (k - 1) := by
    have hconst : ∀ v ∈ FX,
        Fintype.card (Fin k) - (predClosed (graphToDigraph (subdivideGraph H)) v).card =
          k - 1 := by
      intro v hv
      rw [hB.predClosed_of_mem_left (Finset.mem_filter.mp hv).2, Finset.card_singleton,
        Fintype.card_fin]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hsumY : ∑ v ∈ FY,
      (Fintype.card (Fin k) - (predClosed (graphToDigraph (subdivideGraph H)) v).card) =
      FY.card * (k - 3) := by
    have hconst : ∀ v ∈ FY,
        Fintype.card (Fin k) - (predClosed (graphToDigraph (subdivideGraph H)) v).card =
          k - 3 := by
      intro v hv
      obtain ⟨e, he, hve⟩ := (Finset.mem_filter.mp hv).2
      rw [hB.predClosed_of_mem_right]
      have hv_not : v ∉ inNeighbors (graphToDigraph (subdivideGraph H)) v := fun hm =>
        hB.isDAG.irrefl v ((mem_inNeighbors _).mp hm)
      rw [Finset.card_insert_of_notMem hv_not, subdivideGraph_inNeighbors_right H v he hve,
        Fintype.card_fin]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hcardX : FX.card = H.distinctVertices.length := by
    rw [← List.toFinset_card_of_nodup (Graph.nodup_distinctVertices H)]
    refine Finset.card_bij (fun (v : {w // w ∈ (subdivideGraph H).vertices}) (hv : v ∈ FX) =>
      (Finset.mem_filter.mp hv).2.choose) ?_ ?_ ?_
    · intro v hv
      exact List.mem_toFinset.mpr
        (Graph.mem_distinctVertices.mpr (Finset.mem_filter.mp hv).2.choose_spec.1)
    · intro v₁ hv₁ v₂ hv₂ hEq
      have h1 := (Finset.mem_filter.mp hv₁).2.choose_spec.2
      have h2 := (Finset.mem_filter.mp hv₂).2.choose_spec.2
      exact Subtype.ext (h1.trans (by rw [hEq, ← h2]))
    · intro u hu
      have huV : u ∈ H.vertices := Graph.mem_distinctVertices.mp (List.mem_toFinset.mp hu)
      have hmemV : Nat.pair 0 u ∈ (subdivideGraph H).vertices :=
        (mem_subdivideGraph_vertices_iff H _).mpr (Or.inl ⟨u, huV, rfl⟩)
      have hmemFX : (⟨Nat.pair 0 u, hmemV⟩ : {w // w ∈ (subdivideGraph H).vertices}) ∈ FX :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, huV, rfl⟩⟩
      refine ⟨⟨Nat.pair 0 u, hmemV⟩, hmemFX, ?_⟩
      have hspec := (Finset.mem_filter.mp hmemFX).2.choose_spec.2
      exact (Nat.pair_eq_pair.mp hspec.symm).2
  have hcardY : FY.card = (simpleEdgePairs H).length := by
    rw [← List.toFinset_card_of_nodup (nodup_simpleEdgePairs H)]
    refine Finset.card_bij (fun (v : {w // w ∈ (subdivideGraph H).vertices}) (hv : v ∈ FY) =>
      (Finset.mem_filter.mp hv).2.choose) ?_ ?_ ?_
    · intro v hv
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2.choose_spec.1
    · intro v₁ hv₁ v₂ hv₂ hEq
      have h1 := (Finset.mem_filter.mp hv₁).2.choose_spec.2
      have h2 := (Finset.mem_filter.mp hv₂).2.choose_spec.2
      exact Subtype.ext (h1.trans (by rw [hEq, ← h2]))
    · intro e he
      have he' : e ∈ simpleEdgePairs H := List.mem_toFinset.mp he
      have hmemV : Nat.pair 1 (Nat.pair e.1 e.2) ∈ (subdivideGraph H).vertices :=
        (mem_subdivideGraph_vertices_iff H _).mpr (Or.inr ⟨e, he', rfl⟩)
      have hmemFY : (⟨Nat.pair 1 (Nat.pair e.1 e.2), hmemV⟩ :
          {w // w ∈ (subdivideGraph H).vertices}) ∈ FY :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, he', rfl⟩⟩
      refine ⟨⟨Nat.pair 1 (Nat.pair e.1 e.2), hmemV⟩, hmemFY, ?_⟩
      have hspec := (Finset.mem_filter.mp hmemFY).2.choose_spec.2
      have hp := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp hspec.symm).2
      exact Prod.ext hp.1 hp.2
  rw [hsumX, hsumY, hcardX, hcardY]

private theorem subdivideToMinSum_mem_iff {k : ℕ} (hk : 3 ≤ k) (H : Graph) :
    subdivideToMinSum k H ∈ MinSumBipartiteInDegTwo k ↔ H ∈ KColoring k := by
  classical
  have hB := subdivideGraph_isOneWayBipartite H
  have hdeg := subdivideGraph_maxInDegree_le_two H
  have hlb := subdivideGraph_lowerBound k H
  simp only [MinSumBipartiteInDegTwo, subdivideToMinSum, Set.mem_ofPred_eq]
  have hgood_iff : (∃ π : Allocation {v // v ∈ (subdivideGraph H).vertices} (Fin k),
      totalDissatisfaction (graphToDigraph (subdivideGraph H)) π ≤
        H.distinctVertices.length * (k - 1) + (simpleEdgePairs H).length * (k - 3)) ↔
      (∃ π : Allocation {v // v ∈ (subdivideGraph H).vertices} (Fin k),
        IsGood (graphToDigraph (subdivideGraph H)) π) := by
    rw [← hlb]
    constructor
    · rintro ⟨π, hle⟩
      have hge := lowerBound_le_totalDissatisfaction (graphToDigraph (subdivideGraph H)) π
      exact ⟨π, (totalDissatisfaction_eq_lowerBound_iff_isGood _ π).mp (le_antisymm hle hge)⟩
    · rintro ⟨π, hgood⟩
      exact ⟨π, le_of_eq ((totalDissatisfaction_eq_lowerBound_iff_isGood _ π).mpr hgood)⟩
  rw [and_iff_right hdeg, and_iff_right ⟨_, _, hB⟩, hgood_iff,
    exists_good_iff_xGraph_colorable hB (by omega)]
  let X : Set {v // v ∈ (subdivideGraph H).vertices} :=
    {v | ∃ u ∈ H.vertices, v.1 = Nat.pair 0 u}
  let Y : Set {v // v ∈ (subdivideGraph H).vertices} :=
    {v | ∃ e ∈ simpleEdgePairs H, v.1 = Nat.pair 1 (Nat.pair e.1 e.2)}
  have hiso : xGraph (graphToDigraph (subdivideGraph H)) X Y ≃g H.induced := by
    refine
      { toFun := fun a => ⟨a.2.choose, a.2.choose_spec.1⟩
        invFun := fun u =>
          ⟨⟨Nat.pair 0 u.1, (mem_subdivideGraph_vertices_iff H _).mpr (Or.inl ⟨u.1, u.2, rfl⟩)⟩,
            ⟨u.1, u.2, rfl⟩⟩
        left_inv := fun a => by
          apply Subtype.ext; apply Subtype.ext
          exact a.2.choose_spec.2.symm
        right_inv := fun u => by
          apply Subtype.ext
          have h :=
            (⟨u.1, u.2, rfl⟩ : ∃ x ∈ H.vertices, Nat.pair 0 u.1 = Nat.pair 0 x).choose_spec.2
          exact (Nat.pair_eq_pair.mp h.symm).2
        map_rel_iff' := fun {a b} => by
          change H.toSimpleGraph.Adj a.2.choose b.2.choose ↔
            (xGraph (graphToDigraph (subdivideGraph H)) X Y).Adj a b
          rw [xGraph_adj]
          have ha_eq : a.1.1 = Nat.pair 0 a.2.choose := a.2.choose_spec.2
          have hb_eq : b.1.1 = Nat.pair 0 b.2.choose := b.2.choose_spec.2
          constructor
          · intro hadj
            have hne_val : a.2.choose ≠ b.2.choose := H.toSimpleGraph.ne_of_adj hadj
            refine ⟨fun h => hne_val (Nat.pair_eq_pair.mp
              (ha_eq.symm.trans ((congrArg (fun z => z.1.1) h).trans hb_eq))).2, ?_⟩
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · have he : (a.2.choose, b.2.choose) ∈ simpleEdgePairs H :=
                (mem_simpleEdgePairs_iff H _).mpr
                  ⟨a.2.choose_spec.1, b.2.choose_spec.1, hlt, hadj⟩
              have hyV : Nat.pair 1 (Nat.pair a.2.choose b.2.choose) ∈
                  (subdivideGraph H).vertices :=
                (mem_subdivideGraph_vertices_iff H _).mpr (Or.inr ⟨_, he, rfl⟩)
              refine ⟨⟨_, hyV⟩, ⟨_, he, rfl⟩, ?_, ?_⟩
              · exact (mem_subdivideGraph_edges_iff H a.1.1 _).mpr ⟨_, he, Or.inl ha_eq, rfl⟩
              · exact (mem_subdivideGraph_edges_iff H b.1.1 _).mpr ⟨_, he, Or.inr hb_eq, rfl⟩
            · have he : (b.2.choose, a.2.choose) ∈ simpleEdgePairs H :=
                (mem_simpleEdgePairs_iff H _).mpr
                  ⟨b.2.choose_spec.1, a.2.choose_spec.1, hgt, hadj.symm⟩
              have hyV : Nat.pair 1 (Nat.pair b.2.choose a.2.choose) ∈
                  (subdivideGraph H).vertices :=
                (mem_subdivideGraph_vertices_iff H _).mpr (Or.inr ⟨_, he, rfl⟩)
              refine ⟨⟨_, hyV⟩, ⟨_, he, rfl⟩, ?_, ?_⟩
              · exact (mem_subdivideGraph_edges_iff H a.1.1 _).mpr ⟨_, he, Or.inr ha_eq, rfl⟩
              · exact (mem_subdivideGraph_edges_iff H b.1.1 _).mpr ⟨_, he, Or.inl hb_eq, rfl⟩
          · rintro ⟨hne, y, ⟨e, he, hy⟩, hay, hby⟩
            obtain ⟨e₁, -, ha1, he1⟩ := (mem_subdivideGraph_edges_iff H a.1.1 y.1).mp hay
            obtain ⟨e₂, -, hb2, he2⟩ := (mem_subdivideGraph_edges_iff H b.1.1 y.1).mp hby
            rw [hy] at he1 he2
            have hp1 := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp he1).2
            have hp2 := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp he2).2
            rw [ha_eq] at ha1
            rw [hb_eq] at hb2
            rcases ha1 with ha1 | ha1 <;> rcases hb2 with hb2 | hb2
            · have h1 := (Nat.pair_eq_pair.mp ha1).2
              have h2 := (Nat.pair_eq_pair.mp hb2).2
              have hEq : a.2.choose = b.2.choose := by rw [h1, ← hp1.1, hp2.1, ← h2]
              exact (hne (Subtype.ext (Subtype.ext (ha_eq.trans (by rw [hEq, ← hb_eq]))))).elim
            · have h1 := (Nat.pair_eq_pair.mp ha1).2
              have h2 := (Nat.pair_eq_pair.mp hb2).2
              rw [h1, h2, ← hp1.1, ← hp2.2]
              exact ((mem_simpleEdgePairs_iff H e).mp he).2.2.2
            · have h1 := (Nat.pair_eq_pair.mp ha1).2
              have h2 := (Nat.pair_eq_pair.mp hb2).2
              rw [h1, h2, ← hp1.2, ← hp2.1]
              exact ((mem_simpleEdgePairs_iff H e).mp he).2.2.2.symm
            · have h1 := (Nat.pair_eq_pair.mp ha1).2
              have h2 := (Nat.pair_eq_pair.mp hb2).2
              have hEq : a.2.choose = b.2.choose := by rw [h1, ← hp1.2, hp2.2, ← h2]
              exact (hne (Subtype.ext (Subtype.ext (ha_eq.trans (by rw [hEq, ← hb_eq]))))).elim }
  change _ ↔ H.induced.Colorable k
  exact ⟨fun ⟨C⟩ => ⟨(SimpleGraph.coloringCongr hiso (Equiv.refl _)) C⟩,
    fun ⟨C⟩ => ⟨(SimpleGraph.coloringCongr hiso.symm (Equiv.refl _)) C⟩⟩

private theorem computableInPolyTime_natPair :
    ComputableInPolyTime (fun p : ℕ × ℕ => Nat.pair p.1 p.2) (encPair encNat encNat) encNat := by
  have heq : (fun p : ℕ × ℕ => Nat.pair p.1 p.2) =
      fun p : ℕ × ℕ => if p.1 < p.2 then p.2 * p.2 + p.1 else p.1 * p.1 + p.1 + p.2 := by
    funext p; exact Nat.pair.eq_def p.1 p.2
  rw [heq]
  have hf := fst encNat encNat
  have hs := snd encNat encNat
  exact ite_decide (binary_lt' hf hs)
    (binary_add' (binary_mul.comp (hs.prod hs)) hf)
    (binary_add' (binary_add' (binary_mul.comp (hf.prod hf)) hf) hs)

theorem computableInPolyTime_simpleEdgePairs :
    ComputableInPolyTime simpleEdgePairs encGraph (encList (encPair encNat encNat)) := by
  unfold simpleEdgePairs
  have hV := Graph.computableInPolyTime_distinctVertices
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        p.1.distinctVertices.filter fun v => decide (p.2 < v) && p.1.adjBool p.2 v)
      (encPair encGraph encNat) (encList encNat) := by
    have hlt : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => decide (p.1.2 < p.2))
        (encPair (encPair encGraph encNat) encNat) encBool :=
      binary_lt' ((snd _ _).comp (fst _ _)) (snd _ _)
    have hadj : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.1.adjBool p.1.2 p.2)
        (encPair (encPair encGraph encNat) encNat) encBool :=
      Graph.computableInPolyTime_adjBool
    exact filterWithInput (hV.comp (fst _ _)) (bool_and' hlt hadj)
  have hmap : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (p.1.distinctVertices.filter fun v => decide (p.2 < v) && p.1.adjBool p.2 v).map
          fun v => (p.2, v))
      (encPair encGraph encNat) (encList (encPair encNat encNat)) :=
    mapWithInput hfilt (((snd _ _).comp (fst _ _)).prod (snd _ _))
  exact flatMapWithInput hV hmap

private theorem computableInPolyTime_subdivideToMinSum (k : ℕ) :
    ComputableInPolyTime (subdivideToMinSum k) encGraph (encPair encGraph encNat) := by
  unfold subdivideToMinSum subdivideGraph
  have hV := Graph.computableInPolyTime_distinctVertices
  have hE := computableInPolyTime_simpleEdgePairs
  have hnatPair := computableInPolyTime_natPair
  have hverts1 : ComputableInPolyTime (fun H : Graph => H.distinctVertices.map (Nat.pair 0))
      encGraph (encList encNat) :=
    mapWithInput hV (hnatPair.comp ((const 0).prod (snd _ _)))
  have hverts2 : ComputableInPolyTime
      (fun H : Graph => (simpleEdgePairs H).map fun e => Nat.pair 1 (Nat.pair e.1 e.2))
      encGraph (encList encNat) :=
    mapWithInput hE (hnatPair.comp ((const 1).prod (hnatPair.comp (snd _ _))))
  have hverts : ComputableInPolyTime (fun H : Graph => (subdivideGraph H).vertices)
      encGraph (encList encNat) :=
    listAppend' hverts1 hverts2
  have hedges : ComputableInPolyTime (fun H : Graph => (subdivideGraph H).edges)
      encGraph (encList (encPair encNat encNat)) := by
    have hp1 : ComputableInPolyTime
        (fun p : Graph × (ℕ × ℕ) => (Nat.pair 0 p.2.1, Nat.pair 1 (Nat.pair p.2.1 p.2.2)))
        (encPair encGraph (encPair encNat encNat)) (encPair encNat encNat) :=
      (hnatPair.comp ((const 0).prod ((fst _ _).comp (snd _ _)))).prod
        (hnatPair.comp ((const 1).prod (hnatPair.comp (snd _ _))))
    have hp2 : ComputableInPolyTime
        (fun p : Graph × (ℕ × ℕ) => (Nat.pair 0 p.2.2, Nat.pair 1 (Nat.pair p.2.1 p.2.2)))
        (encPair encGraph (encPair encNat encNat)) (encPair encNat encNat) :=
      (hnatPair.comp ((const 0).prod ((snd _ _).comp (snd _ _)))).prod
        (hnatPair.comp ((const 1).prod (hnatPair.comp (snd _ _))))
    exact flatMapWithInput hE (cons' hp1 (cons' hp2 (const [])))
  have hG : ComputableInPolyTime subdivideGraph encGraph encGraph :=
    encGraph_mk_polyTime hverts hedges
  have hd : ComputableInPolyTime
      (fun H : Graph =>
        H.distinctVertices.length * (k - 1) + (simpleEdgePairs H).length * (k - 3))
      encGraph encNat := by
    have hlenV : ComputableInPolyTime (fun H : Graph => H.distinctVertices.length)
        encGraph encNat :=
      unary_to_binary.comp ((length_list encNat).comp hV)
    have hlenE : ComputableInPolyTime (fun H : Graph => (simpleEdgePairs H).length)
        encGraph encNat :=
      unary_to_binary.comp ((length_list (encPair encNat encNat)).comp hE)
    exact binary_add'
      (binary_mul.comp (hlenV.prod (const (k - 1))))
      (binary_mul.comp (hlenE.prod (const (k - 3))))
  exact hG.prod hd

/-- Polynomial-time many-one reduction from `KColoring k` to `MinSumBipartiteInDegTwo k` for
every `k ≥ 3`. -/
theorem polyTimeReducible_kColoring_minSumBipartiteInDegTwo {k : ℕ} (hk : 3 ≤ k) :
    PolyTimeReducible encGraph (encPair encGraph encNat)
      (KColoring k) (MinSumBipartiteInDegTwo k) :=
  ⟨subdivideToMinSum k, computableInPolyTime_subdivideToMinSum k,
    fun H => (subdivideToMinSum_mem_iff hk H).symm⟩

/-- Polynomial-time many-one reduction from `KColoring k` to `MinSumFixedK k` for every `k ≥ 3`. -/
theorem polyTimeReducible_kColoring_minSumFixedK {k : ℕ} (hk : 3 ≤ k) :
    PolyTimeReducible encGraph (encPair encGraph encNat) (KColoring k) (MinSumFixedK k) := by
  refine ⟨subdivideToMinSum k, computableInPolyTime_subdivideToMinSum k, fun H => ?_⟩
  rw [← subdivideToMinSum_mem_iff hk H]
  simp only [MinSumBipartiteInDegTwo, MinSumFixedK, subdivideToMinSum, Set.mem_ofPred_eq]
  have hB := subdivideGraph_isOneWayBipartite H
  have hdeg := subdivideGraph_maxInDegree_le_two H
  constructor
  · rintro ⟨-, -, π, hle⟩; exact ⟨hB.isDAG, π, hle⟩
  · rintro ⟨-, π, hle⟩; exact ⟨⟨_, _, hB⟩, hdeg, π, hle⟩

/-- **Theorem `th:3agents` (restricted)**: for every `k ≥ 3`, `CG Min-Sum Dissatisfaction` is
`NP`-complete even when the preference graph is a one-way directed bipartite graph with maximum
in-degree at most `2`. -/
theorem minSumBipartiteInDegTwo_npComplete {k : ℕ} (hk : 3 ≤ k) :
    NPComplete (encPair encGraph encNat) (MinSumBipartiteInDegTwo k) :=
  ⟨minSumBipartiteInDegTwo_mem_NP k,
    (KColoring_npHard hk).trans (polyTimeReducible_kColoring_minSumBipartiteInDegTwo hk)⟩

/-- **Theorem `th:3agents` (general fixed-`k`)**: for every `k ≥ 3`, `CG Min-Sum Dissatisfaction`
is `NP`-complete. -/
theorem minSumFixedK_npComplete {k : ℕ} (hk : 3 ≤ k) :
    NPComplete (encPair encGraph encNat) (MinSumFixedK k) :=
  ⟨minSumFixedK_mem_NP k,
    (KColoring_npHard hk).trans (polyTimeReducible_kColoring_minSumFixedK hk)⟩

end Papers.arxiv_2402_00921
