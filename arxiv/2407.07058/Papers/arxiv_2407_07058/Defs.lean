module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gangli Liu, "An efficient implementation
   for solving the all pairs minimax path problem in an undirected dense graph",
   arXiv:2407.07058, https://arxiv.org/abs/2407.07058. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.WithBot
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.OrderDual

/-!
# Minimax Path Distance, Widest Path Distance, and Spanning Tree Optimality

Core definitions and basic properties for the formalization of Gangli Liu,
*An efficient implementation for solving the all pairs minimax path problem in an undirected dense
graph* (`arXiv:2407.07058`).

## Main definitions

* `Papers.arxiv_2407_07058.walkMaxWeight`: maximum edge weight along a graph walk (`WithBot W`).
* `Papers.arxiv_2407_07058.minimaxPathWeights`: the set `Φ` of maximum edge weights over all
  simple paths between `u` and `v` (Equation (1), `main.tex:72-75`).
* `Papers.arxiv_2407_07058.minimaxDist`: the minimax path distance `M(u, v | G) = min(Φ)`
  (Equation (2), `main.tex:77-80`).
* `Papers.arxiv_2407_07058.appdMatrix`: the all-pairs minimax path distance (APPD) matrix
  (`main.tex:84`).
* `Papers.arxiv_2407_07058.walkMinWeight`, `widestPathWeights`, `widestPathDist`,
  `widestAppdMatrix`: the dual widest-path capacity problem (`main.tex:92, 221-222`).
* `Papers.arxiv_2407_07058.IsMaxST`: maximum-weight spanning tree (`main.tex:222`).
* `Papers.arxiv_2407_07058.graphBottleneckWeight`, `IsMBST`: minimum bottleneck spanning tree
  (`main.tex:140`).

## Main results

* `Papers.arxiv_2407_07058.card_edgeFinset_le_max_undirected` and `card_edgeFinset_top`:
  an undirected graph on `n` vertices has at most `n(n - 1) / 2` edges (`main.tex:68`).
* `Papers.arxiv_2407_07058.minimaxDist_mem`, `minimaxDist_le_walkMaxWeight`,
  `minimaxDist_comm`, `minimaxDist_triangle`: existence of attaining paths, walk minimality,
  symmetry, and the ultrametric inequality for `minimaxDist`.
* `Papers.arxiv_2407_07058.widestPathDist_eq_minimaxDist_dual`,
  `Papers.arxiv_2407_07058.widestPathDist_eq_neg_minimaxDist`, and
  `Papers.arxiv_2407_07058.isMaxST_iff_isMST_neg`: exact duality between widest path /
  maximum spanning tree and minimax path / minimum spanning tree (`main.tex:92, 222`).
-/

public section

namespace Papers.arxiv_2407_07058

open SimpleGraph

/-! ### Undirected dense graph edge count (`main.tex:68`) -/

/-- An undirected simple graph on `n` vertices has at most `n * (n - 1) / 2` edges
(`main.tex:68`). -/
theorem card_edgeFinset_le_max_undirected {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) / 2 := by
  simpa [Nat.choose_two_right] using G.card_edgeFinset_le_card_choose_two

/-- The complete undirected graph on `n` vertices attains the maximum edge count
`n * (n - 1) / 2` (`main.tex:68`). -/
theorem card_edgeFinset_top {V : Type*} [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).edgeFinset.card = Fintype.card V * (Fintype.card V - 1) / 2 := by
  classical
  have h := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)
  simpa [Nat.choose_two_right] using h

/-! ### Maximum edge weight along a walk and minimax path distance (`main.tex:72-84`) -/

section WalkMaxWeight

variable {V W : Type*} [LinearOrder W]

/-- Maximum edge weight along a walk `p : G.Walk u v`, valued in `WithBot W` (`⊥` on the empty
walk `Walk.nil`, matching Equation (1) at `main.tex:72-75` without totalized-value defaults). -/
def walkMaxWeight {G : SimpleGraph V} (w : Sym2 V → W) :
    ∀ {u v : V}, G.Walk u v → WithBot W
  | _, _, .nil => ⊥
  | u, _, .cons (v := v) _ q => max (w s(u, v) : WithBot W) (walkMaxWeight w q)

@[simp]
theorem walkMaxWeight_nil {G : SimpleGraph V} (w : Sym2 V → W) (u : V) :
    walkMaxWeight w (.nil : G.Walk u u) = ⊥ := by
  rfl

@[simp]
theorem walkMaxWeight_cons {G : SimpleGraph V} (w : Sym2 V → W) {u v x : V}
    (h : G.Adj u v) (q : G.Walk v x) :
    walkMaxWeight w (.cons h q) = max (w s(u, v) : WithBot W) (walkMaxWeight w q) := by
  rfl

/-- `walkMaxWeight w p ≤ c` iff every edge on `p` has weight at most `c`. -/
theorem walkMaxWeight_le_iff {G : SimpleGraph V} {w : Sym2 V → W} {u v : V}
    {p : G.Walk u v} {c : WithBot W} :
    walkMaxWeight w p ≤ c ↔ ∀ e ∈ p.edges, (w e : WithBot W) ≤ c := by
  induction p with
  | nil => simp
  | cons h q ih =>
    simp only [walkMaxWeight_cons, Walk.edges_cons, List.mem_cons, max_le_iff, forall_eq_or_imp,
      ih]

/-- Every edge appearing in `p.edges` has weight at most `walkMaxWeight w p`. -/
theorem le_walkMaxWeight_of_mem_edges {G : SimpleGraph V} {w : Sym2 V → W} {u v : V}
    {p : G.Walk u v} {e : Sym2 V} (he : e ∈ p.edges) :
    (w e : WithBot W) ≤ walkMaxWeight w p :=
  walkMaxWeight_le_iff.mp le_rfl e he

/-- Any non-empty walk attains its maximum edge weight on some edge in `p.edges`. -/
theorem exists_mem_edges_walkMaxWeight_eq {G : SimpleGraph V} (w : Sym2 V → W) {u v : V}
    {p : G.Walk u v} (hne : ¬ p.Nil) :
    ∃ e ∈ p.edges, walkMaxWeight w p = (w e : WithBot W) := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hne
  | @cons a b c h q ih =>
    cases q with
    | nil =>
      refine ⟨s(a, b), by simp, ?_⟩
      simp
    | cons h' q' =>
      obtain ⟨e, he, hwe⟩ := ih (by simp)
      rw [walkMaxWeight_cons, hwe]
      rcases max_choice (w s(a, b) : WithBot W) (w e : WithBot W) with hmax | hmax
      · exact ⟨s(a, b), by simp, hmax⟩
      · exact ⟨e, List.mem_cons_of_mem _ he, hmax⟩

/-- A walk has maximum weight `⊥` iff it is the empty walk. -/
theorem walkMaxWeight_eq_bot_iff_nil {G : SimpleGraph V} {w : Sym2 V → W} {u v : V}
    {p : G.Walk u v} :
    walkMaxWeight w p = ⊥ ↔ p.Nil := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨e, _, heq⟩ := exists_mem_edges_walkMaxWeight_eq w hne
    rw [h] at heq
    exact WithBot.bot_ne_coe heq
  · intro h
    cases p with
    | nil => rfl
    | cons _ _ => cases h

/-- Every walk between distinct vertices has non-`⊥` maximum edge weight. -/
theorem walkMaxWeight_ne_bot_of_ne {G : SimpleGraph V} (w : Sym2 V → W) {u v : V}
    (huv : u ≠ v) (p : G.Walk u v) :
    walkMaxWeight w p ≠ ⊥ := by
  intro hbot
  have hnil := (walkMaxWeight_eq_bot_iff_nil (w := w)).mp hbot
  cases p with
  | nil => exact huv rfl
  | cons _ _ => cases hnil

/-- Maximum edge weight of a concatenated walk is the maximum of the two parts. -/
theorem walkMaxWeight_append {G : SimpleGraph V} (w : Sym2 V → W) {u v x : V}
    (p : G.Walk u v) (q : G.Walk v x) :
    walkMaxWeight w (p.append q) = max (walkMaxWeight w p) (walkMaxWeight w q) := by
  induction p with
  | nil => simp
  | cons h r ih =>
    simp only [Walk.cons_append, walkMaxWeight_cons, ih, max_assoc]

/-- Reversing a walk preserves its maximum edge weight. -/
theorem walkMaxWeight_reverse {G : SimpleGraph V} (w : Sym2 V → W) {u v : V}
    (p : G.Walk u v) :
    walkMaxWeight w p.reverse = walkMaxWeight w p := by
  induction p with
  | nil => rfl
  | @cons a b c h q ih =>
    rw [Walk.reverse_cons, walkMaxWeight_append, ih, walkMaxWeight_cons, walkMaxWeight_cons,
      walkMaxWeight_nil, Sym2.eq_swap, max_eq_left bot_le, max_comm]

/-- Lifting a walk along a subgraph inclusion preserves `walkMaxWeight`. -/
theorem walkMaxWeight_mapLe {H G : SimpleGraph V} (hle : H ≤ G) (w : Sym2 V → W)
    {u v : V} (p : H.Walk u v) :
    walkMaxWeight w (p.mapLe hle) = walkMaxWeight w p := by
  induction p with
  | nil => rfl
  | cons h q ih => simp only [Walk.mapLe, Walk.map_cons, walkMaxWeight_cons, ih]; rfl

/-- If every edge of `p` also occurs in `q`, then `walkMaxWeight w p ≤ walkMaxWeight w q`. -/
theorem walkMaxWeight_le_of_edges_subset {G H : SimpleGraph V} (w : Sym2 V → W)
    {u v u' v' : V} {p : G.Walk u v} {q : H.Walk u' v'}
    (hsub : ∀ e ∈ p.edges, e ∈ q.edges) :
    walkMaxWeight w p ≤ walkMaxWeight w q :=
  walkMaxWeight_le_iff.mpr fun e he => le_walkMaxWeight_of_mem_edges (hsub e he)

/-- Transferring a walk to another graph on the same vertex set preserves `walkMaxWeight`. -/
theorem walkMaxWeight_transfer {H G : SimpleGraph V} (w : Sym2 V → W) {u v : V}
    (p : G.Walk u v) (hp : ∀ e ∈ p.edges, e ∈ H.edgeSet) :
    walkMaxWeight w (p.transfer H hp) = walkMaxWeight w p := by
  apply le_antisymm
  · exact walkMaxWeight_le_of_edges_subset w (by simp [Walk.edges_transfer])
  · exact walkMaxWeight_le_of_edges_subset w (by simp [Walk.edges_transfer])

/-- Shortcutting a walk to a simple path via `Walk.toPath` cannot increase its maximum edge
weight. -/
theorem walkMaxWeight_toPath_le [DecidableEq V] {G : SimpleGraph V} (w : Sym2 V → W) {u v : V}
    (p : G.Walk u v) :
    walkMaxWeight w p.toPath.1 ≤ walkMaxWeight w p :=
  walkMaxWeight_le_of_edges_subset w fun _ he => Walk.edges_toPath_subset_edges p he

/-- The set `Φ = { max_weight(p) | p ∈ Θ(u, v, G) }` of maximum edge weights over all simple
paths from `u` to `v` in `G` (Equation (1), , `main.tex:72-75`). -/
def minimaxPathWeights (G : SimpleGraph V) (w : Sym2 V → W) (u v : V) : Set (WithBot W) :=
  { c | ∃ p : G.Path u v, walkMaxWeight w p.1 = c }

/-- On a finite graph, the set `minimaxPathWeights G w u v` is finite. -/
theorem finite_minimaxPathWeights [Finite V] (G : SimpleGraph V) (w : Sym2 V → W) (u v : V) :
    (minimaxPathWeights G w u v).Finite := by
  have := Fintype.ofFinite V
  classical
  let bound : Finset (WithBot W) :=
    insert (⊥ : WithBot W) (G.edgeFinset.image fun e => (w e : WithBot W))
  have hsub : minimaxPathWeights G w u v ⊆ (bound : Set (WithBot W)) := by
    rintro c ⟨p, rfl⟩
    by_cases hnil : p.1.Nil
    · rw [walkMaxWeight_eq_bot_iff_nil.mpr hnil]
      simp [bound]
    · obtain ⟨e, he, heq⟩ := exists_mem_edges_walkMaxWeight_eq w hnil
      rw [heq]
      simp only [bound, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe, mem_edgeFinset]
      exact .inr ⟨e, p.1.edges_subset_edgeSet he, rfl⟩
  exact bound.finite_toSet.subset hsub

/-- Finite set of all maximum edge weights realized by simple `u`–`v` paths in `G`. -/
noncomputable def minimaxPathWeightFinset [Finite V] (G : SimpleGraph V) (w : Sym2 V → W)
    (u v : V) : Finset (WithBot W) :=
  (finite_minimaxPathWeights G w u v).toFinset

/-- Membership in `minimaxPathWeightFinset` is equivalent to membership in
`minimaxPathWeights`. -/
theorem mem_minimaxPathWeightFinset [Finite V] {G : SimpleGraph V} {w : Sym2 V → W}
    {u v : V} {c : WithBot W} :
    c ∈ minimaxPathWeightFinset G w u v ↔ c ∈ minimaxPathWeights G w u v :=
  Set.Finite.mem_toFinset _

/-- Whenever `u` and `v` are connected in `G`, `minimaxPathWeightFinset G w u v` is nonempty. -/
theorem minimaxPathWeightFinset_nonempty [Finite V] {G : SimpleGraph V} {w : Sym2 V → W}
    {u v : V} (hreach : G.Reachable u v) :
    (minimaxPathWeightFinset G w u v).Nonempty := by
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  exact ⟨walkMaxWeight w p, mem_minimaxPathWeightFinset.mpr ⟨⟨p, hp⟩, rfl⟩⟩

/-- Minimax path distance `M(u, v | G) = min(Φ)` between `u` and `v` in a finite connected
undirected weighted graph `(G, w)` (Equation (2), , `main.tex:77-80`). -/
noncomputable def minimaxDist [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (w : Sym2 V → W) (u v : V) : WithBot W :=
  (minimaxPathWeightFinset G w u v).inf' (minimaxPathWeightFinset_nonempty (hG u v)) id

/-- The all-pairs minimax path distance (APPD) matrix of a finite connected weighted graph
(`main.tex:84`). -/
noncomputable def appdMatrix [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (w : Sym2 V → W) : Matrix V V (WithBot W) :=
  Matrix.of fun u v => minimaxDist G hG w u v

@[simp]
theorem appdMatrix_apply [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (w : Sym2 V → W) (u v : V) :
    appdMatrix G hG w u v = minimaxDist G hG w u v := by
  rfl

/-- There exists a simple `u`–`v` path in `G` attaining `minimaxDist G hG w u v`. -/
theorem minimaxDist_mem [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (w : Sym2 V → W) (u v : V) :
    minimaxDist G hG w u v ∈ minimaxPathWeights G w u v := by
  unfold minimaxDist
  obtain ⟨c, hc, hce⟩ :=
    Finset.exists_mem_eq_inf' (minimaxPathWeightFinset_nonempty (w := w) (hG u v)) id
  rw [hce]
  exact mem_minimaxPathWeightFinset.mp hc

/-- Explicitly unpacks an attaining simple `u`–`v` path realizing `minimaxDist G hG w u v`. -/
theorem minimaxDist_exists_path [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (w : Sym2 V → W) (u v : V) :
    ∃ p : G.Path u v, walkMaxWeight w p.1 = minimaxDist G hG w u v :=
  minimaxDist_mem G hG w u v

/-- `minimaxDist G hG w u v` is a lower bound on `walkMaxWeight w p` for every walk `p` from
`u` to `v` in `G`. -/
theorem minimaxDist_le_walkMaxWeight [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (w : Sym2 V → W) {u v : V} (p : G.Walk u v) :
    minimaxDist G hG w u v ≤ walkMaxWeight w p := by
  classical
  have hle : minimaxDist G hG w u v ≤ walkMaxWeight w p.toPath.1 := by
    unfold minimaxDist
    exact Finset.inf'_le id (mem_minimaxPathWeightFinset.mpr ⟨p.toPath, rfl⟩)
  exact hle.trans (walkMaxWeight_toPath_le w p)

/-- Characterization of `minimaxDist G hG w u v`: it is the unique value attained by some
`u`–`v` walk that lower-bounds every `u`–`v` walk. -/
theorem minimaxDist_eq_of_walk_of_le [Finite V] {G : SimpleGraph V} {hG : G.Connected}
    {w : Sym2 V → W} {u v : V} {c : WithBot W}
    (hattain : ∃ p : G.Walk u v, walkMaxWeight w p = c)
    (hle : ∀ q : G.Walk u v, c ≤ walkMaxWeight w q) :
    minimaxDist G hG w u v = c := by
  apply le_antisymm
  · obtain ⟨p, rfl⟩ := hattain
    exact minimaxDist_le_walkMaxWeight G hG w p
  · obtain ⟨p, hp⟩ := minimaxDist_mem G hG w u v
    rw [← hp]
    exact hle p.1

/-- The minimax path distance from a vertex to itself is `⊥` (attained by the empty walk). -/
@[simp]
theorem minimaxDist_self [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (w : Sym2 V → W) (u : V) :
    minimaxDist G hG w u u = ⊥ :=
  le_bot_iff.mp (minimaxDist_le_walkMaxWeight G hG w Walk.nil)

/-- Between distinct vertices, `minimaxDist G hG w u v` is a finite weight in `W` (not `⊥`). -/
theorem minimaxDist_ne_bot_of_ne [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (w : Sym2 V → W) {u v : V} (huv : u ≠ v) :
    minimaxDist G hG w u v ≠ ⊥ := by
  obtain ⟨p, hp⟩ := minimaxDist_mem G hG w u v
  rw [← hp]
  exact walkMaxWeight_ne_bot_of_ne w huv p.1

/-- Minimax path distance is symmetric in an undirected graph. -/
theorem minimaxDist_comm [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (w : Sym2 V → W) (u v : V) :
    minimaxDist G hG w u v = minimaxDist G hG w v u := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := minimaxDist_mem G hG w v u
    rw [← hp, ← walkMaxWeight_reverse]
    exact minimaxDist_le_walkMaxWeight G hG w p.1.reverse
  · obtain ⟨p, hp⟩ := minimaxDist_mem G hG w u v
    rw [← hp, ← walkMaxWeight_reverse]
    exact minimaxDist_le_walkMaxWeight G hG w p.1.reverse

/-- Ultrametric triangle inequality for minimax path distance. -/
theorem minimaxDist_triangle [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (w : Sym2 V → W) (u x v : V) :
    minimaxDist G hG w u v ≤ max (minimaxDist G hG w u x) (minimaxDist G hG w x v) := by
  obtain ⟨p₁, hp₁⟩ := minimaxDist_mem G hG w u x
  obtain ⟨p₂, hp₂⟩ := minimaxDist_mem G hG w x v
  rw [← hp₁, ← hp₂, ← walkMaxWeight_append]
  exact minimaxDist_le_walkMaxWeight G hG w (p₁.1.append p₂.1)

/-- Adjacent vertices have minimax path distance at most the weight of the connecting edge. -/
theorem minimaxDist_le_edge [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (w : Sym2 V → W) {u v : V} (h : G.Adj u v) :
    minimaxDist G hG w u v ≤ (w s(u, v) : WithBot W) := by
  have hle := minimaxDist_le_walkMaxWeight G hG w (Walk.cons h Walk.nil)
  simpa using hle

end WalkMaxWeight

/-! ### Order-reversing conversion between `WithBot Wᵒᵈ` and `WithTop W` -/

section DualConversion

variable {W : Type*}

/-- Reversing the order converts `WithBot Wᵒᵈ` canonically into `WithTop W` (order-reversing
bijection). -/
def withBotDualToWithTop : WithBot Wᵒᵈ → WithTop W
  | ⊥ => ⊤
  | (a : Wᵒᵈ) => (OrderDual.ofDual a : W)

/-- Inverse conversion from `WithTop W` to `WithBot Wᵒᵈ`. -/
def withTopToWithBotDual : WithTop W → WithBot Wᵒᵈ
  | ⊤ => ⊥
  | (a : W) => ((OrderDual.toDual a : Wᵒᵈ) : WithBot Wᵒᵈ)

@[simp]
theorem withBotDualToWithTop_bot : withBotDualToWithTop (⊥ : WithBot Wᵒᵈ) = (⊤ : WithTop W) := by
  rfl

@[simp]
theorem withBotDualToWithTop_coe (a : W) :
    withBotDualToWithTop ((OrderDual.toDual a : Wᵒᵈ) : WithBot Wᵒᵈ) = (a : WithTop W) := by
  rfl

@[simp]
theorem withTopToWithBotDual_withBotDualToWithTop (x : WithBot Wᵒᵈ) :
    withTopToWithBotDual (withBotDualToWithTop x) = x := by
  cases x <;> rfl

@[simp]
theorem withBotDualToWithTop_withTopToWithBotDual (x : WithTop W) :
    withBotDualToWithTop (withTopToWithBotDual x) = x := by
  cases x <;> rfl

/-- `withBotDualToWithTop` reverses order:
`withBotDualToWithTop x ≤ withBotDualToWithTop y ↔ y ≤ x`. -/
theorem withBotDualToWithTop_le_iff [LinearOrder W] {x y : WithBot Wᵒᵈ} :
    withBotDualToWithTop x ≤ withBotDualToWithTop y ↔ y ≤ x := by
  cases x <;> cases y <;> simp [withBotDualToWithTop]

end DualConversion

/-! ### Widest path distance and duality with minimax path distance (`main.tex:92, 221-222`) -/

section WidestPath

variable {V W : Type*} [LinearOrder W]

/-- Minimum edge weight (capacity / width) along a walk `p : G.Walk u v`, valued in `WithTop W`
(`⊤` on the empty walk `Walk.nil`, `main.tex:92`). -/
def walkMinWeight {G : SimpleGraph V} (w : Sym2 V → W) :
    ∀ {u v : V}, G.Walk u v → WithTop W
  | _, _, .nil => ⊤
  | u, _, .cons (v := v) _ q => min (w s(u, v) : WithTop W) (walkMinWeight w q)

@[simp]
theorem walkMinWeight_nil {G : SimpleGraph V} (w : Sym2 V → W) (u : V) :
    walkMinWeight w (.nil : G.Walk u u) = ⊤ := by
  rfl

@[simp]
theorem walkMinWeight_cons {G : SimpleGraph V} (w : Sym2 V → W) {u v x : V}
    (h : G.Adj u v) (q : G.Walk v x) :
    walkMinWeight w (.cons h q) = min (w s(u, v) : WithTop W) (walkMinWeight w q) := by
  rfl

/-- `c ≤ walkMinWeight w p` iff every edge on `p` has weight at least `c`. -/
theorem le_walkMinWeight_iff {G : SimpleGraph V} {w : Sym2 V → W} {u v : V}
    {p : G.Walk u v} {c : WithTop W} :
    c ≤ walkMinWeight w p ↔ ∀ e ∈ p.edges, c ≤ (w e : WithTop W) := by
  induction p with
  | nil => simp
  | cons h q ih =>
    simp only [walkMinWeight_cons, Walk.edges_cons, List.mem_cons, le_min_iff, forall_eq_or_imp,
      ih]

/-- `walkMinWeight w p` is at most the weight of every edge on `p`. -/
theorem walkMinWeight_le_of_mem_edges {G : SimpleGraph V} {w : Sym2 V → W} {u v : V}
    {p : G.Walk u v} {e : Sym2 V} (he : e ∈ p.edges) :
    walkMinWeight w p ≤ (w e : WithTop W) :=
  le_walkMinWeight_iff.mp le_rfl e he

/-- Any non-empty walk attains its minimum edge weight on some edge in `p.edges`. -/
theorem exists_mem_edges_walkMinWeight_eq {G : SimpleGraph V} (w : Sym2 V → W) {u v : V}
    {p : G.Walk u v} (hne : ¬ p.Nil) :
    ∃ e ∈ p.edges, walkMinWeight w p = (w e : WithTop W) := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hne
  | @cons a b c h q ih =>
    cases q with
    | nil =>
      refine ⟨s(a, b), by simp, ?_⟩
      simp
    | cons h' q' =>
      obtain ⟨e, he, hwe⟩ := ih (by simp)
      rw [walkMinWeight_cons, hwe]
      rcases min_choice (w s(a, b) : WithTop W) (w e : WithTop W) with hmin | hmin
      · exact ⟨s(a, b), by simp, hmin⟩
      · exact ⟨e, List.mem_cons_of_mem _ he, hmin⟩

/-- A walk has minimum weight `⊤` iff it is the empty walk. -/
theorem walkMinWeight_eq_top_iff_nil {G : SimpleGraph V} {w : Sym2 V → W} {u v : V}
    {p : G.Walk u v} :
    walkMinWeight w p = ⊤ ↔ p.Nil := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨e, _, heq⟩ := exists_mem_edges_walkMinWeight_eq w hne
    rw [h] at heq
    exact WithTop.top_ne_coe heq
  · intro h
    cases p with
    | nil => rfl
    | cons _ _ => cases h

/-- Shortcutting a walk to a simple path via `Walk.toPath` cannot decrease its minimum edge
weight. -/
theorem walkMinWeight_le_toPath [DecidableEq V] {G : SimpleGraph V} (w : Sym2 V → W) {u v : V}
    (p : G.Walk u v) :
    walkMinWeight w p ≤ walkMinWeight w p.toPath.1 :=
  le_walkMinWeight_iff.mpr fun _ he =>
    walkMinWeight_le_of_mem_edges (Walk.edges_toPath_subset_edges p he)

/-- Order-duality for walk weights: `walkMinWeight w p` corresponds directly to
`walkMaxWeight (OrderDual.toDual ∘ w) p` under reversing comparisons (`main.tex:92`). -/
theorem walkMinWeight_eq_withBotDualToWithTop_walkMaxWeight {G : SimpleGraph V}
    (w : Sym2 V → W) {u v : V} (p : G.Walk u v) :
    walkMinWeight w p =
      withBotDualToWithTop (walkMaxWeight (fun e => OrderDual.toDual (w e)) p) := by
  induction p with
  | nil => rfl
  | @cons a b c h q ih =>
    rw [walkMinWeight_cons, walkMaxWeight_cons, ih]
    set x : WithBot Wᵒᵈ := ((OrderDual.toDual (w s(a, b)) : Wᵒᵈ) : WithBot Wᵒᵈ)
    set y : WithBot Wᵒᵈ := walkMaxWeight (fun e => OrderDual.toDual (w e)) q
    rcases le_total x y with hle | hle
    · rw [max_eq_right hle]
      have hge : withBotDualToWithTop y ≤ (w s(a, b) : WithTop W) := by
        simpa [x] using withBotDualToWithTop_le_iff.mpr hle
      rw [min_eq_right hge]
    · rw [max_eq_left hle]
      have hle' : (w s(a, b) : WithTop W) ≤ withBotDualToWithTop y := by
        simpa [x] using withBotDualToWithTop_le_iff.mpr hle
      rw [min_eq_left hle']
      rfl

/-- Set of minimum edge weights over all simple paths from `u` to `v` in `G` (`main.tex:92`). -/
def widestPathWeights (G : SimpleGraph V) (w : Sym2 V → W) (u v : V) : Set (WithTop W) :=
  { c | ∃ p : G.Path u v, walkMinWeight w p.1 = c }

/-- On a finite graph, `widestPathWeights G w u v` is finite. -/
theorem finite_widestPathWeights [Finite V] (G : SimpleGraph V) (w : Sym2 V → W) (u v : V) :
    (widestPathWeights G w u v).Finite := by
  have := Fintype.ofFinite V
  classical
  let bound : Finset (WithTop W) :=
    insert (⊤ : WithTop W) (G.edgeFinset.image fun e => (w e : WithTop W))
  have hsub : widestPathWeights G w u v ⊆ (bound : Set (WithTop W)) := by
    rintro c ⟨p, rfl⟩
    by_cases hnil : p.1.Nil
    · rw [walkMinWeight_eq_top_iff_nil.mpr hnil]
      simp [bound]
    · obtain ⟨e, he, heq⟩ := exists_mem_edges_walkMinWeight_eq w hnil
      rw [heq]
      simp only [bound, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe, mem_edgeFinset]
      exact .inr ⟨e, p.1.edges_subset_edgeSet he, rfl⟩
  exact bound.finite_toSet.subset hsub

/-- Finite set of all minimum edge weights realized by simple `u`–`v` paths in `G`. -/
noncomputable def widestPathWeightFinset [Finite V] (G : SimpleGraph V) (w : Sym2 V → W)
    (u v : V) : Finset (WithTop W) :=
  (finite_widestPathWeights G w u v).toFinset

/-- Membership in `widestPathWeightFinset` is equivalent to membership in `widestPathWeights`. -/
theorem mem_widestPathWeightFinset [Finite V] {G : SimpleGraph V} {w : Sym2 V → W}
    {u v : V} {c : WithTop W} :
    c ∈ widestPathWeightFinset G w u v ↔ c ∈ widestPathWeights G w u v :=
  Set.Finite.mem_toFinset _

/-- Whenever `u` and `v` are connected in `G`, `widestPathWeightFinset G w u v` is nonempty. -/
theorem widestPathWeightFinset_nonempty [Finite V] {G : SimpleGraph V} {w : Sym2 V → W}
    {u v : V} (hreach : G.Reachable u v) :
    (widestPathWeightFinset G w u v).Nonempty := by
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  exact ⟨walkMinWeight w p, mem_widestPathWeightFinset.mpr ⟨⟨p, hp⟩, rfl⟩⟩

/-- Widest path distance (maximum capacity path value) between `u` and `v` in a finite connected
weighted graph (`main.tex:92, 221-222`). -/
noncomputable def widestPathDist [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (w : Sym2 V → W) (u v : V) : WithTop W :=
  (widestPathWeightFinset G w u v).sup' (widestPathWeightFinset_nonempty (hG u v)) id

/-- The all-pairs widest path distance matrix (`main.tex:221-222`). -/
noncomputable def widestAppdMatrix [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (w : Sym2 V → W) : Matrix V V (WithTop W) :=
  Matrix.of fun u v => widestPathDist G hG w u v

@[simp]
theorem widestAppdMatrix_apply [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (w : Sym2 V → W) (u v : V) :
    widestAppdMatrix G hG w u v = widestPathDist G hG w u v := by
  rfl

/-- There exists a simple `u`–`v` path in `G` attaining `widestPathDist G hG w u v`. -/
theorem widestPathDist_mem [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (w : Sym2 V → W) (u v : V) :
    widestPathDist G hG w u v ∈ widestPathWeights G w u v := by
  unfold widestPathDist
  obtain ⟨c, hc, hce⟩ :=
    Finset.exists_mem_eq_sup' (widestPathWeightFinset_nonempty (w := w) (hG u v)) id
  rw [hce]
  exact mem_widestPathWeightFinset.mp hc

/-- Every `u`–`v` walk has minimum edge weight at most `widestPathDist G hG w u v`. -/
theorem walkMinWeight_le_widestPathDist [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (w : Sym2 V → W) {u v : V} (p : G.Walk u v) :
    walkMinWeight w p ≤ widestPathDist G hG w u v := by
  classical
  have hle : walkMinWeight w p.toPath.1 ≤ widestPathDist G hG w u v := by
    unfold widestPathDist
    exact Finset.le_sup' id (mem_widestPathWeightFinset.mpr ⟨p.toPath, rfl⟩)
  exact (walkMinWeight_le_toPath w p).trans hle

/-- **Widest-path / minimax-path order duality (`main.tex:92`)**: reversing the sense of all
weight comparisons transforms the minimax path distance into the widest path distance. -/
theorem widestPathDist_eq_minimaxDist_dual [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (w : Sym2 V → W) (u v : V) :
    widestPathDist G hG w u v =
      withBotDualToWithTop (minimaxDist G hG (fun e => OrderDual.toDual (w e)) u v) := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := widestPathDist_mem G hG w u v
    rw [← hp, walkMinWeight_eq_withBotDualToWithTop_walkMaxWeight, withBotDualToWithTop_le_iff]
    exact minimaxDist_le_walkMaxWeight G hG (fun e => OrderDual.toDual (w e)) p.1
  · obtain ⟨p, hp⟩ := minimaxDist_mem G hG (fun e => OrderDual.toDual (w e)) u v
    rw [← hp, ← walkMinWeight_eq_withBotDualToWithTop_walkMaxWeight]
    exact walkMinWeight_le_widestPathDist G hG w p.1

/-- Characterization of `widestPathDist G hG w u v` via attaining walk and upper bound. -/
theorem widestPathDist_eq_of_walk_of_ge [Finite V] {G : SimpleGraph V} {hG : G.Connected}
    {w : Sym2 V → W} {u v : V} {c : WithTop W}
    (hattain : ∃ p : G.Walk u v, walkMinWeight w p = c)
    (hge : ∀ q : G.Walk u v, walkMinWeight w q ≤ c) :
    widestPathDist G hG w u v = c := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := widestPathDist_mem G hG w u v
    rw [← hp]
    exact hge p.1
  · obtain ⟨p, rfl⟩ := hattain
    exact walkMinWeight_le_widestPathDist G hG w p

end WidestPath

/-! ### Negation duality in ordered additive groups (`main.tex:92, 222`) -/

section NegDuality

/-- Negating `WithBot W` maps `⊥ ↦ ⊤` and `↑a ↦ ↑(-a)`. -/
def negWithBotToWithTop {W : Type*} [Neg W] : WithBot W → WithTop W
  | ⊥ => ⊤
  | (a : W) => ((-a : W) : WithTop W)

@[simp]
theorem negWithBotToWithTop_bot {W : Type*} [Neg W] :
    negWithBotToWithTop (⊥ : WithBot W) = (⊤ : WithTop W) := by
  rfl

@[simp]
theorem negWithBotToWithTop_coe {W : Type*} [Neg W] (a : W) :
    negWithBotToWithTop (a : WithBot W) = ((-a : W) : WithTop W) := by
  rfl

variable {V W : Type*} [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]

theorem negWithBotToWithTop_le_iff {x y : WithBot W} :
    negWithBotToWithTop x ≤ negWithBotToWithTop y ↔ y ≤ x := by
  cases x with
  | bot => cases y <;> simp [negWithBotToWithTop]
  | coe a =>
    cases y with
    | bot => simp [negWithBotToWithTop]
    | coe b =>
      simp only [negWithBotToWithTop, WithTop.coe_le_coe, WithBot.coe_le_coe, neg_le_neg_iff]

/-- Negating edge weights converts `walkMaxWeight` into `walkMinWeight` (`main.tex:92`). -/
theorem walkMinWeight_eq_neg_walkMaxWeight {G : SimpleGraph V} (w : Sym2 V → W) {u v : V}
    (p : G.Walk u v) :
    walkMinWeight w p = negWithBotToWithTop (walkMaxWeight (-w) p) := by
  induction p with
  | nil => rfl
  | @cons a b c h q ih =>
    rw [walkMinWeight_cons, walkMaxWeight_cons, ih]
    set x : WithBot W := (((-w) s(a, b) : W) : WithBot W)
    set y : WithBot W := walkMaxWeight (-w) q
    rcases le_total x y with hle | hle
    · rw [max_eq_right hle]
      have hge : negWithBotToWithTop y ≤ (w s(a, b) : WithTop W) := by
        have h1 := negWithBotToWithTop_le_iff.mpr hle
        simpa [x, negWithBotToWithTop] using h1
      rw [min_eq_right hge]
    · rw [max_eq_left hle]
      have hle' : (w s(a, b) : WithTop W) ≤ negWithBotToWithTop y := by
        have h1 := negWithBotToWithTop_le_iff.mpr hle
        simpa [x, negWithBotToWithTop] using h1
      rw [min_eq_left hle']
      simp [x, negWithBotToWithTop]

/-- **Widest-path / minimax-path negation duality (`main.tex:92`)**: over an ordered additive
group, the widest path distance for `w` equals the negated minimax path distance for `-w`. -/
theorem widestPathDist_eq_neg_minimaxDist [Finite V] (G : SimpleGraph V) (hG : G.Connected)
    (w : Sym2 V → W) (u v : V) :
    widestPathDist G hG w u v = negWithBotToWithTop (minimaxDist G hG (-w) u v) := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := widestPathDist_mem G hG w u v
    rw [← hp, walkMinWeight_eq_neg_walkMaxWeight, negWithBotToWithTop_le_iff]
    exact minimaxDist_le_walkMaxWeight G hG (-w) p.1
  · obtain ⟨p, hp⟩ := minimaxDist_mem G hG (-w) u v
    rw [← hp, ← walkMinWeight_eq_neg_walkMaxWeight]
    exact walkMinWeight_le_widestPathDist G hG w p.1

end NegDuality

/-! ### Maximum spanning trees and minimum bottleneck spanning trees (`main.tex:140, 222`) -/

/-- `T` is a maximum-weight spanning tree of `(G, w)` if `T` is a spanning tree of `G` whose
total edge weight is at least that of every spanning tree of `G` (`main.tex:222`). -/
@[expose] def IsMaxST {V W : Type*} [AddCommMonoid W] [LE W] (G : SimpleGraph V) (w : Sym2 V → W)
    (T : SimpleGraph V) : Prop :=
  G.IsSpanningTree T ∧ ∀ T', G.IsSpanningTree T' →
    SimpleGraph.edgeWeightSum T' w ≤ SimpleGraph.edgeWeightSum T w

/-- `T` is a maximum spanning tree for `w` iff `T` is a minimum spanning tree for `-w`
(`main.tex:222`). -/
theorem isMaxST_iff_isMST_neg {V W : Type*} [Finite V] [AddCommGroup W] [LinearOrder W]
    [IsOrderedAddMonoid W] (G : SimpleGraph V) (w : Sym2 V → W) (T : SimpleGraph V) :
    IsMaxST G w T ↔ G.IsMST (-w) T := by
  have := Fintype.ofFinite V
  classical
  have hneg : ∀ H : SimpleGraph V,
      SimpleGraph.edgeWeightSum H (-w) = -SimpleGraph.edgeWeightSum H w := by
    intro H
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    simp [Finset.sum_neg_distrib]
  simp only [IsMaxST, SimpleGraph.IsMST, hneg, neg_le_neg_iff]

/-- Every finite connected weighted graph admits a maximum-weight spanning tree (`main.tex:222`). -/
theorem exists_isMaxST {V W : Type*} [Finite V] [AddCommGroup W] [LinearOrder W]
    [IsOrderedAddMonoid W] {G : SimpleGraph V} (hconn : G.Connected) (w : Sym2 V → W) :
    ∃ T, IsMaxST G w T := by
  obtain ⟨T, hT⟩ := SimpleGraph.exists_isMST hconn (-w)
  exact ⟨T, (isMaxST_iff_isMST_neg G w T).mpr hT⟩

/-- Maximum edge weight (bottleneck value) of a finite graph `H`, valued in `WithBot W` (`⊥` if
`H` has no edges, `main.tex:140`). -/
noncomputable def graphBottleneckWeight {V W : Type*} [Finite V] [LinearOrder W]
    (H : SimpleGraph V) (w : Sym2 V → W) : WithBot W := by
  have := Fintype.ofFinite V
  classical
  exact H.edgeFinset.sup fun e => (w e : WithBot W)

/-- `graphBottleneckWeight H w ≤ c` iff every edge of `H` has weight at most `c`. -/
theorem graphBottleneckWeight_le_iff {V W : Type*} [Finite V] [LinearOrder W]
    {H : SimpleGraph V} {w : Sym2 V → W} {c : WithBot W} :
    graphBottleneckWeight H w ≤ c ↔ ∀ e ∈ H.edgeSet, (w e : WithBot W) ≤ c := by
  have := Fintype.ofFinite V
  classical
  simp only [graphBottleneckWeight, Finset.sup_le_iff, mem_edgeFinset]

/-- Every edge of `H` has weight at most `graphBottleneckWeight H w`. -/
theorem le_graphBottleneckWeight_of_mem_edgeSet {V W : Type*} [Finite V] [LinearOrder W]
    {H : SimpleGraph V} {w : Sym2 V → W} {e : Sym2 V} (he : e ∈ H.edgeSet) :
    (w e : WithBot W) ≤ graphBottleneckWeight H w :=
  graphBottleneckWeight_le_iff.mp le_rfl e he

/-- `T` is a minimum bottleneck spanning tree (MBST) of `(G, w)` if `T` is a spanning tree of `G`
whose maximum edge weight is minimized over all spanning trees of `G` (`main.tex:140`). -/
@[expose] def IsMBST {V W : Type*} [Finite V] [LinearOrder W] (G : SimpleGraph V) (w : Sym2 V → W)
    (T : SimpleGraph V) : Prop :=
  G.IsSpanningTree T ∧ ∀ T', G.IsSpanningTree T' →
    graphBottleneckWeight T w ≤ graphBottleneckWeight T' w

end Papers.arxiv_2407_07058
