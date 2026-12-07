module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Srivathsa Acharya, P. Vijay Kumar, and
Viveck R. Cadambe, "On Existence of Latency Optimal Uncoded Storage Schemes in Geo-Distributed
Data Storage Systems", arXiv:2405.06641 (v2), https://arxiv.org/abs/2405.06641v2. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Extended Graphs, Vertex Coloring Characterization, and Binary Code Combinatorics

This module formalizes the graph-theoretic core of the latency-optimal geo-distributed data
storage problem from `arXiv:2405.06641v2` on Mathlib's canonical `Digraph (Fin n)` carrier and
`PaperLib.Combinatorics.Digraph.Basic` API under standard Lean axioms:
- Incoming neighbor sets (`inNeighbors`), closed in-neighborhoods (`closedInNeighborhood`),
  outgoing receive-node sets (`receiveNodes`), and uncoded file-assignment admissibility
  (`IsAdmissibleUncoded`).
- The undirected extended graph (`extendedGraph`), its clique structure on closed
  in-neighborhoods, and the lower bound `k ≤ (extendedGraph D).chromaticNumber`.
- The equivalence between admissible uncoded storage schemes on a loopless `(k - 1)`-in-regular
  directed graph and `k`-colorings of its extended graph
  (`exists_isAdmissibleUncoded_iff_chromaticNumber_eq`).
- Always-existence of a loopless `1`-nearest-neighbor directed graph with `2`-colorable extended
  graph for symmetric round-trip times when `k = 2` (`exists_two_colorable_one_nearestNeighbor`).
- Combinatorics of the `(k + 1)`-coloring binary (XOR) index-coding scheme, establishing uniqueness
  of each receive node's missing file (`existsUnique_mem_missingFileSet`) and the local recovery
  alternative (`exists_uncoded_or_unique_coded_in_closedInNeighborhood`).

## Main declarations

- `Papers.arxiv_2405_06641.inNeighbors`, `Papers.arxiv_2405_06641.closedInNeighborhood`,
  `Papers.arxiv_2405_06641.receiveNodes`: finite incoming, closed incoming, and outgoing
  neighborhoods of a node in `D : Digraph (Fin n)`.
- `Papers.arxiv_2405_06641.IsAdmissibleUncoded`: uncoded file assignment `σ : Fin n → Fin k`
  under which every node accesses all `k` files from its closed in-neighborhood.
- `Papers.arxiv_2405_06641.extendedGraph`: undirected extended graph connecting distinct nodes
  that share a directed edge or a common target node.
- `Papers.arxiv_2405_06641.le_chromaticNumber_extendedGraph`: chromatic number lower bound
  `k ≤ (extendedGraph D).chromaticNumber` from closed in-neighborhood `k`-cliques.
- `Papers.arxiv_2405_06641.coloringOfAdmissibleUncoded`,
  `Papers.arxiv_2405_06641.isAdmissibleUncoded_of_coloring`,
  `Papers.arxiv_2405_06641.exists_isAdmissibleUncoded_iff_colorable`,
  `Papers.arxiv_2405_06641.exists_isAdmissibleUncoded_iff_chromaticNumber_eq`:
  vertex-coloring characterization of admissible uncoded storage schemes.
- `Papers.arxiv_2405_06641.exists_two_colorable_one_nearestNeighbor`: construction of a loopless
  `1`-nearest-neighbor digraph whose extended graph has chromatic number `2`.
- `Papers.arxiv_2405_06641.presentFiles`, `Papers.arxiv_2405_06641.missingFileSet`,
  `Papers.arxiv_2405_06641.existsUnique_mem_missingFileSet`,
  `Papers.arxiv_2405_06641.missingFile`, `Papers.arxiv_2405_06641.codedFileIndices`,
  `Papers.arxiv_2405_06641.exists_uncoded_or_unique_coded_in_closedInNeighborhood`:
  missing-file uniqueness and local recovery combinatorics for `(k + 1)`-colored extended graphs.

## Source correspondence

- Section II (Definition 2) and Section III (Definition 3, Remark 1): `inNeighbors`,
  `closedInNeighborhood`, `IsAdmissibleUncoded`.
- Section III (Definition 4): `extendedGraph`, `isClique_closedInNeighborhood`,
  `isNClique_closedInNeighborhood`, `le_chromaticNumber_extendedGraph`.
- Section III and Appendix C:
  `coloringOfAdmissibleUncoded`, `isAdmissibleUncoded_of_coloring`,
  `exists_isAdmissibleUncoded_iff_colorable`, `exists_isAdmissibleUncoded_iff_chromaticNumber_eq`.
- Section III and Appendix D:
  `extendedGraph_adj_iff_of_card_le_one`, `exists_two_colorable_one_nearestNeighbor`.
- Section IV-A and Appendix E: `receiveNodes`, `presentFiles`, `missingFileSet`,
  `existsUnique_mem_missingFileSet`, `missingFile`, `codedFileIndices`,
  `exists_uncoded_or_unique_coded_in_closedInNeighborhood`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_06641

/-! ### Directed Graph Neighborhoods and Uncoded Admissibility -/

/-- The finite set of incoming neighbors of a node `i : Fin n` in a directed graph
`D : Digraph (Fin n)`. -/
noncomputable def inNeighbors {n : ℕ} (D : Digraph (Fin n)) (i : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun t : Fin n ↦ D.Adj t i

/-- Unfolding equation for `inNeighbors`. -/
theorem inNeighbors_def {n : ℕ} (D : Digraph (Fin n)) (i : Fin n) :
    inNeighbors D i = by classical exact Finset.univ.filter fun t : Fin n ↦ D.Adj t i := by
  rfl

/-- Membership characterization for `inNeighbors`. -/
@[simp, grind =]
theorem mem_inNeighbors {n : ℕ} (D : Digraph (Fin n)) (i t : Fin n) :
    t ∈ inNeighbors D i ↔ D.Adj t i := by
  classical
  simp [inNeighbors]

/-- The coercion of `inNeighbors D i` to `Set (Fin n)` equals `D.inNeighborSet i`. -/
theorem coe_inNeighbors {n : ℕ} (D : Digraph (Fin n)) (i : Fin n) :
    (inNeighbors D i : Set (Fin n)) = D.inNeighborSet i := by
  ext t
  simp

/-- The cardinality of `inNeighbors D i` equals `D.inDegree i`. -/
theorem card_inNeighbors_eq_inDegree {n : ℕ} (D : Digraph (Fin n)) (i : Fin n) :
    (inNeighbors D i).card = D.inDegree i := by
  rw [D.inDegree_def, ← coe_inNeighbors, Set.ncard_coe_finset]

/-- In a loopless digraph, no node belongs to its own incoming neighbor set. -/
theorem notMem_inNeighbors_self {n : ℕ} {D : Digraph (Fin n)} (hD : D.IsLoopless) (i : Fin n) :
    i ∉ inNeighbors D i := by
  simp [hD.not_adj_self i]

/-- The closed in-neighborhood `{i} ∪ inNeighbors D i` of node `i`, consisting of node `i`
together with all nodes having a directed incoming edge to `i`. -/
noncomputable def closedInNeighborhood {n : ℕ} (D : Digraph (Fin n)) (i : Fin n) :
    Finset (Fin n) :=
  insert i (inNeighbors D i)

/-- Unfolding equation for `closedInNeighborhood`. -/
theorem closedInNeighborhood_def {n : ℕ} (D : Digraph (Fin n)) (i : Fin n) :
    closedInNeighborhood D i = insert i (inNeighbors D i) := by
  rfl

/-- Membership characterization for `closedInNeighborhood`. -/
@[simp, grind =]
theorem mem_closedInNeighborhood {n : ℕ} (D : Digraph (Fin n)) (i t : Fin n) :
    t ∈ closedInNeighborhood D i ↔ t = i ∨ D.Adj t i := by
  simp [closedInNeighborhood]

/-- Every node `i` belongs to its own closed in-neighborhood `closedInNeighborhood D i`. -/
theorem self_mem_closedInNeighborhood {n : ℕ} (D : Digraph (Fin n)) (i : Fin n) :
    i ∈ closedInNeighborhood D i :=
  Finset.mem_insert_self i (inNeighbors D i)

/-- In a loopless digraph, the closed in-neighborhood of `i` has cardinality
`(inNeighbors D i).card + 1`. -/
@[simp, grind =]
theorem card_closedInNeighborhood {n : ℕ} {D : Digraph (Fin n)} (hD : D.IsLoopless) (i : Fin n) :
    (closedInNeighborhood D i).card = (inNeighbors D i).card + 1 :=
  Finset.card_insert_of_notMem (notMem_inNeighbors_self hD i)

/-- The set of receive nodes of a node `i` in `D`, consisting of all nodes `j` for which `i` has
an outgoing edge to `j`. -/
noncomputable def receiveNodes {n : ℕ} (D : Digraph (Fin n)) (i : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun j : Fin n ↦ D.Adj i j

/-- Unfolding equation for `receiveNodes`. -/
theorem receiveNodes_def {n : ℕ} (D : Digraph (Fin n)) (i : Fin n) :
    receiveNodes D i = by classical exact Finset.univ.filter fun j : Fin n ↦ D.Adj i j := by
  rfl

/-- Membership characterization for `receiveNodes`. -/
@[simp, grind =]
theorem mem_receiveNodes {n : ℕ} (D : Digraph (Fin n)) (i j : Fin n) :
    j ∈ receiveNodes D i ↔ D.Adj i j := by
  classical
  simp [receiveNodes]

/-- The coercion of `receiveNodes D i` to `Set (Fin n)` equals `D.outNeighborSet i`. -/
theorem coe_receiveNodes {n : ℕ} (D : Digraph (Fin n)) (i : Fin n) :
    (receiveNodes D i : Set (Fin n)) = D.outNeighborSet i := by
  ext j
  simp

/-- In a loopless digraph, no node belongs to its own receive-node set `receiveNodes D i`. -/
theorem notMem_receiveNodes_self {n : ℕ} {D : Digraph (Fin n)} (hD : D.IsLoopless) (i : Fin n) :
    i ∉ receiveNodes D i := by
  simp [hD.not_adj_self i]

/-- A node `r` belongs to `insert i (receiveNodes D i)` if and only if `i` belongs to
`closedInNeighborhood D r`. -/
@[grind =]
theorem mem_insert_receiveNodes_iff {n : ℕ} (D : Digraph (Fin n)) (i r : Fin n) :
    r ∈ insert i (receiveNodes D i) ↔ i ∈ closedInNeighborhood D r := by
  simp [eq_comm]

/-- An uncoded storage assignment `σ : Fin n → Fin k` is admissible on a directed graph `D` if
every node `i : Fin n` can recover every file `j : Fin k` either locally or from one of its
incoming neighbors in `D`. -/
def IsAdmissibleUncoded {n k : ℕ} (σ : Fin n → Fin k) (D : Digraph (Fin n)) : Prop :=
  ∀ i : Fin n, ∀ j : Fin k, ∃ t ∈ closedInNeighborhood D i, σ t = j

/-- Unfolding characterization of `IsAdmissibleUncoded`. -/
theorem isAdmissibleUncoded_def {n k : ℕ} (σ : Fin n → Fin k) (D : Digraph (Fin n)) :
    IsAdmissibleUncoded σ D ↔
      ∀ i : Fin n, ∀ j : Fin k, ∃ t ∈ closedInNeighborhood D i, σ t = j :=
  Iff.rfl

/-- An admissible uncoded file assignment on a nonempty node set assigns every file in `Fin k`
to at least one node. -/
theorem IsAdmissibleUncoded.surjective {n k : ℕ} {σ : Fin n → Fin k} {D : Digraph (Fin n)}
    (h : IsAdmissibleUncoded σ D) (hn : 0 < n) :
    Function.Surjective σ := by
  intro j
  obtain ⟨t, _, ht⟩ := h ⟨0, hn⟩ j
  exact ⟨t, ht⟩

/-- If `D` is loopless, node `i` has exactly `k - 1` incoming neighbors (with `1 ≤ k`), and
`σ : Fin n → Fin k` is admissible on `D`, then `σ` assigns distinct files to all `k` nodes in the
closed in-neighborhood of `i`. -/
theorem IsAdmissibleUncoded.injOn_closedInNeighborhood {n k : ℕ} {σ : Fin n → Fin k}
    {D : Digraph (Fin n)} (h : IsAdmissibleUncoded σ D) (hD : D.IsLoopless) (i : Fin n)
    (hcard : (inNeighbors D i).card = k - 1) (hk : 1 ≤ k) :
    Set.InjOn σ (closedInNeighborhood D i) := by
  have himage : (closedInNeighborhood D i).image σ = Finset.univ := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact h i j
  apply Finset.injOn_of_card_image_eq
  rw [himage, Finset.card_univ, Fintype.card_fin, card_closedInNeighborhood hD, hcard,
    Nat.sub_add_cancel hk]

/-! ### Extended Graph and Clique Lower Bound -/

/-- The undirected extended graph of a directed graph `D : Digraph (Fin n)`. Two distinct nodes
`u` and `v` are adjacent in `extendedGraph D` if and only if they are joined by a directed edge in
`D` or both have directed edges into a common node `w` in `D`. -/
def extendedGraph {n : ℕ} (D : Digraph (Fin n)) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧ (D.Adj u v ∨ D.Adj v u ∨ ∃ w : Fin n, D.Adj u w ∧ D.Adj v w)
  symm := ⟨fun u v h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h1 | h2 | ⟨w, hw1, hw2⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr ⟨w, hw2, hw1⟩)⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

/-- Unfolding characterization of adjacency in `extendedGraph`. -/
theorem extendedGraph_adj_def {n : ℕ} (D : Digraph (Fin n)) (u v : Fin n) :
    (extendedGraph D).Adj u v ↔
      u ≠ v ∧ (D.Adj u v ∨ D.Adj v u ∨ ∃ w : Fin n, D.Adj u w ∧ D.Adj v w) :=
  Iff.rfl

/-- Two nodes are adjacent in `extendedGraph D` if and only if they are distinct and belong to a
common closed in-neighborhood. -/
@[simp, grind =]
theorem extendedGraph_adj_iff_exists_closedInNeighborhood {n : ℕ} (D : Digraph (Fin n))
    (u v : Fin n) :
    (extendedGraph D).Adj u v ↔
      u ≠ v ∧ ∃ w : Fin n, u ∈ closedInNeighborhood D w ∧ v ∈ closedInNeighborhood D w := by
  rw [extendedGraph_adj_def]
  refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
  · rintro (h1 | h2 | ⟨w, hw1, hw2⟩)
    · exact ⟨v, (mem_closedInNeighborhood D v u).mpr (Or.inr h1),
        self_mem_closedInNeighborhood D v⟩
    · exact ⟨u, self_mem_closedInNeighborhood D u,
        (mem_closedInNeighborhood D u v).mpr (Or.inr h2)⟩
    · exact ⟨w, (mem_closedInNeighborhood D w u).mpr (Or.inr hw1),
        (mem_closedInNeighborhood D w v).mpr (Or.inr hw2)⟩
  · rintro ⟨w, hu, hv⟩
    rw [mem_closedInNeighborhood] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact (hne rfl).elim
    · exact Or.inr (Or.inl hv)
    · exact Or.inl hu
    · exact Or.inr (Or.inr ⟨w, hu, hv⟩)

/-- For every node `i : Fin n`, its closed in-neighborhood `closedInNeighborhood D i` forms a
clique in the extended graph `extendedGraph D`. -/
theorem isClique_closedInNeighborhood {n : ℕ} (D : Digraph (Fin n)) (i : Fin n) :
    (extendedGraph D).IsClique (closedInNeighborhood D i : Set (Fin n)) := by
  intro u hu v hv huv
  rw [extendedGraph_adj_iff_exists_closedInNeighborhood]
  exact ⟨huv, i, hu, hv⟩

/-- For every node `i : Fin n` in a loopless digraph `D`, its closed in-neighborhood
`closedInNeighborhood D i` is an `((inNeighbors D i).card + 1)`-clique in `extendedGraph D`. -/
theorem isNClique_closedInNeighborhood {n : ℕ} {D : Digraph (Fin n)} (hD : D.IsLoopless)
    (i : Fin n) :
    (extendedGraph D).IsNClique ((inNeighbors D i).card + 1) (closedInNeighborhood D i) :=
  ⟨isClique_closedInNeighborhood D i, card_closedInNeighborhood hD i⟩

/-- If every node in a nonempty loopless digraph `D` has `k - 1` incoming neighbors (with `1 ≤ k`),
then the chromatic number of `extendedGraph D` is at least `k`. -/
theorem le_chromaticNumber_extendedGraph {n k : ℕ} {D : Digraph (Fin n)} (hD : D.IsLoopless)
    (hcard : ∀ i, (inNeighbors D i).card = k - 1) (hk : 1 ≤ k) (hn : 0 < n) :
    (k : ℕ∞) ≤ (extendedGraph D).chromaticNumber := by
  let i0 : Fin n := ⟨0, hn⟩
  have hcl := (isClique_closedInNeighborhood D i0).card_le_chromaticNumber
  rwa [card_closedInNeighborhood hD, hcard i0, Nat.sub_add_cancel hk] at hcl

/-! ### Vertex Coloring Characterization of Admissible Uncoded Schemes -/

/-- An admissible uncoded file assignment `σ : Fin n → Fin k` on a loopless `(k - 1)`-in-regular
directed graph `D` induces a valid `k`-vertex coloring of the extended graph `extendedGraph D`. -/
def coloringOfAdmissibleUncoded {n k : ℕ} {σ : Fin n → Fin k} {D : Digraph (Fin n)}
    (h : IsAdmissibleUncoded σ D) (hD : D.IsLoopless)
    (hcard : ∀ i, (inNeighbors D i).card = k - 1) (hk : 1 ≤ k) :
    (extendedGraph D).Coloring (Fin k) :=
  SimpleGraph.Coloring.mk σ fun {u v} hadj hEq ↦ by
    rw [extendedGraph_adj_iff_exists_closedInNeighborhood] at hadj
    obtain ⟨hne, w, hu, hv⟩ := hadj
    exact hne (h.injOn_closedInNeighborhood hD w (hcard w) hk hu hv hEq)

/-- Evaluation of `coloringOfAdmissibleUncoded` at a vertex `i`. -/
@[simp, grind =]
theorem coloringOfAdmissibleUncoded_apply {n k : ℕ} {σ : Fin n → Fin k} {D : Digraph (Fin n)}
    (h : IsAdmissibleUncoded σ D) (hD : D.IsLoopless)
    (hcard : ∀ i, (inNeighbors D i).card = k - 1) (hk : 1 ≤ k) (i : Fin n) :
    coloringOfAdmissibleUncoded h hD hcard hk i = σ i := by
  rfl

/-- Any `k`-coloring `C` of the extended graph `extendedGraph D` of a loopless `(k - 1)`-in-regular
directed graph `D` defines an admissible uncoded file assignment on `D`. -/
theorem isAdmissibleUncoded_of_coloring {n k : ℕ} {D : Digraph (Fin n)}
    (C : (extendedGraph D).Coloring (Fin k)) (hD : D.IsLoopless)
    (hcard : ∀ i, (inNeighbors D i).card = k - 1) (hk : 1 ≤ k) :
    IsAdmissibleUncoded C D := by
  intro i j
  have hsurj : Set.SurjOn C (closedInNeighborhood D i) Set.univ :=
    C.surjOn_of_card_le_isClique (isClique_closedInNeighborhood D i) (by
      rw [Fintype.card_fin, card_closedInNeighborhood hD, hcard i, Nat.sub_add_cancel hk])
  obtain ⟨t, ht, hCt⟩ := hsurj (Set.mem_univ j)
  exact ⟨t, ht, hCt⟩

/-- On a loopless `(k - 1)`-in-regular directed graph `D` with `1 ≤ k`, an admissible uncoded
storage scheme exists if and only if the extended graph `extendedGraph D` is `k`-colorable. -/
theorem exists_isAdmissibleUncoded_iff_colorable {n k : ℕ} {D : Digraph (Fin n)}
    (hD : D.IsLoopless) (hcard : ∀ i, (inNeighbors D i).card = k - 1) (hk : 1 ≤ k) :
    (∃ σ : Fin n → Fin k, IsAdmissibleUncoded σ D) ↔ (extendedGraph D).Colorable k := by
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨coloringOfAdmissibleUncoded hσ hD hcard hk⟩
  · rintro ⟨C⟩
    exact ⟨C, isAdmissibleUncoded_of_coloring C hD hcard hk⟩

/-- On a nonempty loopless `(k - 1)`-in-regular directed graph `D` with `1 ≤ k`, an admissible
uncoded storage scheme exists if and only if the extended graph `extendedGraph D` has chromatic
number equal to `k`. -/
theorem exists_isAdmissibleUncoded_iff_chromaticNumber_eq {n k : ℕ} {D : Digraph (Fin n)}
    (hD : D.IsLoopless) (hcard : ∀ i, (inNeighbors D i).card = k - 1) (hk : 1 ≤ k) (hn : 0 < n) :
    (∃ σ : Fin n → Fin k, IsAdmissibleUncoded σ D) ↔
      (extendedGraph D).chromaticNumber = k := by
  rw [exists_isAdmissibleUncoded_iff_colorable hD hcard hk,
    ← SimpleGraph.chromaticNumber_le_iff_colorable]
  have hle := le_chromaticNumber_extendedGraph hD hcard hk hn
  exact ⟨fun h ↦ le_antisymm h hle, fun h ↦ h.le⟩

/-! ### Loop-Free 1-Nearest-Neighbor Graph and 2-Colorability for `k = 2` -/

/-- When every node in a loopless digraph `D` has at most one incoming neighbor, adjacency in
`extendedGraph D` reduces to the underlying undirected edges of `D`. -/
theorem extendedGraph_adj_iff_of_card_le_one {n : ℕ} {D : Digraph (Fin n)} (hD : D.IsLoopless)
    (hcard : ∀ i, (inNeighbors D i).card ≤ 1) (u v : Fin n) :
    (extendedGraph D).Adj u v ↔ D.Adj u v ∨ D.Adj v u := by
  rw [extendedGraph_adj_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨hne, h1 | h2 | ⟨w, hw1, hw2⟩⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · have hu : u ∈ inNeighbors D w := (mem_inNeighbors D w u).mpr hw1
      have hv : v ∈ inNeighbors D w := (mem_inNeighbors D w v).mpr hw2
      have hEq : u = v := Finset.card_le_one_iff.mp (hcard w) hu hv
      exact (hne hEq).elim
  · rintro (h1 | h2)
    · exact ⟨hD.ne_of_adj h1, Or.inl h1⟩
    · exact ⟨(hD.ne_of_adj h2).symm, Or.inr (Or.inl h2)⟩

private abbrev EdgeKeyType : Type := ℝ ×ₗ (ℕ ×ₗ ℕ)

private def edgeKey {n : ℕ} (rtt : Fin n → Fin n → ℝ) (u v : Fin n) : EdgeKeyType :=
  toLex (rtt u v, toLex (min u.val v.val, max u.val v.val))

private lemma edgeKey_comm {n : ℕ} (rtt : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, rtt i j = rtt j i) (u v : Fin n) :
    edgeKey rtt u v = edgeKey rtt v u := by
  simp only [edgeKey, hsymm u v, min_comm, max_comm]

private lemma rtt_le_of_edgeKey_le {n : ℕ} {rtt : Fin n → Fin n → ℝ} {u v u' v' : Fin n}
    (h : edgeKey rtt u v ≤ edgeKey rtt u' v') :
    rtt u v ≤ rtt u' v' :=
  (Prod.Lex.le_iff.mp h).elim le_of_lt fun h1 ↦ le_of_eq h1.1

private lemma eq_or_swap_of_edgeKey_eq {n : ℕ} {rtt : Fin n → Fin n → ℝ} {u v u' v' : Fin n}
    (h : edgeKey rtt u v = edgeKey rtt u' v') :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  have h1 : ofLex (ofLex (edgeKey rtt u v)).2 = ofLex (ofLex (edgeKey rtt u' v')).2 := by
    rw [h]
  have hmin : min u.val v.val = min u'.val v'.val := congrArg Prod.fst h1
  have hmax : max u.val v.val = max u'.val v'.val := congrArg Prod.snd h1
  have hval : (u.val = u'.val ∧ v.val = v'.val) ∨ (u.val = v'.val ∧ v.val = u'.val) := by
    omega
  rcases hval with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact Or.inl ⟨Fin.ext hu, Fin.ext hv⟩
  · exact Or.inr ⟨Fin.ext hu, Fin.ext hv⟩

private lemma univ_erase_nonempty {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (Finset.univ.erase i).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, Ne, Finset.erase_eq_empty_iff]
  intro h
  have hcard : (Finset.univ : Finset (Fin n)).card ≤ 1 := by
    rcases h with h | h <;> simp [h]
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  omega

private noncomputable def nearestChoice {n : ℕ} (hn : 2 ≤ n) (rtt : Fin n → Fin n → ℝ)
    (i : Fin n) : Fin n :=
  (Finset.exists_min_image (Finset.univ.erase i) (fun j ↦ edgeKey rtt j i)
    (univ_erase_nonempty hn i)).choose

private lemma nearestChoice_ne_self {n : ℕ} (hn : 2 ≤ n) (rtt : Fin n → Fin n → ℝ) (i : Fin n) :
    nearestChoice hn rtt i ≠ i := by
  have hspec :=
    (Finset.exists_min_image (Finset.univ.erase i) (fun j ↦ edgeKey rtt j i)
      (univ_erase_nonempty hn i)).choose_spec
  exact (Finset.mem_erase.mp hspec.1).1

private lemma edgeKey_nearestChoice_le {n : ℕ} (hn : 2 ≤ n) (rtt : Fin n → Fin n → ℝ)
    (i u : Fin n) (hu : u ≠ i) :
    edgeKey rtt (nearestChoice hn rtt i) i ≤ edgeKey rtt u i := by
  have hspec :=
    (Finset.exists_min_image (Finset.univ.erase i) (fun j ↦ edgeKey rtt j i)
      (univ_erase_nonempty hn i)).choose_spec
  exact hspec.2 u (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩)

private lemma edgeKey_nearestChoice_comp_lt {n : ℕ} (hn : 2 ≤ n) (rtt : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, rtt i j = rtt j i) (i : Fin n)
    (hne : nearestChoice hn rtt (nearestChoice hn rtt i) ≠ i) :
    edgeKey rtt (nearestChoice hn rtt (nearestChoice hn rtt i)) (nearestChoice hn rtt i) <
      edgeKey rtt (nearestChoice hn rtt i) i := by
  set f := nearestChoice hn rtt
  have hle : edgeKey rtt (f (f i)) (f i) ≤ edgeKey rtt (f i) i := by
    rw [edgeKey_comm rtt hsymm (f i) i]
    exact edgeKey_nearestChoice_le hn rtt (f i) i (nearestChoice_ne_self hn rtt i).symm
  refine lt_of_le_of_ne hle fun hEq ↦ ?_
  rw [edgeKey_comm rtt hsymm (f i) i] at hEq
  rcases eq_or_swap_of_edgeKey_eq hEq with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hne h1
  · exact nearestChoice_ne_self hn rtt (f i) h1

private noncomputable def edgeRank {n : ℕ} (hn : 2 ≤ n) (rtt : Fin n → Fin n → ℝ)
    (i : Fin n) : ℕ :=
  let f := nearestChoice hn rtt
  (Finset.univ.filter fun j : Fin n ↦ edgeKey rtt (f j) j < edgeKey rtt (f i) i).card

private lemma edgeRank_lt_of_ne {n : ℕ} (hn : 2 ≤ n) (rtt : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, rtt i j = rtt j i) (i : Fin n)
    (hne : nearestChoice hn rtt (nearestChoice hn rtt i) ≠ i) :
    edgeRank hn rtt (nearestChoice hn rtt i) < edgeRank hn rtt i := by
  dsimp [edgeRank]
  set f := nearestChoice hn rtt
  have hlt : edgeKey rtt (f (f i)) (f i) < edgeKey rtt (f i) i :=
    edgeKey_nearestChoice_comp_lt hn rtt hsymm i hne
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨f i, by simp [hlt], by simp⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_trans hj hlt

private noncomputable def twoColorFn {n : ℕ} (hn : 2 ≤ n) (rtt : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, rtt i j = rtt j i) (i : Fin n) : Fin 2 :=
  if h : nearestChoice hn rtt (nearestChoice hn rtt i) = i then
    if i < nearestChoice hn rtt i then 0 else 1
  else
    1 - twoColorFn hn rtt hsymm (nearestChoice hn rtt i)
termination_by edgeRank hn rtt i
decreasing_by exact edgeRank_lt_of_ne hn rtt hsymm i h

private lemma twoColorFn_ne_nearestChoice {n : ℕ} (hn : 2 ≤ n) (rtt : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, rtt i j = rtt j i) (i : Fin n) :
    twoColorFn hn rtt hsymm i ≠ twoColorFn hn rtt hsymm (nearestChoice hn rtt i) := by
  set f := nearestChoice hn rtt
  by_cases h : f (f i) = i
  · have hf : f (f (f i)) = f i := congrArg f h
    have hci : twoColorFn hn rtt hsymm i = if i < f i then 0 else 1 := by
      rw [twoColorFn]
      exact dite_eq_left_of_eq_true (eq_true h)
    have hcfi : twoColorFn hn rtt hsymm (f i) = if f i < i then 0 else 1 := by
      rw [twoColorFn]
      change
        (if h' : f (f (f i)) = f i then if f i < f (f i) then 0 else 1
          else 1 - twoColorFn hn rtt hsymm (f (f i))) =
          if f i < i then 0 else 1
      rw [dite_eq_left_of_eq_true (eq_true hf), h]
    rw [hci, hcfi]
    have hne : f i ≠ i := nearestChoice_ne_self hn rtt i
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot : ¬ i < f i := not_lt.mpr hlt.le
      simp [hlt, hnot]
    · have hnot : ¬ f i < i := not_lt.mpr hgt.le
      simp [hgt, hnot]
  · have hci : twoColorFn hn rtt hsymm i = 1 - twoColorFn hn rtt hsymm (f i) := by
      rw [twoColorFn]
      exact dite_eq_right_of_eq_false (eq_false h)
    rw [hci]
    generalize twoColorFn hn rtt hsymm (f i) = c
    fin_cases c <;> decide

/-- For any symmetric round-trip time matrix `rtt : Fin n → Fin n → ℝ` on `n ≥ 2` nodes, there
exists a loopless `1`-nearest-neighbor directed graph `D` (where every node selects a single
distinct incoming neighbor of minimum round-trip time) whose extended graph `extendedGraph D` has
chromatic number `2`. -/
theorem exists_two_colorable_one_nearestNeighbor {n : ℕ} (hn : 2 ≤ n)
    (rtt : Fin n → Fin n → ℝ) (hsymm : ∀ i j, rtt i j = rtt j i) :
    ∃ D : Digraph (Fin n),
      D.IsLoopless ∧
        (∀ i : Fin n,
          (inNeighbors D i).card = 1 ∧
            ∀ t : Fin n, D.Adj t i → ∀ u : Fin n, u ≠ i → rtt t i ≤ rtt u i) ∧
        (extendedGraph D).chromaticNumber = 2 := by
  let f := nearestChoice hn rtt
  let D : Digraph (Fin n) := ⟨fun t i ↦ t = f i⟩
  have hD : D.IsLoopless := by
    rw [Digraph.isLoopless_iff]
    intro i hi
    exact nearestChoice_ne_self hn rtt i hi.symm
  have hin : ∀ i : Fin n, inNeighbors D i = {f i} := fun i ↦ by
    ext t
    simp [D]
  have hcard : ∀ i : Fin n, (inNeighbors D i).card = 1 := fun i ↦ by
    rw [hin i, Finset.card_singleton]
  refine ⟨D, hD, ?_, ?_⟩
  · intro i
    refine ⟨hcard i, ?_⟩
    rintro t rfl u hu
    exact rtt_le_of_edgeKey_le (edgeKey_nearestChoice_le hn rtt i u hu)
  · have hcard1 : ∀ i, (inNeighbors D i).card ≤ 1 := fun i ↦ (hcard i).le
    let C : (extendedGraph D).Coloring (Fin 2) :=
      SimpleGraph.Coloring.mk (twoColorFn hn rtt hsymm) fun {u v} hadj ↦ by
        rw [extendedGraph_adj_iff_of_card_le_one hD hcard1] at hadj
        rcases hadj with hu | hv
        · change u = f v at hu
          subst hu
          exact (twoColorFn_ne_nearestChoice hn rtt hsymm v).symm
        · change v = f u at hv
          subst hv
          exact twoColorFn_ne_nearestChoice hn rtt hsymm u
    have hle : (extendedGraph D).chromaticNumber ≤ (2 : ℕ) :=
      SimpleGraph.Colorable.chromaticNumber_le ⟨C⟩
    have hge : (2 : ℕ∞) ≤ (extendedGraph D).chromaticNumber :=
      le_chromaticNumber_extendedGraph (k := 2) hD hcard (by omega) (by omega)
    exact le_antisymm hle hge

/-! ### `(k + 1)`-Coloring Binary Code Combinatorics -/

/-- For a `(k + 1)`-coloring `C : (extendedGraph D).Coloring (Option (Fin k))` (where `some j`
represents uncoded file `j : Fin k` and `none` represents the coded color), `presentFiles D C i r`
is the set of uncoded file indices assigned by `C` to nodes in `(closedInNeighborhood D r).erase i`.
-/
noncomputable def presentFiles {n k : ℕ} (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) (i r : Fin n) : Finset (Fin k) :=
  Finset.univ.filter fun j : Fin k ↦ ∃ u ∈ (closedInNeighborhood D r).erase i, C u = some j

/-- Unfolding equation for `presentFiles`. -/
theorem presentFiles_def {n k : ℕ} (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) (i r : Fin n) :
    presentFiles D C i r =
      Finset.univ.filter fun j : Fin k ↦ ∃ u ∈ (closedInNeighborhood D r).erase i, C u = some j :=
  by rfl

/-- Membership characterization for `presentFiles`. -/
@[simp, grind =]
theorem mem_presentFiles {n k : ℕ} (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) (i r : Fin n) (j : Fin k) :
    j ∈ presentFiles D C i r ↔ ∃ u ∈ (closedInNeighborhood D r).erase i, C u = some j := by
  simp [presentFiles]

/-- The set of file indices in `Fin k` that are not stored uncoded at any node of
`(closedInNeighborhood D r).erase i`. -/
noncomputable def missingFileSet {n k : ℕ} (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) (i r : Fin n) : Finset (Fin k) :=
  Finset.univ \ presentFiles D C i r

/-- Unfolding equation for `missingFileSet`. -/
theorem missingFileSet_def {n k : ℕ} (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) (i r : Fin n) :
    missingFileSet D C i r = Finset.univ \ presentFiles D C i r := by
  rfl

/-- Membership characterization for `missingFileSet`. -/
@[simp, grind =]
theorem mem_missingFileSet {n k : ℕ} (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) (i r : Fin n) (j : Fin k) :
    j ∈ missingFileSet D C i r ↔ ∀ u ∈ (closedInNeighborhood D r).erase i, C u ≠ some j := by
  simp [missingFileSet]

/-- If `D` is loopless and every node has `k - 1` incoming neighbors (with `1 ≤ k`), node `i` has
the coded color `C i = none`, and `r ∈ insert i (receiveNodes D i)`, then there is a unique file
index `j : Fin k` missing from `(closedInNeighborhood D r).erase i`. -/
theorem existsUnique_mem_missingFileSet {n k : ℕ} {D : Digraph (Fin n)}
    (C : (extendedGraph D).Coloring (Option (Fin k))) (hD : D.IsLoopless)
    (hcard : ∀ w, (inNeighbors D w).card = k - 1) (hk : 1 ≤ k) {i r : Fin n}
    (hi : C i = none) (hir : r ∈ insert i (receiveNodes D i)) :
    ∃! j : Fin k, j ∈ missingFileSet D C i r := by
  have hi_mem : i ∈ closedInNeighborhood D r := (mem_insert_receiveNodes_iff D i r).mp hir
  let S : Finset (Fin n) := (closedInNeighborhood D r).erase i
  have hScard : S.card = k - 1 := by
    rw [Finset.card_erase_of_mem hi_mem, card_closedInNeighborhood hD, hcard r,
      Nat.add_sub_cancel]
  let j0 : Fin k := ⟨0, hk⟩
  let g : Fin n → Fin k := fun u ↦ (C u).getD j0
  have hg_some : ∀ u ∈ S, C u = some (g u) := by
    intro u hu
    have hu_ne : u ≠ i := (Finset.mem_erase.mp hu).1
    have hu_mem : u ∈ closedInNeighborhood D r := (Finset.mem_erase.mp hu).2
    have hadj : (extendedGraph D).Adj u i :=
      isClique_closedInNeighborhood D r hu_mem hi_mem hu_ne
    have hCu_ne : C u ≠ none := by
      rw [← hi]
      exact C.valid hadj
    cases hCu : C u with
    | none => exact (hCu_ne hCu).elim
    | some val => simp [g, hCu]
  have hpresent_eq : presentFiles D C i r = S.image g := by
    ext j
    simp only [mem_presentFiles, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, hCu⟩
      refine ⟨u, hu, ?_⟩
      have hEq : some (g u) = some j := (hg_some u hu).symm.trans hCu
      exact Option.some.inj hEq
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, hg_some u hu⟩
  have hinj : Set.InjOn g S := by
    intro u hu v hv huv
    by_contra hne
    have hadj : (extendedGraph D).Adj u v :=
      isClique_closedInNeighborhood D r (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hv).2 hne
    apply C.valid hadj
    rw [hg_some u hu, hg_some v hv, huv]
  have hcard_present : (presentFiles D C i r).card = k - 1 := by
    rw [hpresent_eq, Finset.card_image_of_injOn hinj, hScard]
  have hcard_missing : (missingFileSet D C i r).card = 1 := by
    rw [missingFileSet_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hcard_present]
    omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard_missing
  refine ⟨j, ?_, ?_⟩
  · rw [hj]
    exact Finset.mem_singleton_self j
  · intro j' hj'
    rw [hj, Finset.mem_singleton] at hj'
    exact hj'

/-- The missing file index of a node `r` with respect to a coded node `i` under a `(k + 1)`-coloring
`C : (extendedGraph D).Coloring (Option (Fin k))`. -/
noncomputable def missingFile {n k : ℕ} [NeZero k] (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) (i r : Fin n) : Fin k :=
  if h : (missingFileSet D C i r).Nonempty then (missingFileSet D C i r).min' h else 0

/-- Unfolding equation for `missingFile`. -/
theorem missingFile_def {n k : ℕ} [NeZero k] (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) (i r : Fin n) :
    missingFile D C i r =
      if h : (missingFileSet D C i r).Nonempty then (missingFileSet D C i r).min' h else 0 := by
  rfl

/-- When `D` is loopless and `(k - 1)`-in-regular, `i` has color `none`, and
`r ∈ insert i (receiveNodes D i)`, `missingFile D C i r` belongs to `missingFileSet D C i r`. -/
theorem missingFile_mem_missingFileSet {n k : ℕ} [NeZero k] {D : Digraph (Fin n)}
    (C : (extendedGraph D).Coloring (Option (Fin k))) (hD : D.IsLoopless)
    (hcard : ∀ w, (inNeighbors D w).card = k - 1) {i r : Fin n}
    (hi : C i = none) (hir : r ∈ insert i (receiveNodes D i)) :
    missingFile D C i r ∈ missingFileSet D C i r := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  obtain ⟨j, hj, _⟩ := existsUnique_mem_missingFileSet C hD hcard hk hi hir
  have hne : (missingFileSet D C i r).Nonempty := ⟨j, hj⟩
  rw [missingFile_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.min'_mem _ hne

/-- Under the hypotheses of `missingFile_mem_missingFileSet`, a file index belongs to
`missingFileSet D C i r` if and only if it equals `missingFile D C i r`. -/
theorem mem_missingFileSet_iff_eq_missingFile {n k : ℕ} [NeZero k] {D : Digraph (Fin n)}
    (C : (extendedGraph D).Coloring (Option (Fin k))) (hD : D.IsLoopless)
    (hcard : ∀ w, (inNeighbors D w).card = k - 1) {i r : Fin n}
    (hi : C i = none) (hir : r ∈ insert i (receiveNodes D i)) (j : Fin k) :
    j ∈ missingFileSet D C i r ↔ j = missingFile D C i r := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hmem := missingFile_mem_missingFileSet C hD hcard hi hir
  obtain ⟨j₀, _, huniq⟩ := existsUnique_mem_missingFileSet C hD hcard hk hi hir
  refine ⟨fun hj ↦ (huniq j hj).trans (huniq _ hmem).symm, ?_⟩
  rintro rfl
  exact hmem

/-- When `D` is loopless and `(k - 1)`-in-regular, `i` has color `none`, and
`r ∈ insert i (receiveNodes D i)`, every file index `j ≠ missingFile D C i r` is stored uncoded at
some node `u ∈ (closedInNeighborhood D r).erase i`. -/
theorem exists_node_color_eq_some_of_ne_missingFile {n k : ℕ} [NeZero k] {D : Digraph (Fin n)}
    (C : (extendedGraph D).Coloring (Option (Fin k))) (hD : D.IsLoopless)
    (hcard : ∀ w, (inNeighbors D w).card = k - 1) {i r : Fin n}
    (hi : C i = none) (hir : r ∈ insert i (receiveNodes D i))
    {j : Fin k} (hj : j ≠ missingFile D C i r) :
    ∃ u ∈ (closedInNeighborhood D r).erase i, C u = some j := by
  by_contra hnot
  push Not at hnot
  have hmem : j ∈ missingFileSet D C i r := (mem_missingFileSet D C i r j).mpr hnot
  exact hj ((mem_missingFileSet_iff_eq_missingFile C hD hcard hi hir j).mp hmem)

/-- The set of missing file indices summed (XORed) at a coded node `i` in the binary index-coding
scheme. -/
noncomputable def codedFileIndices {n k : ℕ} [NeZero k] (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) (i : Fin n) : Finset (Fin k) :=
  (insert i (receiveNodes D i)).image (missingFile D C i)

/-- Unfolding equation for `codedFileIndices`. -/
theorem codedFileIndices_def {n k : ℕ} [NeZero k] (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) (i : Fin n) :
    codedFileIndices D C i = (insert i (receiveNodes D i)).image (missingFile D C i) := by
  rfl

/-- Membership characterization for `codedFileIndices`. -/
@[simp, grind =]
theorem mem_codedFileIndices {n k : ℕ} [NeZero k] (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) (i : Fin n) (j : Fin k) :
    j ∈ codedFileIndices D C i ↔ ∃ r ∈ insert i (receiveNodes D i), missingFile D C i r = j :=
  Finset.mem_image

/-- For every `r ∈ insert i (receiveNodes D i)`, the missing file `missingFile D C i r` belongs to
the coded file index set `codedFileIndices D C i` stored at node `i`. -/
theorem missingFile_mem_codedFileIndices {n k : ℕ} [NeZero k] (D : Digraph (Fin n))
    (C : (extendedGraph D).Coloring (Option (Fin k))) {i r : Fin n}
    (hir : r ∈ insert i (receiveNodes D i)) :
    missingFile D C i r ∈ codedFileIndices D C i :=
  Finset.mem_image_of_mem (missingFile D C i) hir

/-- Under any `(k + 1)`-coloring `C : (extendedGraph D).Coloring (Option (Fin k))` of the extended
graph of a loopless `(k - 1)`-in-regular directed graph `D`, every node `r : Fin n` and requested
file `j : Fin k` satisfy one of two recovery cases:
- either `j` is available directly as an uncoded file at some node `u ∈ closedInNeighborhood D r`,
- or there is a coded node `t ∈ closedInNeighborhood D r` with `C t = none`,
  `r ∈ insert t (receiveNodes D t)`, and `missingFile D C t r = j`, such that every other file
  index `f ∈ (codedFileIndices D C t).erase j` in the XOR sum at `t` is available directly as an
  uncoded file at some node `u ∈ (closedInNeighborhood D r).erase t`. -/
theorem exists_uncoded_or_unique_coded_in_closedInNeighborhood {n k : ℕ} [NeZero k]
    {D : Digraph (Fin n)} (C : (extendedGraph D).Coloring (Option (Fin k))) (hD : D.IsLoopless)
    (hcard : ∀ w, (inNeighbors D w).card = k - 1) (r : Fin n) (j : Fin k) :
    (∃ u ∈ closedInNeighborhood D r, C u = some j) ∨
      (∃ t ∈ closedInNeighborhood D r,
        C t = none ∧
          r ∈ insert t (receiveNodes D t) ∧
          missingFile D C t r = j ∧
          ∀ f ∈ (codedFileIndices D C t).erase j,
            ∃ u ∈ (closedInNeighborhood D r).erase t, C u = some f) := by
  by_cases huncoded : ∃ u ∈ closedInNeighborhood D r, C u = some j
  · exact Or.inl huncoded
  · right
    push Not at huncoded
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
    have hex_none : ∃ t ∈ closedInNeighborhood D r, C t = none := by
      by_contra hno_none
      push Not at hno_none
      let g : Fin n → Fin k := fun u ↦ (C u).getD 0
      have hg_some : ∀ u ∈ closedInNeighborhood D r, C u = some (g u) := by
        intro u hu
        cases hCu : C u with
        | none => exact (hno_none u hu hCu).elim
        | some val => simp [g, hCu]
      have hsub : (closedInNeighborhood D r).image g ⊆ Finset.univ.erase j := by
        intro f hf
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hf
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hEq
        apply huncoded u hu
        rw [hg_some u hu, hEq]
      have hinj : Set.InjOn g (closedInNeighborhood D r) := by
        intro u hu v hv huv
        by_contra hne
        apply C.valid (isClique_closedInNeighborhood D r hu hv hne)
        rw [hg_some u hu, hg_some v hv, huv]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, card_closedInNeighborhood hD, hcard r,
        Nat.sub_add_cancel hk, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin] at hle
      omega
    obtain ⟨t, ht_mem, ht_none⟩ := hex_none
    have htr : r ∈ insert t (receiveNodes D t) :=
      (mem_insert_receiveNodes_iff D t r).mpr ht_mem
    have hj_missing : j ∈ missingFileSet D C t r := by
      rw [mem_missingFileSet]
      intro u hu
      exact huncoded u (Finset.mem_erase.mp hu).2
    have hmissing_eq : missingFile D C t r = j :=
      ((mem_missingFileSet_iff_eq_missingFile C hD hcard ht_none htr j).mp hj_missing).symm
    refine ⟨t, ht_mem, ht_none, htr, hmissing_eq, ?_⟩
    intro f hf
    have hf_ne : f ≠ missingFile D C t r := by
      rw [hmissing_eq]
      exact (Finset.mem_erase.mp hf).1
    exact exists_node_color_eq_some_of_ne_missingFile C hD hcard ht_none htr hf_ne

end Papers.arxiv_2405_06641
