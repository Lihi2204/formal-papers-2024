module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gangli Liu, "Solving the all pairs shortest
   path problem after minor update of a large dense graph", arXiv:2412.15122,
   https://arxiv.org/abs/2412.15122. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.ShortestPaths.FloydWarshall
public import Mathlib.Data.Finset.Max

import Mathlib.Data.List.FinRange

/-!
# Core Graph Operations and Shortest-Path Foundations

This module defines the graph update operations from Table 1 (`main.tex:157-188`) of Gangli Liu,
*"Solving the all pairs shortest path problem after minor update of a large dense graph"*
(`arXiv:2412.15122`), built directly on top of the canonical tropical shortest-path framework
`Cslib.Algorithms.ShortestPaths` (`MinTropical R` weight matrices, `walkWeight`, `NoNegCycle`,
`IsShortestDistances`, and `fwStep`).

In `MinTropical R` (where `R` has `LinearOrderedAddCommMonoidWithTop`, covering `ℝ≥0∞`,
`WithTop ℝ`, `ℕ∞`, and `WithTop ℤ`):
- `W i j` is the directed edge weight `d(i, j)` (`0 = trop ⊤` represents an absent edge `∞`,
  and `1 = trop 0` represents weight `0`);
- tropical product `a * b` corresponds to weight addition `untrop a + untrop b`;
- tropical sum `a + b` corresponds to weight minimum `min (untrop a) (untrop b)`;
- the order `≤` agrees with the standard order on `R` (`untrop a ≤ untrop b ↔ a ≤ b`).

## Main definitions

* `Papers.arxiv_2412_15122.prefixSubgraph`: the induced subgraph `G_{[1,m]}` on the first `m`
  nodes.
* `Papers.arxiv_2412_15122.addNodeGraph`: the extended graph `G + p` with one new vertex.
* `Papers.arxiv_2412_15122.removeNodeGraph`: the induced subgraph `G - G_k` with vertex `k`
  removed.
* `Papers.arxiv_2412_15122.modifyEdgeGraph`,
  `Papers.arxiv_2412_15122.modifyUndirectedEdgeGraph`: single-edge weight update `G'`.
* `Papers.arxiv_2412_15122.inducedSubmatrix`: the `K × K` weight matrix induced by a list of
  vertices.
* `Papers.arxiv_2412_15122.apspFloydWarshall`, `Papers.arxiv_2412_15122.apspFin`: computable
  Floyd–Warshall APSP matrices via `Cslib.Algorithms.ShortestPaths.fwStep`.
* `Papers.arxiv_2412_15122.optionRemoveEquiv`: canonical equivalence `Option {v // v ≠ k} ≃ V`.

## Main results

* `Papers.arxiv_2412_15122.noNegCycle_of_nonneg`: non-negative edge weights imply `NoNegCycle`.
* `Papers.arxiv_2412_15122.noNegCycle_submatrix_fun`: induced subgraphs preserve `NoNegCycle`.
* `Papers.arxiv_2412_15122.diag_eq_one_of_isShortestDistances`: `SPD(i, i | G) = 0`.
* `Papers.arxiv_2412_15122.exists_nodup_walk_eq_of_isShortestDistances`: attainment of finite
  shortest distances by simple walks.
* `Papers.arxiv_2412_15122.triangle_of_isShortestDistances`: the triangle inequality for shortest
  distances.
* `Papers.arxiv_2412_15122.le_submatrix_of_isShortestDistances`: subgraph monotonicity of
  shortest distances.
-/

public section

open Cslib.Algorithms.ShortestPaths MinTropical

namespace Papers.arxiv_2412_15122

section GraphOps

variable {V α : Type*}

/-- The induced subgraph `G_{[1,m]}` composed of the first `m` nodes of a weighted graph `W` on
`Fin N` (Table 1, `main.tex:162`). -/
def prefixSubgraph {N : ℕ} (W : Matrix (Fin N) (Fin N) α) (m : ℕ) (hm : m ≤ N) :
    Matrix (Fin m) (Fin m) α :=
  W.submatrix (Fin.castLE hm) (Fin.castLE hm)

@[simp]
theorem prefixSubgraph_apply {N : ℕ} (W : Matrix (Fin N) (Fin N) α) (m : ℕ) (hm : m ≤ N)
    (i j : Fin m) :
    prefixSubgraph W m hm i j = W (Fin.castLE hm i) (Fin.castLE hm j) := by
  simp [prefixSubgraph]

/-- Restricting `G_{[1,n+1]}` to its first `n` vertices recovers `G_{[1,n]}`. -/
theorem prefixSubgraph_castSucc {N n : ℕ} (W : Matrix (Fin N) (Fin N) α) (hn : n < N) :
    (prefixSubgraph W (n + 1) hn).submatrix Fin.castSucc Fin.castSucc =
      prefixSubgraph W n hn.le := by
  ext i j
  simp [prefixSubgraph]

/-- The extended graph `G + p` obtained by adjoining a fresh vertex `none` (representing `p ∉ G`)
to a weighted graph `W` on `V`, with outgoing weights `outW`, incoming weights `inW`, and
self-loop weight `selfW` (Table 1, `main.tex:165`). -/
def addNodeGraph (W : Matrix V V α) (outW inW : V → α) (selfW : α) :
    Matrix (Option V) (Option V) α :=
  fun u v ↦ match u, v with
    | none, none => selfW
    | none, some j => outW j
    | some i, none => inW i
    | some i, some j => W i j

@[simp]
theorem addNodeGraph_none_none (W : Matrix V V α) (outW inW : V → α) (selfW : α) :
    addNodeGraph W outW inW selfW none none = selfW := by
  simp [addNodeGraph]

@[simp]
theorem addNodeGraph_none_some (W : Matrix V V α) (outW inW : V → α) (selfW : α) (j : V) :
    addNodeGraph W outW inW selfW none (some j) = outW j := by
  simp [addNodeGraph]

@[simp]
theorem addNodeGraph_some_none (W : Matrix V V α) (outW inW : V → α) (selfW : α) (i : V) :
    addNodeGraph W outW inW selfW (some i) none = inW i := by
  simp [addNodeGraph]

@[simp]
theorem addNodeGraph_some_some (W : Matrix V V α) (outW inW : V → α) (selfW : α) (i j : V) :
    addNodeGraph W outW inW selfW (some i) (some j) = W i j := by
  simp [addNodeGraph]

@[simp]
theorem addNodeGraph_submatrix_some (W : Matrix V V α) (outW inW : V → α) (selfW : α) :
    (addNodeGraph W outW inW selfW).submatrix some some = W := by
  ext i j
  simp [addNodeGraph]

/-- The induced subgraph `G - G_k` obtained by removing vertex `k` from `W`
(Table 1, `main.tex:167`). -/
def removeNodeGraph (W : Matrix V V α) (k : V) :
    Matrix {v : V // v ≠ k} {v : V // v ≠ k} α :=
  W.submatrix Subtype.val Subtype.val

@[simp]
theorem removeNodeGraph_apply (W : Matrix V V α) (k : V) (i j : {v : V // v ≠ k}) :
    removeNodeGraph W k i j = W i.1 j.1 := by
  simp [removeNodeGraph]

/-- The graph `G'` obtained from `W` by modifying the weight of the single directed edge `(u, v)`
to `w` (Table 1, `main.tex:169`; Section 3.3, `main.tex:543-574`). -/
def modifyEdgeGraph [DecidableEq V] (W : Matrix V V α) (u v : V) (w : α) :
    Matrix V V α :=
  fun i j ↦ if i = u ∧ j = v then w else W i j

@[simp]
theorem modifyEdgeGraph_apply_eq [DecidableEq V] (W : Matrix V V α) (u v : V) (w : α) :
    modifyEdgeGraph W u v w u v = w := by
  simp [modifyEdgeGraph]

theorem modifyEdgeGraph_apply_ne [DecidableEq V] (W : Matrix V V α) {u v i j : V} (w : α)
    (h : ¬ (i = u ∧ j = v)) :
    modifyEdgeGraph W u v w i j = W i j := by
  simp [modifyEdgeGraph, h]

/-- Removing the tail `u` of the modified edge `(u, v)` yields the same subgraph as in `G`. -/
theorem removeNodeGraph_modifyEdgeGraph_left [DecidableEq V] (W : Matrix V V α)
    (u v : V) (w : α) :
    removeNodeGraph (modifyEdgeGraph W u v w) u = removeNodeGraph W u := by
  ext i j
  exact modifyEdgeGraph_apply_ne W w (fun h ↦ i.2 h.1)

/-- Removing the head `v` of the modified edge `(u, v)` yields the same subgraph as in `G`. -/
theorem removeNodeGraph_modifyEdgeGraph_right [DecidableEq V] (W : Matrix V V α)
    (u v : V) (w : α) :
    removeNodeGraph (modifyEdgeGraph W u v w) v = removeNodeGraph W v := by
  ext i j
  exact modifyEdgeGraph_apply_ne W w (fun h ↦ j.2 h.2)

/-- The graph `G'` obtained from `W` by modifying the weight of an undirected edge `{u, v}`
(updating both `(u, v)` and `(v, u)` to `w`). -/
def modifyUndirectedEdgeGraph [DecidableEq V] (W : Matrix V V α) (u v : V) (w : α) :
    Matrix V V α :=
  fun i j ↦ if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then w else W i j

/-- Entry of `modifyUndirectedEdgeGraph` on an endpoint pair `(u, v)` or `(v, u)`. -/
theorem modifyUndirectedEdgeGraph_apply_of_mem [DecidableEq V] (W : Matrix V V α)
    {u v i j : V} (w : α) (h : (i = u ∧ j = v) ∨ (i = v ∧ j = u)) :
    modifyUndirectedEdgeGraph W u v w i j = w := by
  simp [modifyUndirectedEdgeGraph, h]

/-- Entry of `modifyUndirectedEdgeGraph` away from `{u, v}`. -/
theorem modifyUndirectedEdgeGraph_apply_ne [DecidableEq V] (W : Matrix V V α)
    {u v i j : V} (w : α) (h : ¬ ((i = u ∧ j = v) ∨ (i = v ∧ j = u))) :
    modifyUndirectedEdgeGraph W u v w i j = W i j := by
  simp [modifyUndirectedEdgeGraph, h]

/-- Removing endpoint `u` of an updated undirected edge `{u, v}` yields the same subgraph. -/
theorem removeNodeGraph_modifyUndirectedEdgeGraph_left [DecidableEq V] (W : Matrix V V α)
    (u v : V) (w : α) :
    removeNodeGraph (modifyUndirectedEdgeGraph W u v w) u = removeNodeGraph W u := by
  ext i j
  simp only [removeNodeGraph_apply, modifyUndirectedEdgeGraph]
  have hne : ¬ ((i.1 = u ∧ j.1 = v) ∨ (i.1 = v ∧ j.1 = u)) := by
    rintro (⟨hi, _⟩ | ⟨_, hj⟩)
    · exact i.2 hi
    · exact j.2 hj
  simp [hne]

/-- Removing endpoint `v` of an updated undirected edge `{u, v}` yields the same subgraph. -/
theorem removeNodeGraph_modifyUndirectedEdgeGraph_right [DecidableEq V] (W : Matrix V V α)
    (u v : V) (w : α) :
    removeNodeGraph (modifyUndirectedEdgeGraph W u v w) v = removeNodeGraph W v := by
  ext i j
  simp only [removeNodeGraph_apply, modifyUndirectedEdgeGraph]
  have hne : ¬ ((i.1 = u ∧ j.1 = v) ∨ (i.1 = v ∧ j.1 = u)) := by
    rintro (⟨_, hj⟩ | ⟨hi, _⟩)
    · exact j.2 hj
    · exact i.2 hi
  simp [hne]

/-- The `L.length × L.length` weight submatrix induced by a vertex list `L`
(used as `small_matrix` in Algorithm 7, `main.tex:609-614`). -/
def inducedSubmatrix (W : Matrix V V α) (L : List V) :
    Matrix (Fin L.length) (Fin L.length) α :=
  W.submatrix (fun a ↦ L[a]) (fun b ↦ L[b])

@[simp]
theorem inducedSubmatrix_apply (W : Matrix V V α) (L : List V) (a b : Fin L.length) :
    inducedSubmatrix W L a b = W L[a] L[b] := by
  simp [inducedSubmatrix]

/-- Canonical equivalence between `Option {v : V // v ≠ k}` (the graph `(G - G_k) + G_k`)
and `V`, sending `none` to `k` and `some v` to `v.1`. -/
def optionRemoveEquiv [DecidableEq V] (k : V) : Option {v : V // v ≠ k} ≃ V where
  toFun
    | none => k
    | some v => v.1
  invFun v := if h : v = k then none else some ⟨v, h⟩
  left_inv
    | none => by simp
    | some v => by simp [v.2]
  right_inv v := by
    by_cases h : v = k
    · simp [h]
    · simp [h]

@[simp]
theorem optionRemoveEquiv_none [DecidableEq V] (k : V) :
    optionRemoveEquiv k none = k := by
  simp [optionRemoveEquiv]

@[simp]
theorem optionRemoveEquiv_some [DecidableEq V] (k : V) (v : {v : V // v ≠ k}) :
    optionRemoveEquiv k (some v) = v.1 := by
  simp [optionRemoveEquiv]

@[simp]
theorem optionRemoveEquiv_symm_self [DecidableEq V] (k : V) :
    (optionRemoveEquiv k).symm k = none := by
  simp [optionRemoveEquiv]

theorem optionRemoveEquiv_symm_of_ne [DecidableEq V] {k v : V} (hv : v ≠ k) :
    (optionRemoveEquiv k).symm v = some ⟨v, hv⟩ := by
  simp [optionRemoveEquiv, hv]

end GraphOps

section ShortestPathAPI

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {V U : Type*}

/-- Every walk in a graph with non-negative edge weights (`∀ i j, 1 ≤ W i j`) has non-negative
weight (`1 ≤ walkWeight W i l`). -/
theorem one_le_walkWeight_of_nonneg {W : Matrix V V (MinTropical R)} (hW : ∀ i j, 1 ≤ W i j) :
    ∀ (i : V) (l : List V), 1 ≤ walkWeight W i l
  | _, [] => by simp
  | i, v :: rest => by
    rw [walkWeight_cons]
    exact one_le_mul (hW i v) (one_le_walkWeight_of_nonneg hW v rest)

/-- Every graph with non-negative edge weights (`∀ i j, 1 ≤ W i j`, i.e., `0 ≤ untrop (W i j)`)
has no negative cycles. -/
theorem noNegCycle_of_nonneg {W : Matrix V V (MinTropical R)} (hW : ∀ i j, 1 ≤ W i j) :
    NoNegCycle W :=
  fun i l _ ↦ one_le_walkWeight_of_nonneg hW i l

/-- Pulling back a weight matrix along any map `e : U → V` preserves `NoNegCycle`. -/
theorem noNegCycle_submatrix_fun {W : Matrix V V (MinTropical R)} (hW : NoNegCycle W)
    (e : U → V) : NoNegCycle (W.submatrix e e) := by
  intro u l hl
  rw [walkWeight_submatrix]
  exact hW (e u) (l.map e) (by rw [List.getLastD_map, hl])

/-- Removing a vertex preserves `NoNegCycle`. -/
theorem noNegCycle_removeNodeGraph {W : Matrix V V (MinTropical R)} (hW : NoNegCycle W) (k : V) :
    NoNegCycle (removeNodeGraph W k) :=
  noNegCycle_submatrix_fun hW Subtype.val

/-- Every walk from `i` to `l.getLastD i` has weight at least `D i (l.getLastD i)`. -/
theorem le_walkWeight_of_isShortestDistances {W D : Matrix V V (MinTropical R)}
    (hD : IsShortestDistances W D) (i : V) (l : List V) :
    D i (l.getLastD i) ≤ walkWeight W i l :=
  (hD i (l.getLastD i)).1 ⟨l, rfl, rfl⟩

/-- Every shortest path distance is bounded above by the direct edge weight. -/
theorem le_edge_of_isShortestDistances {W D : Matrix V V (MinTropical R)}
    (hD : IsShortestDistances W D) (i j : V) :
    D i j ≤ W i j := by
  have h := le_walkWeight_of_isShortestDistances hD i [j]
  simpa only [List.getLastD_cons, List.getLastD_nil, walkWeight_cons, walkWeight_nil,
    mul_one] using h

/-- Under `NoNegCycle W`, every node's shortest path distance to itself is `1` (weight `0`,
Table 1, `main.tex:179`). -/
theorem diag_eq_one_of_isShortestDistances {W D : Matrix V V (MinTropical R)}
    (hW : NoNegCycle W) (hD : IsShortestDistances W D) (i : V) :
    D i i = 1 := by
  apply le_antisymm
  · have h := le_walkWeight_of_isShortestDistances hD i []
    simpa only [List.getLastD_nil, walkWeight_nil] using h
  · exact (hD i i).2 (by rintro _ ⟨l, hl, rfl⟩; exact hW i l hl)

/-- Computable Floyd–Warshall APSP matrix using a vertex list `verts` via
`Cslib.Algorithms.ShortestPaths.fwStep`. -/
def apspFloydWarshall [DecidableEq V] (verts : List V) (W : Matrix V V (MinTropical R)) :
    Matrix V V (MinTropical R) :=
  verts.foldl fwStep (withOneDiag W)

/-- Correctness of `apspFloydWarshall` (direct recall of
`Cslib.Algorithms.ShortestPaths.isShortestDistances_foldl_fwStep`). -/
theorem isShortestDistances_apspFloydWarshall [DecidableEq V] {W : Matrix V V (MinTropical R)}
    (hW : NoNegCycle W) {verts : List V} (hverts : ∀ v : V, v ∈ verts) :
    IsShortestDistances W (apspFloydWarshall verts W) :=
  isShortestDistances_foldl_fwStep hW hverts

/-- Computable Floyd–Warshall APSP matrix on `Fin n`. -/
def apspFin {n : ℕ} (W : Matrix (Fin n) (Fin n) (MinTropical R)) :
    Matrix (Fin n) (Fin n) (MinTropical R) :=
  apspFloydWarshall (List.finRange n) W

/-- Correctness of `apspFin`. -/
theorem isShortestDistances_apspFin {n : ℕ} {W : Matrix (Fin n) (Fin n) (MinTropical R)}
    (hW : NoNegCycle W) :
    IsShortestDistances W (apspFin W) :=
  isShortestDistances_apspFloydWarshall hW List.mem_finRange

/-- On a finite graph without negative cycles, every finite shortest distance is attained by a
simple (`Nodup`) walk. -/
theorem exists_nodup_walk_eq_of_isShortestDistances [Finite V]
    {W D : Matrix V V (MinTropical R)} (hW : NoNegCycle W) (hD : IsShortestDistances W D)
    (i j : V) :
    D i j = 0 ∨ ∃ l : List V, (i :: l).Nodup ∧ l.getLastD i = j ∧ walkWeight W i l = D i j := by
  classical
  have := Fintype.ofFinite V
  have hpow : IsShortestDistances W ((1 + W) ^ (Fintype.card V - 1)) :=
    isShortestDistances_one_add_pow hW le_rfl
  have heq : D = (1 + W) ^ (Fintype.card V - 1) := hD.unique hpow
  rcases exists_walk_of_one_add_pow W (Fintype.card V - 1) i j with h0 | ⟨l, _, hlast, hw⟩
  · exact Or.inl (heq ▸ h0)
  · obtain ⟨l', hnd, hlast', hw'⟩ := exists_nodup_walk hW i l
    refine Or.inr ⟨l', hnd, hlast'.trans hlast, le_antisymm ?_ ?_⟩
    · have hle : walkWeight W i l = D i j := hw.trans (congrFun (congrFun heq.symm i) j)
      exact hw'.trans hle.le
    · exact (hlast'.trans hlast) ▸ le_walkWeight_of_isShortestDistances hD i l'

/-- Triangle inequality for shortest path distances: `SPD(i, j) ≤ SPD(i, k) + SPD(k, j)`. -/
theorem triangle_of_isShortestDistances [Finite V] {W D : Matrix V V (MinTropical R)}
    (hW : NoNegCycle W) (hD : IsShortestDistances W D) (i k j : V) :
    D i j ≤ D i k * D k j := by
  rcases exists_nodup_walk_eq_of_isShortestDistances hW hD i k with h1 | ⟨l₁, _, hl₁, hw₁⟩
  · rw [h1, zero_mul]
    exact le_zero _
  rcases exists_nodup_walk_eq_of_isShortestDistances hW hD k j with h2 | ⟨l₂, _, hl₂, hw₂⟩
  · rw [h2, mul_zero]
    exact le_zero _
  have hwalk := le_walkWeight_of_isShortestDistances hD i (l₁ ++ l₂)
  rw [List.getLastD_append, hl₁, hl₂, walkWeight_append, hl₁, hw₁, hw₂] at hwalk
  exact hwalk

/-- Shortest distances in `W` are at most shortest distances in any pulled-back subgraph
`W.submatrix e e`. -/
theorem le_submatrix_of_isShortestDistances {W D : Matrix V V (MinTropical R)}
    {D' : Matrix U U (MinTropical R)} (e : U → V)
    (hD : IsShortestDistances W D) (hD' : IsShortestDistances (W.submatrix e e) D') (u v : U) :
    D (e u) (e v) ≤ D' u v := by
  refine (hD' u v).2 ?_
  rintro _ ⟨l, hl, rfl⟩
  rw [walkWeight_submatrix]
  have h := le_walkWeight_of_isShortestDistances hD (e u) (l.map e)
  rwa [List.getLastD_map, hl] at h

/-- Lifting a walk `l` in `V` whose vertices all lie in the image of `e : U → V` to a walk in `U`
of equal weight. -/
theorem exists_walk_lift {W : Matrix V V (MinTropical R)} {e : U → V}
    (u : U) (l : List V) (hmem : ∀ v ∈ l, ∃ x : U, e x = v) :
    ∃ l' : List U, l'.map e = l ∧ walkWeight (W.submatrix e e) u l' = walkWeight W (e u) l := by
  induction l generalizing u with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons v rest ih =>
    obtain ⟨x, rfl⟩ := hmem v List.mem_cons_self
    obtain ⟨l', hmap, hw⟩ := ih x (fun w hw' ↦ hmem w (List.mem_cons_of_mem _ hw'))
    exact ⟨x :: l', by simp [hmap], by simp [walkWeight_cons, hw]⟩

/-- The `Finset.min'` of the image of `untrop ∘ g` on a nonempty finset equals the `untrop` of
the tropical sum `∑ t ∈ s, g t`. -/
theorem min'_image_eq_untrop_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (g : ι → MinTropical R) :
    (s.image (fun t ↦ untrop (g t))).min' (Finset.image_nonempty.mpr hs) =
      untrop (∑ t ∈ s, g t) := by
  apply le_antisymm
  · obtain ⟨a, ha, hsum⟩ := exists_sum_eq hs g
    rw [hsum]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ha)
  · refine Finset.le_min' _ _ _ ?_
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨a, ha, rfl⟩
    exact untrop_le_iff.mpr (sum_le_of_mem g ha)

/-- Any weight matrix over a canonically ordered monoid with top (such as `ℝ≥0∞` or `ℕ∞`)
automatically satisfies `NoNegCycle`. -/
theorem noNegCycle_of_canonicallyOrdered [CanonicallyOrderedAdd R]
    {W : Matrix V V (MinTropical R)} :
    NoNegCycle W :=
  noNegCycle_of_nonneg (fun _ _ ↦ untrop_le_iff.mp zero_le)

end ShortestPathAPI

end Papers.arxiv_2412_15122
