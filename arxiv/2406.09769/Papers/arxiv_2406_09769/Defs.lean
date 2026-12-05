module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Linjian Ma, Matthew Fishman, Miles Stoudenmire, Edgar Solomonik,
   "Approximate Contraction of Arbitrary Tensor Networks with a Flexible and Efficient Density
   Matrix Algorithm", arXiv:2406.09769 (v1), https://arxiv.org/abs/2406.09769, DOI
   10.22331/q-2024-12-27-1580, Quantum 8, 1580 (2024). Original paper copyright (c) 2024 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Sym.Sym2

/-!
# Core Tensor Network, Cost Model, Contraction Tree, and Embedding Tree Definitions

Shared definitions and core structural API for `arXiv:2406.09769v1` (*"Approximate contraction of
arbitrary tensor networks with a flexible and efficient density matrix algorithm"*):

1. **Tensor network graphs (`TensorGraph`, `TensorNetwork`, `ofTreeTensor`)**: undirected finite
   multigraphs with dangling (`none ∈ ends e`) and contracted (`none ∉ ends e`) edges,
   sub-networks `G[S]`, cut edge sets `E(X, Y)`, uncontracted edge sets `E(X)`, logarithmic edge
   weights `w(e) = log s_e`, full discrete tensor network contraction `TensorNetwork.eval`, and an
   exact equivalence with `PaperLib`'s `TreeTensorNetwork.TreeTensor`.
2. **Computational cost model (`denseContractCost`, `qrCost`, `lowRankCost`, `congestion`)**: dense
   contraction flop count `exp(w(E(u)) + w(E(v)) - w(E(u, v)))`, QR cost `m * n * min m n`,
   low-rank approximation cost `m * n * r`, and tree-embedding edge congestion.
3. **Graph partitions and contraction trees (`IsGraphPartition`, `ContractionTree`,
   `subContractionPath`)**: binary contraction trees over a vertex partitioning and the
   sub-contraction path `path(T^(V), V')` of sibling partitions contracted along an ancestor spine.
4. **MPS and comb embedding trees (`RootedBinaryTree`, `mpsTree`, `mpsEmbeddingTree`,
   `combEmbeddingTree`)**: left-associative unbalanced MPS trees, concatenated-ordering MPS
   embedding trees, spine-connected comb embedding trees, canonical `SimpleGraph` realizations
   (`IsTree`, order-3 non-root internal vertices), and diameter comparison.

## Main declarations

* `Papers.arxiv_2406_09769.TensorGraph`, `Papers.arxiv_2406_09769.TensorNetwork`,
  `Papers.arxiv_2406_09769.TensorNetwork.eval`, `Papers.arxiv_2406_09769.ofTreeTensor`.
* `Papers.arxiv_2406_09769.edgeWeight`, `Papers.arxiv_2406_09769.edgeSetWeight`,
  `Papers.arxiv_2406_09769.denseContractCost`, `Papers.arxiv_2406_09769.qrCost`,
  `Papers.arxiv_2406_09769.lowRankCost`, `Papers.arxiv_2406_09769.congestion`.
* `Papers.arxiv_2406_09769.IsGraphPartition`, `Papers.arxiv_2406_09769.ContractionTree`,
  `Papers.arxiv_2406_09769.subContractionPath`,
  `Papers.arxiv_2406_09769.RootedBinaryTree`, `Papers.arxiv_2406_09769.mpsTree`,
  `Papers.arxiv_2406_09769.mpsEmbeddingTree`, `Papers.arxiv_2406_09769.combEmbeddingTree`.

## Source correspondence

* `definition.tex:2-24` (`subsec:cost_model`): `TensorGraph`, `TensorNetwork`, `edgeWeight`,
  `edgeSetWeight`, `denseContractCost`, `qrCost`, `lowRankCost`.
* `method.tex:5-27, 92-141` (`subsec:Def`, `subsec:embed_tree`): `edgesBetween`,
  `subUncontracted`, `inducedSubgraph`, `IsGraphPartition`, `ContractionTree`,
  `subContractionPath`, `comb_depth_lt_mps_depth`.
* `background_embedding.tex:1-5`: `congestion`.
* `appendix_tree_def.tex:5-22` (`def:unbalanced`, `def:embed_mps`, `def:embed_comb`): `mpsTree`,
  `mpsEmbeddingTree`, `combEmbeddingTree`.

## Formalization notes

None in the definitions modeled here.
-/

public section

namespace Papers.arxiv_2406_09769

/-! ### 1. Tensor Network Graphs, Subnetworks, and Weights -/

/-- An undirected tensor network graph `(V, E)` allowing parallel edges and dangling (uncontracted)
edges (`none ∈ ends e`), with no floating (`s(none, none)`) or self-loop (`s(some v, some v)`)
edges. -/
@[ext]
structure TensorGraph (V E : Type*) where
  /-- Symmetric pair of endpoints in `Option V`, where `none` represents a dangling end. -/
  ends : E → Sym2 (Option V)
  /-- Every edge has at least one vertex endpoint. -/
  no_both_none : ∀ e : E, ends e ≠ s(none, none)
  /-- No edge connects a vertex directly to itself. -/
  no_self_loop : ∀ e : E, ∀ v : V, ends e ≠ s(some v, some v)

section TensorGraphOps

variable {V E : Type*}

/-- Predicate asserting that edge `e` has a dangling end (is uncontracted). -/
def TensorGraph.isUncontracted (G : TensorGraph V E) (e : E) : Prop :=
  none ∈ G.ends e

theorem TensorGraph.isUncontracted_def (G : TensorGraph V E) (e : E) :
    G.isUncontracted e ↔ none ∈ G.ends e := Iff.rfl

@[simp] theorem TensorGraph.isUncontracted_iff {G : TensorGraph V E} {e : E} :
    G.isUncontracted e ↔ none ∈ G.ends e := Iff.rfl

/-- Predicate asserting that edge `e` has no dangling end (is contracted). -/
def TensorGraph.isContracted (G : TensorGraph V E) (e : E) : Prop :=
  none ∉ G.ends e

theorem TensorGraph.isContracted_def (G : TensorGraph V E) (e : E) :
    G.isContracted e ↔ none ∉ G.ends e := Iff.rfl

@[simp] theorem TensorGraph.isContracted_iff {G : TensorGraph V E} {e : E} :
    G.isContracted e ↔ none ∉ G.ends e := Iff.rfl

theorem TensorGraph.not_isUncontracted_iff_isContracted (G : TensorGraph V E) (e : E) :
    ¬ G.isUncontracted e ↔ G.isContracted e := Iff.rfl

/-- Predicate asserting that edge `e` is incident to vertex `v`. -/
def TensorGraph.incident (G : TensorGraph V E) (v : V) (e : E) : Prop :=
  some v ∈ G.ends e

theorem TensorGraph.incident_def (G : TensorGraph V E) (v : V) (e : E) :
    G.incident v e ↔ some v ∈ G.ends e := Iff.rfl

@[simp] theorem TensorGraph.incident_iff {G : TensorGraph V E} {v : V} {e : E} :
    G.incident v e ↔ some v ∈ G.ends e := Iff.rfl

/-- Every edge in `G` has a nonempty vertex endpoint or is dangling with a unique vertex
endpoint. -/
theorem TensorGraph.exists_incident (G : TensorGraph V E) (e : E) : ∃ v : V, G.incident v e := by
  obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (G.ends e)
  have he : G.ends e = s(a, b) := hab.symm
  rcases a with _ | u
  · rcases b with _ | w
    · exact absurd he (G.no_both_none e)
    · refine ⟨w, ?_⟩
      rw [TensorGraph.incident_iff, he]
      exact Sym2.mem_mk_right none (some w)
  · refine ⟨u, ?_⟩
    rw [TensorGraph.incident_iff, he]
    exact Sym2.mem_mk_left (some u) b

/-- Every contracted edge connects two distinct vertices `u ≠ v`. -/
theorem TensorGraph.exists_endpoints_of_isContracted (G : TensorGraph V E) {e : E}
    (he : G.isContracted e) : ∃ u v : V, u ≠ v ∧ G.ends e = s(some u, some v) := by
  obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (G.ends e)
  have hrep : G.ends e = s(a, b) := hab.symm
  rcases a with _ | u
  · exact absurd (hrep ▸ Sym2.mem_mk_left none b) he
  · rcases b with _ | v
    · exact absurd (hrep ▸ Sym2.mem_mk_right (some u) none) he
    · refine ⟨u, v, fun huv ↦ G.no_self_loop e u (by rw [hrep, huv]), hrep⟩

section FintypeGraph

variable [DecidableEq V] [Fintype E]

/-- Finset of all edges incident to vertex `v`. -/
def TensorGraph.incidentEdges (G : TensorGraph V E) (v : V) : Finset E :=
  Finset.univ.filter fun e ↦ some v ∈ G.ends e

theorem TensorGraph.incidentEdges_def (G : TensorGraph V E) (v : V) :
    G.incidentEdges v = Finset.univ.filter (fun e ↦ some v ∈ G.ends e) := by
  simp only [TensorGraph.incidentEdges]

@[simp] theorem TensorGraph.mem_incidentEdges {G : TensorGraph V E} {v : V} {e : E} :
    e ∈ G.incidentEdges v ↔ G.incident v e := by
  simp [TensorGraph.incidentEdges, TensorGraph.incident]

/-- Finset of all uncontracted (dangling) edges in `G`. -/
def TensorGraph.uncontractedEdges (G : TensorGraph V E) : Finset E :=
  Finset.univ.filter fun e ↦ none ∈ G.ends e

theorem TensorGraph.uncontractedEdges_def (G : TensorGraph V E) :
    G.uncontractedEdges = Finset.univ.filter (fun e ↦ none ∈ G.ends e) := by
  simp only [TensorGraph.uncontractedEdges]

@[simp] theorem TensorGraph.mem_uncontractedEdges {G : TensorGraph V E} {e : E} :
    e ∈ G.uncontractedEdges ↔ G.isUncontracted e := by
  simp [TensorGraph.uncontractedEdges, TensorGraph.isUncontracted]

/-- Finset of all contracted edges in `G`. -/
def TensorGraph.contractedEdges (G : TensorGraph V E) : Finset E :=
  Finset.univ.filter fun e ↦ none ∉ G.ends e

theorem TensorGraph.contractedEdges_def (G : TensorGraph V E) :
    G.contractedEdges = Finset.univ.filter (fun e ↦ none ∉ G.ends e) := by
  simp only [TensorGraph.contractedEdges]

@[simp] theorem TensorGraph.mem_contractedEdges {G : TensorGraph V E} {e : E} :
    e ∈ G.contractedEdges ↔ G.isContracted e := by
  simp [TensorGraph.contractedEdges, TensorGraph.isContracted]

/-- Disjoint decomposition of `Finset.univ` on edges into uncontracted and contracted edges. -/
theorem TensorGraph.disjoint_uncontractedEdges_contractedEdges (G : TensorGraph V E) :
    Disjoint G.uncontractedEdges G.contractedEdges := by
  rw [Finset.disjoint_left]
  intro e hu hc
  exact (TensorGraph.mem_contractedEdges.mp hc) (TensorGraph.mem_uncontractedEdges.mp hu)

theorem TensorGraph.uncontractedEdges_union_contractedEdges [DecidableEq E]
    (G : TensorGraph V E) :
    G.uncontractedEdges ∪ G.contractedEdges = Finset.univ := by
  ext e
  simp [TensorGraph.isUncontracted, TensorGraph.isContracted, em]

/-- Edge set `E(X, Y)` connecting two vertex subsets `X` and `Y`. -/
def TensorGraph.edgesBetween (G : TensorGraph V E) (X Y : Finset V) : Finset E :=
  Finset.univ.filter fun e ↦ ∃ x ∈ X, ∃ y ∈ Y, G.ends e = s(some x, some y)

theorem TensorGraph.edgesBetween_def (G : TensorGraph V E) (X Y : Finset V) :
    G.edgesBetween X Y =
      Finset.univ.filter (fun e ↦ ∃ x ∈ X, ∃ y ∈ Y, G.ends e = s(some x, some y)) := by
  simp only [TensorGraph.edgesBetween]

@[simp] theorem TensorGraph.mem_edgesBetween {G : TensorGraph V E} {X Y : Finset V} {e : E} :
    e ∈ G.edgesBetween X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, G.ends e = s(some x, some y) := by
  simp [TensorGraph.edgesBetween]

theorem TensorGraph.edgesBetween_comm (G : TensorGraph V E) (X Y : Finset V) :
    G.edgesBetween X Y = G.edgesBetween Y X := by
  ext e
  simp only [TensorGraph.mem_edgesBetween]
  exact ⟨fun ⟨x, hx, y, hy, he⟩ ↦ ⟨y, hy, x, hx, by rw [he, Sym2.eq_swap]⟩,
    fun ⟨y, hy, x, hx, he⟩ ↦ ⟨x, hx, y, hy, by rw [he, Sym2.eq_swap]⟩⟩

theorem TensorGraph.edgesBetween_subset_incidentEdges_left (G : TensorGraph V E) (u v : V) :
    G.edgesBetween {u} {v} ⊆ G.incidentEdges u := by
  intro e he
  rcases TensorGraph.mem_edgesBetween.mp he with ⟨x, hx, y, hy, heq⟩
  rw [Finset.mem_singleton] at hx hy
  rw [TensorGraph.mem_incidentEdges, TensorGraph.incident_iff, heq, hx]
  exact Sym2.mem_mk_left _ _

theorem TensorGraph.edgesBetween_subset_incidentEdges_right (G : TensorGraph V E) (u v : V) :
    G.edgesBetween {u} {v} ⊆ G.incidentEdges v := by
  rw [TensorGraph.edgesBetween_comm]
  exact G.edgesBetween_subset_incidentEdges_left v u

/-- Edge set `E_S` of all edges incident to at least one vertex in `S`. -/
def TensorGraph.subEdges (G : TensorGraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e ↦ ∃ v ∈ S, some v ∈ G.ends e

theorem TensorGraph.subEdges_def (G : TensorGraph V E) (S : Finset V) :
    G.subEdges S = Finset.univ.filter (fun e ↦ ∃ v ∈ S, some v ∈ G.ends e) := by
  simp only [TensorGraph.subEdges]

@[simp] theorem TensorGraph.mem_subEdges {G : TensorGraph V E} {S : Finset V} {e : E} :
    e ∈ G.subEdges S ↔ ∃ v ∈ S, G.incident v e := by
  simp [TensorGraph.subEdges, TensorGraph.incident]

end FintypeGraph

section SubUncontractedGraph

variable [Fintype E]

/-- The set `E(S)` of uncontracted edges of the sub-network `G[S]`: edges incident to `S` that are
either globally uncontracted or connect `S` to `V \ S`. -/
noncomputable def TensorGraph.subUncontracted (G : TensorGraph V E) (S : Finset V) : Finset E := by
  classical
  exact Finset.univ.filter fun e ↦
    (∃ v ∈ S, some v ∈ G.ends e) ∧ (none ∈ G.ends e ∨ ∃ w ∉ S, some w ∈ G.ends e)

@[simp] theorem TensorGraph.mem_subUncontracted {G : TensorGraph V E} {S : Finset V} {e : E} :
    e ∈ G.subUncontracted S ↔
      (∃ v ∈ S, G.incident v e) ∧ (G.isUncontracted e ∨ ∃ w ∉ S, G.incident w e) := by
  classical
  simp [TensorGraph.subUncontracted, TensorGraph.incident, TensorGraph.isUncontracted]

end SubUncontractedGraph

section FintypeGraphMore

variable [DecidableEq V] [Fintype E]

private def restrictEndpoint {S : Finset V} (x : Option V) : Option {v : V // v ∈ S} :=
  match x with
  | none => none
  | some v => if hv : v ∈ S then some ⟨v, hv⟩ else none

/-- Induced sub-network `G[S] = (S, E_S)` (`method.tex:7`), turning any endpoint outside `S` into a
dangling end. -/
def TensorGraph.inducedSubgraph (G : TensorGraph V E) (S : Finset V) :
    TensorGraph {v : V // v ∈ S} {e : E // e ∈ G.subEdges S} where
  ends e := Sym2.map (restrictEndpoint (S := S)) (G.ends e.1)
  no_both_none e he := by
    obtain ⟨v, hv, hinc⟩ := TensorGraph.mem_subEdges.mp e.2
    have hmem : some ⟨v, hv⟩ ∈ Sym2.map (restrictEndpoint (S := S)) (G.ends e.1) := by
      refine Sym2.mem_map.mpr ⟨some v, hinc, ?_⟩
      simp [restrictEndpoint, hv]
    rw [he] at hmem
    rcases Sym2.mem_iff.mp hmem with h1 | h1 <;> cases h1
  no_self_loop e u he := by
    obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (G.ends e.1)
    have hrep : G.ends e.1 = s(a, b) := hab.symm
    have hmap : Sym2.map (restrictEndpoint (S := S)) (G.ends e.1) =
        s(restrictEndpoint (S := S) a, restrictEndpoint (S := S) b) := by
      rw [hrep]; rfl
    rw [hmap] at he
    have hpa : restrictEndpoint (S := S) a = some u ∧ restrictEndpoint (S := S) b = some u := by
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩
    rcases a with _ | va
    · simp [restrictEndpoint] at hpa
    · rcases b with _ | vb
      · simp [restrictEndpoint] at hpa
      · by_cases hva : va ∈ S
        · by_cases hvb : vb ∈ S
          · simp only [restrictEndpoint, hva, hvb, ↓reduceDIte, Option.some.injEq] at hpa
            have hu : va = vb := congrArg Subtype.val (hpa.1.trans hpa.2.symm)
            exact G.no_self_loop e.1 va (by rw [hrep, hu])
          · simp only [restrictEndpoint, hva, hvb, ↓reduceDIte] at hpa
            cases hpa.2
        · simp only [restrictEndpoint, hva, ↓reduceDIte] at hpa
          cases hpa.1

theorem TensorGraph.inducedSubgraph_isUncontracted_iff (G : TensorGraph V E) (S : Finset V)
    (e : {e : E // e ∈ G.subEdges S}) :
    (G.inducedSubgraph S).isUncontracted e ↔ e.1 ∈ G.subUncontracted S := by
  rw [TensorGraph.isUncontracted_iff, TensorGraph.mem_subUncontracted]
  simp only [TensorGraph.inducedSubgraph, Sym2.mem_map]
  constructor
  · rintro ⟨x, hx, hrx⟩
    refine ⟨TensorGraph.mem_subEdges.mp e.2, ?_⟩
    rcases x with _ | w
    · exact Or.inl hx
    · right
      refine ⟨w, fun hw ↦ ?_, hx⟩
      simp [restrictEndpoint, hw] at hrx
  · rintro ⟨_, hnone | ⟨w, hw, hinc⟩⟩
    · exact ⟨none, hnone, rfl⟩
    · refine ⟨some w, hinc, ?_⟩
      simp [restrictEndpoint, hw]

theorem TensorGraph.subUncontracted_univ [Fintype V] (G : TensorGraph V E) :
    G.subUncontracted Finset.univ = G.uncontractedEdges := by
  ext e
  simp only [TensorGraph.mem_subUncontracted, Finset.mem_univ, not_true_eq_false, false_and,
    exists_false, or_false, true_and, TensorGraph.mem_uncontractedEdges]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := G.exists_incident e
  exact ⟨⟨v, hv⟩, h⟩

end FintypeGraphMore

end TensorGraphOps

/-! ### 2. Edge Weights, Contraction Value, and TreeTensor Bridge -/

section WeightsAndEval

variable {V E R : Type*}

/-- Natural-log edge weight `w(e) = log(s e)` (`definition.tex:7`). -/
noncomputable def edgeWeight (s : E → ℕ) (e : E) : ℝ :=
  Real.log (s e : ℝ)

theorem edgeWeight_def (s : E → ℕ) (e : E) : edgeWeight s e = Real.log (s e : ℝ) := by
  simp only [edgeWeight]

@[simp] theorem edgeWeight_apply (s : E → ℕ) (e : E) : edgeWeight s e = Real.log (s e : ℝ) := by
  simp only [edgeWeight]

/-- Additive edge-set weight `w(F) = ∑ e ∈ F, w(e)` (`definition.tex:8`). -/
noncomputable def edgeSetWeight (s : E → ℕ) (F : Finset E) : ℝ :=
  ∑ e ∈ F, edgeWeight s e

theorem edgeSetWeight_def (s : E → ℕ) (F : Finset E) :
    edgeSetWeight s F = ∑ e ∈ F, edgeWeight s e := by
  simp only [edgeSetWeight]

@[simp] theorem edgeSetWeight_empty (s : E → ℕ) : edgeSetWeight s ∅ = 0 := by
  simp [edgeSetWeight]

theorem edgeSetWeight_union_of_disjoint [DecidableEq E] (s : E → ℕ) {F₁ F₂ : Finset E}
    (h : Disjoint F₁ F₂) :
    edgeSetWeight s (F₁ ∪ F₂) = edgeSetWeight s F₁ + edgeSetWeight s F₂ := by
  simp only [edgeSetWeight_def]
  exact Finset.sum_union h

theorem edgeSetWeight_sdiff [DecidableEq E] (s : E → ℕ) {F₁ F₂ : Finset E} (h : F₂ ⊆ F₁) :
    edgeSetWeight s (F₁ \ F₂) = edgeSetWeight s F₁ - edgeSetWeight s F₂ := by
  simp only [edgeSetWeight_def]
  exact Finset.sum_sdiff_eq_sub h

/-- Multiplicative mode size `s(F) = ∏ e ∈ F, s e` associated with an edge subset `F`. -/
def edgeSetSize (s : E → ℕ) (F : Finset E) : ℕ :=
  ∏ e ∈ F, s e

theorem edgeSetSize_def (s : E → ℕ) (F : Finset E) : edgeSetSize s F = ∏ e ∈ F, s e := by
  simp only [edgeSetSize]

@[simp] theorem edgeSetSize_empty (s : E → ℕ) : edgeSetSize s ∅ = 1 := by
  simp [edgeSetSize]

theorem edgeSetSize_pos (s : E → ℕ) (F : Finset E) (hs : ∀ e ∈ F, 0 < s e) :
    0 < edgeSetSize s F :=
  Finset.prod_pos hs

theorem exp_edgeSetWeight_eq_prod (s : E → ℕ) (F : Finset E) (hs : ∀ e ∈ F, 0 < s e) :
    Real.exp (edgeSetWeight s F) = (edgeSetSize s F : ℝ) := by
  rw [edgeSetWeight_def, Real.exp_sum, edgeSetSize_def, Nat.cast_prod]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rw [edgeWeight_apply]
  exact Real.exp_log (Nat.cast_pos.mpr (hs e he))

/-- A tensor network over a `TensorGraph V E`, assigning positive mode sizes `modeSize : E → ℕ`
and tensor cores over scalar ring `R` at every vertex. -/
@[ext]
structure TensorNetwork (V E R : Type*) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    where
  /-- Underlying undirected tensor network graph. -/
  graph : TensorGraph V E
  /-- Dimension `s_e > 0` associated with each edge/mode `e : E`. -/
  modeSize : E → ℕ
  /-- Positivity of every mode size. -/
  modeSize_pos : ∀ e : E, 0 < modeSize e
  /-- Tensor core at vertex `v`, indexed by all modes incident to `v`. -/
  core : (v : V) → ((e : graph.incidentEdges v) → Fin (modeSize e.1)) → R

section Eval

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Combines fixed uncontracted mode indices `i` with summed contracted mode indices `α`. -/
def combineAssign (N : TensorNetwork V E R)
    (i : (e : N.graph.uncontractedEdges) → Fin (N.modeSize e.1))
    (α : (e : N.graph.contractedEdges) → Fin (N.modeSize e.1))
    (v : V) (e : N.graph.incidentEdges v) : Fin (N.modeSize e.1) :=
  if h : e.1 ∈ N.graph.uncontractedEdges then i ⟨e.1, h⟩
  else α ⟨e.1, N.graph.mem_contractedEdges.mpr
    ((N.graph.not_isUncontracted_iff_isContracted e.1).mp
      (fun hu ↦ h (N.graph.mem_uncontractedEdges.mpr hu)))⟩

theorem combineAssign_of_isUncontracted (N : TensorNetwork V E R)
    (i : (e : N.graph.uncontractedEdges) → Fin (N.modeSize e.1))
    (α : (e : N.graph.contractedEdges) → Fin (N.modeSize e.1))
    (v : V) (e : N.graph.incidentEdges v) (h : N.graph.isUncontracted e.1) :
    combineAssign N i α v e = i ⟨e.1, N.graph.mem_uncontractedEdges.mpr h⟩ := by
  have hm : e.1 ∈ N.graph.uncontractedEdges := N.graph.mem_uncontractedEdges.mpr h
  simp [combineAssign, hm]

theorem combineAssign_of_isContracted (N : TensorNetwork V E R)
    (i : (e : N.graph.uncontractedEdges) → Fin (N.modeSize e.1))
    (α : (e : N.graph.contractedEdges) → Fin (N.modeSize e.1))
    (v : V) (e : N.graph.incidentEdges v) (h : N.graph.isContracted e.1) :
    combineAssign N i α v e = α ⟨e.1, N.graph.mem_contractedEdges.mpr h⟩ := by
  have h' : e.1 ∉ N.graph.uncontractedEdges := by
    rw [N.graph.mem_uncontractedEdges]
    exact (N.graph.not_isUncontracted_iff_isContracted e.1).mpr h
  simp [combineAssign, h']

/-- Full discrete tensor network contraction `N.eval i`, summing over all assignments to
contracted edges (`definition.tex:5-9`). -/
noncomputable def TensorNetwork.eval [CommSemiring R] (N : TensorNetwork V E R)
    (i : (e : N.graph.uncontractedEdges) → Fin (N.modeSize e.1)) : R :=
  ∑ α : (e : N.graph.contractedEdges) → Fin (N.modeSize e.1),
    ∏ v : V, N.core v (combineAssign N i α v)

theorem TensorNetwork.eval_def [CommSemiring R] (N : TensorNetwork V E R)
    (i : (e : N.graph.uncontractedEdges) → Fin (N.modeSize e.1)) :
    N.eval i = ∑ α : (e : N.graph.contractedEdges) → Fin (N.modeSize e.1),
      ∏ v : V, N.core v (combineAssign N i α v) := by
  simp only [TensorNetwork.eval]

end Eval

end WeightsAndEval

section TreeBridge

open SimpleGraph

/-- Underlying `TensorGraph` of a tree tensor network over `T : SimpleGraph V` with external
vertices `Vext : Finset V`. -/
def treeTensorGraph {V : Type*} (T : SimpleGraph V) (Vext : Finset V) :
    TensorGraph V (T.edgeSet ⊕ Vext) where
  ends
    | Sum.inl e => Sym2.map some e.1
    | Sum.inr k => s(some k.1, none)
  no_both_none
    | Sum.inl e => by
      rcases e with ⟨⟨a, b⟩, _⟩
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    | Sum.inr k => by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  no_self_loop
    | Sum.inl e, v => by
      rcases e with ⟨⟨a, b⟩, hab⟩
      intro h
      have h' : s(some a, some b) = s(some v, some v) := h
      rcases Sym2.eq_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab.ne (Option.some.inj h1 |>.trans (Option.some.inj h2).symm)
      · exact hab.ne (Option.some.inj h1 |>.trans (Option.some.inj h2).symm)
    | Sum.inr k, v => by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2

theorem treeTensorGraph_isUncontracted_inl {V : Type*} (T : SimpleGraph V) (Vext : Finset V)
    (e : T.edgeSet) : ¬ (treeTensorGraph T Vext).isUncontracted (Sum.inl e) := by
  rw [TensorGraph.isUncontracted_iff, treeTensorGraph]
  rcases e with ⟨⟨a, b⟩, _⟩
  simp only [Sym2.mem_map, not_exists, not_and]
  intro x _
  exact Option.some_ne_none x

theorem treeTensorGraph_isUncontracted_inr {V : Type*} (T : SimpleGraph V) (Vext : Finset V)
    (k : Vext) : (treeTensorGraph T Vext).isUncontracted (Sum.inr k) := by
  rw [TensorGraph.isUncontracted_iff, treeTensorGraph]
  exact Sym2.mem_mk_right _ _

/-- Embedding a `TreeTensorNetwork.TreeTensor` from `PaperLib` into `TensorNetwork` when all
physical and bond dimensions are positive. -/
noncomputable def ofTreeTensor {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ} {R : Type*}
    (G : TreeTensorNetwork.TreeTensor T Vext n r R)
    (hn : ∀ k : Vext, 0 < n k) (hr : ∀ e : T.edgeSet, 0 < r e) :
    TensorNetwork V (T.edgeSet ⊕ Vext) R where
  graph := treeTensorGraph T Vext
  modeSize := Sum.elim r n
  modeSize_pos
    | Sum.inl e => hr e
    | Sum.inr k => hn k
  core v f := by
    classical
    exact if hv : v ∈ Vext then
      let i_v : Fin (n ⟨v, hv⟩) :=
        f ⟨Sum.inr ⟨v, hv⟩, by simp [treeTensorGraph]⟩
      let α_v : (u : T.neighborSet v) → Fin (r ⟨s(v, u.1), u.2⟩) := fun u ↦
        f ⟨Sum.inl ⟨s(v, u.1), u.2⟩, by simp [treeTensorGraph]⟩
      G.extCore ⟨v, hv⟩ i_v α_v
    else
      let α_v : (u : T.neighborSet v) → Fin (r ⟨s(v, u.1), u.2⟩) := fun u ↦
        f ⟨Sum.inl ⟨s(v, u.1), u.2⟩, by simp [treeTensorGraph]⟩
      G.intCore ⟨v, hv⟩ α_v

/-- Equivalence between uncontracted edges of `treeTensorGraph T Vext` and `Vext`. -/
noncomputable def treeUncontractedEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (Vext : Finset V) :
    (treeTensorGraph T Vext).uncontractedEdges ≃ Vext where
  toFun e := match he : e.1 with
    | Sum.inr k => k
    | Sum.inl e0 => absurd (he ▸ (TensorGraph.mem_uncontractedEdges.mp e.2))
        (treeTensorGraph_isUncontracted_inl T Vext e0)
  invFun k := ⟨Sum.inr k, TensorGraph.mem_uncontractedEdges.mpr
    (treeTensorGraph_isUncontracted_inr T Vext k)⟩
  left_inv e := by
    rcases e with ⟨x, hx⟩
    rcases x with e0 | k
    · exact absurd (TensorGraph.mem_uncontractedEdges.mp hx)
        (treeTensorGraph_isUncontracted_inl T Vext e0)
    · rfl
  right_inv _ := rfl

/-- Equivalence between contracted edges of `treeTensorGraph T Vext` and `T.edgeSet`. -/
noncomputable def treeContractedEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (Vext : Finset V) :
    (treeTensorGraph T Vext).contractedEdges ≃ T.edgeSet where
  toFun e := match he : e.1 with
    | Sum.inl e0 => e0
    | Sum.inr k => absurd (treeTensorGraph_isUncontracted_inr T Vext k)
        (he ▸ TensorGraph.mem_contractedEdges.mp e.2)
  invFun e0 := ⟨Sum.inl e0, TensorGraph.mem_contractedEdges.mpr
    (treeTensorGraph_isUncontracted_inl T Vext e0)⟩
  left_inv e := by
    rcases e with ⟨x, hx⟩
    rcases x with e0 | k
    · rfl
    · exact absurd (treeTensorGraph_isUncontracted_inr T Vext k)
        (TensorGraph.mem_contractedEdges.mp hx)
  right_inv _ := rfl

@[simp] theorem ofTreeTensor_graph {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ} {R : Type*}
    (G : TreeTensorNetwork.TreeTensor T Vext n r R)
    (hn : ∀ k : Vext, 0 < n k) (hr : ∀ e : T.edgeSet, 0 < r e) :
    (ofTreeTensor G hn hr).graph = treeTensorGraph T Vext := by
  simp only [ofTreeTensor]

@[simp] theorem ofTreeTensor_modeSize {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ} {R : Type*}
    (G : TreeTensorNetwork.TreeTensor T Vext n r R)
    (hn : ∀ k : Vext, 0 < n k) (hr : ∀ e : T.edgeSet, 0 < r e) :
    (ofTreeTensor G hn hr).modeSize = Sum.elim r n := by
  simp only [ofTreeTensor]

/-- Uncontracted-edge index assignment on `ofTreeTensor G` induced by `i : (k : Vext) → Fin (n k)`.
-/
noncomputable def ofTreeTensorAssign {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ} {R : Type*}
    (G : TreeTensorNetwork.TreeTensor T Vext n r R)
    (hn : ∀ k : Vext, 0 < n k) (hr : ∀ e : T.edgeSet, 0 < r e)
    (i : (k : Vext) → Fin (n k)) :
    (e : (ofTreeTensor G hn hr).graph.uncontractedEdges) →
      Fin ((ofTreeTensor G hn hr).modeSize e.1) :=
  fun e ↦ Fin.cast (by
    rcases e with ⟨x, hx⟩
    rw [ofTreeTensor_graph] at hx
    rcases x with e0 | k
    · exact absurd (TensorGraph.mem_uncontractedEdges.mp hx)
        (treeTensorGraph_isUncontracted_inl T Vext e0)
    · rfl) (i (treeUncontractedEquiv T Vext ⟨e.1, (ofTreeTensor_graph G hn hr ▸ e.2)⟩))

private theorem ofTreeTensor_core_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ}
    {r : T.edgeSet → ℕ} {R : Type*} (G : TreeTensorNetwork.TreeTensor T Vext n r R)
    (hn : ∀ k : Vext, 0 < n k) (hr : ∀ e : T.edgeSet, 0 < r e) (v : V) (hv : v ∈ Vext)
    (f : (e : (ofTreeTensor G hn hr).graph.incidentEdges v) →
      Fin ((ofTreeTensor G hn hr).modeSize e.1)) :
    (ofTreeTensor G hn hr).core v f =
      G.extCore ⟨v, hv⟩
        (Fin.cast (by simp [ofTreeTensor_modeSize])
          (f ⟨Sum.inr ⟨v, hv⟩, by simp [ofTreeTensor_graph, treeTensorGraph]⟩))
        (fun u ↦ Fin.cast (by simp [ofTreeTensor_modeSize])
          (f ⟨Sum.inl ⟨s(v, u.1), u.2⟩, by simp [ofTreeTensor_graph, treeTensorGraph]⟩)) := by
  simp [ofTreeTensor, hv]; rfl

private theorem ofTreeTensor_core_of_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ}
    {r : T.edgeSet → ℕ} {R : Type*} (G : TreeTensorNetwork.TreeTensor T Vext n r R)
    (hn : ∀ k : Vext, 0 < n k) (hr : ∀ e : T.edgeSet, 0 < r e) (v : V) (hv : v ∉ Vext)
    (f : (e : (ofTreeTensor G hn hr).graph.incidentEdges v) →
      Fin ((ofTreeTensor G hn hr).modeSize e.1)) :
    (ofTreeTensor G hn hr).core v f =
      G.intCore ⟨v, hv⟩
        (fun u ↦ Fin.cast (by simp [ofTreeTensor_modeSize])
          (f ⟨Sum.inl ⟨s(v, u.1), u.2⟩, by simp [ofTreeTensor_graph, treeTensorGraph]⟩)) := by
  simp [ofTreeTensor, hv]; rfl

private theorem ofTreeTensor_isUncontracted_inr {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ}
    {r : T.edgeSet → ℕ} {R : Type*} (G : TreeTensorNetwork.TreeTensor T Vext n r R)
    (hn : ∀ k : Vext, 0 < n k) (hr : ∀ e : T.edgeSet, 0 < r e) (k : Vext) :
    (ofTreeTensor G hn hr).graph.isUncontracted (Sum.inr k) := by
  rw [ofTreeTensor_graph]
  exact treeTensorGraph_isUncontracted_inr T Vext k

private theorem ofTreeTensor_isContracted_inl {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ}
    {r : T.edgeSet → ℕ} {R : Type*} (G : TreeTensorNetwork.TreeTensor T Vext n r R)
    (hn : ∀ k : Vext, 0 < n k) (hr : ∀ e : T.edgeSet, 0 < r e) (e : T.edgeSet) :
    (ofTreeTensor G hn hr).graph.isContracted (Sum.inl e) := by
  rw [ofTreeTensor_graph]
  exact treeTensorGraph_isUncontracted_inl T Vext e

/-- Exact contraction equivalence: evaluating `ofTreeTensor G` matches `TreeTensor.eval G`. -/
theorem ofTreeTensor_eval_eq {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {Vext : Finset V} {n : Vext → ℕ} {r : T.edgeSet → ℕ} {R : Type*}
    [CommSemiring R] (G : TreeTensorNetwork.TreeTensor T Vext n r R)
    (hn : ∀ k : Vext, 0 < n k) (hr : ∀ e : T.edgeSet, 0 < r e)
    (i : (k : Vext) → Fin (n k)) :
    (ofTreeTensor G hn hr).eval (ofTreeTensorAssign G hn hr i) = G.eval i := by
  classical
  rw [TensorNetwork.eval_def, TreeTensorNetwork.TreeTensor.eval_def]
  let eqA : ((e : (ofTreeTensor G hn hr).graph.contractedEdges) →
      Fin ((ofTreeTensor G hn hr).modeSize e.1)) ≃ ((e : T.edgeSet) → Fin (r e)) :=
    { toFun := fun α e ↦ Fin.cast (by simp [ofTreeTensor_modeSize])
        (α ⟨Sum.inl e, by
          rw [ofTreeTensor_graph, TensorGraph.mem_contractedEdges]
          exact treeTensorGraph_isUncontracted_inl T Vext e⟩)
      invFun := fun α e ↦ Fin.cast (by
        rcases e with ⟨x, hx⟩
        rw [ofTreeTensor_graph] at hx
        rcases x with e0 | k
        · rw [ofTreeTensor_modeSize]; rfl
        · exact absurd (treeTensorGraph_isUncontracted_inr T Vext k)
            (TensorGraph.mem_contractedEdges.mp hx))
        (α (treeContractedEquiv T Vext ⟨e.1, ofTreeTensor_graph G hn hr ▸ e.2⟩))
      left_inv := fun α ↦ funext fun ⟨x, hx⟩ ↦ by
        have hx' := hx
        rw [ofTreeTensor_graph] at hx'
        rcases x with e0 | k
        · apply Fin.ext
          dsimp [Fin.cast]
          simp [treeContractedEquiv]
        · exact absurd (treeTensorGraph_isUncontracted_inr T Vext k)
            (TensorGraph.mem_contractedEdges.mp hx')
      right_inv := fun α ↦ funext fun e ↦ by
        apply Fin.ext
        dsimp [Fin.cast]
        simp [treeContractedEquiv] }
  rw [Fintype.sum_equiv eqA]
  intro α
  let α' := eqA α
  have hprod : (∏ v : V, (ofTreeTensor G hn hr).core v (combineAssign (ofTreeTensor G hn hr)
      (ofTreeTensorAssign G hn hr i) α v)) =
      (∏ k : Vext, G.extCore k (i k) (TreeTensorNetwork.restrictBond α' k.1)) *
      (∏ k : {w : V // w ∉ Vext}, G.intCore k (TreeTensorNetwork.restrictBond α' k.1)) := by
    let eV : V ≃ Vext ⊕ {w : V // w ∉ Vext} :=
      { toFun := fun v ↦ if hv : v ∈ Vext then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, hv⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun v ↦ by by_cases hv : v ∈ Vext <;> simp [hv]
        right_inv := fun
          | Sum.inl ⟨v, hv⟩ => by simp [hv]
          | Sum.inr ⟨v, hv⟩ => by simp [hv] }
    rw [Fintype.prod_equiv eV _ (Sum.elim
      (fun k ↦ G.extCore k (i k) (TreeTensorNetwork.restrictBond α' k.1))
      (fun k ↦ G.intCore k (TreeTensorNetwork.restrictBond α' k.1)))]
    · simp [Fintype.prod_sum_type]
    · intro v
      by_cases hv : v ∈ Vext
      · simp only [eV, Equiv.coe_fn_mk, hv, ↓reduceDIte, Sum.elim_inl]
        rw [ofTreeTensor_core_of_mem G hn hr v hv]
        congr 1
        · rw [combineAssign_of_isUncontracted]
          · exact Fin.ext rfl
          · exact ofTreeTensor_isUncontracted_inr G hn hr ⟨v, hv⟩
        · funext u
          rw [combineAssign_of_isContracted]
          · exact Fin.ext rfl
          · exact ofTreeTensor_isContracted_inl G hn hr ⟨s(v, u.1), u.2⟩
      · simp only [eV, Equiv.coe_fn_mk, hv, ↓reduceDIte, Sum.elim_inr]
        rw [ofTreeTensor_core_of_not_mem G hn hr v hv]
        congr 1
        funext u
        rw [combineAssign_of_isContracted]
        · exact Fin.ext rfl
        · exact ofTreeTensor_isContracted_inl G hn hr ⟨s(v, u.1), u.2⟩
  exact hprod

end TreeBridge

/-! ### 3. Cost Model and Graph Embedding Congestion -/

section CostModel

/-- Dense contraction flop count `exp(w(E(u)) + w(E(v)) - w(E(u, v)))` (`definition.tex:18`). -/
noncomputable def denseContractCost {V E : Type*} [DecidableEq V]
    [Fintype E] (G : TensorGraph V E) (s : E → ℕ) (u v : V) : ℝ :=
  Real.exp (edgeSetWeight s (G.incidentEdges u) + edgeSetWeight s (G.incidentEdges v) -
    edgeSetWeight s (G.edgesBetween {u} {v}))

theorem denseContractCost_def {V E : Type*} [DecidableEq V]
    [Fintype E] (G : TensorGraph V E) (s : E → ℕ) (u v : V) :
    denseContractCost G s u v =
      Real.exp (edgeSetWeight s (G.incidentEdges u) + edgeSetWeight s (G.incidentEdges v) -
        edgeSetWeight s (G.edgesBetween {u} {v})) := by
  simp only [denseContractCost]

theorem denseContractCost_eq_prod {V E : Type*} [DecidableEq V]
    [Fintype E] (G : TensorGraph V E) (s : E → ℕ) (hs : ∀ e : E, 0 < s e)
    (u v : V) :
    denseContractCost G s u v =
      (edgeSetSize s (G.incidentEdges u) : ℝ) * (edgeSetSize s (G.incidentEdges v) : ℝ) /
        (edgeSetSize s (G.edgesBetween {u} {v}) : ℝ) := by
  rw [denseContractCost_def, Real.exp_sub, Real.exp_add,
    exp_edgeSetWeight_eq_prod s _ (fun e _ ↦ hs e),
    exp_edgeSetWeight_eq_prod s _ (fun e _ ↦ hs e),
    exp_edgeSetWeight_eq_prod s _ (fun e _ ↦ hs e)]

/-- QR factorization asymptotic cost model `m * n * min(m, n)` (`definition.tex:23`). -/
noncomputable def qrCost (m n : ℕ) : ℝ :=
  (m : ℝ) * (n : ℝ) * (min m n : ℝ)

theorem qrCost_def (m n : ℕ) : qrCost m n = (m : ℝ) * (n : ℝ) * (min m n : ℝ) := by
  simp only [qrCost]

/-- Low-rank factorization cost model `m * n * r` (`definition.tex:23`). -/
noncomputable def lowRankCost (m n r : ℕ) : ℝ :=
  (m : ℝ) * (n : ℝ) * (r : ℝ)

theorem lowRankCost_def (m n r : ℕ) : lowRankCost m n r = (m : ℝ) * (n : ℝ) * (r : ℝ) := by
  simp only [lowRankCost]

/-- Edge congestion `congestion e_t` of embedding a source graph `G_s` into a target tree `T` via
`φ : V_s → V_t`, counting how many contracted edges of `G_s` map to paths traversing `e_t`
(`background_embedding.tex:3`). -/
noncomputable def congestion {V_s E_s V_t : Type*} [Fintype E_s]
    (G_s : TensorGraph V_s E_s) (T : SimpleGraph V_t) (hT : T.IsTree)
    (φ : V_s → V_t) (e_t : T.edgeSet) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : E_s ↦
    ∃ u v : V_s, u ≠ v ∧ G_s.ends e = s(some u, some v) ∧
      e_t.1 ∈ (hT.uniquePath (φ u) (φ v)).edges).card

theorem congestion_eq_card {V_s E_s V_t : Type*} [Fintype E_s]
    (G_s : TensorGraph V_s E_s) (T : SimpleGraph V_t) (hT : T.IsTree)
    (φ : V_s → V_t) (e_t : T.edgeSet) {p : E_s → Prop} [DecidablePred p]
    (hp : ∀ e, p e ↔ ∃ u v : V_s, u ≠ v ∧ G_s.ends e = s(some u, some v) ∧
      e_t.1 ∈ (hT.uniquePath (φ u) (φ v)).edges) :
    congestion G_s T hT φ e_t = (Finset.univ.filter p).card := by
  classical
  simpa only [congestion] using congrArg Finset.card (Finset.filter_congr fun e _ ↦ (hp e).symm)

end CostModel

section DefsWitness

open SimpleGraph TreeTensorNetwork

/-- Concrete 3-vertex path tree tensor network (`pathGraph 3`, physical vertices `{0, 2}`,
bond/physical dimensions `2`) used to witness `TensorNetwork.eval` and cost bounds. -/
noncomputable def defsPath3TreeTensor :
    TreeTensor (SimpleGraph.pathGraph 3) ({0, 2} : Finset (Fin 3)) (fun _ ↦ 2) (fun _ ↦ 2) ℝ where
  extCore x i α := if hx : (SimpleGraph.pathGraph 3).Adj x.1 1 then
      if i = α ⟨1, hx⟩ then (if x.1 = 0 then 2 else 1) else 0 else 0
  intCore x α :=
    if hx : (SimpleGraph.pathGraph 3).Adj x.1 0 ∧ (SimpleGraph.pathGraph 3).Adj x.1 2 then
      if α ⟨0, hx.1⟩ = α ⟨2, hx.2⟩ then 1 else 0 else 0

/-- Unconditional non-degenerate witness instantiating `ofTreeTensor_eval_eq`,
`denseContractCost_eq_prod`, and `congestion` on `pathGraph 3` with bond and mode sizes `2`. -/
theorem defs_tensorGraph_witness :
    let T := SimpleGraph.pathGraph 3
    let hT : T.IsTree := SimpleGraph.isTree_pathGraph_add_one 2
    let h01 : T.Adj 0 1 := by simp [T, SimpleGraph.pathGraph_adj]
    let N := ofTreeTensor defsPath3TreeTensor (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    N.eval (ofTreeTensorAssign defsPath3TreeTensor (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (fun _ ↦ 0)) = defsPath3TreeTensor.eval (fun _ ↦ 0) ∧
    denseContractCost N.graph N.modeSize 0 1 = 8 ∧
    congestion N.graph T hT id ⟨s(0, 1), h01⟩ = 1 := by
  intro T hT h01 N
  have h12 : T.Adj 1 2 := by simp [T, SimpleGraph.pathGraph_adj]
  have hedge (e : T.edgeSet) : e = ⟨s(0, 1), h01⟩ ∨ e = ⟨s(1, 2), h12⟩ := by
    rcases e with ⟨e, hab⟩
    induction e using Sym2.ind with | _ a b =>
    have hab' : (SimpleGraph.pathGraph 3).Adj a b := hab
    fin_cases a <;> fin_cases b <;> simp [SimpleGraph.pathGraph_adj] at hab'
    exacts [Or.inl (Subtype.ext rfl), Or.inl (Subtype.ext Sym2.eq_swap),
      Or.inr (Subtype.ext rfl), Or.inr (Subtype.ext Sym2.eq_swap)]
  have hne01_12 : (⟨s(0, 1), h01⟩ : T.edgeSet) ≠ ⟨s(1, 2), h12⟩ := by
    intro h
    have hm := congrArg (fun x : T.edgeSet ↦ (0 : Fin 3) ∈ x.1) h
    simp at hm
  have heq := ofTreeTensor_eval_eq defsPath3TreeTensor (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ 0)
  have hcost : denseContractCost N.graph N.modeSize 0 1 = 8 := by
    rw [denseContractCost_eq_prod N.graph N.modeSize (fun e ↦ N.modeSize_pos e)]
    have h0 : (N.graph.incidentEdges 0).card = 2 := by
      have : N.graph.incidentEdges 0 =
          {Sum.inl ⟨s(0, 1), h01⟩, Sum.inr ⟨0, by simp⟩} := by
        ext e
        simp only [TensorGraph.mem_incidentEdges, TensorGraph.incident_iff, N,
          ofTreeTensor_graph, treeTensorGraph, Finset.mem_insert, Finset.mem_singleton]
        rcases e with e0 | ⟨k, hk⟩
        · rcases hedge e0 with rfl | rfl
          · simp
          · simp [hne01_12.symm]
        · fin_cases k <;> simp at hk <;> simp
      rw [this, Finset.card_pair (by simp)]
    have h1 : (N.graph.incidentEdges 1).card = 2 := by
      have : N.graph.incidentEdges 1 =
          {Sum.inl ⟨s(0, 1), h01⟩, Sum.inl ⟨s(1, 2), h12⟩} := by
        ext e
        simp only [TensorGraph.mem_incidentEdges, TensorGraph.incident_iff, N,
          ofTreeTensor_graph, treeTensorGraph, Finset.mem_insert, Finset.mem_singleton]
        rcases e with e0 | ⟨k, hk⟩
        · rcases hedge e0 with rfl | rfl <;> simp
        · fin_cases k <;> simp at hk <;> simp
      rw [this, Finset.card_pair (fun h ↦ hne01_12 (Sum.inl.inj h))]
    have h01_eb : N.graph.edgesBetween {0} {1} = {Sum.inl ⟨s(0, 1), h01⟩} := by
      ext e
      simp only [TensorGraph.mem_edgesBetween, Finset.mem_singleton, N, ofTreeTensor_graph,
        treeTensorGraph, exists_eq_left]
      rcases e with e0 | ⟨k, hk⟩
      · rcases hedge e0 with rfl | rfl
        · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
        · constructor
          · intro h
            rcases Sym2.eq_iff.mp h with ⟨h1', _⟩ | ⟨_, h2'⟩
            · cases Option.some.inj h1'
            · cases Option.some.inj h2'
          · intro h; exact absurd (Sum.inl.inj h).symm hne01_12
      · constructor
        · intro h
          exfalso
          have hn : (none : Option (Fin 3)) ∈ s(some (0 : Fin 3), some (1 : Fin 3)) := by
            simp [← h]
          rcases Sym2.mem_iff.mp hn with h1' | h1' <;> cases h1'
        · intro h; cases h
    have hsz : ∀ F : Finset (T.edgeSet ⊕ ({0, 2} : Finset (Fin 3))),
        edgeSetSize N.modeSize F = 2 ^ F.card := fun F ↦ by
      rw [edgeSetSize_def]
      calc ∏ e ∈ F, N.modeSize e = ∏ _e ∈ F, 2 :=
          Finset.prod_congr rfl fun e _ ↦ by simp [N]
        _ = 2 ^ F.card := Finset.prod_const 2
    rw [hsz, hsz, hsz, h0, h1, h01_eb, Finset.card_singleton]
    norm_num
  have hcong : congestion N.graph T hT id ⟨s(0, 1), h01⟩ = 1 := by
    rw [congestion_eq_card (p := fun e ↦ e = Sum.inl ⟨s(0, 1), h01⟩)]
    · rw [Finset.filter_eq' _ _, ite_eq_left (Finset.mem_univ _), Finset.card_singleton]
    · intro e
      rcases e with e0 | ⟨k, hk⟩
      · rcases hedge e0 with rfl | rfl
        · constructor
          · intro _
            refine ⟨0, 1, by decide, rfl, ?_⟩
            have hp : hT.uniquePath 0 1 = .cons h01 .nil :=
              (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simp))).symm
            change s(0, 1) ∈ (hT.uniquePath 0 1).edges
            rw [hp]; simp
          · intro _; rfl
        · constructor
          · intro h; exact absurd (Sum.inl.inj h).symm hne01_12
          · rintro ⟨u, v, _, he, hmem⟩
            have he' : s(some 1, some 2) = s(some u, some v) := by
              simpa [N, treeTensorGraph] using he
            simp only [id_eq] at hmem
            rcases Sym2.eq_iff.mp he' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · obtain rfl := Option.some.inj h1'; obtain rfl := Option.some.inj h2'
              have hp : hT.uniquePath 1 2 = .cons h12 .nil :=
                (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simp))).symm
              change s(0, 1) ∈ (hT.uniquePath 1 2).edges at hmem
              rw [hp] at hmem; simp at hmem
            · obtain rfl := Option.some.inj h1'; obtain rfl := Option.some.inj h2'
              have hp : hT.uniquePath 2 1 = .cons h12.symm .nil :=
                (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simp))).symm
              change s(0, 1) ∈ (hT.uniquePath 2 1).edges at hmem
              rw [hp] at hmem; simp at hmem
      · constructor
        · intro h; cases h
        · rintro ⟨u, v, _, he, _⟩
          exfalso
          have hn : (none : Option (Fin 3)) ∈ s(some u, some v) := by
            simp [N, treeTensorGraph, ← he]
          rcases Sym2.mem_iff.mp hn with h1' | h1' <;> cases h1'
  exact ⟨heq, hcost, hcong⟩

end DefsWitness

end Papers.arxiv_2406_09769
