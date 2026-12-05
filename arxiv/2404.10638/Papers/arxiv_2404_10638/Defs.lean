module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rockel-Wolff, "A Fast
   3-Approximation for the Capacitated Tree Cover Problem with Edge Loads", arXiv:2404.10638
   (v1), https://arxiv.org/abs/2404.10638. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Optimization.Combinatorial.SpanningTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Capacitated Tree Cover with Edge Loads: Core Definitions and LP Formulations

This module defines the capacitated tree cover problem with edge loads and its two linear
programming relaxations (`x`-variables (1)--(4) and `y`-variables (5)--(8)) from Sections 1--3
of Benjamin Rockel-Wolff, *"A Fast 3-Approximation for the Capacitated Tree Cover Problem with
Edge Loads"* (`arXiv:2404.10638v1`).

## Main declarations

* `Papers.arxiv_2404_10638.MetricEdgeWeight`: nonnegative symmetric edge weights satisfying
  zero diagonal values and the triangle inequality on `Sym2 V`.
* `Papers.arxiv_2404_10638.TreeCoverInstance`: problem instance `(b, c, u, γ)` on a vertex
  type `V` (allowing `b v ∈ [0, 1]` for contracted instances, with
  `TreeCoverInstance.HasStrictVertexLoads` asserting `b v < 1`).
* `Papers.arxiv_2404_10638.IsFeasibleForest`, `Papers.arxiv_2404_10638.forestCost`,
  `Papers.arxiv_2404_10638.optVal`: integral feasible forest covers and optimal objective value.
* `Papers.arxiv_2404_10638.IsLPFeasibleX`, `Papers.arxiv_2404_10638.IsLPFeasibleY`,
  `Papers.arxiv_2404_10638.lpObjX`, `Papers.arxiv_2404_10638.lpObjY`: the `x` and `y` LP
  relaxations over a finite graph `G : SimpleGraph V`, together with `xOfY`, `yOfX`, equivalence
  lemmas, and integral-to-LP relaxation (`integral_forest_isLPFeasibleX`,
  `integral_forest_lpObjX_eq`).
* `Papers.arxiv_2404_10638.supportGraph`, `Papers.arxiv_2404_10638.slack`,
  `Papers.arxiv_2404_10638.IsTightEdge`, `Papers.arxiv_2404_10638.IsTightSet`: LP support
  graph, inequality slack, and tightness notions.
* `Papers.arxiv_2404_10638.witnessInstance`: concrete non-vacuity witness on `Fin 3`.

## Source correspondence

* Section 1 (`TreeCover.tex:60-63`): `MetricEdgeWeight`, `TreeCoverInstance`,
  `TreeCoverInstance.HasStrictVertexLoads`, `IsFeasibleForest`, `forestCost`.
* Section 3 (`TreeCover.tex:88-119`): `inducedEdges`, `IsLPFeasibleX`,
  `IsLPFeasibleY`, `lpObjX`, `lpObjY`, `xOfY`, `yOfX`, `supportGraph`, `edgeLoadFrac`, `slack`,
  `IsTightEdge`, `IsTightSet`, `TreeCoverInstance.HasBoundedEdgeCosts`.

## Formalization Notes

* In LP forest constraint (2)/(6) (`TreeCover.tex:100,108`), the nonempty requirement
  `A.Nonempty` is guarded explicitly, since `0 ≤ |∅| - 1 = -1` fails for `A = ∅`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2404_10638

section MetricAndInstance

/-- A nonnegative symmetric weight function on unordered vertex pairs `Sym2 V` satisfying zero
diagonal values and the triangle inequality. -/
structure MetricEdgeWeight (V : Type*) (w : Sym2 V → ℝ) : Prop where
  /-- Edge weights are nonnegative. -/
  nonneg : ∀ e : Sym2 V, 0 ≤ w e
  /-- Diagonal pairs have zero weight. -/
  diag_zero : ∀ v : V, w s(v, v) = 0
  /-- Metric triangle inequality on vertex triples. -/
  tri : ∀ x y z : V, w s(x, z) ≤ w s(x, y) + w s(y, z)

theorem MetricEdgeWeight.diag_eq_zero {V : Type*} {w : Sym2 V → ℝ}
    (hw : MetricEdgeWeight V w) {e : Sym2 V} (he : e.IsDiag) : w e = 0 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy : x = y := Sym2.mk_isDiag_iff.mp he
    subst hxy
    exact hw.diag_zero x

/-- An instance of the capacitated tree cover problem with edge loads on a vertex type `V`.
The base bound `b v ≤ 1` accommodates both input instances (`b v < 1`, captured by
`HasStrictVertexLoads`) and contracted instances (`b'(v_A) ∈ [0, 1]`). -/
structure TreeCoverInstance (V : Type*) where
  /-- Vertex loads `b : V → ℝ`. -/
  b : V → ℝ
  /-- Edge costs `c : Sym2 V → ℝ`. -/
  c : Sym2 V → ℝ
  /-- Edge loads `u : Sym2 V → ℝ`. -/
  u : Sym2 V → ℝ
  /-- Facility opening cost `γ ≥ 0`. -/
  gamma : ℝ
  /-- Every vertex load is nonnegative. -/
  b_nonneg : ∀ v : V, 0 ≤ b v
  /-- Every vertex load is at most `1`. -/
  b_le_one : ∀ v : V, b v ≤ 1
  /-- Edge costs are metric and nonnegative. -/
  c_metric : MetricEdgeWeight V c
  /-- Edge loads are metric and nonnegative. -/
  u_metric : MetricEdgeWeight V u
  /-- Monotonicity coupling edge loads and edge costs: `u(e) < u(f) → c(e) ≤ c(f)`. -/
  u_lt_imp_c_le : ∀ e f : Sym2 V, u e < u f → c e ≤ c f
  /-- Facility opening cost is nonnegative. -/
  gamma_nonneg : 0 ≤ gamma

/-- Standard input condition `b v < 1` for all `v : V` (`TreeCover.tex:60`). -/
@[expose] def TreeCoverInstance.HasStrictVertexLoads {V : Type*}
    (I : TreeCoverInstance V) : Prop :=
  ∀ v : V, I.b v < 1

theorem TreeCoverInstance.hasStrictVertexLoads_def {V : Type*} (I : TreeCoverInstance V) :
    I.HasStrictVertexLoads = ∀ v : V, I.b v < 1 := rfl

@[simp]
theorem TreeCoverInstance.hasStrictVertexLoads_iff {V : Type*} (I : TreeCoverInstance V) :
    I.HasStrictVertexLoads ↔ ∀ v : V, I.b v < 1 := Iff.rfl

/-- Standard assumption `c(e) ≤ γ` for all edges `e` (`TreeCover.tex:90`). -/
@[expose] def TreeCoverInstance.HasBoundedEdgeCosts {V : Type*}
    (I : TreeCoverInstance V) : Prop :=
  ∀ e : Sym2 V, I.c e ≤ I.gamma

theorem TreeCoverInstance.hasBoundedEdgeCosts_def {V : Type*} (I : TreeCoverInstance V) :
    I.HasBoundedEdgeCosts = ∀ e : Sym2 V, I.c e ≤ I.gamma := rfl

@[simp]
theorem TreeCoverInstance.hasBoundedEdgeCosts_iff {V : Type*} (I : TreeCoverInstance V) :
    I.HasBoundedEdgeCosts ↔ ∀ e : Sym2 V, I.c e ≤ I.gamma := Iff.rfl

lemma TreeCoverInstance.c_nonneg {V : Type*} (I : TreeCoverInstance V) (e : Sym2 V) :
    0 ≤ I.c e := I.c_metric.nonneg e

lemma TreeCoverInstance.u_nonneg {V : Type*} (I : TreeCoverInstance V) (e : Sym2 V) :
    0 ≤ I.u e := I.u_metric.nonneg e

lemma TreeCoverInstance.one_add_u_pos {V : Type*} (I : TreeCoverInstance V) (e : Sym2 V) :
    0 < 1 + I.u e := by
  have := I.u_nonneg e
  linarith

/-- Total load of an explicit pair `(S, E)` of vertices and edges. -/
@[expose] noncomputable def treeLoad {V : Type*} (I : TreeCoverInstance V) (S : Finset V)
    (E : Finset (Sym2 V)) : ℝ :=
  (∑ v ∈ S, I.b v) + ∑ e ∈ E, I.u e

theorem treeLoad_def {V : Type*} (I : TreeCoverInstance V) (S : Finset V)
    (E : Finset (Sym2 V)) :
    treeLoad I S E = (∑ v ∈ S, I.b v) + ∑ e ∈ E, I.u e := rfl

end MetricAndInstance

section InducedEdgesAndLoad

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of edges of `G : SimpleGraph V` whose endpoints both lie in `A : Finset V`. -/
@[expose] def inducedEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ A

theorem inducedEdges_def (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    inducedEdges G A = G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ A := rfl

@[simp]
theorem mem_inducedEdges_iff {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V}
    {e : Sym2 V} :
    e ∈ inducedEdges G A ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ A := by
  simp [inducedEdges_def]

theorem mem_inducedEdges_mk_iff {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V}
    {u v : V} :
    s(u, v) ∈ inducedEdges G A ↔ G.Adj u v ∧ u ∈ A ∧ v ∈ A := by
  rw [mem_inducedEdges_iff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h; exact ⟨h u (by simp), h v (by simp)⟩
  · rintro ⟨hu, hv⟩ w hw
    simp only [Sym2.mem_iff] at hw
    rcases hw with rfl | rfl <;> assumption

theorem inducedEdges_mono_left {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (hG : G₁ ≤ G₂) (A : Finset V) :
    inducedEdges G₁ A ⊆ inducedEdges G₂ A := by
  intro e he
  rw [mem_inducedEdges_iff] at he ⊢
  exact ⟨SimpleGraph.edgeFinset_subset_edgeFinset.mpr hG he.1, he.2⟩

theorem inducedEdges_mono_right (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hAB : A ⊆ B) : inducedEdges G A ⊆ inducedEdges G B := by
  intro e he
  rw [mem_inducedEdges_iff] at he ⊢
  exact ⟨he.1, fun v hv ↦ hAB (he.2 v hv)⟩

@[simp]
theorem inducedEdges_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    inducedEdges G ∅ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  have h := (mem_inducedEdges_iff.mp he).2
  induction e using Sym2.inductionOn with
  | _ u _ => exact Finset.notMem_empty u (h u (by simp))

theorem inducedEdges_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    inducedEdges G {v} = ∅ := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [mem_inducedEdges_mk_iff, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨hxy, rfl, rfl⟩
    exact hxy.ne rfl

@[simp]
theorem inducedEdges_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    inducedEdges G Finset.univ = G.edgeFinset := by
  ext e
  simp [mem_inducedEdges_iff]

/-- Edges of `G` inside `A ∪ B` split into `E(G[A])`, `E(G[B])`, and crossing edges. -/
theorem inducedEdges_union_of_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} :
    inducedEdges G (A ∪ B) =
      inducedEdges G A ∪ inducedEdges G B ∪
        ((inducedEdges G (A ∪ B) \ inducedEdges G A) \ inducedEdges G B) := by
  ext e
  simp only [Finset.mem_union, Finset.mem_sdiff, mem_inducedEdges_iff]
  constructor
  · intro he
    by_cases hA : ∀ v ∈ e, v ∈ A
    · exact Or.inl (Or.inl ⟨he.1, hA⟩)
    · by_cases hB : ∀ v ∈ e, v ∈ B
      · exact Or.inl (Or.inr ⟨he.1, hB⟩)
      · exact Or.inr ⟨⟨he, fun h ↦ hA h.2⟩, fun h ↦ hB h.2⟩
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨⟨he, _⟩, _⟩)
    · exact ⟨h1, fun v hv ↦ Or.inl (h2 v hv)⟩
    · exact ⟨h1, fun v hv ↦ Or.inr (h2 v hv)⟩
    · exact he

/-- For disjoint `A` and `B`, `inducedEdges G A` and `inducedEdges G B` are disjoint. -/
theorem disjoint_inducedEdges_of_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B) :
    Disjoint (inducedEdges G A) (inducedEdges G B) := by
  rw [Finset.disjoint_left]
  intro e heA heB
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [mem_inducedEdges_mk_iff] at heA heB
    exact Finset.disjoint_left.mp hdisj heA.2.1 heB.2.1

/-- The total load (vertices plus edges) of a vertex set `S` in a subgraph `F`. -/
@[expose] noncomputable def componentLoad (I : TreeCoverInstance V) (F : SimpleGraph V)
    [DecidableRel F.Adj] (S : Finset V) : ℝ :=
  (∑ v ∈ S, I.b v) + ∑ e ∈ inducedEdges F S, I.u e

theorem componentLoad_def (I : TreeCoverInstance V) (F : SimpleGraph V)
    [DecidableRel F.Adj] (S : Finset V) :
    componentLoad I F S = (∑ v ∈ S, I.b v) + ∑ e ∈ inducedEdges F S, I.u e := rfl

end InducedEdgesAndLoad

section FeasibleForest

/-- Vertex finset of a connected component `C : F.ConnectedComponent`. -/
@[expose] noncomputable def componentVerts {V : Type*} [Fintype V] (F : SimpleGraph V)
    (C : F.ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ F.connectedComponentMk v = C

theorem componentVerts_def {V : Type*} [Fintype V] (F : SimpleGraph V)
    (C : F.ConnectedComponent) :
    @componentVerts V _ F C =
      let _ := Classical.propDecidable
      Finset.univ.filter fun v ↦ F.connectedComponentMk v = C := by
  classical
  rfl

@[simp]
theorem mem_componentVerts_iff {V : Type*} [Fintype V] {F : SimpleGraph V}
    {C : F.ConnectedComponent} {v : V} :
    v ∈ componentVerts F C ↔ F.connectedComponentMk v = C := by
  classical
  simp [componentVerts]

/-- Edges of `F` with both endpoints in component `C` are those with one endpoint in `C`. -/
theorem inducedEdges_componentVerts {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (C : F.ConnectedComponent) :
    inducedEdges F (componentVerts F C) =
      F.edgeFinset.filter fun e ↦ ∃ v ∈ e, v ∈ componentVerts F C := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [mem_inducedEdges_mk_iff, mem_componentVerts_iff, Finset.mem_filter,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨hadj, hu, _⟩
      exact ⟨hadj, u, by simp, hu⟩
    · rintro ⟨hadj, w, hw, hwC⟩
      have heq : F.connectedComponentMk u = F.connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
      simp only [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact ⟨hadj, hwC, heq.symm.trans hwC⟩
      · exact ⟨hadj, heq.trans hwC, hwC⟩

/-- An integral forest cover `F : SimpleGraph V` is feasible if `F` is acyclic and every connected
component has total vertex plus edge load at most `1` (`TreeCover.tex:60-63`). -/
@[expose] def IsFeasibleForest {V : Type*} [Fintype V] (I : TreeCoverInstance V)
    (F : SimpleGraph V) : Prop :=
  F.IsAcyclic ∧
    ∀ C : F.ConnectedComponent,
      let _ := Classical.propDecidable
      componentLoad I F (componentVerts F C) ≤ 1

theorem isFeasibleForest_def {V : Type*} [Fintype V] (I : TreeCoverInstance V)
    (F : SimpleGraph V) :
    IsFeasibleForest I F ↔
      F.IsAcyclic ∧
        ∀ C : F.ConnectedComponent,
          let _ := Classical.propDecidable
          componentLoad I F (componentVerts F C) ≤ 1 := by
  classical
  rfl

theorem inducedEdges_congr_decidable {V : Type*} [Fintype V] (F : SimpleGraph V)
    (S : Finset V) (d₁ d₂ : DecidableEq V) (r₁ r₂ : DecidableRel F.Adj) :
    @inducedEdges V _ d₁ F r₁ S = @inducedEdges V _ d₂ F r₂ S := by
  ext e
  simp only [mem_inducedEdges_iff, SimpleGraph.mem_edgeFinset]

theorem componentLoad_congr_decidable {V : Type*} [Fintype V] (I : TreeCoverInstance V)
    (F : SimpleGraph V) (S : Finset V)
    (d₁ d₂ : DecidableEq V) (r₁ r₂ : DecidableRel F.Adj) :
    @componentLoad V _ d₁ I F r₁ S = @componentLoad V _ d₂ I F r₂ S := by
  simp only [componentLoad_def]
  rw [inducedEdges_congr_decidable F S d₁ d₂ r₁ r₂]

theorem isFeasibleForest_iff {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) (F : SimpleGraph V) [DecidableRel F.Adj] :
    IsFeasibleForest I F ↔
      F.IsAcyclic ∧
        ∀ C : F.ConnectedComponent, componentLoad I F (componentVerts F C) ≤ 1 := by
  rw [isFeasibleForest_def]
  refine and_congr_right fun _ ↦ forall_congr' fun C ↦ ?_
  dsimp only
  convert Iff.rfl using 2
  exact componentLoad_congr_decidable I F (componentVerts F C) _ _ _ _

/-- Objective cost `∑_{e ∈ E(F)} c(e) + γ * |Comp(F)|` of a forest `F` (`TreeCover.tex:61`). -/
@[expose] noncomputable def forestCost {V : Type*} [Fintype V] (I : TreeCoverInstance V)
    (F : SimpleGraph V) : ℝ := by
  classical
  exact (∑ e ∈ F.edgeFinset, I.c e) + I.gamma * (Nat.card F.ConnectedComponent : ℝ)

/-- `forestCost` expressed with an explicit `[DecidableRel F.Adj]` instance. -/
@[expose] noncomputable def forestCostWith {V : Type*} [Fintype V] (I : TreeCoverInstance V)
    (F : SimpleGraph V) [DecidableRel F.Adj] : ℝ :=
  (∑ e ∈ F.edgeFinset, I.c e) + I.gamma * (Nat.card F.ConnectedComponent : ℝ)

theorem forestCost_eq_forestCostWith {V : Type*} [Fintype V] (I : TreeCoverInstance V)
    (F : SimpleGraph V) [DecidableRel F.Adj] :
    forestCost I F = forestCostWith I F := by
  classical
  simp only [forestCost, forestCostWith]
  congr 1
  congr 1
  ext e
  simp

/-- The empty forest `⊥` is always feasible for any `TreeCoverInstance`. -/
theorem isFeasibleForest_bot {V : Type*} [Fintype V] (I : TreeCoverInstance V) :
    IsFeasibleForest I (⊥ : SimpleGraph V) := by
  classical
  rw [isFeasibleForest_iff]
  refine ⟨SimpleGraph.isAcyclic_bot, fun C ↦ ?_⟩
  refine SimpleGraph.ConnectedComponent.ind (fun r ↦ ?_) C
  have hS : componentVerts (⊥ : SimpleGraph V) ((⊥ : SimpleGraph V).connectedComponentMk r) =
      {r} := by
    ext v
    simp [SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_bot]
  have hE : inducedEdges (⊥ : SimpleGraph V) {r} = ∅ := inducedEdges_singleton _ r
  rw [componentLoad_def, hS, hE]
  simpa using I.b_le_one r

lemma forestCost_nonneg {V : Type*} [Fintype V] (I : TreeCoverInstance V) (F : SimpleGraph V) :
    0 ≤ forestCost I F := by
  classical
  unfold forestCost
  refine add_nonneg (Finset.sum_nonneg fun e _ ↦ I.c_nonneg e) ?_
  exact mul_nonneg I.gamma_nonneg (Nat.cast_nonneg _)

/-- Optimal integral objective value `OPT(I)` over feasible forests on `V`. -/
noncomputable def optVal {V : Type*} [Fintype V] (I : TreeCoverInstance V) : ℝ := by
  classical
  let S : Finset (SimpleGraph V) := Finset.univ.filter fun F ↦ IsFeasibleForest I F
  have hS : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isFeasibleForest_bot I⟩⟩
  exact (S.image (forestCost I)).min' (Finset.Nonempty.image hS _)

theorem optVal_le_forestCost {V : Type*} [Fintype V] (I : TreeCoverInstance V) {F : SimpleGraph V}
    (hF : IsFeasibleForest I F) : optVal I ≤ forestCost I F := by
  classical
  unfold optVal
  apply Finset.min'_le
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩)

/-- Every instance admits an optimal integral feasible forest realizing `optVal I`. -/
theorem exists_optimal_forest {V : Type*} [Fintype V] (I : TreeCoverInstance V) :
    ∃ F : SimpleGraph V, IsFeasibleForest I F ∧ forestCost I F = optVal I := by
  classical
  let S : Finset (SimpleGraph V) := Finset.univ.filter fun F ↦ IsFeasibleForest I F
  have hS : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isFeasibleForest_bot I⟩⟩
  have hmem := Finset.min'_mem (S.image (forestCost I)) (Finset.Nonempty.image hS _)
  rw [Finset.mem_image] at hmem
  obtain ⟨F, hFS, hFeq⟩ := hmem
  exact ⟨F, (Finset.mem_filter.mp hFS).2, hFeq⟩

end FeasibleForest

section ConversionAndSupport

variable {V : Type*}

/-- Conversion `x(e) = y(e) / (1 + u(e))`. -/
@[expose] noncomputable def xOfY (I : TreeCoverInstance V) (y : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  y e / (1 + I.u e)

@[simp]
theorem xOfY_apply (I : TreeCoverInstance V) (y : Sym2 V → ℝ) (e : Sym2 V) :
    xOfY I y e = y e / (1 + I.u e) := rfl

/-- Conversion `y(e) = (1 + u(e)) * x(e)`. -/
@[expose] noncomputable def yOfX (I : TreeCoverInstance V) (x : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  (1 + I.u e) * x e

@[simp]
theorem yOfX_apply (I : TreeCoverInstance V) (x : Sym2 V → ℝ) (e : Sym2 V) :
    yOfX I x e = (1 + I.u e) * x e := rfl

@[simp]
theorem xOfY_yOfX (I : TreeCoverInstance V) (x : Sym2 V → ℝ) :
    xOfY I (yOfX I x) = x := by
  ext e
  have hpos := (I.one_add_u_pos e).ne'
  simp [xOfY_apply, yOfX_apply, hpos]

@[simp]
theorem yOfX_xOfY (I : TreeCoverInstance V) (y : Sym2 V → ℝ) :
    yOfX I (xOfY I y) = y := by
  ext e
  have hpos := (I.one_add_u_pos e).ne'
  simp [xOfY_apply, yOfX_apply, mul_div_cancel₀ _ hpos]

/-- Fractional edge load `u_x(e) = x(e) * u(e)` (`TreeCover.tex:113`). -/
@[expose] noncomputable def edgeLoadFrac (I : TreeCoverInstance V) (x : Sym2 V → ℝ)
    (e : Sym2 V) : ℝ :=
  x e * I.u e

@[simp]
theorem edgeLoadFrac_apply (I : TreeCoverInstance V) (x : Sym2 V → ℝ) (e : Sym2 V) :
    edgeLoadFrac I x e = x e * I.u e := rfl

/-- An edge `e` is tight for `y` if `y(e) = 1 + u(e)` (`TreeCover.tex:118`). -/
@[expose] def IsTightEdge (I : TreeCoverInstance V) (y : Sym2 V → ℝ) (e : Sym2 V) : Prop :=
  y e = 1 + I.u e

theorem isTightEdge_def (I : TreeCoverInstance V) (y : Sym2 V → ℝ) (e : Sym2 V) :
    IsTightEdge I y e ↔ y e = 1 + I.u e := Iff.rfl

theorem isTightEdge_iff_x_eq_one (I : TreeCoverInstance V) (y : Sym2 V → ℝ) (e : Sym2 V) :
    IsTightEdge I y e ↔ xOfY I y e = 1 := by
  rw [isTightEdge_def, xOfY_apply, div_eq_one_iff_eq (I.one_add_u_pos e).ne']

/-- The support graph `G_x` of an LP solution `x` on `G`, consisting of edges with `x(e) > 0`. -/
@[expose] def supportGraph (G : SimpleGraph V) (x : Sym2 V → ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ 0 < x s(u, v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

theorem supportGraph_adj_iff (G : SimpleGraph V) (x : Sym2 V → ℝ) (u v : V) :
    (supportGraph G x).Adj u v ↔ G.Adj u v ∧ 0 < x s(u, v) := Iff.rfl

theorem supportGraph_le (G : SimpleGraph V) (x : Sym2 V → ℝ) : supportGraph G x ≤ G :=
  fun _ _ h ↦ h.1

theorem mem_edgeFinset_supportGraph_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℝ) [DecidableRel (supportGraph G x).Adj] {e : Sym2 V} :
    e ∈ (supportGraph G x).edgeFinset ↔ e ∈ G.edgeFinset ∧ 0 < x e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, supportGraph_adj_iff]

end ConversionAndSupport

section LPRelaxations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasibility of fractional edge variables `x : Sym2 V → ℝ` for LP (1)--(4)
(`TreeCover.tex:98-103`) restricted to edges of `G : SimpleGraph V`.
Note the `A.Nonempty` guard on the forest inequality. -/
structure IsLPFeasibleX (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℝ) : Prop where
  /-- Variables outside `G` vanish. -/
  support_subset : ∀ e : Sym2 V, e ∉ G.edgeFinset → x e = 0
  /-- Nonnegativity `0 ≤ x(e)`. -/
  nonneg : ∀ e : Sym2 V, 0 ≤ x e
  /-- Upper bound `x(e) ≤ 1`. -/
  le_one : ∀ e : Sym2 V, x e ≤ 1
  /-- Forest inequalities (2): `∑_{e ∈ E(G[A])} x(e) ≤ |A| - 1` for nonempty `A`. -/
  forest : ∀ A : Finset V, A.Nonempty →
    ∑ e ∈ inducedEdges G A, x e ≤ (A.card : ℝ) - 1
  /-- Load inequalities (3): `∑_{e ∈ E(G[A])} (1 + u(e)) * x(e) ≤ |A| - ∑_{v ∈ A} b(v)`. -/
  load : ∀ A : Finset V,
    ∑ e ∈ inducedEdges G A, (1 + I.u e) * x e ≤ (A.card : ℝ) - ∑ v ∈ A, I.b v

/-- Feasibility of rescaled variables `y : Sym2 V → ℝ` for LP (5)--(8) (`TreeCover.tex:106-111`)
restricted to edges of `G : SimpleGraph V`. -/
structure IsLPFeasibleY (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) : Prop where
  /-- Variables outside `G` vanish. -/
  support_subset : ∀ e : Sym2 V, e ∉ G.edgeFinset → y e = 0
  /-- Nonnegativity `0 ≤ y(e)`. -/
  nonneg : ∀ e : Sym2 V, 0 ≤ y e
  /-- Upper bound `y(e) ≤ 1 + u(e)` (8). -/
  le_one_add_u : ∀ e : Sym2 V, y e ≤ 1 + I.u e
  /-- Forest inequalities (6): `∑_{e ∈ E(G[A])} y(e)/(1+u(e)) ≤ |A| - 1` for nonempty `A`. -/
  forest : ∀ A : Finset V, A.Nonempty →
    ∑ e ∈ inducedEdges G A, y e / (1 + I.u e) ≤ (A.card : ℝ) - 1
  /-- Load inequalities (7): `∑_{e ∈ E(G[A])} y(e) ≤ |A| - ∑_{v ∈ A} b(v)`. -/
  load : ∀ A : Finset V,
    ∑ e ∈ inducedEdges G A, y e ≤ (A.card : ℝ) - ∑ v ∈ A, I.b v

/-- LP objective in `x`-variables: `∑_{e ∈ E(G)} c(e) x(e) + γ(|V| - ∑_{e ∈ E(G)} x(e))`. -/
@[expose] noncomputable def lpObjX (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : Sym2 V → ℝ) : ℝ :=
  (∑ e ∈ G.edgeFinset, I.c e * x e) + I.gamma * ((Fintype.card V : ℝ) - ∑ e ∈ G.edgeFinset, x e)

omit [DecidableEq V] in
theorem lpObjX_def (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℝ) :
    lpObjX I G x =
      (∑ e ∈ G.edgeFinset, I.c e * x e) +
        I.gamma * ((Fintype.card V : ℝ) - ∑ e ∈ G.edgeFinset, x e) := rfl

/-- LP objective in `y`-variables (`TreeCover.tex:107`). -/
@[expose] noncomputable def lpObjY (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : Sym2 V → ℝ) : ℝ :=
  (∑ e ∈ G.edgeFinset, (I.c e / (1 + I.u e)) * y e) +
    I.gamma * ((Fintype.card V : ℝ) - ∑ e ∈ G.edgeFinset, y e / (1 + I.u e))

omit [DecidableEq V] in
theorem lpObjY_def (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) :
    lpObjY I G y =
      (∑ e ∈ G.edgeFinset, (I.c e / (1 + I.u e)) * y e) +
        I.gamma * ((Fintype.card V : ℝ) - ∑ e ∈ G.edgeFinset, y e / (1 + I.u e)) := rfl

omit [DecidableEq V] in
/-- Equivalent `y`-objective written as `γ|V| + ∑_{e ∈ E(G)} ((c(e) - γ)/(1 + u(e))) y(e)`. -/
theorem lpObjY_eq_sum_reduced (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) :
    lpObjY I G y =
      I.gamma * (Fintype.card V : ℝ) +
        ∑ e ∈ G.edgeFinset, ((I.c e - I.gamma) / (1 + I.u e)) * y e := by
  rw [lpObjY_def, mul_sub, Finset.mul_sum]
  have hsub :
      (∑ e ∈ G.edgeFinset, (I.c e / (1 + I.u e)) * y e) +
        (I.gamma * (Fintype.card V : ℝ) -
          ∑ e ∈ G.edgeFinset, I.gamma * (y e / (1 + I.u e))) =
        I.gamma * (Fintype.card V : ℝ) +
          ∑ e ∈ G.edgeFinset,
            ((I.c e / (1 + I.u e)) * y e - I.gamma * (y e / (1 + I.u e))) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsub]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

omit [DecidableEq V] in
theorem lpObjX_xOfY (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) :
    lpObjX I G (xOfY I y) = lpObjY I G y := by
  simp only [lpObjX_def, lpObjY_def, xOfY_apply]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

omit [DecidableEq V] in
theorem lpObjY_yOfX (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℝ) :
    lpObjY I G (yOfX I x) = lpObjX I G x := by
  simpa using (lpObjX_xOfY I G (yOfX I x)).symm

theorem isLPFeasibleX_xOfY_iff {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {y : Sym2 V → ℝ} :
    IsLPFeasibleX I G (xOfY I y) ↔ IsLPFeasibleY I G y := by
  constructor
  · intro hx
    refine ⟨fun e he ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun A hA ↦ ?_, fun A ↦ ?_⟩
    · have := hx.support_subset e he
      rw [xOfY_apply, div_eq_zero_iff] at this
      exact this.resolve_right (I.one_add_u_pos e).ne'
    · have h0 := hx.nonneg e
      rw [xOfY_apply] at h0
      exact (div_nonneg_iff.mp h0).elim (fun h ↦ h.1)
        (fun h ↦ absurd h.2 (not_le_of_gt (I.one_add_u_pos e)))
    · have h1 := hx.le_one e
      rw [xOfY_apply, div_le_one (I.one_add_u_pos e)] at h1
      exact h1
    · simpa [xOfY_apply] using hx.forest A hA
    · have hld := hx.load A
      refine le_trans (Finset.sum_le_sum fun e _ ↦ ?_) hld
      have hpos := (I.one_add_u_pos e).ne'
      simp [xOfY_apply, mul_div_cancel₀ _ hpos]
  · intro hy
    refine ⟨fun e he ↦ by simp [xOfY_apply, hy.support_subset e he],
      fun e ↦ div_nonneg (hy.nonneg e) (I.one_add_u_pos e).le,
      fun e ↦ (div_le_one (I.one_add_u_pos e)).mpr (hy.le_one_add_u e),
      fun A hA ↦ by simpa [xOfY_apply] using hy.forest A hA,
      fun A ↦ ?_⟩
    have hld := hy.load A
    refine le_trans (Finset.sum_le_sum fun e _ ↦ ?_) hld
    have hpos := (I.one_add_u_pos e).ne'
    simp [xOfY_apply, mul_div_cancel₀ _ hpos]

theorem isLPFeasibleY_yOfX_iff {I : TreeCoverInstance V} {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : Sym2 V → ℝ} :
    IsLPFeasibleY I G (yOfX I x) ↔ IsLPFeasibleX I G x := by
  simpa using (isLPFeasibleX_xOfY_iff (I := I) (G := G) (y := yOfX I x)).symm

/-- Characteristic edge indicator `1_{e ∈ E(F)}` of an integral forest `F`. -/
@[expose] noncomputable def indicatorOfForest (F : SimpleGraph V) [DecidableRel F.Adj]
    (e : Sym2 V) : ℝ :=
  if e ∈ F.edgeFinset then 1 else 0

@[simp]
theorem indicatorOfForest_apply (F : SimpleGraph V) [DecidableRel F.Adj] (e : Sym2 V) :
    indicatorOfForest F e = if e ∈ F.edgeFinset then 1 else 0 := rfl

omit [DecidableEq V] in
/-- Component count of an acyclic graph `F` equals `|V| - |E(F)|`. -/
lemma card_connectedComponent_of_isAcyclic (F : SimpleGraph V) [DecidableRel F.Adj]
    (hF : F.IsAcyclic) :
    F.edgeFinset.card + Nat.card F.ConnectedComponent = Fintype.card V := by
  have hsub : (F.edgeFinset : Set (Sym2 V)) ⊆ F.edgeSet := by simp
  have hnc := SimpleGraph.card_add_card_connectedComponent_of_subset_edgeSet_fintype hsub
    (by simpa [SimpleGraph.fromEdgeSet_edgeSet] using hF)
  simpa [SimpleGraph.fromEdgeSet_edgeSet] using hnc

private lemma forest_inducedEdges_card_le (F : SimpleGraph V) [DecidableRel F.Adj]
    (hF : F.IsAcyclic) {A : Finset V} (hA : A.Nonempty) :
    ((inducedEdges F A).card : ℝ) ≤ (A.card : ℝ) - 1 := by
  classical
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (inducedEdges F A : Set (Sym2 V))
  have hHF : H ≤ F := (SimpleGraph.fromEdgeSet_le F).mpr fun e he ↦
    SimpleGraph.mem_edgeFinset.mp (mem_inducedEdges_iff.mp he.1).1
  have hHacyc : H.IsAcyclic := hF.anti hHF
  have hHsub : (inducedEdges F A : Set (Sym2 V)) ⊆ F.edgeSet := fun e he ↦
    SimpleGraph.mem_edgeFinset.mp (mem_inducedEdges_iff.mp he).1
  have hcard :
      (inducedEdges F A).card + Nat.card H.ConnectedComponent = Fintype.card V :=
    SimpleGraph.card_add_card_connectedComponent_of_subset_edgeSet_fintype hHsub hHacyc
  have hHad : ∀ u v : V, H.Adj u v → u ∈ A ∧ v ∈ A := by
    intro u v huv
    have hm : s(u, v) ∈ H.edgeSet := (SimpleGraph.mem_edgeSet H).mpr huv
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hm
    exact (mem_inducedEdges_mk_iff.mp hm.1).2
  have hreach_out : ∀ {u v : V}, H.Reachable u v → u ∉ A → u = v := by
    intro u v ⟨p⟩ hu
    induction p with
    | nil => rfl
    | cons hadj _ _ => exact absurd (hHad _ _ hadj).1 hu
  have hpos : 1 ≤ A.card := Finset.Nonempty.card_pos hA
  obtain ⟨a₀, ha₀⟩ := hA
  let f : {v : V // v ∉ A} ⊕ Unit → H.ConnectedComponent := fun s ↦ match s with
    | .inl ⟨v, _⟩ => H.connectedComponentMk v
    | .inr () => H.connectedComponentMk a₀
  have hinj : Function.Injective f := by
    rintro (⟨v₁, hv₁⟩ | ⟨⟩) (⟨v₂, hv₂⟩ | ⟨⟩) heq
    · have hr : H.Reachable v₁ v₂ := SimpleGraph.ConnectedComponent.eq.mp heq
      exact congrArg Sum.inl (Subtype.ext (hreach_out hr hv₁))
    · have hr : H.Reachable v₁ a₀ := SimpleGraph.ConnectedComponent.eq.mp heq
      exact absurd (hreach_out hr hv₁ ▸ ha₀) hv₁
    · have hr : H.Reachable v₂ a₀ := (SimpleGraph.ConnectedComponent.eq.mp heq).symm
      exact absurd (hreach_out hr hv₂ ▸ ha₀) hv₂
    · rfl
  have hle_comp : Aᶜ.card + 1 ≤ Nat.card H.ConnectedComponent := by
    have hcard_out : Fintype.card {v : V // v ∉ A} = Aᶜ.card := by
      rw [Fintype.card_subtype_compl (fun v ↦ v ∈ A), Fintype.card_coe A, Finset.card_compl]
    have hcard_dom : Nat.card ({v : V // v ∉ A} ⊕ Unit) = Aᶜ.card + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit, hcard_out]
    rw [← hcard_dom]
    exact Nat.card_le_card_of_injective f hinj
  have hcompl : Aᶜ.card + A.card = Fintype.card V := Finset.card_compl_add_card A
  have hle_nat : (inducedEdges F A).card ≤ A.card - 1 := by omega
  have hle' : ((inducedEdges F A).card : ℝ) ≤ ((A.card - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
  rwa [Nat.cast_sub hpos, Nat.cast_one] at hle'

/-- Every feasible forest `F ≤ G` yields an LP-feasible `x` solution via `indicatorOfForest F`. -/
theorem integral_forest_isLPFeasibleX (I : TreeCoverInstance V) {F G : SimpleGraph V}
    [DecidableRel F.Adj] [DecidableRel G.Adj] (hFG : F ≤ G) (hF : IsFeasibleForest I F) :
    IsLPFeasibleX I G (indicatorOfForest F) := by
  classical
  rw [isFeasibleForest_iff] at hF
  have hAcyc := hF.1
  have hCompLoad := hF.2
  refine ⟨fun e he ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun A hA ↦ ?_, fun A ↦ ?_⟩
  · have : e ∉ F.edgeFinset := fun h ↦ he (SimpleGraph.edgeFinset_subset_edgeFinset.mpr hFG h)
    simp [indicatorOfForest_apply, this]
  · simp only [indicatorOfForest_apply]; split_ifs <;> norm_num
  · simp only [indicatorOfForest_apply]; split_ifs <;> norm_num
  · calc
      ∑ e ∈ inducedEdges G A, indicatorOfForest F e
        = ∑ e ∈ inducedEdges F A, (1 : ℝ) := by
            rw [← Finset.sum_subset (inducedEdges_mono_left hFG A)]
            · refine Finset.sum_congr rfl fun e he ↦ ?_
              simp [indicatorOfForest_apply, (mem_inducedEdges_iff.mp he).1]
            · intro e heG heF
              simp only [indicatorOfForest_apply, ite_eq_right_iff, one_ne_zero, imp_false]
              intro heF'
              exact heF (mem_inducedEdges_iff.mpr ⟨heF', (mem_inducedEdges_iff.mp heG).2⟩)
      _ = ((inducedEdges F A).card : ℝ) := by simp
      _ ≤ (A.card : ℝ) - 1 := forest_inducedEdges_card_le F hAcyc hA
  · have hloadF : ∑ e ∈ inducedEdges G A, (1 + I.u e) * indicatorOfForest F e =
        ∑ e ∈ inducedEdges F A, (1 + I.u e) := by
      rw [← Finset.sum_subset (inducedEdges_mono_left hFG A)]
      · refine Finset.sum_congr rfl fun e he ↦ ?_
        simp [indicatorOfForest_apply, (mem_inducedEdges_iff.mp he).1]
      · intro e heG heF
        simp only [indicatorOfForest_apply, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
        intro heF'
        exfalso
        exact heF (mem_inducedEdges_iff.mpr ⟨heF', (mem_inducedEdges_iff.mp heG).2⟩)
    rw [hloadF, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    let comps : Finset F.ConnectedComponent := Finset.univ.image F.connectedComponentMk
    let Ac : F.ConnectedComponent → Finset V := fun C ↦ A ∩ componentVerts F C
    have hApart : A = comps.biUnion Ac := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, Ac,
        Finset.mem_inter, mem_componentVerts_iff, comps]
      exact ⟨fun hv ↦ ⟨F.connectedComponentMk v, ⟨v, rfl⟩, hv, rfl⟩,
        fun ⟨_, _, hv, _⟩ ↦ hv⟩
    have hAdisj : Set.PairwiseDisjoint (comps : Set F.ConnectedComponent) Ac := by
      intro C₁ _ C₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Ac, Finset.mem_inter, mem_componentVerts_iff] at hv1 hv2
      exact hne (hv1.2.symm.trans hv2.2)
    have hEpart : inducedEdges F A = comps.biUnion (fun C ↦ inducedEdges F (Ac C)) := by
      ext e
      induction e using Sym2.inductionOn with
      | _ u v =>
        simp only [mem_inducedEdges_mk_iff, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
          true_and, Ac, Finset.mem_inter, mem_componentVerts_iff, comps]
        constructor
        · rintro ⟨huv, hu, hv⟩
          exact ⟨F.connectedComponentMk u, ⟨u, rfl⟩, huv, ⟨hu, rfl⟩,
            ⟨hv, (SimpleGraph.ConnectedComponent.eq.mpr huv.reachable).symm⟩⟩
        · rintro ⟨C, _, huv, ⟨hu, _⟩, ⟨hv, _⟩⟩
          exact ⟨huv, hu, hv⟩
    have hEdisj : Set.PairwiseDisjoint (comps : Set F.ConnectedComponent)
        (fun C ↦ inducedEdges F (Ac C)) := by
      intro C₁ hC₁ C₂ hC₂ hne
      exact disjoint_inducedEdges_of_disjoint F (hAdisj hC₁ hC₂ hne)
    rw [hEpart, Finset.card_biUnion hEdisj, Nat.cast_sum, Finset.sum_biUnion hEdisj]
    have hAcard : (A.card : ℝ) = ∑ C ∈ comps, ((Ac C).card : ℝ) := by
      conv_lhs => rw [hApart, Finset.card_biUnion hAdisj, Nat.cast_sum]
    have hAb : ∑ v ∈ A, I.b v = ∑ C ∈ comps, ∑ v ∈ Ac C, I.b v := by
      conv_lhs => rw [hApart, Finset.sum_biUnion hAdisj]
    rw [hAcard, hAb, ← sub_nonneg, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hsum_eq :
        (∑ C ∈ comps, (((Ac C).card : ℝ) - ∑ v ∈ Ac C, I.b v)) -
          ∑ C ∈ comps, (((inducedEdges F (Ac C)).card : ℝ) +
            ∑ e ∈ inducedEdges F (Ac C), I.u e) =
        ∑ C ∈ comps,
          ((((Ac C).card : ℝ) - ∑ v ∈ Ac C, I.b v) -
            (((inducedEdges F (Ac C)).card : ℝ) + ∑ e ∈ inducedEdges F (Ac C), I.u e)) := by
      rw [← Finset.sum_sub_distrib]
    have hsum_nonneg : 0 ≤ ∑ C ∈ comps,
        ((((Ac C).card : ℝ) - ∑ v ∈ Ac C, I.b v) -
          (((inducedEdges F (Ac C)).card : ℝ) + ∑ e ∈ inducedEdges F (Ac C), I.u e)) := by
      refine Finset.sum_nonneg fun C _ ↦ ?_
      by_cases hAc : (Ac C).Nonempty
      · have hcardC : ((inducedEdges F (Ac C)).card : ℝ) ≤ ((Ac C).card : ℝ) - 1 :=
          forest_inducedEdges_card_le F hAcyc hAc
        have hldC : (∑ v ∈ Ac C, I.b v) + ∑ e ∈ inducedEdges F (Ac C), I.u e ≤ 1 := by
          have h1 := hCompLoad C
          rw [componentLoad_def] at h1
          have hsubV : Ac C ⊆ componentVerts F C := Finset.inter_subset_right
          have hsubE : inducedEdges F (Ac C) ⊆ inducedEdges F (componentVerts F C) :=
            inducedEdges_mono_right F hsubV
          have hbv : ∑ v ∈ Ac C, I.b v ≤ ∑ v ∈ componentVerts F C, I.b v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubV fun v _ _ ↦ I.b_nonneg v
          have hue : ∑ e ∈ inducedEdges F (Ac C), I.u e ≤
              ∑ e ∈ inducedEdges F (componentVerts F C), I.u e :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubE fun e _ _ ↦ I.u_nonneg e
          linarith
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hAc
        simp [hAc]
    rw [← hsum_eq] at hsum_nonneg
    linarith

theorem integral_forest_lpObjX_eq (I : TreeCoverInstance V) {F G : SimpleGraph V}
    [DecidableRel F.Adj] [DecidableRel G.Adj] (hFG : F ≤ G) (hF : IsFeasibleForest I F) :
    lpObjX I G (indicatorOfForest F) = forestCost I F := by
  rw [lpObjX_def, forestCost_eq_forestCostWith, forestCostWith]
  have hsub : F.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_subset_edgeFinset.mpr hFG
  have hsum1 : ∑ e ∈ G.edgeFinset, I.c e * indicatorOfForest F e = ∑ e ∈ F.edgeFinset, I.c e := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      simp [indicatorOfForest_apply, he]
    · intro e _ heF
      simp [indicatorOfForest_apply, heF]
  have hsum2 : ∑ e ∈ G.edgeFinset, indicatorOfForest F e = (F.edgeFinset.card : ℝ) := by
    rw [← Finset.sum_subset hsub]
    · have hconst : ∑ e ∈ F.edgeFinset, indicatorOfForest F e = ∑ _e ∈ F.edgeFinset, (1 : ℝ) :=
        Finset.sum_congr rfl fun e he ↦ by simp [indicatorOfForest_apply, he]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    · intro e _ heF
      simp [indicatorOfForest_apply, heF]
  have hcard : (Fintype.card V : ℝ) - (F.edgeFinset.card : ℝ) =
      (Nat.card F.ConnectedComponent : ℝ) := by
    have h := card_connectedComponent_of_isAcyclic F hF.1
    have h' : (F.edgeFinset.card : ℝ) + (Nat.card F.ConnectedComponent : ℝ) =
        (Fintype.card V : ℝ) := by exact_mod_cast h
    linarith
  rw [hsum1, hsum2, hcard]

end LPRelaxations

section SlackAndTightness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Slack `σ(A) = |A| - b(A) - y(E(G[A]))` of load inequality (7) (`TreeCover.tex:191`). -/
@[expose] noncomputable def slack (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : Sym2 V → ℝ) (A : Finset V) : ℝ :=
  (A.card : ℝ) - (∑ v ∈ A, I.b v) - ∑ e ∈ inducedEdges G A, y e

theorem slack_def (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) (A : Finset V) :
    slack I G y A = (A.card : ℝ) - (∑ v ∈ A, I.b v) - ∑ e ∈ inducedEdges G A, y e := rfl

@[simp]
theorem slack_empty (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) : slack I G y ∅ = 0 := by
  simp [slack_def]

@[simp]
theorem slack_singleton (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) (v : V) : slack I G y {v} = 1 - I.b v := by
  simp [slack_def, inducedEdges_singleton]

theorem slack_nonneg_of_feasible (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {y : Sym2 V → ℝ} (hy : IsLPFeasibleY I G y) (A : Finset V) :
    0 ≤ slack I G y A := by
  rw [slack_def]
  linarith [hy.load A]

/-- A vertex set `A` is tight for `y` if `σ(A) = 0`, i.e., (7) holds with equality
(`TreeCover.tex:118`). -/
@[expose] def IsTightSet (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) (A : Finset V) : Prop :=
  slack I G y A = 0

theorem isTightSet_def (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) (A : Finset V) :
    IsTightSet I G y A ↔ slack I G y A = 0 := Iff.rfl

theorem isTightSet_iff_sum_eq (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) (A : Finset V) :
    IsTightSet I G y A ↔ ∑ e ∈ inducedEdges G A, y e = (A.card : ℝ) - ∑ v ∈ A, I.b v := by
  rw [isTightSet_def, slack_def, sub_eq_zero, eq_comm]

theorem slack_eq_sub_x_sub_u_x (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Sym2 V → ℝ) (A : Finset V) :
    slack I G y A =
      (A.card : ℝ) - (∑ v ∈ A, I.b v) -
        (∑ e ∈ inducedEdges G A, xOfY I y e +
          ∑ e ∈ inducedEdges G A, edgeLoadFrac I (xOfY I y) e) := by
  rw [slack_def]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hpos := (I.one_add_u_pos e).ne'
  simp only [xOfY_apply, edgeLoadFrac_apply]
  field_simp [hpos]

end SlackAndTightness

section NonVacuityWitness

private lemma metric_fin3_tri {α : Type*} [DecidableEq α] (w : Sym2 α → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hw : ∀ e : Sym2 α, w e = if e.IsDiag then 0 else a) (x y z : α) :
    w s(x, z) ≤ w s(x, y) + w s(y, z) := by
  rw [hw s(x, z), hw s(x, y), hw s(y, z)]
  by_cases hxz : (s(x, z) : Sym2 α).IsDiag
  · simp only [hxz, ↓reduceIte]; split_ifs <;> linarith
  · simp only [hxz, ↓reduceIte]
    have hne : x ≠ z := fun h ↦ hxz (Sym2.mk_isDiag_iff.mpr h)
    by_cases hxy : (s(x, y) : Sym2 α).IsDiag
    · have hyz : ¬ (s(y, z) : Sym2 α).IsDiag := fun h ↦
        hne ((Sym2.mk_isDiag_iff.mp hxy).trans (Sym2.mk_isDiag_iff.mp h))
      simp [hxy, hyz]
    · simp only [hxy, ↓reduceIte]; split_ifs <;> linarith

/-- Concrete non-vacuity instance on `Fin 3`: `b = (1/2, 1/2, 1/4)`, edge loads `u = 1/4`
off diagonal, edge costs `c = 1` off diagonal, `γ = 1`. -/
noncomputable def witnessInstance : TreeCoverInstance (Fin 3) where
  b v := if v = 2 then 1 / 4 else 1 / 2
  c e := if e.IsDiag then 0 else 1
  u e := if e.IsDiag then 0 else 1 / 4
  gamma := 1
  b_nonneg v := by split_ifs <;> norm_num
  b_le_one v := by split_ifs <;> norm_num
  c_metric :=
    { nonneg := fun e ↦ by split_ifs <;> norm_num
      diag_zero := fun v ↦ by simp
      tri := metric_fin3_tri _ 1 (by norm_num) fun _ ↦ rfl }
  u_metric :=
    { nonneg := fun e ↦ by split_ifs <;> norm_num
      diag_zero := fun v ↦ by simp
      tri := metric_fin3_tri _ (1 / 4) (by norm_num) fun _ ↦ rfl }
  u_lt_imp_c_le := fun e f hlt ↦ by
    by_cases he : e.IsDiag <;> by_cases hf : f.IsDiag
    · simp [he, hf]
    · simp [he, hf]
    · simp only [he, ↓reduceIte, hf] at hlt; linarith
    · simp [he, hf]
  gamma_nonneg := by norm_num

/-- Non-vacuity witness: `witnessInstance` has strict vertex loads, bounded edge costs, and a
nonempty feasible forest `{s(0, 2)}`. -/
theorem witnessInstance_nonvacuous :
    witnessInstance.HasStrictVertexLoads ∧
      witnessInstance.HasBoundedEdgeCosts ∧
      ∃ F : SimpleGraph (Fin 3), F ≠ ⊥ ∧ IsFeasibleForest witnessInstance F := by
  refine ⟨fun v ↦ ?_, fun e ↦ ?_, ?_⟩
  · fin_cases v <;> simp [witnessInstance] <;> norm_num
  · simp [witnessInstance]; split_ifs <;> norm_num
  · let F : SimpleGraph (Fin 3) :=
      { Adj := fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
        symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
          (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩ }
    have hFne : F ≠ ⊥ := by
      intro h
      have hadj : F.Adj 0 2 := Or.inl ⟨rfl, rfl⟩
      rw [h] at hadj
      exact hadj
    have hFadj : ∀ a b : Fin 3, F.Adj a b → (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) :=
      fun _ _ h ↦ h
    have hAcyc : F.IsAcyclic := by
      intro v c hc
      have h3 := hc.three_le_length
      have hedges : ∀ d ∈ c.edges, d = s((0 : Fin 3), (2 : Fin 3)) := by
        intro d hd
        have hm := c.edges_subset_edgeSet hd
        induction d using Sym2.inductionOn with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at hm
          rcases hFadj a b hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
      have hlen : c.length = c.edges.length := (SimpleGraph.Walk.length_edges c).symm
      have hnodup : c.edges.Nodup := hc.edges_nodup
      have hle : c.edges.length ≤ 1 := by
        rcases he : c.edges with _ | ⟨e, _ | ⟨e', l⟩⟩
        · simp
        · simp
        · exfalso
          have h1 := hedges e (by simp [he])
          have h2 := hedges e' (by simp [he])
          subst h1 h2
          rw [he] at hnodup
          simp at hnodup
      omega
    have hreach1 : ∀ a b : Fin 3, F.Reachable a b → a = 1 → b = 1 := by
      intro a b ⟨p⟩ ha
      induction p with
      | nil => exact ha
      | cons hab _ _ =>
        rcases hFadj _ _ hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at ha
    have hreach1' : ∀ a b : Fin 3, F.Reachable a b → b = 1 → a = 1 := fun a b h hb ↦
      hreach1 b a h.symm hb
    classical
    refine ⟨F, hFne, (isFeasibleForest_iff witnessInstance F).mpr ⟨hAcyc, fun C ↦ ?_⟩⟩
    refine SimpleGraph.ConnectedComponent.ind (fun r ↦ ?_) C
    have hsub : componentVerts F (F.connectedComponentMk r) ⊆ ({0, 2} : Finset (Fin 3)) ∨
        componentVerts F (F.connectedComponentMk r) = {1} := by
      fin_cases r
      · left; intro x hx; fin_cases x
        · simp
        · exfalso
          rw [mem_componentVerts_iff, SimpleGraph.ConnectedComponent.eq] at hx
          exact absurd (hreach1 _ _ hx rfl) (by decide)
        · simp
      · right; ext x; fin_cases x
        · simp only [mem_componentVerts_iff, Finset.mem_singleton]
          exact ⟨fun h ↦ absurd (hreach1' _ _ (SimpleGraph.ConnectedComponent.eq.mp h) rfl)
            (by decide), fun h ↦ by simp at h⟩
        · simp
        · simp only [mem_componentVerts_iff, Finset.mem_singleton]
          exact ⟨fun h ↦ absurd (hreach1' _ _ (SimpleGraph.ConnectedComponent.eq.mp h) rfl)
            (by decide), fun h ↦ by simp at h⟩
      · left; intro x hx; fin_cases x
        · simp
        · exfalso
          rw [mem_componentVerts_iff, SimpleGraph.ConnectedComponent.eq] at hx
          exact absurd (hreach1 _ _ hx rfl) (by decide)
        · simp
    rcases hsub with hsub | heq
    · have hbv : ∑ v ∈ componentVerts F (F.connectedComponentMk r), witnessInstance.b v ≤
          ∑ v ∈ ({0, 2} : Finset (Fin 3)), witnessInstance.b v :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ witnessInstance.b_nonneg v
      have hue : ∑ e ∈ inducedEdges F (componentVerts F (F.connectedComponentMk r)),
            witnessInstance.u e ≤
          ∑ e ∈ ({s((0 : Fin 3), (2 : Fin 3))} : Finset (Sym2 (Fin 3))), witnessInstance.u e := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_)
          fun e _ _ ↦ witnessInstance.u_nonneg e
        rw [mem_inducedEdges_iff, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.inductionOn with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at he
          rcases hFadj a b he.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.mem_singleton.mpr rfl
          · exact Finset.mem_singleton.mpr Sym2.eq_swap
      have h02 : ∑ v ∈ ({0, 2} : Finset (Fin 3)), witnessInstance.b v = 3 / 4 := by
        rw [Finset.sum_pair (by decide)]; simp [witnessInstance]; norm_num
      have he02 : ∑ e ∈ ({s((0 : Fin 3), (2 : Fin 3))} : Finset (Sym2 (Fin 3))),
          witnessInstance.u e = 1 / 4 := by
        simp [witnessInstance]
      rw [componentLoad_def]
      linarith
    · rw [componentLoad_def, heq, inducedEdges_singleton]
      simp [witnessInstance]
      norm_num

end NonVacuityWitness

end Papers.arxiv_2404_10638

end
