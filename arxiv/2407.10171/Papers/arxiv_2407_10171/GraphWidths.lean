module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Qubit-count optimization
   using ZX-calculus", arXiv:2407.10171, https://arxiv.org/abs/2407.10171. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Card
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Graph Width Parameters, Fixed-End Constraints, and Interval Coloring

This module formalizes the graph-theoretical definitions and foundational theorems used in
Section 4 of Vivien Vandaele, *"Qubit-count optimization using ZX-calculus"* (`arXiv:2407.10171`):

- **Vertex orderings, cutwidth, and fixed-endvertices cutwidth** (`main.tex:415-454`,
  Equation `(9)` at `main.tex:511-513`), on both `SimpleGraph` and loopless finite multigraphs.
- **Pathwidth via vertex separation, path-decompositions, and Kinnersley's equivalence**
  (`main.tex:538-586`), connecting directly to `PaperLib`'s `SimpleGraph.IsPathDecomposition`
  and `SimpleGraph.pathwidth`.
- **Fixed-endbags pathwidth** (`main.tex:588-605`, Equation `(15)` at `main.tex:732-734`),
  its fixed-endbags path-decomposition counterpart, and monotonicity under internal edge
  contractions (used in Theorem 4).
- **Interval-graph overlap bounds and greedy interval coloring** (`main.tex:636, 689-692`,
  used in Theorem 5, and Theorem 7).

## Main definitions

* `Papers.arxiv_2407_10171.VertexOrdering`: linear vertex ordering `V ≃ Fin (Fintype.card V)`.
* `Papers.arxiv_2407_10171.cutwidth`, `Papers.arxiv_2407_10171.fixedEndverticesCutwidth`.
* `Papers.arxiv_2407_10171.MultiGraph`, `Papers.arxiv_2407_10171.multiCutwidth`,
  `Papers.arxiv_2407_10171.fixedEndverticesMultiCutwidth`.
* `Papers.arxiv_2407_10171.vertexSeparation`,
  `Papers.arxiv_2407_10171.fixedEndbagsPathwidth`,
  `Papers.arxiv_2407_10171.fixedEndbagsPathDecompWidth`.
* `Papers.arxiv_2407_10171.contractEdge`: single-edge contraction of a simple graph.

## Main results

* `Papers.arxiv_2407_10171.cutwidth_le_iff_exists_fixedEndvertices`: Equation `(9)`
  characterizing graph cutwidth as the minimum fixed-endvertices cutwidth over distinct pairs.
* `Papers.arxiv_2407_10171.vertexSeparation_eq_pathwidth`: Kinnersley's equivalence between
  vertex separation (`pw_f`) and `SimpleGraph.pathwidth`.
* `Papers.arxiv_2407_10171.vertexSeparation_le_iff_exists_fixedEndbags`: Equation `(15)`
  characterizing pathwidth as the minimum fixed-endbags pathwidth over distinct singletons.
* `Papers.arxiv_2407_10171.fixedEndbagsPathwidth_contractEdge_le`: internal edge contractions
  do not increase fixed-endbags pathwidth.
* `Papers.arxiv_2407_10171.exists_intervalColoring`: closed integer intervals with maximum
  pointwise overlap at most `C` admit a proper `C`-coloring.
-/

public section

namespace Papers.arxiv_2407_10171

/-! ### Vertex orderings (`main.tex:415-418`) -/

/-- A vertex ordering of a finite vertex type `V` is a bijection `V ≃ Fin (Fintype.card V)`
(order-isomorphic to a bijection onto `{1, …, |V|}` via `v ↦ (f v).val + 1`).
Formalizes Definition (Vertex ordering) (`main.tex:415-418`). -/
abbrev VertexOrdering (V : Type*) [Fintype V] := V ≃ Fin (Fintype.card V)

/-- Every finite type admits at least one vertex ordering. -/
theorem nonempty_vertexOrdering (V : Type*) [Fintype V] : Nonempty (VertexOrdering V) := by
  classical
  exact ⟨Fintype.equivFin V⟩

/-- Transport a vertex ordering along a bijection of vertex types. -/
@[expose]
def VertexOrdering.congr {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (f : VertexOrdering V) : VertexOrdering W :=
  (e.symm.trans f).trans (Fin.castOrderIso (Fintype.card_congr e)).toEquiv

/-- Strict order preservation of `VertexOrdering.congr`. -/
theorem VertexOrdering.congr_lt_iff {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (f : VertexOrdering V) (x y : W) :
    f.congr e x < f.congr e y ↔ f (e.symm x) < f (e.symm y) := by
  change (f (e.symm x)).val < (f (e.symm y)).val ↔ (f (e.symm x)).val < (f (e.symm y)).val
  exact Iff.rfl

/-- Non-strict order preservation of `VertexOrdering.congr`. -/
theorem VertexOrdering.congr_le_iff {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (f : VertexOrdering V) (x y : W) :
    f.congr e x ≤ f.congr e y ↔ f (e.symm x) ≤ f (e.symm y) := by
  change (f (e.symm x)).val ≤ (f (e.symm y)).val ↔ (f (e.symm x)).val ≤ (f (e.symm y)).val
  exact Iff.rfl

/-- Build a vertex ordering of `V` sorted by a key function `key : V → α` into a linear order. -/
theorem exists_vertexOrdering_monotone {V α : Type*} [Fintype V] [LinearOrder α] (key : V → α) :
    ∃ f : VertexOrdering V, ∀ u v : V, key u < key v → f u < f v := by
  obtain ⟨e⟩ := nonempty_vertexOrdering V
  let σ : Equiv.Perm (Fin (Fintype.card V)) := Tuple.sort (key ∘ e.symm)
  refine ⟨e.trans σ.symm, fun u v huv ↦ ?_⟩
  by_contra hle
  push Not at hle
  have hmono : Monotone ((key ∘ e.symm) ∘ σ) := Tuple.monotone_sort (key ∘ e.symm)
  have hkey := hmono hle
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply] at hkey
  exact not_lt.mpr hkey huv

/-! ### Cutwidth on simple graphs (`main.tex:422-454`) -/

section SimpleCutwidth

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The cutwidth `cw_f(v)` of a vertex `v` in `G` with respect to ordering `f`: the number of
edges `(u, w)` of `G` with `f u ≤ f v < f w`. Formalizes `main.tex:424-427`. -/
noncomputable def cutwidthAt (G : SimpleGraph V) (f : VertexOrdering V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : V × V ↦ f p.1 ≤ f v ∧ f v < f p.2 ∧ G.Adj p.1 p.2).card

/-- Cardinality characterization of `cutwidthAt` for any decidable adjacency relation. -/
theorem cutwidthAt_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] (f : VertexOrdering V)
    (v : V) :
    cutwidthAt G f v =
      (Finset.univ.filter fun p : V × V ↦ f p.1 ≤ f v ∧ f v < f p.2 ∧ G.Adj p.1 p.2).card := by
  classical
  unfold cutwidthAt
  rw [Finset.card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : f p.1 ≤ f v ∧ f v < f p.2 ∧ G.Adj p.1 p.2 <;> simp [h]

/-- The cutwidth `cw_f(G)` of `G` with respect to ordering `f`: `max_{v ∈ V} cw_f(v)`.
Formalizes `main.tex:428-431`. -/
noncomputable def cutwidthOfOrdering (G : SimpleGraph V) (f : VertexOrdering V) : ℕ :=
  Finset.univ.sup (cutwidthAt G f)

/-- The cutwidth `cw(G)` of a finite simple graph `G`: minimum of `cw_f(G)` over all vertex
orderings `f`. Formalizes `main.tex:432-437`. -/
noncomputable def cutwidth (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ f : VertexOrdering V, cutwidthOfOrdering G f ≤ k}

/-- Every vertex's cutwidth is bounded by the ordering's cutwidth. -/
theorem cutwidthAt_le_cutwidthOfOrdering (G : SimpleGraph V) (f : VertexOrdering V) (v : V) :
    cutwidthAt G f v ≤ cutwidthOfOrdering G f :=
  Finset.le_sup (f := cutwidthAt G f) (Finset.mem_univ v)

/-- Characterization of `cutwidthOfOrdering G f ≤ k` pointwise over vertices. -/
theorem cutwidthOfOrdering_le_iff {G : SimpleGraph V} {f : VertexOrdering V} {k : ℕ} :
    cutwidthOfOrdering G f ≤ k ↔ ∀ v : V, cutwidthAt G f v ≤ k := by
  simp [cutwidthOfOrdering, Finset.sup_le_iff]

/-- `cutwidth G ≤ k` iff some vertex ordering achieves cutwidth at most `k`. -/
theorem cutwidth_le_iff {G : SimpleGraph V} {k : ℕ} :
    cutwidth G ≤ k ↔ ∃ f : VertexOrdering V, cutwidthOfOrdering G f ≤ k := by
  constructor
  · intro hk
    obtain ⟨f₀⟩ := nonempty_vertexOrdering V
    have hne : {m : ℕ | ∃ f : VertexOrdering V, cutwidthOfOrdering G f ≤ m}.Nonempty :=
      ⟨cutwidthOfOrdering G f₀, f₀, le_rfl⟩
    obtain ⟨f, hf⟩ := Nat.sInf_mem hne
    exact ⟨f, hf.trans hk⟩
  · intro h
    exact Nat.sInf_le h

/-- `cutwidth G` is bounded above by the cutwidth of any ordering `f`. -/
theorem cutwidth_le_cutwidthOfOrdering (G : SimpleGraph V) (f : VertexOrdering V) :
    cutwidth G ≤ cutwidthOfOrdering G f :=
  cutwidth_le_iff.mpr ⟨f, le_rfl⟩

/-- Every finite simple graph has a vertex ordering achieving `cutwidth G`. -/
theorem exists_cutwidthOfOrdering_eq_cutwidth (G : SimpleGraph V) :
    ∃ f : VertexOrdering V, cutwidthOfOrdering G f = cutwidth G := by
  obtain ⟨f, hf⟩ := cutwidth_le_iff.mp (le_refl (cutwidth G))
  exact ⟨f, le_antisymm hf (cutwidth_le_cutwidthOfOrdering G f)⟩

/-- Isomorphism invariance of vertex cutwidth `cutwidthAt`. -/
theorem cutwidthAt_congr_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (f : VertexOrdering V) (v : V) :
    cutwidthAt H (f.congr e.toEquiv) (e v) = cutwidthAt G f v := by
  classical
  unfold cutwidthAt
  refine Finset.card_bij (fun p _ ↦ (e.symm p.1, e.symm p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨h1, h2, hadj⟩ := hp
    rw [VertexOrdering.congr_le_iff] at h1
    rw [VertexOrdering.congr_lt_iff] at h2
    change f (e.symm p.1) ≤ f (e.symm (e v)) at h1
    change f (e.symm (e v)) < f (e.symm p.2) at h2
    rw [e.symm_apply_apply] at h1 h2
    exact ⟨h1, h2, e.symm.map_adj_iff.mpr hadj⟩
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.symm.injective h.1) (e.symm.injective h.2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(e q.1, e q.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [VertexOrdering.congr_le_iff, VertexOrdering.congr_lt_iff]
    change f (e.symm (e q.1)) ≤ f (e.symm (e v)) ∧ f (e.symm (e v)) < f (e.symm (e q.2)) ∧ _
    simp only [e.symm_apply_apply]
    exact ⟨hq.1, hq.2.1, e.map_adj_iff.mpr hq.2.2⟩

/-- Isomorphism invariance of `cutwidthOfOrdering`. -/
theorem cutwidthOfOrdering_congr_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (f : VertexOrdering V) :
    cutwidthOfOrdering H (f.congr e.toEquiv) = cutwidthOfOrdering G f := by
  apply le_antisymm
  · rw [cutwidthOfOrdering_le_iff]
    intro w
    have h := cutwidthAt_congr_iso e f (e.symm w)
    rw [e.apply_symm_apply] at h
    rw [h]
    exact cutwidthAt_le_cutwidthOfOrdering G f (e.symm w)
  · rw [cutwidthOfOrdering_le_iff]
    intro v
    rw [← cutwidthAt_congr_iso e f v]
    exact cutwidthAt_le_cutwidthOfOrdering H (f.congr e.toEquiv) (e v)

/-- Graph isomorphism invariance of `cutwidth`. -/
theorem cutwidth_iso_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    cutwidth G = cutwidth H := by
  apply le_antisymm
  · obtain ⟨f, hf⟩ := exists_cutwidthOfOrdering_eq_cutwidth H
    rw [← hf, ← cutwidthOfOrdering_congr_iso e.symm f]
    exact cutwidth_le_cutwidthOfOrdering G _
  · obtain ⟨f, hf⟩ := exists_cutwidthOfOrdering_eq_cutwidth G
    rw [← hf, ← cutwidthOfOrdering_congr_iso e f]
    exact cutwidth_le_cutwidthOfOrdering H _

/-- Predicate expressing that `f` places `u` first and `w` last (`f u ≤ f v ≤ f w` for all `v`).
Formalizes the constraint in Problem (Fixed-endvertices cutwidth) (`main.tex:451-454`). -/
def IsFixedEndverticesOrdering (u w : V) (f : VertexOrdering V) : Prop :=
  ∀ v : V, f u ≤ f v ∧ f v ≤ f w

/-- Pointwise characterization of `IsFixedEndverticesOrdering`. -/
theorem isFixedEndverticesOrdering_iff {u w : V} {f : VertexOrdering V} :
    IsFixedEndverticesOrdering u w f ↔ ∀ v : V, f u ≤ f v ∧ f v ≤ f w :=
  Iff.rfl

/-- Fixed-endvertices cutwidth of `G` with fixed first vertex `u` and fixed last vertex `w`.
Formalizes Problem (Fixed-endvertices cutwidth) (`main.tex:451-454`). -/
noncomputable def fixedEndverticesCutwidth (G : SimpleGraph V) (u w : V) : ℕ :=
  sInf {k : ℕ | ∃ f : VertexOrdering V, IsFixedEndverticesOrdering u w f ∧
    cutwidthOfOrdering G f ≤ k}

/-- Every pair of distinct vertices admits a vertex ordering placing `u` first and `w` last. -/
theorem exists_fixedEndverticesOrdering {u w : V} (huw : u ≠ w) :
    ∃ f : VertexOrdering V, IsFixedEndverticesOrdering u w f := by
  classical
  let key : V → ℕ := fun v ↦ if v = u then 0 else if v = w then 2 else 1
  obtain ⟨f, hf⟩ := exists_vertexOrdering_monotone key
  refine ⟨f, fun v ↦ ⟨?_, ?_⟩⟩
  · by_cases hvu : v = u
    · subst hvu; exact le_rfl
    · have hlt : key u < key v := by
        simp only [key, ↓reduceIte, hvu]
        split_ifs <;> omega
      exact (hf u v hlt).le
  · by_cases hvw : v = w
    · subst hvw; exact le_rfl
    · have hlt : key v < key w := by
        simp only [key, hvw, ↓reduceIte, huw.symm]
        split_ifs <;> omega
      exact (hf v w hlt).le

/-- Characterization of `fixedEndverticesCutwidth G u w ≤ k` for `u ≠ w`. -/
theorem fixedEndverticesCutwidth_le_iff {G : SimpleGraph V} {u w : V} (huw : u ≠ w) {k : ℕ} :
    fixedEndverticesCutwidth G u w ≤ k ↔
      ∃ f : VertexOrdering V, IsFixedEndverticesOrdering u w f ∧ cutwidthOfOrdering G f ≤ k := by
  constructor
  · intro hk
    obtain ⟨f₀, hf₀⟩ := exists_fixedEndverticesOrdering huw
    have hne : {m : ℕ | ∃ f : VertexOrdering V, IsFixedEndverticesOrdering u w f ∧
        cutwidthOfOrdering G f ≤ m}.Nonempty :=
      ⟨cutwidthOfOrdering G f₀, f₀, hf₀, le_rfl⟩
    obtain ⟨f, hfix, hcw⟩ := Nat.sInf_mem hne
    exact ⟨f, hfix, hcw.trans hk⟩
  · intro h
    exact Nat.sInf_le h

/-- Unconstrained cutwidth never exceeds fixed-endvertices cutwidth. -/
theorem cutwidth_le_fixedEndverticesCutwidth {G : SimpleGraph V} {u w : V} (huw : u ≠ w) :
    cutwidth G ≤ fixedEndverticesCutwidth G u w := by
  obtain ⟨f, _, hcw⟩ := (fixedEndverticesCutwidth_le_iff huw).mp le_rfl
  exact (cutwidth_le_cutwidthOfOrdering G f).trans hcw

/-- Equation `(9)` (`main.tex:511-513`): for any graph with at least two vertices, `cw(G)` is
achieved as the fixed-endvertices cutwidth for some pair of distinct vertices `u ≠ w`. -/
theorem exists_fixedEndverticesCutwidth_eq_cutwidth {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) :
    ∃ u w : V, u ≠ w ∧ fixedEndverticesCutwidth G u w = cutwidth G := by
  obtain ⟨f, hf⟩ := exists_cutwidthOfOrdering_eq_cutwidth G
  let u := f.symm ⟨0, by omega⟩
  let w := f.symm ⟨Fintype.card V - 1, by omega⟩
  have huw : u ≠ w := by
    intro h
    have hv := congrArg (fun x ↦ (f x).val) h
    simp only [u, w, Equiv.apply_symm_apply] at hv
    omega
  refine ⟨u, w, huw, le_antisymm ?_ (cutwidth_le_fixedEndverticesCutwidth huw)⟩
  rw [fixedEndverticesCutwidth_le_iff huw]
  refine ⟨f, fun v ↦ ⟨?_, ?_⟩, hf.le⟩
  · simp only [u, Equiv.apply_symm_apply]; exact Nat.zero_le (f v).val
  · simp only [w, Equiv.apply_symm_apply]; exact Nat.le_sub_one_of_lt (f v).isLt

/-- Decision equivalence corresponding to Equation `(9)` (`main.tex:511-513`): for `|V| ≥ 2`,
`cutwidth G ≤ k` iff there exist distinct `u, w ∈ V` with `fixedEndverticesCutwidth G u w ≤ k`. -/
theorem cutwidth_le_iff_exists_fixedEndvertices {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) {k : ℕ} :
    cutwidth G ≤ k ↔ ∃ u w : V, u ≠ w ∧ fixedEndverticesCutwidth G u w ≤ k := by
  constructor
  · intro hk
    obtain ⟨u, w, huw, heq⟩ := exists_fixedEndverticesCutwidth_eq_cutwidth (G := G) hcard
    exact ⟨u, w, huw, heq.le.trans hk⟩
  · rintro ⟨u, w, huw, h⟩
    exact (cutwidth_le_fixedEndverticesCutwidth huw).trans h

end SimpleCutwidth

/-! ### Loopless finite multigraphs and multigraph cutwidth -/

/-- A finite loopless undirected multigraph with vertex type `V` and edge (wire) index type `W`.
Used for ZX-diagram signature graphs and merged signature graphs where parallel wires must be
counted with multiplicity. -/
@[ext]
structure MultiGraph (V W : Type*) where
  /-- First endpoint of each edge. -/
  src : W → V
  /-- Second endpoint of each edge. -/
  tgt : W → V
  /-- No edge is a self-loop. -/
  loopless : ∀ e : W, src e ≠ tgt e

/-- Underlying simple graph of a loopless multigraph (forgetting parallel edge multiplicities). -/
def MultiGraph.toSimpleGraph {V W : Type*} (M : MultiGraph V W) : SimpleGraph V where
  Adj u v := ∃ e : W, (M.src e = u ∧ M.tgt e = v) ∨ (M.src e = v ∧ M.tgt e = u)
  symm := ⟨fun _ _ ↦ by
    rintro ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨e, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨e, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun _ ⟨e, h⟩ ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact M.loopless e (h1.trans h2.symm)
    · exact M.loopless e (h1.trans h2.symm)⟩

/-- Adjacency characterization of `MultiGraph.toSimpleGraph`. -/
theorem MultiGraph.toSimpleGraph_adj_iff {V W : Type*} (M : MultiGraph V W) (u v : V) :
    M.toSimpleGraph.Adj u v ↔
      ∃ e : W, (M.src e = u ∧ M.tgt e = v) ∨ (M.src e = v ∧ M.tgt e = u) :=
  Iff.rfl

section MultiCutwidth

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Whether edge `e` of multigraph `M` crosses the cut right after `v` in ordering `f`. -/
def MultiGraph.edgeCrosses (M : MultiGraph V W) (f : VertexOrdering V) (v : V) (e : W) : Prop :=
  (f (M.src e) ≤ f v ∧ f v < f (M.tgt e)) ∨ (f (M.tgt e) ≤ f v ∧ f v < f (M.src e))

omit [Fintype W] in
/-- Endpoint-ordering characterization of `MultiGraph.edgeCrosses`. -/
theorem MultiGraph.edgeCrosses_iff (M : MultiGraph V W) (f : VertexOrdering V) (v : V) (e : W) :
    M.edgeCrosses f v e ↔
      (f (M.src e) ≤ f v ∧ f v < f (M.tgt e)) ∨ (f (M.tgt e) ≤ f v ∧ f v < f (M.src e)) :=
  Iff.rfl

/-- Multigraph cutwidth `cw_f(v)` at vertex `v`: number of edges crossing after `v`. -/
noncomputable def multiCutwidthAt (M : MultiGraph V W) (f : VertexOrdering V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : W ↦ M.edgeCrosses f v e).card

/-- Sum-of-indicators characterization of `multiCutwidthAt`. -/
theorem multiCutwidthAt_eq_sum (M : MultiGraph V W) (f : VertexOrdering V) (v : V)
    [DecidablePred (M.edgeCrosses f v)] :
    multiCutwidthAt M f v = ∑ e : W, if M.edgeCrosses f v e then 1 else 0 := by
  classical
  unfold multiCutwidthAt
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : M.edgeCrosses f v e <;> simp [h]

/-- Multigraph cutwidth `cw_f(M)` with respect to ordering `f`. -/
noncomputable def multiCutwidthOfOrdering (M : MultiGraph V W) (f : VertexOrdering V) : ℕ :=
  Finset.univ.sup (multiCutwidthAt M f)

/-- Fixed-endvertices multigraph cutwidth with first vertex `u` and last vertex `w`. -/
noncomputable def fixedEndverticesMultiCutwidth (M : MultiGraph V W) (u w : V) : ℕ :=
  sInf {k : ℕ | ∃ f : VertexOrdering V, IsFixedEndverticesOrdering u w f ∧
    multiCutwidthOfOrdering M f ≤ k}

/-- Every vertex's multigraph cutwidth is bounded by `multiCutwidthOfOrdering`. -/
theorem multiCutwidthAt_le_multiCutwidthOfOrdering (M : MultiGraph V W) (f : VertexOrdering V)
    (v : V) : multiCutwidthAt M f v ≤ multiCutwidthOfOrdering M f :=
  Finset.le_sup (f := multiCutwidthAt M f) (Finset.mem_univ v)

/-- Pointwise characterization of `multiCutwidthOfOrdering M f ≤ k`. -/
theorem multiCutwidthOfOrdering_le_iff {M : MultiGraph V W} {f : VertexOrdering V} {k : ℕ} :
    multiCutwidthOfOrdering M f ≤ k ↔ ∀ v : V, multiCutwidthAt M f v ≤ k := by
  simp [multiCutwidthOfOrdering, Finset.sup_le_iff]

/-- Characterization of `fixedEndverticesMultiCutwidth M u w ≤ k` for `u ≠ w`. -/
theorem fixedEndverticesMultiCutwidth_le_iff {M : MultiGraph V W} {u w : V} (huw : u ≠ w)
    {k : ℕ} :
    fixedEndverticesMultiCutwidth M u w ≤ k ↔
      ∃ f : VertexOrdering V, IsFixedEndverticesOrdering u w f ∧
        multiCutwidthOfOrdering M f ≤ k := by
  constructor
  · intro hk
    obtain ⟨f₀, hf₀⟩ := exists_fixedEndverticesOrdering huw
    have hne : {m : ℕ | ∃ f : VertexOrdering V, IsFixedEndverticesOrdering u w f ∧
        multiCutwidthOfOrdering M f ≤ m}.Nonempty :=
      ⟨multiCutwidthOfOrdering M f₀, f₀, hf₀, le_rfl⟩
    obtain ⟨f, hfix, hcw⟩ := Nat.sInf_mem hne
    exact ⟨f, hfix, hcw.trans hk⟩
  · intro h
    exact Nat.sInf_le h

/-- Every multigraph has an optimal fixed-endvertices ordering for distinct `u, w`. -/
theorem exists_fixedEndverticesMultiCutwidth_eq {M : MultiGraph V W} {u w : V} (huw : u ≠ w) :
    ∃ f : VertexOrdering V, IsFixedEndverticesOrdering u w f ∧
      multiCutwidthOfOrdering M f = fixedEndverticesMultiCutwidth M u w := by
  obtain ⟨f, hfix, hle⟩ := (fixedEndverticesMultiCutwidth_le_iff (M := M) huw).mp le_rfl
  exact ⟨f, hfix, le_antisymm hle
    ((fixedEndverticesMultiCutwidth_le_iff (M := M) huw).mpr ⟨f, hfix, le_rfl⟩)⟩

/-- Simple-graph cutwidth never exceeds multigraph cutwidth for the same ordering. -/
theorem cutwidthAt_toSimpleGraph_le_multiCutwidthAt (M : MultiGraph V W) (f : VertexOrdering V)
    (v : V) : cutwidthAt M.toSimpleGraph f v ≤ multiCutwidthAt M f v := by
  classical
  unfold cutwidthAt multiCutwidthAt
  refine Finset.card_le_card_of_surjOn
    (fun e : W ↦ if f (M.src e) < f (M.tgt e) then (M.src e, M.tgt e) else (M.tgt e, M.src e)) ?_
  intro p hp
  rcases p with ⟨a, b⟩
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨h1, h2, e, he⟩ := hp
  have hlt : f a < f b := lt_of_le_of_lt h1 h2
  refine ⟨e, ?_, ?_⟩
  · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩)
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hlt]
    · have hnot : ¬ f (M.src e) < f (M.tgt e) := not_lt.mpr hlt.le
      simp [hnot]

/-- Simple-graph ordering cutwidth is bounded by multigraph ordering cutwidth. -/
theorem cutwidthOfOrdering_toSimpleGraph_le (M : MultiGraph V W) (f : VertexOrdering V) :
    cutwidthOfOrdering M.toSimpleGraph f ≤ multiCutwidthOfOrdering M f := by
  rw [cutwidthOfOrdering_le_iff]
  intro v
  exact (cutwidthAt_toSimpleGraph_le_multiCutwidthAt M f v).trans
    (multiCutwidthAt_le_multiCutwidthOfOrdering M f v)

end MultiCutwidth

/-! ### Pathwidth via vertex separation and Kinnersley's equivalence (`main.tex:538-586`) -/

/-- Path-decomposition of a simple graph, directly reusing `PaperLib`'s canonical
`SimpleGraph.IsPathDecomposition` (`main.tex:579-586`). -/
abbrev IsPathDecomposition := @SimpleGraph.IsPathDecomposition

section PathwidthSection

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The pathwidth (vertex separation) `pw_f(v)` of a vertex `v` with respect to ordering `f`:
`|{u | f u ≤ f v ∧ ∃ w, f v < f w ∧ G.Adj u w}|`. Formalizes `main.tex:540-543`. -/
noncomputable def pathwidthAt (G : SimpleGraph V) (f : VertexOrdering V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun u : V ↦ f u ≤ f v ∧ ∃ w : V, f v < f w ∧ G.Adj u w).card

/-- Cardinality characterization of `pathwidthAt`. -/
theorem pathwidthAt_eq_card (G : SimpleGraph V) (f : VertexOrdering V) (v : V)
    [DecidablePred fun u : V ↦ f u ≤ f v ∧ ∃ w : V, f v < f w ∧ G.Adj u w] :
    pathwidthAt G f v =
      (Finset.univ.filter fun u : V ↦ f u ≤ f v ∧ ∃ w : V, f v < f w ∧ G.Adj u w).card := by
  classical
  unfold pathwidthAt
  rw [Finset.card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : f u ≤ f v ∧ ∃ w : V, f v < f w ∧ G.Adj u w <;> simp [h]

/-- The pathwidth `pw_f(G)` of `G` with respect to ordering `f`: `max_{v ∈ V} pw_f(v)`.
Formalizes `main.tex:544-547`. -/
noncomputable def pathwidthOfOrdering (G : SimpleGraph V) (f : VertexOrdering V) : ℕ :=
  Finset.univ.sup (pathwidthAt G f)

/-- The vertex separation number (Definition (Pathwidth), `main.tex:548-553`):
`pw(G) = min_f pw_f(G)`. -/
noncomputable def vertexSeparation (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ f : VertexOrdering V, pathwidthOfOrdering G f ≤ k}

/-- Every vertex's pathwidth is bounded by the ordering's pathwidth. -/
theorem pathwidthAt_le_pathwidthOfOrdering (G : SimpleGraph V) (f : VertexOrdering V) (v : V) :
    pathwidthAt G f v ≤ pathwidthOfOrdering G f :=
  Finset.le_sup (f := pathwidthAt G f) (Finset.mem_univ v)

/-- Pointwise characterization of `pathwidthOfOrdering G f ≤ k`. -/
theorem pathwidthOfOrdering_le_iff {G : SimpleGraph V} {f : VertexOrdering V} {k : ℕ} :
    pathwidthOfOrdering G f ≤ k ↔ ∀ v : V, pathwidthAt G f v ≤ k := by
  simp [pathwidthOfOrdering, Finset.sup_le_iff]

/-- `vertexSeparation G ≤ k` iff some ordering achieves `pathwidthOfOrdering G f ≤ k`. -/
theorem vertexSeparation_le_iff {G : SimpleGraph V} {k : ℕ} :
    vertexSeparation G ≤ k ↔ ∃ f : VertexOrdering V, pathwidthOfOrdering G f ≤ k := by
  constructor
  · intro hk
    obtain ⟨f₀⟩ := nonempty_vertexOrdering V
    have hne : {m : ℕ | ∃ f : VertexOrdering V, pathwidthOfOrdering G f ≤ m}.Nonempty :=
      ⟨pathwidthOfOrdering G f₀, f₀, le_rfl⟩
    obtain ⟨f, hf⟩ := Nat.sInf_mem hne
    exact ⟨f, hf.trans hk⟩
  · intro h
    exact Nat.sInf_le h

/-- `vertexSeparation G` is bounded by `pathwidthOfOrdering G f` for any ordering `f`. -/
theorem vertexSeparation_le_pathwidthOfOrdering (G : SimpleGraph V) (f : VertexOrdering V) :
    vertexSeparation G ≤ pathwidthOfOrdering G f :=
  vertexSeparation_le_iff.mpr ⟨f, le_rfl⟩

/-- Every finite simple graph has a vertex ordering achieving `vertexSeparation G`. -/
theorem exists_pathwidthOfOrdering_eq_vertexSeparation (G : SimpleGraph V) :
    ∃ f : VertexOrdering V, pathwidthOfOrdering G f = vertexSeparation G := by
  obtain ⟨f, hf⟩ := vertexSeparation_le_iff.mp (le_refl (vertexSeparation G))
  exact ⟨f, le_antisymm hf (vertexSeparation_le_pathwidthOfOrdering G f)⟩

/-- At every vertex `v`, `pw_f(v) ≤ cw_f(v)`. -/
theorem pathwidthAt_le_cutwidthAt (G : SimpleGraph V) (f : VertexOrdering V) (v : V) :
    pathwidthAt G f v ≤ cutwidthAt G f v := by
  classical
  unfold pathwidthAt cutwidthAt
  refine Finset.card_le_card_of_surjOn (fun p : V × V ↦ p.1) ?_
  intro u hu
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  obtain ⟨huv, w, hvw, hadj⟩ := hu
  exact ⟨(u, w), by simp [huv, hvw, hadj], rfl⟩

/-- For every ordering `f`, `pw_f(G) ≤ cw_f(G)` (`main.tex:623`). -/
theorem pathwidthOfOrdering_le_cutwidthOfOrdering (G : SimpleGraph V) (f : VertexOrdering V) :
    pathwidthOfOrdering G f ≤ cutwidthOfOrdering G f := by
  rw [pathwidthOfOrdering_le_iff]
  intro v
  exact (pathwidthAt_le_cutwidthAt G f v).trans (cutwidthAt_le_cutwidthOfOrdering G f v)

/-- Isomorphism invariance of `pathwidthAt`. -/
theorem pathwidthAt_congr_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (f : VertexOrdering V) (v : V) :
    pathwidthAt H (f.congr e.toEquiv) (e v) = pathwidthAt G f v := by
  classical
  unfold pathwidthAt
  refine Finset.card_bij (fun u _ ↦ e.symm u) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨h1, w, h2, hadj⟩ := hu
    rw [VertexOrdering.congr_le_iff] at h1
    rw [VertexOrdering.congr_lt_iff] at h2
    change f (e.symm u) ≤ f (e.symm (e v)) at h1
    change f (e.symm (e v)) < f (e.symm w) at h2
    rw [e.symm_apply_apply] at h1 h2
    exact ⟨h1, e.symm w, h2, e.symm.map_adj_iff.mpr hadj⟩
  · intro u₁ _ u₂ _ h
    exact e.symm.injective h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨h1, w, h2, hadj⟩ := hu
    refine ⟨e u, ?_, e.symm_apply_apply u⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, e w, ?_, e.map_adj_iff.mpr hadj⟩
    · rw [VertexOrdering.congr_le_iff]
      change f (e.symm (e u)) ≤ f (e.symm (e v))
      simpa [e.symm_apply_apply] using h1
    · rw [VertexOrdering.congr_lt_iff]
      change f (e.symm (e v)) < f (e.symm (e w))
      simpa [e.symm_apply_apply] using h2

/-- Isomorphism invariance of `pathwidthOfOrdering`. -/
theorem pathwidthOfOrdering_congr_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (f : VertexOrdering V) :
    pathwidthOfOrdering H (f.congr e.toEquiv) = pathwidthOfOrdering G f := by
  apply le_antisymm
  · rw [pathwidthOfOrdering_le_iff]
    intro w
    have h := pathwidthAt_congr_iso e f (e.symm w)
    rw [e.apply_symm_apply] at h
    rw [h]
    exact pathwidthAt_le_pathwidthOfOrdering G f (e.symm w)
  · rw [pathwidthOfOrdering_le_iff]
    intro v
    rw [← pathwidthAt_congr_iso e f v]
    exact pathwidthAt_le_pathwidthOfOrdering H (f.congr e.toEquiv) (e v)

/-- Graph isomorphism invariance of `vertexSeparation`. -/
theorem vertexSeparation_iso_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    vertexSeparation G = vertexSeparation H := by
  apply le_antisymm
  · obtain ⟨f, hf⟩ := exists_pathwidthOfOrdering_eq_vertexSeparation H
    rw [← hf, ← pathwidthOfOrdering_congr_iso e.symm f]
    exact vertexSeparation_le_pathwidthOfOrdering G _
  · obtain ⟨f, hf⟩ := exists_pathwidthOfOrdering_eq_vertexSeparation G
    rw [← hf, ← pathwidthOfOrdering_congr_iso e f]
    exact vertexSeparation_le_pathwidthOfOrdering H _

/-- Forward direction of Kinnersley's theorem (`main.tex:555, 598`): an ordering with
`pathwidthOfOrdering G f ≤ k` yields a path-decomposition of `G` of width at most `k`. -/
theorem hasPathwidthLe_of_pathwidthOfOrdering_le {G : SimpleGraph V} {f : VertexOrdering V}
    {k : ℕ} (hf : pathwidthOfOrdering G f ≤ k) : G.HasPathwidthLe k := by
  classical
  by_cases h0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    refine ⟨1, fun _ ↦ ∅, ⟨le_rfl, ?_, fun u _ _ ↦ isEmptyElim u, fun _ _ _ _ _ _ h ↦ h.1⟩,
      fun _ ↦ ⟨Set.finite_empty, by simp⟩⟩
    ext v; exact isEmptyElim v
  · have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero h0
    let X : Fin (Fintype.card V) → Set V := fun t ↦
      {u : V | u = f.symm t ∨ (f u < t ∧ ∃ w : V, G.Adj u w ∧ t ≤ f w)}
    refine ⟨Fintype.card V, X, ⟨hpos, ?_, ?_, ?_⟩, fun t ↦ ⟨Set.toFinite _, ?_⟩⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨f v, Or.inl (f.symm_apply_apply v).symm⟩
    · intro u v hadj
      rcases lt_trichotomy (f u) (f v) with hlt | heq | hgt
      · exact ⟨f v, Or.inr ⟨hlt, v, hadj, le_rfl⟩, Or.inl (f.symm_apply_apply v).symm⟩
      · exact absurd (f.injective heq) hadj.ne
      · exact ⟨f u, Or.inl (f.symm_apply_apply u).symm,
          Or.inr ⟨hgt, u, hadj.symm, le_rfl⟩⟩
    · intro i j l hij hjl u ⟨hui, hul⟩
      have hfu_le_i : f u ≤ i := by
        rcases hui with rfl | ⟨hlt, _⟩
        · simp
        · exact hlt.le
      have hfu_le_j : f u ≤ j := hfu_le_i.trans hij
      rcases hfu_le_j.eq_or_lt with heq | hlt
      · left; exact (f.eq_symm_apply.mpr heq)
      · right
        have hfu_lt_l : f u < l := lt_of_lt_of_le hlt hjl
        rcases hul with rfl | ⟨_, w, hadj, hlw⟩
        · simp at hfu_lt_l
        · exact ⟨hlt, w, hadj, hjl.trans hlw⟩
    · by_cases ht0 : t.val = 0
      · have hsub : X t ⊆ {f.symm t} := by
          intro u hu
          rcases hu with rfl | ⟨hlt, _⟩
          · rfl
          · exfalso; have := Fin.lt_def.mp hlt; omega
        have hcard : (X t).ncard ≤ ({f.symm t} : Set V).ncard :=
          Set.ncard_le_ncard hsub (Set.finite_singleton _)
        rw [Set.ncard_singleton] at hcard
        omega
      · let prev : Fin (Fintype.card V) := ⟨t.val - 1, by omega⟩
        let S : Finset V := Finset.univ.filter
          fun u : V ↦ f u ≤ prev ∧ ∃ w : V, prev < f w ∧ G.Adj u w
        have hsub : X t ⊆ (insert (f.symm t) S : Finset V) := by
          intro u hu
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
            true_and, S]
          rcases hu with rfl | ⟨hlt, w, hadj, htw⟩
          · exact Or.inl rfl
          · right
            refine ⟨Fin.le_def.mpr (by have := Fin.lt_def.mp hlt; simp [prev]; omega),
              w, Fin.lt_def.mpr (by have := Fin.le_def.mp htw; simp [prev]; omega), hadj⟩
        have hnc : (X t).ncard ≤ (insert (f.symm t) S).card := by
          calc (X t).ncard ≤ ((insert (f.symm t) S : Finset V) : Set V).ncard :=
                Set.ncard_le_ncard hsub (Finset.finite_toSet _)
            _ = (insert (f.symm t) S).card := Set.ncard_coe_finset _
        have hS : S.card = pathwidthAt G f (f.symm prev) := by
          unfold pathwidthAt
          congr 1; ext u; simp [S]
        have hpw : pathwidthAt G f (f.symm prev) ≤ k :=
          (pathwidthAt_le_pathwidthOfOrdering G f _).trans hf
        have hins := Finset.card_insert_le (f.symm t) S
        omega

omit [Fintype V] in
/-- Deleting a redundant bag contained in its right neighbor preserves width-`≤ k`
path-decompositions. -/
private theorem delete_redundant_bag {G : SimpleGraph V} {m : ℕ} {X : Fin m → Set V} {k : ℕ}
    (hPD : G.IsPathDecompositionOfWidthLe X k) {t : Fin m} (ht : t.val + 1 < m)
    (hsub : X t ⊆ X ⟨t.val + 1, ht⟩) :
    ∃ Y : Fin (m - 1) → Set V, G.IsPathDecompositionOfWidthLe Y k := by
  have hm2 : 2 ≤ m := by omega
  let emb : Fin (m - 1) → Fin m := fun i ↦
    if h : i.val < t.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  have hemb_mono : Monotone emb := by
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    change (emb i).val ≤ (emb j).val
    simp only [emb]
    split_ifs <;> dsimp only <;> omega
  let Y : Fin (m - 1) → Set V := fun i ↦ X (emb i)
  have hmem_Y : ∀ j : Fin m, ∃ i : Fin (m - 1), X j ⊆ Y i := by
    intro j
    by_cases hlt : j.val < t.val
    · refine ⟨⟨j.val, by omega⟩, ?_⟩
      simp only [Y, emb, hlt, ↓reduceDIte]
      exact subset_rfl
    · by_cases heq : j.val = t.val
      · refine ⟨⟨t.val, by omega⟩, ?_⟩
        have hjt : j = t := Fin.ext heq
        subst hjt
        simp only [Y, emb, lt_irrefl, ↓reduceDIte]
        exact hsub
      · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
        have hge : ¬ (j.val - 1 < t.val) := by omega
        have hval : (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
        simp only [Y, emb, hge, ↓reduceDIte, hval]
        exact subset_rfl
  refine ⟨Y, ⟨by omega, ?_, ?_, ?_⟩, fun i ↦ hPD.2 (emb i)⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨j, hj⟩ := hPD.1.exists_mem_of_vertex v
    obtain ⟨i, hi⟩ := hmem_Y j
    exact ⟨i, hi hj⟩
  · intro u v hadj
    obtain ⟨j, hu, hv⟩ := hPD.1.exists_bag_of_adj hadj
    obtain ⟨i, hi⟩ := hmem_Y j
    exact ⟨i, hi hu, hi hv⟩
  · intro i j l hij hjl
    exact hPD.1.inter_subset_of_le (hemb_mono hij) (hemb_mono hjl)

/-- Backward direction of Kinnersley's theorem (`main.tex:555, 598`): a width-`≤ k`
path-decomposition of `G` yields a vertex ordering `f` with `pathwidthOfOrdering G f ≤ k`. -/
theorem exists_pathwidthOfOrdering_le_of_hasPathwidthLe {G : SimpleGraph V} {k : ℕ}
    (h : G.HasPathwidthLe k) : ∃ f : VertexOrdering V, pathwidthOfOrdering G f ≤ k := by
  classical
  have hex : ∃ m : ℕ, ∃ X : Fin m → Set V, G.IsPathDecompositionOfWidthLe X k := h
  let m := Nat.find hex
  obtain ⟨X, hPD⟩ := Nat.find_spec hex
  have hmin : ∀ m' < m, ¬ ∃ Y : Fin m' → Set V, G.IsPathDecompositionOfWidthLe Y k :=
    fun m' hm' ↦ Nat.find_min hex hm'
  have hnot_sub : ∀ (t : Fin m) (ht : t.val + 1 < m), ¬ X t ⊆ X ⟨t.val + 1, ht⟩ := by
    intro t ht hsub
    have h1 : m - 1 < m := by omega
    exact hmin (m - 1) h1 (delete_redundant_bag hPD ht hsub)
  have hinter_card : ∀ (t : Fin m) (ht : t.val + 1 < m),
      (X t ∩ X ⟨t.val + 1, ht⟩).ncard ≤ k := by
    intro t ht
    have hss : X t ∩ X ⟨t.val + 1, ht⟩ ⊂ X t := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, fun heq ↦ ?_⟩
      exact hnot_sub t ht (heq ▸ Set.inter_subset_right)
    have hlt := Set.ncard_lt_ncard hss (hPD.2 t).1
    have hle := (hPD.2 t).2
    omega
  let bagsOf : V → Finset (Fin m) := fun v ↦ Finset.univ.filter fun i : Fin m ↦ v ∈ X i
  have hbags_ne : ∀ v : V, (bagsOf v).Nonempty := fun v ↦ by
    obtain ⟨i, hi⟩ := hPD.1.exists_mem_of_vertex v
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let first : V → Fin m := fun v ↦ (bagsOf v).min' (hbags_ne v)
  have hfirst_mem : ∀ v : V, v ∈ X (first v) := fun v ↦
    (Finset.mem_filter.mp (Finset.min'_mem (bagsOf v) (hbags_ne v))).2
  have hfirst_le : ∀ {v : V} {i : Fin m}, v ∈ X i → first v ≤ i := fun {v i} hi ↦
    Finset.min'_le (bagsOf v) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  obtain ⟨f, hf⟩ := exists_vertexOrdering_monotone first
  have hfirst_mono : ∀ {u v : V}, f u ≤ f v → first u ≤ first v := by
    intro u v huv
    by_contra hgt
    push Not at hgt
    exact not_lt.mpr huv (hf v u hgt)
  refine ⟨f, pathwidthOfOrdering_le_iff.mpr fun v ↦ ?_⟩
  let t := first v
  let S : Finset V := Finset.univ.filter fun u : V ↦ f u ≤ f v ∧ ∃ w : V, f v < f w ∧ G.Adj u w
  have hS_sub_Xt : (S : Set V) ⊆ X t := by
    intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hu
    obtain ⟨huv, w, hvw, hadj⟩ := hu
    obtain ⟨j, huj, hwj⟩ := hPD.1.exists_bag_of_adj hadj
    have h1 : first u ≤ t := hfirst_mono huv
    have h2 : t ≤ j := (hfirst_mono hvw.le).trans (hfirst_le hwj)
    exact hPD.1.inter_subset_of_le h1 h2 ⟨hfirst_mem u, huj⟩
  change S.card ≤ k
  by_cases hexw : ∃ w ∈ X t, f v < f w
  · obtain ⟨w, hwXt, hvw⟩ := hexw
    have hw_not_S : w ∉ (S : Set V) := by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S]
      intro h
      exact not_lt.mpr h.1 hvw
    have hss : (S : Set V) ⊂ X t :=
      Set.ssubset_iff_subset_ne.mpr ⟨hS_sub_Xt, fun heq ↦ hw_not_S (heq ▸ hwXt)⟩
    have hlt := Set.ncard_lt_ncard hss (hPD.2 t).1
    rw [Set.ncard_coe_finset] at hlt
    have hle := (hPD.2 t).2
    omega
  · push Not at hexw
    by_cases hSempty : S = ∅
    · simp [hSempty]
    · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
      have hu₀' := Finset.mem_filter.mp hu₀
      obtain ⟨_, w₀, hvw₀, _⟩ := hu₀'.2
      have hw₀_not_Xt : w₀ ∉ X t := fun hmem ↦ not_le.mpr hvw₀ (hexw w₀ hmem)
      have htw₀_ne : t ≠ first w₀ := fun heq ↦ hw₀_not_Xt (heq ▸ hfirst_mem w₀)
      have htw₀_le : t ≤ first w₀ := hfirst_mono hvw₀.le
      have htw₀_lt : t < first w₀ := lt_of_le_of_ne htw₀_le htw₀_ne
      have ht1 : t.val + 1 < m := by
        have h1 : t.val < (first w₀).val := Fin.lt_def.mp htw₀_lt
        have h2 : (first w₀).val < m := (first w₀).isLt
        omega
      have hS_sub_inter : (S : Set V) ⊆ X t ∩ X ⟨t.val + 1, ht1⟩ := by
        intro u hu
        refine ⟨hS_sub_Xt hu, ?_⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hu
        obtain ⟨huv, w, hvw, hadj⟩ := hu
        obtain ⟨j, huj, hwj⟩ := hPD.1.exists_bag_of_adj hadj
        have hw_not_Xt : w ∉ X t := fun hmem ↦ not_le.mpr hvw (hexw w hmem)
        have htw_lt : t < first w := lt_of_le_of_ne (hfirst_mono hvw.le)
          (fun heq ↦ hw_not_Xt (heq ▸ hfirst_mem w))
        have h1 : first u ≤ ⟨t.val + 1, ht1⟩ :=
          (hfirst_mono huv).trans (Fin.le_def.mpr (by dsimp only; omega))
        have h2 : (⟨t.val + 1, ht1⟩ : Fin m) ≤ j :=
          (Fin.le_def.mpr (by have := Fin.lt_def.mp htw_lt; dsimp only; omega)).trans
            (hfirst_le hwj)
        exact hPD.1.inter_subset_of_le h1 h2 ⟨hfirst_mem u, huj⟩
      calc S.card = (S : Set V).ncard := (Set.ncard_coe_finset S).symm
        _ ≤ (X t ∩ X ⟨t.val + 1, ht1⟩).ncard :=
            Set.ncard_le_ncard hS_sub_inter ((hPD.2 t).1.subset Set.inter_subset_left)
        _ ≤ k := hinter_card t ht1

/-- **Kinnersley's equivalence** (`main.tex:555, 598`, Kinnersley 1992): the vertex separation
number `vertexSeparation G` (Definition (Pathwidth)) equals `SimpleGraph.pathwidth G`
(minimum width of a path-decomposition). -/
theorem vertexSeparation_eq_pathwidth (G : SimpleGraph V) :
    vertexSeparation G = G.pathwidth := by
  apply le_antisymm
  · exact vertexSeparation_le_iff.mpr
      (exists_pathwidthOfOrdering_le_of_hasPathwidthLe G.hasPathwidthLe_pathwidth)
  · obtain ⟨f, hf⟩ := exists_pathwidthOfOrdering_eq_vertexSeparation G
    exact SimpleGraph.pathwidth_le_iff.mpr (hasPathwidthLe_of_pathwidthOfOrdering_le hf.le)

/-- `vertexSeparation G ≤ k` iff `G.HasPathwidthLe k`. -/
theorem vertexSeparation_le_iff_hasPathwidthLe {G : SimpleGraph V} {k : ℕ} :
    vertexSeparation G ≤ k ↔ G.HasPathwidthLe k := by
  rw [vertexSeparation_eq_pathwidth, SimpleGraph.pathwidth_le_iff]

end PathwidthSection

/-! ### Fixed-endbags pathwidth, Equation (15), and edge-contraction monotonicity -/

section FixedEndbagsPathwidth

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Predicate expressing that `f` places all vertices of `U` first, all vertices of `V \ (U ∪ W)`
in the middle, and all vertices of `W` last. Formalizes the ordering constraint in Problem
(Fixed-endbags pathwidth) (`main.tex:602-605`). -/
def IsFixedEndbagsOrdering (U W : Set V) (f : VertexOrdering V) : Prop :=
  (∀ u ∈ U, ∀ v : V, v ∉ U → v ∉ W → f u < f v) ∧
  (∀ v : V, v ∉ U → v ∉ W → ∀ w ∈ W, f v < f w) ∧
  (∀ u ∈ U, ∀ w ∈ W, f u < f w)

/-- Pointwise characterization of `IsFixedEndbagsOrdering`. -/
theorem isFixedEndbagsOrdering_iff {U W : Set V} {f : VertexOrdering V} :
    IsFixedEndbagsOrdering U W f ↔
      (∀ u ∈ U, ∀ v : V, v ∉ U → v ∉ W → f u < f v) ∧
      (∀ v : V, v ∉ U → v ∉ W → ∀ w ∈ W, f v < f w) ∧
      (∀ u ∈ U, ∀ w ∈ W, f u < f w) :=
  Iff.rfl

/-- Every pair of disjoint vertex subsets admits a fixed-endbags ordering. -/
theorem exists_fixedEndbagsOrdering {U W : Set V} (hdisj : Disjoint U W) :
    ∃ f : VertexOrdering V, IsFixedEndbagsOrdering U W f := by
  classical
  obtain ⟨f, hf⟩ := exists_vertexOrdering_monotone
    (fun v : V ↦ if v ∈ U then (0 : ℕ) else if v ∈ W then 2 else 1)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro u hu v hvU hvW
    exact hf u v (by simp [hu, hvU, hvW])
  · intro v hvU hvW w hw
    have hwU : w ∉ U := fun h ↦ Set.disjoint_left.mp hdisj h hw
    exact hf v w (by simp [hvU, hvW, hw, hwU])
  · intro u hu w hw
    have hwU : w ∉ U := fun h ↦ Set.disjoint_left.mp hdisj h hw
    exact hf u w (by simp [hu, hw, hwU])

/-- Fixed-endbags pathwidth of `G` with fixed first bag `U` and fixed last bag `W`
(`main.tex:602-608`). -/
noncomputable def fixedEndbagsPathwidth (G : SimpleGraph V) (U W : Set V) : ℕ :=
  sInf {k : ℕ | ∃ f : VertexOrdering V, IsFixedEndbagsOrdering U W f ∧
    pathwidthOfOrdering G f ≤ k}

/-- Characterization of `fixedEndbagsPathwidth G U W ≤ k` when `U` and `W` are disjoint. -/
theorem fixedEndbagsPathwidth_le_iff {G : SimpleGraph V} {U W : Set V}
    (hdisj : Disjoint U W) {k : ℕ} :
    fixedEndbagsPathwidth G U W ≤ k ↔
      ∃ f : VertexOrdering V, IsFixedEndbagsOrdering U W f ∧ pathwidthOfOrdering G f ≤ k := by
  constructor
  · intro hk
    obtain ⟨f₀, hf₀⟩ := exists_fixedEndbagsOrdering hdisj
    have hne : {m : ℕ | ∃ f : VertexOrdering V, IsFixedEndbagsOrdering U W f ∧
        pathwidthOfOrdering G f ≤ m}.Nonempty :=
      ⟨pathwidthOfOrdering G f₀, f₀, hf₀, le_rfl⟩
    obtain ⟨f, hfix, hpw⟩ := Nat.sInf_mem hne
    exact ⟨f, hfix, hpw.trans hk⟩
  · intro h
    exact Nat.sInf_le h

/-- Every finite graph with disjoint `U, W` admits an optimal fixed-endbags ordering. -/
theorem exists_fixedEndbagsPathwidth_eq {G : SimpleGraph V} {U W : Set V}
    (hdisj : Disjoint U W) :
    ∃ f : VertexOrdering V, IsFixedEndbagsOrdering U W f ∧
      pathwidthOfOrdering G f = fixedEndbagsPathwidth G U W := by
  obtain ⟨f, hfix, hle⟩ := (fixedEndbagsPathwidth_le_iff (G := G) hdisj).mp le_rfl
  exact ⟨f, hfix, le_antisymm hle
    ((fixedEndbagsPathwidth_le_iff (G := G) hdisj).mpr ⟨f, hfix, le_rfl⟩)⟩

/-- Unconstrained vertex separation never exceeds fixed-endbags pathwidth. -/
theorem vertexSeparation_le_fixedEndbagsPathwidth {G : SimpleGraph V} {U W : Set V}
    (hdisj : Disjoint U W) :
    vertexSeparation G ≤ fixedEndbagsPathwidth G U W := by
  obtain ⟨f, _, hpw⟩ := exists_fixedEndbagsPathwidth_eq (G := G) hdisj
  exact (vertexSeparation_le_pathwidthOfOrdering G f).trans hpw.le

/-- Equation `(15)` (`main.tex:732-734`): for any graph with at least two vertices, `pw(G)` is
achieved as `fixedEndbagsPathwidth G {u} {w}` for some distinct `u ≠ w`. -/
theorem exists_fixedEndbagsPathwidth_singletons_eq {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) :
    ∃ u w : V, u ≠ w ∧ fixedEndbagsPathwidth G {u} {w} = vertexSeparation G := by
  obtain ⟨f, hf⟩ := exists_pathwidthOfOrdering_eq_vertexSeparation G
  let u := f.symm ⟨0, by omega⟩
  let w := f.symm ⟨Fintype.card V - 1, by omega⟩
  have huw : u ≠ w := by
    intro h
    have hv := congrArg (fun x ↦ (f x).val) h
    simp only [u, w, Equiv.apply_symm_apply] at hv
    omega
  have hdisj : Disjoint ({u} : Set V) {w} := Set.disjoint_singleton.mpr huw
  refine ⟨u, w, huw, le_antisymm ?_ (vertexSeparation_le_fixedEndbagsPathwidth hdisj)⟩
  rw [fixedEndbagsPathwidth_le_iff hdisj]
  refine ⟨f, ⟨?_, ?_, ?_⟩, hf.le⟩
  · intro x hx v hvU _
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have hvu : v ≠ u := hvU
    have hfu : f u = ⟨0, by omega⟩ := by simp [u]
    have hne : f u ≠ f v := f.injective.ne hvu.symm
    exact lt_of_le_of_ne (hfu ▸ Nat.zero_le (f v).val) hne
  · intro v _ hvW y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have hvw : v ≠ w := hvW
    have hfw : f w = ⟨Fintype.card V - 1, by omega⟩ := by simp [w]
    have hne : f v ≠ f w := f.injective.ne hvw
    exact lt_of_le_of_ne (hfw ▸ Nat.le_sub_one_of_lt (f v).isLt) hne
  · intro x hx y hy
    rw [Set.mem_singleton_iff] at hx hy
    subst hx; subst hy
    have hfu : (f u).val = 0 := by simp [u]
    have hfw : (f w).val = Fintype.card V - 1 := by simp [w]
    exact Fin.lt_def.mpr (by omega)

/-- Decision equivalence corresponding to Equation `(15)` (`main.tex:732-734`): for `|V| ≥ 2`,
`vertexSeparation G ≤ k` iff there exist distinct `u, w ∈ V` with
`fixedEndbagsPathwidth G {u} {w} ≤ k`. -/
theorem vertexSeparation_le_iff_exists_fixedEndbags {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) {k : ℕ} :
    vertexSeparation G ≤ k ↔ ∃ u w : V, u ≠ w ∧ fixedEndbagsPathwidth G {u} {w} ≤ k := by
  constructor
  · intro hk
    obtain ⟨u, w, huw, heq⟩ := exists_fixedEndbagsPathwidth_singletons_eq (G := G) hcard
    exact ⟨u, w, huw, heq.le.trans hk⟩
  · rintro ⟨u, w, huw, h⟩
    exact (vertexSeparation_le_fixedEndbagsPathwidth (Set.disjoint_singleton.mpr huw)).trans h

/-- A graph `G` admits a fixed-endbags path-decomposition of width at most `k` with endbags `U, W`
if there exists a path-decomposition `X : Fin m → Set V` of width `≤ k` with `U ⊆ X 0` and
`W ⊆ X (m - 1)` (`main.tex:588-597`). -/
def HasFixedEndbagsPathDecompLe (G : SimpleGraph V) (U W : Set V) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (X : Fin m → Set V) (hm : 0 < m),
    G.IsPathDecompositionOfWidthLe X k ∧ U ⊆ X ⟨0, hm⟩ ∧ W ⊆ X ⟨m - 1, by omega⟩

omit [Fintype V] in
/-- Witness characterization of `HasFixedEndbagsPathDecompLe`. -/
theorem hasFixedEndbagsPathDecompLe_iff {G : SimpleGraph V} {U W : Set V} {k : ℕ} :
    HasFixedEndbagsPathDecompLe G U W k ↔
      ∃ (m : ℕ) (X : Fin m → Set V) (hm : 0 < m),
        G.IsPathDecompositionOfWidthLe X k ∧ U ⊆ X ⟨0, hm⟩ ∧ W ⊆ X ⟨m - 1, by omega⟩ :=
  Iff.rfl

/-- The symmetric fixed-endbags path-decomposition width `pd_{U,W}(G)`: minimum width `k` of a
path-decomposition `X_1, …, X_ℓ` with `U ⊆ X_1` and `W ⊆ X_ℓ` (`main.tex:588-597`). -/
noncomputable def fixedEndbagsPathDecompWidth (G : SimpleGraph V) (U W : Set V) : ℕ :=
  sInf {k : ℕ | HasFixedEndbagsPathDecompLe G U W k}

/-- Every finite graph admits a trivial 1-bag fixed-endbags path-decomposition of width
`|V| - 1`. -/
theorem hasFixedEndbagsPathDecompLe_trivial (G : SimpleGraph V) (U W : Set V) :
    HasFixedEndbagsPathDecompLe G U W (Fintype.card V - 1) := by
  refine ⟨1, fun _ ↦ Set.univ, Nat.one_pos,
    ⟨G.isPathDecomposition_trivial, fun _ ↦ ⟨Set.finite_univ, ?_⟩⟩,
    Set.subset_univ _, Set.subset_univ _⟩
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  omega

omit [Fintype V] in
/-- Characterization of `fixedEndbagsPathDecompWidth G U W ≤ k`. -/
theorem fixedEndbagsPathDecompWidth_le_iff [Finite V] {G : SimpleGraph V} {U W : Set V} {k : ℕ} :
    fixedEndbagsPathDecompWidth G U W ≤ k ↔ HasFixedEndbagsPathDecompLe G U W k := by
  let _ : Fintype V := Fintype.ofFinite V
  constructor
  · intro hk
    have hne : {m : ℕ | HasFixedEndbagsPathDecompLe G U W m}.Nonempty :=
      ⟨Fintype.card V - 1, hasFixedEndbagsPathDecompLe_trivial G U W⟩
    obtain ⟨m, X, hm, hPD, hU, hW⟩ := Nat.sInf_mem hne
    have hle_k : sInf {m : ℕ | HasFixedEndbagsPathDecompLe G U W m} ≤ k := hk
    exact ⟨m, X, hm, ⟨hPD.1, fun i ↦ ⟨(hPD.2 i).1, (hPD.2 i).2.trans (by omega)⟩⟩, hU, hW⟩
  · intro h
    exact Nat.sInf_le h

omit [Fintype V] in
/-- In any fixed-endbags path-decomposition of width `k`, both `|U| ≤ k + 1` and `|W| ≤ k + 1`. -/
theorem ncard_le_fixedEndbagsPathDecompWidth_add_one [Finite V] (G : SimpleGraph V)
    (U W : Set V) :
    U.ncard ≤ fixedEndbagsPathDecompWidth G U W + 1 ∧
      W.ncard ≤ fixedEndbagsPathDecompWidth G U W + 1 := by
  obtain ⟨m, X, hm, hPD, hU, hW⟩ :=
    (fixedEndbagsPathDecompWidth_le_iff (G := G) (U := U) (W := W)).mp le_rfl
  exact ⟨(Set.ncard_le_ncard hU (hPD.2 ⟨0, hm⟩).1).trans (hPD.2 ⟨0, hm⟩).2,
    (Set.ncard_le_ncard hW (hPD.2 ⟨m - 1, by omega⟩).1).trans (hPD.2 ⟨m - 1, by omega⟩).2⟩

omit [Fintype V] in
/-- Single-edge contraction of a simple graph `G` along an edge `G.Adj x y`: vertices are the
subtype `{v : V // v ≠ y}` (with `x` representing the merged vertex `{x, y}`), inheriting edges
from both `x` and `y`. -/
def contractEdge (G : SimpleGraph V) (x y : V) : SimpleGraph {v : V // v ≠ y} where
  Adj u w :=
    u ≠ w ∧
    (G.Adj u.1 w.1 ∨
      (u.1 = x ∧ G.Adj y w.1) ∨
      (w.1 = x ∧ G.Adj u.1 y))
  symm := ⟨fun _ _ ↦ by
    rintro ⟨hne, h1 | ⟨hux, hyw⟩ | ⟨hwx, huy⟩⟩
    · exact ⟨hne.symm, Or.inl h1.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨hux, hyw.symm⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨hwx, huy.symm⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

omit [Fintype V] in
/-- Adjacency characterization of `contractEdge`. -/
theorem contractEdge_adj_iff (G : SimpleGraph V) (x y : V) (u w : {v : V // v ≠ y}) :
    (contractEdge G x y).Adj u w ↔
      u ≠ w ∧ (G.Adj u.1 w.1 ∨ (u.1 = x ∧ G.Adj y w.1) ∨ (w.1 = x ∧ G.Adj u.1 y)) :=
  Iff.rfl

/-- Deleting a single vertex `y` from an ordering `f` produces an order-preserving vertex ordering
on `{v : V // v ≠ y}`. -/
private theorem exists_orderPreserving_sub_singleton [DecidableEq V] (f : VertexOrdering V)
    (y : V) :
    ∃ f' : VertexOrdering {v : V // v ≠ y},
      ∀ a b : {v : V // v ≠ y}, f' a < f' b ↔ f a.1 < f b.1 := by
  obtain ⟨f', hf'⟩ := exists_vertexOrdering_monotone (fun a : {v : V // v ≠ y} ↦ f a.1)
  refine ⟨f', fun a b ↦ ⟨fun hlt ↦ ?_, fun hlt ↦ hf' a b hlt⟩⟩
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with heq | hgt
  · have hab : a = b := Subtype.ext (f.injective heq.symm)
    subst hab; exact lt_irrefl _ hlt
  · exact not_lt.mpr (hf' b a hgt).le hlt

/-- Contraction monotonicity for `pathwidthOfOrdering`: contracting an edge `(x, y)` with
`f x < f y` into `x` produces an ordering `f'` on `{v // v ≠ y}` with
`pathwidthOfOrdering (contractEdge G x y) f' ≤ pathwidthOfOrdering G f` and preserving all
fixed-endbag constraints when `x, y ∉ U ∪ W`. -/
theorem exists_ordering_contractEdge_le [DecidableEq V] {G : SimpleGraph V} {f : VertexOrdering V}
    {x y : V} (hadj : G.Adj x y) (hxy : f x < f y) :
    ∃ f' : VertexOrdering {v : V // v ≠ y},
      (∀ a b : {v : V // v ≠ y}, f' a < f' b ↔ f a.1 < f b.1) ∧
      pathwidthOfOrdering (contractEdge G x y) f' ≤ pathwidthOfOrdering G f := by
  classical
  obtain ⟨f', hf'⟩ := exists_orderPreserving_sub_singleton f y
  have hf'_le : ∀ a b : {v : V // v ≠ y}, f' a ≤ f' b ↔ f a.1 ≤ f b.1 := fun a b ↦ by
    rw [← not_lt, ← not_lt, hf' b a]
  refine ⟨f', hf', pathwidthOfOrdering_le_iff.mpr fun v ↦ ?_⟩
  refine le_trans ?_ (pathwidthAt_le_pathwidthOfOrdering G f v.1)
  unfold pathwidthAt
  let S' := Finset.univ.filter fun u : {v : V // v ≠ y} ↦
    f' u ≤ f' v ∧ ∃ w : {v : V // v ≠ y}, f' v < f' w ∧ (contractEdge G x y).Adj u w
  let S := Finset.univ.filter fun u : V ↦
    f u ≤ f v.1 ∧ ∃ w : V, f v.1 < f w ∧ G.Adj u w
  let φ : {v : V // v ≠ y} → V := fun u ↦
    if u.1 = x then
      if f v.1 < f y then x
      else if ∃ w : {v : V // v ≠ y}, f v.1 < f w.1 ∧ G.Adj x w.1 then x else y
    else u.1
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨huv', w, hvw', hcadj⟩ := hu
    have huv : f u.1 ≤ f v.1 := (hf'_le u v).mp huv'
    have hvw : f v.1 < f w.1 := (hf' v w).mp hvw'
    by_cases hux : u.1 = x
    · simp only [φ, hux, ↓reduceIte]
      by_cases hvy : f v.1 < f y
      · simp only [hvy, ↓reduceIte]
        exact ⟨hux ▸ huv, y, hvy, hadj⟩
      · simp only [hvy, ↓reduceIte]
        have hfy_lt : f y < f v.1 := by
          have hne : f y ≠ f v.1 := f.injective.ne v.2.symm
          exact lt_of_le_of_ne (not_lt.mp hvy) hne
        by_cases hex : ∃ w' : {v : V // v ≠ y}, f v.1 < f w'.1 ∧ G.Adj x w'.1
        · simp only [hex, ↓reduceIte]
          obtain ⟨w', hvw', hxw'⟩ := hex
          exact ⟨hux ▸ huv, w'.1, hvw', hxw'⟩
        · simp only [hex, ↓reduceIte]
          refine ⟨hfy_lt.le, w.1, hvw, ?_⟩
          rcases hcadj.2 with h1 | ⟨_, hyw⟩ | ⟨hwx, huy⟩
          · exact absurd ⟨w, hvw, hux ▸ h1⟩ hex
          · exact hyw
          · exfalso; exact hcadj.1 (Subtype.ext (hux.trans hwx.symm))
    · simp only [φ, hux, ↓reduceIte]
      refine ⟨huv, ?_⟩
      rcases hcadj.2 with h1 | ⟨hux', _⟩ | ⟨hwx, huy⟩
      · exact ⟨w.1, hvw, h1⟩
      · exact absurd hux' hux
      · exact ⟨y, hvw.trans (hwx ▸ hxy), huy⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    by_cases h1 : u₁.1 = x <;> by_cases h2 : u₂.1 = x
    · exact Subtype.ext (h1.trans h2.symm)
    · exfalso
      simp only [φ, h1, h2, ↓reduceIte] at heq
      split_ifs at heq with ha hb
      · exact h2 heq.symm
      · exact h2 heq.symm
      · exact u₂.2 heq.symm
    · exfalso
      simp only [φ, h1, h2, ↓reduceIte] at heq
      split_ifs at heq with ha hb
      · exact h1 heq
      · exact h1 heq
      · exact u₁.2 heq
    · simp only [φ, h1, h2, ↓reduceIte] at heq
      exact Subtype.ext heq

/-- **Edge-contraction monotonicity for fixed-endbags pathwidth** (used in Theorem 4,
`main.tex:625-626`): contracting an edge `(x, y)` between
two internal vertices `x, y ∉ U ∪ W` does not increase fixed-endbags pathwidth. -/
theorem fixedEndbagsPathwidth_contractEdge_le [DecidableEq V] {G : SimpleGraph V} {U W : Set V}
    (hdisj : Disjoint U W) {x y : V} (hadj : G.Adj x y)
    (hxU : x ∉ U) (hxW : x ∉ W) (hyU : y ∉ U) (hyW : y ∉ W) :
    fixedEndbagsPathwidth (contractEdge G x y)
        ((Subtype.val : {v : V // v ≠ y} → V) ⁻¹' U)
        ((Subtype.val : {v : V // v ≠ y} → V) ⁻¹' W) ≤
      fixedEndbagsPathwidth G U W := by
  classical
  have hdisj' : Disjoint ((Subtype.val : {v : V // v ≠ y} → V) ⁻¹' U)
      ((Subtype.val : {v : V // v ≠ y} → V) ⁻¹' W) := hdisj.preimage _
  obtain ⟨f, hfix, hpw⟩ := exists_fixedEndbagsPathwidth_eq (G := G) hdisj
  rw [← hpw, fixedEndbagsPathwidth_le_iff hdisj']
  rcases lt_or_gt_of_ne (f.injective.ne hadj.ne) with hxy | hyx
  · obtain ⟨f', hf', hle⟩ := exists_ordering_contractEdge_le hadj hxy
    refine ⟨f', ⟨?_, ?_, ?_⟩, hle⟩
    · intro u hu v hvU hvW; exact (hf' u v).mpr (hfix.1 u.1 hu v.1 hvU hvW)
    · intro v hvU hvW w hw; exact (hf' v w).mpr (hfix.2.1 v.1 hvU hvW w.1 hw)
    · intro u hu w hw; exact (hf' u w).mpr (hfix.2.2 u.1 hu w.1 hw)
  · -- Symmetrically, swap `x` and `y` in `contractEdge` via vertex bijection
    obtain ⟨f', hf', hle⟩ := exists_ordering_contractEdge_le hadj.symm hyx
    have hxy_ne : x ≠ y := hadj.ne
    let e : {v : V // v ≠ x} ≃ {v : V // v ≠ y} :=
      { toFun := fun v ↦ if hv : v.1 = y then ⟨x, hxy_ne⟩ else ⟨v.1, hv⟩
        invFun := fun v ↦ if hv : v.1 = x then ⟨y, hxy_ne.symm⟩ else ⟨v.1, hv⟩
        left_inv := fun v ↦ by
          dsimp only
          by_cases hvy : v.1 = y
          · apply Subtype.ext; simp [hvy]
          · apply Subtype.ext; simp [hvy, v.2]
        right_inv := fun v ↦ by
          dsimp only
          by_cases hvx : v.1 = x
          · apply Subtype.ext; simp [hvx]
          · apply Subtype.ext; simp [hvx, v.2] }
    let hiso : contractEdge G y x ≃g contractEdge G x y :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          change (contractEdge G x y).Adj (e a) (e b) ↔ (contractEdge G y x).Adj a b
          simp only [contractEdge_adj_iff, ne_eq, e, Equiv.coe_fn_mk]
          have hne_iff : (¬ (if hv : a.1 = y then (⟨x, hxy_ne⟩ : {v : V // v ≠ y}) else ⟨a.1, hv⟩) =
              if hv : b.1 = y then ⟨x, hxy_ne⟩ else ⟨b.1, hv⟩) ↔ ¬ a = b := by
            constructor
            · intro h hab; subst hab; exact h rfl
            · intro h heq; exact h (e.injective heq)
          rw [hne_iff]
          apply and_congr_right
          intro hab
          by_cases ha : a.1 = y <;> by_cases hb : b.1 = y
          · exact absurd (Subtype.ext (ha.trans hb.symm)) hab
          · simp only [ha, hb, ↓reduceDIte, b.2, true_and, false_and, or_false]
            exact or_comm
          · simp only [ha, hb, ↓reduceDIte, a.2, true_and, false_and, false_or]
            exact or_comm
          · simp only [ha, hb, ↓reduceDIte, a.2, b.2, false_and, or_false] }
    refine ⟨f'.congr e, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro u hu v hvU hvW
      rw [VertexOrdering.congr_lt_iff, hf']
      have hu' : (e.symm u).1 = u.1 := by
        have hux : u.1 ≠ x := fun h ↦ hxU (h ▸ hu)
        simp [e, hux]
      rw [hu']
      by_cases hvx : v.1 = x
      · have hvy : (e.symm v).1 = y := by simp [e, hvx]
        rw [hvy]; exact hfix.1 u.1 hu y hyU hyW
      · have hvv : (e.symm v).1 = v.1 := by simp [e, hvx]
        rw [hvv]; exact hfix.1 u.1 hu v.1 hvU hvW
    · intro v hvU hvW w hw
      rw [VertexOrdering.congr_lt_iff, hf']
      have hw' : (e.symm w).1 = w.1 := by
        have hwx : w.1 ≠ x := fun h ↦ hxW (h ▸ hw)
        simp [e, hwx]
      rw [hw']
      by_cases hvx : v.1 = x
      · have hvy : (e.symm v).1 = y := by simp [e, hvx]
        rw [hvy]; exact hfix.2.1 y hyU hyW w.1 hw
      · have hvv : (e.symm v).1 = v.1 := by simp [e, hvx]
        rw [hvv]; exact hfix.2.1 v.1 hvU hvW w.1 hw
    · intro u hu w hw
      rw [VertexOrdering.congr_lt_iff, hf']
      have hu' : (e.symm u).1 = u.1 := by
        have hux : u.1 ≠ x := fun h ↦ hxU (h ▸ hu)
        simp [e, hux]
      have hw' : (e.symm w).1 = w.1 := by
        have hwx : w.1 ≠ x := fun h ↦ hxW (h ▸ hw)
        simp [e, hwx]
      rw [hu', hw']
      exact hfix.2.2 u.1 hu w.1 hw
    · change pathwidthOfOrdering (contractEdge G x y) (f'.congr hiso.toEquiv) ≤ _
      rw [pathwidthOfOrdering_congr_iso hiso f']
      exact hle

end FixedEndbagsPathwidth

/-! ### Interval overlap bounds and greedy interval coloring (`main.tex:636, 689-692`) -/

section IntervalColoring

variable {V : Type*} [Fintype V]

/-- Right endpoint `max_{w ∈ N[u]} f(w)` of vertex `u`'s interval in ordering `f`
(`main.tex:635, 689`). -/
noncomputable def intervalRight (G : SimpleGraph V) (f : VertexOrdering V) (u : V) : ℕ := by
  classical
  exact max (f u).val ((Finset.univ.filter (G.Adj u)).sup fun w ↦ (f w).val)

/-- Lower bound `(f u).val ≤ intervalRight G f u`. -/
theorem val_le_intervalRight (G : SimpleGraph V) (f : VertexOrdering V) (u : V) :
    (f u).val ≤ intervalRight G f u :=
  le_max_left _ _

/-- Every neighbor `w` of `u` has `(f w).val ≤ intervalRight G f u`. -/
theorem val_le_intervalRight_of_adj {G : SimpleGraph V} {f : VertexOrdering V} {u w : V}
    (hadj : G.Adj u w) : (f w).val ≤ intervalRight G f u := by
  classical
  unfold intervalRight
  exact le_trans (Finset.le_sup (f := fun w ↦ (f w).val)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩)) (le_max_right _ _)

/-- **Interval overlap bound** (`main.tex:636, 689-692`, Bodlaender 1998): at every integer point
`t`, at most `pathwidthOfOrdering G f + 1` intervals `[f(u), intervalRight G f u]` contain `t`. -/
theorem card_activeIntervals_le (G : SimpleGraph V) (f : VertexOrdering V) (t : ℕ) :
    by classical
      exact (Finset.univ.filter fun u : V ↦ (f u).val ≤ t ∧ t ≤ intervalRight G f u).card ≤
        pathwidthOfOrdering G f + 1 := by
  classical
  by_cases ht : t < Fintype.card V
  · let v : V := f.symm ⟨t, ht⟩
    have hfv : (f v).val = t := by simp [v]
    by_cases ht0 : t = 0
    · have hsub : (Finset.univ.filter fun u : V ↦
          (f u).val ≤ t ∧ t ≤ intervalRight G f u) ⊆ {v} := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hu ⊢
        apply f.injective
        apply Fin.ext
        omega
      exact (Finset.card_le_card hsub).trans (by simp)
    · let prev : V := f.symm ⟨t - 1, by omega⟩
      have hfprev : (f prev).val = t - 1 := by simp [prev]
      let S : Finset V := Finset.univ.filter fun u : V ↦
        f u ≤ f prev ∧ ∃ w : V, f prev < f w ∧ G.Adj u w
      have hsub : (Finset.univ.filter fun u : V ↦
          (f u).val ≤ t ∧ t ≤ intervalRight G f u) ⊆ insert v S := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        by_cases huv : u = v
        · exact Finset.mem_insert.mpr (Or.inl huv)
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_, ?_⟩))
          · have hne : (f u).val ≠ t := fun h ↦ huv (f.injective (Fin.ext (h.trans hfv.symm)))
            exact Fin.le_def.mpr (by omega)
          · have hlt : (f u).val < t := by
              have hne : (f u).val ≠ t := fun h ↦ huv (f.injective (Fin.ext (h.trans hfv.symm)))
              omega
            have hsup : t ≤ (Finset.univ.filter (G.Adj u)).sup fun w ↦ (f w).val := by
              unfold intervalRight at hu
              exact (le_max_iff.mp hu.2).resolve_left (not_le.mpr hlt)
            have hne_adj : (Finset.univ.filter (G.Adj u)).Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty] at hempty
              rw [hempty, Finset.sup_empty] at hsup
              change t ≤ 0 at hsup
              omega
            obtain ⟨w, hwmem, hmax⟩ := Finset.exists_mem_eq_sup _ hne_adj (fun w ↦ (f w).val)
            have hadj : G.Adj u w := (Finset.mem_filter.mp hwmem).2
            refine ⟨w, Fin.lt_def.mpr ?_, hadj⟩
            rw [hmax] at hsup
            omega
      have hcardS : S.card = pathwidthAt G f prev := rfl
      have hpw := pathwidthAt_le_pathwidthOfOrdering G f prev
      calc (Finset.univ.filter fun u : V ↦ (f u).val ≤ t ∧ t ≤ intervalRight G f u).card
          ≤ (insert v S).card := Finset.card_le_card hsub
        _ ≤ S.card + 1 := Finset.card_insert_le v S
        _ ≤ pathwidthOfOrdering G f + 1 := by omega
  · have hempty : (Finset.univ.filter fun u : V ↦
        (f u).val ≤ t ∧ t ≤ intervalRight G f u) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hle : intervalRight G f u < Fintype.card V := by
        unfold intervalRight
        apply max_lt (f u).isLt
        by_cases hne : (Finset.univ.filter (G.Adj u)).Nonempty
        · obtain ⟨w, _, hmax⟩ := Finset.exists_mem_eq_sup _ hne (fun w ↦ (f w).val)
          rw [hmax]; exact (f w).isLt
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]
          exact lt_of_le_of_lt (Nat.zero_le _) (f u).isLt
      omega
    simp [hempty]

/-- **Greedy interval coloring** (`main.tex:692`, Bodlaender 1998): any finite family of closed
integer intervals `[l u, r u]` with `l u ≤ r u` and at most `C` intervals covering any single
integer point can be colored with `Fin C` so that no two distinct overlapping intervals share a
color. -/
theorem exists_intervalColoring {ι : Type*} [Fintype ι] (l r : ι → ℕ) (hlr : ∀ u, l u ≤ r u)
    (C : ℕ) (hcov : ∀ t : ℕ, by classical
      exact (Finset.univ.filter fun u : ι ↦ l u ≤ t ∧ t ≤ r u).card ≤ C) :
    ∃ col : ι → Fin C, ∀ u v : ι, u ≠ v → l u ≤ r v → l v ≤ r u → col u ≠ col v := by
  classical
  -- Prove by strong induction on `s.card` for arbitrary `s : Finset ι`
  suffices ∀ (s : Finset ι), ∃ col : ι → Fin C,
      ∀ u ∈ s, ∀ v ∈ s, u ≠ v → l u ≤ r v → l v ≤ r u → col u ≠ col v by
    obtain ⟨col, hcol⟩ := this Finset.univ
    exact ⟨col, fun u v huv h1 h2 ↦ hcol u (Finset.mem_univ u) v (Finset.mem_univ v) huv h1 h2⟩
  intro s
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hs : s = ∅
    · subst hs
      by_cases hC : 0 < C
      · exact ⟨fun _ ↦ ⟨0, hC⟩, fun _ hu ↦ absurd hu (Finset.notMem_empty _)⟩
      · have hC0 : C = 0 := by omega
        -- If `C = 0`, `ι` must be empty because any `u` covers `t = l u`!
        have : IsEmpty ι := ⟨fun u ↦ by
          have h1 : 1 ≤ (Finset.univ.filter fun v : ι ↦ l v ≤ l u ∧ l u ≤ r v).card :=
            Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_rfl, hlr u⟩⟩
          have h2 := hcov (l u)
          omega⟩
        exact ⟨isEmptyElim, fun u ↦ isEmptyElim u⟩
    · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
      -- Pick `u₀ ∈ s` with MAXIMUM left endpoint `l u₀`
      obtain ⟨u₀, hu₀, hmax⟩ := Finset.exists_max_image s l hne
      let s' := s.erase u₀
      have hs'_card : s'.card < n := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hu₀
      obtain ⟨col', hcol'⟩ := ih s'.card hs'_card s' rfl
      -- Every `v ∈ s'` overlapping `u₀` satisfies `l v ≤ l u₀ ≤ r v`!
      let neighbors : Finset ι := s'.filter fun v ↦ l u₀ ≤ r v ∧ l v ≤ r u₀
      have hnbr_sub : insert u₀ neighbors ⊆
          Finset.univ.filter fun v : ι ↦ l v ≤ l u₀ ∧ l u₀ ≤ r v := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Finset.mem_insert.mp hv with rfl | hvn
        · exact ⟨le_rfl, hlr v⟩
        · have hv' := Finset.mem_filter.mp hvn
          have hvs : v ∈ s := Finset.mem_of_mem_erase hv'.1
          exact ⟨hmax v hvs, hv'.2.1⟩
      have hu₀_not_nbr : u₀ ∉ neighbors := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      have hnbr_card : neighbors.card + 1 ≤ C := by
        calc neighbors.card + 1 = (insert u₀ neighbors).card :=
              (Finset.card_insert_of_notMem hu₀_not_nbr).symm
          _ ≤ (Finset.univ.filter fun v : ι ↦ l v ≤ l u₀ ∧ l u₀ ≤ r v).card :=
              Finset.card_le_card hnbr_sub
          _ ≤ C := hcov (l u₀)
      have hused : (neighbors.image col').card < Fintype.card (Fin C) := by
        rw [Fintype.card_fin]
        exact lt_of_le_of_lt Finset.card_image_le (by omega)
      have hfree : (Finset.univ \ neighbors.image col').Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : Finset.univ ⊆ neighbors.image col' := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ] at hle
        omega
      obtain ⟨c₀, hc₀⟩ := hfree
      have hc₀_not : c₀ ∉ neighbors.image col' := (Finset.mem_sdiff.mp hc₀).2
      refine ⟨fun x ↦ if x = u₀ then c₀ else col' x, fun u hu v hv huv h1 h2 ↦ ?_⟩
      by_cases hu_eq : u = u₀
      · subst hu_eq
        have hv_ne : v ≠ u := huv.symm
        have hvs' : v ∈ s' := Finset.mem_erase.mpr ⟨hv_ne, hv⟩
        have hvn : v ∈ neighbors := Finset.mem_filter.mpr ⟨hvs', h1, h2⟩
        simp only [↓reduceIte, hv_ne]
        intro heq
        exact hc₀_not (Finset.mem_image.mpr ⟨v, hvn, heq.symm⟩)
      · by_cases hv_eq : v = u₀
        · subst hv_eq
          have hus' : u ∈ s' := Finset.mem_erase.mpr ⟨hu_eq, hu⟩
          have hun : u ∈ neighbors := Finset.mem_filter.mpr ⟨hus', h2, h1⟩
          simp only [hu_eq, ↓reduceIte]
          intro heq
          exact hc₀_not (Finset.mem_image.mpr ⟨u, hun, heq⟩)
        · simp only [hu_eq, hv_eq, ↓reduceIte]
          exact hcol' u (Finset.mem_erase.mpr ⟨hu_eq, hu⟩) v (Finset.mem_erase.mpr ⟨hv_eq, hv⟩)
            huv h1 h2

end IntervalColoring

end Papers.arxiv_2407_10171

