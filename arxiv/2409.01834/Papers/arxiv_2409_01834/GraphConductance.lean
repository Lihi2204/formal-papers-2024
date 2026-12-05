module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costy Kodsi, Dimosthenis Pasadakis,
   "Nonlinear PageRank Problem for Local Graph Partitioning", arXiv:2409.01834,
   https://arxiv.org/abs/2409.01834. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import Mathlib.Data.Matrix.Basic

import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.List.Sort

/-!
# Weighted Graphs, Conductance, and Sweep-Cut Partitions

This module formalizes Sections 2.1 and 2.2 (`subsec:notions` and `sec:conductance`) of Kodsi and
Pasadakis, *Nonlinear PageRank Problem for Local Graph Partitioning* (`arXiv:2409.01834`),
building on `SimpleGraph` and `ElectricalNetwork.ResistorNetwork`:

1. **Weighted graphs and vertex degrees (`subsec:notions`)**:
   `resistorNetworkOfWeight` constructs an `ElectricalNetwork.ResistorNetwork V` from a simple
   graph `G` and symmetric edge-positive weights `w`; `weightedDegree` defines `d(v) = ∑_u w(u,v)`.
2. **Volume, edge boundary, cut weight, and conductance (`sec:conductance`)**:
   `subsetVolume` (`vol(S)`), `edgeBoundary` (`∂(S)`), `cutWeight` (`w(∂(S))`), and `conductance`
   (`Φ(S) = w(∂(S)) / min(vol(S), vol(Sᶜ))`).
3. **Vertex orderings and sweep-cut sets (`sec:conductance`)**:
   `IsVertexOrdering` (`x(v₁) ≥ ⋯ ≥ x(vₙ)`), `sweepSet` (`S_k = {v₁, ..., v_k}`), and
   `IsMinConductanceSweepSet` (`S_* = argmin_{S ∈ N} Φ(S)`), with unconditional existence proofs.

## Main declarations

- `Papers.arxiv_2409_01834.resistorNetworkOfWeight`
- `Papers.arxiv_2409_01834.weightedDegree`, `Papers.arxiv_2409_01834.subsetVolume`
- `Papers.arxiv_2409_01834.edgeBoundary`, `Papers.arxiv_2409_01834.cutWeight`,
  `Papers.arxiv_2409_01834.conductance`
- `Papers.arxiv_2409_01834.IsVertexOrdering`, `Papers.arxiv_2409_01834.sweepSet`,
  `Papers.arxiv_2409_01834.IsMinConductanceSweepSet`

## Source correspondence

- `prelim.tex`:
  - `\label{subsec:notions}`: `resistorNetworkOfWeight`, `weightedDegree`.
  - `\label{sec:conductance}`: `subsetVolume`, `edgeBoundary`, `cutWeight`, `conductance`,
    `IsVertexOrdering`, `sweepSet`, `IsMinConductanceSweepSet`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2409_01834

section WeightedGraphDefs

variable {V : Type*}

/-- Constructs a canonical `ElectricalNetwork.ResistorNetwork V` from a simple graph `G` and a
symmetric nonnegative weight function `w` positive precisely on the edges of `G`. -/
def resistorNetworkOfWeight (G : SimpleGraph V) (w : V → V → ℝ)
    (hw_nonneg : ∀ u v, 0 ≤ w u v) (hw_symm : ∀ u v, w u v = w v u)
    (hw_adj : ∀ u v, G.Adj u v ↔ 0 < w u v) : ElectricalNetwork.ResistorNetwork V where
  conductance := w
  conductance_nonneg := hw_nonneg
  conductance_symm := hw_symm
  conductance_self v := by
    by_contra hne
    have hpos : 0 < w v v := lt_of_le_of_ne (hw_nonneg v v) (Ne.symm hne)
    exact G.loopless.irrefl v ((hw_adj v v).mpr hpos)

/-- The support graph of `resistorNetworkOfWeight G w ...` is `G`. -/
@[simp, grind =]
theorem supportGraph_resistorNetworkOfWeight (G : SimpleGraph V) (w : V → V → ℝ)
    (hw_nonneg : ∀ u v, 0 ≤ w u v) (hw_symm : ∀ u v, w u v = w v u)
    (hw_adj : ∀ u v, G.Adj u v ↔ 0 < w u v) :
    (resistorNetworkOfWeight G w hw_nonneg hw_symm hw_adj).supportGraph = G := by
  ext u v
  exact (hw_adj u v).symm

/-- Weighted degree `d(v) = ∑_{u ∼ v} w(u, v)` of a vertex `v` in a weighted graph `N`. -/
def weightedDegree (N : ElectricalNetwork.ResistorNetwork V) [Fintype V] (v : V) : ℝ :=
  ∑ u : V, N.conductance u v

/-- Definitional unfolding of `weightedDegree`. -/
theorem weightedDegree_def (N : ElectricalNetwork.ResistorNetwork V) [Fintype V] (v : V) :
    weightedDegree N v = ∑ u : V, N.conductance u v := rfl

/-- `weightedDegree N v` equals the sum over neighbors of `v` in `N.supportGraph`. -/
theorem weightedDegree_eq_sum_neighborFinset (N : ElectricalNetwork.ResistorNetwork V)
    [Fintype V] [DecidableRel N.supportGraph.Adj] (v : V) :
    weightedDegree N v = ∑ u ∈ N.supportGraph.neighborFinset v, N.conductance u v := by
  rw [weightedDegree_def, ← Finset.sum_subset (Finset.subset_univ _)]
  intro u _ hu
  rw [SimpleGraph.mem_neighborFinset] at hu
  by_contra hne
  exact hu (lt_of_le_of_ne (N.conductance_nonneg v u)
    (Ne.symm (by simpa [N.conductance_symm] using hne)))

/-- Weighted degree is nonnegative at every vertex. -/
theorem weightedDegree_nonneg (N : ElectricalNetwork.ResistorNetwork V) [Fintype V] (v : V) :
    0 ≤ weightedDegree N v :=
  Finset.sum_nonneg fun u _ ↦ N.conductance_nonneg u v

/-- On a connected weighted graph with at least one edge, every vertex has strictly positive
weighted degree. -/
theorem weightedDegree_pos_of_connected (N : ElectricalNetwork.ResistorNetwork V) [Fintype V]
    (hconn : N.Connected) (hedge : N.supportGraph.edgeSet.Nonempty) (v : V) :
    0 < weightedDegree N v := by
  classical
  have hdeg_pos : 0 < N.supportGraph.degree v := by
    by_contra h0
    have hzero : N.supportGraph.degree v = 0 := Nat.eq_zero_of_not_pos h0
    obtain ⟨e, he⟩ := hedge
    induction e using Sym2.ind with
    | _ a b =>
      have hab : N.supportGraph.Adj a b := (N.supportGraph.mem_edgeSet).mp he
      obtain ⟨w⟩ := hconn.preconnected v a
      cases w with
      | nil =>
        exact ((SimpleGraph.degree_pos_iff_exists_adj N.supportGraph v).mpr ⟨b, hab⟩).ne' hzero
      | @cons _ u _ hadj _ =>
        exact ((SimpleGraph.degree_pos_iff_exists_adj N.supportGraph v).mpr ⟨u, hadj⟩).ne' hzero
  obtain ⟨u, hu⟩ := (SimpleGraph.degree_pos_iff_exists_adj N.supportGraph v).mp hdeg_pos
  rw [weightedDegree_eq_sum_neighborFinset]
  refine Finset.sum_pos' (fun x _ ↦ N.conductance_nonneg x v) ⟨u, ?_, ?_⟩
  · rwa [SimpleGraph.mem_neighborFinset]
  · simpa [N.conductance_symm] using hu

/-- On an unweighted simple graph `G.resistorNetwork 1`, `weightedDegree` equals `G.degree`. -/
theorem weightedDegree_resistorNetwork_one (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (v : V) :
    weightedDegree (G.resistorNetwork 1) v = (G.degree v : ℝ) := by
  rw [weightedDegree_def, G.degree_eq_sum_if_adj]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hadj : G.Adj u v
  · simp [SimpleGraph.resistorNetwork_conductance_of_adj one_pos hadj, hadj.symm]
  · simp [SimpleGraph.resistorNetwork_conductance_of_not_adj 1 hadj,
      show ¬G.Adj v u from fun h ↦ hadj h.symm]

/-- Volume `vol(S) = ∑_{v ∈ S} d(v)` of a vertex subset `S`. -/
def subsetVolume (N : ElectricalNetwork.ResistorNetwork V) [Fintype V] (S : Finset V) : ℝ :=
  ∑ v ∈ S, weightedDegree N v

/-- Definitional unfolding of `subsetVolume`. -/
theorem subsetVolume_def (N : ElectricalNetwork.ResistorNetwork V) [Fintype V] (S : Finset V) :
    subsetVolume N S = ∑ v ∈ S, weightedDegree N v := rfl

/-- Volume is nonnegative for every subset `S`. -/
theorem subsetVolume_nonneg (N : ElectricalNetwork.ResistorNetwork V) [Fintype V] (S : Finset V) :
    0 ≤ subsetVolume N S :=
  Finset.sum_nonneg fun v _ ↦ weightedDegree_nonneg N v

/-- Total volume `vol(S) + vol(Sᶜ) = vol(univ)`. -/
theorem subsetVolume_add_compl (N : ElectricalNetwork.ResistorNetwork V) [Fintype V]
    [DecidableEq V] (S : Finset V) :
    subsetVolume N S + subsetVolume N Sᶜ = subsetVolume N Finset.univ := by
  simp only [subsetVolume_def]
  exact Finset.sum_add_sum_compl S (weightedDegree N)

/-- On a connected weighted graph with at least one edge, any nonempty subset `S` has strictly
positive volume. -/
theorem subsetVolume_pos_of_connected (N : ElectricalNetwork.ResistorNetwork V) [Fintype V]
    (hconn : N.Connected) (hedge : N.supportGraph.edgeSet.Nonempty) {S : Finset V}
    (hS : S.Nonempty) :
    0 < subsetVolume N S :=
  Finset.sum_pos (fun v _ ↦ weightedDegree_pos_of_connected N hconn hedge v) hS

/-- Edge boundary `∂(S)` of a vertex subset `S` in `G`: edges with one endpoint in `S` and the
other in `Sᶜ`. -/
def edgeBoundary (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ (∃ u ∈ e, u ∈ S) ∧ (∃ v ∈ e, v ∉ S))

/-- Membership characterization for `edgeBoundary G S`. -/
@[simp, grind =]
theorem mem_edgeBoundary_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (u v : V) :
    s(u, v) ∈ edgeBoundary G S ↔ G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by
  simp only [edgeBoundary, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet, Sym2.mem_iff]
  constructor
  · rintro ⟨hadj, ⟨x, rfl | rfl, hx⟩, ⟨y, rfl | rfl, hy⟩⟩
    · exact False.elim (hy hx)
    · exact ⟨hadj, Or.inl ⟨hx, hy⟩⟩
    · exact ⟨hadj, Or.inr ⟨hx, hy⟩⟩
    · exact False.elim (hy hx)
  · rintro ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨hadj, ⟨u, Or.inl rfl, hu⟩, ⟨v, Or.inr rfl, hv⟩⟩
    · exact ⟨hadj, ⟨v, Or.inr rfl, hv⟩, ⟨u, Or.inl rfl, hu⟩⟩

/-- Complement symmetry `∂(Sᶜ) = ∂(S)` of the edge boundary. -/
@[simp]
theorem edgeBoundary_compl (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) :
    edgeBoundary G Sᶜ = edgeBoundary G S := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeBoundary_iff, Finset.mem_compl]
    tauto

/-- On a connected simple graph, every nonempty proper subset `S` has a nonempty edge boundary. -/
theorem edgeBoundary_nonempty_of_connected (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected) {S : Finset V}
    (hS : S.Nonempty) (hSc : S ≠ Finset.univ) :
    (edgeBoundary G S).Nonempty := by
  obtain ⟨u, hu⟩ := hS
  have hex : ∃ v : V, v ∉ S := by
    by_contra hall
    push Not at hall
    exact hSc (Finset.eq_univ_of_forall hall)
  obtain ⟨v, hv⟩ := hex
  obtain ⟨p⟩ := hconn.preconnected u v
  suffices h : ∀ {a b : V} (q : G.Walk a b), a ∈ S → b ∉ S → (edgeBoundary G S).Nonempty from
    h p hu hv
  intro a b q ha hb
  induction q with
  | nil => exact False.elim (hb ha)
  | @cons x y z hadj rest ih =>
    by_cases hy : y ∈ S
    · exact ih hy hb
    · exact ⟨s(x, y), (mem_edgeBoundary_iff G S x y).mpr ⟨hadj, Or.inl ⟨ha, hy⟩⟩⟩

/-- Cut weight `w(∂(S)) = ∑_{e ∈ ∂(S)} w(e)` of a vertex subset `S`. -/
def cutWeight (N : ElectricalNetwork.ResistorNetwork V) [Fintype V] [DecidableEq V]
    [DecidableRel N.supportGraph.Adj] (S : Finset V) : ℝ :=
  ∑ e ∈ edgeBoundary N.supportGraph S, N.conductanceSym2 e

/-- Definitional unfolding of `cutWeight`. -/
theorem cutWeight_def (N : ElectricalNetwork.ResistorNetwork V) [Fintype V] [DecidableEq V]
    [DecidableRel N.supportGraph.Adj] (S : Finset V) :
    cutWeight N S = ∑ e ∈ edgeBoundary N.supportGraph S, N.conductanceSym2 e := rfl

/-- Cut weight is nonnegative. -/
theorem cutWeight_nonneg (N : ElectricalNetwork.ResistorNetwork V) [Fintype V] [DecidableEq V]
    [DecidableRel N.supportGraph.Adj] (S : Finset V) :
    0 ≤ cutWeight N S :=
  Finset.sum_nonneg fun e _ ↦ N.conductanceSym2_nonneg e

/-- Complement symmetry `w(∂(Sᶜ)) = w(∂(S))` of cut weight. -/
@[simp]
theorem cutWeight_compl (N : ElectricalNetwork.ResistorNetwork V) [Fintype V] [DecidableEq V]
    [DecidableRel N.supportGraph.Adj] (S : Finset V) :
    cutWeight N Sᶜ = cutWeight N S := by
  simp [cutWeight_def]

/-- Ordered-pair sum formula `w(∂(S)) = ∑_{u ∈ S} ∑_{v ∈ Sᶜ} w(u, v)`. -/
theorem cutWeight_eq_sum_pairs (N : ElectricalNetwork.ResistorNetwork V) [Fintype V]
    [DecidableEq V] [DecidableRel N.supportGraph.Adj] (S : Finset V) :
    cutWeight N S = ∑ u ∈ S, ∑ v ∈ Sᶜ, N.conductance u v := by
  rw [cutWeight_def]
  have hprod : ∑ u ∈ S, ∑ v ∈ Sᶜ, N.conductance u v =
      ∑ p ∈ (S ×ˢ Sᶜ).filter (fun p ↦ N.supportGraph.Adj p.1 p.2), N.conductance p.1 p.2 := by
    rw [← Finset.sum_product',
      ← Finset.sum_filter_of_ne (p := fun p : V × V ↦ N.supportGraph.Adj p.1 p.2)]
    intro p _ hne
    by_contra hnadj
    exact hne (le_antisymm (not_lt.mp fun hlt ↦ hnadj hlt) (N.conductance_nonneg p.1 p.2))
  rw [hprod]
  refine (Finset.sum_bij (fun (p : V × V) _ ↦ s(p.1, p.2))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun e he ↦ ?_) (fun p _ ↦ rfl)).symm
  · rcases Finset.mem_filter.mp hp with ⟨hp_prod, hadj⟩
    rcases Finset.mem_product.mp hp_prod with ⟨hp1, hp2⟩
    rw [Finset.mem_compl] at hp2
    exact (mem_edgeBoundary_iff N.supportGraph S p.1 p.2).mpr ⟨hadj, Or.inl ⟨hp1, hp2⟩⟩
  · rcases Finset.mem_filter.mp hp₁ with ⟨hp₁_prod, _⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂_prod, _⟩
    rcases Finset.mem_product.mp hp₁_prod with ⟨hu₁, hv₁⟩
    rcases Finset.mem_product.mp hp₂_prod with ⟨hu₂, hv₂⟩
    rw [Finset.mem_compl] at hv₁ hv₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (hv₂ (h1 ▸ hu₁))
  · induction e using Sym2.ind with
    | _ u v =>
      rcases (mem_edgeBoundary_iff N.supportGraph S u v).mp he with ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
      · refine ⟨(u, v), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_compl.mpr hv⟩, hadj⟩, rfl⟩
      · refine ⟨(v, u), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_compl.mpr hu⟩, hadj.symm⟩, Sym2.eq_swap⟩

/-- On an unweighted simple graph `G.resistorNetwork 1`, `cutWeight` is the cardinality of
`edgeBoundary G S`. -/
theorem cutWeight_resistorNetwork_one (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [DecidableRel (G.resistorNetwork 1).supportGraph.Adj] (S : Finset V) :
    cutWeight (G.resistorNetwork 1) S = ((edgeBoundary G S).card : ℝ) := by
  have hsupp : (G.resistorNetwork 1).supportGraph = G :=
    SimpleGraph.resistorNetwork_supportGraph_of_pos G one_pos
  rw [cutWeight_def]
  have hbij : ∑ e ∈ edgeBoundary (G.resistorNetwork 1).supportGraph S,
      (G.resistorNetwork 1).conductanceSym2 e = ∑ _e ∈ edgeBoundary G S, (1 : ℝ) := by
    refine Finset.sum_bij (fun e _ ↦ e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ h) (fun e he ↦ ?_)
      (fun e he ↦ ?_)
    · induction e using Sym2.ind with
      | _ u v =>
        have h := (mem_edgeBoundary_iff _ S u v).mp he
        rw [hsupp] at h
        exact (mem_edgeBoundary_iff G S u v).mpr h
    · refine ⟨e, ?_, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        have h := (mem_edgeBoundary_iff G S u v).mp he
        rw [← hsupp] at h
        exact (mem_edgeBoundary_iff _ S u v).mpr h
    · induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := by
          have h := ((mem_edgeBoundary_iff _ S u v).mp he).1
          rwa [hsupp] at h
        simp [ElectricalNetwork.ResistorNetwork.conductanceSym2_mk,
          SimpleGraph.resistorNetwork_conductance_of_adj one_pos hadj]
  rw [hbij, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Conductance (Cheeger ratio) `Φ(S) = w(∂(S)) / min(vol(S), vol(Sᶜ))` of a vertex subset `S`. -/
noncomputable def conductance (N : ElectricalNetwork.ResistorNetwork V) [Fintype V]
    [DecidableEq V] [DecidableRel N.supportGraph.Adj] (S : Finset V) : ℝ :=
  cutWeight N S / min (subsetVolume N S) (subsetVolume N Sᶜ)

/-- Definitional unfolding of `conductance`. -/
theorem conductance_def (N : ElectricalNetwork.ResistorNetwork V) [Fintype V] [DecidableEq V]
    [DecidableRel N.supportGraph.Adj] (S : Finset V) :
    conductance N S = cutWeight N S / min (subsetVolume N S) (subsetVolume N Sᶜ) := rfl

/-- Conductance is nonnegative. -/
theorem conductance_nonneg (N : ElectricalNetwork.ResistorNetwork V) [Fintype V] [DecidableEq V]
    [DecidableRel N.supportGraph.Adj] (S : Finset V) :
    0 ≤ conductance N S :=
  div_nonneg (cutWeight_nonneg N S)
    (le_min (subsetVolume_nonneg N S) (subsetVolume_nonneg N Sᶜ))

/-- Complement symmetry `Φ(Sᶜ) = Φ(S)` of conductance. -/
@[simp]
theorem conductance_compl (N : ElectricalNetwork.ResistorNetwork V) [Fintype V] [DecidableEq V]
    [DecidableRel N.supportGraph.Adj] (S : Finset V) :
    conductance N Sᶜ = conductance N S := by
  simp [conductance_def, min_comm]

/-- When `vol(S) ≤ vol(Sᶜ)`, `Φ(S) = w(∂(S)) / vol(S)`. -/
theorem conductance_eq_div_subsetVolume (N : ElectricalNetwork.ResistorNetwork V) [Fintype V]
    [DecidableEq V] [DecidableRel N.supportGraph.Adj] {S : Finset V}
    (hvol : subsetVolume N S ≤ subsetVolume N Sᶜ) :
    conductance N S = cutWeight N S / subsetVolume N S := by
  rw [conductance_def, min_eq_left hvol]

/-- A vertex ordering `v_1, ..., v_n` is nonincreasing along `x : V → ℝ` if
`x(v_i) ≥ x(v_j)` whenever `i ≤ j`. -/
def IsVertexOrdering (x : V → ℝ) [Fintype V] (ord : Fin (Fintype.card V) ≃ V) : Prop :=
  Antitone (x ∘ ord)

/-- Definitional unfolding of `IsVertexOrdering`. -/
theorem isVertexOrdering_def (x : V → ℝ) [Fintype V] (ord : Fin (Fintype.card V) ≃ V) :
    IsVertexOrdering x ord = Antitone (x ∘ ord) := rfl

/-- Every function `x : V → ℝ` on a finite vertex set admits a nonincreasing vertex ordering. -/
theorem exists_isVertexOrdering [Fintype V] (x : V → ℝ) :
    ∃ ord : Fin (Fintype.card V) ≃ V, IsVertexOrdering x ord := by
  classical
  let l : List V := (Finset.univ : Finset V).toList.mergeSort (fun u v ↦ decide (x v ≤ x u))
  have hl_perm : l.Perm (Finset.univ : Finset V).toList := List.mergeSort_perm _ _
  have hl_nodup : l.Nodup := hl_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hl_len : l.length = Fintype.card V := hl_perm.length_eq.trans (by simp)
  have hl_mem : ∀ v : V, v ∈ l := fun v ↦
    hl_perm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ v))
  have hl_sorted : l.Pairwise (fun u v ↦ decide (x v ≤ x u) = true) :=
    (Finset.univ : Finset V).toList.pairwise_mergeSort
      (le := fun u v ↦ decide (x v ≤ x u))
      (fun u v w h1 h2 ↦ decide_eq_true (le_trans (of_decide_eq_true h2) (of_decide_eq_true h1)))
      (fun u v ↦ by
        rcases le_total (x v) (x u) with h | h
        · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h))
        · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h)))
  let ord : Fin (Fintype.card V) ≃ V :=
    { toFun := fun i ↦ l[i.val]'(by omega)
      invFun := fun v ↦ ⟨l.idxOf v, by
        have hlt := List.idxOf_lt_length_iff.mpr (hl_mem v)
        omega⟩
      left_inv := fun i ↦ Fin.ext (hl_nodup.idxOf_getElem i.val (by omega))
      right_inv := fun v ↦ List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hl_mem v)) }
  refine ⟨ord, fun i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact of_decide_eq_true (List.pairwise_iff_getElem.mp hl_sorted i.val j.val
      (by omega) (by omega) hlt)

/-- The `k`-th sweep set `S_k = {v_1, ..., v_k}` associated with a vertex ordering
`ord : Fin n ≃ V`. -/
def sweepSet [Fintype V] (ord : Fin (Fintype.card V) ≃ V) (k : ℕ) : Finset V :=
  (Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val < k)).map ord.toEmbedding

/-- Every sweep set `S_k` with `1 ≤ k` is nonempty. -/
theorem sweepSet_nonempty [Fintype V] (ord : Fin (Fintype.card V) ≃ V) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < Fintype.card V) :
    (sweepSet ord k).Nonempty := by
  refine ⟨ord ⟨0, by omega⟩, Finset.mem_map.mpr ⟨⟨0, by omega⟩, ?_, rfl⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Every sweep set `S_k` with `k < |V|` is a proper subset of `V`. -/
theorem sweepSet_ne_univ [Fintype V] (ord : Fin (Fintype.card V) ≃ V) {k : ℕ}
    (hk2 : k < Fintype.card V) :
    sweepSet ord k ≠ Finset.univ := by
  intro heq
  have hmem : ord ⟨k, hk2⟩ ∈ sweepSet ord k := heq ▸ Finset.mem_univ _
  rcases Finset.mem_map.mp hmem with ⟨i, hi, hord⟩
  have hi_eq : i = ⟨k, hk2⟩ := ord.injective hord
  subst hi_eq
  simp at hi

/-- A vertex subset `S_*` is a minimum-conductance sweep set for `x : V → ℝ` if there exists a
nonincreasing vertex ordering `ord` for `x` such that `S_* = S_k` (`1 ≤ k < n`) minimizes
`Φ(S_j)` over all `1 ≤ j < n`. -/
def IsMinConductanceSweepSet (N : ElectricalNetwork.ResistorNetwork V) [Fintype V] [DecidableEq V]
    [DecidableRel N.supportGraph.Adj] (x : V → ℝ) (S_star : Finset V) : Prop :=
  ∃ (ord : Fin (Fintype.card V) ≃ V) (k : ℕ),
    1 ≤ k ∧ k < Fintype.card V ∧ IsVertexOrdering x ord ∧ S_star = sweepSet ord k ∧
      ∀ j : ℕ, 1 ≤ j → j < Fintype.card V →
        conductance N S_star ≤ conductance N (sweepSet ord j)

/-- Whenever `2 ≤ |V|`, every vector `x : V → ℝ` admits a minimum-conductance sweep set `S_*`. -/
theorem exists_isMinConductanceSweepSet (N : ElectricalNetwork.ResistorNetwork V) [Fintype V]
    [DecidableEq V] [DecidableRel N.supportGraph.Adj] (hcard : 2 ≤ Fintype.card V) (x : V → ℝ) :
    ∃ S_star : Finset V, IsMinConductanceSweepSet N x S_star := by
  obtain ⟨ord, hord⟩ := exists_isVertexOrdering x
  let idxFin : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 1 ≤ i.val)
  have hne : idxFin.Nonempty := ⟨⟨1, by omega⟩, by simp [idxFin]⟩
  obtain ⟨i_star, hi_star, hmin⟩ :=
    Finset.exists_min_image idxFin (fun i ↦ conductance N (sweepSet ord i.val)) hne
  refine ⟨sweepSet ord i_star.val, ord, i_star.val, (Finset.mem_filter.mp hi_star).2,
    i_star.isLt, hord, rfl, fun j hj1 hj2 ↦ ?_⟩
  exact hmin ⟨j, hj2⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩)

end WeightedGraphDefs

end Papers.arxiv_2409_01834
