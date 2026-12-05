module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Chahua, Juan Gutierrez, "On Tuza's
   Conjecture in Dense Graphs", arXiv:2405.11409v1, https://arxiv.org/abs/2405.11409v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Set.Card

/-!
# Preliminaries, Chromatic Index, and Multipartite Partitions

Foundational definitions and preliminary results for Luis Chahua and Juan Gutiérrez,
*On Tuza's Conjecture in Dense Graphs* (`arXiv:2405.11409`), formalized in Lean with standard
axioms on `SimpleGraph`.

## Main declarations

- `Papers.arxiv_2405_11409.chromaticIndex`: the chromatic index $\chi'(G)$ of a simple graph,
  with line-graph coloring, `SimpleGraph.IsProperEdgeColoring`, and disjoint-matching partition
  characterizations, degree lower bounds, monotonicity, isomorphism invariance, and Vizing's upper
  bound `chromaticIndex_le_maxDegree_add_one`.
- `Papers.arxiv_2405_11409.IsKLPartition`, `Papers.arxiv_2405_11409.IsCompleteKLPartition`,
  `Papers.arxiv_2405_11409.IsKLGraph`, `Papers.arxiv_2405_11409.IsCompleteKLGraph`:
  $(k, \ell)$-partitions and complete $(k, \ell)$-graphs, together with explicit part predicates
  for split, bipartite, tripartite, $4$-partite, and neighborhood-nested threshold split graphs,
  bridges to `SimpleGraph.IsSplitPartition`, `SimpleGraph.IsBipartite`, and
  `SimpleGraph.IsThresholdGraph`, and part-sorting symmetry lemmas.

## Source correspondence

- `intro.tex` (lines 50–55): `(k, ℓ)`-graphs, split, bipartite, tripartite, `4`-partite, and
  threshold graphs, matchings, edge-colorings, and chromatic index `χ'(G)`.
- `\label{prop:tuza-vizing}` (`intro.tex`, lines 82–85): `chromaticIndex_le_maxDegree_add_one`.
-/

public section

open Finset

namespace Papers.arxiv_2405_11409

/-! ### Chromatic index, disjoint-matching partitions, and Vizing's bound -/

section ChromaticIndex

/-- The chromatic index $\chi'(G)$ of a simple graph $G$, defined via `G.lineGraph`. -/
noncomputable def chromaticIndex {V : Type*} (G : SimpleGraph V) : ℕ :=
  G.lineGraph.chromaticNumber.toNat

/-- Definitional expansion of `chromaticIndex`. -/
theorem chromaticIndex_def {V : Type*} (G : SimpleGraph V) :
    chromaticIndex G = G.lineGraph.chromaticNumber.toNat := by
  unfold chromaticIndex; rfl

private lemma lineGraph_colorable_card_edgeSet {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ n : ℕ, G.lineGraph.Colorable n := by
  cases nonempty_fintype V; classical
  exact ⟨Fintype.card G.edgeSet, G.lineGraph.colorable_of_fintype⟩

/-- On a finite vertex type, `(chromaticIndex G : ℕ∞)` equals `G.lineGraph.chromaticNumber`. -/
theorem coe_chromaticIndex_eq_chromaticNumber_lineGraph {V : Type*} [Finite V]
    (G : SimpleGraph V) : (chromaticIndex G : ℕ∞) = G.lineGraph.chromaticNumber := by
  obtain ⟨n, hn⟩ := lineGraph_colorable_card_edgeSet G
  exact ENat.natCast_toNat (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := n)) hn.chromaticNumber_le)

/-- On a finite vertex type, `chromaticIndex G ≤ k` iff `G.lineGraph` is `k`-colorable. -/
theorem chromaticIndex_le_iff_colorable_lineGraph {V : Type*} [Finite V] (G : SimpleGraph V)
    (k : ℕ) : chromaticIndex G ≤ k ↔ G.lineGraph.Colorable k := by
  rw [← Nat.cast_le (α := ℕ∞), coe_chromaticIndex_eq_chromaticNumber_lineGraph,
    G.lineGraph.chromaticNumber_le_iff_colorable]

/-- On a finite vertex type, `chromaticIndex G ≤ k` iff `G` admits a proper
`Fin k`-edge-coloring. -/
theorem chromaticIndex_le_iff_exists_isProperEdgeColoring {V : Type*} [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    chromaticIndex G ≤ k ↔ ∃ c : G.EdgeLabeling (Fin k), G.IsProperEdgeColoring c := by
  rw [chromaticIndex_le_iff_colorable_lineGraph,
    G.colorable_lineGraph_iff_exists_isProperEdgeColoring]

/-- The edgeless graph `⊥` has chromatic index `0`. -/
@[simp, grind =]
theorem chromaticIndex_bot {V : Type*} : chromaticIndex (⊥ : SimpleGraph V) = 0 := by
  have hcol : (⊥ : SimpleGraph V).lineGraph.Colorable 0 :=
    ⟨SimpleGraph.Coloring.mk (fun e ↦ False.elim (by simpa using e.2)) fun {e₁ _} _ ↦
      False.elim (by simpa using e₁.2)⟩
  exact Nat.eq_zero_of_le_zero (ENat.toNat_le_of_le_natCast hcol.chromaticNumber_le)

/-- On a finite vertex type, `chromaticIndex G = 0` if and only if `G = ⊥`. -/
theorem chromaticIndex_eq_zero_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    chromaticIndex G = 0 ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ chromaticIndex_bot⟩
  obtain ⟨C⟩ := (chromaticIndex_le_iff_colorable_lineGraph G 0).mp h.le
  ext u v; simp only [SimpleGraph.bot_adj, iff_false]; exact fun huv ↦ Fin.elim0 (C ⟨s(u, v), huv⟩)

/-- Every vertex degree is bounded above by `chromaticIndex G` on a finite vertex type. -/
theorem degree_le_chromaticIndex {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.degree v ≤ chromaticIndex G := by
  rw [← Nat.cast_le (α := ℕ∞), coe_chromaticIndex_eq_chromaticNumber_lineGraph]
  exact G.degree_le_chromaticNumber_lineGraph v

/-- For any finite simple graph `G`, `G.maxDegree ≤ chromaticIndex G`. -/
theorem maxDegree_le_chromaticIndex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.maxDegree ≤ chromaticIndex G := by
  rw [← Nat.cast_le (α := ℕ∞), coe_chromaticIndex_eq_chromaticNumber_lineGraph]
  exact G.maxDegree_le_chromaticNumber_lineGraph

/-- `chromaticIndex` is monotone with respect to the subgraph order on a finite vertex type. -/
theorem chromaticIndex_mono {V : Type*} [Finite V] {H G : SimpleGraph V} (h : H ≤ G) :
    chromaticIndex H ≤ chromaticIndex G := by
  rw [chromaticIndex_le_iff_exists_isProperEdgeColoring]
  obtain ⟨c, hc⟩ :=
    (chromaticIndex_le_iff_exists_isProperEdgeColoring G (chromaticIndex G)).mp le_rfl
  exact ⟨c.pullback (SimpleGraph.Hom.ofLE h), hc.mono h⟩

/-- Graph isomorphisms preserve `chromaticIndex` on finite vertex types. -/
theorem chromaticIndex_congr {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : chromaticIndex G = chromaticIndex H := by
  apply le_antisymm <;> rw [chromaticIndex_le_iff_exists_isProperEdgeColoring]
  · obtain ⟨c, hc⟩ := (chromaticIndex_le_iff_exists_isProperEdgeColoring H _).mp le_rfl
    exact ⟨c.pullback e.toHom, hc.pullback_of_injective e.toHom e.injective⟩
  · obtain ⟨c, hc⟩ := (chromaticIndex_le_iff_exists_isProperEdgeColoring G _).mp le_rfl
    exact ⟨c.pullback e.symm.toHom, hc.pullback_of_injective e.symm.toHom e.symm.injective⟩

/-- Vizing's upper bound: every finite simple graph satisfies
`chromaticIndex G ≤ G.maxDegree + 1`. -/
theorem chromaticIndex_le_maxDegree_add_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : chromaticIndex G ≤ G.maxDegree + 1 :=
  (chromaticIndex_le_iff_colorable_lineGraph G _).mpr G.colorable_lineGraph_maxDegree_add_one

private def IsEdgeSetMatching {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧
    ∀ ⦃e₁ : Sym2 V⦄, e₁ ∈ M → ∀ ⦃e₂ : Sym2 V⦄, e₂ ∈ M → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset

private def IsMatchingEdgeColoring {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (M : Fin k → Finset (Sym2 V)) : Prop :=
  (∀ i : Fin k, IsEdgeSetMatching G (M i)) ∧ (Pairwise fun i j ↦ Disjoint (M i) (M j)) ∧
    Finset.univ.biUnion M = G.edgeFinset

private lemma chromaticIndex_le_iff_exists_isMatchingEdgeColoring {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    chromaticIndex G ≤ k ↔ ∃ M : Fin k → Finset (Sym2 V), IsMatchingEdgeColoring G M := by
  rw [chromaticIndex_le_iff_exists_isProperEdgeColoring]; constructor
  · rintro ⟨c, hc⟩; classical
    let M : Fin k → Finset (Sym2 V) := fun i ↦
      G.edgeFinset.filter fun e ↦ ∃ he : e ∈ G.edgeSet, c ⟨e, he⟩ = i
    refine ⟨M, fun i ↦ ⟨Finset.filter_subset _ _, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩,
      fun i j hij ↦ Finset.disjoint_left.mpr fun e he₁ he₂ ↦
        hij ((Finset.mem_filter.mp he₁).2.2.symm.trans (Finset.mem_filter.mp he₂).2.2), ?_⟩
    · obtain ⟨he₁', hc₁⟩ := (Finset.mem_filter.mp he₁).2
      obtain ⟨he₂', hc₂⟩ := (Finset.mem_filter.mp he₂).2
      refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hc (SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨fun h ↦ hne (congrArg Subtype.val h), v, Sym2.mem_toFinset.mp hv₁,
          Sym2.mem_toFinset.mp hv₂⟩) (hc₁.trans hc₂.symm)
    · ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, M, Finset.mem_filter]
      exact ⟨fun ⟨_, he, _⟩ ↦ he,
        fun he ↦ ⟨c ⟨e, G.mem_edgeFinset.mp he⟩, he, G.mem_edgeFinset.mp he, rfl⟩⟩
  · rintro ⟨M, hmatch, _, hunion⟩
    have hex : ∀ e : G.edgeSet, ∃ i : Fin k, e.1 ∈ M i := fun e ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hunion ▸ G.mem_edgeFinset.mpr e.2); exact ⟨i, hi⟩
    let c : G.EdgeLabeling (Fin k) := fun e ↦ (hex e).choose
    refine ⟨c, fun e₁ e₂ hadj hcol ↦ ?_⟩
    obtain ⟨hne, v, hv₁, hv₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
    have he₁ : e₁.1 ∈ M (c e₁) := (hex e₁).choose_spec
    have he₂ : e₂.1 ∈ M (c e₁) := hcol ▸ (hex e₂).choose_spec
    have hdisj : Disjoint e₁.1.toFinset e₂.1.toFinset :=
      (hmatch (c e₁)).2 he₁ he₂ (fun h ↦ hne (Subtype.ext h))
    exact Finset.disjoint_left.mp hdisj
      (Sym2.mem_toFinset.mpr hv₁) (Sym2.mem_toFinset.mpr hv₂)

/-- Characterization of `chromaticIndex G ≤ k` as a partition of `G.edgeFinset` into `k` pairwise
disjoint matchings. -/
theorem chromaticIndex_le_iff_exists_disjoint_matchings {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    chromaticIndex G ≤ k ↔ ∃ M : Fin k → Finset (Sym2 V), (∀ i : Fin k, M i ⊆ G.edgeFinset) ∧
      (∀ (i : Fin k), ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
      (Pairwise fun i j ↦ Disjoint (M i) (M j)) ∧ Finset.univ.biUnion M = G.edgeFinset := by
  rw [chromaticIndex_le_iff_exists_isMatchingEdgeColoring]
  exact ⟨fun ⟨M, h1, h2, h3⟩ ↦ ⟨M, fun i ↦ (h1 i).1, fun i ↦ (h1 i).2, h2, h3⟩,
    fun ⟨M, h1, h2, h3, h4⟩ ↦ ⟨M, fun i ↦ ⟨h1 i, h2 i⟩, h3, h4⟩⟩

end ChromaticIndex

/-! ### `(k, ℓ)`-graphs, multipartite partitions, split graphs, and threshold split graphs -/

section Partitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A `(k, ℓ)`-partition of `G` into `k` cliques and `ℓ` independent sets. -/
def IsKLPartition (G : SimpleGraph V) (k ℓ : ℕ) (X : Fin (k + ℓ) → Finset V) : Prop :=
  (Pairwise fun i j ↦ Disjoint (X i) (X j)) ∧ Finset.univ.biUnion X = Finset.univ ∧
    (∀ i : Fin (k + ℓ), i.1 < k → G.IsClique (X i : Set V)) ∧
    (∀ i : Fin (k + ℓ), k ≤ i.1 → G.IsIndepSet (X i : Set V))

/-- Definitional expansion of `IsKLPartition`. -/
theorem isKLPartition_def (G : SimpleGraph V) (k ℓ : ℕ) (X : Fin (k + ℓ) → Finset V) :
    IsKLPartition G k ℓ X = ((Pairwise fun i j ↦ Disjoint (X i) (X j)) ∧
      Finset.univ.biUnion X = Finset.univ ∧
      (∀ i : Fin (k + ℓ), i.1 < k → G.IsClique (X i : Set V)) ∧
      (∀ i : Fin (k + ℓ), k ≤ i.1 → G.IsIndepSet (X i : Set V))) := by
  unfold IsKLPartition; rfl

/-- Logical characterization of `IsKLPartition`. -/
@[simp, grind =]
theorem isKLPartition_iff {G : SimpleGraph V} {k ℓ : ℕ} {X : Fin (k + ℓ) → Finset V} :
    IsKLPartition G k ℓ X ↔ (Pairwise fun i j ↦ Disjoint (X i) (X j)) ∧
      Finset.univ.biUnion X = Finset.univ ∧
      (∀ i : Fin (k + ℓ), i.1 < k → G.IsClique (X i : Set V)) ∧
      (∀ i : Fin (k + ℓ), k ≤ i.1 → G.IsIndepSet (X i : Set V)) := by
  unfold IsKLPartition; exact Iff.rfl

/-- The parts of a `(k, ℓ)`-partition are pairwise disjoint as sets. -/
theorem IsKLPartition.pairwiseDisjoint_coe {G : SimpleGraph V} {k ℓ : ℕ}
    {X : Fin (k + ℓ) → Finset V} (h : IsKLPartition G k ℓ X) :
    (Set.univ : Set (Fin (k + ℓ))).PairwiseDisjoint (fun i ↦ (X i : Set V)) :=
  fun _ _ _ _ hij ↦ Finset.disjoint_coe.mpr (h.1 hij)

/-- The part sizes of a `(k, ℓ)`-partition sum to `Fintype.card V`. -/
theorem IsKLPartition.sum_card_eq {G : SimpleGraph V} {k ℓ : ℕ} {X : Fin (k + ℓ) → Finset V}
    (h : IsKLPartition G k ℓ X) : ∑ i : Fin (k + ℓ), #(X i) = Fintype.card V := by
  rw [← Finset.card_biUnion (fun _ _ _ _ hij ↦ h.1 hij), h.2.1, Finset.card_univ]

/-- Every vertex belongs to a unique part of a `(k, ℓ)`-partition. -/
theorem IsKLPartition.existsUnique_mem {G : SimpleGraph V} {k ℓ : ℕ} {X : Fin (k + ℓ) → Finset V}
    (h : IsKLPartition G k ℓ X) (v : V) : ∃! i : Fin (k + ℓ), v ∈ X i := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (h.2.1.symm ▸ Finset.mem_univ v)
  exact ⟨i, hi, fun j hj ↦ by_contra fun hji ↦ Finset.disjoint_left.mp (h.1 hji) hj hi⟩

/-- A `(0, ℓ)`-partition gives an `ℓ`-coloring of `G`. -/
theorem IsKLPartition.colorable_of_zero_left {G : SimpleGraph V} {ℓ : ℕ}
    {X : Fin (0 + ℓ) → Finset V} (h : IsKLPartition G 0 ℓ X) : G.Colorable ℓ := by
  let f : V → Fin (0 + ℓ) := fun v ↦ (h.existsUnique_mem v).choose
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ Fin.cast (Nat.zero_add ℓ) (f v)) fun {u v} hadj heq ↦ ?_⟩
  have hf : f u = f v := (Fin.cast_injective (Nat.zero_add ℓ)) heq
  exact h.2.2.2 (f u) (Nat.zero_le _) (h.existsUnique_mem u).choose_spec.1
    (hf ▸ (h.existsUnique_mem v).choose_spec.1) hadj.ne hadj

/-- A `(k, ℓ)`-partition is *complete* if every pair of vertices in distinct parts is adjacent. -/
def IsCompleteKLPartition (G : SimpleGraph V) (k ℓ : ℕ) (X : Fin (k + ℓ) → Finset V) : Prop :=
  IsKLPartition G k ℓ X ∧
    ∀ ⦃i j : Fin (k + ℓ)⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ X i → ∀ ⦃v : V⦄, v ∈ X j → G.Adj u v

/-- Definitional expansion of `IsCompleteKLPartition`. -/
theorem isCompleteKLPartition_def (G : SimpleGraph V) (k ℓ : ℕ) (X : Fin (k + ℓ) → Finset V) :
    IsCompleteKLPartition G k ℓ X = (IsKLPartition G k ℓ X ∧
      ∀ ⦃i j : Fin (k + ℓ)⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ X i → ∀ ⦃v : V⦄, v ∈ X j → G.Adj u v) := by
  unfold IsCompleteKLPartition; rfl

/-- Logical characterization of `IsCompleteKLPartition`. -/
@[simp, grind =]
theorem isCompleteKLPartition_iff {G : SimpleGraph V} {k ℓ : ℕ} {X : Fin (k + ℓ) → Finset V} :
    IsCompleteKLPartition G k ℓ X ↔ IsKLPartition G k ℓ X ∧
      ∀ ⦃i j : Fin (k + ℓ)⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ X i → ∀ ⦃v : V⦄, v ∈ X j → G.Adj u v := by
  unfold IsCompleteKLPartition; exact Iff.rfl

/-- A graph `G` is a `(k, ℓ)`-graph if it admits a `(k, ℓ)`-partition. -/
def IsKLGraph (G : SimpleGraph V) (k ℓ : ℕ) : Prop := ∃ X, IsKLPartition G k ℓ X

/-- Definitional expansion of `IsKLGraph`. -/
theorem isKLGraph_def (G : SimpleGraph V) (k ℓ : ℕ) :
    IsKLGraph G k ℓ = ∃ X, IsKLPartition G k ℓ X := by
  unfold IsKLGraph; rfl

/-- Logical characterization of `IsKLGraph`. -/
@[simp, grind =]
theorem isKLGraph_iff {G : SimpleGraph V} {k ℓ : ℕ} :
    IsKLGraph G k ℓ ↔ ∃ X, IsKLPartition G k ℓ X := by
  unfold IsKLGraph; exact Iff.rfl

/-- A graph `G` is a complete `(k, ℓ)`-graph if it admits a complete `(k, ℓ)`-partition. -/
def IsCompleteKLGraph (G : SimpleGraph V) (k ℓ : ℕ) : Prop := ∃ X, IsCompleteKLPartition G k ℓ X

/-- Definitional expansion of `IsCompleteKLGraph`. -/
theorem isCompleteKLGraph_def (G : SimpleGraph V) (k ℓ : ℕ) :
    IsCompleteKLGraph G k ℓ = ∃ X, IsCompleteKLPartition G k ℓ X := by
  unfold IsCompleteKLGraph; rfl

/-- Logical characterization of `IsCompleteKLGraph`. -/
@[simp, grind =]
theorem isCompleteKLGraph_iff {G : SimpleGraph V} {k ℓ : ℕ} :
    IsCompleteKLGraph G k ℓ ↔ ∃ X, IsCompleteKLPartition G k ℓ X := by
  unfold IsCompleteKLGraph; exact Iff.rfl

/-- Permuting the parts of a `(0, ℓ)`-partition along `σ : Equiv.Perm (Fin (0 + ℓ))`. -/
theorem IsKLPartition.comp_perm_zero_left {G : SimpleGraph V} {ℓ : ℕ} {X : Fin (0 + ℓ) → Finset V}
    (h : IsKLPartition G 0 ℓ X) (σ : Equiv.Perm (Fin (0 + ℓ))) : IsKLPartition G 0 ℓ (X ∘ σ) := by
  refine ⟨fun i j hij ↦ h.1 (σ.injective.ne hij), ?_, fun i hi ↦ (Nat.not_lt_zero _ hi).elim,
    fun i _ ↦ h.2.2.2 (σ i) (Nat.zero_le _)⟩
  ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun _ ↦ trivial, fun _ ↦
    let ⟨i, hi, _⟩ := h.existsUnique_mem v; ⟨σ.symm i, by simpa using hi⟩⟩

/-- Permuting the parts of a complete `(0, ℓ)`-partition along `σ : Equiv.Perm (Fin (0 + ℓ))`. -/
theorem IsCompleteKLPartition.comp_perm_zero_left {G : SimpleGraph V} {ℓ : ℕ}
    {X : Fin (0 + ℓ) → Finset V} (h : IsCompleteKLPartition G 0 ℓ X)
    (σ : Equiv.Perm (Fin (0 + ℓ))) : IsCompleteKLPartition G 0 ℓ (X ∘ σ) :=
  ⟨h.1.comp_perm_zero_left σ, fun _ _ hij _ hu _ hv ↦ h.2 (σ.injective.ne hij) hu hv⟩

/-- Explicit finset split-graph partition `G = (K, S, E(G))`. -/
def IsSplitGraphPartition (G : SimpleGraph V) (K S : Finset V) : Prop :=
  Disjoint K S ∧ K ∪ S = Finset.univ ∧ G.IsClique (K : Set V) ∧ G.IsIndepSet (S : Set V)

/-- Definitional expansion of `IsSplitGraphPartition`. -/
theorem isSplitGraphPartition_def (G : SimpleGraph V) (K S : Finset V) :
    IsSplitGraphPartition G K S =
      (Disjoint K S ∧ K ∪ S = Finset.univ ∧ G.IsClique (K : Set V) ∧
        G.IsIndepSet (S : Set V)) := by
  unfold IsSplitGraphPartition; rfl

/-- Logical characterization of `IsSplitGraphPartition`. -/
@[simp, grind =]
theorem isSplitGraphPartition_iff {G : SimpleGraph V} {K S : Finset V} :
    IsSplitGraphPartition G K S ↔
      Disjoint K S ∧ K ∪ S = Finset.univ ∧ G.IsClique (K : Set V) ∧ G.IsIndepSet (S : Set V) := by
  unfold IsSplitGraphPartition; exact Iff.rfl

/-- Equivalence between `IsSplitGraphPartition` and `SimpleGraph.IsSplitPartition`. -/
theorem isSplitGraphPartition_iff_isSplitPartition {G : SimpleGraph V} {K S : Finset V} :
    IsSplitGraphPartition G K S ↔ G.IsSplitPartition (K : Set V) (S : Set V) := by
  rw [isSplitGraphPartition_iff, G.isSplitPartition_iff, Finset.disjoint_coe, ← Finset.coe_union,
    ← Finset.coe_univ, Finset.coe_inj]

/-- Equivalence between `IsSplitGraphPartition G K S` and `IsKLPartition G 1 1 ![K, S]`. -/
theorem isSplitGraphPartition_iff_isKLPartition {G : SimpleGraph V} {K S : Finset V} :
    IsSplitGraphPartition G K S ↔ IsKLPartition G 1 1 ![K, S] := by
  rw [isSplitGraphPartition_iff, isKLPartition_iff]
  refine ⟨fun ⟨hd, hu, hK, hS⟩ ↦ ⟨fun i j hij ↦ ?_, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
    fun ⟨hd, hu, hK, hS⟩ ↦ ⟨hd (by decide : (0 : Fin 2) ≠ 1), ?_, hK 0 (by decide),
      hS 1 (by decide)⟩⟩
  · fin_cases i <;> fin_cases j <;> simp_all [Disjoint.symm]
  · ext v; simpa [Fin.exists_fin_two] using Finset.ext_iff.mp hu v
  · fin_cases i <;> simp_all
  · fin_cases i <;> simp_all
  · ext v; simpa [Fin.exists_fin_two] using Finset.ext_iff.mp hu v

/-- In a split-graph partition `(K, S)`, `#K + #S = Fintype.card V`. -/
theorem IsSplitGraphPartition.card_add_card_eq {G : SimpleGraph V} {K S : Finset V}
    (h : IsSplitGraphPartition G K S) : #K + #S = Fintype.card V := by
  rw [← Finset.card_union_of_disjoint h.1, h.2.1, Finset.card_univ]

/-- Equivalence between `(1, 1)`-graphs and split graphs on a finite vertex type. -/
theorem isKLGraph_one_one_iff_isSplit (G : SimpleGraph V) : IsKLGraph G 1 1 ↔ G.IsSplit := by
  refine ⟨fun ⟨X, hX⟩ ↦ ?_, fun ⟨K, S, hKS⟩ ↦ ?_⟩
  · have hXS : IsSplitGraphPartition G (X 0) (X 1) := by
      rw [isSplitGraphPartition_iff_isKLPartition]; convert hX using 1; ext i; fin_cases i <;> rfl
    exact ⟨X 0, X 1, isSplitGraphPartition_iff_isSplitPartition.mp hXS⟩
  · classical
    refine ⟨![K.toFinset, S.toFinset], isSplitGraphPartition_iff_isKLPartition.mp ?_⟩
    rwa [isSplitGraphPartition_iff_isSplitPartition, Set.coe_toFinset, Set.coe_toFinset]

/-- Explicit complete split-graph partition `G = (K, S, E(G))`. -/
def IsCompleteSplitGraphPartition (G : SimpleGraph V) (K S : Finset V) : Prop :=
  IsSplitGraphPartition G K S ∧ ∀ ⦃u : V⦄, u ∈ K → ∀ ⦃v : V⦄, v ∈ S → G.Adj u v

/-- Definitional expansion of `IsCompleteSplitGraphPartition`. -/
theorem isCompleteSplitGraphPartition_def (G : SimpleGraph V) (K S : Finset V) :
    IsCompleteSplitGraphPartition G K S =
      (IsSplitGraphPartition G K S ∧ ∀ ⦃u : V⦄, u ∈ K → ∀ ⦃v : V⦄, v ∈ S → G.Adj u v) := by
  unfold IsCompleteSplitGraphPartition; rfl

/-- Logical characterization of `IsCompleteSplitGraphPartition`. -/
@[simp, grind =]
theorem isCompleteSplitGraphPartition_iff {G : SimpleGraph V} {K S : Finset V} :
    IsCompleteSplitGraphPartition G K S ↔
      IsSplitGraphPartition G K S ∧ ∀ ⦃u : V⦄, u ∈ K → ∀ ⦃v : V⦄, v ∈ S → G.Adj u v := Iff.rfl

/-- Equivalence between `IsCompleteSplitGraphPartition` and
`IsCompleteKLPartition G 1 1 ![K, S]`. -/
theorem isCompleteSplitGraphPartition_iff_isCompleteKLPartition {G : SimpleGraph V}
    {K S : Finset V} :
    IsCompleteSplitGraphPartition G K S ↔ IsCompleteKLPartition G 1 1 ![K, S] := by
  rw [isCompleteSplitGraphPartition_iff, isCompleteKLPartition_iff,
    isSplitGraphPartition_iff_isKLPartition]
  refine and_congr_right fun _ ↦ ⟨fun h i j hij u hu v hv ↦ ?_,
    fun h u hu v hv ↦ h (by decide : (0 : Fin 2) ≠ 1) hu hv⟩
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | exact h hu hv | exact (h hv hu).symm

/-- Explicit bipartite partition `G = (A, B, E(G))`. -/
def IsBipartitePartition (G : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ A ∪ B = Finset.univ ∧ G.IsIndepSet (A : Set V) ∧ G.IsIndepSet (B : Set V)

/-- Definitional expansion of `IsBipartitePartition`. -/
theorem isBipartitePartition_def (G : SimpleGraph V) (A B : Finset V) :
    IsBipartitePartition G A B =
      (Disjoint A B ∧ A ∪ B = Finset.univ ∧ G.IsIndepSet (A : Set V) ∧
        G.IsIndepSet (B : Set V)) := by
  unfold IsBipartitePartition; rfl

/-- Logical characterization of `IsBipartitePartition`. -/
@[simp, grind =]
theorem isBipartitePartition_iff {G : SimpleGraph V} {A B : Finset V} :
    IsBipartitePartition G A B ↔
      Disjoint A B ∧ A ∪ B = Finset.univ ∧ G.IsIndepSet (A : Set V) ∧ G.IsIndepSet (B : Set V) := by
  unfold IsBipartitePartition; exact Iff.rfl

/-- Equivalence between `IsBipartitePartition G A B` and `IsKLPartition G 0 2 ![A, B]`. -/
theorem isBipartitePartition_iff_isKLPartition {G : SimpleGraph V} {A B : Finset V} :
    IsBipartitePartition G A B ↔ IsKLPartition G 0 2 ![A, B] := by
  rw [isBipartitePartition_iff, isKLPartition_iff]
  refine ⟨fun ⟨hd, hu, hA, hB⟩ ↦ ⟨fun i j hij ↦ ?_, ?_, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
      fun i _ ↦ ?_⟩,
    fun ⟨hd, hu, _, hI⟩ ↦ ⟨hd (by decide : (0 : Fin 2) ≠ 1), ?_, hI 0 (Nat.zero_le _),
      hI 1 (Nat.zero_le _)⟩⟩
  · fin_cases i <;> fin_cases j <;> simp_all [Disjoint.symm]
  · ext v; simpa [Fin.exists_fin_two] using Finset.ext_iff.mp hu v
  · fin_cases i <;> simp_all
  · ext v; simpa [Fin.exists_fin_two] using Finset.ext_iff.mp hu v

/-- Any `IsBipartitePartition G A B` yields `G.IsBipartiteWith A B`. -/
theorem IsBipartitePartition.isBipartiteWith {G : SimpleGraph V} {A B : Finset V}
    (h : IsBipartitePartition G A B) : G.IsBipartiteWith (A : Set V) (B : Set V) where
  disjoint := Finset.disjoint_coe.mpr h.1
  mem_of_adj u v hadj := by
    rcases Finset.mem_union.mp (h.2.1.symm ▸ Finset.mem_univ u) with hu | hu <;>
    rcases Finset.mem_union.mp (h.2.1.symm ▸ Finset.mem_univ v) with hv | hv
    · exact (h.2.2.1 hu hv hadj.ne hadj).elim
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact (h.2.2.2 hu hv hadj.ne hadj).elim

/-- Equivalence between `(0, 2)`-graphs and bipartite graphs on a finite vertex type. -/
theorem isKLGraph_zero_two_iff_isBipartite (G : SimpleGraph V) :
    IsKLGraph G 0 2 ↔ G.IsBipartite := by
  refine ⟨fun ⟨_, hX⟩ ↦ hX.colorable_of_zero_left, fun ⟨c⟩ ↦ ?_⟩
  let A : Finset V := Finset.univ.filter fun v ↦ c v = 0
  let B : Finset V := Finset.univ.filter fun v ↦ c v = 1
  refine ⟨![A, B], isBipartitePartition_iff_isKLPartition.mp ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [Finset.disjoint_left]; intro v hvA hvB
    exact (by decide : (0 : Fin 2) ≠ 1)
      ((Finset.mem_filter.mp hvA).2.symm.trans (Finset.mem_filter.mp hvB).2)
  · ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
    exact Fin.exists_fin_two.mp ⟨c v, rfl⟩
  · exact fun _ hu _ hv _ hadj ↦
      c.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  · exact fun _ hu _ hv _ hadj ↦
      c.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)

/-- Explicit tripartite partition `G = (I₁, I₂, I₃, E(G))`. -/
def IsTripartitePartition (G : SimpleGraph V) (I₁ I₂ I₃ : Finset V) : Prop :=
  IsKLPartition G 0 3 ![I₁, I₂, I₃]

/-- Definitional expansion of `IsTripartitePartition`. -/
theorem isTripartitePartition_def (G : SimpleGraph V) (I₁ I₂ I₃ : Finset V) :
    IsTripartitePartition G I₁ I₂ I₃ = IsKLPartition G 0 3 ![I₁, I₂, I₃] := by
  unfold IsTripartitePartition; rfl

/-- Logical characterization of `IsTripartitePartition`. -/
@[simp, grind =]
theorem isTripartitePartition_iff {G : SimpleGraph V} {I₁ I₂ I₃ : Finset V} :
    IsTripartitePartition G I₁ I₂ I₃ ↔
      Disjoint I₁ I₂ ∧ Disjoint I₁ I₃ ∧ Disjoint I₂ I₃ ∧ I₁ ∪ I₂ ∪ I₃ = Finset.univ ∧
        G.IsIndepSet (I₁ : Set V) ∧ G.IsIndepSet (I₂ : Set V) ∧ G.IsIndepSet (I₃ : Set V) := by
  rw [isTripartitePartition_def, isKLPartition_iff]; constructor
  · rintro ⟨hd, hu, _, hI⟩
    refine ⟨hd (by decide : (0 : Fin 3) ≠ 1), hd (by decide : (0 : Fin 3) ≠ 2),
      hd (by decide : (1 : Fin 3) ≠ 2), ?_, hI 0 (Nat.zero_le _), hI 1 (Nat.zero_le _),
      hI 2 (Nat.zero_le _)⟩
    ext v; have hv := Finset.ext_iff.mp hu v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ] at hv
    simpa [Finset.mem_union, or_assoc] using hv
  · rintro ⟨hd12, hd13, hd23, hu, h1, h2, h3⟩
    refine ⟨fun i j hij ↦ ?_, ?_, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, fun i _ ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [Disjoint.symm]
    · ext v; have hv := Finset.ext_iff.mp hu v
      simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hv
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ]; tauto
    · fin_cases i <;> simp_all

/-- Every tripartite graph is `3`-colorable. -/
theorem IsTripartitePartition.colorable {G : SimpleGraph V} {I₁ I₂ I₃ : Finset V}
    (h : IsTripartitePartition G I₁ I₂ I₃) : G.Colorable 3 :=
  IsKLPartition.colorable_of_zero_left h

/-- Every tripartite graph is `4`-clique-free. -/
theorem IsTripartitePartition.cliqueFree_four {G : SimpleGraph V} {I₁ I₂ I₃ : Finset V}
    (h : IsTripartitePartition G I₁ I₂ I₃) : G.CliqueFree 4 :=
  h.colorable.cliqueFree (by decide : 3 < 4)

/-- In a tripartite partition `(I₁, I₂, I₃)`, `#I₁ + #I₂ + #I₃ = Fintype.card V`. -/
theorem IsTripartitePartition.card_sum_eq {G : SimpleGraph V} {I₁ I₂ I₃ : Finset V}
    (h : IsTripartitePartition G I₁ I₂ I₃) : #I₁ + #I₂ + #I₃ = Fintype.card V := by
  obtain ⟨hd12, hd13, hd23, hu, _⟩ := isTripartitePartition_iff.mp h
  rw [← Finset.card_union_of_disjoint hd12,
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩), hu,
    Finset.card_univ]

/-- Explicit complete tripartite partition `G = (I₁, I₂, I₃, E(G))`. -/
def IsCompleteTripartitePartition (G : SimpleGraph V) (I₁ I₂ I₃ : Finset V) : Prop :=
  IsCompleteKLPartition G 0 3 ![I₁, I₂, I₃]

/-- Definitional expansion of `IsCompleteTripartitePartition`. -/
theorem isCompleteTripartitePartition_def (G : SimpleGraph V) (I₁ I₂ I₃ : Finset V) :
    IsCompleteTripartitePartition G I₁ I₂ I₃ = IsCompleteKLPartition G 0 3 ![I₁, I₂, I₃] := by
  unfold IsCompleteTripartitePartition; rfl

/-- Logical characterization of `IsCompleteTripartitePartition`. -/
@[simp, grind =]
theorem isCompleteTripartitePartition_iff {G : SimpleGraph V} {I₁ I₂ I₃ : Finset V} :
    IsCompleteTripartitePartition G I₁ I₂ I₃ ↔ IsTripartitePartition G I₁ I₂ I₃ ∧
      (∀ u ∈ I₁, ∀ v ∈ I₂, G.Adj u v) ∧ (∀ u ∈ I₁, ∀ v ∈ I₃, G.Adj u v) ∧
      (∀ u ∈ I₂, ∀ v ∈ I₃, G.Adj u v) := by
  rw [isCompleteTripartitePartition_def, isCompleteKLPartition_iff, ← isTripartitePartition_def]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun u hu v hv ↦ h (by decide : (0 : Fin 3) ≠ 1) hu hv,
    fun u hu v hv ↦ h (by decide : (0 : Fin 3) ≠ 2) hu hv,
    fun u hu v hv ↦ h (by decide : (1 : Fin 3) ≠ 2) hu hv⟩,
    fun ⟨h12, h13, h23⟩ i j hij u hu v hv ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact h12 u hu v hv | exact (h12 v hv u hu).symm
    | exact h13 u hu v hv | exact (h13 v hv u hu).symm
    | exact h23 u hu v hv | exact (h23 v hv u hu).symm

/-- Any tripartite partition can be reordered so that `#J₃ ≤ #J₂ ≤ #J₁`. -/
theorem IsTripartitePartition.exists_sorted {G : SimpleGraph V} {I₁ I₂ I₃ : Finset V}
    (h : IsTripartitePartition G I₁ I₂ I₃) :
    ∃ J₁ J₂ J₃ : Finset V, IsTripartitePartition G J₁ J₂ J₃ ∧ #J₃ ≤ #J₂ ∧ #J₂ ≤ #J₁ := by
  let X : Fin 3 → Finset V := ![I₁, I₂, I₃]
  let σ : Equiv.Perm (Fin 3) := Tuple.sort (fun i : Fin 3 ↦ #(X i))
  have hmono := Tuple.monotone_sort (fun i : Fin 3 ↦ #(X i))
  refine ⟨X (σ 2), X (σ 1), X (σ 0), ?_, hmono (by decide : (0 : Fin 3) ≤ 1),
    hmono (by decide : (1 : Fin 3) ≤ 2)⟩
  rw [isTripartitePartition_def]
  convert IsKLPartition.comp_perm_zero_left (IsKLPartition.comp_perm_zero_left h σ)
    (Equiv.swap 0 2) using 1
  ext i; fin_cases i <;> rfl

/-- Any complete tripartite partition can be reordered so that `#J₃ ≤ #J₂ ≤ #J₁`. -/
theorem IsCompleteTripartitePartition.exists_sorted {G : SimpleGraph V} {I₁ I₂ I₃ : Finset V}
    (h : IsCompleteTripartitePartition G I₁ I₂ I₃) :
    ∃ J₁ J₂ J₃ : Finset V, IsCompleteTripartitePartition G J₁ J₂ J₃ ∧ #J₃ ≤ #J₂ ∧ #J₂ ≤ #J₁ := by
  let X : Fin 3 → Finset V := ![I₁, I₂, I₃]
  let σ : Equiv.Perm (Fin 3) := Tuple.sort (fun i : Fin 3 ↦ #(X i))
  have hmono := Tuple.monotone_sort (fun i : Fin 3 ↦ #(X i))
  refine ⟨X (σ 2), X (σ 1), X (σ 0), ?_, hmono (by decide : (0 : Fin 3) ≤ 1),
    hmono (by decide : (1 : Fin 3) ≤ 2)⟩
  rw [isCompleteTripartitePartition_def]
  convert IsCompleteKLPartition.comp_perm_zero_left
    (IsCompleteKLPartition.comp_perm_zero_left h σ) (Equiv.swap 0 2) using 1
  ext i; fin_cases i <;> rfl

/-- Explicit `4`-partite partition `G = (A, B, C, D, E(G))`. -/
def IsFourPartitePartition (G : SimpleGraph V) (A B C D : Finset V) : Prop :=
  IsKLPartition G 0 4 ![A, B, C, D]

/-- Definitional expansion of `IsFourPartitePartition`. -/
theorem isFourPartitePartition_def (G : SimpleGraph V) (A B C D : Finset V) :
    IsFourPartitePartition G A B C D = IsKLPartition G 0 4 ![A, B, C, D] := by
  unfold IsFourPartitePartition; rfl

/-- Logical characterization of `IsFourPartitePartition`. -/
@[simp, grind =]
theorem isFourPartitePartition_iff {G : SimpleGraph V} {A B C D : Finset V} :
    IsFourPartitePartition G A B C D ↔ Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
      Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧ A ∪ B ∪ C ∪ D = Finset.univ ∧
      G.IsIndepSet (A : Set V) ∧ G.IsIndepSet (B : Set V) ∧
      G.IsIndepSet (C : Set V) ∧ G.IsIndepSet (D : Set V) := by
  rw [isFourPartitePartition_def, isKLPartition_iff]; constructor
  · rintro ⟨hd, hu, _, hI⟩
    refine ⟨hd (by decide : (0 : Fin 4) ≠ 1), hd (by decide : (0 : Fin 4) ≠ 2),
      hd (by decide : (0 : Fin 4) ≠ 3), hd (by decide : (1 : Fin 4) ≠ 2),
      hd (by decide : (1 : Fin 4) ≠ 3), hd (by decide : (2 : Fin 4) ≠ 3), ?_,
      hI 0 (Nat.zero_le _), hI 1 (Nat.zero_le _), hI 2 (Nat.zero_le _), hI 3 (Nat.zero_le _)⟩
    ext v; have hv := Finset.ext_iff.mp hu v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ] at hv
    simpa [Finset.mem_union, or_assoc] using hv
  · rintro ⟨hdAB, hdAC, hdAD, hdBC, hdBD, hdCD, hu, hA, hB, hC, hD⟩
    refine ⟨fun i j hij ↦ ?_, ?_, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, fun i _ ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [Disjoint.symm]
    · ext v; have hv := Finset.ext_iff.mp hu v
      simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hv
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ]; tauto
    · fin_cases i <;> simp_all

/-- Every `4`-partite graph is `4`-colorable. -/
theorem IsFourPartitePartition.colorable {G : SimpleGraph V} {A B C D : Finset V}
    (h : IsFourPartitePartition G A B C D) : G.Colorable 4 :=
  IsKLPartition.colorable_of_zero_left h

/-- Every `4`-partite graph is `5`-clique-free. -/
theorem IsFourPartitePartition.cliqueFree_five {G : SimpleGraph V} {A B C D : Finset V}
    (h : IsFourPartitePartition G A B C D) : G.CliqueFree 5 :=
  h.colorable.cliqueFree (by decide : 4 < 5)

/-- In a `4`-partite partition `(A, B, C, D)`, `#A + #B + #C + #D = Fintype.card V`. -/
theorem IsFourPartitePartition.card_sum_eq {G : SimpleGraph V} {A B C D : Finset V}
    (h : IsFourPartitePartition G A B C D) : #A + #B + #C + #D = Fintype.card V := by
  obtain ⟨hdAB, hdAC, hdAD, hdBC, hdBD, hdCD, hu, _⟩ := isFourPartitePartition_iff.mp h
  rw [← Finset.card_union_of_disjoint hdAB,
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdAC, hdBC⟩),
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hdAD, hdBD⟩, hdCD⟩), hu, Finset.card_univ]

/-- Explicit complete `4`-partite partition `G = (A, B, C, D, E(G))`. -/
def IsCompleteFourPartitePartition (G : SimpleGraph V) (A B C D : Finset V) : Prop :=
  IsCompleteKLPartition G 0 4 ![A, B, C, D]

/-- Definitional expansion of `IsCompleteFourPartitePartition`. -/
theorem isCompleteFourPartitePartition_def (G : SimpleGraph V) (A B C D : Finset V) :
    IsCompleteFourPartitePartition G A B C D = IsCompleteKLPartition G 0 4 ![A, B, C, D] := by
  unfold IsCompleteFourPartitePartition; rfl

/-- Logical characterization of `IsCompleteFourPartitePartition`. -/
@[simp, grind =]
theorem isCompleteFourPartitePartition_iff {G : SimpleGraph V} {A B C D : Finset V} :
    IsCompleteFourPartitePartition G A B C D ↔ IsFourPartitePartition G A B C D ∧
      (∀ u ∈ A, ∀ v ∈ B, G.Adj u v) ∧ (∀ u ∈ A, ∀ v ∈ C, G.Adj u v) ∧
      (∀ u ∈ A, ∀ v ∈ D, G.Adj u v) ∧ (∀ u ∈ B, ∀ v ∈ C, G.Adj u v) ∧
      (∀ u ∈ B, ∀ v ∈ D, G.Adj u v) ∧ (∀ u ∈ C, ∀ v ∈ D, G.Adj u v) := by
  rw [isCompleteFourPartitePartition_def, isCompleteKLPartition_iff, ← isFourPartitePartition_def]
  refine and_congr_right fun _ ↦ ⟨fun h ↦
    ⟨fun u hu v hv ↦ h (by decide : (0 : Fin 4) ≠ 1) hu hv,
     fun u hu v hv ↦ h (by decide : (0 : Fin 4) ≠ 2) hu hv,
     fun u hu v hv ↦ h (by decide : (0 : Fin 4) ≠ 3) hu hv,
     fun u hu v hv ↦ h (by decide : (1 : Fin 4) ≠ 2) hu hv,
     fun u hu v hv ↦ h (by decide : (1 : Fin 4) ≠ 3) hu hv,
     fun u hu v hv ↦ h (by decide : (2 : Fin 4) ≠ 3) hu hv⟩,
    fun ⟨hAB, hAC, hAD, hBC, hBD, hCD⟩ i j hij u hu v hv ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact hAB u hu v hv | exact (hAB v hv u hu).symm
    | exact hAC u hu v hv | exact (hAC v hv u hu).symm
    | exact hAD u hu v hv | exact (hAD v hv u hu).symm
    | exact hBC u hu v hv | exact (hBC v hv u hu).symm
    | exact hBD u hu v hv | exact (hBD v hv u hu).symm
    | exact hCD u hu v hv | exact (hCD v hv u hu).symm

/-- Permuting `(A, B) ↦ (B, A)` preserves `IsCompleteFourPartitePartition`. -/
theorem IsCompleteFourPartitePartition.swap₁₂ {G : SimpleGraph V} {A B C D : Finset V}
    (h : IsCompleteFourPartitePartition G A B C D) :
    IsCompleteFourPartitePartition G B A C D := by
  rw [isCompleteFourPartitePartition_def] at h ⊢
  convert IsCompleteKLPartition.comp_perm_zero_left h (Equiv.swap 0 1) using 1
  ext i; fin_cases i <;> rfl

/-- Permuting `(B, C) ↦ (C, B)` preserves `IsCompleteFourPartitePartition`. -/
theorem IsCompleteFourPartitePartition.swap₂₃ {G : SimpleGraph V} {A B C D : Finset V}
    (h : IsCompleteFourPartitePartition G A B C D) :
    IsCompleteFourPartitePartition G A C B D := by
  rw [isCompleteFourPartitePartition_def] at h ⊢
  convert IsCompleteKLPartition.comp_perm_zero_left h (Equiv.swap 1 2) using 1
  ext i; fin_cases i <;> rfl

/-- Permuting `(C, D) ↦ (D, C)` preserves `IsCompleteFourPartitePartition`. -/
theorem IsCompleteFourPartitePartition.swap₃₄ {G : SimpleGraph V} {A B C D : Finset V}
    (h : IsCompleteFourPartitePartition G A B C D) :
    IsCompleteFourPartitePartition G A B D C := by
  rw [isCompleteFourPartitePartition_def] at h ⊢
  convert IsCompleteKLPartition.comp_perm_zero_left h (Equiv.swap 2 3) using 1
  ext i; fin_cases i <;> rfl

/-- Any `4`-partite partition can be reordered so that `#D' ≤ #C' ≤ #B' ≤ #A'`. -/
theorem IsFourPartitePartition.exists_sorted {G : SimpleGraph V} {A B C D : Finset V}
    (h : IsFourPartitePartition G A B C D) :
    ∃ A' B' C' D' : Finset V,
      IsFourPartitePartition G A' B' C' D' ∧ #D' ≤ #C' ∧ #C' ≤ #B' ∧ #B' ≤ #A' := by
  let X : Fin 4 → Finset V := ![A, B, C, D]
  let σ : Equiv.Perm (Fin 4) := Tuple.sort (fun i : Fin 4 ↦ #(X i))
  have hmono := Tuple.monotone_sort (fun i : Fin 4 ↦ #(X i))
  refine ⟨X (σ 3), X (σ 2), X (σ 1), X (σ 0), ?_, hmono (by decide : (0 : Fin 4) ≤ 1),
    hmono (by decide : (1 : Fin 4) ≤ 2), hmono (by decide : (2 : Fin 4) ≤ 3)⟩
  rw [isFourPartitePartition_def]
  convert IsKLPartition.comp_perm_zero_left (IsKLPartition.comp_perm_zero_left h σ)
    (Equiv.swap 0 3 * Equiv.swap 1 2) using 1
  ext i; fin_cases i <;> rfl

/-- Any complete `4`-partite partition can be reordered so that `#D' ≤ #C' ≤ #B' ≤ #A'`. -/
theorem IsCompleteFourPartitePartition.exists_sorted {G : SimpleGraph V} {A B C D : Finset V}
    (h : IsCompleteFourPartitePartition G A B C D) :
    ∃ A' B' C' D' : Finset V,
      IsCompleteFourPartitePartition G A' B' C' D' ∧ #D' ≤ #C' ∧ #C' ≤ #B' ∧ #B' ≤ #A' := by
  let X : Fin 4 → Finset V := ![A, B, C, D]
  let σ : Equiv.Perm (Fin 4) := Tuple.sort (fun i : Fin 4 ↦ #(X i))
  have hmono := Tuple.monotone_sort (fun i : Fin 4 ↦ #(X i))
  refine ⟨X (σ 3), X (σ 2), X (σ 1), X (σ 0), ?_, hmono (by decide : (0 : Fin 4) ≤ 1),
    hmono (by decide : (1 : Fin 4) ≤ 2), hmono (by decide : (2 : Fin 4) ≤ 3)⟩
  rw [isCompleteFourPartitePartition_def]
  convert IsCompleteKLPartition.comp_perm_zero_left
    (IsCompleteKLPartition.comp_perm_zero_left h σ) (Equiv.swap 0 3 * Equiv.swap 1 2) using 1
  ext i; fin_cases i <;> rfl

/-- Neighborhood-nesting threshold split graph predicate matching the paper's definition. -/
def IsPaperThresholdSplit (G : SimpleGraph V) [DecidableRel G.Adj] (K S : Finset V) : Prop :=
  IsSplitGraphPartition G K S ∧ ∃ (x : Fin #K ≃ K) (y : Fin #S ≃ S),
    (∀ (i : ℕ) (hi : i + 1 < #K),
      insert (x ⟨i + 1, hi⟩).1 (G.neighborFinset (x ⟨i + 1, hi⟩).1) ⊆
        insert (x ⟨i, Nat.lt_of_succ_lt hi⟩).1
          (G.neighborFinset (x ⟨i, Nat.lt_of_succ_lt hi⟩).1)) ∧
    (∀ (i : ℕ) (hi : i + 1 < #S),
      G.neighborFinset (y ⟨i, Nat.lt_of_succ_lt hi⟩).1 ⊆ G.neighborFinset (y ⟨i + 1, hi⟩).1)

/-- Definitional expansion of `IsPaperThresholdSplit`. -/
theorem isPaperThresholdSplit_def (G : SimpleGraph V) [DecidableRel G.Adj] (K S : Finset V) :
    IsPaperThresholdSplit G K S = (IsSplitGraphPartition G K S ∧
      ∃ (x : Fin #K ≃ K) (y : Fin #S ≃ S),
        (∀ (i : ℕ) (hi : i + 1 < #K),
          insert (x ⟨i + 1, hi⟩).1 (G.neighborFinset (x ⟨i + 1, hi⟩).1) ⊆
            insert (x ⟨i, Nat.lt_of_succ_lt hi⟩).1
              (G.neighborFinset (x ⟨i, Nat.lt_of_succ_lt hi⟩).1)) ∧
        (∀ (i : ℕ) (hi : i + 1 < #S),
          G.neighborFinset (y ⟨i, Nat.lt_of_succ_lt hi⟩).1 ⊆
            G.neighborFinset (y ⟨i + 1, hi⟩).1)) := by
  unfold IsPaperThresholdSplit; rfl

/-- Logical characterization of `IsPaperThresholdSplit`. -/
@[simp, grind =]
theorem isPaperThresholdSplit_iff {G : SimpleGraph V} [DecidableRel G.Adj] {K S : Finset V} :
    IsPaperThresholdSplit G K S ↔ IsSplitGraphPartition G K S ∧
      ∃ (x : Fin #K ≃ K) (y : Fin #S ≃ S),
        (∀ (i : ℕ) (hi : i + 1 < #K),
          insert (x ⟨i + 1, hi⟩).1 (G.neighborFinset (x ⟨i + 1, hi⟩).1) ⊆
            insert (x ⟨i, Nat.lt_of_succ_lt hi⟩).1
              (G.neighborFinset (x ⟨i, Nat.lt_of_succ_lt hi⟩).1)) ∧
        (∀ (i : ℕ) (hi : i + 1 < #S),
          G.neighborFinset (y ⟨i, Nat.lt_of_succ_lt hi⟩).1 ⊆
            G.neighborFinset (y ⟨i + 1, hi⟩).1) := by
  unfold IsPaperThresholdSplit; exact Iff.rfl

omit [DecidableEq V] in
private lemma neighborFinset_subset_of_chain {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {y : Fin #S ≃ S}
    (hy : ∀ (i : ℕ) (hi : i + 1 < #S),
      G.neighborFinset (y ⟨i, Nat.lt_of_succ_lt hi⟩).1 ⊆ G.neighborFinset (y ⟨i + 1, hi⟩).1)
    {a b : ℕ} (hab : a ≤ b) (hb : b < #S) :
    G.neighborFinset (y ⟨a, lt_of_le_of_lt hab hb⟩).1 ⊆ G.neighborFinset (y ⟨b, hb⟩).1 := by
  induction hab with
  | refl => exact Subset.rfl
  | step _ ih => exact (ih (Nat.lt_of_succ_lt hb)).trans (hy _ hb)

/-- Every neighborhood-nested threshold split graph `IsPaperThresholdSplit G K S` is a canonical
`SimpleGraph.IsThresholdGraph`. -/
theorem IsPaperThresholdSplit.isThresholdGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {K S : Finset V} (h : IsPaperThresholdSplit G K S) : G.IsThresholdGraph := by
  obtain ⟨hsplit, x, y, -, hy⟩ := h
  have hGsplit : G.IsSplit := (isKLGraph_one_one_iff_isSplit G).mp
    ⟨![K, S], isSplitGraphPartition_iff_isKLPartition.mp hsplit⟩
  rw [SimpleGraph.isThresholdGraph_iff_forbidden]
  refine ⟨⟨fun f ↦ ?_⟩, hGsplit.isEmpty_cycleGraph_four_embedding,
    hGsplit.isEmpty_twoK2Graph_embedding⟩
  have hadj01 : G.Adj (f 0) (f 1) :=
    f.map_adj_iff.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
  have hadj12 : G.Adj (f 1) (f 2) :=
    f.map_adj_iff.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
  have hadj23 : G.Adj (f 2) (f 3) :=
    f.map_adj_iff.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
  have hnadj02 : ¬ G.Adj (f 0) (f 2) := fun h02 ↦ by
    have hp := f.map_adj_iff.mp h02
    simp only [SimpleGraph.pathGraph_adj] at hp
    revert hp; decide
  have hnadj13 : ¬ G.Adj (f 1) (f 3) := fun h13 ↦ by
    have hp := f.map_adj_iff.mp h13
    simp only [SimpleGraph.pathGraph_adj] at hp
    revert hp; decide
  have hmem_union : ∀ v : V, v ∈ K ∨ v ∈ S :=
    fun v ↦ Finset.mem_union.mp (hsplit.2.1.symm ▸ Finset.mem_univ v)
  have hv1K : f 1 ∈ K := by
    refine (hmem_union (f 1)).resolve_right fun hv1S ↦ ?_
    have hv0K : f 0 ∈ K := (hmem_union (f 0)).resolve_right fun hv0S ↦
      hsplit.2.2.2 hv0S hv1S hadj01.ne hadj01
    have hv2K : f 2 ∈ K := (hmem_union (f 2)).resolve_right fun hv2S ↦
      hsplit.2.2.2 hv1S hv2S hadj12.ne hadj12
    exact hnadj02 (hsplit.2.2.1 hv0K hv2K (f.injective.ne (by decide)))
  have hv2K : f 2 ∈ K := by
    refine (hmem_union (f 2)).resolve_right fun hv2S ↦ ?_
    have hv1K' : f 1 ∈ K := (hmem_union (f 1)).resolve_right fun hv1S ↦
      hsplit.2.2.2 hv1S hv2S hadj12.ne hadj12
    have hv3K : f 3 ∈ K := (hmem_union (f 3)).resolve_right fun hv3S ↦
      hsplit.2.2.2 hv2S hv3S hadj23.ne hadj23
    exact hnadj13 (hsplit.2.2.1 hv1K' hv3K (f.injective.ne (by decide)))
  have hv0S : f 0 ∈ S := (hmem_union (f 0)).resolve_left fun hv0K ↦
    hnadj02 (hsplit.2.2.1 hv0K hv2K (f.injective.ne (by decide)))
  have hv3S : f 3 ∈ S := (hmem_union (f 3)).resolve_left fun hv3K ↦
    hnadj13 (hsplit.2.2.1 hv1K hv3K (f.injective.ne (by decide)))
  let i₀ : Fin #S := y.symm ⟨f 0, hv0S⟩
  let i₃ : Fin #S := y.symm ⟨f 3, hv3S⟩
  rcases le_total i₀.1 i₃.1 with hle | hle
  · have hsub := neighborFinset_subset_of_chain hy hle i₃.2
    have hmem1 : f 1 ∈ G.neighborFinset (y i₀).1 := by
      simpa [i₀] using (G.mem_neighborFinset (f 0) (f 1)).mpr hadj01
    have hmem3 : f 1 ∈ G.neighborFinset (f 3) := by
      simpa [i₃] using hsub hmem1
    exact hnadj13 ((G.mem_neighborFinset (f 3) (f 1)).mp hmem3).symm
  · have hsub := neighborFinset_subset_of_chain hy hle i₀.2
    have hmem2 : f 2 ∈ G.neighborFinset (y i₃).1 := by
      simpa [i₃] using (G.mem_neighborFinset (f 3) (f 2)).mpr hadj23.symm
    have hmem0 : f 2 ∈ G.neighborFinset (f 0) := by
      simpa [i₀] using hsub hmem2
    exact hnadj02 ((G.mem_neighborFinset (f 0) (f 2)).mp hmem0)

/-- The paper's neighborhood-nesting threshold split definition `IsPaperThresholdSplit G K S`
holds if and only if `(K, S)` is a split partition of `G` and `G` is a canonical
`SimpleGraph.IsThresholdGraph`. -/
theorem isPaperThresholdSplit_iff_isSplitGraphPartition_and_isThresholdGraph
    {G : SimpleGraph V} [DecidableRel G.Adj] {K S : Finset V} :
    IsPaperThresholdSplit G K S ↔ IsSplitGraphPartition G K S ∧ G.IsThresholdGraph := by
  refine ⟨fun h ↦ ⟨h.1, h.isThresholdGraph⟩, fun ⟨hsplit, hthresh⟩ ↦ ?_⟩
  obtain ⟨w, t, rfl⟩ := hthresh
  let eK : Fin #K ≃ K := (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm
  let eS : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let σK : Equiv.Perm (Fin #K) := Tuple.sortDesc (fun i : Fin #K ↦ w (eK i).1)
  let σS : Equiv.Perm (Fin #S) := Tuple.sort (fun i : Fin #S ↦ w (eS i).1)
  let x : Fin #K ≃ K := σK.trans eK
  let y : Fin #S ≃ S := σS.trans eS
  have hx_anti : Antitone (fun i : Fin #K ↦ w (x i).1) :=
    Tuple.antitone_sortDesc (fun i : Fin #K ↦ w (eK i).1)
  have hy_mono : Monotone (fun i : Fin #S ↦ w (y i).1) :=
    Tuple.monotone_sort (fun i : Fin #S ↦ w (eS i).1)
  refine ⟨hsplit, x, y, fun i hi z hz ↦ ?_, fun i hi z hz ↦ ?_⟩
  · have hle : w (x ⟨i + 1, hi⟩).1 ≤ w (x ⟨i, Nat.lt_of_succ_lt hi⟩).1 :=
      hx_anti (Fin.le_iff_val_le_val.mpr (Nat.le_succ i))
    rcases Finset.mem_insert.mp hz with rfl | hzN
    · apply Finset.mem_insert_of_mem
      rw [SimpleGraph.mem_neighborFinset]
      have hne : x ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ x ⟨i + 1, hi⟩ :=
        x.injective.ne (fun h ↦ by simp [Fin.ext_iff] at h)
      exact hsplit.2.2.1 (x ⟨i, Nat.lt_of_succ_lt hi⟩).2 (x ⟨i + 1, hi⟩).2
        (fun h ↦ hne (Subtype.ext h))
    · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.weightedThresholdGraph_adj] at hzN
      by_cases hzv : z = (x ⟨i, Nat.lt_of_succ_lt hi⟩).1
      · exact hzv ▸ Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.weightedThresholdGraph_adj]
        exact ⟨Ne.symm hzv, lt_of_lt_of_le hzN.2 (add_le_add_left hle (w z))⟩
  · have hle : w (y ⟨i, Nat.lt_of_succ_lt hi⟩).1 ≤ w (y ⟨i + 1, hi⟩).1 :=
      hy_mono (Fin.le_iff_val_le_val.mpr (Nat.le_succ i))
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.weightedThresholdGraph_adj] at hz ⊢
    have hz_not_S : z ∉ S := fun hzS ↦
      hsplit.2.2.2 (y ⟨i, Nat.lt_of_succ_lt hi⟩).2 hzS hz.1
        (SimpleGraph.weightedThresholdGraph_adj.mpr hz)
    have hne : (y ⟨i + 1, hi⟩).1 ≠ z := fun heq ↦ hz_not_S (heq ▸ (y ⟨i + 1, hi⟩).2)
    exact ⟨hne, lt_of_lt_of_le hz.2 (add_le_add_left hle (w z))⟩

end Partitions

end Papers.arxiv_2405_11409
