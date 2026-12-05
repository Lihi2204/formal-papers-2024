module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Paluch, Mateusz Wasylkiewicz,
   "Clique-free t-matchings in degree-bounded graphs", arXiv:2405.00429 (v1),
   https://arxiv.org/abs/2405.00429v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00429.DenseSubgraph

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary Multigraph and Gadget Decomposition for Dense $K^p_2$ Subgraphs ($q = 2$)

This module constructs the auxiliary multigraph $G'$ (`denseAuxGraph`) with parallel edges,
capacity intervals $[l, b]$, and edge weights $w'$ for the bounded $K^p_2$-free
$(2p-2)$-matching problem ($p \ge 3$) from Paluch and Wasylkiewicz (`arXiv:2405.00429v1`), proves
exact and linear vertex/edge cardinality bounds on $G'$, and establishes the edge-partition and
original-edge replacement lemmas consumed by `Papers.arxiv_2405_00429.DenseGadgetOpt`.

## Main declarations

- `Papers.arxiv_2405_00429.denseSets`, `Papers.arxiv_2405_00429.probKptFinset`,
  `Papers.arxiv_2405_00429.densePotential`, `Papers.arxiv_2405_00429.denseCenter`,
  `Papers.arxiv_2405_00429.activeDenseSets`, `Papers.arxiv_2405_00429.activeDenseCenter`,
  `Papers.arxiv_2405_00429.denseNonCoreClasses`.
- `Papers.arxiv_2405_00429.DenseVert`, `Papers.arxiv_2405_00429.DenseEdge`,
  `Papers.arxiv_2405_00429.denseAuxGraph`, `Papers.arxiv_2405_00429.denseLower`,
  `Papers.arxiv_2405_00429.denseUpper`, `Papers.arxiv_2405_00429.denseWeight`.
- `Papers.arxiv_2405_00429.denseAuxGraph_card_verts`,
  `Papers.arxiv_2405_00429.denseAuxGraph_card_edges`,
  `Papers.arxiv_2405_00429.denseAuxGraph_card_verts_le`,
  `Papers.arxiv_2405_00429.denseAuxGraph_card_verts_le_three_mul`,
  `Papers.arxiv_2405_00429.denseAuxGraph_card_edges_le`,
  `Papers.arxiv_2405_00429.denseAuxGraph_card_edges_le_two_mul`.
- `Papers.arxiv_2405_00429.inducedEdges`, `Papers.arxiv_2405_00429.liftOrigEdges`,
  `Papers.arxiv_2405_00429.origEdgesOf`, `Papers.arxiv_2405_00429.probGadgetAll`,
  `Papers.arxiv_2405_00429.denseGadgetAll`, `Papers.arxiv_2405_00429.combDenseEdges`,
  `Papers.arxiv_2405_00429.replaceDenseOrig_intervalMatching`.

## Source correspondence

`partite.tex` (Subsection 5.2, dense subgraph gadget construction)
and `running.tex` (Section 6, linear size bounds on $G'$) (`arXiv:2405.00429v1`).
All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00429

open SimpleGraph PaperLib.SimpleGraph Graph Finset

/-! ### 1. Dense Sets, Potentials, Centers, and Non-Core Color Classes -/

section DenseSetsAndPotentials

variable {V : Type*}

/-- The finset of all dense `2 * p`-vertex subsets of `G`. -/
noncomputable def denseSets (G : SimpleGraph V) [Fintype V] (p : ℕ) :
    Finset (Finset V) :=
  @Finset.filter _ (IsDenseSet G p) (Classical.decPred _) Finset.univ

/-- Membership characterization for `denseSets`. -/
@[simp] theorem mem_denseSets_iff {G : SimpleGraph V} [Fintype V] {p : ℕ}
    {A : Finset V} : A ∈ denseSets G p ↔ IsDenseSet G p A := by unfold denseSets; simp

/-- The finset of all problematic `K^p_2` subgraphs of `G` with respect to `w`. -/
noncomputable def probKptFinset (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (p : ℕ) (w : Sym2 V → ℝ) : Finset (G.EquipartiteSubgraph p 2) :=
  @Finset.filter _ (IsProblematicPartite (p := p) (q := 2) G w) (Classical.decPred _) Finset.univ

/-- Membership characterization for `probKptFinset`. -/
@[simp] theorem mem_probKptFinset_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    {p : ℕ} {w : Sym2 V → ℝ} {H : G.EquipartiteSubgraph p 2} :
    H ∈ probKptFinset G p w ↔ IsProblematicPartite G w H := by unfold probKptFinset; simp

/-- Distinct problematic `K^p_2` subgraphs in `probKptFinset G p w` are vertex-disjoint. -/
theorem probKptFinset_pairwiseDisjoint {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    {p : ℕ} {w : Sym2 V → ℝ} :
    (probKptFinset G p w : Set (G.EquipartiteSubgraph p 2)).PairwiseDisjoint
      EquipartiteSubgraph.verts := fun _ h₁ _ h₂ hne ↦
  partite_disjoint_problematic hne (mem_probKptFinset_iff.mp h₁) (mem_probKptFinset_iff.mp h₂)

/-- Canonical vertex potential `r_A` on a dense set `A` extracted from a spanning `K^p_2`
subgraph of `A` (and `0` if `A` is not dense). -/
noncomputable def densePotential (G : SimpleGraph V) (p : ℕ) (w : Sym2 V → ℝ)
    (A : Finset V) : V → ℝ :=
  @dite _ (IsDenseSet G p A) (Classical.dec _)
    (fun hA ↦ hA.2.choose.extractPotential w) (fun _ ↦ fun _ ↦ 0)

/-- Definitional unfolding of `densePotential` on a dense set `A`. -/
theorem densePotential_of_isDenseSet {G : SimpleGraph V} {p : ℕ} {w : Sym2 V → ℝ}
    {A : Finset V} (hA : IsDenseSet G p A) :
    densePotential G p w A = hA.2.choose.extractPotential w := by
  unfold densePotential; exact dite_eq_left_of_eq_true (eq_true hA)

/-- Any potential `r` of a `K^p_2` spanning a dense set `A` agrees on `A` with
`densePotential`. -/
theorem eq_densePotential_of_isPotential {G : SimpleGraph V} {p : ℕ} (hp : 3 ≤ p)
    {w : Sym2 V → ℝ} (hw : IsPartiteVertexInduced G p 2 w) {A : Finset V}
    (hA : IsDenseSet G p A) {H : G.EquipartiteSubgraph p 2} (hH : H.verts = A)
    {r : V → ℝ} (hr : H.IsPotential w r) {v : V} (hv : v ∈ A) :
    r v = densePotential G p w A v := by
  rw [densePotential_of_isDenseSet hA]
  exact partite_dense_potential_eq hp (hH.trans hA.2.choose_spec.choose_spec.2.1.symm) hr
    (hA.2.choose.isPotential_extractPotential ((isPartiteVertexInduced_def G p 2 w ▸ hw) _))
    (hH.symm ▸ hv)

/-- `densePotential G p w A` is a potential on `G[A]` whenever `A` is dense and `w` is
vertex-induced on all `K^p_2` subgraphs of `G`. -/
theorem densePotential_isPotentialOn {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {p : ℕ} (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2))
    {w : Sym2 V → ℝ} (hw : IsPartiteVertexInduced G p 2 w) {A : Finset V}
    (hA : IsDenseSet G p A) : G.IsPotentialOn w A (densePotential G p w A) := by
  rw [densePotential_of_isDenseSet hA]
  exact partite_dense_potential hp hb hA hw hA.2.choose_spec.choose_spec.2.1
    (hA.2.choose.isPotential_extractPotential ((isPartiteVertexInduced_def G p 2 w ▸ hw) _))

/-- Center `c_A` of a vertex set `A` with nonempty core: a vertex of `denseCore G p A` minimizing
`densePotential G p w A`. -/
noncomputable def denseCenter (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : ℕ) (w : Sym2 V → ℝ) (A : Finset V)
    (hne : (denseCore G p A).Nonempty) : V :=
  ((denseCore G p A).exists_min_image (densePotential G p w A) hne).choose

/-- Active dense sets: dense sets `A` with nonempty core whose center has nonnegative potential.
-/
noncomputable def activeDenseSets (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : ℕ) (w : Sym2 V → ℝ) : Finset (Finset V) :=
  @Finset.filter _ (fun A : Finset V ↦ ∃ hne : (denseCore G p A).Nonempty,
    0 ≤ densePotential G p w A (denseCenter G p w A hne)) (Classical.decPred _) (denseSets G p)

/-- Non-core color classes of a dense set `A`: the color classes of any spanning `K^p_2` of `A`
that are disjoint from `denseCore G p A` (and `∅` if `A` is not dense). -/
noncomputable def denseNonCoreClasses (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : ℕ) (A : Finset V) : Finset (Finset V) :=
  @dite _ (IsDenseSet G p A) (Classical.dec _)
    (fun hA ↦ hA.2.choose.classes.filter fun c ↦ Disjoint c (denseCore G p A)) (fun _ ↦ ∅)

/-- Membership characterization for `activeDenseSets`. -/
@[simp] theorem mem_activeDenseSets_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {p : ℕ} {w : Sym2 V → ℝ} {A : Finset V} :
    A ∈ activeDenseSets G p w ↔ IsDenseSet G p A ∧ ∃ hne : (denseCore G p A).Nonempty,
      0 ≤ densePotential G p w A (denseCenter G p w A hne) := by
  unfold activeDenseSets; simp only [Finset.mem_filter, mem_denseSets_iff]

/-- Center of an active dense set `A ∈ activeDenseSets G p w`. -/
noncomputable def activeDenseCenter (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : ℕ) (w : Sym2 V → ℝ) (A : Finset V)
    (hA : A ∈ activeDenseSets G p w) : V :=
  denseCenter G p w A (mem_activeDenseSets_iff.mp hA).2.choose

variable {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  {p : ℕ} {w : Sym2 V → ℝ}

/-- `denseCenter G p w A hne` belongs to `denseCore G p A`. -/
theorem denseCenter_mem {A : Finset V} (hne : (denseCore G p A).Nonempty) :
    denseCenter G p w A hne ∈ denseCore G p A :=
  ((denseCore G p A).exists_min_image (densePotential G p w A) hne).choose_spec.1

/-- `denseCenter G p w A hne` minimizes `densePotential G p w A` over `denseCore G p A`. -/
theorem densePotential_denseCenter_le {A : Finset V} (hne : (denseCore G p A).Nonempty)
    {v : V} (hv : v ∈ denseCore G p A) :
    densePotential G p w A (denseCenter G p w A hne) ≤ densePotential G p w A v :=
  ((denseCore G p A).exists_min_image (densePotential G p w A) hne).choose_spec.2 v hv

/-- Every active dense set belongs to `denseSets G p`. -/
theorem activeDenseSets_subset_denseSets : activeDenseSets G p w ⊆ denseSets G p :=
  fun _ hA ↦ mem_denseSets_iff.mpr (mem_activeDenseSets_iff.mp hA).1

/-- `activeDenseCenter` agrees with `denseCenter` for any core-nonemptiness proof. -/
theorem activeDenseCenter_eq {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    (hne : (denseCore G p A).Nonempty) :
    activeDenseCenter G p w A hA = denseCenter G p w A hne := by
  unfold activeDenseCenter denseCenter; rfl

/-- `activeDenseCenter G p w A hA` lies in `denseCore G p A`. -/
theorem activeDenseCenter_mem {A : Finset V} (hA : A ∈ activeDenseSets G p w) :
    activeDenseCenter G p w A hA ∈ denseCore G p A := denseCenter_mem _

/-- The center of an active dense set has nonnegative potential. -/
theorem densePotential_activeDenseCenter_nonneg {A : Finset V} (hA : A ∈ activeDenseSets G p w) :
    0 ≤ densePotential G p w A (activeDenseCenter G p w A hA) :=
  (mem_activeDenseSets_iff.mp hA).2.choose_spec

/-- `activeDenseCenter` minimizes `densePotential` across `denseCore G p A`. -/
theorem densePotential_activeDenseCenter_le {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    {v : V} (hv : v ∈ denseCore G p A) :
    densePotential G p w A (activeDenseCenter G p w A hA) ≤ densePotential G p w A v :=
  densePotential_denseCenter_le _ hv

/-- On a dense set `A` in a `(2 * p - 2)`-bounded graph, `denseNonCoreClasses G p A` agrees with
the core-disjoint color classes of any `K^p_2` spanning `A`. -/
theorem denseNonCoreClasses_eq_of_verts_eq (hb : IsBoundedGraph G (2 * p - 2)) {A : Finset V}
    (hA : IsDenseSet G p A) {H : G.EquipartiteSubgraph p 2} (hH : H.verts = A) :
    denseNonCoreClasses G p A = H.classes.filter fun c ↦ Disjoint c (denseCore G p A) := by
  simp only [denseNonCoreClasses, hA, ↓reduceDIte]
  obtain ⟨P, hPeq, _, hPcard, _, hPunion⟩ :=
    (all_kpt_in_dense_subgraph hb hA.2.choose_spec.choose_spec.2.1).1 H hH
  have hPempty : (P.filter fun c ↦ Disjoint c (denseCore G p A)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun c hc hdisj ↦ by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hPcard c hc]; decide)
      exact Finset.disjoint_left.mp hdisj hv (hPunion ▸ Finset.mem_biUnion.mpr ⟨c, hc, hv⟩)
  rw [hPeq, Finset.filter_union, hPempty, Finset.union_empty, Finset.filter_filter]; simp

private lemma denseNonCoreClasses_mem_chosen {A : Finset V} (hA : IsDenseSet G p A)
    {c : Finset V} (hc : c ∈ denseNonCoreClasses G p A) :
    c ∈ hA.2.choose.classes ∧ Disjoint c (denseCore G p A) := by
  simpa only [denseNonCoreClasses, hA, ↓reduceDIte, Finset.mem_filter] using hc

/-- Every non-core color class of a dense set `A` has cardinality `2`. -/
theorem denseNonCoreClasses_card_mem {A : Finset V} (hA : IsDenseSet G p A)
    {c : Finset V} (hc : c ∈ denseNonCoreClasses G p A) : c.card = 2 :=
  hA.2.choose.card_mem c (denseNonCoreClasses_mem_chosen hA hc).1

/-- Every non-core color class of a dense set `A` is contained in `A \ denseCore G p A`. -/
theorem denseNonCoreClasses_subset_sdiff {A : Finset V} (hA : IsDenseSet G p A)
    {c : Finset V} (hc : c ∈ denseNonCoreClasses G p A) : c ⊆ A \ denseCore G p A := fun _ hv ↦
  Finset.mem_sdiff.mpr ⟨hA.2.choose_spec.choose_spec.2.1 ▸
    EquipartiteSubgraph.mem_verts_of_mem (denseNonCoreClasses_mem_chosen hA hc).1 hv,
    Finset.disjoint_left.mp (denseNonCoreClasses_mem_chosen hA hc).2 hv⟩

/-- Distinct non-core color classes of a dense set `A` are disjoint. -/
theorem denseNonCoreClasses_pairwiseDisjoint {A : Finset V} (hA : IsDenseSet G p A) :
    (denseNonCoreClasses G p A : Set (Finset V)).PairwiseDisjoint id :=
  fun _ hc₁ _ hc₂ hne ↦ hA.2.choose.pairwiseDisjoint
    (denseNonCoreClasses_mem_chosen hA hc₁).1 (denseNonCoreClasses_mem_chosen hA hc₂).1 hne

/-- Vertices in distinct non-core color classes of a dense set `A` are adjacent in `G`. -/
theorem adj_of_mem_denseNonCoreClasses_ne {A : Finset V} (hA : IsDenseSet G p A)
    {c₁ c₂ : Finset V} (hc₁ : c₁ ∈ denseNonCoreClasses G p A)
    (hc₂ : c₂ ∈ denseNonCoreClasses G p A) (hne : c₁ ≠ c₂)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ c₁) (hu₂ : u₂ ∈ c₂) : G.Adj u₁ u₂ :=
  hA.2.choose.adj_of_ne c₁ (denseNonCoreClasses_mem_chosen hA hc₁).1
    c₂ (denseNonCoreClasses_mem_chosen hA hc₂).1 hne u₁ hu₁ u₂ hu₂

/-- The disjoint union of `denseNonCoreClasses G p A` equals `A \ denseCore G p A`. -/
theorem denseNonCoreClasses_biUnion (hb : IsBoundedGraph G (2 * p - 2)) {A : Finset V}
    (hA : IsDenseSet G p A) :
    (denseNonCoreClasses G p A).biUnion id = A \ denseCore G p A := by
  set H₀ := hA.2.choose
  have hH₀ : H₀.verts = A := hA.2.choose_spec.choose_spec.2.1
  rw [denseNonCoreClasses_eq_of_verts_eq hb hA hH₀]
  ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq, Finset.mem_sdiff]
  refine ⟨fun ⟨c, ⟨hc, hdisj⟩, hxc⟩ ↦ ⟨hH₀ ▸ EquipartiteSubgraph.mem_verts_of_mem hc hxc,
    Finset.disjoint_left.mp hdisj hxc⟩, fun ⟨hxA, hxNotC⟩ ↦ ?_⟩
  obtain ⟨c, hc, hxc⟩ := EquipartiteSubgraph.mem_verts.mp (hH₀.symm ▸ hxA)
  refine ⟨c, ⟨hc, Finset.disjoint_left.mpr fun y hyc hyC ↦ ?_⟩, hxc⟩
  obtain ⟨z, hzc, hadj⟩ := (mem_denseCore_iff_class_adj hb hH₀ hc hyc).mp hyC
  obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (H₀.card_mem c hc)
  have hxz : x = y ∨ x = z := by
    have := G.ne_of_adj hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxc hyc hzc
    rcases hyc with rfl | rfl <;> rcases hzc with rfl | rfl <;>
      rcases hxc with rfl | rfl <;> tauto
  rcases hxz with rfl | rfl
  · exact hxNotC hyC
  · exact hxNotC ((mem_denseCore_iff_class_adj hb hH₀ hc hxc).mpr ⟨y, hyc, hadj.symm⟩)

/-- Every vertex of `A \ denseCore G p A` belongs to some class in `denseNonCoreClasses G p A`. -/
theorem exists_mem_denseNonCoreClasses_of_mem_sdiff (hb : IsBoundedGraph G (2 * p - 2))
    {A : Finset V} (hA : IsDenseSet G p A) {u : V} (hu : u ∈ A \ denseCore G p A) :
    ∃ c ∈ denseNonCoreClasses G p A, u ∈ c := by
  rw [← denseNonCoreClasses_biUnion hb hA] at hu
  simpa only [Finset.mem_biUnion, id_eq] using hu

/-- For any dense set `A`, `(denseNonCoreClasses G p A).card + (denseCore G p A).card / 2 = p`.
-/
theorem denseNonCoreClasses_card_add_half_core (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2))
    {A : Finset V} (hA : IsDenseSet G p A) :
    (denseNonCoreClasses G p A).card + (denseCore G p A).card / 2 = p := by
  have hcard_bi : ((denseNonCoreClasses G p A).biUnion id).card =
      (denseNonCoreClasses G p A).card * 2 := by
    rw [Finset.card_biUnion (denseNonCoreClasses_pairwiseDisjoint hA),
      Finset.sum_congr rfl fun c hc ↦
        show (id c).card = 2 from denseNonCoreClasses_card_mem hA hc,
      Finset.sum_const, smul_eq_mul]
  rw [denseNonCoreClasses_biUnion hb hA, Finset.card_sdiff_of_subset (denseCore_subset A),
    hA.1] at hcard_bi
  obtain ⟨⟨k, hk⟩, _⟩ := denseCore_even_and_four_le hp hb hA
  have := hA.1 ▸ Finset.card_le_card (denseCore_subset (G := G) (p := p) A)
  omega

/-- No class `c ∈ denseNonCoreClasses G p A` induces an edge in `G`. -/
theorem not_adj_of_mem_denseNonCoreClasses (hb : IsBoundedGraph G (2 * p - 2)) {A : Finset V}
    (hA : IsDenseSet G p A) {c : Finset V} (hc : c ∈ denseNonCoreClasses G p A)
    {u v : V} (hu : u ∈ c) (hv : v ∈ c) : ¬ G.Adj u v := fun hadj ↦
  Finset.disjoint_left.mp (denseNonCoreClasses_mem_chosen hA hc).2 hu
    ((mem_denseCore_iff_class_adj hb hA.2.choose_spec.choose_spec.2.1
      (denseNonCoreClasses_mem_chosen hA hc).1 hu).mpr ⟨v, hv, hadj⟩)

end DenseSetsAndPotentials

/-! ### 2. Auxiliary Multigraph `denseAuxGraph`, Capacities, and Weights -/

section DenseAuxGraph

variable {V : Type*}

/-- Vertex type of the dense-gadget auxiliary multigraph `G'` augmenting `G` with gadgets for
problematic `K^p_2` subgraphs and active dense sets. -/
inductive DenseVert (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (p : ℕ) (w : Sym2 V → ℝ) : Type _ where
  /-- An original vertex `v` of `G`. -/
  | orig (v : V)
  /-- Subdivision vertex `u_H^c` for color class `c` of a problematic `K^p_2` subgraph `H`. -/
  | probSub (H : G.EquipartiteSubgraph p 2) (hH : H ∈ probKptFinset G p w)
      (c : Finset V) (hc : c ∈ H.classes)
  /-- Global vertex `z_H` of a problematic `K^p_2` gadget. -/
  | probGlob (H : G.EquipartiteSubgraph p 2) (hH : H ∈ probKptFinset G p w)
  /-- Subdivision vertex `u_A^c` for a non-core color class `c` of an active dense set `A`. -/
  | denseClassSub (A : Finset V) (hA : A ∈ activeDenseSets G p w)
      (c : Finset V) (hc : c ∈ denseNonCoreClasses G p A)
  /-- Center subdivision vertex `u_A^c` of an active dense set `A` (capacity `[2, 2]`). -/
  | denseCenterSub (A : Finset V) (hA : A ∈ activeDenseSets G p w)
  /-- Global vertex `z_A` of an active dense set `A` (capacity `[p - k, p - k]`). -/
  | denseGlob (A : Finset V) (hA : A ∈ activeDenseSets G p w)

/-- Edge type of the dense-gadget auxiliary multigraph `G'`, including the parallel edges
`denseCenterHalf` and `denseCenterConn` on active dense gadgets. -/
inductive DenseEdge (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (p : ℕ) (w : Sym2 V → ℝ) : Type _ where
  /-- An original edge `e ∈ G.edgeFinset` of `G`. -/
  | orig (e : Sym2 V) (he : e ∈ G.edgeFinset)
  /-- Half-edge linking `orig v` (`v ∈ c`) and `probSub H hH c hc`. -/
  | probHalf (H : G.EquipartiteSubgraph p 2) (hH : H ∈ probKptFinset G p w)
      (c : Finset V) (hc : c ∈ H.classes) (v : V) (hv : v ∈ c)
  /-- Weight-zero gadget edge linking `probSub H hH c hc` and `probGlob H hH`. -/
  | probConn (H : G.EquipartiteSubgraph p 2) (hH : H ∈ probKptFinset G p w)
      (c : Finset V) (hc : c ∈ H.classes)
  /-- Half-edge linking `orig v` (`v ∈ c`) and `denseClassSub A hA c hc`. -/
  | denseClassHalf (A : Finset V) (hA : A ∈ activeDenseSets G p w)
      (c : Finset V) (hc : c ∈ denseNonCoreClasses G p A) (v : V) (hv : v ∈ c)
  /-- Weight-zero gadget edge linking `denseClassSub A hA c hc` and `denseGlob A hA`. -/
  | denseClassConn (A : Finset V) (hA : A ∈ activeDenseSets G p w)
      (c : Finset V) (hc : c ∈ denseNonCoreClasses G p A)
  /-- Two parallel half-edges (`i : Bool`) linking `orig c_A` and `denseCenterSub A hA`. -/
  | denseCenterHalf (A : Finset V) (hA : A ∈ activeDenseSets G p w) (i : Bool)
  /-- Two parallel weight-zero edges (`i : Bool`) linking `denseCenterSub` and `denseGlob`. -/
  | denseCenterConn (A : Finset V) (hA : A ∈ activeDenseSets G p w) (i : Bool)

/-- Canonical decomposition equivalence of `DenseVert G p w`. -/
noncomputable def DenseVert.equiv (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : ℕ) (w : Sym2 V → ℝ) :
    DenseVert G p w ≃ V ⊕ ((H : probKptFinset G p w) × H.1.classes) ⊕ probKptFinset G p w ⊕
      ((A : activeDenseSets G p w) × denseNonCoreClasses G p A.1) ⊕
      activeDenseSets G p w ⊕ activeDenseSets G p w where
  toFun
    | .orig v => .inl v
    | .probSub H hH c hc => .inr (.inl ⟨⟨H, hH⟩, ⟨c, hc⟩⟩)
    | .probGlob H hH => .inr (.inr (.inl ⟨H, hH⟩))
    | .denseClassSub A hA c hc => .inr (.inr (.inr (.inl ⟨⟨A, hA⟩, ⟨c, hc⟩⟩)))
    | .denseCenterSub A hA => .inr (.inr (.inr (.inr (.inl ⟨A, hA⟩))))
    | .denseGlob A hA => .inr (.inr (.inr (.inr (.inr ⟨A, hA⟩))))
  invFun
    | .inl v => .orig v
    | .inr (.inl ⟨⟨H, hH⟩, ⟨c, hc⟩⟩) => .probSub H hH c hc
    | .inr (.inr (.inl ⟨H, hH⟩)) => .probGlob H hH
    | .inr (.inr (.inr (.inl ⟨⟨A, hA⟩, ⟨c, hc⟩⟩))) => .denseClassSub A hA c hc
    | .inr (.inr (.inr (.inr (.inl ⟨A, hA⟩)))) => .denseCenterSub A hA
    | .inr (.inr (.inr (.inr (.inr ⟨A, hA⟩)))) => .denseGlob A hA
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with v | ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

/-- Decidable equality on `DenseVert G p w`. -/
noncomputable instance DenseVert.instDecidableEq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : ℕ) (w : Sym2 V → ℝ) : DecidableEq (DenseVert G p w) :=
  Classical.typeDecidableEq _

/-- Finiteness of `DenseVert G p w`. -/
noncomputable instance DenseVert.instFintype (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : ℕ) (w : Sym2 V → ℝ) : Fintype (DenseVert G p w) :=
  Fintype.ofEquiv _ (DenseVert.equiv G p w).symm

/-- Canonical decomposition equivalence of `DenseEdge G p w`. -/
noncomputable def DenseEdge.equiv (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : ℕ) (w : Sym2 V → ℝ) :
    DenseEdge G p w ≃ G.edgeFinset ⊕
      ((H : probKptFinset G p w) × (c : H.1.classes) × c.1) ⊕
      ((H : probKptFinset G p w) × H.1.classes) ⊕
      ((A : activeDenseSets G p w) × (c : denseNonCoreClasses G p A.1) × c.1) ⊕
      ((A : activeDenseSets G p w) × denseNonCoreClasses G p A.1) ⊕
      (activeDenseSets G p w × Bool) ⊕ (activeDenseSets G p w × Bool) where
  toFun
    | .orig e he => .inl ⟨e, he⟩
    | .probHalf H hH c hc v hv => .inr (.inl ⟨⟨H, hH⟩, ⟨c, hc⟩, ⟨v, hv⟩⟩)
    | .probConn H hH c hc => .inr (.inr (.inl ⟨⟨H, hH⟩, ⟨c, hc⟩⟩))
    | .denseClassHalf A hA c hc v hv => .inr (.inr (.inr (.inl ⟨⟨A, hA⟩, ⟨c, hc⟩, ⟨v, hv⟩⟩)))
    | .denseClassConn A hA c hc => .inr (.inr (.inr (.inr (.inl ⟨⟨A, hA⟩, ⟨c, hc⟩⟩))))
    | .denseCenterHalf A hA i => .inr (.inr (.inr (.inr (.inr (.inl ⟨⟨A, hA⟩, i⟩)))))
    | .denseCenterConn A hA i => .inr (.inr (.inr (.inr (.inr (.inr ⟨⟨A, hA⟩, i⟩)))))
  invFun
    | .inl ⟨e, he⟩ => .orig e he
    | .inr (.inl ⟨⟨H, hH⟩, ⟨c, hc⟩, ⟨v, hv⟩⟩) => .probHalf H hH c hc v hv
    | .inr (.inr (.inl ⟨⟨H, hH⟩, ⟨c, hc⟩⟩)) => .probConn H hH c hc
    | .inr (.inr (.inr (.inl ⟨⟨A, hA⟩, ⟨c, hc⟩, ⟨v, hv⟩⟩))) => .denseClassHalf A hA c hc v hv
    | .inr (.inr (.inr (.inr (.inl ⟨⟨A, hA⟩, ⟨c, hc⟩⟩)))) => .denseClassConn A hA c hc
    | .inr (.inr (.inr (.inr (.inr (.inl ⟨⟨A, hA⟩, i⟩))))) => .denseCenterHalf A hA i
    | .inr (.inr (.inr (.inr (.inr (.inr ⟨⟨A, hA⟩, i⟩))))) => .denseCenterConn A hA i
  left_inv e := by cases e <;> rfl
  right_inv y := by
    rcases y with ⟨_, _⟩ | ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ |
      ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;> rfl

/-- Decidable equality on `DenseEdge G p w`. -/
noncomputable instance DenseEdge.instDecidableEq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : ℕ) (w : Sym2 V → ℝ) : DecidableEq (DenseEdge G p w) :=
  Classical.typeDecidableEq _

/-- Finiteness of `DenseEdge G p w`. -/
noncomputable instance DenseEdge.instFintype (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : ℕ) (w : Sym2 V → ℝ) : Fintype (DenseEdge G p w) :=
  Fintype.ofEquiv _ (DenseEdge.equiv G p w).symm

/-- Unordered endpoint pair in `Sym2 (DenseVert G p w)` of an edge in `DenseEdge G p w`. -/
@[expose] noncomputable def denseEdgeEnds {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {p : ℕ} {w : Sym2 V → ℝ} : DenseEdge G p w → Sym2 (DenseVert G p w)
  | .orig e _ => e.map .orig
  | .probHalf H hH c hc v _ => s(.orig v, .probSub H hH c hc)
  | .probConn H hH c hc => s(.probSub H hH c hc, .probGlob H hH)
  | .denseClassHalf A hA c hc v _ => s(.orig v, .denseClassSub A hA c hc)
  | .denseClassConn A hA c hc => s(.denseClassSub A hA c hc, .denseGlob A hA)
  | .denseCenterHalf A hA _ => s(.orig (activeDenseCenter G p w A hA), .denseCenterSub A hA)
  | .denseCenterConn A hA _ => s(.denseCenterSub A hA, .denseGlob A hA)

/-- Auxiliary multigraph `G'` for the `q = 2` bounded `K^p_2`-free `(2 * p - 2)`-matching
problem, containing gadgets for problematic `K^p_2` subgraphs and active dense subgraphs. -/
@[expose] noncomputable def denseAuxGraph (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : ℕ) (w : Sym2 V → ℝ) :
    Graph (DenseVert G p w) (DenseEdge G p w) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := denseEdgeEnds e = s(x, y)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    have := Sym2.eq_iff.mp (h1.symm.trans h2); tauto
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ by
    induction denseEdgeEnds e using Sym2.ind with | _ x y => exact ⟨x, y, rfl⟩,
    fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- `V(denseAuxGraph G p w)` is `Set.univ`. -/
@[simp] theorem vertexSet_denseAuxGraph (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : ℕ) (w : Sym2 V → ℝ) : V(denseAuxGraph G p w) = Set.univ := rfl

/-- `E(denseAuxGraph G p w)` is `Set.univ`. -/
@[simp] theorem edgeSet_denseAuxGraph (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : ℕ) (w : Sym2 V → ℝ) : E(denseAuxGraph G p w) = Set.univ := rfl

/-- Finiteness of `V(denseAuxGraph G p w)`. -/
noncomputable instance instFintypeDenseAuxGraphVerts (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (p : ℕ) (w : Sym2 V → ℝ) :
    Fintype V(denseAuxGraph G p w) :=
  Fintype.ofEquiv (DenseVert G p w) (Equiv.Set.univ (DenseVert G p w)).symm

/-- Finiteness of `E(denseAuxGraph G p w)`. -/
noncomputable instance instFintypeDenseAuxGraphEdges (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (p : ℕ) (w : Sym2 V → ℝ) :
    Fintype E(denseAuxGraph G p w) :=
  Fintype.ofEquiv (DenseEdge G p w) (Equiv.Set.univ (DenseEdge G p w)).symm

/-- `denseAuxGraph G p w` has no self-loops. -/
instance instLooplessDenseAuxGraph (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : ℕ) (w : Sym2 V → ℝ) : (denseAuxGraph G p w).Loopless where
  not_isLoopAt e x h := by
    change denseEdgeEnds e = s(x, x) at h
    cases e with
    | orig e₀ he₀ =>
      induction e₀ using Sym2.ind with | _ u v =>
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he₀)
            (DenseVert.orig.inj (h1.trans h2.symm))
    | _ => rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1.trans h2.symm

/-- Lower capacity bound `l : V(G') → ℕ` on `denseAuxGraph G p w`. -/
noncomputable def denseLower (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : ℕ) (w : Sym2 V → ℝ) (x : V(denseAuxGraph G p w)) : ℕ :=
  match x.1 with
  | .orig v => origLower G (2 * p - 2) v
  | .probSub _ _ _ _ | .denseClassSub _ _ _ _ => 1
  | .probGlob _ _ => p - 2
  | .denseCenterSub _ _ => 2
  | .denseGlob A _ => (denseNonCoreClasses G p A).card

/-- Upper capacity bound `b : V(G') → ℕ` on `denseAuxGraph G p w`. -/
noncomputable def denseUpper (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : ℕ) (w : Sym2 V → ℝ) (x : V(denseAuxGraph G p w)) : ℕ :=
  match x.1 with
  | .orig v => origUpper G v
  | .probSub _ _ _ _ | .denseClassSub _ _ _ _ => 1
  | .probGlob _ _ => p - 2
  | .denseCenterSub _ _ => 2
  | .denseGlob A _ => (denseNonCoreClasses G p A).card

/-- Edge weight `w' : E(G') → ℝ` on `denseAuxGraph G p w`. -/
noncomputable def denseWeight (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (p : ℕ) (w : Sym2 V → ℝ) (e : E(denseAuxGraph G p w)) : ℝ :=
  match e.1 with
  | .orig e₀ _ => w e₀
  | .probHalf H _ _ _ v _ => H.extractPotential w v
  | .denseClassHalf A _ _ _ v _ => densePotential G p w A v
  | .denseCenterHalf A hA _ => densePotential G p w A (activeDenseCenter G p w A hA)
  | .probConn _ _ _ _ | .denseClassConn _ _ _ _ | .denseCenterConn _ _ _ => 0

/-- Vertex subtype constructor on `denseAuxGraph G p w`. -/
abbrev denseVertMk {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {p : ℕ} {w : Sym2 V → ℝ} (x : DenseVert G p w) : V(denseAuxGraph G p w) :=
  ⟨x, Set.mem_univ x⟩

/-- Edge subtype constructor on `denseAuxGraph G p w`. -/
abbrev denseEdgeMk {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {p : ℕ} {w : Sym2 V → ℝ} (e : DenseEdge G p w) : E(denseAuxGraph G p w) :=
  ⟨e, Set.mem_univ e⟩

section SimpAPI

variable {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  {p : ℕ} {w : Sym2 V → ℝ}

/-- Incidence characterization on `denseAuxGraph G p w` via `denseEdgeEnds`. -/
theorem denseAuxGraph_inc_iff (e : DenseEdge G p w) (x : DenseVert G p w) :
    (denseAuxGraph G p w).Inc e x ↔ x ∈ denseEdgeEnds e := by
  rw [Graph.Inc, Sym2.mem_iff_exists]; rfl

/-- `denseLower` on an original vertex. -/
@[simp] theorem denseLower_orig (v : V) :
    denseLower G p w (denseVertMk (.orig v)) = origLower G (2 * p - 2) v := by rfl
/-- `denseLower` on a problematic-gadget subdivision vertex. -/
@[simp] theorem denseLower_probSub {H : G.EquipartiteSubgraph p 2}
    (hH : H ∈ probKptFinset G p w) {c : Finset V} (hc : c ∈ H.classes) :
    denseLower G p w (denseVertMk (.probSub H hH c hc)) = 1 := by rfl
/-- `denseLower` on a problematic-gadget global vertex. -/
@[simp] theorem denseLower_probGlob {H : G.EquipartiteSubgraph p 2}
    (hH : H ∈ probKptFinset G p w) :
    denseLower G p w (denseVertMk (.probGlob H hH)) = p - 2 := by rfl
/-- `denseLower` on an active-dense class subdivision vertex. -/
@[simp] theorem denseLower_denseClassSub {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    {c : Finset V} (hc : c ∈ denseNonCoreClasses G p A) :
    denseLower G p w (denseVertMk (.denseClassSub A hA c hc)) = 1 := by rfl
/-- `denseLower` on an active-dense center subdivision vertex. -/
@[simp] theorem denseLower_denseCenterSub {A : Finset V} (hA : A ∈ activeDenseSets G p w) :
    denseLower G p w (denseVertMk (.denseCenterSub A hA)) = 2 := by rfl
/-- `denseLower` on an active-dense global vertex. -/
@[simp] theorem denseLower_denseGlob {A : Finset V} (hA : A ∈ activeDenseSets G p w) :
    denseLower G p w (denseVertMk (.denseGlob A hA)) = (denseNonCoreClasses G p A).card := by rfl
/-- `denseUpper` on an original vertex. -/
@[simp] theorem denseUpper_orig (v : V) :
    denseUpper G p w (denseVertMk (.orig v)) = origUpper G v := by rfl
/-- `denseUpper` on a problematic-gadget subdivision vertex. -/
@[simp] theorem denseUpper_probSub {H : G.EquipartiteSubgraph p 2}
    (hH : H ∈ probKptFinset G p w) {c : Finset V} (hc : c ∈ H.classes) :
    denseUpper G p w (denseVertMk (.probSub H hH c hc)) = 1 := by rfl
/-- `denseUpper` on a problematic-gadget global vertex. -/
@[simp] theorem denseUpper_probGlob {H : G.EquipartiteSubgraph p 2}
    (hH : H ∈ probKptFinset G p w) :
    denseUpper G p w (denseVertMk (.probGlob H hH)) = p - 2 := by rfl
/-- `denseUpper` on an active-dense class subdivision vertex. -/
@[simp] theorem denseUpper_denseClassSub {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    {c : Finset V} (hc : c ∈ denseNonCoreClasses G p A) :
    denseUpper G p w (denseVertMk (.denseClassSub A hA c hc)) = 1 := by rfl
/-- `denseUpper` on an active-dense center subdivision vertex. -/
@[simp] theorem denseUpper_denseCenterSub {A : Finset V} (hA : A ∈ activeDenseSets G p w) :
    denseUpper G p w (denseVertMk (.denseCenterSub A hA)) = 2 := by rfl
/-- `denseUpper` on an active-dense global vertex. -/
@[simp] theorem denseUpper_denseGlob {A : Finset V} (hA : A ∈ activeDenseSets G p w) :
    denseUpper G p w (denseVertMk (.denseGlob A hA)) = (denseNonCoreClasses G p A).card := by rfl
/-- `denseWeight` on an original edge. -/
@[simp] theorem denseWeight_orig {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeFinset) :
    denseWeight G p w (denseEdgeMk (.orig e₀ he₀)) = w e₀ := by rfl
/-- `denseWeight` on a problematic-gadget half-edge. -/
@[simp] theorem denseWeight_probHalf {H : G.EquipartiteSubgraph p 2}
    (hH : H ∈ probKptFinset G p w) {c : Finset V} (hc : c ∈ H.classes) {v : V} (hv : v ∈ c) :
    denseWeight G p w (denseEdgeMk (.probHalf H hH c hc v hv)) = H.extractPotential w v := by rfl
/-- `denseWeight` on a problematic-gadget connection edge. -/
@[simp] theorem denseWeight_probConn {H : G.EquipartiteSubgraph p 2}
    (hH : H ∈ probKptFinset G p w) {c : Finset V} (hc : c ∈ H.classes) :
    denseWeight G p w (denseEdgeMk (.probConn H hH c hc)) = 0 := by rfl
/-- `denseWeight` on an active-dense class half-edge. -/
@[simp] theorem denseWeight_denseClassHalf {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    {c : Finset V} (hc : c ∈ denseNonCoreClasses G p A) {v : V} (hv : v ∈ c) :
    denseWeight G p w (denseEdgeMk (.denseClassHalf A hA c hc v hv)) =
      densePotential G p w A v := by rfl
/-- `denseWeight` on an active-dense class connection edge. -/
@[simp] theorem denseWeight_denseClassConn {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    {c : Finset V} (hc : c ∈ denseNonCoreClasses G p A) :
    denseWeight G p w (denseEdgeMk (.denseClassConn A hA c hc)) = 0 := by rfl
/-- `denseWeight` on an active-dense center half-edge. -/
@[simp] theorem denseWeight_denseCenterHalf {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    (i : Bool) : denseWeight G p w (denseEdgeMk (.denseCenterHalf A hA i)) =
      densePotential G p w A (activeDenseCenter G p w A hA) := by rfl
/-- `denseWeight` on an active-dense center connection edge. -/
@[simp] theorem denseWeight_denseCenterConn {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    (i : Bool) : denseWeight G p w (denseEdgeMk (.denseCenterConn A hA i)) = 0 := by rfl

/-- `denseEdgeEnds` on an original edge. -/
@[simp] theorem denseEdgeEnds_orig {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeFinset) :
    denseEdgeEnds (p := p) (w := w) (.orig e₀ he₀) = e₀.map .orig := rfl

/-- `denseEdgeEnds` on a problematic-gadget half-edge. -/
@[simp] theorem denseEdgeEnds_probHalf {H : G.EquipartiteSubgraph p 2}
    (hH : H ∈ probKptFinset G p w) {c : Finset V} (hc : c ∈ H.classes) {v : V} (hv : v ∈ c) :
    denseEdgeEnds (p := p) (w := w) (.probHalf H hH c hc v hv) =
      s(.orig v, .probSub H hH c hc) := rfl

/-- `denseEdgeEnds` on a problematic-gadget connection edge. -/
@[simp] theorem denseEdgeEnds_probConn {H : G.EquipartiteSubgraph p 2}
    (hH : H ∈ probKptFinset G p w) {c : Finset V} (hc : c ∈ H.classes) :
    denseEdgeEnds (p := p) (w := w) (.probConn H hH c hc) =
      s(.probSub H hH c hc, .probGlob H hH) := rfl

/-- `denseEdgeEnds` on an active-dense class half-edge. -/
@[simp] theorem denseEdgeEnds_denseClassHalf {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    {c : Finset V} (hc : c ∈ denseNonCoreClasses G p A) {v : V} (hv : v ∈ c) :
    denseEdgeEnds (p := p) (w := w) (.denseClassHalf A hA c hc v hv) =
      s(.orig v, .denseClassSub A hA c hc) := rfl

/-- `denseEdgeEnds` on an active-dense class connection edge. -/
@[simp] theorem denseEdgeEnds_denseClassConn {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    {c : Finset V} (hc : c ∈ denseNonCoreClasses G p A) :
    denseEdgeEnds (p := p) (w := w) (.denseClassConn A hA c hc) =
      s(.denseClassSub A hA c hc, .denseGlob A hA) := rfl

/-- `denseEdgeEnds` on an active-dense center half-edge. -/
@[simp] theorem denseEdgeEnds_denseCenterHalf {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    (i : Bool) :
    denseEdgeEnds (p := p) (w := w) (.denseCenterHalf A hA i) =
      s(.orig (activeDenseCenter G p w A hA), .denseCenterSub A hA) := rfl

/-- `denseEdgeEnds` on an active-dense center connection edge. -/
@[simp] theorem denseEdgeEnds_denseCenterConn {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    (i : Bool) :
    denseEdgeEnds (p := p) (w := w) (.denseCenterConn A hA i) =
      s(.denseCenterSub A hA, .denseGlob A hA) := rfl

end SimpAPI

/-! ### 3. Induced Edges, Size Bounds, and Edge-Partition API -/

/-- Edges of `G` with both endpoints in `S`. -/
def inducedEdges (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ S

/-- Membership characterization for `inducedEdges`. -/
@[simp] theorem mem_inducedEdges_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {S : Finset V} {e : Sym2 V} :
    e ∈ inducedEdges G S ↔ e ∈ G.edgeFinset ∧ ∀ x ∈ e, x ∈ S := by
  unfold inducedEdges; exact Finset.mem_filter

/-- Sum of `edgeDegree` across a disjoint union of edge finsets. -/
theorem edgeDegree_union_disjoint [DecidableEq V] {M₁ M₂ : Finset (Sym2 V)}
    (h : Disjoint M₁ M₂) (v : V) : SimpleGraph.edgeDegree (M₁ ∪ M₂) v =
      SimpleGraph.edgeDegree M₁ v + SimpleGraph.edgeDegree M₂ v := by
  simp only [SimpleGraph.edgeDegree_def, Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

/-- Sum of `edgeDegree` across a pairwise disjoint indexed union of edge finsets. -/
theorem edgeDegree_biUnion_disjoint {ι : Type*} [DecidableEq V] {s : Finset ι}
    {f : ι → Finset (Sym2 V)} (hd : (s : Set ι).PairwiseDisjoint f) (v : V) :
    SimpleGraph.edgeDegree (s.biUnion f) v = ∑ i ∈ s, SimpleGraph.edgeDegree (f i) v := by
  classical
  simp only [SimpleGraph.edgeDegree_def, Finset.filter_biUnion]
  exact Finset.card_biUnion fun _ hi _ hj hne ↦
    (hd hi hj hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Sum of `edgeSetWeight` across a disjoint union of edge finsets. -/
theorem edgeSetWeight_union_disjoint [DecidableEq V] (w : Sym2 V → ℝ)
    {M₁ M₂ : Finset (Sym2 V)} (h : Disjoint M₁ M₂) : SimpleGraph.edgeSetWeight w (M₁ ∪ M₂) =
      SimpleGraph.edgeSetWeight w M₁ + SimpleGraph.edgeSetWeight w M₂ := by
  simp only [SimpleGraph.edgeSetWeight_def, Finset.sum_union h]

/-- Sum of `edgeSetWeight` across a pairwise disjoint indexed union of edge finsets. -/
theorem edgeSetWeight_biUnion_disjoint {ι : Type*} [DecidableEq V] (w : Sym2 V → ℝ)
    {s : Finset ι} {f : ι → Finset (Sym2 V)} (hd : (s : Set ι).PairwiseDisjoint f) :
    SimpleGraph.edgeSetWeight w (s.biUnion f) = ∑ i ∈ s, SimpleGraph.edgeSetWeight w (f i) := by
  classical
  rw [SimpleGraph.edgeSetWeight_def, Finset.sum_biUnion hd]
  simp_rw [SimpleGraph.edgeSetWeight_def]

variable {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  {p : ℕ} {w : Sym2 V → ℝ}

/-- `inducedEdges G S` is a subset of `G.edgeFinset`. -/
theorem inducedEdges_subset (S : Finset V) : inducedEdges G S ⊆ G.edgeFinset :=
  fun _ he ↦ (mem_inducedEdges_iff.mp he).1

/-- Unordered-pair membership characterization for `inducedEdges`. -/
theorem mk_mem_inducedEdges {S : Finset V} {u v : V} :
    s(u, v) ∈ inducedEdges G S ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  simp only [mem_inducedEdges_iff, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq]

/-- Every edge of an equipartite subgraph `H` lies in `inducedEdges G H.verts`. -/
theorem edges_subset_inducedEdges {q : ℕ} (H : G.EquipartiteSubgraph p q) :
    H.edges ⊆ inducedEdges G H.verts := fun _ he ↦
  mem_inducedEdges_iff.mpr
    ⟨H.edges_subset_edgeFinset he, fun _ hx ↦ H.mem_verts_of_mem_edges he hx⟩

/-- Disjoint vertex sets induce disjoint edge finsets. -/
theorem disjoint_inducedEdges {S₁ S₂ : Finset V} (h : Disjoint S₁ S₂) :
    Disjoint (inducedEdges G S₁) (inducedEdges G S₂) :=
  Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
    induction e using Sym2.ind with | _ u _ =>
      exact Finset.disjoint_left.mp h
        (mk_mem_inducedEdges.mp he₁).2.1 (mk_mem_inducedEdges.mp he₂).2.1

/-- `edgeDegree N v = 0` for any vertex `v ∉ S` when `N ⊆ inducedEdges G S`. -/
theorem edgeDegree_eq_zero_of_subset_inducedEdges {S : Finset V} {N : Finset (Sym2 V)}
    (hN : N ⊆ inducedEdges G S) {v : V} (hv : v ∉ S) : SimpleGraph.edgeDegree N v = 0 := by
  rw [SimpleGraph.edgeDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ he hve ↦ hv ((mem_inducedEdges_iff.mp (hN he)).2 v hve)

/-- Every edge of `G` incident to a vertex `v ∈ denseCore G p A` lies in `inducedEdges G A`. -/
theorem mem_inducedEdges_of_mem_denseCore {A : Finset V} {v : V} (hv : v ∈ denseCore G p A)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) (hve : v ∈ e) : e ∈ inducedEdges G A := by
  obtain ⟨hvA, hnbr, _⟩ := mem_denseCore_iff.mp hv; obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
  exact mk_mem_inducedEdges.mpr ⟨SimpleGraph.mem_edgeFinset.mp he, hvA,
    hnbr u (SimpleGraph.mem_edgeFinset.mp he)⟩

/-- Restricting `M ⊆ G.edgeFinset` to `inducedEdges G A` preserves `edgeDegree` on `denseCore`. -/
theorem edgeDegree_inter_inducedEdges_of_mem_denseCore {A : Finset V} {M : Finset (Sym2 V)}
    (hM : M ⊆ G.edgeFinset) {v : V} (hv : v ∈ denseCore G p A) :
    SimpleGraph.edgeDegree (M ∩ inducedEdges G A) v = SimpleGraph.edgeDegree M v := by
  simp only [SimpleGraph.edgeDegree_def]; congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_inter]
  exact ⟨fun ⟨⟨heM, _⟩, hve⟩ ↦ ⟨heM, hve⟩,
    fun ⟨heM, hve⟩ ↦ ⟨⟨heM, mem_inducedEdges_of_mem_denseCore hv (hM heM) hve⟩, hve⟩⟩

/-- When `r` is a potential on `G[S]`, the weight of any `E₀ ⊆ inducedEdges G S` equals
`∑ v ∈ S, edgeDegree E₀ v * r v`. -/
theorem edgeSetWeight_eq_sum_edgeDegree_mul {S : Finset V} {r : V → ℝ}
    (hr : G.IsPotentialOn w S r) {E₀ : Finset (Sym2 V)} (hE₀ : E₀ ⊆ inducedEdges G S) :
    SimpleGraph.edgeSetWeight w E₀ = ∑ v ∈ S, (SimpleGraph.edgeDegree E₀ v : ℝ) * r v := by
  induction E₀ using Finset.induction_on with
  | empty => simp [SimpleGraph.edgeSetWeight_def, SimpleGraph.edgeDegree_empty]
  | @insert e E₁ hnot ih =>
    rw [edgeSetWeight_insert_of_notMem w hnot, ih ((Finset.subset_insert _ _).trans hE₀)]
    induction e using Sym2.ind with | _ u v =>
      obtain ⟨hadj, huS, hvS⟩ := mk_mem_inducedEdges.mp (hE₀ (Finset.mem_insert_self _ _))
      have huv := G.ne_of_adj hadj; have hwe := (G.isPotentialOn_iff w S r).mp hr u huS v hvS hadj
      have hdeg : ∀ x ∈ S, (SimpleGraph.edgeDegree (insert s(u, v) E₁) x : ℝ) * r x =
          (SimpleGraph.edgeDegree E₁ x : ℝ) * r x +
            (if x = u then r u else 0) + (if x = v then r u * 0 + r v else 0) := fun x _ ↦ by
        rw [edgeDegree_insert_of_notMem hnot x]
        by_cases hxu : x = u <;> by_cases hxv : x = v
        · exact absurd (hxu.symm.trans hxv) huv
        · subst hxu; simp [hxv]; ring
        · subst hxv; simp [hxu]; ring
        · simp [show x ∉ s(u, v) by simp [Sym2.mem_iff, hxu, hxv], hxu, hxv]
      rw [Finset.sum_congr rfl hdeg, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq', huS, hvS, hwe]; ring

/-- Handshaking identity on `inducedEdges G S`: `2 * E₀.card = ∑ v ∈ S, edgeDegree E₀ v`. -/
theorem two_mul_card_eq_sum_edgeDegree {S : Finset V} {E₀ : Finset (Sym2 V)}
    (hE₀ : E₀ ⊆ inducedEdges G S) : 2 * E₀.card = ∑ v ∈ S, SimpleGraph.edgeDegree E₀ v := by
  have hr : G.IsPotentialOn (fun _ ↦ (2 : ℝ)) S (fun _ ↦ 1) :=
    (G.isPotentialOn_iff _ _ _).mpr fun _ _ _ _ _ ↦ by norm_num
  have h := edgeSetWeight_eq_sum_edgeDegree_mul hr hE₀
  simp only [SimpleGraph.edgeSetWeight_def, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact Nat.cast_injective (R := ℝ) (by push_cast; linarith)

/-- Exact vertex count of `denseAuxGraph G p w`. -/
theorem denseAuxGraph_card_verts :
    Fintype.card V(denseAuxGraph G p w) =
      Fintype.card V + (p + 1) * (probKptFinset G p w).card +
        ∑ A ∈ activeDenseSets G p w, ((denseNonCoreClasses G p A).card + 2) := by
  classical
  rw [show Fintype.card V(denseAuxGraph G p w) = Fintype.card (DenseVert G p w) from
      Fintype.card_congr (Equiv.Set.univ _), Fintype.card_congr (DenseVert.equiv G p w)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe]
  have hprob : ∑ H : probKptFinset G p w, H.1.classes.card = (probKptFinset G p w).card * p := by
    simp [EquipartiteSubgraph.card_classes]
  have hdense : (∑ A : activeDenseSets G p w, (denseNonCoreClasses G p A.1).card) +
      ((activeDenseSets G p w).card + (activeDenseSets G p w).card) =
      ∑ A ∈ activeDenseSets G p w, ((denseNonCoreClasses G p A).card + 2) := by
    rw [Finset.sum_coe_sort (activeDenseSets G p w) (fun A ↦ (denseNonCoreClasses G p A).card),
      Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; omega
  rw [← hdense, hprob]; ring

/-- Exact edge count of `denseAuxGraph G p w`. -/
theorem denseAuxGraph_card_edges :
    Fintype.card E(denseAuxGraph G p w) =
      G.edgeFinset.card + 3 * p * (probKptFinset G p w).card +
        ∑ A ∈ activeDenseSets G p w, (3 * (denseNonCoreClasses G p A).card + 4) := by
  classical
  rw [show Fintype.card E(denseAuxGraph G p w) = Fintype.card (DenseEdge G p w) from
      Fintype.card_congr (Equiv.Set.univ _), Fintype.card_congr (DenseEdge.equiv G p w)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_bool]
  have hprob₁ : ∑ H : probKptFinset G p w, ∑ c : H.1.classes, c.1.card =
      (probKptFinset G p w).card * (p * 2) := by
    rw [Finset.sum_congr rfl fun H _ ↦ Finset.sum_congr rfl fun c _ ↦ H.1.card_mem c.1 c.2]
    simp [EquipartiteSubgraph.card_classes]
  have hprob₂ : ∑ H : probKptFinset G p w, H.1.classes.card = (probKptFinset G p w).card * p := by
    simp [EquipartiteSubgraph.card_classes]
  have hdense₁ : ∑ A : activeDenseSets G p w, ∑ c : denseNonCoreClasses G p A.1, c.1.card =
      ∑ A ∈ activeDenseSets G p w, 2 * (denseNonCoreClasses G p A).card := by
    rw [← Finset.sum_coe_sort (activeDenseSets G p w)
      (fun A ↦ 2 * (denseNonCoreClasses G p A).card)]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.sum_congr rfl fun c _ ↦
      denseNonCoreClasses_card_mem (mem_activeDenseSets_iff.mp A.2).1 c.2]
    simp [mul_comm]
  have hdense₂ := Finset.sum_coe_sort (activeDenseSets G p w)
    (fun A ↦ (denseNonCoreClasses G p A).card)
  have hdense₃ : ∑ A ∈ activeDenseSets G p w, (3 * (denseNonCoreClasses G p A).card + 4) =
      (∑ A ∈ activeDenseSets G p w, 2 * (denseNonCoreClasses G p A).card) +
      (∑ A ∈ activeDenseSets G p w, (denseNonCoreClasses G p A).card) +
      (activeDenseSets G p w).card * 4 := by
    have hc : ∀ A ∈ activeDenseSets G p w, 3 * (denseNonCoreClasses G p A).card + 4 =
        2 * (denseNonCoreClasses G p A).card + (denseNonCoreClasses G p A).card + 4 :=
      fun _ _ ↦ by omega
    rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul]
  rw [hprob₁, hprob₂, hdense₁, hdense₂, hdense₃]; ring

omit [DecidableRel G.Adj] in
private lemma prob_verts_sum_le (hp : 3 ≤ p) :
    (p + 1) * (probKptFinset G p w).card ≤
      ((probKptFinset G p w).biUnion EquipartiteSubgraph.verts).card := by
  rw [Finset.card_biUnion probKptFinset_pairwiseDisjoint]
  calc (p + 1) * (probKptFinset G p w).card
      = ∑ _ ∈ probKptFinset G p w, (p + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ H ∈ probKptFinset G p w, H.verts.card :=
        Finset.sum_le_sum fun H _ ↦ by rw [H.card_verts]; omega

private lemma activeDense_verts_sum_le (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2)) :
    (∑ A ∈ activeDenseSets G p w, ((denseNonCoreClasses G p A).card + 2)) ≤
      ((activeDenseSets G p w).biUnion id).card := by
  have hpd : (activeDenseSets G p w : Set (Finset V)).PairwiseDisjoint id :=
    fun _ h₁ _ h₂ hne ↦ dense_disjoint_of_ne hp hb
      (mem_activeDenseSets_iff.mp h₁).1 (mem_activeDenseSets_iff.mp h₂).1 hne
  rw [Finset.card_biUnion hpd]; refine Finset.sum_le_sum fun A hAmem ↦ ?_
  have hA := (mem_activeDenseSets_iff.mp hAmem).1
  have := denseNonCoreClasses_card_add_half_core hp hb hA
  have := (denseCore_even_and_four_le hp hb hA).2
  change (denseNonCoreClasses G p A).card + 2 ≤ A.card; rw [hA.1]; omega

/-- Linear vertex bound on `denseAuxGraph G p w` under `K^p_2`-vertex-induced weights:
`|V(G')| ≤ 2 * |V|`. -/
theorem denseAuxGraph_card_verts_le (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2))
    (hw_ind : IsPartiteVertexInduced G p 2 w) :
    Fintype.card V(denseAuxGraph G p w) ≤ 2 * Fintype.card V := by
  rw [denseAuxGraph_card_verts]
  have hp_le := prob_verts_sum_le (G := G) (w := w) hp
  have hd_le := activeDense_verts_sum_le (w := w) hp hb
  have hdisj : Disjoint ((probKptFinset G p w).biUnion EquipartiteSubgraph.verts)
      ((activeDenseSets G p w).biUnion id) :=
    Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ by
      obtain ⟨H, hH, hvH⟩ := Finset.mem_biUnion.mp hv₁
      obtain ⟨A, hA, hvA⟩ := Finset.mem_biUnion.mp hv₂
      exact Finset.disjoint_left.mp (dense_disjoint_problematic hp hb
        (mem_activeDenseSets_iff.mp hA).1 hw_ind (mem_probKptFinset_iff.mp hH)) hvH hvA
  have hunion : ((probKptFinset G p w).biUnion EquipartiteSubgraph.verts).card +
      ((activeDenseSets G p w).biUnion id).card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans Finset.card_univ.le
  omega

/-- Linear vertex bound on `denseAuxGraph G p w` for arbitrary edge weights `w`:
`|V(G')| ≤ 3 * |V|`. -/
theorem denseAuxGraph_card_verts_le_three_mul (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2)) :
    Fintype.card V(denseAuxGraph G p w) ≤ 3 * Fintype.card V := by
  rw [denseAuxGraph_card_verts]
  have hp_le := (prob_verts_sum_le (G := G) (w := w) hp).trans
    ((Finset.card_le_card (Finset.subset_univ _)).trans Finset.card_univ.le)
  have hd_le := (activeDense_verts_sum_le (w := w) hp hb).trans
    ((Finset.card_le_card (Finset.subset_univ _)).trans Finset.card_univ.le)
  omega

private lemma prob_edges_sum_le (hp : 3 ≤ p) :
    3 * p * (probKptFinset G p w).card ≤
      ((probKptFinset G p w).biUnion fun H ↦ inducedEdges G H.verts).card := by
  have hpd : (probKptFinset G p w : Set (G.EquipartiteSubgraph p 2)).PairwiseDisjoint
      (fun H ↦ inducedEdges G H.verts) :=
    fun _ h₁ _ h₂ hne ↦ disjoint_inducedEdges (probKptFinset_pairwiseDisjoint h₁ h₂ hne)
  rw [Finset.card_biUnion hpd]
  calc 3 * p * (probKptFinset G p w).card
      = ∑ _ ∈ probKptFinset G p w, 3 * p := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ H ∈ probKptFinset G p w, (inducedEdges G H.verts).card :=
        Finset.sum_le_sum fun H _ ↦ by
          have := Finset.card_le_card (edges_subset_inducedEdges H)
          have := H.two_mul_card_edges; have : 2 ≤ p - 1 := by omega
          have : 8 * p ≤ p * 2 * ((p - 1) * 2) := by nlinarith
          omega

private lemma activeDense_edges_sum_le (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2)) :
    (∑ A ∈ activeDenseSets G p w, (3 * (denseNonCoreClasses G p A).card + 4)) ≤
      ((activeDenseSets G p w).biUnion fun A ↦ inducedEdges G A).card := by
  have hpd : (activeDenseSets G p w : Set (Finset V)).PairwiseDisjoint
      (fun A ↦ inducedEdges G A) :=
    fun _ h₁ _ h₂ hne ↦ disjoint_inducedEdges (dense_disjoint_of_ne hp hb
      (mem_activeDenseSets_iff.mp h₁).1 (mem_activeDenseSets_iff.mp h₂).1 hne)
  rw [Finset.card_biUnion hpd]; refine Finset.sum_le_sum fun A hAmem ↦ ?_
  have hA := (mem_activeDenseSets_iff.mp hAmem).1; set H₀ := hA.2.choose
  have hH₀ : H₀.verts = A := hA.2.choose_spec.choose_spec.2.1
  have := Finset.card_le_card (hH₀ ▸ edges_subset_inducedEdges H₀)
  have := H₀.two_mul_card_edges; have : 2 ≤ p - 1 := by omega
  have : 8 * p ≤ p * 2 * ((p - 1) * 2) := by nlinarith
  have := denseNonCoreClasses_card_add_half_core hp hb hA
  have := (denseCore_even_and_four_le hp hb hA).2; omega

/-- Linear edge bound on `denseAuxGraph G p w` for arbitrary edge weights `w`:
`|E(G')| ≤ 3 * |E(G)|`. -/
theorem denseAuxGraph_card_edges_le (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2)) :
    Fintype.card E(denseAuxGraph G p w) ≤ 3 * G.edgeFinset.card := by
  rw [denseAuxGraph_card_edges]
  have hp_le := (prob_edges_sum_le (G := G) (w := w) hp).trans <| Finset.card_le_card <|
    Finset.biUnion_subset.mpr fun H _ ↦ inducedEdges_subset H.verts
  have hd_le := (activeDense_edges_sum_le (w := w) hp hb).trans <| Finset.card_le_card <|
    Finset.biUnion_subset.mpr fun A _ ↦ inducedEdges_subset A
  omega

/-- Linear edge bound on `denseAuxGraph G p w` under `K^p_2`-vertex-induced weights:
`|E(G')| ≤ 2 * |E(G)|`. -/
theorem denseAuxGraph_card_edges_le_two_mul (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2))
    (hw_ind : IsPartiteVertexInduced G p 2 w) :
    Fintype.card E(denseAuxGraph G p w) ≤ 2 * G.edgeFinset.card := by
  rw [denseAuxGraph_card_edges]
  have hp_le := prob_edges_sum_le (G := G) (w := w) hp
  have hd_le := activeDense_edges_sum_le (w := w) hp hb
  have hdisj : Disjoint ((probKptFinset G p w).biUnion fun H ↦ inducedEdges G H.verts)
      ((activeDenseSets G p w).biUnion fun A ↦ inducedEdges G A) :=
    Finset.disjoint_left.mpr fun _ he₁ he₂ ↦ by
      obtain ⟨H, hH, heH⟩ := Finset.mem_biUnion.mp he₁
      obtain ⟨A, hA, heA⟩ := Finset.mem_biUnion.mp he₂
      exact Finset.disjoint_left.mp (disjoint_inducedEdges (dense_disjoint_problematic hp hb
        (mem_activeDenseSets_iff.mp hA).1 hw_ind (mem_probKptFinset_iff.mp hH))) heH heA
  have hunion : ((probKptFinset G p w).biUnion fun H ↦ inducedEdges G H.verts).card +
      ((activeDenseSets G p w).biUnion fun A ↦ inducedEdges G A).card ≤ G.edgeFinset.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.biUnion_subset.mpr fun H _ ↦ inducedEdges_subset H.verts)
      (Finset.biUnion_subset.mpr fun A _ ↦ inducedEdges_subset A))
  omega

private def isOrigIn (N : Finset (Sym2 V)) : DenseEdge G p w → Prop
  | .orig e₀ _ => e₀ ∈ N | _ => False

/-- Owner tag of an edge of `DenseEdge G p w`: `.inl ()` for original edges, `.inr (.inl H)` for
problematic-gadget edges of `H`, and `.inr (.inr A)` for active-dense gadget edges of `A`. -/
@[expose] def denseEdgePart : DenseEdge G p w → Unit ⊕ G.EquipartiteSubgraph p 2 ⊕ Finset V
  | .orig _ _ => .inl ()
  | .probHalf H .. | .probConn H .. => .inr (.inl H)
  | .denseClassHalf A .. | .denseClassConn A ..
  | .denseCenterHalf A .. | .denseCenterConn A .. => .inr (.inr A)

/-- Owner tag of a vertex of `DenseVert G p w`: `none` for original vertices, `some (.inl H)`
for problematic-gadget vertices of `H`, and `some (.inr A)` for active-dense gadget vertices. -/
@[expose] def denseVertPart : DenseVert G p w → Option (G.EquipartiteSubgraph p 2 ⊕ Finset V)
  | .orig _ => none
  | .probSub H .. | .probGlob H _ => some (.inl H)
  | .denseClassSub A .. | .denseCenterSub A _ | .denseGlob A _ => some (.inr A)

/-- `denseEdgePart` on an original edge. -/
@[simp] theorem denseEdgePart_orig {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeFinset) :
    denseEdgePart (p := p) (w := w) (.orig e₀ he₀) = .inl () := rfl

/-- `denseEdgePart` on a problematic-gadget half-edge. -/
@[simp] theorem denseEdgePart_probHalf {H : G.EquipartiteSubgraph p 2}
    (hH : H ∈ probKptFinset G p w) {c : Finset V} (hc : c ∈ H.classes) {v : V} (hv : v ∈ c) :
    denseEdgePart (p := p) (w := w) (.probHalf H hH c hc v hv) = .inr (.inl H) := rfl

/-- `denseEdgePart` on a problematic-gadget connection edge. -/
@[simp] theorem denseEdgePart_probConn {H : G.EquipartiteSubgraph p 2}
    (hH : H ∈ probKptFinset G p w) {c : Finset V} (hc : c ∈ H.classes) :
    denseEdgePart (p := p) (w := w) (.probConn H hH c hc) = .inr (.inl H) := rfl

/-- `denseEdgePart` on an active-dense class half-edge. -/
@[simp] theorem denseEdgePart_denseClassHalf {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    {c : Finset V} (hc : c ∈ denseNonCoreClasses G p A) {v : V} (hv : v ∈ c) :
    denseEdgePart (p := p) (w := w) (.denseClassHalf A hA c hc v hv) = .inr (.inr A) := rfl

/-- `denseEdgePart` on an active-dense class connection edge. -/
@[simp] theorem denseEdgePart_denseClassConn {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    {c : Finset V} (hc : c ∈ denseNonCoreClasses G p A) :
    denseEdgePart (p := p) (w := w) (.denseClassConn A hA c hc) = .inr (.inr A) := rfl

/-- `denseEdgePart` on an active-dense center half-edge. -/
@[simp] theorem denseEdgePart_denseCenterHalf {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    (i : Bool) :
    denseEdgePart (p := p) (w := w) (.denseCenterHalf A hA i) = .inr (.inr A) := rfl

/-- `denseEdgePart` on an active-dense center connection edge. -/
@[simp] theorem denseEdgePart_denseCenterConn {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    (i : Bool) :
    denseEdgePart (p := p) (w := w) (.denseCenterConn A hA i) = .inr (.inr A) := rfl

private lemma denseEdgePart_of_denseVertPart {e : DenseEdge G p w} {x : DenseVert G p w}
    (hx : x ∈ denseEdgeEnds e) {t : G.EquipartiteSubgraph p 2 ⊕ Finset V}
    (ht : denseVertPart x = some t) : denseEdgePart e = .inr t := by
  cases e with
  | orig e₀ _ => obtain ⟨_, _, rfl⟩ := Sym2.mem_map.mp hx; cases ht
  | _ => rcases Sym2.mem_iff.mp hx with rfl | rfl <;> cases ht <;> rfl

/-- Lift of an original edge subset `N` to `Finset E(denseAuxGraph G p w)`. -/
noncomputable def liftOrigEdges (N : Finset (Sym2 V)) : Finset E(denseAuxGraph G p w) :=
  @Finset.filter _ (fun e : E(denseAuxGraph G p w) ↦ isOrigIn N e.1) (Classical.decPred _) univ

/-- Projection of `M' : Finset E(denseAuxGraph G p w)` onto original edges in `G.edgeFinset`. -/
noncomputable def origEdgesOf (M' : Finset E(denseAuxGraph G p w)) : Finset (Sym2 V) :=
  @Finset.filter _ (fun e₀ ↦ ∃ he₀ : e₀ ∈ G.edgeFinset, denseEdgeMk (.orig e₀ he₀) ∈ M')
    (Classical.decPred _) G.edgeFinset

/-- All edges of `denseAuxGraph G p w` belonging to the problematic gadget of `H`. -/
noncomputable def probGadgetAll (H : G.EquipartiteSubgraph p 2) :
    Finset E(denseAuxGraph G p w) :=
  @Finset.filter _ (fun e : E(denseAuxGraph G p w) ↦ denseEdgePart e.1 = .inr (.inl H))
    (Classical.decPred _) univ

/-- All edges of `denseAuxGraph G p w` belonging to the active-dense gadget of `A`. -/
noncomputable def denseGadgetAll (A : Finset V) : Finset E(denseAuxGraph G p w) :=
  @Finset.filter _ (fun e : E(denseAuxGraph G p w) ↦ denseEdgePart e.1 = .inr (.inr A))
    (Classical.decPred _) univ

private lemma mem_liftOrigEdges {N : Finset (Sym2 V)} {e : E(denseAuxGraph G p w)} :
    e ∈ liftOrigEdges (G := G) (p := p) (w := w) N ↔ isOrigIn N e.1 := by
  unfold liftOrigEdges; rw [@Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨mem_univ _, h⟩⟩

/-- Membership characterization for `probGadgetAll`. -/
@[simp] theorem mem_probGadgetAll {H : G.EquipartiteSubgraph p 2}
    {e : E(denseAuxGraph G p w)} :
    e ∈ probGadgetAll (G := G) (p := p) (w := w) H ↔ denseEdgePart e.1 = .inr (.inl H) := by
  unfold probGadgetAll; rw [@Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨mem_univ _, h⟩⟩

/-- Membership characterization for `denseGadgetAll`. -/
@[simp] theorem mem_denseGadgetAll {A : Finset V} {e : E(denseAuxGraph G p w)} :
    e ∈ denseGadgetAll (G := G) (p := p) (w := w) A ↔ denseEdgePart e.1 = .inr (.inr A) := by
  unfold denseGadgetAll; rw [@Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨mem_univ _, h⟩⟩

private lemma denseEdgePart_of_mem_liftOrigEdges {N : Finset (Sym2 V)}
    {e : E(denseAuxGraph G p w)} (he : e ∈ liftOrigEdges N) : denseEdgePart e.1 = .inl () := by
  obtain ⟨e₁, _⟩ := e; have h := mem_liftOrigEdges.mp he
  cases e₁ <;> [rfl; nomatch h; nomatch h; nomatch h; nomatch h; nomatch h; nomatch h]

/-- `origEdgesOf M'` is contained in `G.edgeFinset`. -/
theorem origEdgesOf_subset (M' : Finset E(denseAuxGraph G p w)) :
    origEdgesOf M' ⊆ G.edgeFinset := fun _ he₀ ↦ by
  unfold origEdgesOf at he₀; rw [@Finset.mem_filter] at he₀; exact he₀.1

/-- Membership characterization for `origEdgesOf M'` on edges of `G`. -/
theorem mem_origEdgesOf_iff {M' : Finset E(denseAuxGraph G p w)}
    {e₀ : Sym2 V} (he₀ : e₀ ∈ G.edgeFinset) :
    e₀ ∈ origEdgesOf M' ↔ denseEdgeMk (.orig e₀ he₀) ∈ M' := by
  unfold origEdgesOf; rw [@Finset.mem_filter]; exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨he₀, he₀, h⟩⟩

private lemma liftOrigEdges_eq_image {N : Finset (Sym2 V)} (hN : N ⊆ G.edgeFinset) :
    liftOrigEdges (G := G) (p := p) (w := w) N =
      N.attach.image (fun x ↦ denseEdgeMk (.orig x.1 (hN x.2))) := by
  ext ⟨e₁, _⟩; simp only [mem_liftOrigEdges, Finset.mem_image, Finset.mem_attach, true_and]
  cases e₁ with
  | orig e₀ _ => exact ⟨fun h ↦ ⟨⟨e₀, h⟩, rfl⟩,
      fun ⟨⟨_, h⟩, heq⟩ ↦ (DenseEdge.orig.inj (Subtype.mk.inj heq)) ▸ h⟩
  | _ => simp only [isOrigIn, false_iff]; rintro ⟨_, h⟩; cases h

/-- `liftOrigEdges N` has cardinality `N.card` when `N ⊆ G.edgeFinset`. -/
theorem liftOrigEdges_card {N : Finset (Sym2 V)} (hN : N ⊆ G.edgeFinset) :
    (liftOrigEdges (G := G) (p := p) (w := w) N).card = N.card := by
  rw [liftOrigEdges_eq_image hN, Finset.card_image_of_injective, Finset.card_attach]
  exact fun _ _ hab ↦ Subtype.ext (DenseEdge.orig.inj (Subtype.mk.inj hab))

/-- `liftOrigEdges N` has `denseWeight`-sum equal to `edgeSetWeight w N` when
`N ⊆ G.edgeFinset`. -/
theorem liftOrigEdges_weight {N : Finset (Sym2 V)} (hN : N ⊆ G.edgeFinset) :
    (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (liftOrigEdges N) =
      SimpleGraph.edgeSetWeight w N := by
  rw [liftOrigEdges_eq_image hN, Graph.edgeWeightSum_def, Finset.sum_image,
    SimpleGraph.edgeSetWeight_def, ← Finset.sum_attach N]
  · rfl
  · exact fun _ _ _ _ hab ↦ Subtype.ext (DenseEdge.orig.inj (Subtype.mk.inj hab))

/-- `edgeIncCard` of an injective image on `denseAuxGraph G p w`. -/
theorem edgeIncCard_image_denseEdge {α : Type*} {s : Finset α}
    {f : α → E(denseAuxGraph G p w)} (hf : Function.Injective f) (x : DenseVert G p w)
    [DecidablePred fun a ↦ x ∈ denseEdgeEnds (f a).1] :
    (denseAuxGraph G p w).edgeIncCard (s.image f) (denseVertMk x) =
      (s.filter fun a ↦ x ∈ denseEdgeEnds (f a).1).card := by
  classical
  rw [Graph.edgeIncCard_def, Finset.filter_image, Finset.card_image_of_injective _ hf]
  congr 1; ext a; simp [denseAuxGraph_inc_iff]

/-- `edgeIncCard` of `liftOrigEdges N` at `.orig v` equals `SimpleGraph.edgeDegree N v`. -/
theorem liftOrigEdges_edgeIncCard_orig {N : Finset (Sym2 V)}
    (hN : N ⊆ G.edgeFinset) (v : V) :
    (denseAuxGraph G p w).edgeIncCard (liftOrigEdges N) (denseVertMk (.orig v)) =
      SimpleGraph.edgeDegree N v := by
  classical
  rw [liftOrigEdges_eq_image hN, edgeIncCard_image_denseEdge
    (f := fun x : ↥N ↦ denseEdgeMk (.orig x.1 (hN x.2)))
    (fun _ _ hab ↦ Subtype.ext (DenseEdge.orig.inj (Subtype.mk.inj hab))),
    SimpleGraph.edgeDegree_def]
  exact Finset.card_bij (fun a _ ↦ a.1)
    (fun a ha ↦ Finset.mem_filter.mpr
      ⟨a.2, by simpa [denseEdgeEnds] using (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ let ⟨heN, hve⟩ := Finset.mem_filter.mp he
      ⟨⟨e, heN⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_attach _ _, by simpa [denseEdgeEnds] using hve⟩, rfl⟩)

/-- `edgeIncCard` vanishes when no edge of `F` contains `x` in `denseEdgeEnds`. -/
theorem edgeIncCard_eq_zero_of_forall {F : Finset E(denseAuxGraph G p w)}
    {x : DenseVert G p w} (h : ∀ e ∈ F, x ∉ denseEdgeEnds e.1) :
    (denseAuxGraph G p w).edgeIncCard F (denseVertMk x) = 0 := by
  classical
  rw [Graph.edgeIncCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun e he hinc ↦ h e he ((denseAuxGraph_inc_iff e.1 x).mp hinc)

private lemma edgeIncCard_eq_zero_of_denseVertPart {F : Finset E(denseAuxGraph G p w)}
    {x : DenseVert G p w} {t : G.EquipartiteSubgraph p 2 ⊕ Finset V}
    (hx : denseVertPart x = some t) (hF : ∀ e ∈ F, denseEdgePart e.1 ≠ .inr t) :
    (denseAuxGraph G p w).edgeIncCard F (denseVertMk x) = 0 :=
  edgeIncCard_eq_zero_of_forall fun e he hmem ↦ hF e he (denseEdgePart_of_denseVertPart hmem hx)

/-- `edgeIncCard` after inserting `denseEdgeMk e` not already in `M`. -/
theorem edgeIncCard_insert_denseEdgeMk {M : Finset E(denseAuxGraph G p w)} {e : DenseEdge G p w}
    (he : denseEdgeMk e ∉ M) (x : DenseVert G p w) [Decidable (x ∈ denseEdgeEnds e)] :
    (denseAuxGraph G p w).edgeIncCard (insert (denseEdgeMk e) M) (denseVertMk x) =
      (denseAuxGraph G p w).edgeIncCard M (denseVertMk x) +
        if x ∈ denseEdgeEnds e then 1 else 0 := by
  classical
  rw [Graph.edgeIncCard_insert_of_notMem he]
  exact congrArg _ (if_congr (denseAuxGraph_inc_iff e x) rfl rfl)

private lemma edgeIncCard_biUnion_disjoint {ι : Type*} {s : Finset ι}
    {f : ι → Finset E(denseAuxGraph G p w)} (hd : (s : Set ι).PairwiseDisjoint f)
    (x : V(denseAuxGraph G p w)) : (denseAuxGraph G p w).edgeIncCard (s.biUnion f) x =
      ∑ i ∈ s, (denseAuxGraph G p w).edgeIncCard (f i) x := by
  classical
  simp only [Graph.edgeIncCard_def, Finset.filter_biUnion]
  exact Finset.card_biUnion fun _ hi _ hj hne ↦
    (hd hi hj hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Assembly of an edge subset of `denseAuxGraph G p w` from original edges `E₀`,
problematic-gadget slices `Fp`, and active-dense gadget slices `Fd`. -/
noncomputable def combDenseEdges (E₀ : Finset (Sym2 V))
    (Fp : G.EquipartiteSubgraph p 2 → Finset E(denseAuxGraph G p w))
    (Fd : Finset V → Finset E(denseAuxGraph G p w)) : Finset E(denseAuxGraph G p w) :=
  liftOrigEdges E₀ ∪ (probKptFinset G p w).biUnion Fp ∪ (activeDenseSets G p w).biUnion Fd

/-- Canonical partition of any `M' : Finset E(denseAuxGraph G p w)` into `origEdgesOf M'` and its
per-gadget intersections. -/
theorem denseMatching_partition_eq (M' : Finset E(denseAuxGraph G p w)) :
    M' = combDenseEdges (origEdgesOf M')
      (fun H ↦ M' ∩ probGadgetAll H) (fun A ↦ M' ∩ denseGadgetAll A) := by
  ext ⟨e₁, _⟩
  simp only [combDenseEdges, Finset.mem_union, mem_liftOrigEdges, Finset.mem_biUnion,
    Finset.mem_inter, mem_probGadgetAll, mem_denseGadgetAll]
  cases e₁ with
  | orig e₀ he₀ =>
    simp only [isOrigIn, denseEdgePart, reduceCtorEq, and_false, exists_false, or_false]
    exact (mem_origEdgesOf_iff he₀).symm
  | probHalf H hH _ _ _ _ | probConn H hH _ _ =>
    simp only [isOrigIn, denseEdgePart, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_or,
      and_false, exists_false, or_false]
    exact ⟨fun h ↦ ⟨H, hH, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  | denseClassHalf A hA _ _ _ _ | denseClassConn A hA _ _
  | denseCenterHalf A hA _ | denseCenterConn A hA _ =>
    simp only [isOrigIn, denseEdgePart, Sum.inr.injEq, reduceCtorEq, false_or, and_false,
      exists_false]
    exact ⟨fun h ↦ ⟨A, hA, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩

private lemma combDenseEdges_disjoint_parts (E₀ : Finset (Sym2 V))
    {Fp : G.EquipartiteSubgraph p 2 → Finset E(denseAuxGraph G p w)}
    {Fd : Finset V → Finset E(denseAuxGraph G p w)}
    (hFp : ∀ H ∈ probKptFinset G p w, Fp H ⊆ probGadgetAll H)
    (hFd : ∀ A ∈ activeDenseSets G p w, Fd A ⊆ denseGadgetAll A) :
    ((probKptFinset G p w : Set _).PairwiseDisjoint Fp) ∧
    ((activeDenseSets G p w : Set _).PairwiseDisjoint Fd) ∧
    Disjoint (liftOrigEdges E₀) ((probKptFinset G p w).biUnion Fp) ∧
    Disjoint (liftOrigEdges E₀ ∪ (probKptFinset G p w).biUnion Fp)
      ((activeDenseSets G p w).biUnion Fd) := by
  refine ⟨fun _ h₁ _ h₂ hne ↦ Finset.disjoint_left.mpr fun _ a b ↦ hne <| Sum.inl.inj <|
      Sum.inr.inj <| (mem_probGadgetAll.mp (hFp _ h₁ a)).symm.trans
        (mem_probGadgetAll.mp (hFp _ h₂ b)),
    fun _ h₁ _ h₂ hne ↦ Finset.disjoint_left.mpr fun _ a b ↦ hne <| Sum.inr.inj <|
      Sum.inr.inj <| (mem_denseGadgetAll.mp (hFd _ h₁ a)).symm.trans
        (mem_denseGadgetAll.mp (hFd _ h₂ b)),
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ ?_,
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun _ h1 h2 ↦ ?_,
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ ?_⟩⟩
  · obtain ⟨H, hH, heH⟩ := Finset.mem_biUnion.mp h2
    exact nomatch (denseEdgePart_of_mem_liftOrigEdges h1).symm.trans
      (mem_probGadgetAll.mp (hFp H hH heH))
  · obtain ⟨A, hA, heA⟩ := Finset.mem_biUnion.mp h2
    exact nomatch (denseEdgePart_of_mem_liftOrigEdges h1).symm.trans
      (mem_denseGadgetAll.mp (hFd A hA heA))
  · obtain ⟨H, hH, heH⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨A, hA, heA⟩ := Finset.mem_biUnion.mp h2
    exact nomatch (mem_probGadgetAll.mp (hFp H hH heH)).symm.trans
      (mem_denseGadgetAll.mp (hFd A hA heA))

/-- Cardinality decomposition of `combDenseEdges E₀ Fp Fd`. -/
theorem combDenseEdges_card {E₀ : Finset (Sym2 V)} (hE₀ : E₀ ⊆ G.edgeFinset)
    {Fp : G.EquipartiteSubgraph p 2 → Finset E(denseAuxGraph G p w)}
    {Fd : Finset V → Finset E(denseAuxGraph G p w)}
    (hFp : ∀ H ∈ probKptFinset G p w, Fp H ⊆ probGadgetAll H)
    (hFd : ∀ A ∈ activeDenseSets G p w, Fd A ⊆ denseGadgetAll A) :
    (combDenseEdges E₀ Fp Fd).card = E₀.card + (∑ H ∈ probKptFinset G p w, (Fp H).card) +
      (∑ A ∈ activeDenseSets G p w, (Fd A).card) := by
  obtain ⟨hpdP, hpdD, hd1, hd2⟩ := combDenseEdges_disjoint_parts E₀ hFp hFd
  rw [combDenseEdges, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    liftOrigEdges_card hE₀, Finset.card_biUnion hpdP, Finset.card_biUnion hpdD]

/-- Edge-weight decomposition of `combDenseEdges E₀ Fp Fd`. -/
theorem combDenseEdges_weight {E₀ : Finset (Sym2 V)} (hE₀ : E₀ ⊆ G.edgeFinset)
    {Fp : G.EquipartiteSubgraph p 2 → Finset E(denseAuxGraph G p w)}
    {Fd : Finset V → Finset E(denseAuxGraph G p w)}
    (hFp : ∀ H ∈ probKptFinset G p w, Fp H ⊆ probGadgetAll H)
    (hFd : ∀ A ∈ activeDenseSets G p w, Fd A ⊆ denseGadgetAll A) :
    (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (combDenseEdges E₀ Fp Fd) =
      SimpleGraph.edgeSetWeight w E₀ +
      (∑ H ∈ probKptFinset G p w,
        (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (Fp H)) +
      (∑ A ∈ activeDenseSets G p w,
        (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (Fd A)) := by
  obtain ⟨hpdP, hpdD, hd1, hd2⟩ := combDenseEdges_disjoint_parts E₀ hFp hFd
  rw [combDenseEdges, Graph.edgeWeightSum_union_of_disjoint _ hd2,
    Graph.edgeWeightSum_union_of_disjoint _ hd1, liftOrigEdges_weight hE₀]
  simp only [Graph.edgeWeightSum_def, Finset.sum_biUnion hpdP, Finset.sum_biUnion hpdD]

/-- Incidence-degree decomposition of `combDenseEdges E₀ Fp Fd`. -/
theorem combDenseEdges_edgeIncCard {E₀ : Finset (Sym2 V)}
    {Fp : G.EquipartiteSubgraph p 2 → Finset E(denseAuxGraph G p w)}
    {Fd : Finset V → Finset E(denseAuxGraph G p w)}
    (hFp : ∀ H ∈ probKptFinset G p w, Fp H ⊆ probGadgetAll H)
    (hFd : ∀ A ∈ activeDenseSets G p w, Fd A ⊆ denseGadgetAll A) (x : V(denseAuxGraph G p w)) :
    (denseAuxGraph G p w).edgeIncCard (combDenseEdges E₀ Fp Fd) x =
      (denseAuxGraph G p w).edgeIncCard (liftOrigEdges E₀) x +
      (∑ H ∈ probKptFinset G p w, (denseAuxGraph G p w).edgeIncCard (Fp H) x) +
      (∑ A ∈ activeDenseSets G p w, (denseAuxGraph G p w).edgeIncCard (Fd A) x) := by
  obtain ⟨hpdP, hpdD, hd1, hd2⟩ := combDenseEdges_disjoint_parts E₀ hFp hFd
  rw [combDenseEdges, Graph.edgeIncCard_union_of_disjoint hd2,
    Graph.edgeIncCard_union_of_disjoint hd1, edgeIncCard_biUnion_disjoint hpdP,
    edgeIncCard_biUnion_disjoint hpdD]

/-- Incidence degree of `combDenseEdges E₀ Fp Fd` at a gadget vertex of `H`. -/
theorem combDenseEdges_edgeIncCard_inl {E₀ : Finset (Sym2 V)}
    {Fp : G.EquipartiteSubgraph p 2 → Finset E(denseAuxGraph G p w)}
    {Fd : Finset V → Finset E(denseAuxGraph G p w)}
    (hFp : ∀ H ∈ probKptFinset G p w, Fp H ⊆ probGadgetAll H)
    (hFd : ∀ A ∈ activeDenseSets G p w, Fd A ⊆ denseGadgetAll A)
    {H : G.EquipartiteSubgraph p 2} (hH : H ∈ probKptFinset G p w)
    {x : DenseVert G p w} (hx : denseVertPart x = some (.inl H)) :
    (denseAuxGraph G p w).edgeIncCard (combDenseEdges E₀ Fp Fd) (denseVertMk x) =
      (denseAuxGraph G p w).edgeIncCard (Fp H) (denseVertMk x) := by
  have h1 := edgeIncCard_eq_zero_of_denseVertPart (F := liftOrigEdges E₀) hx fun _ h e ↦
    nomatch (denseEdgePart_of_mem_liftOrigEdges h).symm.trans e
  have h2 := Finset.sum_eq_single H (fun H' hH' hne ↦ edgeIncCard_eq_zero_of_denseVertPart hx fun
    _ h e ↦ hne (Sum.inl.inj (Sum.inr.inj ((mem_probGadgetAll.mp (hFp H' hH' h)).symm.trans e))))
    (fun h ↦ absurd hH h)
  have h3 := Finset.sum_eq_zero fun A hA ↦ edgeIncCard_eq_zero_of_denseVertPart (F := Fd A) hx
    fun _ h e ↦ nomatch (mem_denseGadgetAll.mp (hFd A hA h)).symm.trans e
  rw [combDenseEdges_edgeIncCard hFp hFd, h1, h2, h3]; omega

/-- Incidence degree of `combDenseEdges E₀ Fp Fd` at an active-dense gadget vertex of `A`. -/
theorem combDenseEdges_edgeIncCard_inr {E₀ : Finset (Sym2 V)}
    {Fp : G.EquipartiteSubgraph p 2 → Finset E(denseAuxGraph G p w)}
    {Fd : Finset V → Finset E(denseAuxGraph G p w)}
    (hFp : ∀ H ∈ probKptFinset G p w, Fp H ⊆ probGadgetAll H)
    (hFd : ∀ A ∈ activeDenseSets G p w, Fd A ⊆ denseGadgetAll A)
    {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    {x : DenseVert G p w} (hx : denseVertPart x = some (.inr A)) :
    (denseAuxGraph G p w).edgeIncCard (combDenseEdges E₀ Fp Fd) (denseVertMk x) =
      (denseAuxGraph G p w).edgeIncCard (Fd A) (denseVertMk x) := by
  have h1 := edgeIncCard_eq_zero_of_denseVertPart (F := liftOrigEdges E₀) hx fun _ h e ↦
    nomatch (denseEdgePart_of_mem_liftOrigEdges h).symm.trans e
  have h2 := Finset.sum_eq_zero fun H hH ↦ edgeIncCard_eq_zero_of_denseVertPart (F := Fp H) hx
    fun _ h e ↦ nomatch (mem_probGadgetAll.mp (hFp H hH h)).symm.trans e
  have h3 := Finset.sum_eq_single A (fun A' hA' hne ↦ edgeIncCard_eq_zero_of_denseVertPart hx fun
    _ h e ↦ hne (Sum.inr.inj (Sum.inr.inj ((mem_denseGadgetAll.mp (hFd A' hA' h)).symm.trans e))))
    (fun h ↦ absurd hA h)
  rw [combDenseEdges_edgeIncCard hFp hFd, h1, h2, h3]; omega

/-- Criterion for `combDenseEdges E₀ Fp Fd` to be an `(l, b)`-matching of `denseAuxGraph G p w`.
-/
theorem combDenseEdges_isIntervalMatching {E₀ : Finset (Sym2 V)} (hE₀ : E₀ ⊆ G.edgeFinset)
    {Fp : G.EquipartiteSubgraph p 2 → Finset E(denseAuxGraph G p w)}
    {Fd : Finset V → Finset E(denseAuxGraph G p w)}
    (hFp : ∀ H (hH : H ∈ probKptFinset G p w), Fp H ⊆ probGadgetAll H ∧
      (∀ (c) (hc : c ∈ H.classes),
        (denseAuxGraph G p w).edgeIncCard (Fp H) (denseVertMk (.probSub H hH c hc)) = 1) ∧
      (denseAuxGraph G p w).edgeIncCard (Fp H) (denseVertMk (.probGlob H hH)) = p - 2)
    (hFd : ∀ A (hA : A ∈ activeDenseSets G p w), Fd A ⊆ denseGadgetAll A ∧
      (∀ (c) (hc : c ∈ denseNonCoreClasses G p A),
        (denseAuxGraph G p w).edgeIncCard (Fd A) (denseVertMk (.denseClassSub A hA c hc)) = 1) ∧
      (denseAuxGraph G p w).edgeIncCard (Fd A) (denseVertMk (.denseCenterSub A hA)) = 2 ∧
      (denseAuxGraph G p w).edgeIncCard (Fd A) (denseVertMk (.denseGlob A hA)) =
        (denseNonCoreClasses G p A).card)
    (horig : ∀ v : V,
      let deg := SimpleGraph.edgeDegree E₀ v +
        (∑ H ∈ probKptFinset G p w,
          (denseAuxGraph G p w).edgeIncCard (Fp H) (denseVertMk (.orig v))) +
        (∑ A ∈ activeDenseSets G p w,
          (denseAuxGraph G p w).edgeIncCard (Fd A) (denseVertMk (.orig v)))
      origLower G (2 * p - 2) v ≤ deg ∧ deg ≤ origUpper G v) :
    (denseAuxGraph G p w).IsIntervalMatching (denseLower G p w) (denseUpper G p w)
      (combDenseEdges E₀ Fp Fd) := by
  have hFpS : ∀ H ∈ probKptFinset G p w, Fp H ⊆ probGadgetAll H := fun H hH ↦ (hFp H hH).1
  have hFdS : ∀ A ∈ activeDenseSets G p w, Fd A ⊆ denseGadgetAll A := fun A hA ↦ (hFd A hA).1
  rw [Graph.isIntervalMatching_def]; rintro ⟨x, _⟩
  cases x with
  | orig v =>
    rw [combDenseEdges_edgeIncCard hFpS hFdS, liftOrigEdges_edgeIncCard_orig hE₀]; exact horig v
  | probSub H hH c hc =>
    rw [combDenseEdges_edgeIncCard_inl hFpS hFdS hH rfl, (hFp H hH).2.1 c hc]
    exact ⟨le_rfl, le_rfl⟩
  | probGlob H hH =>
    rw [combDenseEdges_edgeIncCard_inl hFpS hFdS hH rfl, (hFp H hH).2.2]; exact ⟨le_rfl, le_rfl⟩
  | denseClassSub A hA c hc =>
    rw [combDenseEdges_edgeIncCard_inr hFpS hFdS hA rfl, (hFd A hA).2.1 c hc]
    exact ⟨le_rfl, le_rfl⟩
  | denseCenterSub A hA =>
    rw [combDenseEdges_edgeIncCard_inr hFpS hFdS hA rfl, (hFd A hA).2.2.1]; exact ⟨le_rfl, le_rfl⟩
  | denseGlob A hA =>
    rw [combDenseEdges_edgeIncCard_inr hFpS hFdS hA rfl, (hFd A hA).2.2.2]; exact ⟨le_rfl, le_rfl⟩

/-- Replacing `R_old ⊆ origEdgesOf M₀` by disjoint `R_new ⊆ G.edgeFinset` preserves the `(l, b)`-
matching property and gives exact cardinality and weight relations. -/
theorem replaceDenseOrig_intervalMatching {M₀ : Finset E(denseAuxGraph G p w)}
    (hM₀ : (denseAuxGraph G p w).IsIntervalMatching (denseLower G p w) (denseUpper G p w) M₀)
    {R_old R_new : Finset (Sym2 V)} (hold : R_old ⊆ origEdgesOf M₀)
    (hnew : R_new ⊆ G.edgeFinset) (hdisj : Disjoint (origEdgesOf M₀ \ R_old) R_new)
    (horig : ∀ v : V,
      let deg := (denseAuxGraph G p w).edgeIncCard M₀ (denseVertMk (.orig v)) -
        SimpleGraph.edgeDegree R_old v + SimpleGraph.edgeDegree R_new v
      origLower G (2 * p - 2) v ≤ deg ∧ deg ≤ origUpper G v) :
    ∃ M₁ : Finset E(denseAuxGraph G p w),
      (denseAuxGraph G p w).IsIntervalMatching (denseLower G p w) (denseUpper G p w) M₁ ∧
      M₁.card + R_old.card = M₀.card + R_new.card ∧
      (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) M₁ +
        SimpleGraph.edgeSetWeight w R_old =
        (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) M₀ +
          SimpleGraph.edgeSetWeight w R_new := by
  set E₀ := origEdgesOf M₀; set E₁ := (E₀ \ R_old) ∪ R_new
  let Fp := fun H ↦ M₀ ∩ probGadgetAll H; let Fd := fun A ↦ M₀ ∩ denseGadgetAll A
  have hFpS : ∀ H ∈ probKptFinset G p w, Fp H ⊆ probGadgetAll H := fun _ _ ↦ inter_subset_right
  have hFdS : ∀ A ∈ activeDenseSets G p w, Fd A ⊆ denseGadgetAll A := fun _ _ ↦ inter_subset_right
  have hE₀ : E₀ ⊆ G.edgeFinset := origEdgesOf_subset M₀
  have hE₁ : E₁ ⊆ G.edgeFinset := union_subset (sdiff_subset.trans hE₀) hnew
  have hM₀_eq : M₀ = combDenseEdges E₀ Fp Fd := denseMatching_partition_eq M₀
  refine ⟨combDenseEdges E₁ Fp Fd, ?_, ?_, ?_⟩
  · rw [Graph.isIntervalMatching_def]; intro z; rw [show z = denseVertMk z.1 from rfl]
    by_cases hzv : ∃ v, z.1 = .orig v
    · obtain ⟨v, hv⟩ := hzv; rw [hv]
      have h0 : (denseAuxGraph G p w).edgeIncCard M₀ (denseVertMk (.orig v)) =
          SimpleGraph.edgeDegree E₀ v +
          (∑ H ∈ probKptFinset G p w,
            (denseAuxGraph G p w).edgeIncCard (Fp H) (denseVertMk (.orig v))) +
          (∑ A ∈ activeDenseSets G p w,
            (denseAuxGraph G p w).edgeIncCard (Fd A) (denseVertMk (.orig v))) := by
        conv_lhs => rw [hM₀_eq]
        rw [combDenseEdges_edgeIncCard hFpS hFdS, liftOrigEdges_edgeIncCard_orig hE₀]
      have h1 : SimpleGraph.edgeDegree E₁ v = SimpleGraph.edgeDegree E₀ v -
          SimpleGraph.edgeDegree R_old v + SimpleGraph.edgeDegree R_new v := by
        rw [edgeDegree_union_disjoint hdisj, SimpleGraph.edgeDegree_sdiff_of_subset hold]
      have hle := edgeDegree_mono hold v; have hbnd := horig v; dsimp only at hbnd
      rw [combDenseEdges_edgeIncCard hFpS hFdS, liftOrigEdges_edgeIncCard_orig hE₁]
      change origLower G (2 * p - 2) v ≤ _ ∧ _ ≤ origUpper G v; omega
    · have hz : ∀ N, (denseAuxGraph G p w).edgeIncCard (liftOrigEdges N) (denseVertMk z.1) = 0 :=
        fun N ↦ edgeIncCard_eq_zero_of_forall fun ⟨e₁, _⟩ he hmem ↦ by
          have h := mem_liftOrigEdges.mp he
          cases e₁ with
          | orig _ _ => obtain ⟨v, _, hvz⟩ := Sym2.mem_map.mp hmem; exact hzv ⟨v, hvz.symm⟩
          | _ => nomatch h
      have hinc : (denseAuxGraph G p w).edgeIncCard (combDenseEdges E₁ Fp Fd) (denseVertMk z.1) =
          (denseAuxGraph G p w).edgeIncCard M₀ (denseVertMk z.1) := by
        conv_rhs => rw [hM₀_eq]
        rw [combDenseEdges_edgeIncCard hFpS hFdS,
          combDenseEdges_edgeIncCard hFpS hFdS, hz E₁, hz E₀]
      rw [hinc]; exact (Graph.isIntervalMatching_def _ _ _ _).mp hM₀ (denseVertMk z.1)
  · conv_rhs => rw [hM₀_eq]
    rw [combDenseEdges_card hE₁ hFpS hFdS, combDenseEdges_card hE₀ hFpS hFdS,
      Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hold]
    have := Finset.card_le_card hold; omega
  · conv_rhs => rw [hM₀_eq]
    rw [combDenseEdges_weight hE₁ hFpS hFdS, combDenseEdges_weight hE₀ hFpS hFdS,
      edgeSetWeight_union_disjoint w hdisj]
    have hsd : SimpleGraph.edgeSetWeight w (E₀ \ R_old) + SimpleGraph.edgeSetWeight w R_old =
        SimpleGraph.edgeSetWeight w E₀ := by
      simp only [SimpleGraph.edgeSetWeight_def, Finset.sum_sdiff hold]
    linarith

end DenseAuxGraph

end Papers.arxiv_2405_00429
