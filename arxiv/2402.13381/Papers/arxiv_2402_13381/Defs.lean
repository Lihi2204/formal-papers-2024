module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nithin Govindarajan, Shivkumar
   Chandrasekaran, Patrick Dewilde, "Tree Quasi-separable Matrices: A Simultaneous
   Generalization of Sequentially and Hierarchically Semiseparable Representations",
   arXiv:2402.13381 (staged source: arXiv:2402.13381v2), https://arxiv.org/abs/2402.13381,
   DOI: https://doi.org/10.1137/24m1682348. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BlockSparse
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import PaperLib.LinearAlgebra.Matrix.BlockTriangularRank

/-!
# Tree Semi-Separable Matrices: Tree Graphs, Hankel Blocks, and Generators

This module formalizes the graph-theoretic, block-partitioned matrix, Hankel block, and generator
definitions and foundational identities for tree semi-separable (TSS) matrices from Sections 3.1–3.3
and 4.1–4.2 of Govindarajan and Chandrasekaran, *Tree semi-separable matrices: a simultaneous
generalization of sequentially and hierarchically semi-separable representations*
(`arXiv:2402.13381v2`), under standard Lean axioms, using `SimpleGraph.Dart`, `SimpleGraph.IsTree`,
`SimpleGraph.bridgeReachSet`, `Matrix.sigmaBlock`, and `Matrix.ofSigmaBlocks`.

## Main declarations

- **Tree combinatorics & unit Hankel sets**: `kNeighbor`, `mem_kNeighbor_iff_exists_isPath`,
  `treeDepth`, `kNeighbor_succ_eq_empty_iff_treeDepth_le`, `IsUpDart`, `IsDownDart`, `kChildren`,
  `kParent`, `subsingleton_kParent`, `kSiblings`, `siblings`, `sector_eq_biUnion_kChildren`,
  `IsRootedLeaf`, `IsBorderDart`, `borderDartFinset`, `borderDartCount`, `unitHankelFinset`,
  `compl_unitHankelFinset_eq_symm`, `coe_unitHankelFinset_of_isChild_snd`,
  `coe_unitHankelFinset_of_isChild_fst`, `unitHankelFinset_eq_disjUnion`,
  `borderDartFinset_unitHankelFinset`, `borderDartCount_unitHankelFinset`,
  `pathGraph_two_rooted_witness`.
- **Submatrices, Hankel blocks, and TSS generators**: `sigmaBlock_mul`,
  `mulVec_sigma_eq_sum_sigmaBlock`, `sigmaSubmatrix`, `hankelBlock`, `hankelBlock_mul`,
  `unitHankelBlock`, `TSSGenerator`, `TSSGenerator.rankProfile`, `TSSGenerator.walkTransfer`,
  `TSSGenerator.dartPropagator`, `TSSGenerator.walkInput`, `TSSGenerator.evalWalk`,
  `TSSGenerator.toMatrix`, `TSSGenerator.reindexState`, `TSSGenerator.padRankProfile`,
  `TSSGenerator.spinnerB`, `TSSGenerator.spinnerP`, `TSSGenerator.spinnerU`,
  `TSSGenerator.spinnerV`, `TSSGenerator.spinnerW`, `TSSGenerator.spinnerC`,
  `TSSGenerator.spinnerQ`, `IsTSSWithRankProfile`, `IsTSSWithRankProfile.mono`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.13381v2`):
`\label{sec:treegraphs}`, `\label{sec:GIRStss}` (Hankel block and border
edge definitions), and `\label{sec:universality}` (unit Hankel sets and unit Hankel blocks).

## Formalization Notes

None. (Minor typographic normalizations in `arXiv:2402.13381v2` `main.tex`: a rooted leaf has
$\mathcal{C}(i) = \emptyset$, i.e. $\mathcal{D}(i) = \{i\}$; $\mathrm{Trans}^k_{i,j}$ has
dimensions $\rho_{(k,i)} \times \rho_{(j,k)}$ and $\mathrm{V}^k_{i,j}$ ranges over distinct
$i, j \in \mathcal{C}(k)$; and the unit Hankel block induced by $\mathbb{H}_{(i,j)}$ is
$\mathrm{T}\{\bar{\mathbb{H}}_{(i,j)}, \mathbb{H}_{(i,j)}\}$.)
-/

@[expose] public section

namespace Papers.arxiv_2402_13381

/-! ## Section 1. Tree Graphs, Rooted Combinatorics, Border Darts, and Unit Hankel Sets -/

section TreeCombinatorics

open SimpleGraph

section TreeGraphs

variable {V : Type*} {G : SimpleGraph V}

/-- Scoped finiteness instance on `G.Dart` for a finite vertex type `V`. -/
scoped instance instFiniteDart [Finite V] (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective _ Dart.toProd_injective

/-- The `k`-neighbors of vertex `i` in `G` (vertices at graph distance `k` from `i`). -/
def kNeighbor (G : SimpleGraph V) (i : V) (k : ℕ) : Set V := {j : V | G.dist i j = k}
theorem kNeighbor_def (G : SimpleGraph V) (i : V) (k : ℕ) :
    kNeighbor G i k = {j : V | G.dist i j = k} := rfl
@[simp, grind =] theorem mem_kNeighbor_iff {i j : V} {k : ℕ} :
    j ∈ kNeighbor G i k ↔ G.dist i j = k := Iff.rfl
@[simp] theorem kNeighbor_one_eq_neighborSet (G : SimpleGraph V) (i : V) :
    kNeighbor G i 1 = G.neighborSet i := by ext j; simp [dist_eq_one_iff_adj]
@[simp] theorem kNeighbor_zero (hG : G.IsTree) (i : V) : kNeighbor G i 0 = {i} := by
  ext j; simp [hG.connected.dist_eq_zero_iff, eq_comm]

/-- In a tree `G`, `j` is a `k`-neighbor of `i` iff there is a simple path of length `k` from `i`
to `j`. -/
theorem mem_kNeighbor_iff_exists_isPath (hG : G.IsTree) {i j : V} {k : ℕ} :
    j ∈ kNeighbor G i k ↔ ∃ p : G.Walk i j, p.IsPath ∧ p.length = k := by
  rw [mem_kNeighbor_iff]
  refine ⟨fun h ↦ ⟨hG.uniquePath i j, hG.uniquePath_isPath i j,
    (hG.uniquePath_length_eq_dist i j).trans h⟩, fun ⟨p, hp, hlen⟩ ↦ ?_⟩
  rw [← hG.uniquePath_length_eq_dist i j, ← hG.uniquePath_eq_of_isPath hp, hlen]

/-- The depth of a finite graph `G` rooted at `r`, defined as `sup_{i ∈ V} G.dist r i`. -/
noncomputable def treeDepth [Fintype V] (G : SimpleGraph V) (r : V) : ℕ :=
  Finset.univ.sup (G.dist r)
theorem treeDepth_def [Fintype V] (G : SimpleGraph V) (r : V) :
    treeDepth G r = Finset.univ.sup (G.dist r) := rfl

/-- Every vertex lies at distance at most `treeDepth G r` from `r`. -/
theorem dist_le_treeDepth [Fintype V] (G : SimpleGraph V) (r i : V) :
    G.dist r i ≤ treeDepth G r := Finset.le_sup (f := G.dist r) (Finset.mem_univ i)

/-- Every vertex has rooted level `G.vertexLength r i ≤ treeDepth G r`. -/
theorem vertexLength_le_treeDepth [Fintype V] (G : SimpleGraph V) (r i : V) :
    G.vertexLength r i ≤ treeDepth G r := by rw [vertexLength_def]; exact dist_le_treeDepth G r i

@[simp] theorem kNeighbor_treeDepth_succ_eq_empty [Fintype V] (G : SimpleGraph V) (r : V) :
    kNeighbor G r (treeDepth G r + 1) = ∅ := by
  ext j; simp only [mem_kNeighbor_iff, Set.mem_empty_iff_false, iff_false]
  have hle := dist_le_treeDepth G r j; omega

/-- Minimality of `treeDepth G r`: `kNeighbor G r (L + 1) = ∅` iff `treeDepth G r ≤ L`. -/
theorem kNeighbor_succ_eq_empty_iff_treeDepth_le [Fintype V] (G : SimpleGraph V) (r : V)
    (L : ℕ) : kNeighbor G r (L + 1) = ∅ ↔ treeDepth G r ≤ L := by
  classical
  refine ⟨fun hemp ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hlt
    rw [not_le, treeDepth_def, Finset.lt_sup_iff] at hlt
    obtain ⟨v, -, hv⟩ := hlt
    have hreach : G.Reachable r v := by
      by_contra hnr; have h0 := dist_eq_zero_of_not_reachable hnr; omega
    obtain ⟨p, -, hp_len⟩ := hreach.exists_path_of_dist
    have hne_step : ∀ u : V, G.dist r u ≠ L + 1 := fun u hu ↦ by
      have hmem : u ∈ kNeighbor G r (L + 1) := hu
      rw [hemp] at hmem; exact hmem
    have hbound : ∀ n ≤ p.length, G.dist r (p.getVert n) ≤ L := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hadj : G.Adj (p.getVert n) (p.getVert (n + 1)) := p.adj_getVert_succ (by omega)
        have hrn : G.Reachable r (p.getVert n) :=
          (p.takeUntil (p.getVert n) (p.getVert_mem_support n)).reachable
        obtain ⟨q, -, hq⟩ := hrn.exists_path_of_dist
        have hd_succ : G.dist r (p.getVert (n + 1)) ≤ G.dist r (p.getVert n) + 1 := by
          calc G.dist r (p.getVert (n + 1)) ≤ (q.concat hadj).length := dist_le _
            _ = G.dist r (p.getVert n) + 1 := by rw [Walk.length_concat, hq]
        have hn_le := ih (by omega); have hne_succ := hne_step (p.getVert (n + 1)); omega
    have hv_le : G.dist r v ≤ L := by simpa using hbound p.length le_rfl
    omega
  · ext j; simp only [mem_kNeighbor_iff, Set.mem_empty_iff_false, iff_false]
    have hj := dist_le_treeDepth G r j; omega

/-- A dart `d` is an *up-dart* relative to root `r` if
`G.vertexLength r d.fst + 1 = G.vertexLength r d.snd`. -/
def IsUpDart (G : SimpleGraph V) (r : V) (d : G.Dart) : Prop :=
  G.vertexLength r d.fst + 1 = G.vertexLength r d.snd
theorem isUpDart_def (G : SimpleGraph V) (r : V) (d : G.Dart) :
    IsUpDart G r d = (G.vertexLength r d.fst + 1 = G.vertexLength r d.snd) := rfl
@[simp, grind =] theorem isUpDart_iff {r : V} {d : G.Dart} :
    IsUpDart G r d ↔ G.vertexLength r d.fst + 1 = G.vertexLength r d.snd := Iff.rfl

/-- A dart `d` is a *down-dart* relative to root `r` if
`G.vertexLength r d.fst = G.vertexLength r d.snd + 1`. -/
def IsDownDart (G : SimpleGraph V) (r : V) (d : G.Dart) : Prop :=
  G.vertexLength r d.fst = G.vertexLength r d.snd + 1
theorem isDownDart_def (G : SimpleGraph V) (r : V) (d : G.Dart) :
    IsDownDart G r d = (G.vertexLength r d.fst = G.vertexLength r d.snd + 1) := rfl
@[simp, grind =] theorem isDownDart_iff {r : V} {d : G.Dart} :
    IsDownDart G r d ↔ G.vertexLength r d.fst = G.vertexLength r d.snd + 1 := Iff.rfl

/-- Reversing a dart swaps up-darts and down-darts. -/
theorem isDownDart_symm_iff {r : V} {d : G.Dart} :
    IsDownDart G r d.symm ↔ IsUpDart G r d := by cases d; simp [eq_comm]

theorem isUpDart_symm_iff {r : V} {d : G.Dart} :
    IsUpDart G r d.symm ↔ IsDownDart G r d := by cases d; simp [eq_comm]

/-- In `(G, r)`, `d` is an up-dart iff `d.snd` is a child of `d.fst`. -/
theorem isUpDart_iff_isChild (hG : G.IsTree) {r : V} {d : G.Dart} :
    IsUpDart G r d ↔ hG.IsChild r d.fst d.snd := by
  rw [isUpDart_iff, vertexLength_def, vertexLength_def, hG.isChild_iff_adj_and_dist_eq]
  exact ⟨fun h ↦ ⟨d.adj, h.symm⟩, fun h ↦ h.2.symm⟩

/-- In `(G, r)`, `d` is a down-dart iff `d.fst` is a child of `d.snd`. -/
theorem isDownDart_iff_isChild (hG : G.IsTree) {r : V} {d : G.Dart} :
    IsDownDart G r d ↔ hG.IsChild r d.snd d.fst := by
  rw [isDownDart_iff, vertexLength_def, vertexLength_def, hG.isChild_iff_adj_and_dist_eq]
  exact ⟨fun h ↦ ⟨d.adj.symm, h⟩, fun h ↦ h.2⟩

/-- Every dart of a rooted tree is either an up-dart or a down-dart. -/
theorem isUpDart_or_isDownDart (hG : G.IsTree) (r : V) (d : G.Dart) :
    IsUpDart G r d ∨ IsDownDart G r d := by
  rw [isUpDart_iff_isChild hG, isDownDart_iff_isChild hG]
  exact (hG.adj_iff_isChild_or_isChild (o := r)).mp d.adj

/-- No dart is simultaneously an up-dart and a down-dart. -/
theorem not_isUpDart_and_isDownDart (_hG : G.IsTree) (r : V) (d : G.Dart) :
    ¬ (IsUpDart G r d ∧ IsDownDart G r d) := by rw [isUpDart_iff, isDownDart_iff]; omega

/-- The `k`-children of `i` in `(G, r)`: descendants of `i` at distance `k` from `i`. -/
def kChildren (hG : G.IsTree) (r i : V) (k : ℕ) : Set V :=
  {j : V | hG.IsAncestor r i j ∧ G.dist i j = k}
theorem kChildren_def (hG : G.IsTree) (r i : V) (k : ℕ) :
    kChildren hG r i k = {j : V | hG.IsAncestor r i j ∧ G.dist i j = k} := rfl
@[simp, grind =] theorem mem_kChildren_iff (hG : G.IsTree) {r i j : V} {k : ℕ} :
    j ∈ kChildren hG r i k ↔ hG.IsAncestor r i j ∧ G.dist i j = k := Iff.rfl
@[simp] theorem kChildren_zero (hG : G.IsTree) (r i : V) : kChildren hG r i 0 = {i} := by
  ext j; simp only [mem_kChildren_iff, hG.connected.dist_eq_zero_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ hG.isAncestor_refl r i, h.symm⟩⟩
@[simp] theorem kChildren_one_eq_children (hG : G.IsTree) (r i : V) :
    kChildren hG r i 1 = hG.children r i := by
  ext j; simp [IsTree.isChild_def, dist_eq_one_iff_adj, and_comm]

/-- The `k`-parents of `i` in `(G, r)`: ancestors of `i` at distance `k` from `i`. -/
def kParent (hG : G.IsTree) (r i : V) (k : ℕ) : Set V :=
  {w : V | hG.IsAncestor r w i ∧ G.dist w i = k}
theorem kParent_def (hG : G.IsTree) (r i : V) (k : ℕ) :
    kParent hG r i k = {w : V | hG.IsAncestor r w i ∧ G.dist w i = k} := rfl
@[simp, grind =] theorem mem_kParent_iff (hG : G.IsTree) {r i w : V} {k : ℕ} :
    w ∈ kParent hG r i k ↔ hG.IsAncestor r w i ∧ G.dist w i = k := Iff.rfl

/-- Every vertex in a rooted tree has at most one `k`-parent. -/
theorem subsingleton_kParent (hG : G.IsTree) (r i : V) (k : ℕ) :
    (kParent hG r i k).Subsingleton := by
  rintro w₁ ⟨ha₁, hd₁⟩ w₂ ⟨ha₂, hd₂⟩
  have hsum₁ := hG.isAncestor_iff_dist_add_dist_eq.mp ha₁
  have hsum₂ := hG.isAncestor_iff_dist_add_dist_eq.mp ha₂
  have hdist_eq : G.dist r w₁ = G.dist r w₂ := by omega
  have happ₁ := hG.uniquePath_append_of_mem_support ((hG.isAncestor_def r w₁ i).mp ha₁)
  have happ₂ := hG.uniquePath_append_of_mem_support ((hG.isAncestor_def r w₂ i).mp ha₂)
  have hv₁ : (hG.uniquePath r i).getVert (G.dist r w₁) = w₁ := by
    rw [← happ₁, Walk.getVert_append]; simp [hG.uniquePath_length_eq_dist r w₁]
  have hv₂ : (hG.uniquePath r i).getVert (G.dist r w₂) = w₂ := by
    rw [← happ₂, Walk.getVert_append]; simp [hG.uniquePath_length_eq_dist r w₂]
  rw [← hv₁, ← hv₂, hdist_eq]

/-- Membership in `kParent hG r i 1` is equivalent to `i ≠ r ∧ hG.treeParent r i = w`. -/
theorem mem_kParent_one_iff (hG : G.IsTree) {r i w : V} :
    w ∈ kParent hG r i 1 ↔ i ≠ r ∧ hG.treeParent r i = w := by
  rw [mem_kParent_iff, dist_eq_one_iff_adj, and_comm, ← hG.isChild_def]
  exact ⟨fun h ↦ ⟨h.ne_root, (hG.treeParent_eq_iff h.ne_root).mpr h⟩,
    fun ⟨hi, hw⟩ ↦ (hG.treeParent_eq_iff hi).mp hw⟩

/-- The `k`-siblings of `i` in `(G, r)`: vertices `j ≠ i` sharing a `k`-parent with `i`. -/
def kSiblings (hG : G.IsTree) (r i : V) (k : ℕ) : Set V :=
  {j : V | j ≠ i ∧ ∃ w, w ∈ kParent hG r i k ∧ w ∈ kParent hG r j k}
theorem kSiblings_def (hG : G.IsTree) (r i : V) (k : ℕ) :
    kSiblings hG r i k =
      {j : V | j ≠ i ∧ ∃ w, w ∈ kParent hG r i k ∧ w ∈ kParent hG r j k} := rfl
@[simp, grind =] theorem mem_kSiblings_iff (hG : G.IsTree) {r i j : V} {k : ℕ} :
    j ∈ kSiblings hG r i k ↔ j ≠ i ∧ ∃ w, w ∈ kParent hG r i k ∧ w ∈ kParent hG r j k := Iff.rfl

/-- The siblings (`1`-siblings) of `i` in `(G, r)`. -/
def siblings (hG : G.IsTree) (r i : V) : Set V := kSiblings hG r i 1
theorem siblings_def (hG : G.IsTree) (r i : V) :
    siblings hG r i = kSiblings hG r i 1 := rfl
@[simp, grind =] theorem mem_siblings_iff (hG : G.IsTree) {r i j : V} :
    j ∈ siblings hG r i ↔ j ≠ i ∧ i ≠ r ∧ j ≠ r ∧ hG.treeParent r j = hG.treeParent r i := by
  rw [siblings_def, mem_kSiblings_iff]; simp only [mem_kParent_one_iff hG]
  exact ⟨fun ⟨hne, _, ⟨hi, hwi⟩, ⟨hj, hwj⟩⟩ ↦ ⟨hne, hi, hj, hwj.trans hwi.symm⟩,
    fun ⟨hne, hi, hj, hpar⟩ ↦ ⟨hne, hG.treeParent r i, ⟨hi, rfl⟩, ⟨hj, hpar⟩⟩⟩

/-- In a finite rooted tree `(G, r)`, `hG.sector r i` is the union of `kChildren hG r i k` for
`k ≤ treeDepth G r - G.vertexLength r i`. -/
theorem sector_eq_biUnion_kChildren [Fintype V] (hG : G.IsTree) (r i : V) :
    hG.sector r i = ⋃ k ≤ treeDepth G r - G.vertexLength r i, kChildren hG r i k := by
  ext j; simp only [IsTree.mem_sector_iff, Set.mem_iUnion, mem_kChildren_iff]
  refine ⟨fun hij ↦ ?_, fun ⟨_, _, hij, _⟩ ↦ hij⟩
  have hadd := hG.isAncestor_iff_dist_add_dist_eq.mp hij
  have hle := dist_le_treeDepth G r j; have hv := vertexLength_le_treeDepth G r i
  rw [vertexLength_def] at hv ⊢; exact ⟨G.dist i j, by omega, hij, rfl⟩

/-- A vertex `i` is a *rooted leaf* of `(G, r)` if `hG.children r i = ∅`. -/
def IsRootedLeaf (hG : G.IsTree) (r i : V) : Prop := hG.children r i = ∅
theorem isRootedLeaf_def (hG : G.IsTree) (r i : V) :
    IsRootedLeaf hG r i = (hG.children r i = ∅) := rfl
@[simp, grind =] theorem isRootedLeaf_iff (hG : G.IsTree) {r i : V} :
    IsRootedLeaf hG r i ↔ hG.children r i = ∅ := Iff.rfl

/-- A vertex `i` is a rooted leaf of `(G, r)` iff `hG.sector r i = {i}`. -/
theorem isRootedLeaf_iff_sector_eq_singleton (hG : G.IsTree) {r i : V} :
    IsRootedLeaf hG r i ↔ hG.sector r i = {i} := by
  rw [isRootedLeaf_iff]
  refine ⟨fun hemp ↦ ?_, fun hsec ↦ ?_⟩
  · rw [hG.sector_eq_insert_biUnion_children r i, hemp]; simp
  · ext v; simp only [IsTree.mem_children_iff, Set.mem_empty_iff_false, iff_false]
    intro hv; have hmem : v ∈ hG.sector r i := hv.isAncestor
    rw [hsec, Set.mem_singleton_iff] at hmem; exact hv.ne hmem.symm

end TreeGraphs

section BorderAndUnitHankel

variable {V : Type*} {G : SimpleGraph V}

/-- A dart `d` of `G` is a *border dart* with respect to `A : Set V` if `d.fst ∈ A ∧ d.snd ∉ A`. -/
def IsBorderDart (G : SimpleGraph V) (A : Set V) (d : G.Dart) : Prop := d.fst ∈ A ∧ d.snd ∉ A
theorem isBorderDart_def (G : SimpleGraph V) (A : Set V) (d : G.Dart) :
    IsBorderDart G A d = (d.fst ∈ A ∧ d.snd ∉ A) := rfl
@[simp, grind =] theorem isBorderDart_iff {A : Set V} {d : G.Dart} :
    IsBorderDart G A d ↔ d.fst ∈ A ∧ d.snd ∉ A := Iff.rfl

/-- The finite set of border darts exiting `A : Set V` in a finite graph `G`. -/
noncomputable def borderDartFinset [Fintype V] (G : SimpleGraph V) (A : Set V) : Finset G.Dart :=
  {d : G.Dart | IsBorderDart G A d}.toFinite.toFinset
theorem borderDartFinset_def [Fintype V] (G : SimpleGraph V) (A : Set V) :
    borderDartFinset G A = {d : G.Dart | IsBorderDart G A d}.toFinite.toFinset := rfl
@[simp, grind =] theorem mem_borderDartFinset_iff [Fintype V] {A : Set V} {d : G.Dart} :
    d ∈ borderDartFinset G A ↔ IsBorderDart G A d := by
  rw [borderDartFinset_def, Set.Finite.mem_toFinset]; rfl

/-- The number of border darts exiting `A : Set V` (`\mathcal{E}(A)`). -/
noncomputable def borderDartCount [Fintype V] (G : SimpleGraph V) (A : Set V) : ℕ :=
  (borderDartFinset G A).card
theorem borderDartCount_def [Fintype V] (G : SimpleGraph V) (A : Set V) :
    borderDartCount G A = (borderDartFinset G A).card := rfl
@[simp] theorem borderDartFinset_empty [Fintype V] (G : SimpleGraph V) :
    borderDartFinset G ∅ = ∅ := by ext d; simp
@[simp] theorem borderDartFinset_univ [Fintype V] (G : SimpleGraph V) :
    borderDartFinset G Set.univ = ∅ := by ext d; simp
@[simp, grind =] theorem borderDartCount_empty [Fintype V] (G : SimpleGraph V) :
    borderDartCount G ∅ = 0 := by simp [borderDartCount_def]
@[simp, grind =] theorem borderDartCount_univ [Fintype V] (G : SimpleGraph V) :
    borderDartCount G Set.univ = 0 := by simp [borderDartCount_def]

/-- The unit Hankel vertex finset `\mathbb{H}_d` associated to dart `d` in a finite graph `G`. -/
noncomputable def unitHankelFinset [Fintype V] (G : SimpleGraph V) (d : G.Dart) : Finset V :=
  (G.bridgeReachSet d.fst d.snd).toFinite.toFinset
theorem unitHankelFinset_def [Fintype V] (G : SimpleGraph V) (d : G.Dart) :
    unitHankelFinset G d = (G.bridgeReachSet d.fst d.snd).toFinite.toFinset := rfl
@[simp, grind =] theorem mem_unitHankelFinset_iff [Fintype V] {d : G.Dart} {v : V} :
    v ∈ unitHankelFinset G d ↔ v ∈ G.bridgeReachSet d.fst d.snd := Set.Finite.mem_toFinset _
@[simp, norm_cast] theorem coe_unitHankelFinset [Fintype V] (G : SimpleGraph V) (d : G.Dart) :
    (unitHankelFinset G d : Set V) = G.bridgeReachSet d.fst d.snd := Set.Finite.coe_toFinset _
theorem fst_mem_unitHankelFinset [Fintype V] (G : SimpleGraph V) (d : G.Dart) :
    d.fst ∈ unitHankelFinset G d :=
  mem_unitHankelFinset_iff.mpr (G.self_mem_bridgeReachSet d.fst d.snd)
theorem snd_notMem_unitHankelFinset [Fintype V] (hG : G.IsTree) (d : G.Dart) :
    d.snd ∉ unitHankelFinset G d := by
  rw [mem_unitHankelFinset_iff]; exact (hG.isBridge_of_adj d.adj).notMem_bridgeReachSet

/-- In a finite tree `G`, reversing a dart complements its unit Hankel vertex finset. -/
theorem compl_unitHankelFinset_eq_symm [Fintype V] [DecidableEq V] (hG : G.IsTree)
    (d : G.Dart) : (unitHankelFinset G d)ᶜ = unitHankelFinset G d.symm := by
  ext v
  have hsymm : d.symm.fst = d.snd ∧ d.symm.snd = d.fst := ⟨rfl, rfl⟩
  simp only [Finset.mem_compl, mem_unitHankelFinset_iff, hsymm.1, hsymm.2]
  exact (hG.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
    (hG.isBridge_of_adj d.adj) v).symm

private lemma bridgeReachSet_eq_sector_of_isChild (hG : G.IsTree) {r u v : V}
    (h : hG.IsChild r u v) : G.bridgeReachSet v u = hG.sector r v := by
  have hbr : G.IsBridge s(u, v) := hG.isBridge_of_adj h.adj
  have hbr_vu : G.IsBridge s(v, u) := hG.isBridge_of_adj h.adj.symm
  have hr_uv : r ∈ G.bridgeReachSet u v := by
    refine (hG.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_vu r).mpr fun hr_vu ↦
      hbr_vu.notMem_bridgeReachSet ?_
    exact hbr_vu.mem_bridgeReachSet_of_mem_support_of_isPath (hG.uniquePath_isPath r v)
      hr_vu (G.self_mem_bridgeReachSet v u) ((hG.isAncestor_def r u v).mp h.isAncestor)
  ext w; rw [IsTree.mem_sector_iff]
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · rw [hG.isAncestor_iff_dist_add_dist_eq]
    have hd := hbr.dist_eq_add_one_add_of_adj h.adj hr_uv hw
    have hlen := (hG.isChild_iff_adj_and_dist_eq.mp h).2; omega
  · by_contra hnot
    have hw_uv := (hG.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_vu w).mpr hnot
    exact hbr.notMem_bridgeReachSet (hbr.mem_bridgeReachSet_of_mem_support_of_isPath
      (hG.uniquePath_isPath r w) hr_uv hw_uv ((hG.isAncestor_def r v w).mp hw))

/-- Rooted characterization of `unitHankelFinset` for a down-dart (`hG.IsChild r d.snd d.fst`). -/
theorem coe_unitHankelFinset_of_isChild_snd [Fintype V] (hG : G.IsTree) {r : V}
    {d : G.Dart} (h : hG.IsChild r d.snd d.fst) :
    (unitHankelFinset G d : Set V) = hG.sector r d.fst := by
  rw [coe_unitHankelFinset]; exact bridgeReachSet_eq_sector_of_isChild hG h

/-- Rooted characterization of `unitHankelFinset` for an up-dart (`hG.IsChild r d.fst d.snd`). -/
theorem coe_unitHankelFinset_of_isChild_fst [Fintype V] (hG : G.IsTree) {r : V}
    {d : G.Dart} (h : hG.IsChild r d.fst d.snd) :
    (unitHankelFinset G d : Set V) = (hG.sector r d.snd)ᶜ := by
  rw [coe_unitHankelFinset,
    ← hG.connected.preconnected.compl_bridgeReachSet (hG.isBridge_of_adj d.adj.symm),
    bridgeReachSet_eq_sector_of_isChild hG h]

/-- Set partition recurrence for `unitHankelFinset` over incoming darts at `d.fst`. -/
theorem coe_unitHankelFinset_eq_insert_iUnion [Fintype V] (hG : G.IsTree) (d : G.Dart) :
    (unitHankelFinset G d : Set V) =
      insert d.fst
        (⋃ d' : {d' : G.Dart // d'.snd = d.fst ∧ d' ≠ d.symm},
          (unitHankelFinset G d'.1 : Set V)) := by
  rw [coe_unitHankelFinset, hG.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff d.adj]
  ext v
  simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_sdiff, mem_neighborSet,
    Set.mem_singleton_iff, coe_unitHankelFinset, Subtype.exists]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨z, ⟨hxz, hzy⟩, hv⟩
    refine ⟨⟨(z, d.fst), hxz.symm⟩, ⟨rfl, fun heq ↦ hzy (congrArg (fun x : G.Dart ↦ x.fst) heq)⟩,
      hv⟩
  · rintro ⟨d', ⟨hsnd, hne⟩, hv⟩
    refine ⟨d'.fst, ⟨hsnd ▸ d'.adj.symm, fun hfst ↦ hne (Dart.ext _ _ (Prod.ext hfst hsnd))⟩,
      hsnd ▸ hv⟩

/-- Incoming unit Hankel vertex finsets into `d.fst` (excluding `d.symm`) are pairwise disjoint. -/
theorem pairwise_disjoint_unitHankelFinset [Fintype V] (hG : G.IsTree) (d : G.Dart) :
    Pairwise fun d₁ d₂ : {d' : G.Dart // d'.snd = d.fst ∧ d' ≠ d.symm} ↦
      Disjoint (unitHankelFinset G d₁.1) (unitHankelFinset G d₂.1) := by
  intro d₁ d₂ hne
  rw [← Finset.disjoint_coe, coe_unitHankelFinset, coe_unitHankelFinset]
  let x₁ : G.Dart := d₁.1; let x₂ : G.Dart := d₂.1
  have hs₁ : x₁.snd = d.fst := d₁.2.1; have hs₂ : x₂.snd = d.fst := d₂.2.1
  have hadj₁ : G.Adj d.fst x₁.fst := hs₁ ▸ x₁.adj.symm
  have hadj₂ : G.Adj d.fst x₂.fst := hs₂ ▸ x₂.adj.symm
  have hfst_ne : x₁.fst ≠ x₂.fst := fun hfst ↦
    hne (Subtype.ext (Dart.ext _ _ (Prod.ext hfst (hs₁.trans hs₂.symm))))
  change Disjoint (G.bridgeReachSet x₁.fst x₁.snd) (G.bridgeReachSet x₂.fst x₂.snd)
  rw [hs₁, hs₂]
  exact hG.pairwise_disjoint_bridgeReachSet_neighborSet d.fst
    (i := ⟨x₁.fst, hadj₁⟩) (j := ⟨x₂.fst, hadj₂⟩) (fun h ↦ hfst_ne (congrArg Subtype.val h))

/-- Finset partition recurrence for `unitHankelFinset G d` over incoming darts at `d.fst`. -/
theorem unitHankelFinset_eq_disjUnion [Fintype V] [DecidableEq V] (hG : G.IsTree)
    (d : G.Dart) : unitHankelFinset G d = insert d.fst
      ({d' : G.Dart | d'.snd = d.fst ∧ d' ≠ d.symm}.toFinite.toFinset.biUnion
        (unitHankelFinset G)) := by
  ext v; simpa [Set.mem_iUnion, Subtype.exists] using
    Set.ext_iff.mp (coe_unitHankelFinset_eq_insert_iUnion hG d) v

@[simp] theorem borderDartFinset_bridgeReachSet [Fintype V] (hG : G.IsTree) (d : G.Dart) :
    borderDartFinset G (G.bridgeReachSet d.fst d.snd) = {d} := by
  ext d'; simp only [mem_borderDartFinset_iff, isBorderDart_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hfst, hsnd⟩ := eq_of_mem_bridgeReachSet_of_notMem_of_adj hu hv d'.adj
    exact Dart.ext _ _ (Prod.ext hfst hsnd)
  · subst h
    exact ⟨G.self_mem_bridgeReachSet d'.fst d'.snd,
      (hG.isBridge_of_adj d'.adj).notMem_bridgeReachSet⟩

/-- **Single Border Dart Theorem**: in a finite tree `G`, the unique border dart exiting
`unitHankelFinset G d` is `d` itself. -/
theorem borderDartFinset_unitHankelFinset [Fintype V] (hG : G.IsTree) (d : G.Dart) :
    borderDartFinset G (unitHankelFinset G d : Set V) = {d} := by simp [hG]
@[simp, grind =] theorem borderDartCount_bridgeReachSet [Fintype V] (hG : G.IsTree)
    (d : G.Dart) : borderDartCount G (G.bridgeReachSet d.fst d.snd) = 1 := by
  rw [borderDartCount_def, borderDartFinset_bridgeReachSet hG, Finset.card_singleton]
/-- Every unit Hankel vertex set in a finite tree has border dart count equal to `1`. -/
theorem borderDartCount_unitHankelFinset [Fintype V] (hG : G.IsTree) (d : G.Dart) :
    borderDartCount G (unitHankelFinset G d : Set V) = 1 := by simp [hG]

end BorderAndUnitHankel

section GraphWitnesses

/-- Concrete non-degenerate witness on `pathGraph 2` rooted at `0` exhibiting positive and
negative instances of `IsUpDart`, `IsDownDart`, `IsBorderDart`, and `IsRootedLeaf`. -/
theorem pathGraph_two_rooted_witness :
    let hG : (pathGraph 2).IsTree := isTree_pathGraph_add_one 1
    let d : (pathGraph 2).Dart := ⟨(0, 1), pathGraph_adj.mpr (Or.inl rfl)⟩
    IsUpDart (pathGraph 2) 0 d ∧ ¬ IsUpDart (pathGraph 2) 0 d.symm ∧
      IsDownDart (pathGraph 2) 0 d.symm ∧ ¬ IsDownDart (pathGraph 2) 0 d ∧
      IsBorderDart (pathGraph 2) {0} d ∧ ¬ IsBorderDart (pathGraph 2) {0} d.symm ∧
      IsRootedLeaf hG 0 1 ∧ ¬ IsRootedLeaf hG 0 0 := by
  intro hG d
  have hc01 : hG.IsChild 0 0 1 := ⟨d.adj, hG.isAncestor_root 0 1⟩
  have hup : IsUpDart (pathGraph 2) 0 d := (isUpDart_iff_isChild hG).mpr hc01
  have hdown_symm : IsDownDart (pathGraph 2) 0 d.symm := isDownDart_symm_iff.mpr hup
  have hnot_down : ¬ IsDownDart (pathGraph 2) 0 d := fun hd ↦
    not_isUpDart_and_isDownDart hG 0 d ⟨hup, hd⟩
  have hnot_up_symm : ¬ IsUpDart (pathGraph 2) 0 d.symm := by
    rw [isUpDart_symm_iff]; exact hnot_down
  refine ⟨hup, hnot_up_symm, hdown_symm, hnot_down, ⟨rfl, by decide⟩, by simp [d], ?_, ?_⟩
  · rw [isRootedLeaf_iff]
    ext v; simp only [IsTree.mem_children_iff, Set.mem_empty_iff_false, iff_false]
    intro hv; fin_cases v
    · exact hv.ne_root rfl
    · exact hv.ne rfl
  · rw [isRootedLeaf_iff]
    intro hemp; have hmem : (1 : Fin 2) ∈ hG.children 0 0 := hc01
    rw [hemp] at hmem; exact hmem

end GraphWitnesses

end TreeCombinatorics

/-! ## Section 2. Graph-Partitioned Matrices, Submatrices, and Hankel Blocks -/

section MatrixDefs

open Matrix

section GraphPartitioned

variable {U V W R : Type*}

@[scoped simp] theorem sigmaBlock_ofSigmaBlocks {m n : V → Type*}
    (B : ∀ i j : V, Matrix (m i) (n j) R) (i j : V) :
    sigmaBlock (ofSigmaBlocks B) i j = B i j := by ext r c; simp

@[scoped simp] theorem ofSigmaBlocks_sigmaBlock {m n : V → Type*}
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) R) :
    ofSigmaBlocks (sigmaBlock T) = T := by ext ⟨i, r⟩ ⟨j, c⟩; simp

/-- Dependent block-matrix multiplication formula via `sigmaBlock`. -/
theorem sigmaBlock_mul [Fintype V] [NonAssocSemiring R]
    {m : U → Type*} {n : V → Type*} {p : W → Type*} [∀ j, Fintype (n j)]
    (M : Matrix (Σ i : U, m i) (Σ j : V, n j) R)
    (N : Matrix (Σ j : V, n j) (Σ k : W, p k) R) (i : U) (k : W) :
    sigmaBlock (M * N) i k = ∑ j : V, sigmaBlock M i j * sigmaBlock N j k := by
  ext r c
  rw [sigmaBlock_apply, Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
  simp only [Matrix.mul_apply, sigmaBlock_apply]

/-- Block matrix-vector multiplication formula for dependent graph-partitioned matrices. -/
theorem mulVec_sigma_eq_sum_sigmaBlock [Fintype V] [NonAssocSemiring R]
    {m : U → Type*} {n : V → Type*} [∀ j, Fintype (n j)]
    (T : Matrix (Σ i : U, m i) (Σ j : V, n j) R) (x : (Σ j : V, n j) → R) (i : U) (r : m i) :
    (T *ᵥ x) ⟨i, r⟩ = (∑ j : V, sigmaBlock T i j *ᵥ fun c ↦ x ⟨j, c⟩) r := by
  simp [mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_apply]

section Submatrices

variable {m n : V → Type*}

/-- Block submatrix `T{A, B}` of a graph-partitioned matrix `T`. -/
def sigmaSubmatrix (T : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (A B : Finset V) :
    Matrix (Σ i : A, m i.1) (Σ j : B, n j.1) R :=
  T.submatrix (fun p ↦ ⟨p.1.1, p.2⟩) (fun q ↦ ⟨q.1.1, q.2⟩)
theorem sigmaSubmatrix_def (T : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (A B : Finset V) :
    sigmaSubmatrix T A B = T.submatrix (fun p ↦ ⟨p.1.1, p.2⟩) (fun q ↦ ⟨q.1.1, q.2⟩) := rfl
@[simp, grind =] theorem sigmaSubmatrix_apply (T : Matrix (Σ i : V, m i) (Σ j : V, n j) R)
    (A B : Finset V) (p : Σ i : A, m i.1) (q : Σ j : B, n j.1) :
    sigmaSubmatrix T A B p q = T ⟨p.1.1, p.2⟩ ⟨q.1.1, q.2⟩ := rfl
@[simp, grind =] theorem sigmaSubmatrix_zero [Zero R] (A B : Finset V) :
    sigmaSubmatrix (0 : Matrix (Σ i : V, m i) (Σ j : V, n j) R) A B = 0 := rfl
@[simp, grind =] theorem sigmaSubmatrix_add [Add R]
    (T₁ T₂ : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (A B : Finset V) :
    sigmaSubmatrix (T₁ + T₂) A B = sigmaSubmatrix T₁ A B + sigmaSubmatrix T₂ A B := rfl
@[simp, grind =] theorem sigmaSubmatrix_smul {S : Type*} [SMul S R]
    (c : S) (T : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (A B : Finset V) :
    sigmaSubmatrix (c • T) A B = c • sigmaSubmatrix T A B := rfl
@[simp, grind =] theorem sigmaBlock_sigmaSubmatrix
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (A B : Finset V) (i : A) (j : B) :
    sigmaBlock (sigmaSubmatrix T A B) i j = sigmaBlock T i.1 j.1 := rfl

/-- The *Hankel block* `T{Aᶜ, A}` of a graph-partitioned matrix `T` induced by `A : Finset V`. -/
def hankelBlock [Fintype V] [DecidableEq V]
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (A : Finset V) :
    Matrix (Σ i : (Aᶜ : Finset V), m i.1) (Σ j : A, n j.1) R := sigmaSubmatrix T Aᶜ A
theorem hankelBlock_def [Fintype V] [DecidableEq V]
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (A : Finset V) :
    hankelBlock T A = sigmaSubmatrix T Aᶜ A := rfl
@[simp, grind =] theorem hankelBlock_apply [Fintype V] [DecidableEq V]
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (A : Finset V)
    (p : Σ i : (Aᶜ : Finset V), m i.1) (q : Σ j : A, n j.1) :
    hankelBlock T A p q = T ⟨p.1.1, p.2⟩ ⟨q.1.1, q.2⟩ := rfl
@[simp, grind =] theorem hankelBlock_zero [Fintype V] [DecidableEq V] [Zero R] (A : Finset V) :
    hankelBlock (0 : Matrix (Σ i : V, m i) (Σ j : V, n j) R) A = 0 := rfl
@[simp, grind =] theorem hankelBlock_add [Fintype V] [DecidableEq V] [Add R]
    (T₁ T₂ : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (A : Finset V) :
    hankelBlock (T₁ + T₂) A = hankelBlock T₁ A + hankelBlock T₂ A := rfl
@[simp, grind =] theorem hankelBlock_smul {S : Type*} [Fintype V] [DecidableEq V] [SMul S R]
    (c : S) (T : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (A : Finset V) :
    hankelBlock (c • T) A = c • hankelBlock T A := rfl

/-- Block-product identity for Hankel blocks: `(T₁ * T₂){Aᶜ, A} = T₁{Aᶜ, A} * T₂{A, A} +
T₁{Aᶜ, Aᶜ} * T₂{Aᶜ, A}`. -/
theorem hankelBlock_mul [Fintype V] [DecidableEq V] [NonAssocSemiring R]
    {p : V → Type*} [∀ j, Fintype (n j)]
    (T₁ : Matrix (Σ i : V, m i) (Σ j : V, n j) R)
    (T₂ : Matrix (Σ j : V, n j) (Σ k : V, p k) R) (A : Finset V) :
    hankelBlock (T₁ * T₂) A =
      sigmaSubmatrix T₁ Aᶜ A * sigmaSubmatrix T₂ A A +
        sigmaSubmatrix T₁ Aᶜ Aᶜ * sigmaSubmatrix T₂ Aᶜ A := by
  refine sigmaBlock_ext_iff.mpr fun i k ↦ ?_
  rw [hankelBlock_def, sigmaBlock_sigmaSubmatrix, sigmaBlock_add, sigmaBlock_mul, sigmaBlock_mul,
    sigmaBlock_mul]
  simp only [sigmaBlock_sigmaSubmatrix]
  let f : V → Matrix (m i.1) (p k.1) R := fun j ↦ sigmaBlock T₁ i.1 j * sigmaBlock T₂ j k.1
  change ∑ j : V, f j = (∑ j : A, f j.1) + ∑ j : (Aᶜ : Finset V), f j.1
  rw [Finset.sum_coe_sort A f, Finset.sum_coe_sort Aᶜ f, Finset.sum_add_sum_compl]

/-- The *unit Hankel block* `H_d` of `T` associated to dart `d`. -/
noncomputable def unitHankelBlock [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (d : G.Dart) :
    Matrix (Σ i : ((unitHankelFinset G d)ᶜ : Finset V), m i.1)
      (Σ j : unitHankelFinset G d, n j.1) R := hankelBlock T (unitHankelFinset G d)
theorem unitHankelBlock_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (d : G.Dart) :
    unitHankelBlock G T d = hankelBlock T (unitHankelFinset G d) := rfl
@[simp, grind =] theorem unitHankelBlock_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (d : G.Dart)
    (p : Σ i : ((unitHankelFinset G d)ᶜ : Finset V), m i.1)
    (q : Σ j : unitHankelFinset G d, n j.1) :
    unitHankelBlock G T d p q = T ⟨p.1.1, p.2⟩ ⟨q.1.1, q.2⟩ := rfl

end Submatrices

end GraphPartitioned

/-! ## Section 3. Tree Semi-Separable Generators, Path Operators, and Spinner Projections -/

/-- A *tree semi-separable (TSS) generator* over a graph `G` with output index types `m`, input
index types `n`, dart state-space index types `σ`, and scalar type `R`. -/
@[ext]
structure TSSGenerator {V : Type*} (G : SimpleGraph V) (m n : V → Type*)
    (σ : G.Dart → Type*) (R : Type*) where
  /-- Input-to-output diagonal operator `D^k` at each vertex `k : V`. -/
  diag : ∀ k : V, Matrix (m k) (n k) R
  /-- Input-to-edge operator `Inp^k_j` injecting vertex `d.fst` into dart `d`. -/
  inp : ∀ d : G.Dart, Matrix (σ d) (n d.fst) R
  /-- Edge-to-edge transition operator `Trans^k_{i, j}` from `d_in` to `d_out` at
  `d_in.snd = d_out.fst`. -/
  trans : ∀ (d_out d_in : G.Dart), d_in.snd = d_out.fst → Matrix (σ d_out) (σ d_in) R
  /-- Edge-to-output operator `Out^k_i` projecting dart `d` to output vertex `d.snd`. -/
  out : ∀ d : G.Dart, Matrix (m d.snd) (σ d) R

section TSSOperators

variable {V R : Type*} {G : SimpleGraph V} {m n : V → Type*} {σ : G.Dart → Type*}

/-- The rank-profile `d ↦ |σ d|` of a TSS generator with finite dart state index types. -/
def TSSGenerator.rankProfile [∀ d, Fintype (σ d)] (_ : TSSGenerator G m n σ R) (d : G.Dart) :
    ℕ := Fintype.card (σ d)
theorem TSSGenerator.rankProfile_def [∀ d, Fintype (σ d)] (S : TSSGenerator G m n σ R)
    (d : G.Dart) : S.rankProfile d = Fintype.card (σ d) := rfl
@[simp, grind =] theorem TSSGenerator.rankProfile_apply [∀ d, Fintype (σ d)]
    (S : TSSGenerator G m n σ R) (d : G.Dart) : S.rankProfile d = Fintype.card (σ d) := rfl
theorem TSSGenerator.rankProfile_fin {ρ : G.Dart → ℕ}
    (S : TSSGenerator G m n (fun d ↦ Fin (ρ d)) R) (d : G.Dart) : S.rankProfile d = ρ d := by simp

section Semiring

variable [Semiring R] [∀ d, Fintype (σ d)]

/-- Propagates a dart state entering `u` along `d` (`d.snd = u`) through `p : G.Walk u i` to output
at `i`. -/
def TSSGenerator.walkTransfer (S : TSSGenerator G m n σ R) :
    ∀ {u i : V} (d : G.Dart), d.snd = u → G.Walk u i → Matrix (m i) (σ d) R
  | _, _, d, hd, .nil => hd ▸ S.out d
  | _, _, d, hd, .cons hadj q =>
    S.walkTransfer ⟨(_, _), hadj⟩ rfl q * S.trans ⟨(_, _), hadj⟩ d hd
@[simp] theorem TSSGenerator.walkTransfer_nil (S : TSSGenerator G m n σ R) (d : G.Dart) :
    S.walkTransfer d rfl .nil = S.out d := rfl
@[simp] theorem TSSGenerator.walkTransfer_cons (S : TSSGenerator G m n σ R) {u w i : V}
    (d : G.Dart) (hd : d.snd = u) (hadj : G.Adj u w) (q : G.Walk w i) :
    S.walkTransfer d hd (.cons hadj q) =
      S.walkTransfer ⟨(u, w), hadj⟩ rfl q * S.trans ⟨(u, w), hadj⟩ d hd := rfl

/-- Dart-to-dart state propagator from `d_in` (`d_in.snd = u`) along `p : G.Walk u v` into `d_out`
(`v = d_out.fst`). -/
def TSSGenerator.dartPropagator (S : TSSGenerator G m n σ R) :
    ∀ {u v : V} (d_in : G.Dart),
      d_in.snd = u → G.Walk u v → ∀ (d_out : G.Dart), v = d_out.fst → Matrix (σ d_out) (σ d_in) R
  | _, _, d_in, hd_in, .nil, d_out, hd_out => S.trans d_out d_in (hd_in.trans hd_out)
  | _, _, d_in, hd_in, .cons hadj q, d_out, hd_out =>
    S.dartPropagator ⟨(_, _), hadj⟩ rfl q d_out hd_out * S.trans ⟨(_, _), hadj⟩ d_in hd_in
@[simp] theorem TSSGenerator.dartPropagator_nil (S : TSSGenerator G m n σ R) {u : V}
    (d_in : G.Dart) (hd_in : d_in.snd = u) (d_out : G.Dart) (hd_out : u = d_out.fst) :
    S.dartPropagator d_in hd_in .nil d_out hd_out = S.trans d_out d_in (hd_in.trans hd_out) := rfl
@[simp] theorem TSSGenerator.dartPropagator_cons (S : TSSGenerator G m n σ R) {u w v : V}
    (d_in : G.Dart) (hd_in : d_in.snd = u) (hadj : G.Adj u w) (q : G.Walk w v)
    (d_out : G.Dart) (hd_out : v = d_out.fst) :
    S.dartPropagator d_in hd_in (.cons hadj q) d_out hd_out =
      S.dartPropagator ⟨(u, w), hadj⟩ rfl q d_out hd_out * S.trans ⟨(u, w), hadj⟩ d_in hd_in := rfl

/-- Input-to-dart operator injecting input at `j` along `p : G.Walk j u` into `d_out`
(`u = d_out.fst`). -/
def TSSGenerator.walkInput (S : TSSGenerator G m n σ R) :
    ∀ {j u : V}, G.Walk j u → ∀ (d_out : G.Dart), u = d_out.fst → Matrix (σ d_out) (n j) R
  | _, _, .nil, d_out, hd_out => hd_out ▸ S.inp d_out
  | _, _, .cons hadj q, d_out, hd_out =>
    S.dartPropagator ⟨(_, _), hadj⟩ rfl q d_out hd_out * S.inp ⟨(_, _), hadj⟩
@[simp] theorem TSSGenerator.walkInput_nil (S : TSSGenerator G m n σ R) (d_out : G.Dart) :
    S.walkInput .nil d_out rfl = S.inp d_out := rfl
@[simp] theorem TSSGenerator.walkInput_cons (S : TSSGenerator G m n σ R) {j w u : V}
    (hadj : G.Adj j w) (q : G.Walk w u) (d_out : G.Dart) (hd_out : u = d_out.fst) :
    S.walkInput (.cons hadj q) d_out hd_out =
      S.dartPropagator ⟨(j, w), hadj⟩ rfl q d_out hd_out * S.inp ⟨(j, w), hadj⟩ := rfl

/-- Input-to-output walk evaluation operator along `p : G.Walk j i`. -/
def TSSGenerator.evalWalk (S : TSSGenerator G m n σ R) :
    ∀ {j i : V}, G.Walk j i → Matrix (m i) (n j) R
  | j, _, .nil => S.diag j
  | _, _, .cons hadj q => S.walkTransfer ⟨(_, _), hadj⟩ rfl q * S.inp ⟨(_, _), hadj⟩
@[simp] theorem TSSGenerator.evalWalk_nil (S : TSSGenerator G m n σ R) (j : V) :
    S.evalWalk (.nil : G.Walk j j) = S.diag j := rfl
@[simp] theorem TSSGenerator.evalWalk_cons (S : TSSGenerator G m n σ R) {j w i : V}
    (hadj : G.Adj j w) (q : G.Walk w i) :
    S.evalWalk (.cons hadj q) =
      S.walkTransfer ⟨(j, w), hadj⟩ rfl q * S.inp ⟨(j, w), hadj⟩ := rfl

/-- Splitting `walkTransfer` across an intermediate edge factors out `dartPropagator`. -/
theorem TSSGenerator.walkTransfer_append_cons (S : TSSGenerator G m n σ R) {u v w i : V}
    (d : G.Dart) (hd : d.snd = u) (p : G.Walk u v) (hadj : G.Adj v w) (q : G.Walk w i) :
    S.walkTransfer d hd (p.append (.cons hadj q)) =
      S.walkTransfer ⟨(v, w), hadj⟩ rfl q * S.dartPropagator d hd p ⟨(v, w), hadj⟩ rfl := by
  induction p generalizing d with
  | nil => rfl
  | cons hadj₀ p' ih =>
    simp only [SimpleGraph.Walk.cons_append, walkTransfer_cons, dartPropagator_cons]
    rw [ih ⟨(_, _), hadj₀⟩ rfl, Matrix.mul_assoc]

/-- Splitting `dartPropagator` across an intermediate edge composes two `dartPropagator` factors. -/
theorem TSSGenerator.dartPropagator_append_cons (S : TSSGenerator G m n σ R) {u v w x : V}
    (d_in : G.Dart) (hd_in : d_in.snd = u) (p : G.Walk u v) (hadj : G.Adj v w) (q : G.Walk w x)
    (d_out : G.Dart) (hd_out : x = d_out.fst) :
    S.dartPropagator d_in hd_in (p.append (.cons hadj q)) d_out hd_out =
      S.dartPropagator ⟨(v, w), hadj⟩ rfl q d_out hd_out *
        S.dartPropagator d_in hd_in p ⟨(v, w), hadj⟩ rfl := by
  induction p generalizing d_in with
  | nil => rfl
  | cons hadj₀ p' ih =>
    simp only [SimpleGraph.Walk.cons_append, dartPropagator_cons]
    rw [ih ⟨(_, _), hadj₀⟩ rfl, Matrix.mul_assoc]

/-- Splitting `walkInput` across an intermediate edge factors into `dartPropagator * walkInput`. -/
theorem TSSGenerator.walkInput_append_cons (S : TSSGenerator G m n σ R) {j v w u : V}
    (p : G.Walk j v) (hadj : G.Adj v w) (q : G.Walk w u)
    (d_out : G.Dart) (hd_out : u = d_out.fst) :
    S.walkInput (p.append (.cons hadj q)) d_out hd_out =
      S.dartPropagator ⟨(v, w), hadj⟩ rfl q d_out hd_out *
        S.walkInput p ⟨(v, w), hadj⟩ rfl := by
  cases p with
  | nil => rfl
  | cons hadj₀ p' =>
    simp only [SimpleGraph.Walk.cons_append, walkInput_cons]
    rw [S.dartPropagator_append_cons ⟨(j, _), hadj₀⟩ rfl p' hadj q d_out hd_out, Matrix.mul_assoc]

/-- Splitting `evalWalk` across an intermediate edge factors into `walkTransfer * walkInput`. -/
theorem TSSGenerator.evalWalk_append_cons (S : TSSGenerator G m n σ R) {j v w i : V}
    (p : G.Walk j v) (hadj : G.Adj v w) (q : G.Walk w i) :
    S.evalWalk (p.append (.cons hadj q)) =
      S.walkTransfer ⟨(v, w), hadj⟩ rfl q * S.walkInput p ⟨(v, w), hadj⟩ rfl := by
  cases p with
  | nil => rfl
  | cons hadj₀ p' =>
    simp only [SimpleGraph.Walk.cons_append, evalWalk_cons, walkInput_cons]
    rw [S.walkTransfer_append_cons ⟨(j, _), hadj₀⟩ rfl p' hadj q, Matrix.mul_assoc]

/-- The graph-partitioned TSS matrix realized by generator `S` on tree `hG : G.IsTree`. -/
noncomputable def TSSGenerator.toMatrix (S : TSSGenerator G m n σ R) (hG : G.IsTree) :
    Matrix (Σ i : V, m i) (Σ j : V, n j) R :=
  ofSigmaBlocks fun i j ↦ S.evalWalk (hG.uniquePath j i)
theorem TSSGenerator.toMatrix_def (S : TSSGenerator G m n σ R) (hG : G.IsTree) :
    S.toMatrix hG = ofSigmaBlocks fun i j ↦ S.evalWalk (hG.uniquePath j i) := rfl
@[simp, grind =] theorem TSSGenerator.toMatrix_apply (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (p : Σ i : V, m i) (q : Σ j : V, n j) :
    S.toMatrix hG p q = S.evalWalk (hG.uniquePath q.1 p.1) p.2 q.2 := rfl
@[simp, grind =] theorem TSSGenerator.sigmaBlock_toMatrix (S : TSSGenerator G m n σ R)
    (hG : G.IsTree) (i j : V) :
    sigmaBlock (S.toMatrix hG) i j = S.evalWalk (hG.uniquePath j i) := rfl
theorem TSSGenerator.sigmaBlock_toMatrix_self (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (i : V) : sigmaBlock (S.toMatrix hG) i i = S.diag i := by simp

/-- For adjacent vertices `j ~ i`, the `(i, j)` block of `S.toMatrix hG` is `Out * Inp`. -/
theorem TSSGenerator.sigmaBlock_toMatrix_of_adj (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    {i j : V} (hadj : G.Adj j i) :
    sigmaBlock (S.toMatrix hG) i j = S.out ⟨(j, i), hadj⟩ * S.inp ⟨(j, i), hadj⟩ := by
  have hp : (SimpleGraph.Walk.cons hadj .nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
      (fun h ↦ G.ne_of_adj hadj (List.mem_singleton.mp h))
  rw [sigmaBlock_toMatrix, ← hG.uniquePath_eq_of_isPath hp, evalWalk_cons, walkTransfer_nil]

end Semiring

/-- Reindex the dart state spaces of a TSS generator along equivalences `e : ∀ d, σ d ≃ σ' d`. -/
def TSSGenerator.reindexState {σ' : G.Dart → Type*} (S : TSSGenerator G m n σ R)
    (e : ∀ d, σ d ≃ σ' d) : TSSGenerator G m n σ' R where
  diag := S.diag
  inp d := (S.inp d).submatrix (e d).symm id
  trans d_out d_in h := (S.trans d_out d_in h).submatrix (e d_out).symm (e d_in).symm
  out d := (S.out d).submatrix id (e d).symm

theorem TSSGenerator.reindexState_def {σ' : G.Dart → Type*} (S : TSSGenerator G m n σ R)
    (e : ∀ d, σ d ≃ σ' d) :
    S.reindexState e =
      { diag := S.diag
        inp := fun d ↦ (S.inp d).submatrix (e d).symm id
        trans := fun d_out d_in h ↦
          (S.trans d_out d_in h).submatrix (e d_out).symm (e d_in).symm
        out := fun d ↦ (S.out d).submatrix id (e d).symm } := rfl

private lemma TSSGenerator.walkTransfer_reindexState [Semiring R] [∀ d, Fintype (σ d)]
    {σ' : G.Dart → Type*} [∀ d, Fintype (σ' d)] (S : TSSGenerator G m n σ R)
    (e : ∀ d, σ d ≃ σ' d) {u i : V} (d : G.Dart) (hd : d.snd = u) (p : G.Walk u i) :
    (S.reindexState e).walkTransfer d hd p = (S.walkTransfer d hd p).submatrix id (e d).symm := by
  induction p generalizing d with
  | nil => cases hd; rfl
  | cons hadj q ih =>
    let d' : G.Dart := ⟨(_, _), hadj⟩
    change (S.reindexState e).walkTransfer d' rfl q *
        ((S.trans d' d hd).submatrix (e d').symm (e d).symm) =
      (S.walkTransfer d' rfl q * S.trans d' d hd).submatrix id (e d).symm
    rw [ih d' rfl]
    exact submatrix_mul_equiv (S.walkTransfer d' rfl q)
      (S.trans d' d hd) id (e d').symm (e d).symm

private lemma TSSGenerator.evalWalk_reindexState [Semiring R] [∀ d, Fintype (σ d)]
    {σ' : G.Dart → Type*} [∀ d, Fintype (σ' d)] (S : TSSGenerator G m n σ R)
    (e : ∀ d, σ d ≃ σ' d) {j i : V} (p : G.Walk j i) :
    (S.reindexState e).evalWalk p = S.evalWalk p := by
  cases p with
  | nil => rfl
  | cons hadj q =>
    let d : G.Dart := ⟨(j, _), hadj⟩
    change (S.reindexState e).walkTransfer d rfl q * ((S.inp d).submatrix (e d).symm id) =
      S.walkTransfer d rfl q * S.inp d
    rw [S.walkTransfer_reindexState e d rfl q]
    exact (submatrix_mul_equiv (S.walkTransfer d rfl q) (S.inp d) id (e d).symm id).trans
      (submatrix_id_id _)

/-- Reindexing the state spaces of a TSS generator preserves its realized TSS matrix. -/
@[simp] theorem TSSGenerator.toMatrix_reindexState [Semiring R] [∀ d, Fintype (σ d)]
    {σ' : G.Dart → Type*} [∀ d, Fintype (σ' d)] (S : TSSGenerator G m n σ R)
    (e : ∀ d, σ d ≃ σ' d) (hG : G.IsTree) :
    (S.reindexState e).toMatrix hG = S.toMatrix hG := by
  ext ⟨i, r⟩ ⟨j, c⟩; simp [S.evalWalk_reindexState e]

/-- Zero-pad a `Fin`-indexed TSS generator from rank profile `ρ₁` to `ρ₂` (`∀ d, ρ₁ d ≤ ρ₂ d`). -/
def TSSGenerator.padRankProfile [Zero R] {ρ₁ ρ₂ : G.Dart → ℕ}
    (S : TSSGenerator G m n (fun d ↦ Fin (ρ₁ d)) R) (_hρ : ∀ d, ρ₁ d ≤ ρ₂ d) :
    TSSGenerator G m n (fun d ↦ Fin (ρ₂ d)) R where
  diag := S.diag
  inp d := of fun a c ↦ if ha : a.1 < ρ₁ d then S.inp d ⟨a.1, ha⟩ c else 0
  trans d_out d_in h := of fun a b ↦
    if ha : a.1 < ρ₁ d_out then
      if hb : b.1 < ρ₁ d_in then S.trans d_out d_in h ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0
    else 0
  out d := of fun r b ↦ if hb : b.1 < ρ₁ d then S.out d r ⟨b.1, hb⟩ else 0

theorem TSSGenerator.padRankProfile_def [Zero R] {ρ₁ ρ₂ : G.Dart → ℕ}
    (S : TSSGenerator G m n (fun d ↦ Fin (ρ₁ d)) R) (hρ : ∀ d, ρ₁ d ≤ ρ₂ d) :
    S.padRankProfile hρ =
      { diag := S.diag
        inp := fun d ↦ of fun a c ↦ if ha : a.1 < ρ₁ d then S.inp d ⟨a.1, ha⟩ c else 0
        trans := fun d_out d_in h ↦ of fun a b ↦
          if ha : a.1 < ρ₁ d_out then
            if hb : b.1 < ρ₁ d_in then S.trans d_out d_in h ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0
          else 0
        out := fun d ↦ of fun r b ↦ if hb : b.1 < ρ₁ d then S.out d r ⟨b.1, hb⟩ else 0 } := rfl

private def padCol [Zero R] {α : Type*} {r₁ r₂ : ℕ} (M : Matrix α (Fin r₁) R) :
    Matrix α (Fin r₂) R := of fun i b ↦ if hb : b.1 < r₁ then M i ⟨b.1, hb⟩ else 0

private def padRow [Zero R] {β : Type*} {r₁ r₂ : ℕ} (M : Matrix (Fin r₁) β R) :
    Matrix (Fin r₂) β R := of fun a j ↦ if ha : a.1 < r₁ then M ⟨a.1, ha⟩ j else 0

private lemma padCol_mul_padRow [Semiring R] {α β : Type*} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (M : Matrix α (Fin r₁) R) (N : Matrix (Fin r₁) β R) :
    (padCol M : Matrix α (Fin r₂) R) * (padRow N : Matrix (Fin r₂) β R) = M * N := by
  ext i j
  simp only [Matrix.mul_apply, padCol, padRow, of_apply]
  have hsub : (∑ k : Fin r₂,
      (if hk : k.1 < r₁ then M i ⟨k.1, hk⟩ else 0) *
        (if hk : k.1 < r₁ then N ⟨k.1, hk⟩ j else 0)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin r₂ ↦ k.1 < r₁),
        (if hk : k.1 < r₁ then M i ⟨k.1, hk⟩ else 0) *
          (if hk : k.1 < r₁ then N ⟨k.1, hk⟩ j else 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    have hnk : ¬ k.1 < r₁ := fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [hnk]
  rw [hsub]
  refine Finset.sum_bij (fun (k : Fin r₂) hk ↦ (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin r₁))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a₁ _ a₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun x _ ↦ ⟨⟨x.1, lt_of_lt_of_le x.2 hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Fin.ext rfl⟩)
    fun k hk ↦ ?_
  have hk' := (Finset.mem_filter.mp hk).2
  simp [hk']

private lemma TSSGenerator.walkTransfer_padRankProfile [Semiring R] {ρ₁ ρ₂ : G.Dart → ℕ}
    (S : TSSGenerator G m n (fun d ↦ Fin (ρ₁ d)) R) (hρ : ∀ d, ρ₁ d ≤ ρ₂ d)
    {u i : V} (d : G.Dart) (hd : d.snd = u) (p : G.Walk u i) :
    (S.padRankProfile hρ).walkTransfer d hd p = padCol (S.walkTransfer d hd p) := by
  induction p generalizing d with
  | nil => cases hd; rfl
  | cons hadj q ih =>
    let d' : G.Dart := ⟨(_, _), hadj⟩
    have htr : (S.padRankProfile hρ).trans d' d hd = padRow (padCol (S.trans d' d hd)) := rfl
    change (S.padRankProfile hρ).walkTransfer d' rfl q * (S.padRankProfile hρ).trans d' d hd =
      padCol (S.walkTransfer d' rfl q * S.trans d' d hd)
    rw [ih d' rfl, htr, padCol_mul_padRow (hρ d')]
    ext r b; by_cases hb : b.1 < ρ₁ d <;> simp [padCol, Matrix.mul_apply, hb]

/-- Zero-padding a TSS generator to a larger rank profile preserves its realized TSS matrix. -/
@[simp] theorem TSSGenerator.toMatrix_padRankProfile [Semiring R] {ρ₁ ρ₂ : G.Dart → ℕ}
    (S : TSSGenerator G m n (fun d ↦ Fin (ρ₁ d)) R) (hρ : ∀ d, ρ₁ d ≤ ρ₂ d) (hG : G.IsTree) :
    (S.padRankProfile hρ).toMatrix hG = S.toMatrix hG := by
  refine sigmaBlock_ext_iff.mpr fun i j ↦ ?_
  rw [sigmaBlock_toMatrix, sigmaBlock_toMatrix]
  cases hG.uniquePath j i with
  | nil => rfl
  | cons hadj q =>
    let d : G.Dart := ⟨(j, _), hadj⟩
    have hinp : (S.padRankProfile hρ).inp d = padRow (S.inp d) := rfl
    change (S.padRankProfile hρ).walkTransfer d rfl q * (S.padRankProfile hρ).inp d =
      S.walkTransfer d rfl q * S.inp d
    rw [S.walkTransfer_padRankProfile hρ d rfl q, hinp, padCol_mul_padRow (hρ d)]

section Spinners

variable (S : TSSGenerator G m n σ R) {hG : G.IsTree} {r k i j : V}

/-- Rooted spinner operator `B^k_j = Inp^k_j` when `j` is the parent of `k` in `(G, r)`. -/
def TSSGenerator.spinnerB (hj : hG.IsChild r j k) : Matrix (σ ⟨(k, j), hj.adj.symm⟩) (n k) R :=
  S.inp ⟨(k, j), hj.adj.symm⟩
theorem TSSGenerator.spinnerB_def (hj : hG.IsChild r j k) :
    S.spinnerB hj = S.inp ⟨(k, j), hj.adj.symm⟩ := rfl
@[simp, grind =] theorem TSSGenerator.spinnerB_apply (hj : hG.IsChild r j k)
    (a : σ ⟨(k, j), hj.adj.symm⟩) (c : n k) : S.spinnerB hj a c = S.inp ⟨(k, j), hj.adj.symm⟩ a c :=
  rfl
/-- Rooted spinner operator `P^k_j = Inp^k_j` when `j` is a child of `k` in `(G, r)`. -/
def TSSGenerator.spinnerP (hj : hG.IsChild r k j) : Matrix (σ ⟨(k, j), hj.adj⟩) (n k) R :=
  S.inp ⟨(k, j), hj.adj⟩
theorem TSSGenerator.spinnerP_def (hj : hG.IsChild r k j) :
    S.spinnerP hj = S.inp ⟨(k, j), hj.adj⟩ := rfl
@[simp, grind =] theorem TSSGenerator.spinnerP_apply (hj : hG.IsChild r k j)
    (a : σ ⟨(k, j), hj.adj⟩) (c : n k) : S.spinnerP hj a c = S.inp ⟨(k, j), hj.adj⟩ a c := rfl
/-- Rooted spinner upward transfer `U^k_{i, j} = Trans^k_{i, j}` from child `j` to parent `i`. -/
def TSSGenerator.spinnerU (hi : hG.IsChild r i k) (hj : hG.IsChild r k j) :
    Matrix (σ ⟨(k, i), hi.adj.symm⟩) (σ ⟨(j, k), hj.adj.symm⟩) R :=
  S.trans ⟨(k, i), hi.adj.symm⟩ ⟨(j, k), hj.adj.symm⟩ rfl
theorem TSSGenerator.spinnerU_def (hi : hG.IsChild r i k) (hj : hG.IsChild r k j) :
    S.spinnerU hi hj = S.trans ⟨(k, i), hi.adj.symm⟩ ⟨(j, k), hj.adj.symm⟩ rfl := rfl
@[simp, grind =] theorem TSSGenerator.spinnerU_apply (hi : hG.IsChild r i k)
    (hj : hG.IsChild r k j) (a : σ ⟨(k, i), hi.adj.symm⟩) (b : σ ⟨(j, k), hj.adj.symm⟩) :
    S.spinnerU hi hj a b = S.trans ⟨(k, i), hi.adj.symm⟩ ⟨(j, k), hj.adj.symm⟩ rfl a b := rfl
/-- Rooted spinner sibling transfer `V^k_{i, j} = Trans^k_{i, j}` between children `j` and `i`. -/
def TSSGenerator.spinnerV (hi : hG.IsChild r k i) (hj : hG.IsChild r k j) :
    Matrix (σ ⟨(k, i), hi.adj⟩) (σ ⟨(j, k), hj.adj.symm⟩) R :=
  S.trans ⟨(k, i), hi.adj⟩ ⟨(j, k), hj.adj.symm⟩ rfl
theorem TSSGenerator.spinnerV_def (hi : hG.IsChild r k i) (hj : hG.IsChild r k j) :
    S.spinnerV hi hj = S.trans ⟨(k, i), hi.adj⟩ ⟨(j, k), hj.adj.symm⟩ rfl := rfl
@[simp, grind =] theorem TSSGenerator.spinnerV_apply (hi : hG.IsChild r k i)
    (hj : hG.IsChild r k j) (a : σ ⟨(k, i), hi.adj⟩) (b : σ ⟨(j, k), hj.adj.symm⟩) :
    S.spinnerV hi hj a b = S.trans ⟨(k, i), hi.adj⟩ ⟨(j, k), hj.adj.symm⟩ rfl a b := rfl
/-- Rooted spinner downward transfer `W^k_{i, j} = Trans^k_{i, j}` from parent `j` to child `i`. -/
def TSSGenerator.spinnerW (hi : hG.IsChild r k i) (hj : hG.IsChild r j k) :
    Matrix (σ ⟨(k, i), hi.adj⟩) (σ ⟨(j, k), hj.adj⟩) R :=
  S.trans ⟨(k, i), hi.adj⟩ ⟨(j, k), hj.adj⟩ rfl
theorem TSSGenerator.spinnerW_def (hi : hG.IsChild r k i) (hj : hG.IsChild r j k) :
    S.spinnerW hi hj = S.trans ⟨(k, i), hi.adj⟩ ⟨(j, k), hj.adj⟩ rfl := rfl
@[simp, grind =] theorem TSSGenerator.spinnerW_apply (hi : hG.IsChild r k i)
    (hj : hG.IsChild r j k) (a : σ ⟨(k, i), hi.adj⟩) (b : σ ⟨(j, k), hj.adj⟩) :
    S.spinnerW hi hj a b = S.trans ⟨(k, i), hi.adj⟩ ⟨(j, k), hj.adj⟩ rfl a b := rfl
/-- Rooted spinner output operator `C^k_i = Out^k_i` when `i` is a child of `k` in `(G, r)`. -/
def TSSGenerator.spinnerC (hi : hG.IsChild r k i) : Matrix (m k) (σ ⟨(i, k), hi.adj.symm⟩) R :=
  S.out ⟨(i, k), hi.adj.symm⟩
theorem TSSGenerator.spinnerC_def (hi : hG.IsChild r k i) :
    S.spinnerC hi = S.out ⟨(i, k), hi.adj.symm⟩ := rfl
@[simp, grind =] theorem TSSGenerator.spinnerC_apply (hi : hG.IsChild r k i) (x : m k)
    (b : σ ⟨(i, k), hi.adj.symm⟩) : S.spinnerC hi x b = S.out ⟨(i, k), hi.adj.symm⟩ x b := rfl
/-- Rooted spinner output operator `Q^k_i = Out^k_i` when `i` is the parent of `k` in `(G, r)`. -/
def TSSGenerator.spinnerQ (hi : hG.IsChild r i k) : Matrix (m k) (σ ⟨(i, k), hi.adj⟩) R :=
  S.out ⟨(i, k), hi.adj⟩
theorem TSSGenerator.spinnerQ_def (hi : hG.IsChild r i k) :
    S.spinnerQ hi = S.out ⟨(i, k), hi.adj⟩ := rfl
@[simp, grind =] theorem TSSGenerator.spinnerQ_apply (hi : hG.IsChild r i k) (x : m k)
    (b : σ ⟨(i, k), hi.adj⟩) : S.spinnerQ hi x b = S.out ⟨(i, k), hi.adj⟩ x b := rfl

end Spinners

/-- Predicate asserting that `T` admits a TSS representation over `(G, hG)` with rank profile
`ρ`. -/
def IsTSSWithRankProfile [Semiring R] (G : SimpleGraph V) (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (ρ : G.Dart → ℕ) : Prop :=
  ∃ S : TSSGenerator G m n (fun d ↦ Fin (ρ d)) R, S.toMatrix hG = T
theorem isTSSWithRankProfile_def [Semiring R] (G : SimpleGraph V) (hG : G.IsTree)
    (T : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (ρ : G.Dart → ℕ) :
    IsTSSWithRankProfile G hG T ρ =
      ∃ S : TSSGenerator G m n (fun d ↦ Fin (ρ d)) R, S.toMatrix hG = T := rfl
@[simp, grind =] theorem isTSSWithRankProfile_iff [Semiring R] {hG : G.IsTree}
    {T : Matrix (Σ i : V, m i) (Σ j : V, n j) R} {ρ : G.Dart → ℕ} :
    IsTSSWithRankProfile G hG T ρ ↔
      ∃ S : TSSGenerator G m n (fun d ↦ Fin (ρ d)) R, S.toMatrix hG = T := Iff.rfl

/-- Every finite-state TSS generator `S` realizes `IsTSSWithRankProfile` at `S.rankProfile`. -/
theorem TSSGenerator.isTSSWithRankProfile_toMatrix [Semiring R] [∀ d, Fintype (σ d)]
    (S : TSSGenerator G m n σ R) (hG : G.IsTree) :
    IsTSSWithRankProfile G hG (S.toMatrix hG) S.rankProfile :=
  ⟨S.reindexState fun d ↦ Fintype.equivFin (σ d), S.toMatrix_reindexState _ hG⟩

/-- Monotonicity of TSS rank profiles via zero-padding. -/
theorem IsTSSWithRankProfile.mono [Semiring R] {hG : G.IsTree}
    {T : Matrix (Σ i : V, m i) (Σ j : V, n j) R} {ρ₁ ρ₂ : G.Dart → ℕ}
    (hT : IsTSSWithRankProfile G hG T ρ₁) (hρ : ∀ d, ρ₁ d ≤ ρ₂ d) :
    IsTSSWithRankProfile G hG T ρ₂ := by
  obtain ⟨S, rfl⟩ := hT; exact ⟨S.padRankProfile hρ, S.toMatrix_padRankProfile hρ hG⟩

end TSSOperators

end MatrixDefs

end Papers.arxiv_2402_13381
