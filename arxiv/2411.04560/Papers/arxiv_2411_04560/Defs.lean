module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán L. Blázsik, Leila Vivien Nagy,
   "Characterization of graphs with orientable total domination number equal to $|V|-1$",
   arXiv:2411.04560 (v1), https://arxiv.org/abs/2411.04560v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.TotalDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for Orientable Total Domination and Characterizing Graph Families

This module formalizes the core definitions from Sections 1 and 2 of Blázsik and Nagy
(`arXiv:2411.04560v1`):

1. **Undirected and directed total domination (`exists_isUndirectedTotalDominatingSet_iff`,
   `IsTotalDominatingSet`, `totalDominationNumber`)**:
   total dominating subsets of simple graphs (using `SimpleGraph.IsTotalDominatingSet`,
   `SimpleGraph.HasNoIsolatedVertices`, and `SimpleGraph.totalDominationNumber` from
   `PaperLib.Combinatorics.TotalDomination.Basic`) and digraphs together with $\gamma_t(D)$.
2. **Valid orientations, class $\mathcal{C}$, and orientable total domination numbers
   (`IsValidOrientation`, `InClassC`, `upperOrientableTotalDomNumber`,
   `lowerOrientableTotalDomNumber`, `IsExtremalOrientation`)**:
   orientations in which every vertex has in-degree at least $1$, the class $\mathcal{C}$ of
   finite simple graphs admitting a valid orientation, $\DOM_t(G)$, $\dom_t(G)$, and extremal
   orientations attaining $\gamma_t(D) = |V(G)| - 1$.
3. **Graph families (`vertexDegree`, `IsDisjointUnionOfCycles`, `InFamilyF`, `InFamilyF1`,
   `InFamilyF2`, `InFamilyF3`, `InFamilyF3Literal`)**:
   the structural graph families characterizing $\DOM_t(G) = |V(G)| - 1$ and
   $\dom_t(G) = |V(G)| - 1$ (using `SimpleGraph.diamondGraph` from
   `PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection` for $K_4 - e$).

## Main declarations

- `Papers.arxiv_2411_04560.exists_isUndirectedTotalDominatingSet_iff`,
  `Papers.arxiv_2411_04560.IsTotalDominatingSet`,
  `Papers.arxiv_2411_04560.totalDominationNumber`
- `Papers.arxiv_2411_04560.IsValidOrientation`,
  `Papers.arxiv_2411_04560.InClassC`,
  `Papers.arxiv_2411_04560.upperOrientableTotalDomNumber`,
  `Papers.arxiv_2411_04560.lowerOrientableTotalDomNumber`,
  `Papers.arxiv_2411_04560.IsExtremalOrientation`
- `Papers.arxiv_2411_04560.vertexDegree`,
  `Papers.arxiv_2411_04560.IsDisjointUnionOfCycles`,
  `Papers.arxiv_2411_04560.InFamilyF`,
  `Papers.arxiv_2411_04560.InFamilyF1`,
  `Papers.arxiv_2411_04560.InFamilyF2`,
  `Papers.arxiv_2411_04560.InFamilyF3`,
  `Papers.arxiv_2411_04560.InFamilyF3Literal`

## Source correspondence

- `orientable_total_dom_ZLB_LVN.tex` (`arXiv:2411.04560v1`):
  - Section 1 (pp. 1–3): undirected and directed total domination, valid orientations, class
    $\mathcal{C}$, $\DOM_t(G)$, $\dom_t(G)$, and families $\mathcal{F}, \mathcal{F}_1,
    \mathcal{F}_2, \mathcal{F}_3$.
  - Section 2 (p. 3): extremal orientations.

## Formalization notes

- In the Introduction (Section 1, p. 2), when $R \in \mathcal{F}_1$ has $d_R(w_k) = 3$ and the two
  degree-$3$ vertices $x, y \in V(R) \setminus \{w_k\}$ both lie on the same cycle component $C$
  of $R - (\{s\} \cup W)$, the informal wording states that it does not matter which neighbor of
  $y$ on $C$ is joined to $s$; in Section 3 (p. 9), the proof specifies that $s$ must dominate the
  two out-neighbors of $x$ and $y$ under a consistent cyclic orientation of $C$. `InFamilyF3`
  encodes the consistent cycle-orientation condition from Section 3, while `InFamilyF3Literal`
  records the unrestricted wording for the counterexample in `ExtremalExamples.lean`.
-/

public section

namespace Papers.arxiv_2411_04560

open Finset SimpleGraph

/-! ### 1. Undirected and Directed Total Domination -/

abbrev _root_.SimpleGraph.IsTotalDominatingSet {V : Type*} (G : SimpleGraph V) (S : Set V) :
    Prop :=
  PaperLib.SimpleGraph.IsTotalDominatingSet G S

section TotalDomination

variable {V : Type*}

/-- On a simple graph `G`, a total dominating set exists iff `G` is isolate-free
(`G.HasNoIsolatedVertices`; Section 1, p. 1). -/
theorem exists_isUndirectedTotalDominatingSet_iff (G : SimpleGraph V) :
    (∃ S : Set V, G.IsTotalDominatingSet S) ↔ G.HasNoIsolatedVertices :=
  ⟨fun ⟨_, hS⟩ ↦ PaperLib.SimpleGraph.IsTotalDominatingSet.hasNoIsolatedVertices hS,
    fun hG ↦ ⟨Set.univ, (PaperLib.SimpleGraph.isTotalDominatingSet_univ_iff G).mpr hG⟩⟩

/-- A finite vertex subset `S : Finset V` is a *total dominating set* of a digraph `D` if every
vertex `v : V` has an in-neighbor in `S`. -/
def IsTotalDominatingSet (D : Digraph V) (S : Finset V) : Prop :=
  ∀ v : V, ∃ u ∈ S, D.Adj u v

/-- Definitional unfolding of `IsTotalDominatingSet`. -/
lemma isTotalDominatingSet_def (D : Digraph V) (S : Finset V) :
    IsTotalDominatingSet D S = ∀ v : V, ∃ u ∈ S, D.Adj u v := by rfl

@[simp, grind =]
theorem isTotalDominatingSet_iff {D : Digraph V} {S : Finset V} :
    IsTotalDominatingSet D S ↔ ∀ v : V, ∃ u ∈ S, D.Adj u v := by rfl

/-- Total domination is upward closed under subset inclusion. -/
theorem IsTotalDominatingSet.mono {D : Digraph V} {S T : Finset V}
    (hS : IsTotalDominatingSet D S) (hST : S ⊆ T) : IsTotalDominatingSet D T := by
  intro v
  obtain ⟨u, huS, huv⟩ := hS v
  exact ⟨u, hST huS, huv⟩

/-- On a finite vertex type, `Finset.univ` is a total dominating set iff every vertex has positive
indegree. -/
theorem isTotalDominatingSet_univ_iff [Fintype V] {D : Digraph V} :
    IsTotalDominatingSet D Finset.univ ↔ ∀ v : V, 1 ≤ D.inDegree v := by
  simp only [isTotalDominatingSet_iff, mem_univ, true_and, Nat.one_le_iff_ne_zero,
    ← Nat.pos_iff_ne_zero, D.inDegree_pos_iff]

/-- Every vertex in a digraph admitting a total dominating set has positive indegree. -/
theorem IsTotalDominatingSet.one_le_inDegree [Fintype V] {D : Digraph V} {S : Finset V}
    (hS : IsTotalDominatingSet D S) (v : V) : 1 ≤ D.inDegree v :=
  isTotalDominatingSet_univ_iff.mp (hS.mono (subset_univ S)) v

/-- The *total domination number* $\gamma_t(D)$ of a digraph `D`: the minimum cardinality of a
finite total dominating set of `D` (defaulting to `0` when none exists). -/
noncomputable def totalDominationNumber (D : Digraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsTotalDominatingSet D S ∧ S.card = k}

/-- Definitional unfolding of `totalDominationNumber`. -/
lemma totalDominationNumber_def (D : Digraph V) :
    totalDominationNumber D =
      sInf {k : ℕ | ∃ S : Finset V, IsTotalDominatingSet D S ∧ S.card = k} := by rfl

/-- Every total dominating set has cardinality at least `totalDominationNumber D`. -/
theorem totalDominationNumber_le_of_isTotalDominatingSet {D : Digraph V}
    {S : Finset V} (hS : IsTotalDominatingSet D S) : totalDominationNumber D ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- When `D` admits a total dominating set, there exists one achieving `totalDominationNumber D`. -/
theorem exists_isTotalDominatingSet_card_eq {D : Digraph V}
    (hex : ∃ S : Finset V, IsTotalDominatingSet D S) :
    ∃ S : Finset V, IsTotalDominatingSet D S ∧ S.card = totalDominationNumber D := by
  obtain ⟨S₀, hS₀⟩ := hex
  have hmem : S₀.card ∈ {k : ℕ | ∃ S : Finset V, IsTotalDominatingSet D S ∧ S.card = k} :=
    ⟨S₀, hS₀, rfl⟩
  exact Nat.sInf_mem ⟨S₀.card, hmem⟩

/-- Characterization of lower bounds on `totalDominationNumber D` when a total dominating set
exists. -/
theorem le_totalDominationNumber_iff {D : Digraph V}
    (hex : ∃ S : Finset V, IsTotalDominatingSet D S) {m : ℕ} :
    m ≤ totalDominationNumber D ↔ ∀ S : Finset V, IsTotalDominatingSet D S → m ≤ S.card := by
  refine ⟨fun hm S hS ↦ hm.trans (totalDominationNumber_le_of_isTotalDominatingSet hS), fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := exists_isTotalDominatingSet_card_eq hex
  exact hcard ▸ h S hS

/-- For any digraph on a finite vertex type, `totalDominationNumber D ≤ Fintype.card V`. -/
theorem totalDominationNumber_le_card [Fintype V] (D : Digraph V) :
    totalDominationNumber D ≤ Fintype.card V := by
  by_cases hex : ∃ S : Finset V, IsTotalDominatingSet D S
  · obtain ⟨S, _, hcard⟩ := exists_isTotalDominatingSet_card_eq hex
    exact hcard ▸ S.card_le_univ
  · have hemp : {k : ℕ | ∃ S : Finset V, IsTotalDominatingSet D S ∧ S.card = k} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro S hS _
      exact hex ⟨S, hS⟩
    rw [totalDominationNumber_def, hemp, Nat.sInf_empty]
    exact Nat.zero_le _

end TotalDomination

/-! ### 2. Valid Orientations, Class C, and Orientable Total Domination Numbers -/

section OrientableTotalDomination

variable {V : Type*} [Fintype V]

/-- An orientation `D` of a finite simple graph `G` is *valid* if every vertex has indegree at
least `1`. -/
def IsValidOrientation (G : SimpleGraph V) (D : Digraph V) : Prop :=
  D.IsOrientationOf G ∧ ∀ v : V, 1 ≤ D.inDegree v

/-- Definitional unfolding of `IsValidOrientation`. -/
lemma isValidOrientation_def (G : SimpleGraph V) (D : Digraph V) :
    IsValidOrientation G D = (D.IsOrientationOf G ∧ ∀ v : V, 1 ≤ D.inDegree v) := by rfl

@[simp, grind =]
theorem isValidOrientation_iff {G : SimpleGraph V} {D : Digraph V} :
    IsValidOrientation G D ↔ D.IsOrientationOf G ∧ ∀ v : V, 1 ≤ D.inDegree v := by rfl

/-- Every valid orientation admits `Finset.univ` as a total dominating set. -/
theorem IsValidOrientation.isTotalDominatingSet_univ {G : SimpleGraph V} {D : Digraph V}
    (hD : IsValidOrientation G D) : IsTotalDominatingSet D Finset.univ :=
  isTotalDominatingSet_univ_iff.mpr hD.2

/-- Every valid orientation admits a total dominating set of minimum size. -/
theorem IsValidOrientation.exists_min_totalDominatingSet {G : SimpleGraph V}
    {D : Digraph V} (hD : IsValidOrientation G D) :
    ∃ S : Finset V, IsTotalDominatingSet D S ∧ S.card = totalDominationNumber D :=
  exists_isTotalDominatingSet_card_eq ⟨Finset.univ, hD.isTotalDominatingSet_univ⟩

/-- Class $\mathcal{C}$: finite simple graphs admitting at least one valid orientation. -/
def InClassC (G : SimpleGraph V) : Prop :=
  ∃ D : Digraph V, IsValidOrientation G D

/-- Definitional unfolding of `InClassC`. -/
lemma inClassC_def (G : SimpleGraph V) :
    InClassC G = ∃ D : Digraph V, IsValidOrientation G D := by rfl

@[simp, grind =]
theorem inClassC_iff {G : SimpleGraph V} :
    InClassC G ↔ ∃ D : Digraph V, IsValidOrientation G D := by rfl

/-- The *upper orientable total domination number* $\DOM_t(G)$ of a finite simple graph `G`:
the maximum of $\gamma_t(D)$ over all valid orientations `D` of `G` (defaulting to `0` when
`G ∉ InClassC`). -/
noncomputable def upperOrientableTotalDomNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ D : Digraph V, IsValidOrientation G D ∧ totalDominationNumber D = k}

/-- Definitional unfolding of `upperOrientableTotalDomNumber`. -/
lemma upperOrientableTotalDomNumber_def (G : SimpleGraph V) :
    upperOrientableTotalDomNumber G =
      sSup {k : ℕ | ∃ D : Digraph V, IsValidOrientation G D ∧ totalDominationNumber D = k} := by rfl

/-- The *lower orientable total domination number* $\dom_t(G)$ of a finite simple graph `G`:
the minimum of $\gamma_t(D)$ over all valid orientations `D` of `G` (defaulting to `0` when
`G ∉ InClassC`). -/
noncomputable def lowerOrientableTotalDomNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ D : Digraph V, IsValidOrientation G D ∧ totalDominationNumber D = k}

/-- Definitional unfolding of `lowerOrientableTotalDomNumber`. -/
lemma lowerOrientableTotalDomNumber_def (G : SimpleGraph V) :
    lowerOrientableTotalDomNumber G =
      sInf {k : ℕ | ∃ D : Digraph V, IsValidOrientation G D ∧ totalDominationNumber D = k} := by rfl

private lemma bddAbove_validOrientation_domNumbers (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ D : Digraph V, IsValidOrientation G D ∧ totalDominationNumber D = k} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨D, _, rfl⟩
  exact totalDominationNumber_le_card D

/-- Every valid orientation `D` satisfies
`totalDominationNumber D ≤ upperOrientableTotalDomNumber G`. -/
theorem totalDominationNumber_le_upperOrientableTotalDomNumber {G : SimpleGraph V}
    {D : Digraph V} (hD : IsValidOrientation G D) :
    totalDominationNumber D ≤ upperOrientableTotalDomNumber G :=
  le_csSup (bddAbove_validOrientation_domNumbers G) ⟨D, hD, rfl⟩

/-- Every valid orientation `D` satisfies
`lowerOrientableTotalDomNumber G ≤ totalDominationNumber D`. -/
theorem lowerOrientableTotalDomNumber_le_totalDominationNumber {G : SimpleGraph V}
    {D : Digraph V} (hD : IsValidOrientation G D) :
    lowerOrientableTotalDomNumber G ≤ totalDominationNumber D :=
  Nat.sInf_le ⟨D, hD, rfl⟩

/-- For `G ∈ InClassC`, `lowerOrientableTotalDomNumber G ≤ upperOrientableTotalDomNumber G`. -/
theorem InClassC.lowerOrientableTotalDomNumber_le_upper {G : SimpleGraph V} (hG : InClassC G) :
    lowerOrientableTotalDomNumber G ≤ upperOrientableTotalDomNumber G := by
  obtain ⟨D, hD⟩ := hG
  exact (lowerOrientableTotalDomNumber_le_totalDominationNumber hD).trans
    (totalDominationNumber_le_upperOrientableTotalDomNumber hD)

/-- For `G ∈ InClassC`, there exists a valid orientation achieving
`upperOrientableTotalDomNumber G`. -/
theorem InClassC.exists_isValidOrientation_eq_upper {G : SimpleGraph V} (hG : InClassC G) :
    ∃ D : Digraph V, IsValidOrientation G D ∧
      totalDominationNumber D = upperOrientableTotalDomNumber G := by
  obtain ⟨D₀, hD₀⟩ := hG
  have hmem : totalDominationNumber D₀ ∈
      {k : ℕ | ∃ D : Digraph V, IsValidOrientation G D ∧ totalDominationNumber D = k} :=
    ⟨D₀, hD₀, rfl⟩
  exact Nat.sSup_mem ⟨totalDominationNumber D₀, hmem⟩ (bddAbove_validOrientation_domNumbers G)

/-- For `G ∈ InClassC`, there exists a valid orientation achieving
`lowerOrientableTotalDomNumber G`. -/
theorem InClassC.exists_isValidOrientation_eq_lower {G : SimpleGraph V} (hG : InClassC G) :
    ∃ D : Digraph V, IsValidOrientation G D ∧
      totalDominationNumber D = lowerOrientableTotalDomNumber G := by
  obtain ⟨D₀, hD₀⟩ := hG
  have hmem : totalDominationNumber D₀ ∈
      {k : ℕ | ∃ D : Digraph V, IsValidOrientation G D ∧ totalDominationNumber D = k} :=
    ⟨D₀, hD₀, rfl⟩
  exact Nat.sInf_mem ⟨totalDominationNumber D₀, hmem⟩

/-- Upper bound characterization of `upperOrientableTotalDomNumber G` for `G ∈ InClassC`. -/
theorem upperOrientableTotalDomNumber_le_iff {G : SimpleGraph V} (hG : InClassC G) {m : ℕ} :
    upperOrientableTotalDomNumber G ≤ m ↔
      ∀ D : Digraph V, IsValidOrientation G D → totalDominationNumber D ≤ m := by
  refine ⟨fun hm D hD ↦ (totalDominationNumber_le_upperOrientableTotalDomNumber hD).trans hm,
    fun h ↦ ?_⟩
  obtain ⟨D, hD, hcard⟩ := hG.exists_isValidOrientation_eq_upper
  exact hcard ▸ h D hD

/-- Lower bound characterization of `lowerOrientableTotalDomNumber G` for `G ∈ InClassC`. -/
theorem le_lowerOrientableTotalDomNumber_iff {G : SimpleGraph V} (hG : InClassC G) {m : ℕ} :
    m ≤ lowerOrientableTotalDomNumber G ↔
      ∀ D : Digraph V, IsValidOrientation G D → m ≤ totalDominationNumber D := by
  refine ⟨fun hm D hD ↦ hm.trans (lowerOrientableTotalDomNumber_le_totalDominationNumber hD),
    fun h ↦ ?_⟩
  obtain ⟨D, hD, hcard⟩ := hG.exists_isValidOrientation_eq_lower
  exact hcard ▸ h D hD

/-- `upperOrientableTotalDomNumber G ≤ Fintype.card V` for every finite simple graph `G`. -/
theorem upperOrientableTotalDomNumber_le_card (G : SimpleGraph V) :
    upperOrientableTotalDomNumber G ≤ Fintype.card V := by
  by_cases hG : InClassC G
  · obtain ⟨D, _, hcard⟩ := hG.exists_isValidOrientation_eq_upper
    exact hcard ▸ totalDominationNumber_le_card D
  · have hemp :
        {k : ℕ | ∃ D : Digraph V, IsValidOrientation G D ∧ totalDominationNumber D = k} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro D hD _
      exact hG ⟨D, hD⟩
    rw [upperOrientableTotalDomNumber_def, hemp, csSup_empty]
    exact Nat.zero_le _

/-- A valid orientation `D` of a finite simple graph `G` is *extremal* if
$\gamma_t(D) = |V(G)| - 1$. -/
def IsExtremalOrientation (G : SimpleGraph V) (D : Digraph V) : Prop :=
  IsValidOrientation G D ∧ totalDominationNumber D = Fintype.card V - 1

/-- Definitional unfolding of `IsExtremalOrientation`. -/
lemma isExtremalOrientation_def (G : SimpleGraph V) (D : Digraph V) :
    IsExtremalOrientation G D =
      (IsValidOrientation G D ∧ totalDominationNumber D = Fintype.card V - 1) := by rfl

@[simp, grind =]
theorem isExtremalOrientation_iff {G : SimpleGraph V} {D : Digraph V} :
    IsExtremalOrientation G D ↔
      IsValidOrientation G D ∧ totalDominationNumber D = Fintype.card V - 1 := by rfl

end OrientableTotalDomination

/-! ### 3. Characterizing Graph Families F, F₁, F₂, F₃ and Small Graphs -/

section GraphFamilies

variable {V : Type*}

/-- The undirected degree $d_G(v) = |N_G(v)|$ defined via `Set.ncard` without decidability
arguments (agreeing with `SimpleGraph.degree` whenever decidable). -/
noncomputable def vertexDegree (G : SimpleGraph V) (v : V) : ℕ :=
  (G.neighborSet v).ncard

/-- Definitional unfolding of `vertexDegree`. -/
lemma vertexDegree_def (G : SimpleGraph V) (v : V) :
    vertexDegree G v = (G.neighborSet v).ncard := by rfl

/-- On a finite neighbor set, `vertexDegree G v` coincides with `G.degree v`. -/
theorem vertexDegree_eq_degree (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    vertexDegree G v = G.degree v := by
  classical
  rw [vertexDegree_def, Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1

/-- A simple graph `H` on a finite vertex type is a *disjoint union of cycles* if every vertex
has degree `2` (each connected component is a cycle of length $\ge 3$, including the empty union on
an empty vertex type). -/
def IsDisjointUnionOfCycles (H : SimpleGraph V) : Prop :=
  ∀ v : V, vertexDegree H v = 2

/-- Definitional unfolding of `IsDisjointUnionOfCycles`. -/
lemma isDisjointUnionOfCycles_def (H : SimpleGraph V) :
    IsDisjointUnionOfCycles H = ∀ v : V, vertexDegree H v = 2 := by rfl

@[simp, grind =]
theorem isDisjointUnionOfCycles_iff {H : SimpleGraph V} :
    IsDisjointUnionOfCycles H ↔ ∀ v : V, vertexDegree H v = 2 := by rfl

/-- Family $\mathcal{F}_2$: connected finite simple graphs `G` possessing a vertex `s` such that
$d_G(s) \ge 2$ and $G - s$ is a nonempty vertex-disjoint union of $\ell \ge 1$ cycles (by
connectedness, `s` is adjacent to at least one vertex in each cycle component, and
$\delta(G) \ge 2$). -/
def InFamilyF2 (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ s : V, 2 ≤ vertexDegree G s ∧ Nonempty {v : V // v ≠ s} ∧
    IsDisjointUnionOfCycles (G.induce {v : V | v ≠ s})

/-- Definitional unfolding of `InFamilyF2`. -/
lemma inFamilyF2_def (G : SimpleGraph V) :
    InFamilyF2 G = (G.Connected ∧ ∃ s : V, 2 ≤ vertexDegree G s ∧ Nonempty {v : V // v ≠ s} ∧
      IsDisjointUnionOfCycles (G.induce {v : V | v ≠ s})) := by rfl

@[simp, grind =]
theorem inFamilyF2_iff {G : SimpleGraph V} :
    InFamilyF2 G ↔ G.Connected ∧ ∃ s : V, 2 ≤ vertexDegree G s ∧ Nonempty {v : V // v ≠ s} ∧
      IsDisjointUnionOfCycles (G.induce {v : V | v ≠ s}) := by rfl

/-- Helper predicate specifying that `w : Fin (k + 1) ↪ V` (`1 ≤ k`) is the spine path
$s = w_0, w_1, \dots, w_k$ of a graph in $\mathcal{F}_1$, with $d_G(w_0) = 1$, $d_G(w_k) \ge 2$,
all non-path edges touching `Set.range w` incident to `w_k`, and $G - \{w_0, \dots, w_k\}$ a
disjoint union of $\ell \ge 0$ cycles. -/
def IsF1Spine (G : SimpleGraph V) (k : ℕ) (w : Fin (k + 1) ↪ V) : Prop :=
  1 ≤ k ∧
  vertexDegree G (w 0) = 1 ∧
  2 ≤ vertexDegree G (w (Fin.last k)) ∧
  (∀ i : Fin k, G.Adj (w i.castSucc) (w i.succ)) ∧
  (∀ u ∈ Set.range w, ∀ v : V, G.Adj u v →
    u = w (Fin.last k) ∨ v = w (Fin.last k) ∨
    ∃ i : Fin k, (u = w i.castSucc ∧ v = w i.succ) ∨ (u = w i.succ ∧ v = w i.castSucc)) ∧
  IsDisjointUnionOfCycles (G.induce {x : V | x ∉ Set.range w})

/-- Definitional unfolding of `IsF1Spine`. -/
lemma isF1Spine_def (G : SimpleGraph V) (k : ℕ) (w : Fin (k + 1) ↪ V) :
    IsF1Spine G k w =
      (1 ≤ k ∧
      vertexDegree G (w 0) = 1 ∧
      2 ≤ vertexDegree G (w (Fin.last k)) ∧
      (∀ i : Fin k, G.Adj (w i.castSucc) (w i.succ)) ∧
      (∀ u ∈ Set.range w, ∀ v : V, G.Adj u v →
        u = w (Fin.last k) ∨ v = w (Fin.last k) ∨
        ∃ i : Fin k, (u = w i.castSucc ∧ v = w i.succ) ∨ (u = w i.succ ∧ v = w i.castSucc)) ∧
      IsDisjointUnionOfCycles (G.induce {x : V | x ∉ Set.range w})) := by rfl

@[simp, grind =]
theorem isF1Spine_iff {G : SimpleGraph V} {k : ℕ} {w : Fin (k + 1) ↪ V} :
    IsF1Spine G k w ↔
      1 ≤ k ∧
      vertexDegree G (w 0) = 1 ∧
      2 ≤ vertexDegree G (w (Fin.last k)) ∧
      (∀ i : Fin k, G.Adj (w i.castSucc) (w i.succ)) ∧
      (∀ u ∈ Set.range w, ∀ v : V, G.Adj u v →
        u = w (Fin.last k) ∨ v = w (Fin.last k) ∨
        ∃ i : Fin k, (u = w i.castSucc ∧ v = w i.succ) ∨ (u = w i.succ ∧ v = w i.castSucc)) ∧
      IsDisjointUnionOfCycles (G.induce {x : V | x ∉ Set.range w}) := by rfl

/-- Family $\mathcal{F}_1$: connected finite simple graphs `G` admitting a spine path
$s = w_0, w_1, \dots, w_k$ ($k \ge 1$) with unique degree-$1$ vertex $s$, $d_G(w_k) \ge 2$,
all additional edges incident to $w_k$, and $G - \{s, w_1, \dots, w_k\}$ a disjoint union of
$\ell \ge 0$ cycles. -/
def InFamilyF1 (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ (k : ℕ) (w : Fin (k + 1) ↪ V), IsF1Spine G k w

/-- Definitional unfolding of `InFamilyF1`. -/
lemma inFamilyF1_def (G : SimpleGraph V) :
    InFamilyF1 G = (G.Connected ∧ ∃ (k : ℕ) (w : Fin (k + 1) ↪ V), IsF1Spine G k w) := by rfl

@[simp, grind =]
theorem inFamilyF1_iff {G : SimpleGraph V} :
    InFamilyF1 G ↔ G.Connected ∧ ∃ (k : ℕ) (w : Fin (k + 1) ↪ V), IsF1Spine G k w := by rfl

/-- Family $\mathcal{F}$ of Anderson–Dravec–Johnston–Kuenzel: finite graphs in $\mathcal{F}_1$
consisting of a cycle of length at least $3$ with a nontrivial path attached at one vertex (the case
$\ell = 0$ and $d_G(w_k) = 2$ of $\mathcal{F}_1$). -/
def InFamilyF (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ (k : ℕ) (w : Fin (k + 1) ↪ V),
    IsF1Spine G k w ∧ vertexDegree G (w (Fin.last k)) = 2 ∧ IsEmpty {x : V | x ∉ Set.range w}

/-- Definitional unfolding of `InFamilyF`. -/
lemma inFamilyF_def (G : SimpleGraph V) :
    InFamilyF G = (G.Connected ∧ ∃ (k : ℕ) (w : Fin (k + 1) ↪ V),
      IsF1Spine G k w ∧ vertexDegree G (w (Fin.last k)) = 2 ∧
      IsEmpty {x : V | x ∉ Set.range w}) := by rfl

@[simp, grind =]
theorem inFamilyF_iff {G : SimpleGraph V} :
    InFamilyF G ↔ G.Connected ∧ ∃ (k : ℕ) (w : Fin (k + 1) ↪ V),
      IsF1Spine G k w ∧ vertexDegree G (w (Fin.last k)) = 2 ∧
      IsEmpty {x : V | x ∉ Set.range w} := by rfl

/-- Canonical out-neighbor target $\tau(x)$ of a degree-$3$ vertex $x \in V(R) \setminus \{w_k\}$
with respect to a spine `w : Fin (k + 1) ↪ V` and an orientation `oc` of `R.induce (Set.range w)ᶜ`:
if $x = w_i$ ($i \ge 1$), $\tau(x) = w_{i-1}$; if $x \notin \mathrm{range}(w)$, $\tau(x)$ is the
out-neighbor of $x$ in `oc`. -/
noncomputable def f1TargetOf (k : ℕ) (w : Fin (k + 1) ↪ V)
    (oc : Digraph {x : V | x ∉ Set.range w}) (x : V) : V := by
  classical
  exact if hx : x ∈ Set.range w then
    let i := Classical.choose hx
    if hi : 0 < i.1 then w ⟨i.1 - 1, by omega⟩ else x
  else
    let z : {x : V | x ∉ Set.range w} := ⟨x, hx⟩
    if h : ∃ y : {x : V | x ∉ Set.range w}, oc.Adj z y then (Classical.choose h).1 else x

/-- On a spine vertex `w i` with `0 < i.1`, `f1TargetOf k w oc (w i) = w ⟨i.1 - 1, _⟩`. -/
@[simp]
theorem f1TargetOf_apply_spine (k : ℕ) (w : Fin (k + 1) ↪ V)
    (oc : Digraph {x : V | x ∉ Set.range w}) (i : Fin (k + 1)) (hi : 0 < i.1) :
    f1TargetOf k w oc (w i) = w ⟨i.1 - 1, by omega⟩ := by
  have hx : w i ∈ Set.range w := ⟨i, rfl⟩
  unfold f1TargetOf
  dsimp only
  split_ifs with h0
  · have hi_eq : Classical.choose hx = i := w.injective (Classical.choose_spec hx)
    apply congrArg w
    apply Fin.ext
    exact congrArg (fun x : Fin (k + 1) ↦ x.1 - 1) hi_eq
  · have hi_eq : Classical.choose hx = i := w.injective (Classical.choose_spec hx)
    exact False.elim (h0 (hi_eq.symm ▸ hi))

/-- Outside `Set.range w`, when `oc.outNeighborSet ⟨x, hx⟩ = {y}`, `f1TargetOf k w oc x = y.1`. -/
theorem f1TargetOf_apply_outside {k : ℕ} {w : Fin (k + 1) ↪ V}
    {oc : Digraph {x : V | x ∉ Set.range w}} {x : V} (hx : x ∉ Set.range w)
    {y : {z : V | z ∉ Set.range w}} (hy : oc.outNeighborSet ⟨x, hx⟩ = {y}) :
    f1TargetOf k w oc x = y.1 := by
  have hex : ∃ y' : {z : V | z ∉ Set.range w}, oc.Adj ⟨x, hx⟩ y' := by
    refine ⟨y, ?_⟩
    have : y ∈ oc.outNeighborSet ⟨x, hx⟩ := by rw [hy]; exact Set.mem_singleton y
    exact this
  simp only [f1TargetOf, hx, ↓reduceDIte, hex]
  have hmem : Classical.choose hex ∈ oc.outNeighborSet ⟨x, hx⟩ := Classical.choose_spec hex
  rw [hy, Set.mem_singleton_iff] at hmem
  exact congrArg Subtype.val hmem

/-- Family $\mathcal{F}_3$: connected finite simple graphs `G` obtained from a graph
$R \in \mathcal{F}_1$ (with spine $s = w_0, w_1, \dots, w_k$) by adding $1$ or $2$ edges incident
to $s$, where when $2$ edges $s u_1, s u_2$ ($u_1 \neq u_2$) are added, either
(a) $k > 1$ and $w_k \in \{u_1, u_2\}$, or
(b) $d_R(w_k) \le 3$ and there exists a cyclic orientation `oc` of $R - \{s, w_1, \dots, w_k\}$
(`∀ z, (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1`) such that every vertex
$x \in V \setminus \{w_k\}$ of degree $3$ in $R$ satisfies `f1TargetOf k w oc x ∈ {u₁, u₂}`. -/
def InFamilyF3 (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ (R : SimpleGraph V) (k : ℕ) (w : Fin (k + 1) ↪ V),
    InFamilyF1 R ∧ IsF1Spine R k w ∧ R ≤ G ∧
    (∀ u v : V, G.Adj u v → ¬ R.Adj u v → u = w 0 ∨ v = w 0) ∧
    let added : Set V := {v : V | ¬ R.Adj (w 0) v ∧ G.Adj (w 0) v}
    (added.ncard = 1 ∨
      (added.ncard = 2 ∧
        ((1 < k ∧ w (Fin.last k) ∈ added) ∨
          (vertexDegree R (w (Fin.last k)) ≤ 3 ∧
            ∃ oc : Digraph {x : V | x ∉ Set.range w},
              oc.IsOrientationOf (R.induce {x : V | x ∉ Set.range w}) ∧
              (∀ z : {x : V | x ∉ Set.range w},
                (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1) ∧
              ∀ x : V, x ≠ w (Fin.last k) → vertexDegree R x = 3 →
                f1TargetOf k w oc x ∈ added))))

/-- Definitional unfolding of `InFamilyF3`. -/
lemma inFamilyF3_def (G : SimpleGraph V) :
    InFamilyF3 G =
      (G.Connected ∧ ∃ (R : SimpleGraph V) (k : ℕ) (w : Fin (k + 1) ↪ V),
        InFamilyF1 R ∧ IsF1Spine R k w ∧ R ≤ G ∧
        (∀ u v : V, G.Adj u v → ¬ R.Adj u v → u = w 0 ∨ v = w 0) ∧
        let added : Set V := {v : V | ¬ R.Adj (w 0) v ∧ G.Adj (w 0) v}
        (added.ncard = 1 ∨
          (added.ncard = 2 ∧
            ((1 < k ∧ w (Fin.last k) ∈ added) ∨
              (vertexDegree R (w (Fin.last k)) ≤ 3 ∧
                ∃ oc : Digraph {x : V | x ∉ Set.range w},
                  oc.IsOrientationOf (R.induce {x : V | x ∉ Set.range w}) ∧
                  (∀ z : {x : V | x ∉ Set.range w},
                    (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1) ∧
                  ∀ x : V, x ≠ w (Fin.last k) → vertexDegree R x = 3 →
                    f1TargetOf k w oc x ∈ added))))) := by rfl

@[simp, grind =]
theorem inFamilyF3_iff {G : SimpleGraph V} :
    InFamilyF3 G ↔
      G.Connected ∧ ∃ (R : SimpleGraph V) (k : ℕ) (w : Fin (k + 1) ↪ V),
        InFamilyF1 R ∧ IsF1Spine R k w ∧ R ≤ G ∧
        (∀ u v : V, G.Adj u v → ¬ R.Adj u v → u = w 0 ∨ v = w 0) ∧
        let added : Set V := {v : V | ¬ R.Adj (w 0) v ∧ G.Adj (w 0) v}
        (added.ncard = 1 ∨
          (added.ncard = 2 ∧
            ((1 < k ∧ w (Fin.last k) ∈ added) ∨
              (vertexDegree R (w (Fin.last k)) ≤ 3 ∧
                ∃ oc : Digraph {x : V | x ∉ Set.range w},
                  oc.IsOrientationOf (R.induce {x : V | x ∉ Set.range w}) ∧
                  (∀ z : {x : V | x ∉ Set.range w},
                    (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1) ∧
                  ∀ x : V, x ≠ w (Fin.last k) → vertexDegree R x = 3 →
                    f1TargetOf k w oc x ∈ added)))) := by rfl

/-- Literal wording of $\mathcal{F}_3$ from Section 1 (p. 2) when $d_R(w_k) = 3$: each of the two
degree-$3$ vertices $x, y \in V(R) \setminus \{w_k\}$ has an independently chosen neighbor
adjacent to $s$ (requiring $w_{i-1}$ if the vertex is $w_i \in W$, or any cycle neighbor if the
vertex lies on a cycle component, without requiring cyclic consistency when $x, y$ share a
cycle). -/
def InFamilyF3Literal (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ (R : SimpleGraph V) (k : ℕ) (w : Fin (k + 1) ↪ V),
    InFamilyF1 R ∧ IsF1Spine R k w ∧ R ≤ G ∧
    (∀ u v : V, G.Adj u v → ¬ R.Adj u v → u = w 0 ∨ v = w 0) ∧
    let added : Set V := {v : V | ¬ R.Adj (w 0) v ∧ G.Adj (w 0) v}
    added.ncard = 2 ∧ ¬ (1 < k ∧ w (Fin.last k) ∈ added) ∧
    vertexDegree R (w (Fin.last k)) = 3 ∧
    ∀ x : V, x ≠ w (Fin.last k) → vertexDegree R x = 3 →
      (∃ (i : Fin (k + 1)) (hi : 0 < i.1), x = w i ∧ w ⟨i.1 - 1, by omega⟩ ∈ added) ∨
      (x ∉ Set.range w ∧ ∃ y ∈ added, y ∉ Set.range w ∧ R.Adj x y)

/-- Definitional unfolding of `InFamilyF3Literal`. -/
lemma inFamilyF3Literal_def (G : SimpleGraph V) :
    InFamilyF3Literal G =
      (G.Connected ∧ ∃ (R : SimpleGraph V) (k : ℕ) (w : Fin (k + 1) ↪ V),
        InFamilyF1 R ∧ IsF1Spine R k w ∧ R ≤ G ∧
        (∀ u v : V, G.Adj u v → ¬ R.Adj u v → u = w 0 ∨ v = w 0) ∧
        let added : Set V := {v : V | ¬ R.Adj (w 0) v ∧ G.Adj (w 0) v}
        added.ncard = 2 ∧ ¬ (1 < k ∧ w (Fin.last k) ∈ added) ∧
        vertexDegree R (w (Fin.last k)) = 3 ∧
        ∀ x : V, x ≠ w (Fin.last k) → vertexDegree R x = 3 →
          (∃ (i : Fin (k + 1)) (hi : 0 < i.1), x = w i ∧ w ⟨i.1 - 1, by omega⟩ ∈ added) ∨
          (x ∉ Set.range w ∧ ∃ y ∈ added, y ∉ Set.range w ∧ R.Adj x y)) := by rfl

@[simp, grind =]
theorem inFamilyF3Literal_iff {G : SimpleGraph V} :
    InFamilyF3Literal G ↔
      G.Connected ∧ ∃ (R : SimpleGraph V) (k : ℕ) (w : Fin (k + 1) ↪ V),
        InFamilyF1 R ∧ IsF1Spine R k w ∧ R ≤ G ∧
        (∀ u v : V, G.Adj u v → ¬ R.Adj u v → u = w 0 ∨ v = w 0) ∧
        let added : Set V := {v : V | ¬ R.Adj (w 0) v ∧ G.Adj (w 0) v}
        added.ncard = 2 ∧ ¬ (1 < k ∧ w (Fin.last k) ∈ added) ∧
        vertexDegree R (w (Fin.last k)) = 3 ∧
        ∀ x : V, x ≠ w (Fin.last k) → vertexDegree R x = 3 →
          (∃ (i : Fin (k + 1)) (hi : 0 < i.1), x = w i ∧ w ⟨i.1 - 1, by omega⟩ ∈ added) ∨
          (x ∉ Set.range w ∧ ∃ y ∈ added, y ∉ Set.range w ∧ R.Adj x y) := by rfl

end GraphFamilies

end Papers.arxiv_2411_04560
