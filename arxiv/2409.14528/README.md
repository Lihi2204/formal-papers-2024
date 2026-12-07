# Multipath Matroids, Digraph Colourings, and the Tutte Polynomial

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Luigi Caputi, Carlo Collari, and Sabino Di Trani**, *Multipath matroids, digraph colourings, and the Tutte polynomial* (`arXiv:2409.14528v1`, *Discrete Mathematics*, 2026, DOI: `https://doi.org/10.1016/j.disc.2026.115320`).

## Source & Attribution

- **Title**: *Multipath matroids, digraph colourings, and the Tutte polynomial*
- **Author(s)**: Luigi Caputi, Carlo Collari, Sabino Di Trani
- **Copyright**: Copyright © 2026 Luigi Caputi, Carlo Collari, Sabino Di Trani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.14528 (`arXiv:2409.14528v1`); DOI: https://doi.org/10.1016/j.disc.2026.115320; *Discrete Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all definitions, constructions, examples, remarks, lemmas, propositions, theorems, and corollaries of `arXiv:2409.14528v1` (`matroidi.tex`) inside `namespace Papers.arxiv_2409_14528`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`DirectedMultigraph`, `Graph`, `Matroid`, `Matroid.tuttePoly`, `Matroid.IsRegular`, `Matroid.IsGraphic`, `GraphProperColoring`, `MvPolynomial`, `LaurentPolynomial`, and `DirectSum`).

All proofs are `sorry`-free and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero external megatheorem axioms. Three minor statement discrepancies in the preprint (on loop attachment in `thm:boom`, looplessness in `thm:colST`, and the exponent of $k - 1$ in the chromatic polynomial of $A_n^{\mathrm{ud}}$) are documented in [Formalization Notes](#formalization-notes), proved via explicit counterexamples on genuine carriers, and repaired with sharp hypotheses so that all downstream results hold in full.

## Module Map

| Module | Paper Sections | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2409_14528.Defs` | §§1, 3, 4, 5 | `MPDigraph`, `toGraph`, `p0`, `mpContract`, `delEdge`, `delLoops`, `reverse`, `SimplePath`, `PathPoset`, `IsMultipathMatroid`, `(MP1)`/`(MP2)`, dynamical regions/modules, `FlowingColoring`, `tau` |
| `Papers.arxiv_2409_14528.MatroidsTutte` | §§2, 4.2 | Uniform matroids, direct sums, Tutte polynomial deletion-contraction, trees, graphic & regular matroids, chromatic polynomial evaluation, binary matroid circuit characterization |
| `Papers.arxiv_2409_14528.ExamplesAndCircuits` | §§3.2, 4 | `linearGraph`, `cycleGraph`, `sinkGraph`, `sourceGraph`, `bouquetGraph`, `alternatingGraph`, non-matroidal path posets (`A_3`, odd `A_{2n+1}`) |
| `Papers.arxiv_2409_14528.MultipathBasics` | §§3.1, 4, 4.1 | `rmk_loopsareloops`, `rem_digons`, `prop_minimal`, `cor_circ`, `rmk_circ` |
| `Papers.arxiv_2409_14528.MultipathComponents` | §3.2 | Connected component characterization `isMultipathGraph_iff_isMultipathComponents` |
| `Papers.arxiv_2409_14528.ReversalAndLoops` | §4.1 | Edge reversal invariance, loop reduction `rmk_looped_iff`/`rmk_looped_directSum`, `lem_C2` |
| `Papers.arxiv_2409_14528.Classification` | §§1, 4.1 | `thm_boom_literal_counterexample`, `thm_boom_loopless`, repaired `thm_boom` (Theorem 1.1), `multipathMatroid` |
| `Papers.arxiv_2409_14528.Components` | §4.1 | `thm_components_binary`, `thm_components`, `transitiveTournament`, `noEquiorientedGraph` (`fig:noeqioriented`), `figIsoMA`/`figIsoMY` (`fig:isoM`) |
| `Papers.arxiv_2409_14528.DeletionContraction` | §5.1 | `figAL` (`fig:AL`, `fig:ALContracted`, `fig:T`), `lemMultContraction`, `rmk_delcontr`, `prop_isodelcontr`, `cor_tuttegraph` |
| `Papers.arxiv_2409_14528.DynamicalModules` | §§3.3, 4.2 | `exists_unique_dynamicalModule`, `thmModules`, `thm_modulesmatroid` |
| `Papers.arxiv_2409_14528.BinaryAndModules` | §4.2 | `thm_isBinary`, `prop_modules`, `cor_modules`, `cor_dinregions` |
| `Papers.arxiv_2409_14528.GraphicModules` | §4.2 | `thm_uniformproduct`, `cor_regular_and_graphic`, `cor_selfDual` |
| `Papers.arxiv_2409_14528.FlowingExamples` | §5.2 | `cycleGraph_tau_eq_graphColoringCount`, `cycleGraph_tuttePoly_eq_tau`, `alternatingGraph_tau`, `alternatingGraph_undirected_colorings`, `figExColorazioni*`, `figSpanningTree*` |
| `Papers.arxiv_2409_14528.FlowingColourings` | §5.2 | `rem_colorloop_loop`, `rem_colorloop_reverse`, `tau_mul_of_disjoint_components`, `lem_treeisth`, `lem_treeisth_classical_contraction`, `lem_colouringcontraction` |
| `Papers.arxiv_2409_14528.FlowingTrees` | §§1, 5.2 | `thm_colouringtrees`, `rmk_tree_delEdge_noncoloop_tau`, `cor_colouringforests`, `thm_colST_literal_counterexample`, repaired `thm_colST`, `cor_tuttecolouring` |
| `Papers.arxiv_2409_14528.CohomologyDecat` | §§1, 6 | `qdimGraded`, `qdimAlg`, `qdimCochain`, `chiMu`, `eq_chiMu_sum`, `rmk_cochain_eq_cohomology_euler`, `rem_multChar`, `thm_decategorification` |

## Statement Correspondence

- **Section 1 & Section 4.1 — Classification (`thm:intro-multipath-matroid`, `thm:boom`)**: `thm_boom_literal_counterexample`, `thm_boom_loopless`, `thm_boom` (`Classification.lean`), `thm_components` (`Components.lean`).
- **Section 1 & Section 5.2 — Flowing Colourings (Theorem 1.2 at `matroidi.tex:131`, `thm:colST`, `cor:tuttecolouring`)**: `thm_colST_literal_counterexample`, `thm_colST`, `cor_tuttecolouring` (`FlowingTrees.lean`).
- **Section 1 & Section 6 — Decategorification (`thm:intro-chi`, Theorem 6.3)**: `qdimGraded`, `qdimAlg`, `qdimCochain`, `chiMu`, `eq_chiMu_sum`, `rmk_cochain_eq_cohomology_euler`, `rem_multChar`, `thm_decategorification` (`CohomologyDecat.lean`).
- **Section 2 (and Section 4.2) — Matroid & Tutte Preliminaries**: `ex_uniformMatroid_*`, `prop_disjointSum_tuttePoly`, `prop_sum_tuttePoly`, `thm_tuttePoly_*`, `ex_tree_graphicMatroid_iso_unif`, `ex_trees_eq_vertexCard_cycleMatroid_isIso`, `graphicMatroid_isRegular`, `thm_tuttePoly_colourings`, `isBinary_iff_forall_isCircuit_symmDiff` (`MatroidsTutte.lean`).
- **Sections 3.1, 3.2, 4 & 4.1 — Multipath Matroids & Circuits**: `exPnLinear`, `ex_linear_matroid`, `exPnCycle`, `ex_cycle_matroid`, `ex_sink_matroid`, `ex_loop_matroid`, `ex_sink_linear_not_iso`, `ex_nonMatroid_alternating_odd`, `ex_nonMatroid_A3` (`ExamplesAndCircuits.lean`); `rmk_loopsareloops`, `rem_digons`, `prop_minimal`, `cor_circ`, `rmk_circ` (`MultipathBasics.lean`).
- **Sections 3.2 & 4.1 — Component Equivalence, Decomposition & Non-Isomorphic Digraphs**: `isMultipathGraph_iff_isMultipathComponents` (`MultipathComponents.lean`); `reverse_*`, `rmk_looped_iff`, `rmk_looped_directSum`, `lem_C2` (`ReversalAndLoops.lean`); `thm_components_binary`, `thm_components`, `ex_transitiveTournament_not_matroid`, `ex_noEquioriented_isMultipathMatroid`, `ex_figIsoM_not_iso`, `ex_figIsoM_matroid_iso` (`Components.lean`).
- **Section 5.1 — Deletion and Contraction**: `figAL_mpContract_spec`, `lemMultContraction`, `rmk_delcontr`, `prop_isodelcontr`, `cor_tuttegraph` (`DeletionContraction.lean`).
- **Sections 3.3 & 4.2 — Dynamical Regions, Modules, Binary & Graphic Matroids**: `exists_unique_dynamicalModule`, `thmModules`, `thm_modulesmatroid` (`DynamicalModules.lean`); `thm_isBinary`, `prop_modules`, `cor_modules`, `cor_dinregions` (`BinaryAndModules.lean`); `thm_uniformproduct`, `cor_regular_and_graphic`, `cor_selfDual` (`GraphicModules.lean`).
- **Section 5.2 — Flowing Colourings**: `cycleGraph_tau_eq_graphColoringCount`, `cycleGraph_tuttePoly_eq_tau`, `alternatingGraph_tau`, `alternatingGraph_undirected_colorings`, `figExColorazioni*`, `figSpanningTreeA_spec`, `figSpanningTreeB_spec` (`FlowingExamples.lean`); `rem_colorloop_loop`, `rem_colorloop_reverse`, `lem_treeisth`, `lem_treeisth_classical_contraction`, `lem_colouringcontraction` (`FlowingColourings.lean`); `thm_colouringtrees`, `rmk_tree_delEdge_noncoloop_tau`, `cor_colouringforests`, `thm_colST`, `cor_tuttecolouring` (`FlowingTrees.lean`).

## Formalization Notes

This section records three minor statement discrepancies identified in the compiled LaTeX source (`matroidi.tex`) of Luigi Caputi, Carlo Collari, and Sabino Di Trani, *Multipath matroids, digraph colourings, and the Tutte polynomial* (`arXiv:2409.14528v1`), together with machine-checked counterexamples on genuine carriers and sharp repairs used to prove all downstream results, as well as several implicit conventions clarified in Lean.

---

### 1. Loop Attachment in Condition `(MP2)` (`thm:boom` / Theorem 1.1)

- **Source location**: `matroidi.tex`, lines 106–115 (Theorem 1.1) and lines 677–684 (`thm:boom`, Section 4.1).
- **Literal statement**: A digraph $G$ has a multipath matroid $M_G$ if and only if $G$ satisfies `(MP1)` and literal `(MP2)`: every non-loop coherently oriented cycle $C \le G$ is a connected component of $G$.
- **Discrepancy**: Attaching a self-loop $e_0$ at a vertex of a coherently oriented $2$-cycle $C_2$ yields a connected digraph `c2WithLoop` on $2$ vertices and $3$ edges whose path poset has minimal non-multipaths `{e_0}` (a loop) and `{e_1, e_2}` (the $2$-cycle). Its multipath sets form the matroid $U_{1,2} \oplus U_{0,1}$, so `c2WithLoop` **is** a multipath matroid, even though $C_2$ is not a connected component of `c2WithLoop` (the attached loop $e_0$ meets $V(C_2)$).
- **Counterexample theorem**: `Papers.arxiv_2409_14528.MPDigraph.thm_boom_literal_counterexample` (`Papers/arxiv_2409_14528/Classification.lean`), proving that `c2WithLoop.IsMultipathMatroid` holds while `c2WithLoop.SatisfiesMP2Literal` fails.
- **Sharp repair**: Replace literal `(MP2)` with `SatisfiesMP2`: every non-loop coherently oriented cycle $C \le G$ is a connected component of the loopless reduction $\widetilde{G} = G.\mathrm{delLoops}$ (equivalently, every edge incident to $V(C)$ in $G \setminus E(C)$ is a self-loop). Under this condition, `thm_boom` (`Classification.lean`) and `thm_components` (`Components.lean`) hold in full generality without assuming looplessness.

---

### 2. Looplessness Hypothesis in `thm:colST`

- **Source location**: `matroidi.tex`, lines 1494–1498 (`thm:colST`, Section 5.2).
- **Literal statement**: If $G$ is a connected MP-digraph that is not a coherently oriented cycle and $S \le G$ is a spanning tree of maximal rank ($r(M_S) = r(M_G)$), then
  $$k \, T_{M_G}(1 - k, 0) = (-1)^{r(M_G)} \, \tau_S(k).$$
- **Discrepancy**: Unlike Corollary `cor:tuttecolouring` (whose hypothesis of having no coherently oriented cycles automatically forces looplessness, since a single loop spans a coherently oriented $1$-cycle), Theorem `thm:colST` only assumes that $G$ itself is not a coherently oriented cycle, omitting the hypothesis that $G$ is loopless. Let `loopedEdge` be the connected MP-digraph on $2$ vertices $\{0, 1\}$ with one directed edge $0 \to 1$ and one self-loop $0 \to 0$, and let `loopedEdgeTree` be its spanning tree $\{0 \to 1\}$. Then $M_{\mathrm{loopedEdge}} \cong U_{1,1} \oplus U_{0,1}$ has rank $1 = r(M_{\mathrm{loopedEdgeTree}})$, so $T_{M_{\mathrm{loopedEdge}}}(x, 0) = 0$ (every spanning tree of $M_{\mathrm{loopedEdge}}$ excludes the loop, giving a factor of $y$ in $T_{M_G}(x, y)$), whereas $\tau_{\mathrm{loopedEdgeTree}}(2) = 2 \neq 0$.
- **Counterexample theorem**: `Papers.arxiv_2409_14528.MPDigraph.thm_colST_literal_counterexample` (`Papers/arxiv_2409_14528/FlowingTrees.lean`), proving at $k = 2$ that `loopedEdge` and `loopedEdgeTree` satisfy all literal hypotheses of `thm:colST` while $2 \, T_{M_G}(1 - 2, 0) \neq (-1)^{r(M_G)} \tau_S(2)$.
- **Sharp repair**: Add the looplessness hypothesis `hloop : G.Loopless` to `thm_colST` (`FlowingTrees.lean`). With `hloop`, a connected loopless MP-digraph that is not a coherently oriented cycle contains no coherently oriented cycle subgraph at all (`MPDigraph.no_coherentCycle_of_connected_loopless` in `BinaryAndModules.lean`), and both `thm_colST` and its multi-component generalization `cor_tuttecolouring` hold.

---

### 3. Chromatic Polynomial Exponent for the Alternating Graph $A_n^{\mathrm{ud}}$

- **Source location**: `matroidi.tex`, line 1337 (Section 5.2, discussion of the alternating graph $A_n$).
- **Literal statement**: For the alternating graph $A_n$ with $n$ edges, the text states $\chi_{A_n^{\mathrm{ud}}}(k) = k(k - 1)^{n - 1}$.
- **Discrepancy**: $A_n$ is an alternating orientation of the path graph on $n + 1$ vertices and $n$ edges (`alternatingGraph n`), so its underlying undirected graph $A_n^{\mathrm{ud}}$ is a tree on $n + 1$ vertices and has $k(k - 1)^n$ proper $k$-colourings rather than $k(k - 1)^{n - 1}$ (for example, $A_1$ has $2$ vertices and $1$ edge, giving $3 \cdot (3 - 1)^1 = 6$ proper $3$-colourings rather than $3 \cdot (3 - 1)^0 = 3$).
- **Counterexample & proved formula**: `Papers.arxiv_2409_14528.MPDigraph.alternatingGraph_undirected_colorings_literal_counterexample` (`Papers/arxiv_2409_14528/FlowingExamples.lean`) witnesses the discrepancy at $n = 1, k = 3$ ($6 \neq 3$), and `alternatingGraph_undirected_colorings` proves the exact count $\chi_{A_n^{\mathrm{ud}}}(k) = k(k - 1)^n$.

---

### 4. Implicit Hypotheses and Conventions Clarified in Lean

- **Finite-rank graded algebra hypothesis (`CohomologyDecat.lean`)**: In Section 6 (`matroidi.tex:1627`), the source assumes a $\mathbb{Z}$-graded finitely-generated $R$-algebra $A$ over an integral domain $R$ and writes $\mathrm{qdim}(A) \in \mathbb{Z}[q, q^{-1}]$ as a Laurent polynomial. A finitely generated $R$-algebra need not have finite total rank over $Q(R)$ (for example, a polynomial ring $R[x]$ has infinitely many nonzero graded pieces). The formalization (`qdimCochain_eq_sum`, `eq_chiMu_sum`, `rem_multChar`, `thm_decategorification`) models this finite-rank assumption as `[Module.Finite R A]`, ensuring each homogeneous piece $Q(R) \otimes_R \mathcal{A}_j$ has finite dimension and only finitely many degrees $j$ are nonzero, so `qdimAlg R 𝒜` is a well-defined Laurent polynomial in `LaurentPolynomial ℤ`.
- **Distinctness in Welsh's binary criterion and ground-set membership in deletion–contraction (`MatroidsTutte.lean`, `DeletionContraction.lean`)**: `isBinary_iff_forall_isCircuit_symmDiff` explicitly requires `C₁ ≠ C₂` (`matroidi.tex:1122` states "every pair of circuits", implicitly meaning distinct circuits since $C \triangle C = \emptyset$ contains no circuit), and `thm_tuttePoly_of_not_isLoop_not_isColoop` / `cor_tuttegraph_ordinary` explicitly carry ground-set membership (`e ∈ M.E` / `e ∈ G.edgeSet`).
- **Explicit uniform summand types (`GraphicModules.lean`)**: While the informal proof of Corollary 4.25 at `matroidi.tex:1181` remarks "Every uniform matroid is regular and graphic" (which fails in general, e.g. for $U_{2,4}$), `thm_uniformproduct` sharpens Theorem 4.24 (`thm:uniformprduct`) to the exact summand types $U_{0,1}$, $U_{1,n}$, and $U_{n-1,n}$ arising from loops, sinks/sources/single edges, and cycles; all three summand families are unconditionally graphic and regular, yielding `cor_regular_and_graphic` and `cor_selfDual` directly.
