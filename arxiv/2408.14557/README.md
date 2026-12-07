# Formalization of `arXiv:2408.14557v1`: *On Vertex-Girth-Regular Graphs: (Non-)Existence, Bounds and Enumeration*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Robert Jajcay, Jorik Jooken, and István Porupsánszki, *On Vertex-Girth-Regular Graphs: (Non-)Existence, Bounds and Enumeration* (`arXiv:2408.14557v1`), developed in `namespace Papers.arxiv_2408_14557` on top of canonical `Mathlib` and `PaperLib` carriers.

## Formalization Notes

The notes below record compiled claims in the source preprint `main.tex` (`arXiv:2408.14557v1`: Robert Jajcay, Jorik Jooken, István Porupsánszki, *On Vertex-Girth-Regular Graphs: (Non-)Existence, Bounds and Enumeration*) that do not hold verbatim under the stated hypotheses and the paper's own standing definitions, together with compiling counterexamples and amended statements in `Papers.arxiv_2408_14557`.

### 1. Proposition 1 `(i)–(ii)`: Missing Connectedness Hypothesis in the Moore-Graph Characterization

- **Source location**: `main.tex` (`arXiv:2408.14557v1`), Section 2, Proposition 1, lines 350–356.
- **Compiled claim**: For any $vgr(v, k, g, \lambda)$-graph $G$,
  - *(i)* if $g$ is odd, then $\lambda \le \frac{k(k-1)^{(g-1)/2}}{2}$, with equality if and only if $G$ is a Moore graph;
  - *(ii)* if $g$ is even, then $\lambda \le \frac{k(k-1)^{g/2}}{2}$, with equality if and only if $G$ is a Moore graph.
- **Why the literal claim fails under the paper's standing definition**: At line 344 of `main.tex`, a $vgr(v, k, g, \lambda)$-graph is defined as any finite $k$-regular graph of girth $g$ on $v$ vertices in which every vertex belongs to $\lambda$ cycles of length $g$, without requiring connectedness (indeed, disconnected disjoint unions of Moore graphs are admitted as `vgr(4m, 3, 3, 3)`-graphs in the existence framework of Section 3). While the upper bound $\lambda \le nc(k, g)$ and the implication from being a $(k, g)$-Moore graph to attaining equality $\lambda = nc(k, g)$ hold without connectedness (`prop1_le_nc`, `IsMooreGraph.isVGRWith`, `prop1_moore_imp_eq`), equality $\lambda = nc(k, g)$ only forces each connected component of $G$ to be a $(k, g)$-Moore graph. Whenever $G$ is a disjoint union of two or more $(k, g)$-Moore graphs, every vertex of $G$ still lies in $nc(k, g)$ girth-cycles, yet $|V(G)| > M(k, g)$, so $G$ is not a Moore graph.
- **Verified counterexamples** (`Papers/arxiv_2408_14557/Prop1.lean`):
  - **Odd girth (`g = 3`)**: `Papers.arxiv_2408_14557.disproof_prop1_odd` proves that the disjoint union $K_4 \sqcup K_4$ (`(⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))`) is a $vgr(8, 3, 3, 3)$-graph attaining $3 = nc(3, 3)$ that is not a $(3, 3)$-Moore graph (since $|V| = 8 \ne 4 = M(3, 3)$).
  - **Even girth (`g = 4`)**: `Papers.arxiv_2408_14557.disproof_prop1_even` proves that the disjoint union $K_{3,3} \sqcup K_{3,3}$ (`completeBipartiteGraph (Fin 3) (Fin 3) ⊕g completeBipartiteGraph (Fin 3) (Fin 3)`) is a $vgr(12, 3, 4, 6)$-graph attaining $6 = nc(3, 4)$ that is not a $(3, 4)$-Moore graph (since $|V| = 12 \ne 6 = M(3, 4)$).
- **Verified repair** (`Papers/arxiv_2408_14557/Prop1.lean`):
  - `Papers.arxiv_2408_14557.prop1_eq_nc_iff_isMooreGraph_of_connected` adds the hypothesis `(hconn : G.Connected)` and proves that for every connected $vgr(v, k, g, \lambda)$-graph $G$, $\lambda = nc(k, g)$ holds if and only if $G$ is a $(k, g)$-Moore graph.

## Source & Attribution

- **Title**: *On Vertex-Girth-Regular Graphs: (Non-)Existence, Bounds and Enumeration*
- **Author(s)**: Robert Jajcay, Jorik Jooken, István Porupsánszki
- **Copyright**: Copyright © 2025 Robert Jajcay, Jorik Jooken, István Porupsánszki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.14557 (`arXiv:2408.14557v1`); DOI: https://doi.org/10.37236/13333; The Electronic Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axiom profile**: All modules and declarations compile with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), including the `g ≥ 6` Theorem 4(iii) existence declarations (`thm1_jkm_egr_girth_ge_six`, `thm4_existence_ge_three`, and `thm4_infinite_ge_three` in `Existence.lean`), which use the unconditionally proved `PaperLib` theorem `SimpleGraph.exists_isEdgeGirthRegular_two_of_six_le_girth` (R. Jajcay, G. Kiss, and Š. Miklavič, *Edge-girth-regular graphs*, *European J. Combin.* **72** (2018), 70–82, Theorem 3.4, proved via residual finiteness of finitely generated Coxeter groups over $\mathbb{Z}[2\cos(\pi/m)]$ and classification of short alternating words in Euclidean and hyperbolic $(2, k, g)$ triangle groups).
- **Proposition 1 disconnected formalization note**: Under the paper's standing `vgr(v, k, g, λ)` definition (without assuming connectedness), the equality-iff-Moore converse in Proposition 1(i)–(ii) admits disconnected counterexamples (`K_4 ⊕g K_4` and `K_{3,3} ⊕g K_{3,3}`). Both counterexamples (`disproof_prop1_odd`, `disproof_prop1_even`) and the sharp connected repair (`prop1_eq_nc_iff_isMooreGraph_of_connected`) are proved in `Prop1.lean` and documented in `## Formalization Notes`.
- **Section 7 computational tables vs. algorithmic theorems**: `Generation.lean` formalizes Algorithms 1–2 (`recursivelyAddEdges`, `generateAllVertexGirthRegularGraphs`), all pruning rules including Proposition 3, soundness, isomorphism-exhaustiveness, and the lower/upper order inference (`le_vgrMinOrder_of_generate_eq_nil`, `vgrMinOrder_le_of_generate_ne_nil`). The empirical search run outputs tabulated in Tables 1–2 of the preprint (~2 CPU-years of external C computation) are empirical program logs rather than theorems in the proof text; concrete witness graphs from Figures 1, 2, 4, 5, and 6 realizing specific extremal and non-vertex-transitive parameter tuples are formally verified in `Preliminaries.lean` and `Witnesses.lean`.
- **Proof-level formalization notes**: Closed-form expressions dividing by $k - 2$ explicitly record $3 \le k$ (the unified `mooreBound` versions cover all $k \ge 2$). Theorem 5 is proved cleanly for the exact statement `(k - 1)^h - 1` (avoiding the `- 2` display slip in the preprint's proof lines 497–503). Theorem 8 is proved directly via the discrete antipodal quadratic bound rather than the continuous derivative sketch that drops the inner ceiling. Theorem 10 avoids the `t` variable-name collision in the preprint's proof, Theorem 11 supplies a complete double-counting inequality in place of the heuristic single-edge extremality claim, and Proposition 3 proves both the literal `max` rule and the strengthened `min` rule (`max(λ - cyc) = λ - min(cyc)`).

## Module Map

### Paper Modules (`Papers/arxiv_2408_14557/`)

| Module | Source Scope | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2408_14557` (`../arxiv_2408_14557.lean`) | Root export | Exports all 11 leaf modules of the paper |
| `Defs.lean` | Sections 1–2 | `vertexCyclesOfLength`, `vertexCycleCount`, `IsVGRWith`, `ExistsVGR`, `ExistsBipartiteVGR`, `vgrMinOrder`, `vgrBipartiteMinOrder`, `mooreBound`, `IsMooreGraph`, `nc` |
| `Preliminaries.lean` | Section 2 & Fig. 2 | Observation 1 (`obs_mooreBound`), BFS `sphere_structure`, Lemma 1 (`lemma1_nonexist_girth_three`), `K_k □ K_2` prism family (`isVGRWith_prism`), octahedron (`isVGRWith_octahedron`), Moore graph witnesses |
| `Prop1.lean` | Section 2 | Proposition 1 odd/even sphere identities, `prop1_le_nc`, `IsMooreGraph.isVGRWith`, connected equivalence `prop1_eq_nc_iff_isMooreGraph_of_connected`, disconnected counterexamples `disproof_prop1_odd` & `disproof_prop1_even` |
| `Existence.lean` | Section 3 | `generalizedTruncation`, Proposition 2 (`prop_generalizedTruncation`, `prop_generalizedTruncation_infinite`), Observation 2 (`obs_egr_to_vgr`), `[JKM18]` bridges, Theorem 4 `(i)–(iii)` |
| `SpectralBounds.lean` | Section 4 (lines 565–593) | Cycle-free closed-walk moments, Theorem 9 (`thm9_mod_zero_*`, `thm9_mod_two_*`), bipartite & `vgrMinOrder` forms, sharpness on `K_{3,3}` and `C_6` |
| `EdgeMooreTree.lean` | Section 4 (lines 483–549) | Eq. `(1)` signature average bounds, closed-form Moore identities, edge-rooted Moore tree `edge_moore_tree_even` |
| `CombBounds.lean` | Section 4 (lines 488–549, 594–600) | Theorem 5 (even & bipartite), Theorem 6 (odd), Theorem 7 (`apkp*`), Observation 3 divisibility & order lifting |
| `AvgCombBound.lean` | Section 4 (lines 550–564) | Theorem 8 (`thm8_even_*`) via discrete antipodal quadratic inequality, concrete bound evaluations (`K_{3,3}`, `K_4`, `Q_3`, `C_6`) |
| `NonExistence.lean` | Section 5 (lines 608–720) | Theorem 10 (odd near-Moore non-existence, `g ≥ 7`), Theorem 11 (even near-Moore non-existence, `g ≥ 4`), `vgrMinOrder = ⊤` & `egr` corollaries |
| `Generation.lean` | Sections 6–7 (lines 721–799) | Subgraph monotonicity, Proposition 3 pruning rules, Algorithms 1–2 (`recursivelyAddEdges`, `generateAllVertexGirthRegularGraphs`), soundness, exhaustiveness, order-bound theorems |
| `Witnesses.lean` | Figures 1, 4, 5, 6 | `vertexSignature`, `fig1AsymmetricGraph` (`egr(20, 4, 4, 1)`/`vgr(20, 4, 4, 2)` with trivial `Aut`), `fig4Graph42` (`vgr(42, 3, 8, 8)`), `fig4Graph48` (`vgr(48, 3, 8, 9)` bipartite), `genPetersen13_5` (`vgr(26, 3, 7, 7)`), `fig6Graph25` (`vgr(25, 4, 5, 8)` non-EGR/non-VT) |

### Reusable Upstream Horizon Leaves (`PaperLib/`)

| Module | Role |
|:--- |:--- |
| `PaperLib.Combinatorics.ExtremalGraphTheory.EdgeGirthRegular` | `edgeCyclesOfLength`, `edgeCycleCountOfLength`, `IsEdgeGirthRegular`, `3`-cycle common-neighbor count, `IsEdgeGirthRegular.boxProd` (`[JKM18]` Thm. 4.1), base witnesses |
| `PaperLib.Combinatorics.ExtremalGraphTheory.EdgeGirthFamilies` | Bipartite double-cover girth inequality and infinite `egr(v, 2m, g, 1)` / `egr(v, 2^r, g, 1)` families (`[JKM18]` Thm. 4.3, standard Lean axioms) |
| `PaperLib.Combinatorics.ExtremalGraphTheory.EdgeGirthMaps` | Degree-`2` sharpness (`λ = 1`), icosahedron `egr(12, 5, 3, 2)`, `[JKM18]` Thm. 3.4 (`exists_isEdgeGirthRegular_two_of_six_le_girth`, standard Lean axioms) |
| `PaperLib.Combinatorics.SimpleGraph.RegularTreeWalks` | Infinite `k`-regular tree `regTreeGraph`, cycle-free closed-walk DP `cycleFreeClosedWalkCount`, girth-trace bridge up to `egirth`, `IsRegularOfDegree.adjEigenvalues_zero` |

## Paper-to-Lean Correspondence

| Paper Result (`main.tex`, `arXiv:2408.14557v1`) | Lean Declaration(s) |
|:--- |:--- |
| `vgr(v, k, g, λ)`, `n(k, g, λ)`, `n_2(k, g, λ)` (Sec. 1–2) | `IsVGRWith`, `ExistsVGR`, `ExistsBipartiteVGR`, `vgrMinOrder`, `vgrBipartiteMinOrder` (`Defs.lean`) |
| `M(k, g)`, Moore graphs, `nc(k, g)` (Sec. 2 & 5) | `mooreBound`, `IsMooreGraph`, `nc` (`Defs.lean`) |
| Observation 1 (Moore lower bound, lines 333–341) | `obs_mooreBound`, `IsVGRWith.mooreBound_le_order`, `mooreBound_le_of_existsVGR` (`Preliminaries.lean`) |
| Proposition 1 (upper bound on `λ` & Moore char., lines 350–356) | `prop1_le_nc`, `IsMooreGraph.isVGRWith`, `prop1_moore_imp_eq`, `prop1_eq_nc_iff_isMooreGraph_of_connected`, `disproof_prop1_odd`, `disproof_prop1_even` (`Prop1.lean`) |
| `vgr(6, 3, 3, 1)` (Fig. 2), `vgr(6, 4, 3, 4)`, `vgr(2k, k, 3, C(k,2)-(k-1))` | `isVGRWith_prism_three`, `isVGRWith_octahedron`, `isVGRWith_prism` (`Preliminaries.lean`) |
| Lemma 1 (`g = 3`, `λ = C(k, 2) - 1`, lines 394–405) | `lemma1_nonexist_girth_three` (`Preliminaries.lean`) |
| Generalized truncation & Proposition 2 (lines 437–442) | `generalizedTruncation`, `prop_generalizedTruncation`, `prop_generalizedTruncation_infinite`, `existsVGR_of_le_degree` (`Existence.lean`) |
| Observation 2 (`egr(v, k, g, λ) → vgr(v, k, g, kλ/2)`, lines 445–447) | `even_mul_of_isEdgeGirthRegular`, `obs_egr_to_vgr` (`Existence.lean`) |
| Cited `[JKM18]` Theorems 1–3 (lines 451–463) | `thm1_jkm_egr_girth_ge_six`, `thm2_jkm_egr_boxProd`, `thm3_jkm_egr_pow_two` (`Existence.lean`) |
| Theorem 4(i)–(iii) (existence for `λ = 1`, `λ = 2`, `λ ≥ 3`, lines 468–481) | `thm4_existence_one`/`thm4_infinite_one`, `thm4_existence_two`/`thm4_infinite_two`, `thm4_existence_ge_three_girth_three`, `thm4_existence_ge_three`/`thm4_infinite_ge_three` (`Existence.lean`) |
| Eq. `(1)` signature average bounds (lines 485–486) | `two_mul_vertexCycleCount_eq_sum_edgeCycleCount`, `exists_mem_edgeSet_edgeCycleCount_le_floor`, `exists_edge_ceil_le_edgeCycleCount` (`EdgeMooreTree.lean`) |
| Theorem 5 (even & bipartite lower bounds, lines 488–493) | `thm5_even_lower_bound`, `thm5_even_closed_lower_bound`, `thm5_even_vgrMinOrder`, `thm5_even_bipartite_lower_bound`, `thm5_even_bipartite_closed_lower_bound`, `thm5_even_vgrBipartiteMinOrder` (`CombBounds.lean`) |
| Theorem 6 (odd girth lower bound, lines 506–509) | `thm6_odd_lower_bound`, `thm6_odd_closed_lower_bound`, `thm6_odd_vgrMinOrder` (`CombBounds.lean`) |
| Theorem 7 (APKP edge lower bound, lines 515–522) | `apkpInnerBound`, `apkpDenom`, `apkpExcessTerm`, `thm7_even_edge_lower_bound`, `thm7_even_edge_closed_lower_bound` (`CombBounds.lean`) |
| Theorem 8 (average-signature even bound, lines 551–559) | `thm8_apkpDenom_pos_of_lt`, `thm8_even_lower_bound`, `thm8_even_closed_lower_bound`, `thm8_even_vgrMinOrder` (`AvgCombBound.lean`) |
| Theorem 9 (Section 4 spectral bounds, lines 582–593) | `thm9_mod_zero_*`, `thm9_mod_two_*` (`SpectralBounds.lean`) |
| Observation 3 (divisibility & lifting, lines 594–599) | `even_mul_degree_of_isVGRWith`, `dvd_mul_of_isVGRWith`, `obs_divisibility`, `vgrMinOrder_succ_of_not_dvd_or_odd` (`CombBounds.lean`) |
| Theorem 10 (odd near-Moore non-existence, lines 608–610) | `not_isVGRWith_odd_near_nc`, `thm10_nonexist_odd`, `vgrMinOrder_eq_top_of_odd_near_nc` (`NonExistence.lean`) |
| Theorem 11 (even near-Moore non-existence, lines 694–696) | `not_isVGRWith_even_near_nc`, `thm11_nonexist_even`, `vgrMinOrder_eq_top_of_even_near_nc` (`NonExistence.lean`) |
| Algorithms 1–2, Proposition 3 & Sec. 7 bounds (lines 726–799) | `recursivelyAddEdges`, `generateAllVertexGirthRegularGraphs`, `prop3_pruning_sound`, `prop3_pruning_min_sound`, `isVGRWith_of_mem_generateAllVertexGirthRegularGraphs`, `exists_iso_mem_generateAllVertexGirthRegularGraphs`, `le_vgrMinOrder_of_generate_eq_nil`, `vgrMinOrder_le_of_generate_ne_nil` (`Generation.lean`) |
| Figure 1 (`egr(20, 4, 4, 1)`/`vgr(20, 4, 4, 2)` asymmetric graph) | `fig1AsymmetricGraph`, `isEdgeGirthRegular_fig1AsymmetricGraph`, `isVGRWith_fig1AsymmetricGraph`, `subsingleton_aut_fig1AsymmetricGraph`, `not_vertexTransitive_fig1AsymmetricGraph` (`Witnesses.lean`) |
| Figure 4 (`vgr(42, 3, 8, 8)` non-bipartite, `vgr(48, 3, 8, 9)` bipartite) | `fig4Graph42`, `isVGRWith_fig4Graph42`, `not_isBipartite_fig4Graph42`, `fig4Graph48`, `isVGRWith_fig4Graph48`, `isBipartite_fig4Graph48` (`Witnesses.lean`) |
| Figure 5 (`G(13, 5)` `vgr(26, 3, 7, 7)`), Figure 6 (`vgr(25, 4, 5, 8)` non-EGR/non-VT) | `genPetersen13_5`, `isVGRWith_genPetersen13_5`, `fig6Graph25`, `isVGRWith_fig6Graph25`, `not_isEdgeGirthRegular_fig6Graph25`, `not_vertexTransitive_fig6Graph25` (`Witnesses.lean`) |
