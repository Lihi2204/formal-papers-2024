# Orders of Products of Horizontal Class Transpositions (`arXiv:2409.13341`)

Lean 4 formalization of V. G. Bardakov and A. L. Iskra, *Orders of products of horizontal class transpositions* (`arXiv:2409.13341`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` of V. G. Bardakov and A. L. Iskra, *Orders of products of horizontal class transpositions* (`arXiv:2409.13341`, 2024-09-20).

### 1. Theorem 4.2 (Section 4, lines 433–517): Injectivity Domain Restriction on $4$-Cycle Components

- **Source statement**: Theorem 4.2 asserts an injection $\psi$ from the set of all connected components of $\Gamma(\tau_1, \tau_2)$ into permutations belonging to $\tau_1 \cdot \tau_2$.
- **Note**: In Case 1 ($4l$-cycle), when $l = 1$ (a $4$-cycle, e.g., when $\tau_1 = \tau_2$ or whenever two residue pairs coincide), each of the two orbits has length $1$, so the induced permutation is the identity (`componentPermInt_eq_one_iff_finiteCycle_one`). Whenever $\Gamma(\tau_1, \tau_2)$ contains two or more $4$-cycle components, $\psi$ maps all of them to $1$ and is not injective on the full set of connected components.
- **Formalization**: `componentPermInt_injOn` in `Papers/arxiv_2409_13341/ComponentGraph.lean` restricts injectivity to the nontrivial components `{C | componentPermInt s₁ s₂ C ≠ 1}` (equivalently, all components other than $4$-cycles), preserving the disjoint-support product decomposition (`mul_toPerm_apply_eq`, `componentPermInt_disjoint_permSupport`) and all four orbit-structure theorems.

### 2. Theorem 5.4 (Section 5, lines 734–769): Omitted Monotone Staircase $6$-Vertex Path Family

- **Compiled statement**: Theorem 5.4 (lines 734–769) lists seven connected-component diagrams for $\Gamma(\sigma, \eta)$ (where $\sigma = \tau_{r_1(n), r_2(n)}$ and $\eta = \tau_{r_3(m), r_4(m)}$ with $0 \le r_1 < r_2 < n$ and $0 \le r_3 < r_4 < m$) up to horizontal and vertical planar reflection symmetry: one $2$-vertex path, two $4$-vertex paths, one $4$-cycle, two $6$-vertex paths—Diagram 5 ($b_{k_1} - a_{k_1} = c_{k_2} - d_{k_2} = a_{k_3} - b_{k_3}$, where the two outer horizontal segments have opposite orientations, satisfying `IsSPathSix`) and Diagram 6 ($b_{k_1} - a_{k_1} = c_{k_2} - d_{k_2} = b_{k_3} - a_{k_3}$, where both outer horizontal segments already have the same orientation and the middle segment has the opposite orientation, satisfying `IsZPathSix`)—and one $10$-vertex path.
- **Note**: The planar horizontal and vertical reflections defined on line 562 preserve the sign relation between the three horizontal steps of a $6$-vertex path. Consequently, what is omitted from the seven diagrams is specifically the monotone staircase $6$-vertex path ($a_{k_1} - b_{k_1} = c_{k_2} - d_{k_2} = a_{k_3} - b_{k_3}$) in which all three horizontal segments share the same orientation (also satisfying `IsZPathSix`).
- **Counterexample**: Take the horizontal class transpositions $\sigma = \tau_{0(3), 1(3)}$ and $\eta = \tau_{1(4), 3(4)}$ (`Papers.arxiv_2409_13341.counterexample_thm2_omitted_six_path` in `Papers/arxiv_2409_13341/HorizontalOrders.lean`). In $\Gamma(\sigma, \eta)$, the connected component of $a_0$ is the monotone staircase $6$-vertex path
  $$a_0 - b_0 = c_0 - d_0 = a_1 - b_1,$$
  with $\mu$-values $0 \leftrightarrow 1 = 1 \leftrightarrow 3 = 3 \leftrightarrow 4$. Here $\mu(b_0) - \mu(a_0) = 1 > 0$, $\mu(d_0) - \mu(c_0) = 2 > 0$, and $\mu(b_1) - \mu(a_1) = 1 > 0$, so this component satisfies `IsZPathSix` and is not symmetric to Diagram 5 (`¬IsSPathSix`).
- **Amended statement & impact on Corollary 5.5**: Including both `IsSPathSix` and `IsZPathSix` $6$-vertex path components yields the sharp classification proved in `Papers.arxiv_2409_13341.component_classification_orderedHorizSpec`. Because any $6$-vertex path component still induces a permutation of order $6 / 2 + 1 = 4$, Corollary 5.5 (`{1, 2, 3, 4, 6, 12}`) holds verbatim.

### 3. Corollary 5.5 Proof (Section 5, lines 798–799): Order-$12$ Witness Pair

- **Compiled proof**: Line 798 writes $\lvert \tau_{0(3),1(3)} \cdot \tau_{2(4),3(4)} \rvert = 12$.
- **Note**: As already shown in Example 3.3(2) (lines 298–304, formalized in `orderOf_example_two`), $\lvert \tau_{0(3),1(3)} \cdot \tau_{2(4),3(4)} \rvert = 6$, whereas $\lvert \tau_{0(3),1(3)} \cdot \tau_{1(4),3(4)} \rvert = 12$. The formalization of Corollary 5.5 (`exists_horizClassTransposition_mul_orderOf_eq` in `Papers/arxiv_2409_13341/HorizontalOrders.lean`) uses $\tau_{0(3),1(3)}$ and $\tau_{1(4),3(4)}$ to realize order $12$.

## Source & Attribution

- **Title**: *Orders of products of horizontal class transpositions*
- **Author(s)**: V. G. Bardakov, A. L. Iskra
- **Copyright**: Copyright © 2024 V. G. Bardakov, A. L. Iskra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.13341 (`arXiv:2409.13341`, 2024-09-20); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, examples, theorems, corollaries, and open problems in Sections 2–6 of `arXiv:2409.13341` on top of the shared class-transposition library `PaperLib.GroupTheory.SpecificGroups.ClassTransposition` and `TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic`:

- **Section 2 & Kohl's identity (`Preliminaries.lean`)**: Geometric vertex interpretation `((r₁, m₁), (r₂, m₂))` and vertical/horizontal/oblique trichotomy (`classParams_trichotomy`), residue-class disjointness via $\gcd(m_1, m_2) \nmid \lvert r_1 - r_2 \rvert$ (`disjoint_residueClass_iff_not_gcd_dvd`, Lemma 2.2), Kohl's monomorphism $\varphi_m : S_m \to CT(\mathbb{Z})$ (`kohlMonomorphism`), and Kohl's splitting identity $\tau_{0(2),1(2)} = \tau_{0(4),1(4)} \cdot \tau_{2(4),3(4)}$ (`kohl_two_four_identity`).
- **Section 3 (`CTInfinity.lean`)**: Splitting of arbitrary class transpositions into $n$ commuting translates (`classTransposition_eq_prod_split`, Proposition 3.1), the subgroup $CT_\infty$ generated by all horizontal class transpositions (`ctInfinity`), order reduction of any finite product of horizontal class transpositions to $S_N$ with $N = \mathrm{lcm}(n_1, \dots, n_m)$ (`orderOf_listProd_horizClassTransposition`, Proposition 3.2), local finiteness of $CT_\infty$ (`finite_closure_of_subset_ctInfinity`), explicit dihedral realizations $D_4$ and $D_6$ for $\tau_{0(2),1(2)} \cdot \tau_{0(3),1(3)}$ and $\tau_{0(3),1(3)} \cdot \tau_{2(4),3(4)}$ (`dihedral_example_one`, `dihedral_example_two`), and equality $CT_\infty = CT_{\mathrm{int}}(\mathbb{Z})$ (`ctInfinity_eq_ctIntGroup`, Proposition 3.4).
- **Section 4 (`ComponentGraphDefs.lean`, `ComponentClassification.lean`, `ComponentGraph.lean`, `ComponentGraphOrbits.lean`)**: The bipartite component graph $\Gamma(\tau_1, \tau_2)$ on $V = V_1 \sqcup V_2$ (`ctGraph`), valence $1$ or $2$ at every vertex (`ctGraph_degree_one_or_two`, Lemma 4.1), exhaustive classification of connected components into $4l$-cycles, even finite paths, bi-infinite paths, and one-way infinite rays (`component_classification`), and the orbit-and-order decomposition of $\tau_1 \cdot \tau_2$ across connected components (`finiteCycle_orbit_structure`, `finitePath_orbit_structure`, `biInfinitePath_orbit_structure`, `rayPath_orbit_structure`, `componentPermInt_injOn`, Theorem 4.2).
- **Section 5 (`HorizontalOrders.lean`)**: For ordered horizontal class transpositions $\sigma = \tau_{r_1(n), r_2(n)}$ and $\eta = \tau_{r_3(m), r_4(m)}$, exclusion of $8$-vertex zigzag subgraphs (`no_zigzag_subgraph_of_orderedHorizSpec`, Lemma 5.1), restriction of finite cycles to length $4$ (`finiteCycle_length_eq_one_of_orderedHorizSpec`, Lemma 5.2), exclusion of $8$-vertex path components (`no_eight_path_component_of_orderedHorizSpec`, Lemma 5.3), the sharp classification of connected components (`component_classification_orderedHorizSpec`, Theorem 5.4, including both `IsSPathSix` and `IsZPathSix` $6$-vertex paths along with the counterexample `counterexample_thm2_omitted_six_path` for the omitted monotone staircase $6$-path family; see `## Formalization Notes`), and the main theorem showing that the order of a product of two horizontal class transpositions lies in $\{1, 2, 3, 4, 6, 12\}$ and realizes every value in that set (`orderOf_horizClassTransposition_mul_mem`, `exists_horizClassTransposition_mul_orderOf_eq`, Corollary 5.5).
- **Section 6 (`OpenQuestions.lean`)**: Exact subgroup isomorphisms and orders for $CT_{(3)} \cong S_5$, $CT_{(4)} \cong S_{12}$, $\langle CT_2, CT_5 \rangle \cong S_{10}$, $\langle CT_3, CT_5 \rangle \cong S_{15}$, and $\langle CT_2, CT_3, CT_5 \rangle \cong S_{30}$, the transitive non-standard embedding $S_5 \hookrightarrow S_6$ (`nonstandardS5Subgroup_no_common_fixedPoint`, `nonempty_nonstandardS5Subgroup_mulEquiv_perm_five`), and formal definitions of Kourovka Problem 18.48 (`Kourovka1848Question`), the cumulative horizontal conjecture (`CumulativeHorizConjecture`, proved at $k = 4$ in `cumulativeHorizConjecture_at_four`), the finite-width problem (`HorizFiniteWidthQuestion`), and three-generator class transposition subgroup families (`ThreeClassTranspositionsSubgroups`, `TwoCommutingThreeClassTranspositionsSubgroups`).

## Module Map

| Source Section / Item | Lean Module (`Papers.arxiv_2409_13341.*`) | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Lemma 2.2, $\varphi_m$, Section 3 Kohl identity | `Preliminaries` | `classParams_trichotomy`, `disjoint_residueClass_iff_not_gcd_dvd`, `kohlMonomorphism`, `kohl_two_four_identity` |
| Section 3, Propositions 3.1, 3.2, 3.4, Example 3.3 | `CTInfinity` | `classTransposition_eq_prod_split`, `ctInfinity`, `orderOf_listProd_horizClassTransposition`, `dihedral_example_one`, `dihedral_example_two`, `ctInfinity_eq_ctIntGroup` |
| Section 4, Graph $\Gamma(\tau_1, \tau_2)$, Lemma 4.1 | `ComponentGraphDefs` | `ClassTranspositionSpec`, `CTVertex`, `ctVertexMu`, `ctGraph`, `ctGraph_degree_one_or_two` |
| Section 4, Component types | `ComponentClassification` | `ComponentKind`, `component_classification`, `componentKind`, `component_classification_degree` |
| Section 4, Component permutations | `ComponentGraph` | `componentZSet`, `componentPermInt`, `mul_toPerm_apply_eq`, `componentPermInt_injOn` |
| Section 4, Theorem 4.2 | `ComponentGraphOrbits` | `finiteCycle_orbit_structure`, `finitePath_orbit_structure`, `biInfinitePath_orbit_structure`, `rayPath_orbit_structure` |
| Section 5, Lemmas 5.1–5.3, Theorem 5.4, Corollary 5.5 | `HorizontalOrders` | `no_zigzag_subgraph_of_orderedHorizSpec`, `finiteCycle_length_eq_one_of_orderedHorizSpec`, `no_eight_path_component_of_orderedHorizSpec`, `component_classification_orderedHorizSpec`, `counterexample_thm2_omitted_six_path`, `orderOf_horizClassTransposition_mul_mem`, `exists_horizClassTransposition_mul_orderOf_eq` |
| Section 2 Question 2.3 & Section 6 Open questions | `OpenQuestions` | `nonempty_cumulHorizThree_mulEquiv_perm_five`, `nonempty_cumulHorizFour_mulEquiv_perm_twelve`, `Kourovka1848Question`, `CumulativeHorizConjecture`, `HorizFiniteWidthQuestion`, `ThreeClassTranspositionsSubgroups` |
