# Decompositions of Linear Operators on Pre-Euclidean Spaces by Means of Graphs (`arXiv:2401.12916v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Decompositions of linear operators on pre-euclidean spaces by means of graphs*
- **Author(s)**: Hani Abdelwahab, Elisabete Barreiro, Antonio J. Calderón, José M. Sánchez
- **Copyright**: Copyright © 2024 Hani Abdelwahab, Elisabete Barreiro, Antonio J. Calderón, José M. Sánchez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.12916 (`arXiv:2401.12916v1`); DOI: https://doi.org/10.3390/MATH11030725; Mathematics 11 (2023) special Issue "Functional Analysis, Topology   and Quantum Mechanics II", no. 3, 725
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of `arXiv:2401.12916v1` (the latest version posted on arXiv), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry`s or extra axioms.

Every definition, theorem, lemma, corollary, example, TikZ graph construction, and counterexample across Sections 2–5 of the paper is formalized at full arbitrary-dimension generality over arbitrary fields $\mathbb{F}$ (without `[Fintype]` or `[FiniteDimensional]` restrictions on general results):

1. **Associated Graph Construction & Component Subspaces** ([`Papers/arxiv_2401_12916/AssociatedGraph.lean`](Papers/arxiv_2401_12916/AssociatedGraph.lean)):
   - Pre-euclidean spaces `(V, B)` (`LinearMap.BilinForm F V`), morphisms (`PreEuclideanMorphism`), isomorphisms (`PreEuclideanIso`), automorphisms (`PreEuclideanAut`), orthogonality (`AreOrtho`, `AreOrthoSubspaces`), orthogonal direct sums (`IsOrthogonalDirectSum`), and Example 2.1 (`realScalarBilin`).
   - The associated directed graph $\Gamma(f, \mathcal{B})$ formalized both over the basis index type (`associatedDigraph B f b : Digraph I`) and literally on the basis subset `Set.range b` (`associatedDigraphSet B f b : Digraph (Set.range b)`), linked by the canonical isomorphism `associatedDigraphIsoSet`.
   - Subspaces admitting a basis inherited from $\mathcal{B}$ (`HasInheritedBasis`, `inheritedBasis`), characterization via arbitrary basis subsets (`hasInheritedBasis_iff_exists_basis_subset`), and basis-index partitioning of complementary subspaces (`partition_of_isCompl_hasInheritedBasis`).
   - Weakly connected component subspaces `componentSubspace B f b W`, $f$-invariance (`componentSubspace_fInvariant`), restricted component operators (`componentOperator B f b W`), orthogonal direct-sum decomposition `isOrthogonalDirectSum_componentSubspace`, and exact TikZ adjacency and non-orthogonality proofs for Examples 3.1 and 3.2.

2. **$f$-Indecomposability & Operator Decomposition Theorem** ([`Papers/arxiv_2401_12916/Decomposition.lean`](Papers/arxiv_2401_12916/Decomposition.lean)):
   - $f$-decomposability (`IsFDecomposable`) and $f$-indecomposability (`IsFIndecomposable`), together with the two-part cut-partition equivalence `isFDecomposable_iff_exists_partition`.
   - Connectivity characterization of $f$-indecomposability (`associatedDigraph_preconnected_iff_isFIndecomposable` unconditionally over arbitrary index types; `associatedDigraph_connected_iff_isFIndecomposable` when nonempty).
   - Indecomposability of each component subspace (`componentSubspace_isFIndecomposable`).
   - The main operator decomposition theorem (`preEuclidean_operator_decomposition` at arbitrary dimension via finite-support sums `∑ᶠ`, plus `preEuclidean_operator_decomposition_fintype`), showing $\mathcal{V} = \bigperp_{W} U_W$, $f = \sum_W f_W$, $f_W|_{U_W} = f|_{U_W}$, $f_W(U_W) \subseteq U_W$, $f_W\bigl(\bigoplus_{W' \neq W} U_{W'}\bigr) = 0$, and $f_W$-indecomposability of each $U_W$.
   - Complete formalizations of Examples 3.3, 3.4 (over $\mathbb{C}$), 3.5 (over $\mathbb{R}$), and 3.6 (over an arbitrary field $\mathbb{F}$ with $\alpha, \beta \neq 0$).

3. **$f$-Equivalence of Bases & Equivalence of Decompositions** ([`Papers/arxiv_2401_12916/BasisEquivalence.lean`](Papers/arxiv_2401_12916/BasisEquivalence.lean)):
   - $f$-equivalence of bases (`AreFEquivalent`), equivalence-relation API, and induced index bijection `indexEquivOfImageEq`.
   - Graph isomorphism theorem (`associatedDigraphIsoOfFEquiv`, `associatedDigraph_iso_of_areFEquivalent`, `associatedDigraphSet_iso_of_areFEquivalent`).
   - Equivalence of orthogonal direct-sum decompositions (`AreEquivalentDecompositions`) and preservation of both associated graphs and component operator decompositions under $f$-equivalence (`fEquivalent_implies_graphIso_and_decompEquiv`, `fEquivalent_joint_equivalence`).
   - Example 4.1 (non-isomorphic 18-arc and 20-arc associated graphs on $\mathbb{R}^5$ via `Digraph.Iso.arcCount_eq`) and Remark 4.1 (counterexample to the converse on $\mathbb{R}^3$ with $f = 0$).

4. **Minimality & Weak Symmetry** ([`Papers/arxiv_2401_12916/Minimality.lean`](Papers/arxiv_2401_12916/Minimality.lean)):
   - Weak symmetry of directed graphs (`Digraph.IsWeaklySymmetric` from [`PaperLib.Combinatorics.Digraph.WeaklySymmetric`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/WeaklySymmetric.lean)) and vertex-list path equivalence (`associatedDigraph_isWeaklySymmetric_iff_vertexList`).
   - Minimality of $(\mathcal{V}, \langle \cdot, \cdot \rangle)$ relative to a basis $\mathcal{B}$ (`IsMinimal`), proof that minimality implies weak symmetry of $\Gamma(f, \mathcal{B})$ (`isWeaklySymmetric_associatedDigraph_of_isMinimal`), and connectivity/strong-connectivity corollaries (`preconnected_associatedDigraph_of_isMinimal`, `connected_associatedDigraph_of_isMinimal`, `isStronglyConnected_associatedDigraph_of_isMinimal`).
   - Example 5.1 (all three weakly symmetric non-symmetric TikZ graphs on 4, 5, and 6 vertices, plus a 4-dimensional minimal cyclic-shift witness) and Remark 5.1 (4-dimensional real counterexample showing weak symmetry and connectivity do not imply minimality).

## Section-to-Module Mapping

| Paper Section / Item | Lean 4 Module | Primary Declarations |
|:--- |:--- |:--- |
| Section 2, Defs 2.1–2.2, Ex 2.1 | `AssociatedGraph` | `PreEuclideanMorphism`, `PreEuclideanIso`, `PreEuclideanAut`, `AreOrtho`, `AreOrthoSubspaces`, `IsOrthogonalDirectSum`, `realScalarBilin` |
| Section 3, Def 3.1 | `AssociatedGraph` | `associatedDigraph`, `associatedDigraphSet`, `associatedDigraphIsoSet`, `associatedDigraph_adj_iff_set_ne_zero` |
| Section 3, Ex 3.1 & Ex 3.2 | `AssociatedGraph` | `exampleOne*`, `not_pairwise_ortho_within_component_exampleOne`, `exampleTwo*`, `exampleTwo_associatedDigraph_arcCount` |
| Section 3, Eqs (2)–(3) & Def 3.2 | `AssociatedGraph` | `HasInheritedBasis`, `inheritedBasis`, `componentSubspace`, `componentBasis`, `componentOperator`, `isOrthogonalDirectSum_componentSubspace` |
| Section 3, Def 3.3, Exs 3.3–3.4 | `Decomposition` | `IsFDecomposable`, `IsFIndecomposable`, `isFDecomposable_iff_exists_partition`, `exampleOne_isFIndecomposable`, `exampleThree*` |
| Section 3, Thm 3.1, Cor 3.1, Ex 3.5 | `Decomposition` | `associatedDigraph_preconnected_iff_isFIndecomposable`, `associatedDigraph_connected_iff_isFIndecomposable`, `componentSubspace_isFIndecomposable`, `exampleFour*` |
| Section 3, Thm 3.2, Ex 3.6 | `Decomposition` | `preEuclidean_operator_decomposition`, `preEuclidean_operator_decomposition_fintype`, `exampleFive*` |
| Section 4, Ex 4.1, Def 4.1, Lem 4.1 | `BasisEquivalence` | `AreFEquivalent`, `indexEquivOfImageEq`, `associatedDigraphIsoOfFEquiv`, `associatedDigraph_iso_of_areFEquivalent`, `exampleTwoNewBasis*`, `not_iso_associatedDigraph_exampleTwo_newBasis` |
| Section 4, Def 4.2, Thm 4.1, Rem 4.1 | `BasisEquivalence` | `AreEquivalentDecompositions`, `fEquivalent_implies_graphIso_and_decompEquiv`, `fEquivalent_joint_equivalence`, `remarkFourOne*`, `not_areFEquivalent_remarkFourOne` |
| Section 5, Def 5.1, Ex 5.1 | `Minimality` | `Digraph.IsWeaklySymmetric`, `associatedDigraph_isWeaklySymmetric_iff_vertexList`, `exampleFiveOneGraphOne`–`Three`, `minimalCycleWitness*` |
| Section 5, Def 5.2, Thm 5.1, Cor 5.1, Rem 5.1 | `Minimality` | `IsMinimal`, `isWeaklySymmetric_associatedDigraph_of_isMinimal`, `isFIndecomposable_of_isMinimal`, `connected_associatedDigraph_of_isMinimal`, `isStronglyConnected_associatedDigraph_of_isMinimal`, `remarkFiveTwo*` |

## Mathematical & Formalization Notes

- **Arbitrary-dimension operator sums**: In Theorem 3.2, when the set of connected components is infinite, the operator identity $f = \sum_{i \in I} f_i$ is formalized pointwise via `Function.HasFiniteSupport` and `finsum` (`∑ᶠ W, componentOperator B f b W x = f x`), accompanied by the operator-level finite sum `(∑ W, componentOperator B f b W) = f` whenever `[Fintype (associatedDigraph B f b).WCC]`.
- **Direct sums along connected components**: In Equation (3) and Corollary 3.1, the notation $\bigperp_{v_j \in [v_i]} \mathbb{F} v_j$ denotes the direct sum $\bigoplus_{v_j \in [v_i]} \mathbb{F} v_j$ (as written in the proof of Theorem 3.2); basis vectors within the same connected component need not be orthogonal (for example, in Example 3.1, $\langle e_2, e_5 \rangle = 7 \neq 0$ inside $[e_1]$), while distinct connected components generate mutually orthogonal subspaces.
- **Connectivity on empty index sets**: Matching the paper's cut-partition criterion for connectedness (every partition of vertices into two nonempty sets has a crossing edge), Theorem 3.1 and Corollary 5.1 hold unconditionally for arbitrary index sets (including empty ones) via `SimpleGraph.Preconnected`, with `SimpleGraph.Connected` provided alongside whenever the index set or space is nonempty/nontrivial.
