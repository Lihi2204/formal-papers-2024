# Revisiting Tree Canonization using Polynomials (`arXiv:2408.10338`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of all definitions, propositions, lemmas, theorems, and the
complexity remark in *"Revisiting Tree Canonization using polynomials"* under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Revisiting Tree Canonization using polynomials*
- **Author(s)**: V. Arvind, Samir Datta, Salman Faris, Asif Khan
- **Copyright**: Copyright © 2024 V. Arvind, Samir Datta, Salman Faris, Asif Khan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.10338 (`arXiv:2408.10338v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All public declarations live in `namespace Papers.arxiv_2408_10338` and are exported through
`Papers/arxiv_2408_10338.lean`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Lemma 1 — Eisenstein's criterion (`L247-253`) | `irreducible_map_rat_of_eisenstein`, `isPrimitive_and_irreducible_int_of_eisenstein` | `EisensteinTreePoly` |
| Theorem 1 — Formula evaluation in `L` (`L263-265`) | `formulaEvalMod_inSpace`, `formulaEvalEq_mem_L`, `cslibFormula_eval_iff_mem_formulaEvalEq`, `formulaEvalEq_witness` | `FormulaEvalLogSpace` |
| Proposition 1 — Degree of `C_v(x)` (`L319-322`) | `natDegree_treePoly`, `natDegree_labelledTreePoly` | `EisensteinTreePoly` |
| Lemma 2 — Irreducibility of `C_v(x)` (`L325-327`) | `irreducible_treePoly` | `EisensteinTreePoly` |
| Lemma 3 — Completeness of `C_T(x)` (`L338-340`) | `treePoly_eq_iff_iso` | `EisensteinTreePoly` |
| Theorem 2 — Tree canonization in `L` (`L361-364`) | `treeCanon_computableInLogSpace`, `treeCanon_completeInvariant`, `treeIsomorphism_mem_L`, `treeIsomorphism_witness` | `TreeCanonLogSpace` |
| Lemma 4 — Irreducibility of labelled `C_v(x)` (`L420-422`) | `irreducible_labelledTreePoly` | `EisensteinTreePoly` |
| Lemma 5 — Completeness of labelled `C_r(x)` (`L434-436`) | `labelledTreePolyInt_eq_iff_iso`, `labelledTreePoly_eq_iff_iso`, `poly_eq_of_eval_mod_primes_eq` | `EisensteinTreePoly` |
| Labelled tree canonization in `L` (`L454-467`) | `coloredTreeCanon_computableInLogSpace`, `coloredTreeCanon_completeInvariant`, `coloredTreeIsomorphism_mem_L` | `TreeCanonLogSpace` |
| Lemma 6 — Isomorphisms preserve block-cut structure (`L475-478`) | `iso_preserves_blockCut_structure` | `BlockGraphsCore` |
| Proposition 2 — Colored clique isomorphism (`L489-493`) | `coloredClique_iso_iff_card_fibers`, `card_eq_of_coloredClique_iso` | `BlockGraphsCore` |
| Lemma 7 — Labelled block-cut tree in `L` (`L500-504`) | `blockCutTreeGraph_computableInLogSpace`, `blockCutTreeGraph_iso`, `blockCutTreeGraph_isTree` | `BlockGraphsLogSpace`, `BlockGraphsIso` |
| Lemma 8 — Block graph completeness via block-cut tree (`L518-521`) | `blockGraph_iso_iff_labelledBlockCutTree_iso` | `BlockGraphsCore` |
| Theorem 3 — Block graph canonization in `L` (`L538-540`) | `blockGraphCanon_computableInLogSpace`, `blockGraphCanon_completeInvariant`, `blockGraphIsomorphism_mem_L`, `blockGraphIsomorphism_witness` | `BlockGraphs` |
| Remark 1 — `2`-clique-sum of cliques is `GI`-hard (`L550-560`) | `twoCliqueSum_counterexample_K2_empty3`, `remark1_unpadded_of_four_le`, `remark1_GI_logSpaceReducible` | `BlockGraphsCore`, `BlockGraphsRemark1` |
| Lemma 9 — Clique tree `T` of a `k`-tree and unique centre (`L584-588`) | `kTreeCliqueTree_isEmpty_of_card_eq_k`, `kTreeCliqueTree_isTreeDecomposition`, `kTreeCliqueTree_isTree`, `kTreeCliqueTree_existsUnique_center`, `kTreeCliqueTreeGraph_computableInLogSpace`, `treeCenterIdx_spec` | `KTreesCore`, `KTreesLogSpaceBase`, `KTreesIso` |
| Lemma 10 — Unique `(k+1)`-colouring extension and LogSpace labels (`L647-653`) | `existsUnique_coloring_extending`, `kTree_iso_iff_exists_coloring_treeIso`, `kTreeColorList_guarded_computableInLogSpace`, `kTreeVertColor_eq_chi`, `colorOf_kTreeColorList_eq` | `KTreesCore`, `KTreesLogSpace`, `KTreesColoring` |
| Theorem 4 — `k`-tree canonization in `L` (`L686-688`) | `kTreeCanon_computableInLogSpace`, `kTreeCanon_completeInvariant`, `kTreeIsomorphism_mem_L`, `kTreeIsomorphism_witness` | `KTrees` |

## Module Structure

- **Algebraic tree polynomials**: `EisensteinTreePoly` (built on `PaperLib.Combinatorics.SimpleGraph.RootedTree`, `Mathlib.RingTheory.Polynomial.Eisenstein.Criterion`, `Mathlib.NumberTheory.Chebyshev`, and `Mathlib.NumberTheory.Primorial`).
- **LogSpace streaming and graph primitives**: `LogSpaceStream`, `LogSpaceList` (built on `CslibFrontier` multi-tape Turing machines, `ComputableInLogSpace`, `ComputableInSpace`, and `Cslib.Complexity.Graph`).
- **Arithmetic formula evaluation in `L`**: `FormulaEvalDefs`, `FormulaEvalCore`, `FormulaEvalLogSpaceBase`, `FormulaEvalLogSpaceSteps`, `FormulaEvalLogSpace` (bridging to `Cslib.Circuits.Formula (Cslib.Circuits.arithSignature ℤ)` and `Cslib.Complexity.L`).
- **Euler tours and tree polynomial formula streaming**: `TreeEulerCore`, `TreeEulerLogSpace`, `TreePolyFormulaDefs`, `ColorRankLogSpace`, `TreePolyFormulaLogSpaceBase`, `TreePolyFormulaLogSpace`, `TreePolyFormulaCore`, `TreeCanonLogSpace`.
- **Block graphs and `2`-clique-sums**: `BlockGraphsCore`, `BlockGraphsLogSpace`, `BlockGraphsIso`, `BlockGraphsRemark1`, `BlockGraphs` (built on `TauCeti.Combinatorics.SimpleGraph.BlockCutTree`).
- **`k`-trees**: `KTreesCore`, `KTreesLogSpaceBase`, `KTreesLogSpace`, `KTreesIso`, `KTreesColoring`, `KTrees` (built on `PaperLib.Combinatorics.SimpleGraph.KTree` and `PaperLib.Combinatorics.SimpleGraph.TreeDecomposition`).

## Formalization Notes

1. **Small-order boundary in Remark 1 (`main.tex:550-560`, `arXiv:2408.10338`)**:
   Remark 1 constructs `G*` (`twoCliqueSumGraph G`) from a graph `G = (V, E)` by turning `V` into
   a clique `K_{|V|}` and attaching a fresh degree-`2` triangle vertex `v_e` to each edge `e ∈ E`.
   For graphs of order `|V| < 4`, the unpadded map `G ↦ G*` is not injective: the two-vertex
   complete graph `K_2` (which yields a single triangle `K_3` via its sole edge vertex) and the
   empty three-vertex graph `K̄_3` (which becomes `K_3` with no added vertices) are non-isomorphic
   yet satisfy `K_2* ≅ K̄_3* ≅ K_3`. This counterexample is proved unconditionally in
   `twoCliqueSum_counterexample_K2_empty3`. For all graphs with `|V| ≥ 4`, the unique maximal
   clique of size `≥ 4` recovers `V` canonically and the unpadded construction is a complete
   invariant (`twoCliqueSumGraph_iso_iff_of_four_le`, `remark1_unpadded_of_four_le`). Padding every
   input graph with four isolated vertices before applying `G ↦ G*` (`paddedTwoCliqueSum`) yields
   an unconditional deterministic logarithmic-space reduction from general `GraphIsomorphism` to
   `TwoCliqueSumIsomorphism` (`remark1_GI_logSpaceReducible`).

2. **Base `K_k` boundary in Lemma 9 (`main.tex:567, 575-588`, `arXiv:2408.10338`)**:
   The clique tree `T` (`kTreeCliqueTree G k`) of a `k`-tree `G` has as vertices the `(k + 1)`-cliques
   of `G` together with those `k`-cliques belonging to at least two `(k + 1)`-cliques. When `G` is
   the base `k`-tree `K_k` (`|V(G)| = k`), `G` contains no `(k + 1)`-cliques, so `kTreeCliqueTree G k`
   has empty vertex set (`kTreeCliqueTree_isEmpty_of_card_eq_k`) and consequently no tree centre.
   Under the sharp hypothesis `k + 1 ≤ |V(G)|` (equivalently, `G` has at least one `(k + 1)`-clique),
   `kTreeCliqueTree G k` is a nonempty tree defining a tree decomposition of `G` with a unique
   centre (`kTreeCliqueTree_isTreeDecomposition`, `kTreeCliqueTree_isTree`,
   `kTreeCliqueTree_existsUnique_center`). The full `k`-tree canonization algorithm `kTreeCanon`
   handles both the base `K_k` branch and the `|V(G)| ≥ k + 1` branch uniformly, establishing
   `kTreeCanon_completeInvariant` and `kTreeIsomorphism_mem_L` for all `k`-trees (`1 ≤ k`).
