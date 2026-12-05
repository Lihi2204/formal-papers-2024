# Formalization of `arxiv-2406.06152`

Formalization in Lean 4 of Kristóf Bérczi and Lydia Mirabel Mendoza-Cadena, *On the Complexity of Inverse Bivariate Multi-unit Assignment Valuation Problems* (`arXiv:2406.06152`).

## Scope

All compiled definitions, propositions, lemmas, theorems, and corollaries of `inverse_assignment_arxiv.tex` are formalized inside `namespace Papers.arxiv_2406_06152` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). For Theorems 3.5 and 4.2, the formalization proves the exact polynomial-size mixed-form linear programming reductions, explicit variable and constraint count bounds, and existence of optimal solutions (polynomial-time solvability of general linear programs is treated as external background rather than a formalized Turing-machine LP solver). For Theorem 3.3 and Corollary 3.4, input function tables on $T_\Phi$ are represented as integer-valued tables for discrete Turing-machine encodings, while weight witnesses remain real-valued ($w : V \times \{1, 2\} \to \mathbb{R}$).

The formalization reuses shared carriers and theorems from `Mathlib` and `PaperLib`, notably:
- Strong $\mathrm{NP}$-completeness of `3-Partition` (`Computability.ThreePartitionInstance`, `Computability.threePartitionLanguage`, `Computability.IsStronglyNPComplete`, `Computability.IsStronglyNPHard`, `Computability.threePartitionLanguage_isStronglyNPComplete`) from `PaperLib.Computability.Complexity.ThreePartition`.
- Mixed-form linear programming primal feasibility, primal optimality, and strong duality existence (`LinearProgramming.IsMixedLPPrimalFeasible`, `LinearProgramming.IsMixedLPPrimalOptimal`, `LinearProgramming.exists_isMixedLPPrimalOptimal_and_dualOptimal_of_bddBelow`) from `PaperLib.Optimization.LinearProgramming.MixedForm`.

## Module Map

| Module | Paper Section | Contents |
| --- | --- | --- |
| `Papers.arxiv_2406_06152.Defs` | §2.1, §2.3 | Grid $T_\Phi$, $\ell_1$/$\ell_\infty$ distances, $M^\natural$-convex sets, Proposition 2.1, convex hulls, hexagon edge lengths, and type classification. |
| `Papers.arxiv_2406_06152.MNaturalConcave` | §2.4, §3.3 | $M^\natural$-concave functions, Proposition 2.2, maximizer sets $D_f(p)$, unique slope vectors, and Theorem 3.5 (LP formulations for `Inverse-M^\natural-concave-Function`). |
| `Papers.arxiv_2406_06152.AssignmentValuation` | §2.5 | Unit-triangle counting identity, Minkowski sums of tight hexagon bounds, `AssignmentRep`, `IsAssignmentValuation`, and multi-agent maximizer decomposition. |
| `Papers.arxiv_2406_06152.AssignmentConcave` | §2.5, §3.1 | $M^\natural$-concavity of assignment valuations, vertex contraction, irreducible representations, Proposition 3.1, and Corollary 3.2. |
| `Papers.arxiv_2406_06152.AssignmentCharacterization` | §2.5 | Type-index uniqueness (`eq_on_triangleGrid_of_setTypeIndex_eq`) and Proposition 2.3 (maximizer-set characterization of assignment valuations). |
| `Papers.arxiv_2406_06152.Hardness` | §3.2 | `Determine-Weight` and `Determine-Opt-Weight` carriers, unary/binary encodings, and exact many-one reductions from `3-Partition`. |
| `Papers.arxiv_2406_06152.HardnessPolyTime` | §3.2 | Polynomial-time computability of the reductions, $\mathrm{NP}$ membership via lower-triangle slope certificates, Theorem 3.3, and Corollary 3.4. |
| `Papers.arxiv_2406_06152.Hexagonalization` | §4 | Feasible hexagonalizations of $T_\Phi$, Lemma 4.1, at-most-six point-containment bound, and Theorem 4.2 (mixed-form LP formulations for `Inverse-Hexagon`). |

## Statement Correspondence

| Paper Result | Source Location | Lean Declaration (`Papers.arxiv_2406_06152.*`) |
| --- | --- | --- |
| Proposition 2.1 (`prop:sets_as_ineq`) | `inverse_assignment_arxiv.tex:188–193` | `isMNaturalConvexSet2D_iff_exists_hexagonBounds`, `eq_hexagonFinset_tightBounds` |
| Edge-length identity | `inverse_assignment_arxiv.tex:234` | `HexagonBounds.edge_length_diff_eq`, `set_edge_length_diff_eq` |
| Proposition 2.2 (`prop:MN_concave_function_ineq_characterization`) | `inverse_assignment_arxiv.tex:252–259` | `isMNaturalConcave_iff_satisfiesLocalMNaturalIneq` |
| Maximizer-set $M^\natural$-convexity & unique slope | `inverse_assignment_arxiv.tex:261–266` | `IsMNaturalConcave.isMNaturalConvexSet2D_maximizerSet`, `unique_slope_of_twoDimMaximizer` |
| $M^\natural$-concavity of assignment valuations | `inverse_assignment_arxiv.tex:279` | `AssignmentRep.isMNaturalConcave_valuation`, `IsAssignmentValuation.isMNaturalConcave` |
| Proposition 2.3 (`prop:characterization_assig_val`) | `inverse_assignment_arxiv.tex:281–283` | `isAssignmentValuation_iff_twoDimMaximizers` |
| Vertex contraction & irreducible reduction | `inverse_assignment_arxiv.tex:301–306` | `AssignmentRep.contract_valuation`, `AssignmentRep.exists_irreducible_rep` |
| Proposition 3.1 (`prop:relation_w-p_and_varphi-edgeLength`) | `inverse_assignment_arxiv.tex:307–313` | `prop_relation_weight_slope_and_supply` |
| Corollary 3.2 (`cor:unique_irred_sol`) | `inverse_assignment_arxiv.tex:317–322` | `unique_irreducible_representation`, `exists_unique_irreducible_representation` |
| Theorem 3.3 (`thm:get_w_is_hard`) | `inverse_assignment_arxiv.tex:337–396` | `determineWeightLanguage_isStronglyNPComplete`, `determineWeightLanguage_isNPComplete_unary`, `determineWeightLanguage_isNPComplete_binary` |
| Corollary 3.4 (`thm:invSupply_is_N-Phard`) | `inverse_assignment_arxiv.tex:404–409` | `determineOptWeightL1Language_isStronglyNPHard`, `determineOptWeightLinfLanguage_isStronglyNPHard` |
| Theorem 3.5 (`thm:LP_MN_function`) | `inverse_assignment_arxiv.tex:421–433` | `inverseMNaturalConcave_lp_l1`, `inverseMNaturalConcave_lp_linf` |
| Maximizer family forms a feasible hexagonalization | `inverse_assignment_arxiv.tex:445` | `isFeasibleHexagonalization_twoDimMaximizers` |
| Lemma 4.1 (`lem:closure`) | `inverse_assignment_arxiv.tex:447–459` | `lemma_closure`, `lemma_closure_typeIndex`, `lemma_closure_lenLV_sub_lenRV` |
| Point containment bound ($\le 6$ hexagons per point) | `inverse_assignment_arxiv.tex:521` | `card_hexagons_containing_le_six`, `sum_card_hexagons_add_one_le` |
| Theorem 4.2 (`Inverse-Hexagon` LP formulation) | `inverse_assignment_arxiv.tex:505–522` | `inverseHexagon_lp_l1`, `inverseHexagon_lp_linf` |

## Source & Attribution

- **Title**: *On the Complexity of Inverse Bivariate Multi-unit Assignment Valuation Problems*
- **Author(s)**: Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena
- **Copyright**: Copyright © 2024 Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06152 (`arXiv:2406.06152`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

**Paper**: Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, *On the Complexity of Inverse Bivariate Multi-unit Assignment Valuation Problems* (`arXiv:2406.06152`).
