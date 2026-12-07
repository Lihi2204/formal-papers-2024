# Formalization of `arxiv-2406.06152`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Kristóf Bérczi and Lydia Mirabel Mendoza-Cadena, *On the Complexity of Inverse Bivariate Multi-unit Assignment Valuation Problems* (`arXiv:2406.06152`).

## Scope

All compiled definitions, propositions, lemmas, theorems, and corollaries of `inverse_assignment_arxiv.tex` are formalized inside `namespace Papers.arxiv_2406_06152` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Theorems 3.5 and 4.2** are formalized both structurally via exact polynomial-size mixed-form linear programming reductions over $\mathbb{R}$ (`inverseMNaturalConcave_lp_*`, `inverseHexagon_lp_*`) and algorithmically via unconditional polynomial-time multi-tape and multi-stack Turing machine solvers (`solveInverseMNL1`, `solveInverseMNLinf`, `solveInverseHexL1`, `solveInverseHexLinf`) backed by Khachiyan's ellipsoid LP solver (`PaperLib.Optimization.EllipsoidLP.lpMinimize`).
- **Theorem 3.3 and Corollary 3.4** are formalized both for signed integer tables (`DetermineWeightInstance`, `DetermineOptWeightInstance` in `Hardness` and `HardnessPolyTime`) and for arbitrary rational-valued tables $g : T_\Phi \to \mathbb{Q}$ (`DetermineWeightRatInstance`, `DetermineOptWeightRatInstance` in `RationalHardness` and `RationalHardnessNP`), with real-valued weight witnesses ($w : V \times \{1, 2\} \to \mathbb{R}$) and standard threshold decision languages for `Determine-Opt-Weight`.
- **Lemma 4.1 and Theorem 4.2** formalize the union closure $\mathcal{H}^\cup$ via geometric tile unions (`IsTileUnionOf` / `hexUnionClosure` in `Hexagonalization.lean`) matching the unit-triangle counting proof in the paper, while `LPPolyTime.lean` also proves an explicit counterexample (`counterexample_finsetUnionClosure_not_lemma_closure` on $T_5$) showing that bare lattice-point union (`finsetUnionClosure`) does not satisfy Lemma 4.1.

The formalization reuses shared carriers and theorems from `Mathlib` and `PaperLib`, notably:
- Strong $\mathrm{NP}$-completeness of `3-Partition` (`Computability.ThreePartitionInstance`, `Computability.threePartitionLanguage`, `Computability.IsStronglyNPComplete`, `Computability.IsStronglyNPHard`, `Computability.threePartitionLanguage_isStronglyNPComplete`) from `PaperLib.Computability.Complexity.ThreePartition.Defs` and `PaperLib.Computability.Complexity.ThreePartition.PolyTime`.
- Mixed-form linear programming primal feasibility, primal optimality, and strong duality existence (`LinearProgramming.IsMixedLPPrimalFeasible`, `LinearProgramming.IsMixedLPPrimalOptimal`, `LinearProgramming.exists_isMixedLPPrimalOptimal_and_dualOptimal_of_bddBelow`) from `PaperLib.Optimization.LinearProgramming.MixedForm`, as well as polynomial-time ellipsoid LP solving (`PaperLib.Optimization.EllipsoidLP.lpMinimize`, `PaperLib.Optimization.EllipsoidLP.computableInPolyTime_lpMinimize`).

## Module Map

| Module | Paper Section | Contents |
| --- | --- | --- |
| `Papers.arxiv_2406_06152.Defs` | §2.1, §2.3 | Grid $T_\Phi$, $\ell_1$/$\ell_\infty$ distances, $M^\natural$-convex sets, Proposition 2.1, convex hulls, hexagon edge lengths, and type classification. |
| `Papers.arxiv_2406_06152.MNaturalConcave` | §2.4, §3.3 | $M^\natural$-concave functions, Proposition 2.2, maximizer sets $D_f(p)$, unique slope vectors, and Theorem 3.5 (LP formulations for `Inverse-M^\natural-concave-Function`). |
| `Papers.arxiv_2406_06152.AssignmentValuation` | §2.5 | Unit-triangle counting identity, Minkowski sums of tight hexagon bounds, `AssignmentRep`, `IsAssignmentValuation`, and multi-agent maximizer decomposition. |
| `Papers.arxiv_2406_06152.AssignmentConcave` | §2.5, §3.1 | $M^\natural$-concavity of assignment valuations, vertex contraction, irreducible representations, Proposition 3.1, and Corollary 3.2. |
| `Papers.arxiv_2406_06152.AssignmentCharacterization` | §2.5 | Type-index uniqueness (`eq_on_triangleGrid_of_setTypeIndex_eq`) and Proposition 2.3 (maximizer-set characterization of assignment valuations). |
| `Papers.arxiv_2406_06152.Hardness` | §3.2 | Integer-table `Determine-Weight` and `Determine-Opt-Weight` carriers, unary/binary encodings, and exact many-one reductions from `3-Partition`. |
| `Papers.arxiv_2406_06152.HardnessPolyTime` | §3.2 | Polynomial-time computability of the reductions, $\mathrm{NP}$ membership via lower-triangle slope certificates, Theorem 3.3, and Corollary 3.4 (integer tables). |
| `Papers.arxiv_2406_06152.RationalHardness` | §3.2 | Rational-table `DetermineWeightRatInstance` and `DetermineOptWeightRatInstance`, unary/binary rational encodings, reduction from `Determine-Weight`, and Corollary 3.4 (rational tables). |
| `Papers.arxiv_2406_06152.RationalHardnessNP` | §3.2 | Multi-tape Turing machine binary $\mathrm{NP}$ verifier and Theorem 3.3 strong $\mathrm{NP}$-completeness for rational-table `Determine-Weight`. |
| `Papers.arxiv_2406_06152.Hexagonalization` | §4 | Feasible hexagonalizations of $T_\Phi$, Lemma 4.1 (`hexUnionClosure`), at-most-six point-containment bound, and Theorem 4.2 (mixed-form LP formulations for `Inverse-Hexagon`). |
| `Papers.arxiv_2406_06152.LPPolyTime` | §3.3, §4 | Explicit $T_5$ counterexample to bare lattice-point union closure (`finsetUnionClosure`) in Lemma 4.1, and polynomial-time multi-tape / multi-stack TM LP solvers for Theorem 3.5 (`solveInverseMNL1`, `solveInverseMNLinf`). |
| `Papers.arxiv_2406_06152.InverseHexagonPolyTime` | §4 | Polynomial-time multi-tape / multi-stack TM LP solvers and optimality proofs for Theorem 4.2 (`solveInverseHexL1`, `solveInverseHexLinf`). |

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
| Theorem 3.3 (`thm:get_w_is_hard`) | `inverse_assignment_arxiv.tex:337–396` | `determineWeightLanguage_isStronglyNPComplete`, `determineWeightLanguage_isNPComplete_unary`, `determineWeightLanguage_isNPComplete_binary`, `determineWeightRatLanguage_isStronglyNPComplete`, `determineWeightRatLanguage_isNPComplete_unary`, `determineWeightRatLanguage_isNPComplete_binary` |
| Corollary 3.4 (`thm:invSupply_is_N-Phard`) | `inverse_assignment_arxiv.tex:404–409` | `determineOptWeightL1Language_isStronglyNPHard`, `determineOptWeightLinfLanguage_isStronglyNPHard`, `determineOptWeightRatL1Language_isStronglyNPHard`, `determineOptWeightRatLinfLanguage_isStronglyNPHard` |
| Theorem 3.5 (`thm:LP_MN_function`) | `inverse_assignment_arxiv.tex:421–433` | `inverseMNaturalConcave_lp_l1`, `inverseMNaturalConcave_lp_linf`, `solveInverseMNL1_spec`, `computableInPolyTime_solveInverseMNL1`, `solveInverseMNLinf_spec`, `computableInPolyTime_solveInverseMNLinf` |
| Maximizer family forms a feasible hexagonalization | `inverse_assignment_arxiv.tex:445` | `isFeasibleHexagonalization_twoDimMaximizers` |
| Lemma 4.1 (`lem:closure`) | `inverse_assignment_arxiv.tex:447–459` | `lemma_closure`, `lemma_closure_typeIndex`, `lemma_closure_lenLV_sub_lenRV`, `counterexample_finsetUnionClosure_not_lemma_closure` |
| Point containment bound ($\le 6$ hexagons per point) | `inverse_assignment_arxiv.tex:521` | `card_hexagons_containing_le_six`, `sum_card_hexagons_add_one_le` |
| Theorem 4.2 (`Inverse-Hexagon` LP formulation & solver) | `inverse_assignment_arxiv.tex:505–522` | `inverseHexagon_lp_l1`, `inverseHexagon_lp_linf`, `solveInverseHexL1_spec`, `computableInPolyTime_solveInverseHexL1`, `solveInverseHexLinf_spec`, `computableInPolyTime_solveInverseHexLinf` |

## Source & Attribution

- **Title**: *On the Complexity of Inverse Bivariate Multi-unit Assignment Valuation Problems*
- **Author(s)**: Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena
- **Copyright**: Copyright © 2024 Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06152 (`arXiv:2406.06152v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

**Paper**: Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, *On the Complexity of Inverse Bivariate Multi-unit Assignment Valuation Problems* (`arXiv:2406.06152`).

1. **Geometric tile union vs. literal lattice-point union (Lemma 4.1 & Theorem 4.2)**: In Lemma 4.1 and Theorem 4.2 (`inverse_assignment_arxiv.tex:445–459,499`), the union closure $\mathcal{H}^\cup$ is reasoned about by summing vertical edge lengths $\ell_{\mathrm{LV}}(H_i) - \ell_{\mathrm{RV}}(H_i)$ over the union of elementary unit triangles forming a hexagon $H$. On a bare lattice-point union (`finsetUnionClosure`), two tiles can intersect along boundary lattice points without matching the union of their unit triangles: `counterexample_finsetUnionClosure_not_lemma_closure` (`LPPolyTime.lean`) constructs an explicit 15-tile feasible hexagonalization `hex5Tiles` of $T_5$ where `hex5Tiles 0 ∪ hex5Tiles 1` is $M^\natural$-convex and two-dimensional and contains a positive-type tile, yet is of zero type and violates type-index additivity. Accordingly, `Hexagonalization.lean` formalizes $\mathcal{H}^\cup$ via geometric tile unions (`IsTileUnionOf` / `hexUnionClosure`), under which `lemma_closure` and Theorem 4.2 hold unconditionally.
2. **Polynomial-time Turing-machine LP solvers (Theorems 3.5 & 4.2)**: Alongside the structural mixed-form LP reductions over $\mathbb{R}$ (`inverseMNaturalConcave_lp_*` in `MNaturalConcave.lean` and `inverseHexagon_lp_*` in `Hexagonalization.lean`), `LPPolyTime.lean` and `InverseHexagonPolyTime.lean` construct explicit polynomial-time multi-tape and multi-stack Turing machine algorithms (`solveInverseMNL1`, `solveInverseMNLinf`, `solveInverseHexL1`, `solveInverseHexLinf`) via `PaperLib.Optimization.EllipsoidLP.lpMinimize`, proving exact optimality and polynomial running time for rational tables $g : T_\Phi \to \mathbb{Q}$.
3. **Integer vs. rational input tables, supply codomain, and `(IR)` notation (Section 3)**:
   - While `Hardness.lean` and `HardnessPolyTime.lean` formalize Theorem 3.3 and Corollary 3.4 for signed integer tables (`DetermineWeightInstance`, `DetermineOptWeightInstance`), `RationalHardness.lean` and `RationalHardnessNP.lean` formalize the full rational-table generalization $g : T_\Phi \to \mathbb{Q}$ (`DetermineWeightRatInstance`, `DetermineOptWeightRatInstance`), with threshold decision languages for `Determine-Opt-Weight`.
   - The problem boxes for `Determine-Weight` and `Determine-Opt-Weight` (`inverse_assignment_arxiv.tex:333,400`) write $\varphi : V \to \mathbb{R}_{>0}$, whereas Section 2.5 (`inverse_assignment_arxiv.tex:272`) defines multi-unit assignment valuations with integer vertex supplies $\varphi : V \to \mathbb{Z}_{>0}$ and Section 3.2 sets $\varphi(i) = a_i \in \mathbb{Z}_{>0}$; the formalization uses integer supplies $\varphi : V \to \mathbb{Z}_{>0}$ throughout.
   - Equation `(IR)` (`inverse_assignment_arxiv.tex:303`) writes $\{w(i, 1), w(i, 2)\} \neq \{w(j, 1), w(j, 2)\}$ as sets rather than ordered vectors $(w(i, 1), w(i, 2)) \neq (w(j, 1), w(j, 2))$; matching vertex contraction (`inverse_assignment_arxiv.tex:301`) and Proposition 3.1, `AssignmentRep.IsIrreducible` (`AssignmentConcave.lean`) formalizes ordered pair injectivity.

