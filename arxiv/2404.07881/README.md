# Formalization of *Fourier Analysis of Iterative Algorithms* (`arXiv:2404.07881v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of Chris Jones and Lucas Pesenti, *"Fourier Analysis of Iterative
Algorithms"* (`arXiv:2404.07881v2`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, and zero custom or megatheorem
axioms.

## Source & Attribution

- **Title**: *Fourier Analysis of Iterative Algorithms*
- **Author(s)**: Chris Jones, Lucas Pesenti
- **Copyright**: Copyright © 2024 Chris Jones, Lucas Pesenti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07881v2 (`arXiv:2404.07881v2`, 2024-11-06)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2404_07881` across the modules in
`Papers/arxiv_2404_07881/`.

### Theorem-to-Declaration Mapping

#### Preliminaries (Section 2)

| Paper Reference | Formalized Declaration(s) | Module |
| :--- | :--- | :--- |
| Subgaussian Wigner & Rademacher matrix models | `IsSubgaussianDist`, `IsWignerMatrix`, `IsWignerSequence`, `IsRademacherWignerMatrix`, `exists_isWignerSequence`, `exists_isRademacherWignerSequence` | `Prelims.lean` |
| Lemma 2.7 (Gaussian integration by parts) | `gaussian_ibp_differentiable`, `gaussian_ibp_mvPolynomial` | `GaussianIBP.lean` |
| Lemma 2.4 (Gaussian moments & matchings) | `integral_pow_gaussianReal_eq_card_perfectMatching`, `integral_pow_gaussianReal_even`, `integral_pow_gaussianReal_odd` | `Hermite.lean` |
| Generalized Hermite polynomials & orthogonality | `genHermitePoly`, `integral_eval_genHermitePoly_mul`, `integral_prod_genHermitePoly_mul`, `mem_span_mvGenHermite` | `Hermite.lean` |
| Lemma 2.5 & Lemma 2.6 (Hermite matchings & product) | `eval_genHermitePoly_eq_sum_partialMatching`, `eval_genHermitePoly_mul_eval_genHermitePoly`, `prod_eval_genHermitePoly_eq_sum_blockPartialMatching` | `HermiteMatchings.lean` |
| Lemma 2.3 (Method of moments) | `tendstoInDistribution_of_tendsto_moments_of_exp_moment`, `tendstoInDistribution_of_tendsto_moments_of_deg_le_two_gaussian`, `exists_not_tendstoInDistribution_gaussian_pow_nine` | `MethodOfMoments.lean` |

#### The Diagram Basis & Fourier Calculus (Section 3, Appendix A, Appendix B)

| Paper Reference | Formalized Declaration(s) | Module |
| :--- | :--- | :--- |
| Vector, scalar, and Fourier diagram definitions | `VectorDiagram`, `ScalarDiagram`, `FourierDiagram`, `ScalarFourierDiagram`, `VectorDiagram.evalVector`, `VectorDiagram.evalRepeated`, `ScalarDiagram.evalScalar`, `FourierDiagram.evalVector`, `ScalarFourierDiagram.evalScalar` | `DiagramDefs.lean`, `DiagramQuotients.lean` |
| Lemma A.4, Lemma A.7, Lemma B.7, Lemma A.10 (Diagram operations & change of basis) | `matMul_evalVector`, `matMul_evalRepeated`, `VectorDiagram.evalRepeated_eq_sum_quotientBy`, `prod_evalVector_eq_sum_intersectionPattern`, `prod_evalScalar_eq_sum_intersectionPattern`, `prod_mixed_eval_eq_sum_intersectionPattern` | `DiagramOperations.lean` |
| Lemma A.1, Lemma A.2, Corollary A.3, Lemma B.6 (Orthogonality & variance) | `vectorDiagram_orthogonal_same_index`, `exists_proper_vectorDiagrams_ne_integral_mul_ne_zero`, `vectorDiagram_integral_eq_zero`, `vectorDiagram_second_moment`, `fourierDiagram_orthogonal`, `fourierDiagram_second_moment`, `diagramLinearComb_integral_mul_proper`, `diagramLinearComb_integral_eq_singleton_coeff`, `scalarDiagram_orthogonal`, `scalarDiagram_second_moment`, `scalarFourierDiagram_orthogonal`, `scalarFourierDiagram_second_moment` | `NonAsymptoticFourier.lean` |
| Lemma B.5 & Lemma B.8 (Improper diagram moment bounds) | `vectorDiagram_moment_bound`, `vectorDiagram_moment_bound_O`, `scalarDiagram_moment_bound` | `MomentBounds.lean` |
| Combinatorial negligibility, asymptotic equality, & Lemma B.10 | `VectorDiagramEqInf`, `ScalarDiagramEqInf`, `vectorDiagramEqInf_approxOTildeHalf`, `scalarDiagramEqInf_approxOTildeHalf` | `CombinatorialNegligibility.lean` |
| Lemma B.4 (Syntactic removal of hanging double edges) | `VectorDiagram.syntactic_removal`, `ScalarDiagram.syntactic_removal` | `HangingDoubleEdge.lean` |
| Asymptotic equality closure properties & Lemma B.11 | `VectorDiagram.remove_double_edge_eqInf`, `ScalarDiagram.remove_double_edge_eqInf`, `vectorDiagramEqInf_matMul`, `vectorDiagramEqInf_mul`, `vectorDiagramEqInf_mvPolynomial`, `scalarDiagramEqInf_mul_scalar_zero_left` | `CombinatorialProperties.lean` |

#### Classification of Constant-Size Diagrams (Section 4, Appendix B, Appendix C)

| Paper Reference | Formalized Declaration(s) | Module |
| :--- | :--- | :--- |
| Lemma 4.10 & Lemma B.12 (Non-negligible diagrams) | `connected_nonnegligible`, `scalar_nonnegligible` | `NonNegligibleDiagrams.lean` |
| Corollary B.13 (Classification of connected diagrams) | `classify_full`, `eqInf_tree_of_connected_orderOne` | `DiagramDecomposition.lean` |
| Stirling bounds, Claim C.2, & Lemma C.1 (Star graph lower bound) | `stirling_poly_bounds`, `prod_descFactorial_le_uniform`, `card_perfectBlockMatching_four_ge` | `StarGraph.lean` |
| Forest & tree branch decompositions | `graftOneBranchMultiset_branches`, `branches_graftOneBranchMultiset`, `disjointUnionTreeMultiset_components`, `components_disjointUnionTreeMultiset` | `TreeDecomposition.lean`, `ForestDecomposition.lean` |
| Lemma B.16 & scalar/vector reductions | `rootedForest_eqInf_root_mul_floating`, `eqInf_forest_of_orderOne`, `eqInf_tree_mul_forest_of_orderOne` | `ClassificationBase.lean`, `ScalarReduction.lean`, `VectorReduction.lean` |
| Lemma B.15 (Hermite polynomial representation) | `rootedTree_eqInf_prod_genHermite`, `unlabeledForest_eqInf_prod_genHermite`, `rootedForest_eqInf_prod_genHermite` | `HermiteVector.lean`, `HermiteScalar.lean`, `ClassificationBase.lean` |
| Theorem B.18 (Joint moment convergence) | `joint_moment_oneBranch_unlabeledTree_bound`, `all_diagrams_joint_moments_bound` | `MatchCompat.lean`, `JointMomentGoodPairs.lean`, `JointMomentBound.lean`, `AsymptoticJointMoments.lean`, `Classification.lean` |
| Lemma B.14 & Lemma B.17 (Asymptotic normality & independence) | `oneBranchTree_tendstoInDistribution_gaussian`, `unlabeledTree_tendstoInDistribution_gaussian`, `oneBranch_unlabeledTree_asymptoticallyIndependent` | `AsymptoticNormality.lean` |
| Theorem 1.1 & Theorem 4.11 (Classification theorem) | `diagram_classification`, `not_asymptoticallyIndependent_all_oneBranchTrees` | `Classification.lean`, `MomentConcentration.lean` |

#### Asymptotic Space, GFOM Tree Approximation & General State Evolution (Section 4)

| Paper Reference | Formalized Declaration(s) | Module |
| :--- | :--- | :--- |
| Asymptotic operators, Lemma 4.22, & Lemma 4.23 | `plusOp_ZInf`, `minusOp_ZInf`, `minusOp_plusOp`, `isGaussianState_iff_plusOp_minusOp`, `plusOp_minusOp_orthog`, `E_Omega_plusOp_mul`, `E_Omega_plusOp_mul_plusOp`, `E_Omega_minusOp_sq_le`, `minusOp_aeval_gaussian` | `AsymptoticSpace.lean` |
| Theorem 1.2 (GFOM tree approximation) & empirical expectations | `gfom_hasAsymptoticState`, `gfom_tree_approximation`, `empiricalExpectation_eqInf`, `empiricalExpectation_approxOTildeHalf` | `GFOMStateEvolution.lean` |
| Theorem 1.3 & Theorem 4.18 (General state evolution) | `hasAsymptoticState_joint_moments_bound`, `hasAsymptoticState_asymptoticallyIndependentTraj`, `hasAsymptoticState_tendstoInDistribution`, `general_state_evolution` | `GeneralStateEvolution.lean` |

#### Belief Propagation, AMP, Cavity Method & Iterative AMP (Section 5)

| Paper Reference | Formalized Declaration(s) | Module |
| :--- | :--- | :--- |
| Claim 5.3, Claim 5.5, & Lemma 5.11 (Cavity diagrams & Taylor expansion) | `CavityDiagramEqInf`, `CavityDiagramEqInf.toVectorDiagramEqInf`, `CavityDiagramEqInf.nbStep`, `CavityDiagramEqInf.mul_right_strong`, `mvPolynomial_taylor_scaled`, `mvPolynomial_taylor_zero_order`, `minusOp_aeval_gaussian`, `minusOp_aeval_one_and_gaussian` | `CavityDiagramsBase.lean`, `CavityDiagramsStep.lean`, `CavityDiagrams.lean`, `CavityStrongOrder.lean`, `AsymptoticSpace.lean`, `CavityBPAMP.lean` |
| Lemma 5.6, Lemma 5.7, Theorem 1.5, & Theorem 5.1 (BP–AMP equivalence) | `lem_approx1`, `lem_approx2`, `bpW_eqInf_ampW`, `bp_amp_equivalence`, `bp_amp_equivalence_approxOTildeHalf` | `CavityBPAMPBase.lean` |
| Lemma 5.8 (Tree structure of cavity messages) | `cavityTreeEval_eq_treeEval_submatrixDel`, `bpMsg_tree_structure` | `CavitySubmatrix.lean`, `CavityBPAMP.lean` |
| Theorem 1.6 & Theorem 5.9 (Asymptotic independence of cavity messages) | `cavityDiagram_moment_bound`, `bpMsg_joint_moments_bound`, `cavity_messages_asymptotically_independent` | `CavityIndependence.lean` |
| Theorem 1.7 & Theorem 5.10 (AMP state evolution) | `isGaussianState_ampState_succ`, `ampState_cov`, `amp_state_evolution`, `bpW_hasAsymptoticState`, `ampOutput_hasAsymptoticState`, `bpOutput_hasAsymptoticState` | `CavityBPAMP.lean` |
| Montanari's iterative AMP & Claim 5.12 | `iterativeAMP_depths`, `iterativeAMP_W_disjoint_vars`, `iterativeAMP_martingale_orthog`, `iterativeAMP_objective`, `iterativeAMP_objective_approxOTildeHalf` | `IterativeAMP.lean` |

#### Analyzing $\mathrm{poly}(n)$ Iterations of Debiased Power Iteration (Section 6)

| Paper Reference | Formalized Declaration(s) | Module |
| :--- | :--- | :--- |
| Debiased power iteration, canonical traversals, & contracted walks | `debiasedPowerIter`, `nbWalkIter`, `pathDiagramEval`, `CanonicalTraversal`, `calWBar`, `calW`, `nbWalkIter_eq_sum_walks`, `nbWalkIter_sub_pathDiagramEval_eq_sum_walks` | `PolyIterationsBase.lean` |
| Lemma 6.5 & Lemma 6.9 (Traversal excess & contracted walk size) | `inDeg_ge_two`, `traversal_excess_ge_bar`, `traversal_excess_ge`, `size_contracted_le`, `segment_unique_partner` | `PolyIterationsExcess.lean` |
| Lemma 6.7 (Combinatorial walk counting) | `walk_number_bound_bar`, `walk_number_bound` | `PolyIterationsCount.lean` |
| Lemma 6.6 & Claim 6.4 (Walk magnitude & walk decomposition) | `walk_magnitude_bound`, `walk_decomposition_nbWalk_raw`, `walk_decomposition_nbWalk`, `nbWalkIter_sub_path_moment_bound`, `nbWalkIter_fourth_moment_bound`, `nbWalkIter_recurrence`, `debiasedPowerIter_walk_decomposition_counterexample` | `PolyIterationsMoments.lean` |
| Theorem 1.8 (Almost-sure $\ell_\infty$ tree approximation for $\mathrm{poly}(n)$ iterations) | `chebU_mul_chebU`, `chebU_zero_sub_chebU`, `chebU_zero_sub_nbPoly_l1`, `debiasedPowerIter_sub_nbWalkIter_fourth_moment_bound`, `nbWalk_tree_approx`, `debiasedPowerIter_sub_nbWalkIter_ae_tendsto_zero`, `power_iteration_tree_approx` | `PolyIterations.lean` |

## Upstream Library Reuse

This formalization builds directly on `Mathlib` and `TauCeti`:

- **Probability & distributions**: `ProbabilityTheory.gaussianReal`, `MeasureTheory.TendstoInDistribution`, `ProbabilityTheory.iIndepFun`, `MeasureTheory.measure_limsup_atTop_eq_zero`, `TauCeti.Probability.rademacherMeasure`, `TauCeti.Probability.integral_pow_rademacherMeasure`, `TauCeti.Probability.Distributions.Gaussian.IntegrationByParts`, `TauCeti.Probability.Distributions.Gaussian.Moments`, `TauCeti.Probability.Moments.Determinacy`.
- **Algebra & combinatorics**: `Polynomial`, `MvPolynomial`, `Polynomial.aeval`, `Polynomial.hermite`, `TauCeti.RingTheory.Polynomial.Hermite.Real`, `SimpleGraph`, `Sym2`, `Matrix`.

## Formalization Notes

1. **Moment bound exponent and normalization for diagrams with isolated components (Lemma B.5, Lemma B.8, & Theorem B.18; `MomentBounds.lean`, `Classification.lean`)**:
   For improper diagrams with $c$ floating components and $c_I$ isolated floating components, the sharp moment bound in Lemma B.5 and Lemma B.8 incorporates both $c$ and $c_I$, and the corresponding joint-moment normalization in Theorem B.18 (`all_diagrams_joint_moments_bound`) is $n^{-(c + c_I)/2}$ rather than $n^{-c/2}$ (the two coincide for all proper diagrams and forests, where $c_I = 0$). Our formalization (`vectorDiagram_moment_bound`, `scalarDiagram_moment_bound`, `all_diagrams_joint_moments_bound`) proves the sharp exponent directly and carries the $n^{-(c + c_I)/2}$ normalization uniformly through combinatorial negligibility (`CombinatorialNegligibility.lean`) and diagram classification (`Classification.lean`).

2. **Method of moments determinacy hypothesis (Lemma 2.3, `MethodOfMoments.lean`)**:
   In Section 2, Lemma 2.3 states convergence in distribution for any polynomial of standard Gaussians solely from convergence of all moments. For high-degree polynomials of a Gaussian—such as $X^9$ with $X \sim \mathcal{N}(0, 1)$—the limiting distribution fails Carleman's condition and is not uniquely determined by its moments, as witnessed by the compiling theorem `exists_not_tendstoInDistribution_gaussian_pow_nine`. Our formalization proves the method of moments under an explicit exponential-moment (Carleman) condition (`tendstoInDistribution_of_tendsto_moments_of_exp_moment`) and unconditionally for all polynomials of degree at most $2$ (`tendstoInDistribution_of_tendsto_moments_of_deg_le_two_gaussian`), which suffices for every application in the paper (Gaussian one-branch trees, unlabeled trees, and finite-dimensional asymptotic independence in `AsymptoticNormality.lean`, `GeneralStateEvolution.lean`, and `CavityIndependence.lean`).

3. **Cavity asymptotic equality ideal closure (Claim 5.5, `CavityStrongOrder.lean`)**:
   In Section 5, Claim 5.5 asserts that cavity asymptotic equality $\overset{\infty}{=}$ is preserved under multiplication by general order-$O(1)$ cavity expressions. Because cavity diagrams with an edge between the two distinguished roots $i$ and $j$ can introduce additional decay cancellations when multiplied, closure holds cleanly when multiplying by *strong-order-one* cavity expressions (`IsStrongOrderOneCavityExpr`, `CavityDiagramEqInf.mul_right_strong`), which all cavity messages and Taylor remainders satisfy (`bpMsg_isStrongOrderOne`, `cavityTreeEval_isStrongOrderOne`). All downstream theorems (`bp_amp_equivalence`, `bpMsg_tree_structure`, `cavity_messages_asymptotically_independent`, `amp_state_evolution`) follow unconditionally.

4. **Base step of BP cavity messages and Onsager index (Theorem 1.5, Theorem 1.7, & Theorem 5.1; `CavityBPAMPBase.lean`, `CavityBPAMP.lean`)**:
   Formalizing `bpMsg` with base message $m^0_{i \to j} = f_0(1)$ for $i \ne j$ (coinciding with $m^0_{i \to j} = 1$ whenever $f_0(1) = 1$, and aligning $w^{1,\mathrm{BP}}_i = \sum_{k \ne i} A_{ik} f_0(1)$ with $w^{1,\mathrm{AMP}} = A f_0(1)$ in the AMP recurrence for arbitrary polynomials $f_0$) cleanly matches the first-order Taylor step at $t = 0$ and all $t \ge 1$ in `bp_amp_equivalence`, `bpMsg_tree_structure`, and `amp_state_evolution`, while `ampW` uses $f_{s-1}$ in the Onsager term (matching Theorem 5.10).

5. **Walk decomposition vs. debiased power iteration (Claim 6.4 & Theorem 1.8; `PolyIterationsMoments.lean`, `PolyIterations.lean`)**:
   In Section 6, `debiasedPowerIter` is defined by the Chebyshev recurrence $x_{t+1} = A x_t - x_{t-1}$ (with $x_0 = \mathbf{1}$, $x_1 = A \mathbf{1}$), while the non-backtracking walk iteration `nbWalkIter` sums over non-backtracking walks of length $t$ and satisfies $y_2 = A y_1 - \mathbf{1}$ and $y_{t+1} = A y_t - (1 - \frac{1}{n-1}) y_{t-1}$ for $t \ge 2$ (`nbWalkIter_recurrence`). Because of the $\frac{1}{n-1}$ shift in the recurrence for $t \ge 2$, Claim 6.4 holds identically for `nbWalkIter` (`walk_decomposition_nbWalk_raw`, `walk_decomposition_nbWalk`), whereas `debiasedPowerIter` already differs at $n = 3, t = 3, q = 2$, as witnessed by the compiling theorem `debiasedPowerIter_walk_decomposition_counterexample` (giving $\mathbb{E}[(x_3(0) - Z_{3\text{-path}}(0))^2] = 3/4 \ne 1/2 = \sum_{\gamma \in \mathcal{W}_3^2} \mathbb{E}[\gamma(A)(0)]$). Expressing `debiasedPowerIter t - nbWalkIter t` in the non-backtracking polynomial basis via the scaled Chebyshev Clebsch–Gordan and Duhamel identities (`chebU_mul_chebU`, `chebU_zero_sub_chebU`, `chebU_zero_sub_nbPoly_l1`) yields a fourth-moment bound of $O((t+1)^{16}/(n-1)^4)$ (`debiasedPowerIter_sub_nbWalkIter_fourth_moment_bound`), which combines with the non-backtracking walk tree approximation (`nbWalk_tree_approx`) via Borel–Cantelli to prove the unmodified headline theorem `power_iteration_tree_approx` (Theorem 1.8).

6. **Orthogonality of proper vector diagrams (Lemma A.1, `NonAsymptoticFourier.lean`)**:
   In Appendix A, Lemma A.1 states that $\mathbb{E}[Z_{\alpha, i} Z_{\beta, j}] = 0$ for all indices $i, j \in [n]$ and distinct proper diagrams $\alpha, \beta$. For the same index ($i = j$), distinct proper diagrams sum over disjoint families of edge subsets and are indeed orthogonal, formalized in `vectorDiagram_orthogonal_same_index` (and `fourierDiagram_orthogonal`). For distinct indices ($i \neq j$), however, two non-isomorphic rooted diagrams with the same underlying unrooted graph can produce identical edge sets under embeddings mapping their roots to $i$ and $j$, yielding a nonzero expectation; this is witnessed at $n = 3$ by the compiling counterexample `exists_proper_vectorDiagrams_ne_integral_mul_ne_zero`. All downstream arguments require orthogonality only at the same index $i = j$ (or for scalar diagrams, `scalarDiagram_orthogonal`).

7. **Finite tree-family quantification in asymptotic independence (Theorem 1.1, Theorem 4.11, & Lemma B.17; `AsymptoticNormality.lean`, `Classification.lean`)**:
   In Section 4 (Theorem 4.11, `results-statement.tex:200-225`, part 6) and Appendix B (Lemma B.17, `app-classification.tex:85-130`), asymptotic independence (Definition 4.12, `results-statement.tex:228-234`) is stated literally for the full infinite family $\{Z_{\sigma, i} : \sigma \in \mathcal{S}, i \in [n]\} \cup \{n^{-1/2} Z_\tau : \tau \in \mathcal{T}_{\mathrm{scalar}}\}$ with a uniform error bound $\varepsilon(q, n) \to 0$ independent of the trees $\sigma$ and $\tau$. Including all $\sigma \in \mathcal{S}$ simultaneously fails already at order $q = 2$ for every Wigner matrix sequence $A(n)$, as witnessed by the compiling theorem `not_asymptoticallyIndependent_all_oneBranchTrees`: for the one-branch star $\sigma_d \in \mathcal{S}$ with $d$ leaves, $\mathbb{E}[Z_{\sigma_d, 0}] = \mathbb{E}[Z_{\sigma_d, 1}] = 0$ while $\mathbb{E}[Z_{\sigma_d, 0} Z_{\sigma_d, 1}] \ge 5$ whenever $d^4 \le n < (d + 1)^4$ and $d \ge 11$. Our formalization (`oneBranch_unlabeledTree_asymptoticallyIndependent` and `diagram_classification` part 6) quantifies over arbitrary finite tree subsets $S_0 \subseteq \mathcal{S}$ and $T_0 \subseteq \mathcal{T}_{\mathrm{scalar}}$ (while still allowing the vertex index $i \in [n]$ to vary across all $n$ coordinates), matching the constant-size diagram proof of Lemma B.17 and supporting every downstream theorem (`GeneralStateEvolution.lean`, `CavityIndependence.lean`).
