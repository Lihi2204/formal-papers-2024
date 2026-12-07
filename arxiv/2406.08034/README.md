# Strong and Weak Random Walks on Signed Networks (`arXiv:2406.08034v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, balance characterizations, spectral properties,
matrix identities, stationary distributions, similarity kernels, expected walk-length bounds, and
concrete signed-network witnesses from *"Strong and Weak Random Walks on Signed Networks"*
(`arXiv:2406.08034v1`), proved under standard Lean axioms.

## Formalization Notes

1. **Upper-right block of $T_w^n$ in Section V.A (`main-new.tex`, lines 265–270, Equation (20))**:
   - **Source statement (`arXiv:2406.08034v1`)**: For the block upper-triangular weak-walk matrix
     $$T_w = \begin{pmatrix} T_+ & T_- \\ 0 & T_+ \end{pmatrix}$$
     (Equation (19), `\label{weakwalkmat}`), Equation (20) writes
     $T_w^n = \begin{pmatrix} T_+^n & U_n \\ 0 & T_+^n \end{pmatrix}$ with
     $$U_n = \sum_{i = 0}^{n-1} \binom{n-1}{i} T_+^i T_- T_+^{n-1-i}.$$
   - **Note**: Repeated block multiplication gives
     $$T_w^n = \begin{pmatrix} T_+^n & \sum_{i = 0}^{n-1} T_+^i T_- T_+^{n-1-i} \\ 0 & T_+^n \end{pmatrix}$$
     without the binomial coefficient $\binom{n-1}{i}$ (each term corresponds to the unique step
     $i \in \{0, \dots, n-1\}$ at which the walker traverses its single negative edge, followed by
     $n - 1 - i$ positive-edge steps). For $n \ge 3$ and $T_- \ne 0$, the extra factor
     $\binom{n-1}{i} > 1$ for $1 \le i \le n-2$ overcounts multi-step walks.
   - **Lean counterexample and amended statement**: In `Papers/arxiv_2406_08034/WeakWalk.lean`,
     `Papers.arxiv_2406_08034.errata_weakUpperBlock_counterexample` constructs a connected
     $3$-node signed network (`Fin 3`) with symmetric nonnegative adjacency matrices $A_+, A_-$,
     disjoint edge supports, and uniform node degree $k_i = 2$, and proves at $n = 3$ that
     $$(T_w^3)_{\mathrm{inl}\,0, \mathrm{inr}\,0} = \frac{1}{4} \ne \frac{1}{2} = \bigl(\mathrm{paperErrataUpperBlock}(T_+, T_-, 3)\bigr)_{0,0}.$$
     The exact $n$-th power identity without binomial coefficients is proved for all $n \in \mathbb{N}$
     in `Papers.arxiv_2406_08034.weakLeakyTrans_pow`.

2. **Iterative leakage-reset update in Methods (`main-new.tex`, line 478, Equation (27), `\label{iterative}`)**:
   - **Source statement (`arXiv:2406.08034v1`)**: In the iterative weak-walk algorithm computing
     $\mathbf{u}_k$ from $\mathbf{u}_{k-1}$ using the leaky transition matrix $T_w$, Equation (27)
     (`\label{iterative}`) prints
     $$\mathbf{u}_k = \bigl(1 - (p_w \mathbf{u}_i T_w) \cdot \mathbf{1}\bigr)\mathbf{e}_x + p_w \mathbf{u}_k T_w,$$
     with subscripts $i$ and $k$ on the right-hand side instead of $k-1$.
   - **Note**: As stated in the surrounding text ("compute $\mathbf{u}_k$ from $\mathbf{u}_{k-1}$")
     and required for equivalence with the $T_x$ dynamics in Equation (23) (`\label{equ:state-weak}`),
     both right-hand occurrences refer to the previous iterate $\mathbf{u}_{k-1}$:
     $$\mathbf{u}_k = \bigl(1 - (p_w \mathbf{u}_{k-1} T_w) \cdot \mathbf{1}\bigr)\mathbf{e}_x + p_w \mathbf{u}_{k-1} T_w.$$
   - **Lean formalization**: In `Papers/arxiv_2406_08034/WeakWalk.lean`,
     `Papers.arxiv_2406_08034.weakIterReset` and `Papers.arxiv_2406_08034.weakIterState` formalize
     the corrected recurrence, `Papers.arxiv_2406_08034.weakIterReset_eq_weakRestartTrans_step`
     proves its exact step-by-step equivalence with the $T_x$-based restart dynamics
     (Equation (23)), and `Papers.arxiv_2406_08034.weakIterState_tendsto_weakRwrStationary` proves
     geometric convergence to `weakRwrStationary` for $0 \le p_w < 1$.

## Source & Attribution

- **Title**: *Strong and Weak Random Walks on Signed Networks*
- **Author(s)**: Shazia'Ayn Babul, Yu Tian, Renaud Lambiotte
- **Copyright**: Copyright © 2024 Shazia'Ayn Babul, Yu Tian, Renaud Lambiotte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.08034 (`arXiv:2406.08034v1`); arXiv physics.soc-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, balance characterizations, spectral
decompositions, RWR stationary equations, iterative equivalences, walk-length bounds, asymmetric
separation properties, and Figure 1 structural witnesses in Sections I–V, VI.A, VII.D, and Methods
(Section IX.B, `\label{sec:algorithm}`) of `arXiv:2406.08034v1` on finite signed networks with
arbitrary nonnegative edge weights and positive node degrees. Empirical data evaluations (Highland
Tribes, Sampson's Monastery) and Monte Carlo simulations on Signed Stochastic Block Models
(Sections V.B plots, VI.B–VII benchmarks, and Section IX.A simulation parameters) are
experimental/computational sections without additional mathematical theorems. Two minor source
discrepancies—an extraneous binomial factor in Equation (20) (Section V.A) and subscript typos in
Equation (27) (Methods, `\label{iterative}`)—are documented with a formal counterexample and
amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section I–II (Notations, unsigned walks, RWR kernel, Eqs. 1–5) | `Papers/arxiv_2406_08034/Basic.lean` | `simpleSignedPosAdj`, `simpleSignedNegAdj`, `IsStronglyBalanced`, `IsWeaklyBalanced`, `signedAdj`, `unsignedAdj`, `nodeDeg`, `degMat`, `unsignedTrans`, `isStochasticMatrix_unsignedTrans`, `neumannSeries`, `inv_one_sub_smul_eq_neumannSeries`, `unsignedRwrKernel_isSymm`, `sum_unsignedRwrKernel_row`, `unsignedStationaryDist_vecMul_unsignedTrans`, `detailedBalance_unsignedTrans` |
| Section I, II, III.A, IV (Harary strong balance, Davis weak balance, walk parity, signed Laplacian) | `Papers/arxiv_2406_08034/SignedBalance.lean` | `simpleSignedGraph`, `isStronglyBalanced_iff_forall_isCycle_even_neg`, `isWeaklyBalanced_iff_forall_isCycle_ne_one_neg`, `even_countP_neg_walk_iff_of_coloring`, `odd_countP_neg_walk_iff_of_coloring`, `sum_nodeDeg_simpleSigned_eq_two_mul_card_edges`, `signedLaplacian_signedAdj_eq_degMat_mul`, `isStructurallyBalanced_signedAdj_iff_stronglyBalanced` |
| Section II (Spectral properties of $T_u$, multiplicity of $\lambda_1 = 1$, stationary uniqueness, $p \to 1^-$ and $p \to 0^+$ limits) | `Papers/arxiv_2406_08034/UnsignedSpectral.lean` | `symmNormalizedAdj`, `charpoly_unsignedTrans_eq_symmNormalizedAdj`, `unsignedTrans_complex_eigenvalue_real_mem_Icc`, `unsignedTrans_leftEigenvector_of_rightEigenvector`, `rootMultiplicity_one_charpoly_unsignedTrans_simpleSigned`, `simpleSigned_stationaryVec_eq`, `unsignedRwrStationary_tendsto_stationaryDist`, `unsignedRwrKernel_simpleSigned_tendsto_outerProduct`, `unsignedRwrKernel_hasDerivAt_zero` |
| Section III–IV (Strong walks, block diagonalization, walk lengths, strong RWR similarity, Eqs. 6–18) | `Papers/arxiv_2406_08034/StrongWalk.lean` | `strongWalkStep`, `strongWalkStep_add`, `strongWalkStep_sub`, `strongTrans`, `strongTrans_eq_inv_degMat_mul_strongAdj`, `isStochasticMatrix_strongTrans`, `det_finTwo_strongChange`, `strongChangeInv_mul_strongTrans_mul_strongChangeMat`, `charpoly_strongTrans_eq`, `strongTrans_pow`, `hasSum_strongWalkLength`, `tsum_strongWalkLength`, `strongRwrIter_tendsto_strongRwrStationary`, `strongSignedSimilarity_eq_signedResolvent`, `degMat_mul_strongPos_add_strongNeg_eq_unsignedRwrKernel`, `strongBalanced_signedSimilarity_sign_of_simpleGraph` |
| Section V.A, VI.A & Methods (Weak walks, restart matrix $T_x$, iterative leakage-reset equivalence, parameter-free $p_w = 1$ regime, Eqs. 19–28) | `Papers/arxiv_2406_08034/WeakWalk.lean` | `weakLeakyTrans`, `isRowSubstochastic_weakLeakyTrans`, `weakUpperBlock`, `weakLeakyTrans_pow`, `errata_weakUpperBlock_counterexample`, `weakRestartTrans`, `isStochasticMatrix_weakRestartTrans`, `weakRwrStationary_fixedPoint`, `weakIterReset_eq_weakRestartTrans_step`, `weakIterState_tendsto_weakRwrStationary`, `weakIterSignedSimilarity_tendsto`, `perronRoot_weakLeakyTrans_lt_one_of_reaches_neg`, `weakLeakyTrans_pow_tendsto_zero`, `weakFundMatOne`, `weakStationaryOne_vecMul_weakRestartTrans` |
| Section V.A, V.B & VII.D (Fundamental matrix $Q$, expected walk-length bounds, weak-balance sign consistency, asymmetric separation, Figure 1 witness) | `Papers/arxiv_2406_08034/WeakWalkLength.lean` | `weakFundMat`, `weakFundMat_eq_neumann`, `weakFundMat_eq_fromBlocks`, `weakExpectedWalkLengthFrom_le_strong`, `weakExpectedWalkLength_le_strong`, `weakExpectedWalkLengthFrom_eq_strong_of_neg_zero`, `weakExpectedWalkLengthFrom_lt_strong_of_two_neg`, `weakBalanced_weakSignedSimilarity_sign_of_simpleGraph`, `weakBalanced_weakStationaryOne_sign`, `weakSignedSimilarity_eq_zero_of_no_direct_neg`, `asym3_separation`, `fig1_isWeaklyBalanced`, `fig1_not_isStronglyBalanced`, `fig1_strong_conflicting_walks`, `fig1_weak_disambiguates` |
