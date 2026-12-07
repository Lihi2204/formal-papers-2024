# Quantum walk on simplicial complexes for simplicial community detection

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Euijun Song, *"Quantum walk on simplicial complexes for simplicial
community detection"*, *Quantum Information Processing* **23**, 199 (2024), `arXiv:2401.00699v3`
(`Manuscript_QW.tex`), verified strictly **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external
axiomatic pillars.

## Source & Attribution

- **Title**: *Quantum walk on simplicial complexes for simplicial community detection*
- **Author(s)**: Euijun Song
- **Copyright**: Copyright © 2024 Euijun Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.00699 (`arXiv:2401.00699v3`); DOI: https://doi.org/10.1007/s11128-024-04415-9; Quantum Information Processing 23, 199 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All mathematical definitions, constructions, identities, asymptotics,
  and proofs from Sections 2–4 and Appendices A–B of `Manuscript_QW.tex` (`arXiv:2401.00699v3`)
  are formalized in `namespace Papers.arxiv_2401_00699`, built on canonical shared carriers
  (`AbstractSimplicialComplex`, `AbstractSimplicialComplex.RealizationCell`,
  `TauCeti.OrderedSimplicialChain`, `AbstractSimplicialComplex.hodgeLaplacian`,
  `SimpleGraph.ConnectedComponent`, `Finpartition`, `Matrix.unitaryGroup`, and `EuclideanSpace`).
- **Empirical evaluation note**: Section 5 (`Application to real networks`, `Figure 1`, `Table 1`)
  reports numerical community-detection experiments on Zachary's 34-node, 78-edge karate club graph
  and is not re-executed as a benchmark dataset in Lean; the mathematical observation in Section 5
  that modularity vanishes when all communities except one consist of isolated simplices is proved
  in general form as `Papers.arxiv_2401_00699.simplicialModularity_eq_zero_of_all_but_one_isolated`,
  supplemented by concrete finite simplicial complex witnesses in `Witnesses.lean`.

## Module Map

1. **`Papers/arxiv_2401_00699.lean`**: Top-level module re-exporting all six submodules.
2. **`Papers/arxiv_2401_00699/SimplicialComplex.lean`** (Section 2.1 & 3.3):
   - Higher-order upper and lower adjacency (`UpperAdj`, `LowerAdj`, `upperAdjGraph`,
     `lowerAdjGraph`), `upperAdj_imp_lowerAdj` for $n > 0$, lower degrees and neighborhoods
     (`lowerDegree`, `lowerDegree_succ`, `lowerNeighborhood`, `totalLowerDegree`), higher-order
     adjacency matrices (`upperAdjMatrix`, `lowerAdjMatrix`), and signed boundary incidence matrices
     (`boundaryMatrix`, `boundaryMatrix_mul_boundaryMatrix` proving $B_n B_{n+1} = 0$).
3. **`Papers/arxiv_2401_00699/HodgeLaplacian.lean`** (Section 2.2):
   - Hodge Laplacian matrices (`hodgeUpMatrix`, `hodgeDownMatrix`, `hodgeMatrix`), orthogonality
     identities `hodgeUpMatrix_mul_hodgeDownMatrix` and `hodgeDownMatrix_mul_hodgeUpMatrix`, image/kernel
     inclusions, entrywise formulas (`hodgeUpMatrix_apply_eq`, `hodgeDownMatrix_apply_eq`),
     off-diagonal support characterization (`hodgeMatrix_offDiag_ne_zero_iff`), and bridges to
     `AbstractSimplicialComplex.hodgeLaplacian`, `hodge_decomposition`, and `harmonic_iso_homology`.
4. **`Papers/arxiv_2401_00699/Community.lean`** (Sections 3.1–3.3 & Section 5):
   - Higher-order walks and connectivity (`UpperWalk`, `UpperConnected`, `LowerWalk`,
     `LowerConnected`, `upperConnected_iff_exists_seq`, `lowerConnected_iff_exists_seq`),
     `UpCommunity`, `DownCommunity`, `NonIsolatedUpCommunity`, the canonical duality equivalence
     `upDownCommunityEquiv` ($\zeta : \Pi_{n+1}^d \simeq \hat{\Pi}_n^u$) with face-support
     characterization (`upDownCommunityEquiv_supp`), nonzero-eigenvalue eigenvector correspondence
     between $L_n^{up}$ and $L_{n+1}^{down}$ (`hodgeUpMatrix_eigenvector_to_hodgeDownMatrix`,
     `hodgeDownMatrix_eigenvector_to_hodgeUpMatrix`), and simplicial modularity (`downCommunityFinpartition`,
     `communityIndicatorMatrix`, `modularityMatrix`, `simplicialModularity`, `simplicialModularity_eq_sum`,
     `simplicialModularity_indiscrete`, `simplicialModularity_eq_zero_of_all_but_one_isolated`,
     `simplicialModularity_le_one`).
5. **`Papers/arxiv_2401_00699/FourierQuantumWalk.lean`** (Section 4.1):
   - Translation-state Hilbert space (`TransState`, `LowerNeighbor`, `WalkHilbertSpace`, `transKet`,
     `ket`, `finrank_walkHilbertSpace`, `sum_norm_sq_state_eq_one`), unitary Fourier coin blocks
     (`fourierCoinBlock`, `coinMatrixOf`, `coinMatrix`, `coinMatrixOf_ket_entanglement`), shift
     operator with $2 \times 2$ swap-block decomposition (`shiftMatrix`, `shiftMatrix_mem_unitaryGroup`,
     `shiftMatrix_reindex_eq_swapBlocks`), and unitary evolution $U = SC$ (`walkMatrixOf`,
     `walkMatrix`, `walkOpOf`, `walkOp`, `walkOp_prob_sum_eq_one`).
6. **`Papers/arxiv_2401_00699/TransitionAsymptotics.lean`** (Sections 4.2–4.3 & Appendices A–B):
   - Normalized transition probabilities and averages (`transitionProbOf`, `finiteTimeAvgTransitionProbOf`,
     `longTimeAvgTransitionProbOf`), Appendix A eigenphase Cesàro limit (`tendsto_cesaroExpAvg`),
     unitary spectral decomposition (`exists_unitary_eigenphase_decomp`), general and non-degenerate
     long-time spectral limits (`tendsto_finiteTimeAvgTransitionProbOf`,
     `tendsto_finiteTimeAvg_nondegenerate`), Cauchy–Schwarz lower bound (`uniformSimplexState`,
     `longTimeAvg_ge_uniformSimplexState`), Appendix B $O(1/T)$ convergence bound
     (`finiteTimeAvg_sub_longTimeAvg_bound`, `finiteTimeAvg_sub_longTimeAvg_isBigO`), and community
     detection threshold properties (`inQuantumWalkCommunity`,
     `not_inQuantumWalkCommunity_of_not_lowerConnected`).
7. **`Papers/arxiv_2401_00699/Witnesses.lean`**:
   - Concrete finite simplicial complex checks on $P_3$ (non-degenerate walk spectrum), $S^1_3$ vs.
     $\Delta^2$ (off-diagonal Hodge entries and up/down community duality), and $P_3 \sqcup P_3$
     (positive modularity $Q_1 = 1/2$ and cross-community separation), plus joint non-vacuity
     witnesses `joint_nonvacuity_nondegenerate_walk` and `joint_nonvacuity_community_detection`.
