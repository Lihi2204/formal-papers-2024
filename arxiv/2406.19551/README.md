# Efficient Path Planning with Soft Homology Constraints (`arXiv:2406.19551v1`)

Lean 4 formalization under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`,
with no `sorry` or custom axioms) of Carlos A. Taveras, Santiago Segarra, and César A. Uribe,
*Efficient Path Planning with Soft Homology Constraints* (`arXiv:2406.19551v1`).

## Formalization Notes

All theorem and proposition statements in Carlos A. Taveras, Santiago Segarra, and César A.
Uribe, *Efficient Path Planning with Soft Homology Constraints* (`arXiv:2406.19551v1`), hold as
stated under the paper's standing finite simplicial complex and positive edge-weight hypotheses.
No theorem statements required modification.

### Minor Notational & Proof-Presentation Notes

1. **Proposition 2 (Section III, `section3.tex`, lines 46–52)**:
   - In the displayed equation `section3.tex:48`, the first occurrence of $W(\tau^*)$ has a
     typographical subscript $W(\tau_i^*)$ that is immediately simplified to $W(\tau^*)$.
   - The proof assumes without loss of generality that there are $m \ge 1$ distinct homology
     classes admitting strictly shorter paths than $\tau^*$ when forming the maximum in Eq. (7).
     When $m = 0$ (i.e., $\tau^*$ is already a globally shortest path), the ratio set is empty
     and any $\alpha > 0$ suffices; our formalization handles both $m = 0$ and $m \ge 1$
     uniformly on any finite simplicial complex with positive edge weights.
2. **Stage-$k$ harmonic projection notation (`section4.tex`, line 40, Eq. (11))**:
   - Eq. (11) writes $\Delta\gamma'(v) = \lVert \gamma(v_k^*) + \gamma(v_k^*, v) - \bar{\gamma} \rVert_2$,
     using $\gamma(v_k^*)$ as shorthand for the stage-$(k-1)$ node harmonic projection
     $\gamma_{k-1}(v_k^*)$ (introduced in `section4.tex:25`) and $\gamma(v_k^*, v)$ for the
     single-edge harmonic projection $H^\top \phi(v_k^*, v)$.
3. **Concatenation shorthand in rollout equations (`section4.tex`, lines 66, 69, 80)**:
   - In Eqs. (12) and (14), $\tau_k + \mathcal{H}^*(v, v_f, \bar{\tau}_k(v))$ denotes the
     edge-connected concatenation $\tau_k + (v) + \mathcal{H}^*(v, v_f, \bar{\tau}_k(v))$ across
     the edge $(\tau^{(k)}, v)$, and in the prose following Eq. (12),
     $\bar{\tau}_k(v) = (v) - \tau_k + \bar{\tau}$ begins with the reverse edge
     $(v, \tau^{(k)})$ so that all endpoints match.

## Source & Attribution

- **Title**: *Efficient Path Planning with Soft Homology Constraints*
- **Author(s)**: Carlos A. Taveras, Santiago Segarra, César A. Uribe
- **Copyright**: Copyright © 2024 Carlos A. Taveras, Santiago Segarra, César A. Uribe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.19551 (`arXiv:2406.19551v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, propositions, optimization formulations,
and algorithmic guarantees in `arXiv:2406.19551v1` under standard Lean axioms:

1. **Simplicial Complexes, Oriented Chains, Combinatorial Walks, and Homology**
   ([`SimplicialPaths.lean`](Papers/arxiv_2406_19551/SimplicialPaths.lean), Section I and Subsections II-A–II-B):
   - Oriented $k$-simplices (`OrientedSimplex`), permutation actions and orientation signs, real
     $k$-chain embeddings, positive edge weight systems (`IsPositiveEdgeWeight`), and unit-weight
     boundary operators (`inChainBoundary`, `outChainBoundary`).
   - Edge-weighted walks (`walkWeight`), concatenation, reversal, subtraction (`walkSub`),
     single-step extension (`walkStep`), the path-to-$1$-chain map $\Phi$ (`walkChain`) with
     endpoint boundary $\partial_1(\Phi(\tau)) = v_f - v_i$, walk homology (`AreHomologous`,
     `PathHomologyClass`), and combinatorial walk homotopy (`AreWalkHomotopic`) implying
     homology (`AreWalkHomotopic.areHomologous`).
2. **Discrete Hodge Theory and Harmonic Projections**
   ([`HarmonicProjection.lean`](Papers/arxiv_2406_19551/HarmonicProjection.lean), Subsection II-C):
   - The unit-weight combinatorial Hodge Laplacian $L_k = \partial_k^\top \partial_k +
     \partial_{k+1}\partial_{k+1}^\top$ (`unitHodgeLaplacian`), the three-way orthogonal Hodge
     decomposition (`existsUnique_unit_hodge_decomposition`), and the linear isomorphism
     `unitHarmonicHomologyEquiv` between $\ker L_k$ and simplicial homology $H_k(K; \mathbb{R})$.
   - Harmonic-spanning matrices $H$ (`IsHarmonicSpanning`), canonical orthonormal basis operator
     `canonicalHarmonicOp`, harmonic projection $\gamma(\tau) = H^\top \Phi(\tau)$ (`harmonicProj`),
     and **Proposition 1** (`areHomologous_iff_harmonicProj_eq`): two walks with identical
     endpoints are homologous if and only if they share the same harmonic projection.
   - Positive and separating witnesses on filled and hollow triangles on `Fin 3`.
3. **Soft Homology Constraints and Penalty Exactness**
   ([`SoftHomologyOptimization.lean`](Papers/arxiv_2406_19551/SoftHomologyOptimization.lean), Section III):
   - Harmonic projection difference $\Delta\gamma(\tau_1, \tau_2) = \lVert \gamma(\tau_1) - \gamma(\tau_2) \rVert_2$
     (`projDiff`) and the induced distance on `PathHomologyClass` (`classProjDiff`).
   - The hard-constrained shortest-path problem `(P1)` (`IsHardHomologyMinimizer`, with attainment
     `exists_isHardHomologyMinimizer`), the Lagrangian soft-constrained objective
     $C^\alpha(\tau, \bar{\tau}) = W(\tau) + \alpha \Delta\gamma(\tau, \bar{\tau})$
     (`softHomologyCost`), and problem `(P2)` (`IsSoftHomologyMinimizer`).
   - Explicit counterexample showing failure of prefix optimal substructure for dynamic
     programming (`not_optimalSubstructure_softHomologyCost`).
   - **Proposition 2** (`exists_threshold_softHomologyMinimizer_of_hardHomologyMinimizer` and
     converse `isHardHomologyMinimizer_of_isSoftHomologyMinimizer_of_large_alpha`): existence of
     a finite threshold $\alpha_0 > 0$ above which minimizers of `(P1)` are global minimizers
     of `(P2)` and strictly beat all non-homologous walks.
4. **The $\mathcal{H}^*$ Search Algorithm and Fortified Rollout ($\mathcal{RH}^*$, $\mathcal{PRH}^*$)**
   ([`HStarAlgorithm.lean`](Papers/arxiv_2406_19551/HStarAlgorithm.lean), Section IV and Section V bounds):
   - Stage-by-stage state transition of $\mathcal{H}^*$ (`hStarInit`, `hStarStep`, `hStarRun`,
     `hStar`), upper bound of at most $|\mathcal{V}|$ visited nodes independent of the number of
     holes (`hStar_visited_card_le`), and reachability completeness (`hStar_isSome_of_reachable`).
   - Residual reference paths $\bar{\tau}_k(v) = (v) - \tau_k + \bar{\tau}$ (`rolloutRefWalk`,
     with harmonic projection conservation `harmonicProj_rolloutRefWalk`), pruned neighborhoods
     (`prunedNeighbors`), fortified rollout $\mathcal{RH}^*$ (`fortifiedRollout`), and pruned
     fortified rollout $\mathcal{PRH}^*$ (`prunedFortifiedRollout`).
   - Non-degradation guarantees $C^\alpha(\mathcal{RH}^*, \bar{\tau}) \le C^\alpha(\mathcal{H}^*, \bar{\tau})$
     and $C^\alpha(\mathcal{PRH}^*, \bar{\tau}) \le C^\alpha(\mathcal{H}^*, \bar{\tau})$
     (`softHomologyCost_fortifiedRollout_le_hStar`,
     `softHomologyCost_prunedFortifiedRollout_le_hStar`), length comparison when homologous
     (`walkWeight_fortifiedRollout_le_hStar_of_areHomologous`), and Bertsekas sequential
     consistency (`IsSequentiallyConsistent`).

Numerical timing experiments and plots on synthetic $19 \times 19$ triangulated grids in
Section V are outside the scope of this formalization.
