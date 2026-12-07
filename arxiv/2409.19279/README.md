# Distributed Optimization via Energy Conservation Laws in Dilated Coordinates

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kushal Chakrabarti and Mayank Baranwal, *Distributed Optimization via Energy Conservation Laws in Dilated Coordinates* (`arXiv:2409.19279`). All definitions, constructions, lemmas, theorems, and corollaries in Sections 2–5 of the preprint are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Distributed Optimization via Energy Conservation Laws in Dilated Coordinates*
- **Author(s)**: Kushal Chakrabarti, Mayank Baranwal
- **Copyright**: Copyright © 2026 Kushal Chakrabarti, Mayank Baranwal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19279 (`arXiv:2409.19279v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content (Sections 2–5)**:
  - Section 2: Definitions 1–3 (convexity, $L_g$-smoothness, Bregman divergence), Assumptions 1–3, and primal–dual optimality existence (`\eqref{eq:pd-optimality}`).
  - Section 3: Coupled second-order primal–dual accelerated flow (`\eqref{eq:HBDist}`) and agentwise distributed form, time-dilated coordinates (`\eqref{eq:dilated-coordinates}`) and dilated flow (`\eqref{eq:WS-ODE}`), Euler--Lagrange variational recovery (Lemma 1), completed scaled Hamiltonian conservation law (Lemma 2), $\mathcal{O}(t^{-2})$ aggregate objective and squared consensus rates (Theorem 1), and $\mathcal{O}(t^{-2})$ agent-wise objective and disagreement rates (Corollary 1).
  - Section 4: Single-loop finite-memory primal–dual discretization template (`\eqref{eq:general-discrete-class}`), shifted Huber objective (`\eqref{eq:shifted-Huber}`), and horizon-wise $\Omega(N^{-1})$ impossibility lower bound (Theorem 2).
  - Section 5: Finite-step polynomial Laplacian consensus (`\eqref{eq:finite-consensus-loop}`, `\eqref{eq:finite-consensus-projector}`), double-loop accelerated algorithm, exact consensus invariance, and $\mathcal{O}(k^{-2})$ objective convergence rate (Theorem 3).
- **Excluded empirical section**: Section 6 (`\label{sec:numerical-results}`, Figure 1) reports numerical experiments on logistic regression benchmarks and contains no mathematical theorems.
- **Axioms**: Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2409_19279/Defs.lean` | Section 2 | `AgentVec`, `constAgent`, `agentAvg`, `consensusProj`, `kronId`, `bregmanDiv`, `DistributedOptProblem`, `IsPrimalDualOptimal`, `exists_isPrimalDualOptimal`, `convexOn_iff_gradient_inner_le`, `exists_distributedOptProblem_witness` |
| `Papers/arxiv_2409_19279/ContinuousFlow.lean` | Section 3 | `IsPrimalDualFlow`, `primal_dual_eq_iff_agentwise`, `dilatedCoord`, `IsDilatedFlow`, `pdLagrangian`, `eulerLagrange_recovery` (Lemma 1), `conservedEnergy`, `conservedEnergy_eq_initial` (Lemma 2), `dualFirstIntegral`, `main_convergence_rates` (Theorem 1), `agentwise_and_disagreement_rates` (Corollary 1), `exists_isPrimalDualFlow_witness` |
| `Papers/arxiv_2409_19279/DiscretizationBarrier.lean` | Section 4 | `SingleLoopPrimalDualAlg`, `shiftedHuber`, `shiftedHuberProblem`, `discrete_impossibility` (Theorem 2), `exists_singleLoopPrimalDualAlg_witness` |
| `Papers/arxiv_2409_19279/DoubleLoop.lean` | Section 5 | `nonzeroLaplacianEigs`, `finiteConsensusLoop`, `finiteConsensusLoop_eq_consensusProj`, `nesterovTheta`, `doubleLoopX`, `doubleLoopY`, `doubleLoopX_eq_constAgent`, `double_loop_convergence_rate` (Theorem 3) |
| `Papers/arxiv_2409_19279.lean` | Root umbrella | Re-exports all four modules above |
