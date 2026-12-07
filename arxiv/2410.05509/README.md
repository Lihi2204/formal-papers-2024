# An ADMM-Based Approach to Quadratically-Regularized Distributed Optimal Transport on Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Loopless digraph assumption (`[Std.Irrefl D.Adj]`)**: The distributed ADMM updates in
  `IEEE.tex` implicitly assume a simple directed graph without self-loops so that each vertex
  is disjoint from its undirected neighborhood $N^+(i) \cup N^-(i)$ and the symmetrized Laplacian
  step preserves off-diagonal edge symmetry. Accordingly, `sum_undirNeighbors_eq`,
  `toTwoBlockADMMSeq_of_isDistributedOTADMMSeq`, `toTwoBlockADMMSeq_of_isDistributedOTADMMSeqUncap`,
  `toTwoBlockADMMSeq_of_isDistributedConsensusADMMSeq` in `DistributedADMM.lean`, and the
  convergence theorems in `Convergence.lean` (`distributedOTADMM_tendsto_obj`,
  `distributedOTADMM_subseq_consensus_optimal`, `distributedOTADMM_tendsto_primal_of_pos`,
  `distributedOTADMM_tendsto_consensus_of_pos`, `main_distributedOTADMM_convergence`,
  `distributedOTADMM_tendsto_primal_uncap_of_pos`, `tendsto_admmStoppingError_of_pos`,
  `distributedConsensusADMM_convergence`) carry an explicit `[Std.Irrefl D.Adj]` hypothesis.
- **Existential optimal dual multiplier (`Theorem 2.4`)**: Dual convergence
  $\boldsymbol{\lambda}^k \to \boldsymbol{\lambda}^\ast$ in `twoBlockADMM_convergence` and
  `twoBlockADMM_matrix_convergence` is stated existentially (`∃ lamOpt, IsTwoBlockSaddlePoint ...
  lamOpt ∧ Tendsto lam atTop (𝓝 lamOpt)`), as any saddle-point dual multiplier may be attained
  in the limit when dual optima are non-unique.
- **Regularization scaling**: Following Section II-A (`IEEE.tex` line 367), `regDecentralizedObj`
  uses the unrescaled parameter $\gamma$, while `regDecentralizedObjScaled` records the initial
  $\gamma / |V|$ formulation (`regDecentralizedObjScaled_eq_regDecentralizedObj`).
- **Set-valued `arg min` updates**: Because the local primal subproblem need not have a unique
  minimizer when $\gamma = 0$, the ADMM dynamics are formalized via membership predicates
  (`IsTwoBlockADMMSeq`, `IsDistributedOTADMMSeq`, `IsDistributedOTADMMSeqUncap`,
  `IsDistributedConsensusADMMSeq`) paired with explicit iterate-existence theorems
  (`exists_isDistributedOTADMMSeq`, `exists_isDistributedOTADMMSeqUncap`,
  `exists_isDistributedConsensusADMMSeq`).
- **General convex consensus extension (`Remark 3.5`, Eq. `(1)`)**:
  `distributedConsensusADMM_convergence` formalizes `Remark 3.5` on the decentralized OT
  feasible domain via the distributed local updates `IsDistributedConsensusADMMSeq` and
  polyhedral saddle-point construction (`exists_consensus_saddlePoint`) from `Assumption 1`,
  establishing all three clauses (i)–(iii) of `Theorem 3.3` for arbitrary convex local costs
  $f_i$.
- **Scoped `Fintype` instance**: `instFintypeUndirArc` on `UndirArc D` is declared as a
  `scoped instance` inside `namespace Papers.arxiv_2410_05509` to keep global `Fintype`
  typeclass resolution clean.

## Source & Attribution

- **Title**: *An ADMM-Based Approach to Quadratically-Regularized Distributed Optimal Transport on Graphs*
- **Author(s)**: Yacine Mokhtari, Emmanuel Moulay, Patrick Coirault, Jérôme Le Ny
- **Copyright**: Copyright © 2024–2025 Yacine Mokhtari, Emmanuel Moulay, Patrick Coirault, Jérôme Le Ny (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.05509 (`arXiv:2410.05509v2`, `IEEE.tex`, 2025-07-06); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, problem reformulations, duality properties, distributed ADMM updates, and convergence theorems in Sections II and III of Mokhtari, Moulay, Coirault, and Le Ny (`arXiv:2410.05509`, `IEEE.tex`, 2025-07-06) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all declarations inside `namespace Papers.arxiv_2410_05509`.

- **Formalized**:
  - **Section II-A**: Directed graph optimal transport / minimum-cost flow formulation (Eq. `(2)`), `Assumption 1`, `Remark 2.1` (existence of primal minimizers), decentralized consensus reformulation, quadratically regularized decentralized OT (Eq. `(3)`), `Remark 2.2`, and `Remark 2.3` ($\mathcal{W}_1^\gamma(\boldsymbol{\rho}^0, \boldsymbol{\rho}^\infty) \to \mathcal{W}_1(\boldsymbol{\rho}^0, \boldsymbol{\rho}^\infty)$ as $\gamma \to 0^+$, Eq. `(4)`).
  - **Section II-B**: General two-block ADMM (Eq. `(5)` and Eqs. `(6a)`–`(6c)`), `Theorem 2.4` (primal residual convergence, dual residual convergence, objective convergence, and dual multiplier convergence), limit-point optimality, and strong-convexity primal convergence.
  - **Section III-A & III-B**: Distributed ADMM iteration scheme (Eqs. `(7a)`–`(7c)`), centralized stopping criterion (Eq. `(8)`), iterate existence, edge-consensus two-block reformulation (Eqs. `(9)`–`(19)`), polyhedral saddle-point existence without Slater's condition, symmetrized digraph Laplacian kernel characterization, `Remarks 3.1–3.2`, main convergence theorem (`Theorem 3.3`, items (i)–(iii)), uncapacitated convergence (`Remark 3.4`), and general convex consensus extension (`Remark 3.5`, Eq. `(1)`).
  - **Non-vacuity witness**: Concrete verification of all hypotheses and convergence conclusions on a strongly connected directed $2$-cycle (`exists_fin2_stronglyConnected_distributedOTADMM_witness`).
- **Omitted**:
  - **Section IV**: Empirical MATLAB/simulation plots comparing iteration counts across graph topologies and comparing distributed ADMM, centralized ADMM, Sinkhorn, and nonlinear Gauss–Seidel are experimental simulations and are not formalized.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`TwoBlockADMM.lean`](Papers/arxiv_2410_05509/TwoBlockADMM.lean) | Section II-B (Eqs. `(5)`, `(6a)`–`(6c)`, `Theorem 2.4`), Section III-B Step 1 | `IsTwoBlockSaddlePoint`, `IsTwoBlockADMMSeq`, `twoBlockADMM_convergence`, `twoBlockADMM_matrix_convergence`, `isTwoBlockOptimal_of_tendsto_subseq`, `tendsto_twoBlockADMM_x₁_of_strongConvex`, `setIndicatorEReal`, `isProper_coe_add_setIndicatorEReal`, `exists_isTwoBlockSaddlePoint_of_polyhedral` |
| [`DistributedOT.lean`](Papers/arxiv_2410_05509/DistributedOT.lean) | Section II-A (Eqs. `(2)`–`(4)`, `Remarks 2.1–2.3`), Section III-B Step 3 (`Remarks 3.4–3.5`) | `negDiv`, `wasserstein1`, `exists_isMinCostFlowOptimal`, `mem_decentralizedOTFeasible_iff_of_isStronglyConnected`, `sInf_decentralized_eq_wasserstein1`, `regWasserstein1`, `exists_isRegDecentralizedOTOptimal`, `subsingleton_isRegDecentralizedOTOptimal`, `tendsto_regWasserstein1_nhdsGT_zero`, `regConsensusObj`, `regConsensusVal`, `IsRegConsensusOptimal`, `lapMatrix_toSimpleGraphInclusive_mulVec_eq_zero_iff` |
| [`DistributedADMM.lean`](Papers/arxiv_2410_05509/DistributedADMM.lean) | Section III-A (Eqs. `(7a)`–`(8)`), Section III-B Steps 1–2 (Eqs. `(9)`–`(19)`), `Remarks 3.4–3.5` | `localPrimalSubprobObj`, `localConsensusSubprobObj`, `IsDistributedOTADMMSeq`, `IsDistributedOTADMMSeqUncap`, `IsDistributedConsensusADMMSeq`, `exists_isDistributedOTADMMSeq`, `exists_isDistributedOTADMMSeqUncap`, `exists_isDistributedConsensusADMMSeq`, `admmStoppingError`, `otCouplingB₁`, `otCouplingB₂`, `toTwoBlockADMMSeq_of_isDistributedOTADMMSeq`, `toTwoBlockADMMSeq_of_isDistributedConsensusADMMSeq`, `exists_ot_saddlePoint`, `exists_ot_saddlePoint_uncap`, `exists_consensus_saddlePoint` |
| [`Convergence.lean`](Papers/arxiv_2410_05509/Convergence.lean) | Section III-B Step 3 (`Theorem 3.3` (i)–(iii), `Remarks 3.4–3.5`), Section IV witness | `distributedOTADMM_tendsto_obj`, `exists_subseq_tendsto_distributedOTADMM`, `distributedOTADMM_subseq_consensus_optimal`, `distributedOTADMM_tendsto_primal_of_pos`, `distributedOTADMM_tendsto_consensus_of_pos`, `main_distributedOTADMM_convergence`, `distributedOTADMM_tendsto_primal_uncap_of_pos`, `tendsto_admmStoppingError_of_pos`, `distributedConsensusADMM_convergence`, `exists_fin2_stronglyConnected_distributedOTADMM_witness` |
