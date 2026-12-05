# An ADMM-Based Approach to Quadratically-Regularized Distributed Optimal Transport on Graphs

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *An ADMM-Based Approach to Quadratically-Regularized Distributed Optimal Transport on Graphs*
- **Author(s)**: Yacine Mokhtari, Emmanuel Moulay, Patrick Coirault, Jérôme Le Ny
- **Copyright**: Copyright © 2024–2025 Yacine Mokhtari, Emmanuel Moulay, Patrick Coirault, Jérôme Le Ny (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.05509 (`arXiv:2410.05509`, `IEEE.tex`, 2025-07-06); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, problem reformulations, duality properties, distributed ADMM updates, and convergence theorems in Sections II and III of Mokhtari, Moulay, Coirault, and Le Ny (`arXiv:2410.05509`, `IEEE.tex`, 2025-07-06) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all declarations inside `namespace Papers.arxiv_2410_05509`.

- **Formalized**:
  - **Section II-A**: Directed graph optimal transport / minimum-cost flow formulation (`\eqref{min-cost-flow}`), `Assumption 1`, `Remark II.1` (existence of primal minimizers), decentralized consensus reformulation (`\eqref{decentralized}`), quadratically regularized decentralized OT (`\eqref{R.D.OT}`), `Remark II.2`, and `Remark II.3` Eq. (5) ($\mathcal{W}_1^\gamma(\boldsymbol{\rho}^0, \boldsymbol{\rho}^\infty) \to \mathcal{W}_1(\boldsymbol{\rho}^0, \boldsymbol{\rho}^\infty)$ as $\gamma \to 0^+$).
  - **Section II-B**: General two-block ADMM (`\eqref{ADMM}`, `\eqref{dynamic1}`–`\eqref{dynamic3}`), `Theorem 1` (: primal residual convergence, dual residual convergence, objective convergence, and dual multiplier convergence), limit-point optimality, and strong-convexity primal convergence.
  - **Section III-A & III-B**: Distributed ADMM iteration scheme (`\eqref{iterate1}`–`\eqref{iterate3}`), centralized stopping criterion (`\eqref{error}`), iterate existence, edge-consensus two-block reformulation (`\eqref{D.OT}`–`\eqref{ss}`), polyhedral saddle-point existence without Slater's condition, symmetrized digraph Laplacian kernel characterization, main convergence theorem (`Theorem 2` / , items (i)–(iii)), uncapacitated convergence (`Remark III.2`), and general convex consensus extension (`Remark III.3`, `\eqref{consensus}`).
  - **Non-vacuity witness**: Concrete verification of all hypotheses and convergence conclusions on a strongly connected directed $2$-cycle (`exists_fin2_stronglyConnected_distributedOTADMM_witness`).
- **Omitted**:
  - **Section IV**: Empirical MATLAB/simulation plots comparing iteration counts across graph topologies and comparing distributed ADMM, centralized ADMM, Sinkhorn, and nonlinear Gauss–Seidel are experimental simulations and are not formalized.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`TwoBlockADMM.lean`](Papers/arxiv_2410_05509/TwoBlockADMM.lean) | Section II-B (`\eqref{ADMM}`–`\eqref{dynamic3}`, `Theorem \ref{TheoremADMM}`), Section III-B Step 1 (`\eqref{g_i}`) | `IsTwoBlockSaddlePoint`, `IsTwoBlockADMMSeq`, `twoBlockADMM_convergence`, `twoBlockADMM_matrix_convergence`, `isTwoBlockOptimal_of_tendsto_subseq`, `tendsto_twoBlockADMM_x₁_of_strongConvex`, `setIndicatorEReal`, `exists_isTwoBlockSaddlePoint_of_polyhedral` |
| [`DistributedOT.lean`](Papers/arxiv_2410_05509/DistributedOT.lean) | Section II-A (`\eqref{min-cost-flow}`, `\eqref{decentralized}`, `\eqref{R.D.OT}`, `Remarks II.1–II.3`), Section III-B Step 3 | `negDiv`, `wasserstein1`, `exists_isMinCostFlowOptimal`, `mem_decentralizedOTFeasible_iff_of_isStronglyConnected`, `sInf_decentralized_eq_wasserstein1`, `regWasserstein1`, `exists_isRegDecentralizedOTOptimal`, `subsingleton_isRegDecentralizedOTOptimal`, `tendsto_regWasserstein1_nhdsGT_zero`, `lapMatrix_toSimpleGraphInclusive_mulVec_eq_zero_iff` |
| [`DistributedADMM.lean`](Papers/arxiv_2410_05509/DistributedADMM.lean) | Section III-A (`\eqref{iterate1}`–`\eqref{iterate3}`, `\eqref{error}`), Section III-B Steps 1–2 (`\eqref{D.OT}`–`\eqref{ss}`), `Remark III.2` | `localPrimalSubprobObj`, `IsDistributedOTADMMSeq`, `IsDistributedOTADMMSeqUncap`, `exists_isDistributedOTADMMSeq`, `exists_isDistributedOTADMMSeqUncap`, `admmStoppingError`, `otCouplingB₁`, `otCouplingB₂`, `toTwoBlockADMMSeq_of_isDistributedOTADMMSeq`, `exists_ot_saddlePoint`, `exists_ot_saddlePoint_uncap` |
| [`Convergence.lean`](Papers/arxiv_2410_05509/Convergence.lean) | Section III-B Step 3 (`Theorem \ref{Theorem}` (i)–(iii)), `Remarks III.2–III.3`, Section IV witness | `distributedOTADMM_tendsto_obj`, `exists_subseq_tendsto_distributedOTADMM`, `distributedOTADMM_subseq_consensus_optimal`, `distributedOTADMM_tendsto_primal_of_pos`, `distributedOTADMM_tendsto_consensus_of_pos`, `main_distributedOTADMM_convergence`, `distributedOTADMM_tendsto_primal_uncap_of_pos`, `tendsto_admmStoppingError_of_pos`, `distributedConsensusADMM_convergence`, `exists_fin2_stronglyConnected_distributedOTADMM_witness` |
