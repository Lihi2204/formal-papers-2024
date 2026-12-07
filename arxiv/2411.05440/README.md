# Power Minimization and Resource Allocation in HetNets with Uncertain Channel-Gains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulation, chance-constrained model, and robust mixed-integer geometric programming guarantees of Gabriel O. Ferreira, Chiara Ravazzi, Fabrizio Dabbene, and Giuseppe C. Calafiore (`arXiv:2411.05440`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Gabriel O. Ferreira, Chiara Ravazzi, Fabrizio Dabbene, Giuseppe C. Calafiore, *"Power minimization and resource allocation in HetNets with uncertain channel-gains"*, `arXiv:2411.05440` (`MainArXiv.tex`).

None.

## Source & Attribution

- **Title**: *Power minimization and resource allocation in HetNets with uncertain channel-gains*
- **Author(s)**: Gabriel O. Ferreira, Chiara Ravazzi, Fabrizio Dabbene, Giuseppe C. Calafiore
- **Copyright**: Copyright © 2024 the author(s), retained under CC BY 4.0
- **Source**: https://arxiv.org/abs/2411.05440 (`arXiv:2411.05440v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All mathematical definitions, propositions, theorems, and remarks in Sections III–IV (together with the one-sided uncertainty box refinement of Section V-C) are formalized under standard Lean axioms; Section V numerical simulations on urban ray-tracing datasets are empirical experiments and are not formalized.

| Source Item | Lean Declaration | Module |
|:--- |:--- |:--- |
| SINR $S_{ij}(\mathcal{P})$ | `Papers.arxiv_2411_05440.sinr` | `Papers/arxiv_2411_05440/ProblemFormulation.lean` |
| Non-convex OFDMA problem | `Papers.arxiv_2411_05440.IsNonconvexOFDMAFeasible` | `Papers/arxiv_2411_05440/ProblemFormulation.lean` |
| Deterministic MIGP | `Papers.arxiv_2411_05440.IsDeterministicMIGPFeasible` | `Papers/arxiv_2411_05440/ProblemFormulation.lean` |
| MIGP upper-bound feasibility for OFDMA (Section III) | `Papers.arxiv_2411_05440.isNonconvexOFDMAFeasible_of_isDeterministicMIGPFeasible` | `Papers/arxiv_2411_05440/ProblemFormulation.lean` |
| Normalized Gaussian and log-normal channel gains | `Papers.arxiv_2411_05440.normalizedGain`, `channelGainOfNorm`, `hasLaw_channelGainOfNorm_logNormalMeasure` | `Papers/arxiv_2411_05440/ChannelModel.lean` |
| Chance-constrained MIGP | `Papers.arxiv_2411_05440.IsCCMIGPFeasible` | `Papers/arxiv_2411_05440/ChannelModel.lean` |
| Proposition 1 (Box uncertainty probability product) | `Papers.arxiv_2411_05440.measureReal_Icc_eq_gaussianBoxProb`, `measureReal_box_eq_prod_gaussianBoxProb` | `Papers/arxiv_2411_05440/RobustMIGP.lean` |
| Theorem 1 (Robust-MIGP feasibility for CC-MIGP) | `Papers.arxiv_2411_05440.isCCMIGPFeasible_of_isRobustMIGPFeasible`, `isCCMIGPFeasible_of_isRobustMIGPOptimal` | `Papers/arxiv_2411_05440/RobustMIGP.lean` |
| Deterministic reduction ($\tilde{\sigma}_{ij} = 0$, Section IV) | `Papers.arxiv_2411_05440.robustConstraintVal_zero_sigma_eq` | `Papers/arxiv_2411_05440/RobustMIGP.lean` |
| One-sided uncertainty box feasibility (Section V-C) | `Papers.arxiv_2411_05440.isCCMIGPFeasible_of_isRobustMIGPFeasible_oneSided` | `Papers/arxiv_2411_05440/RobustMIGP.lean` |
| Remark 1 (Convexity of fixed-association Robust-MIGP) | `Papers.arxiv_2411_05440.convex_robustMIGPFixedAssocSet`, `convexOn_migpPowerObj_prod` | `Papers/arxiv_2411_05440/ConvexityAndWitness.lean` |
| Non-degenerate 2-BS, 2-user HetNet joint satisfiability | `Papers.arxiv_2411_05440.witness_isRobustMIGPFeasible`, `witness_isCCMIGPFeasible`, `witness_isNonconvexOFDMAFeasible` | `Papers/arxiv_2411_05440/ConvexityAndWitness.lean` |
