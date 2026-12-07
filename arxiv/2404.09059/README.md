# Formalization of `arXiv:2404.09059v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Constant term in the SARS-CoV-2 naive prevalence formula (`main.tex`, Section 5.1, Equation (57), line 682)**
   - **Compiled statement in `arXiv:2404.09059v1`**: For $t \in \{0, 1, \dots, 10\}$, Equations (54) and (56) define the cumulative infected and vaccinated prevalences as
     $$q_I(t) = 0.01 \left[1 + \sum_{\tau=0}^t \sin\left(\frac{\pi \tau}{10}\right)\right], \qquad q_V(t) = 0.01\,t + 0.01,$$
     and Equation (57) writes the corresponding naive prevalence as
     $$q_N(t) = 1 - q_V(t) - q_I(t) = 0.08 - 0.01\,t - 0.01 \sum_{\tau=0}^t \sin\left(\frac{\pi \tau}{10}\right).$$
   - **Note**: Substituting Equations (54) and (56) into $1 - q_V(t) - q_I(t)$ yields $1 - (0.01\,t + 0.01) - 0.01 - 0.01 \sum_{\tau=0}^t \sin(\pi \tau / 10) = 0.98 - 0.01\,t - 0.01 \sum_{\tau=0}^t \sin(\pi \tau / 10)$ rather than leading constant $0.08$. In particular, at $t = 0$ the printed right-hand side evaluates to $0.08$ while $q_N(0) = 1 - q_I(0) - q_V(0) = 0.98$, and for $t = 10$ the printed expression becomes strictly negative, violating $q_N(t) \ge 0$.
   - **Formalization repair & counterexample**: In `Papers/arxiv-2404.09059/GammaExample.lean`, `qN_sarsCov2_eq` proves the exact formula with leading constant $0.98$, `errata_eq57_printed_naive_prevalence_ne` proves `printedSarsCov2NaivePrevalence 0 ≠ qN sarsCov2InfectedIncidence sarsCov2VaccinatedIncidence 0`, and `errata_eq57_printed_naive_prevalence_neg_at_ten` proves `printedSarsCov2NaivePrevalence 10 < 0`.

## Source & Attribution

- **Title**: *Prevalence estimation methods for time-dependent antibody kinetics of infected and vaccinated individuals: a graph-theoretic approach*
- **Author(s)**: Prajakta Bedekar, Rayanne A. Luke, Anthony J. Kearsley
- **Copyright**: Copyright © 2024 Prajakta Bedekar, Rayanne A. Luke, Anthony J. Kearsley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.09059 (`arXiv:2404.09059v1`); arXiv q-bio.PE (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the mathematical framework and analytical results in Prajakta Bedekar, Rayanne A. Luke, and Anthony J. Kearsley, *"Prevalence estimation methods for time-dependent antibody kinetics of infected and vaccinated individuals: a graph-theoretic approach"* (`arXiv:2404.09059v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations reside in `namespace Papers.arxiv_2404_09059` and are exported through `Papers/arxiv-2404.09059.lean`.

## Scope

- **Formalized mathematical content**: All theoretical definitions, identities, equivalences, unbiasedness proofs, Bayes-optimal classification theorems, Gamma personal-timeline kinetics models, and overlap-metric properties across Sections 2--5, Section 6.1, and Appendices A--C of `arXiv:2404.09059v1` are proved under standard Lean axioms.
- **Empirical / numerical figures**: Numerical Monte Carlo simulation plots in Section 5 (`Figs/12_21_23_neg_model.eps`, `Figs/4_12_24_PV_models.eps`, `Figs/2_19_24_prev_est_*`) and Section 6.1 (`Figs/2_20_24_NIV_dist_*`, `Figs/2_19_24_overlap.eps`) illustrate empirical finite-sample behavior and are outside the formal theorem scope; the directed state-transition graph in Figure 1 (`Figs/tikzdiagram.pdf`) and the exact mathematical definitions underlying Sections 5 and 6.1 are formalized in full.

## Module Map

| Module | Source section(s) | Main declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2404.09059.lean` | Umbrella export | Re-exports all seven submodule leaves. |
| `Papers/arxiv-2404.09059/Defs.lean` | Sections 2, 3.1, 3.2, 4.1 | `ImmunoClass`, `MarkovState`, `markovStateEquivFin5`, `qI`, `qV`, `qN`, `qIPrev`, `qVPrev`, `qNPrev`, `IsValidIncidence`, `IsValidKineticsModel`, `condInfectedDensity`, `condVaccinatedDensity`, `measDensity`, `MeasurablePartition3`, `subdomainProb`, `subdomainTimeProb`, `responseMat`, `naiveMat`, `naiveVec`, `measVec`, `incVec`, `mcSubdomainEst`. |
| `Papers/arxiv-2404.09059/ProbabilityModel.lean` | Sections 3.1--3.2 (`sec:prob_models`, `sec:prev_est`) | `measDensity_eq_rearranged`, `measDensity_nonneg`, `integrable_measDensity`, `integral_measDensity_eq_one`, `subdomainProb_partition_sum`, `subdomainMeasProb_eq`, `measVec_eq_linearSystem`, `incVec_eq_inv_mulVec`, `estIncVec`, `estPrevVec`, `estNaivePrev`, `estIncVec_of_exact`, `estPrevVec_of_exact`, `estNaivePrev_of_exact`. |
| `Papers/arxiv-2404.09059/MarkovChain.lean` | Sections 4.1--4.3 (`sec:network_approach`, `sec:equiv_meas_dens`), Fig. 1 | `transRateInfected`, `transRateVaccinated`, `transRateNaive`, `transitionGraphWeight`, `oneStepTransMat`, `oneStepTransMat_mem_colStochastic`, `multiStepTransMat`, `multiStepTransMat_mem_colStochastic`, `threeStepStateVec_eq`, `stateProb_formula`, `stateProb_naive_eq_qN`, `stateProb_prevInfected_eq_qIPrev`, `stateProb_newInfected_eq_fI`, `stateProb_prevVaccinated_eq_qVPrev`, `stateProb_newVaccinated_eq_fV`, `multiStepTransMat_eq_explicit`, `condStateDensity`, `graphMeasDensity`, `graphMeasDensity_eq_innerProd`, `graphMeasDensity_eq_measDensity`. |
| `Papers/arxiv-2404.09059/TransitionEstimation.lean` | Section 4.4 (`sec:tran_est`), Section 5.1 | `multiStepTransCol1Entry`, `subdomainMeasProb_eq_multiStepTrans`, `transEstMat`, `det_transEstMat_eq`, `isUnit_transEstMat_iff`, `transCol1Vec`, `transEstMat_mulVec_transCol1Vec`, `transCol1Vec_eq_inv_mulVec`, `estTransCol1Vec`, `estPrevInfectedEntry`, `estPrevVaccinatedEntry`, `estTransCol1Vec_eq_estIncVec`, `estPrevInfectedEntry_eq_estPrevVec`, `estPrevVaccinatedEntry_eq_estPrevVec`. |
| `Papers/arxiv-2404.09059/Unbiasedness.lean` | Appendices A & B (`sec:unbiased`, `sec:unbiased_trans`) | `measurable_measDensity`, `integrable_mcSubdomainEst`, `integral_mcSubdomainEst_eq`, `integral_mcSubdomainEst_measDensity`, `sampleMeasVec`, `integral_estIncVec_eq`, `integral_estPrevVec_eq`, `integral_estNaivePrev_eq`, `transSystemMat3`, `estTransLinear3`, `estTransCum21`, `estTransCum41`, `integral_estTransLinear3_eq`, `integral_estTransCum21_eq`, `integral_estTransCum41_eq`. |
| `Papers/arxiv-2404.09059/OptimalClassification.lean` | Appendix C (`sec:classif`) | `classMeasure`, `IsValidClassifPartition`, `classifLoss`, `cumClassifLoss`, `optNaiveDomain`, `optInfectedDomain`, `optVaccinatedDomain`, `classifTieSet`, `isValidClassifPartition_opt`, `classifLoss_opt_eq`, `classifLoss_opt_le`, `cumClassifLoss_opt_le`, `cumClassifLoss_opt_of_validIncidence_le`. |
| `Papers/arxiv-2404.09059/GammaExample.lean` | Sections 5 & 6.1 (`sec:example`, `sec:disc_prev_est`) | `gammaShapeTime`, `gammaNaivePDF`, `gammaResponsePDF`, `gammaResponsePDF_zero`, `tendsto_gammaResponsePDF`, `integral_gammaPDFReal_eq_one`, `isValidKineticsModel_gamma`, `isValidKineticsModel_sarsCov2_overlapping`, `isValidKineticsModel_sarsCov2_separated`, `sarsCov2InfectedIncidence`, `sarsCov2VaccinatedIncidence`, `isValidIncidence_sarsCov2`, `qI_sarsCov2_eq`, `qV_sarsCov2_eq`, `qN_sarsCov2_eq`, `printedSarsCov2NaivePrevalence`, `errata_eq57_printed_naive_prevalence_ne`, `weitzmanOverlap`, `weitzmanOverlap_nonneg`, `weitzmanOverlap_comm`, `weitzmanOverlap_self`, `weitzmanOverlap_le_one`, `weitzmanOverlap_eq_one_sub_half_l1`. |

## Building

```bash
lake build
```
