# Self-Calibrated Transit Service Monitoring Using Automated Collected Data (`arXiv:2401.03121`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Hongyu Guo, *Self-Calibrated Transit Service Monitoring Using Automated Collected Data* (`arXiv:2401.03121`, `arXiv math.OC (2024)`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Self-Calibrated Transit Service Monitoring Using Automated Collected Data*
- **Author(s)**: Hongyu Guo
- **Copyright**: Copyright © 2024 Hongyu Guo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.03121 (`arXiv:2401.03121v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical core (Sections 3–4)**:
  - **C-logit path choice (Section 3.2, Eqs. `\label{eq_MNL}`)**: commonality factors, strict positivity and overlap bounds, softmax/PMF path-choice distribution, shift invariance, and Section 4.4 benchmark limits (uniform choice at $\boldsymbol{\beta} = 0$ and shortest-path concentration as $\beta_{\text{in-veh}} \to -\infty$). Note: Equation `\label{eq_CF}` in `arXiv:2401.03121` defines the commonality factor with product denominator $(N_{i,j} / (N_i \cdot N_j))^\gamma$ rather than the geometric mean $\sqrt{N_i N_j}$ used in Cascetta et al. (1996); the formalization encodes Eq. `\label{eq_CF}` verbatim.
  - **Event-based transit simulator (Section 3.3, Algorithm 1 `\label{alg_overall}`, Eq. (3))**: train arrival/departure event processing, FCFS platform queues with left-behind priority, capacity preservation, passenger conservation, journey-time nonnegativity, and stochastic path-choice pushforward.
  - **Calibration optimization & CORS surrogate (Section 3.4, Eqs. `\label{eq_DL}`)**: discrete time-interval grids, OD exit flows, threshold set $\mathcal{WT}^*$, continuous and discrete KL divergence with exact measure-theoretic equivalence, composite calibration objective nonnegativity and synthetic ground-truth optimality, and polyharmonic RBF response surface surrogate.
  - **Hong Kong MTR case study (Section 4, Table 1 `\label{tab_beta}`)**: exact case-study parameters, Table 1 true/estimated $\boldsymbol{\beta}$ vectors, relative walk time, aggregated OD exit-flow RMSE, and a concrete multi-path, multi-line transfer, capacity-constrained simulation witness.
- **Out-of-scope empirical artifacts**: Real/synthetic 800,000-passenger Hong Kong MTR smart-card and train-schedule datasets, log-normal waiting-time sampling draws, and iterative numerical optimization trajectories plotted in Figures 5–7 are empirical computational artifacts from the source preprint rather than formalizable mathematical theorems and are not instantiated on full-scale MTR tables.

## Section-to-Module Mapping

| Paper Section / Element | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §3.2 Eqs. `\label{eq_MNL}`, `\label{eq_CF}` & §4.4 benchmark limits | `Papers.arxiv_2401_03121.PathChoice` | `commonalityFactor`, `CLogitParams`, `cLogitProb`, `cLogitPMF`, `cLogitProb_zero`, `tendsto_cLogitProb_shortest_gt`, `tendsto_cLogitProb_shortest_eq_min` |
| §3.3 Algorithm 1 `\label{alg_overall}`, Eq. (3), §§3.3.1–3.3.5 | `Papers.arxiv_2401_03121.TransitSimulation` | `TransitEvent`, `TransitOps`, `SimState`, `stepEvent`, `runSimulation`, `capacityInvariant_runSimulation`, `totalPassengers_runSimulation`, `journeyTime_nonneg_of_runSimulation`, `stochasticSimPMF` |
| §3.4 Eqs. `\label{eq_DL}`, CORS RBF | `Papers.arxiv_2401_03121.Calibration` | `TimeGrid`, `odExitFlow`, `thresholdSet`, `continuousKL`, `discreteKL`, `measureKL_eq_ofReal_discreteKL`, `calibrationObjective`, `expectedSimJourneyDist_isProbDist`, `transitCalibrationObjective`, `isMinOn_transitCalibrationObjective_synthetic_groundTruth`, `corsSurrogate` |
| §4 Table 1 `\label{tab_beta}`, MTR config, RMSE & witness | `Papers.arxiv_2401_03121.CaseStudy` | `MTRConfig`, `mtrConfig`, `mtrTrueParams`, `mtrEstimatedParams`, `relativeWalkTime`, `exitFlowRMSE`, `exists_intended_domain_transit_witness` |
| Package umbrella | `Papers.arxiv_2401_03121` | Re-exports all four modules |
