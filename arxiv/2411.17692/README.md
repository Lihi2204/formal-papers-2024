# Formalization of `arXiv:2411.17692v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations refer to the compiled source `manuscript.tex` of `arXiv:2411.17692v2`.

### 1. Summation Index in the Display for $M_{2/l}$ (Proof of Proposition 1.2)

- **Source location**: Section 5.2 (`Methods` → `Proofs for propositions`), proof of Proposition 1.2, lines 699–701 (`arXiv:2411.17692v2`), compared with Section 2.1, line 171.
- **Note**: Section 2.1 (`manuscript.tex:171`) specifies that the leave-one-out Fenton–Wilkinson parameters $\mu_{w_{ij/l}}$ and $\sigma_{w_{ij/l}}^2$ are obtained from Equations `\ref{eq: mu, sig single w}` by removing the $l^{\mathrm{th}}$ pattern term from the sums defining $M_1$ and $M_2$. In Section 5.2, the display for $M_{1/l}$ (`manuscript.tex:697–698`) excludes $k = l$ ($\sum_{k \neq l}^N$), whereas the display for $M_{2/l}$ (`manuscript.tex:699–701`) writes $\sum_{k=1}^N$ instead of $\sum_{k \neq l}^N$. Summing over $k = 1, \dots, N$ reproduces the full-ensemble variance $M_2 = \mathrm{Var}[w_{ij}]$ rather than $\mathrm{Var}[w_{ij/l}]$.
- **Lean counterexample**: `Papers.arxiv_2411_17692.errata_prop_1_2_weightM2_display_ne_variance` in [`SingleConnection.lean`](Papers/arxiv_2411_17692/SingleConnection.lean) constructs an independent multivariate log-normal ensemble with $N = 2$ patterns, $d = 2$ neurons, $\mu^k = 0$, and positive-definite covariance $\Sigma^k = I_2$, and proves that for $i = 0, j = 1, l = 0$:
  - `Var[hebbianWeightExcept X 0 0 1; P] = weightM2Except μ S 0 0 1`, while
  - `Var[hebbianWeightExcept X 0 0 1; P] < weightM2 μ S 0 1` (and hence `≠`).
- **Formalized statement**: `weightM2Except` in [`Defs.lean`](Papers/arxiv_2411_17692/Defs.lean), together with `variance_hebbianWeightExcept`, `hebbianWeightExcept_moment_matching`, and `prop_1_2_fwMutualInfoSingle` in [`SingleConnection.lean`](Papers/arxiv_2411_17692/SingleConnection.lean), sums over $k \neq l$ in accordance with `manuscript.tex:171`.

### 2. Positive Definiteness of the Moment-Matched Log-Covariance Matrix $\Sigma_{\mathbf{w}}$ (Propositions 2.1, 2.2, and 3)

- **Source location**: Sections 2.2–2.3 and 5.2, Proposition 2.1 (`manuscript.tex:217–243, 707–847`), Proposition 2.2 (`manuscript.tex:272–278, 850–892`), Proposition 3 (`manuscript.tex:357–362, 897–920`), and the parameterizations of $\Sigma_{\mathbf{w}}$ and $\Sigma_{\mathbf{w}_{/l}}$ (`manuscript.tex:208–213, 260–265, 298–305, 345–350`).
- **Note**: Propositions 2.2 and 3 model the joint distributions of $\mathbf{w}$ and $\mathbf{w}_{/l}$ as multivariate log-normal distributions $\ln \mathbf{w} \sim \mathcal{N}(\mu_{\mathbf{w}}, \Sigma_{\mathbf{w}})$ and $\ln \mathbf{w}_{/l} \sim \mathcal{N}(\mu_{\mathbf{w}_{/l}}, \Sigma_{\mathbf{w}_{/l}})$ whose matrix entries are determined individually by the pairwise Fenton–Wilkinson covariance formula of Proposition 2.1 (`fwEnsembleCov` and `fwEnsembleCovExcept`), and express the differential entropies via $\frac{1}{2}\ln|\Sigma_{\mathbf{w}}|$ and $\frac{1}{2}\ln|\Sigma_{\mathbf{w}_{/l}}|$. However, matching pairwise covariances entrywise does not ensure that the resulting matrix $\Sigma_{\mathbf{w}}$ is positive semidefinite (or has positive determinant), even when every underlying pattern covariance matrix $\Sigma^k$ is strictly positive definite and all connections in the ensemble are distinct off-diagonal edges.
- **Lean counterexample**: `Papers.arxiv_2411_17692.errata_fwEnsembleCov_not_posSemidef` in [`EnsembleInformation.lean`](Papers/arxiv_2411_17692/EnsembleInformation.lean) constructs an explicit $N = 2, d = 3$ independent log-normal ensemble with strictly positive-definite diagonal pattern covariances $\Sigma^1, \Sigma^2 \succ 0$ and distinct off-diagonal connections `conn = ![(0, 1), (0, 2)]`, proving `(fwEnsembleCov μ S conn).det < 0`, `¬ (fwEnsembleCov μ S conn).PosSemidef`, and `¬ (fwEnsembleCov μ S conn).PosDef`.
- **Formalized statement**: `prop_2_1_fwEnsembleCov` in [`EnsembleInformation.lean`](Papers/arxiv_2411_17692/EnsembleInformation.lean) includes the explicit hypothesis `(fwEnsembleCov μ S conn).PosSemidef`, while `prop_2_2_fwMutualInfoPair` and `prop_3_fwMutualInfoEnsemble` include `(fwEnsembleCov μ S conn).PosDef` and `(fwEnsembleCovExcept μ S l conn).PosDef`. In [`ExchangeableAndSynergy.lean`](Papers/arxiv_2411_17692/ExchangeableAndSynergy.lean), these positivity conditions are proved unconditionally for the analytical disjoint and shared-neuron motifs (`fwMutualInfoPair_disjoint_eq_add`, `fwEnsembleCov_and_except_sharedNeuron_posDef`, and `exists_intendedDomain_synapticEnsemble`).

## Source & Attribution

- **Title**: *Quantifying information stored in synaptic connections rather than in firing activities of neural networks*
- **Author(s)**: Xinhao Fan, Shreesh P Mysore
- **Copyright**: Copyright © 2026 Xinhao Fan, Shreesh P Mysore (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.17692 (`arXiv:2411.17692v2`); arXiv q-bio.NC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization establishes the analytical theorems, derivations, invariance properties, deterministic simulation-matrix validity conditions, qualitative coding results (monotonicity in pattern count and shared-neuron synergy), and supplementary error-control propositions of `arXiv:2411.17692v2` (`manuscript.tex` and its included `supplementary.pdf`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

**Scoped / unformalized parts**: Monte Carlo sampling, empirical regression slopes, approximate power-law scaling laws (`MI ~ N^{-1.2}`, `MI ~ n^{1.1}`, `P ~ d^{1.2}`) reported in Section 3 and Figures 2–4, and the qualitative scaling heuristics in Supplementary Section 4 are empirical/heuristic rather than formal mathematical theorems and are not formalized.

**Discrepancies addressed**: Two verified statement discrepancies in `arXiv:2411.17692v2` — the leave-one-out summation index typo in the display for $M_{2/l}$ (`manuscript.tex:699`) and the non-positive-semidefinite regime of the pairwise moment-matched matrix $\Sigma_{\mathbf{w}}$ (`manuscript.tex:208–236`) requiring explicit `.PosSemidef`/`.PosDef` hypotheses in Propositions 2.1, 2.2, and 3 — are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`. For Supplementary Proposition S3, the formalization provides both the uniform-filter stability theorem (`tendsto_shannonDiffEntropy_of_L1_perturbation` / `tendsto_multivariateDiffEntropy_of_L1_perturbation`) and the fixed-direction $\delta \to 0^+$ corollary (`tendsto_multivariateDiffEntropy_add_smul`), where convexity supplies uniform moment and density bounds automatically.

## Module Mapping

| Module | Paper Section / Source | Main Formalized Content |
|:--- |:--- |:--- |
| [`LogNormal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Entropy/LogNormal.lean) | Shared log-normal entropy background | Coordinatewise `coordExp`/`coordLog`, Jacobian differential-entropy transform, closed-form univariate & multivariate log-normal differential entropy (and singular `-∞` regime). |
| [`Papers.arxiv_2411_17692`](Papers/arxiv_2411_17692/) | Root module | Re-exports all paper modules under `namespace Papers.arxiv_2411_17692`. |
| [`Defs.lean`](Papers/arxiv_2411_17692/Defs.lean) | Sections 2, 5.2 | `IsLogNormalPatternEnsemble`, Hebbian weights `hebbianWeight` / `hebbianWeightExcept` / `hebbianEnsemble`, closed-form Fenton–Wilkinson parameters (`weightM1`, `weightM2`, `fwLogMean`, `fwLogVar`, `fwLogCov`, `fwEnsembleMean`, `fwEnsembleCov`) and `fwMutualInfoSingle`/`Pair`/`Ensemble`. |
| [`SingleConnection.lean`](Papers/arxiv_2411_17692/SingleConnection.lean) | Sections 2.1, 5.2 (Props. 1.1–1.2) | Coordinate-product Gaussian/log-normal laws, exact weight mean/variance, unique moment matching (`prop_1_1_moment_matching`, `prop_1_1_unique`), exact conditional-shift MI (`mutualInfoRV_hebbianWeight_eq_sub_diffEntropy`), `prop_1_2_fwMutualInfoSingle`, and `errata_prop_1_2_weightM2_display_ne_variance`. |
| [`EnsembleInformation.lean`](Papers/arxiv_2411_17692/EnsembleInformation.lean) | Sections 2.2–2.3, 4.5, 5.2 (Props. 2.1–2.2, 3) | Fourth-order pattern expectations, weight covariance matrices, forward & converse moment matching (`prop_2_1_fwEnsembleCov`, `prop_2_1_cov_matching`), `errata_fwEnsembleCov_not_posSemidef`, multivariate conditional-shift MI, `prop_2_2_fwMutualInfoPair`, `prop_3_fwMutualInfoEnsemble`, context invariance, and bijective stimulus invariance (`mutualInfoRV_hebbianEnsemble_comp_measurableEquiv`). |
| [`ExchangeableAndSynergy.lean`](Papers/arxiv_2411_17692/ExchangeableAndSynergy.lean) | Sections 3.1–3.3, 4.1–4.3, 5.1 | Exchangeable eigenspaces and exact PSD/PD bounds (`posSemidef_exchangeableCov_iff`, `posDef_exchangeableCov_iff`), Simulation Sets 2–3 PSD/PD validity, strict decrease of isotropic single-synapse MI in `N` (`isotropicSingleMI_strictAnti`, `fwMutualInfoSingle_exchangeable_strictAnti`), disjoint additivity (`fwMutualInfoPair_disjoint_eq_add`), strict shared-neuron synergy (`fwMutualInfoPair_sharedNeuron_synergy`, `fwMutualInfoSingle_lt_half_fwMutualInfoPair_sharedNeuron`), and intended-domain non-vacuity (`exists_intendedDomain_synapticEnsemble`). |
| [`PerturbationEntropy.lean`](Papers/arxiv_2411_17692/PerturbationEntropy.lean) | Section 4.6, Supplementary Props. S2–S3 | Marginalized shear density `perturbedDensity`, global $L^1$ $O(\delta)$ bound, pointwise $O(\delta)$ divergence expansion (`abs_perturbedDensity_sub_firstOrder_le`, `isBigO_perturbedDensity_sub_zero`), and $L^1$ differential entropy stability (`tendsto_shannonDiffEntropy_of_L1_perturbation`, `tendsto_multivariateDiffEntropy_add_smul`). |
| [`ErrorAnalysis.lean`](Papers/arxiv_2411_17692/ErrorAnalysis.lean) | Section 4.6, Supplementary Props. S1, S4, Sec. 3 | Exact Gaussian law of `logPatternPair` and `meanLogPatternPair`, decomposition `prop_S1_decomposition`, $O(\epsilon)$ bounds (`prop_S1_residual_bound`, `prop_S1_error_norm_le`), log-transform entropy/MI convergence (`prop_S4_error_decomposition`, `prop_S4_tendsto_multivariateDiffEntropy_exp`, `tendsto_approx_mutualInfo_error`), principal-variance bounds (`variance_logPatternPair_sub_mean_le`, `integral_sq_norm_patternResidual_le`), and joint witness (`errorAnalysis_intendedDomain_witness`). |

## Verification

Formalized and checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across `PaperLib.InformationTheory.Entropy.LogNormal` and `Papers.arxiv_2411_17692`.
