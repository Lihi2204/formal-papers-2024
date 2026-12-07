# The averaging process on infinite graphs (`arXiv:2408.06859v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Nina Gantert, Timo Vilkas, *"The averaging process on infinite graphs"*, `arXiv:2408.06859v1` (`main.tex`).

None.

## Source & Attribution

- **Title**: *The averaging process on infinite graphs*
- **Author(s)**: Nina Gantert, Timo Vilkas
- **Copyright**: Copyright © 2024 Nina Gantert, Timo Vilkas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.06859 (`arXiv:2408.06859v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Nina Gantert and Timo Vilkas, *"The averaging process on infinite graphs"* (`arXiv:2408.06859v1`, compiled from `main.tex`), in Lean 4 inside `namespace Papers.arxiv_2408_06859` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization constructs the continuous-time averaging process $(\eta_t)_{t \ge 0}$ on arbitrary bounded-degree simple graphs $G = (V, E)$ via a subcritical-slice graphical construction, establishes the dual random stochastic kernel $K_t(u, v)$ ("Sharing a drink" / SAD representation), proves almost-sure consensus on finite connected graphs, proves distributional exchange symmetry of the kernel under time reversal, and establishes $L^2(P)$ convergence of $\eta_t(v)$ to the common initial mean $m_1$ as $t \to \infty$ on infinite connected bounded-degree graphs with independent homogeneous edge Poisson clocks, time-varying edge weights $\mu_e(s) \in [\mu_0, 1 - \mu_0]$ ($0 < \mu_0 \le 1/2$), and i.i.d. $L^2$ initial opinions.

## Source Correspondence

| Source Item (`arXiv:2408.06859v1`, `main.tex`) | Module | Public Lean 4 Declaration(s) |
|---|---|---|
| Definition 1 (lines 131–142; Eq. (1), lines 136–139) | `PoissonClock`, `GraphicalConstruction`, `GraphicalProcess` | `edgeIntensity`, `IsEdgePoissonClocks`, `avgProcess`, `measurable_sadKernel`, `avgProcess_eq_tsum_sadKernel_ae` |
| Theorem 1.1 (lines 166–170: $L^2$ convergence to $m_1$) | `ConvergenceL2` | `tendsto_integral_sq_avgProcess_sub_mean`, `tendsto_eLpNorm_avgProcess_sub_mean`, `tendsto_eLpNorm_avgProcess_constWeight_sub_mean` |
| Section 2 (lines 174–188; Eq. (4), lines 182–185) | `DiscreteAveraging` | `edgeUpdate`, `applyUpdates`, `sadProfile` |
| Theorem 2.1 (lines 189–193; Eq. (5), line 199) | `DiscreteAveraging`, `PathwiseAveraging` | `sadProfile_le_inv_dist_add_one`, `sadKernel_le_inv_dist_add_one_of_isPathwiseGood` |
| Lemma 2.2 (lines 220–226; Eq. (6), line 223) | `DiscreteAveraging` | `applyUpdates_eq_sum_sadProfile` |
| Corollary 2.3 (lines 253–261) | `SubcriticalPercolation`, `GraphicalConstruction`, `GraphicalProcess`, `PathwiseAveraging` | `lintegral_fppCluster_lt_top`, `sadKernel`, `avgProcess_eq_tsum_sadKernel_ae`, `avgProcess_eq_tsum_sadKernel_of_isPathwiseGood` |
| Lemma 2.4 (lines 263–265: reduction to $\mu = 1/2$) | `DiscreteAveraging` | `exists_half_sublist_sadProfile_le` |
| Lemma 2.5 (lines 280–285: $\mathbb{E}[\eta_t(r)] = m_1$) | `FiniteConsensus` | `avgProcess_integrable`, `condExp_avgProcess_ae`, `integral_avgProcess_eq` |
| Lemma 2.6 (lines 293–297: consensus on finite connected graphs) | `FiniteConsensus` | `tendsto_avgProcess_finite_of_forall_edge_rings`, `tendsto_avgProcess_finite_ae` |
| Proposition 3.1 (lines 326–329: distributional exchange symmetry $\xi_t(u, v) \stackrel{d}{=} \xi_t(v, u)$) | `SymmetricKernel` | `sadKernel_reverseEdgeMeasures`, `sadKernel_identDistrib_swap`, `integral_sadKernel_swap` |
| Lemma 3.2 (lines 337–339: $X_t(u) = \max_{v \in V} \xi_t(u, v) \to 0$ a.s.) | `KernelVanishing` | `maxSenderKernel`, `tendsto_maxSenderKernel_zero_of_isPathwiseGood`, `tendsto_maxSenderKernel_zero_ae` |
| Lemma 3.3 (lines 353–355: $Y_t(v) = \max_{u \in V} \xi_t(u, v) \to 0$ a.s.) | `KernelVanishing` | `maxRecipientKernel`, `tendsto_maxRecipientKernel_zero_ae` |
| Corollary 3.4 (lines 366–368: $\max_{u \in V} \sup_{s \ge t} \xi_s(u, v) \to 0$ a.s.) | `KernelVanishing` | `tendsto_sup_maxRecipientKernel_zero_of_isPathwiseGood`, `tendsto_sup_maxRecipientKernel_zero_ae` |
| Section 3 (lines 377–384: proof of Theorem 1.1) | `ConvergenceL2` | `tendsto_integral_sq_avgProcess_sub_mean`, `tendsto_eLpNorm_avgProcess_sub_mean` |

## Module Structure

- [`Papers/arxiv_2408_06859.lean`](Papers/arxiv_2408_06859/): root export module importing all submodules below.
- [`DiscreteAveraging.lean`](Papers/arxiv_2408_06859/DiscreteAveraging.lean): finite edge-update sequences, SAD profiles, deterministic duality, $\mu = 1/2$ weight reduction, distance decay bound, and finite/infinite oscillation-gap lemmas.
- [`PoissonClock.lean`](Papers/arxiv_2408_06859/PoissonClock.lean): edge Poisson clock processes, slice Bernoulli indicators, almost-sure simplicity/non-simultaneity, chronological edge extraction, and time-reversal equality in distribution.
- [`SubcriticalPercolation.lean`](Papers/arxiv_2408_06859/SubcriticalPercolation.lean): small-slice percolation clusters, exponential tail bounds, and finite expected first-passage percolation cluster sizes.
- [`GraphicalConstruction.lean`](Papers/arxiv_2408_06859/GraphicalConstruction.lean): sealed-cluster slice updates, subdivision invariance, continuous-time graphical averaging process `avgProcess`, and random stochastic kernel `sadKernel`.
- [`ClockMeasurability.lean`](Papers/arxiv_2408_06859/ClockMeasurability.lean): clock filtration `clockSigmaAlg` and measurability of chronological edge updates.
- [`GraphicalProcess.lean`](Papers/arxiv_2408_06859/GraphicalProcess.lean): measurability of `sadKernel` and almost-sure infinite-series representation `avgProcess = ∑' u, sadKernel u v * η₀ u`.
- [`PathwiseAveraging.lean`](Papers/arxiv_2408_06859/PathwiseAveraging.lean): almost-sure pathwise regularity `IsPathwiseGood`, superposition linearity, constant-shift equivariance, and pointwise distance decay of `sadKernel`.
- [`FiniteConsensus.lean`](Papers/arxiv_2408_06859/FiniteConsensus.lean): conditional expectation given initial configuration, mean preservation, $L^2$ energy dissipation, and almost-sure consensus on finite connected graphs.
- [`SymmetricKernel.lean`](Papers/arxiv_2408_06859/SymmetricKernel.lean): exact pathwise identity under time reflection and equality in joint distribution of `(sadKernel t u v, sadKernel t v u)`.
- [`KernelVanishing.lean`](Papers/arxiv_2408_06859/KernelVanishing.lean): row $L^2$ energy decay of `sadKernel` and almost-sure vanishing of maximal sender, recipient, and tail-supremum kernel entries.
- [`ConvergenceL2.lean`](Papers/arxiv_2408_06859/ConvergenceL2.lean): zero-mean $L^2$ bound via dominated convergence and $L^2(P)$ convergence of `avgProcess` to `m₁` (Theorem 1.1).
- [`Examples.lean`](Papers/arxiv_2408_06859/Examples.lean): concrete intended-domain instantiations on the 1D integer lattice `ℤ` (Theorem 1.1) and the two-vertex complete graph `K₂` (Lemma 2.6).
