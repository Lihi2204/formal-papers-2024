# On the Bures metric, C*-norm, and the quantum metric (`arXiv:2406.07219v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Typographical metric symbol in Theorem 4.2

- **Source location**: `main.tex` (`arXiv:2406.07219v1`), Section 4, Theorem 4.2 (`\label{t:metric-inequiv}`, line 671).
- **Description**: The statement of Theorem 4.2 reads:
  > *"Let $d=d_{L^B}^\tau$, the Bures metric, or $d=d_\A$. With the setting as above, it holds that the quantum metric $d_{L^B}^\tau$ and $d$ are topologically equivalent but not metric equivalent."*

  Throughout the paper (Theorem-Definition 1.3, Theorem 2.3, Corollary 2.4, Proposition 2.5, Theorem 3.5, Corollary 3.6, and lines 678–692 in the proof of Theorem 4.2 itself), the Bures metric is denoted $d_B^\tau$, whereas $d_{L^B}^\tau$ denotes the density-induced quantum metric. Writing $d = d_{L^B}^\tau$ in the first disjunct of the statement is a typographical slip for $d = d_B^\tau$. Taken literally with $d = d_{L^B}^\tau$, the theorem would assert that $d_{L^B}^\tau$ is not metric equivalent to itself, which does not hold. Furthermore, for the second disjunct $d = d_\A = d_{\mathbb{C}^2}$, Theorem 4.1 establishes that $d_{L^B}^\tau(x, y) = |x_1 - y_1| = d_{\mathbb{C}^2}(x, y)$ identically on $D_\tau(\mathbb{C}^2)$, so $d_{L^B}^\tau$ and $d_{\mathbb{C}^2}$ are metric equivalent (with constants $\alpha = \beta = 1$), whereas $d_B^\tau$ is topologically equivalent to both $d_{L^B}^\tau$ and $d_{\mathbb{C}^2}$ yet metrically equivalent to neither.
- **Lean counterexample & amended statement** (`Papers/arxiv_2406_07219/MetricInequivalence.lean`):
  - `Papers.arxiv_2406_07219.metricEquivalent_quantumDensity_self` proves that `twoPointDensityMetric` ($d_{L^B}^\tau$) is metric equivalent to itself on $D_\tau(\mathbb{C}^2)$.
  - `Papers.arxiv_2406_07219.topologicalEquivalent_and_not_metricEquivalent_bures_twoPoint` formalizes the intended conclusion: on $D_\tau(\mathbb{C}^2)$, $d_B^\tau$ is topologically equivalent to both $d_{L^B}^\tau$ and $d_{\mathbb{C}^2}$ and is metrically equivalent to neither, while $d_{L^B}^\tau$ and $d_{\mathbb{C}^2}$ coincide identically and are both topologically and metric equivalent.

## Source & Attribution

- **Title**: *On the Bures metric, C*-norm, and the quantum metric*
- **Author(s)**: Konrad Aguilar, Karina Behera, Tron Omland, Nicole Wu
- **Copyright**: Copyright © 2024 Konrad Aguilar, Karina Behera, Tron Omland, Nicole Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07219 (`arXiv:2406.07219v1`); arXiv math.OA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and concrete examples in `arXiv:2406.07219v1` (`main.tex`), verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Shared mathematical foundations (traces, density spaces, state embeddings, Rieffel's compact quantum metric spaces and finite-dimensional $L$-seminorm criterion, and Farenick–Rahaman's Bures metric on unital $C^*$-algebras) are formalized in:

- `PaperLib/Analysis/QuantumMetric/Trace.lean`
- `PaperLib/Analysis/QuantumMetric/CompactQuantumMetric.lean`
- `PaperLib/Analysis/QuantumMetric/BuresMetric.lean`

Paper-specific results live inside `namespace Papers.arxiv_2406_07219` and are exported by `Papers/arxiv_2406_07219.lean`.

## Section-to-Module Mapping

| Source Section & Label | Lean Module | Key Declarations |
| --- | --- | --- |
| §1 Background (`\label{d:quantum-metric}`, Def. 1.4) | `PaperLib/Analysis/QuantumMetric/CompactQuantumMetric.lean`, `PaperLib/Analysis/QuantumMetric/BuresMetric.lean` | `CStarAlgebra.ExtendedLipSeminorm.IsLSeminorm`, `CStarAlgebra.buresMetricSpace`, `Metric.TopologicalEquivalent`, `Metric.MetricEquivalent` |
| §2: Lem. 2.1, Lem. 2.2, Thm. 2.3, Cor. 2.4 | `Papers/arxiv_2406_07219/CStarBuresTopology.lean` | `cfc_tendsto_of_tendsto_nonneg`, `tendsto_cstarAbs_of_tendsto_nonneg`, `tendsto_buresMetric_of_tendsto_norm`, `continuous_id_cstar_to_bures`, `cstarTopology_le_buresTopology` |
| §2.2 (`\label{p:strictly-finer}`, Eq. `\label{eq:sequence}`): Strict fineness on $C([0,1])$ with Lebesgue integral trace | `Papers/arxiv_2406_07219/ContinuousFunctionsBures.lean` | `lebesgueTrace`, `isTracialState_lebesgueTrace`, `isFaithful_lebesgueTrace`, `tentDensitySeq`, `buresFidelity_tentDensitySeq_oneDensity`, `buresDist_tentDensitySeq_oneDensity`, `not_tendsto_norm_tentDensitySeq`, `strictlyFiner_cstarTopology_buresTopology` |
| §3: Prop. 3.1, Def. 3.2, Prop. 3.3, Thm. 3.4, Thm. 3.5, Cor. 3.6 | `Papers/arxiv_2406_07219/FiniteDimensionalEquiv.lean` | `densityStateMap`, `densityStateMap_injective`, `quantumDensityDist`, `quantumDensityMetric`, `compactSpace_densitySpace_of_finiteDimensional`, `topologicalEquivalent_quantumDensity_cstar`, `topologicalEquivalent_cstar_bures`, `topologicalEquivalent_bures_quantumDensity` |
| §4: Thm. 4.1, Thm. 4.2 | `Papers/arxiv_2406_07219/MetricInequivalence.lean` | `explicit_quantumDensityDist_twoPoint`, `buresDist_twoPoint_oneZero`, `tendsto_buresDist_div_quantumDensityDist_atTop`, `metricEquivalent_quantumDensity_self`, `topologicalEquivalent_and_not_metricEquivalent_bures_twoPoint` |
