# On Uniform Functions on Configuration Spaces of Large Scale Interacting Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Uniform Functions on Configuration Spaces of Large Scale Interacting Systems*
- **Author(s)**: Kenichi Bannai, Makiko Sasada
- **Copyright**: Copyright © 2024 Kenichi Bannai, Makiko Sasada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.12886 (`arXiv:2408.12886v1`); DOI: https://doi.org/10.30757/ALEA.v23-25; Alea, 23 (2026), 647-662
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of `arXiv:2408.12886` (`_UniformFunctions_v1.6.tex`), establishing the classification of transition-invariant uniform functions on infinite graphs as sums of local conserved quantities and computing the $0$-th uniform cohomology $H^0_{\mathrm{unif}}(S^X)$. All declarations live inside `namespace Papers.arxiv_2408_12886` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2408_12886/Basic.lean) | Sections 1–2 | Configuration spaces $S^X$, finite-support configurations $S^X_*$, local functions $C_{\mathrm{loc}}(S^X)$, quotients modulo constants $C^0(S^X)$, $C^0_{\mathrm{loc}}(S^X)$. |
| [`ExactSupport.lean`](Papers/arxiv_2408_12886/ExactSupport.lean) | Section 2 | Restriction operators, exact-support subspaces $C_\Lambda(S^X_*)$, inclusion–exclusion components $f^*_\Lambda$, and unique decomposition (`lem: sum`, `prop: expansion`). |
| [`GraphMetric.lean`](Papers/arxiv_2408_12886/GraphMetric.lean) | Sections 1–2 | Graph distance, balls, set diameter, and equivalence of localness on $S^X$ and $S^X_*$ (`lem: equivalent`). |
| [`UniformFunctions.lean`](Papers/arxiv_2408_12886/UniformFunctions.lean) | Sections 1–2 | Uniform functions $C_{\mathrm{unif}}(S^X_*)$ and $C^0_{\mathrm{unif}}(S^X_*)$ (`def: uniform`), normalized representatives, and embedding of $C^0_{\mathrm{loc}}(S^X)$. |
| [`BaseIndependence.lean`](Papers/arxiv_2408_12886/BaseIndependence.lean) | Section 2 | Base-state change construction $f \mapsto \widetilde{f}$ between $C_{\mathrm{unif}}(S^X_{s_0})$ and $C_{\mathrm{unif}}(S^X_{s_1})$ (`prop: independent`). |
| [`BaseEquiv.lean`](Papers/arxiv_2408_12886/BaseEquiv.lean) | Section 2 | Canonical $\mathbb{R}$-linear isomorphism $C^0_{\mathrm{unif}}(S^X_{s_0}) \cong C^0_{\mathrm{unif}}(S^X_{s_1})$ commuting with $C^0_{\mathrm{loc}}(S^X)$ (`prop: independent`, `cor: independent`). |
| [`UniformlyLocal.lean`](Papers/arxiv_2408_12886/UniformlyLocal.lean) | Sections 1–2 | Uniformly local systems $(f_x)_{x \in X}$, infinite-sum realization $\sum_{x \in X} f_x$, base independence, and converse representation (`prop: sum`, `prop: one`, `prop: converse`). |
| [`Interactions.lean`](Papers/arxiv_2408_12886/Interactions.lean) | Sections 1, 3 | Symmetric interactions $(S, \phi)$, exchangeability, conserved quantities $\mathrm{Consv}^\phi(S)$, canonical map $\xi \mapsto \xi_X$, multi-species exclusion, Quastel's non-exchangeable variant, and annihilation/creation (`def: interaction`, `def: exchangeable`, `def: CQ`, `example: 1`, `example: 2`, `def: CQX`). |
| [`UniformDifference.lean`](Papers/arxiv_2408_12886/UniformDifference.lean) | Section 3 | Configuration space with transition structure $(S^X, \Phi_E)$ (`def: CSTS`) and well-defined potential difference $f(\eta') - f(\eta)$ (`lem: difference`). |
| [`TransitionStructure.lean`](Papers/arxiv_2408_12886/TransitionStructure.lean) | Sections 1, 3 | Transition invariance, invariance of $\xi_X$ (`lem: CQ`), permutation reachability (`lem: bijection`), single-site uniformity (`lem: vertex`), vanishing of higher-support components (`lem: single`), and the main classification theorem (`thm: main`, `thm: 1`). |
| [`Cohomology.lean`](Papers/arxiv_2408_12886/Cohomology.lean) | Sections 1, 4 | Graph cohomology (`def: coh graph`), uniform differential $\partial : C^0_{\mathrm{unif}}(S^X) \to C^1(S^X)$, $0$-th uniform cohomology $H^0_{\mathrm{unif}}(S^X)$ (`lem: connected`), canonical isomorphism $\mathrm{Consv}^\phi(S) \cong H^0_{\mathrm{unif}}(S^X)$ (`cor: main`, `cor: intro`), and concrete joint instantiations on $(\mathbb{Z}, E_1)$. |
| [`../arxiv-2408.12886.lean`](Papers/arxiv_2408_12886/) | All | Top-level umbrella module exporting all paper modules. |

## Key Formalized Results

- **Exact-support decomposition** (`prop: expansion`): `Papers.arxiv_2408_12886.existsUnique_exactSupport_expansion` in [`ExactSupport.lean`](Papers/arxiv_2408_12886/ExactSupport.lean).
- **Base-state independence** (`prop: independent`, `cor: independent`): `Papers.arxiv_2408_12886.changeBaseEquiv` and `Papers.arxiv_2408_12886.changeBaseModConstEquiv` in [`BaseIndependence.lean`](Papers/arxiv_2408_12886/BaseIndependence.lean) and [`BaseEquiv.lean`](Papers/arxiv_2408_12886/BaseEquiv.lean).
- **Uniformly local characterization** (`prop: sum`, `prop: one`, `prop: converse`): `Papers.arxiv_2408_12886.uniformlyLocalSum_isUniform`, `Papers.arxiv_2408_12886.changeBaseModConst_uniformlyLocalSum`, and `Papers.arxiv_2408_12886.exists_uniformlyLocalSystem_sum` in [`UniformlyLocal.lean`](Papers/arxiv_2408_12886/UniformlyLocal.lean).
- **Conserved quantity dimensions** (`example: 1`, `example: 2`): `Papers.arxiv_2408_12886.finrank_multiSpeciesConserved` and `Papers.arxiv_2408_12886.annihilationCreationConservedEquiv` in [`Interactions.lean`](Papers/arxiv_2408_12886/Interactions.lean).
- **Main classification theorem** (`thm: main`, `thm: 1`): `Papers.arxiv_2408_12886.exists_conservedQuantity_of_isTransitionInvariant` in [`TransitionStructure.lean`](Papers/arxiv_2408_12886/TransitionStructure.lean).
- **Cohomological isomorphism** (`cor: main`, `cor: intro`): `Papers.arxiv_2408_12886.conservedQuantitiesIsoUniformCohomology`, along with concrete instantiations `finrank_uniformZerothCohomology_multiSpeciesExclusion` and `finrank_uniformZerothCohomology_annihilationCreation` on $(\mathbb{Z}, E_1)$ in [`Cohomology.lean`](Papers/arxiv_2408_12886/Cohomology.lean).
