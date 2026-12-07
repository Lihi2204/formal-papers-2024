# Dynamic Pricing Algorithms for Online Set Cover

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Dynamic Pricing Algorithms for Online Set Cover* (`arXiv:2409.15094`) by Max Bender, Aum Desai, Jialin He, Oliver Thompson, and Pramithas Upreti. Every definition, lemma, and theorem in the compiled paper is formalized unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Dynamic Pricing Algorithms for Online Set Cover*
- **Author(s)**: Max Bender, Aum Desai, Jialin He, Oliver Thompson, Pramithas Upreti
- **Copyright**: Copyright © 2024 Max Bender, Aum Desai, Jialin He, Oliver Thompson, Pramithas Upreti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.15094 (`arXiv:2409.15094v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

In the Online Set Cover (OSC) problem, a universe $X$ and a finite family of weighted sets $\mathcal{S} \subset \mathcal{P}(X)$ with costs $c_S \ge 0$ are given, and elements arrive online; each uncovered arrival must be irrevocably covered by purchasing a set in $\mathcal{S}_\eta = \{S \in \mathcal{S} \mid \eta \in S\}$. In the Dynamic Pricing Set Cover (DPSC) model, the algorithm instead posts nonnegative surcharges $\rho(S) \ge 0$ prior to each arrival (giving total prices $\pi(S) = c_S + \rho(S)$), and greedy clients purchase a minimum-price set covering their requested element.

This formalization covers 100% of the compiled mathematical content of `arXiv:2409.15094`:

1. **Section 2 (`Greedy.lean`)**: Shows that every greedy algorithm (equivalently, greedy client responses to uniformly zero surcharges) has unbounded competitive ratio already on frequency-2 instances, with exact linear lower bound $n / (1 + \varepsilon)$.
2. **Section 3 (`PathPrice.lean`)**: Formalizes preference graphs (`Mathlib.Combinatorics.Digraph.Basic`), monotonicity (`Cslib.Foundations.Relation.Defs` `Relation.Acyclic`), the iterative `NextPath` and `PathPrice` algorithms, the longest-path invariant, mimicking correctness, and the full equivalence *priceable $\iff$ monotone*.
3. **Section 4 & Section 1.3 (`PrimalDual.lean`)**: Formalizes the Primal-Dual by Frequency algorithm (Buchbinder–Naor 2009), proves its $f$-competitiveness unconditionally via weak LP duality, proves it is monotone and hence priceable via `PathPrice`, proves the deterministic lower bound $f$ on the binary instance $\{1, \dots, 2^k - 1\}$ (Alon et al. 2003), and deduces that `primalDualDynamicPricing` is an optimal $f$-competitive dynamic pricing algorithm.

## Module Map & Results Correspondence

All declarations live in `namespace Papers.arxiv_2409_15094` and are re-exported by [Papers/arxiv_2409_15094.lean](Papers/arxiv_2409_15094/).

| Source item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| §1.1 Problem Statement (OSC / DPSC) | `Defs.lean` | `OSCInstance`, `OSCInstance.frequency`, `OSCInstance.optCost`, `OnlineAlgorithm`, `DynamicPricingAlgorithm`, `DynamicPricingAlgorithm.IsGreedyClient`, `Mimics` |
| Theorem 1 (§1.3, L158–160) | `PrimalDual.lean` | `theorem_main_theta_f_competitive` |
| §2 GREEDY & zero-surcharge equiv. (L166) | `Greedy.lean` | `OnlineAlgorithm.IsGreedy`, `zeroSurchargePricing`, `OnlineAlgorithm.isGreedy_iff_isGreedyClient_zeroSurcharge`, `greedyAlgorithm` |
| Lemma 1 (§2, L210–222) | `Greedy.lean` | `greedyHardInstance`, `greedy_linear_lower_bound`, `lemma_greedy_unbounded_competitive_ratio` |
| Definition 1: Preference Graph (§3, L230–232) | `Defs.lean` | `AssignmentScheme`, `preferenceGraph` |
| Definition 2: Monotonicity (§3, L236–238) | `Defs.lean` | `AssignmentScheme.IsMonotone`, `OnlineAlgorithm.IsMonotone` |
| Lemma 2 (§3, L241–247) | `PathPrice.lean` | `lemma_pricing_implies_monotone`, `lemma_pricing_with_tiebreak_implies_monotone`, `OnlineAlgorithm.isMonotone_of_isPriceable` |
| Definition 3: `NextPath` (§3, L258–261) | `PathPrice.lean` | `pathScore`, `IsNextPath`, `nextPath`, `nextPath_spec` |
| Definition 4: `PathPrice` (§3, L265–287) | `PathPrice.lean` | `updateLengths`, `deletePathEdges`, `pathPriceLoop`, `pathPriceLength`, `pathPriceSurcharge`, `pathPriceDynamicPricing` |
| Lemma 3 (§3, L292–309) | `PathPrice.lean` | `lemma_pathPrice_length_of_incident`, `lemma_pathPrice_longestPath` |
| Lemma 4 (§3, L313–336) | `PathPrice.lean` | `lemma_pathPrice_edge_lt`, `lemma_pathPrice_mimics`, `pathPriceDynamicPricing_mimicsAlg` |
| Theorem 2 (§3, L340–350) | `PathPrice.lean` | `theorem_priceable_iff_monotone` |
| Definition 5: Primal-Dual by Frequency (§4, L355–367) | `PrimalDual.lean` | `dualSetSum`, `dualSlack`, `primalDualState`, `primalDualAlgorithm`, `primalDual_isCompetitive` |
| Lemma 5 (§4, L371–384) | `PrimalDual.lean` | `lemma_primalDual_monotone`, `lemma_primalDual_monotone_and_priceable` |
| Lemma 6 (§4, L388–396) | `PrimalDual.lean` | `binaryLowerBoundInstance`, `lemma_det_lower_bound_witness`, `lemma_det_lower_bound` |
| Theorem 3 (§4, L399–404) | `PrimalDual.lean` | `primalDualDynamicPricing`, `primalDualDynamicPricing_isCompetitive`, `theorem_f_competitive_dynamic_pricing_optimal` |
| Non-vacuity & sharpness witnesses | `PrimalDual.lean` | `nonvacuity_nontrivial_osc_instance`, `witness_non_monotone_not_priceable` |

## Upstream Reuse

- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`) for preference graphs and edge-deleted subgraphs in `PathPrice`.
- `Cslib.Foundations.Relation.Defs` (`Relation.Acyclic`) and `Cslib.Foundations.Relation.Basic` (`Relation.acyclic_le`) for digraph acyclicity and subgraph preservation.
- `CslibFrontier.Foundations.Relation.Acyclic` for cycle-free equivalence of `Relation.Acyclic`.
- `Mathlib.Data.Finsupp.Defs` and `Mathlib.Data.Finsupp.Basic` for finitely supported dual variables $y_\eta$ in Primal-Dual by Frequency (allowing arbitrary universe types $X$ without requiring `[Fintype X]`).

## Formalization Notes

- **Standing OSC hypotheses**: `OSCInstance` records nonnegative set costs (`∀ i, 0 ≤ cost i`) and coverability (`∀ η, ∃ i, η ∈ sets i`), which are standard standing assumptions of the Online Set Cover problem and Primal-Dual analysis. Competitive ratio upper bounds are expressed multiplicatively as `alg.algCost reqs ≤ c * I.optCost reqs` to avoid `0 / 0` edge cases, with explicit division corollaries (`OnlineAlgorithm.IsCompetitive.div_le`) whenever `0 < I.optCost reqs` and strictly positive `optCost` verified on all lower-bound instances.
- **Simple-digraph convention in `preferenceGraph`**: Following standard loopless digraph convention and the proof of Lemma 4 (`main.tex` line 333, where an edge goes from every other covering set in $\{S_2, \dots, S_n\}$ to the chosen set $S_1$), `preferenceGraph` includes `S ≠ T` so chosen sets do not create trivial self-loops `(T, T)`. Furthermore, assignment schemes at history `hist` are taken over currently uncovered elements (`alg.uncovered hist`), since already-covered arrivals trigger no purchase in either OSC or DPSC.
- **Unambiguous mimicking and tie-breaking**: `Mimics π A` requires `A.assign η` to be the strict unique minimizer of `π` over $\mathcal{S}_\eta$ for every active element $\eta$, ensuring that every greedy client (regardless of tie-breaking rule) reproduces `A`'s choices (`DynamicPricingAlgorithm.runPurchased_eq_of_mimicsAlg`). `PathPrice` satisfies this strict inequality on every edge (`lemma_pathPrice_edge_lt`), and we also include `lemma_pricing_with_tiebreak_implies_monotone` for fixed linear-order tie-breaking (used directly in Lemma 5 for Primal-Dual). (Note that in the proof of Lemma 2 at `main.tex:246`, the displayed strict inequalities $\pi(S_i) < \pi(S_{i+1})$ are written in the reversed direction from `main.tex:252` and Lemma 4's $\pi(S_u) > \pi(S_v)$; the strict monotonicity conclusion of Lemma 2 holds identically.)
- **Edge-count lengths and isolated vertices in `PathPrice`**: Following the pseudocode of `PathPrice` (`main.tex:279,281`, initializing the final vertex of a maximal path to `0` and incrementing by `1` per preceding edge) and the proof of Lemma 3 (`main.tex:304,308`), `longestPathLen G v` counts the maximum number of edges in a directed path starting at `v`. Every vertex incident to at least one edge receives `pathPriceLength G hA v = some (longestPathLen G v)` (`lemma_pathPrice_length_of_incident`), while isolated vertices remain `none` (`NaN`) and evaluate to `0 = longestPathLen G v` via `.getD 0` (`lemma_pathPrice_longestPath`).
- **Unconditional Primal-Dual competitiveness**: While `main.tex:369` cites Buchbinder–Naor (2009) for the $f$-competitiveness of Primal-Dual by Frequency, `primalDual_isCompetitive` provides a complete self-contained weak-duality proof directly under standard Lean axioms.
