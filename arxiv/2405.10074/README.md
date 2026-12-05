# Planning and Optimizing Transit Lines (`arXiv:2405.10074v1`)

## Formalization Notes

None. All formalized definitions and mathematical statements match `arXiv:2405.10074v1`; see `## Formalization Notes`.

## Source & Attribution

- **Title**: *Planning and Optimizing Transit Lines*
- **Author(s)**: Marie Schmidt, Anita Schöbel
- **Copyright**: Copyright © 2024 Marie Schmidt, Anita Schöbel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.10074 (`arXiv:2405.10074v1`, submitted May 16, 2024); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all formalizable mathematical models, optimization formulations, structural theorems, aggregation hierarchies, routing and demand-uncertainty paradoxes, robust/stochastic bounds, and algorithmic/parametric extensions in Marie Schmidt and Anita Schöbel, *Planning and Optimizing Transit Lines* (`arXiv:2405.10074v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and zero custom axioms.

- **Covered sections**: Sections 2, 3, 4, and 5 of `arXiv:2405.10074v1` (with concrete network and corridor witnesses).
- **Expository sections**: Section 1 (Introduction) and Section 6 (Outlook and further research) contain prose discussion and motivation without formal mathematical statements.
- **Reusable mathematical prerequisites**: General directed walk incidence/excess lemmas (`TauCeti.Combinatorics.Network.*`), Bertsimas–Sim budgeted uncertainty polytopes (`PaperLib.Optimization.BudgetedUncertainty.Basic`), and scalar partial minimization (`PaperLib.Optimization.Combinatorial.ScalarPartialMin`).

## Section-to-Module Mapping

| Preprint Section | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Umbrella export | `Papers.arxiv_2405_10074` | Public re-export of all six submodules |
| Section 2.1 | `Papers.arxiv_2405_10074.Defs` | PTNs, directed transit lines, line pools, active line plans, `LineConcept` equivalence (`lineConceptEquivFreq`), OD matrices, 4-station corridor witness |
| Sections 2.2–2.5 | `Papers.arxiv_2405_10074.CostAndFrequencies` | Basic cost model (`IsFrequencyFeasible`, `IsCostOptimal`, `minVehicleLowerBound`), shortest walks & detour-bounded pools, system frequencies & regular headways (`regularSchedule_sync_iff`), fixed/variable/arc-additive costs, fleet size, direct coverage, revenue, profit, comfort |
| Sections 3.1–3.2 | `Papers.arxiv_2405_10074.AggregationAndCapacity` | Change-and-Go Network (`CGNVertex`, `CGNArc`), Event-Activity Network (`EANVertex`, `EANWalkArc`), PTN/CGN/EAN projections, link/line/trip capacity hierarchy & implications, strict separation examples (`figCapacity_*`) |
| Sections 3.3–3.5 | `Papers.arxiv_2405_10074.TravelTimeAndRouting` | Frequency-based expected transfer/adaption time & binary linearization, multi-commodity OD flows (`IsODFlow`, `multiCommodity_totalExcess`), bilevel-to-single-level equivalence, Chriqui–Robillard common-lines hyperpath strategy, shortest-path capacity paradox, all-or-nothing & binary logit mode choice |
| Section 4 (4.1–4.3) | `Papers.arxiv_2405_10074.Uncertainty` | Strict/two-stage robust & stochastic objectives, box & `Γ`-budgeted uncertainty sets, Wardrop user equilibrium & Braess demand paradox (`braess_equilibrium_demand_paradox`), link-failure zero-sum game & minimax duality (`saddlePoint_isMinimaxOptimal`, `linkFailureGame_saddlePoint_witness`), schedule buffers, Markov travel-time reliability, load dispersion |
| Section 5 (5.1–5.4) | `Papers.arxiv_2405_10074.Extensions` | Skip-stop stop merging, station trichotomy & direct-vs.-1-transfer dichotomy, seasonal & multi-period consistency (`IsMultiPeriodConsistent`), eigenmodel finite-step convergence (`exists_fixedPoint_le_card_of_strict_descent`), Mohring's square-root formula (`mohringCost_ge_sqrt`, `mohringCost_eq_sqrt_at_opt`, `mohringCost_unique_minimizer`), end-to-end joint corridor theorem (`corridor_end_to_end_joint_witness`) |
