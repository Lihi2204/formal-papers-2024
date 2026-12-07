# Joint Order Selection, Allocation, Batching and Picking for Large Scale Warehouses

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The note below records the algorithmic repair applied while translating `arXiv:2401.04563` into
Lean 4.

### 1. Duplicate-Article Selection in Algorithm 1 (`best_order`)

- **Source location**: `sections/greedyalgorithm.tex`, Section 4, Algorithm 1, `best_order`
  (`I_a ← {i ∈ I | art(i) = a}`, `s ← s ∪ {i'}`).
- **Note**: `best_order` filters the remaining warehouse inventory `I` without excluding items `s`
  already chosen earlier inside the `for a ∈ o` loop for the same order `o`. Because Section 3
  explicitly permits an order to contain duplicate articles, the inner loop can select the same
  physical item `i'` multiple times; taking the set union `s ← s ∪ {i'}` then produces `|s| < |o|`,
  violating article-multiset conservation.
- **Formalized counterexample & repair** (`Papers/arxiv_2401_04563/Errata.lean`,
  `Papers/arxiv_2401_04563/DGA.lean`):
  - On `Papers.arxiv_2401_04563.erratum2aWarehouse` (`orderArticles 0 = {0, 0}`, two copies of
    article `0` at items `0` and `1`), `Papers.arxiv_2401_04563.erratum2a_bestOrderLiteral_card_one`
    proves `bestOrderLiteral erratum2aWarehouse {0} ∅ {0, 1} = some (0, {0})` with `s.card = 1`,
    failing article-multiset equality.
  - Replacing `avail` by `avail \ s` in `Papers.arxiv_2401_04563.bestItemForArticle` /
    `Papers.arxiv_2401_04563.bestOrder` restores conservation
    (`Papers.arxiv_2401_04563.erratum2a_bestOrder_repaired`, yielding `s.card = 2`).

## Source & Attribution

- **Title**: *Joint Order Selection, Allocation, Batching and Picking for Large Scale Warehouses*
- **Authors**: Giorgio Abelli, Maximilian Katzmann, Imran Khan, Olaf Maurer, Julius Pätzold,
  Paweł Pszona, Jan-David Salchow (Zalando SE, Berlin, Germany; `arXiv:2401.04563v2`).
- **Copyright**: Copyright © 2024–2025 the authors (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2401.04563> (`arXiv:2401.04563v2`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source material is provided "as-is" without warranties of any
  kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications & Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2401_04563/*.lean`,
  together with `README.md`, are an AI-generated formalization adapted from the source preprint
  (translating and formalizing the mathematical problem formulation, warehouse grid model,
  algorithms, optimality and complexity proofs, and counterexample witnesses into Lean 4). No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers all formal definitions, algorithms, and mathematical
  claims in the compiled source archive (stopping before `\end{document}` and
  ignoring `%`-commented tables):
  - Problem formulation (`JOSABPP`, constraints (2)–(8), `totalCost`, `pcpi`).
  - Section 5 three-cross-aisle warehouse distance metric, metricity verification, round-trip tour
    lower bounds, concrete multi-zone (`sampleGridJosabpp`) and order-selection gap
    (`orderSelectionGapJosabpp`) witnesses.
  - Existence of cost-optimal and `pcpi`-optimal feasible plans on finite warehouses, monotonicity
    in `itemGoal`, and the strict separation between order-selection JOSABPP and all-orders
    batching.
  - Complete formalization and feasibility soundness of `DGA` (Algorithm 1) and parameterized `RDGA`
    (`rdgaGreedy` and `rdgaFast`).
  - Non-asymptotic and `Asymptotics.IsBigO` worst-case complexity upper bounds (`O(|I|^3 (|I| + |Z|))`
    for `DGA`, `O(|I|^2 (|I| + |Z|))` for `rdgaGreedy`, and `O(|I| (|I| + |Z|))` for `rdgaFast`)
    together with the matching `Ω(n^4)` and `Ω(n^3)` tightness lower-bound witness family
    `gridCounterexample` confirming the paper's `O(n^4)` and `O(|I|^3)` bounds.
  - Counterexample witness and repaired `best_order` formulation for duplicate-article selection in
    Algorithm 1 (see `## Formalization Notes`).
- **Computational experiments boundary**: The empirical Python benchmark tables (`Tables 2–5` in
  `sections/experiments.tex` over the 15 synthetic instances `small-0` through `large-4` and the
  external repository `zalandoresearch/batching-benchmarks`) are empirical runtime measurements not
  re-executed inside Lean; the structural optimization benefit of order selection demonstrated in
  Section 5 is formalized mathematically via `Papers.arxiv_2401_04563.orderSelectionGapJosabpp` and
  `Papers.arxiv_2401_04563.exists_strict_orderSelection_gain`.

## Module Overview

| Module | Source Correspondence | Main Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2401_04563.Defs` | `sections/problemdefinition.tex` (Defs. 1–2, Table 1) | `WarehouseLocation`, `Warehouse`, `Josabpp`, `picklistCost`, `totalCost`, `pcpi`, `IsFeasiblePlan`, `IsFeasiblePlanLiteralLoc`, `IsAllOrdersFeasiblePlan` |
| `Papers.arxiv_2401_04563.GridLayout` | `sections/experiments.tex` (Section 5 layout & gap study) | `crossAisleDist`, `threeCrossAisleDist`, `threeCrossAisleWarehouse`, metricity proof, `picklistCost_ge_roundTrip_of_mem`, `sampleGridJosabpp`, `orderSelectionGapJosabpp` |
| `Papers.arxiv_2401_04563.Optimality` | `sections/problemdefinition.tex`, `sections/experiments.tex` | `normalizePlan`, finite plan encoding, `exists_optimal_josabpp`, `exists_optimal_pcpi_josabpp`, `optimal_cost_le_of_itemGoal_le`, `orderSelection_le_allOrders_optimalCost`, `exists_strict_orderSelection_gain` |
| `Papers.arxiv_2401_04563.DGA` | `sections/greedyalgorithm.tex` (Algorithm 1) | `aisleRackRel`, `computePicklists`, `bestOrder`, `bestOrderLiteral`, `dga`, `dgaDistEvals`, `dgaSteps`, `dga_feasible` |
| `Papers.arxiv_2401_04563.RDGA` | `sections/greedyalgorithm.tex` (Section 4, RDGA) | `firstOrderSelector`, `fastItemForArticle`, `fastAllocOrderItems`, `selBatchRun`, `rdgaGreedy`, `rdgaGreedy_feasible`, `rdgaFast`, `rdgaFast_feasible` |
| `Papers.arxiv_2401_04563.Complexity` | `sections/greedyalgorithm.tex` (Lemma 4.1, Section 4) | `dgaSteps_le`, `dgaSteps_isBigO`, `dgaSteps_isBigO_pow_four`, `rdgaGreedySteps_le`, `rdgaFastSteps_le`, `rdgaFastSteps_isBigO_pow_two`, `gridCounterexample`, `not_dgaDistEvals_cubic`, `not_rdgaGreedyDistEvals_quadratic` |
| `Papers.arxiv_2401_04563.Errata` | `sections/problemdefinition.tex`, `sections/greedyalgorithm.tex` | Counterexample and repair for Algorithm 1 duplicate-article selection, Table 1 `+∞` zone-equivalence (`bestItemForArticleLiteral_eq_bestItemForArticle`), and tightness theorems |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2401_04563.Errata
```
