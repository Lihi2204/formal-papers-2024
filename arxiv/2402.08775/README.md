# Almost Tight Bounds for Online Hypergraph Matching (`arXiv:2402.08775`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Thorben Tröbst and Rajan Udwani, *Almost Tight Bounds for Online Hypergraph Matching* (`arXiv:2402.08775`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2402_08775` across the modules under `Papers/arxiv_2402_08775/`.

## Source & Attribution

- **Title**: *Almost Tight Bounds for Online Hypergraph Matching*
- **Author(s)**: Thorben Tröbst, Rajan Udwani
- **Copyright**: Copyright © 2024 Thorben Tröbst, Rajan Udwani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08775 (`arXiv:2402.08775v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Layout

All compiled theorems, algorithms, lemmas, claims, and model equivalences in `main.tex` are formalized without `sorry` under standard Lean axioms:

- `Papers/arxiv_2402_08775/Defs.lean`: Core definitions for asymptotic `o(1)` error terms (`AsymptoticError`), rank-`k` and `k`-uniform hypergraph arrival sequences (`IsRankK`, `IsKUniform`), integral matchings and offline optima (`IsEdgeMatching`, `optMatchingSize`), deterministic and general probability-space randomized online algorithms (`DetAlg`, `RandAlg`, with discrete `PMF` embedding `RandAlg.ofPMF`), fractional matching LP (`IsFractionalMatching`, `fracMatchingVal`, `optFracMatchingVal`), fractional online algorithms and derandomization (`DetFracAlg`, `RandFracAlg`, `IsRandFracCompetitive.derandomize`), and weighted free-disposal online algorithms (`DetWeightedFreeDisposalAlg`, `IsWeightedFracCompetitive`).
- `Papers/arxiv_2402_08775/VertexArrival.lean`: Vertex-arrival model (`VertexArrivalDetAlg`, `IsVertexRankK`, `optVertexMatchingSize`, `IsVertexDetRankCompetitive`) and both directions of the competitive-ratio equivalence with the edge-arrival model (`IsVertexDetRankCompetitive.toEdgeArrival`, `IsDetRankCompetitive.toVertexArrival`).
- `Papers/arxiv_2402_08775/Integral.lean`: Greedy algorithm (`greedyAlg`), the `1 / k` folklore theorem (`folklore_integral_matching`), Yao's minimax principle (`yao_principle`), and the generic `PhaseFamily` adversarial distribution framework (`PhaseFamily.optMatchingSize_arrivals`, `PhaseFamily.expectedDetSize_le`, `PhaseFamily.not_isRandCompetitive_of_ge`).
- `Papers/arxiv_2402_08775/IntegralGadgets.lean`: Explicit constructions of the warm-up gadget `G_k` (`gadgetG`, `thm_four_over_k`, `thm_four_over_k_asymptotic`) and the recursive gadget `H_k` (`gadgetH`, `thm_two_over_k`, `thm_two_over_k_asymptotic`).
- `Papers/arxiv_2402_08775/FractionalLower.lean`: Algorithm 1 (`waterFillingAlg`), illustrative Scenarios `(i)` and `(ii)` (`wfStep_scenario_i`, `wfStep_scenario_ii`), primal-dual analysis (`wf_dual_sum_eq_alg`, `wf_dual_edge_ge`), and the `(1 - o(1)) / ln k` competitive ratio (`waterFillingAlg_competitive_exact`, `thm_frac_lb`).
- `Papers/arxiv_2402_08775/FractionalUpperAdv.lean` & `Papers/arxiv_2402_08775/FractionalUpper.lean`: Adaptive fractional adversary (`advRun_ratio_bound`), the matching `(1 + o(1)) / ln k` upper bound (`thm_frac_ub`), and compiling counterexamples to two intermediate proof-sketch inequalities (`sketch_min_ratio_counterexample`, `sketch_y_Estar_bound_counterexample`).
- `Papers/arxiv_2402_08775/EdgeWeightsGrid.lean`, `Papers/arxiv_2402_08775/EdgeWeightsDual.lean`, & `Papers/arxiv_2402_08775/EdgeWeights.lean`: Algorithm 2 (`weightedWaterFillingAlg`), validity (`weightedWaterFillingAlg_isValid`), continuous dual Claim (`weighted_primal_dual_claim`), high-water-mark primal-dual analysis (`weightedWaterFillingAlg_competitive_exact`), the `(1 - o(1)) / ln k` weighted competitive ratio (`thm_edge_weights`), and a compiling counterexample to the literal `≤ 1` stopping threshold printed in Algorithm 2 (`weighted_wf_literal_threshold_counterexample`).
- `Papers/arxiv_2402_08775/NonVacuity.lean`: Unconditional intended-domain joint-hypothesis witnesses for core predicates, algorithms, continuous probability spaces, and theorems.

Upstream libraries reused include `Mathlib` (`PMF`, `Finset`, `Real.log`, `Real.rpow`, `intervalIntegral`, `MeasureTheory`, `Infinite.natEmbedding`) and `Cslib` (`Cslib.Probability.PMF.uniformOfFintype`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2402_08775.*`) | Notes |
| :--- | :--- | :--- |
| Section 2, Model & Vertex-arrival equivalence (`main.tex:120-125`) | `VertexArrivalDetAlg`, `IsVertexDetRankCompetitive.toEdgeArrival`, `IsDetRankCompetitive.toVertexArrival` | Both directions proved unconditionally |
| Section 2, Fractional LP (`main.tex:127-136`) | `IsFractionalMatching`, `fracMatchingVal`, `optFracMatchingVal`, `DetFracAlg`, `RandFracAlg` | Faithful LP relaxation, general probability-space randomization, and online clamping |
| Section 3, Theorem 1 (Folklore, `main.tex:151-154`) | `greedyAlg`, `greedyAlg_isDetRankCompetitive`, `folklore_integral_matching` | Both `1 / k` lower bound and deterministic tightness |
| Section 3, Lemma 1 `lem:yao` (`main.tex:167-172`) | `yao_principle`, `exists_expectedMatchingSize_le` | Proved via Bochner integration over general probability spaces |
| Section 3, Theorem 2 `thm:4_over_k` (`main.tex:180-184`) | `gadgetG`, `thm_four_over_k`, `thm_four_over_k_asymptotic` | Proved for all `k ≥ 2` and every `c ≥ 4 / k` |
| Section 1 / 3, Informal Theorem (`main.tex:109-111`) & Theorem 3 (`main.tex:290-294`) | `gadgetH`, `thm_two_over_k`, `thm_two_over_k_asymptotic` | Proved for all `k ≥ 2` and every `c ≥ 2 / k` |
| Section 4, Algorithm 1 `alg:water_filling` & Scenarios `(i)`/`(ii)` (`main.tex:330-346`) | `waterFillingAlg`, `wfStep_continuous_spec`, `wfStep_scenario_i`, `wfStep_scenario_ii` | Exact closed-form continuous water-filling step |
| Section 1 / 4, Theorem 4 `thm:frac_lb` (`main.tex:350-353`, Eqs. `(1)`–`(2)` at `359-360`) & Informal Theorem (`main.tex:115-117`) | `wf_dual_sum_eq_alg`, `wf_dual_edge_ge`, `waterFillingAlg_competitive_exact`, `thm_frac_lb` | Exact ratio `(1 - 1 / ln k) / (ln k + ln(ln k))` for `k ≥ 3` |
| Section 4, Fractional derandomization (`main.tex:587-590`) | `derandomizeFracAlg`, `IsRandFracCompetitive.derandomize` | Expectation of randomized fractional algorithm |
| Section 1 / 4, Theorem 5 `thm:frac_ub` (`main.tex:441-446`) & Informal Theorem (`main.tex:115-117`) | `advRun_ratio_bound`, `thm_frac_ub` | Proved via repaired adaptive adversary (see Formalization Notes) |
| Section 5, Algorithm 2 `alg:weighted_wf` (`main.tex:648-664`) | `weightedWaterFillingAlg`, `weightedWaterFillingAlg_isValid` | Repaired `< w_e` stopping threshold & coordinated minimal disposal (see Formalization Notes) |
| Section 5, Continuous dual Claim (`main.tex:707-713`) | `weighted_primal_dual_claim` | Formalized directly with Mathlib `intervalIntegral` |
| Section 5, Theorem 6 `thm:edge_weights` (`main.tex:667-673`) | `weightedWaterFillingAlg_competitive_exact`, `thm_edge_weights` | Exact ratio `(1 - 2 / k) * (1 - 1 / ln k) / (ln k + ln(ln k))` for `k ≥ 3` |

## Formalization Notes

Every main theorem of `arXiv:2402.08775` holds as stated and is proved unconditionally under standard Lean axioms. During formalization, three intermediate inequalities or pseudocode details in proof sketches of `main.tex` (`arXiv:2402.08775`) required refinement to complete full machine-checked proofs:

1. **Small-`m` floor ratio in the proof sketch of Theorem `thm:frac_ub` (`main.tex:622-623`, `arXiv:2402.08775`).**
   The proof sketch writes
   $$\min_{m \ge 1} \frac{l}{\lfloor l m / \lfloor m / (1 + \delta) \rfloor \rfloor} \ge \frac{1}{1 + \delta - 1/l}.$$
   When `m` is small, the inner floor $\lfloor m / (1 + \delta) \rfloor$ can shrink by more than a factor of $1 + \delta$: for `l = 3`, `m = 2`, and `δ = 1 / 2`, we have $\lfloor m / (1 + \delta) \rfloor = 1$ and $l / \lfloor l m / 1 \rfloor = 3 / 6 = 1 / 2 < 6 / 7 = 1 / (1 + \delta - 1 / l)$. This counterexample is proved in `Papers.arxiv_2402_08775.sketch_min_ratio_counterexample`. Stopping the adaptive adversary at edge-size threshold `M = d ^ 2` (with `δ = 1 / d`, `l = d ^ 2`) avoids small-`m` floor distortion and yields `thm_frac_ub` with explicit `o(1)` error `ubError`.

2. **Edge-selection bound `y(E^\star) ≤ l` in the proof sketch of Theorem `thm:frac_ub` (`main.tex:604, 626-628`, `arXiv:2402.08775`).**
   In Step 4 (`main.tex:604`), selecting the `l` edges of the current round maximizing single-round fractional weight `y(e)` alone does not guarantee that the union of selected sets $E^\star$ across rounds satisfies $y(E^\star) \le l$, because earlier-round edges in $E^\star$ can have their mass concentrated on vertices that are dropped in later rounds. A concrete 7-edge valid fractional matching with `l = 3`, `m₁ = 6`, `m₂ = 4` attaining $y(E^\star) = 399 / 100 > 3 = l$ is proved in `Papers.arxiv_2402_08775.sketch_y_Estar_bound_counterexample`. Selecting at each round the `l` blocks maximizing cumulative post-step average vertex load (via double-counting over `Finset.powersetCard`) yields a telescoping vertex-load bound bounded by `1` per vertex, proving `advRun_ratio_bound` and `thm_frac_ub` unconditionally on `k`-uniform instances (with fresh dummy vertices per edge).

3. **Stopping threshold, hypergraph disposal, and price monotonicity in Algorithm 2 (`alg:weighted_wf`, `main.tex:653-659, 719`, `arXiv:2402_08775`).**
   The `while` loop condition printed at `main.tex:653-654` compares the integrated price $\sum_{i \in e} \int_0^{w_e} (k \ln k)^{f_i(t) - 1}\,\mathrm{d}t$ against `1` rather than `w_e` (whereas the primal-dual analysis at `main.tex:686, 721, 741` uses `w_e`). Under the literal `≤ 1` condition, a single `k`-uniform hyperedge of weight $w_e = 2 \ln k$ has initial price `2 > 1` at $y = 0$, causing the loop to terminate immediately with objective `0` against $\mathrm{OPT} = 2 \ln k > 0$; this is verified in `Papers.arxiv_2402_08775.weighted_wf_literal_threshold_counterexample`. Furthermore, when $k \ge 2$, disposing a minimum-weight edge $e^-_i$ incident to one saturated vertex $i \in e$ also reduces the weight on any other vertex $i' \in e^-_i$, so independent per-vertex disposal can double-dispose a shared edge or lower fill levels $f_{i'}(t)$ at intermediate thresholds (and disposing an edge $e''$ incident to a third vertex can likewise lower the price on earlier edges, breaking the monotonicity assumption at `main.tex:719`). In `EdgeWeightsGrid.lean` and `EdgeWeightsDual.lean`, `weightedWaterFillingAlg` implements the repaired `< w_e` stopping threshold on a fine grid of step size `1 / k ^ 2`, choosing a minimal cover of saturated vertices (`IsPrivateMinCover`, guaranteeing each disposed edge has a unique private minimum-weight saturated vertex), and establishes `weightedWaterFillingAlg_competitive_exact` and `thm_edge_weights` via high-water-mark dual revenue tracking.
