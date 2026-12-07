# Expected Value and a Cayley–Menger Type Formula for the Generalized Earth Mover's Distance

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Author**: William Q. Erickson
- **Title**: *Expected value and a Cayley–Menger type formula for the generalized earth mover's distance*
- **Reference**: *Algebraic Statistics* **16** (2025), no. 1, 55–75, DOI `10.2140/astat.2025.16.55` (`arXiv:2406.07972v2`)

## Source & Attribution

- **Title**: *Expected value and a Cayley-Menger type formula for the generalized earth mover's distance*
- **Author(s)**: William Q. Erickson
- **Copyright**: Copyright © 2024 William Q. Erickson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07972 (`arXiv:2406.07972v2`); DOI: https://doi.org/10.2140/astat.2025.16.55; Alg. Stat. 16 (2025) 55-75
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and worked examples of `arXiv:2406.07972v2` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or open-conjecture hypotheses.

- The standard $n$-simplex $\mathcal{P}_n \subset \mathbb{R}^{n+1}$ is modeled directly on `EuclideanSpace ℝ (Fin (n + 1))` (`ProbabilityTheory.probSimplex`), bridged to `PMF (Fin (n + 1))` and `Convexity.StdSimplex ℝ (Fin (n + 1))`.
- Multi-dimensional Monge (submodular) cost arrays and comonotonic multi-marginal couplings (`GREEDY_d`) are proved from first principles via `TauCeti.IsSubmodular` and `TauCeti.FiniteMultiCoupling.monotone` (`PaperLib.MeasureTheory.OptimalTransport.MongeCoupling`).
- The uniform distribution on $\mathcal{P}_n$ is modeled via the flat Dirichlet measure `TauCeti.Probability.dirichletMeasure (fun _ : Fin (n + 1) ↦ 1)` (`ProbabilityTheory.flatDirichletMeasure`), verified to have constant Lebesgue density $n!$ on every coordinate chart of the simplex.

## Section-to-Module Mapping

| Paper Section | Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 2.1, Section 3.2, Proposition 3.4 | `Papers/arxiv_2406_07972/DispersionAndSimplex.lean` | Standard simplex `probSimplex`, cumulative coordinates `cumulDist` and slices `cumulSlice`, median sign `medianSign`, Lee weight `leeWeight`, Proposition 3.1 (`l1Dispersion_eq_sum_orderStatistic_sub`), Proposition 3.3 (`l1Dispersion_eq_sum_medianSign_mul`, `l1Dispersion_eq_sum_leeWeight_mul_orderStatDiff`, `l1Dispersion_fin_eq_sum_leeWeight_card_gt`), and Proposition 3.4 (`isSubmodular_gridCostArray`, `l1Dispersion_int_update_add_one_sub`) |
| Section 3.1, Remark 3.2, Section 3.3 | `Papers/arxiv_2406_07972/GeneralizedEMD.lean` | Multi-marginal transport plans `IsTransportPlan`, linear-programming objective `transportPlanCost` and `genEMD`, `GREEDY_d` interval plan `greedyPlan` and optimality `isLeast_transportPlanCost_greedyPlan`, Remark 3.2 (`equalizedDist_mem_probSimplex_and_repl`, `isLeast_sum_pair_genEMD`), and Proposition 3.6 (`genEMD_eq_sum_l1Dispersion`) |
| Section 2.2, Section 4 | `Papers/arxiv_2406_07972/ExpectedValue.lean` | Flat Dirichlet law `flatDirichletMeasure`, beta cumulative marginals `map_cumulDist_dirichletMeasure` and `map_cumulDist_flatDirichletMeasure`, Lemma 4.1 (`cumulBetaPoly`, `degree_cumulBetaPoly`, `cdf_map_cumulDist_flatDirichletMeasure`), order-statistic CDF `cdf_map_cumulOrderStat_pi_flatDirichletMeasure`, and Theorem 4.2 (`integral_genEMD_pi_flatDirichletMeasure`, `degree_expectedEMDIntegrandPoly_le`) |
| Section 5 | `Papers/arxiv_2406_07972/CayleyMenger.lean` | Pairwise distance `pairEMD_eq_sum_abs_sub`, $d = 3$ Heron / semiperimeter formula `genEMD_fin_three_eq_half_sum`, obstruction polynomial `obstructionPoly` and `eval_one_derivative_obstructionPoly`, Theorem 5.1 (`genEMD_eq_cayleyMenger`), Proposition 5.2 (`eval_one_iterate_derivative_obstructionPoly_nonneg`, `eval_one_iterate_derivative_obstructionPoly_eq_zero_iff`), Corollary 5.3 (`sum_pairEMD_div_le_genEMD`, `genEMD_eq_sum_pairEMD_div_iff`), Example 5.4 (`ericksonExampleTuple`), and non-constant $d = 4$ equality witness (`fourTupleEdgeExact`) |
| Umbrella | `Papers/arxiv_2406_07972.lean` | Re-exports all four modules of the formalization |
