# Learning Minimum Linear Arrangement of Cliques and Lines (`arXiv:2405.15963`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all definitions, algorithms, lemmas, observations, and
theorems in Julien Dallot, Maciej Pacut, Marcin Bienkowski, Darya Melnyk, and Stefan Schmid,
*Learning Minimum Linear Arrangement of Cliques and Lines* (`arXiv:2405.15963`), proved under
standard Lean axioms.

## Source & Attribution

- **Title**: *Learning Minimum Linear Arrangement of Cliques and Lines*
- **Author(s)**: Julien Dallot, Maciej Pacut, Marcin Bienkowski, Darya Melnyk, Stefan Schmid
- **Copyright**: Copyright © 2024 Julien Dallot, Maciej Pacut, Marcin Bienkowski, Darya Melnyk, Stefan Schmid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.15963 (`arXiv:2405.15963v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reuse

The formalization builds on `Mathlib` (`SimpleGraph`, `Equiv.Perm`, `PMF`, `harmonic`, `Real.log`,
`Real.logb`) and `CslibFrontier` (`CslibFrontier.DataStructure.Online.Basic`,
`CslibFrontier.DataStructure.Online.Behavioral`, `CslibFrontier.DataStructure.Online.Randomized`,
`CslibFrontier.DataStructure.ListUpdate.Basic`, `CslibFrontier.Foundations.NumberTheory.Harmonic`,
`CslibFrontier.Probability.PMF.Bool`, `CslibFrontier.Probability.PMF.Expect`).
All paper-specific declarations live in `namespace Papers.arxiv_2405_15963` and are exported via
`Papers/arxiv_2405_15963.lean`.

### Module Structure

- `Papers/arxiv_2405_15963/AuxInequalities.lean`: Harmonic-number and algebraic inequalities
  (`lem:harm_sum_for_moving_costs`, `lem:to_shorten_equations`, `lem:generic_cost_up`,
  `lem:harm_sum_for_reversing_costs`) together with boundary counterexamples and sharp repairs.
- `Papers/arxiv_2405_15963/Defs.lean`: Permutations on `Fin n`, left-of sets `L_π`, Kendall's tau
  distance (proved equal to minimum adjacent swaps), linear arrangement cost, MinLA predicate,
  connected components, contiguity, and characterization of MinLA on collections of cliques.
- `Papers/arxiv_2405_15963/LineGraphs.lean`: Collections of vertex-disjoint paths (`IsLineGraph`),
  explicit path orderings (`IsPathOrder`), unit-stretch MinLA characterization, monotonicity under
  subgraph inclusion, and endpoint characterization.
- `Papers/arxiv_2405_15963/OnlineProblem.lean`: Online MinLA problems `cliqueProblem n` and
  `lineProblem n` as `Cslib.DataStructure.Online.Problem` instances, static-optimality theorems,
  and offline lower bounds (`obs:opt_lower_bound`).
- `Papers/arxiv_2405_15963/Deterministic.lean`: Minimum-distance deterministic algorithm family and
  its `(2n - 2)`-competitiveness for cliques and lines (`thm:det-linear`).
- `Papers/arxiv_2405_15963/DetLowerBound.lean`: Adversarial `Ω(n)` competitive-ratio lower bound
  for the minimum-distance deterministic algorithm family (`thm:lb-det`).
- `Papers/arxiv_2405_15963/BlockMove.lean`: Contiguous block relocation `moveBlockTo`, exact
  Kendall's tau distance formula, biased coin PMFs, and event-probability calculus.
- `Papers/arxiv_2405_15963/RandCliques.lean`: Algorithm 1 (`randCliqueStrategy`) as a
  `BehavioralStrategy (cliqueProblem n)`, relative-order invariant (`lem:proba_left_or_right`),
  expected swap formula (`lem:expected_number_of_swaps`), moving-cost bound (`th:ub_moving_cost`),
  and `4 ln n`-competitiveness (`thm:final_comp_ratio_cliques`).
- `Papers/arxiv_2405_15963/LineRearrange.lean`: Path orientation `orientedAlong`, directed pair sets
  `pathPairs`, contiguous block rearrangement `rearrangeBlock`, canonical merged path orderings,
  and MinLA preservation on lines.
- `Papers/arxiv_2405_15963/RandLines.lean`: Algorithm 2 (`randLineStrategy`) as a
  `BehavioralStrategy (lineProblem n)`, rearranging cost decomposition, relative-order invariant,
  and orientation invariant (`lem:proba_direction`).
- `Papers/arxiv_2405_15963/RandLinesCost.lean`: Per-merge rearranging bound (`lem_merge_inequality`),
  total moving-plus-rearranging bound (`th:ub_rearranging_costs`), and `8 ln n`-competitiveness
  (together with the sharper `4 ln n` bound) for lines (`thm:final_comp_ratio_lines`).
- `Papers/arxiv_2405_15963/LowerBoundsTree.lean`: Binary-tree random input distribution
  `TreeInput q` and exact component/path-order invariants along all request prefixes.
- `Papers/arxiv_2405_15963/LowerBoundsOffline.lean`: Deterministic intervening-block Kendall
  distance lower bound, permutation-average gap identity, static offline tree schedules, and exact
  average offline cost `m (m - 1) / 4`.
- `Papers/arxiv_2405_15963/LowerBounds.lean`: Randomized `Ω(log n)` competitive-ratio lower bounds
  for both `BehavioralStrategy` and `RandStrategy` on cliques and lines for all `n ≥ 3`, plus the
  `n = 2` boundary counterexample.
- `Papers/arxiv_2405_15963/Witnesses.lean`: Non-degenerate intended-domain joint-hypothesis
  witnesses instantiating the main theorems on concrete `n = 4` clique and line instances.

## Theorem Map

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2405_15963.*`) |
| :--- | :--- |
| Theorem (`thm:det-linear`, L301–304) | `det_clique_isCompetitive`, `det_line_isCompetitive` |
| Theorem (`thm:final_comp_ratio_cliques`, L416–420) | `final_comp_ratio_cliques` |
| Lemma (`lem:proba_left_or_right`, L455–462) | `proba_left_or_right`, `proba_left_or_right_line` |
| Lemma (`lem:expected_number_of_swaps`, L496–505) | `expected_number_of_swaps` |
| Lemma (`lem:harm_sum_for_moving_costs`, L550–558) | `harm_sum_for_moving_costs` |
| Theorem (`th:ub_moving_cost`, L571–576) | `ub_moving_cost_sharp`, `ub_moving_cost` |
| Observation (`obs:opt_lower_bound`, L625–629) | `opt_lower_bound_clique`, `opt_lower_bound_line` |
| Theorem (`thm:final_comp_ratio_lines`, L735–738) | `final_comp_ratio_lines_sharp`, `final_comp_ratio_lines` |
| Lemma (`lem:to_shorten_equations`, L780–788) | `to_shorten_equations` |
| Lemma (`lem:proba_direction`, L800–807) | `proba_direction` |
| Lemma (`lem:generic_cost_up`, L873–882) | `generic_cost_up` (note below; counterexample `generic_cost_up_counterexample`) |
| Lemma (`lem_merge_inequality`, L896–907) | `merge_inequality` |
| Lemma (`lem:harm_sum_for_reversing_costs`, L931–939) | `harm_sum_for_reversing_costs_first`, `harm_sum_for_reversing_costs_second` (note below) |
| Theorem (Section 4, `th:ub_rearranging_costs`, L953–960) | `ub_rearranging_costs_sharp`, `ub_rearranging_costs` |
| Theorem (Section 5.1, randomized lower bound, L1039–1041) | `behavioral_lower_bound_cliques`, `behavioral_lower_bound_lines`, `rand_lower_bound_cliques`, `rand_lower_bound_lines` (note below; counterexample `rand_lower_bound_two_counterexample`) |
| Theorem (`thm:lb-det`, L1100–1103) | `lb_det_clique`, `lb_det_line`, `lb_det_clique_ratio`, `lb_det_line_ratio` |

## Formalization Notes

Three minor index/domain omissions in the statements of `arXiv:2405.15963` (`main.tex`) were identified during formalization; in every case the intended application in the paper satisfies the sharpened hypotheses and all downstream theorems hold in full:

1. **Nonnegativity hypothesis in `lem:generic_cost_up` (`main.tex:873-882`, `arXiv:2405.15963`)**:
   The printed statement quantifies over arbitrary `a_1, ..., a_N ∈ ℝ` without requiring `0 ≤ a_i`,
   whereas the proof multiplies `b_i ≥ 0` and uses `0 ≤ a_i`. Allowing negative weights violates the
   inequality, as witnessed by `Papers.arxiv_2405_15963.generic_cost_up_counterexample` (taking
   `N = 2`, `a = ![1, -1]`, and `b = ![1, 1]`, where the LHS equals `0` while the RHS equals `-2`).
   Adding `∀ i, 0 ≤ a i` yields the sharp repaired lemma `Papers.arxiv_2405_15963.generic_cost_up`,
   which is all that `lem_merge_inequality` requires (where `a_i` are nonnegative combinatorial
   counts).

2. **Index bounds in `lem:harm_sum_for_reversing_costs` (`main.tex:931-939`, `arXiv:2405.15963`)**:
   - In the first inequality, the outer sum is printed from `i = 1` to `N` (`∑_{i=1}^N s_i² / C(∑_{j=1}^i s_j, 2) ≤ 2 H_S`),
     so for `N = 1` and `s = ![2]` (`S = 2`), the `i = 1` term equals `s_1² / C(s_1, 2) = 4 > 3 = 2 H_2`,
     as witnessed by `Papers.arxiv_2405_15963.harm_sum_reversing_first_counterexample`. Starting
     the sum at `i = 2` (matching the application in `th:ub_rearranging_costs`) gives the repaired
     inequality `Papers.arxiv_2405_15963.harm_sum_for_reversing_costs_first`.
   - In the second inequality, the denominator sum is printed from `j = 2` to `i` rather than
     `j = 1` to `i`, which causes the `i = 2` denominator `C(s_2, 2)` to omit `s_1` and causes the
     sum to exceed `2 H_S` on `N = 2`, `s = ![10, 2]` (`S = 12`, where the literal `j = 2`
     denominator gives `s_1 s_2 / C(s_2, 2) = 20 > 2 H_12`), witnessed by
     `Papers.arxiv_2405_15963.harm_sum_reversing_second_counterexample`. Summing the denominator
     from `j = 1` to `i` yields the repaired inequality
     `Papers.arxiv_2405_15963.harm_sum_for_reversing_costs_second`.

3. **Domain bound `n ≥ 3` in the Section 5.1 randomized lower bound (`main.tex:1039-1041`, `arXiv:2405.15963`)**:
   The theorem states `c ≥ (1 / 16) · log n` without an explicit hypothesis `n ≥ 3`. For `n = 2`,
   every permutation of `Fin 2` has stretch `1` on the sole possible edge and is therefore a MinLA
   of every graph, so the lazy online strategy has cost `0` on every request sequence and is
   `(0, 0)`-competitive while `(1 / 16) · log₂ 2 = 1 / 16 > 0` and `(1 / 16) · ln 2 > 0`; this is
   formally verified by `Papers.arxiv_2405_15963.rand_lower_bound_two_counterexample`. For every
   `n ≥ 3`, the full lower bound `(1 / 16) · log₂ n ≤ c` (and hence `(1 / 16) · ln n ≤ c`) holds
   unconditionally for both `BehavioralStrategy` (`behavioral_lower_bound_cliques`,
   `behavioral_lower_bound_lines`) and `RandStrategy` (`rand_lower_bound_cliques`,
   `rand_lower_bound_lines`).
