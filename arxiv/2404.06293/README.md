# Optimal Stopping with Interdependent Values

Lean 4 formalization of Simon Mauras, Divyarthi Mohan, and Rebecca Reiffenhäuser, *Optimal Stopping with Interdependent Values* (`arXiv:2404.06293`). All definitions, algorithms, lemmas, propositions, theorems, and corollaries in the compiled source (`main.tex`) are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Optimal Stopping with Interdependent Values*
- **Author(s)**: Simon Mauras, Divyarthi Mohan, Rebecca Reiffenhäuser
- **Copyright**: Copyright © 2024 Simon Mauras, Divyarthi Mohan, Rebecca Reiffenhäuser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06293 (`arXiv:2404.06293`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2404_06293` and are exported via `Papers/arxiv_2404_06293.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2404_06293.Defs` | Signal profiles, valuations, subadditivity (Def. 1), submodularity (Def. 3), single crossing, online mechanisms, EPIC (Def. 2), critical payments, and Lemma 1. |
| `Papers.arxiv_2404_06293.ProphetHardness` | Online stopping rules, Yao's averaging lemma, `Measure.pi` independence factorization, Theorem 1 (`Ω(n)` prophet farsighted hardness), and Proposition 1 (`Ω(n)` prophet myopic general-valuation hardness). |
| `Papers.arxiv_2404_06293.ProphetMyopic` | Algorithm 1 and Theorem 2 (4-competitive prophet myopic algorithm), Corollary 1 (single-crossing EPIC prompt mechanism), Algorithm 2, Theorem 3 (8-competitive prophet myopic mechanism), and Lemma 2 (universal EPIC). |
| `Papers.arxiv_2404_06293.SecretaryCore` | Consistent agent-ID tie-breaking selector `bestBy`, uniform bijection and subset expectations, Lemma 3 (`lem:secretary_stopping` for `k ≥ 1`), and counterexample at `k = 0, t = 1`. |
| `Papers.arxiv_2404_06293.SecretaryAlgo` | Algorithm 3, shared `α_m` lower bound, Theorem 4 (finite-`n` bound), Corollary 2 counterexamples (`i > t` and weak `≥`), and repaired single-crossing EPIC proof. |
| `Papers.arxiv_2404_06293.SecretaryDummy` | Dummy-agent padding, permutation fiber decomposition, 2-bin and 3-bin hypergeometric limit theorems, and exact non-asymptotic `2e`-approximation of Theorem 4 for every `n ≥ 1`. |
| `Papers.arxiv_2404_06293.SecretaryMechanism` | Algorithm 4, Theorem 5 (finite-`n` bound and exact non-asymptotic `4e`-approximation for every `n ≥ 1` via the Multinomial dummy-agent limit). |
| `Papers.arxiv_2404_06293.SecretaryMechTruthful` | Deterministic and Multinomial-cutoff online stopping rules for Algorithm 4, exact critical-payment formula (`main.tex:636`), and Lemma 4 (`lem:sec_truthful`, EPIC, IR, and prompt myopic payments without single crossing). |
| `Papers.arxiv_2404_06293.SecretarySubmodular` | Lemma 5 (`lem:submodular-bound`), Algorithm 5 (`algo:secretary_sos`), Theorem 6 (exact non-asymptotic `4`-approximation for every `n ≥ 1`), and concrete non-degenerate interdependent joint non-vacuity witnesses. |

## Paper-to-Lean Result Map

All references point to `main.tex` (`arXiv:2404.06293`).

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2404_06293` |
| :--- | :--- |
| Definition 1 (Subadditive over signals, L202–207) | `IsSubadditive`, `IsSubmodular.isSubadditive`, `exists_subadditive_not_submodular` |
| Definition 2 (EPIC, L219–223) | `IsEPIC`, `IsIR`, `IsPromptPayment`, `IsUniversallyEPIC` |
| Lemma 1 (`lem:truthful`, L227–245) | `criticalPayment`, `criticalPayment_isEPIC`, `criticalPayment_isIR`, `criticalPayment_isPrompt_of_myopic`, `exists_epic_payment_of_monotone` |
| Theorem 1 (`thm:prophet_farsighted_hard`, L264–276) | `farsightedHardDist`, `farsightedHardVal`, `prophet_farsighted_hardness`, `prophet_farsighted_hardness_randomized` |
| Proposition 1 (`prop:prophet_general_hardness`, L286–291) | `myopicHardDist`, `myopicHardVal`, `prophet_general_myopic_hardness`, `prophet_general_myopic_hardness_randomized` |
| Algorithm 1 (`algo:prophet_myopic_algo`, L305–315) | `prophetMyopicThreshold`, `prophetMyopicRuleWith`, `prophetMyopicRule` |
| Theorem 2 (`thm:prophet_myopic_algo`, L317–369) | `prophetMyopicAlgo_four_competitive` |
| Corollary 1 (`cor:prophet_SC`, L383–388) | `IsSingleCrossing`, `prophetSCPayment`, `prophetMyopicAlgo_epic_of_singleCrossing` |
| Algorithm 2 (`algo:prophet_myopic_mechanism`, L392–402) | `prophetMechBranch1Rule`, `prophetMechBranch2Rule`, `prophetMyopicMechanismWith`, `prophetMyopicMechanism` |
| Theorem 3 (`thm:prophet_myopic_mechanism`, L404–456) | `prophetMyopicMechanismExpectedWelfare`, `prophetMyopicMechanism_eight_competitive` |
| Lemma 2 (`lem:prophet-truthful`, L460–465) | `prophetMyopicMechanism_isEPIC` |
| Lemma 3 (`lem:secretary_stopping`, L477–518) | `bestStoppingTime`, `secretaryStopping_condProb` (repaired `k ≥ 1`), `secretaryStopping_k_zero_t_one_counterexample` |
| Algorithm 3 (`algo:secretary_farsighted_algo`, L526–534) | `secretaryBest`, `secretaryAlgoStoppingTime`, `secretaryAlgoWelfare`, `secretaryAlgoExpectedWelfare`, `secretaryAlgoCutoff` |
| Theorem 4 (`thm:secretary_farsighted_algo`, L538–608) | `secretaryAlgo_finite_bound`, `secretaryAlgoBinomialExpectedWelfare`, `secretaryAlgoBinomial_two_e_competitive`, `secretaryAlgoBinomial_farsighted_two_e_competitive` |
| Corollary 2 (`cor:secretary_SC`, L615–624) | `secretaryAlgoStrictRule`, `secretaryAlgo_epic_of_singleCrossing` (repaired), `cor_secretary_SC_literal_gt_counterexample`, `cor_secretary_SC_weak_ge_counterexample` |
| Algorithm 4 (`algo:secretary_farsighted_mechanism`, L629–639) | `secretaryMechBest`, `secretaryMechStoppingTime`, `secretaryMechWelfare`, `secretaryMechExpectedWelfare`, `secretaryMechSampleCutoff`, `secretaryMechObsCutoff`, `secretaryMechStrictRule`, `secretaryMechTieBreakRule` |
| Theorem 5 (`thm:secretary_farsighted_mechanism`, L641–686) | `secretaryMech_finite_bound`, `secretaryMechMultinomialExpectedWelfare`, `secretaryMechMultinomial_four_e_competitive`, `secretaryMechMultinomial_farsighted_four_e_competitive` |
| Lemma 4 (`lem:sec_truthful`, L690–695) | `secretaryMechStrict_isMonotoneAlloc`, `criticalPayment_secretaryMechStrict_eq`, `secretaryMech_isEPIC`, `secretaryMechTieBreak_isEPIC`, `secretaryMechMultinomial_isUniversallyEPIC` |
| Definition 3 (Submodular over signals, L729–734) | `IsSubmodular` |
| Lemma 5 (`lem:submodular-bound`, L737–742) | `submodular_uniform_subset_expectation` |
| Algorithm 5 (`algo:secretary_sos`, L746–754) | `secretarySubmodularCutoff` |
| Theorem 6 (`thm:sos-4approx`, L758–805) | `secretarySubmodularAlgo_four_competitive`, `secretarySubmodularAlgo_farsighted_four_competitive` |

Joint non-vacuity of the main prophet and secretary hypotheses on a non-degenerate 3-agent interdependent valuation profile is verified by `witness_prophet_theorems_nonvacuous` and `witness_secretary_theorems_nonvacuous` in `Papers.arxiv_2404_06293.SecretarySubmodular`.

## Formalization Notes

Two boundary/notational discrepancies in the compiled source (`arXiv:2404.06293`) were identified and resolved with explicit counterexamples and repaired statements:

1. **Lemma 3 (`lem:secretary_stopping`, `main.tex:480,487`, `arXiv:2404.06293`)**:
   The statement allows `k ≥ 0` and asserts `Pr[T = t | A_t = S] = k / (t (t - 1))` for all `t > k`. At `k = 0` and 1-indexed `t = 1`, the stopping rule halts deterministically at the first arrival (`Pr[T = 1 | A_1 = S] = 1`), whereas `k / (t (t - 1)) = 0 / 0` is undefined (`0` in Lean). This boundary case is witnessed by `Papers.arxiv_2404_06293.secretaryStopping_k_zero_t_one_counterexample`. Restricting to `k ≥ 1` (`1 ≤ k`), as used in every downstream invocation of Lemma 3 in the paper, makes the formula hold unconditionally (`Papers.arxiv_2404_06293.secretaryStopping_condProb`).

2. **Corollary 2 (`cor:secretary_SC`, `main.tex:615–624`, `arXiv:2404.06293`)**:
   The displayed payment formula has two literal discrepancies relative to Algorithm 3 (`algo:secretary_farsighted_algo`, `main.tex:526–534`):
   - It quantifies over `i > t` (matching Corollary 1's prophet notation) rather than `i < t`. Under this literal formula, `Papers.arxiv_2404_06293.cor_secretary_SC_literal_gt_counterexample` constructs a 3-agent monotone, subadditive, submodular, single-crossing instance (`v_i(s) = s_i`, cutoff `k = 1`) on which EPIC fails in both myopic and farsighted modes.
   - Even after changing `i > t` to `i < t`, the infimum uses weak inequality `v_t ≥ v_i` while Algorithm 3 requires strict inequality `v_t > v_i`. On valuations with a tie plateau below a strict-win jump, `Papers.arxiv_2404_06293.cor_secretary_SC_weak_ge_counterexample` exhibits a 3-agent monotone, subadditive, submodular, single-crossing instance where the weak-`≥` payment fails EPIC in both modes.
   - Replacing the payment with Lemma 1's critical payment for Algorithm 3 (`i < t` and strict `>`) yields an EPIC, IR, and (in myopic mode) prompt mechanism (`Papers.arxiv_2404_06293.secretaryAlgo_epic_of_singleCrossing`). By contrast, Corollary 1 (`cor:prophet_SC`, `main.tex:386`) holds verbatim as written even for discontinuous valuations (`Papers.arxiv_2404_06293.prophetMyopicAlgo_epic_of_singleCrossing`).

In addition, for the secretary algorithms (Algorithms 3, 4, and 5), the proofs in `main.tex:555,656,777` rely on a single-valued `best(S) = argmax_{a ∈ S} ...` selector; our formalization resolves valuation ties consistently by agent identity (`bestBy`), which coincides with strict `>` whenever values are distinct (`eq_bestBy_iff_of_injOn`). Following the dummy-agent remark (`main.tex:520,607,683`), Theorems 4 and 5 are proved both in explicit finite-`n` form (`secretaryAlgo_finite_bound`, `secretaryMech_finite_bound`) and in exact non-asymptotic `2e` and `4e` form for every `n ≥ 1` via the `M → ∞` Binomial and Multinomial dummy-agent limits (`secretaryAlgoBinomial_two_e_competitive`, `secretaryMechMultinomial_four_e_competitive`). Theorem 6 holds exactly and non-asymptotically for every `n ≥ 1` without dummy agents (`secretarySubmodularAlgo_four_competitive`).
