# Database-Assisted Automata Learning (`arXiv:2406.07208`)

Lean 4 (`v4.36.0`) formalization of the query model, red-blue state-merging algorithm (`DAALder`), explore-vs-exploit ratio heuristic, and characteristic-sample identification theory from Hielke Walinga, Robert Baumgartner, and Sicco Verwer, *Database-assisted automata learning* (`arXiv:2406.07208`, 2024).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms or megatheorems.

## Source & Attribution

- **Title**: *Database-assisted automata learning*
- **Author(s)**: Hielke Walinga, Robert Baumgartner, Sicco Verwer
- **Copyright**: Copyright © 2024 Hielke Walinga, Robert Baumgartner, Sicco Verwer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07208 (`arXiv:2406.07208`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- `Mathlib.Computability.DFA`: deterministic finite-state automata (`DFA`, `DFA.eval`, `DFA.accepts`, `Language.IsRegular`).
- `TauCeti.Computability.DFAO`: deterministic finite automata with arbitrary output alphabet (`TauCeti.DFAO`, `TauCeti.DFAO.eval`, `TauCeti.DFAO.toDFA`, matching both DFAs and the Moore machines generated in Section 3.1).
- `Cslib.Computability.Languages.MyhillNerode` & `Cslib.Computability.Automata.DA.Basic`: Myhill–Nerode right congruence (`Language.NerodeCongruence`, `Language.NerodeQuotient`), state-count lower bounds (`Language.dfa_num_state_ge`, `Language.dfa_num_state_min`), and minimal deterministic automata (`Cslib.Automata.DA.FinAcc.IsMinimalAutomaton`).

## Module Structure & Source Mapping

All declarations live in `namespace Papers.arxiv_2406_07208` and are re-exported by `Papers/arxiv_2406_07208.lean`.

| Source Location (`main.tex`) | Module | Key Lean Declarations |
| :--- | :--- | :--- |
| Section 2.1 (L177–L192), Appendix A.2 (L494–L508): `PrefixQuery(t, n, k)` and membership queries | `Defs.lean` | `LabeledTrace`, `TraceDB`, `TraceDB.membershipQuery`, `TraceDB.prefixQuery`, `TraceDB.unboundedPrefixQuery`, `TraceDB.mem_prefixQuery_sound`, `TraceDB.prefixQuery_length_le_limit`, `TraceDB.prefixQuery_subsumes_membershipQuery_some`, `TraceDB.prefixQuery_subsumes_membershipQuery_none` |
| Section 1 (L124), Section 2.2 (L201–L246), Algorithm 1 (L268), Section 6 (L477): PTA / observation tree, `CheckConsistency(p, q)`, and direct database prefix-query consistency | `Defs.lean` | `ObsTree`, `ObsTree.obs`, `ObsTree.nodes`, `ObsTree.Consistent`, `ObsTree.Apart`, `ObsTree.consistent_of_eval_eq`, `ObsTree.eval_ne_of_apart`, `ObsTree.not_nerodeCongruence_of_apart`, `TraceDB.prefixConsistent_iff_obsTree_consistent` |
| Algorithm 1 (`alg:daalder`, L252–L297), Section 2.2.2 (L308–L316): red-blue partition, `DAALPromote`, `2×` score-ratio exploration rule, `BuildHypothesis`, partial correctness (`\KwResult`), and termination with tree resets | `Algorithm.lean` | `RedBlueState`, `RedBlueState.blueFringe`, `RedBlueState.blueFringe_card_eq_sum`, `RedBlueState.daalPromote`, `RedBlueState.daalPromote_preserves_pairwiseApart`, `RedBlueState.pairwiseApart_red_card_le_states`, `RedBlueState.pairwiseApart_red_card_le_nerode`, `RedBlueState.uniqueMerge_eq_eval`, `needsMoreExploration`, `needsMoreExploration_pair_iff`, `buildHypothesisDFAO`, `buildHypothesisDFA`, `buildHypothesisDFAO_equiv`, `daalderStep`, `daalderLoop`, `daalderLoop_consistentWith_db`, `daalderLoop_terminates` |
| Section 1 (L153), Section 2.2 (L239–L241), Section 5.1 (L407–L426), Section 5.2 (L438–L440): characteristic sample, zero-ambiguity past the solvability point, database-subset convergence, Myhill–Nerode minimality, and finite existence | `CharacteristicSample.lean` | `IsStateCover`, `IsCharacteristicSample`, `isCharacteristicSample_mono`, `solvability_zero_ambiguity`, `uniqueMergeTarget`, `characteristicSample_identifies_target`, `characteristicSample_identifies_dfa`, `characteristicSample_subset_database_convergence`, `characteristicSample_isMinimalAutomaton`, `exists_stateCover`, `exists_characteristicSample` |
| Concrete intended-domain non-vacuity and sharpness witnesses (3-state minimal binary Moore machine / DFA, strict database subset, non-transitivity of incomplete consistency, `2×` ratio test) | `Examples.lean` | `modThreeDFAO`, `modThreeDB`, `modThreeCharTree`, `modThreeCharTree_strict_subset_db`, `modThreeCharTree_isCharacteristicSample`, `modThree_learned_dfa_minimal`, `modThree_prefixQuery_witness`, `incomplete_consistent_not_transitive`, `exploreRule_witnesses` |

## Formalization Notes

- **Scope relative to the source workshop paper**: `arXiv:2406.07208` is an algorithmic and empirical workshop paper introducing the DAALder prototype in FlexFringe/PostgreSQL; the compiled manuscript (`main.tex`) contains no numbered theorem or proof environments, and Algorithm 1 (`alg:daalder`, lines 252–297) presents `CheckConsistency`, `DAALPromote`, `DAALProcessUnidentified`, `BuildHypothesis`, `EquivalenceOracle`, and `ProcessCounterExample` at the pseudocode level.
- **Canonical formalizations of subroutines**: This formalization gives canonical, self-contained mathematical definitions for those components in the cited red-blue / $L^\#$ / characteristic-sample framework (`ObsTree.Consistent` for `CheckConsistency`, `RedBlueState.daalPromote` for `DAALPromote`, `needsMoreExploration` for the footnote's `2×` score-ratio rule, and `buildHypothesisDFAO`/`buildHypothesisDFA` for `BuildHypothesis`), and explicitly states exact-oracle and strict-progress hypotheses on the loop correctness and termination theorems (`daalderLoop_consistentWith_db`, `daalderLoop_terminates`) while noting that the paper's PostgreSQL implementation approximates `EquivalenceOracle` via randomized streaming search (Section 2.1, Appendix A.1).
- **Non-vacuity and sharpness**: `Examples.lean` proves all hypotheses of the characteristic-sample identification, database-subset convergence, and Myhill–Nerode minimality theorems jointly on a concrete 3-state minimal automaton (`modThreeDFAO`) whose 9-trace characteristic sample is a strict subset of a 13-trace trace database (`modThreeDB`), and exhibits an explicit incomplete observation tree (`incomplete_consistent_not_transitive`) demonstrating why `possibleMerges > 1` (`unidentifiedBlue`) occurs prior to the solvability point.
