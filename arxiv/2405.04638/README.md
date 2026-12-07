# Additive Triples in Groups of Odd Prime Order (`arXiv:2405.04638`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Additive triples in groups of odd prime order* (`arXiv:2405.04638`) by Sophie Huczynska, Jonathan Jedwab, and Laura Johnson, verified in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Additive triples in groups of odd prime order*
- **Author(s)**: Sophie Huczynska, Jonathan Jedwab, Laura Johnson
- **Copyright**: Copyright © 2024 Sophie Huczynska, Jonathan Jedwab, Laura Johnson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.04638 (`arXiv:2405.04638v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, proposition, lemma, theorem, and example in `HucyznskaJedwabJohnson.tex` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical `ZMod p`, `Finset`, `Multiset`, `Finset.addConvolution`, `ZMod.cauchy_davenport`, and `ZMod.pollard` (`Finset.popularAdd`).

## Module Map

- `Papers/arxiv_2405_04638.lean`: root module importing all paper submodules.
- `Papers/arxiv_2405_04638/Defs.lean`: definitions and algebraic properties of `addTriples`, `addTripleCount` ($r(A, B, C)$), `schurTripleCount` ($r(A) = r(A, A, A)$), modular intervals `zmodInterval`, the Huczynska–Mullen–Yucas Schur-triple bounds `hmyLower` ($f_s$) and `hmyUpper` ($g_s$), the additive-triple bounds `tripleLower` ($f(s, t)$) and `tripleUpper` ($g(s, t)$), floor/ceiling characterizations, and diagonal identities $f(s, s) = f_s$ and $g(s, s) = g_s$.
- `Papers/arxiv_2405_04638/Preliminaries.lean`: cited Cauchy–Davenport (`cauchy_davenport_zmod`) and Pollard (`pollard_zmod`) theorems in `ZMod p`, Proposition 2.1(i)–(ii) (`addTripleCount_eq_sum_card_vadd_inter`, `addTripleCount_eq_finsum_popularAdd_inter`), and Theorem 2.2 complement duality (`addTripleCount_add_compl_add_eq`, `addTripleCount_add_compl_eq`).
- `Papers/arxiv_2405_04638/Bounds.lean`: Section 3 lower and upper bounds (`tripleLower_le_addTripleCount`, `tripleLower_compl_add_tripleUpper_eq`, `addTripleCount_le_tripleUpper`, and Theorem 3.1 `tripleLower_le_addTripleCount_le_tripleUpper`).
- `Papers/arxiv_2405_04638/Multisets.lean`: Figure 1 balls-and-urns multiset (`urnMultiset`), ladder multiset (`ladderMultiset`), extreme submultiset selectors (`smallestSubmultiset`, `largestSubmultiset`), Lemma 4.3 (`ladderMultiset_sum_identities`), intersection counts (`card_vadd_zmodInterval_inter`, `map_card_vadd_zmodInterval_inter`), and Lemma 4.2 (`addTripleCount_zmodInterval_iff_submultiset`).
- `Papers/arxiv_2405_04638/Constructions.lean`: extremal sum evaluations (`smallestSubmultiset_urnMultiset_sum`, `largestSubmultiset_urnMultiset_sum`) and Theorem 4.1 constructive spectrum realization for arbitrary odd $p$ (`exists_finset_addTripleCount_eq_of_mem_Icc`).
- `Papers/arxiv_2405_04638/Main.lean`: Theorem 1.4 (`mem_addTripleCount_spectrum_iff`, `addTripleCount_image_eq_Icc`), unconditional Lean proofs of Theorem 1.3 (`huczynskaMullenYucas_bounds`, `schurTripleCount_zmodInterval_upper`, `schurTripleCount_zmodInterval_lower`, `huczynskaMullenYucas_interval_attains`, `huczynskaMullenYucas_exists_gap`, `huczynskaMullenYucas_theorem`), Section 5 composite $p = 9$ spectrum analysis (`composite_nine_bounds`, `composite_nine_counterexample`, `composite_nine_spectrum`, `composite_nine_interval_not_attains_24`), and joint non-vacuity checks (`joint_nonvacuity_odd_prime_bounds`).
- `## Formalization Notes`: formalization notes record (`None.`).

## Notes on Proof Details

All compiled theorem, proposition, and lemma statements hold verbatim. Minor exposition slips in the source proof text (e.g., strict `<` instead of `≤` at `j = min(s, t)` when `s = p - 1` in Case 2 of Section 3, and writing `{1, 1, ..., t - 1, t - 1} ∪ {t}` instead of the shifted ladder `{1, 1, ..., p - t - 1, p - t - 1} ∪ {p - t}` in Case 2 of Section 4) are resolved in the formal proofs without altering any theorem statement.
