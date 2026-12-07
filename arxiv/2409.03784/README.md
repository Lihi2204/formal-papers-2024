# Formalization of *N-Way Joint Mutual Exclusion Does Not Imply Any Pairwise Mutual Exclusion for Propositions* (`arXiv:2409.03784`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Roy S. Freedman, *"N-Way Joint Mutual Exclusion Does Not Imply Any Pairwise Mutual Exclusion for Propositions"* (`arXiv:2409.03784`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *N-Way Joint Mutual Exclusion Does Not Imply Any Pairwise Mutual Exclusion for Propositions*
- **Author(s)**: Roy S. Freedman
- **Copyright**: Copyright © 2024 Roy S. Freedman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.03784 (`arXiv:2409.03784v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Upstream Carriers

An `N`-ary proposition is modeled on the canonical carrier `Cslib.BooleanFunction N` (`Cslib.BitString N → Bool` from `Cslib.Foundations.Data.BitString`), equipped with Mathlib's pointwise `BooleanAlgebra` structure (`⊥` for `0`, `⊤` for `1`, `⊓` for conjunction, `⊔` for disjunction, `ᶜ` for negation). The syntactic disjunctive normal form representation connects directly to `Cslib.Logic.PL.Term` and `Cslib.Logic.PL.DNF` (`CslibFrontier.Logics.Propositional.DNF`), and the probability-space model on `{0, 1}ᴺ` uses Mathlib's `MeasureTheory.Measure` and `PMF.toMeasure` (instantiated on the fair-coin uniform distribution `uniformCoinPMF`).

For every `N ≥ 2`, Theorem A establishes the existence of `N` nonzero propositions `P₁, ..., Pₙ` whose `N`-way joint conjunction is `0` while every `n`-way component conjunction (`2 ≤ n ≤ N - 1`, and in fact every proper subset conjunction) is nonzero. In particular, for every `N ≥ 3`, `N`-way joint mutual exclusion does not imply any pairwise mutual exclusion.

## Module Structure

- `Papers/arxiv_2409_03784.lean`: root re-export module (`Papers.arxiv_2409_03784`).
- `Papers/arxiv_2409_03784/Defs.lean`: propositional variables `propVar`, minterms and DNF representation (`minterm`, `eq_sup_minterm`, `eTermSyntax`, `counterexampleDNF`), exclusion sets `exclusionSet` (eq. (2)), tableau e-terms `eTerm` (eq. (3)), e-term sets `eTermSet` (eq. (4)), counterexample propositions `counterexampleProp` (eq. (5)), single- and double-negation minterms (`singleNegMinterm`, `doubleNegMinterm`), Boolean algebra order-isomorphism `supportOrderIso` to event sets, and coin-tossing events (`coinEventOneHead`, `coinEventNSubTwoHeads`).
- `Papers/arxiv_2409_03784/Tableau.lean`: Section 1 mutual-exclusion implications (`triple_conjunction_eq_bot_of_pairwise`, `joint_mutual_exclusion_of_pairwise`, `triple_joint_imp_pairwise_with_conj`, `subset_conjunction_ne_bot_of_superset`) and Section 3 tableau Observations 1–3 and eqs. (6)–(13) (`eTerm_inf_same_col`, `inf_eTerm_same_col`, `eTerm_inf_eq_bot_of_asymmetric`, `eTerm_inf_symmetric`, `eTerm_inf_symmetric_inf_eq_bot`, `inf_exclusionSet_counterexampleProp`, `inf_univ_counterexampleProp`, `inf_subset_counterexampleProp_ne_bot`).
- `Papers/arxiv_2409_03784/MainTheorem.lean`: Theorem A (`theorem_A`, `theorem_A_finset`), title corollary (`joint_mutual_exclusion_not_imp_pairwise`), exact `\binom{N}{n}` component-conjunction count (`card_component_conjunctions`, `card_strictMono_eq_choose`), domain sharpness (`not_theorem_A_of_le_one`), Section 2 and Appendix examples and truth tables (`example_N2`, `example_N3`, `figure1_truthTable`, `example_N4`, `figure4_truthTable`), set-theoretic and probability-space versions (`theorem_A_sets`, `theorem_A_probability`, `theorem_A_uniform_probability`), and Section 4 coin-tossing experiments (`coinToss_three`, `coinEventOneHead_*`, `coinEventNSubTwoHeads_*`).

## Source-to-Lean Correspondence

| Source item (`paper.md`) | Lean declaration (`namespace Papers.arxiv_2409_03784`) |
| :--- | :--- |
| §1 pairwise ⇒ 3-way & `N`-way joint exclusion (`L19-28`) | `triple_conjunction_eq_bot_of_pairwise`, `joint_mutual_exclusion_of_pairwise`, `triple_joint_imp_pairwise_with_conj` |
| §1 Theorem A (`L32-47`) & `\binom{N}{n}` count (`L39`) | `theorem_A`, `theorem_A_finset`, `joint_mutual_exclusion_not_imp_pairwise`, `card_component_conjunctions`, `card_strictMono_eq_choose` |
| §1 Set-theoretic model (`L49-51`) | `supportOrderIso`, `theorem_A_sets`, `theorem_A_sets_finset` |
| §2 Truth-table rows, minterms & DNF (`L55-60`) | `card_bitString_rows`, `minterm`, `minterm_inf_eq_bot_of_ne`, `eq_sup_minterm`, `eval_counterexampleDNF` |
| §2 Examples `N = 2, 3, 4` & Figures 1, 4 (`L63-106`, `L278-301`) | `example_N2`, `example_N3_formulas`, `example_N3`, `figure1_truthTable`, `example_N4_formulas`, `example_N4`, `figure4_truthTable` |
| §3 Eqs. (2)–(5) & Figure 2 (`L117-174`) | `exclusionSet`, `eTerm`, `eTermSet`, `counterexampleProp`, `counterexampleProp_update_self` |
| §3 Observation 1, Eqs. (6), (7), (12) (`L177-188`, `L215-220`) | `eTerm_inf_same_col`, `eTerm_inf_same_col_ne_bot`, `inf_eTerm_same_col` |
| §3 Observation 2, Eq. (8) (`L189-194`) | `eTerm_inf_eq_bot_of_asymmetric`, `eTerm_inf_same_col_counterexample` |
| §3 Observation 3, Eqs. (9)–(10) (`L195-206`) | `eTerm_inf_symmetric`, `eTerm_inf_symmetric_ne_bot`, `eTerm_inf_symmetric_inf_eq_bot` |
| §3 Claim, Eq. (11) (`L209-221`) | `inf_exclusionSet_counterexampleProp`, `inf_exclusionSet_counterexampleProp_eq_col` |
| §3 Eq. (13) & induction step (`L221-229`) | `inf_univ_counterexampleProp`, `inf_univ_counterexampleProp_of_three_le`, `inf_subset_counterexampleProp_ne_bot` |
| §4 Probability & 3-coin / `N`-coin toss (`L233-256`, Fig. 3) | `theorem_A_probability`, `theorem_A_uniform_probability`, `coinToss_three`, `coinEventOneHead_eq_support`, `coinEventOneHead_iInter_eq_empty`, `coinEventNSubTwoHeads_eq_support_not`, `coinEventNSubTwoHeads_iInter_eq_empty`, `coinEventNSubTwoHeads_four_ne_support` |

## Formalization Notes

1. **Distinct-column condition in Observation 2 (`paper.md:189-194`, `arXiv:2409.03784`):**
   Observation 2 states that `t(m, j) t(n, k) = 0` for non-blank e-terms with `m ≠ j` and `n ≠ j` provided `m ≠ k` and `n ≠ j`, omitting the distinct-column hypothesis `j ≠ k` (and repeating `n ≠ j` where `n ≠ k` expresses non-blankness of `t(n, k)`). Without `j ≠ k`, two distinct entries in the same column (`j = k`) satisfy `m ≠ j`, `n ≠ k`, `m ≠ k`, and `n ≠ j` yet have nonzero conjunction by Observation 1, witnessed concretely at `N = 4` by `Papers.arxiv_2409_03784.eTerm_inf_same_col_counterexample`. Moreover, the cross-term elimination in eq. (11) uses the sharper condition `j ≠ k` together with `m ≠ k ∨ n ≠ j` (i.e. `(n, k) ≠ (j, m)`), which is formalized in `Papers.arxiv_2409_03784.eTerm_inf_eq_bot_of_asymmetric` and suffices unconditionally for the tableau proof of eq. (11) and Theorem A.

2. **Bit-encoding convention in the general `N`-coin experiment (`paper.md:235, 255`, `arXiv:2409.03784`):**
   Section 4 sets Head = `0` and Tail = `1` (`paper.md:235`), and for general `N` identifies the event `Sⱼ` ("coin-toss group `j` shows exactly `N - 2` Heads") with proposition `P_{N-j+1}` of eq. (5) (`paper.md:255`). Under Head = `false` (`0`) and Tail = `true` (`1`), each e-term in eq. (5) has one negated variable (`0`) and `N - 2` unnegated variables (`1`), so `P_{N-j+1}` literally describes the event `Papers.arxiv_2409_03784.coinEventOneHead N j` that group `j` shows exactly `1` Head (equivalently `N - 2` Tails), proved in `Papers.arxiv_2409_03784.coinEventOneHead_eq_support`. For `N = 3`, `N - 2 = 1`, so both descriptions agree (`Papers.arxiv_2409_03784.coinEventNSubTwoHeads_three_eq`). For `N ≥ 4`, the event `Papers.arxiv_2409_03784.coinEventNSubTwoHeads N j` ("exactly `N - 2` Heads") corresponds to `P_{N-j+1}` under the complementary encoding Head = `1`, Tail = `0` (`Papers.arxiv_2409_03784.coinEventNSubTwoHeads_eq_support_not`), and differs from `support (counterexampleProp N j.rev)` as witnessed at `N = 4` by `Papers.arxiv_2409_03784.coinEventNSubTwoHeads_four_ne_support`. Crucially, the empty `N`-way intersection and nonempty proper sub-intersection properties hold for both event families (`Papers.arxiv_2409_03784.coinEventOneHead_iInter_eq_empty` and `Papers.arxiv_2409_03784.coinEventNSubTwoHeads_iInter_eq_empty`).

3. **Domain convention `N ≥ 2` in Theorem A (`paper.md:32-47, 63`):**
   Following Section 2 (which begins its examples at `N = 2`), Theorem A is stated for all `N ≥ 2`; `Papers.arxiv_2409_03784.not_theorem_A_of_le_one` records that no such family exists for `N ≤ 1`.
