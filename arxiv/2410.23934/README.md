# Towards Fast Algorithms for the Preference Consistency Problem Based on Hierarchical Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Anne-Marie George, Nic Wilson, and Barry O'Sullivan,
*Towards Fast Algorithms for the Preference Consistency Problem Based on Hierarchical Models*
(`arXiv:2410.23934`, extended version of IJCAI'16).

All mathematical definitions, theoretical results, MILP and extreme-weights formulations,
recursive decision algorithms, and worked examples from Sections 2–4 of `arXiv:2410.23934`
are formally verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero megatheorem axioms. Section 5 (*Experimental Runtime Comparisons*)
reports empirical synthetic-data benchmarks and is outside the scope of this formalization.

## Source & Attribution

- **Title**: *Towards Fast Algorithms for the Preference Consistency Problem Based on Hierarchical Models*
- **Author(s)**: Anne-Marie George, Nic Wilson, Barry O'Sullivan
- **Copyright**: Copyright © 2024 Anne-Marie George, Nic Wilson, Barry O'Sullivan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.23934 (`arXiv:2410.23934v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

- `Cslib.GameTheory.SocialChoice.WeakRanking` (imported from `CslibFrontier.GameTheory.SocialChoice.Ranking`)
  represents the weak orders induced by level sets (`HCLPStructure.levelWeakRanking`) and by
  HCLP models (`HCLPModel.toWeakRanking`).
- `Mathlib` provides finite sets, linear orders, `WithBot`, `NNRat`, `Rat`, `Fintype`,
  binomial coefficients (`Nat.choose_le_middle`, `Nat.choose_le_succ_of_lt_half_left`), and
  big-operator algebra.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2410_23934` and are re-exported by
`Papers/arxiv-2410.23934.lean`:

| Module | Summary |
| :--- | :--- |
| `Papers.arxiv_2410_23934.Defs` | HCLP structures (generalized to any `[LinearOrder D]` with `NNRatHCLPStructure` for $\mathbb{Q}^{\ge 0}$), adjoined-identity `WithBot` semigroup folds, HCLP models, bounded level-size classes $\mathcal{C}(t)$, non-commutative combination $H \circ H'$, induced weak orders bridged to `Cslib.GameTheory.SocialChoice.WeakRanking`, preference statements, satisfaction, and consistency (`Section 2`). |
| `Papers.arxiv_2410_23934.Deduction` | Empty-model behavior, consistency of non-strict statements, monotonicity in $t$, and Proposition 2.5 establishing PCP–PDP mutual expressibility (`Section 2.2`). |
| `Papers.arxiv_2410_23934.MILP` | Tight subset-sum bounds $m_\varphi$ and $M_\varphi$, MILP (1)–(9) sign equivalences and feasibility equivalence with $\mathcal{C}(t)$-PCP, extreme-weights (10)–(11) equivalence, and the weighted-sum representation (`Section 3` and `main.tex:270-273`). |
| `Papers.arxiv_2410_23934.Pruning` | Lemma 4.1 (strict monotonicity cancellation), Proposition 4.2 (singletons-first combination), maximal singleton-sequence uniqueness and $\mathcal{C}(1)$-PCP characterization, Proposition 4.3, Proposition 4.4 (spliced and literal $H \circ H'$ forms), and Proposition 4.5 (conflicting sets) (`Section 4`). |
| `Papers.arxiv_2410_23934.Algorithm` | Computable greedy maximal singleton-sequence builder (`greedySingletons`), computable recursive algorithms `pcCheck` (Figure 1, `PC-check(C, Γ, ⊕, t, S = ∅, s)`) and `pcCheckBasic` (`s = 0`), soundness, completeness, decision equivalence, and conflicting-set cardinality bounds (`Section 4`). |
| `Papers.arxiv_2410_23934.Examples` | Worked Examples 1 and 2, joint-hypothesis non-vacuity witnesses for MILP, extreme weights, deduction, and conflicting-set pruning, and formalization-note counterexamples for `main.tex:281` and `main.tex:205`. |

## Main Results

All declaration names below are qualified under `Papers.arxiv_2410_23934`.

| Paper Reference (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Definition 2.1 — HCLP structures (`main.tex:193-199`) | `HCLPStructure`, `NNRatHCLPStructure`, `HCLPStructure.ofAdd` |
| Level-set weak order $\preccurlyeq_C^\oplus$, $\prec_C^\oplus$, $\equiv_C^\oplus$ (`main.tex:207`) | `HCLPStructure.combineSet`, `HCLPStructure.levelLe`, `HCLPStructure.levelLt`, `HCLPStructure.levelEquiv`, `HCLPStructure.levelWeakRanking` |
| Definition 2.2 — HCLP models & $\mathcal{C}(t)$ (`main.tex:209-222`) | `HCLPModel`, `HCLPModel.support`, `HCLPModel.InClassOn`, `HCLPModel.InClass`, `HCLPModel.empty`, `HCLPModel.toWeakRanking`, `HCLPModel.preceq_iff_paper`, `HCLPModel.preceq_removeEmpty_iff` |
| Definition 2.3 & 2.4 — Satisfaction & consistency (`main.tex:252-263`) | `PrefStmt`, `destrict`, `HCLPModel.Satisfies`, `HCLPModel.SatisfiesSet`, `HCLPStructure.ConsistentOn`, `HCLPStructure.Consistent` |
| Empty model, non-strict consistency & monotonicity (`main.tex:265-269`) | `empty_satisfies_le`, `empty_not_satisfies_lt`, `consistent_of_nonstrict`, `consistent_destrict`, `consistent_mono` |
| Weighted-sum representation (`main.tex:270-273`) | `exists_weighted_sum_of_consistent` |
| Proposition 2.5 (`pr:basic-cons-deduction`, `main.tex:294-297`) | `Deduces`, `deduction_iff_inconsistent`, `inconsistent_iff_deduces_self_lt` |
| $\mathcal{C}(1)$ greedy algorithm & uniqueness (`main.tex:299-306`) | `isMaximalSingletonSeq_iff_inclusion`, `maximalSingletonSeq_support_eq`, `maximalSingletonSeq_prec_iff`, `consistentOn_one_iff_of_maximalSingletonSeq`, `greedySingletons`, `greedySingletons_isMaximal`, `greedySingletons_satisfies_iff_consistent_one` |
| MILP bounds $m_\varphi, M_\varphi$ & Equations (1)–(9) (`main.tex:309-387`) | `milpLowerBound`, `milpUpperBound`, `MILPSolution`, `MILPSolution.sLt_eq_one_iff`, `MILPSolution.sGt_eq_one_iff`, `MILPSolution.sEq_eq_one_iff`, `MILPSolution.eq8_iff_lex`, `milp_feasible_iff_consistent` |
| Extreme-weights Equations (10)–(11) (`main.tex:388-395`) | `ExtremeWeightsSolution`, `extremeWeights_feasible_iff_consistent` |
| Lemma 4.1 (`lem: strict mon rule`, `main.tex:416-427`) | `strict_mon_rule_lt`, `strict_mon_rule_equiv`, `strict_mon_rule_le` |
| Model combination $H \circ H'$ (`main.tex:430-431`) | `HCLPModel.combine`, `HCLPModel.combine_inClassOn` |
| Proposition 4.2 (`prop: singletons-first`, `main.tex:434-455`) | `singletons_first_on`, `singletons_first` |
| Proposition 4.3 (`cor: pref max singleton sequences`, `main.tex:460-462`) | `IsMaximalSingletonSeq`, `pref_max_singleton_sequences` |
| Proposition 4.4 (`prop: conf-set-property`, `main.tex:480-510`) | `spliceModel`, `conf_set_property_splice`, `conf_set_property_combine` |
| Proposition 4.5 (`cor: conf sets`, `main.tex:513-518`) | `conf_sets_avoiding`, `conf_sets` |
| Conflicting-set cardinality bounds (`main.tex:528`) | `card_confSets_le_sum_choose`, `card_confSets_le_mul_choose_of_le_half`, `card_confSets_le_mul_choose_middle` |
| Figure 1 — `PC-check` algorithms (`main.tex:530-553`) | `pcCheck`, `pcCheckBasic`, `pcCheck_sound`, `pcCheck_complete`, `pcCheck_isSome_iff_consistent`, `pcCheckBasic_isSome_iff_consistent` |
| Example 1 & Example 1 continued (`main.tex:224-247, 275-282`) | `example1Model_inClass_two`, `example1Model_not_inClass_one`, `example1_ic_prec_cc`, `example1_ic_prec_ap`, `example1_cc_prec_ap`, `example1Model_satisfies_gamma`, `example1_consistent_two`, `example1_milp_feasible`, `example1_extremeWeights_feasible`, `example1_deduces_ic_le_ap` |
| Example 2 (`main.tex:556-576`) | `example2_c2_c1_maximal`, `example2_c34_violates`, `example2_c45_violates`, `example2_c345_violates`, `example2_c35_satisfies_destrict`, `example2_c35_no_extension`, `example2_inconsistent`, `example2_pcCheck_none` |

## Formalization Notes

1. **Swapped level sets in Example 1 (continued) (`main.tex:281`, `arXiv:2410.23934`)**:
   In the first part of Example 1 (`main.tex:245`), the dessert HCLP model is defined as
   $H = (\{f, s\}, \{c\})$, for which $\mathrm{IC} \prec_H^\oplus \mathrm{CC} \prec_H^\oplus \mathrm{AP}$.
   In Example 1 (continued) (`main.tex:281`), the text prints `"As before, HCLP model H = ({c, s}, {f})"`
   and states that it satisfies $\mathrm{CC} \preccurlyeq_H^\oplus \mathrm{AP}$. However, for
   `example1PrintedModel` $= (\{c, s\}, \{f\})$, we have $c(\mathrm{AP}) + s(\mathrm{AP}) = 33 < 36 = c(\mathrm{CC}) + s(\mathrm{CC})$,
   so $\mathrm{AP} \prec \mathrm{CC}$ and $\mathrm{CC} \leq \mathrm{AP}$ is violated; this is formally
   witnessed by `Papers.arxiv_2410_23934.example1_printed_model_fails_cc_le_ap`. Using the intended
   model $H = (\{f, s\}, \{c\})$ from `main.tex:245` (`example1Model`) satisfies both preference
   statements (`example1Model_satisfies_gamma`) and witnesses $\mathcal{C}(2)$-consistency
   (`example1_consistent_two`).

2. **Strict monotonicity of multiplication on $\mathbb{Q}^{\ge 0}$ vs. $\mathbb{Q}^{> 0}$ (`main.tex:205`, `arXiv:2410.23934`)**:
   Section 2.1 (`main.tex:196-198`) defines $\oplus$ to be strictly monotonic on $\mathbb{Q}^{\ge 0}$
   ($x \oplus y < z \oplus y \iff x < z$) and remarks at `main.tex:205` that multiplication is an
   example of such an operator. On $\mathbb{Q}^{\ge 0}$ including $0$, multiplication is not strictly
   monotonic at $y = 0$ since $0 \cdot 0 = 1 \cdot 0$ while $0 < 1$; this is formally witnessed by
   `Papers.arxiv_2410_23934.mul_not_strictMono_nnrat`. Restricting the evaluation codomain to
   positive rationals `PosRat := {q : NNRat // 0 < q}` yields a valid strictly monotonic multiplicative
   HCLP structure (`Papers.arxiv_2410_23934.HCLPStructure.ofMulPosRat`), which is natively supported
   by our `[LinearOrder D]`-polymorphic `HCLPStructure`.
