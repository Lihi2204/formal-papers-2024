# A Fast Algorithm for Denumerants with Three Variables (`arXiv:2406.18955v1`)

Formalization in Lean 4 of Feihu Liu and Guoce Xin, *A Fast Algorithm for Denumerants with Three
Variables* (`arXiv:2406.18955v1`, DOI `10.1016/j.jsc.2024.102414`).

## Source & Attribution

- **Title**: *A Fast Algorithm for Denumerants with Three Variables*
- **Author(s)**: Feihu Liu, Guoce Xin
- **Copyright**: Copyright © 2024 Feihu Liu, Guoce Xin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.18955 (`arXiv:2406.18955v1`); DOI: https://doi.org/10.1016/j.jsc.2024.102414; Elsevier Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All compiled definitions, reductions, lemmas, propositions, corollaries, theorems, algorithms,
examples, and the Section 5 open problem statement from the source paper are formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` and no extra
axioms. All paper-specific declarations are scoped inside `namespace Papers.arxiv_2406_18955`
and built on the canonical `Nat.denumerant` carrier
(`PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius`) together with general constant-term
and key-transformation modules in `PaperLib.NumberTheory.Denumerant`.

## Module Map

### Paper Modules (`Papers.arxiv_2406_18955`)

- **`Papers/arxiv_2406_18955.lean`**: Umbrella export module for the entire formalization.
- **`Papers/arxiv_2406_18955/SymbolicField.lean`**: Rational-exponent Laurent algebra `SymAlg`,
  symbolic field `SymField`, character power `zPow`, Corollary 2.2 proper-fraction and
  regularity-at-zero characterization (`corollary_2_2_proper_and_regular_at_zero`), and the
  three-term underlined constant-term decomposition (`weightedDenumerant_eq_sum_three_underlined`,
  Eq. `(2.5)` / `DenumConbTT`).
- **`Papers/arxiv_2406_18955/CoprimeReduction.lean`**: Section 3.1 Lemma 3.1 (`lemma_abprime`)
  and iterative coprimality reductions (`denumerant_reduce_gcd_ab`,
  `denumerant_reduce_pairwise_coprime`) with general integer modular inverses and pairwise
  coprimality of reduced denominators.
- **`Papers/arxiv_2406_18955/KeyReduction.lean`**: Section 3.2 two-term split `T(a) + T(b)`
  (`reduce_two_term_split`), nonzero Bézout multipliers (`exists_nonzero_bezout`,
  `exists_nonzero_bezout_gcd`), and Section 3.3 reduction to `b = 1` via the key transformation
  (`underlinedConstTerm_reduce_to_one`).
- **`Papers/arxiv_2406_18955/ArithComplexity.lean`**: Arithmetic program model `Arith` with exact
  operation-count semantics `Arith.ComputesIn` and an `O(log b)` extended Euclidean program.
- **`Papers/arxiv_2406_18955/EuclidStep.lean`**: Section 3.4 remainder (`remQuo`, `remExp`),
  signed remainder (`sremQuo`, `sremExp`), generalized constant-term expression `F_term`, base
  cases `a = 0` and `a = 1`, and linear-independence preservation.
- **`Papers/arxiv_2406_18955/EuclidRecursion.lean`**: Section 3.4 Lemma 3.2 (`longDiven`) and the
  Euclid-style recursion `euclidTerms` producing at most `Nat.log 2 a + 1` simple rational terms
  whose sum equals `F_term` (`F_term_eq_sum_euclidTerms`).
- **`Papers/arxiv_2406_18955/SlackEvaluation.lean`**: Section 3.5 slack-variable elimination via
  exponential substitution `z^m ↦ exp(⟨m, μ⟩ s)`, the Todd constant-term identity
  (`constTerm_exp_todd`, `constTerm_evalExp_eq_sum_todd`), and deterministic Cauchy-bound vector
  selection (`goodExpVec`, `dotWith_goodExpVec_ne_zero`).
- **`Papers/arxiv_2406_18955/Algorithm.lean`**: Section 4 Algorithm 1 (`algorithm1`), exact
  correctness (`algorithm1_eq_denumerant`), and Example 4.2 (`example_4_2_todd_eval`,
  `example_4_2_denumerant` for `d(25; 3, 7, 11) = 3` at `μ = (0, 1, 1)`).
- **`Papers/arxiv_2406_18955/EuclidVectorPrograms.lean`**, **`EuclidLoopPrograms.lean`**, and
  **`AlgorithmComplexity.lean`**: Arithmetic program encoding of Algorithm 1 (`algorithm1Prog`),
  explicit operation-count bound (`algorithm1Prog_computesIn`), and Theorem 4.1 (`theorem_4_1`)
  showing Algorithm 1 computes `Nat.denumerant ![a, b, c] n` in `O(log b)` arithmetic operations.
- **`Papers/arxiv_2406_18955/ReductionTree.lean`**, **`ReductionTreeSoundness.lean`**, and
  **`GeneralStrategy.lean`**: Section 5 `k`-variable constant-term reduction trees (`CTState`,
  `ReductionTree`, `ReductionTree.UnitMultiplier`, `ReductionTree.Valid`), soundness
  (`reductionTree_sound`), the general-`k` unit-tail bound `≤ (k - 2) log a₁` under unit
  multipliers (`strategy_unit_tail_bound`), the `a_j ≤ 13` polynomial bound
  (`strategy_le_13_bound`), Proposition 5.1 (`prop_general_strategy`,
  `prop_general_strategy_after_keyTransform`, plus joint non-vacuity witness
  `prop_general_strategy_nonvacuous`), and the Section 5 Open Problem (`openProblemFastLogA`).

### Reusable Library Modules (`PaperLib`)

- **`PaperLib/NumberTheory/Denumerant/ConstantTerm.lean`**: Laurent series geometric
  expansions, denumerant constant-term identity (`Nat.denumerant_eq_constTerm_laurentSeries`),
  partial fraction decomposition (`RatFunc.partialFraction_one_sub_C_mul_X_pow`,
  `RatFunc.partialFraction_coeff_unique`, corresponding to Section 2 Proposition 2.1),
  constant-term extraction (`LaurentSeries.constTerm_algebraMap_ratFunc_partialFraction`), and
  the exponential Todd constant-term identity (`LaurentSeries.constTerm_exp_diff_div_one_sub`).
- **`PaperLib/NumberTheory/Denumerant/KeyTransformation.lean`**: Underlined constant-term
  operator (`RatFunc.underlinedConstTerm`), Corollary 2.2 identities
  (`LaurentSeries.constTerm_eq_sum_underlinedConstTerm`,
  `RatFunc.sum_underlinedConstTerm_eq_eval_zero_of_proper`,
  `RatFunc.underlinedConstTerm_eq_neg_sum_of_proper`), rational-function power substitution
  (`RatFunc.substZPow`), and Theorem 2.3 — the Xin–Zhang key transformation
  (`RatFunc.underlinedConstTerm_keyTransform`).
