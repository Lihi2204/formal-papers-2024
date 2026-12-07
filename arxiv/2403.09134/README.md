# Local Enumeration and Majority Lower Bounds (`arXiv:2403.09134`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohit Gurumukhani, Ramamohan Paturi, Pavel Pudlák, Michael Saks, and Navid
Talebanfard, *Local Enumeration and Majority Lower Bounds* (`arXiv:2403.09134`), proved completely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Local Enumeration and Majority Lower Bounds*
- **Author(s)**: Mohit Gurumukhani, Ramamohan Paturi, Pavel Pudlák, Michael Saks, Navid Talebanfard
- **Copyright**: Copyright © 2024 Mohit Gurumukhani, Ramamohan Paturi, Pavel Pudlák, Michael Saks, Navid Talebanfard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09134 (`arXiv:2403.09134v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

All definitions and theorems are formulated directly on canonical `Mathlib`, `Cslib`, and
`CslibFrontier` carriers:

- Propositional CNFs and clauses: `Cslib.Logic.PL.Literal`, `Cslib.Logic.PL.Clause`,
  `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.CNF.eval`, `Cslib.Logic.PL.CNF.Satisfiable`.
- Bitstrings, Hamming weight/distance, and Majority: `Cslib.BitString`, `Cslib.BitString.weight`,
  `Cslib.BitString.hammingDist`, `Cslib.majority`, `Cslib.majority_eq_true_iff`.
- Depth-3 circuits (`Σ^k_3`): `Cslib.Circuits.Boolean.AltFormula n 3` and
  `Cslib.Circuits.Boolean.AltFormula.eval .or`.

## Module Overview

- `Papers/arxiv_2403_09134/Defs.lean`: `k`-CNFs, clean/uniform/monotone CNFs, transversals `τ(F)`
  and `Γ(F)`, `flipCNF` reduction, uniform padding (`exists_uniform_kCNF`), `Σ^k_3` Majority
  lower-bound reduction (`sigma3k_majority_lower_bound_of_enum_bound`) and `k`-SAT reduction
  (`ksatDecideFromEnum_eq_true_iff`), and the `Maj_{n,k}` block lower bound
  (`numMinTransversals_majBlockCNF`, `numMinTransversals_majBlockCNF_three` giving `6^m`).
- `Papers/arxiv_2403_09134/RecurrenceBase.lean`: Constants around `λ = 1 / √3`, `mPrimeReal`,
  `mPrimeFormula`, `FMin`, the non-monotone recurrence `L(w, d, y)`, and the `y = 0` envelope
  `G(w, d)` (`lem:Lwdo-0`).
- `Papers/arxiv_2403_09134/Recurrence.lean`: The 5-branch envelope `H(w, d, y)` (`L_le_piecewise`,
  `lem:Lwdo`), continuous optimization over the disjoint-clause count `m`
  (`pow_three_mul_L_le_monotone_bound`), and explicit numerical bounds for Theorem 1 and
  `(8 + 5 * √3)^(1/6) ∈ (1.598, 1.5982)` (`enum3_half_base_bounds`, `two_div_enum3_half_base_gt`).
- `Papers/arxiv_2403_09134/TransversalTree.lean`: `(k, X)`-trees, shoots, marking sets `M(e)` and
  `N_u(v)`, path/shoot/uniform weights, and transversal tree existence
  (`buildTransversalTree_isTransversalTree`, `buildTransversalTree_isRegular_of_monotone`).
- `Papers/arxiv_2403_09134/TreeSearch.lean`: Randomized `TreeSearch`, `EdgeOrdering`, exact
  survival probabilities `σ(e) = 2^{-|M(e)|}` (`edgeSurvivalProb_eq`) and
  `σ(P) = ∏ (|N_u(v)| + 1)^{-1}` (`survivalProb_eq_prod`, `fact:path-prob`),
  `numMinTransversals_le_treeSurvivalVal` (`fact:ntrans-tree`), `survivalProb_le_lam_pow_weight`
  (`path-pessim`), and `survivalProb_le_lam_pow_doubleWeight` (`lemma:double-marking-weight`).
- `Papers/arxiv_2403_09134/Monotone.lean`: Abstract marked ternary trees and `M'(w, d)`
  (`MPrime_eq_mPrimeFormula`, `thm:Mwd`), recursive single-marking bound
  (`singleMarkedValFrom_le_FMin`), greedy disjoint width-3 clauses, `monotone_pess_ntran`
  (`pess-ntran`), and `monotone_theorem1`.
- `Papers/arxiv_2403_09134/NonMonotone.lean`: Recursive double-marking value, fullness invariant
  (`hasFullnessProperty_after_prefix`, `lemma:disjoint-marking`), `doubleMarkedValFrom_le_L`
  (`claim:NMwd-recurrence`), `nonmonotone_NM_bound` (`lem:NMwdo`), and the modified canonical
  clause selector (`canonicalNonMonotoneSelector`).
- `Papers/arxiv_2403_09134/MainTheorem.lean`: `pess_nonmonotone_ntran` (`pess-nonmonotone-ntran`),
  Theorem 1 (`enum3_main_theorem`, `thm:main-result`), and the `Σ^3_3` Majority lower-bound
  Corollary (`sigma3_3_majority_lower_bound_even`, `sigma3_3_majority_lower_bound_odd`,
  `sigma3_3_majority_lower_bound_all`, `sigma3_3_majority_asymptotic`).
- `Papers/arxiv_2403_09134/BoundedNegations.lean`: Exact binomial-entropy bound
  (`sum_choose_le_two_pow_binEntropy`) and Theorem 2 (`thm:enum3negate`: positive-bounded half
  `thm_enum3negate_pos`, negative-bounded sharp repair `thm_enum3negate_neg_repaired`, and
  negative-bounded minimal-assignment counterexample `thm_enum3negate_neg_counterexample`).
- `Papers/arxiv_2403_09134/Examples.lean`: Compiling witnesses for the formalization notes below
  and joint non-vacuity examples (`joint_nonvacuity_majority_sigma3`, `joint_nonvacuity_theorem1`,
  `joint_nonvacuity_bounded_pos`).

## Main Results Mapped to the Paper

| Paper reference | Lean declaration (in `Papers.arxiv_2403_09134`) |
| --- | --- |
| Proposition 1 (`sections/introduction.tex:122-128`) | `sigma3k_majority_lower_bound_of_enum_bound`, `ksatDecideFromEnum_eq_true_iff` |
| `prop:monotone-k-cnf-uniform` | `exists_uniform_kCNF` |
| `Maj_{n,k}` lower bound (`sections/introduction.tex:147-159`) | `transversalNumber_majBlockCNF`, `numMinTransversals_majBlockCNF`, `numMinTransversals_majBlockCNF_three` |
| `prop:general-tree-existence` | `buildTransversalTree_isTransversalTree`, `buildTransversalTree_isRegular_of_monotone` |
| `fact:ntrans-tree` | `treeSearch_outputs_minTransversals_once`, `numMinTransversals_le_treeSurvivalVal` |
| `fact:path-prob` | `edgeSurvivalProb_eq`, `survivalProb_eq_prod` |
| `path-pessim` | `survivalProb_le_lam_pow_weight` |
| `lemma:double-marking-weight` | `survivalProb_le_lam_pow_doubleWeight` |
| `thm:Mwd` | `MPrime_eq_mPrimeFormula` |
| `pess-ntran` | `monotone_pess_ntran`, `monotone_theorem1` |
| `lem:Lwdo-0`, `lem:Lwdo` | `L_zero_le_G`, `L_zero_le_piecewise`, `L_le_mPrimeFormula`, `L_le_piecewise` |
| `claim:NMwd-recurrence`, `lem:NMwdo` | `doubleMarkedValFrom_le_L`, `nonmonotone_NM_bound` |
| `lemma:disjoint-marking` | `hasFullnessProperty_after_prefix` |
| `pess-nonmonotone-ntran` | `pess_nonmonotone_ntran` |
| Theorem 1 (`thm:main-result`) | `enum3_main_theorem` |
| Corollary (`Σ^3_3(Maj) ≥ 1.251^{n - o(n)}`) | `sigma3_3_majority_lower_bound_even`, `sigma3_3_majority_lower_bound_odd`, `sigma3_3_majority_lower_bound_all`, `sigma3_3_majority_asymptotic` |
| Binomial-entropy Proposition (`sections/3positivesat.tex:7-9`) | `sum_choose_le_two_pow_binEntropy` |
| Theorem 2 (`thm:enum3negate`, positive-bounded) | `thm_enum3negate_pos` |
| Theorem 2 (`thm:enum3negate`, negative-bounded repair & counterexample) | `thm_enum3negate_neg_repaired`, `thm_enum3negate_neg_counterexample` |

## Formalization Notes

During formalization of `arXiv:2403.09134`, the following source statements required clarification
or minor repair, each backed by compiling Lean witnesses under standard Lean axioms:

1. **Theorem 2 (`thm:enum3negate`, `sections/introduction.tex:271-274`,
   `sections/3positivesat.tex:11-29`)**: The statement in `arXiv:2403.09134` asks to enumerate all
   minimal satisfying assignments in `O(1.8204^n)` time for CNFs with at most 3 positive literals
   per clause *or* at most 3 negative literals per clause.
   - For CNFs with at most 3 *positive* literals per clause, the statement holds verbatim
     (`thm_enum3negate_pos`, using the cutoff `d(n) = ⌊127 n / 178⌋`).
   - For CNFs with at most 3 *negative* literals per clause, negating all literals transforms
     minimal satisfying assignments into *maximal* satisfying assignments. Literally enumerating
     minimal satisfying assignments cannot run in `O(1.8204^n)`: the monotone threshold CNF
     `thresholdCNF n ((n + 1) / 2)` has 0 negative literals per clause yet has
     `choose n ((n + 1) / 2) = Ω(2^n / n)` minimal satisfying assignments
     (`thm_enum3negate_neg_counterexample`). The sharp repaired statement enumerates all *maximal*
     satisfying assignments (and decides satisfiability) within `2 * 1.8204^n` expected leaves plus
     exhaustive checks (`thm_enum3negate_neg_repaired`).

2. **Theorem 1 at `t = n / 2` (`sections/introduction.tex:178`)**: At `t = n / 2`, the closed-form
   bound `3^{n/6} * M'(n/2, n/3)` evaluates exactly to `((8 + 5 √3)^{1/6})^n`
   (`monotone_bound_at_half_exact`). Numerically, `(8 + 5 √3)^{1/6} ≈ 1.598136...`, so it lies
   strictly inside `(1.598, 1.5982)` (`enum3_half_base_bounds`, `witness_enum3_half_rounding`)
   rather than below `1.598`. The formalized Theorem 1 (`enum3_main_theorem`) proves both the
   exact algebraic bound `((8 + 5 √3)^{1/6})^n` and the rounded upper bound `1.5982^n`. The
   resulting Majority lower-bound base `2 / (8 + 5 √3)^{1/6} ≈ 1.251458... > 1.251`
   (`two_div_enum3_half_base_gt`) is unaffected, and the Corollary `Σ^3_3(Maj) ≥ 1.251^{n - o(n)}`
   holds verbatim (`sigma3_3_majority_asymptotic`).

3. **Binomial-entropy Proposition (`sections/3positivesat.tex:7-9`)**: The displayed text has a
   sign typo (`+` instead of `-` in `-x log_2 x + (1 - x) log_2 (1 - x)`, which vanishes at
   `x = 1/2`, witnessed by `witness_binEntropy_sign_typo`) and writes `choose n k` instead of
   `choose n i` inside `∑_{i=0}^k`. The intended bound `∑_{i=0}^k choose n i ≤ 2^{n H_2(k / n)}`
   holds verbatim (`sum_choose_le_two_pow_binEntropy`).

4. **Lemma `lemma:double-marking-weight` (`sections/non-monotone.tex:104`)**: The statement prints
   the uniform weight `W^+(P)` in the exponent while its proof uses the actual path weight `W(P)`.
   On a 2-child root node, `σ(P) = 1 > λ = λ^{W^+(P) + W_{≥ 2}(P)}`
   (`witness_double_marking_uniform_weight_fails`). The intended bound with `W(P)` holds verbatim
   (`survivalProb_le_lam_pow_doubleWeight`), and all downstream results (`doubleMarkedValFrom_le_L`,
   `pess_nonmonotone_ntran`, Theorem 1) use `W(P)`.

5. **Envelope `H` and region `Q_1` in the proof of `lem:Lwdo`
   (`sections/non-monotone.tex:543, 549`)**: The printed definition of `H` omits `H_1` and region
   `Q_1` is written `w ≤ d + y` instead of `w ≤ d` (at `(w, d, y) = (0, 2, 1)`, `H_1 < H_2`, and
   at `(3, 2, 1)`, `H_2 < H_1`; witnessed by `witness_H_envelope_and_Q1`). Including all five
   branches `H_1, ..., H_5` with `Q_1 = {w ≤ d}` proves `lem:Lwdo` (`L_le_piecewise`) cleanly with
   the exact same closed-form piecewise bound.

6. **Case 1 of the proof of `pess-nonmonotone-ntran` (`sections/non-monotone.tex:212-226`)**: When
   `w > 2 t / 3`, pushing `m` up to `t / 3` crosses from Case 1 (`w ≤ t - m`) into Case 2
   (`t - m < w ≤ t + m`), and at `m = t / 3` the value `M'(w, 2 t / 3)` lies in the second branch
   rather than `0 ≤ w ≤ 2 t / 3`. The statement of `pess-nonmonotone-ntran` itself is true
   unconditionally, and `pow_three_mul_L_le_monotone_bound` proves it across all cases of `m`
   directly.
