# Stack-Sorting with Dotted-Pattern-Avoiding Stacks (`arXiv:2411.11914v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hansen Shieh, Michael Yang, and Ashley Yu, *Stack-Sorting with Dotted-Pattern-Avoiding Stacks* (`arXiv:2411.11914v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All entries below refer to the compiled LaTeX source of `arXiv:2411.11914v2` (Hansen Shieh, Michael Yang, Ashley Yu, *Stack-Sorting with Dotted-Pattern-Avoiding Stacks*).

### 1. Corollary 5.1 (`highmin.tex:6-10`): "highly sorted" vs. `(n - 2)`-stack-sortable

- **Compiled source**: `highmin.tex`, lines 6–10 (`arXiv:2411.11914v2`), read together with the definitions in `introduction.tex:7` and `nutsandbolts.tex:12`.
- **Note**: In `introduction.tex:7` and `nutsandbolts.tex:12`, a permutation is defined to be *$t$-sorted* if it lies in the image $s_M^t(S_n)$, and *highly sorted* if it is $t$-sorted for $t$ close to $\mathrm{ord}_{s_M}(S_n)$. Under this definition, Theorem 5.2 shows that for every $n \ge 2$ the $(n-2)$-sorted image $s_{1\dot{2}}^{n-2}(S_n)$ has cardinality $2$, not $(n-1)((n-1)!)$. In the proof of Corollary 5.1 (`highmin.tex:9`), the authors actually evaluate the number of **$(n-2)$-stack-sortable** permutations from Theorem 3.4, which equals $(n-1)((n-1)!)$ for $n \ge 2$, and refer to that complement of the minimally sorted set as "highly sorted".
- **Lean counterexample**: `Papers.arxiv_2411_11914.card_highlySorted_oneDotTwoStackSort_three_counterexample` in `Papers/arxiv_2411_11914/HighMin.lean` verifies at $n = 3$ that the number of $(3-2)$-sorted permutations under $s_{1\dot{2}}$ is $2 \ne (3-1)(3-1)! = 4$.
- **Amended statements**:
  - `Papers.arxiv_2411_11914.card_nSubTwo_stackSortable_oneDotTwo` proves that for all $n \ge 2$, the number of $(n-2)$-stack-sortable permutations under $s_{1\dot{2}}$ is $(n-1)((n-1)!)$.
  - `Papers.arxiv_2411_11914.card_highlySorted_oneDotTwoStackSort` proves that for all $n \ge 2$, the number of $(n-2)$-sorted permutations under $s_{1\dot{2}}$ is $2$.

### 2. Corollary 5.1 (`highmin.tex:6-10`) & `nutsandbolts.tex:10`: `n = 2` boundary for positive-integer `ord`

- **Compiled source**: `highmin.tex`, lines 6–10, and `nutsandbolts.tex`, lines 10 and 14 (`arXiv:2411.11914v2`).
- **Note**: In `nutsandbolts.tex:10`, $\mathrm{ord}_{s_M}(P)$ is defined as the smallest *positive* integer $k \ge 1$ such that $(s_M)^k(\pi)$ is periodic for every $\pi \in P$, and `nutsandbolts.tex:14` defines $\pi \in S_n$ to be minimally sorted if $\mathrm{ord}_{s_M}(\{\pi\}) = \mathrm{ord}_{s_M}(S_n)$. At $n = 2$, the identity permutation $12$ is already a fixed point, so requiring $k \ge 1$ forces $\mathrm{ord}_{s_{1\dot{2}}}(\{12\}) = 1 = \mathrm{ord}_{s_{1\dot{2}}}(\{21\}) = \mathrm{ord}_{s_{1\dot{2}}}(S_2)$. Thus both permutations in $S_2$ are minimally sorted under the positive-integer convention, giving $2 \ne (2-1)! = 1$.
- **Lean counterexample**: `Papers.arxiv_2411_11914.card_minimallySorted_oneDotTwoStackSort_two_counterexample` in `Papers/arxiv_2411_11914/HighMin.lean` proves that at $n = 2$ under `orderOfSet`, there are $2 \ne (2-1)!$ minimally sorted permutations.
- **Amended statements**:
  - Under the literal positive-integer convention `orderOfSet`, `Papers.arxiv_2411_11914.card_minimallySorted_oneDotTwoStackSort` proves that the count of minimally sorted permutations under $s_{1\dot{2}}$ is $(n-1)!$ for all $n \ge 3$.
  - Under the nonnegative-integer convention `orderOfSetZero` (allowing $k = 0$ for already-periodic points), `Papers.arxiv_2411_11914.card_minimallySortedZero_oneDotTwoStackSort` proves that the count is $(n-1)!$ for all $n \ge 1$.

## Source & Attribution

- **Title**: *Stack-Sorting with Dotted-Pattern-Avoiding Stacks*
- **Author(s)**: Hansen Shieh, Michael Yang, Ashley Yu
- **Copyright**: Copyright © 2025 Hansen Shieh, Michael Yang, Ashley Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11914 (`arXiv:2411.11914v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled theorems, propositions, lemmas, and corollaries in Sections 1–5 of `arXiv:2411.11914v2` are formally proved, and both open conjectures in Section 6 (Conjecture 6.1, Conjecture 6.2) are formalized as named `Prop` definitions with verified small-$n$ cases (`n = 1, 2, 3`). Two statement discrepancies in Corollary 5.1 are documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes`.
- **Namespace & Carriers**: Every declaration lives in `namespace Papers.arxiv_2411_11914` and is stated directly on canonical permutation-pattern carriers: `Equiv.Perm (Fin n)`, `PatternPerm`, `IsOrderIsomorphic`, `Equiv.Perm.toWord`, `Equiv.Perm.ofWord`, `Equiv.Perm.stackSort`, `Equiv.Perm.IsLeftToRightMaxAt`, and `Equiv.Perm.IsLeftToRightMinAt`.

## Section-to-Module Mapping

| Paper Section / Source File | Compiled Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §1–2 (`introduction.tex`, `nutsandbolts.tex`) | Barred/dotted avoidance, `s_{\dot{\tau}}`, machines, Figure 2, Theorem 2.1 | `Papers/arxiv_2411_11914/Basic.lean` | `BarredPattern`, `DottedPattern`, `listWeaklyAvoidsBarred`, `listAvoidsDotted`, `dottedStackSort`, `oneDotTwoStackSort`, `twoDotOneStackSort`, `oneDotTwoMachine`, `twoDotOneMachine`, `oneDotTwoStackSort_eq_dotOneTwoStackSort`, `dotTwoOneStackSort_eq_twoDotOneStackSort`, `oneDotTwoStackSort_3124_witness`, `orderOfSet`, `orderOfSetZero`, `IsHighlySorted`, `IsMinimallySorted` |
| §2–3 (`nutsandbolts.tex`, `tstacksortable.tex`) | `inc`, `ins_i`, peak/valley runs, Proposition 3.1, Proposition 3.5 | `Papers/arxiv_2411_11914/Runs.lean` | `incWord`, `insPerm`, `insEquiv`, `extendLast`, `peakRuns`, `valleyRuns`, `head_mem_peakRuns_iff_lmax`, `head_mem_valleyRuns_iff_lmin`, `toWord_oneDotTwoStackSort`, `toWord_twoDotOneStackSort` |
| §3 (`tstacksortable.tex`) | Lemma 3.2, Lemma 3.3, Theorem 3.4, Theorem 3.6 | `Papers/arxiv_2411_11914/TStackSortable.lean` | `isMapTStackSortable_oneDotTwo_pred`, `filter_ne_zero_toWord_oneDotTwoStackSort_insPerm`, `isOrderIsomorphic_oneDotTwoStackSort_insPerm`, `card_tStackSortable_oneDotTwo`, `card_tStackSortable_twoDotOne` |
| §4 (`machines.tex`) | Lemma 4.1, Theorem 4.2, Lemma 4.3, Theorem 4.4 | `Papers/arxiv_2411_11914/Machines.lean` | `twoDotOneMachine_eq_one_iff`, `card_twoDotOneMachine_sortable`, `twoDotOneMachine_fixed_iff`, `a007476`, `card_twoDotOneMachine_fixed` |
| §5 (`highmin.tex`:4–19) | `ord_{s_{1\dot{2}}}(S_n)`, Corollary 5.1 (repaired + counterexamples), Theorem 5.2 | `Papers/arxiv_2411_11914/HighMin.lean` | `orderOfSet_oneDotTwoStackSort_univ`, `orderOfSetZero_oneDotTwoStackSort_univ`, `card_nSubTwo_stackSortable_oneDotTwo`, `card_minimallySorted_oneDotTwoStackSort`, `card_minimallySortedZero_oneDotTwoStackSort`, `card_highlySorted_oneDotTwoStackSort`, `range_iterate_oneDotTwoStackSort_sub_two` |
| §5–6 (`highmin.tex`:23–91, `future_directions.tex`) | Lemma 5.3, Theorem 5.4, Conjecture 6.1, Conjecture 6.2 | `Papers/arxiv_2411_11914/MachineHighMin.lean` | `isMapTStackSortable_oneDotTwoMachine_div_two`, `range_iterate_oneDotTwoMachine_even`, `range_iterate_oneDotTwoMachine_odd`, `OneDotTwoMachineSortableConjecture`, `TwoDotOneMachineEventuallyFixedConjecture` |
