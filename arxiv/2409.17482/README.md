# On a Conjecture About Pattern Avoidance of Cycle Permutations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Junyao Pan's paper *"On a conjecture about pattern avoidance of cycle permutations"* (`arXiv:2409.17482v1`).

## Source & Attribution

- **Title**: *On a conjecture about pattern avoidance of cycle permutations*
- **Author(s)**: Junyao Pan
- **Copyright**: Copyright © 2024 Junyao Pan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.17482 (`arXiv:2409.17482v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

For a full-cycle permutation $\pi \in S_n$ written in one-line notation $\pi_1 \pi_2 \cdots \pi_n$ and in cyclic forms $(c_i, c_{i+1}, \dots, c_n, c_1, \dots, c_{i-1})$, let $\mathcal{A}^\circ_n(\sigma; \tau)$ denote the set of full cycles avoiding $\sigma$ in one-line notation and avoiding $\tau$ in every cycle form (modeled by `Equiv.Perm.cyclicAvoidsFinset n σ τ`).

This formalization establishes **unconditionally under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) that

$$\bigl|\mathcal{A}^\circ_n(2431; 1324)\bigr| = P_{n-1} \qquad \text{for every integer } n \ge 1,$$

where $P_0 = 0$, $P_1 = 1$, and $P_n = 2P_{n-1} + P_{n-2}$ is the $n$-th Pell number (`Nat.pell`), resolving the conjecture of Archer, Borsh, Bridges, Graves, and Jeske (`Conjecture 1.1` / `Theorem 1.2` of `arXiv:2409.17482v1`).

All definitions, equations, structural lemmas, explicit bijections, small-order base cases, and main theorems from `main.tex` are proved with zero `sorry`s and zero non-standard axioms.

## Module Structure

| Module | Paper correspondence | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2409_17482.lean` | Umbrella export (`arXiv:2409.17482v1`) | Re-exports all modules below |
| `Papers/arxiv_2409_17482/CycleStructure.lean` | Section 2: `Fact 2.1`, Eqs. `(2.1)`–`(2.2)` | `cyclicAvoidsAtTwo`, `cyclicAvoidsAtTwoAtThree`, `sum_card_cyclicAvoidsAtTwo`, `sum_card_cyclicAvoidsAtTwoAtThree`, `fact_cyclicAvoids2431_1324_block_split` |
| `Papers/arxiv_2409_17482/Lemma24.lean` | Section 2: `Lemma 2.4` | `cyclicAvoidsAtTwoAtThree_eq_empty`, `card_cyclicAvoidsAtTwoAtThree_eq_zero` |
| `Papers/arxiv_2409_17482/BlockWords.lean` | Section 2: `Lemma 2.2` block maps & `1324`-avoidance | `shrinkCycleWord`, `expandCycleWord`, `val_tail_eq_of_mem_atTwo`, `expandCycleWord_avoids_perm1324` |
| `Papers/arxiv_2409_17482/BlockOneLine.lean` | Section 2: `Lemma 2.2` one-line `2431`-avoidance | `expandCycleWord_oneLine_avoids_perm2431` |
| `Papers/arxiv_2409_17482/Lemma22.lean` | Section 2: `Lemma 2.2` | `cyclicAvoidsAtTwoEquiv`, `card_cyclicAvoidsAtTwo_eq` |
| `Papers/arxiv_2409_17482/ShiftWords.lean` | Section 2: `Lemma 2.3` & `Lemma 2.5` shift maps | `shiftDownCycleWord`, `shiftUpCycleWord`, `shiftCycleWord_avoids_perm1324_iff`, `shiftCycleWord_oneLine_rel` |
| `Papers/arxiv_2409_17482/ShiftBijections.lean` | Section 2: `Lemma 2.3`, `Lemma 2.5` | `cyclicAvoidsAtTwoAtThreeEndEquiv`, `card_cyclicAvoidsAtTwoAtThree_end`, `cyclicAvoidsAtTwoAtThreeStartEquiv`, `card_cyclicAvoidsAtTwoAtThree_start` |
| `Papers/arxiv_2409_17482/PellEnumeration.lean` | Section 1: `Conjecture 1.1`, `Theorem 1.2`; Section 2 recurrence & base cases | `card_cyclicAvoids2431_1324_one`..`four`, `card_cyclicAvoids2431_1324_recurrence`, `card_cyclicAvoids2431_1324_eq_pell`, `archerCycleAvoidancePellConjecture`, `archerCycleAvoidancePellConjecture_holds` |

Supporting reusable definitions for full-cycle permutations, standard and shifted cycle forms, and `cyclicAvoidsFinset` live in `PaperLib/Combinatorics/PermutationPattern/CycleAvoidance.lean`; Pell numbers (`Nat.pell`) live in `PaperLib/NumberTheory/FibonacciPolynomial/Lucas.lean`.
