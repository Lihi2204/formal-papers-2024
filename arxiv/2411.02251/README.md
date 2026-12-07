# Formalization of arXiv:2411.02251

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** Parks: A Doubly Infinite Family of NP-Complete Puzzles and Generalizations of A002464
**Authors:** Igor Minevich, Gabe Cunningham, Aditya Karan, Joshua V. Gyllinsky
**Paper:** https://arxiv.org/abs/2411.02251 (`arXiv:2411.02251v1`)

## Overview

This package formalizes the results of `arXiv:2411.02251` in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), covering:

- Core definitions of $(c, r)$-tree Parks puzzles, grid-contiguity (`IsContiguous`), divisibility size limit (`c * n = r * m`), $90^\circ$ rotation equivalence between row-park and column-park puzzles, and the worked $6 \times 6$ $1$-tree example (`Defs.lean`).
- Minimal nontrivial grid size $4c \times 4r$ (besides $1 \times 1$ for $c = r = 1$) and complete classification of the two disjoint Shuriken configurations (`Shuriken.lean`, Theorem `\label{thm:smallest_size}`).
- Binary polynomial-time encoding (`encParksInstance`), bounded-BFS contiguity decision procedure in `P`, and `NP` membership of general, $(c, r)$-tree, and contiguous $(c, r)$-tree Parks (`InNP.lean`).
- Polynomial-time Karp reduction from `ExactThreeSAT` to contiguous $(c, r)$-tree Parks for all positive `(c, r)`, including well-formedness, polynomial-time computability, grid-contiguity, completeness, soundness, and `NPComplete` (`Reduction.lean`, `ReductionPolyTime.lean`, `ReductionRows.lean`, `ReductionWhiteContiguity.lean`, `ReductionContiguity.lean`, `ReductionTree.lean`, `ReductionTreeCounts.lean`, `ReductionCompleteness.lean`, `ReductionSoundness.lean`, `NPComplete.lean`).
- Configuration counts $c_{(c, r)}(m, n)$, unlabeled puzzle counts ${mn \brace m}$, exact non-contiguous $4 \times 4$ solution counts ($15{,}204{,}352$, $31{,}981{,}568$, $30{,}408{,}704$), OEIS A002464 bijection, Abramson–Moser explicit formula `\label{eqn:explicit}`, Riordan recurrence `\label{rec_rel}` (via WZ telescoping), and Table 1 values for $4 \le n \le 13$ (`Counting.lean`, `RunCount.lean`, `AbramsonMoser.lean`, `Riordan.lean`).

## Modules

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2411_02251.Defs` | Core puzzle definitions, size limit, $90^\circ$ rotation, worked $6 \times 6$ example |
| `Papers.arxiv_2411_02251.Shuriken` | Minimal size $4c \times 4r$ and Shuriken uniqueness (`thm:smallest_size`) |
| `Papers.arxiv_2411_02251.InNP` | Binary encoding, BFS contiguity in `P`, `NP` membership |
| `Papers.arxiv_2411_02251.Counting` | $c_{(c, r)}(m, n)$, Stirling count ${mn \brace m}$, $4 \times 4$ counts, Section 8 range analysis |
| `Papers.arxiv_2411_02251.RunCount` | King-permutation bijection (A002464) and run-count identity |
| `Papers.arxiv_2411_02251.AbramsonMoser` | Abramson–Moser explicit formula (`eqn:explicit`) |
| `Papers.arxiv_2411_02251.Riordan` | Riordan recurrence (`rec_rel`) and Table 1 ($4 \le n \le 13$) |
| `Papers.arxiv_2411_02251.Reduction` | Reduction `reduceExactThreeSAT`, helper arithmetic, and well-formedness |
| `Papers.arxiv_2411_02251.ReductionPolyTime` | Polynomial-time computability of `reduceExactThreeSAT` |
| `Papers.arxiv_2411_02251.ReductionRows` | Band coordinate lookup and `clauseSpec_bounds` |
| `Papers.arxiv_2411_02251.ReductionWhiteContiguity` | White-park row-step contiguity helpers for bands 1–3 |
| `Papers.arxiv_2411_02251.ReductionContiguity` | Grid-contiguity of all reduced parks (`reduceExactThreeSAT_isContiguous`) |
| `Papers.arxiv_2411_02251.ReductionTree` | Explicit tree-set construction `reducedTreePred` and king non-adjacency |
| `Papers.arxiv_2411_02251.ReductionTreeCounts` | Row (`r`) and column (`c`) tree counts for `reducedTreePred` |
| `Papers.arxiv_2411_02251.ReductionCompleteness` | Completeness (`SAT → Parks`) of `reduceExactThreeSAT` |
| `Papers.arxiv_2411_02251.ReductionSoundnessBars` | Bar-forcing lemmas, row/column bounds, and non-white accounting |
| `Papers.arxiv_2411_02251.ReductionSoundness` | IFF-gate filler forcing and variable-parity forcing (`iffGate_var_forced`) |
| `Papers.arxiv_2411_02251.NPComplete` | Soundness (`Parks → SAT`), `parks_npComplete`, `contiguousParks_npComplete` |

## Formalization Notes

- **Section 8 reduced-size range (`main_ieee.tex:1098`, `arXiv:2411.02251`)**: In Section 8, the discussion of the reduced grid dimensions $(c'i, r'i)$ where $c' = c / \gcd(c, r)$ and $r' = r / \gcd(c, r)$ states the condition $0 < c'i < 4c$ followed by the parenthetical "(i.e. $0 < i < \gcd(c, r)$)" and remarks that $c_{(c, r)}(c'i, r'i) = 0$ for all such $i$. Two minor issues occur in that sentence:
  1. Because $c' = c / \gcd(c, r)$, the inequality $0 < c'i < 4c$ is equivalent to $0 < i < 4\gcd(c, r)$ rather than $0 < i < \gcd(c, r)$ (for instance, at $c = r = 2$ and $i = 2$, $c'i = 2 < 8 = 4c$ while $i = \gcd(c, r)$; proved in `Papers.arxiv_2411_02251.section8_reduced_range_iff` and `Papers.arxiv_2411_02251.section8_gcd_bound_counterexample`).
  2. At $c = r = 1$ and $i = 1$, the trivial $1 \times 1$ grid lies in the range $0 < c'i < 4c$ yet has $c_{(1, 1)}(1, 1) = 1 \neq 0$ (`Papers.arxiv_2411_02251.section8_vanishing_c1r1_counterexample`). Excluding the trivial $(c, r, i) = (1, 1, 1)$ case, `Papers.arxiv_2411_02251.configCount_reduced_eq_zero` proves the sharp vanishing theorem $c_{(c, r)}(c'i, r'i) = 0$ for all $0 < i < 4\gcd(c, r)$ with $\neg(c = 1 \wedge r = 1 \wedge i = 1)$.

## Source & Attribution

- **Title:** Parks: A Doubly Infinite Family of NP-Complete Puzzles and Generalizations of A002464
- **Authors:** Igor Minevich, Gabe Cunningham, Aditya Karan, Joshua V. Gyllinsky
- **Original copyright:** Copyright (c) 2024 the author(s)
- **Source:** https://arxiv.org/abs/2411.02251 (`arXiv:2411.02251`)
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty disclaimer:** As stated in Section 5 of the CC BY 4.0 legal code, the original work is provided "as-is", without warranties of any kind.
- **Modifications:** Adapted work (AI-generated Lean 4 formalization) translating and formalizing the mathematical definitions, statements, and proofs in Lean 4.
- **Non-endorsement:** No endorsement of this formalization by the original authors is implied.
