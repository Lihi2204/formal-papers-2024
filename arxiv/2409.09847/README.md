# The Pattern Complexity of the Squiral Tiling (`arXiv:2409.09847v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Johan Nilsson, *The Pattern Complexity of the Squiral Tiling*
(`arXiv:2409.09847v1`, 2024-09-15). All declarations live in `namespace Papers.arxiv_2409_09847`
and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
additional axioms.

## Overview & Scope

Every definition, example, lemma, table of values, recurrence system, and theorem in
`squiral.tex` is formalized, including:

- the $3 \times 3$ block substitution $\mu$ (`def:mu`), finite supertiles $T_n := \mu^n(\mathtt{0})$
  (`eq:DefTnBlock`), and the infinite squiral tiling $T$ on $\mathbb{Z} \times \mathbb{Z}$ as the
  product-topology limit of centered supertiles;
- subpatterns, finite and infinite pattern sets $P(S, m \times n)$, the inclusion lemma
  (`lemma:inclusion`), and the unique plateau lemma (`lemma:uniqueplateau`);
- kernel-verified enumeration of small pattern sets (`ex:patterncount`) and pairwise disjointness
  of the nine phase-restricted sets $P_{i,j}(T, m \times n)$ (`eq:defofPij`, `ex:disjointPij`,
  `lemma:disjointPij`);
- the pattern-extension example (`ex:extension`) and general extension lemma (`lemma:extension`);
- the nine coupled ternary recurrences for $A_n, B_n, C_n$ (`eq:recA3n2`–`eq:recC3n`) and all $30$
  initial entries of `table:initialvalues` ($n = 1, \dots, 10$), together with a formal disproof
  and repair of a typographical mismatch in the intermediate $|P_{1,1}|$ sum of `eq:recA3n` (see
  [Formalization Notes](#formalization-notes));
- the three-case inductive proof of $B_n = C_n$ (`lemma:BequalsC`), the $9$-equation reduced
  rational recurrence (`eq:rec`), the $5$-equation simplified integer recurrence (`eq:simprec`),
  and strong-induction uniqueness;
- the exponent functions $\alpha(n) = \lfloor \log_3(n - 2) \rfloor$ and
  $\beta(n) = \lfloor \log_3((n - 2) / 2) \rfloor$, all entries of `table:alphabetavalues1`–`3`,
  verification of the closed form on `eq:simprec`, the closing remark at $n = 245$, and the main
  theorem (`thm:main`, `eq:main`).

## Module Map

- `Papers/arxiv_2409_09847.lean`: top-level umbrella re-exporting all modules below.
- `Papers/arxiv_2409_09847/Tiling.lean`: substitution $\mu$, supertiles $T_n$, infinite squiral
  tiling $T$, convergence, fixed-point identity, and transpose symmetry.
- `Papers/arxiv_2409_09847/Preliminaries.lean`: subpattern extraction, `finitePatterns`,
  `squiralPatterns`, `lemma:inclusion`, and `lemma:uniqueplateau`.
- `Papers/arxiv_2409_09847/BitTrie.lean`: persistent binary trie with cardinality and disjointness
  certification.
- `Papers/arxiv_2409_09847/PhasePatterns.lean`: phase sets `phasePatterns` (`eq:defofPij`),
  modulo-3 periodicity, `ex:extension`, and `lemma:extension`.
- `Papers/arxiv_2409_09847/PatternCode.lean`: bitmask encoding and decoding of rectangular binary
  patterns.
- `Papers/arxiv_2409_09847/TileTrie.lean`: trie-based extraction and cardinality certification for
  supertile subpatterns.
- `Papers/arxiv_2409_09847/SmallPlateaus.lean`: exact plateaus and pattern counts for
  `ex:patterncount` and small dimensions ($n \le 4$).
- `Papers/arxiv_2409_09847/PhaseDisjointness.lean`: pairwise disjointness of $4 \times 4$ phase
  sets (`ex:disjointPij`) and general $m, n \ge 4$ (`lemma:disjointPij`).
- `Papers/arxiv_2409_09847/CoupledRecurrence.lean`: sequences $A_n, B_n, C_n$, coupled recurrences
  `eq:recA3n2`–`eq:recC3n`, disproof (`erratum_recA3n_middle_sum_false`) and repair
  (`squiralA_three_mul_middle_repair`) for `eq:recA3n`, and all $30$ values of
  `table:initialvalues`.
- `Papers/arxiv_2409_09847/ReducedRecurrence.lean`: inductive proof of `lemma:BequalsC`, rational
  recurrence `eq:rec`, simplified integer recurrence `eq:simprec`, and uniqueness.
- `Papers/arxiv_2409_09847/AlphaBeta.lean`: `alphaExp`, `betaExp`, `table:alphabetavalues1`–`3`,
  closed-form verification on `eq:simprec`, and `alphaExp_245`.
- `Papers/arxiv_2409_09847/MainTheorem.lean`: `theorem_main`, `theorem_main_int`,
  `squiralA_formula_real`, `squiralA_formula_int`, `squiralA_formula_natLog`, and `squiralA_245`.

## Source & Attribution

- **Title**: *The Pattern Complexity of the Squiral Tiling*
- **Author(s)**: Johan Nilsson
- **Copyright**: Copyright © 2024 Johan Nilsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09847 (`arXiv:2409.09847v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Johan Nilsson, *The Pattern Complexity of the Squiral Tiling*, `arXiv:2409.09847v1`
(`squiral.tex`, 2024-09-15).

### 1. Typographical mismatch in the intermediate $P_{1,1}$ sum of `eq:recA3n`

- **Location**: `squiral.tex`, lines 484–488.
- **Printed statement**: In the second displayed line of `eq:recA3n`, the nine phase terms
  $|P_{i,j}(T, (3n) \times (3n))|$ ($i, j \in \{1, 2, 3\}$) are expanded into $|P_{1,1}|$ terms as:
  $$
  \begin{aligned}
  A_{3n} &= |P_{1,1}(T, (3n)\times(3n))| + |P_{1,1}(T, (3n)\times(3n+3))|
          + |P_{1,1}(T, (3n)\times(3n+3))| \\
         &\quad + |P_{1,1}(T, (3n)\times(3n+3))| + |P_{1,1}(T, (3n+3)\times(3n+3))|
          + |P_{1,1}(T, (3n)\times(3n+3))| \\
         &\quad + |P_{1,1}(T, (3n+3)\times(3n))| + |P_{1,1}(T, (3n+3)\times(3n+3))|
          + |P_{1,1}(T, (3n+3)\times(3n+3))|.
  \end{aligned}
  $$
  Positions $(2, 1)$ (line 485, second term) and $(2, 3)$ (line 486, second term) are printed as
  $|P_{1,1}(T, (3n)\times(3n+3))|$ instead of $|P_{1,1}(T, (3n+3)\times(3n))|$ and
  $|P_{1,1}(T, (3n+3)\times(3n+3))|$, respectively.
- **Discrepancy**: Using $|P_{1,1}(T, (3n)\times(3n))| = A_n$,
  $|P_{1,1}(T, (3n)\times(3n+3))| = B_n$, $|P_{1,1}(T, (3n+3)\times(3n))| = C_n$, and
  $|P_{1,1}(T, (3n+3)\times(3n+3))| = A_{n+1}$, the printed intermediate sum evaluates to
  $A_n + 4 B_n + C_n + 3 A_{n+1}$. At $n = 2$, this equals
  $A_2 + 4 B_2 + C_2 + 3 A_3 = 14 + 4 \cdot 36 + 36 + 3 \cdot 70 = 404 \ne 438 = A_6$.
- **Formal disproof**: `Papers.arxiv_2409_09847.erratum_recA3n_middle_sum_false`
  (`Papers/arxiv_2409_09847/CoupledRecurrence.lean`), proved under standard Lean axioms.
- **Repair and downstream impact**: Replacing the $(2, 1)$ term with
  $|P_{1,1}(T, (3n+3)\times(3n))|$ and the $(2, 3)$ term with
  $|P_{1,1}(T, (3n+3)\times(3n+3))|$ matches both `fig:recA3n` (`squiral.tex:497–567`) and the
  final line of `eq:recA3n` (`squiral.tex:490–492`), which already states the correct identity
  $A_{3n} = A_n + 2 B_n + 2 C_n + 4 A_{n+1}$. Formalized in
  `Papers.arxiv_2409_09847.squiralA_three_mul_middle_repair` and
  `Papers.arxiv_2409_09847.squiralA_three_mul`. All downstream recurrences and Theorem 1
  (`thm:main`) are unaffected.
