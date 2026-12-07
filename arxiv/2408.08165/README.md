# Formalization of `arXiv:2408.08165v2` — *A technical note on finite best-worst random utility model representations*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`sorry`-free, `Mathlib`-only Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of Hans Colonius, *A technical note on finite best-worst random utility model representations* ([arXiv:2408.08165v2](https://arxiv.org/abs/2408.08165v2), Revised 16-09-2024).

## Formalization Notes

Reference: Hans Colonius, *A technical note on finite best-worst random utility model representations* (Revised 16-09-2024), [arXiv:2408.08165v2](https://arxiv.org/abs/2408.08165v2) (`Colonius_Technical_Note_on_BestWorstRUM_Rev_10-09-2024.tex`).

All items below concern compiled text prior to `\end{document}` (line 550) in `arXiv:2408.08165v2`.

---

### Note 1: Cumulative vs. Outer Ranking Sets in Lemma 9 and Table 1

1. **Location**: `arXiv:2408.08165v2`, Section 2, Lemma 9 (Eq. `(6)`, TeX lines 399–410) and Subsection 2.1, Table 1 (TeX lines 416–438).
   Lemma 9 states that for $B \subset A$ with $|A| - |B| \ge 2$ and distinct $a, b \in A \setminus B$,
   $$|\mathrm{S}(a~A \setminus B~b)| = (|B| + 1)! \times (|A \setminus B| - 2)!.$$

2. **Note**:
   In Definition 4 (TeX lines 322–325), $\mathrm{S}(a~A \setminus B~b)$ is defined as the set of all rankings $\pi \in \Pi_A$ in which $a$ is ranked highest and $b$ is ranked lowest within $A \setminus B$. Under Definition 4, elements of $B$ may fall either outside $[\pi(b), \pi(a)]$ or between $a$ and $b$, so by symmetry among the $|A \setminus B|(|A \setminus B| - 1)$ ordered distinct pairs in $A \setminus B$,
   $$|\mathrm{S}(a~A \setminus B~b)| = \frac{|A|!}{|A \setminus B|(|A \setminus B| - 1)}.$$
   For $|A| = 4$, this gives $|\mathrm{S}(a~A \setminus B~b)| = 4$ when $|B| = 1$ (since the single element of $B$ can occupy any of the $4$ slots relative to the $3$ elements of $A \setminus B$) and $|\mathrm{S}(a~A \setminus B~b)| = 12$ when $|B| = 2$ (matching the $12$ rankings explicitly enumerated in Example 6 on TeX lines 347–349), whereas $(|B| + 1)! \times (|A \setminus B| - 2)!$ evaluates to $2! \times 1! = 2$ and $3! \times 0! = 6$, respectively.

   As indicated by the proof paragraph on TeX lines 409–410 (*"there are $|B| + 1$ ways to partition [the elements in $B$] into elements ranking above $a$ and below $b$"*) and by the rankings listed in Table 1, $(|B| + 1)! \times (|A \setminus B| - 2)!$ counts the outer sub-collection
   $$\mathrm{S}_{\mathrm{outer}}(a~A \setminus B~b) := \bigcup_{\pi \in \Pi_B} \bigcup_{(\pi_1, \pi_2) = \pi} \mathrm{S}(\pi_1 a~(A \setminus B)~b \pi_2)$$
   of rankings in $\mathrm{S}(a~A \setminus B~b)$ in which every element of $B$ is ranked strictly above $a$ or strictly below $b$.

3. **Lean counterexamples** (`Papers/arxiv-2408.08165/RankingPartition.lean`):
   - `Papers.arxiv_2408_08165.card_bestWorstRankingSet_fin4_singleton_ne`: on `Fin 4` with $B = \{2\}$, $a = 0$, $b = 1$, `(bestWorstRankingSet (Finset.univ \ {2}) 0 1).card = 4 ≠ 2`.
   - `Papers.arxiv_2408_08165.card_bestWorstRankingSet_fin4_pair_ne`: on `Fin 4` with $B = \{2, 3\}$, $a = 0$, $b = 1$, `(bestWorstRankingSet (Finset.univ \ {2, 3}) 0 1).card = 12 ≠ 6`.

4. **Repaired Lean statements** (`Papers/arxiv-2408.08165/RankingPartition.lean`):
   - `Papers.arxiv_2408_08165.card_outerBestWorstRankingSet`: `(outerBestWorstRankingSet B a b).card = (B.card + 1).factorial * ((Finset.univ \ B).card - 2).factorial` for all $B \subseteq A$ and distinct $a, b \in A \setminus B$, together with the Table 1 partition `Papers.arxiv_2408_08165.univ_eq_biUnion_outerBestWorstRankingSet` and `Papers.arxiv_2408_08165.sum_card_outerBestWorstRankingSet_pair_eq_twenty_four`.
   - `Papers.arxiv_2408_08165.card_bestWorstRankingSet_mul`, `Papers.arxiv_2408_08165.card_bestWorstRankingSet_sdiff_eq_sum`, and `Papers.arxiv_2408_08165.card_bestWorstRankingSet_eq_outer_iff`: exact cardinality of `bestWorstRankingSet D a b` under Definition 4, showing equality with $(|B| + 1)! (|A \setminus B| - 2)!$ if and only if $B = \emptyset$.

---

### Note 2: Nonnegativity, Fixed-Pair Dependence, and Four-Alternative Sufficiency in Definition 8, Eq. (5), and Proposition 10

1. **Location**: `arXiv:2408.08165v2`, Section 2, Definition 8 and Eq. `(5)` (TeX lines 389–395) and Subsection 2.1, Proposition 10 (TeX lines 441–532).
   Proposition 10 defines, for $A = \{i, j, k, l\}$, $B \in \mathscr{P}(A, \le 2)$, and distinct $i, j \in A \setminus B$,
   $$\mathrm{P}[\pi \in \mathrm{S}(i~A \setminus B~j)] = \frac{K_{ij, B}}{|\mathrm{S}(i~A \setminus B~j)|},$$
   and claims that $\mathrm{P}$ extends to a probability measure on $\mathscr{P}(\Pi_A)$ satisfying (a) $\mathrm{P}(\Pi_A) = 1$ and (b) $BW_B(i, j) = \mathrm{P}[\mathrm{S}(i~B~j)]$.

2. **Statement discrepancies**:
   - **Outer cell domain and complement notation**: As in Note 1 and Table 1, partitioning $\Pi_A$ for a fixed pair $\{i, j\}$ uses the disjoint outer cells $\mathrm{S}_{\mathrm{outer}}(i~A \setminus B~j)$ and $\mathrm{S}_{\mathrm{outer}}(j~A \setminus B~i)$ for $B \subseteq A \setminus \{i, j\}$ (whereas the cumulative sets $\mathrm{S}(i~A \setminus B~j)$ overlap across $B$), and Proposition 10(b) on TeX line 449 writes $BW_B(i, j) = \mathrm{P}[\mathrm{S}(i~B~j)]$ for $B \in \mathscr{P}(A, \le 2)$ and $i, j \in A \setminus B$ where $BW_{A \setminus B}(i, j) = \mathrm{P}[\mathrm{S}(i~A \setminus B~j)]$ (i.e., $BW_D(i, j) = \mathrm{P}[\mathrm{S}(i~D~j)]$ for $D = A \setminus B \supseteq \{i, j\}$, matching TeX lines 518–521) is intended.
   - **Nonnegativity of Block–Marschak polynomials**: Definition 1 allows best-worst choice probability systems whose Block–Marschak polynomials $K_{ij, B}$ take negative values. Without $K_{ij, B} \ge 0$ and $K_{ji, B} \ge 0$, the point weights of Definition 8 are signed rather than nonnegative, so they do not define a probability measure.
   - **Fixed-pair vs. all-pairs representation on four alternatives**:
     1. Fixing a single pair $i \ne j$ (as in Table 1 and Equations (7)–(11) on TeX lines 475–503) produces a well-defined signed weight `fixedPairWeight bw i j` with total sum $1$ (and, when $K_{ij, B}, K_{ji, B} \ge 0$ for all $B \subseteq A \setminus \{i, j\}$, a probability measure `fixedPairMeasure`) that recovers $BW_D(i, j)$ and $BW_D(j, i)$ for every menu $D \supseteq \{i, j\}$. However, on TeX lines 508–530, the proof passes from the fixed pair $(i, j)$ to arbitrary $a, b \in A$ and uses $\mathrm{P}[\mathrm{S}_{\mathrm{outer}}(a~A \setminus C~b)] = K_{ab, C}$. Even when `bw` is a deterministic random utility model on `Fin 4` induced by the single ranking $3 > 2 > 1 > 0$ (for which all Block–Marschak polynomials are nonnegative), the fixed-pair measure for $(i, j) = (3, 0)$ assigns mass $1/2$ to both $3 > 2 > 1 > 0$ and $3 > 1 > 2 > 0$, yielding $\mathrm{P}_{3,0}[\mathrm{S}(2~\{1, 2\}~1)] = 1/2 \ne 1 = BW_{\{1, 2\}}(2, 1)$; equivalently, the uniform-cell ratio $K_{ab, B} / |\mathrm{S}_{\mathrm{outer}}(a~A \setminus B~b)|$ assigns conflicting values $1/2 \ne 1/6$ to the ranking $3 > 2 > 1 > 0$ at $(a, b, B) = (3, 0, \emptyset)$ versus $(2, 1, \{0, 3\})$.
     2. More generally, even if one drops uniform division within outer cells and asks only for the existence of *some* probability measure $\mathrm{P}$ on $\Pi_A$ satisfying $BW_D(a, b) = \mathrm{P}[\mathrm{S}(a~D~b)]$ across all menus $D$ ($|D| \ge 2$) and all distinct $a, b \in D$, nonnegativity (or even strict positivity) of all best-worst Block–Marschak polynomials is not sufficient when $|A| = 4$ (as established by Doignon, 2023, cited in the abstract). Specifically, on $A = \{0, 1, 2, 3\}$, setting $BW_A(x, y) = 1/12$ for $|A| = 4$, $BW_D(x, y) = 1/6$ whenever $|D| = 3$, $BW_{\{0, 1\}}(0, 1) = 2/3$, $BW_{\{0, 1\}}(1, 0) = 1/3$, and $BW_D(x, y) = 1/2$ on all other $2$-element subsets yields a valid best-worst choice system (`strictPosBMChoiceProb`) with $K_{ab, B} > 0$ for all $B \subset A$ and distinct $a, b \in A \setminus B$, yet any ranking probability measure must satisfy the three-alternative partition identity
        $$BW_{\{0, 1\}}(0, 1) = BW_{\{0, 1, 2\}}(0, 1) + BW_{\{0, 1, 2\}}(0, 2) + BW_{\{0, 1, 2\}}(2, 1) = \frac{1}{6} + \frac{1}{6} + \frac{1}{6} = \frac{1}{2} \ne \frac{2}{3}.$$

3. **Lean counterexamples** (`Papers/arxiv-2408.08165/BlockMarschak.lean`, `FourAlternatives.lean`, and `RandomUtility.lean`):
   - Negative Block–Marschak weight without $K \ge 0$: `Papers.arxiv_2408_08165.negBMChoiceProb`, `Papers.arxiv_2408_08165.blockMarschak_negBMChoiceProb_lt_zero`, and `Papers.arxiv_2408_08165.exists_fixedPairWeight_negBMChoiceProb_lt_zero`.
   - Fixed-pair measure failing on another pair & cross-pair ratio conflict for a deterministic `Fin 4` random utility model: `Papers.arxiv_2408_08165.deterministicFin4ChoiceProb`, `Papers.arxiv_2408_08165.blockMarschak_deterministicFin4ChoiceProb_nonneg`, `Papers.arxiv_2408_08165.fixedPairMeasure_deterministicFin4_ne_other_pair`, and `Papers.arxiv_2408_08165.not_isUniformCellConsistent_deterministicFin4ChoiceProb`.
   - Strictly positive Block–Marschak polynomials on `Fin 4` admitting no representing ranking measure or random utility model: `Papers.arxiv_2408_08165.strictPosBMChoiceProb`, `Papers.arxiv_2408_08165.blockMarschak_strictPosBMChoiceProb_pos`, `Papers.arxiv_2408_08165.not_exists_ranking_measure_strictPosBMChoiceProb`, and `Papers.arxiv_2408_08165.not_isRandomUtility_strictPosBMChoiceProb`.

4. **Repaired Lean statements** (`Papers/arxiv-2408.08165/FourAlternatives.lean` and `RandomUtility.lean`):
   - **Unconditional signed identities & fixed-pair probability measure**: `Papers.arxiv_2408_08165.BestWorstChoiceProb.sum_blockMarschak_four_alternatives_eq_one` (Equations (7)–(11)), `Papers.arxiv_2408_08165.BestWorstChoiceProb.sum_fixedPairWeight_eq_one`, `Papers.arxiv_2408_08165.BestWorstChoiceProb.sum_bestWorstRankingSet_fixedPairWeight`, `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairMeasure`, `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairMeasure_real_univ`, `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPairMeasure_real_bestWorstRankingSet`, and `Papers.arxiv_2408_08165.BestWorstChoiceProb.fixedPair_prop_four_alternatives`.
   - **All-pairs outer-cell and uniform-cell characterizations**: `Papers.arxiv_2408_08165.BestWorstChoiceProb.measure_bestWorstRankingSet_eq_iff_outer_eq_blockMarschak` (a ranking probability measure represents `bw` across all pairs iff its mass on every outer cell equals $K_{ab, B}$), `Papers.arxiv_2408_08165.BestWorstChoiceProb.IsUniformCellConsistent`, `Papers.arxiv_2408_08165.BestWorstChoiceProb.exists_uniform_cell_measure_iff`, and `Papers.arxiv_2408_08165.BestWorstChoiceProb.uniform_cell_measure_represents_all_pairs` (verified non-vacuously on `Fin 4` via `Papers.arxiv_2408_08165.uniformBestWorstChoiceProb_fin4_nonvacuous` and `Papers.arxiv_2408_08165.isRandomUtility_nonUniformFin4ChoiceProb`).

## Source & Attribution

- **Title**: *A technical note on finite best-worst random utility model representations* (Revised 16-09-2024)
- **Author**: Hans Colonius (University of Oldenburg)
- **Copyright**: Copyright © 2024 Hans Colonius (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2408.08165](https://arxiv.org/abs/2408.08165), formalized version `arXiv:2408.08165v2` (`Colonius_Technical_Note_on_BestWorstRUM_Rev_10-09-2024.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the original work is provided "as-is" and "as-available", without warranties of any kind (see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2408.08165.lean` and `Papers/arxiv-2408.08165/*.lean`) together with `README.md` constitute an AI-generated mathematical translation and formalization in Lean 4 adapted from the source preprint `arXiv:2408.08165v2`, including machine-checked counterexamples and repaired formulations for Section 2 statement discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original author is implied.

## Scope & Mathematical Summary

Every compiled definition, example, lemma, theorem, and proposition in `arXiv:2408.08165v2` (up to `\end{document}` at line 550) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib` probability measures, finite sets, and permutations, with no custom axioms or `megatheorem`s:

1. **Best-Worst Choice Probabilities & Block–Marschak Möbius Inversion (`BlockMarschak.lean`)**:
   - Models finite best-worst choice probability assignments (`Papers.arxiv_2408_08165.BestWorstChoiceProb`) over arbitrary `[Fintype A]`, defines the cardinality-graded best-worst Block–Marschak polynomials $K_{ab, B}$ (`BestWorstChoiceProb.blockMarschak`, Definition 2) and their explicit expansions for $|B| \in \{0, 1, 2, 3\}$, and proves exact Boolean-lattice Möbius recovery and uniqueness (`apply_sdiff_eq_sum_blockMarschak`, `eq_blockMarschak_of_forall_sum_powerset_eq`, Theorem 3).
2. **Ranking Partitions, Outer Cells & Cardinalities (`RankingPartition.lean`)**:
   - Models strict rankings `Papers.arxiv_2408_08165.Ranking A` (`|Π_A| = |A|!`) with the discrete power-set measurable space, defines cumulative best-worst ranking sets `bestWorstRankingSet` ($\mathrm{S}(a~D~b)$), fine split cells `splitRankingSet` ($\mathrm{S}(\pi_1 a~(A \setminus C)~b \pi_2)$), and outer cells `outerBestWorstRankingSet`, proves the disjoint decomposition (Lemma 5) and its explicit 11-cell / 12-ranking `Fin 4` instance (Example 6), and establishes both the outer-cell count $(|B| + 1)! (|A \setminus B| - 2)!$ and the exact cumulative count $|A|! / (|D|(|D| - 1))$ alongside `Fin 4` counterexamples for Lemma 9 and the Table 1 fixed-pair partition.
3. **Random Utility Equivalence & Four-Alternative Insufficiency (`RandomUtility.lean`)**:
   - Formalizes measurable real-valued best-worst random utility representations (`BestWorstChoiceProb.IsRandomUtility`) on arbitrary probability spaces, proves that pairwise normalization forces utility ties $\{U_x = U_y\}$ ($x \ne y$) to have measure zero (`measure_tie_eq_zero_of_bestWorst`), proves the Block–Marschak equivalence between random utility representability and existence of a probability measure on `Ranking A` (`isRandomUtility_iff_exists_ranking_measure`, Lemma 7), characterizes all-pairs ranking-measure representability via outer-cell Block–Marschak masses, and proves on `Fin 4` that `strictPosBMChoiceProb` has strictly positive Block–Marschak polynomials everywhere yet admits no random utility representation (`not_isRandomUtility_strictPosBMChoiceProb`, illustrating Doignon, 2023).
4. **Fixed-Pair Ranking Measure & Uniform-Cell Consistency (`FourAlternatives.lean`)**:
   - Formalizes Definition 8 (Eq. (5)), Equations (7)–(11), and Proposition 10: proves unconditionally that for any fixed pair $i \ne j$, `fixedPairWeight` sums to $1$ over `Ranking A` and sums over `bestWorstRankingSet D i j` to $BW_D(i, j)$ for every menu $D \supseteq \{i, j\}$; constructs the probability measure `fixedPairMeasure` when the fixed-pair Block–Marschak polynomials are nonnegative; proves the sharp `IsUniformCellConsistent` characterization (`exists_uniform_cell_measure_iff`) for existence of a single pair-independent uniform-cell probability measure across all pairs; and supplies `Fin 4` counterexamples and intended-domain witnesses (`uniformBestWorstChoiceProb (Fin 4)` and `nonUniformFin4ChoiceProb`).

## Module Structure & Source Correspondence

| Module | Source Coverage (`arXiv:2408.08165v2`) | Key Declarations (`namespace Papers.arxiv_2408_08165`) |
|:--- |:--- |:--- |
| [`Papers/arxiv_2408_08165.lean`](Papers/arxiv_2408_08165/) | Top-level paper umbrella | Re-exports all four submodules |
| [`BlockMarschak.lean`](Papers/arxiv_2408_08165/BlockMarschak.lean) | Section 1 (`\Phi(A)`, `\mathscr{P}(A, \ge c)`, `\mathscr{P}(A, \le c)`, Definition 1) & Subsection 1.1 (Definition 2 / Eq. (1), Theorem 3) | `nonemptySubsets`, `subsetsGe`, `subsetsLe`, `BestWorstChoiceProb`, `BestWorstChoiceProb.blockMarschak`, `BestWorstChoiceProb.apply_sdiff_eq_sum_blockMarschak`, `BestWorstChoiceProb.eq_blockMarschak_of_forall_sum_powerset_eq`, `uniformBestWorstChoiceProb`, `negBMChoiceProb`, `strictPosBMChoiceProb` |
| [`RankingPartition.lean`](Papers/arxiv_2408_08165/RankingPartition.lean) | Subsection "Some more definitions" (`\Pi_A`, Definition 4, Lemma 5, Example 6), Lemma 9, & Table 1 | `Ranking`, `card_ranking`, `bestWorstRankingSet`, `splitRankingSet`, `outerBestWorstRankingSet`, `bestWorstRankingSet_sdiff_eq_biUnion_splitRankingSet`, `card_outerBestWorstRankingSet`, `card_bestWorstRankingSet_mul`, `card_bestWorstRankingSet_fin4_singleton_ne`, `univ_eq_biUnion_outerBestWorstRankingSet` |
| [`RandomUtility.lean`](Papers/arxiv_2408_08165/RandomUtility.lean) | Section 2, Lemma 7 & four-alternative Block–Marschak insufficiency | `BestWorstChoiceProb.ofRankingMeasure`, `BestWorstChoiceProb.IsRandomUtility`, `measure_tie_eq_zero_of_bestWorst`, `BestWorstChoiceProb.isRandomUtility_iff_exists_ranking_measure`, `BestWorstChoiceProb.measure_bestWorstRankingSet_eq_iff_outer_eq_blockMarschak`, `not_isRandomUtility_strictPosBMChoiceProb`, `isRandomUtility_uniformBestWorstChoiceProb`, `nonUniformFin4ChoiceProb` |
| [`FourAlternatives.lean`](Papers/arxiv_2408_08165/FourAlternatives.lean) | Section 2, Definition 8 (Eq. (5)) & Subsection 2.1, Equations (7)–(11) and Proposition 10 | `BestWorstChoiceProb.fixedPairWeight`, `BestWorstChoiceProb.sum_blockMarschak_four_alternatives_eq_one`, `BestWorstChoiceProb.fixedPairMeasure`, `BestWorstChoiceProb.fixedPair_prop_four_alternatives`, `BestWorstChoiceProb.IsUniformCellConsistent`, `BestWorstChoiceProb.exists_uniform_cell_measure_iff`, `fixedPairMeasure_deterministicFin4_ne_other_pair` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2408_08165'
lake exe module-system PaperLib
```
