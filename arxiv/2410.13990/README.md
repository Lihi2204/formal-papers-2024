# A Tree Approach to the Happy Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors**: Eva G. Goedhart, Yusuf Gurtas, and Pamela E. Harris
* **Title**: *A tree approach to the happy function*
* **Source**: `arXiv:2410.13990v1` (`arxiv_version.tex`; published in *La Matematica*, DOI `10.1007/s44007-025-00157-x`, 2025)
* **Umbrella module**: `Papers/arxiv_2410_13990.lean` (`Papers.arxiv_2410_13990`)

## Formalization Notes

Source: Eva G. Goedhart, Yusuf Gurtas, and Pamela E. Harris, *"A tree approach to the happy function"*, `arXiv:2410.13990v1` (`arxiv_version.tex`).

Note on compiled statement numbering in `arXiv:2410.13990v1`: in the LaTeX preamble of `arxiv_version.tex`, `theorem`, `lemma`, and `example` share a single section-level counter (`theorem`), whereas `proposition` is declared as a sub-counter subordinate to `theorem`. Consequently, in Section 3 the compiled theorem-like environments are numbered Example 3.1 (the height-$61$ orbit of $2005$), Proposition 3.1.1 (the first proposition, on binary trees $\mathcal{T}_{e,2}^k$, located inside Section 3.1.1), Lemma 3.2 (vertex $3$ in $\mathcal{T}_{e,3}^k$), Proposition 3.2.1 (the second proposition, on $\mathcal{T}_{2,3}^k$), Proposition 3.2.2 (the third proposition, on $\mathcal{T}_{e,3}^k$), Example 3.3 (vertex $9$ in $\mathcal{T}_{3,3}^4$), and Theorem 3.4 (the general base-$b$ child-count formula).

---

### 1. Root Vertex $m = 1$ in Theorem 3.4 and Cycle Vertices in the Section 4 Remark

* **Source locations** (`arXiv:2410.13990v1`):
  * Theorem 3.4 (`arxiv_version.tex`, lines 404–415).
  * Section 4, Remark (`arxiv_version.tex`, lines 431–434).
* **Note**:
  Theorem 3.4 fixes $b > 1$, $e > 1$, and maximum digit length $k$, and states that for a vertex $m$ in $\mathcal{T}_{e,b}^k$ the number of children of $m$ is given by the nested binomial sum
  $$\sum_{j_{b-1}=0}^{u_{b-1}} \cdots \sum_{j_2=0}^{u_2} \binom{k}{j_{b-1}} \binom{k - t_{b-2}}{j_{b-2}} \cdots \binom{k - t_2}{j_2} \binom{k - t_1}{m - s_1},$$
  without imposing $m > 1$. (As small notational clarifications in the statement of Theorem 3.4 on lines 406–414: $j_i$ denotes the multiplicity of digit $i$ in a $k$-digit preimage $x$ of $m$ rather than in $m$ itself, matching the proof on lines 417–422; and because each upper bound $u_i = \lfloor (m - s_i) / i^e \rfloor$ depends on $j_{i+1}, \dots, j_{b-1}$ via $s_i = \sum_{x=i+1}^{b-1} j_x x^e$, the dependent summation binds $j_{b-1}$ outermost down to $j_2$ innermost.)

  Combinatorially, this multinomial sum counts all $k$-tuples in $\{0, \dots, b - 1\}^k$ whose $e$-th power digit sum equals $m$; for every $m \ge 1$, this equals the cardinality of the full $k$-digit preimage $\{x \in \mathbb{Z}^+ \mid x < b^k \text{ and } S_{e,b}(x) = m\}$ (`Papers.arxiv_2410_13990.kDigitPreimageCard_eq_happyChildrenFormula`).
  * For every non-root vertex $m > 1$ in $\mathcal{T}_{e,b}^k$, $1$ does not satisfy $S_{e,b}(1) = m$, so every $x \in [1, b^k)$ with $S_{e,b}(x) = m$ is a child of $m$ in $\mathcal{T}_{e,b}^k$ and Theorem 3.4 holds as stated.
  * At the root vertex $m = 1$ of $\mathcal{T}_{e,b}^k$, however, $x = 1 = (0, \dots, 0, 1)_b$ satisfies $S_{e,b}(1) = 1$ and is the root itself (height $0$) rather than a child of $1$. Consequently, Theorem 3.4's formula evaluates to $\binom{k}{1} = k$ at $m = 1$, whereas $1$ has $k - 1$ children $\{b, b^2, \dots, b^{k-1}\}$ (consistent with Case (1) of Proposition 3.1.1 on line 299 for $b = 2$, and with Figures 2–4).

  An analogous distinction applies to the Section 4 Remark (`arxiv_version.tex`, lines 433–434), which notes that the formula of Theorem 3.4 extends to $e$-power $b$-unhappy numbers in $\mathcal{C}_{e,b}^k[r_0, \dots, r_i]$:
  * At every non-cycle vertex $m \notin \{r_0, \dots, r_i\}$ of $\mathcal{C}_{e,b}^k[r_0, \dots, r_i]$, no cycle element maps to $m$, so the number of non-cycle children of $m$ equals Theorem 3.4's formula without modification.
  * At a cycle vertex $m = r_j$ (when all cycle vertices have at most $k$ base-$b$ digits), its unique cycle predecessor lies in $[1, b^k)$ and satisfies $S_{e,b}(r_{\mathrm{prev}}) = m$, so the number of non-cycle children branching off $m$ is `happyChildrenFormula e b k m - 1` (for example, in Figure 5, $\mathcal{C}_{2,7}^3[10]$, the fixed-point root $m = 10 = (13)_7$ has $5$ tree children $\{22, 52, 70, 148, 154\}$, while Theorem 3.4's formula gives $6$ by also counting $10$ itself).
* **Lean counterexamples on genuine carriers**:
  * `Papers.arxiv_2410_13990.finiteHappyChildrenCard_root_ne_happyChildrenFormula` and `Papers.arxiv_2410_13990.finiteHappyChildrenCard_root_two_three_four_and_formula` (`Papers/arxiv_2410_13990/TreeChildren.lean`): on $\mathcal{T}_{2,3}^4$ ($e = 2 > 1$, $b = 3 > 1$, $k = 4 \ge 1$), the root $m = 1$ has $3$ children ($3, 9, 27$), whereas `Papers.arxiv_2410_13990.happyChildrenFormula 2 3 4 1 = 4`.
  * `Papers.arxiv_2410_13990.card_finiteUnhappyChildrenFinset_ne_happyChildrenFormula_of_mem` and `Papers.arxiv_2410_13990.card_children_ten_in_two_seven_three` (`Papers/arxiv_2410_13990/UnhappyChildren.lean`): on $\mathcal{C}_{2,7}^3[10]$ ($e = 2 > 1$, $b = 7 > 1$, $k = 3 \ge 1$), the root $m = 10$ has $5$ children, whereas `Papers.arxiv_2410_13990.happyChildrenFormula 2 7 3 10 = 6`.
* **Amended statements proved in Lean**:
  * `Papers.arxiv_2410_13990.finiteHappyChildrenCard_eq_happyChildrenFormula_of_one_lt`, `Papers.arxiv_2410_13990.finiteHappyChildrenCard_eq_if`, and `Papers.arxiv_2410_13990.finiteHappyChildrenCard_eq_happyChildrenFormula_sub` (`Papers/arxiv_2410_13990/TreeChildren.lean`).
  * `Papers.arxiv_2410_13990.card_finiteUnhappyChildrenFinset_eq_happyChildrenFormula_of_notMem`, `Papers.arxiv_2410_13990.card_finiteUnhappyChildrenFinset_add_one_eq_happyChildrenFormula_of_mem`, and `Papers.arxiv_2410_13990.card_finiteUnhappyChildrenFinset_eq_if` (`Papers/arxiv_2410_13990/UnhappyChildren.lean`).

---

### 2. Typographical Base Label in Example 2.2

* **Source location** (`arXiv:2410.13990v1`):
  * Example 2.2 (`arxiv_version.tex`, lines 210–217, specifically line 216).
* **Typographical note**:
  Example 2.2 sets $b = 30$, $e = 2$, $h = 3$, and $N = 30$, computes $S_{2,30}(838259) = 965$, $S_{2,30}(965) = 30$, and $S_{2,30}(30) = 1$, and concludes on line 216: *"This shows that $838259$ in base 10 is a $2$-power $3$-happy number of height $3$."* Here "$3$-happy" is a typographical slip for "$30$-happy" (cf. line 220 directly below, which compares $838259$ with $797$ as a "$2$-power $30$-happy number of height $3$"). In base $3$, $S_{2,3}(838259) = 29$, $S_{2,3}(29) = 5$, and $S_{2,3}(5) = 5$, so $838259$ reaches the fixed point $5$ and is $2$-power $3$-unhappy.
* **Lean verification**:
  * `Papers.arxiv_2410_13990.not_isHappyNumber_838259_base3` (`Papers/arxiv_2410_13990/GreedyAlgorithm.lean`): proves `¬ Papers.arxiv_2410_13990.IsHappyNumber 2 3 838259`.
  * `Papers.arxiv_2410_13990.isHappyNumber_838259_base30` (`Papers/arxiv_2410_13990/GreedyAlgorithm.lean`): proves `Papers.arxiv_2410_13990.IsHappyNumber 2 30 838259 ∧ Papers.arxiv_2410_13990.happyHeight 2 30 838259 = 3`.

## Source & Attribution

- **Title**: *A tree approach to the happy function*
- **Author(s)**: Eva G. Goedhart, Yusuf Gurtas, Pamela E. Harris
- **Copyright**: Copyright © 2024 Eva G. Goedhart, Yusuf Gurtas, Pamela E. Harris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.13990v1 (`arXiv:2410.13990v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

This directory contains a complete formalization of Sections 1–4 of `arXiv:2410.13990v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems or open-conjecture hypotheses are used. All paper declarations reside in `namespace Papers.arxiv_2410_13990`.

Positional digit expansions are modeled directly via `Nat.digits` and `Nat.ofDigits`, and the infinite and finite happy trees $\mathcal{T}_{e,b}$, $\mathcal{T}_{e,b}^k$ as well as the unhappy component graphs $\mathcal{C}_{e,b}[r_0, \dots, r_i]$, $\mathcal{C}_{e,b}^k[r_0, \dots, r_i]$ are formalized as genuine `SimpleGraph` structures equipped with `SimpleGraph.IsTree`, geodesic distance `SimpleGraph.dist`, rooted-tree parent/child APIs (`SimpleGraph.IsTree.IsChild`, `SimpleGraph.IsTree.children`, `SimpleGraph.IsTree.childrenFinset`), and unicyclicity (`SimpleGraph.IsUnicyclic`).

For small $k$ where $k(b - 1)^e \ge b^k$, a happy number below $b^k$ can map under $S_{e,b}$ to a parent $\ge b^k$ (for example $5 = (12)_3 < 3^2$ in $\mathcal{T}_{3,3}$ maps to $9 = 3^2$). Accordingly, the $k$-digit pruned graphs $\mathcal{T}_{e,b}^k$ and $\mathcal{C}_{e,b}^k[C]$ are formalized via root-component pruning (retaining vertices whose path to the root or root cycle remains strictly below $b^k$), which ensures that $\mathcal{T}_{e,b}^k$ is unconditionally a finite tree for every $b > 1$ and $k \ge 1$, while coinciding with the full $< b^k$ vertex subset whenever $b = 2$ or $k(b - 1)^e < b^k$ (`Papers.arxiv_2410_13990.isFiniteHappyVertex_two_iff`, `Papers.arxiv_2410_13990.isFiniteHappyVertex_iff_lt_pow`, `Papers.arxiv_2410_13990.isFiniteUnhappyCompVertex_iff_lt_pow`).

Statement discrepancies and typographical notes encountered during formalization (notably the root/cycle-vertex adjustment in Theorem 3.4 and the Section 4 Remark, and a base-label typo in Example 2.2) are documented in `## Formalization Notes`.

## Section-to-Module Mapping

All declarations listed below are in `namespace Papers.arxiv_2410_13990`.

| Paper section (`arXiv:2410.13990v1`) | Module | Highlights |
|:--- |:--- |:--- |
| Section 1 (Introduction) | `HappyFunction.lean` | `decimalHappyFn`, `happyFn`, `IsHappyNumber`, `happyHeight`, orbit boundedness and eventual periodicity (`exists_lt_happyFn_iterate_eq`), `IsUnhappyNumber`, unique limit cycles `happyLimitCycleSet`, `unhappyHeight`, happy bases $(e, 2)$ and $(2, 4)$ (`isHappyNumber_two`, `isHappyNumber_two_four`) |
| Section 2 & Section 4 Remark | `GreedyAlgorithm.lean` | Algorithm 1 (`greedyTopDigit`, `greedyDigits`, `greedyStageRemainder`), `greedyPreimage` and digit-permutation minimality (`greedyPreimage_le_of_digits_perm`), height-$h$ happy and unhappy constructions (`constructHappyOfHeight`, `constructUnhappyOfHeight`), Examples 2.1 and 2.2 |
| Section 3 & Section 3.1 | `HappyTree.lean` | Infinite happy tree $\mathcal{T}_{e,b}$ (`happyTree`, `isTree_happyTree`), `dist_happyRoot_eq_happyHeight`, Observations 1–3 (`infinite_setOf_happyHeight_eq`, `not_isMAry_happyTree`, `hasNoTerminalVertices_happyTree`), `happyEdgeLabel`, `happyAddress` (injectivity and length = height), `happyVertexValue`, Example 3.1 ($2005$ at level $61$ with value $113$ in $\mathcal{T}_{2,30}$), finite pruned tree $\mathcal{T}_{e,b}^k$ (`finiteHappyTree`, `isTree_finiteHappyTree`) |
| Sections 3.1.1–3.1.3 | `TreeChildren.lean` | Binary vertex count $2^k - 1$ and Proposition 3.1.1 (`finiteHappyChildrenCard_two_eq`), ternary Lemma 3.2 (`finiteHappyChildrenCard_three_vertex`), Propositions 3.2.1 and 3.2.2, Example 3.3, Theorem 3.4 (`happyChildrenFormula`, `happyChildrenFormula_eq_sum_happyChildrenTerm`, `kDigitPreimageCard_eq_happyChildrenFormula`, `finiteHappyChildrenCard_eq_happyChildrenFormula_of_one_lt`, `finiteHappyChildrenCard_eq_if`) |
| Section 4 | `UnhappyCycles.lean` | `IsUnhappyRootCycle` and canonical existence/uniqueness (`existsUnique_isUnhappyRootCycle_of_isUnhappyNumber`), $\mathcal{C}_{e,b}[C]$ and $\mathcal{C}_{e,b}^k[C]$ (`unhappyCompGraph`, `finiteUnhappyCompGraph`), `SimpleGraph.IsTree` for cycle lengths $1$ and $2$, `SimpleGraph.IsUnicyclic` and explicit simple cycle walks for cycle length $\ge 3$, Sections 4.1–4.3 parametric families, nonlinear three-cycle system (`nonlinear_three_cycle_system_iff`), and concrete graphs $\mathcal{C}_{2,7}^3[10]$, $\mathcal{C}_{2,7}^3[25]$, $\mathcal{C}_{2,8}^3[13, 26]$, $\mathcal{C}_{2,11}^3[74, 100, 82]$, $\mathcal{C}_{2,11}^3[5, 25, 13]$, $\mathcal{C}_{2,7}^3[2, 4, 16, 8]$ |
| Section 4 Remark | `UnhappyChildren.lean` | Extension of `happyChildrenFormula` to non-cycle and cycle vertices of $\mathcal{C}_{e,b}^k[C]$ (`card_finiteUnhappyChildrenFinset_eq_happyChildrenFormula_of_notMem`, `card_finiteUnhappyChildrenFinset_add_one_eq_happyChildrenFormula_of_mem`, `card_finiteUnhappyChildrenFinset_eq_if`), singleton-cycle rooted-tree child equivalence, and concrete evaluations on $\mathcal{C}_{2,7}^3[10]$ |
