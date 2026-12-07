# Formalization of arXiv:2403.02276 — *Diametric problem for permutations with the Ulam metric (optimal anticodes)*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the two formalization notes and accompanying source-precision notes identified in
`main.tex` (*Diametric problem for permutations with the Ulam
metric (optimal anticodes)*, Pat Devlin and Leo Douhovnikoff, `arXiv:2403.02276`). For each
formalization note, we cite the exact compiled source location, explain the counterexample, list the
compiling Lean 4 counterexample declaration(s) (under `namespace Papers.arxiv_2403_02276` unless
otherwise prefixed), and reference the sharp amended theorem(s).

---

### 1. Full-Alphabet Deletion Cylinder Has Diameter $n - 1$, Not $|A|$ (`\label{example:best}`, Section 1, lines 83–85)

1. **Source location**:
   - `main.tex`, Section 1, Example 1, lines 83–85.
2. **Counterexample explanation**:
   Example 1 asserts without any restriction on $|A|$ that for every subset $A \subseteq \{1, \dots, n\}$ and permutation $\alpha \in \mathfrak{S}_n$, the deletion cylinder $\mathcal{F} = \{\gamma \in \mathfrak{S}_n : \gamma - A = \alpha - A\}$ has cardinality $n! / (n - |A|)!$ and diameter $|A|$. While $|\mathcal{F}| = n^{\underline{|A|}} = n! / (n - |A|)!$ holds unconditionally for all $A \subseteq \{1, \dots, n\}$, when $A = \{1, \dots, n\}$ and $n \ge 1$ every permutation satisfies $\gamma - A = [] = \alpha - A$, so $\mathcal{F} = \mathfrak{S}_n$. Because any two permutations of $\{1, \dots, n\}$ share at least one common subsequence of length $1$ (namely any single symbol), every pair in $\mathfrak{S}_n$ has Ulam distance at most $n - 1$ (and reversal attains $n - 1$ for $n \ge 1$), giving diameter $n - 1 \ne n = |A|$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2403_02276/Basic.lean`, `Papers/arxiv_2403_02276/Errata.lean`):
   - `Papers.arxiv_2403_02276.delDiam_delCylinder_univ_ne`: refutes `delDiam (delCylinder α Finset.univ) = Finset.univ.card` for all `1 ≤ n` and `α : Equiv.Perm (Fin n)` (`delDiam = n - 1 ≠ n`).
   - `Papers.arxiv_2403_02276.delDiam_delCylinder_univ_fin3` (`Basic.lean`): concrete `[Nontrivial]` `Fin 3` witness (`Finset.univ.card = 3`, `delDiam (delCylinder 1 Finset.univ) = 2 ≠ 3`).
   - `Papers.arxiv_2403_02276.delDiam_delCylinder_univ_fin2` and `Papers.arxiv_2403_02276.delDiam_delCylinder_univ_fin1` (`Errata.lean`): minimal `[Nontrivial]` (`Fin 2`) and base (`Fin 1`) witnesses (`1 ≠ 2` and `0 ≠ 1`).
4. **Sharp amended theorems** (`Papers/arxiv_2403_02276/Basic.lean`):
   - `Papers.arxiv_2403_02276.card_delCylinder`: `#(delCylinder α A) = Nat.descFactorial n A.card` for all `n, α, A`.
   - `Papers.arxiv_2403_02276.delDiam_delCylinder`: unconditional exact diameter formula `delDiam (delCylinder α A) = min A.card (n - 1)`.
   - `Papers.arxiv_2403_02276.delDiam_delCylinder_of_card_lt` & `Papers.arxiv_2403_02276.delDiam_delCylinder_eq_card_iff`: `delDiam (delCylinder α A) = A.card` under the sharp condition `A.card < n` (and iff `A.card ≤ n - 1`).

---

### 2. Missing Inverse $\sigma^{-1}$ in the Order-Disagreement and Inversion-Graph Identity (`\label{lemma:ulam-graphs}`, Section 1, lines 167–171)

1. **Source location**:
   - `main.tex`, Section 1, Lemma 1 and the following paragraph, lines 167–171.
2. **Counterexample explanation**:
   In `main.tex:67`, each permutation $\sigma \in \mathfrak{S}_n$ is viewed in one-line notation as the string $\sigma(1)\sigma(2)\cdots\sigma(n)$, meaning symbol $x$ appears at position $\sigma^{-1}(x)$. However, lines 167–171 define adjacency in $G(\sigma, \gamma)$ by $(\sigma(x) - \sigma(y))(\gamma(x) - \gamma(y)) < 0$ and assert $G(\sigma, \tau) = I_\sigma \oplus I_\tau$ where $I_\gamma$ has edges $\{x, y\}$ with $x < y$ and $\gamma(x) > \gamma(y)$. That literal condition compares values at positions $x$ and $y$ rather than positions of symbols $x$ and $y$, and fails both directions of Lemma 1 as well as the vertex-cover-number identity $d_U(\sigma, \gamma) = \tau(G_{\mathrm{lit}}(\sigma, \gamma))$:
   - In $\mathfrak{S}_3$ (`Fin 3`, $0$-indexed), take $\sigma = (0\;1\;2) = [1, 2, 0]$ (so $\sigma^{-1} = [2, 0, 1]$) and $\gamma = \mathrm{id} = [0, 1, 2]$. Then $I_\sigma \oplus I_{\mathrm{id}} = I_\sigma$ has edges $\{0, 2\}$ and $\{1, 2\}$, so $\{2\}$ is a vertex cover of $I_\sigma \oplus I_{\mathrm{id}}$, yet $\sigma - \{2\} = [1, 0] \ne [0, 1] = \gamma - \{2\}$. Conversely, $\sigma - \{0\} = [1, 2] = \gamma - \{0\}$, yet $\{0\}$ is not a vertex cover of $I_\sigma \oplus I_{\mathrm{id}}$ (edge $\{1, 2\}$ is uncovered).
   - In $\mathfrak{S}_4$ (`Fin 4`), take $\sigma = (1\;2\;3) = [0, 2, 3, 1]$ and $\gamma = (0\;1) = [1, 0, 2, 3]$. Deleting $\{1\}$ yields $[0, 2, 3]$ for both, so $d_U(\sigma, \gamma) = 1$, whereas $I_\sigma \oplus I_\gamma$ has edges $\{0, 1\}, \{1, 3\}, \{2, 3\}$ (containing the disjoint matching $\{(0, 1), (2, 3)\}$) and hence vertex cover number $2 \ne 1$.
   Replacing $\sigma, \gamma$ with $\sigma^{-1}, \gamma^{-1}$ restores $(\sigma^{-1}(x) - \sigma^{-1}(y))(\gamma^{-1}(x) - \gamma^{-1}(y)) < 0$ and the exact identity $D_{\sigma, \gamma} = I_{\sigma^{-1}} \triangle I_{\gamma^{-1}}$.
3. **Compiling Lean counterexamples** (`PaperLib/Combinatorics/Words/DeletionDistance.lean`, `Papers/arxiv_2403_02276/Errata.lean`):
   - `SimpleGraph.orderDisagreementGraph_cycle3_one_adj` (`DeletionDistance.lean`): separates `(orderDisagreementGraph c[0, 1, 2] 1).Adj 0 1` from `(inversionGraph c[0, 1, 2] ∆ inversionGraph 1).Adj 0 1`.
   - `Papers.arxiv_2403_02276.inversionGraph_symmDiff_adj_iff` (`Errata.lean`): exact equivalence between `(SimpleGraph.inversionGraph σ ∆ SimpleGraph.inversionGraph γ).Adj x y` and the literal condition in `main.tex:168`.
   - `Papers.arxiv_2403_02276.ulamGraphs_literal_fin3_counterexample` (`Errata.lean`): `[Nontrivial]` `Fin 3` counterexample refuting both directions of the vertex-cover iff claim for $I_\sigma \oplus I_\gamma$.
   - `Papers.arxiv_2403_02276.ulamGraphs_literal_vertexCoverNum_fin4_counterexample` (`Errata.lean`): `[Nontrivial]` `Fin 4` counterexample showing `σ.delDist γ = 1` whereas `(SimpleGraph.inversionGraph σ ∆ SimpleGraph.inversionGraph γ).vertexCoverNum = 2 ≠ 1`.
4. **Sharp amended theorems** (`PaperLib/Combinatorics/Words/DeletionDistance.lean`):
   - `SimpleGraph.orderDisagreementGraph` and `SimpleGraph.orderDisagreementGraph_eq_symmDiff_inversionGraph` ($D_{\sigma, \gamma} = I_{\sigma^{-1}} \triangle I_{\gamma^{-1}}$).
   - `Equiv.Perm.del_eq_iff_isVertexCover_orderDisagreementGraph`.
   - `Equiv.Perm.delDist_eq_vertexCoverNum_orderDisagreementGraph` and `Equiv.Perm.delDist_eq_vertexCoverNum_symmDiff_inversionGraph`.

---

### 3. Source Precision Clarifications & Minor Typographical Notes (Non-Counterexample)

The following items are standard tacit domain/index conventions, minor typographical slips, informal prose remarks, or strict generalizations rather than counterexample formalization notes:

1. **Tacit parameter-domain conventions and Proposition 3 boundary typo** (`main.tex`, lines 104–109, 144–151, 158–163):
   - Theorem 1 (`\label{theorem:main-bound}`, `main.tex:104-109`) uses the standard factorial quotient $n! / (n - k)!$ on $S_n$, which carries the tacit index bound $0 \le k \le n$ (formalized as `k ≤ n` in `maxDelAnticodeCard_bounds` and `maxDelAnticodeCard_bounds_div_factorial`). Theorem 2 (`\label{theorem:ball-intersection}`, `main.tex:113-118`) holds as stated without an extra `k ≤ n` hypothesis since $d_U(\alpha, \beta) = k$ automatically forces $k \le n$.
   - Proposition 2 (`\label{proposition:special cases proven}`, `main.tex:144-151`) uses the tacit index bounds $n \ge 2$ for item (ii) ($f_{n-2}(n) = n!/2$, ensuring $0 \le n - 2$ and $2 \mid n!$) and $n \ge 1$ for item (iii) ($f_1(n) = n$, matching $S_n$ on $\{1, \dots, n\}$).
   - Proposition 3 (`\label{proposition:other bound}`, `main.tex:158-163`) prints $0 \le k \le n$ even though $(k - 1)!$, $\binom{n - 1}{k - 1}$, and the proof's edge choice in $G(\alpha, \beta)$ (`main.tex:231`) require $1 \le k \le n$ (the $k = 0$ case $f_0(n) = 1$ is already given unconditionally by `maxDelAnticodeCard_zero_right`); `maxDelAnticodeCard_other_bounds` and its corollaries in `SmallCases.lean` carry `1 ≤ k` and `k ≤ n`.
2. **Dangling endpoint variable in proof of Lemma 2** (`main.tex`, Section 2, line 196):
   For an edge $u \sim v$ with $u \in S \setminus C$, line 196 writes "$N(u) \subseteq T$, which means $y \in T$" instead of $v \in T$. Formalized cleanly in `SimpleGraph.isVertexCover_vertexCoverKernel` (`PaperLib/Combinatorics/SimpleGraph/VertexCoverCount.lean`).
3. **Swapped variable names in Step (3) and merge-interleaving formulation in Section 4** (`main.tex`, lines 256, 261–287):
   Process Step (3) (`main.tex:256`) writes $x \in A \setminus B, y \in B \setminus A$, whereas the analysis (`main.tex:285`) writes $x \in B \setminus A, y \in A \setminus B$. Rather than informal table reconstruction, `Papers/arxiv_2403_02276/BallIntersection.lean` formalizes the clean deterministic injection via `rankIn`, `del_eq_of_del_eq_of_image_rankIn_eq`, and `Equiv.Perm.card_filter_del_eq`.
4. **Asymptotic $o(n)$ lower-bound discussion and analytic $j = 0$ summation shift** (`main.tex`, lines 120–126, 292–310):
   Line 293 starts the middle sum at $j = 0$ and shifts the rightmost sum to $j = 1$; `BallIntersection.lean` keeps `card_delBallInter_le_sum` exact from $j = 0$ to $k$ and splits out $j = 0$ cleanly inside `ballInter_sum_real_le`. The remarks in `main.tex:120-126` (the $k$-disjoint-transposition $2^{k - C' k^2 / n}$ heuristic) and Section 5 (`main.tex:303-310`) are unnumbered research discussion rather than formal theorem claims.
5. **Domain generalizations beyond the paper's stated hypotheses**:
   - Proposition 1 (`\label{proposition:basic properties}`, `main.tex:130-137`) assumes $0 \le k \le n$, whereas `maxDelAnticodeCard_le_succ_right`, `maxDelAnticodeCard_le_succ_left`, and `mul_maxDelAnticodeCard_le_succ_succ` in `Basic.lean` hold unconditionally for all `n, k : ℕ`.
   - Lemma 2 (`\label{lemma:vertex-covers}`, `main.tex:173-175`) implicitly uses the standard combinatorial convention $\binom{a}{b} = 0$ when $b < 0$ or $b > a$. To prevent clamped `ℕ` subtraction `m - τ = 0` when $m < \tau$, `PaperLib/Combinatorics/SimpleGraph/VertexCoverCount.lean` pairs `SimpleGraph.card_vertexCoversOfCard_le` (for `G.vertexCoverNumNat ≤ m`, on any `[Fintype V]` with no `[DecidableEq V]` or `[DecidableRel G.Adj]` assumption) with `SimpleGraph.card_vertexCoversOfCard_eq_zero_of_lt` (`= 0` for `m < G.vertexCoverNumNat`).

## Source & Attribution

- **Title**: *Diametric problem for permutations with the Ulam metric (optimal anticodes)*
- **Author(s)**: Pat Devlin, Leo Douhovnikoff
- **Copyright**: Copyright © 2025 Pat Devlin, Leo Douhovnikoff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.02276 (`arXiv:2403.02276v1`); DOI: https://doi.org/10.1016/j.jcta.2024.106002; Journal of Combinatorial Theory, Series A
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

- **Source file**: `main.tex`
- **Root module**: `Papers/arxiv_2403_02276.lean` (`Papers.arxiv_2403_02276`)
- **Paper namespace**: All paper-specific declarations live inside `namespace Papers.arxiv_2403_02276`.
- **Reusable `PaperLib` modules**:
  - `PaperLib.Combinatorics.SimpleGraph.VertexCoverCount`
  - `PaperLib.Combinatorics.Words.DeletionDistance`
  - `PaperLib.Combinatorics.Words.UlamMetric`
- **Scope & axioms**: Complete, `sorry`-free formalization of every compiled definition, lemma, proposition, theorem, and example in `main.tex` under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). The open anticode conjectures (`DelAnticodeUpperConjecture`, `DelAnticodeConjecture`, `DelAnticodeLimitConjecture`) are formalized as `Prop` definitions, and their equivalence (`delAnticodeUpperConjecture_iff_limit`) is proved unconditionally without assuming any conjecture.

## Highlights & Architectural Design

1. **Reusable Graph Vertex-Cover Enumeration (`PaperLib.Combinatorics.SimpleGraph.VertexCoverCount`)**:
   - Formalized cardinality-indexed vertex covers `SimpleGraph.vertexCoversOfCard` and the natural-valued vertex cover number `SimpleGraph.vertexCoverNumNat` atop `Mathlib.Combinatorics.SimpleGraph.VertexCover`.
   - Proved Lemma 2 (`\label{lemma:vertex-covers}`, `SimpleGraph.card_vertexCoversOfCard_le` and `SimpleGraph.card_vertexCoversOfCard_eq_zero_of_lt`): for any simple graph $G$ on a finite vertex type $V$ with vertex cover number $\tau$, $|\mathcal{V}_m(G)| \le 2^{\tau} \binom{|V| - \tau}{m - \tau}$ for $\tau \le m$ (and $|\mathcal{V}_m(G)| = 0$ for $m < \tau$), via the neighborhood-expansion kernel `SimpleGraph.vertexCoverKernel`, with `K₂`/`K₃` sharpness witnesses.
2. **Reusable Deletion Distance & Inversion Graphs (`PaperLib.Combinatorics.Words.DeletionDistance`)**:
   - Formalized word symbol deletion `List.del`, symbol-deletion distance `List.delDist`, LCS duality on duplicate-free words (`List.delDist_add_lcsLength_eq_of_nodup`), and the `List.WithDelDist` metric space atop `PaperLib.Combinatorics.Words.UlamMetric`.
   - Formalized permutation deletion `Equiv.Perm.del`, `Equiv.Perm.delDist`, the exact falling-factorial cylinder count `Equiv.Perm.card_filter_del_eq`, and the amended Lemma 1 linking `Equiv.Perm.delDist` to `SimpleGraph.orderDisagreementGraph` and `SimpleGraph.inversionGraph σ.symm ∆ SimpleGraph.inversionGraph γ.symm`.
3. **Optimal Anticodes, Cylinders, Monotonicity & Open Conjectures (`Papers/arxiv_2403_02276/Basic.lean`)**:
   - Formalized `IsDelAnticode`, `maxDelAnticodeCard`, `delDiam`, `delBall`, `delBallInter`, and deletion cylinders `delCylinder` (exact diameter `min A.card (n - 1)`).
   - Proved the crude ball upper bound `maxDelAnticodeCard_le_descFactorial_mul_choose`, unconditional monotonicity and $(n + 1)$-tensoring (`Proposition 1`), codiameter limit convergence, and the equivalence `delAnticodeUpperConjecture_iff_limit` between `DelAnticodeUpperConjecture` and `DelAnticodeLimitConjecture`.
4. **Special Cases & Four-Ball Contraction Bound (`Papers/arxiv_2403_02276/SmallCases.lean`)**:
   - Resolved all parts of Proposition 2 (`maxDelAnticodeCard_self`, `maxDelAnticodeCard_sub_one`, `maxDelAnticodeCard_zero_right`, `maxDelAnticodeCard_sub_two` for $n \ge 2$, and `maxDelAnticodeCard_one_right` for $n \ge 1$) using symbol-deletion contractions `contractAt` and `Fin.revPerm`.
   - Proved Proposition 3 (`maxDelAnticodeCard_other_bounds`, `maxDelAnticodeCard_le_four_mul_choose_sq`, and `maxDelAnticodeCard_le_four_mul_pow_div_factorial`) for $1 \le k \le n$ via order-disagreement edges and four contracted radius-$(k-1)$ balls.
5. **Ball-Intersection Theorem 2 & Main Bound Theorem 1 (`Papers/arxiv_2403_02276/BallIntersection.lean`)**:
   - Built relative-rank interleaving `rankIn` and the exact combinatorial ball-intersection sum `card_delBallInter_le_sum` combining `SimpleGraph.card_vertexCoversOfCard_le` and cylinder cardinality.
   - Proved Theorem 2 (`card_delBallInter_le_of_delDist_eq` / `card_delBallInter_le_factorial_div_of_delDist_eq`) and deduced Theorem 1 (`maxDelAnticodeCard_bounds` / `maxDelAnticodeCard_bounds_div_factorial`) under standard Lean axioms for all $k \le n$.
6. **Compiling Formalization notes Witnesses (`Papers/arxiv_2403_02276/Errata.lean`)**:
   - Formalized explicit counterexamples under standard Lean axioms for the two formalization notes in `main.tex` (full-alphabet cylinder diameter in Example 1 and missing inverse $\sigma^{-1}$ in Lemma 1 on `Fin 3` and `Fin 4`).

## Source-to-Lean Correspondence

Unless prefixed by `SimpleGraph.`, `List.`, or `Equiv.Perm.`, all declarations below reside in `namespace Papers.arxiv_2403_02276`.

| Paper Item (`arXiv:2403.02276`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Main Question (`main.tex:77-79`) | `Basic.lean` | `IsDelAnticode`, `delAnticodes`, `maxDelAnticodeCard`, `delDiam` |
| `\label{example:best}` (`main.tex:83-85`) | `Basic.lean`, `Errata.lean` | `delCylinder`, `card_delCylinder`, `delDiam_delCylinder`, `delDiam_delCylinder_of_card_lt` |
| `\label{conjecture:upper bound}` (`main.tex:89-91, 142`) | `Basic.lean` | `DelAnticodeUpperConjecture`, `DelAnticodeConjecture`, `DelAnticodeLimitConjecture`, `delAnticodeUpperConjecture_iff_limit` |
| Ball union bound (`main.tex:98-101`) | `Basic.lean` | `delBall`, `card_delBall_le`, `descFactorial_le_maxDelAnticodeCard`, `maxDelAnticodeCard_le_descFactorial_mul_choose` |
| Theorem 1 (`\label{theorem:main-bound}`, `main.tex:104-109`) | `BallIntersection.lean` | `maxDelAnticodeCard_bounds`, `maxDelAnticodeCard_bounds_div_factorial` |
| Theorem 2 (`\label{theorem:ball-intersection}`, `main.tex:113-118`, `246-301`) | `BallIntersection.lean` | `rankIn`, `del_eq_of_del_eq_of_image_rankIn_eq`, `card_delBallInter_le_sum`, `card_delBallInter_le_of_delDist_eq` |
| Proposition 1 (`\label{proposition:basic properties}`, `main.tex:130-142`) | `Basic.lean` | `maxDelAnticodeCard_le_succ_right`, `maxDelAnticodeCard_le_succ_left`, `mul_maxDelAnticodeCard_le_succ_succ`, `exists_tendsto_normalizedCodiamAnticode` |
| Proposition 2 (`\label{proposition:special cases proven}`, `main.tex:144-151`, `204-227`) | `Basic.lean`, `SmallCases.lean` | `maxDelAnticodeCard_self`, `maxDelAnticodeCard_sub_one`, `maxDelAnticodeCard_zero_right`, `maxDelAnticodeCard_sub_two`, `maxDelAnticodeCard_one_right` |
| Proposition 3 (`\label{proposition:other bound}`, `main.tex:158-163`, `229-243`) | `SmallCases.lean` | `maxDelAnticodeCard_other_bounds`, `maxDelAnticodeCard_le_four_mul_choose_sq`, `maxDelAnticodeCard_le_four_mul_pow_div_factorial` |
| Lemma 1 (`\label{lemma:ulam-graphs}`, `main.tex:167-171`) | `DeletionDistance.lean`, `Errata.lean` | `SimpleGraph.orderDisagreementGraph`, `SimpleGraph.orderDisagreementGraph_eq_symmDiff_inversionGraph`, `Equiv.Perm.delDist_eq_vertexCoverNum_orderDisagreementGraph`, `ulamGraphs_literal_vertexCoverNum_fin4_counterexample` |
| Lemma 2 (`\label{lemma:vertex-covers}`, `main.tex:173-199`) | `VertexCoverCount.lean` | `SimpleGraph.vertexCoversOfCard`, `SimpleGraph.vertexCoverNumNat`, `SimpleGraph.vertexCoverKernel`, `SimpleGraph.card_vertexCoversOfCard_le`, `SimpleGraph.card_vertexCoversOfCard_eq_zero_of_lt` |
