# Lean 4 Formalization of *On the set partitions that require maximum sorts through the $aba-$avoiding stack* (arXiv:2403.05113)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the set partitions that require maximum sorts through the $aba-$avoiding stack*
- **Author(s)**: Yunseo Choi, Katelyn Gan, Andrew Li, Tiffany Zhu
- **Source**: [arXiv:2403.05113v1](https://arxiv.org/abs/2403.05113) (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Copyright**: Original paper copyright (c) 2024 the author(s), provided without warranties under CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation & Modifications**: Adapted (AI-generated Lean 4 formalization) from the source paper; mathematical definitions, statements, and proofs have been translated and formalized in Lean 4 as documented in this `README.md`. No endorsement by the original authors is implied.
- **Formalization License**: Apache-2.0 (see `Papers/arxiv_2403_05113/formalization.yaml`).

## Overview

Defant and Xia introduced the deterministic $aba$-avoiding stack-sorting map $\phi_{aba}$ on words representing set partitions (where two words represent equivalent set partitions when one is obtained from the other by a bijection on the alphabet, and a set partition is *sorted* when every letter's occurrences form a single contiguous run). Xia proved that every set partition $p$ with $N(p)$ distinct blocks is sorted after at most $N(p)$ passes of $\phi_{aba}$, and that $(a_1 a_2 \cdots a_{N(p)})^2$ requires all $N(p)$ passes when $N(p) \ge 3$.

Choi, Gan, Li, and Zhu (`arXiv:2403.05113`) characterize and enumerate set partitions of small length that require the maximum $N(p)$ passes through the $aba$-avoiding stack for $N(p) \ge 3$:

1. **Theorem 1.1** (`theorem_1_1`, `theorem_1_1_iff`): Every set partition $p$ with $N(p) \ge 3$ and $|p| \le 2N(p)$ that is not sorted after $\phi_{aba}^{N(p)-1}$ is equivalent to $(a_1 a_2 \cdots a_{N(p)})^2$.
2. **Theorem 1.2** (`theorem_1_2`, `theorem_1_2_finpartition`): For every fixed $N \ge 3$, the number of inequivalent set partitions $p$ with $N(p) = N$ and $|p| = 2N(p) + 1$ that are not sorted after $\phi_{aba}^{N(p)-1}$ is
   $$\binom{N+1}{2} + 2\binom{N}{2}.$$

All definitions and theorems in the paper are formalized from scratch with zero `sorry`s and zero megatheorems.

## Module Structure

| Module | Lines | Summary |
| :--- | ---: | :--- |
| `Papers/arxiv_2403_05113.lean` | 27 | Root umbrella re-exporting all formalization modules |
| `Papers/arxiv_2403_05113/Preliminaries.lean` | 1,346 | Word powers $p^m$, subwords $p_{[i:j]}$, reversal $\mathrm{r}(p)$, `WordEquiv` quotient, canonical restricted growth words (`toRGW`, `IsRGW`), bijections with `Setoid (Fin L)` and `Finpartition`, indices $\mathrm{ind}_p(S)$, $\mathrm{mcount}$, crossings, clumping, $C(p)$, $\mathrm{nc}(p)$, and $\mathrm{trunc}(p)$ |
| `Papers/arxiv_2403_05113/StackSort.lean` | 797 | Stack machines $\phi_\sigma$ and $\phi_{aba}$, $\phi_{aba} = \phi_\sigma$ for $\sigma = \{aba, aab\}$, Figure 2 example, alphabet/length preservation, `Equiv.Perm` equivariance, and **Lemma 2.1** (`lemma_2_1`) |
| `Papers/arxiv_2403_05113/ClumpingAndTrunc.lean` | 791 | Clumping persistence, clumping of $\mathrm{nc}(p)$ after one pass, **Corollary 2.2** (`corollary_2_2`), Xia's $N(p)$-step upper bound (`isSorted_phiAbaIter_numAlphabets`), low-$N$ threshold ($N(p) \le 2$), **Corollary 2.3** (`corollary_2_3`), and **Proposition 3.1** (`proposition_3_1`) |
| `Papers/arxiv_2403_05113/MainTheorem1.lean` | 1,430 | Xia's sharpness for $(a_1 \cdots a_k)^2$ (`not_isSorted_phiAbaIter_wordPow_two`), five-segment lossless inductive invariant, unified tail-unsorted characterization (`tail_unsorted_iff_double`), **Theorem 1.1** (`theorem_1_1`, `theorem_1_1_iff`), and $N=3$ witness (`theorem_1_1_witness_N3`) |
| `Papers/arxiv_2403_05113/LengthPlusOneStructure.lean` | 1,144 | Quotient-to-RGW counting bridge (`natCard_quotient_eq_finset_rgw`), **Lemma 3.2** (`lemma_3_2`), **Lemma 3.3** (`lemma_3_3`), and shared two-$a_*$-block stack-sorting decomposition (`two_aStar_block_phiAba`) |
| `Papers/arxiv_2403_05113/Lemma34.lean` | 764 | Right-heavy $|\mathrm{ind}_p(p_1)| = 2$ RGW parametrization `word34` and **Lemma 3.4** (`lemma_3_4`) |
| `Papers/arxiv_2403_05113/Lemma35.lean` | 923 | Left-heavy $|\mathrm{ind}_p(p_1)| = 2$ RGW parametrization `word35`, **Lemma 3.5** (`lemma_3_5`), disjointness (`disjoint_lemma34_lemma35`), and $|\mathrm{ind}_p(p_1)| = 2$ exhaustion (`mem_lemma34_or_lemma35_of_count_first_two`) |
| `Papers/arxiv_2403_05113/Lemma36.lean` | 1,289 | Bounded weak compositions, single-overflow stars-and-bars (`card_boundedCompFinset_two_mul`), chunk splitting/extraction, and **Lemma 3.6** (`lemma_3_6`) |
| `Papers/arxiv_2403_05113/MainTheorem2.lean` | 245 | **Theorem 1.2** on `Quotient (wordEquivSetoid A)` (`theorem_1_2`) and `Finpartition` (`theorem_1_2_finpartition`), plus `decide`-verified witnesses at $N = 3$ and $N = 4$ (`theorem_1_2_witness_N3`, `theorem_1_2_witness_N4`) |

## TeX-to-Lean Mapping

| Paper Item | Source Location | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Word power $p^m$, subword $p_{[i:j]}$, reversal $\mathrm{r}(p)$ | `introduction.tex` L37–L50, `nutsandbolts.tex` L13 | `wordPow`, `subword`, `rev` | `Preliminaries.lean` |
| Set-partition equivalence, $N(p)$, canonical RGWs, `Setoid`/`Finpartition` bridges | `introduction.tex` L37–L45 | `WordEquiv`, `wordEquivSetoid`, `numAlphabets`, `toRGW`, `IsRGW`, `quotientWordEquivRGW`, `rgwEquivSetoid`, `rgwEquivFinpartition` | `Preliminaries.lean` |
| Indices $\mathrm{ind}_p(S)$, $\mathrm{ind}_p^i(S)$, $\mathrm{mcount}(p)$ | `introduction.tex` L43, `nutsandbolts.tex` L15–L20 | `indSet`, `indSingleton`, `indNth`, `indSingletonNth`, `mcount` | `Preliminaries.lean` |
| Clumping, sorted partitions, $C(p)$, $\mathrm{nc}(p)$, $\mathrm{trunc}(p)$ | `introduction.tex` L56, `nutsandbolts.tex` L13–L19 | `IsCrossing`, `IsClumped`, `IsSorted`, `clumpedCount`, `leftmostNonClumped`, `trunc` | `Preliminaries.lean` |
| Stack-sorting maps $\phi_\sigma$ and $\phi_{aba}$, Figure 2 example | `introduction.tex` L103–L158 | `phiSigma`, `phiAba`, `phiAbaIter`, `phiAba_eq_phiSigma`, `figure2_phiAba_example` | `StackSort.lean` |
| **Lemma 2.1** (`\label{lem1}`, Xia's Lemma 3.4) | `nutsandbolts.tex` L4–L6 | `lemma_2_1`, `phiAba_peel_chunk`, `phiAba_two_occ`, `phiAba_three_occ`, `phiAba_nodup` | `StackSort.lean` |
| Xia's Lemma 3.1 ($\mathrm{nc}(p)$ clumped in $\phi_{aba}(p)$) & Theorem 3.2 ($\le N(p)$ sorts) | `introduction.tex` L158, `nutsandbolts.tex` L9 | `isClumped_phiAba_leftmostNonClumped`, `isSorted_phiAbaIter_numAlphabets` | `ClumpingAndTrunc.lean` |
| Low-$N$ threshold ($N(p) \le 2$ sorts in $\le N(p)-1$ steps) | `introduction.tex` L160–L162 | `isSorted_phiAbaIter_sub_one_of_numAlphabets_le_two`, `three_le_numAlphabets_of_unsorted` | `ClumpingAndTrunc.lean`, `LengthPlusOneStructure.lean` |
| **Corollary 2.2** | `nutsandbolts.tex` L8–L10 | `corollary_2_2` | `ClumpingAndTrunc.lean` |
| **Corollary 2.3** | `nutsandbolts.tex` L10–L12 | `corollary_2_3` | `ClumpingAndTrunc.lean` |
| **Proposition 3.1** | `proofs.tex` L3–L6 | `proposition_3_1`, `trunc_phiAbaIter`, `isSorted_phiAbaIter_trunc_iff` | `ClumpingAndTrunc.lean` |
| **Theorem 1.1** | `introduction.tex` L166–L168, `proofs.tex` L8–L14 | `theorem_1_1`, `theorem_1_1_structural`, `theorem_1_1_iff`, `theorem_1_1_witness_N3` | `MainTheorem1.lean` |
| **Lemma 3.2** | `proofs.tex` L17–L24 | `lemma_3_2`, `lemma_3_2_existsUnique_three` | `LengthPlusOneStructure.lean` |
| **Lemma 3.3** | `proofs.tex` L27–L32 | `lemma_3_3` | `LengthPlusOneStructure.lean` |
| **Lemma 3.4** | `proofs.tex` L36–L46 | `lemma_3_4`, `card_lemma34RGWFinset`, `mem_lemma34RGWFinset_iff` | `Lemma34.lean` |
| **Lemma 3.5** | `proofs.tex` L50–L60 | `lemma_3_5`, `card_lemma35RGWFinset`, `mem_lemma35RGWFinset_iff` | `Lemma35.lean` |
| **Lemma 3.6** | `proofs.tex` L64–L74 | `lemma_3_6`, `card_lemma36RGWFinset`, `mem_lemma36RGWFinset_iff` | `Lemma36.lean` |
| **Theorem 1.2** | `introduction.tex` L172–L174, `proofs.tex` L78–L80 | `theorem_1_2`, `theorem_1_2_finpartition`, `theorem_1_2_witness_N3`, `theorem_1_2_witness_N4` | `MainTheorem2.lean` |

## Formalization Notes

### Representations of Set Partitions and Enumeration Scope

In `introduction.tex` (lines 37–45), a set partition of $[n]$ into $N(p)$ blocks is represented as a word $p = p_1 p_2 \cdots p_n$ over an alphabet, up to alphabet relabeling (`WordEquiv p q`, defined via `Equiv.Perm A`). To ensure that inequivalent partitions of arbitrary block count $N$ can be realized inside a single type `A`, enumeration theorems over `Quotient (wordEquivSetoid A)` (`lemma_3_4`, `lemma_3_5`, `lemma_3_6`, `theorem_1_2`) assume `[Infinite A]`, and `Preliminaries.lean` + `MainTheorem2.lean` establish canonical bijections with restricted growth words `{ r : List ℕ // IsRGW r }`, `Setoid (Fin L)`, and Mathlib's `Finpartition (Finset.univ : Finset (Fin (2 * N + 1)))` (`theorem_1_2_finpartition`).

### Explicit $N(p) \ge 3$ Threshold in Enumeration Statements

As noted in `introduction.tex` (lines 160–162) and stated explicitly in **Theorem 1.1**, every set partition with $N(p) \le 2$ is sorted after at most $N(p) - 1$ passes of $\phi_{aba}$ (formalized as `isSorted_phiAbaIter_sub_one_of_numAlphabets_le_two` and `three_le_numAlphabets_of_unsorted`). Thus no set partition with $N(p) \in \{1, 2\}$ can remain unsorted after $\phi_{aba}^{N(p)-1}$, whereas the binomial formula $\binom{N+1}{2} + 2\binom{N}{2}$ in **Theorem 1.2** (and $\binom{N}{2}$ in **Lemmas 3.4–3.5**, as well as the stars-and-bars formula in **Lemma 3.6**) evaluates to positive integers at $N = 1, 2$. Accordingly, `lemma_3_4`, `lemma_3_5`, `lemma_3_6`, `theorem_1_2`, and `theorem_1_2_finpartition` state the standing hypothesis `3 ≤ N` explicitly.

### Uniform Handling of the $N(p) = 3$ Base Case in Lemmas 3.4, 3.5, and 3.6

In `proofs.tex` (lines 43, 57, and 71), the proofs of **Lemmas 3.4, 3.5, and 3.6** pass from $\mathrm{trunc}(\phi_{aba}(p)) = q p_1$ (where $N(q) = N(p) - 1$ and $|q| = 2(N(p)-1)$) to asserting that $q$ itself is not sorted by $\phi_{aba}^{N(p)-2}$, and then invoke **Theorem 1.1** on $q$. That reduction requires $N(q) \ge 3$, i.e., $N(p) \ge 4$: when $N(p) = 3$ ($N(q) = 2$), $q = (b_1 b_2)^2$ *is* sorted after $\phi_{aba}^1(q) = b_2^2 b_1^2$, even though $q p_1^\ell = b_1 b_2 b_1 b_2 p_1^\ell$ ($\ell \ge 1$) is *not* sorted after $\phi_{aba}^1(q p_1^\ell) = b_2 p_1^\ell b_2 b_1^2$. In `MainTheorem1.lean`, we prove `tail_unsorted_iff_double` directly for all $k \ge 2$ ($N(p) \ge 3$): for any word $q$ with $N(q) = k \ge 2$, $|q| \le 2k$, $x \notin q$, and $\ell \ge 1$, $\phi_{aba}^{k-1}(q x^\ell)$ is unsorted if and only if $q = (q_1 \cdots q_k)^2$ with $q_1, \dots, q_k$ pairwise distinct. This handles $N(p) = 3$ and $N(p) \ge 4$ uniformly across **Theorem 1.1** and **Lemmas 3.4–3.6**.

### Minor Prose Typo in Segment-Length Sums of Lemmas 3.4 and 3.5

At the end of the proof of **Lemma 3.4** (`proofs.tex`, line 45), the prose writes $|s_2| + |s_3| + |s_4| = N(p) - 1$ after deriving $\mathrm{r}(s_1) = \mathrm{r}(s_3)\mathrm{r}(s_4)a_*\mathrm{r}(s_2)$ with $|\mathrm{r}(s_1)| = N(p) - 1$; because $a_*$ contributes length $1$, the exact length identity is $|s_2| + |s_3| + |s_4| = N(p) - 2$, whose weak compositions into $3$ parts have cardinality $\binom{(N(p)-2)+2}{2} = \binom{N(p)}{2}$, matching the lemma's stated $\binom{N(p)}{2}$ count. The analogous prose typo $|s_1| + |s_2| + |s_3| = N(p) - 1$ (in place of $N(p) - 2$) appears at the end of **Lemma 3.5** (`proofs.tex`, line 59). Both bijections are formalized via `split_range'_at_pair` over `orderedPairs N` of exact cardinality `N.choose 2`.

### Commented-Out Source Stubs (`future_directions.tex` and `acknowl.tex`)

In `main.tex` (lines 147–149), `\input{future_directions}` and `\input{acknowl}` are commented out; `future_directions.tex` contains only an empty `\begin{conjecture} \end{conjecture}` placeholder with no mathematical statement, and `acknowl.tex` is blank. Consequently, no conjecture declaration is introduced.
