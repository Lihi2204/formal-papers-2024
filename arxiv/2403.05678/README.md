# Ellipsephic harmonic series revisited (`arXiv:2403.05678`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record boundary statement discrepancies and minor notational observations
identified while formalizing Jean-Paul Allouche, Yining Hu, and Claude Morin, *Ellipsephic
harmonic series revisited* (`arXiv:2403.05678`, submitted 2024-03-08; compiled source
`main.tex`).

None of the items below affects the paper's main limit theorem, Equation (1.2)
($\lim_{k \to \infty} \sum_{n \ge 1,\, a_{w,B}(n) = k} \frac{1}{n} = B^{|w|} \log B$), which
is formalized unconditionally in `RationalProduct.lean` (`tendsto_blockHarmonicSum`) under
standard Lean axioms.

### Statement Discrepancies (with Formal Counterexamples)

#### 1. Missing length bound $r \le |w|$ in Lemma 2, Case 1 (`main.tex`, lines 251–258)

- **Source statement**: For an integer $t$ with base-$B$ expansion $b_1 b_2 \ldots b_s$ and
  $1 \le r \le s$, if $b_1 \ldots b_r$ is not a suffix of $w$, then
  $$\sum_{a_{w,B}(B^r n + v(b_1 \ldots b_r)) = k} L(B^s n + t)
    = \sum_{a_{w,B}(B^{r-1} n + v(b_1 \ldots b_{r-1})) = k} L(B^s n + t).$$
- **Note**: The condition "$b_1 \ldots b_r$ is not a suffix of $w$" guarantees that
  deleting the final digit $b_r$ of $B^r n + v(b_1 \ldots b_r)$ does not remove an occurrence of
  $w$ ending at $b_r$ only when $r \le |w|$. When $r > |w|$, the string $b_1 \ldots b_r$ is
  automatically not a suffix of $w$ by length, yet $w$ may still occur as a proper suffix of
  $b_1 \ldots b_r$.
- **Formal counterexample** (`Errata.lean`,
  `Papers.arxiv_2403_05678.erratum_lemma_reduce_not_suffix_counterexample`):
  Take $B = 2$, $w = [1]$, $t = 3$ (whose leading-zero-free base-$2$ expansion is $b = [1, 1]$,
  so $s = 2$), $r = 2$, and $k = 1$. Then $1 \le r \le s$ and $[1, 1]$ is not a suffix of
  $[1]$, but for every $n \ge 0$ we have $a_{[1],2}(4n + 3) = a_{[1],2}(n) + 2 \ge 2$, so the
  left-hand sum is $0$, whereas $a_{[1],2}(2n + 1) = 1 \iff n = 0$, so the right-hand sum is
  $L_2(3) = \log_2(3/4) < 0$.
- **Repair & impact**: Adding the hypothesis $r \le |w|$ makes the identity hold for every
  summation domain (`Reduction.lean`, `lemma_reduce_not_suffix`). The proof of Theorem 3 is
  unaffected because the reduction tree begins at $r = |w| - 1 < |w|$ and decreases $r$ at
  each step.

#### 2. Missing $k = 0$ boundary term over $n \ge 1$ in Lemma 2, Case 2 (Eq. (2.4), `main.tex`, lines 260–269)

- **Source statement**: When $b_1 \ldots b_r$ is a suffix of $w$,
  $$\sum_{a_{w,B}(B^r n + v(b_1 \ldots b_r)) = k} L(B^s n + t)
    = \sum_{a_{w,B}(B^{r-1} n + v(b_2 \ldots b_r)) = k} L(B^{s-1} n + t')
    - \sum_{\substack{j = 0 \\ j \neq b_1}}^{B-1}
      \sum_{a_{w,B}(B^{r-1} n + v_j) = k} L(B^s n + t_j),$$
  with summation over $n \ge 1$ when $w = 0^p$ (following lines 212 and 283).
- **Note**: The proof splits the index $n$ in the first right-hand sum into residue
  classes $B m + j$. When $w = 0^p$ (so $b_1 = 0$) and the sums are restricted to $n \ge 1$,
  the terms $n = j \in \{1, \dots, B - 1\}$ on the right-hand side correspond to $m = 0$ in
  the $j \neq 0$ subsums. Because $0 \le v_j < B^{r-1} < B^p$, each $m = 0$ term has
  $a_{w,B}(v_j) = 0$ and therefore contributes an uncancelled boundary term
  $-\sum_{j = 1}^{B-1} L_B(v(j b_2 \ldots b_s))$ at $k = 0$.
- **Formal counterexample** (`Errata.lean`,
  `Papers.arxiv_2403_05678.erratum_lemma_reduce_suffix_allZero_counterexample`):
  Take $B = 2$, $w = [0, 0]$, $b = [0, 0]$ ($s = 2$, $t = 0$), $r = 1$, and $k = 0$ (the root
  reduction step invoked in Theorem 3 for $w = 00$). Over $n \ge 1$, the left-hand side equals
  $-1$ (by Proposition 1), whereas the right-hand side equals
  $-1 + L_2(2) = -1 + \log_2(2/3) \neq -1$.
- **Repair & impact**: The exact identity over $n \ge 1$ carries the explicit boundary term
  $-\mathbf{1}_{k=0} \sum_{j=1}^{B-1} L_B(v(j b_2 \ldots b_s))$ (`Reduction.lean`,
  `lemma_reduce_suffix_of_isAllZero_exact`). For all $k \ge 1$, the boundary term vanishes and
  the $n \ge 1$ identity holds verbatim (`lemma_reduce_suffix_of_isAllZero_pos`). Over
  $n \ge 0$ (with the convention $L_B(0) = 0$), the identity holds verbatim for all $k \ge 0$
  (`lemma_reduce_suffix_nat`).

#### 3. The $k = 0$ fiber over $n \ge 1$ for $w = 0^p$ ($p \ge 2$) in Theorem 3 (Eq. (2.5), `main.tex`, lines 278–288)

- **Source statement**: For every nonempty base-$B$ word $w$, there exists a rational function
  $b_w(n)$ such that for all $k \ge 0$,
  $$\sum_{a_{w,B}(n) = k} \log_B(b_w(n)) = -1$$
  (summed over $n \ge 1$ for $w = 0^p$ and $n \ge 0$ otherwise), with
  $\log(b_w(n)) = -\frac{1}{B^{|w|} n} + \mathcal{O}(1/n^2)$ (Eq. (2.6)).
- **Note**: For $w = 0^p$ with $p \ge 2$ summed over $n \ge 1$, the boundary term from
  Item 2 accumulates at $k = 0$: the rational function $b_w$ constructed by the reduction tree
  has a nonzero leaf sum at $n = 0$ (coming from leaves with $t > 0$), so dropping $n = 0$
  shifts the $k = 0$ sum away from $-1$. Moreover, no positive rational function—even with real
  coefficients—can satisfy the $n \ge 1$ identity simultaneously for all $k \ge 0$.
- **Formal counterexamples** (`Errata.lean`):
  1. `Papers.arxiv_2403_05678.erratum_theorem_general_bwRatFunc_zero_fiber`: for $B = 2$ and
     $w = [0, 0]$, the constructed rational function
     $b_{[0,0]}(n) = \frac{2n}{2n+1} \cdot \frac{4n+3}{4n+2}$ satisfies
     $$\sum_{\substack{n \ge 1 \\ a_{[0,0],2}(n) = 0}} \log_2(b_{[0,0]}(n))
       = -1 + \log_2(2/3) \neq -1.$$
  2. `Papers.arxiv_2403_05678.erratum_theorem_general_no_ratFunc`: there does **not** exist
     any $f \in \mathrm{RatFunc}\,\mathbb{R}$ positive on $\mathbb{Z}_{\ge 1}$ such that
     $\sum_{n \ge 1,\, a_{[0,0],2}(n) = k} \log_2(f(n)) = -1$ for all $k \ge 0$. (Any such $f$
     would have to agree with $b_{[0,0]}$ on $\mathbb{Z}_{\ge 1}$—otherwise the rational ratio
     $f / b_{[0,0]}$ is eventually strictly $> 1$ or strictly $< 1$, forcing a strictly nonzero
     sum on a sufficiently large nonempty fiber $k$ where every $n$ satisfies $n \ge k$—which
     then contradicts the $k = 0$ fiber value $-1 + \log_2(2/3)$.)
- **Repair & impact**: The amended Theorem 3 (`RationalProduct.lean`, `theorem_general`)
  holds for all $k \ge 0$ whenever $w \neq 0^p$ or $|w| = 1$ (`theorem_general_of_not_isAllZero`,
  `theorem_general_of_isAllZero_singleton`), and for all $k \ge 1$ whenever $w = 0^p$ with
  $|w| \ge 2$ (`theorem_general_of_isAllZero_pos`). In addition, the signed leaf-sum identity
  over $n \ge 0$ holds for every nonempty word $w$ and every $k \ge 0$
  (`tsum_leafLogSum_root`). Because Equation (1.2) only uses the limit $k \to \infty$
  (hence $k \ge 1$), the main limit theorem is completely unaffected.

### Minor Typographical and Notational Observations

- **`main.tex`, line 184**: The parenthetical convergence note writes
  "$L(n) \sim \frac{1}{n \log B}$"; the sign is negative,
  $L(n) = \log_B\left(\frac{n}{n+1}\right) \sim -\frac{1}{n \log B}$. This does not affect
  absolute convergence of $d_w(k)$ and $e_w(k)$.
- **`main.tex`, line 302**: The proof of Theorem 3 states "Then $b_w(n)$ is the sum of the
  summands of the leaves of this tree." More precisely, the sum of the leaf summands equals
  $\log_B(b_w(n))$, whereas the rational function $b_w(n)$ itself is the product of the
  corresponding rational factors (`RationalProduct.lean`, `bwRatFunc`,
  `logb_bwRatFunc_eq_leafLogSum`).
- **`main.tex`, lines 351, 356, 358, and 361 (Remark 2)**: In lines 351–358, the informal
  shorthand $O(1/n^2)$ outside the summation sign $\sum_{s_B(n) = k}$ denotes a uniformly
  bounded tail $\sum_{s_B(n) = k} O(1/n^2)$ tending to $0$ as $k \to \infty$. In line 361,
  solving for $\ell = \lim_{k \to \infty} \sum_{s_B(n) = k} \frac{1}{n}$ implicitly assumes
  that the limit exists; `DigitSumRemark.lean` (`tendsto_digitSumHarmonicSum`) supplies the
  uniform $\mathcal{O}(1/n^2)$ tail bound and proves existence of the limit unconditionally.

## Source & Attribution

- **Title**: *Ellipsephic harmonic series revisited*
- **Author(s)**: Jean-Paul Allouche, Yining Hu, Claude Morin
- **Copyright**: Copyright © 2024 Jean-Paul Allouche, Yining Hu, Claude Morin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.05678 (`arXiv:2403.05678v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*Formalized source*: `main.tex` (`arXiv:2403.05678`, submitted 2024-03-08; single staged version).

## Overview & Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every theorem,
proposition, lemma, remark, and displayed limit in Allouche, Hu, and Morin, *Ellipsephic
harmonic series revisited* (`arXiv:2403.05678`). Every result—including the cited Kempner-type
convergence lemma and the Allouche–Cohen–Mendès France–Shallit logarithmic identity
(Eq. (2.7))—is proved unconditionally **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no extra axioms or conditional hypotheses.

Three boundary statement discrepancies in the compiled source (Lemma 2, Case 1 when $r > |w|$;
Lemma 2, Case 2 at $k = 0$ over $n \ge 1$ for $w = 0^p$; and Theorem 3 at $k = 0$ over
$n \ge 1$ for $w = 0^p$, $p \ge 2$) are documented in `## Formalization Notes`, proved in
amended form in [`Reduction.lean`](Papers/arxiv_2403_05678/Reduction.lean) and
[`RationalProduct.lean`](Papers/arxiv_2403_05678/RationalProduct.lean), and accompanied by formal counterexamples
(including a full existential disproof over `RatFunc ℝ`) in [`Errata.lean`](Papers/arxiv_2403_05678/Errata.lean).
None of these boundary issues affects the paper's main theorem, Equation (1.2), which
takes $k \to \infty$.

All Lean declarations reside in `namespace Papers.arxiv_2403_05678` and are re-exported by
[`Papers/arxiv_2403_05678.lean`](Papers/arxiv_2403_05678/).

## Module Layout

| File | Mathematical content |
|:--- |:--- |
| [`BlockCount.lean`](Papers/arxiv_2403_05678/BlockCount.lean) | Base-$B$ words (`IsBaseWord`, `isAllZero`, `wordVal`), MSB expansions (`msbDigits`), subword counts (`subwordCount`, `blockCount` $= a_{w,B}(n)$), shift recurrences, and fiber witnesses. |
| [`HarmonicSeries.lean`](Papers/arxiv_2403_05678/HarmonicSeries.lean) | Kempner-type convergence (`summable_inv_of_blockCount_eq`, `summable_inv_affine_of_blockCount_eq`) and the Section 2 asymptotic comparison principle (`tendsto_blockHarmonicSum_of_tendsto_fiberSum`). |
| [`Reduction.lean`](Papers/arxiv_2403_05678/Reduction.lean) | Logarithmic kernel $L_B(n) = \log_B(n/(n+1))$ (`logRatio`), Eq. (2.3) (`logRatio_sub_sum_range`), Proposition 1 (Eq. (2.1): `prop_minus1`) and its proof identity Eq. (2.2) (`dSum_sub_eSum_of_not_isAllZero`, `dSum_sub_eSum_of_isAllZero`), and Lemma 2 (Case 1: `lemma_reduce_not_suffix`; Case 2, Eq. (2.4): `lemma_reduce_suffix_nat`, `lemma_reduce_suffix_of_isAllZero_exact`, `lemma_reduce_suffix_of_isAllZero_pos`). |
| [`RationalProduct.lean`](Papers/arxiv_2403_05678/RationalProduct.lean) | Reduction tree $T$ (`redLeaves`, `leafLogSum`), genuine rational function $b_w \in \mathrm{RatFunc}\,\mathbb{Q}$ (`bwRatFunc`), Theorem 3 (Eq. (2.5): `theorem_general`; asymptotic expansion Eq. (2.6): `isBigO_log_bwRatFunc`), Remark 1 (`theorem_general_binary`), main limit Eq. (1.2) (`tendsto_blockHarmonicSum`, `tendsto_tsum_inv_of_blockCount_eq`), Farhi's theorem (`tendsto_blockHarmonicSum_farhi`), and the binary identity $a_{1,2} = s_2$ (`blockCount_two_one_eq_digitSum`, `tendsto_blockHarmonicSum_two_one`). |
| [`DigitSumRemark.lean`](Papers/arxiv_2403_05678/DigitSumRemark.lean) | Remark 2: direct proof of the Allouche–Cohen–Mendès France–Shallit identity Eq. (2.7) (`tsum_log_div_floor_eq_neg_log`), uniform $\mathcal{O}(1/n^2)$ tail estimates, unconditional proof of Eq. (1.1) (`tendsto_digitSumHarmonicSum`, `tendsto_tsum_inv_of_digitSum_eq`), and its base-$2$ specialization (`tendsto_digitSumHarmonicSum_two`). |
| [`Errata.lean`](Papers/arxiv_2403_05678/Errata.lean) | Formal counterexamples for Lemma 2, Case 1 (`erratum_lemma_reduce_not_suffix_counterexample`), Lemma 2, Case 2, Eq. (2.4) (`erratum_lemma_reduce_suffix_allZero_counterexample`), and Theorem 3, Eq. (2.5) (`erratum_theorem_general_bwRatFunc_zero_fiber`, `erratum_theorem_general_no_ratFunc`). |

## Source-to-Lean Correspondence

| Compiled source (`main.tex`) | Lean declaration (`Papers.arxiv_2403_05678.*`) | Notes |
|:--- |:--- |:--- |
| Farhi's theorem (Section 1, lines 120–124) | `tendsto_blockHarmonicSum_farhi` | Base $B = 10$, single digit $j < 10$. |
| Eq. (1.1) (Section 1, lines 130–133) | `tendsto_digitSumHarmonicSum`, `tendsto_tsum_inv_of_digitSum_eq` | Unconditional proof of limit existence and value $\frac{2 \log B}{B - 1}$. |
| Binary $a_{1,2} = s_2$ limit (Section 1, lines 134–139) | `blockCount_two_one_eq_digitSum`, `tendsto_blockHarmonicSum_two_one`, `tendsto_digitSumHarmonicSum_two` | Equality of series and limit $2 \log 2$. |
| Main theorem, Eq. (1.2) (Section 1, lines 142–144) | `tendsto_blockHarmonicSum`, `tendsto_tsum_inv_of_blockCount_eq` | Holds for every $B \ge 2$ and nonempty base-$B$ word $w$. |
| Kempner convergence (Section 2, lines 153–156) | `summable_inv_of_blockCount_eq`, `summable_subtype_inv_of_blockCount_eq` | Proved directly via digit-block counting. |
| Section 2 comparison principle (lines 156–164) | `tendsto_blockHarmonicSum_of_tendsto_fiberSum` | General $\mathcal{O}(1/n^2)$ transfer from fiber sums to `blockHarmonicSum`. |
| Proposition 1, Eq. (2.1) (lines 171–179) | `prop_minus1`, `prop_minus1_of_not_isAllZero`, `prop_minus1_of_isAllZero`, `prop_minus1_nat` | Exact match for all $B \ge 2$, valid $w$, and $k \ge 0$. |
| Proposition 1 proof: Eq. (2.2) (lines 205–212) and Eq. (2.3) (lines 218–221) | `dSum_sub_eSum_of_not_isAllZero`, `dSum_sub_eSum_of_isAllZero`, `logRatio_sub_sum_range` | Fiber-difference identity Eq. (2.2) and kernel telescoping identity Eq. (2.3). |
| Lemma 2, Case 1 (lines 251–258) | `lemma_reduce_not_suffix` | Repaired with $r \le |w|$; counterexample in `Errata.lean`. |
| Lemma 2, Case 2, Eq. (2.4) (lines 260–269) | `lemma_reduce_suffix_nat`, `lemma_reduce_suffix_of_isAllZero_exact`, `lemma_reduce_suffix_of_isAllZero_pos` | Exact $n \ge 1$ boundary term at $k = 0$ when $w = 0^p$; counterexample in `Errata.lean`. |
| Theorem 3: Eq. (2.5) and Eq. (2.6) (lines 278–323) | `bwRatFunc`, `theorem_general`, `theorem_general_of_not_isAllZero`, `theorem_general_of_isAllZero_singleton`, `theorem_general_of_isAllZero_pos`, `tsum_leafLogSum_root`, `isBigO_log_bwRatFunc` | Genuine $b_w \in \mathrm{RatFunc}\,\mathbb{Q}$; Eq. (2.5) requires $k \ge 1$ for $w = 0^p$ ($p \ge 2$) over $n \ge 1$ (disproof at $k = 0$ in `Errata.lean`); `isBigO_log_bwRatFunc` proves Eq. (2.6). |
| Remark 1 (lines 325–328) | `theorem_general_binary` | Base $B = 2$ specialization of Theorem 3. |
| Remark 2, Eq. (2.7) (lines 332–366) | `tsum_log_div_floor_eq_neg_log`, `isBigO_digitSumLogTerm_sub`, `tendsto_one_sub_mul_digitSumHarmonicSum_add_sum`, `tendsto_digitSumHarmonicSum` | Direct proof of Eq. (2.7) (`tsum_log_div_floor_eq_neg_log`) and the reducing trick for Eq. (1.1). |

## Verification

Build and audit this paper with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2403_05678
```

All declarations compile with zero `sorry`s and depend only on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
