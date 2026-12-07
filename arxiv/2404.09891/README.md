# Convolution Identities of Stirling Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Unbound Summation Index in Section 3, Corollary 9(b) (`main.tex`, line 801)

- **Source location**: `main.tex` (`arXiv:2404.09891v1`), Section 3,
  Corollary 9(b) (second unnumbered corollary of Section 3, `\begin{corl}[$1\le m\le n$]`, line 801):
  $$\sum_{k=m}^{n}\genfrac{[}{]}{0pt}{}{n}{k}\genfrac{\{}{\}}{0pt}{}{k}{m}(-2)^{j-m}=\frac{n!}{m!}\binom{m}{n-m}(-2)^{m-n}.$$
- **Description**: In the left-hand side sum over $k \in \{m, \dots, n\}$, the exponent of $-2$
  is printed as $j - m$ with an unbound variable $j$, carried over from the inner summation index
  $j$ in Theorem 8(b) (`\label{thm=2}`, line 743). Specializing $\lambda = 0$ in Theorem 8(b)
  collapses the double sum via $0^{i-j} = \delta_{i,j}$ to the diagonal $i = j = k$, so the
  intended summation exponent is $k - m$.
- **Counterexample (`ConvolutionIdentities.lean`)**: `Papers.arxiv_2404_09891.yang_qiao_convolution_b_typo_counterexample`
  evaluates the literal printed formula over $\mathbb{Q}$ at $m = 1, n = 1, j = 2$, where the
  left-hand side equals $(-2)^{2-1} = -2$ while the right-hand side equals
  $\frac{1!}{1!}\binom{1}{0}(-2)^{1-1} = 1$.
- **Amended theorem (`ConvolutionIdentities.lean`)**: `Papers.arxiv_2404_09891.yang_qiao_convolution_b`
  proves the amended identity for all $m \le n$ over any characteristic-zero field $K$:
  $$\sum_{k=m}^{n} \genfrac{[}{]}{0pt}{}{n}{k} \genfrac{\{}{\}}{0pt}{}{k}{m} (-2)^{k-m} = \frac{n!}{m!} \binom{m}{n-m} (-2)^{m-n}.$$

## Source & Attribution

- **Title**: *Convolution Identities of Stirling Numbers*
- **Author(s)**: Nadia Na Li, Wenchang Chu
- **Copyright**: Copyright © 2024 Nadia Na Li, Wenchang Chu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.09891 (`arXiv:2404.09891v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This directory contains a complete formalization of the compiled mathematics in Nadia Na Li and
Wenchang Chu, *Convolution Identities of Stirling Numbers* (`arXiv:2404.09891v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2404_09891`:

1. **Section 1 — Recurrence Polynomials**: Defines Stenlund's bivariate sequence
   $\{P_n(x, z)\}_{n \in \mathbb{N}}$ and Li--Chu's three-parameter sequence
   $\{Q_n(x, y, \lambda)\}_{n \in \mathbb{N}_0}$ over arbitrary commutative binomial rings,
   verifies the small cases $Q_1, Q_2, Q_3$, and proves the specialization
   $P_{n+1}(x, z) = x\, Q_n(x, -z, -1 - z)$.
2. **Section 2 — Generating Function & General Stirling Convolution**: Proves the rational
   generating function
   $Q(\tau) = \sum_{n=0}^{\infty} Q_n(x, y, \lambda) \tau^n = \frac{(1 - \tau)^{\lambda}}{1 - x + x(1 - \tau)^y}$
   in `PowerSeries R` over any commutative binomial ring $R$ (Lemma 1), establishes
   the single-sum expansion
   $Q_n(x, y, \lambda) = \sum_{k=0}^{\infty} (-1)^{n+k} \binom{\lambda + ky}{n} \frac{x^k}{(1 - x)^{k+1}}$
   both in `PowerSeries K` and as a convergent `HasSum` over any `RCLike` field for $\|x\| < 1/2$
   (Proposition 2), derives the double-sum and triple-sum expansions of
   $Q_n(x, y, \lambda)$ together with Stenlund's double-sum formula for $P_n(x, z)$, and
   establishes the general four-parameter Stirling convolution identity (Theorem 5).
3. **Section 3 — Specializations & Classical Convolution Identities**: Specializes $y = \pm 1$
   and $y = 1/2, 2$ (via Gould's alternating binomial identity, Eq. 3.164) to obtain the two
   parametric pairs of Stirling convolution identities (Theorem 6 `\label{thm=1}` and Theorem 8
   `\label{thm=2}`) and their $\lambda = 0$ corollaries: Stirling orthogonality, the unsigned
   Stirling--Lah identity, and Yang--Qiao's Stirling--Bessel convolution identities.

## Module Structure

- [`Papers/arxiv_2404_09891.lean`](Papers/arxiv_2404_09891/): Root re-export module for the paper.
- [`Polynomials.lean`](Papers/arxiv_2404_09891/Polynomials.lean): Section 1 (`stenlundP`, `stirlingQ`, `stirlingQ_one`,
  `stirlingQ_two`, `stirlingQ_three`, `stenlundP_succ_eq_mul_stirlingQ`).
- [`GeneratingFunction.lean`](Papers/arxiv_2404_09891/GeneratingFunction.lean): Section 2 first half — Lemma 1
  (`stirlingQSeries_eq`), Proposition 2 (`hasSum_stirlingQ_powerSeries`, `hasSum_stirlingQ_rclike`),
  and Proposition 3 (`stirlingQ_eq_double_sum`).
- [`TripleSumConvolution.lean`](Papers/arxiv_2404_09891/TripleSumConvolution.lean): Section 2 second half — Proposition 4
  (`factorial_mul_stirlingQ_eq_triple_sum`, `stirlingQ_eq_triple_sum`), Stenlund's double-sum
  formula (`stenlundP_eq_double_sum`), and Theorem 5 (`stirling_convolution_general`).
- [`ConvolutionIdentities.lean`](Papers/arxiv_2404_09891/ConvolutionIdentities.lean): Section 3 — Theorem 6
  (`stirling_convolution_one`, `stirling_convolution_neg_one`), Corollary 7
  (`stirling_orthogonality_of_le`, `stirling_lah_convolution_of_le`), Gould's identity
  (`gould_half_choose_alternating_sum`), Theorem 8 (`stirling_convolution_half`,
  `stirling_convolution_two`), Corollary 9 (`yang_qiao_convolution_a`,
  `yang_qiao_convolution_b`), typo counterexample (`yang_qiao_convolution_b_typo_counterexample`),
  and rational witness (`stirling_convolution_witness_rat`).
