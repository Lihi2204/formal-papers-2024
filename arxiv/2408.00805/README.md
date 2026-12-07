# Even Binary Palindromic Words and the Collatz-Hailstone Iterations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to `Raptis-HailstoneV3-2024.tex` (`arXiv:2408.00805v1`). Each substantive formula discrepancy is verified by a compiling counterexample theorem in `Papers.arxiv_2408_00805` (`Papers/arxiv_2408_00805/MirrorDynamics.lean`) alongside the sharp amended statement.

1. **Lower summation limit in the divisibility-indicator formula for $t(x)$ (`Raptis-HailstoneV3-2024.tex`, line 121)**:
   - *Source statement*: $t(x) = \sum_{i=0}^{l_2(x)} \mathbf{1}_{\bmod(x, 2^i) = 0}$.
   - *Discrepancy*: Since $2^0 = 1$ divides every integer $x$, the $i = 0$ term always contributes $1$, so the sum starting at $i = 0$ evaluates to $t(x) + 1$ for every $x \ge 1$ (e.g. at $x = 1$, the sum equals $1 \ne 0 = t(1)$; verified in `erratum_line121_counterexample`).
   - *Amended statement*: Starting the summation at $i = 1$ gives $t(x) = \sum_{i=1}^{l_2(x)} \mathbf{1}_{x \equiv 0 \pmod{2^i}}$ for all $x \ge 1$ (`tzs_eq_sum_dvd` in `Basic.lean`).

2. **Outer reflection width in the concatenation antihomomorphism (`Raptis-HailstoneV3-2024.tex`, line 407)**:
   - *Source statement*: $\mathcal{R}_L(|x| + |y| 2^L) = \mathcal{R}_L(|y|) + \mathcal{R}_L(|x|) 2^L$.
   - *Discrepancy*: Concatenating two words of lengths $L_1$ and $L_2$ produces a word of length $L_1 + L_2$ (namely $2L$ when $L_1 = L_2 = L$), whereas applying $\mathcal{R}_L$ truncates to the low $L$ bits (e.g. at $L = 1, x = 0, y = 1$, $\mathcal{R}_1(0 + 1 \cdot 2^1) = 0 \ne 1 = \mathcal{R}_1(1) + \mathcal{R}_1(0) \cdot 2^1$; verified in `erratum_line407_counterexample`).
   - *Amended statement*: For all $x < 2^{L_1}$ and $y \in \mathbb{N}$, $\mathcal{R}_{L_1 + L_2}(x + y \cdot 2^{L_1}) = \mathcal{R}_{L_2}(y) + \mathcal{R}_{L_1}(x) \cdot 2^{L_2}$ (`reflect_add_two_pow_mul` in `Reflection.lean`).

3. **Zero exclusion in the non-increasing order of Proposition 1 (`Raptis-HailstoneV3-2024.tex`, Proposition 1, lines 468–475)**:
   - *Source statement*: Over $s(L) = \{0, \dots, 2^L - 1\}$, $(t \circ \mathcal{R}_L)(n)$ is a decreasing-order sorting permutation of $t(n)$.
   - *Discrepancy*: While $n \mapsto t(\mathcal{R}_L(n))$ is a permutation of $n \mapsto t(n)$ on all of $s(L)$, at $n = 0$ one has $\mathcal{R}_L(0) = 0$ and $t(\mathcal{R}_L(0)) = 0 < L - 1 = t(\mathcal{R}_L(1))$ for every $L \ge 2$, so the $n = 0$ entry breaks non-increasing order.
   - *Amended statement*: `tzs_reflect_perm` proves the permutation property over all of $s(L) = \mathrm{range}(2^L)$, while the non-increasing order statements (`tzs_reflect_antitoneOn`, `tzs_reflect_pairwise_ge` in `Reflection.lean`) restrict $s(L)$ to $1 \le n < 2^L$ (excluding $n = 0$, matching the zero exclusion recorded for Eq. (7) below).

4. **Zero exclusion in the reflection duality identity (`Raptis-HailstoneV3-2024.tex`, Eq. (7), line 517)**:
   - *Source statement*: $l_2(x) + (t \circ \mathcal{R}_L)(x) = (l_2 \circ \mathcal{R}_L)(x) + t(x) = L_{\max}$ across $s(L)$.
   - *Discrepancy*: At $x = 0 \in s(L)$, $\mathcal{R}_L(0) = 0$ and $l_2(0) = t(0) = 0$, so both sums equal $0 \ne L$ for $L \ge 1$.
   - *Amended statement*: For all $1 \le x < 2^L$, $l_2(x) + t(\mathcal{R}_L(x)) = L$ (`bitLen_add_tzs_reflect`) and $l_2(\mathcal{R}_L(x)) + t(x) = L$ (`bitLen_reflect_add_tzs` in `Reflection.lean`).

5. **Partial-sum upper limit, drift term, and exponent sign in Corollary 1 and Eqs. (11)–(12) (`Raptis-HailstoneV3-2024.tex`, lines 623, 627, 635–636)**:
   - *Source statement*: Corollary 1A & 1B write $\mathcal{P}_{2k}(i) = 2^{k-1} 3 \sum_{i=1}^{2^k} 2^{-t(i)}$ and $\mathcal{R}_k(i) = 2^k \bigl(3 \sum_{i=1}^{2^k} 2^{-t(i)-1} - 1\bigr)$, and Eqs. (11)–(12) write $\mathcal{P}_{2k}(i) = \frac{3}{2} \sum_{i=1}^{2^k} 2^{-l_2(r(i))}$ and $\mathcal{R}_k(i) = \frac{3}{2} \sum_{i=1}^{2^k} 2^{-l_2(r(i))} - 2^k$.
   - *Discrepancy*: Telescoping $\mathfrak{\Delta}\mathcal{P}_{2k}(j) = 3 \cdot 2^{k - t(j) - 1}$ from $j = 1$ to $n \in \{0, \dots, 2^k - 1\}$ sums over $1 \le j \le n$ rather than $1 \le j \le 2^k$ (the source text describes the result as "the sequence of partial summands" and reuses $i$ as both argument and dummy index; e.g. at $k = 2, n = 3$, $\mathcal{P}_4(3) = 15 \ne 33/2$; verified in `erratum_corollary1A_counterexample`). Additionally, $\mathcal{R}_k(n) = \mathcal{P}_{2k}(n) - n \cdot 2^k$ subtracts $n$ rather than $1$ inside the parentheses in Corollary 1B (and $n \cdot 2^k$ in Eq. (12)), and substituting $k - t(j) = l_2(\mathcal{R}_k(j))$ from Eq. (7) yields $2^{k - t(j)} = 2^{+l_2(\mathcal{R}_k(j))}$ rather than $2^{-l_2(r(i))}$.
   - *Amended statement*: For all $k \ge 1$ and $0 \le n < 2^k$, $\mathcal{P}_{2k}(n) = 3 \cdot 2^{k-1} \sum_{j=1}^n 2^{-t(j)} = \frac{3}{2} \sum_{j=1}^n 2^{l_2(\mathcal{R}_k(j))}$ (`evenPalindrome_eq_sum_tzs`, `evenPalindrome_eq_sum_bitLen_reflect`) and $\mathcal{R}_k(n) = 2^k \bigl(3 \sum_{j=1}^n 2^{-t(j)-1} - n\bigr) = \frac{3}{2} \sum_{j=1}^n 2^{l_2(\mathcal{R}_k(j))} - n \cdot 2^k$ (`reflect_eq_sum_tzs`, `reflect_eq_sum_bitLen_reflect` in `Palindromes.lean`).

6. **Palindrome subscript in Eq. (13) and complement argument in the piecewise-linear interpolant (`Raptis-HailstoneV3-2024.tex`, lines 653 and 703)**:
   - *Source statement*: Eq. (13) writes $\mathfrak{\Delta}\mathcal{P}_{l_{\max}}(x_n) / 2^{l_{\max} - 1}$, and line 703 defines $\mathfrak{l}(x) = l_2(2^{l_{\max}} - x - 1)$ in the interpolant $\mathcal{R}_L(x) = \mathcal{R}_L(x - 1) - 2^{l_{\max}} + 3 \cdot 2^{\mathfrak{l}(x) - 1}$ (line 697) for Figure 3.
   - *Discrepancy*: By Eq. (8) and Proposition 2, $\mathcal{P}_{2L}$ has subscript $2L$ rather than $L$. In line 703, the horizontal axis of Figure 3 is $\mathcal{R}(x - 1)$ rather than $x$; evaluating $l_2(2^L - x - 1)$ instead of $l_2(2^L - 1 - \mathcal{R}_L(x - 1))$ fails at $(L, x) = (3, 2)$, where $l_2(8 - 2 - 1) = l_2(5) = 3 \ne 2 = L - t(2)$ and the interpolant gives $8 \ne 2 = \mathcal{R}_3(2)$ (`erratum_line703_counterexample`).
   - *Amended statement*: Using $\mathfrak{\Delta}\mathcal{P}_{2L}(x)$ (`chStepPalindromeRat_eq_chStepRat`) and $\tilde{\mathfrak{l}}_L(x) = l_2(2^L - 1 - \mathcal{R}_L(x - 1)) = L - t(x)$ (`mirrorComplementLen_eq_sub_tzs`), the interpolant $\mathcal{R}_L(x) = \mathcal{R}_L(x - 1) - 2^L + 3 \cdot 2^{\tilde{\mathfrak{l}}_L(x) - 1}$ (`reflect_eq_interpolant`) and Eq. (16) (`chStepInterpolant_eq_chStepRat`) hold for all $1 \le x < 2^L$ (`MirrorDynamics.lean`).

7. **Exponent sign in Eq. (17) (`Raptis-HailstoneV3-2024.tex`, line 732)**:
   - *Source statement*: $x_{n+1} = 2^{l_{\max} - l_2(\mathcal{R}(x_n))} (3 x_n) + 1$.
   - *Discrepancy*: By Eq. (7), $l_{\max} - l_2(\mathcal{R}_L(x)) = +t(x)$, so the formula produces $2^{+t(x)} (3x) + 1$ instead of $2^{-t(x)} (3x) + 1$ (e.g. at $(L, x) = (3, 2)$, $2^{3 - 2}(6) + 1 = 13 \ne 4 = T_{\mathrm{CH}}(2)$; verified in `erratum_eq17_counterexample`).
   - *Amended statement*: For all $1 \le x < 2^L$, $2^{l_2(\mathcal{R}_L(x)) - L} (3x) + 1 = (3 / 2^{t(x)}) x + 1$ (`chStepMirrorRat_eq_chStepRat` in `MirrorDynamics.lean`).

## Source & Attribution

- **Title**: *On the intimate association between even binary palindromic words and the Collatz-Hailstone iterations*
- **Author(s)**: T. Raptis
- **Copyright**: Copyright © 2024 T. Raptis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.00805 (`arXiv:2408.00805v1`); DOI: https://doi.org/10.13140/RG.2.2.11363.36643; arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, propositions, corollaries, and exact algebraic and combinatorial identities in Sections 2–4 of `arXiv:2408.00805v1`, proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Single-branch Collatz-Hailstone reformulation)**: trailing zeros sequence $t(x) = \nu_2(x)$, odd part $\sigma_{\mathrm{odd}}(x)$, binary bit-length $l_2(x)$, divisibility-indicator sum for $t(x)$, equivalence between the parity-switched formula (Eq. (2)), affine decomposition $A(x)x + B(x)$ with $B(x) = 1$, and single-branch map $T_{\mathrm{CH}}(x) = (3 / 2^{t(x)}) x + 1$ (Eq. (3)), exact correspondence with iterates of the classical Collatz map (`Nat.collatzClassicStep`), equivalence between reaching `1` under `Nat.collatzClassicStep` and reaching `4` under `chStep`, and uniqueness of the positive integer fixed point $x = 4$ (Eq. (4)).
- **Section 3 (Hierarchies of palindromes & reflection group)**: Mersenne intervals $s(L) = [0, 2^L - 1]$, fixed-length binary word encoding/decoding $S_L \simeq s(L)$, lexicographic pattern matrix $S_{i,j}(L)$ (Eq. (5)), fixed-length binary reflector $\mathcal{R}_L$ (connected to `Nat.digitRev`), involutory permutation property on $s(L)$, concatenation antihomomorphism, recursive scaling list generation $r(s(L))$, reflection duality $l_2(x) + t(\mathcal{R}_L(x)) = l_2(\mathcal{R}_L(x)) + t(x) = L$ for $1 \le x < 2^L$ (Eq. (7)), TZS sorting permutation over $s(L)$ (Proposition 1), sorted even-length $2k$-bit palindromes $\mathcal{P}_{2k}(w) = \mathcal{R}_k(w) + w \cdot 2^k$ (Eq. (8)), exact discrete differences $\mathfrak{\Delta}\mathcal{P}_{2k}(w) = 3 \cdot 2^{k - t(w) - 1}$ (Proposition 2, Eqs. (9)–(10)), and partial-sum formulas for $\mathcal{P}_{2k}(n)$ and $\mathcal{R}_k(n)$ (Corollary 1 and Eqs. (11)–(12)).
- **Section 4 (Mirror dynamics & block decimation)**: palindromic-difference and mirror-length reformulations of the single-branch Collatz-Hailstone iteration (Eqs. (13)–(17)), piecewise-linear interpolant for $\mathcal{R}_L(x)$, signed run-length encoding $\mathrm{rl}(w)$ with $\sum |c_i| = L$, Run-Length Dimension $\mathrm{rld}$ and its invariance under $\mathcal{R}_L$, block decomposition of powers of two, and empirical probability mass ratios $p_</p_>$ and $q_</q_>$ (Eqs. (18)–(20)).

Empirical plots (Figures 1–5) and heuristic physical analogies in Section 5 are not formalized as theorem statements, though the underlying sequences and mass ratios in Eqs. (18)–(20) are defined and verified. Minor typographical discrepancies in the source preprint are documented with counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2408_00805.lean`](Papers/arxiv_2408_00805/): root module exporting all declarations in `Papers.arxiv_2408_00805`.
- [`Papers/arxiv_2408_00805/Basic.lean`](Papers/arxiv_2408_00805/Basic.lean): Section 2 — `tzs`, `oddPart`, `bitLen`, `digitSum`, `tzs_eq_sum_dvd`, `chStep`, `chStepRat`, `chStepBranched`, `chStepAffine`, `iterate_collatzClassicStep_tzs_add_one_eq_chStep`, `chStep_eq_self_iff`, `fixedPoint_equation_iff`, and `collatzConjecture_iff_chStep`.
- [`Papers/arxiv_2408_00805/Reflection.lean`](Papers/arxiv_2408_00805/Reflection.lean): Sections 3.1–3.2 — `mersenne`, `mersenneRange`, `BitWord`, `bitWordEquiv`, `patternMatrixEntry`, `reflect`, `reflectEquiv`, `reflect_add_two_pow_mul`, `reflectList_eq_map_reflect`, `bitLen_add_tzs_reflect`, `bitLen_reflect_add_tzs`, `tzs_reflect_perm`, and `tzs_reflect_antitoneOn` (Proposition 1).
- [`Papers/arxiv_2408_00805/Palindromes.lean`](Papers/arxiv_2408_00805/Palindromes.lean): Section 3.2 — `evenPalindrome`, `reflect_evenPalindrome`, `evenPalindrome_strictMonoOn`, `diffReflect`, `diffEvenPalindrome`, `diffReflect_eq`, `diffEvenPalindrome_eq` (Proposition 2), `evenPalindrome_eq_sum_tzs`, `reflect_eq_sum_tzs` (Corollary 1), `evenPalindrome_eq_sum_bitLen_reflect`, and `reflect_eq_sum_bitLen_reflect` (Eqs. (11)–(12)).
- [`Papers/arxiv_2408_00805/MirrorDynamics.lean`](Papers/arxiv_2408_00805/MirrorDynamics.lean): Section 4 — `chStepPalindromeRat_eq_chStepRat` (Eq. (13)), `mirrorComplementLen_eq_sub_tzs`, `reflect_eq_interpolant`, `chStepInterpolant_eq_chStepRat` (Eq. (16)), `chStepMirrorRat_eq_chStepRat` (Eq. (17)), `signedRunLengths`, `sum_natAbs_signedRunLengths`, `rld`, `rld_reflect`, `rld_two_pow_le_three`, `rldMassRatio`, `mirrorLenMassRatio` (Eqs. (18)–(20)), and formalization notes verification witnesses.
