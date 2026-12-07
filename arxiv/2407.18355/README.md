# Connecting the Stirling Numbers and $k$-Bonacci Sums

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Muhammad Adam Dombrowski, *Connecting the Stirling numbers and $k$-bonacci sums* (`arXiv:2407.18355v1`).

## Formalization Notes

The main theorem of Muhammad Adam Dombrowski, *Connecting the Stirling numbers and $k$-bonacci sums* (`arXiv:2407.18355v1`, Theorem 1 / Eq. (6)) holds verbatim for all $k \ge 1$ and $m \ge 1$ (`Papers.arxiv_2407_18355.kBonacciSum_mul_eq_stirling`). Below we record the compiled-source statement discrepancies encountered during formalization, each paired with a Lean counterexample under the paper's standing assumptions ($k \ge 1, m \ge 1$) and the corresponding amended statement.

1. **Upper summation limit in the displayed $k$-bonacci recurrence (`arXiv:2407.18355v1`, Section 1, displayed $k$-bonacci recurrence, `main.tex` line 102)**
   - *Source statement*: For $n \ge 1$, the displayed piecewise formula writes $f_n^{(k)} = \sum_{i=1}^{n} f_{n-i}^{(k)}$, whereas the preceding sentence (`main.tex` line 95) and the cited convention of Parks and Wills (`arXiv:2208.01224`) define the $k$-generalized Fibonacci sequence by summing the previous $k$ terms, $\sum_{i=1}^{k} f_{n-i}^{(k)}$.
   - *Counterexample and repair*: Summing up to $n$ instead of $k$ (`Papers.arxiv_2407_18355.kBonacciLiteralBound`) produces $2^{n - 1}$ for every $n \ge 1$ independently of $k$ (`kBonacciLiteralBound_eq_two_pow`). At $k = 2, m = 2$, this gives $4 \neq 3 = F_4$ at $n = 3$ and a $4$-term sum of $8 \neq 7$ (`exists_kBonacciLiteralBound_discrepancy`). The intended $k$-step recurrence is formalized in `Papers.arxiv_2407_18355.kBonacci` (`kBonacci_of_one_le`).

2. **Linear coefficient of $8^k$ in the $4k$-sum example (`arXiv:2407.18355v1`, Section 2.1, Eq. (5), `main.tex` lines 139 and 178)**
   - *Source statement*: Eq. (5) (and its restatement on line 178) writes the $8^k$ term of the $4k$ partial-sum formula as $(k + \frac{1}{4}) 8^k$.
   - *Counterexample and repair*: Specializing Theorem 1 (Eq. (6)) to $m = 4, i = 2$ gives $(-\frac{3}{4} k + \frac{1}{4}) 8^k$. At $k = 2$, the first $4k = 8$ non-zero $2$-bonacci (Fibonacci) numbers $1, 1, 2, 3, 5, 8, 13, 21$ sum to $54$, whereas the printed formula evaluates to $278$ (`Papers.arxiv_2407_18355.kBonacciSum_four_mul_ne_verbatim`). The repaired closed form is proved for all $k \ge 1$ in `Papers.arxiv_2407_18355.kBonacciSum_four_mul`.

3. **Common denominator vs. lowest common denominator on interior pyramid rows (`arXiv:2407.18355v1`, Section 2.1, Figure 1, `main.tex` lines 183–217)**
   - *Source statement*: Section 2.1 states that $(r - 1)!\, 2^r$ is the lowest common denominator of row $r$ ($r \ge 1$) of an $mk$-sum pyramid, rewriting row $r_3$ ($1, -\frac{3}{4}, \frac{1}{8}$) of the $6k$-sum pyramid over $16$ as $\frac{16}{16}, -\frac{12}{16}, \frac{2}{16}$.
   - *Counterexample and repair*: On row $r = 3$ of the $6k$-sum pyramid, the reduced denominators are $1, 4, 8$, whose lowest common denominator is $\mathrm{lcm}(1, 4, 8) = 8 \neq 16 = (3 - 1)!\, 2^3$ (`Papers.arxiv_2407_18355.pyramidEntry_six_row_three_lcm_ne`), because the factor $m - r + 1 = 4$ in column $1$ cancels $2^2$. In general, $(r - 1)!\, 2^r$ is always a common multiple of the reduced denominators in row $r$ (`pyramidEntry_den_dvd`), and for the bottom row $r = m$ (where $m - r + 1 = 1$) it is the exact lowest common denominator for every $m \ge 1$ (`pyramidEntry_bottom_row_lcm_den`).

4. **Floor-bound remark and binomial lower index in the specialized Parks–Wills sum (`arXiv:2407.18355v1`, Section 3, Eq. (9), `main.tex` lines 278–282)**
   - *Source statement*: Line 278 states that the upper summation limit $\lfloor (m k - 1) / (k + 1) \rfloor$ in Eq. (8) reduces to $m - 1$, and Eq. (9) prints a typographical lower index $i$ in $\binom{(m k - 1) - j k}{i}$ inside a sum indexed by $j$.
   - *Counterexample and repair*: For $m, k \ge 1$, the equality $\lfloor (m k - 1) / (k + 1) \rfloor = m - 1$ holds if and only if $m \le k$ (`Papers.arxiv_2407_18355.parksWills_mk_sub_one_div_eq_iff`); when $m > k$ (for example $m = 3, k = 2$, where $\lfloor 5 / 3 \rfloor = 1 \neq 2$), the quotient is strictly smaller than $m - 1$ (`parksWills_mk_sub_one_div_ne`). Nevertheless, $\lfloor (m k - 1) / (k + 1) \rfloor \le m - 1$ holds for all $m, k \ge 1$ (`parksWills_mk_sub_one_div_le`), and every summand with $\lfloor (m k - 1) / (k + 1) \rfloor < j \le m - 1$ satisfies $(m k - 1) - j k < j$ and hence $\binom{(m k - 1) - j k}{j} = 0$. Consequently, Eq. (9) with lower binomial index $j$ holds unconditionally for all $m, k \ge 1$ (`kBonacciSum_mul_eq_parksWills_bounds2`).

5. **Shifted $(m - i + 1)^{j - 1}$ factor and signed Stirling row index in Lemma 2 (`arXiv:2407.18355v1`, Section 3, Lemma 2 / Eq. (16), Eq. (17), and Eq. (19), `main.tex` lines 324–370)**
   - *Source statement*: Lemma 2 (Eq. (16), whose header prints $n \ge 1$ for $m \ge 1$) and Eq. (19) write $(m - i)^j$ on the right-hand side instead of $(m - i + 1)^{j - 1}$ (used in Eq. (6) and Eq. (11)). Within the proof, Eq. (17) expands $(k - 1)_n$ as $\sum_{j=1}^{n} s(n, j) k^{j - 1}$ (ending at $s(n, n) k^n$) instead of $\sum_{j=1}^{n + 1} s(n + 1, j) k^{j - 1}$, and the left-hand side of Eq. (19) writes denominator $j!$ and $s(i, j)$ in place of $i!$ and $s(i + 1, j)$.
   - *Counterexample and repair*: At $m = 2, k = 2$ (where $m - i \ge 0$ for all $1 \le i \le 2$), the left-hand side of Lemma 2 equals $\binom{3}{0} - \binom{1}{1} = 0$, whereas the printed right-hand side with $(m - i)^j$ equals $1$ (`Papers.arxiv_2407_18355.near_falling_factorial_sum_ne_verbatim_rhs`). Likewise, at $n = 2, k = 2$, $(k - 1)_2 = 1 \cdot 0 = 0$, whereas $\sum_{j=1}^{2} s(2, j) k^{j - 1} = -1 + 2 = 1$ (`descPochhammer_eval_sub_one_ne_verbatim`). Replacing $(m - i)^j$ by $(m - i + 1)^{j - 1}$ and $s(n, j)$ by $s(n + 1, j)$ ($1 \le j \le n + 1$) yields the exact identities proved in `near_falling_factorial_sum_eq_stirling`, `descPochhammer_eval_sub_one_eq_sum_signedStirlingFirst`, and `signed_stirling_near_falling_sum_eq`.

## Source & Attribution

- **Title**: *Connecting the Stirling numbers and $k$-bonacci sums*
- **Author(s)**: Muhammad Adam Dombrowski
- **Copyright**: Copyright © 2024 Muhammad Adam Dombrowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.18355 (`arXiv:2407.18355v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, recurrences, coefficient-pyramid properties, intermediate algebraic identities, closed-form specializations, and the main theorem of `arXiv:2407.18355v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported axiomatic pillars and zero open-conjecture hypotheses. In particular, the cited alternating binomial summation formula of Parks and Wills (`arXiv:2208.01224`) for partial sums of $k$-bonacci numbers is proved from first principles in `Preliminaries.lean`, and every paper-specific declaration is placed inside `namespace Papers.arxiv_2407_18355`.

Note that the stage-fixed preprint is `arXiv:2407.18355v1` (submitted 2024-07-25). Its headline double-sum Stirling formula (Theorem 1 / Eq. (6)) holds verbatim for all $k \ge 1$ and $m \ge 1$, while minor typographical and indexing discrepancies in intermediate displayed equations are documented with explicit counterexamples and amended theorems in `## Formalization Notes`. Note also that `\includegraphics{6ksystem.png}` in Section 2.1 is absent from the distributed arXiv source archive, whereas all six rows of the $6k$-sum constant system are given explicitly in the immediately following compiled LaTeX tables (`main.tex`, lines 158–165 and Figure 1) and formalized in `pyramidEntry_six_rows` and `kBonacciSum_six_mul`.

## Section-to-Module Mapping

| Source section (`arXiv:2407.18355v1`) | Lean module | Key declarations (`Papers.arxiv_2407_18355`) |
|:--- |:--- |:--- |
| Section 1: Introduction ($k$-bonacci recurrence, Eq. (1)) & Section 3 (Eq. (7)) | [`Preliminaries.lean`](Papers/arxiv_2407_18355/Preliminaries.lean) | `kBonacci`, `kBonacci_pos_iff`, `kBonacci_two_eq_fib`, `kBonacci_eq_two_pow`, `kBonacci_step_recurrence`, `stirlingFirst_pos_recurrence`, `kBonacciSum`, `kBonacciSum_succ_eq_parksWills` |
| Section 2.1: $mk$-sum pyramid (Figure 1) & Section 3: Near-falling factorial Stirling bridge (Eqs. (11)–(15), Lemma 2 / Eq. (16), Eqs. (17)–(19)) | [`StirlingBridge.lean`](Papers/arxiv_2407_18355/StirlingBridge.lean) | `descFactorial_div_factorial_eq_choose`, `descPochhammer_eval_sub_one_eq_sum_signedStirlingFirst`, `termwise_near_falling_factorial_eq_stirling`, `termwise_choose_eq_stirling_div_factorial`, `near_falling_factorial_sum_eq_stirling`, `signed_stirling_near_falling_sum_eq`, `parksWills_coeff_sum_eq_stirling_sum`, `pyramidEntry`, `pyramidEntry_right_diag`, `pyramidEntry_den_dvd`, `pyramidEntry_bottom_row_lcm_den`, `abs_pyramidEntry_bottom_row_mul_lcm`, `pyramidEntry_six_rows` |
| Section 2.1: Closed forms (Eqs. (3)–(5)), Section 2.2: Theorem 1 (Eq. (6)) & Section 3 (Eqs. (8)–(10)) | [`MainTheorem.lean`](Papers/arxiv_2407_18355/MainTheorem.lean) | `parksWills_mk_sub_one_div_le`, `parksWills_mk_sub_one_div_eq_iff`, `kBonacciSum_mul_eq_parksWills_bounds1`, `kBonacciSum_mul_eq_parksWills_bounds2`, `sum_two_pow_mul_sub_reindex`, `kBonacciSum_mul_eq_stirling`, `kBonacciSum_mul_eq_pyramidEntry_sum`, `kBonacciSum_one_mul` .. `kBonacciSum_six_mul`, `tribonacci_four_mul_benchmark` |
| Umbrella re-export | [`../arxiv_2407_18355.lean`](Papers/arxiv_2407_18355/) | Re-exports `Preliminaries`, `StirlingBridge`, and `MainTheorem` |
