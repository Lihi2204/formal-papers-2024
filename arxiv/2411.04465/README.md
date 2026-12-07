# On the Frobenius Problem for Some Generalized Fibonacci Subsequences -- I

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Santak Panda, Kartikeya Rai, and Amitabha Tripathi, *On the Frobenius Problem for Some Generalized Fibonacci Subsequences -- I* (`arXiv:2411.04465v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies between the compiled source `main.tex` (`arXiv:2411.04465v1`) and the Lean 4 formalization.

### 1. Index Bound in Lemma 4.3(iv) (`main.tex`, line 382)

- **Source location**: `main.tex` (`arXiv:2411.04465v1`), Section 4, Lemma 4.3(iv), line 382 (and its proof at line 417).
- **Note**: The source states that for every positive integer $m > 2$,
  $$s(L_m - 1) = V_{n+m+1} + V_{n+m-1} - V_{n+1}.$$
  This identity fails at $m = 3$, and holds for all $m > 3$. In the odd-$m$ proof ($m = 2k - 1$, line 417), the argument extracts the greedy digit $\lambda_{k-2} = \lfloor (F_{2k-2} - 1) / F_{2k-4} \rfloor = 2$, which requires $k \ge 3$ (i.e., $m \ge 5$). At $m = 3$ ($k = 2$), there is no index $k - 2 \ge 1$ and $F_{2k-2} - 1 = F_2 - 1 = 0$. Corollary 4.8(ii) is unaffected because it explicitly restricts to $n \ge 4$.
- **Compiling counterexample**: For the Fibonacci sequence $V_n = F_n$ ($a = b = 1$) at $n = 1$ and $m = 3 > 2$, we have $L_3 - 1 = 4 - 1 = 3 = F_4$, so $s(L_3 - 1) = s(3) = F_5 = 5$, whereas
  $$V_{1+3+1} + V_{1+3-1} - V_{1+1} = F_5 + F_3 - F_2 = 5 + 2 - 1 = 6 \ne 5.$$
  This is proved in [`Papers.arxiv_2411_04465.greedyWeight_lucasSeq_three_sub_one_counterexample`](Papers/arxiv_2411_04465/GreedyEvenFib.lean).
- **Formalized statement**: Under the sharp bound $m > 3$,
  $$s(L_m - 1) = V_{n+m+1} + V_{n+m-1} - V_{n+1}$$
  holds for all positive integers $a, b, n \ge 1$, proved in [`Papers.arxiv_2411_04465.greedyWeight_lucasSeq_sub_one`](Papers/arxiv_2411_04465/GreedyEvenFib.lean).

### 2. Routine Formalization Notes

- **Standing non-unit assumption for $\mathbf{e}(S) = 2$ (Theorem 3.2, line 282)**: When $V_n = 1$ or $V_{n+d} = 1$ (for instance $a = b = 1, n = 1$, or $a = 2, b = 1, n = 1, d = 1$ where $V_n = 2 > 1$ but $V_{n+d} = 1$), $S = \mathbb{N}$ has minimal generating set $\{1\}$ and embedding dimension $\mathbf{e}(S) = 1$, while parts (ii)--(iv) continue to hold with $\mathbf{F}(\mathbb{N}) = -1$, $\mathbf{g}(\mathbb{N}) = 0$, and $\mathrm{PF}(\mathbb{N}) = \{-1\}$. Theorems `embeddingDimension_genFibSubseqSubmonoid_of_odd` and `odd_case_summary` in [`OddCase.lean`](Papers/arxiv_2411_04465/OddCase.lean) make both non-unit hypotheses $1 < V_n$ and $1 < V_{n+d}$ explicit.
- **Index domain and $\rho_1$ convention in Theorem 4.11**: Matching Corollaries 4.8(i) and 4.10(i), `numericalGenus_fibSubseq_two_nat` and `numericalGenus_fibSubseq_two` in [`EvenCase.lean`](Papers/arxiv_2411_04465/EvenCase.lean) make the domain $n \ge 3$ explicit (avoiding the undefined negative index $\sigma_{-1}$ when $n = 1$, where $\kappa = 1$). At $n = 3$ ($\kappa = 2$), the odd-case formula uses $\rho_1 = \sigma_1 - 2\sigma_0 - F_3 F_{n+2} = F_{n+2}$, matching $\rho_{1,1} = \sum_{x=F_2}^{F_3 - 1} s(x) = s(1)$ from the proof, so `fibGenusRho` evaluates $\rho_k = \sigma_k - 2\sigma_{k-1} - F_{2k+1} F_{n+2k}$ for all $k \ge 1$.
- **Lucas Cassini-type sign in prose (Section 2, line 164)**: The introductory identity $L_{n+1} L_{n-1} - L_n^2 = 5(-1)^n$ has sign $(-1)^{n-1}$ (for $n = 1$: $L_2 L_0 - L_1^2 = 3 \cdot 2 - 1 = +5$), formalized as `lucasSeq_cassini` in [`Identities.lean`](Papers/arxiv_2411_04465/Identities.lean).

## Source & Attribution

- **Title**: *On the Frobenius Problem for Some Generalized Fibonacci Subsequences -- I*
- **Author(s)**: Santak Panda, Kartikeya Rai, Amitabha Tripathi
- **Copyright**: Copyright © 2024 Santak Panda, Kartikeya Rai, Amitabha Tripathi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.04465 (`arXiv:2411.04465v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Let $\{V_n\}_{n \ge 1}$ be a generalized Fibonacci sequence of positive integers satisfying $V_1 = a$, $V_2 = b$, and $V_n = V_{n-1} + V_{n-2}$ for $n \ge 3$, with special cases the Fibonacci sequence $\{F_n\}$ ($a = b = 1$) and the Lucas sequence $\{L_n\}$ ($a = 1, b = 3$). For positive integers $n, d \ge 1$, this formalization studies the additive submonoid
$$S = \langle V_n, V_{n+d}, V_{n+2d}, \ldots \rangle \le \mathbb{N}$$
and proves all results of `arXiv:2411.04465v1` under standard Lean axioms:

1. **Numerical Semigroup Existence (Section 2)**: $S$ is a numerical semigroup (co-finite in $\mathbb{N}$) if and only if $\gcd(a, b) = 1$ and $\gcd(V_n, F_d) = 1$.
2. **Odd Step Size $d$ (Section 3)**: When $d$ is odd and $S$ is a numerical semigroup, $S$ reduces to the two-generator semigroup $\langle V_n, V_{n+d} \rangle$, yielding $\mathbf{F}(S) = (V_n - 1)(V_{n+d} - 1) - 1$, $\mathbf{g}(S) = \frac{1}{2}(V_n - 1)(V_{n+d} - 1)$, $\mathrm{PF}(S) = \{\mathbf{F}(S)\}$, and $\mathbf{e}(S) = 2$ (for $V_n, V_{n+d} > 1$).
3. **Even-Fibonacci Greedy Algorithm and Step Size $d = 2$ (Section 4)**: Representing each $x \ge 1$ greedily with respect to $F_2, F_4, F_6, \ldots$ as $x = \sum_{i=1}^k \lambda_i F_{2i}$ ($\lambda_i \in \{0, 1, 2\}$, $\lambda_k \ge 1$) and setting $s(x) = \sum_{i=1}^k \lambda_i V_{n+2i}$ ($s(0) = 0$), the greedy choice minimizes $\sum \alpha_i V_{n+2i}$ over all nonnegative representations of $x$, $s$ is strictly increasing, and for $\gcd(a, b) = 1$:
   - $\mathrm{Ap}(S, V_n) = \{s(x) : 1 \le x \le V_n - 1\} \cup \{0\}$;
   - $\mathbf{F}(S) = s(V_n - 1) - V_n$ and $\mathbf{g}(S) = \frac{1}{V_n} \sum_{x=1}^{V_n - 1} s(x) - \frac{V_n - 1}{2}$;
   - $\mathbf{F}(\langle F_n, F_{n+2}, \ldots \rangle) = F_{2n} - F_{n+2}$ ($n \ge 3$) and $\mathbf{F}(\langle L_n, L_{n+2}, \ldots \rangle) = L_{2n+1} + L_{2n-1} - L_{n+2}$ ($n \ge 4$);
   - the minimal generating set of $S$ is $\{V_n, V_{n+2}, \ldots, V_{n+2(\kappa - 1)}\}$ where $F_{2(\kappa - 1)} \le V_n - 1 < F_{2\kappa}$, specializing to $\mathbf{e}(S) = \lfloor (n+1)/2 \rfloor$ for Fibonacci subsequences ($n \ge 3$) and $\mathbf{e}(S) = \lfloor (n+3)/2 \rfloor$ for Lucas subsequences ($n \ge 4$);
   - for Fibonacci subsequences ($n \ge 3$), $\mathbf{g}(S)$ is expressed explicitly in terms of the second-order recurrences $\{\sigma_k\}$ and $\{\rho_k\}$.

One index-bound discrepancy at $m = 3$ in Lemma 4.3(iv) is documented with a compiling counterexample and its adjusted formulation ($m > 3$) in `## Formalization Notes`.

## Module Structure

All declarations live in `namespace Papers.arxiv_2411_04465` across the four leaf modules in [`Papers/arxiv_2411_04465/`](Papers/arxiv_2411_04465/):

- [`Identities.lean`](Papers/arxiv_2411_04465/Identities.lean): Generalized Fibonacci and Lucas definitions (`genFib`, `lucasSeq`), Binet and Cassini--Simson identities, Proposition 2.1(i)--(iv), coprimality lemmas (Corollaries 2.2 and 2.3), and numerical semigroup existence (Theorem 2.4).
- [`OddCase.lean`](Papers/arxiv_2411_04465/OddCase.lean): Two-generator numerical semigroup formulas (Eq. (1)), reduction of odd-step subsequences to two generators (Theorem 3.1), and embedding dimension, Frobenius number, genus, and pseudo-Frobenius set for odd $d$ (Theorem 3.2).
- [`GreedyEvenFib.lean`](Papers/arxiv_2411_04465/GreedyEvenFib.lean): Even-indexed Fibonacci interval index (`evenFibIdx`), greedy digits (`greedyDigit`) and weighted sum `s(x)` (`greedyWeight`), greedy representation properties (Proposition 4.1), special evaluations (Lemma 4.3 and the $m = 3$ counterexample), optimality of the greedy algorithm (Theorem 4.4), and strict monotonicity (Lemma 4.5).
- [`EvenCase.lean`](Papers/arxiv_2411_04465/EvenCase.lean): Apéry set determination for $d = 2$ (Theorem 4.6), general Frobenius and genus formulas (Theorem 4.7), Fibonacci and Lucas Frobenius formulas (Corollary 4.8), minimal generating set and embedding dimension (Theorem 4.9 and Corollary 4.10), and the Fibonacci subsequence genus recurrence formula (Theorem 4.11).

## Section-to-Declaration Map

| Source Result (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2411_04465`) |
|:--- |:--- |
| Proposition 1.1 | Parts (i)--(ii) imported from `PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius` (`numericalFrobenius_eq_sSup_aperySet_sub`, `two_mul_mul_numericalGenus_add`); cited background preliminary (part (iii) unused) |
| Eq. (1) | `aperySet_closure_pair_eq`, `numericalFrobenius_closure_pair`, `two_mul_numericalGenus_closure_pair`, `numericalGenus_closure_pair_rat`, `embeddingDimension_closure_pair`, `pseudoFrobeniusSet_closure_pair` |
| Eqs. (2) & (3) | `genFib`, `lucasSeq`, `fib_binet`, `lucasSeq_binet`, `lucasSeq_eq_fib_add_fib`, `fib_two_mul_eq_fib_mul_lucasSeq`, `fib_cassini`, `lucasSeq_cassini` |
| Proposition 2.1 | `genFib_add`, `fib_dvd_fib_mul`, `fib_mul_genFib_add_mul`, `genFib_add_mul_eq_div`, `genFib_add_mul_modEq`, `sum_genFib_add_two_mul` |
| Corollary 2.2 | `coprime_genFib_self_add_of_isNumericalSemigroup` |
| Corollary 2.3 | `gcd_genFib_self_add_eq_gcd_fib` |
| Theorem 2.4 | `isNumericalSemigroup_genFibSubseqSubmonoid_iff` |
| Theorem 3.1 | `genFibSubseqSubmonoid_eq_closure_pair_of_odd` |
| Theorem 3.2 | `embeddingDimension_genFibSubseqSubmonoid_of_odd`, `numericalFrobenius_genFibSubseqSubmonoid_of_odd`, `two_mul_numericalGenus_genFibSubseqSubmonoid_of_odd`, `numericalGenus_genFibSubseqSubmonoid_of_odd_rat`, `pseudoFrobeniusSet_genFibSubseqSubmonoid_of_odd`, `odd_case_summary` |
| Proposition 4.1 & Notation 4.2 | `greedyDigit`, `greedyWeight`, `greedyWeight_bounds`, `greedyWeight_modEq`, `exists_greedy_representation` |
| Lemma 4.3 | `greedyWeight_one`, `greedyWeight_two`, `greedyWeight_fib_odd`, `greedyWeight_fib_even`, `greedyWeight_lucasSeq_odd`, `greedyWeight_lucasSeq_even`, `greedyWeight_fib_sub_one`, `greedyWeight_lucasSeq_sub_one` |
| Theorem 4.4 | `greedyWeight_sum_mul_fib_le` |
| Lemma 4.5 | `greedyWeight_strictMono` |
| Theorem 4.6 | `aperySet_genFibSubseqSubmonoid_two`, `aperySet_genFibSubseqSubmonoid_two_union_zero` |
| Theorem 4.7 | `numericalFrobenius_genFibSubseqSubmonoid_two`, `two_mul_mul_numericalGenus_genFibSubseqSubmonoid_two`, `numericalGenus_genFibSubseqSubmonoid_two_rat` |
| Corollary 4.8 | `numericalFrobenius_fibSubseq_two`, `numericalFrobenius_lucasSubseq_two` |
| Theorem 4.9 | `minimalGenerators_genFibSubseqSubmonoid_two`, `embeddingDimension_genFibSubseqSubmonoid_two` |
| Corollary 4.10 | `embeddingDimension_fibSubseq_two`, `embeddingDimension_lucasSubseq_two` |
| Theorem 4.11 | `fibGenusSigma`, `fibGenusRho`, `numericalGenus_fibSubseq_two_nat`, `numericalGenus_fibSubseq_two` |
