# General Convolution Sums Involving Fibonacci $m$-Step Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Robert Frontczak and Karol Gryszka, *General convolution sums involving Fibonacci $m$-step numbers* (`arXiv:2403.19701v1`).

## Formalization Notes

The notes below record three minor typographical/index errors in the compiled source of Robert Frontczak and Karol Gryszka, *General convolution sums involving Fibonacci $m$-step numbers* (`arXiv:2403.19701v1`, `main.tex`), together with verified counterexamples and repairs in the Lean 4 formalization.

### 1. Weight order in Theorem 2.8 (Equation (2.10))

- **Location**: `main.tex`, Section 2.1, Theorem 2.8, Equation (2.10) (lines 316--325).
- **Statement in source**:
  $$\sum_{k=0}^{n} F_{k}^{(m)} = \frac{1}{m-1}\left(F_{n+m}^{(m)} - \sum_{k=1}^{m-2} k F_{n+k}^{(m)} - 1\right).$$
- **Note**: Reversing the summation order in Corollary 2.7 (Equation (2.9)) produces descending weights $m - 1 - k$ multiplying $F_{n+k}^{(m)}$ (equivalently ascending weights $k$ multiplying $F_{n+m-1-k}^{(m)}$). The two expressions coincide for $m \in \{2, 3\}$ and at $n = 0$, but disagree for $m \ge 4$ and $n \ge 1$.
- **Counterexample**: At $m = 4$ (Tetranacci numbers $Q_k = F_k^{(4)}$ with $Q_0 = 0, Q_1 = 1, Q_2 = 1, Q_3 = 2, Q_4 = 4, Q_5 = 8$) and $n = 1$,
  $$(4 - 1)\sum_{k=0}^{1} Q_k = 3 \cdot (0 + 1) = 3 \neq 2 = 8 - (1 \cdot 1 + 2 \cdot 2) - 1 = Q_5 - \sum_{k=1}^{2} k Q_{1+k} - 1.$$
  Verified in [`partial_sum_paper_formula_counterexample`](Papers/arxiv_2403_19701/MixedConvolutions.lean).
- **Formalization**: Replace the weight $k$ on $F_{n+k}^{(m)}$ with $m - 1 - k$ (or replace $F_{n+k}^{(m)}$ with $F_{n+m-1-k}^{(m)}$):
  $$\sum_{k=0}^{n} F_{k}^{(m)} = \frac{1}{m-1}\left(F_{n+m}^{(m)} - \sum_{k=1}^{m-2} (m - 1 - k) F_{n+k}^{(m)} - 1\right) = \frac{1}{m-1}\left(F_{n+m}^{(m)} - \sum_{k=1}^{m-2} k F_{n+m-1-k}^{(m)} - 1\right).$$
  Formalized in [`fibStep_partial_sum`](Papers/arxiv_2403_19701/MixedConvolutions.lean), [`fibStep_partial_sum_rev`](Papers/arxiv_2403_19701/MixedConvolutions.lean), and [`fibStep_partial_sum_rat`](Papers/arxiv_2403_19701/MixedConvolutions.lean).

### 2. Left-hand index in Corollary 2.17

- **Location**: `main.tex`, Section 2.2, Corollary 2.17 (line 506).
- **Statement in source**:
  $$\sum_{j=0}^{n+2} T_{j} Q_{n-j} = \sum_{j=0}^{n} 2^j (T_{n+1-j} - Q_{n-j}).$$
- **Note**: Substituting $m = 4$ and $n \mapsto n + 2$ into Theorem 2.13 yields $\sum_{j=0}^{n+2} T_j Q_{n+2-j}$ on the left-hand side; the $+2$ was omitted in the second subscript $Q_{n-j}$ (which under natural-number truncation truncates the sum to $j \le n$).
- **Counterexample**: At $n = 0$, the printed left-hand side evaluates to $T_0 Q_0 + T_1 Q_0 + T_2 Q_0 = 0$, whereas the right-hand side evaluates to $2^0 (T_1 - Q_0) = 1$. Verified in [`cor4_thm4_literal_counterexample_zero`](Papers/arxiv_2403_19701/SwitchAndAlternating.lean).
- **Formalization**: Restore the $n + 2 - j$ subscript on $Q$:
  $$\sum_{j=0}^{n+2} T_{j} Q_{n+2-j} = \sum_{j=0}^{n} 2^j (T_{n+1-j} - Q_{n-j}).$$
  Formalized in [`cor4_thm4`](Papers/arxiv_2403_19701/SwitchAndAlternating.lean).

### 3. Summation index subscript in Theorem 3.14

- **Location**: `main.tex`, Section 3.3, Theorem 3.14 (lines 1001--1002).
- **Statement in source**:
  $$\sum_{K(4,n-2m-2)} F_{k_1}^{(m)} F_{k_2}^{(m+1)} F_{k_3}^{(m+2)} F_{k_3}^{(m+3)} = \sum_{j=0}^{n} \bigl(F_{j}^{(m+3)} - F_{j}^{(m+2)}\bigr)\bigl(F_{n-j}^{(m+1)} - F_{n-j}^{(m)}\bigr).$$
- **Note**: The fourth factor on the left-hand side is printed as $F_{k_3}^{(m+3)}$ instead of $F_{k_4}^{(m+3)}$.
- **Counterexample**: At $m = 1$ and $n = 8$ (so $n - 2m - 2 = 4$), the four tuples $(k_1, k_2, k_3, k_4) \in K(4, 4)$ with $k_1, k_2, k_3 \ge 1$ are $(1,1,1,1)$, $(1,1,2,0)$, $(1,2,1,0)$, and $(2,1,1,0)$, so the literal left-hand side evaluates to $1 + 1 + 1 + 1 = 4$ while the right-hand side evaluates to $1$. Verified in [`quad_conv_typo_counterexample`](Papers/arxiv_2403_19701/MultipleConvolutions.lean).
- **Formalization**: Replace the fourth factor's subscript $k_3$ with $k_4$:
  $$\sum_{K(4,n-2m-2)} F_{k_1}^{(m)} F_{k_2}^{(m+1)} F_{k_3}^{(m+2)} F_{k_4}^{(m+3)} = \sum_{j=0}^{n} \bigl(F_{j}^{(m+3)} - F_{j}^{(m+2)}\bigr)\bigl(F_{n-j}^{(m+1)} - F_{n-j}^{(m)}\bigr).$$
  Formalized in [`quad_conv_consecutive_diff`](Papers/arxiv_2403_19701/MultipleConvolutions.lean).

### 4. Explicit domain lower-bound guards

- **Corollary 2.7 (`fibStep_sub_one_eq_double_partial_sum`)**: Explicitly assumes `1 ≤ p` (with `p ≤ n`), since at `p = 0, n = 0` the literal identity would give $F_0^{(1)} - 1 = -1 \neq 0$.
- **Positive step counts and composition indices**: Theorems 2.19 (`alternating_thm`), 2.21 (`alternating_thm2`), and Section 4.2 Case 2 (`genSeries_div_step_succ`) include the implicit step-count bounds `2 ≤ m`, `1 ≤ m`, and `1 ≤ l, 1 ≤ p, 2 ≤ l * p` ensuring every $F^{(r)}$ has $r \ge 1$. Similarly, Theorems 3.5, 3.8, 3.9, 3.12, and 3.14 include non-negativity guards (`m ≤ n`, `5 ≤ n`, `2 * m + 2 ≤ n`) on composition indices $K(\ell, \cdot)$.

## Source & Attribution

- **Title**: *General convolution sums involving Fibonacci m-step numbers*
- **Author(s)**: Robert Frontczak, Karol Gryszka
- **Copyright**: Copyright © 2024 Robert Frontczak, Karol Gryszka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19701 (`arXiv:2403.19701v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, corollary, lemma, and generating-function identity in Sections 1--4.2 of `arXiv:2403.19701v1` (`main.tex`) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Cleared-denominator integer forms (in `ℤ`) are provided for every identity in the paper, together with explicit rational division forms (in `ℚ`) across Sections 2--4 (`fibStep_partial_sum_rat`, `fib_penta_conv_rat`, `penta_trib_conv_rat`, `cor1_alt_thm2_rat`, `cor2_alt_thm2_rat`, `conv_jacobsthal_trib_rat`, `conv_pell_fib_trib`, `conv_pell_fib_sq`, `conv_pell_fib_cube`, `conv_trib_tetra_penta`, `conv_fib_tetra_penta`, `conv_fib_trib_penta`, `conv_fib_trib_tetra_penta`, `conv_octa_fib_rat`, `conv_hexa_fib_rat`).
- Three minor index/weight typos in the compiled preprint are documented with verified counterexamples and repairs in `## Formalization Notes`.
- Section 4.3 (`Open problems`, proposing an exploratory search template for general block-sum identities and summarizing solved $(m, p)$ pairs for $2 \le m, p \le 9$ in Table 1) states open research questions rather than proved theorems and is outside the scope of proved claims.

## Module Map

- [GeneratingFunctions.lean](Papers/arxiv_2403_19701/GeneratingFunctions.lean): sequence abbreviations (`fibStep`, `fib`, `trib`, `tetra`, `penta`, `hexa`, `hepta`, `octa`, `jacobsthal`, `pell`), ordinary generating functions in `ℤ⟦X⟧`, polynomial-multiplier identities, and coefficient-extraction bridges over `Finset.Iic` and `Finset.Nat.antidiagonalTuple` ($K(\ell, b)$).
- [MixedConvolutions.lean](Papers/arxiv_2403_19701/MixedConvolutions.lean): Section 2.1 mixed convolutions of $F_n^{(m)}$ and $F_n^{(m+p)}$, Tribonacci and $m$-step Fibonacci partial sum formulas, and closed forms for $(F, T)$, $(T, Q)$, $(Q, P)$, $(F, Q)$, $(F, P)$, and $(P, T)$.
- [SwitchAndAlternating.lean](Papers/arxiv_2403_19701/SwitchAndAlternating.lean): Sections 2.2--2.3 switch-effect convolutions (`main_thm3` and corollaries), powers-of-two switch and general convolutions (`main_thm4`, `power2_conv`, and corollaries), even- and odd-step alternating convolutions (`alternating_thm`, `alternating_thm2`, and corollaries), and Jacobsthal--Fibonacci convolutions (`jacobsthal_thm`, `conv_jacobsthal_trib`).
- [MultipleConvolutions.lean](Papers/arxiv_2403_19701/MultipleConvolutions.lean): Section 3 Pell--Fibonacci triple and power convolutions, general triple $m$-step Fibonacci convolutions (`triple_fibStep_genSeries`, `conv_fibStep_succ_mul`, and all $(F, T, Q, P)$ triples), and four-fold $m$-step Fibonacci convolutions (`quad_fibStep_consec_genSeries`, `conv_fib_trib_tetra_penta`, `quad_conv_consecutive_diff`).
- [HigherAndSpecialConvolutions.lean](Papers/arxiv_2403_19701/HigherAndSpecialConvolutions.lean): Section 4.1 arbitrary-order ($2\ell$ and $2\ell+1$) convolutions (`higher_order_conv_even`, `higher_order_conv_odd`, `conv_fib_trib_tetra_alt`) and Section 4.2 divisibility regimes ($p \mid m$, $p \mid m + 1$, $p = 2m + 2$), block-sum identities, and Hexanacci/Octanacci convolutions.
- `## Formalization Notes`: detailed documentation of the three source discrepancies, counterexamples, and repairs.
- [PaperLib/NumberTheory/FibonacciPolynomial/Multistep.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/FibonacciPolynomial/Multistep.lean): reusable definitions and generating-function identities for $m$-step Fibonacci, Tribonacci, Tetranacci, Pentanacci, Jacobsthal, and Pell sequences.
