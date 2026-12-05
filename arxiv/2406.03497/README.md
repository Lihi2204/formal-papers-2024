# Divisor Functions: Train-like Structure and Density Properties (`arXiv:2406.03497`)

Lean 4 formalization of Evelina Dubovski, *Divisor Functions: Train-like Structure and Density Properties* (`arXiv:2406.03497`, `main.tex`).

## Formalization Notes

Compiled source checked: `main.tex` (`arXiv:2406.03497`, lines 1–769, strictly before `\end{document}` at line 769). All counterexamples and amended statements below are formalized and machine-checked in [`Errata.lean`](Papers/arxiv_2406_03497/Errata.lean).

1. **Non-integer prime-power exponents in Lemma 4 (`\label{lm4}`, `main.tex` line 369)**
   - **Note**: Lemma 4 states that for any $s > 0$, primes $q_1 < \dots < q_m$, and $\varepsilon > 0$, there exist $n_1, \dots, n_m$ such that $Q_m - \varepsilon < f_s(q_1^{s k_1} \cdots q_m^{s k_m}) < Q_m$ whenever $k_i > n_i$. Because $s > 0$ is an arbitrary real parameter and $f_s$ is defined on positive integers, $q_i^{s k_i}$ need not be an integer (for instance, at $s = 1 / 2$, $q_1 = 2$, $k_1 = 1$, we have $2^{(1/2) \cdot 1} = \sqrt{2} \notin \mathbb{N}$).
   - **Lean counterexample**: `Papers.arxiv_2406_03497.erratum_lm4_noninteger_exponent` (`Errata.lean`).
   - **Formalized statement**: Replacing $q_i^{s k_i}$ by integer prime powers $q_i^{k_i}$ (matching Eq. `\ref{3}` on line 252) makes the statement true for all $s > 0$: formalized in `Papers.arxiv_2406_03497.exists_exp_prod_prime_pow_btwn` (`GlobalDensity.lean`) and `Papers.arxiv_2406_03497.repaired_lm4` (`Errata.lean`).

2. **Missing positivity hypothesis $0 < s$ in Theorem 4 (`\label{thm3A}`, `main.tex` line 420)**
   - **Note**: Theorem 4 states: *"In order for the functions $f_s$ to lose the density property and have ruptures, it is necessary and sufficient that $s > 1$."* Under the paper's standing domain $s \ge 0$ (line 103), this fails at $s = 0$: since $f_0(n) = \sigma_0(n) = d(n) \in \mathbb{N}$, we have $|f_0(n) - 3/2| \ge 1/2$ for every $n \in \mathbb{N}$, so $R(f_0)$ is not dense in $[1, \infty)$ even though $0 \le 1$.
   - **Lean counterexamples**: `Papers.arxiv_2406_03497.erratum_thm3A_dist_ge_half` and `Papers.arxiv_2406_03497.erratum_thm3A_at_zero` (`Errata.lean`).
   - **Formalized statement**: Adding the positivity hypothesis $0 < s$ (matching Conclusions line 723, *"for $0 < s \le 1$, the range of functions $f_s$ is dense ... whereas it loses its density properties and experiences ruptures at $s > 1$"*) yields the sharp equivalence formalized in `Papers.arxiv_2406_03497.not_dense_posDivisorRange_iff`, `Papers.arxiv_2406_03497.closure_posDivisorRange_eq_Ici_iff` (`GlobalDensity.lean`), and `Papers.arxiv_2406_03497.repaired_thm3A` (`Errata.lean`).

3. **Non-range criterion in Corollary `\label{cor3}` (`main.tex` lines 602–612)**
   - **Note**: Corollary `\label{cor3}` claims that if $n$ is a composite number coprime to $N = \prod_{i=1}^m p_i^{k_i}$, then $(1 + 1 / n^s) f_s(N)$ does not belong to $R(f_s)$. This fails even at $s = 1$: taking $N = 3$ and $n = 8$ gives $\gcd(8, 3) = 1$, yet $(1 + 1 / 8) f_1(3) = \frac{9}{8} \cdot \frac{4}{3} = \frac{3}{2} = f_1(2) \in R(f_1)$. Moreover, strengthening coprimality to $\gcd(n, N \sigma_s(N)) = 1$ still fails: at $s = 1$, $N = 3$, and $n = 35$, we have $\gcd(35, 3 \cdot \sigma_1(3)) = \gcd(35, 12) = 1$, yet $(1 + 1 / 35) f_1(3) = \frac{36}{35} \cdot \frac{4}{3} = \frac{48}{35} = f_1(35) \in R(f_1)$.
   - **Lean counterexamples**: `Papers.arxiv_2406_03497.erratum_cor3_counterexample_eight` and `Papers.arxiv_2406_03497.erratum_cor3_counterexample_coprime_sigma` (`Errata.lean`).
   - **Amended construction**: For every integer $s > 0$, positive integer $N > 0$, and prime $P > N$, the rational number `nonRangeWitnessRat s N P` $= f_s(N) - \frac{1}{P^s N^{s+1}}$ lies strictly below $f_s(N)$ and outside $R(f_s)$, as proved in `Papers.arxiv_2406_03497.sub_inv_prime_pow_mul_not_mem` (`RationalComplement.lean`) and `Papers.arxiv_2406_03497.repaired_cor3` (`Errata.lean`), and suffices to prove Theorem 6.

4. **Unsound proof claims in Theorem 6 (`main.tex` lines 624–636)**
   - **Note**: Theorem 6 is stated for $s \ge 0$, whereas its proof contains two invalid steps:
     - Line 627 asserts that if $s$ is fractional then *"the statement is trivial since $R(f_s)$ is irrational and, consequently, $\mathbb{Q} \setminus R(f_s) = \mathbb{Q}$."* However, $1 = f_s(1) \in R(f_s) \cap \mathbb{Q}$ for every $s \in \mathbb{R}$, and even at $n = 2$ the non-integer exponent $s = \log 3 / \log 2 \in (0, 2) \setminus \mathbb{Z}$ gives $f_s(2) = 4 / 3 \in R(f_s) \cap \mathbb{Q}$.
     - Line 635 asserts that for $s \in \mathbb{N}$ and an arbitrary interval $(a, b) \subseteq [1, \infty)$ one can pick $x_0 \in R(f_s) \cap (a, b)$. However, for $s = 2$ (where Theorem 4 proves $R(f_2)$ is not dense in $[1, \infty)$), the nonempty open interval $(11 / 10, 10 / 9) \subseteq [1, \infty)$ is completely disjoint from $R(f_2)$.
   - **Lean counterexamples**: `Papers.arxiv_2406_03497.erratum_thm6_rational_in_range_at_one`, `Papers.arxiv_2406_03497.erratum_thm6_rational_in_range_noninteger_exp`, and `Papers.arxiv_2406_03497.erratum_thm6_empty_subinterval_at_two` (`Errata.lean`).
   - **Amended statement and proof**: Restricting to natural exponents $s \in \mathbb{N}$ (matching lines 576 and 729 of `main.tex`) and splitting by cases on whether $R(f_s) \cap (a, b)$ is nonempty (applying `nonRangeWitnessRat` when nonempty, and any rational in $(a, b)$ when empty) proves density of $\mathbb{Q} \cap [1, \infty) \setminus R(f_s)$ in $[1, \infty)$: formalized in `Papers.arxiv_2406_03497.rational_complement_dense`, `Papers.arxiv_2406_03497.dense_rational_complement` (`RationalComplement.lean`), and `Papers.arxiv_2406_03497.repaired_thm6` (`Errata.lean`).

## Source & Attribution

- **Title**: *Divisor Functions: Train-like Structure and Density Properties*
- **Author(s)**: Evelina Dubovski
- **Copyright**: Copyright © 2024 Evelina Dubovski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03497 (`arXiv:2406.03497`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, and mathematical remark across Sections 1–5 of `arXiv:2406.03497` (lines 1–769 of `main.tex`, stopping strictly at `\end{document}`) is formalized and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:

- **Canonical carriers**: Natural divisor sums use Mathlib's `ArithmeticFunction.sigma` and `Nat.abundancyIndex` (`Mathlib.NumberTheory.FactorisationProperties`), real divisor ratios extend them to real exponents $s \in \mathbb{R}$, limiting values and Euler products use `riemannZeta`, and the short-interval prime input in Theorem 5 uses `Nat.exists_prime_gt_and_le_add_rpow` proved under standard Lean axioms in `PaperLib.NumberTheory.ExplicitPrimeAbundancy.HeathBrownPrimes`.
- **Source conventions made explicit**: Throughout `main.tex`, $\mathbb{N}$ denotes positive integers $\mathbb{Z}_{\ge 1}$ (e.g., line 125 "positive integer $s$", line 435 "$n \in \mathbb{N}$", and Lemma 5 line 579; explicit `0 < n` / `0 < s` hypotheses are stated where appropriate), and the standing exponent domain is $s \ge 0$ (line 103). In Section 5, the uniform-distribution heuristic over $1 \le n \le N$ is formalized rigorously as the Cesàro limit as $N \to \infty$.
- **Source discrepancies**: Four verified statement or proof discrepancies in `arXiv:2406.03497` are explicitly refuted with Lean counterexamples and repaired in [`Errata.lean`](Papers/arxiv_2406_03497/Errata.lean) and `## Formalization Notes`.

## Module Architecture & Source Mapping

| Module | Source section & labels (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2406_03497/Basic.lean) | Sec. 1–3 | `sigmaReal`, `divisorRatio`, `posDivisorRange`, `divisorRatioRat`, `sigmaReal_mul_of_coprime`, `divisorRatio_eq_prod_primeFactors`, `divisorRatioRat_one_eq_abundancyIndex`, `divisorRatio_le_prod_primeFactors` |
| [`Train.lean`](Papers/arxiv_2406_03497/Train.lean) | Sec. 2 (`\label{lm1}`, Remark) | `divisorRatio_mul_prime_strictAnti`, `tendsto_divisorRatio_mul_prime`, `IsTrain`, `Train`, `remark_divisorRatio_two_mul_not_decreasing`, `local_density`, `coprimePrimeEnum`, `divisorCarTerm`, `prop1_car_lt_next`, `divisorTrain`, `wolke_on_range`, `wolke_on_range_sub_eps` |
| [`GlobalDensity.lean`](Papers/arxiv_2406_03497/GlobalDensity.lean) | Sec. 3 | `eulerFactor`, `tendsto_prod_eulerFactor_atTop`, `tendsto_prod_eulerFactor_zeta`, `hasProd_eulerFactor`, `exists_primes_prod_eulerFactor_btwn`, `exists_exp_prod_prime_pow_btwn`, `global_density_infinite`, `closure_posDivisorRange_eq_Ici`, `divisorRatio_lt_riemannZeta`, `divisorRatio_two_interior_rupture`, `not_dense_posDivisorRange_iff` |
| [`WolkeApproximation.lean`](Papers/arxiv_2406_03497/WolkeApproximation.lean) | Sec. 1 & 3 | `wolke_generalized_infinite_two_le`, `wolke_generalized_infinite`, `wolke_generalized_infinite_two_fifths`, `wolke_one_infinite_two_le`, `wolke_one_infinite`, `wolke_one_infinite_two_fifths` |
| [`RationalComplement.lean`](Papers/arxiv_2406_03497/RationalComplement.lean) | Sec. 4 & Abstract (`\label{lm5}`, `\label{cor3}` replacement, Thm. 6) | `posDivisorRange_natCast_subset_rat`, `divisorRatio_natCast_ne_one_add_inv_pow`, `nonRangeWitnessRat`, `sub_inv_prime_pow_mul_not_mem`, `rational_complement_dense`, `rational_complement_infinite_btwn`, `dense_rational_complement`, `rat_Ici_one_partition`, `divisorRatio_prime_pow_half_not_mem_rat` |
| [`Expectation.lean`](Papers/arxiv_2406_03497/Expectation.lean) | Sec. 5 & 6 (`\label{thmE}`, Cesàro mean & variance) | `cesaroDivisorRatio`, `sum_Icc_divisorRatio_eq`, `tendsto_cesaroDivisorRatio_riemannZeta`, `tendsto_cesaroDivisorRatio_one`, `tendsto_cesaroDivisorRatio_two`, `tendsto_cesaroDivisorRatio_three`, `tendsto_cesaroDivisorRatio_zero_atTop`, `cesaroDivisorRatioSq_le`, `bddAbove_range_cesaroDivisorRatioVar`, `tendsto_cesaroDivisorRatioSq_zero_atTop` |
| [`Errata.lean`](Papers/arxiv_2406_03497/Errata.lean) | Sec. 3 & 4 discrepancies (`\label{lm4}`, Thm. 6) | `erratum_lm4_noninteger_exponent`, `repaired_lm4`, `erratum_thm3A_at_zero`, `repaired_thm3A`, `erratum_cor3_counterexample_eight`, `erratum_cor3_counterexample_coprime_sigma`, `repaired_cor3`, `erratum_thm6_rational_in_range_noninteger_exp`, `erratum_thm6_empty_subinterval_at_two`, `repaired_thm6` |
| [`../arxiv-2406.03497.lean`](Papers/arxiv_2406_03497/) | Umbrella export | Re-exports all seven modules in `Papers.arxiv_2406_03497` |
