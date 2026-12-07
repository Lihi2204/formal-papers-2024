# A Note on the Independent Domination Polynomial of Zero Divisor Graph of Rings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, and `Quot.sound`, and zero external axioms or megatheorems) of the preprint `arXiv:2401.02559v1` by Bilal Ahmad Rather.

## Formalization Notes

The notes below record four mathematical statement and calculation discrepancies identified in `arXiv:2401.02559v1` (*"A note on the Independent domination polynomial of zero divisor graph of rings"* by Bilal Ahmad Rather, `Independent_Dom_poly_zero_Div_Jan_2024.tex`), together with the corresponding Lean 4 counterexamples on `SimpleGraph.zeroDivisorGraph (ZMod n)` and the sharp amended statements proved in `Papers.arxiv_2401_02559`.

---

### 1. Twin-Prime Exception in Proposition 2.3 (lines 225–227)

- **Source location (`arXiv:2401.02559v1`)**: Section 2, Proposition 2.3 (`Independent_Dom_poly_zero_Div_Jan_2024.tex`, lines 225–227):
  > *"The independent domination polynomial of $\Gamma(\mathbb{Z}_{pq})$ with primes $p < q$ is log-concave but it is unimodal if and only if $p = 2$ and $q = 3$."*
- **Note**: For primes $p < q$, $D_i(\Gamma(\mathbb{Z}_{pq}), x) = x^{p - 1} + x^{q - 1}$. While unimodality holds if and only if $p = 2$ and $q = 3$ as stated, log-concavity (`eq. (1.1)`, $a_j^2 \ge a_{j-1} a_{j+1}$ for $1 \le j \le \deg(p) - 1$) does not hold when $(p, q)$ is a twin-prime pair ($q - p = 2$). Indeed, when $q = p + 2$, the exponents $p - 1$ and $q - 1 = p + 1$ differ by $2$, so at $j = p$ we have $a_p^2 = 0^2 = 0 < 1 = 1 \cdot 1 = a_{p-1} a_{p+1}$. For example, at $p = 3 < 5 = q$ ($n = 15$, Example 1 on line 165), $D_i(\Gamma(\mathbb{Z}_{15}), x) = x^2 + x^4$ fails log-concavity at $j = 3$.
- **Lean counterexamples**:
  - `Papers.arxiv_2401_02559.not_isLogConcavePoly_zmod_15` and `Papers.arxiv_2401_02559.not_isLogConcavePoly_zmod_15'` ($p = 3, q = 5$, $n = 15$)
  - `Papers.arxiv_2401_02559.not_isLogConcavePoly_zmod_twin_primes` (any primes $p < q$ with $q = p + 2$)
  - `Papers.arxiv_2401_02559.exists_primes_lt_not_isLogConcavePoly_zmod_mul_primes`
- **Formalized statement**:
  - `Papers.arxiv_2401_02559.isUnimodalPoly_zmod_mul_primes_iff`: for primes $p < q$, $D_i(\Gamma(\mathbb{Z}_{pq}), x)$ is unimodal if and only if $p = 2 \wedge q = 3$.
  - `Papers.arxiv_2401_02559.isLogConcavePoly_zmod_mul_primes_iff` (and `isLogConcavePoly_zmod_mul_primes_iff_totient`): for primes $p < q$, $D_i(\Gamma(\mathbb{Z}_{pq}), x)$ is log-concave if and only if $q - p \neq 2$ (equivalently $\varphi(q) - \varphi(p) \neq 2$).

---

### 2. Extra Summand $+ x^{p^{2m-1} - p^m}$ for Even Prime Powers in Theorem 2.6(i) (line 283) and enumerated item 5 (line 208)

- **Source location (`arXiv:2401.02559v1`)**: Section 2, Theorem 2.6(i) (`Independent_Dom_poly_zero_Div_Jan_2024.tex`, lines 281–284) and enumerated item 5 (line 208):
  > *"If $n = p^{2m}$, where $p$ is prime and $m$ is a positive integer, then the independent domination polynomial of $G$ is given by $D_i(G, x) = \sum_{i=1}^m \phi(p^i) x^{1 + p^{2m-1} - p^{2m - 1 - (i - 1)}} + x^{p^{2m-1} - p^m}$."*
- **Note**: Theorem 2.6(i) carries over the summand $+ x^{p^{2m-1} - p^m}$ from Theorem 7 of Gürsoy, Ülker, and Gürsoy (2022) (and applies it at $p = 3, \alpha = 6$ on line 208 to write $2x + 6x^{163} + x^{216} + 18x^{217}$, as well as in the proof display of Theorem 2.7 on lines 307–310). Unlike the odd prime-power case $n = p^{2m+1}$ (where $\bigcup_{a=1}^m V_{p^a}$ of size $p^{2m} - p^m$ dominates $V_{p^{m+1}}, \dots, V_{p^{2m}}$ because $m + (m + 1) = 2m + 1$), for an even prime power $n = p^{2m}$ the union of lower independent strata $S = \bigcup_{a=1}^{m-1} V_{p^a}$ (of size $p^{2m-1} - p^m$) does not dominate any element of the middle stratum $V_{p^m}$, since $a + m \le (m - 1) + m = 2m - 1 < 2m$ implies $p^{2m} \nmid p^a \cdot p^m$. At $m = 1$ ($n = p^2$), $+ x^{p - p} = + 1$ also conflicts with line 214, which notes $D_i(\Gamma(\mathbb{Z}_{p^2}), x) = (p - 1)x$; at $p = 3, m = 2$ ($n = 81$, satisfying $p > 2$ and $\alpha = 4 > 2$), $D_i(\Gamma(\mathbb{Z}_{81}), x) = 2x + 6x^{19}$ has zero coefficient at $x^{18}$; and at $p = 3, m = 3$ ($n = 729$, Example 5), $D_i(\Gamma(\mathbb{Z}_{729}), x) = 2x + 6x^{163} + 18x^{217}$ (which still has non-real complex roots, preserving Note 1).
- **Lean counterexamples**:
  - `Papers.arxiv_2401_02559.not_isDominatingSet_lowerPrimePowStrata_even` ($\bigcup_{a=1}^{m-1} V_{p^a}$ is independent in $\Gamma(\mathbb{Z}_{p^{2m}})$ but fails to dominate $p^m \in V_{p^m}$ for all primes $p$ and all $m \ge 1$)
  - `Papers.arxiv_2401_02559.indepDominationPolynomial_zmod_prime_pow_even_ne_unrepaired`
  - `Papers.arxiv_2401_02559.indepDominationPolynomial_zmod_81` and `Papers.arxiv_2401_02559.coeff_18_indepDominationPolynomial_zmod_81` ($p = 3, m = 2$)
  - `Papers.arxiv_2401_02559.indepDominationPolynomial_zmod_729` and `Papers.arxiv_2401_02559.coeff_216_indepDominationPolynomial_zmod_729` ($p = 3, m = 3$)
- **Formalized statement**:
  - `Papers.arxiv_2401_02559.indepDominationPolynomial_zmod_prime_pow_even` and `Papers.arxiv_2401_02559.indepDominationPolynomial_zmod_prime_pow_even_sub`: for every prime $p$ and every $m \ge 1$,
    $$D_i(\Gamma(\mathbb{Z}_{p^{2m}}), x) = \sum_{i=1}^m \varphi(p^i) x^{1 + p^{2m-1} - p^{2m - 1 - (i - 1)}}.$$
  - Theorem 2.6(ii) (`indepDominationPolynomial_zmod_prime_pow_odd`) holds verbatim for all primes $p$ and all $m \ge 1$.

---

### 3. Small-Exponent Boundary Cases in Theorem 2.7 (lines 293–295)

- **Source location (`arXiv:2401.02559v1`)**: Section 2, Theorem 2.7 (`Independent_Dom_poly_zero_Div_Jan_2024.tex`, lines 293–295; cf. line 115 and line 214):
  > *"If $n$ is the prime power, then the independent domination polynomial of $\Gamma(\mathbb{Z}_n)$ is log-concave but not unimodal."*
- **Note**: Log-concavity holds unconditionally for every prime $p$ and every exponent $\alpha \ge 0$. However, non-unimodality requires excluding the small-exponent cases $\alpha \le 2$ and $(p, \alpha) = (2, 3)$:
  1. For $\alpha = 2$ (even with $p = 3 > 2$), $D_i(\Gamma(\mathbb{Z}_{p^2}), x) = (p - 1)x$ is unimodal, as proved in Proposition 2.2(i) (line 214 remarks *"whenever we consider $n = p^\alpha$, we assume $p > 2$ to avoid $\Gamma(\mathbb{Z}_{p^2})$ case"*, where $\alpha > 2$ rather than $p > 2$ is what excludes $\mathbb{Z}_{p^2}$).
  2. For $p = 2$ and $\alpha = 3$ ($n = 8$, $m = 1$ in the proof on line 297), Theorem 2.6(ii) gives $D_i(\Gamma(\mathbb{Z}_8), x) = x + x^2$, whose exponents $1$ and $2$ are consecutive, so $D_i(\Gamma(\mathbb{Z}_8), x)$ is unimodal.
- **Lean counterexamples**:
  - `Papers.arxiv_2401_02559.isUnimodalPoly_zmod_9` ($p = 3 > 2, \alpha = 2$: $D_i(\Gamma(\mathbb{Z}_9), x) = 2x$ is unimodal)
  - `Papers.arxiv_2401_02559.isUnimodalPoly_zmod_8` ($p = 2, \alpha = 3$: $D_i(\Gamma(\mathbb{Z}_8), x) = x + x^2$ is unimodal)
- **Formalized statement**:
  - `Papers.arxiv_2401_02559.isLogConcavePoly_zmod_prime_pow`: for every prime $p$ and every $\alpha \in \mathbb{N}$, $D_i(\Gamma(\mathbb{Z}_{p^\alpha}), x)$ is log-concave.
  - `Papers.arxiv_2401_02559.isUnimodalPoly_zmod_prime_pow_iff`: for every prime $p$ and every $\alpha \in \mathbb{N}$, $D_i(\Gamma(\mathbb{Z}_{p^\alpha}), x)$ is unimodal if and only if $\alpha \le 2 \vee (p = 2 \wedge \alpha = 3)$ (and `not_isUnimodalPoly_zmod_prime_pow_of_odd_prime` establishes non-unimodality for all primes $p > 2$ and $\alpha \ge 3$).

---

### 4. Totient Evaluation for $n = 2 \cdot 3 \cdot 7 = 42$ in Post-Proposition 2.5 Item 3 (lines 268–270)

- **Source location (`arXiv:2401.02559v1`)**: Section 2, enumerated list following Proposition 2.5, item 3 (`Independent_Dom_poly_zero_Div_Jan_2024.tex`, lines 268–270):
  > *"The independent domination polynomial of $G \cong \Gamma(\mathbb{Z}_{2 \cdot 3 \cdot 7})$ is $D_i(G, x) = x^9 + x^{14} + x^{20} + x^{22}$, which is not log-concave, since $a_{21}^2 = 0 \not\ge a_{20} \cdot a_{22} = 1$."*
- **Note**: Substituting $(p, q, r) = (2, 3, 7)$ into eq. `(2.1)` (Section 2, line 251) with $\varphi(2) = 1$, $\varphi(3) = 2$, $\varphi(7) = 6$, $\varphi(6) = 2$, $\varphi(14) = 6$, and $\varphi(21) = 12$ yields exponents $6 + 2 + 1 = 9$, $12 + 2 + 2 = 16$, $12 + 6 + 6 = 24$, and $12 + 6 + 2 = 20$ (the text evaluated $\varphi(21)$ as $10$ in two terms). Hence $D_i(\Gamma(\mathbb{Z}_{42}), x) = x^9 + x^{16} + x^{20} + x^{24}$; consistent with Proposition 2.5 itself, $\lvert \varphi(6) - \varphi(7) \rvert = \lvert 2 - 6 \rvert = 4 \neq 2$, so $D_i(\Gamma(\mathbb{Z}_{42}), x)$ is in fact log-concave (while items 1, 2, and 4 for $n = 30, 70, 105$ are non-log-concave exactly as stated).
- **Lean counterexample & repaired evaluation**:
  - `Papers.arxiv_2401_02559.indepDominationPolynomial_zmod_42_ne_unrepaired` ($D_i(\Gamma(\mathbb{Z}_{42}), x) \neq x^9 + x^{14} + x^{20} + x^{22}$)
  - `Papers.arxiv_2401_02559.indepDominationPolynomial_zmod_42` ($D_i(\Gamma(\mathbb{Z}_{42}), x) = x^9 + x^{16} + x^{20} + x^{24}$)
  - `Papers.arxiv_2401_02559.isLogConcavePoly_zmod_42` and `Papers.arxiv_2401_02559.not_isUnimodalPoly_zmod_42`

## Source & Attribution

- **Title**: *A note on the Independent domination polynomial of zero divisor graph of rings*
- **Author(s)**: Bilal Ahmad Rather
- **Copyright**: Copyright © 2024 Bilal Ahmad Rather (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.02559 (`arXiv:2401.02559v1`, 4 January 2024); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, polynomial inequalities, closed-form evaluations, complex-root obstructions, propositions, theorems, and concrete examples in `arXiv:2401.02559v1` directly on canonical ring and graph carriers:

- **Zero-divisor graphs and independent domination polynomials**: Every residue ring $\mathbb{Z}_n$ is modeled by `ZMod n`, its Anderson–Livingston zero-divisor graph $\Gamma(\mathbb{Z}_n)$ is `SimpleGraph.zeroDivisorGraph (ZMod n)` on `Ring.nonZeroZeroDivisors (ZMod n)`, and its independent domination polynomial $D_i(\Gamma(\mathbb{Z}_n), x) \in \mathbb{Z}[x]$ is `(SimpleGraph.zeroDivisorGraph (ZMod n)).indepDominationPolynomial` (`PaperLib.Combinatorics.Domination.IndepPolynomial`).
- **Unimodality, log-concavity, Newton's inequalities, real-rootedness, and oscillations (Section 1)**: Mode-based polynomial unimodality (`IsUnimodalPoly`), discrete log-concavity (`IsLogConcavePoly`), Stanley's internal-zero unimodality criterion (`IsLogConcavePoly.isUnimodalPoly_of_hasNoInternalZeros`), Newton's inequalities (`SatisfiesNewtonIneq`, proved in both cleared-denominator integer form and rational/real division form), the theorem that every nonnegative integer polynomial whose complex roots are all real satisfies Newton's inequalities, has no internal zeros, and is log-concave and unimodal (`all_roots_real_imp_newton_and_unimodal`), its contrapositive non-real root criterion (`exists_complex_root_of_internal_zero`), and the coefficient direction-change count $\eta(p(x))$ (`polyOscillations`, with $\eta(p) \le 1$ for unimodal polynomials).
- **Proper-divisor stratum reduction and closed forms (Section 2)**: The Master Stratum Theorem (`indepDominationPolynomial_zeroDivisorGraph_zmod`) characterizes all independent dominating subsets of $\Gamma(\mathbb{Z}_n)$ via divisor-support subsets $T \subseteq \{d \mid d \mid n \wedge 1 < d < n\}$ and yields closed-form evaluations of $D_i(\Gamma(\mathbb{Z}_n), x)$ for $n \in \{p, p^2, 2p, pq, p^2 q, pqr, p^{2m}, p^{2m+1}\}$ and for the concrete moduli $n \in \{8, 9, 15, 18, 30, 42, 70, 75, 81, 105, 243, 729\}$.
- **Unimodality, log-concavity, and non-real root classifications (Section 2 & Section 3)**: Propositions 2.2–2.5, Theorems 2.6–2.7, Note 1 refutations of Theorem 10 of Gürsoy, Ülker, and Gürsoy (proving non-unimodality and the existence of non-real roots $z \in \mathbb{C}$ with $\mathrm{Im}(z) \neq 0$ across all four families $\mathbb{Z}_{pq}$, $\mathbb{Z}_{p^2 q}$, $\mathbb{Z}_{pqr}$, and $\mathbb{Z}_{p^\alpha}$), and adjusted formulations for the four statement/example discrepancies documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`arXiv:2401.02559v1`) | Lean module | Key declarations (in `namespace Papers.arxiv_2401_02559` unless noted) |
|:--- |:--- |:--- |
| Section 1: Graph operations & independent domination polynomial $D_i(G, x)$ (lines 66–74, 102–104) | `PaperLib.Combinatorics.Domination.IndepPolynomial` | `SimpleGraph.indepDominatingSetsOfCard`, `SimpleGraph.indepDominationCount`, `SimpleGraph.indepDominationPolynomial`, `SimpleGraph.indepDominationPolynomial_sum`, `SimpleGraph.indepDominationPolynomial_join`, `SimpleGraph.indepDominationPolynomial_completeBipartiteGraph` |
| Section 1: Unimodality, log-concavity (1.1), Newton's inequalities (1.2), real zeros, and oscillations $\eta(p)$ (lines 76–93) | `Papers/arxiv-2401.02559/PolynomialProps.lean` | `IsUnimodalPoly`, `IsLogConcavePoly`, `HasNoInternalZerosPoly`, `SatisfiesNewtonIneq`, `satisfiesNewtonIneq_iff_real`, `IsLogConcavePoly.isUnimodalPoly_of_hasNoInternalZeros`, `all_roots_real_imp_newton_and_unimodal`, `exists_complex_root_of_internal_zero`, `polyOscillations`, `polyOscillations_le_one_of_isUnimodalPoly`, `isUnimodalPoly_example_one`, `not_isUnimodalPoly_example_two`, `polyOscillations_example_three` |
| Section 2: Proper-divisor strata $V_{e_i}$ of $\Gamma(\mathbb{Z}_n)$ & closed-form evaluations (lines 134–142, 235, 251, 278–290) | `Papers/arxiv-2401.02559/ZeroDivisorStrata.lean` | `properDivisors`, `IsValidDivisorSupport`, `validDivisorSupports`, `indepDominationPolynomial_zeroDivisorGraph_zmod`, `indepDominationPolynomial_zmod_prime`, `indepDominationPolynomial_zmod_prime_sq`, `indepDominationPolynomial_zmod_two_mul_prime`, `indepDominationPolynomial_zmod_mul_primes`, `indepDominationPolynomial_zmod_prime_sq_mul_prime`, `indepDominationPolynomial_zmod_mul_three_primes`, `indepDominationPolynomial_zmod_prime_pow_even_sub`, `indepDominationPolynomial_zmod_prime_pow_odd` |
| Section 2: Note 1, Examples 1–5, Propositions 2.2–2.5, Theorems 2.6–2.7 & Section 3 (lines 146–317) | `Papers/arxiv-2401.02559/MainTheorems.lean` | `unimodal_and_logConcave_zmod_prime_sq`, `logConcave_and_unimodal_iff_zmod_two_mul_prime`, `isUnimodalPoly_zmod_mul_primes_iff`, `isLogConcavePoly_zmod_mul_primes_iff`, `logConcave_and_not_unimodal_zmod_prime_sq_mul_prime`, `not_isUnimodalPoly_zmod_mul_three_primes`, `isLogConcavePoly_zmod_mul_three_primes_iff`, `isLogConcavePoly_zmod_prime_pow`, `isUnimodalPoly_zmod_prime_pow_iff`, `exists_complex_root_zmod_mul_primes`, `exists_complex_root_zmod_prime_sq_mul_prime`, `exists_complex_root_zmod_mul_three_primes`, `exists_complex_root_zmod_prime_pow`, `gursoy_theorem_10_false_for_all_odd_primes` |
| Top-level re-export | `Papers/arxiv-2401.02559.lean` | Re-exports `PolynomialProps`, `ZeroDivisorStrata`, and `MainTheorems` |

## Verification

From the repository root, build and check the formalization and its axiom footprint with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2401_02559'
```
