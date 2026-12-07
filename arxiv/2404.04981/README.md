# Completely Multiplicative $\pm 1$ Sequences Omitting Consecutive $+1$ Values

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yichen You, *On Completely multiplicative $\pm 1$ sequences that omit many consecutive $+1$ values* (`arXiv:2404.04981v1`, math.NT).

## Formalization Notes

The following mathematical discrepancies were identified in the compiled LaTeX source of Yichen You, *On Completely multiplicative $\pm 1$ sequences that omit many consecutive $+1$ values* (`arXiv:2404.04981v1`):

### 1. Omitted $q > 4$ Side Condition in the Infinite Length-$4$ Family (Section 1, `main.tex` line 160)

- **Source statement**: In Section 1 (`main.tex`, lines 151–160), the author defines $f \in \mathcal{M}'$ at primes $p$ by
  $$f(p) = \begin{cases} \left(\frac{p}{5}\right) & \text{if } p \nmid 5 \text{ and } q, \\ -\left(\frac{p}{5}\right) & \text{if } p = q, \\ 1 & \text{if } p = 5, \end{cases}$$
  and states that "$q$ can be any prime with $q \equiv 2 \bmod 5$" to obtain a length-$4$ function.
- **Note**: The prime $q = 2$ satisfies $2 \equiv 2 \pmod 5$, yet at $q = 2$ the resulting function `lengthFourFamilyFun 2` takes value $+1$ on the five consecutive integers $\{18, 19, 20, 21, 22\}$:
  - $f_2(18) = f_2(2) f_2(3)^2 = \left(-\left(\frac{2}{5}\right)\right)\left(\frac{3}{5}\right)^2 = (+1)(-1)^2 = +1$,
  - $f_2(19) = \left(\frac{19}{5}\right) = \left(\frac{4}{5}\right) = +1$,
  - $f_2(20) = f_2(2)^2 f_2(5) = (+1)^2 (+1) = +1$,
  - $f_2(21) = \left(\frac{3}{5}\right)\left(\frac{7}{5}\right) = (-1)(-1) = +1$,
  - $f_2(22) = f_2(2) f_2(11) = (+1)\left(\frac{11}{5}\right) = +1$.
  Thus `lengthFourFamilyFun 2` attains a $+1$ run of length $5$ and is not a length-$4$ function. Adding the side condition $q > 4$ (i.e., $q \ne 2$, so $q \ge 7$) restores the conclusion and still leaves infinitely many primes $q \equiv 2 \pmod 5$ by Dirichlet's theorem.
- **Formal counterexample**: `Papers.arxiv_2404_04981.erratum_lengthFourFamilyFun_at_two` in `Papers/arxiv-2404.04981/Errata.lean`.
- **Amended formalization**: `Papers.arxiv_2404_04981.isLengthFunction_lengthFourFamilyFun` and `Papers.arxiv_2404_04981.infinite_lengthFourFamilyFun` in `Papers/arxiv-2404.04981/Examples.lean`.

### 2. Omitted $^{-1}$ Exponent on the Local Euler Factor in Lemma 2.2 (Section 2, `main.tex` lines 245, 267, 278)

- **Source statement**: In Section 2, Lemma 2.2 (`main.tex`, lines 245, 267, 278), the Euler product identity relating $L(z, \tilde{\chi}_q)$ and $L(z, \chi_q)$ for $\mathrm{Re}(z) > 1$ is written as
  $$L(z, \tilde{\chi}_q) = \prod_{p \mid q} (1 - \tilde{\chi}_q(p) p^{-z}) L(z, \chi_q),$$
  and its evaluation at $z = 1$ appears with the same factor $\prod_{p \mid q} (1 - \tilde{\chi}_q(p) p^{-1})$.
- **Note**: Since $\tilde{\chi}_q$ is completely multiplicative and agrees with $\chi_q$ on primes $p \nmid q$ while $\chi_q(p) = 0$ for $p \mid q$, the Euler product for $L(z, \tilde{\chi}_q)$ ($\mathrm{Re}(z) > 1$) is
  $$L(z, \tilde{\chi}_q) = \prod_{p} (1 - \tilde{\chi}_q(p) p^{-z})^{-1} = \prod_{p \mid q} (1 - \tilde{\chi}_q(p) p^{-z})^{-1} L(z, \chi_q),$$
  so the local factor over $p \mid q$ has exponent $-1$, not $+1$. For example, at $q = 3$, $\eta(3) = +1$, and $z = 1$, $(1 - \tilde{\chi}_3(3) 3^{-1}) = 2/3 \ne 3/2 = (1 - \tilde{\chi}_3(3) 3^{-1})^{-1}$. Note that the qualitative bound $|1 - \tilde{\chi}_q(p) p^{-z}|^{-1} \le (1 - p^{-\sigma})^{-1} \le p^{\sigma}/(p^{\sigma} - 1)$ for $\sigma = \mathrm{Re}(z) \ge 1/2$ still yields the $O(q Q^{-1/8})$ error bound and the $o(1)$ logarithmic mean-value limit in Lemma 2.2.
- **Formal counterexample**: `Papers.arxiv_2404_04981.erratum_modifiedCharacter_euler_factor_at_three` in `Papers/arxiv-2404.04981/Errata.lean`.
- **Amended formalization**: `Papers.arxiv_2404_04981.norm_sum_modifiedCharacter_div_sub_euler_LFunction_le`, `Papers.arxiv_2404_04981.lemma_2_2`, `Papers.arxiv_2404_04981.lemma_2_2_isBigO`, and `Papers.arxiv_2404_04981.norm_sum_modifiedCharacter_div_le` in `Papers/arxiv-2404.04981/ExtensionAndMeanValue.lean`.

## Source & Attribution

- **Title**: *On Completely multiplicative $\pm1$ sequences that omit many consecutive $+1$ values*
- **Author(s)**: Yichen You
- **Copyright**: Copyright © 2024 Yichen You (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.04981 (`arXiv:2404.04981`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, concrete families, lemmas, theorems, corollaries, and formalization notes counterexamples of `arXiv:2404.04981v1` are formalized inside `namespace Papers.arxiv_2404_04981` — with all of You's own results (`Defs.lean`, `ExtensionAndMeanValue.lean`, `UpperBound21.lean`, `Theorem12.lean`, `Corollary14.lean`, `Errata.lean`, and all concrete witness families in `Examples.lean`) proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), Corollary 1.4(a) stated conditionally on `ElliottConjecture`, and background Theorem 1.1 (`theorem_1_1`, Hudson's length-$3$ classification by Klurman–Mangerel–Teräväinen, *Forum Math. Pi* **13**, 2025, Theorem 2.4) stated conditionally on `HudsonClassification` so that every theorem depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Core definitions and algebraic APIs (`Defs.lean`)**: The class $\mathcal{M}'$ of completely multiplicative arithmetic functions taking values in $\{+1, -1\}$ on positive integers (`IsPmOneCompletelyMultiplicative`), unique prime-sign extensions (`ofPrimeSign`), consecutive $+1$ runs (`HasPlusOneRun`, `IsLengthFunction`) and the nonexistence of length-$1$ functions (`not_isLengthFunction_one`), prime-sign flips $\lambda_S$ (`primeFlip`), modified real Dirichlet characters $\tilde{\chi}_q$ (`modifiedCharacter`) and their local $q$-adic periodicity (`modifiedCharacter_local_periodicity`), minimal prime-modification counts $\delta_q(\tilde{\chi}_q, k)$ (`minModifiedPrimes`), maximum interval character sums $S_q(\tilde{\chi}_q, k)$ (`maxIntervalCharacterSum`), $\delta(k) = \max_{q \ge 1, \tilde{\chi}_q} \delta_q(\tilde{\chi}_q, k)$ (`maxModifiedPrimes`), and Elliott's conjecture (`ElliottConjecture`).
- **Concrete witnesses and Theorem 1.1 for $k = 2, 3, 4$ (`Examples.lean`)**: Unconditional proofs under standard Lean axioms that Schur's two modified Legendre characters modulo $3$ are length-$2$ functions (`isLengthFunction_schurFun_one`, `isLengthFunction_schurFun_two`); unconditional proofs under standard Lean axioms that all thirteen modified characters in Hudson's list (`hudsonOddPrimeFun`, `hudsonFourFun`, `hudsonTwoFun`) are length-$3$ functions, together with the classification theorem `theorem_1_1` (Theorem 1.1, conditional on `HudsonClassification`); and unconditional proofs under standard Lean axioms that the family `lengthFourFamilyFun q` for primes $q \equiv 2 \pmod 5$ with $q > 4$ yields infinitely many length-$4$ functions (`isLengthFunction_lengthFourFamilyFun`, `infinite_lengthFourFamilyFun`).
- **Run-length extension and quantitative mean-value asymptotics (`ExtensionAndMeanValue.lean`)**: Chinese Remainder Theorem construction extending the consecutive $+1$ run of $\tilde{\chi}_q$ to length $k$ by flipping $r$ primes $p > k$ with $p \nmid q$ (`lemma_2_1`), exact identity $\delta_q(\tilde{\chi}_q, k) = \frac{1}{2}(k - S_q(\tilde{\chi}_q, k))$ (`minModifiedPrimes_eq_half_sub_maxIntervalCharacterSum`), and quantitative $O(q Q^{-1/8})$ logarithmic mean-value asymptotic (with repaired $^{-1}$ local Euler factor exponent) and uniform bounds for general non-principal Dirichlet characters (`norm_LFunction_one_sub_sum_le`, `norm_sum_modifiedCharacter_div_sub_euler_LFunction_le`, `lemma_2_2`, `lemma_2_2_isBigO`, `norm_sum_modifiedCharacter_div_le`).
- **Upper bound $\delta(k) \le \frac{1}{2}k$ (`UpperBound21.lean`)**: Principal character $q^\alpha$-averaging (`delta_le_half_of_principal`), non-principal logarithmic averaging (`delta_le_half_of_nonprincipal`), and the combined upper bounds `minModifiedPrimes_le_half` and `maxModifiedPrimes_le_half`.
- **Base-$3$ lower bound and asymptotic formula (`Theorem12.lean`)**: Recursive ternary residue-class decomposition at $q = 3$ establishing $\delta(k) \ge \delta_3(\tilde{\chi}_3, k) \ge \frac{1}{2}k - \frac{1}{2}(\lfloor \log_3 k \rfloor + 2)$ (`half_sub_log_le_maxModifiedPrimes`) and the two-sided asymptotic bound $|\delta(k) - \frac{1}{2}k| \le \frac{1}{2}(\lfloor \log_3 k \rfloor + 2)$ (`theorem_1_2`).
- **Application to length-$k$ functions (`Corollary14.lean`)**: Conditional proof under `ElliottConjecture` that every length-$k$ function is pretentious to a real character $\chi_q$ modulo $q > 1$ with Archimedean parameter $t = 0$ (`corollary_1_4_a`), and unconditional proof that any length-$k$ function pretentious to a real character $\chi_q$ modulo $q > 1$ disagrees with $\chi_q$ on at most $\lfloor k / 2 \rfloor$ primes $p > k$ with $p \nmid q$ (`corollary_1_4_b`).
- **Formalization notes (`Errata.lean`, `## Formalization Notes`)**: Formal counterexamples on genuine carriers for the two mathematical discrepancies identified in `arXiv:2404.04981v1`.

## Source-to-Module Correspondence

| Source Location (`arXiv:2404.04981v1`) | Mathematical Content | Lean Module & Declarations |
| --- | --- | --- |
| Section 1 (`main.tex` lines 106–120) | Class $\mathcal{M}'$, runs of $+1$, length-$k$ functions, Footnote 1 ($k \ge 2$) | `Defs.lean`: `IsPmOneCompletelyMultiplicative`, `ofPrimeSign`, `HasPlusOneRun`, `IsLengthFunction`, `not_isLengthFunction_one` |
| Section 1 (`main.tex` lines 120–128) | Schur's length-$2$ functions ($q = 3$) | `Examples.lean`: `legendreChar3`, `schurFun`, `isLengthFunction_schurFun_one`, `isLengthFunction_schurFun_two` |
| Section 1, Theorem 1.1 (`main.tex` lines 129–149) | Hudson's 13 length-$3$ functions ($q \in \{2, 4, 5, 7, 11, 13, 53\}$) | `Examples.lean`: `hudsonOddPrimeFun`, `hudsonFourFun`, `hudsonTwoFun`, `theorem_1_1`, `isLengthFunction_hudsonOddPrimeFun`, `isLengthFunction_hudsonFourFun_one`, `isLengthFunction_hudsonFourFun_two`, `isLengthFunction_hudsonTwoFun` |
| Section 1 (`main.tex` lines 151–160) | Infinitely many length-$4$ functions ($q \equiv 2 \pmod 5$, $q > 4$) | `Examples.lean`: `lengthFourFamilyFun`, `isLengthFunction_lengthFourFamilyFun`, `infinite_lengthFourFamilyFun` |
| Section 1 (`main.tex` lines 162–170) | Modified real character $\tilde{\chi}_q$ and $\delta_q(k), \delta(k)$ | `Defs.lean`: `modifiedCharacter`, `modifiedCharacter_local_periodicity`, `minModifiedPrimes`, `maxIntervalCharacterSum`, `maxModifiedPrimes` |
| Section 1, Theorem 1.2 (`main.tex` lines 171–173) | $\delta(k) = \frac{1}{2}k + O(\log k)$ | `Theorem12.lean`: `theorem_1_2` |
| Section 1, Conjecture 1.3 (`main.tex` lines 192–197) | Non-pretentious functions and Elliott's conjecture | `Defs.lean`: `IsNonPretentious`, `ElliottConjecture` |
| Section 1, Corollary 1.4 (`main.tex` lines 199–209) | Pretentiousness to $\chi_q$ and $|\mathcal{J}(k)| \le \lfloor k/2 \rfloor$ | `Corollary14.lean`: `corollary_1_4_a`, `corollary_1_4_b` |
| Section 2, Lemma 2.1 (`main.tex` lines 216–241) | Prime-sign flips $\lambda_S$ and run-length extension via CRT | `Defs.lean`: `primeFlip`; `ExtensionAndMeanValue.lean`: `lemma_2_1`, `minModifiedPrimes_eq_half_sub_maxIntervalCharacterSum` |
| Section 2, Lemma 2.2 (`main.tex` lines 242–280) | Quantitative mean-value asymptotic $\frac{1}{\log Q}\sum_{n \le Q}\frac{\tilde{\chi}_q(n)}{n} = \frac{1}{\log Q}\prod_{p \mid q}(1 - \tilde{\chi}_q(p)p^{-1})^{-1} L(1, \chi_q) + O(q Q^{-1/8})$ | `ExtensionAndMeanValue.lean`: `norm_LFunction_one_sub_sum_le`, `norm_sum_modifiedCharacter_div_sub_euler_LFunction_le`, `lemma_2_2`, `lemma_2_2_isBigO`, `norm_sum_modifiedCharacter_div_le` |
| Section 2.1 (`main.tex` lines 289–322) | Upper bound $\delta(k) \le \frac{1}{2}k$ (principal & non-principal cases) | `UpperBound21.lean`: `delta_le_half_of_principal`, `delta_le_half_of_nonprincipal`, `minModifiedPrimes_le_half`, `maxModifiedPrimes_le_half` |
| Section 2.2 (`main.tex` lines 323–364) | Base-$3$ lower bound $\delta_3(k) \ge \frac{1}{2}k - \frac{1}{2}(\lfloor \log_3 k \rfloor + 2)$ | `Theorem12.lean`: `half_sub_log_le_maxModifiedPrimes`, `theorem_1_2` |
| Section 2 (`main.tex` lines 365–392) | Proof of Corollary 1.4(a)–(b) | `Corollary14.lean`: `corollary_1_4_a`, `corollary_1_4_b` |
