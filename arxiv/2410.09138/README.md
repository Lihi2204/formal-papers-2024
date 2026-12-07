# Resolution of an Erdős' Problem on Least Common Multiples (`arXiv:2410.09138v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Stijn Cambie, *"Resolution of an Erdős' problem on least common multiples"*,
`arXiv:2410.09138v1`.

## Formalization Notes

The following discrepancies in the compiled source `main.tex`
(`arXiv:2410.09138v1`) were identified and addressed during formalization:

1. **Section 1, parity conditions for $k = 3$ (`main.tex`, line 102, `arXiv:2410.09138v1`)**
   - **Note**: For $k = 3$, the source text states $\mathrm{lcm}(x, x+1, x+2) = x(x+1)(x+2)$
     when $x$ is even and $\mathrm{lcm}(y, y+1, y+2) = y(y+1)(y+2)/2$ when $y$ is odd. Those parity
     conditions are reversed: when $x$ is odd, $\gcd(x, x+2) = 1$, so
     $\mathrm{lcm}(x, x+1, x+2) = x(x+1)(x+2)$; when $y$ is even, $\gcd(y, y+2) = 2$, so
     $2 \cdot \mathrm{lcm}(y, y+1, y+2) = y(y+1)(y+2)$.
   - **Counterexample & Formalization**: Taking $x = 2$ (even) and $y = 3$ (odd) gives
     $\mathrm{lcm}(2, 3, 4) = 12 \ne 24$ and $\mathrm{lcm}(3, 4, 5) = 60 \ne 30$. The corrected
     identities for odd $x$ and even $y$ are proved in `consecLcm_three_odd_and_even`
     (`Papers/arxiv_2410_09138/IntroExamples.lean`).

2. **Section 2, Claim 4 (`main.tex`, lines 183–191, `arXiv:2410.09138v1`)**
   - **Note**: Claim 4 states that for primes $p_1 < \dots < p_r$, integer weights $w_1, \dots, w_r$
     such that the linear combinations $\sum_i c_i w_i$ over all $0 < c_i \le p_i$ cover all
     residues modulo $P = \prod_i p_i$, subsets $B_i \subseteq \{1, \dots, p_i\}$ of size
     $|B_i| \ge (1 - \varepsilon) p_i$, and $\varepsilon \sum_i p_i < n \le p_1$, every
     interval of $n$ consecutive residues modulo $P$ contains an element of the form
     $\sum_i c_i w_i \pmod{P}$ with $c_i \in B_i$. Without the Chinese remainder
     orthogonality condition $p_j \mid w_i$ for $i \ne j$, the claim does not hold in general.
   - **Counterexample**: Let $r = 2$, $p = (3, 5)$, $w = (5, 1)$, $B_1 = \{1, 2\}$,
     $B_2 = \{1, 2, 3, 4\}$, $\varepsilon = 37/100$, and $n = 3$. Then $\gcd(5, 3) = \gcd(1, 5) = 1$,
     $(c_1, c_2) \mapsto 5 c_1 + c_2 \bmod 15$ is surjective on $\{1, 2, 3\} \times \{1, \dots, 5\}$,
     $|B_1| = 2 \ge \frac{63}{100} \cdot 3$, $|B_2| = 4 \ge \frac{63}{100} \cdot 5$, and
     $\frac{37}{100}(3 + 5) = 2.96 < 3 \le \min(3, 5)$, yet
     $\{(5 c_1 + c_2) \bmod 15 \mid c_1 \in B_1, c_2 \in B_2\} = \{6, 7, 8, 9, 11, 12, 13, 14\}$,
     which is disjoint from $\{0, 1, 2\}$. This counterexample is formalized in
     `not_unrestrictedCombinationClaim` (`Papers/arxiv_2410_09138/CrtApproximation.lean`).
   - **Formalization**: Adding the Chinese remainder divisibility hypothesis
     $\forall i \ne j,\, p_j \mid w_i$ (satisfied by the CRT weights constructed in
     `exists_crt_weights_for_primes`) restores the conclusion; the amended theorem is proved in
     `crt_combination_in_interval` (`Papers/arxiv_2410_09138/CrtApproximation.lean`).

## Source & Attribution

- **Title**: *Resolution of an Erdős' problem on least common multiples*
- **Author**: Stijn Cambie
- **arXiv Identifier & Version**: `arXiv:2410.09138v1` (`https://arxiv.org/abs/2410.09138`)
- **Copyright**: Copyright (c) 2024 the author(s)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  `https://creativecommons.org/licenses/by/4.0/`, legalcode at
  `https://creativecommons.org/licenses/by/4.0/legalcode`), provided without warranties as set
  forth in the legalcode.
- **Adaptation Notice**: This Lean 4 formalization is an adapted work translating the
  mathematical definitions, examples, lemmas, propositions, and theorems of `arXiv:2410.09138v1`
  into Lean 4. No endorsement by the original author is implied.

## Scope

All declarations in `Papers.arxiv_2410_09138` are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Unconditional main results**: Theorem 1 (`resolution_erdos_consecutive_lcm`) and the
  affirmative resolution of Erdős' 1979 question (`infinitely_many_consecutive_lcm_reversals`),
  established using the rational Prime Number Theorem from
  `PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes`.
- **Open conjecture & sieve-style CRT question**: Conjecture 2
  (`StrongerConsecutiveLcmConjecture`) and Question 3 (`SieveStyleCrtDensityQuestion`) are
  defined as explicit `Prop` predicates, and Subsection 2.1 proves the conditional implication
  `SieveStyleCrtDensityQuestion → StrongerConsecutiveLcmConjecture`
  (`strongerConsecutiveLcmConjecture_of_sieveStyleCrtDensityQuestion`).

## Module Structure

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (lines 99–152) | `Papers/arxiv_2410_09138/IntroExamples.lean` | `consecLcm`, `StrongerConsecutiveLcmConjecture`, `SieveStyleCrtDensityQuestion`, `consecLcm_two_strictMono`, `consecLcm_three_odd_and_even`, `consecLcm_seven_chain`, `consecLcm_large_example`, `consecLcm_minimal_examples` |
| Section 2, Claim 5 (lines 215–236) & Subsection 2.1 valuation bound (lines 265–272) | `Papers/arxiv_2410_09138/ValuationIdentity.lean` | `smallPrimePowProd`, `prod_consecLcm_identity`, `prod_consecLcm_sieve_ineq` |
| Section 2, Claim 4 (lines 183–213) | `Papers/arxiv_2410_09138/CrtApproximation.lean` | `not_unrestrictedCombinationClaim`, `crt_combination_in_interval`, `exists_crt_upper_in_interval`, `exists_crt_lower_in_interval` |
| Section 2, Theorem 1 (lines 120–130, 200–214, 238–243) | `Papers/arxiv_2410_09138/MainTheorem.lean` | `tendsto_card_primes_Ioc_mul_div`, `eventually_exists_two_primes_half`, `eventually_exists_three_primes_top`, `resolution_erdos_consecutive_lcm`, `infinitely_many_consecutive_lcm_reversals` |
| Subsection 2.1 (lines 246–284) | `Papers/arxiv_2410_09138/ConditionalConjecture.lean` | `strongerConsecutiveLcmConjecture_of_sieveStyleCrtDensityQuestion` |
| Root export | `Papers/arxiv_2410_09138.lean` | Re-exports all five submodules |
