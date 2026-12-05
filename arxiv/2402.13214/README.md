# Application of the Inclusion-Exclusion Principle to Prime Number Subsequences (`arXiv:2402.13214v1`)

## Formalization Notes

The following discrepancies in compiled intermediate steps of Michael P. May, *Application of the Inclusion-Exclusion Principle to Prime Number Subsequences* (`EJPAM_4979.tex`, `arXiv:2402.13214v1`) were identified during formalization, verified with concrete Lean 4 counterexamples in [`Papers/arxiv-2402.13214/Errata.lean`](Papers/arxiv_2402_13214/Errata.lean), and repaired:

1. **Off-by-one from the unit $1$ in Equation (8) (`EJPAM_4979.tex:320–342`, `arXiv:2402.13214v1`)**:
   - **Note**: Section 4 defines $P = \{n \in \mathbb{N} \mid 1 < n \le x \text{ and } p_i \nmid n \text{ for } 1 \le i \le r\}$ (excluding $1$) with cardinality $A(x, r)$, while defining $M_i$ as the multiples of $p_i$ in $\{1, \dots, \lfloor x \rfloor\}$ (which includes $1$). By inclusion-exclusion on $\{1, \dots, \lfloor x \rfloor\}$, the alternating floor sum evaluates to $1 + A(x, r)$ rather than $A(x, r)$.
   - **Counterexample (`erratum_eq8_counterexample_ten`)**: At $x = 10$ and $r = 2$ ($p_1 = 2, p_2 = 3$), $P = \{5, 7\}$ has cardinality $A(10, 2) = 2$, whereas $\lfloor 10 \rfloor - \lfloor 10/2 \rfloor - \lfloor 10/3 \rfloor + \lfloor 10/6 \rfloor = 10 - 5 - 3 + 1 = 3 = A(10, 2) + 1$.
   - **Repair (`one_add_unsiftedCount_eq_inclusion_exclusion`, `erratum_eq8_repaired`)**: $1 + A(x, r) = \sum_{S \subseteq \{1, \dots, r\}} (-1)^{|S|} \lfloor x / \prod_{i \in S} p_i \rfloor$, from which the upper bound $\pi(x) \le r + x \prod_{i=1}^r (1 - 1/p_i) + 2^r$ in Equation (9) still follows immediately.

2. **Intermediate sieve substitution $r = x^{1/(c \ln \ln x)}$ and $r_2 \le \lfloor r/2 \rfloor$ at $r = 3$ (`EJPAM_4979.tex:467–507`, `515–555`, `570`, `587–625`, `arXiv:2402.13214v1`)**:
   - **Note**: While the Legendre sieve inequality $\pi(x) \le r + A(x, r)$ in Section 4 holds unconditionally for all $r \in \mathbb{N}$ (proved as `primeCounting_le_add_unsiftedCount` in `SieveAndDensity.lean`), choosing $p_{r+1} > \sqrt{x}$ is needed so that every composite $\le x$ is divisible by at least one of $p_1, \dots, p_r$ and $P$ contains only primes. Replacing $r$ in Sections 5–7 by the non-integer $x^{1/(c \ln \ln x)}$ ($c \ge 5$) drops below $\pi(\sqrt{x})$, leaving unsifted composites in $P$ and failing to justify the heuristic splitting of Eqs. (14), (16), and (19). In addition, line 570 writes the Hardy–Littlewood twin-prime asymptotic without its factor of $x$ ($\pi_2(x) \sim C / \ln^2 x$ instead of $C x / \ln^2 x$), and at $r = 3$ ($p_3 = 5$) the inequality $r_2 \le \lfloor r/2 \rfloor$ in line 595 fails because $5$ belongs to both twin-prime pairs $(3, 5)$ and $(5, 7)$.
   - **Counterexamples (`erratum_small_r_counterexample_ten`, `erratum_twin_half_counterexample_five`)**: At $x = 10$, $\pi(\lfloor\sqrt{10}\rfloor) = \pi(3) = 2$, whereas sieving by $r = 1$ ($p_1 = 2$) leaves $4$ odd integers $\{3, 5, 7, 9\}$ in $(1, 10]$: the unconditional inequality $\pi(10) = 4 \le 5 = 1 + 4$ holds for all $r \in \mathbb{N}$, but $P$ retains the odd composite $9 = 3^2$; at $r = 3$ ($p_3 = 5$), there are $2$ lower twin primes $\le 5$ ($3$ and $5$) while $\lfloor 3/2 \rfloor = 1$.
   - **Repair (`Asymptotics.lean`)**: All three target asymptotic upper bounds — Equation (15) for $\pi''(x)$ (`exists_primeSubseq2Counting_lt`), Equation (17) for $\pi'(x)$ (`exists_primeSubseq1Counting_lt`), and Equation (20) for $\pi_2(x)$ (`exists_twinPrimeMemberCount_lt`) — as well as the convergence of $\sum_{p'' \in \mathbb{P}''} 1/p''$, divergence of $\sum_{p' \in \mathbb{P}'} 1/p'$, and convergence of $\sum_{p_2 \in \mathbb{P}_2} 1/p_2$ are true and are proved unconditionally in [`Papers/arxiv-2402.13214/Asymptotics.lean`](Papers/arxiv_2402_13214/Asymptotics.lean).

## Source & Attribution

- **Title**: *Application of the Inclusion-Exclusion Principle to Prime Number Subsequences*
- **Author(s)**: Michael P. May
- **Copyright**: Copyright © 2024 Michael P. May (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.13214 (`arXiv:2402.13214v1`); DOI: https://doi.org/10.29020/nybg.ejpam.v17i1.4979; *European Journal of Pure and Applied Mathematics*, 17(1), 42–58 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, intermediate propositions, and main theorems of `arXiv:2402.13214v1` (`EJPAM_4979.tex`) are formalized unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), isolated inside `namespace Papers.arxiv_2402_13214`:

- **Higher-order superprimes and complementary subsequences $\mathbb{P}'$ and $\mathbb{P}''$ (Sections 1 & 3)**: Iterated 1-indexed primes $p^{(k)}_n$, iterative prime-indexing depth, alternating inclusion-exclusion characterizations of $\mathbb{P}'$ (OEIS A333242) and $\mathbb{P}''$ (OEIS A262275), equivalence with the inductive sieving operation on $\mathbb{N}_{\ge 1}$, partition $\mathbb{P} = \mathbb{P}' \sqcup \mathbb{P}''$, prime-subscripting identity $\mathbb{P}'' = \{p_k \mid k \in \mathbb{P}'\}$, infinitude of both subsequences, and counting function inequalities $\pi''(n) \le \pi'(n)$ and $\pi'(n) + \pi''(n) = \pi(n)$.
- **Alternating geometric series, Legendre's inclusion-exclusion sieve, and Euler-product bound (Sections 2, 4 & 5)**: Generating series for $d'(n) = 1/(\ln n + 1)$ and $d''(n) = 1/(\ln n(\ln n + 1))$, Legendre's inclusion-exclusion sieve bound on $\{1 < n \le x\}$, Theorem 1 ($\prod_{p \le x} (1 - 1/p) < 1/\ln x$ for $x \ge 2$), product splitting over $\mathbb{P}'$ and $\mathbb{P}''$, and the ratio identity $j(x) + k(x) = 1$ for $x > 1$.
- **Asymptotic upper bounds and convergence/divergence of reciprocal series (Sections 5, 6, 7 & 8)**: Unconditional proofs of the asymptotic upper bounds for $\pi''(x)$ (Eq. 15), $\pi'(x)$ (Eq. 17), and the twin-prime member counting function $\pi_2(x)$ (Eq. 20), together with convergence of $\sum_{p'' \in \mathbb{P}''} 1/p''$, divergence of $\sum_{p' \in \mathbb{P}'} 1/p'$, Brun's theorem $\sum_{p_2 \in \mathbb{P}_2} 1/p_2 < \infty$, comparison of the upper bounds in Eqs. (15) and (20), and small-range evaluations from Table 3.

## Module Map

- [`Papers/arxiv-2402.13214.lean`](Papers/arxiv_2402_13214/): Umbrella module exporting all formalized results.
- [`Papers/arxiv-2402.13214/Superprimes.lean`](Papers/arxiv_2402_13214/Superprimes.lean): Sections 1 and 3 — higher-order superprimes, $\mathbb{P}'$, $\mathbb{P}''$, alternating-sum and inductive-sieve equivalence, partition and prime-subscripting identities, and counting functions $\pi', \pi''$.
- [`Papers/arxiv-2402.13214/SieveAndDensity.lean`](Papers/arxiv_2402_13214/SieveAndDensity.lean): Sections 2, 4, and the Lemma of Section 5 — alternating geometric series densities, Legendre's inclusion-exclusion sieve, Theorem 1 ($\prod_{p \le x} (1 - 1/p) < 1/\ln x$), and the Lemma $j(x) + k(x) = 1$.
- [`Papers/arxiv-2402.13214/Asymptotics.lean`](Papers/arxiv_2402_13214/Asymptotics.lean): Sections 5–8 — asymptotic upper bounds for $\pi''(x)$, $\pi'(x)$, and $\pi_2(x)$, convergence of $\sum 1/p''$, divergence of $\sum 1/p'$, Brun's theorem $\sum 1/p_2 < \infty$, and small-range comparisons.
- [`Papers/arxiv-2402.13214/Errata.lean`](Papers/arxiv_2402_13214/Errata.lean): Counterexamples and amended statements for the two source discrepancies documented in `## Formalization Notes`.
