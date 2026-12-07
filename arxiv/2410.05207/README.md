# New Formulas Involving Bernoulli and Stirling Numbers of Both Kinds

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *New formulas involving Bernoulli and Stirling numbers of both kinds*
- **Author(s)**: Bakir Farhi
- **Copyright**: Copyright © 2024 Bakir Farhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.05207 (`arXiv:2410.05207v2`, submitted 2024-10-07); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory provides a complete formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Bakir Farhi, *New Formulas Involving Bernoulli and Stirling
Numbers of Both Kinds* (`arXiv:2410.05207`). No external axioms or conditional conjectures are
assumed.

All definitions, lemmas, propositions, theorems, corollaries, remarks, and explicit specializations
across Sections 1 and 2 are proved inside `namespace Papers.arxiv_2410_05207` using Mathlib and
project carriers for Bernoulli numbers (`_root_.bernoulli`), Bernoulli polynomials
(`Polynomial.bernoulli`), unsigned and signed Stirling numbers of the first kind
(`Nat.stirlingFirst`, `Nat.signedStirlingFirst`), Stirling numbers of the second kind
(`Nat.stirlingSecond`), rising and falling Pochhammer polynomials (`ascPochhammer`,
`descPochhammer`), formal power series (`PowerSeries`), polynomial difference and antiderivative
operators (`Polynomial.fwdDiffLinearMap`, `Polynomial.antideriv`), and real Bochner interval
integrals (`intervalIntegral`).

The Bernoulli numbers of the second kind $B_n^*$ (`bernoulliSecond`) are defined directly from their
exponential generating series $\frac{t}{\log(1 + t)} = \sum_{n=0}^{\infty} B_n^* \frac{t^n}{n!}$ via
the multiplicative inverse `bernoulliSecondPowerSeries` of $\frac{\log(1 + X)}{X}$
(`PowerSeries.logOverX`), from which both the convergent real Taylor expansion on
$(-1, 1) \setminus \{0\}$ (`hasSum_bernoulliSecond_div_factorial`) and Roman's integral formula
$B_n^* = \int_0^1 x^{\underline{n}} \,\mathrm{d}x$ (`bernoulliSecond_eq_integral_descPochhammer`)
are derived as theorems.

## Section-to-Module Mapping

- **Umbrella**: `Papers/arxiv_2410_05207.lean` (`Papers.arxiv_2410_05207`)
- **Section 1 — Introduction and Notation**:
  `Papers/arxiv_2410_05207/Preliminaries.lean`
  - Falling and rising Pochhammer polynomial expansions, Stirling recurrences and orthogonality
    relations, and rising-factorial absolute-value identities (`\label{eq1}`–`\label{eq6}`).
  - Exponential generating series and integral representation of the Bernoulli numbers of the second
    kind $B_n^*$, alongside classical Bernoulli generating-series,
    Taylor, and unit-interval integral identities.
  - Translation, forward-difference, and differential operators on polynomial rings, umbral operator
    identities, and antidifference characterizations (`\label{eq9}`–`\label{eq11}`).
- **Section 2 (Part I) — Reciprocal Formulas and First-Kind Bernoulli Sums**:
  `Papers/arxiv_2410_05207/ReciprocalFormulas.lean`
  - Falling-factorial expansion of $B_n(X)$ and expression of $B_n$ in terms of
    $B_k^*$ and $S(n - 1, k - 1)$.
  - Bidirectional Stirling sequence inversion, expression of $B_n^*$ in terms of
    $B_k$ and $s(n - 1, k - 1)$, and Bernoulli-polynomial expansion of
    $X^{\underline{n}}$.
  - Quaintance–Gould–Cereceda mixed Stirling sum for $\frac{1}{n}\binom{n}{k} B_{n - k}$ and its
    unbounded series form (`\label{c2}` and remark), classical Stirling-second-kind formula for
    $B_n$, and unshifted mixed Stirling sum.
  - Closed form for $\sum_{k=0}^n (-1)^k \frac{k!}{k + r} S(n, k)$ and explicit
    specializations for $r = 1, 2, 3$.
- **Section 2 (Part II) — Permuted Stirling Sums and Second-Kind Bernoulli Sums**:
  `Papers/arxiv_2410_05207/SecondKindSums.lean`
  - Dual falling-factorial expansions of $\int_0^X t^{\underline{n - 1}} \,\mathrm{d}t$ and closed form for
    $\sum_{k \le i \le n} \frac{s(n - 1, i - 1) S(i, k)}{i} = \frac{1}{n}\binom{n}{k} B_{n - k}^*$.
  - Telescoping formula for $\sum_{k \le i \le n} \frac{s(n, i) S(i, k)}{i}$, its
    identification with $[t^{n - k}] \frac{t}{(1 + t)\log(1 + t)}$, and specialization to
    $B_n^* = \sum_{i=0}^n \frac{s(n, i)}{i + 1}$.
  - Closed form for $\sum_{k=0}^n \frac{s(n, k)}{k + r} = \sum_{k=0}^{r - 1} \lambda_{r, n, k}
    B_{n + k}^*$, explicit specializations for $r = 1, 2, 3$, $n$-dependence of
    $\lambda_{r, n, k}$, and a concrete non-degenerate joint witness.
