# New Harmonic Number Series (`arXiv:2411.11849v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below refer to the compiled LaTeX source of Kunle Adegoke and Robert Frontczak, *New harmonic number series*, `arXiv:2411.11849v1` (`main.tex`, lines 1–753).

### 1. Domain of Convergence in Complex Reciprocal Binomial Series Identities

- **Source location (`arXiv:2411.11849v1`)**:
  - `Eq. (1)` (line 102), `Theorem 1` (line 168), `Theorem 3` (`Eq. (19)`, line 259), `Theorem 5` (`Eq. (26)`, line 299), `Lemma 3` (`Eq. (30)`, line 335), `Theorem 7` (`Eq. (35)`, line 382), `Theorem 9` (`Eq. (43)`, line 437), and auxiliary `Eq. (48)` (line 474) and `Eq. (65)` (line 596).
  - `Lemma 4` (`Eq. (47)`, line 465), `Theorem 11` (`Eq. (54)`, line 511), and `Theorem 13` (`Eq. (61)`, line 563).
  - `Lemma 5` (`Eq. (64)`, line 581), `Theorem 15` (`Eq. (70)`, line 622), and `Theorem 17` (`Eq. (76)`, line 667).
- **Note**: Each identity is stated for all $z \in \mathbb{C} \setminus \mathbb{Z}^-$. However, since $\binom{n + z}{n} \sim n^z / \Gamma(z + 1)$ as $n \to \infty$, the general term decays like $n^{-(\mathrm{Re}(z) + 2)}$ for the inverse-square and two-factor identities (`Eq. (1)`, `Theorem 1`, `Theorem 3`, `Theorem 5`, `Lemma 3`, `Theorem 7`, `Theorem 9`, `Eq. (48)`, `Eq. (65)`), like $n^{-(\mathrm{Re}(z) + 3)}$ for the three-factor identities (`Lemma 4`, `Theorem 11`, `Theorem 13`), and like $n^{-(\mathrm{Re}(z) + 4)}$ for the four-factor identities (`Lemma 5`, `Theorem 15`, `Theorem 17`). Consequently, the series converge absolutely on the respective open right half-planes $\mathrm{Re}(z) > -1$, $\mathrm{Re}(z) > -2$ ($z \ne -1$), and $\mathrm{Re}(z) > -3$ ($z \notin \{-1, -2\}$), and diverge outside them; in particular, on the boundary lines $\mathrm{Re}(z) = -1, -2, -3$ (and in the adjacent unit strips to their left), the general terms still tend to zero while the series diverge.
- **Counterexamples (`Papers/arxiv_2411_11849/ErrataCounterexamples.lean`)**:
  - At $z = -3/2 \in \mathbb{C} \setminus \mathbb{Z}^-$, $\binom{n - 3/2}{n} = \frac{(-1/2)(1/2)\cdots(n - 3/2)}{n!} = -\frac{\binom{2n}{n}}{2^{2n}(2n - 1)}$, so the $n$-th term of `Eq. (1)` / `Theorem 1` has magnitude $\frac{2^{2n}(2n - 1)}{n^2 \binom{2n}{n}} \sim \frac{2\sqrt{\pi}}{n^{1/2}}$, which is not summable (`not_summable_one_div_sq_mul_gammaChoose_neg_three_halves`).
  - Similarly, at $z = -5/2 \in \mathbb{C} \setminus \mathbb{Z}^-$, the general term of `Lemma 4` (`Eq. (47)`) has magnitude asymptotic to $\frac{4\sqrt{\pi}}{3\,n^{1/2}}$ (`not_summable_threeFactor_neg_five_halves`), and at $z = -7/2 \in \mathbb{C} \setminus \mathbb{Z}^-$, the general term of `Lemma 5` (`Eq. (64)`) has magnitude asymptotic to $\frac{8\sqrt{\pi}}{15\,n^{1/2}}$ (`not_summable_fourFactor_neg_seven_halves`).
- **Sharp repaired domains**:
  - `Eq. (1)` / `Theorem 1`, `Theorem 3`, `Theorem 5`, `Lemma 3` (`Eq. (30)`), `Theorem 7`, `Theorem 9`, `Eq. (48)`, and `Eq. (65)` hold on $\mathrm{Re}(z) > -1$ (`MainIdentity.lean`, `InverseSquareSeries.lean`, `TwoFactorSeries.lean`, `ThreeFactorSeries.lean`, `FourFactorSeries.lean`).
  - `Lemma 4` (`Eq. (47)`), `Theorem 11`, and `Theorem 13` hold on $\mathrm{Re}(z) > -2$ with $z \ne -1$ (`ThreeFactorSeries.lean`).
  - `Lemma 5` (`Eq. (64)`), `Theorem 15`, and `Theorem 17` hold on $\mathrm{Re}(z) > -3$ with $z \notin \{-1, -2\}$ (`FourFactorSeries.lean`).

### 2. Missing Factor $1/\pi$ and Implicit Integer-Order Hypotheses in Lemma 2

- **Source location (`arXiv:2411.11849v1`)**: `Lemma 2` (`Eqs. (10)–(15)`, lines 211–221).
- **Note**:
  1. `Eq. (12)` (line 216) states that for integers $u$ and $v$,
     $$\binom{u}{1/2 - v} = \frac{(-1)^{v - 1}}{v}\binom{u + v}{v}^{-1}\binom{2(u + v)}{u + v}^{-1}\binom{2(v - 1)}{v - 1}2^{2u + 2},$$
     omitting a factor of $1/\pi$ on the right-hand side (which arises from $\Gamma(1/2 + v)\Gamma(1/2 - v) = (-1)^v \pi$ in the reflection identity).
  2. `Eqs. (10)–(15)` (lines 214–219) omit the implicit nonnegativity and ordering hypotheses $0 \le v \le u$ (`Eqs. (10)` and `(13)`), $0 \le u$ (`Eqs. (11)` and `(15)`), $0 \le u$ and $1 \le v$ (`Eq. (12)`), and $0 \le u < v$ (`Eq. (14)`) needed so that the ordinary integer binomial coefficients $\binom{u}{v}$, $\binom{2(u-v)}{u-v}$, $\binom{2u}{u}$, and $\binom{2(v-u-1)}{v-u-1}$ are non-vanishing and match the Gamma-function ratio.
- **Counterexample (`Papers/arxiv_2411_11849/ErrataCounterexamples.lean`)**: At $u = 0, v = 1$, $\binom{0}{1/2 - 1} = \binom{0}{-1/2} = \frac{\Gamma(1)}{\Gamma(1/2)\Gamma(3/2)} = \frac{2}{\pi} \ne 2$ (`gammaChoose_zero_half_sub_one_ne_two`).
- **Amended statement (`Papers/arxiv_2411_11849/BinomialIdentities.lean`)**: For all $u \in \mathbb{N}$ and $v \in \mathbb{N}$ with $1 \le v$,
  $$\binom{u}{1/2 - v} = \frac{(-1)^{v - 1}}{v\pi}\binom{u + v}{v}^{-1}\binom{2(u + v)}{u + v}^{-1}\binom{2(v - 1)}{v - 1}2^{2u + 2}$$
  (`gammaChoose_natCast_half_sub`), together with explicit integer-order bounds in `gammaChoose_natCast_sub_half`, `gammaChoose_natCast_one_half`, `gammaChoose_natCast_add_half_of_le`, `gammaChoose_natCast_add_half_of_lt`, and `gammaChoose_neg_three_halves`.

### 3. Exponent Typo in the Second Specialization of Theorem 5

- **Source location (`arXiv:2411.11849v1`)**: `Theorem 5`, second specialization (`Eq. (28)`, line 306).
- **Note**: `Eq. (28)` (line 306) states
  $$\sum_{n = 1}^\infty \frac{1}{n^2}\frac{2^{2n}}{\binom{2n}{n}}\left(O_n^2 + O_n^{(2)}\right) = \frac{\pi^2}{4}.$$
  Setting $z = -1/2$ in `Theorem 5` (`Eq. (26)`, line 301), using $H_{n - 1/2} - H_{-1/2} = 2 O_n$, $H_{n - 1/2}^{(2)} - H_{-1/2}^{(2)} = 4 O_n^{(2)}$, $\binom{n - 1/2}{-1/2} = 2^{-2n}\binom{2n}{n}$, and $H_{-1/2}^{(4)} = -14\zeta(4)$, gives $6(\zeta(4) - (-14\zeta(4))) = 90\zeta(4) = 90 \cdot \frac{\pi^4}{90} = \pi^4$, so dividing by $4$ yields $\frac{\pi^4}{4}$ rather than $\frac{\pi^2}{4}$.
- **Counterexample (`Papers/arxiv_2411_11849/ErrataCounterexamples.lean`)**: Even the $n = 1$ term equals $\frac{2^2}{1^2 \binom{2}{1}}(1^2 + 1) = 4 > \frac{\pi^2}{4}$ (`tsum_theorem5_half_ne_pi_sq_div_four`).
- **Amended statement (`Papers/arxiv_2411_11849/InverseSquareSeries.lean`)**:
  $$\sum_{n = 1}^\infty \frac{2^{2n}}{n^2 \binom{2n}{n}}\left(O_n^2 + O_n^{(2)}\right) = \frac{\pi^4}{4}$$
  (`hasSum_two_pow_div_sq_mul_centralBinom_mul_oddHarmonic_sq_add_oddHarmonicTwo` and `tsum_two_pow_div_sq_mul_centralBinom_mul_oddHarmonic_sq_add_oddHarmonicTwo`).

## Source & Attribution

- **Title**: *New harmonic number series*
- **Author(s)**: Kunle Adegoke, Robert Frontczak
- **Copyright**: Copyright © 2024 Kunle Adegoke, Robert Frontczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11849 (`arXiv:2411.11849`, version `arXiv:2411.11849v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers all definitions, preliminary lemmas, theorems, corollaries, and remarks in the compiled text of `arXiv:2411.11849v1` (`main.tex`, lines 1–753), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Introduction)**: Generalized complex harmonic numbers $H_\alpha^{(m)}$, odd harmonic numbers $O_\alpha^{(m)}$, their recurrence relations, the digamma/polygamma connections $H_\alpha = \psi(\alpha + 1) + \gamma$ (`Eq. (3)`) and $H_z^{(r)} = \zeta(r) + \frac{(-1)^{r-1}}{(r-1)!}\psi^{(r-1)}(z+1)$, the Riemann zeta and Dirichlet eta series representations, and the Guillera–Sondow–Boyadzhiev forward-difference expansion of $\psi(z)$ (`Eq. (2)`).
- **Section 2 (Proof of Identity (1))**: Term-by-term complex differentiation of the Guillera–Sondow–Boyadzhiev series on $\mathrm{Re}(z) > 0$ combined with Frisch's alternating binomial identity to establish `Theorem 1` (proving `Eq. (1)`) on its exact open half-plane of convergence $\mathrm{Re}(z) > -1$.
- **Section 3 (Required Identities)**: Rockett's finite inverse-binomial summation formula (`Eq. (4)`), `Lemma 1` (`Eqs. (5)–(9)`) evaluating half-integer harmonic numbers in terms of odd harmonic numbers and zeta values, and `Lemma 2` (`Eqs. (10)–(15)`) expressing half-integer generalized binomial coefficients via central binomial coefficients.
- **Section 4 (Results)**:
  - *Inverse-square series*: `Theorem 2` (`Eqs. (16)–(17)`), `Theorem 3` (`Eqs. (19)–(22)`), `Corollary 4` (`Eq. (25)`), `Theorem 5` (`Eqs. (26)–(28)`), and the remark following `Theorem 5` (`Eq. (29)`, recovering the Borwein–Borwein quadratic Euler sum $\sum_{n=1}^\infty H_n^2 / n^2 = \frac{17}{4}\zeta(4)$).
  - *Two-factor denominator series*: `Lemma 3` (`Eq. (30)`), `Theorem 6` (`Eqs. (31)–(34)`), `Theorem 7` (`Eqs. (35)–(37)`), the remarks following `Lemma 3` and `Theorem 7` (`Eq. (39)`), `Corollary 8` (`Eqs. (40)–(42)`), `Theorem 9` (`Eqs. (43)–(45)`), and the remark following `Theorem 9` (`Eq. (46)`).
  - *Three-factor denominator series*: `Lemma 4` (`Eq. (47)`), auxiliary `Eq. (48)`, `Theorem 10` (`Eqs. (50)–(53)`), `Theorem 11` (`Eqs. (54)–(56)`), `Theorem 12` (`Eqs. (58)–(60)`), and `Theorem 13` (`Eqs. (61)–(63)`) on the exact domain $\mathrm{Re}(z) > -2$ with $z \ne -1$.
  - *Four-factor denominator series*: `Lemma 5` (`Eq. (64)`), auxiliary `Eq. (65)`, `Theorem 14` (`Eqs. (66)–(69)`), `Theorem 15` (`Eqs. (70)–(71)`), `Theorem 16` (`Eqs. (73)–(75)`), and `Theorem 17` (`Eqs. (76)–(78)`) on the exact domain $\mathrm{Re}(z) > -3$ with $z \notin \{-1, -2\}$.

Three statement discrepancies in `arXiv:2411.11849v1` (half-plane convergence domains for complex series identities, a missing factor $1/\pi$ and integer-order bounds in `Lemma 2`, and an exponent typo $\pi^2/4$ vs. $\pi^4/4$ in the second specialization of `Theorem 5`) are amended in the main theorems and accompanied by compiling Lean counterexamples in `Papers/arxiv_2411_11849/ErrataCounterexamples.lean` and `## Formalization Notes`.

## Module Structure

| Module | Compiled Source Section | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2411_11849/ComplexHarmonic.lean` | Section 1 | Complex generalized/odd harmonic numbers $H_z^{(m)}, O_z^{(m)}$ ($m \in \mathbb{C}$), digamma/polygamma identities (`Eq. (3)`), analyticity/derivatives, and Riemann zeta / Dirichlet eta formulas |
| `Papers/arxiv_2411_11849/HalfIntegerHarmonic.lean` | Sections 3–4 | `Lemma 1` (`Eqs. (5)–(9)`), finite weighted $H_z^{(2)}$ sums, and stuffle/diagonal Euler-sum relations (remarks following `Theorems 5` and `9`, `Eqs. (29)` and `(46)`) |
| `Papers/arxiv_2411_11849/BinomialIdentities.lean` | Sections 2–3 | Generalized binomial coefficient $\binom{u}{v}$ via $\Gamma$, `Lemma 2` (`Eqs. (10)–(15)`), Rockett's identity (`Eq. (4)`), and Frisch's identity |
| `Papers/arxiv_2411_11849/DigammaForwardDiff.lean` | Sections 1–2 | Guillera–Sondow–Boyadzhiev forward-difference expansion of $\psi(z)$ (`Eq. (2)`) and its term-by-term trigamma derivative $\psi^{(1)}(z)$ on $\mathrm{Re}(z) > 0$ |
| `Papers/arxiv_2411_11849/MainIdentity.lean` | Sections 1–2 | `Theorem 1` (proving `Eq. (1)`) on $\mathrm{Re}(z) > -1$ and uniform-ball analytic differentiation engine for reciprocal binomial series |
| `Papers/arxiv_2411_11849/InverseSquareSeries.lean` | Section 4 | `Theorems 2`, `3`, and `5`, `Corollary 4`, and the remark following `Theorem 5` (`Eq. (29)`) |
| `Papers/arxiv_2411_11849/TwoFactorSeries.lean` | Section 4 | `Lemma 3` (`Eq. (30)`), `Theorems 6`, `7`, and `9`, `Corollary 8`, and the remarks following `Lemma 3`, `Theorem 7`, and `Theorem 9` |
| `Papers/arxiv_2411_11849/ThreeFactorSeries.lean` | Section 4 | `Lemma 4` (`Eq. (47)`), `Eq. (48)`, and `Theorems 10–13` on $\mathrm{Re}(z) > -2$, $z \ne -1$ |
| `Papers/arxiv_2411_11849/FourFactorSeries.lean` | Section 4 | `Lemma 5` (`Eq. (64)`), `Eq. (65)`, and `Theorems 14–17` on $\mathrm{Re}(z) > -3$, $z \notin \{-1, -2\}$ |
| `Papers/arxiv_2411_11849/ErrataCounterexamples.lean` | Sections 1–4 | Compiling Lean counterexamples for the three source statement discrepancies documented in `## Formalization Notes` |
