# Introduction to Martingales (`arXiv:2407.11914v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Rohan Shah**, *"Introduction to Martingales"* (compiled LaTeX title
*"Martingales"*, `arXiv:2407.11914v1`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing
Rohan Shah, *"Introduction to Martingales"* (compiled title *"Martingales"*, `arXiv:2407.11914v1`,
`main.tex`).

### 1. Theorem 5.19 (`main.tex`, lines 598–606): limit random variable $M_\infty$ written as $M_0$

- **Source location**: `main.tex`, Section 5, Theorem 5.19,
  line 599 (`arXiv:2407.11914v1`).
- **Note**: Line 599 states:
  > *"An $L^2$-martingale $M_n$ is bounded in $L^2$ if. $\sum_{k=1}^{\infty} \mathbb{E}(M_k - M_{k-1})^2 < \infty$. In this case, $M_n \rightarrow M_0$ almost surely in $L^2$."*
  Here $M_0$ in "$M_n \rightarrow M_0$" is a typographical slip for the terminal limit random
  variable $M_\infty := \lim_{n \to \infty} M_n$. Indeed, lines 604–605 of the paper's own proof
  explicitly conclude almost-sure convergence $M_n \to M_\infty$ (via Doob's forward convergence
  theorem) and establish mean-square convergence to $M_\infty$ via
  $\mathbb{E}[(M_\infty - M_n)^2] \le \sum_{k=n+1}^\infty \mathbb{E}[(M_k - M_{k-1})^2] \to 0$.
  Whenever $M$ has at least one nonzero increment, $M_\infty$ need not equal the initial value
  $M_0$: for the one-step fair-coin martingale on `Bool` under the fair Bernoulli measure ($M_0 = 0$
  and $M_n \in \{-1, +1\}$ for all $n \ge 1$), every hypothesis holds with
  $\sum_{k=0}^\infty \mathbb{E}[(M_{k+1} - M_k)^2] = 1 < \infty$, yet $\lvert M_n(\omega) - M_0(\omega)\rvert = 1$
  for every $n \ge 1$ and $\omega$, so $(M_n)$ converges neither almost surely nor in $L^2$ to
  $M_0$.
- **Lean counterexample**:
  `Papers.arxiv_2407_11914.exists_l2_martingale_summable_increment_sq_not_tendsto_zero_val` in
  `Papers/arxiv_2407_11914/ConvergenceL2.lean`.
- **Amended Lean statements**:
  `Papers.arxiv_2407_11914.Martingale.bddAbove_eLpNorm_two_iff_summable_increment_sq` and
  `Papers.arxiv_2407_11914.Martingale.l2_convergence_of_summable_increment_sq` in
  `Papers/arxiv_2407_11914/ConvergenceL2.lean`, proving equivalence between $L^2$-boundedness and
  $\sum_{k=0}^\infty \mathbb{E}[(M_{k+1} - M_k)^2] < \infty$, almost-sure and $L^2$ convergence of
  $M_n$ to `ℱ.limitProcess M μ`, and the exact tail-variance identity
  $\mathbb{E}[(M_\infty - M_n)^2] = \sum_{k=0}^\infty \mathbb{E}[(M_{n+k+1} - M_{n+k})^2]$.

### 2. Theorem 5.12 (`main.tex`, lines 549–554): literal "$T$ is infinite almost surely" phrasing

- **Source location**: `main.tex`, Section 5, Theorem 5.12,
  line 552 (`arXiv:2407.11914v1`).
- **Note**: Line 552 states the three-branch hypothesis as:
  *"T is bounded OR X is bounded and T is infinite almost surely OR $\mathbb{E}[T] < \infty$ and $|X_n - X_{n-1}| \le k$"*.
  In the bounded-$X$ branch, Doob's optional stopping inequality holds for any stopping time $T : \Omega \to \mathbb{N} \cup \{\infty\}$ (with $X_\infty := \lim_{n \to \infty} X_n$ when $T = \infty$), without requiring $T$ to be infinite almost surely (nor finite almost surely when interpreted via `stoppedValueAtTop`).
- **Lean statements** (`Papers/arxiv_2407_11914/MartingaleStopping.lean`):
  - `Papers.arxiv_2407_11914.Supermartingale.doob_optional_stopping` mirrors the literal three-branch condition (valid for `stoppedValueAtTop`).
  - `Papers.arxiv_2407_11914.Supermartingale.doob_optional_stopping_general` and `Papers.arxiv_2407_11914.Martingale.doob_optional_stopping_general` strictly generalize it by dropping any finiteness/infiniteness hypothesis on $T$ in the bounded-process branch.
  - `Papers.arxiv_2407_11914.Supermartingale.doob_optional_stopping_stoppedValue` and `Papers.arxiv_2407_11914.Martingale.doob_optional_stopping_stoppedValue` cover the almost-surely finite stopping-time form (`T < ∞` a.s.) for `stoppedValue X T`.

## Source & Attribution

- **Title**: Introduction to Martingales (*Martingales* in compiled `main.tex`)
- **Author**: Rohan Shah
- **Source**: https://arxiv.org/abs/2407.11914 (`arXiv:2407.11914v1`, submitted 2024-07-16; `math.PR`)
- **Public-Domain Dedication**: Dedicated to the public domain by the author under the
  **CC0 1.0 Universal (CC0 1.0) Public Domain Dedication**
  (https://creativecommons.org/publicdomain/zero/1.0/; legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Disclaimer of Warranties**: The source work is provided "as-is", without warranties of any
  kind, as set forth in Section 4(b) of the CC0 1.0 Universal legal code
  (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2407.11914.lean` and
  `Papers/arxiv-2407.11914/*.lean`) and companion documentation (`README.md`) are
  an AI-generated formalization adapted from `arXiv:2407.11914v1`. No endorsement by or affiliation
  with the original author is implied.

## Mathematical Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, and worked examples in
Sections 1–5 of `arXiv:2407.11914v1` (`main.tex`, lines 174–607) are
formalized and proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero external megatheorem axioms or conditional conjecture hypotheses. Section 6 (*Applications
in Finance*, lines 608–609) is a single paragraph of informal narrative commentary on doubling stock
strategies containing no mathematical definitions or theorem statements.

One typographical statement discrepancy in Theorem 5.19 (`main.tex` line 599, writing $M_n \to M_0$
in place of $M_n \to M_\infty$) is documented with a compiling counterexample and repaired
convergence theorem in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`main.tex`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 2 (*Probability and Measure Theory*, lines 191–253) & Section 3 (*Lebesgue Integration*, lines 254–336) | `Papers/arxiv-2407.11914/MeasureIntegration.lean` | $\sigma$-algebra rules, generated $\sigma$-algebras $\sigma(M)$ and the explicit 8-set $\sigma$-algebra on `Fin 4` generated by `{{0}, {1}}`, finite disjoint additivity on set rings (`AddContent`) and measures, countable additivity, probability spaces, Borel random variables and pushforward laws (`randomVarDist`), 4-case indicator preimage formula and measurability characterization (Theorem 3.2), simple-function indicator-sum integrals, linearity/monotonicity/countable additivity of Lebesgue and Bochner integrals, and the monotone simple-function approximation theorem (Theorem 3.4). |
| Section 4 (*Conditional Expectation*, lines 337–435) | `Papers/arxiv-2407.11914/ConditionalExpectation.lean` | Finite indicator-sum characterization of simple random variables (Definition 4.1), dominated and monotone pointwise approximation of real random variables by simple functions (Theorems 4.2–4.3), three-stage Lebesgue expectation construction and divergence of positive/negative parts for nondegenerate Cauchy laws (Definitions 4.4–4.6), Kolmogorov's existence and almost-sure uniqueness theorem for conditional expectations together with its signed Radon–Nikodym representation (Theorem 4.7), and both directions of the conditional expectation tower property (Definition 4.8). |
| Section 1 (Definition 1.1, lines 184–189) & Section 5 Part 1 (*Martingales*, lines 436–559) | `Papers/arxiv-2407.11914/MartingaleStopping.lean` | Filtrations, adaptation, and one-step discrete characterizations of martingales, supermartingales, and submartingales (Definitions 1.1, 5.1–5.3); the infinite-horizon fair-coin game on `ℕ → Bool` under `Measure.infinitePi` (`martingale_coinTossWinnings`); geometric tail decay and finite expectation $\mathbb{E}[T] \le N / \varepsilon < \infty$ under uniform conditional stopping bounds (Lemma 5.5); bounded and $L^2$ predictable martingale transforms (Theorem 5.7, Remark 5.8); stopped supermartingales and constant martingale expectation (Theorem 5.9, Remarks 5.10–5.11); and Doob's optional stopping theorem across bounded times, uniformly bounded processes, and integrable stopping times with bounded increments (Theorem 5.12). |
| Section 5 Part 2 (*Martingales*, lines 560–607) | `Papers/arxiv-2407.11914/ConvergenceL2.lean` | Real $L^p$ membership, norm formula $(\mathbb{E}[\lvert X\rvert^p])^{1/p}$, and $L^p$-boundedness equivalences (Definitions 5.13–5.14); Doob's upcrossing inequality $(b - a)\mathbb{E}[U_N[a,b]] \le \mathbb{E}[(X_N - a)^-]$ for supermartingales and $\mathbb{P}(U_\infty[a,b] = \infty) = 0$ (Lemma 5.15, Corollary 5.16); Doob's forward convergence theorem and automatic $L^1$-boundedness of nonnegative supermartingales (Theorem 5.17, Remark 5.18); $L^2$-martingale increment orthogonality; and the Pythagorean identity, $L^2$-boundedness criterion, almost-sure and $L^2$ convergence to $M_\infty$ with tail-variance identity, and counterexample refuting convergence to $M_0$ (Theorem 5.19). |
| Umbrella re-export | `Papers/arxiv-2407.11914.lean` | Publicly imports and re-exports all four modules under `'Papers.arxiv_2407_11914'`. |
