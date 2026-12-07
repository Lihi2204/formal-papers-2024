# A multitype Galton-Watson model for rejuvenating cells

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled text of Serik Sagitov, Lotta Eriksson, and Marija Cvijovic, *A multitype Galton-Watson model for rejuvenating cells*, `arXiv:2402.07111v2` (`template.tex`, lines 48–594).

### 1. Boundary Rounding in Proposition `\ref{prog}` (Section 3, line 228)

- **Source statement**: In Proposition `\ref{prog}` (`arXiv:2402.07111v2`, Section 3, line 228), the endpoints of the nonempty rejuvenation interval $\{i \in \{0, \dots, n\} : d_i < 0\}$ in the $(m, \alpha)$-case are written as
  $$i_1 = \lceil n y_1 \rceil - m, \qquad i_2 = \lfloor n y_2 \rfloor - m,$$
  where $0 < y_1 < y_2 < 1$ are the two roots of $y - y^{1+\alpha} = \frac{m}{(1-p)n}$.
- **Note**: A state $i$ is a rejuvenation state if and only if the expected jump satisfies the *strict* inequality $d_i < 0$, which is equivalent to $y_1 < (i + m)/n < y_2$. Whenever $n y_1$ or $n y_2$ is an exact integer, the corresponding boundary index satisfies $(i + m)/n = y_1$ or $(i + m)/n = y_2$ and hence $d_i = 0$ (not a rejuvenation state), whereas $\lceil n y_1 \rceil - m$ or $\lfloor n y_2 \rfloor - m$ includes that boundary index.
- **Counterexample and amended statement**:
  - For $(n, m, p, \alpha) = (10, 1, 3/8, 1)$, the equation $y - y^2 = \frac{1}{(5/8)\cdot 10} = \frac{4}{25}$ has exact roots $y_1 = 1/5$ and $y_2 = 4/5$, so $n y_1 = 2$ and $n y_2 = 8$ are integers. The formula $\lceil n y_1 \rceil - m$ and $\lfloor n y_2 \rfloor - m$ yields $[1, 7]$, whereas at $i = 1$ and $i = 7$ one has $d_1 = d_7 = 0$ and the true rejuvenation set is $\{2, 3, 4, 5, 6\}$ (`counterexample_integer_roots` in `RejuvenationCurve.lean`; `prop_prog_integer_root_counterexample` in `RejuvenationInterval.lean`).
  - In general, the exact endpoints are $i_1 = \lfloor n y_1 \rfloor + 1 - m$ and $i_2 = \lceil n y_2 \rceil - 1 - m$ (`rejuvStates_eq_Icc`, `prop_prog_interval`), which coincide with $\lceil n y_1 \rceil - m$ and $\lfloor n y_2 \rfloor - m$ whenever neither $n y_1$ nor $n y_2$ is an integer (`rejuvStates_eq_Icc_of_not_int`, `prop_prog_interval_of_not_int`).

### 2. Strict vs. Non-Strict Discrete Endpoint Inequalities in Proposition `\ref{cop}` (Section 3, lines 244–246)

- **Source statement**: In Proposition `\ref{cop}` (`arXiv:2402.07111v2`, Section 3, lines 244–246), the discrete interval endpoints $i_1(p, m, \alpha)$ and $i_2(p, m, \alpha)$ are stated to satisfy strict inequalities
  $$i_1(p, m, \alpha) < i_1(p + \epsilon, m, \alpha) < i_2(p + \epsilon, m, \alpha) < i_2(p, m, \alpha),$$
  $$i_1(p, m, \alpha) < i_1(p, m + 1, \alpha) < i_2(p, m + 1, \alpha) < i_2(p, m, \alpha),$$
  $$i_1(p, m, \alpha + \epsilon) < i_1(p, m, \alpha) < i_2(p, m, \alpha) < i_2(p, m, \alpha + \epsilon)$$
  for $\epsilon > 0$ whenever the intervals are nonempty.
- **Note**: While the expected next age $h_i(p, m, \alpha)$ is strictly monotone (`expectedNextAgeMA_strictMono_p`, `expectedNextAgeMA_strictMono_m`, `expectedNextAgeMA_strictAnti_alpha`) and the continuous real-root intervals $(n y_1 - m, n y_2 - m)$ satisfy strict nested containment (`prop_cop_realRoots`), integer floor/ceiling discretization allows two distinct real endpoints in the same unit interval $(k, k + 1)$ to round to the same integer endpoint (and allows a nonempty rejuvenation interval to be a singleton with $i_1 = i_2$).
- **Counterexample and amended statement**:
  - `prop_cop_counterexample` (`RejuvenationInterval.lean`) exhibits concrete instances where equality holds: for $(n, m, \alpha) = (100, 15, 2)$, perturbing $p = 1/2$ to $p' = 5001/10000$ leaves $[i_1, i_2] = [19, 63]$ unchanged; for $(n, p, \alpha) = (10, 0, 1)$, incrementing $m = 1$ to $m = 2$ changes $[1, 7]$ to $[1, 5]$ with $i_1(1) = 1 = i_1(2)$ (and at $p = 3/16, m = 2$ gives the singleton $[3, 3]$ with $i_1 = i_2 = 3$); and for $(n, m, p) = (10, 1, 0)$, increasing $\alpha = 2$ to $\alpha = 3$ leaves $[i_1, i_2] = [1, 8]$ unchanged.
  - The sharp discrete comparative statics hold with non-strict endpoint inequalities (`prop_cop_nonstrict`, `prop_cop`), together with strict upper-endpoint decrease $i_2(p, m + 1, \alpha) < i_2(p, m, \alpha)$ and strict real-root containment (`prop_cop_realRoots`).

### 3. Matrix-Transpose Convention in `\eqref{Zt}` (Section 5, line 323) and Entry Positivity in the Proof of Proposition `\ref{linn}` (Section 7, lines 561–563)

- **Source statement**:
  1. In Section 5 (`arXiv:2402.07111v2`, line 323), the expected population vector is written as $\mathrm{E}(\boldsymbol{Z}_t \mid \boldsymbol{Z}_0) = \mathbb{M}^t \boldsymbol{Z}_0^\intercal$, where $M_{ij} = \mathrm{E}(1_{\{\xi_1 = j\}} + 1_{\{\eta_1 = j\}} \mid \xi_0 = i)$.
  2. In the proof of Proposition `\ref{linn}` (`arXiv:2402.07111v2`, Section 7, lines 561–563), the text states that all entries of $\mathbb{\hat M}$ are positive.
- **Note**:
  1. With row index $i$ for parent type and column index $j$ for offspring type, the expectation of the row vector $\boldsymbol{Z}_t$ is $\boldsymbol{Z}_0 \mathbb{M}^t$ (equivalently $(\mathbb{M}^\intercal)^t \boldsymbol{Z}_0^\intercal$ in column form). Right-multiplying $\mathbb{M}^t$ by $\boldsymbol{Z}_0^\intercal$ transposes $\mathbb{M}$ and disagrees whenever $\mathbb{M}$ is asymmetric.
  2. In the $(m, \alpha)$-case, $M_{ij} = 0$ whenever $j > i + m$, so $\mathbb{\hat M}$ has zero entries in the upper-right triangle whenever $2m + 1 < n$.
- **Counterexample and amended statement**:
  - For $(n, m, p, \alpha) = (3, 1, 1/2, 2)$ and $\boldsymbol{Z}_0 = (1, 0, 0)$, $\mathrm{E}[Z_1(1)] = M_{01} = 1$, whereas $(\mathbb{M}\boldsymbol{Z}_0^\intercal)_1 = M_{10} = 5/18$ (`counterexample_expectedPopulationSize_transpose` in `BranchingMatrix.lean`). The exact expectation identity $\mathrm{E}[Z_t(j)] = (\boldsymbol{Z}_0 \mathbb{M}^t)_j$ is proved in `expectedPopulationSize_eq_pow`.
  - For $(n, m, p, \alpha) = (100, 15, 1/2, 2)$, $\mathbb{\hat M}_{0, 84} = 0$ (`example_hatMeanMatrixMA_not_pos` in `PerronGrowth.lean`), but $\mathbb{\hat M}$ is primitive (`hatMeanMatrixMA_isPrimitive`), so all conclusions of Proposition `\ref{linn}` hold (`prop_linn_exists`, `prop_linn`).

### 4. Non-Monotonicity of Average Biological Age for Large $\alpha$ in Proposition `\ref{aou}` (Section 6, lines 425–427)

- **Source statement**: In Proposition `\ref{aou}` (`arXiv:2402.07111v2`, Section 6, lines 425–427), the paper states that for a fixed triplet $(n, m, p)$, the average biological age $a = a(\alpha)$ satisfies $a(\alpha) > a(\alpha + \epsilon)$ for any $\epsilon > 0$. (In the preceding paragraph, line 413 also writes "larger values of $a$" where the proposition states decreasing behavior.)
- **Note**: While $a(\alpha)$ decreases with $\alpha$ for $(n, m) = (2, 1)$ and for moderate values of $\alpha$ in typical regimes, as $\alpha \to \infty$ the non-division probability $(k / n)^\alpha$ decays slowest at the boundary age $k = n - 1$. Because non-dividing cells from $i = n - m - 1$ transition to the non-reproducing age $n - 1$ whereas dividing cells produce two surviving offspring, increasing $\alpha$ at large values slightly increases the survival weight of higher ages and causes $a(\alpha)$ to attain a strict interior minimum and then increase toward its $\alpha \to \infty$ limit.
- **Counterexample and amended statement**:
  - For $(n, m, p) = (5, 1, 1/2)$ (in the supercritical regime $r > 1$ at both $\alpha = 13$ and $\alpha = 50$), `counterexample_prop_aou` (`AverageBiologicalAge.lean`) proves $a(13) < 9933/10000 < 99333/100000 < a(50)$, giving a counterexample to $a(\alpha) > a(\alpha + \epsilon)$ for $\alpha = 13$ and $\epsilon = 37$.
  - For $(n, m) = (2, 1)$ and any $0 < p < 1$, the exact closed form $a(\alpha) = 1 / (2 - 2^{-\alpha})$ (`avgBiologicalAge_two_one`) yields strict decrease $a(\alpha + \epsilon) < a(\alpha)$ for all $\alpha > 0$ and $\epsilon > 0$ (`avgBiologicalAge_two_one_strictAnti`).

## Source & Attribution

- **Title**: *A multitype Galton-Watson model for rejuvenating cells*
- **Author(s)**: Serik Sagitov, Lotta Eriksson, Marija Cvijovic
- **Copyright**: Copyright © 2024 Serik Sagitov, Lotta Eriksson, Marija Cvijovic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.07111 (`arXiv:2402.07111v2`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, propositions, worked examples, and proofs in Sections 2–7 of Sagitov, Eriksson, and Cvijovic (`arXiv:2402.07111v2`, `template.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations are isolated inside `namespace Papers.arxiv_2402_07111` and built on canonical probability, Markov-kernel, branching-process, and Perron–Frobenius matrix types.

Where compiled statements in `arXiv:2402.07111v2` require boundary or rounding refinements—specifically integer-root endpoint rounding in Proposition `\ref{prog}`, non-strict discrete endpoint inequalities in Proposition `\ref{cop}`, the matrix-transpose convention in `\eqref{Zt}` and zero entries of $\mathbb{\hat M}$ in Proposition `\ref{linn}`, and large-$\alpha$ non-monotonicity of average biological age in Proposition `\ref{aou}`—the formalization includes compiling counterexamples on genuine carriers alongside sharp amended theorems (see `## Formalization Notes`).

## Module Overview

| Module | Paper Section | Main Formalized Content |
|:--- |:--- |:--- |
| `Papers.arxiv_2402_07111.MarkovChain` | Section 2, Section 3 (`\label{mal}` setup) | Joint mother–daughter step `PMF` and `Kernel`, transition decomposition `p_{ij} = Q_{ij} + R_{ij}(p)` (`prop_MC`), expected next age and rejuvenation characterization (`prop_coro`), and `(m, α)`-case formulas. |
| `Papers.arxiv_2402_07111.RejuvenationCurve` | Section 3 | Real-analytic unimodality of $\varphi_\alpha(y) = y - y^{1+\alpha}$, lower and upper root functions, root monotonicity in $c$ and $\alpha$, integer-point interval characterization, and worked example `(n, m, p, α) = (100, 15, 1/2, 2)` giving `[19, 63]`. |
| `Papers.arxiv_2402_07111.RejuvenationInterval` | Section 3 | Exact discrete rejuvenation interval (`prop_prog`), integer-root boundary counterexample, strict monotonicity of expected next age, and sharp comparative statics for interval endpoints (`prop_cop`, `prop_cop_counterexample`). |
| `Papers.arxiv_2402_07111.BinomialCoupling` | Section 7 (`\label{proof}` coupling lemmas) | Monotone and strictly monotone binomial expectations, symmetric mother–daughter binomial expectation, and common-probability-space simultaneous mother–daughter binomial couplings (`\eqref{p7}`). |
| `Papers.arxiv_2402_07111.ReplicativeLifespan` | Section 4 | Joint `(ξ_t, η_t)` Markov chain path law, path-space replicative lifespan $L = \sum_{t \ge 1} \chi_t$, fundamental-matrix representations (`\eqref{rg}`, `\eqref{rog}`), and strict four-parameter monotonicity (`prop_coup`). |
| `Papers.arxiv_2402_07111.BranchingMatrix` | Section 5 | Multitype Galton–Watson process $\boldsymbol{Z}_t$ via `IsStochasticSubstitutionProcess`, mean offspring matrix `M`, symmetry around `p = 1/2`, expected population formula `E[Z_t] = Z_0 M^t`, and `(m, α)`-case formula (`\eqref{muv}`). |
| `Papers.arxiv_2402_07111.PerronGrowth` | Section 5 | Block decomposition of $\mathbb{M}$, primitivity of $\mathbb{\hat M}$, Perron root bound $r < 2$, eigenvector extension and rank-one projection (`prop_linn`), and growth-rate monotonicity in $m$ and $\alpha$ (`prop_cou`). |
| `Papers.arxiv_2402_07111.AverageBiologicalAge` | Section 6 | Normalized stable biological age distribution $\boldsymbol{v}$, uniqueness and trajectory convergence, average biological age $a = \sum_{i=1}^{n-1} i v_i$, exact closed-form strict monotonicity for `(n, m) = (2, 1)`, and supercritical counterexample to Proposition `\ref{aou}` (`counterexample_prop_aou`). |
