# Expander Estimates for Cubes (`arXiv:2409.16795`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Jörg Brüdern and Simon L. Rydin Myerson, *"Expander estimates for cubes"* (`arXiv:2409.16795`).

## Source & Attribution

- **Source paper**: Jörg Brüdern and Simon L. Rydin Myerson, *"Expander estimates for cubes"*, arXiv:2409.16795v2 (`math.NT`), https://arxiv.org/abs/2409.16795v2.
- **Copyright & license**: Original paper copyright (c) 2024–2025 Jörg Brüdern and Simon L. Rydin Myerson, licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). See `SOURCE_LICENSE.txt`.
- **Adapted work**: Mathematical definitions, lemmas, and theorems from `expander-accepted-arxiv.tex` have been translated and machine-checked in Lean 4; no endorsement by the original authors is implied.

## Mathematical Overview

For an integer $k \ge 2$ and a subset $\mathscr{A} \subseteq \mathbb{N}$, define the exponential density

$$\delta(\mathscr{A}) = \sup\Bigl\{\eta \ge 0 : \limsup_{N \to \infty} N^{-\eta} \#(\mathscr{A} \cap [1, N]) > 0\Bigr\}$$

and the shifted $k$-th power sumset

$$\mathscr{B}_k(\mathscr{A}) = \{x^k + a : x \in \mathbb{N},\, x \ge 1,\, a \in \mathscr{A}\}.$$

While elementary second-moment and divisor bounds yield $\delta(\mathscr{B}_k(\mathscr{A})) = \delta(\mathscr{A}) + 1/k$ for $\delta(\mathscr{A}) \le 1/k$ (completely resolving $k = 2$), the cubic problem $k = 3$ requires analytic control over differenced cubic Weyl sums on both major and minor arcs.

Brüdern and Myerson introduce a coprimality-restricted differenced cubic exponential sum

$$F_w(\alpha) = \sum_{1 \le h \le H} \sum_{\substack{P < x \le 2P \\ \gcd(x, h, w) = 1}} e\bigl(\alpha h (3x^2 + 3xh + h^2)\bigr)$$

at $H = \sqrt{P}$ and establish a global Farey major-arc envelope bound uniformly in the auxiliary modulus $w \ge 1$ (**Theorem 1.2**), specialize $w$ to the $P^{1/4}$-primorial $\varpi = \prod_{p \le P^{1/4}} p$ to prune the major arcs down to $q \le P^{3/4}$ (**Theorem 1.3**), and combine this with Hooley's enveloping-sieve second-moment method over prime cubes $p^3 + z$ ($p \in (P, 2P]$, $P = N^{2/5}$) to prove the finite expander lower bound $\Theta(N) \gg_\varepsilon P^{-\varepsilon} \min\{P Z, P^3\}$ (**Theorem 8.2**) and the exponential density expansion (**Theorem 1.1**):

$$\delta(\mathscr{B}_3(\mathscr{A})) \ge \frac{1}{3} + \frac{5}{6}\delta(\mathscr{A}) \quad (\mathscr{A} \ne \emptyset,\ \delta(\mathscr{A}) \le \tfrac{4}{5}), \qquad \delta(\mathscr{B}_3(\mathscr{A})) = 1 \quad (\delta(\mathscr{A}) \ge \tfrac{4}{5}).$$

Applying Theorem 1.1 to the set $\mathscr{C} = \{x^3 + y^3 : x, y \ge 1\}$ of sums of two positive cubes ($\delta(\mathscr{C}) = 2/3$) recovers Vaughan's lower bound $\delta(\mathscr{B}_3(\mathscr{C})) \ge 8/9$ for sums of three positive cubes.

## Module Map

The top-level umbrella `Papers/arxiv-2409.16795.lean` re-exports 25 submodules under `Papers/arxiv-2409.16795/`:

| Module | Contents |
|---|---|
| `Defs.lean` | Dyadic intervals, differenced cubic sums $G(\alpha; X, Y)$ and $F_w(\alpha)$, Möbius divisor expansion, smooth squarefree reduction, multiplicative major-arc weight $\kappa_w(q)$ and global $q^{-1/3}$ decay |
| `Density.lean` | Counting function `countUpTo`, shifted $k$-th power sumset $\mathscr{B}_k(\mathscr{A})$, exponential density $\delta(\mathscr{A})$, and $\limsup$/frequently characterizations |
| `ElementaryExpander.lean` | Elementary second-moment expansion $\delta(\mathscr{B}_k(\mathscr{A})) = \delta(\mathscr{A}) + 1/k$ for $\delta(\mathscr{A}) \le 1/k$, full quadratic formula ($k = 2$), and $\delta(\mathscr{C}) = 2/3$ for sums of two cubes |
| `Dissection.lean` | Unit-interval Farey major/minor arcs $\mathfrak{M}(q, a), \mathfrak{M}, \mathfrak{m}$, pruned arcs $\mathfrak{N}(q, a), \mathfrak{N}$, primorial $\varpi$, envelopes $\Upsilon_w(\alpha)$ and $\Xi(\alpha)$, and envelope comparisons |
| `Oscillatory.lean` | Titchmarsh's first- and second-derivative oscillatory integral bounds, integration by parts / Abel summation helpers, and dyadic quadratic integral $J(\beta_1, \beta_2; X)$ decay |
| `TruncatedPoisson.lean` | Periodic Bernoulli Fourier series in $L^2(\mathbb{T})$ and van der Corput's truncated Poisson summation formula (Vaughan, *The Hardy–Littlewood Method*, Lemma 4.2) |
| `QuadraticGauss.lean` | Quadratic Weyl sums $f(\alpha_1, \alpha_2; X)$, complete quadratic Gauss sums $S(q, a_1, a_2)$, rational-point limit identity (Lemma 2.2), vanishing (Lemma 2.3), and square-root cancellation (Lemma 2.4) |
| `QuadraticWeylSmall.lean` | Small-$X$ ($X \le 2q$) case of Theorem 2.1 via Weyl differencing and Gauss sum cancellation |
| `QuadraticWeyl.lean` | Full Poisson summation asymptotic for general quadratic Weyl sums (Theorem 2.1) and $q = 1$ boundary counterexamples |
| `CubicGauss.lean` | Complete cubic exponential sums $U(q, a, b)$, $U(q, a)$, $U^*(q, a)$, $T(q, a, b)$, $W(r, b)$, major-arc singular series $\mathscr{S}(a/q, w)$, twisted CRT multiplicativity, and orthogonality |
| `HuaPrimeBound.lean` | Bombieri–Weil prime bound $\|U(p, c, b)\| \le 2\sqrt{p}$ via Artin–Schreier rational function fields, Hensel quadratic root bounds, and $p$-adic stationary-phase reductions |
| `HuaSum.lean` | Prime-power stationary-phase bounds, Hooley's coprime estimate, and Hua's cube-scaled exponential sum bound $\|U(q, a d^3, b)\| \ll_\varepsilon q^{1/2 + \varepsilon} \gcd(q, |b|)^{1/2}$ (Lemma 4.2) |
| `SingularSeries.lean` | Fraction-reduced cubic Gauss sum bound $\|U(q, c)\|/q \le 3\kappa_1(q/\gcd(|c|, q))$, Hua's prime-power vanishing for $U^*(p^l, b)$, and singular series bound $\|\mathscr{S}(a/q, w)\| \le 9\kappa_w(q)^2$ (Lemma 5.3) |
| `MajorArcsDefs.lean` | Dyadic quadratic Weyl sum $g(\alpha_1, \alpha_2; X)$, truncated divisor set $D(\alpha, w)$, truncated sum $F^*_w(\alpha)$, double integral $K(\beta)$, and truncated singular series $\mathscr{S}_0(\alpha, w)$ |
| `MajorArcsFirstPoisson.lean` | Section 3: first Poisson summation step on major arcs (Lemma 3.1) and divisor truncation to $D(\alpha, w)$ (Lemma 3.3) |
| `MajorArcsSecondPoisson.lean` | Section 4: balanced residue orthogonality, second Poisson summation step in $h$, stationary/non-stationary frequency split $C_d^+ \cup C_d^-$, and Lemma 4.1 |
| `MajorArcsLocal.lean` | Section 5: oscillatory integral estimate for $K(\beta)$ (Lemma 5.1), singular series completion (Lemma 5.2), major-arc asymptotic formula, and major-arc case of Theorem 1.2 |
| `WeylReduction.lean` | Section 6 (part 1): Vaughan-type Weyl inequality for $G(\alpha; X, Y)$ (Lemma 6.1) and coprime-part divisor sum bound (Lemma 6.2) |
| `MinorArcsDagger.lean` | Section 7 (part 1): minor-arc partial sums $\mathfrak{f}_w^\dagger$ and $\mathfrak{f}_w^\ddagger$ and pairwise separation / bound $\mathfrak{f}_w^\dagger \ll P^{3\eta} H^{-1}$ (Lemma 7.1) |
| `MinorArcsEndgame.lean` | Section 7 (part 2): Diophantine clustering and bound $\mathfrak{f}_w^\ddagger \ll P^{\varepsilon + 3\eta} H^{-1}$ (Lemma 7.2) |
| `MinorArcsReduction.lean` | Sections 6–7 synthesis: minor-arc quadratic Poisson reduction (Lemma 6.3) and uniform minor-arc bound $\|F_w(\alpha)\| \ll_\varepsilon P^{1 + \varepsilon}$ |
| `WeylSumBounds.lean` | Unconditional Theorem 1.2 (`norm_cubicDiffWeylSum_le`), unconditional Theorem 1.3 (`norm_cubicDiffWeylSum_primorial_le`), and counterexamples for line 324 |
| `MomentDefs.lean` | Section 8 definitions: representation count $\rho(n, N)$, moments $M_\nu(N)$, enveloping count $M^\dagger(N)$, $\Theta(N)$, Chebyshev lower bound on $M_1(N)$, and circle-method orthogonality |
| `Pruning.lean` | Brüdern's major-arc pruning lemma (Brüdern 1988, Lemma 2) bounding $\int_0^1 \Xi(\alpha) |Z(\alpha)|^2\,d\alpha$ (`integral_xiWeight_mul_normSq_charPolySet_le`) |
| `MainTheorem.lean` | Unconditional Lemma 8.1 (`primeCubeMoment_two_le_rpow`), Theorem 8.2 (`distinctCubeSumCount_ge`), Theorem 1.1 (`expDensity_powerSumset_three_ge`, `expDensity_powerSumset_three_eq_one`), and Vaughan's $8/9$ three-cubes corollary (`expDensity_threeCubes_ge`) |

## Theorem Correspondence Table

| Paper Reference | Description | Lean Declaration(s) | Module |
|---|---|---|---|
| Section 1, (1.1) & lines 230–234 | Counting function, $\mathscr{B}_k(\mathscr{A})$, and exponential density $\delta(\mathscr{A})$ | `countUpTo`, `powerSumset`, `expDensity` | `Density.lean` |
| Section 1, (1.2)–(1.5) | Elementary $k$-th power expander $\delta(\mathscr{B}_k(\mathscr{A})) = \delta(\mathscr{A}) + 1/k$ for $\delta \le 1/k$ and $k = 2$ formula | `expDensity_powerSumset_eq_of_le_inv`, `expDensity_powerSumset_two_eq` | `ElementaryExpander.lean` |
| **Theorem 1.1** | Cubic exponential density expansion ($\delta \le 4/5$ and $\delta \ge 4/5$) | `expDensity_powerSumset_three_ge`, `expDensity_powerSumset_three_eq_one` | `MainTheorem.lean` |
| Section 1, line 273 | Exact density $\delta(\mathscr{C}) = 2/3$ for two cubes and $\delta(\mathscr{B}_3(\mathscr{C})) \ge 8/9$ for three cubes | `expDensity_twoCubesSet`, `expDensity_threeCubes_ge` | `ElementaryExpander.lean`, `MainTheorem.lean` |
| Section 1, (1.7), (1.8), (1.9) | Differenced cubic Weyl sum $F_w(\alpha)$ and multiplicative weight $\kappa_w(q) \ll q^{-1/3}$ | `cubicDiffWeylSum`, `kappaWeight`, `kappaWeight_le_two_pow_eighteen_mul_rpow` | `Defs.lean` |
| Section 1, lines 298–318 | Farey arcs $\mathfrak{M}, \mathfrak{m}$, pruned arcs $\mathfrak{N}$, primorial $\varpi$, weights $\Upsilon_w, \Xi$ | `cubeMajorArcs`, `cubeMinorArcs`, `prunedMajorArcs`, `cubePrimorial`, `upsilonWeight`, `xiWeight` | `Dissection.lean` |
| **Theorem 1.2** | Global Farey major-arc envelope bound for $F_w(\alpha)$ on $[0, 1]$ | `norm_cubicDiffWeylSum_le` | `WeylSumBounds.lean` |
| **Theorem 1.3** | Pruned primorial-sieved bound for $F_\varpi(\alpha)$ on $[0, 1]$ | `norm_cubicDiffWeylSum_primorial_le` | `WeylSumBounds.lean` |
| **Theorem 2.1** | Quadratic Weyl sum Poisson asymptotic | `norm_quadWeylSum_sub_approx_le`, `norm_quadWeylSum_sub_approx_le_log` | `QuadraticWeyl.lean` |
| Lemma 2.2 | Rational quadratic Weyl limit and common-divisor scaling | `tendsto_inv_mul_quadWeylSum_div`, `inv_mul_quadGaussSum_eq_gcd` | `QuadraticGauss.lean` |
| Lemma 2.3 | Vanishing of $S(q, a_1, a_2)$ when $\gcd(a_1, a_2, q) = 1 < \gcd(a_2, q)$ | `quadGaussSum_eq_zero_of_gcd_gt_one` | `QuadraticGauss.lean` |
| Lemma 2.4 | Square-root bound $\|S(q, a_1, a_2)\| \le 2 q^{1/2} \gcd(a_1, a_2, q)^{1/2}$ | `norm_quadGaussSum_le_of_coprime`, `norm_quadGaussSum_le` | `QuadraticGauss.lean` |
| Lemma 3.1 | First Poisson summation approximation on major arcs | `norm_cubicDiffWeylSum_sub_firstPoisson_le` | `MajorArcsFirstPoisson.lean` |
| **Lemma 3.2** & (3.7) | Dyadic quadratic oscillatory integral bound for $J(\beta_1, \beta_2; X)$ | `norm_dyadicQuadOscIntegral_le`, `norm_dyadicQuadOscIntegral_cubicDiff_le` | `Oscillatory.lean` |
| Lemma 3.3 | Truncation of divisor sum to $D(\alpha, w)$ on major arcs | `norm_cubicDiffWeylSum_sub_majorTruncCubicSum_le` | `MajorArcsFirstPoisson.lean` |
| Lemma 4.1 | Second Poisson summation approximation $F^*_w(\alpha) = \mathscr{S}_0(\alpha, w) K(\beta) + O_\varepsilon(P^{1 + \varepsilon})$ | `norm_majorTruncCubicSum_sub_singularSeries_mul_le` | `MajorArcsSecondPoisson.lean` |
| Lemma 4.2 | Hua–Hooley cubic exponential sum bound $\|U(q, a d^3, b)\| \ll_\varepsilon q^{1/2 + \varepsilon} \gcd(q, |b|)^{1/2}$ | `norm_huaCubicSum_cube_mul_le`, `norm_huaCubicSum_cube_mul_le_nat` | `HuaSum.lean` |
| Lemma 5.1 | Oscillatory double integral bound for $K(\beta)$ | `norm_majorArcDoubleIntegral_le`, `norm_majorArcDoubleIntegral_le_log` | `MajorArcsLocal.lean` |
| Lemma 5.2 | Completion of $\mathscr{S}_0(\alpha, w) K(\beta)$ to $\mathscr{S}(a/q, w) K(\beta)$ | `norm_majorTruncSingularSeries_sub_mul_doubleIntegral_le`, `norm_majorTruncSingularSeries_sub_mul_doubleIntegral_le_log` | `MajorArcsLocal.lean` |
| Lemma 5.3 | Major-arc singular series bound $\|\mathscr{S}(a/q, w)\| \ll \kappa_w(q)^2$ | `norm_majorArcSingularSeries_le_kappaWeight_sq`, `norm_majorArcSingularSeries_le_kappaWeight_sq_nat` | `SingularSeries.lean` |
| Section 5, lines 791–795 | Major-arc asymptotic formula and major-arc case of Theorem 1.2 | `norm_cubicDiffWeylSum_sub_majorArcMainTerm_le`, `norm_cubicDiffWeylSum_majorArcs_le` | `MajorArcsLocal.lean` |
| Lemma 6.1 | Vaughan-type Weyl inequality for $G(\alpha; X, Y)$ | `norm_cubicDiffRawSum_le_weyl` | `WeylReduction.lean` |
| Lemma 6.2 | Reciprocal coprime-part divisor sum bound $\sum_{d \mid w} d_q^{-1} \ll_\varepsilon (P q)^\varepsilon$ | `sum_divisors_inv_coprimePart_le_rpow` | `WeylReduction.lean` |
| Lemma 6.3 | Minor-arc Poisson reduction to $\mathfrak{f}_w^\dagger + \mathfrak{f}_w^\ddagger$ | `norm_cubicDiffWeylSum_minorArcs_reduction` | `MinorArcsReduction.lean` |
| Lemma 7.1 | Bound $\mathfrak{f}_w^\dagger \ll P^{3\eta} H^{-1}$ via point separation | `minorSumDagger_le` | `MinorArcsDagger.lean` |
| Lemma 7.2 | Bound $\mathfrak{f}_w^\ddagger \ll P^{\varepsilon + 3\eta} H^{-1}$ via Farey clustering and Section 7 endgame | `minorSumDdoubleDagger_le`, `norm_cubicDiffWeylSum_minorArcs_le` | `MinorArcsEndgame.lean`, `MinorArcsReduction.lean` |
| Section 8, (8.3)–(8.4) | Enveloping sieve majorant and pruned arc mean-value bound | `primeCubeMoment_two_le`, `integral_xiWeight_mul_normSq_charPolySet_le` | `MomentDefs.lean`, `Pruning.lean` |
| Lemma 8.1 | Prime-cube second-moment bound $M_2(N) \ll_\varepsilon P^{1 + \varepsilon} Z + P^{\varepsilon - 1} Z^2$ | `primeCubeMoment_two_le_rpow` | `MainTheorem.lean` |
| **Theorem 8.2** | Finite distinct shifted-cube lower bound $\Theta(N) \gg_\varepsilon P^{-\varepsilon} \min\{P Z, P^3\}$ | `distinctCubeSumCount_ge` | `MainTheorem.lean` |

## Formalization Notes

### Mathematical Errata and Clarifications (`arXiv:2409.16795`)

During the Lean 4 formalization of Jörg Brüdern and Simon L. Rydin Myerson, *"Expander estimates for cubes"* (`expander-accepted-arxiv.tex`), four minor mathematical boundary/constant oversights and two display typos in intermediate formulas were identified. None of these affect the truth of the main theorems once standard boundary conventions ($\log q + 1$ at $q = 1$, $P \ge 2$ for literal $\log P$, $\mathscr{A} \ne \emptyset$ in the subcritical regime, and absorbing a factor of $3$ at the ramified prime $p = 3$ into $\ll$) are made explicit. Each genuine boundary/inequality issue is accompanied by a machine-checked counterexample in Lean alongside the repaired theorem.

---

### 1. Vanishing of Literal $\log q$ at $q = 1$ in Theorem 2.1 (Lines 357–359)

- **Source statement**: Theorem 2.1 asserts that for $q \in \mathbb{N}$, $a_1, a_2 \in \mathbb{Z}$ with $\gcd(a_1, a_2, q) = 1$, and $|\alpha_1 - a_1/q| \le (2q)^{-1}$,
  $$f(\alpha_1, \alpha_2; X) = q^{-1} S(q, a_1, a_2) I(\alpha_1 - a_1/q, \alpha_2 - a_2/q; X) + O\bigl((a_2, q)^{1/2} (q + q X^2 |\alpha_2 - a_2/q|)^{1/2} \log q\bigr).$$
  The error term is explicitly invoked at $q = 1$ in downstream applications (for example $q = 1 \le P$ on the major arc $\mathfrak{M}(1, 0)$ in Lemma 3.1).
- **Issue**: At $q = 1$, $\log 1 = 0$, so the literal big-$O$ bound vanishes identically, forcing exact equality $f(\alpha_1, \alpha_2; X) = S(1, a_1, a_2) I(\alpha_1 - a_1, \alpha_2 - a_2; X)$. Taking $q = 1$, $a_1 = a_2 = 0$, $\alpha_1 = 1/2$, $\alpha_2 = 0$, and odd $X = 2m + 1$ ($m \in \mathbb{N}$) gives $|\alpha_1 - 0| = 1/2 \le (2q)^{-1}$, $I(1/2, 0; 2m + 1) = 2i/\pi = -2/(\pi i)$, and $f(1/2, 0; 2m + 1) = -1$, so the left-hand side has modulus $\sqrt{1 + 4\pi^{-2}} \ge 1 > 0$.
- **Machine-checked counterexamples** (`Papers/arxiv-2409.16795/QuadraticWeyl.lean`):
  - `Papers.arxiv_2409_16795.not_quadWeyl_literal_at_one`
  - `Papers.arxiv_2409_16795.not_eventually_quadWeyl_literal_at_one`
- **Resolution**: `Papers.arxiv_2409_16795.norm_quadWeylSum_sub_approx_le` proves Theorem 2.1 uniformly for all $q \ge 1$ and $X \ge 0$ with $\log q + 1$ in place of $\log q$, and `Papers.arxiv_2409_16795.norm_quadWeylSum_sub_approx_le_log` recovers the literal $\log q$ bound for all $q \ge 2$.

---

### 2. Ramified Prime $p = 3$ in the Cube-Free Bound for $\kappa_\varpi(q)$ (Section 1, Line 324)

- **Source statement**: In deducing Theorem 1.3 from Theorem 1.2 on lines 323–324, the authors note that for $\varpi = \prod_{p \le P^{1/4}} p$ and $q \le P^{3/4}$, $\kappa_\varpi(q) = 0$ unless $q$ is cube-free, and state that for cube-free $q$ *"we see from the definition of $\kappa_w$ that $\kappa_\varpi(q) \le 2^{\omega(q)} q^{-1/2}$."*
- **Issue**: By the definition of $\kappa_w(p^l)$ on lines 288–291, the prime $p = 3$ is treated separately: when $3 \mid w$, $\kappa_w(3) = 2$, $\kappa_w(9) = 1$, and $\kappa_w(3^l) = 0$ for $l \ge 3$ (reflecting Lemma 5.3 / (5.12), where $p = 3$ is ramified for cubic congruences). Whenever $P \ge 81$, we have $3 \le P^{1/4}$ and hence $3 \mid \varpi$. Both $q = 3$ and $q = 9$ are cube-free with $\omega(q) = 1$, yet:
  - at $q = 3$: $\kappa_\varpi(3) = 2 > 2 / \sqrt{3} = 2^{\omega(3)} \cdot 3^{-1/2}$;
  - at $q = 9$: $\kappa_\varpi(9) = 1 > 2 / 3 = 2^{\omega(9)} \cdot 9^{-1/2}$.
- **Machine-checked counterexamples** (`Papers/arxiv-2409.16795/WeylSumBounds.lean`):
  - `Papers.arxiv_2409_16795.not_kappaWeight_primorial_le_two_pow_omega_at_three`
  - `Papers.arxiv_2409_16795.not_kappaWeight_primorial_le_two_pow_omega_at_nine`
- **Resolution**: For every $p \ne 3$ and $l \in \{1, 2\}$, $\kappa_w(p^l)^2 \le 4 p^{-l}$ holds as claimed, while at $p = 3$ one has $\kappa_w(3)^2 = 4 = 3 \cdot 4 \cdot 3^{-1}$ and $\kappa_w(9)^2 = 1 \le 3 \cdot 4 \cdot 9^{-1}$. Consequently, `Papers.arxiv_2409_16795.kappaWeight_sq_le_of_cubeFree` (`Defs.lean`) establishes $\kappa_w(q)^2 \le 3 \cdot 4^{\omega(q)} q^{-1}$ for all cube-free $q \ge 1$, giving $\Upsilon_\varpi(\alpha) \le 3 \Xi(\alpha)$ on $\mathfrak{N}(q, a)$ (`upsilonWeight_primorial_le_three_mul_xiWeight_of_mem` in `Dissection.lean`) and leaving Theorem 1.3 (`norm_cubicDiffWeylSum_primorial_le`) valid verbatim.

---

### 3. Nonemptiness of $\mathscr{A}$ in the Subcritical Case of Theorem 1.1 (Line 268)

- **Source statement**: Theorem 1.1 states: *"Suppose that $\mathscr{A} \subset \mathbb{N}$ has exponential density $\delta$. If $\delta \le \frac{4}{5}$, then $\delta_3(\mathscr{A}) \ge \frac{1}{3} + \frac{5}{6}\delta$. If $\delta \ge \frac{4}{5}$, then $\delta_3(\mathscr{A}) = 1$."*
- **Issue**: On line 226 of Section 1, $\mathscr{A}$ is introduced in prose as *"a given infinite set $\mathscr{A}$ of natural numbers"*, and even a singleton $a_0 \in \mathscr{A}$ suffices to embed $\{x^3 + a_0 : x \ge 1\}$ and ensure $\delta(\mathscr{B}_3(\mathscr{A})) \ge 1/3$. However, the standalone statement of Theorem 1.1 omits $\mathscr{A} \ne \emptyset$: for $\mathscr{A} = \emptyset$, one has $\delta(\emptyset) = 0 \le 4/5$, whereas $\mathscr{B}_3(\emptyset) = \emptyset$ has $\delta(\mathscr{B}_3(\emptyset)) = 0 < 1/3$. (In the supercritical case $\delta(\mathscr{A}) \ge 4/5$, $\mathscr{A} \ne \emptyset$ follows automatically from $\delta(\emptyset) = 0$.)
- **Machine-checked counterexample** (`Papers/arxiv-2409.16795/MainTheorem.lean`):
  - `Papers.arxiv_2409_16795.not_expDensity_powerSumset_three_ge_at_empty`
- **Resolution**: `Papers.arxiv_2409_16795.expDensity_powerSumset_three_ge` includes `(hA : A.Nonempty)` for the subcritical regime $\delta(A) \le 4/5$, while `Papers.arxiv_2409_16795.expDensity_powerSumset_three_eq_one` requires only `4 / 5 ≤ expDensity A`.

---

### 4. $P \ge 2$ and Major-Arc Width Conditions in Lemmas 5.1 and 5.2 (Lines 693 & 713)

- **Source statement**: Lemma 5.1 states $K(\beta) \ll H P (1 + H P^2 |\beta|)^{-1} \log P$, and Lemma 5.2 states $\mathscr{S}_0(\alpha, w) K(\beta) = \mathscr{S}(\alpha, w) K(\beta) + O(P (\log P)^2)$ for $\alpha \in \mathfrak{M}$.
- **Issue**: At $P = 1$ ($H = \sqrt{P} = 1$) and $\beta = 0 \in \mathfrak{M}(1, 0)$, one has $K(0) = \int_0^1 \int_1^2 1\,du\,dv = 1$, whereas $\log 1 = 0$. Moreover, integrating $\int_0^H P (1 + P^2 |\beta| v)^{-1}\,dv = P (P^2 |\beta|)^{-1} \log(1 + H P^2 |\beta|)$ in the proof of Lemma 5.1 bounds $\log(1 + H P^2 |\beta|)$ by $O(\log P)$ using the ambient major-arc bound $H P^2 |\beta| \le P / (6q) \le P$ from (3.3) (rather than arbitrary $\beta \in \mathbb{R}$).
- **Machine-checked counterexample** (`Papers/arxiv-2409.16795/MajorArcsLocal.lean`):
  - `Papers.arxiv_2409_16795.not_norm_majorArcDoubleIntegral_le_mul_log_at_one`
- **Resolution**: `MajorArcsLocal.lean` proves both the uniform $P \ge 1$ bounds with $\log P + 1$ (`norm_majorArcDoubleIntegral_le` under $\sqrt{P} P^2 |\beta| \le P$, and `norm_majorTruncSingularSeries_sub_mul_doubleIntegral_le` on $\mathfrak{M}(q, a)$) and the literal $\log P$ / $(\log P)^2$ bounds for $P \ge 2$ (`norm_majorArcDoubleIntegral_le_log`, `norm_majorTruncSingularSeries_sub_mul_doubleIntegral_le_log`).

---

### 5. Minor Intermediate Display Typos in Section 6 (Lines 853 & 893)

- **Line 853** (inside the proof of Lemma 6.3, immediately preceding (6.8)): The error term in the display for $g(3\alpha d^3 h^2, 3\alpha d^3 h; P/d)$ writes $O\bigl((r, 3h)^{1/2} (r + r P d^{-2} |\theta|)^{1/2}\bigr)$ instead of $O\bigl((r, 3h)^{1/2} (r + r P^2 d^{-2} |\theta|)^{1/2} \log r\bigr)$; both the $P^2$ factor and $\log r$ are restored in the very next display (line 855, where $\log r$ is absorbed into $P^\varepsilon$ in (6.8)).
- **Line 893** (pruning bad divisors $d \in \mathscr{D} \setminus \mathscr{D}'$ in Lemma 6.3): The inline expression writes $r_d^{-1/2} d^{-2} (1 + |\alpha - b_d/(r_d d^3)|)^{-1} \le H^{-1} P^\eta d_q^{-1}$, omitting the factor $H P^2$ before $|\alpha - b_d/(r_d d^3)|$ that appears in (6.9), (6.10), and (6.13).
- **Resolution**: All steps in `MinorArcsReduction.lean` (`cubicDiffRawSum_approx_step`, `main_term_sum_over_h_le`, and `norm_cubicDiffWeylSum_minorArcs_reduction`) carry the exact $(P/d)^2$, $\log r_d + 1$, and $\sqrt{P} P^2$ factors throughout.
