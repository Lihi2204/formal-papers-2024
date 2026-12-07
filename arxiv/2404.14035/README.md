# A Stochastic Population Model with Hierarchic Size-Structure

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of
Carles Barril, Àngel Calsina, and József Z. Farkas, *A stochastic population model with hierarchic
size-structure*.

## Formalization Notes

The notes below record two minor statement discrepancies encountered while formalizing Carles Barril,
Àngel Calsina, and József Z. Farkas, *A stochastic population model with hierarchic
size-structure*, *Journal of Applied Mathematics and Computing* **70** (2024), 5515–5542
(DOI: `10.1007/s12190-024-02187-0`; `arXiv:2404.14035v2`, staged source
`new-arxive-BCF-stochastic.tex`). Each item cites the compiled LaTeX location, explains the
discrepancy factually, points to a compiling counterexample on the paper's actual analytical and
probabilistic carriers satisfying all standing assumptions, and identifies the repaired Lean theorem.

---

### 1. Typographical Limit Point $z \to 0$ vs. $z \to \infty$ in Theorem 2

- **Source location**: `arXiv:2404.14035v2`
  (`new-arxive-BCF-stochastic.tex`, Section 3, Theorem 2, line 475).
- **Statement in compiled TeX**:
  > *"Let $\beta(x) = \beta_0 x$ and $g$ be decreasing and such that $g(z) \to 0$ as $z \to 0$.
  > Let $R_0 > 1$, with $R_0$ defined in Eq. (6) (given in the statement of Theorem 1).
  > Let $\bar{b}$ be the stationary birth rate of Eq. (4) and let $\bar{B}(A)$ be
  > the solution of Eq. (19). Then Eq. (8) holds, i.e.
  > $\bar{b} = \lim_{A \to \infty} \frac{\bar{B}(A)}{A}$."*
- **Note**:
  The limit condition "$g(z) \to 0$ as $z \to 0$" is a typographical slip for "$g(z) \to 0$ as
  $z \to \infty$" (compare Section 1, line 233: *"If $g(z) \to 0$ as $z \to \infty$, such a
  non-trivial equilibrium exists if and only if $R_0 > 1$"*, and Section 2.1, Theorem 1,
  line 410: *"$g_m$ tends to $0$ as $m \to \infty$"* for $g_m = g(m / A)$).
  1. Under the paper's standing biological assumption that the individual growth rate $g$ is
     strictly positive on $[0, \infty)$ (Section 1, line 212), no decreasing (or weakly antitone)
     function $g : [0, \infty) \to (0, \infty)$ can satisfy $\lim_{z \to 0^+} g(z) = 0$: for any
     $z > 0$ and $0 < w < z$, antitonicity forces $0 < g(z) \le g(w) \to 0$, a contradiction.
     (Similarly, if $z \to 0$ includes $z = 0$, then $g(0) = 0$ and $R_0 = \beta_0 g(0)/\mu^2 = 0$,
     contradicting $R_0 > 1$.)
  2. Even if strict positivity on $(0, \infty)$ is relaxed to nonnegativity while keeping
     $R_0 = \beta_0 g(0)/\mu^2 > 1$, the hypotheses $g \ge 0$, $g$ antitone on $[0, \infty)$, and
     $\lim_{z \to 0^+} g(z) = 0$ force $g(z) = 0$ for all $z > 0$ (e.g., $g(0) = 1$, $g(z) = 0$ for
     $z > 0$, $\beta_0 = 2$, $\mu = 1$, where $R_0 = 2 > 1$). For this profile, the deterministic
     stationary integral $\beta_0 \int_0^\infty \bar{s}_{\mathrm{det}}(a; b) e^{-\mu a}\,\mathrm{d}a$
     vanishes identically for every $b > 0$ (so no positive stationary birth rate $\bar{b}$ exists),
     whereas in the stochastic model $g_m(A) = g(m / A)$ equals $1$ at $m = 0$ and $0$ for all
     $m \ge 1$, making $\bar{B}(A)$ a positive constant independent of $A$ with
     $\lim_{A \to \infty} \bar{B}(A) / A = 0$.
- **Compiling Lean refutations** (`Papers/arxiv-2404.14035/AsymptoticLimit.lean`):
  - `Papers.arxiv_2404_14035.not_exists_pos_antitoneOn_tendsto_zero_nhdsGT`
  - `Papers.arxiv_2404_14035.jumpAtZeroGrowth`,
    `Papers.arxiv_2404_14035.basicReproductionNumber_jumpAtZeroGrowth_gt_one`,
    `Papers.arxiv_2404_14035.not_exists_pos_detStationaryBirthRate_jumpAtZeroGrowth`,
    `Papers.arxiv_2404_14035.tendsto_stochStationaryBirthRate_div_area_jumpAtZeroGrowth`
- **Repaired Lean theorems** (`Papers/arxiv-2404.14035/AsymptoticLimit.lean`):
  - `Papers.arxiv_2404_14035.tendsto_stochStationaryBirthRate_div_area_of_strictAntiOn`: replaces
    $z \to 0$ with $\lim_{z \to \infty} g(z) = 0$ (`Filter.Tendsto g Filter.atTop (nhds 0)`) for
    strictly decreasing $g$ on $[0, \infty)$ and any positive stationary birth rate $\bar{b}$ of
    Eq. (4).
  - `Papers.arxiv_2404_14035.tendsto_stochStationaryBirthRate_div_area`: generalizes to weakly
    antitone $g$ right-continuous at $0$ (`ContinuousWithinAt g (Set.Ici 0) 0`), proving
    convergence directly to the unique positive root
    `Papers.arxiv_2404_14035.detStationaryBirthRate β₀ g mu`.

---

### 2. Boundary Death-Time Convention $Y_0^0 \equiv \infty$ vs. $Y_0^0 = 0$ in Eq. (12)

- **Source location**: `arXiv:2404.14035v2`
  (`new-arxive-BCF-stochastic.tex`, Section 2.1, line 355, and
  Appendix S1, line 673; cf. Eq. (12) on lines 357–360, $s_0(\tau) = g_0 \tau$ on line 345,
  Eq. (13) on line 364, and $l_0^0(\tau) = \tau$ on line 807).
- **Statement in compiled TeX**:
  Line 355 defines the boundary death-time variables by
  *"$Y_0^0 \equiv \infty$, $Y_0^k \equiv 0$ if $k > 0$ and $Y_j^k \equiv \infty$ if $j > k$"* and
  defines the expected sojourn duration $l_{k-j}^k(\tau)$ via the conditional-expectation formula
  in Eq. (12):
  $$l_{k-j}^k(\tau) = E(Y_{j+1}^k - Y_j^k \mid Y_{j+1}^k < \tau)\,P(Y_{j+1}^k < \tau)
    + E(\tau - Y_j^k \mid Y_j^k < \tau,\, Y_{j+1}^k > \tau)\,P(Y_j^k < \tau,\, Y_{j+1}^k > \tau).$$
- **Note**:
  At $(k, j) = (0, 0)$ with $\mu > 0$ and $\tau > 0$, substituting $Y_0^0 = \infty$ together with
  $Y_1^0 = \infty$ into Eq. (12) makes both conditioning events $\{Y_1^0 < \tau\}$ and
  $\{Y_0^0 < \tau < Y_1^0\}$ empty (hence of probability $0$), so Eq. (12) evaluates to
  $l_0^0(\tau) = 0$ rather than $\tau$. This would give $s_0(\tau) = g_0 l_0^0(\tau) = 0 \ne g_0\tau$
  in Eq. (13) and would omit the $k = 0$ summand $p_0 \tau = e^{-\lambda / \mu}\tau > 0$ in
  Proposition 5 (Eq. (S1.1)) at $m = 0$. As the authors themselves
  record at line 345 ($s_0(\tau) = g_0 \tau$) and line 807 (*"with the particular case $k = 0$
  given by $l_0^0(\tau) = \tau$"*), the $0$-th death time at the start of observation is $0$ for
  every initial cohort size $k \ge 0$ ($Y_0^k \equiv 0$ for all $k \ge 0$, while $Y_j^k \equiv
  \infty$ for $j > k$, including $Y_1^0 \equiv \infty$), under which Eq. (12) yields
  $l_0^0(\tau) = \tau$ directly.
- **Compiling Lean refutations** (`Papers/arxiv-2404.14035/PureDeathSojourn.lean`):
  - `Papers.arxiv_2404_14035.sojournLapseInfZeroZero_eq_zero`
  - `Papers.arxiv_2404_14035.sojournLapseInfZeroZero_ne_sojournLapse`
- **Repaired Lean definitions and theorems** (`Papers/arxiv-2404.14035/PureDeathOrderStats.lean`,
  `Papers/arxiv-2404.14035/PureDeathSojourn.lean`):
  - `Papers.arxiv_2404_14035.deathTime` sets $Y_0^k = 0$ uniformly for all $k \ge 0$ and
    $Y_j^k = \top$ for $j > k$.
  - `Papers.arxiv_2404_14035.sojournLapse_zero_zero`,
    `Papers.arxiv_2404_14035.cohortExpectedSize_zero`, and
    `Papers.arxiv_2404_14035.tsum_stationaryPopPMF_mul_sojournLapse` prove $l_0^0(\tau) = \tau$,
    $s_0(\tau) = g_0 \tau$, and Proposition 5 for all $m \in \mathbb{N}$.

## Source & Attribution

- **Title**: *A stochastic population model with hierarchic size-structure*
- **Author(s)**: Carles Barril, Àngel Calsina, József Z. Farkas
- **Copyright**: Copyright © 2024 Carles Barril, Àngel Calsina, József Z. Farkas (retained under
  CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.14035 (`arXiv:2404.14035v2`; staged source
  `new-arxive-BCF-stochastic.tex`); DOI: https://doi.org/10.1007/s12190-024-02187-0; *Journal of Applied Mathematics
  and Computing* **70** (2024), 5515–5542
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All proved theorems, propositions, equilibrium characterizations, integral reductions, and explicit
special-function formulas in Sections 1–4 and Appendices S1–S3 of `arXiv:2404.14035v2` are
formalized under standard Lean axioms (`0` custom axioms, `0` external megatheorems), with all
paper-specific declarations placed inside `namespace Papers.arxiv_2404_14035`:

1. **Deterministic renewal model and equilibrium dichotomy (Section 1, Sections 2.1 & 3)**:
   The motivating logistic initial-value problem (Eq. (1)), the nonlinear delay
   renewal operator (Eq. (4)), the basic reproduction number $R_0$ (Eq. (6)), the
   stationary size-at-age profile $\bar{s}_{\mathrm{det}}(a; \bar{b})$ (Eq. (16)),
   the Fubini–Jacobian reduction of the implicit equilibrium equation (Eq. (23),
   Eq. (26)), existence and uniqueness of the positive deterministic stationary birth rate
   $\bar{b} > 0$ when $R_0 > 1$ together with non-existence for $R_0 \le 1$, and the deterministic
   stationary size density $\bar{u}(x)$ (Eq. (22)).
2. **Individual-based pure-death cohort order statistics and expected size at age (Section 2 &
   Appendix S1)**:
   Living-individual counts and hierarchical growth rates (Eq. (7)), the Poisson
   stationary population distribution $p_k = (\lambda / \mu)^k e^{-\lambda / \mu} / k!$
   (Eq. (10)) bridged to `ProbabilityTheory.poissonMeasure` and proven invariant under the
   $M/M/\infty$ birth-and-death kernel `ProbabilityTheory.mmInfKernel`, the $j$-th death time
   $Y_j^k$ modeled as `TauCeti.orderStatistic` on the product exponential probability space
   $(\mathrm{Exp}(\mu))^{\otimes k}$, the Radon–Nikodym density $f_{Y_j^k}$ via
   `MeasureTheory.HasPDF` and spacing convolution (Appendix S1, Proposition 3), the Poisson-weighted
   order-statistic density sum (Proposition 4), the conditional
   expectation sojourn lapses $l_m^k(\tau)$ via `ProbabilityTheory.cond` (Eq. (12)), the
   incomplete-Gamma identity $\sum_{k=m}^\infty p_k l_m^k(\tau) = \frac{1}{\mu m!}
   (\Gamma(m, \frac{\lambda}{\mu} e^{-\mu \tau}) - \Gamma(m, \frac{\lambda}{\mu}))$ (Proposition 5),
   and the expected size-at-age expansion (Eq. (15)).
3. **Incomplete-Gamma Riemann-sum approximation (Appendix S3)**:
   Exact finite-prefix upper-Gamma and tail lower-Gamma combinatorial identities, Stirling decay of
   $e^{-k} k^k / k!$, and Proposition 6 proved in full non-monotone
   generality for every bounded function $G : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ that is
   Riemann integrable on $[0, 1]$ (`MeasureTheory.IsRiemannIntegrableOn G 0 1`).
4. **Existence, uniqueness, and large-area deterministic limit of the quasi-stationary birth rate
   (Section 2.1 & Section 3)**:
   Equivalence of the nonlinear cohort consistency equation (Eq. (18)) with the
   linear-fertility integral equation (Eq. (19)), the Poisson-averaged competition kernel
   $f(x, A)$ and running-average representation (Eq. (20)), **Theorem 1**
   characterizing existence and uniqueness of $\bar{B}(A) > 0$ via
   $R_0 > 1$ vs. $R_0 \le 1$, coincidence of the deterministic and stochastic supercritical
   thresholds (Section 4), the stochastic stationary size density $\bar{U}(x)$
   (Eq. (21)), and **Theorem 2** proving
   $\lim_{A \to \infty} \bar{B}(A) / A = \bar{b}$.
5. **Explicit Beverton–Holt / rational competition model (Section 4 & Appendix S2)**:
   For $g(z) = g_0 / (1 + z / z_0)$ and the $z_0 = 1, A = 1$ specialization $g_m = g_0 / (1 + m)$,
   closed-form evaluation of $\bar{s}(\tau)$ via $F(t) = (1 - e^{-t}) / t + \Gamma(0, t)$, the
   Euler–Mascheroni integral identity yielding the transcendental birth-rate equation
   Eq. (S2.1), the age-size derivative Eq. (S2.2), the inverse identity
   Eq. (S2.3), the closed-form stationary size density Eq. (S2.4), and joint
   verification of all equilibrium and large-area limit hypotheses on the Figure 3 parameter regime.

### Scope Boundaries for Unproved Motivating Questions and Numerical Plots

In Section 2, the authors discuss two heuristic dynamic questions that they explicitly leave open
without proof in the paper: (i) finite-horizon convergence in probability of the rescaled stochastic
birth-rate trajectory $B(t; \theta(A), A) / A$ to the deterministic renewal solution $b(t)$ (lines
292–306), and (ii) asymptotic equivalence $\lim_{A \to \infty} \bar{B}_*(A) / \bar{B}(A) = 1$
between the true non-extinction-conditioned quasi-stationary birth rate $\bar{B}_*(A)$ and the
Poisson-history approximation $\bar{B}(A)$ (Remark 1, Eq. (9), lines 323–329). Following Remark 1,
`Papers.arxiv_2404_14035.tendsto_trueQuasiStationary_div_area_of_equiv` formalizes the
conditional deduction that if $\bar{B}_*(A) / \bar{B}(A) \to 1$, then Theorem 2 implies
$\bar{B}_*(A) / A \to \bar{b}$. Empirical Monte Carlo trajectory plots in Section 4 are likewise
outside formal theorem scope, while the analytical curves and threshold properties analyzed in
Section 4 are formalized in `DeterministicModel`, `StationaryBirthRate`, `AsymptoticLimit`,
`RationalGrowthCalculus`, and `RationalGrowthEquilibrium`.

Two minor compiled-source statement discrepancies (the typographical limit $z \to 0$ in place of
$z \to \infty$ in Theorem 2, and the boundary convention $Y_0^0 \equiv \infty$ vs. $Y_0^0 = 0$ in
Eq. (12)) are documented with compiling counterexamples and amended statements in
`## Formalization Notes`.

## Module Mapping

| Source section / appendix | Lean module | Main contents |
|:--- |:--- |:--- |
| Section 1, deterministic parts of Sections 2.1 & 3 | `Papers/arxiv-2404.14035/DeterministicModel.lean` | Logistic IVP (Eq. (1)), renewal equation (Eq. (4)), $R_0$ (Eq. (6)), $\bar{s}_{\mathrm{det}}$ (Eq. (16)), integral reduction (Eq. (23), Eq. (26)), existence/uniqueness of $\bar{b}$, and $\bar{u}(x)$ (Eq. (22)) |
| Section 2, Appendix S1 (Props. 3 & 4) | `Papers/arxiv-2404.14035/PureDeathOrderStats.lean` | Living counts, hierarchical growth rate (Eq. (7)), Poisson stationary distribution $p_k$ (Eq. (10)) & $M/M/\infty$ invariance, $(\mathrm{Exp}(\mu))^{\otimes k}$ order statistics $Y_j^k$ (Eq. (11)), PDF $f_{Y_j^k}$ (Prop. 3), and Poisson PDF mixture (Prop. 4) |
| Section 2.1 (Eq. (12), Eq. (13), Eq. (14), Eq. (15)), Appendix S1 (Prop. 5) | `Papers/arxiv-2404.14035/PureDeathSojourn.lean` | Conditional-expectation sojourn lapses $l_m^k(\tau)$ (Eq. (12)), binomial & density integral representations, boundary comparison at $(0, 0)$, incomplete-Gamma series (Prop. 5), and expected size at age (Eq. (15)) |
| Appendix S3 (Prop. 6) | `Papers/arxiv-2404.14035/GammaRiemannLimit.lean` | Incomplete-Gamma tail identities (Eq. (S3.1)), Stirling decay, and Proposition 6 for bounded Riemann-integrable functions on $[0, 1]$ |
| Section 2.1 (Thm. 1), Section 4 threshold coincidence | `Papers/arxiv-2404.14035/StationaryBirthRate.lean` | Consistency equations (Eq. (18), Eq. (19)), $f(x, A)$ & Eq. (20), Theorem 1, $\bar{B}(A)$, and threshold coincidence |
| Section 2.1 (Eq. (21)), Section 3 (Thm. 2), Remark 1 | `Papers/arxiv-2404.14035/AsymptoticLimit.lean` | Stochastic stationary size density $\bar{U}(x)$ (Eq. (21)), Theorem 2, Remark 1 transfer, and Note 1 counterexamples |
| Section 4, Appendix S2 (calculus & kernel) | `Papers/arxiv-2404.14035/RationalGrowthCalculus.lean` | Beverton–Holt growth $g_0 / (1 + z / z_0)$, primitive $F(t)$ and inverse $F^{-1}$, closed-form $\bar{s}(\tau)$, Euler–Mascheroni integral, kernel $K(x)$, derivative Eq. (S2.2), and inverse ratio |
| Section 4, Appendix S2 (equilibria & density) | `Papers/arxiv-2404.14035/RationalGrowthEquilibrium.lean` | Transcendental characterization Eq. (S2.1) of $\bar{B}$, inverse Eq. (S2.3), stationary size density Eq. (S2.4), and joint Figure 3 parameter verification |
| Umbrella export | `Papers/arxiv-2404.14035.lean` | Re-exports all eight paper modules |
