# Computation of the Schläfli Function (`arXiv:2401.11517`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrey A. Shoom, *Computation of the Schläfli Function* (`arXiv:2401.11517v1`, January 2024; published in *IEEE Transactions on Information Theory*, 2025).

## Formalization Notes

The notes below record minor statement discrepancies noted while formalizing Andrey A. Shoom,
*Computation of the Schläfli Function* (`arXiv:2401.11517v1`, https://arxiv.org/abs/2401.11517,
DOI: https://doi.org/10.1109/tit.2024.3511134) in Lean 4 under standard Lean axioms. None of these
typographical or boundary details affect the validity of the paper's main Chebyshev--Clenshaw
recurrence algorithm or its numerical values.

---

### 1. Missing Argument Shift $-2$ in the Regularized ODE Eq. (24)

- **Compiled source (Section 3, Eq. (24))**:
  Substituting the parity branch-point factorizations Eqs. (22) and (23) into
  Schläfli's recurrence $f'_n(x) = f_{n-2}(x - 2) f'_2(x)$ (Eq. (10)), Eq. (24) is
  printed as
  $$2(x - n + 1) q'_n(x) + (n - 1) q_n(x) = g_n(x) q_{n-2}(x).$$
- **Mathematical note**:
  Because $f_{n-2}$ is evaluated at $x - 2$ in Eq. (10), its branch factor is
  $((x - 2) - (n - 2) + 1)^{(n-3)/2} q_{n-2}(x - 2) = (x - n + 1)^{(n-3)/2} q_{n-2}(x - 2)$, so the
  right-hand side of Eq. (24) evaluates $q_{n-2}$ at $x - 2$ rather than $x$:
  $$2(x - n + 1) q'_n(x) + (n - 1) q_n(x) = g_n(x) q_{n-2}(x - 2).$$
  The author immediately uses the shift $x_{n-2}(y) = x_n(y) - 2$ in Eqs. (29)–(30), so the shifted
  Chebyshev-interval equation $2(1 + y) Q'_n(y) + (n - 1) Q_n(y) = G_n(y) Q_{n-2}(y)$ (with minor
  variable typo $Q_n(x)$ for $Q_n(y)$ in Eq. (30)) is unaffected.
- **Counterexample & amended statement (`Papers/arxiv_2401_11517/RegularizedRecurrence.lean`)**:
  - Disproof of the unshifted right-hand side at $n = 4, x = 4 \in [n - 1, n + 1]$:
    `Papers.arxiv_2401_11517.regularized_schlafli_ode_unshifted_rhs_false_at_four`.
  - Repaired differential recurrence for $n \ge 4$ and $x \ge n - 1$:
    `Papers.arxiv_2401_11517.regularized_schlafli_ode` (and shifted form
    `Papers.arxiv_2401_11517.shifted_regularized_ode`).

---

### 2. Branch-Endpoint Domain Condition $|x| \ge 1$ in Eq. (11)

- **Compiled source (Section 2, Eq. (11))**:
  The derivative of $f_2(x) = \frac{1}{\pi}\mathrm{arcsec}(x)$ is written as
  $$f'_2(x) = \frac{1}{\pi |x| \sqrt{x^2 - 1}}, \qquad |x| \ge 1.$$
- **Mathematical note**:
  While $f_2(x)$ itself is defined and continuous on $\{x \in \mathbb{R} : |x| \ge 1\}$, at the
  branch endpoints $x = \pm 1$ the denominator $\sqrt{x^2 - 1}$ vanishes and $\mathrm{arcsec}$ has
  infinite one-sided slope ($\sqrt{2(x - 1)}$ behavior near $x = 1$, as analyzed in Section 3,
  Eqs. (19)–(20)), so $f_2$ is differentiable strictly on $|x| > 1$ (while the
  resulting kernel remains improperly integrable on $[1, x]$ and $[x, -1]$ in Eqs. (15) and (16)).
- **Counterexample & amended statement (`Papers/arxiv_2401_11517/SchlafliProperties.lean`)**:
  - Non-differentiability at $x = 1$ and $x = -1$ (both ambient and one-sided within $[1, +\infty)$
    and $(-\infty, -1]$):
    `Papers.arxiv_2401_11517.not_differentiableWithinAt_schlafliFn_two_Ici_one`,
    `Papers.arxiv_2401_11517.not_differentiableAt_schlafliFn_two_one`,
    `Papers.arxiv_2401_11517.not_differentiableWithinAt_schlafliFn_two_Iic_neg_one`,
    `Papers.arxiv_2401_11517.not_differentiableAt_schlafliFn_two_neg_one`.
  - Repaired derivative formulas on $|x| > 1$:
    `Papers.arxiv_2401_11517.hasDerivAt_schlafliFn_two` and
    `Papers.arxiv_2401_11517.deriv_schlafliFn_two`.

---

### 3. $1$-Indexed Reflection Subscript $|k - 1|$ at $k = 1$ in Eq. (36)

- **Compiled source (Section 3, Eq. (36))**:
  Using $1$-indexed halved-constant Chebyshev expansions
  $Q_n(y) \approx \frac{a_1^{(n)}}{2} + \sum_{k=2}^N a_k^{(n)} T_{k-1}(y)$ and
  $Q'_n(y) \approx \frac{b_1^{(n)}}{2} + \sum_{k=2}^N b_k^{(n)} T_{k-1}(y)$, Eq. (36)
  states
  $$2(k - 1) a_k^{(n)} = b_{|k-1|}^{(n)} - b_{k+1}^{(n)}.$$
- **Mathematical note**:
  In standard $0$-indexed Chebyshev notation ($c_m = a_{m+1}, c'_m = b_{m+1}$), the identity
  $2 m c_m = c'_{|m-1|} - c'_{m+1}$ holds for every $m \ge 0$, including $m = 0$ where
  $c'_1 - c'_1 = 0$. Translating $m = k - 1$ to $1$-indexed coefficients maps $|m - 1|$ to
  $|k - 2| + 1$: for all $k \ge 2$ this equals $k - 1 = |k - 1|$, whereas at $k = 1$ the printed
  subscript $|1 - 1| = 0$ does not cancel $b_2^{(n)}$. Crucially, the resulting three-term ODE
  coefficient recurrence Eq. (37) holds verbatim for all $k \ge 1$.
- **Counterexample & amended statement (`Papers/arxiv_2401_11517/ClenshawSolver.lean`)**:
  - Concrete polynomial counterexample $P = T_2$ ($N = 3$, $a_3 = 1$, $b_2 = 4$, $b_0 = 0$) at
    $k = 1$ where $2(1 - 1)a_1 = 0 \ne -4 = b_0 - b_2$:
    `Papers.arxiv_2401_11517.chebyshev_deriv_coeff_unshifted_abs_false_at_one`.
  - Repaired $1$-indexed derivative-coefficient recurrence valid for all $k \ge 2$ (`b (k - 1)`)
    and reflected form `b (Int.natAbs ((k : ℤ) - 2) + 1) - b (k + 1)` valid for all $k \ge 1$,
    together with the verbatim three-term ODE recurrence Eq. (37) for all $k \ge 1$:
    `Papers.arxiv_2401_11517.chebyshev_deriv_coeff_recurrence` and
    `Papers.arxiv_2401_11517.clenshaw_ode_coeff_recurrence_poly`.

## Source & Attribution

- **Title**: *Computation of the Schläfli Function*
- **Author(s)**: Andrey A. Shoom
- **Copyright**: Copyright © 2025 Andrey A. Shoom (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.11517 (`arXiv:2401.11517v1`, January 2024); DOI: https://doi.org/10.1109/tit.2024.3511134; *IEEE Transactions on Information Theory* (2025).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2401_11517/` live inside `namespace Papers.arxiv_2401_11517` and
are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external `megatheorem` axioms or conditional conjecture hypotheses.

- **Sections 1.1 & 2 (Analytical and Geometric Theory of the Schläfli Function)**:
  Formalizes the real Schläfli function $f_n(x)$ (`schlafliFn`), the dihedral-angle Schläfli
  function $F_n(\alpha)$ (`schlafliAngleFn`), and regular spherical simplex content
  $V_n(\alpha) = 2^{-n} n! S_n F_n(\alpha)$ (`regularSphericalSimplexVolume`, Eq. (1)) on top of
  canonical `Metric.unitSphereArea`, `Metric.unitBallVolume`, `Real.sec`, `Real.arcsec`, and
  spherical triangles (`InnerProductGeometry.sphericalTriangle`), proving the closed forms for
  $n = 2, 3$ (including Girard's spherical-excess bridge, Eqs. (2)–(4)), Schläfli's differential
  recurrence $f'_n(x) = f_{n-2}(x - 2) f'_2(x)$ (Eqs. (10)–(12)), the special values at
  $x = -2, -1, n - 1$ (Eq. (13)), both orthant limits $\lim_{x \to \pm\infty} f_n(x) = 1 / n!$
  (Eq. (14), proved from scratch via Ruben's Gaussian integral representation on $(-\infty, -1]$
  and the Laplace--Gaussian Fourier representation on $[n - 1, +\infty)$), the recursive integral
  identities Eqs. (15)–(16), and the odd-index and even-diagonal hyperbolic-tangent series
  reductions Eqs. (17)–(18) using `Real.tanhCoeff`.
  The motivating sphere-packing (Eq. (5)), kissing-number (Eq. (6)), and vector-quantizer (Eq. (7))
  bound expressions cited from Rogers [2], Coxeter [8], and Conway--Sloane [9] are defined on
  `Metric.unitBallVolume` and `harmonic` (`rogersSpherePackingBound`, `coxeterKissingBound`,
  `conwaySloaneQuantizerBound`) together with strict positivity for all $n \ge 1$ and exact
  low-dimensional evaluations; the cited large-$n$ asymptotic survey formulas of Rogers [24] and
  Marshall [25] in the historical note (Section 1.2, Eqs. (8)–(9)) are narrative literature context
  and are not restated as standalone asymptotic theorems.
- **Section 3 (Branch-Point Regularization and Clenshaw ODE Discretization)**:
  Proves the Puiseux--Laurent expansion theorem (`THEOREM`, Section 3) on punctured disks for
  order-$p$ algebraic branches (`Complex.IsAlgebraicBranchOnAnnulus`), establishes complex
  holomorphy of the shifted weight $G_n(w)$ and regularized function $Q_n(w)$ on
  $\{w \in \mathbb{C} : \mathrm{Re}(w) > -3/2\}$, derives the convergent half-integer / integer
  branch-point series Eqs. (19)–(21) on $|z - n + 1| < 1$ and parity factorizations Eqs. (22)–(23),
  proves the first-order differential and integral recurrences Eqs. (24)–(25) and Eqs. (28)–(32)
  for $q_n$ and $Q_n$, and establishes discrete Chebyshev nodal exactness Eqs. (26)–(27), the
  $1$-indexed Chebyshev derivative identity Eq. (36), the three-term ODE recurrence Eq. (37), the
  Chebyshev product and truncated-convolution formulas Eqs. (39)–(40), and exact polynomial ODE
  satisfaction and $1 / (n - 1)$ uniform contraction stability for the backward recurrence solver
  `clenshawOdeSolve` Eq. (42).
- **Section 4, Table 1 & Appendix (Iterative Chebyshev--Clenshaw Algorithm & Spectral Convergence)**:
  Formalizes the Chebyshev tail truncation and top-mode propagation bounds Eqs. (43)–(44), proves
  that the imperative parity-stepping algorithm in the Appendix (Steps 1–9 + Last step Clenshaw
  backward evaluation) coincides with `shoomChebyshevCoeffs` and `shoomShiftedApprox`, proves
  uniform geometric convergence at rate $O((3/2)^{-N})$ on $[-1, 1]$ and $[n - 1, n + 1]$ for all
  $n \ge 4$ via Bernstein-ellipse holomorphy, proves strict decrease $0 < q_n(n + 1) < q_n(n) < 1$
  across all dimensions $n \ge 2$, and verifies the exact closed form
  $q_4(4) = 3\pi\,\mathrm{arcsec}(4) - \frac{6}{5}\pi^2$ together with the rigorous twelve-digit
  Table 1 enclosure $|q_4(4) - 0.579426020542| < 5 \times 10^{-13}$.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2401_11517.lean` | Umbrella re-export of all paper modules |
| `Papers/arxiv_2401_11517/Defs.lean` | Core definitions (`schlafliFn`, `schlafliAngleFn`, `schlafliRegFn`, `shiftedRegFn`, `clenshawOdeSolve`, `shoomChebyshevCoeffs`, `shoomSchlafliApprox`) |
| `Papers/arxiv_2401_11517/SchlafliProperties.lean` | Sections 1.1 & 2 Part 1: closed forms, Girard bridge (Eqs. (1)–(4)), Eqs. (10)–(16), Ruben integral, left orthant limit, positivity |
| `Papers/arxiv_2401_11517/OrthantAndSeries.lean` | Sections 1.1 & 2 Part 2: Laplace--Gaussian integral, right orthant limit (Eq. (14)), `tanh` series (Eqs. (17)–(18)), Eqs. (5)–(7), Table 1 $q_4(4)$ enclosure |
| `Papers/arxiv_2401_11517/RegularizedRecurrence.lean` | Section 3 Part 1: Puiseux--Laurent theorem (Section 3 `THEOREM`), complex branch series (Eqs. (19)–(21)), parity factorizations (Eqs. (22)–(23)), regularized ODE (Eq. (24) & Eqs. (28)–(32)) |
| `Papers/arxiv_2401_11517/ClenshawSolver.lean` | Section 3 Part 2 & Section 4: Chebyshev interpolation (Eqs. (26)–(27)), Clenshaw three-term ODE solver (Eqs. (33)–(42)), contraction stability, tail & top-mode bounds (Eqs. (43)–(44)) |
| `Papers/arxiv_2401_11517/ChebyshevAlgorithm.lean` | Appendix algorithm Steps 1–Last, Bernstein-ellipse decay, $O((3/2)^{-N})$ uniform convergence on $[n - 1, n + 1]$, strict monotonicity of $q_n$ |

Companion reusable library modules added in `PaperLib/`:
- `PaperLib/Analysis/SpecialFunctions/InverseSecant.lean` (real/complex `sec`, `arcsec`, `arcsecReg`, and Puiseux--Laurent branch expansions `Complex.IsAlgebraicBranchOnAnnulus`)
- `PaperLib/Analysis/SpecialFunctions/HyperbolicTangentSeries.lean` (`Real.tanCoeff`, `Real.tanhCoeff`, Maclaurin series, and even-factorial convolutions)
- `PaperLib/NumericalAnalysis/Approximation/ClenshawExt.lean` (`clenshaw`, `halvedChebyshevPoly`, `clenshawHalved`, `chebyshevZeroCoeff`, derivative-coefficient recurrence, and `chebyshevTruncatedMulCoeff`)
