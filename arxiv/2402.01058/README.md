# Formalization of `arXiv:2402.01058v1`: Neural Network Polynomials and Algebraic Operations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Every item below documents a compiled statement or proof step in `main.tex`
(`arXiv:2402.01058v1`) that requires refinement under the paper's standing assumptions, paired
with a compiling counterexample and an amended Lean theorem in `Papers.arxiv_2402_01058`.

### 1. Trapezoidal Network Input Dimension and Layer Architecture (Lemma 2.33, Section 2.9, lines 640–647)

- **Source statement**: Lemma 2.33 models an $n$-panel composite trapezoidal rule
  on nodal vector $x = [x_0, \dots, x_n] \in \mathbb{R}^{n+1}$ and claims
  $\mathcal{P}(\mathrm{Etr}^{n,h}) = n + 2$ in item (4), while writing $C(\mathbb{R}^n, \mathbb{R})$
  in item (1) and $\mathcal{L}(\mathrm{Etr}^{n,h}) = (n, 1)$ in item (5).
- **Discrepancy & counterexample**: Any single-layer network with layer dimensions $(n, 1)$ has
  $n \cdot 1 + 1 = n + 1 \ne n + 2$ parameters (`etr_dims_paramCount_discrepancy` in
  `AlgebraicOps.lean`).
- **Formalization**: On $\mathbb{R}^{n+1}$, `etrNet n h` has architecture `[n + 1, 1]` (`dims_etrNet`),
  continuity on $\mathbb{R}^{n+1}$ (`continuous_etrNet`), and parameter count `n + 2`
  (`paramCount_etrNet`), matching `intervalIntegral.compositeTrapezoidal`
  (`eval_etrNet_eq_compositeTrapezoidal`).

### 2. Nonnegativity Assumption in Squaring Transfer Lemma (Lemma A.5, Appendix A.2, lines 1113–1126)

- **Source statement**: Lemma A.5 concludes
  $0 \le \mathcal{I}_{\varrho}(\Psi)(x) \le \varepsilon + |x|^2$ from $\Phi \in C(\mathbb{R}, \mathbb{R})$,
  $\Phi = \varrho$ outside $[0, 1]$, and $|y^2 - \Phi(y)| \le \delta$ on $[0, 1]$, without
  explicitly requiring $0 \le \Phi(y)$ on $[0, 1]$.
- **Discrepancy & counterexample**: For $q = 4$, $\varepsilon = 4$ ($\delta = 8$),
  `sqrFromPhi_neg_counterexample` (`SquaringProduct.lean`) constructs a ReLU network $\Phi$ meeting
  every stated hypothesis of Lemma A.5 (including uniform error $\le 1 \le 8$ on
  $[0, 1]$) for which $\mathcal{I}_{\varrho}(\Psi)(1/(2\sqrt{2})) < 0$.
- **Formalization**: `evalScalar_sqrFromPhi_nonneg` and `sqrFromPhi_spec` add
  `∀ y ∈ Set.Icc 0 1, 0 ≤ evalScalar Φ relu hin hout y` and prove the exact two-sided bound
  `0 ≤ evalScalar ... x ∧ evalScalar ... x ≤ ε + |x| ^ 2`, instantiated on the concrete sawtooth
  squaring network `phiEpsNet` (`evalScalar_phiEpsNet_nonneg`) for `sqrNet` (`evalScalar_sqrNet_nonneg`).

### 3. Missing $\max(0, \log_2(\varepsilon^{-1}))$ Clamp for $\varepsilon > 1$

- **Source statements**: Lemma A.7 items (5)–(6) (lines 1246–1247), Lemma A.13 items (2) and (4)
  (lines 1456–1467), Lemma A.16 items (2)–(3) (lines 1665–1672), Lemma A.18 items (2)–(3)
  (lines 1872–1879), Lemma A.20 items (2)–(3) (lines 1931–1938), Lemma A.22 items (2)–(3)
  (lines 2023–2030), and Lemma A.24 items (2)–(3) (lines 2077–2084) all
  assume $\varepsilon \in (0, \infty)$ yet write raw $\log_2(\varepsilon^{-1})$ bounds.
- **Discrepancy & counterexample**: When $\varepsilon = 2^{100} > 1$ and $q = 4$,
  $\log_2(\varepsilon^{-1}) = -100$ makes the claimed parameter and depth upper bounds of
  $\mathrm{Prd}^{q,\varepsilon}$ strictly negative (`prdNet_param_depth_gt_one_counterexample` in
  `SquaringProduct.lean`).
- **Formalization**: Every depth and parameter theorem is proved unconditionally for all $\varepsilon > 0$
  using `max 0 (Real.logb 2 (ε⁻¹))` (e.g., `paramCount_prdNet_le_max`, `length_prdNet_le_max`,
  `paramCount_pwrNet_le_max`), alongside the exact source expressions under $0 < \varepsilon \le 1$
  (`paramCount_prdNet_le`, `length_prdNet_le`, etc.).

### 4. Omitted $\varepsilon$ Factor and False $O(\varepsilon^{2q(n-1)})$ Convergence Claims

- **Source statements**:
  1. Lemma A.13 item (5) (line 1470), Lemma A.16 item (4) (line 1673),
     Lemma A.18 item (4) (line 1880), Lemma A.20 item (4) (line 1939),
     and Lemma A.22 item (4) (line 2033) drop the $\varepsilon$
     factor multiplying $|x|^q + \mathfrak{p}_{k-1}^q$ (although the factor appears in Appendix
     proof lines 1609–1618) and assert error $O(\varepsilon^{2q(n-1)})$ (or $O(\varepsilon^{2q(2n-1)})$)
     as $\varepsilon \to 0^+$ (lines 1444, 1479, 1619, 1681, 1888, 1947, 2041).
  2. Lemma A.19 (lines 1897–1923) similarly claims
     $|e^x - \mathcal{I}_{\varrho}(\mathrm{Xpn}_n^{q,\varepsilon})(x)| \in O(\varepsilon^{2q(n-1)})$
     at fixed $n$ and $b$.
- **Discrepancy & counterexamples**: Because the binary product error in $\mathrm{Prd}^{q,\varepsilon}$
  decays linearly in $\varepsilon$ (`abs_mul_sub_evalBin_prdNet_le`), the polynomial/power
  approximation error decays at exact rate $\Theta(\varepsilon)$ rather than $O(\varepsilon^p)$
  for any $p > 1$. Concrete refutations at $q = 3, x = 1/3$ are proved in
  `not_isBigO_pwrNet_two_sub_sq` (`PowerNetworks.lean`), `not_isBigO_pnmNet_two_sub_sq`
  (`PowerPoly.lean`), `not_isBigO_xpnNet_two_sub_expTaylor` (`ExpQuadNetworks.lean`),
  `not_isBigO_csnNet_one_sub_cosTaylor` (`TrigNetworks.lean`), and
  `not_isBigO_sneNet_one_sub_sinTaylor` (`TrigNetworks.lean`). For $e^x$, fixed nonzero Taylor
  truncation error prevents convergence as $\varepsilon \to 0^+$ (`not_isBigO_xpnNet_sub_exp` at
  $x = 1, q = 3, n = 2$).
- **Formalization**: The sharp bounds retain `ε * (1 + |x|^q + pwrBoundSeq ε x (k - 1) ^ q)` for all
  $\varepsilon > 0$ (and recover the unscaled formula for $0 < \varepsilon \le 1$) and prove the
  true $O(\varepsilon)$ convergence rates (`isBigO_pwrNet_sub_pow`, `isBigO_pnmNet_sub_polyEvalFin`,
  `isBigO_xpnNet_sub_expTaylor`, `isBigO_csnNet_sub_cosTaylor`, `isBigO_sneNet_sub_sinTaylor`).

### 5. Missing $|c_i|$ Absolute Values and $n = 0$ First Hidden Width in `pnmNet` / `xpnNet`

- **Source statements**: Lemma A.16 item (4) (line 1673) writes $c_i$ instead of
  $|c_i|$ on the RHS, and item (5) of Lemma A.16 (line 1683) and Lemma A.18
  (line 1890) writes $W_1 = 2 + 23n + n^2$ for all $n \in \mathbb{N}_0$.
- **Discrepancy & counterexamples**: For $n = 1$, $c = (0, -1)$, $x = 0$, the signed RHS of
  Lemma A.16 item (4) equals $-(\varepsilon + 1) < 0$ while the LHS is nonnegative
  (`pnmNet_missing_abs_counterexample` in `PowerPoly.lean`). Moreover, for $n = 0$ both
  `pnmNet q ε 0 c` and `xpnNet q ε 0` are single-layer affine networks of depth $1$, so
  `dimAt 1 = outDim = 1 ≠ 2` (`dimAt_pnmNet_one_zero_ne_claim`, `dimAt_xpnNet_one_zero_ne_claim`).
- **Formalization**: `abs_polyEvalFin_sub_evalScalar_pnmNet_le` uses $|c_i|$, and `dimAt_pnmNet_one` /
  `dimAt_xpnNet_one` state the exact piecewise width `if n = 0 then 1 else n^2 + 23*n + 2`.

### 6. Trigonometric Taylor Remainder Degree and Shift (Lemmas A.20–A.23, lines 1992–2065)

- **Source statements**:
  1. Lemma A.20 (lines 1927–1951, for `csnNet`) and Lemma A.22
     (lines 2019–2047, for `sneNet`) swap internal LaTeX labels in the source; Definition 2.29
     (line 602) writes $\max_i \{\mathrm{dep}(\mathrm{Pwr}_i)\}$ instead of $\mathrm{dep}(\mathrm{Pwr}_{2n})$.
  2. Lemma A.21 (lines 1992–2015) bounds the Taylor remainder of the degree-$2n$
     Maclaurin polynomial of $\cos x$ on $[a, b] \subseteq [0, \infty)$ by $b^{n+1}/(n+1)!$, omits
     $|(-1)^i/(2i)!|$, and writes index $n - 1$ inside the sum.
  3. Lemma A.22 item (4) (line 2033) and Lemma A.23 (lines 2053–2054)
     write $\mathrm{Pwr}_{i-1}$, $|x|^q$, $\mathfrak{p}_{i-1}(x)$, and Taylor remainder
     $b^{n+1}/(n+1)!$ around $0$ instead of $\mathrm{Pwr}_{2i-1}$, $|x - \pi/2|^q$,
     $\mathfrak{p}_{2i-1}(x - \pi/2)$, and remainder $|x - \pi/2|^{2n+2}/(2n+2)!$ around $\pi/2$.
- **Discrepancy & counterexamples**: `cos_taylor_degree_erratum_counterexample` (`TrigNetworks.lean`)
  shows $|\cos 10 - \mathrm{cosTaylor}_2(10)| > 10^3 / 3!$; `sin_diff_n_zero_counterexample` shows
  that at $n = 0, x = 0, a = b = 0$ the LHS of Lemma A.23 equals $1$ while the claimed RHS
  evaluates to $0$.
- **Formalization**: `abs_cos_sub_evalScalar_csnNet_le` uses degree-$(2n+2)$ remainder
  $b^{2n+2}/(2n+2)!$, and `abs_sin_sub_evalScalar_sneNet_le` uses the shifted Taylor polynomial
  around $\pi/2$ with remainder $|x - \pi/2|^{2n+2}/(2n+2)!$.

### 7. Exponential Quadrature Regularity, Remainder, Small-Step Bound, and Penultimate Width (Definition 2.34, Lemma A.24, Sections 2.10 & Appendix A.4, lines 655–660, 2069–2202)

- **Source statements**: Definition 2.34 (line 656) and Lemma A.24
  (line 2070) assume only that $f : [a, b] \to \mathbb{R}$ is continuous and has second derivatives
  almost everywhere in $[a, b]$; item (1) of Lemma A.24 (line 2076) writes
  $C(\mathbb{R}^N, \mathbb{R})$ instead of $C(\mathbb{R}^{N+1}, \mathbb{R})$; item (4)
  (lines 2088–2089) omits the Taylor truncation remainder from the lemma statement (present in
  proof line 2193), and proof line 2179 bounds $|(\int_a^b f)^i - \Xi^i|$ via
  $(|\Xi| + \mathrm{trapErr})^{n-1}$; item (5) (line 2091) states penultimate hidden width $1 + 4n$.
- **Discrepancy & counterexamples**:
  - `expQuadNet_ae_twice_diff_counterexample` (`ExpQuadNetworks.lean`) shows that the a.e.
    second-differentiability assumption of Definition 2.34 (line 656) and Lemma A.24
    (line 2070) is insufficient for both the composite trapezoidal bound (proof line 2132) and
    Lemma A.24 item (4) (even with the Taylor remainder restored): for
    $f(x) = |x - 1/2|$ on $[0, 1]$, $f$ is continuous and smooth with $f''(x) = 0$ everywhere on
    $[0, 1] \setminus \{1/2\}$ (hence almost everywhere, $M = 0$), and $\int_0^1 f = 1/4 \ge 0$,
    yet at $N = 1, n = 1, q = 3, \varepsilon = 1/100$ we have $\Xi = 1/2$ and $\mathrm{trapErr} = 0$,
    violating both $|\int_0^1 f - \Xi| \le \mathrm{trapErr}$ and the repaired item (4) bound.
  - `expQuadNet_missing_remainder_counterexample` (`ExpQuadNetworks.lean`) instantiates constant
    $f = 10$ on $[0, 1]$ with $N = 1, n = 1, q = 3, \varepsilon = 1$, where the LHS exceeds
    $21796$ while the stated RHS (without remainder) equals $1002$.
  - `expQuadNet_lt_one_step_counterexample` refutes line 2179 for $f(x) = x^2/10$ on $[0, 1]$ with
    $N = 1, n = 2$, where $|\Xi| + \mathrm{trapErr} < 1$ makes the $(n - 1)$-st power smaller than
    the true difference $125/7200 > 1/225$.
  - `expQuadNet_hiddenWidth_one_ne_claim` shows penultimate hidden width equals $26 \ne 1 + 4 \cdot 1$
    for $n = 1$ (and $N + 1$ for $n = 0$).
- **Formalization**: `abs_exp_integral_sub_realizeAt_expQuadNet_le` assumes everywhere twice
  differentiability on $[a, b]$ with bounded integrable second derivative $|f''| \le M$ (matching
  `intervalIntegral.abs_integral_sub_compositeTrapezoidal_le`), restores the Lagrange Taylor
  remainder, and replaces $|\Xi| + \mathrm{trapErr}$ by `max 1 (|Ξ| + trapErr)`, while
  `dimAt_expQuadNet_hiddenLength` proves exact width `if n = 0 then N + 1 else 24 + 2 * n`.

### 8. $\ell^1$-Norm, Maxima, and Pasch–Hausdorff Bounds (Section 2.11 & Appendix A.5)

- **$\mathrm{Nrm}_1^d$ parameter count (Lemma 2.36 item (5), line 692)**: The statement writes
  $\mathcal{P}(\mathrm{Nrm}_1^d) = 4d^2 + 6d + 1$, whereas the $(d, 2d, 1)$ architecture has exact
  count $2d^2 + 4d + 1$ (`paramCount_nrmNet`, bounded by $7d^2$ as in Appendix Lemma A.26).
  At $d = 1$, `nrmNet_paramCount_one_ne_claim` verifies $7 \ne 11$.
- **$\mathrm{Mxm}^{2d-1}$ network construction and parameter bound (Definition 2.37, Lemma 2.38, Lemma A.27; lines 717, 725, 729, 2404)**:
  Line 717 writes $d$ stacked copies of $\mathrm{Mxm}^2$ alongside $\mathrm{Id}_1$, whereas $2d - 1 \to d$
  uses $d - 1$ copies plus $\mathrm{Id}_1$ (as in the Appendix A.5 proof and the accompanying
  maximum-network diagram).
  Lines 729 and 2404 state $\mathcal{P}(\mathrm{Mxm}^d) \le \lceil (\frac{2}{3}d^2 + 3d)(1 + 2^{-2(\lceil \log_2 d \rceil + 1)}) + 1 \rceil$,
  omitting the $3^2$ factor from $W_i(\mathrm{Mxm}^d) \le 3\lceil d/2^i \rceil$; at $d = 2$,
  `mxmNet_paramCount_two_discrepancy` verifies $\mathcal{P}(\mathrm{Mxm}^2) = 13 > 11$. The sharp
  bound `paramCount_mxmNet_le` proves $\mathcal{P}(\mathrm{Mxm}^d) \le 5d^2$ for $d \ge 1$, which
  recovers the stated bound for $\mathrm{MC}$ networks (`paramCount_mcNet_le_ceil`).
- **Pasch–Hausdorff cross-Lipschitz inequality (Corollary 3 item (3), line 2879)**: The
  corollary writes $|F(x) - f(y)| \le L d(x, y)$ for all $x, y \in E$ even though $f$ is only
  assumed $L$-Lipschitz between $E$ and $C$. `paschHausdorffUpperOn_univ_item3_counterexample`
  (`Envelope.lean`) exhibits a counterexample on $\mathbb{R}$ with $C = \{0\}$, $L = 1$, $x = 1, y = 2$;
  the repaired item `paschHausdorffUpperOn_univ_summary` proves $|F(x) - F(y)| \le L d(x, y)$.
- **Supremum domain and convergence limit (Lemma A.32, lines 2897 & 2912)**: Line
  2897 writes $\sup_{x \in E}$ over arbitrary $E \subseteq \mathbb{R}^d$ without explicitly
  requiring $E$ nonempty and bounded, and Remark line 2912 contains a typographic limit $N \to 0$
  instead of $N \to \infty$. Formalized unconditionally in $\mathbb{R}_{\ge 0}^\infty$
  (`iSup_ennreal_realizeAt_mcNet_sub_le`), as `Real.sSup` under `E.Nonempty` and
  `Bornology.IsBounded E` (`sSup_abs_realizeAt_mcNet_sub_le`), and with $N \to \infty$
  (`tendsto_sSup_evalScalar_mcNet_uniformMesh1D`).

### 9. Hidden-Width Hypotheses in Product Network Lemma (Lemma A.7, Appendix A.2, lines 1233–1250)

- **Source statement**: Lemma A.7 quantifies over an arbitrary squaring network
  $\Psi \in \mathcal{NN}$ satisfying only upper bounds on $\mathrm{dep}(\Psi)$,
  $\mathcal{P}(\Psi)$, and its approximation error (line 1234), and concludes in items (7)–(8)
  (lines 1248–1249) that $\mathrm{wid}_1(\Gamma) = 24$ and $\mathrm{wid}_{H(\Gamma)}(\Gamma) = 24$
  (invoking the explicit width $W_1(\Psi) = W_{H(\Psi)}(\Psi) = 8$ of $\mathrm{Sqr}^{q,\varepsilon}$
  in proof line 1360).
- **Discrepancy & counterexample**: For $q = 4$ and $\varepsilon = 9$ ($\delta = 1$),
  `prdFromSqr_widths_counterexample` (`SquaringProduct.lean`) constructs the two-layer zero network
  $\Psi$ of architecture $[1, 1, 1]$ (`paramCount = 4 ≤ 52`, `length = 2 ≤ 2`, zero evaluation on
  $\mathbb{R}$) satisfying every hypothesis in line 1234, yet having
  `dimAt (prdFromSqr Ψ) 1 = 3 ≠ 24` and `dimAt (prdFromSqr Ψ) hiddenLength = 3 ≠ 24`.
- **Formalization**: `dimAt_prdFromSqr_one` and `dimAt_prdFromSqr_hiddenLength` prove the width-$24$
  formulas conditionally under `2 ≤ Ψ.length`, `Ψ.dimAt 1 = 8`, and `Ψ.dimAt Ψ.hiddenLength = 8`,
  and `dimAt_prdNet_one` / `dimAt_prdNet_hiddenLength` establish them unconditionally for the
  concrete product network `prdNet q ε`.

## Source & Attribution

- **Title**: *Towards an Algebraic Framework For Approximating Functions Using Neural Network Polynomials*
- **Author(s)**: Shakil Rafi, Joshua Lee Padgett, Ukash Nakarmi
- **Copyright**: Copyright © 2024 Shakil Rafi, Joshua Lee Padgett, Ukash Nakarmi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.01058 (`arXiv:2402.01058v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every mathematical definition, construction, lemma, proposition,
theorem, and corollary in Sections 2.1–2.11 and Appendix A.1–A.5 of `arXiv:2402.01058v1`
(`main.tex`), compiled with zero `sorry`s strictly inside
`namespace Papers.arxiv_2402_01058` and proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with no additional axioms or conjectured hypotheses.

All results are stated on canonical ReLU artificial neural network (`NeuralNetwork.ANN`),
composite trapezoidal quadrature (`intervalIntegral.compositeTrapezoidal`), and Pasch–Hausdorff
upper-envelope (`Metric.paschHausdorffUpperOn`) types imported from `PaperLib` and `Mathlib`.
Several bounds and claims in `arXiv:2402.01058v1` require mild parameter refinements or corrected
exponents/constants; every such discrepancy is documented with a compiling counterexample and its
amended theorem in `## Formalization Notes`. The informal probabilistic remark at the end of
Appendix A.5 (`x_i ~ Unif([a, b])` convergence in probability) is an unlabelled heuristic remark
rather than a stated theorem, whereas the deterministic uniform-mesh supremum convergence claim in
the same remark is proved explicitly in `MaxConvolution.lean`.

## Module Map

- [Papers/arxiv_2402_01058.lean](Papers/arxiv_2402_01058/): root umbrella re-exporting all eight
  paper modules.
- [AlgebraicOps.lean](Papers/arxiv_2402_01058/AlgebraicOps.lean): scalar evaluation (`evalScalar`), serial composition
  invariants (`comp_properties`), affine/replication/summation/scalar-multiplication networks
  (`affNet`, `cpyNet`, `sumNet`, `scalarLeftMul`, `scalarRightMul`, `scalar_mul_instantiation`),
  equal- and unequal-depth stacking (`sameDepthStack`, `unequalStack`), identity and tunneling
  networks (`idNet`, `tunNet`, `tun_prop`), unequal-depth sums (`sameDepthSum`, `unequalSum`),
  and single/composite trapezoidal quadrature networks (`trpNet`, `etrNet`,
  `eval_etrNet_eq_compositeTrapezoidal`).
- [Envelope.lean](Papers/arxiv_2402_01058/Envelope.lean): metric-space Pasch–Hausdorff upper-envelope properties
  (`capF_lemma`) and full-domain summary (`paschHausdorffUpperOn_univ_summary`).
- [SquaringProduct.lean](Papers/arxiv_2402_01058/SquaringProduct.lean): activation network (`actNet`), sawtooth squaring on
  `[0, 1]` (`phiKNet`, `phiEpsNet`), global squaring (`sqrFromPhi`, `sqrNet`), and binary
  product networks (`prdFromSqr`, `prdNet`).
- [PowerNetworks.lean](Papers/arxiv_2402_01058/PowerNetworks.lean): recursive power networks (`pwrNet`), magnitude bound
  sequence (`pwrBoundSeq`), parameter comparison (`paramCount_tunNet_length_pwrNet_le`), depth,
  width, parameter, and `O(ε)` error estimates (`isBigO_pwrNet_sub_pow`), plus `paramCount_le_sum_pwr_bound`.
- [PowerPoly.lean](Papers/arxiv_2402_01058/PowerPoly.lean): neural network polynomials (`pnmNet`) bridged to `Polynomial ℝ`
  (`polyEvalFin_eq_eval_toPolynomial`), depth/width/parameter bounds, and `O(ε)` approximation.
- [TrigNetworks.lean](Papers/arxiv_2402_01058/TrigNetworks.lean): cosine (`csnNet`) and sine (`sneNet`) Taylor networks,
  architecture and parameter bounds, `O(ε)` Taylor approximation, and Lagrange remainder bounds.
- [ExpQuadNetworks.lean](Papers/arxiv_2402_01058/ExpQuadNetworks.lean): exponential networks (`xpnNet`) and exponential
  composite-trapezoidal quadrature networks (`expQuadNet`), including everywhere
  twice-differentiable error bounds on `exp (∫ x in a..b, f x)` via
  `intervalIntegral.abs_integral_sub_compositeTrapezoidal_le`.
- [MaxConvolution.lean](Papers/arxiv_2402_01058/MaxConvolution.lean): `\ell^1`-norm networks (`nrmNet`) bridged to
  `PiLp 1`, tournament maxima networks (`mxmNet`), maximum-convolution interpolation networks
  (`mcNet`), `ℝ≥0∞` and bounded `Real.sSup` approximation bounds, and uniform 1D mesh convergence
  (`tendsto_sSup_evalScalar_mcNet_uniformMesh1D`).
- `## Formalization Notes`: verified statement discrepancies in `arXiv:2402.01058v1` with compiling
  counterexamples and amended formulations.

## Upstream Canonical Carriers Reused

- `PaperLib.NumericalAnalysis.NeuralNetwork.{Defs,Composition,Parallelization,Operations,ReluArithmetic}`:
  `NeuralNetwork.ANN`, `NeuralNetwork.ANNChain`, `NeuralNetwork.AffineLayer`,
  `NeuralNetwork.relu`, `NeuralNetwork.ANN.comp`, `NeuralNetwork.ANN.parallelize`,
  `NeuralNetwork.ANN.sumANN`, `NeuralNetwork.ANN.sumSameLength`, `NeuralNetwork.tentMap`,
  `NeuralNetwork.sawtooth`, and `NeuralNetwork.yarotsky_sum_sub_sq`.
- `PaperLib.NumericalAnalysis.Approximation.Trapezoidal`: `intervalIntegral.trapezoidalStep`,
  `intervalIntegral.trapezoidalNode`, `intervalIntegral.compositeTrapezoidal`, and
  `intervalIntegral.abs_integral_sub_compositeTrapezoidal_le`.
- `PaperLib.Analysis.LipschitzEnvelope.Basic`: `Metric.paschHausdorffUpperOn`.
- `Mathlib`: `Polynomial ℝ`, `PiLp 1`, `Nat.clog`, `taylor_mean_remainder_lagrange_iteratedDeriv`,
  `Real.cos`/`Real.sin`/`Real.exp` iterated derivatives, and `Asymptotics.IsBigO`.
