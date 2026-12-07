# Sharp Pointwise Estimate of $\alpha$-Harmonic Functions (`arXiv:2402.16062`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of David Kalaj, *Sharp pointwise estimate of $\alpha-$harmonic functions*
(`arXiv:2402.16062`).

## Formalization Notes

Six source statement discrepancies (strict inequalities in Theorem 1.1, missing sign/integrability
restrictions in Lemmas 2.1 and 2.2, omitted $1/q$ exponent and negative-$\alpha$ sign issues in
Theorem 1.2, and $|f(z)|$ printed instead of $|Df(z)|$ in Theorem 3.2) are documented below. Each
mathematical discrepancy is accompanied by a compiling counterexample theorem in
[`Papers/arxiv_2402_16062/Errata.lean`](Papers/arxiv_2402_16062/Errata.lean) proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with the corresponding adjusted formulation proved in
the main modules.

### 1. Theorem 1.1: Strict Pointwise Inequalities and $p = 1$ Boundary Limit (`main.tex:222, 271–275`)

- **Source statement**: Theorem 1.1 (`main.tex:222`) asserts the strict inequality
  $|f(z)| < \|f\|_{L^\infty(\mathbb{T})}$ for every $z \in \mathbb{D}$. At the end of the proof
  (`main.tex:275`), the finite-$p$ bounds (1.4) and (1.5) are also printed with strict `<` rather
  than `≤`, and Eqs. (2.1)–(2.2) (`main.tex:272–273`) define $B_{\alpha, p}(r)$ and $b_{\alpha, p}$
  using $q = p / (p - 1)$ without taking the limit $q \to \infty$ for $p = 1$.
- **Counterexamples**:
  - `Papers.arxiv_2402_16062.erratum_one_linfty_strict_zero`: for $f^\ast \equiv 0$, both sides
    equal $0$ for every $\alpha$ and $z$.
  - `Papers.arxiv_2402_16062.erratum_one_linfty_strict_alpha_zero`: for $\alpha = 0$ and
    $f^\ast \equiv 1$, $P_0[1](z) = 1 = \|1\|_{L^\infty(\mathbb{T})}$ for every $z \in \mathbb{D}$.
  - `Papers.arxiv_2402_16062.erratum_one_prima_strict_refuted`: at $z = 0$, $p = q = 2$, and
    $f^\ast \equiv 1$, both sides of the strict finite-$p$ display equal $c_\alpha$ for every
    $\alpha > -1$.
- **Formalization**: [`PointwiseEstimate.lean`](Papers/arxiv_2402_16062/PointwiseEstimate.lean) proves the universal non-strict
  $L^\infty$ bound `theorem_one_linfty_le`, the strict bound `theorem_one_linfty_lt` under the
  sharp conditions $\alpha \ne 0$ and $\|f^\ast\|_\infty > 0$, non-strict sharp bounds
  `theorem_one_prima` / `theorem_one_seconda` for $1 < p < \infty$, and the $q \to \infty$ limiting
  $p = 1$ bounds `pointBoundBOne`, `pointBoundConstOne`, `theorem_one_prima_one`, and
  `theorem_one_seconda_one` (`tendsto_pointBoundB_atTop`).

### 2. Lemma 2.1: Sign Reversal for Negative Exponents $m < 0$ (`main.tex:294–323`)

- **Source statement**: Lemma 2.1 omits a lower bound on $m$ and states that
  $H(y) = \int_0^{2\pi} |\cos x|^q (1 + r^2 + 2r \cos(x - y))^m\,dx$ attains its maximum at
  $y = \pi/2$ for all $m \le 1$.
- **Discrepancy and counterexamples**: On `main.tex:307`, $H'(y)$ carries the factor $m$, which
  reverses its sign when $m < 0$, shifting the maximum from $\pi/2$ to $0$.
  - `Papers.arxiv_2402_16062.erratum_marte_neg_m_general`: for every $q > 0$, $m < 0$, and
    $r \in (0, 1)$, `weightedCosIntegral q m r (π / 2) < weightedCosIntegral q m r 0`.
  - `Papers.arxiv_2402_16062.erratum_marte_neg_m` ($q = 2, m = -1, r = 1/2$) and
    `Papers.arxiv_2402_16062.erratum_marte_neg_quarter` ($q = 2, m = -1/4, r = 1/2$).
- **Formalization**: [`IntegralExtremals.lean`](Papers/arxiv_2402_16062/IntegralExtremals.lean) proves `weightedCosIntegral_le_pi_div_two`
  for $0 \le m \le 1$, `weightedCosIntegral_le_zero_of_one_le` for $m \ge 1$, and
  `weightedCosIntegral_le_zero_of_neg` for $m \le 0$ ($r \in [0, 1)$, or $-1/2 < m \le 0$ at $r = 1$).

### 3. Lemma 2.2: Negative Exponents and Boundary Divergence (`main.tex:326–346`)

- **Source statement**: For $m > -1$ and $k \ge 0$, Lemma 2.2 asserts that
  $B(r, x) = \int_{-\pi}^{\pi} |\cos(b - x)|^k (1 + r^2 + 2r \cos b)^m\,db$ satisfies
  $B(r, x) \le B(1, \pi/2)$ when $m \le 1$.
- **Discrepancies and counterexamples**:
  - For $-1/2 < m < 0$ and $k > 0$, the sign reversal from Lemma 2.1 makes $B(1, \pi/2) < B(1, 0)$,
    which persists for interior radii $r < 1$ close to $1$:
    `Papers.arxiv_2402_16062.erratum_bele_neg_quarter_boundary` and
    `Papers.arxiv_2402_16062.erratum_bele_neg_quarter_interior` ($k = 2, m = -1/4$).
  - For $-1 < m \le -1/2$ and $k = 0$, the boundary integral $B(1, \pi/2)$ diverges:
    `Papers.arxiv_2402_16062.erratum_bele_divergent_neg_half` proves that
    $b \mapsto (2 + 2 \cos b)^{-1/2}$ is not integrable on $[-\pi, \pi]$.
- **Formalization**: [`IntegralExtremals.lean`](Papers/arxiv_2402_16062/IntegralExtremals.lean) proves the radial-angular extremal
  bounds for all $m > -1/2$ and $k \ge 0$ (`weightedCosIntegralB_le_one_pi_div_two` for
  $0 \le m \le 1$, `weightedCosIntegralB_le_one_zero_of_one_le` for $m \ge 1$, and
  `weightedCosIntegralB_le_one_zero_of_neg` for $-1/2 < m \le 0$).

### 4. Equations (2.5)–(2.6) in the Proof of Theorem 1.2: Omitted $1/q$ Exponent (`main.tex:359`)

- **Source statement**: In the proof of Theorem 1.2 (Section 2, Eqs. (2.5) and (2.6),
  `main.tex:359`), the defining formulas for $C_{p, \alpha}(r)$ and $c_{p, \alpha}$ omit the outer
  exponent $1/q = 1 - 1/p$ on $(P(\alpha, r) U_p + Q(\alpha) V_{p, \alpha}(r))$, even though
  Eq. (2.4) (`main.tex:292`) retains that outer $1/q$ power.
- **Counterexamples**: Using the literal printed formula `paperGradBoundC` in
  [`Errata.lean`](Papers/arxiv_2402_16062/Errata.lean):
  - `Papers.arxiv_2402_16062.erratum_due_missing_rpow_asymptotic_sharpness`: at $\alpha = 0, p = 2,
    r = 0$, the printed formula evaluates to $2\sqrt{2\pi}$ rather than the sharp harmonic constant
    $\sqrt{2}$.
  - `Papers.arxiv_2402_16062.erratum_due_missing_rpow_bound_fails`: at $\alpha = -999/1000$,
    $p = 30/29$, and $z = 0$, the normalized boundary function $f^\ast(\zeta) = c\,\mathrm{Re}(\zeta)
    |\mathrm{Re}(\zeta)|^{28}$ satisfies $\|Df(0)\| > C_{p, \alpha}(0) \|f^\ast\|_p$ under the
    unpowered formula.
- **Formalization**: [`GradientEstimate.lean`](Papers/arxiv_2402_16062/GradientEstimate.lean) restores the $1/q$ exponent in
  `gradBoundC` and `gradBoundConst` (consistent with Eq. (2.4) on `main.tex:292`), proving
  `theorem_due_prima`, `theorem_due_seconda`, `tendsto_gradBoundC_zero`,
  `tendsto_gradBoundConst_zero`, `gradBoundC_zero_sharp`, and `gradBoundConst_zero_sharp`.

### 5. Theorem 1.2: Sign and Magnitude Error for Negative $\alpha \in (-1, 0)$ (`main.tex:350–359`)

- **Source statement**: On `main.tex:350`, the perturbation bound uses
  $P(\alpha, r) = q(2(1 + \alpha))^{q - 1}\alpha r$ (which is negative for $\alpha < 0$, and uses
  $2(1 + \alpha) < 2$ when $\alpha < 0$), and on `main.tex:353–358`, $V_{p, \alpha}(r)$ uses $m \le 1$
  even when $-1/2 < m < 0$.
- **Counterexamples**:
  - `Papers.arxiv_2402_16062.erratum_due_neg_alpha_pointwise`: the printed pointwise inequality on
    `main.tex:350` fails at $\alpha = -1/2, q = 2, r = 1/2, \eta = b = 0$.
  - `Papers.arxiv_2402_16062.erratum_due_neg_alpha_negative_bound`: `paperGradBoundC (-1/2) (4/3)
    (1/2) < 0`.
  - `Papers.arxiv_2402_16062.erratum_due_neg_alpha_bound_fails`: the printed gradient inequality
    fails for $f^\ast \equiv 1$ at $z = 1/2$.
- **Formalization**: `gradP` in [`GradientEstimate.lean`](Papers/arxiv_2402_16062/GradientEstimate.lean) uses $|\alpha|$ and
  $2\max(1, 1 + \alpha)$, and `gradV` places the maximum at $y = \pi/2$ for $0 \le m \le 1$ and
  $y = 0$ otherwise; this matches the source formula (with outer $1/q$ power) whenever $\alpha \ge 0$
  and $m \ge 0$ while establishing valid asymptotically sharp bounds for all $\alpha > -1$.

### 6. Theorem 3.2: Printed $|f(z)|$ Instead of $|Df(z)|$ (`main.tex:389–393`)

- **Source statement**: Both displayed inequalities in Theorem 3.2 (`main.tex:389–393`) print
  $|f(z)|$ on the left-hand side instead of $|Df(z)|$, whereas Remark 3.1 (`main.tex:364–366`) and
  the proof (`main.tex:368–386`) bound the differential norm $|Df(z)|$.
- **Counterexamples**:
  - `Papers.arxiv_2402_16062.erratum_sec3_two_modulus_not_sharp`: at $\alpha = 2$,
    $|P_2[f^\ast](0)| \le \frac{1}{2}\|f^\ast\|_\infty < \frac{4}{\pi}\|f^\ast\|_\infty$ for every
    nonzero $f^\ast \in L^\infty(\mathbb{T})$.
  - `Papers.arxiv_2402_16062.erratum_sec3_four_modulus_not_sharp`: at $\alpha = 4$,
    $|P_4[f^\ast](0)| \le \frac{1}{6}\|f^\ast\|_\infty < \frac{2}{\pi}\|f^\ast\|_\infty$ for every
    nonzero $f^\ast \in L^\infty(\mathbb{T})$.
- **Formalization**: [`SharpTwoFour.lean`](Papers/arxiv_2402_16062/SharpTwoFour.lean) formalizes and proves sharp the gradient
  estimates `theorem_sec3_two`, `theorem_sec3_two_sharp`, `theorem_sec3_four`, and
  `theorem_sec3_four_sharp`, confirming `SharpGradConjecture 2` and `SharpGradConjecture 4`.

## Source & Attribution

- **Title**: *Sharp pointwise estimate of $\alpha-$harmonic functions*
- **Author(s)**: David Kalaj
- **Copyright**: Copyright © 2024 David Kalaj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16062 (`arXiv:2402.16062v1`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, kernel PDE identities, Möbius substitutions, hypergeometric
  representations, angular/radial integral extremals (Lemmas 2.1 and 2.2), pointwise estimates
  (Theorem 1.1 for $1 \le p \le \infty$), pointwise and origin gradient estimates and $\alpha \to 0$
  asymptotic sharpness (Theorem 1.2 for $1 \le p \le \infty$), the $\alpha$-harmonic Schwarz lemma and
  $\alpha = 0$ harmonic reduction (Theorem 1.3 and Remark 1.4), the Section 3 conjecture predicate and
  sharp $2$-/$4$-harmonic $L^\infty$ gradient bounds (Remark 3.1 and Theorem 3.2), and
  compiling counterexamples for all six source statement discrepancies (see
  [Formalization Notes](#formalization-notes)).
- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2402_16062` and
  build on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Module Map

| Module | Contents & Main Results |
|:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2402_16062/Basic.lean) | Normalized $L^p(\mathbb{T})$ norm (`circleLpNorm`), Hölder inequality on $\mathbb{T}$, Fréchet gradient identity $\|Df(z)\| = \lvert f_z\rvert + \lvert f_{\bar z}\rvert$, elliptic operator `alphaHarmonicOp` (`IsAlphaHarmonic`), and $\alpha$-Poisson kernel/integral (`alphaPoissonKernel`, `alphaPoissonIntegral`). |
| [`KernelPDE.lean`](Papers/arxiv_2402_16062/KernelPDE.lean) | Conjugation/real-part preservation of `IsAlphaHarmonic`, $C^2$ regularity of $K_\alpha$ on $\mathbb{D}$, exact Wirtinger derivative `two_mul_planarWirtingerDerivBar_alphaPoissonKernel_mul_star`, PDE annihilation $T_\alpha[K_\alpha(\cdot\,\bar\zeta)] = 0$, and differentiation under the integral (`hasFDerivAt_alphaPoissonIntegral`, `isAlphaHarmonic_alphaPoissonIntegral`). |
| [`MobiusChange.lean`](Papers/arxiv_2402_16062/MobiusChange.lean) | Smooth Möbius angle diffeomorphism $e^{ic} = (r + e^{ib})/(1 + r e^{ib})$, $L^q$-norm integral change of variables `integral_alphaPoissonKernel_rpow_eq`, and directional kernel-derivative substitution `integral_abs_re_alphaKernelDerivExpr_rpow_eq`. |
| [`HypergeometricMeans.lean`](Papers/arxiv_2402_16062/HypergeometricMeans.lean) | Cosine-power integrals, ${}_2F_1$ representation `integral_one_add_sq_add_two_mul_cos_rpow_eq_hypergeom`, Parseval series `integral_one_add_sq_add_two_mul_cos_rpow_eq_tsum`, radius monotonicity, boundary Gauss sum match at $r = 1$, and $c_\alpha$ normalization limit `tendsto_alphaPoissonNormConst_mul_integral_one`. |
| [`IntegralExtremals.lean`](Papers/arxiv_2402_16062/IntegralExtremals.lean) | Symmetries, derivative folding, and sharp maxima for `weightedCosIntegral` (Lemma 2.1) and `weightedCosIntegralB` (Lemma 2.2) via holomorphic Poisson mean inequalities and $R \to 1^-$ dominated convergence. |
| [`PointwiseEstimate.lean`](Papers/arxiv_2402_16062/PointwiseEstimate.lean) | Theorem 1.1: `pointBoundB`, `pointBoundConst`, `pointBoundBOne`, `pointBoundConstOne`, hypergeometric formula, $q \to \infty$ limit, sharp pointwise bounds (`theorem_one_prima`, `theorem_one_seconda`, `theorem_one_prima_one`, `theorem_one_prima_top`) with equality/sharpness witnesses, and $L^\infty$ bounds (`theorem_one_linfty_le`, `theorem_one_linfty_lt`). |
| [`GradientEstimate.lean`](Papers/arxiv_2402_16062/GradientEstimate.lean) | Theorem 1.2: repaired `gradBoundC`, `gradBoundConst`, `gradBoundCOne`, `gradBoundConstOne`, bounds `theorem_due_prima`/`theorem_due_seconda` for $1 \le p \le \infty$, sharp origin bounds (`theorem_due_origin`, `theorem_due_origin_sharp`, etc.), $\alpha \to 0$ continuity (`tendsto_gradBoundC_zero`, `tendsto_gradBoundConst_zero`), and exact harmonic sharpness (`gradBoundC_zero_sharp`, `gradBoundConst_zero_sharp`). |
| [`PoissonModes.lean`](Papers/arxiv_2402_16062/PoissonModes.lean) | Angular Fourier coefficients `circleFourierCoeff` and `radialFourierCoeff`, kernel radial multipliers `alphaKernelFourierMode`, positivity, unit bounds, boundary limit $p_{\alpha, n}(r) \to 1$, and convolution diagonalization `radialFourierCoeff_alphaPoissonIntegral`. |
| [`PoissonRepresentation.lean`](Papers/arxiv_2402_16062/PoissonRepresentation.lean) | Polar PDE radial ODE and Wronskian uniqueness (`radialFourierCoeff_eq_const_mul_mode`), boundary $L^2(\mathbb{T})$ Parseval reconstruction (`eq_alphaPoissonIntegral_of_tendsto_fourierCoeff`), and Olofsson's Poisson representation for bounded $\alpha$-harmonic functions (`exists_boundary_alphaPoissonIntegral_of_bounded`, `exists_real_boundary_alphaPoissonIntegral_of_bounded`). |
| [`SchwarzLemma.lean`](Papers/arxiv_2402_16062/SchwarzLemma.lean) | Theorem 1.3 and Remark 1.4: ${}_3F_2$ bound `schwarzBound`, extremal mapping `schwarzExtremal`, `schwarzExtremal_I_mul_ofReal_eq_schwarzBound`, `theorem_three`, `theorem_three_sharp`, and $\alpha = 0$ harmonic Schwarz lemma (`schwarzBound_zero_left`, `remark_one_four`, `remark_one_four_sharp`). |
| [`SharpTwoFour.lean`](Papers/arxiv_2402_16062/SharpTwoFour.lean) | Section 3 Remark 3.1 (`SharpGradConjecture`) and Theorem 3.2: exact elementary $\Phi(t)$ and $\Phi'(t)$ formulas at $\alpha = 2, 4$, monotonicity on $[0, \pi/2]$, sharp gradient bounds `theorem_sec3_two` / `theorem_sec3_four`, extremal boundary attainments, and `sharpGradConjecture_two` / `sharpGradConjecture_four`. |
| [`Errata.lean`](Papers/arxiv_2402_16062/Errata.lean) | Compiling counterexample theorems under standard Lean axioms for all six source discrepancies in `## Formalization Notes`. |
