# On an arithmetical property of moments and cumulants (`arXiv:2403.11906`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Ashot V. Kakosyan and Lev B. Klebanov,
*On an arithmetical property of moments and cumulants* (`arXiv:2403.11906`).

## Scope

All definitions, theorems, corollaries, remarks, and supporting external theorems (Szegő's 1922
natural boundary theorem for power series with finitely many distinct coefficients, the
Linnik–Ostrovskii analytic strip extension and ridge inequality for characteristic functions, and
Marcinkiewicz's 1939 theorem) are proved in full **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms or external theorem assumptions.

Two local discrepancies in the Section 3 examples of `main.tex`
(lines 223–225 and eqs. (3.4)–(3.5) at lines 235–244) are formally disproved and repaired with
constructive proofs of both the degree-4 example and Remark 3.1 (degree 6); see
[Formalization Notes](#formalization-notes).

## Module Map

### Supporting Library Modules (`PaperLib`)

- `PaperLib.RingTheory.PowerSeries.SzegoNaturalBoundary`: Szegő's 1922 theorem
  (`PowerSeries.szego_naturalBoundary_or_rational`,
  `PowerSeries.szego_eventually_periodic_of_finite_range_coeff_of_hasAnalyticContinuationAt`,
  `PowerSeries.evalSeries_eq_div_one_sub_pow_of_poly_mul`).
- `PaperLib.Probability.CharacteristicFunction.AnalyticStrip`: exponential integrability from
  disk analyticity of characteristic functions, the Linnik–Ostrovskii strip extension and ridge
  inequality, and Marcinkiewicz's theorem
  (`MeasureTheory.Ioo_subset_integrableExpSet_of_analyticOnNhd_charFun`,
  `MeasureTheory.analyticOnNhd_complexMGF_I_mul_strip`,
  `MeasureTheory.norm_complexMGF_I_mul_le_mgf`,
  `MeasureTheory.marcinkiewicz_of_charFun_eq_exp_polynomial`).

### Paper Modules (`Papers.arxiv_2403_11906`)

- `Papers.arxiv_2403_11906.Defs`: core predicates (`IsNonDegenerate`, `HasAllFiniteMoments`,
  `IsAnalyticCharFunAtZero`), quotient sets (`momentQuotSet`, `cumulantQuotSet`), and canonical
  probability distributions (`expPosMeasure`, `expNegMeasure`, `expMixtureMeasure`,
  `laplaceMeasure`, `laplaceIterDensity`, `cpLaplaceDensity`, `cpLaplaceMeasure`).
- `Papers.arxiv_2403_11906.Moments`:
  - `theorem_2_1` (Theorem 2.1): classification of non-degenerate distributions with locally
    analytic characteristic function and finite normalized moment set $\mathfrak{M}$.
  - `momentQuotSet_of_eq2` (Addition to Theorem 2.1): explicit moment sequence
    $\{1, a, 1 - b, a, 1 - b, \dots\}$ and $|\mathfrak{M}| \le 3$.
  - `eq1_is_special_case_of_eq2`: reduction of eq. (2.1) to eq. (2.2).
  - `theorem_1_1` and `corollary_2_1` (Theorem 1.1 / Corollary 2.1): the main moment dichotomy
    ($\mathfrak{M}$ is either infinite or has cardinality at most $3$ with characteristic function
    $(1 + iat + bt^2)/(1 + t^2)$).
  - `momentQuotSet_expPosMeasure`, `ncard_momentQuotSet_expPosMeasure`,
    `momentQuotSet_laplaceMeasure`, `ncard_momentQuotSet_laplaceMeasure`, and
    `exists_three_distinct_momentQuots`: Introduction A examples (cardinalities $1$ and $2$) and
    sharpness witness of cardinality $3$.
- `Papers.arxiv_2403_11906.Cumulants`:
  - `theorem_3_1` (Theorem 3.1): classification of non-degenerate distributions with locally
    analytic characteristic function and finite normalized cumulant set $\mathfrak{K}$ (showing
    either a non-degenerate Gaussian $-\sigma^2 t^2 + iat$ with $\sigma > 0$, or a rational
    log-characteristic function $P(t)/(1 \pm it)$ or $P(t)/(1 + t^2)$).
  - `eqc2_is_special_case_of_eqc3`: reduction of eq. (3.2) to eq. (3.3).
  - `not_exists_charFun_exp_one_sub_inv`, `one_sub_inv_sub_half_sq_ne_printed`,
    `not_exists_charFun_exp_printed_deg4`, `not_exists_charFun_exp_actual_lhs_deg4`: formal
    disproofs of the printed Section 3 degree-4 prose formulas.
  - `degFourMeasure`, `exists_deg_four_cumulant_example`: constructive degree-4 repair.
- `Papers.arxiv_2403_11906.DegreeSixExample`:
  - `paperH`, `not_representsLaplace_paperH`, `not_isContinuousCompletelyMonotoneOnIoi_paperH`,
    `not_isCompletelyMonotone_paperH`, `not_paperH_eqc5_nonneg_poly`: formal disproofs of the
    paper's proposed completely monotone Laplace-transform proof of Remark 3.1 (eqs. (3.4)–(3.5)).
  - `degSixEps`, `degSixDensity`, `degSixMeasure`, `degSixPoly`, `remark_3_1` (Remark 3.1):
    rigorous constructive proof that $\deg P > 4$ (specifically $\deg P = 6$, coprime to
    $1 + t^2$) occurs in Theorem 3.1.
- `Papers.arxiv_2403_11906`: umbrella module re-exporting all paper modules.

## Source & Attribution

- **Title**: *On an arithmetical property of moments and cumulants*
- **Author(s)**: Ashot V. Kakosyan, Lev B. Klebanov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2403.11906 (`arXiv:2403.11906v1`); arXiv math.PR (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This file records mathematical discrepancies found in the compiled LaTeX source
`main.tex` of Ashot V. Kakosyan and Lev B. Klebanov,
*On an arithmetical property of moments and cumulants* (`arXiv:2403.11906`). Both discrepancies
are local and repairable: every main theorem and remark of the paper holds and is proved in full
under standard Lean axioms.

### 1. Sign and algebraic discrepancies in the degree-4 cumulant example (Section 3, `main.tex:223–225`)

- **Compiled claim (`main.tex:223–225`, `arXiv:2403.11906`)**:
  The text states that because $1/(1 + t^2)$ is a characteristic function, $1 - 1/(1 + t^2)$ is the
  logarithm of a characteristic function, and that adding $-t^2/2$ gives
  $$1 - \frac{1}{1 + t^2} - \frac{t^2}{2} = \frac{1 + t^2 - t^4}{2(1 + t^2)}$$
  as the logarithm of a characteristic function with finite normalized cumulant set $\mathfrak{K}$
  and degree-4 numerator polynomial.
- **Discrepancy**:
  1. For $t \ne 0$, $1 - 1/(1 + t^2) > 0$, so at $t = 1$ we have
     $|\exp(1 - 1/(1 + 1^2))| = e^{1/2} > 1$, which cannot be the characteristic function of any
     probability measure.
  2. The displayed algebraic identity fails at $t = 0$: the left-hand side evaluates to $0$, whereas
     the right-hand side evaluates to $1/2$.
  3. Neither $\exp((1 + t^2 - t^4)/(2(1 + t^2)))$ (which equals $e^{1/2} \ne 1$ at $t = 0$) nor
     $\exp(1 - 1/(1 + t^2) - t^2/2)$ (whose modulus at $t = 1/2$ is $e^{3/40} > 1$) is a
     characteristic function.
- **Formal disproofs (under standard Lean axioms)**:
  - `Papers.arxiv_2403_11906.not_exists_charFun_exp_one_sub_inv`
  - `Papers.arxiv_2403_11906.one_sub_inv_sub_half_sq_ne_printed`
  - `Papers.arxiv_2403_11906.not_exists_charFun_exp_printed_deg4`
  - `Papers.arxiv_2403_11906.not_exists_charFun_exp_actual_lhs_deg4`
- **Sharp repair**:
  Replacing $1 - 1/(1 + t^2)$ by the compound Poisson log-characteristic function
  $1/(1 + t^2) - 1$ (with rate $1$ and standard Laplace jumps) and convolving with the standard
  normal law $N(0, 1)$ gives the genuine non-degenerate probability measure
  `Papers.arxiv_2403_11906.degFourMeasure`, whose characteristic function is
  $$f(t) = \exp\!\left(\frac{1}{1 + t^2} - 1 - \frac{t^2}{2}\right) = \exp\!\left(\frac{-3t^2 - t^4}{2(1 + t^2)}\right),$$
  analytic on $|t| < 1$, with finite normalized cumulant set $\mathfrak{K} \subseteq \{0, 3/2, 1\}$
  and degree-4 numerator polynomial non-vanishing at $\pm i$. This is established in
  `Papers.arxiv_2403_11906.exists_deg_four_cumulant_example`.

### 2. Failure of complete monotonicity in the proof of Remark 3.1 (Section 3, eqs. (3.4)–(3.5), `main.tex:235–244`)

- **Compiled claim (`main.tex:235–244`, `arXiv:2403.11906`)**:
  To prove Remark 3.1, the paper defines
  $$h(s) = \exp\!\left(-1 + \frac{1}{1 + s} - 5s - \frac{s^2}{10}\right), \qquad s \ge 0,$$
  claims in eq. (3.5) that $h^{(k)}(s) = h(s) (-1)^k (1 + s)^{-2k} P_{3k}(s)$ for polynomials
  $P_{3k}$ with nonnegative coefficients, and concludes by Bernstein's theorem that $h$ is
  completely monotonic and hence the Laplace transform of a probability measure on $[0, \infty)$.
- **Discrepancy**:
  Every Laplace transform $L_\nu(s) = \int_{[0,\infty)} e^{-sx}\,d\nu(x)$ of a finite nonnegative
  measure $\nu$ on $[0, \infty)$ is midpoint log-convex by the Cauchy–Schwarz inequality, so
  $L_\nu(3)^2 \le L_\nu(2)\,L_\nu(4)$. However, direct evaluation gives
  $$\frac{h(2)\,h(4)}{h(3)^2} = \exp\!\left(\frac{1}{3} + \frac{1}{5} - \frac{2}{4} - \frac{4 + 16 - 18}{10}\right) = e^{-1/6} < 1.$$
  Therefore $h$ is not the Laplace transform of any finite nonnegative measure on $[0, \infty)$; by
  the Hausdorff–Bernstein–Widder theorem, $h$ is not completely monotone on $(0, \infty)$ or
  $[0, \infty)$, and the claimed derivative representation eq. (3.5) with nonnegative-coefficient
  polynomials fails.
- **Formal disproofs (under standard Lean axioms)**:
  - `Papers.arxiv_2403_11906.not_representsLaplace_paperH`
  - `Papers.arxiv_2403_11906.not_isContinuousCompletelyMonotoneOnIoi_paperH`
  - `Papers.arxiv_2403_11906.not_isCompletelyMonotone_paperH`
  - `Papers.arxiv_2403_11906.not_paperH_eqc5_nonneg_poly`
- **Sharp repair**:
  Remark 3.1 itself is true: the numerator degree in eq. (3.3) of Theorem 3.1 can exceed $4$. For
  an explicit small $\varepsilon > 0$ (`Papers.arxiv_2403_11906.degSixEps`), convolving the
  compound Poisson measure `cpLaplaceMeasure` with the Fourier inversion kernel of
  $\exp(-t^2 - \varepsilon t^4)$ produces an everywhere-positive probability density
  `Papers.arxiv_2403_11906.degSixDensity` (established via a two-sided Harnack bound for the
  iterated Laplace density and a complex contour shift to $\mathrm{Im}\,z = \mp 2$). The resulting
  non-degenerate probability measure `Papers.arxiv_2403_11906.degSixMeasure` has characteristic
  function
  $$f(t) = \exp\!\left(\frac{-2t^2 - (1 + \varepsilon)t^4 - \varepsilon t^6}{1 + t^2}\right),$$
  analytic on $|t| < 1$, with finite normalized cumulant set
  $\mathfrak{K} \subseteq \{0, 2, 1 - \varepsilon, 1\}$ and irreducible degree-6 numerator polynomial
  `Papers.arxiv_2403_11906.degSixPoly` non-vanishing at $\pm i$. This proves Remark 3.1 in full
  (`Papers.arxiv_2403_11906.remark_3_1`).
